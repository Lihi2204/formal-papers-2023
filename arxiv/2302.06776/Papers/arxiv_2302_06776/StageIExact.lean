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

public import Papers.arxiv_2302_06776.StageIProof
import Mathlib.Tactic.Linarith

/-!
# Exact Link-Distance Recovery for Stage I

This module proves that Stage I (`runStageIM`) computes the exact minimum link distance
`(layers m).dist = inst.minLinkDist m` for every `1 ≤ m ≤ n + 1`, by tracking a Claim-1 optimal
prefix path through `stepStageIM` and applying Lemma 4.1 strict shortening to rule out opposite
turnbacks.

## Main results

* `runStageIM_dist_eq`: Exact link-distance recovery `((runStageIM inst).ret ⟨m, _⟩).dist =
  inst.minLinkDist m _` for all `1 ≤ m ≤ n + 1`.
-/

public section

namespace Papers.arxiv_2302_06776

open Cslib.Algorithms.Lean

/-! ### Exact link-distance recovery `(layers m).dist = inst.minLinkDist m` -/

/-- Helper: prefix Claim 1 for any `1 ≤ m ≤ n + 1`: there exists a minimum-link path `π` from `s`
to `e_m` (length `l(e_m)`) whose prefix to every earlier segment `e_j` (`1 ≤ j ≤ m`) has length
at most `l(e_j) + 1`. -/
private theorem exists_minLinkDist_path_all_prefixes_le {C : OrientationSet} {n : ℕ}
    (inst : ProblemInstance C n) {m : ℕ} (hm2 : m ≤ n + 1) :
    ∃ (π : COrientedPath C) (pos : Fin m → COrientedPath.PathPos π),
      π.start = inst.s ∧
      π.endpoint ∈ (inst.extSeg ⟨m, by omega⟩).toSet ∧
      π.length = inst.minLinkDist m hm2 ∧
      (∀ a b : Fin m, a ≤ b → COrientedPath.PathPos.le (pos a) (pos b)) ∧
      (∀ a : Fin m, π.evalPos (pos a) ∈ (inst.prefixSegs m hm2 a).toSet) ∧
      ∀ a : Fin m, (π.takePos (pos a)).length ≤ inst.minLinkDist (a.1 + 1) (by omega) + 1 := by
  suffices h : ∀ k : ℕ, k ≤ m →
      ∃ (π : COrientedPath C) (pos : Fin m → COrientedPath.PathPos π),
        π.start = inst.s ∧
        π.endpoint ∈ (inst.extSeg ⟨m, by omega⟩).toSet ∧
        π.length = inst.minLinkDist m hm2 ∧
        (∀ a b : Fin m, a ≤ b → COrientedPath.PathPos.le (pos a) (pos b)) ∧
        (∀ a : Fin m, π.evalPos (pos a) ∈ (inst.prefixSegs m hm2 a).toSet) ∧
        ∀ a : Fin m, k ≤ a.1 →
          (π.takePos (pos a)).length ≤ inst.minLinkDist (a.1 + 1) (by omega) + 1 by
    obtain ⟨π, pos, hs, he, hl, hm, hmem, hbd⟩ := h 0 (Nat.zero_le m)
    exact ⟨π, pos, hs, he, hl, hm, hmem, fun a ↦ hbd a (Nat.zero_le _)⟩
  intro k hk
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m - k = d := ⟨m - k, rfl⟩
  induction d generalizing k with
  | zero =>
    obtain ⟨p, hp, π, hs, he, hl, hvis⟩ := inst.exists_minLinkDist_path hm2
    obtain ⟨pos, hm, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hvis
    exact ⟨π, pos, hs, he.symm ▸ hp, hl, hm, hmem, fun a ha ↦ by omega⟩
  | succ d ih =>
    obtain ⟨π, pos, hs, he, hl, hmono, hmem, hbd⟩ := ih (k + 1) (by omega) (by omega)
    let ik : Fin m := ⟨k, by omega⟩
    by_cases hok : (π.takePos (pos ik)).length ≤ inst.minLinkDist (k + 1) (by omega) + 1
    · refine ⟨π, pos, hs, he, hl, hmono, hmem, fun a ha ↦ ?_⟩
      rcases eq_or_lt_of_le ha with heq | hlt
      · have : a = ik := Fin.ext heq.symm; subst this; exact hok
      · exact hbd a (by omega)
    · have hge2 : inst.minLinkDist (k + 1) (by omega) + 2 ≤ (π.takePos (pos ik)).length := by omega
      have hpos_lt : (pos ik).idx < π.links.length := by
        rcases (pos ik).idx_bound with hlt | ⟨h0, _⟩
        · exact hlt
        · have hnot : ¬ (pos ik).idx < π.links.length := by
            change π.links.length = 0 at h0; omega
          rw [π.takePos_eq_self_of_not_lt (pos ik) hnot] at hge2; omega
      have htake_len : (π.takePos (pos ik)).length = (pos ik).idx + 1 :=
        π.takePos_length_of_lt (pos ik) hpos_lt
      obtain ⟨p', hp', πk, hk_start, hk_end, hk_len, hk_vis⟩ :=
        inst.exists_minLinkDist_path (i := k + 1) (by omega)
      have hseg_ik : inst.prefixSegs m hm2 ik = inst.extSeg ⟨k + 1, by omega⟩ := by
        rw [inst.prefixSegs_apply]
      have hp_seg : π.evalPos (pos ik) ∈ (inst.extSeg ⟨k + 1, by omega⟩).toSet := by
        have := hmem ik; rwa [hseg_ik] at this
      let step := segStepPath (inst.extSeg ⟨k + 1, by omega⟩) hp' hp_seg
      have ⟨hstep_s, hstep_e, hstep_l⟩ := segStepPath_spec _ hp' hp_seg
      let π_pref := πk.concat step
      have hpref_start : π_pref.start = inst.s := (πk.concat_start step).trans hk_start
      have hpref_end : π_pref.endpoint = π.evalPos (pos ik) :=
        (πk.concat_endpoint step (hstep_s.trans hk_end.symm)).trans hstep_e
      have hpref_len : π_pref.length ≤ inst.minLinkDist (k + 1) (by omega) + 1 := by
        have h1 := πk.concat_length_le step
        change π_pref.length ≤ πk.length + step.length at h1
        change step.length = 1 at hstep_l; omega
      let π_suf := π.dropPos (pos ik)
      have hsuf_start : π_suf.start = π_pref.endpoint :=
        (π.dropPos_start (pos ik)).trans hpref_end.symm
      have hsuf_end : π_suf.endpoint ∈ (inst.extSeg ⟨m, by omega⟩).toSet := by
        rw [π.dropPos_endpoint]; exact he
      have hsuf_len : π_suf.length = π.length - (pos ik).idx :=
        π.dropPos_length_of_lt (pos ik) hpos_lt
      let π' := π_pref.concat π_suf
      have hπ'_start : π'.start = inst.s := (π_pref.concat_start π_suf).trans hpref_start
      have hπ'_end : π'.endpoint ∈ (inst.extSeg ⟨m, by omega⟩).toSet := by
        rw [π_pref.concat_endpoint π_suf hsuf_start]; exact hsuf_end
      have hπ'_len_le : π'.length ≤ π.length := by
        have h1 := π_pref.concat_length_le π_suf
        change π'.length ≤ π_pref.length + π_suf.length at h1
        change (pos ik).idx < π.length at hpos_lt; omega
      obtain ⟨pos_k, hm_k, hmem_k⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hk_vis
      choose qk hqk_i hqk_p hqk_e using fun j : Fin (k + 1) ↦
        πk.exists_liftPos_concat_left step (pos_k j)
      choose lpref hlpref_i hlpref_p hlpref_e using fun q : COrientedPath.PathPos π_pref ↦
        π_pref.exists_liftPos_concat_left π_suf q
      obtain ⟨lift_drop, hld_mono, hld_idx, hld_eval⟩ := π.exists_liftPos_dropPos (pos ik)
      obtain ⟨lift_suf, hls_mono, hls_dom, hls_idx, hls_eval⟩ :=
        π_pref.exists_liftPos_concat_right π_suf hsuf_start
      let pos' : Fin m → COrientedPath.PathPos π' := fun a ↦
        if ha : a.1 ≤ k then lpref (qk ⟨a.1, by omega⟩)
        else lift_suf (lift_drop ⟨pos a, hmono ik a (Fin.mk_le_mk.2 (by omega))⟩)
      have hpos'_mono : ∀ a b : Fin m, a ≤ b → COrientedPath.PathPos.le (pos' a) (pos' b) := by
        intro a b hab
        dsimp only [pos']; split_ifs with ha hb hb
        · have := (COrientedPath.PathPos.le_iff _ _).1
            (hm_k ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab)
          rw [COrientedPath.PathPos.le_iff, hlpref_i, hlpref_i, hlpref_p, hlpref_p,
            hqk_i, hqk_i, hqk_p, hqk_p]; exact this
        · exact hls_dom _ _ (hlpref_i _) (hlpref_p _) _
        · exfalso; have : a.1 ≤ b.1 := hab; omega
        · exact hls_mono _ _ (hld_mono _ _ (hmono a b hab))
      have hpos'_mem : ∀ a : Fin m, π'.evalPos (pos' a) ∈ (inst.prefixSegs m hm2 a).toSet := by
        intro a; dsimp only [pos']; split_ifs with ha
        · rw [hlpref_e, hqk_e]
          have := hmem_k ⟨a.1, by omega⟩
          have hseg : inst.prefixSegs (k + 1) (by omega) ⟨a.1, by omega⟩ =
              inst.prefixSegs m hm2 a := by rw [inst.prefixSegs_apply, inst.prefixSegs_apply]
          rwa [hseg] at this
        · rw [hls_eval, hld_eval]; exact hmem a
      have hπ'_len_eq : π'.length = inst.minLinkDist m hm2 := by
        have hge := inst.minLinkDist_le_of_path hm2 π' hπ'_start hπ'_end
          ((COrientedPath.visitsInOrder_iff _ _).2 ⟨pos', hpos'_mono, hpos'_mem⟩)
        omega
      refine ⟨π', pos', hπ'_start, hπ'_end, hπ'_len_eq, hpos'_mono, hpos'_mem, fun a ha ↦ ?_⟩
      rcases eq_or_lt_of_le ha with heq | hlt
      · have hpa : pos' a = lpref (qk ⟨a.1, by omega⟩) := by
          dsimp only [pos']; simp [show a.1 ≤ k by omega]
        rw [hpa]
        by_cases hlt' : (lpref (qk ⟨a.1, by omega⟩)).idx < π'.links.length
        · rw [π'.takePos_length_of_lt _ hlt', hlpref_i]
          rcases (qk ⟨a.1, by omega⟩).idx_bound with hp | ⟨_, hpi0⟩
          · change (qk ⟨a.1, by omega⟩).idx < π_pref.length at hp
            have : a.1 = k := heq.symm; subst this; omega
          · rw [hpi0]; omega
        · have hnil : π'.links.length = 0 := by
            rcases (lpref (qk ⟨a.1, by omega⟩)).idx_bound with h1 | ⟨h0, _⟩
            · exact absurd h1 hlt'
            · exact h0
          rw [π'.takePos_eq_self_of_not_lt _ hlt']; change π'.links.length ≤ _; omega
      · have hnotle : ¬ (a.1 ≤ k) := by omega
        have hik_le : ik ≤ a := Fin.mk_le_mk.2 (by omega)
        have hpa : pos' a = lift_suf (lift_drop ⟨pos a, hmono ik a hik_le⟩) := by
          dsimp only [pos']; simp [hnotle]
        have hpos_a_ge : (pos ik).idx ≤ (pos a).idx := by
          rcases (COrientedPath.PathPos.le_iff _ _).1 (hmono ik a hik_le) with h1 | ⟨h1, _⟩ <;>
            omega
        have hpos_a_lt : (pos a).idx < π.links.length := by
          rcases (pos a).idx_bound with h1 | ⟨h0, _⟩
          · exact h1
          · change π.links.length = 0 at h0; omega
        have hidx_le : (pos' a).idx ≤ (pos a).idx := by
          rw [hpa]
          have h1 := hls_idx (lift_drop ⟨pos a, hmono ik a hik_le⟩)
          have h2 := hld_idx ⟨pos a, hmono ik a hik_le⟩
          dsimp only at h2; rw [h2] at h1
          change π_pref.links.length ≤ _ at hpref_len; omega
        have hbd_a := hbd a (by omega)
        rw [π.takePos_length_of_lt (pos a) hpos_a_lt] at hbd_a
        by_cases hlt' : (pos' a).idx < π'.links.length
        · rw [π'.takePos_length_of_lt (pos' a) hlt']; omega
        · have hnil : π'.links.length = 0 := by
            rcases (pos' a).idx_bound with h1 | ⟨h0, _⟩
            · exact absurd h1 hlt'
            · exact h0
          rw [π'.takePos_eq_self_of_not_lt (pos' a) hlt']; change π'.links.length ≤ _; omega

/-- Helper: Lemma 4.1 strict path shortening — if a path `π` visiting `prefixSegs m` has a
visit `pos_i` on link `k` (`dir = c_a`), the next visit `pos_{i+1}` on link `k + 2` (`dir = c_j`),
link `k + 1` has opposite direction `-c_a`, and the reverse link `k + 1` has length at most the
remaining tail of link `k` after `pos_i`, then there is a strictly shorter path visiting
`prefixSegs m` with the same `start` and `endpoint`. -/
private theorem exists_shorter_of_opp_turnback {C : OrientationSet} {n m : ℕ}
    (inst : ProblemInstance C n) (hm : m ≤ n + 1) (π : COrientedPath C)
    (pos : Fin m → COrientedPath.PathPos π)
    (hmono : ∀ a b : Fin m, a ≤ b → COrientedPath.PathPos.le (pos a) (pos b))
    (hmem : ∀ a : Fin m, π.evalPos (pos a) ∈ (inst.prefixSegs m hm a).toSet)
    {k : ℕ} (hk2 : k + 2 < π.links.length)
    (hopp : (π.links[k + 1]'(by omega)).dir = -(π.links[k]'(by omega)).dir)
    (hidx_gap : ∀ a : Fin m, (pos a).idx ≠ k + 1)
    (ht2_le : ∀ a : Fin m, (pos a).idx = k →
      (π.links[k + 1]'(by omega)).len ≤ (π.links[k]'(by omega)).len - (pos a).param)
    (ht2_le0 : (π.links[k + 1]'(by omega)).len ≤ (π.links[k]'(by omega)).len) :
    ∃ π' : COrientedPath C, π'.start = π.start ∧ π'.endpoint = π.endpoint ∧
      π'.length < π.length ∧ π'.VisitsInOrder (inst.prefixSegs m hm) := by
  let lk := π.links[k]'(by omega)
  let lk1 := π.links[k + 1]'(by omega)
  let lk2 := π.links[k + 2]'hk2
  let shrunk : Link C := ⟨lk.dir, lk.len - lk1.len, lk.dir_mem, sub_nonneg.2 ht2_le0⟩
  let pref : COrientedPath C := {
    start := π.start
    links := π.links.take k ++ [shrunk]
    adj_ne := by
      intro j hj
      have hlen_t : (π.links.take k).length = k := List.length_take_of_le (by omega)
      simp only [List.length_append, hlen_t, List.length_singleton] at hj
      rw [List.getElem_append_left (by rw [hlen_t]; omega), List.getElem_take]
      by_cases hj1 : j + 1 < k
      · rw [List.getElem_append_left (by rw [hlen_t]; exact hj1), List.getElem_take]
        exact π.adj_ne j (by omega)
      · rw [List.getElem_append_right (by rw [hlen_t]; omega)]
        have h0 : j + 1 - (π.links.take k).length = 0 := by rw [hlen_t]; omega
        simp only [h0, List.getElem_singleton, shrunk]
        have hget : lk = π.links[j + 1]'(by omega) := by dsimp only [lk]; congr 1; omega
        rw [hget]; exact π.adj_ne j (by omega) }
  let suf : COrientedPath C := {
    start := pref.endpoint
    links := π.links.drop (k + 2)
    adj_ne := by
      intro j hj
      simp only [List.length_drop] at hj
      simp only [List.getElem_drop]
      have hget : π.links[k + 2 + (j + 1)]'(by omega) =
          π.links[(k + 2 + j) + 1]'(by omega) := by congr 1
      rw [hget]; exact π.adj_ne (k + 2 + j) (by omega) }
  have hdisp_eq : COrientedPath.linksDisplacement (π.links.take k ++ [shrunk]) =
      COrientedPath.linksDisplacement (π.links.take (k + 2)) := by
    have ht2 : π.links.take (k + 2) = π.links.take k ++ [lk, lk1] := by
      have h1 : π.links.take (k + 2) = π.links.take (k + 1) ++ [lk1] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
      have h2 : π.links.take (k + 1) = π.links.take k ++ [lk] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
      rw [h1, h2, List.append_assoc]; rfl
    rw [ht2, COrientedPath.linksDisplacement_append, COrientedPath.linksDisplacement_append]
    simp only [COrientedPath.linksDisplacement_cons, COrientedPath.linksDisplacement_nil, add_zero,
      shrunk, lk, lk1, hopp, smul_neg, sub_smul]
    abel
  let π' := pref.concat suf
  have hπ'_len : π'.length < π.length := by
    have h1 := pref.concat_length_le suf
    have hplen : pref.links.length = k + 1 := by
      simp [pref, List.length_take_of_le (by omega : k ≤ π.links.length)]
    have hslen : suf.links.length = π.links.length - (k + 2) := List.length_drop
    change π'.length ≤ pref.links.length + suf.links.length at h1
    change π'.length < π.links.length
    omega
  have hπ'_end : π'.endpoint = π.endpoint := by
    rw [pref.concat_endpoint suf rfl, COrientedPath.endpoint_eq_add_displacement,
      COrientedPath.endpoint_eq_add_displacement]
    simp only [suf, COrientedPath.endpoint_eq_add_displacement, pref, hdisp_eq, add_assoc,
      ← COrientedPath.linksDisplacement_append, List.take_append_drop]
  -- Lift positions from `π` into `pref` (when `idx ≤ k`) or `suf` (when `idx ≥ k + 2`).
  choose liftL hL_i hL_p hL_e using fun q : COrientedPath.PathPos pref ↦
    pref.exists_liftPos_concat_left suf q
  obtain ⟨liftR, hR_mono, hR_dom, _, hR_eval⟩ := pref.exists_liftPos_concat_right suf rfl
  have hlen_t : (π.links.take k).length = k := List.length_take_of_le (by omega)
  have hlen_pref : pref.links.length = k + 1 := by simp [pref, hlen_t]
  let mkPrefPos (a : Fin m) (ha : (pos a).idx ≤ k) : COrientedPath.PathPos pref := {
    idx := (pos a).idx
    param := (pos a).param
    idx_bound := Or.inl (by change (pos a).idx < pref.links.length; omega)
    param_nonneg := (pos a).param_nonneg
    param_le := fun h' ↦ by
      rcases lt_or_eq_of_le ha with hlt | heq
      · have hget : pref.links[(pos a).idx]'h' = π.links[(pos a).idx]'(by omega) := by
          simp only [pref]
          rw [List.getElem_append_left (by rw [hlen_t]; exact hlt), List.getElem_take]
        rw [hget]; exact (pos a).param_le (show (pos a).idx < π.links.length by omega)
      · have hget : pref.links[(pos a).idx]'h' = shrunk := by
          simp only [pref]; rw [List.getElem_append_right (by rw [hlen_t]; omega)]
          have h0 : (pos a).idx - (π.links.take k).length = 0 := by rw [hlen_t]; omega
          simp only [h0, List.getElem_singleton]
        rw [hget]; simp only [shrunk]; linarith [ht2_le a heq]
    param_zero_of_empty := fun h0 ↦ by change pref.links.length = 0 at h0; omega }
  let mkSufPos (a : Fin m) (ha : ¬ (pos a).idx ≤ k) : COrientedPath.PathPos suf :=
    have hge2 : k + 2 ≤ (pos a).idx := by have := hidx_gap a; omega
    have hlt : (pos a).idx < π.links.length :=
      (pos a).idx_bound.resolve_right (fun ⟨h0, _⟩ ↦ by change π.links.length = 0 at h0; omega)
    { idx := (pos a).idx - (k + 2)
      param := (pos a).param
      idx_bound := Or.inl (by change (pos a).idx - (k + 2) < (π.links.drop (k + 2)).length
                              rw [List.length_drop]; omega)
      param_nonneg := (pos a).param_nonneg
      param_le := fun h' ↦ by
        simp only [suf, List.getElem_drop]
        have hget : π.links[k + 2 + ((pos a).idx - (k + 2))]'(by omega) =
            π.links[(pos a).idx]'hlt := by congr 1; omega
        rw [hget]; exact (pos a).param_le hlt
      param_zero_of_empty := fun h0 ↦ by
        change (π.links.drop (k + 2)).length = 0 at h0; rw [List.length_drop] at h0; omega }
  let pos' : Fin m → COrientedPath.PathPos π' := fun a ↦
    if ha : (pos a).idx ≤ k then liftL (mkPrefPos a ha) else liftR (mkSufPos a ha)
  refine ⟨π', (pref.concat_start suf), hπ'_end, hπ'_len,
    (COrientedPath.visitsInOrder_iff _ _).2 ⟨pos', ?_, ?_⟩⟩
  · intro a b hab
    dsimp only [pos']; split_ifs with ha hb hb
    · have := (COrientedPath.PathPos.le_iff _ _).1 (hmono a b hab)
      rw [COrientedPath.PathPos.le_iff, hL_i, hL_i, hL_p, hL_p]; exact this
    · exact hR_dom _ _ (hL_i _) (hL_p _) _
    · exfalso
      rcases (COrientedPath.PathPos.le_iff _ _).1 (hmono a b hab) with h1 | ⟨h1, _⟩ <;> omega
    · apply hR_mono
      have hge_a : k + 2 ≤ (pos a).idx := by have := hidx_gap a; omega
      have hge_b : k + 2 ≤ (pos b).idx := by have := hidx_gap b; omega
      rcases (COrientedPath.PathPos.le_iff _ _).1 (hmono a b hab) with h1 | ⟨h1, h2⟩
      · rw [COrientedPath.PathPos.le_iff]; left; dsimp only [mkSufPos]; omega
      · rw [COrientedPath.PathPos.le_iff]; right; dsimp only [mkSufPos]; exact ⟨by omega, h2⟩
  · intro a
    dsimp only [pos']; split_ifs with ha
    · rw [hL_e]
      have hlt_p : (mkPrefPos a ha).idx < pref.links.length := by dsimp only [mkPrefPos]; omega
      have hlt_π : (pos a).idx < π.links.length := by omega
      rw [COrientedPath.evalPos_of_lt _ hlt_p, COrientedPath.vertex_eq_add_take]
      have htake : pref.links.take (pos a).idx = π.links.take (pos a).idx := by
        simp only [pref]
        rw [List.take_append_of_le_length (by rw [hlen_t]; exact ha), List.take_take,
          Nat.min_eq_left ha]
      have hdir : (pref.links[(pos a).idx]'hlt_p).dir = (π.links[(pos a).idx]'hlt_π).dir := by
        rcases lt_or_eq_of_le ha with hlt | heq
        · simp only [pref]
          rw [List.getElem_append_left (by rw [hlen_t]; exact hlt), List.getElem_take]
        · simp only [pref]; rw [List.getElem_append_right (by rw [hlen_t]; omega)]
          have h0 : (pos a).idx - (π.links.take k).length = 0 := by rw [hlen_t]; omega
          simp only [h0, List.getElem_singleton, shrunk]
          have hget : lk = π.links[(pos a).idx]'hlt_π := by
            dsimp only [lk]; congr 1; exact heq.symm
          rw [hget]
      have hev : pref.start + COrientedPath.linksDisplacement (pref.links.take (pos a).idx) +
          (pos a).param • (pref.links[(pos a).idx]'hlt_p).dir = π.evalPos (pos a) := by
        rw [htake, hdir, COrientedPath.evalPos_of_lt (pos a) hlt_π,
          COrientedPath.vertex_eq_add_take]
      change pref.start + _ + _ ∈ _; rw [hev]; exact hmem a
    · rw [hR_eval]
      have hge2 : k + 2 ≤ (pos a).idx := by have := hidx_gap a; omega
      have hlt_π : (pos a).idx < π.links.length :=
        (pos a).idx_bound.resolve_right (fun ⟨h0, _⟩ ↦ by change π.links.length = 0 at h0; omega)
      have hlt_s : (mkSufPos a ha).idx < suf.links.length := by
        dsimp only [mkSufPos, suf]; rw [List.length_drop]; omega
      rw [COrientedPath.evalPos_of_lt _ hlt_s, COrientedPath.vertex_eq_add_take]
      have htake : π.links.take (pos a).idx =
          π.links.take (k + 2) ++ suf.links.take ((pos a).idx - (k + 2)) := by
        have hadd : (pos a).idx = (k + 2) + ((pos a).idx - (k + 2)) := by omega
        conv_lhs => rw [hadd, List.take_add]; rfl
      have hdir : (suf.links[(pos a).idx - (k + 2)]'hlt_s).dir =
          (π.links[(pos a).idx]'hlt_π).dir := by
        simp only [suf, List.getElem_drop]
        congr 2; omega
      have hev : suf.start +
          COrientedPath.linksDisplacement (suf.links.take ((pos a).idx - (k + 2))) +
          (pos a).param • (suf.links[(pos a).idx - (k + 2)]'hlt_s).dir = π.evalPos (pos a) := by
        rw [hdir, COrientedPath.evalPos_of_lt (pos a) hlt_π, COrientedPath.vertex_eq_add_take,
          htake, COrientedPath.linksDisplacement_append]
        simp only [suf, COrientedPath.endpoint_eq_add_displacement, pref, hdisp_eq, add_assoc]
      change suf.start + _ + _ ∈ _; rw [hev]; exact hmem a

/-- **Exact Stage I link-distance recovery**: for every `1 ≤ i ≤ n + 1`,
`((runStageIM inst).ret ⟨i, _⟩).dist = inst.minLinkDist i _`. -/
public theorem runStageIM_dist_eq {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    (hne_st : n = 0 → inst.s ≠ inst.t) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ n + 1) :
    ((runStageIM inst).ret ⟨m, by omega⟩).dist = inst.minLinkDist m hm2 := by
  let layers := (runStageIM inst).ret
  have hspec := runStagePrefixM_spec inst hne_st (n + 1) le_rfl
  rw [← runStageIM_eq] at hspec
  have hinv : ∀ i : Fin (n + 2), StageILayerInv inst i.1 (by omega) (layers i) := hspec.1
  have hrec : ∀ (j : ℕ) (hj : j ≤ n),
      layers ⟨j + 1, by omega⟩ =
        (stepStageIM (inst.extSeg ⟨j, by omega⟩) (inst.extSeg ⟨j + 1, by omega⟩)
          (layers ⟨j, by omega⟩)).ret := fun j hj ↦ hspec.2.1 j (by omega)
  -- Strong induction on `m` (`1 ≤ m ≤ n + 1`):
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    -- Upper bound `inst.minLinkDist m hm2 ≤ (layers ⟨m, _⟩).dist` from soundness + nonemptiness.
    have hle_dist : inst.minLinkDist m hm2 ≤ (layers ⟨m, by omega⟩).dist := by
      obtain ⟨c, hc, hne_c⟩ := (hinv ⟨m, by omega⟩).nonempty
      obtain ⟨p, hp⟩ := (IntervalList.list_ne_nil_iff_nonempty ((layers ⟨m, by omega⟩).I c)).1 hne_c
      have hreach := (hinv ⟨m, by omega⟩).sound_I c hc p hp
      obtain ⟨π, hs, he, hl, hvis, _, _⟩ := (inst.reachableIn_iff _ _ _ _ _).1 hreach
      have hp_e : p ∈ (inst.extSeg ⟨m, by omega⟩).toSet :=
        ((layers ⟨m, by omega⟩).I c).unionSet_subset _ hp
      exact hl ▸ inst.minLinkDist_le_of_path hm2 π hs (he.symm ▸ hp_e) hvis
    -- Lower bound `(layers ⟨m, _⟩).dist ≤ inst.minLinkDist m hm2` by tracking a Claim-1 path.
    obtain ⟨π, pos, hstart, hend, hlen, hmono, hmem, hbd⟩ :=
      exists_minLinkDist_path_all_prefixes_le inst hm2
    have h1le_m : 1 ≤ inst.minLinkDist m hm2 := inst.one_le_minLinkDist hne_st hm1 hm2
    have hπ_pos : 0 < π.links.length := by change 0 < π.length; omega
    -- Extended positions `epos j` for `0 ≤ j ≤ m`:
    let epos (j : ℕ) (hj : j ≤ m) : COrientedPath.PathPos π :=
      if h0 : j = 0 then
        { idx := 0, param := 0, idx_bound := Or.inl hπ_pos, param_nonneg := le_rfl,
          param_le := fun h ↦ (π.links[0]'h).len_nonneg,
          param_zero_of_empty := fun h ↦ by change π.links.length = 0 at h; omega }
      else
        pos ⟨j - 1, by omega⟩
    have hepos_lt : ∀ j (hj : j ≤ m), (epos j hj).idx < π.links.length := fun j hj ↦ by
      dsimp only [epos]; split_ifs
      · exact hπ_pos
      · exact (pos ⟨j - 1, by omega⟩).idx_bound.resolve_right (fun ⟨h0, _⟩ ↦ by
          change π.links.length = 0 at h0; omega)
    have hepos_mono : ∀ j₁ j₂ (h1 : j₁ ≤ m) (h2 : j₂ ≤ m), j₁ ≤ j₂ →
        COrientedPath.PathPos.le (epos j₁ h1) (epos j₂ h2) := by
      intro j₁ j₂ h1 h2 h12
      dsimp only [epos]; split_ifs with hz1 hz2 hz2
      · exact COrientedPath.PathPos.le_refl _
      · rw [COrientedPath.PathPos.le_iff]
        by_cases h0 : (pos ⟨j₂ - 1, by omega⟩).idx = 0
        · right; exact ⟨h0.symm, (pos ⟨j₂ - 1, by omega⟩).param_nonneg⟩
        · left; dsimp only; omega
      · omega
      · exact hmono ⟨j₁ - 1, by omega⟩ ⟨j₂ - 1, by omega⟩ (Fin.mk_le_mk.2 (by omega))
    have hepos_mem : ∀ j (hj : j ≤ m),
        π.evalPos (epos j hj) ∈ (inst.extSeg ⟨j, by omega⟩).toSet := by
      intro j hj
      dsimp only [epos]; split_ifs with hz
      · subst hz
        rw [COrientedPath.evalPos_of_lt _ hπ_pos, COrientedPath.vertex_eq_add_take,
          List.take_zero, COrientedPath.linksDisplacement_nil, zero_smul, add_zero, add_zero,
          hstart, inst.extSeg_zero_toSet]
        exact Set.mem_singleton _
      · have hm' := hmem ⟨j - 1, by omega⟩
        have hseg : inst.prefixSegs m hm2 ⟨j - 1, by omega⟩ = inst.extSeg ⟨j, by omega⟩ := by
          rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
        rwa [hseg] at hm'
    -- Walk `j = 0, 1, ..., m` tracking `π` inside `layers j`:
    have htrack : ∀ j (hj : j ≤ m),
        let lj := layers ⟨j, by omega⟩
        let kj := (epos j hj).idx + 1
        let cj := (π.links[(epos j hj).idx]'(hepos_lt j hj)).dir
        let pj := π.evalPos (epos j hj)
        lj.dist ≤ kj ∧
        (kj = lj.dist → pj ∈ (lj.I cj).unionSet (inst.extSeg ⟨j, by omega⟩)) ∧
        (kj = lj.dist + 1 → pj ∈ (lj.IPlus cj).unionSet (inst.extSeg ⟨j, by omega⟩)) := by
      intro j hj
      induction j with
      | zero =>
        have hl0 : layers ⟨0, by omega⟩ = initLayer0 inst := by
          dsimp only [layers]; rw [runStageIM_eq]
          exact runStagePrefixM_ret_zero inst (n + 1) le_rfl
        simp only [hl0, epos, ↓reduceDIte, initLayer0_dist, initLayer0_I, initLayer0_IPlus,
          IntervalList.singleton_unionSet, SubInterval.full_toSet]
        refine ⟨le_rfl, fun _ ↦ hepos_mem 0 hj, fun h ↦ by omega⟩
      | succ j ihj =>
        have hj_lt : j < m := by omega
        obtain ⟨hd_le, hI_j, hIP_j⟩ := ihj (by omega)
        set ej := inst.extSeg ⟨j, by omega⟩
        set ej1 := inst.extSeg ⟨j + 1, by omega⟩
        set lj := layers ⟨j, by omega⟩
        set lj1 := layers ⟨j + 1, by omega⟩
        have hkj_le : (epos j (by omega)).idx + 1 ≤ lj.dist + 1 := by
          by_cases hj0 : j = 0
          · subst hj0
            have hd1 : lj.dist = 1 := by
              have hl0 : lj = initLayer0 inst := by
                dsimp only [lj, layers]; rw [runStageIM_eq]
                exact runStagePrefixM_ret_zero inst (n + 1) le_rfl
              rw [hl0, initLayer0_dist]
            simp only [epos, ↓reduceDIte]; omega
          · have hdist_eq : lj.dist = inst.minLinkDist j (by omega) :=
              ih j hj_lt (by omega) (by omega) hinv hrec
            have hbd_j := hbd ⟨j - 1, by omega⟩
            have hepos_eq : epos j (by omega) = pos ⟨j - 1, by omega⟩ := by
              dsimp only [epos]; simp [hj0]
            rw [π.takePos_length_of_lt _ (hepos_eq ▸ hepos_lt j (by omega))] at hbd_j
            rw [hepos_eq]
            have : j - 1 + 1 = j := by omega
            have hm_eq :
                inst.minLinkDist (j - 1 + 1) (by omega) = inst.minLinkDist j (by omega) := by
              congr 1
            dsimp only at hbd_j
            rw [hm_eq] at hbd_j
            omega
        let pj := π.evalPos (epos j (by omega))
        let pj1 := π.evalPos (epos (j + 1) hj)
        let kj := (epos j (by omega)).idx
        let kj1 := (epos (j + 1) hj).idx
        let cj := (π.links[kj]'(hepos_lt j (by omega))).dir
        let cj1 := (π.links[kj1]'(hepos_lt (j + 1) hj)).dir
        have hcj_mem : cj ∈ C.dirs := (π.links[kj]'(hepos_lt j (by omega))).dir_mem
        have hcj1_mem : cj1 ∈ C.dirs := (π.links[kj1]'(hepos_lt (j + 1) hj)).dir_mem
        have hkj_le_kj1 : kj ≤ kj1 := by
          rcases (COrientedPath.PathPos.le_iff _ _).1
            (hepos_mono j (j + 1) (by omega) hj (by omega)) with h1 | ⟨h1, _⟩ <;> omega
        have hpj1_e : pj1 ∈ ej1.toSet := hepos_mem (j + 1) hj
        -- Unpack `lj1 = (stepStageIM ej ej1 lj).ret`:
        have hrec_j : lj1 = (stepStageIM ej ej1 lj).ret := hrec j (by omega)
        have hdisj_j : Disjoint ej.toSet ej1.toSet := inst.consecutive_disjoint hne_st j (by omega)
        let p0 := (computeAllDirsM IntervalList.empty (computePlus0M ej ej1 lj) C.dirList).ret
        let p1 := (computeAllDirsM IntervalList.empty (computePlus1M ej ej1 lj) C.dirList).ret
        let p2 := (computeAllDirsM IntervalList.empty (computePlus2M ej ej1 lj) C.dirList).ret
        have hp0_eq : ∀ c ∈ C.dirs,
            (p0 c).unionSet ej1 = PT ((lj.I c).unionSet ej) c ∩ ej1.toSet := by
          intro c hc
          dsimp only [p0]
          rw [(computeAllDirsM_spec IntervalList.empty (computePlus0M ej ej1 lj) C.dirList).1 c
            (C.mem_dirList_iff.2 hc), computePlus0M_eq]
          exact (mapPtListM_spec ej ej1 (lj.I c) hc).1
        have hp1_eq : ∀ c ∈ C.dirs, (p1 c).unionSet ej1 =
            (PT ((lj.IPlus c).unionSet ej) c ∪
             ⋃ c_a ∈ C.dirs, if c_a = c then ∅ else psi ((lj.I c_a).unionSet ej) c_a c) ∩
              ej1.toSet := by
          intro c hc
          dsimp only [p1]
          rw [(computeAllDirsM_spec IntervalList.empty (computePlus1M ej ej1 lj) C.dirList).1 c
            (C.mem_dirList_iff.2 hc)]
          exact (computePlus1M_spec hdisj_j lj hc (hinv ⟨j, by omega⟩).lemma31 (2 * j + 1)
            (hinv ⟨j, by omega⟩).card_bound).1
        have hp2_eq : ∀ c ∈ C.dirs,
            ((∃ c_a ∈ C.dirs, (lj.I c_a).list ≠ [] ∧ ¬ IsAdjDir C c_a c) ∧
              (p2 c).unionSet ej1 = ej1.toSet ∨
             (∀ c_a ∈ C.dirs, (lj.I c_a).list ≠ [] → IsAdjDir C c_a c) ∧
              (p2 c).unionSet ej1 =
                ((⋃ c_d ∈ C.dirs, deltaRegion C ((lj.I c_d).unionSet ej) c_d) ∪
                 (⋃ c_b ∈ C.dirs, if c_b = c then ∅ else
                   psi ((lj.IPlus c_b).unionSet ej) c_b c)) ∩ ej1.toSet) := by
          intro c hc
          dsimp only [p2]
          rw [(computeAllDirsM_spec IntervalList.empty (computePlus2M ej ej1 lj) C.dirList).1 c
            (C.mem_dirList_iff.2 hc)]
          exact (computePlus2M_spec lj hc (hinv ⟨j, by omega⟩).nonempty
            (hinv ⟨j, by omega⟩).par_full (2 * j + 1) (hinv ⟨j, by omega⟩).card_bound).1
        -- Geometric membership of `pj1` in `p0`, `p1`, or `p2` depending on `kj1 + 1 - lj.dist`:
        have hstep_disp0 : kj1 = kj → cj1 = cj ∧ pj1 ∈ PT {pj} cj := by
          intro heq
          have hple : (epos j (by omega)).param ≤ (epos (j + 1) hj).param := by
            rcases (COrientedPath.PathPos.le_iff _ _).1
              (hepos_mono j (j + 1) (by omega) hj (by omega)) with h1 | ⟨_, h2⟩
            · omega
            · exact h2
          have hdir : cj1 = cj := by dsimp only [cj1, cj]; congr 2
          refine ⟨hdir, mem_PT_iff.2 ⟨pj, Set.mem_singleton pj,
            (epos (j + 1) hj).param - (epos j (by omega)).param, by linarith, ?_⟩⟩
          dsimp only [pj1, pj]
          rw [COrientedPath.evalPos_of_lt _ (hepos_lt (j + 1) hj),
            COrientedPath.evalPos_of_lt _ (hepos_lt j (by omega)),
            COrientedPath.vertex_eq_add_take, COrientedPath.vertex_eq_add_take]
          have htake : π.links.take kj1 = π.links.take kj := by rw [heq]
          change π.start + COrientedPath.linksDisplacement (π.links.take kj1) +
            (epos (j + 1) hj).param • cj1 = _
          rw [htake, hdir, sub_smul]; abel
        have hstep_disp1 : kj1 = kj + 1 → cj ≠ cj1 ∧ pj1 ∈ psi {pj} cj cj1 := by
          intro heq
          have hne_c : cj ≠ cj1 := by
            have := π.adj_ne kj (by have := hepos_lt (j + 1) hj; omega)
            have hget : π.links[kj + 1]'(by have := hepos_lt (j + 1) hj; omega) =
                π.links[kj1]'(hepos_lt (j + 1) hj) := by congr 1; exact heq.symm
            rwa [hget] at this
          refine ⟨hne_c, mem_psi_iff.2 ⟨pj, Set.mem_singleton pj,
            (π.links[kj]'(hepos_lt j (by omega))).len - (epos j (by omega)).param,
            (epos (j + 1) hj).param,
            sub_nonneg.2 ((epos j (by omega)).param_le (hepos_lt j (by omega))),
            (epos (j + 1) hj).param_nonneg, ?_⟩⟩
          dsimp only [pj1, pj]
          rw [COrientedPath.evalPos_of_lt _ (hepos_lt (j + 1) hj),
            COrientedPath.evalPos_of_lt _ (hepos_lt j (by omega)),
            COrientedPath.vertex_eq_add_take, COrientedPath.vertex_eq_add_take]
          have htake : π.links.take kj1 =
              π.links.take kj ++ [π.links[kj]'(hepos_lt j (by omega))] := by
            rw [heq, List.take_add_one, List.getElem?_eq_getElem (hepos_lt j (by omega)),
              Option.toList_some]
          change π.start + COrientedPath.linksDisplacement (π.links.take kj1) +
            (epos (j + 1) hj).param • cj1 = _
          rw [htake, COrientedPath.linksDisplacement_append, COrientedPath.linksDisplacement_cons,
            COrientedPath.linksDisplacement_nil, add_zero]
          change _ = π.start + COrientedPath.linksDisplacement (π.links.take kj) +
            (epos j (by omega)).param • cj + _ + _
          simp only [sub_smul]; abel
        -- Prove `pj1 ∈ p0 cj1` if `kj1 + 1 = lj.dist`, `pj1 ∈ p1 cj1` if `kj1 + 1 = lj.dist + 1`,
        -- and `pj1 ∈ p2 cj1` if `kj1 + 1 = lj.dist + 2`:
        have hmem_p0 : kj1 + 1 = lj.dist → pj1 ∈ (p0 cj1).unionSet ej1 := by
          intro heq
          have hkj_eq : kj1 = kj := by omega
          have ⟨hdir, hpt⟩ := hstep_disp0 hkj_eq
          have hpj_in : pj ∈ (lj.I cj).unionSet ej := hI_j (by omega)
          rw [hp0_eq cj1 hcj1_mem, hdir]
          exact ⟨PT_mono (Set.singleton_subset_iff.2 hpj_in) cj hpt, hpj1_e⟩
        have hmem_p1 : kj1 + 1 = lj.dist + 1 → pj1 ∈ (p1 cj1).unionSet ej1 := by
          intro heq
          rw [hp1_eq cj1 hcj1_mem]
          rcases eq_or_lt_of_le (show kj + 1 ≤ lj.dist + 1 from hkj_le) with hkj_p1 | hkj_0
          · have hkj_eq : kj1 = kj := by omega
            have ⟨hdir, hpt⟩ := hstep_disp0 hkj_eq
            have hpj_in : pj ∈ (lj.IPlus cj).unionSet ej := hIP_j hkj_p1
            rw [hdir]
            exact ⟨Or.inl (PT_mono (Set.singleton_subset_iff.2 hpj_in) cj hpt), hpj1_e⟩
          · have hkj_eq : kj1 = kj + 1 := by omega
            have ⟨hne_c, hpsi⟩ := hstep_disp1 hkj_eq
            have hpj_in : pj ∈ (lj.I cj).unionSet ej := hI_j (by omega)
            refine ⟨Or.inr (Set.mem_iUnion₂.2 ⟨cj, hcj_mem, ?_⟩), hpj1_e⟩
            simp only [hne_c, ↓reduceIte]
            exact psi_mono (Set.singleton_subset_iff.2 hpj_in) cj cj1 hpsi
        have hmem_p2 : kj1 + 1 = lj.dist + 2 → pj1 ∈ (p2 cj1).unionSet ej1 := by
          intro heq
          rcases hp2_eq cj1 hcj1_mem with ⟨_, hfull⟩ | ⟨hall, hform⟩
          · rw [hfull]; exact hpj1_e
          · rw [hform]
            refine ⟨?_, hpj1_e⟩
            rcases eq_or_lt_of_le (show kj + 1 ≤ lj.dist + 1 from hkj_le) with hkj_p1 | hkj_0
            · have hkj_eq : kj1 = kj + 1 := by omega
              have ⟨hne_c, hpsi⟩ := hstep_disp1 hkj_eq
              have hpj_in : pj ∈ (lj.IPlus cj).unionSet ej := hIP_j hkj_p1
              refine Or.inr (Set.mem_iUnion₂.2 ⟨cj, hcj_mem, ?_⟩)
              simp only [hne_c, ↓reduceIte]
              exact psi_mono (Set.singleton_subset_iff.2 hpj_in) cj cj1 hpsi
            · -- `kj + 1 = lj.dist`, `kj1 = kj + 2`: two turns `cj → c_mid → cj1`!
              have hkj2 : kj1 = kj + 2 := by omega
              have hkj2_lt : kj + 2 < π.links.length := by have := hepos_lt (j + 1) hj; omega
              let cm := (π.links[kj + 1]'(by omega)).dir
              have hcm_mem : cm ∈ C.dirs := (π.links[kj + 1]'(by omega)).dir_mem
              have hpj_in : pj ∈ (lj.I cj).unionSet ej := hI_j (by omega)
              let t₁ := (π.links[kj]'(hepos_lt j (by omega))).len - (epos j (by omega)).param
              let t₂ := (π.links[kj + 1]'(by omega)).len
              let t₃ := (epos (j + 1) hj).param
              have ht1 : 0 ≤ t₁ :=
                sub_nonneg.2 ((epos j (by omega)).param_le (hepos_lt j (by omega)))
              have ht2 : 0 ≤ t₂ := (π.links[kj + 1]'(by omega)).len_nonneg
              have ht3 : 0 ≤ t₃ := (epos (j + 1) hj).param_nonneg
              have hpj1_sum : pj1 = pj + t₁ • cj + t₂ • cm + t₃ • cj1 := by
                dsimp only [pj1, pj]
                rw [COrientedPath.evalPos_of_lt _ (hepos_lt (j + 1) hj),
                  COrientedPath.evalPos_of_lt _ (hepos_lt j (by omega)),
                  COrientedPath.vertex_eq_add_take, COrientedPath.vertex_eq_add_take]
                have htake : π.links.take kj1 = π.links.take kj ++
                    [π.links[kj]'(hepos_lt j (by omega)), π.links[kj + 1]'(by omega)] := by
                  have h1 : π.links.take (kj + 2) =
                      π.links.take (kj + 1) ++ [π.links[kj + 1]'(by omega)] := by
                    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
                  have h2 : π.links.take (kj + 1) =
                      π.links.take kj ++ [π.links[kj]'(hepos_lt j (by omega))] := by
                    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
                  rw [hkj2, h1, h2, List.append_assoc]; rfl
                change π.start + COrientedPath.linksDisplacement (π.links.take kj1) + t₃ • cj1 = _
                rw [htake, COrientedPath.linksDisplacement_append]
                simp only [COrientedPath.linksDisplacement_cons,
                  COrientedPath.linksDisplacement_nil, add_zero]
                change _ = π.start + COrientedPath.linksDisplacement (π.links.take kj) +
                  (epos j (by omega)).param • cj + t₁ • cj + t₂ • cm + t₃ • cj1
                dsimp only [t₁, t₂, cj, cm]
                simp only [sub_smul]; abel
              by_cases hcm_opp : cm = -cj
              · -- Lemma 4.1 case: `t₂ ≤ t₁` would strictly shorten `π`, impossible!
                have ht1_le_t2 : t₁ ≤ t₂ := by
                  by_contra hlt; push Not at hlt
                  have hgap : ∀ a : Fin m, (pos a).idx ≠ kj + 1 := by
                    intro a hidx
                    have hja : a.1 < j ∨ j ≤ a.1 := lt_or_ge a.1 j
                    rcases hja with hlt_a | hge_a
                    · have hle_a := hepos_mono (a.1 + 1) j (by omega) (by omega) (by omega)
                      have hpos_eq : epos (a.1 + 1) (by omega) = pos a := by
                        dsimp only [epos]; simp
                      rw [hpos_eq, COrientedPath.PathPos.le_iff] at hle_a
                      rcases hle_a with h1 | ⟨h1, _⟩ <;> omega
                    · have hle_a := hepos_mono (j + 1) (a.1 + 1) hj (by omega) (by omega)
                      have hpos_eq : epos (a.1 + 1) (by omega) = pos a := by
                        dsimp only [epos]; simp
                      rw [hpos_eq, COrientedPath.PathPos.le_iff] at hle_a
                      rcases hle_a with h1 | ⟨h1, _⟩ <;> omega
                  have ht2_all : ∀ a : Fin m, (pos a).idx = kj →
                      (π.links[kj + 1]'(by omega)).len ≤
                        (π.links[kj]'(by omega)).len - (pos a).param := by
                    intro a hidx
                    have ha_lt_j : a.1 < j := by
                      by_contra hge; push Not at hge
                      have hle_a := hepos_mono (j + 1) (a.1 + 1) hj (by omega) (by omega)
                      have hpos_eq : epos (a.1 + 1) (by omega) = pos a := by
                        dsimp only [epos]; simp
                      rw [hpos_eq, COrientedPath.PathPos.le_iff] at hle_a
                      rcases hle_a with h1 | ⟨h1, _⟩ <;> omega
                    have hle_a := hepos_mono (a.1 + 1) j (by omega) (by omega) (by omega)
                    have hpos_eq : epos (a.1 + 1) (by omega) = pos a := by
                      dsimp only [epos]; simp
                    rw [hpos_eq, COrientedPath.PathPos.le_iff] at hle_a
                    have hple : (pos a).param ≤ (epos j (by omega)).param := by
                      rcases hle_a with h1 | ⟨_, h2⟩
                      · omega
                      · exact h2
                    linarith
                  have ht2_le0 : (π.links[kj + 1]'(by omega)).len ≤
                      (π.links[kj]'(by omega)).len := by
                    linarith [(epos j (by omega)).param_nonneg]
                  obtain ⟨π', hs', he', hl', hvis'⟩ :=
                    exists_shorter_of_opp_turnback inst hm2 π pos hmono hmem hkj2_lt hcm_opp
                      hgap ht2_all ht2_le0
                  have hge := inst.minLinkDist_le_of_path hm2 π' (hs'.trans hstart)
                    (he'.symm ▸ hend) hvis'
                  omega
                -- Hence `t₁ ≤ t₂`: `pj1 ∈ ψ(I^+(e_j, -cj), -cj, cj1)`!
                have hne_cm_cj1 : cm ≠ cj1 := by
                  have := π.adj_ne (kj + 1) hkj2_lt
                  have hget : π.links[kj + 1 + 1]'hkj2_lt =
                      π.links[kj1]'(hepos_lt (j + 1) hj) := by congr 1; omega
                  rwa [hget] at this
                have hne_opp : -cj ≠ cj1 := by rwa [← hcm_opp]
                refine Or.inr (Set.mem_iUnion₂.2 ⟨-cj, C.neg_mem cj hcj_mem, ?_⟩)
                simp only [hne_opp, ↓reduceIte]
                have hpj_plus : pj ∈ (lj.IPlus (-cj)).unionSet ej :=
                  (hinv ⟨j, by omega⟩).lemma31 cj hcj_mem (-cj) (C.neg_mem cj hcj_mem)
                    (C.neg_ne_self_of_mem hcj_mem).symm hpj_in
                refine mem_psi_iff.2 ⟨pj, hpj_plus, t₂ - t₁, t₃, by linarith, ht3, ?_⟩
                rw [hpj1_sum, hcm_opp]; simp only [smul_neg, sub_smul]; abel
              · -- `cm ≠ -cj`: `pj + t₁ • cj + t₂ • cm ∈ Δ(I(cj), cj)`, and `IsAdjDir C cj cj1`!
                have hne_lj : (lj.I cj).list ≠ [] :=
                  (IntervalList.list_ne_nil_iff_nonempty (lj.I cj)).2 ⟨pj, hpj_in⟩
                have hadj : IsAdjDir C cj cj1 := hall cj hcj_mem hne_lj
                have hq_del : pj + t₁ • cj + t₂ • cm ∈ deltaRegion C ((lj.I cj).unionSet ej) cj :=
                  psi_subset_deltaRegion hcj_mem hcm_mem hcm_opp
                    (mem_psi_iff.2 ⟨pj, hpj_in, t₁, t₂, ht1, ht2, rfl⟩)
                refine Or.inl (Set.mem_iUnion₂.2 ⟨cj, hcj_mem, ?_⟩)
                rw [hpj1_sum]
                exact deltaRegion_add_ray_subset hcj_mem ((isAdjDir_iff C cj cj1).1 hadj) hq_del ht3
        -- Now match the 3 branches of `stepStageIM`:
        have hstep_unfold : lj1 =
            if C.dirList.any (fun c ↦ !(p0 c).list.isEmpty) then
              { dist := lj.dist, I := p0, IPlus := p1 }
            else if C.dirList.any (fun c ↦ !(p1 c).list.isEmpty) then
              { dist := lj.dist + 1, I := p1, IPlus := p2 }
            else
              { dist := lj.dist + 2, I := p2,
                IPlus := fun _ ↦ IntervalList.singleton (SubInterval.full ej1.len_nonneg) } := by
          rw [hrec_j, stepStageIM_eq]
          simp only [TimeM.ret_bind, p0, p1, p2]
          split_ifs <;> rfl
        rw [hstep_unfold]
        split_ifs with hany0 hany1
        · dsimp only; exact ⟨by omega, hmem_p0, hmem_p1⟩
        · have hnot0 : kj1 + 1 ≠ lj.dist := fun heq ↦ by
            have hne := (IntervalList.list_ne_nil_iff_nonempty (p0 cj1)).2 ⟨pj1, hmem_p0 heq⟩
            exact hany0 (List.any_eq_true.2 ⟨cj1, C.mem_dirList_iff.2 hcj1_mem, by
              simp [List.isEmpty_eq_false_iff.2 hne]⟩)
          dsimp only; exact ⟨by omega, hmem_p1, hmem_p2⟩
        · have hnot0 : kj1 + 1 ≠ lj.dist := fun heq ↦ by
            have hne := (IntervalList.list_ne_nil_iff_nonempty (p0 cj1)).2 ⟨pj1, hmem_p0 heq⟩
            exact hany0 (List.any_eq_true.2 ⟨cj1, C.mem_dirList_iff.2 hcj1_mem, by
              simp [List.isEmpty_eq_false_iff.2 hne]⟩)
          have hnot1 : kj1 + 1 ≠ lj.dist + 1 := fun heq ↦ by
            have hne := (IntervalList.list_ne_nil_iff_nonempty (p1 cj1)).2 ⟨pj1, hmem_p1 heq⟩
            exact hany1 (List.any_eq_true.2 ⟨cj1, C.mem_dirList_iff.2 hcj1_mem, by
              simp [List.isEmpty_eq_false_iff.2 hne]⟩)
          dsimp only; refine ⟨by omega, hmem_p2, fun _ ↦ ?_⟩
          simp only [IntervalList.singleton_unionSet, SubInterval.full_toSet]; exact hpj1_e
    have htrack_m := (htrack m le_rfl).1
    have hkm_le : (epos m le_rfl).idx + 1 ≤ π.links.length := hepos_lt m le_rfl
    change (layers ⟨m, by omega⟩).dist ≤ (epos m le_rfl).idx + 1 at htrack_m
    change π.links.length = inst.minLinkDist m hm2 at hlen
    dsimp only [layers] at hle_dist htrack_m
    omega

end Papers.arxiv_2302_06776
