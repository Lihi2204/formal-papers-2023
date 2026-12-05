module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03125.LinearTimeState

/-!
# Section 4 Main-Loop Step Specification (`W1`, `W0`, and Termination)

This module completes the single-step specification of `mainStepProg` (`main.tex:585-601`) for the
`W2`-empty cases (`W1` nonempty, `W0` nonempty, and termination) and combines them with
`mainStepProg_spec_w2` into `mainStepProg_spec`.

## Main results

* `Papers.arxiv_2303_03125.mainStepProg_spec_w1_w0`: main-loop step preservation, rank decrease,
  and potential drop when `W2` is empty (Section 4 Cases 2a–2c, 3a–3b, and 4).
* `Papers.arxiv_2303_03125.mainStepProg_spec`: unified single-step specification of
  `mainStepProg`.
-/

public section

namespace Papers.arxiv_2303_03125

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization SimpleGraph
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-- One step of `mainStepProg` when `W2` is empty (`st.q2 = []`, Section 4 Cases 2–4):
preserves `LoopState`, establishes `MainStepExpandSafe`, strictly decreases `st.rank`, and drops
`st.pot` by at least `memoryCost (mainStepProg (c, active)) s`. -/
theorem mainStepProg_spec_w1_w0 {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} {active : ℕ} {s : Memory.State}
    (st : LoopState inp c a active s) (hact : active ≠ 0) (hq2 : st.q2 = []) :
    let active' := (Memory.spec 0).clientResult s (mainStepProg (c, active))
    let s' := (Memory.spec 0).clientState s (mainStepProg (c, active))
    MainStepExpandSafe c s ∧
    ∃ st' : LoopState inp c a active' s',
      st'.rank < st.rank ∧
      memoryCost (mainStepProg (c, active)) s + st'.pot ≤ st.pot := by
  have hn := st.static_inv.n_eq
  have hm := st.static_inv.m_eq
  have hact1 : active = 1 := by have := st.active_le; omega
  have hjoined_le : st.pt.joined.length ≤ n := st.joined_length_le
  have hw2t_lt : s.mem (w2TailAddr c) < n := by have := st.w2t_eq; omega
  have hw2h_lt : s.mem (w2HeadAddr c) < n := by have := st.w2h_le; omega
  have hw1t_lt : s.mem (w1TailAddr c) < n := by have := st.w1t_le; omega
  have hw1h_lt : s.mem (w1HeadAddr c) < n := by have := st.w1h_le; omega
  have hw0t_lt : s.mem (w0TopAddr c) < n := by have := st.w0t_le; omega
  -- `W2` is empty (`¬(w2h < w2t ∧ w2h < c.n)`).
  have hcond1_neg : ¬(s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n) :=
    by have := st.q2_len; rw [hq2, List.length_nil] at this; have := st.w2h_le; omega
  have hW2_empty : W2 G st.pt.curTree = ∅ := st.W2_empty_of_q2_nil hq2
  cases hq1 : st.q1 with
  | cons u q1' =>
    -- Case 2: `W2` empty, `W1` nonempty.
    have hcond2 : s.mem (w1HeadAddr c) < s.mem (w1TailAddr c) ∧ s.mem (w1HeadAddr c) < c.n := by
      have := st.q1_len; rw [hq1, List.length_cons] at this; have := st.w1h_le; omega
    have hu_read : s.mem (w1ArrAddr c (s.mem (w1HeadAddr c))) = u.1 := by
      have := st.q1_arr 0 (by rw [hq1]; simp)
      simpa [hq1] using this
    have hu_in_T : u ∈ st.pt.curTree.verts := by
      have hmem : u ∈ st.q0 ++ st.q1 ++ st.q2 := by simp [hq1]
      exact (st.pt.joined_mem u).mp (st.sublist_joined.subset hmem)
    let s1 : Memory.State := ⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
      s.frontier⟩
    obtain ⟨hs1, hd1, hpres1⟩ := single_ptr_update_preserves st.static_inv st.dyn_inv
      (ptr := w1HeadAddr c) (val := s.mem (w1HeadAddr c) + 1)
      (by simp only [headerAddr_offsets]; omega) (by simp only [headerAddr_offsets]; omega)
    have hdeg_s1 : s1.mem (uDegAddr c u.1) = (outsideNeighbors G st.pt.curTree u).ncard := by
      rw [hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
      exact st.dyn_inv.uDeg_eq_outsideNeighbors u
    have hu_lt_c : u.1 < c.n := by omega
    have hw2h_s1 : s1.mem (w2HeadAddr c) = s.mem (w2HeadAddr c) :=
      Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
    have hw2t_s1 : s1.mem (w2TailAddr c) = s.mem (w2TailAddr c) :=
      Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
    have hw1h_s1 : s1.mem (w1HeadAddr c) = s.mem (w1HeadAddr c) + 1 :=
      Function.update_self _ _ _
    have hw1t_s1 : s1.mem (w1TailAddr c) = s.mem (w1TailAddr c) :=
      Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
    have hw0t_s1 : s1.mem (w0TopAddr c) = s.mem (w0TopAddr c) :=
      Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
    by_cases hdeg1 : s1.mem (uDegAddr c u.1) = 1
    · -- `deg = 1`: inspect unique outside neighbor `v`.
      have hh_lt : s1.mem (uHeadAddr c u.1) < 2 * c.m := by
        rw [hd1.uHead_lt_iff_pos_uDeg u, hdeg1]; decide
      obtain ⟨Lu, hLuD, _, hLuMem, _⟩ := hd1.u_lists u
      cases Lu with
      | nil => rw [hLuD] at hh_lt; exact (Nat.lt_irrefl _ hh_lt).elim
      | cons h0 hs_rest =>
        have hh0_eq : s1.mem (uHeadAddr c u.1) = h0.1 := hLuD.1
        obtain ⟨h0_own, h0_notT⟩ := (hLuMem h0).mp List.mem_cons_self
        let v : Fin n := heTargetSpec inp ⟨h0.1, by omega⟩
        have hv_read : s1.mem (heTargetAddr c (s1.mem (uHeadAddr c u.1))) = v.1 := by
          rw [hh0_eq]; exact (hs1.he_spec ⟨h0.1, by omega⟩).2.1
        have hv_lt_c : v.1 < c.n := by omega
        have hv_adj : G.Adj u v := (adj_iff_existsUnique_he inp u v).mpr
          ⟨⟨h0.1, by omega⟩, ⟨h0_own, rfl⟩, fun h' ⟨ho', ht'⟩ ↦
            heTargetSpec_injOn_owner inp ho' h0_own ht'⟩
        have hv_out : v ∈ outsideNeighbors G st.pt.curTree u := ⟨h0_notT, hv_adj⟩
        have hout_eq : outsideNeighbors G st.pt.curTree u = {v} := by
          have hsub : {v} ⊆ outsideNeighbors G st.pt.curTree u :=
            Set.singleton_subset_iff.mpr hv_out
          exact (Set.eq_of_subset_of_ncard_le hsub (by rw [← hdeg_s1, hdeg1, Set.ncard_singleton])
            (Set.toFinite _)).symm
        have hdv_eq : s1.mem (uDegAddr c v.1) =
            {w : Fin n | w ∉ st.pt.curTree.verts ∧ G.Adj v w}.ncard :=
          hd1.uDeg_eq_ncard v
        by_cases hdv : s1.mem (uDegAddr c v.1) ≤ 1
        · -- Case 2a: `dv ≤ 1`, defer `u` from `W1` to `W0`.
          obtain ⟨hsafe, hres_eq, hst_eq, hcost⟩ :=
            mainStepProg_eval_w1_defer (active := active) hcond1_neg hcond2 hu_read hu_lt_c
              hdeg1 hh_lt hv_read hv_lt_c hdv (by omega)
          let s' := (Memory.spec 0).clientState s (mainStepProg (c, active))
          let t0 := s.mem (w0TopAddr c)
          have ht0_lt : t0 < c.n := by omega
          have hs'_eq : ∀ a : ℕ, s'.mem a =
              if a = w0TopAddr c then t0 + 1
              else if a = w0ArrAddr c t0 then u.1
              else if a = w1HeadAddr c then s.mem (w1HeadAddr c) + 1
              else s.mem a := fun a ↦ by
            dsimp only [s', t0]; rw [hst_eq]; simp only [Function.update_apply]
          have hw2h' : s'.mem (w2HeadAddr c) = s.mem (w2HeadAddr c) := by
            rw [hs'_eq]; simp only [headerAddr_offsets, vertexAddr_offsets]
            repeat (rw [ite_eq_right (by omega)])
          have hw2t' : s'.mem (w2TailAddr c) = s.mem (w2TailAddr c) := by
            rw [hs'_eq]; simp only [headerAddr_offsets, vertexAddr_offsets]
            repeat (rw [ite_eq_right (by omega)])
          have hw1h' : s'.mem (w1HeadAddr c) = s.mem (w1HeadAddr c) + 1 := by
            rw [hs'_eq]; simp only [headerAddr_offsets, vertexAddr_offsets]
            repeat (rw [ite_eq_right (by omega)])
            rw [ite_true]
          have hw1t' : s'.mem (w1TailAddr c) = s.mem (w1TailAddr c) := by
            rw [hs'_eq]; simp only [headerAddr_offsets, vertexAddr_offsets]
            repeat (rw [ite_eq_right (by omega)])
          have hw0t' : s'.mem (w0TopAddr c) = s.mem (w0TopAddr c) + 1 := by
            rw [hs'_eq, ite_eq_left rfl]
          have hpres_par : ∀ x : Fin n, s'.mem (parentAddr c x.1) = s.mem (parentAddr c x.1) :=
            fun x ↦ by
              rw [hs'_eq]; simp only [headerAddr_offsets, vertexAddr_offsets]
              repeat (rw [ite_eq_right (by omega)])
          have hlist_eq : (st.q0 ++ [u]) ++ q1' ++ [] = st.q0 ++ st.q1 ++ st.q2 := by
            rw [hq2, hq1]; simp [List.append_assoc]
          let st' : LoopState inp c a 1 s' :=
            { pt := st.pt
              q2 := []
              q1 := q1'
              q0 := st.q0 ++ [u]
              active_le := le_rfl
              static_inv := st.static_inv.congr_immutable fun a ha ↦ by
                rw [hs'_eq a]
                simp only [headerAddr_offsets, vertexAddr_offsets, immutableAddr_iff] at ha ⊢
                rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;>
                  repeat (rw [ite_eq_right (by omega)])
              dyn_inv := st.dyn_inv.congr_u fun a ha ↦ by
                rw [hs'_eq a]
                simp only [headerAddr_offsets, vertexAddr_offsets, halfEdgeAddr_offsets,
                  scratchSize_eq_add] at ha ⊢
                rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> repeat (rw [ite_eq_right (by omega)])
              parent_lt := fun x hx ↦ by rw [hpres_par]; exact st.parent_lt x hx
              parent_mem := fun x hx h ↦ by
                have heq : (⟨s'.mem (parentAddr c x.1), h⟩ : Fin n) =
                    ⟨s.mem (parentAddr c x.1), st.parent_lt x hx⟩ := Fin.ext (hpres_par x)
                rw [heq]; exact st.parent_mem x hx _
              parent_adj := fun x y ↦ by rw [hpres_par, hpres_par]; exact st.parent_adj x y
              w2t_eq := by rw [hw2t']; exact st.w2t_eq
              w2h_le := by rw [hw2h', hw2t']; exact st.w2h_le
              w1t_le := by rw [hw1t', hw2h']; exact st.w1t_le
              w1h_le := by rw [hw1h', hw1t']; omega
              w0t_le := by rw [hw0t', hw1h']; have := st.w0t_le; omega
              q2_len := by rw [hw2t', hw2h']; have := st.q2_len; rw [hq2] at this; exact this
              q2_arr := fun i hi ↦ by simp at hi
              q1_len := by
                rw [hw1t', hw1h']
                have := st.q1_len; rw [hq1, List.length_cons] at this; omega
              q1_arr := fun i hi ↦ by
                rw [hw1h']
                have hi_lt : s.mem (w1HeadAddr c) + 1 + i < c.n := by
                  have := st.q1_len; rw [hq1, List.length_cons] at this; omega
                have hpres_w1 : s'.mem (w1ArrAddr c (s.mem (w1HeadAddr c) + 1 + i)) =
                    s.mem (w1ArrAddr c (s.mem (w1HeadAddr c) + 1 + i)) := by
                  rw [hs'_eq]
                  let j := s.mem (w1HeadAddr c) + 1 + i
                  have hj : j < c.n := hi_lt
                  change (if w1ArrAddr c j = w0TopAddr c then t0 + 1
                    else if w1ArrAddr c j = w0ArrAddr c t0 then u.1
                    else if w1ArrAddr c j = w1HeadAddr c then s.mem (w1HeadAddr c) + 1
                    else s.mem (w1ArrAddr c j)) = s.mem (w1ArrAddr c j)
                  simp only [headerAddr_offsets, vertexAddr_offsets]
                  repeat (rw [ite_eq_right (by omega)])
                rw [hpres_w1]
                have hidx : s.mem (w1HeadAddr c) + 1 + i = s.mem (w1HeadAddr c) + (i + 1) := by
                  omega
                rw [hidx, st.q1_arr (i + 1) (by rw [hq1, List.length_cons]; omega)]
                simp [hq1]
              q0_len := by rw [hw0t']; have := st.q0_len; simp; omega
              q0_arr := fun i hi ↦ by
                rw [hs'_eq]
                simp only [List.length_append, List.length_singleton] at hi
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
                · have hne : i ≠ t0 := by dsimp only [t0]; have := st.q0_len; omega
                  have hval : (if w0ArrAddr c i = w0TopAddr c then t0 + 1
                    else if w0ArrAddr c i = w0ArrAddr c t0 then u.1
                    else if w0ArrAddr c i = w1HeadAddr c then s.mem (w1HeadAddr c) + 1
                    else s.mem (w0ArrAddr c i)) = s.mem (w0ArrAddr c i) := by
                    simp only [headerAddr_offsets, vertexAddr_offsets]
                    repeat (rw [ite_eq_right (by omega)])
                  rw [hval, st.q0_arr i hlt, List.getElem_append_left hlt]
                · have heq' : i = t0 := by dsimp only [t0]; have := st.q0_len; omega
                  have hval : (if w0ArrAddr c i = w0TopAddr c then t0 + 1
                    else if w0ArrAddr c i = w0ArrAddr c t0 then u.1
                    else if w0ArrAddr c i = w1HeadAddr c then s.mem (w1HeadAddr c) + 1
                    else s.mem (w0ArrAddr c i)) = u.1 := by
                    rw [heq']
                    simp only [headerAddr_offsets, vertexAddr_offsets]
                    rw [ite_eq_right (by omega), ite_true]
                  rw [hval]
                  simp [heq]
              sublist_joined := by rw [hlist_eq]; exact st.sublist_joined
              covered := fun x hx hpos ↦ by rw [hlist_eq]; exact st.covered x hx hpos
              q1_deg := fun x hx ↦ st.q1_deg x (by rw [hq1]; exact List.mem_cons_of_mem _ hx)
              q0_spec := fun x hx ↦ by
                rcases List.mem_append.mp hx with h0 | hu'
                · exact st.q0_spec x h0
                · rw [List.mem_singleton.mp hu']
                  refine ⟨by omega, fun v' hv' ↦ ?_⟩
                  rw [hout_eq, Set.mem_singleton_iff] at hv'
                  subst hv'
                  omega
              inactive_empty := fun h ↦ absurd h (by decide) }
          refine ⟨hsafe, ?_⟩
          rw [hres_eq]
          exact ⟨st', st.rank_lt_and_pot_le_of_same_joined st' rfl
            (by dsimp only [st']; rw [hq2, hq1]; simp; omega)
            (by dsimp only [st']; rw [hq2, hq1]; simp; omega)⟩
        · -- Case 2b: `dv ≥ 2`, expand `u ∈ W1(T)`!
          have hw2t_exp : s1.mem (w2TailAddr c) +
              {x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x}.ncard ≤ n := by
            rw [hw2t_s1]; exact st.hw2t_expand u
          obtain ⟨hexp_term, hs_end, hd_end,
            ⟨nv, hnv_nd, hnv_mem, hnv_tail, hnv_arr, hnv_old, hnv_cost⟩,
            hinT_end, hoth_end, hw2h_end, hw1h_end, hw1t_end, hw0t_end, hw1a_end, hw0a_end⟩ :=
            expandProg_spec hs1 hd1 u hu_in_T hw2t_exp
          obtain ⟨hsafe, hres_eq, hst_eq, hcost_eq⟩ :=
            mainStepProg_eval_w1_expand (active := active) hcond1_neg hcond2 hu_read hu_lt_c
              hdeg1 hh_lt hv_read hv_lt_c hdv hexp_term
          have hcost : memoryCost (mainStepProg (c, active)) s ≤
              11 + 8 * nv.length + 13 * degSum G nv := by
            rw [hcost_eq]
            change 10 + memoryCost (expandProg (c, u.1)) s1 ≤ _
            change memoryCost (expandProg (c, u.1)) s1 ≤ _ at hnv_cost
            rw [map_cost_sum_eq] at hnv_cost
            omega
          have hu_W1 : u ∈ W1 G st.pt.curTree := by
            refine ⟨hu_in_T, by omega, v, hv_out, ?_⟩
            rw [outsideNeighbors_expand_singleton hu_in_T hout_eq]; omega
          let pt' := st.pt.extend u hu_in_T nv hnv_nd hnv_mem
            ⟨fun h2ne ↦ by rw [hW2_empty] at h2ne; exact (Set.not_nonempty_empty h2ne).elim,
             fun _ _ ↦ hu_W1,
             fun _ h1e ↦ (h1e ▸ hu_W1).elim⟩
          have hcur_eq : pt'.curTree = expandSubgraph G st.pt.curTree u :=
            st.pt.curTree_extend ..
          have hverts_eq : pt'.curTree.verts =
              st.pt.curTree.verts ∪ {x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x} := by
            rw [hcur_eq, verts_expandSubgraph G hu_in_T]; rfl
          have hpar := parent_inv_after_expand hu_in_T st.parent_lt st.parent_mem st.parent_adj
            (fun x hx ↦ (hinT_end x hx).2)
            (fun x hx ↦ (hoth_end x hx).2.trans
              (hpres1 _ (by simp only [vertexAddr_offsets]; omega)))
          have hw2_eq : s.mem (w2HeadAddr c) = s.mem (w2TailAddr c) := by
            have := st.q2_len; rw [hq2, List.length_nil] at this; have := st.w2h_le; omega
          let s' := (Memory.spec 0).clientState s (mainStepProg (c, active))
          have hs'_def : s' = (Memory.spec 0).clientState s1 (expandProg (c, u.1)) := hst_eq
          let st' : LoopState inp c a 1 s' :=
            { pt := pt'
              q2 := nv
              q1 := q1'
              q0 := st.q0
              active_le := le_rfl
              static_inv := hs'_def ▸ hs_end
              dyn_inv := by rw [hs'_def, hverts_eq]; exact hd_end
              parent_lt := by rw [hs'_def, hcur_eq]; exact hpar.1
              parent_mem := by rw [hs'_def, hcur_eq]; exact hpar.2.1
              parent_adj := by rw [hs'_def, hcur_eq]; exact hpar.2.2
              w2t_eq := by
                rw [hs'_def, hnv_tail, hw2t_s1]
                change s.mem (w2TailAddr c) + nv.length + 1 = (st.pt.joined ++ nv).length
                rw [List.length_append]; have := st.w2t_eq; omega
              w2h_le := by rw [hs'_def, hw2h_end, hw2h_s1, hnv_tail, hw2t_s1]; omega
              w1t_le := by rw [hs'_def, hw1t_end, hw1t_s1, hw2h_end, hw2h_s1]; exact st.w1t_le
              w1h_le := by rw [hs'_def, hw1h_end, hw1h_s1, hw1t_end, hw1t_s1]; omega
              w0t_le := by
                rw [hs'_def, hw0t_end, hw0t_s1, hw1h_end, hw1h_s1]; have := st.w0t_le; omega
              q2_len := by rw [hs'_def, hnv_tail, hw2t_s1, hw2h_end, hw2h_s1]; omega
              q2_arr := fun i hi ↦ by
                rw [hs'_def, hw2h_end, hw2h_s1, hw2_eq, ← hw2t_s1]
                exact hnv_arr i hi
              q1_len := by
                rw [hs'_def, hw1t_end, hw1t_s1, hw1h_end, hw1h_s1]
                have := st.q1_len; rw [hq1, List.length_cons] at this; omega
              q1_arr := fun i hi ↦ by
                rw [hs'_def, hw1h_end, hw1h_s1, hw1a_end _ (by
                  have := st.q1_len; rw [hq1, List.length_cons] at this; omega),
                  hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
                have hidx : s.mem (w1HeadAddr c) + 1 + i = s.mem (w1HeadAddr c) + (i + 1) := by
                  omega
                rw [hidx, st.q1_arr (i + 1) (by rw [hq1, List.length_cons]; omega)]
                simp [hq1]
              q0_len := by rw [hs'_def, hw0t_end, hw0t_s1]; exact st.q0_len
              q0_arr := fun i hi ↦ by
                rw [hs'_def, hw0a_end _ (by have := st.q0_len; omega),
                  hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
                exact st.q0_arr i hi
              sublist_joined := by
                change (st.q0 ++ q1' ++ nv).Sublist (st.pt.joined ++ nv)
                have hsub1 : (st.q0 ++ q1').Sublist (st.q0 ++ st.q1 ++ st.q2) := by
                  rw [hq2, hq1, List.append_nil]
                  exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self u q1')
                exact (hsub1.trans st.sublist_joined).append (List.Sublist.refl nv)
              covered := fun x hx hpos ↦ by
                rw [hverts_eq] at hx
                rcases hx with hxT | hxnew
                · by_cases hxu : x = u
                  · subst hxu
                    exfalso
                    obtain ⟨y, hy_not, hadj⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
                    exact hy_not (by
                      rw [hverts_eq]
                      by_cases hyT : y ∈ st.pt.curTree.verts
                      · exact Or.inl hyT
                      · exact Or.inr ⟨hyT, hadj⟩)
                  · have hsub : outsideNeighbors G pt'.curTree x ⊆
                        outsideNeighbors G st.pt.curTree x := fun y hy ↦
                      ⟨fun hyT ↦ hy.1 (by rw [hverts_eq]; exact Or.inl hyT), hy.2⟩
                    have hpos0 : 0 < (outsideNeighbors G st.pt.curTree x).ncard :=
                      lt_of_lt_of_le hpos (Set.ncard_le_ncard hsub (Set.toFinite _))
                    have hmem := st.covered x hxT hpos0
                    rw [hq2, hq1] at hmem
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
                    rcases hmem with h0 | rfl | h1
                    · exact Or.inl (Or.inl h0)
                    · exact (hxu rfl).elim
                    · exact Or.inl (Or.inr h1)
                · exact List.mem_append_right _ ((hnv_mem x).mpr hxnew)
              q1_deg := fun x hx ↦ by
                have hsub : outsideNeighbors G pt'.curTree x ⊆
                    outsideNeighbors G st.pt.curTree x :=
                  fun y hy ↦ ⟨fun hyT ↦ hy.1 (by rw [hverts_eq]; exact Or.inl hyT), hy.2⟩
                exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
                  (st.q1_deg x (by rw [hq1]; exact List.mem_cons_of_mem _ hx))
              q0_spec := fun x hx ↦ by
                have hsub : outsideNeighbors G pt'.curTree x ⊆
                    outsideNeighbors G st.pt.curTree x :=
                  fun y hy ↦ ⟨fun hyT ↦ hy.1 (by rw [hverts_eq]; exact Or.inl hyT), hy.2⟩
                refine ⟨(Set.ncard_le_ncard hsub (Set.toFinite _)).trans (st.q0_spec x hx).1,
                  fun w hw ↦ ?_⟩
                have hsub2 : {z : Fin n | z ∉ pt'.curTree.verts ∧ G.Adj w z} ⊆
                    {z : Fin n | z ∉ st.pt.curTree.verts ∧ G.Adj w z} :=
                  fun z hz ↦ ⟨fun hzT ↦ hz.1 (by rw [hverts_eq]; exact Or.inl hzT), hz.2⟩
                exact (Set.ncard_le_ncard hsub2 (Set.toFinite _)).trans
                  ((st.q0_spec x hx).2 w (hsub hw))
              inactive_empty := fun h ↦ absurd h (by decide) }
          refine ⟨hsafe, ?_⟩
          rw [hres_eq]
          exact ⟨st', st.rank_lt_and_pot_le_of_extend st' rfl
            (by dsimp only [st']; rw [hq2, hq1]; simp; omega)
            (by dsimp only [st']; rw [hq2, hq1]; simp; omega)⟩
    · -- Case 2c: `deg ≠ 1` (since `u ∈ q1`, `deg ≤ 1`, so `deg = 0`), skip `u`.
      have hdeg_le1 : (outsideNeighbors G st.pt.curTree u).ncard ≤ 1 :=
        st.q1_deg u (by rw [hq1]; exact List.mem_cons_self)
      have hdeg0 : (outsideNeighbors G st.pt.curTree u).ncard = 0 := by omega
      obtain ⟨hsafe, hres_eq, hst_eq, hcost⟩ :=
        mainStepProg_eval_w1_skip (active := active) hcond1_neg hcond2 hu_read hu_lt_c hdeg1
      let s' := (Memory.spec 0).clientState s (mainStepProg (c, active))
      have hs'_def : s' = s1 := hst_eq
      let st' : LoopState inp c a 1 s' :=
        { pt := st.pt
          q2 := []
          q1 := q1'
          q0 := st.q0
          active_le := le_rfl
          static_inv := hs'_def ▸ hs1
          dyn_inv := hs'_def ▸ hd1
          parent_lt := fun x hx ↦ by
            rw [hs'_def, hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
            exact st.parent_lt x hx
          parent_mem := fun x hx h ↦ by
            have heq : (⟨s'.mem (parentAddr c x.1), h⟩ : Fin n) =
                ⟨s.mem (parentAddr c x.1), st.parent_lt x hx⟩ :=
              Fin.ext (by
                dsimp only
                rw [hs'_def, hpres1 _ (by simp only [vertexAddr_offsets]; omega)])
            rw [heq]; exact st.parent_mem x hx _
          parent_adj := fun x y ↦ by
            rw [hs'_def, hpres1 _ (by simp only [vertexAddr_offsets]; omega),
              hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
            exact st.parent_adj x y
          w2t_eq := by rw [hs'_def, hw2t_s1]; exact st.w2t_eq
          w2h_le := by rw [hs'_def, hw2h_s1, hw2t_s1]; exact st.w2h_le
          w1t_le := by rw [hs'_def, hw1t_s1, hw2h_s1]; exact st.w1t_le
          w1h_le := by rw [hs'_def, hw1h_s1, hw1t_s1]; omega
          w0t_le := by rw [hs'_def, hw0t_s1, hw1h_s1]; have := st.w0t_le; omega
          q2_len := by
            rw [hs'_def, hw2t_s1, hw2h_s1]; have := st.q2_len; rw [hq2] at this; exact this
          q2_arr := fun i hi ↦ by simp at hi
          q1_len := by
            rw [hs'_def, hw1t_s1, hw1h_s1]
            have := st.q1_len; rw [hq1, List.length_cons] at this; omega
          q1_arr := fun i hi ↦ by
            rw [hs'_def, hw1h_s1, hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
            have hidx : s.mem (w1HeadAddr c) + 1 + i = s.mem (w1HeadAddr c) + (i + 1) := by omega
            rw [hidx, st.q1_arr (i + 1) (by rw [hq1, List.length_cons]; omega)]
            simp [hq1]
          q0_len := by rw [hs'_def, hw0t_s1]; exact st.q0_len
          q0_arr := fun i hi ↦ by
            rw [hs'_def, hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
            exact st.q0_arr i hi
          sublist_joined := by
            have hsub1 : (st.q0 ++ q1' ++ []).Sublist (st.q0 ++ st.q1 ++ st.q2) := by
              rw [hq2, hq1, List.append_nil, List.append_nil]
              exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self u q1')
            exact hsub1.trans st.sublist_joined
          covered := fun x hx hpos ↦ by
            have hmem := st.covered x hx hpos
            rw [hq2, hq1] at hmem
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
            rcases hmem with h0 | rfl | h1
            · exact Or.inl h0
            · omega
            · exact Or.inr h1
          q1_deg := fun x hx ↦ st.q1_deg x (by rw [hq1]; exact List.mem_cons_of_mem _ hx)
          q0_spec := st.q0_spec
          inactive_empty := fun h ↦ absurd h (by decide) }
      refine ⟨hsafe, ?_⟩
      rw [hres_eq]
      exact ⟨st', st.rank_lt_and_pot_le_of_same_joined st' rfl
        (by dsimp only [st']; rw [hq2, hq1]; simp; omega)
        (by dsimp only [st']; rw [hq2, hq1]; simp; omega)⟩
  | nil =>
    -- Both `W2` and `W1` are empty.
    have hcond2_neg : ¬(s.mem (w1HeadAddr c) < s.mem (w1TailAddr c) ∧ s.mem (w1HeadAddr c) < c.n) :=
      by have := st.q1_len; rw [hq1, List.length_nil] at this; have := st.w1h_le; omega
    have hW1_empty : W1 G st.pt.curTree = ∅ := st.W1_empty_of_q2_q1_nil hq2 hq1
    rcases List.eq_nil_or_concat st.q0 with hq0 | ⟨q0', u, hq0⟩
    · -- Case 4: `W2`, `W1`, `W0` all empty → terminate (`active' = 0`).
      have hcond3_neg : ¬(0 < s.mem (w0TopAddr c) ∧ s.mem (w0TopAddr c) ≤ c.n) := by
        have := st.q0_len; rw [hq0, List.length_nil] at this; omega
      obtain ⟨hsafe, hres_eq, hst_eq, hcost⟩ :=
        mainStepProg_eval_done (active := active) hcond1_neg hcond2_neg hcond3_neg
      let s' := (Memory.spec 0).clientState s (mainStepProg (c, active))
      have hs'_def : s' = s := hst_eq
      let st' : LoopState inp c a 0 s' :=
        { pt := st.pt
          q2 := []
          q1 := []
          q0 := []
          active_le := Nat.zero_le 1
          static_inv := by rw [hs'_def]; exact st.static_inv
          dyn_inv := by rw [hs'_def]; exact st.dyn_inv
          parent_lt := fun x hx ↦ by rw [hs'_def]; exact st.parent_lt x hx
          parent_mem := fun x hx h ↦ by
            have heq : (⟨s'.mem (parentAddr c x.1), h⟩ : Fin n) =
                ⟨s.mem (parentAddr c x.1), st.parent_lt x hx⟩ :=
              Fin.ext (by dsimp only; rw [hs'_def])
            rw [heq]; exact st.parent_mem x hx _
          parent_adj := fun x y ↦ by rw [hs'_def]; exact st.parent_adj x y
          w2t_eq := by rw [hs'_def]; exact st.w2t_eq
          w2h_le := by rw [hs'_def]; exact st.w2h_le
          w1t_le := by rw [hs'_def]; exact st.w1t_le
          w1h_le := by rw [hs'_def]; exact st.w1h_le
          w0t_le := by rw [hs'_def]; exact st.w0t_le
          q2_len := by rw [hs'_def]; exact hq2 ▸ st.q2_len
          q2_arr := fun i hi ↦ by simp at hi
          q1_len := by rw [hs'_def]; exact hq1 ▸ st.q1_len
          q1_arr := fun i hi ↦ by simp at hi
          q0_len := by rw [hs'_def]; exact hq0 ▸ st.q0_len
          q0_arr := fun i hi ↦ by simp at hi
          sublist_joined := by simp
          covered := fun x hx hpos ↦ by
            have := st.covered x hx hpos; simp [hq2, hq1, hq0] at this
          q1_deg := fun x hx ↦ by simp at hx
          q0_spec := fun x hx ↦ by simp at hx
          inactive_empty := fun _ ↦ ⟨rfl, rfl, rfl⟩ }
      refine ⟨hsafe, ?_⟩
      rw [hres_eq]
      exact ⟨st', st.rank_lt_and_pot_le_of_same_joined st' rfl
        (by dsimp only [st']; rw [hq2, hq1, hq0]; simp; omega)
        (by dsimp only [st']; rw [hq2, hq1, hq0]; simp; omega)⟩
    · -- Case 3: `W0` nonempty (`q0 = q0' ++ [u]`), pop `u` from top of `W0` and call `expandProg`.
      rw [List.concat_eq_append] at hq0
      have hcond3 : 0 < s.mem (w0TopAddr c) ∧ s.mem (w0TopAddr c) ≤ c.n := by
        have := st.q0_len; rw [hq0, List.length_append, List.length_singleton] at this; omega
      let s1 : Memory.State := ⟨Function.update s.mem (w0TopAddr c) (s.mem (w0TopAddr c) - 1),
        s.frontier⟩
      obtain ⟨hs1, hd1, hpres1⟩ := single_ptr_update_preserves st.static_inv st.dyn_inv
        (ptr := w0TopAddr c) (val := s.mem (w0TopAddr c) - 1)
        (by simp only [headerAddr_offsets]; omega) (by simp only [headerAddr_offsets]; omega)
      have hu_read : s1.mem (w0ArrAddr c (s.mem (w0TopAddr c) - 1)) = u.1 := by
        rw [hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
        have hidx : s.mem (w0TopAddr c) - 1 = q0'.length := by
          have := st.q0_len; rw [hq0, List.length_append, List.length_singleton] at this; omega
        have hget := st.q0_arr (s.mem (w0TopAddr c) - 1) (by
          rw [hq0, List.length_append, List.length_singleton]; omega)
        rw [hget]
        simp [hq0, hidx]
      have hu_lt_c : u.1 < c.n := by omega
      have hu_in_T : u ∈ st.pt.curTree.verts := by
        have hmem : u ∈ st.q0 ++ st.q1 ++ st.q2 := by simp [hq0]
        exact (st.pt.joined_mem u).mp (st.sublist_joined.subset hmem)
      have hw2h_s1 : s1.mem (w2HeadAddr c) = s.mem (w2HeadAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      have hw2t_s1 : s1.mem (w2TailAddr c) = s.mem (w2TailAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      have hw1h_s1 : s1.mem (w1HeadAddr c) = s.mem (w1HeadAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      have hw1t_s1 : s1.mem (w1TailAddr c) = s.mem (w1TailAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      have hw0t_s1 : s1.mem (w0TopAddr c) = s.mem (w0TopAddr c) - 1 :=
        Function.update_self _ _ _
      have hw2t_exp : s1.mem (w2TailAddr c) +
          {x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x}.ncard ≤ n := by
        rw [hw2t_s1]; exact st.hw2t_expand u
      obtain ⟨hexp_term, hs_end, hd_end,
        ⟨nv, hnv_nd, hnv_mem, hnv_tail, hnv_arr, hnv_old, hnv_cost⟩,
        hinT_end, hoth_end, hw2h_end, hw1h_end, hw1t_end, hw0t_end, hw1a_end, hw0a_end⟩ :=
        expandProg_spec hs1 hd1 u hu_in_T hw2t_exp
      obtain ⟨hsafe, hres_eq, hst_eq, hcost_eq⟩ :=
        mainStepProg_eval_w0 (active := active) hcond1_neg hcond2_neg hcond3 hu_read hu_lt_c
          hexp_term
      have hcost : memoryCost (mainStepProg (c, active)) s ≤
          8 + 8 * nv.length + 13 * degSum G nv := by
        rw [hcost_eq]
        change 7 + memoryCost (expandProg (c, u.1)) s1 ≤ _
        change memoryCost (expandProg (c, u.1)) s1 ≤ _ at hnv_cost
        rw [map_cost_sum_eq] at hnv_cost
        omega
      have hw2_eq : s.mem (w2HeadAddr c) = s.mem (w2TailAddr c) := by
        have := st.q2_len; rw [hq2, List.length_nil] at this; have := st.w2h_le; omega
      let s' := (Memory.spec 0).clientState s (mainStepProg (c, active))
      have hs'_def : s' = (Memory.spec 0).clientState s1 (expandProg (c, u.1)) := hst_eq
      -- Subcase split: `outsideNeighbors G T u` is empty (skip `u`, `pt` unchanged) or
      -- singleton (`u ∈ W0(T)`, extend `pt`).
      by_cases hnv_nil : nv = []
      · -- Case 3a: `nv = []` (`|V_T(u)| = 0`), `expandProg` was a no-op, `pt` stays unchanged!
        have hout_empty : {x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x} = ∅ := by
          ext x; rw [← hnv_mem, hnv_nil]; simp
        have hdeg0 : (outsideNeighbors G st.pt.curTree u).ncard = 0 := by
          change ({x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x} : Set (Fin n)).ncard = 0
          rw [hout_empty, Set.ncard_empty]
        have hpres_par : ∀ x : Fin n, s'.mem (parentAddr c x.1) = s.mem (parentAddr c x.1) :=
          fun x ↦ by
            rw [hs'_def, (hoth_end x (by rw [hout_empty]; simp)).2,
              hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
        let st' : LoopState inp c a 1 s' :=
          { pt := st.pt
            q2 := []
            q1 := []
            q0 := q0'
            active_le := le_rfl
            static_inv := hs'_def ▸ hs_end
            dyn_inv := by rw [hs'_def]; simpa [hout_empty] using hd_end
            parent_lt := fun x hx ↦ by rw [hpres_par]; exact st.parent_lt x hx
            parent_mem := fun x hx h ↦ by
              have heq : (⟨s'.mem (parentAddr c x.1), h⟩ : Fin n) =
                  ⟨s.mem (parentAddr c x.1), st.parent_lt x hx⟩ := Fin.ext (hpres_par x)
              rw [heq]; exact st.parent_mem x hx _
            parent_adj := fun x y ↦ by rw [hpres_par, hpres_par]; exact st.parent_adj x y
            w2t_eq := by rw [hs'_def, hnv_tail, hw2t_s1, hnv_nil]; simpa using st.w2t_eq
            w2h_le := by rw [hs'_def, hw2h_end, hw2h_s1, hnv_tail, hw2t_s1]; omega
            w1t_le := by rw [hs'_def, hw1t_end, hw1t_s1, hw2h_end, hw2h_s1]; exact st.w1t_le
            w1h_le := by rw [hs'_def, hw1h_end, hw1h_s1, hw1t_end, hw1t_s1]; exact st.w1h_le
            w0t_le := by
              rw [hs'_def, hw0t_end, hw0t_s1, hw1h_end, hw1h_s1]; have := st.w0t_le; omega
            q2_len := by rw [hs'_def, hnv_tail, hw2t_s1, hw2h_end, hw2h_s1, hnv_nil]; simp; omega
            q2_arr := fun i hi ↦ by simp at hi
            q1_len := by
              rw [hs'_def, hw1t_end, hw1t_s1, hw1h_end, hw1h_s1]
              have := st.q1_len; rw [hq1] at this; exact this
            q1_arr := fun i hi ↦ by simp at hi
            q0_len := by
              rw [hs'_def, hw0t_end, hw0t_s1]
              have := st.q0_len; rw [hq0, List.length_append, List.length_singleton] at this; omega
            q0_arr := fun i hi ↦ by
              rw [hs'_def, hw0a_end _ (by
                have := st.q0_len; rw [hq0, List.length_append, List.length_singleton] at this
                omega), hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
              have hget := st.q0_arr i (by
                rw [hq0, List.length_append, List.length_singleton]; omega)
              rw [hget]
              simp [hq0, List.getElem_append_left hi]
            sublist_joined := by
              have hsub1 : (q0' ++ [] ++ []).Sublist (st.q0 ++ st.q1 ++ st.q2) := by
                rw [hq2, hq1, hq0]
                simp only [List.append_nil]
                exact List.sublist_append_left q0' [u]
              exact hsub1.trans st.sublist_joined
            covered := fun x hx hpos ↦ by
              have hmem := st.covered x hx hpos
              rw [hq2, hq1, hq0] at hmem
              simp only [List.append_nil, List.mem_append, List.mem_singleton] at hmem ⊢
              rcases hmem with h0 | rfl
              · exact h0
              · omega
            q1_deg := fun x hx ↦ by simp at hx
            q0_spec := fun x hx ↦ st.q0_spec x (by rw [hq0]; exact List.mem_append_left _ hx)
            inactive_empty := fun h ↦ absurd h (by decide) }
        refine ⟨hsafe, ?_⟩
        rw [hres_eq]
        rw [hnv_nil, List.length_nil, degSum_nil] at hcost
        exact ⟨st', st.rank_lt_and_pot_le_of_same_joined st' rfl
          (by dsimp only [st']; rw [hq2, hq1, hq0]; simp; omega)
          (by dsimp only [st']; rw [hq2, hq1, hq0]; simp; omega)⟩
      · -- Case 3b: `nv ≠ []`, so `|V_T(u)| = 1` and `u ∈ W0(T)` maximizes `joined.idxOf`!
        have hu_spec := st.q0_spec u (by rw [hq0]; exact List.mem_append_right _ List.mem_cons_self)
        obtain ⟨v, hv_nv⟩ := List.exists_mem_of_ne_nil nv hnv_nil
        have hv_out : v ∈ outsideNeighbors G st.pt.curTree u := (hnv_mem v).mp hv_nv
        have hcard_pos : 0 < (outsideNeighbors G st.pt.curTree u).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_out⟩
        have hcard1 : (outsideNeighbors G st.pt.curTree u).ncard = 1 := by omega
        have hout_eq : outsideNeighbors G st.pt.curTree u = {v} := by
          have hsub : {v} ⊆ outsideNeighbors G st.pt.curTree u :=
            Set.singleton_subset_iff.mpr hv_out
          exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard1, Set.ncard_singleton])
            (Set.toFinite _)).symm
        have hu_W0 : u ∈ W0 G st.pt.curTree := by
          refine ⟨hu_in_T, hcard1, v, hv_out, ?_⟩
          rw [outsideNeighbors_expand_singleton hu_in_T hout_eq]
          exact hu_spec.2 v hv_out
        have hu_max : ∀ w ∈ W0 G st.pt.curTree, st.pt.joined.idxOf w ≤ st.pt.joined.idxOf u := by
          intro w hw
          have hw_pos : 0 < (outsideNeighbors G st.pt.curTree w).ncard := by
            rw [hw.2.1]; decide
          have hw_in : w ∈ q0' ++ [u] := by
            have hmem := st.covered w hw.1 hw_pos
            simpa [hq2, hq1, hq0] using hmem
          have hsub0 : (q0' ++ [u]).Sublist st.pt.joined := by
            have := st.sublist_joined
            simpa [hq2, hq1, hq0] using this
          exact idxOf_le_last_of_sublist st.pt.joined_nodup hsub0 hw_in
        let pt' := st.pt.extend u hu_in_T nv hnv_nd hnv_mem
          ⟨fun h2ne ↦ by rw [hW2_empty] at h2ne; exact (Set.not_nonempty_empty h2ne).elim,
           fun _ h1ne ↦ by rw [hW1_empty] at h1ne; exact (Set.not_nonempty_empty h1ne).elim,
           fun _ _ ↦ ⟨hu_W0, hu_max⟩⟩
        have hcur_eq : pt'.curTree = expandSubgraph G st.pt.curTree u :=
          st.pt.curTree_extend ..
        have hverts_eq : pt'.curTree.verts =
            st.pt.curTree.verts ∪ {x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x} := by
          rw [hcur_eq, verts_expandSubgraph G hu_in_T]; rfl
        have hpar := parent_inv_after_expand hu_in_T st.parent_lt st.parent_mem st.parent_adj
          (fun x hx ↦ (hinT_end x hx).2)
          (fun x hx ↦ (hoth_end x hx).2.trans (hpres1 _ (by simp only [vertexAddr_offsets]; omega)))
        let st' : LoopState inp c a 1 s' :=
          { pt := pt'
            q2 := nv
            q1 := []
            q0 := q0'
            active_le := le_rfl
            static_inv := hs'_def ▸ hs_end
            dyn_inv := by rw [hs'_def, hverts_eq]; exact hd_end
            parent_lt := by rw [hs'_def, hcur_eq]; exact hpar.1
            parent_mem := by rw [hs'_def, hcur_eq]; exact hpar.2.1
            parent_adj := by rw [hs'_def, hcur_eq]; exact hpar.2.2
            w2t_eq := by
              rw [hs'_def, hnv_tail, hw2t_s1]
              change s.mem (w2TailAddr c) + nv.length + 1 = (st.pt.joined ++ nv).length
              rw [List.length_append]; have := st.w2t_eq; omega
            w2h_le := by rw [hs'_def, hw2h_end, hw2h_s1, hnv_tail, hw2t_s1]; omega
            w1t_le := by rw [hs'_def, hw1t_end, hw1t_s1, hw2h_end, hw2h_s1]; exact st.w1t_le
            w1h_le := by rw [hs'_def, hw1h_end, hw1h_s1, hw1t_end, hw1t_s1]; exact st.w1h_le
            w0t_le := by
              rw [hs'_def, hw0t_end, hw0t_s1, hw1h_end, hw1h_s1]; have := st.w0t_le; omega
            q2_len := by rw [hs'_def, hnv_tail, hw2t_s1, hw2h_end, hw2h_s1]; omega
            q2_arr := fun i hi ↦ by
              rw [hs'_def, hw2h_end, hw2h_s1, hw2_eq, ← hw2t_s1]
              exact hnv_arr i hi
            q1_len := by
              rw [hs'_def, hw1t_end, hw1t_s1, hw1h_end, hw1h_s1]
              have := st.q1_len; rw [hq1] at this; exact this
            q1_arr := fun i hi ↦ by simp at hi
            q0_len := by
              rw [hs'_def, hw0t_end, hw0t_s1]
              have := st.q0_len; rw [hq0, List.length_append, List.length_singleton] at this; omega
            q0_arr := fun i hi ↦ by
              rw [hs'_def, hw0a_end _ (by
                have := st.q0_len; rw [hq0, List.length_append, List.length_singleton] at this
                omega), hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
              have hget := st.q0_arr i (by
                rw [hq0, List.length_append, List.length_singleton]; omega)
              rw [hget]
              simp [hq0, List.getElem_append_left hi]
            sublist_joined := by
              change (q0' ++ [] ++ nv).Sublist (st.pt.joined ++ nv)
              have hsub1 : q0'.Sublist (st.q0 ++ st.q1 ++ st.q2) := by
                rw [hq2, hq1, hq0]
                simp only [List.append_nil]
                exact List.sublist_append_left q0' [u]
              simpa using (hsub1.trans st.sublist_joined).append (List.Sublist.refl nv)
            covered := fun x hx hpos ↦ by
              rw [hverts_eq] at hx
              rcases hx with hxT | hxnew
              · by_cases hxu : x = u
                · subst hxu
                  exfalso
                  obtain ⟨y, hy_not, hadj⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
                  exact hy_not (by
                    rw [hverts_eq]
                    by_cases hyT : y ∈ st.pt.curTree.verts
                    · exact Or.inl hyT
                    · exact Or.inr ⟨hyT, hadj⟩)
                · have hsub : outsideNeighbors G pt'.curTree x ⊆
                      outsideNeighbors G st.pt.curTree x := fun y hy ↦
                    ⟨fun hyT ↦ hy.1 (by rw [hverts_eq]; exact Or.inl hyT), hy.2⟩
                  have hpos0 : 0 < (outsideNeighbors G st.pt.curTree x).ncard :=
                    lt_of_lt_of_le hpos (Set.ncard_le_ncard hsub (Set.toFinite _))
                  have hmem := st.covered x hxT hpos0
                  rw [hq2, hq1, hq0] at hmem
                  simp only [List.append_nil, List.mem_append, List.mem_singleton] at hmem ⊢
                  rcases hmem with h0 | rfl
                  · exact Or.inl h0
                  · exact (hxu rfl).elim
              · exact List.mem_append_right _ ((hnv_mem x).mpr hxnew)
            q1_deg := fun x hx ↦ by simp at hx
            q0_spec := fun x hx ↦ by
              have hsub : outsideNeighbors G pt'.curTree x ⊆
                  outsideNeighbors G st.pt.curTree x :=
                fun y hy ↦ ⟨fun hyT ↦ hy.1 (by rw [hverts_eq]; exact Or.inl hyT), hy.2⟩
              have hx0 : x ∈ st.q0 := by rw [hq0]; exact List.mem_append_left _ hx
              refine ⟨(Set.ncard_le_ncard hsub (Set.toFinite _)).trans (st.q0_spec x hx0).1,
                fun w hw ↦ ?_⟩
              have hsub2 : {z : Fin n | z ∉ pt'.curTree.verts ∧ G.Adj w z} ⊆
                  {z : Fin n | z ∉ st.pt.curTree.verts ∧ G.Adj w z} :=
                fun z hz ↦ ⟨fun hzT ↦ hz.1 (by rw [hverts_eq]; exact Or.inl hzT), hz.2⟩
              exact (Set.ncard_le_ncard hsub2 (Set.toFinite _)).trans
                ((st.q0_spec x hx0).2 w (hsub hw))
            inactive_empty := fun h ↦ absurd h (by decide) }
        refine ⟨hsafe, ?_⟩
        rw [hres_eq]
        exact ⟨st', st.rank_lt_and_pot_le_of_extend st' rfl
          (by dsimp only [st']; rw [hq2, hq1, hq0]; simp; omega)
          (by dsimp only [st']; rw [hq2, hq1, hq0]; simp; omega)⟩

/-- Unified single-step specification of `mainStepProg`: preserves `LoopState`, establishes
`MainStepExpandSafe`, strictly decreases `st.rank`, and drops `st.pot` by at least
`memoryCost (mainStepProg (c, active)) s`. -/
theorem mainStepProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} {active : ℕ} {s : Memory.State}
    (st : LoopState inp c a active s) (hact : active ≠ 0) :
    let active' := (Memory.spec 0).clientResult s (mainStepProg (c, active))
    let s' := (Memory.spec 0).clientState s (mainStepProg (c, active))
    MainStepExpandSafe c s ∧
    ∃ st' : LoopState inp c a active' s',
      st'.rank < st.rank ∧
      memoryCost (mainStepProg (c, active)) s + st'.pot ≤ st.pot := by
  cases hq2 : st.q2 with
  | cons u q2' => exact mainStepProg_spec_w2 st hact hq2
  | nil => exact mainStepProg_spec_w1_w0 st hact hq2

end Papers.arxiv_2303_03125
