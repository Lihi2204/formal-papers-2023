module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro
   Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno, "Optimal LZ-End Parsing is Hard",
   arXiv:2302.02586, https://arxiv.org/abs/2302.02586. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02586.ReductionUpper
import Mathlib.Data.List.GetD
import Papers.arxiv_2302_02586.ReductionChunks

/-!
# Lower Bound `z_end(W_G) ≥ 13n + 22m + τ_G` and Exact Identity

This module proves that every valid LZ-End parsing of `reductionWord NG` has at least
`13 * NG.numVerts + 22 * NG.edges.length + normVertexCoverNum NG` phrases, combining with
`ReductionUpper` to establish the exact identity
`optLZEndSize (reductionWord NG) = 13 * NG.numVerts + 22 * NG.edges.length + normVertexCoverNum NG`
(`arXiv:2302.02586`, Section 3) together with the Figure 2 `K_3` witness (`z_end = 107`).

## Main results

* `Papers.arxiv_2302_02586.le_length_of_isLZEndParsing_reductionWord`: lower bound
  `13 * NG.numVerts + 22 * NG.edges.length + normVertexCoverNum NG ≤ qs.length`.
* `Papers.arxiv_2302_02586.optLZEndSize_reductionWord`: exact identity
  `optLZEndSize (reductionWord NG) = 13 * NG.numVerts + 22 * NG.edges.length +
  normVertexCoverNum NG`.
* `Papers.arxiv_2302_02586.optLZEndSize_reductionWord_lt_iff`: strict-inequality form
  `optLZEndSize (reductionWord NG) < 13 * n + 22 * m + k ↔ normVertexCoverNum NG < k`.
* `Papers.arxiv_2302_02586.fig2K3Graph`, `Papers.arxiv_2302_02586.optLZEndSize_fig2K3`:
  Figure 2 complete graph `K_3` witness (`τ(K_3) = 2`, `z_end(W_{K_3}) = 107`).
-/

public section

namespace Papers.arxiv_2302_02586


/-! ### Main Lower Bound Theorem -/

/-- **Lower bound (`arXiv:2302.02586` Section 3)**:
Every valid LZ-End parsing of `reductionWord NG` has at least
`13 * NG.numVerts + 22 * NG.edges.length + normVertexCoverNum NG` phrases. -/
theorem le_length_of_isLZEndParsing_reductionWord (NG : NormGraph) {qs : List (List ℕ)}
    (hqs : IsLZEndParsing (reductionWord NG) qs) :
    13 * NG.numVerts + 22 * NG.edges.length + normVertexCoverNum NG ≤ qs.length := by
  set n := NG.numVerts
  set m := NG.edges.length
  set cs := reductionChunks n NG.edges
  have hmod := chunks_body_no_hash n NG.edges
  have hnd := nodup_reductionChunks_hashes n NG.edges
  obtain ⟨segs, hsegs_len, hqs_eq, hflat, hne⟩ := split_at_chunks hqs hmod hnd
  have hqs_len : qs.length = (segs.map fun s => s.length + 1).sum := by
    rw [hqs_eq, length_zip_flatMap_chunks hsegs_len]
  -- Split segs into P, Q, R, S parts aligned with reductionChunks
  set csP := chunksP n NG.edges
  set csQ := chunksQ NG.edges
  set csR := chunksR n NG.edges
  set csS := chunksS NG.edges
  have hcs_def : cs = csP ++ csQ ++ csR ++ csS := rfl
  have hcsQ_len : csQ.length = m := length_chunksQ NG.edges
  have hcsR_len : csR.length = n := length_chunksR n NG.edges
  have hcsS_len : csS.length = m := length_chunksS NG.edges
  have hcs_len : cs.length = csP.length + m + n + m := by
    simp only [hcs_def, List.length_append, hcsQ_len, hcsR_len, hcsS_len]
  have hsegs_len' : segs.length = csP.length + m + n + m := by
    rw [hsegs_len]; exact hcs_len
  -- Helper: sum of (segs[r].length + 1) over a range [a, a + k)
  have hsum_range : ∀ (l : List ℕ) (a b : ℕ), a + b ≤ l.length →
      ((l.drop a).take b).sum = ((List.range b).map fun r => l.getD (a + r) 0).sum := by
    intro l a b hab
    induction b with
    | zero => simp
    | succ b ih =>
      rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem (by omega),
        Option.toList_some, List.sum_append, List.sum_singleton, ih (by omega),
        List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        List.getD_eq_getElem _ _ (by omega)]
  have hsum_split4 : ∀ (l : List ℕ) (a b c d : ℕ), a + b + c + d = l.length →
      l.sum = ((l.drop 0).take a).sum + ((l.drop a).take b).sum +
        ((l.drop (a + b)).take c).sum + ((l.drop (a + b + c)).take d).sum := by
    intro l a b c d htot
    have h1 : l = l.take a ++ (l.drop a).take b ++ (l.drop (a + b)).take c ++
        (l.drop (a + b + c)).take d := by
      have s1 : l = l.take a ++ l.drop a := (List.take_append_drop a l).symm
      have s2 : l.drop a = (l.drop a).take b ++ l.drop (a + b) := by
        rw [← List.drop_drop, List.take_append_drop]
      have s3 : l.drop (a + b) = (l.drop (a + b)).take c ++ l.drop (a + b + c) :=
        (List.take_append_drop c (l.drop (a + b))).symm.trans (by rw [List.drop_drop])
      have s4 : (l.drop (a + b + c)).take d = l.drop (a + b + c) :=
        List.take_of_length_le (by rw [List.length_drop]; omega)
      rw [s4]
      conv_lhs => rw [s1, s2, s3]
      simp [List.append_assoc]
    conv_lhs => rw [h1]
    simp [List.sum_append, List.append_assoc]
    omega
  set lens := segs.map fun s => s.length + 1
  have hlens_len : lens.length = csP.length + m + n + m := by
    simp only [lens, List.length_map, hsegs_len']
  have hqs_decomp : qs.length =
      ((lens.drop 0).take csP.length).sum +
      ((lens.drop csP.length).take m).sum +
      ((lens.drop (csP.length + m)).take n).sum +
      ((lens.drop (csP.length + m + n)).take m).sum := by
    rw [hqs_len]
    exact hsum_split4 lens csP.length m n m hlens_len.symm
  -- Helper: getElem on csP, csQ, csR, csS
  have hcs_P : ∀ r (hr : r < csP.length), cs[r]'(by omega) = csP[r]'hr := by
    intro r hr
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, hcs_def, List.append_assoc, List.append_assoc,
      List.getElem?_append_left hr, List.getElem?_eq_getElem hr]
  have hcs_Q : ∀ j (hj : j < m),
      cs[csP.length + j]'(by omega) =
        ([symEdge j, symEdge j, symEdge j], symHash (m + 1) 0 j 5) := by
    intro j hj
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, hcs_def, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hcsQ_len]; exact hj)]
    exact getElem?_chunksQ NG.edges hj
  have hcs_R : ∀ i (hi : i < n),
      cs[csP.length + m + i]'(by omega) =
        (blockRBody NG.edges i, symHash (m + 1) i 0 6) := by
    intro i hi
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, hcs_def, List.append_assoc (csP ++ csQ),
      List.getElem?_append_right (by simp [hcsQ_len]),
      show csP.length + m + i - (csP ++ csQ).length = i by simp [hcsQ_len],
      List.getElem?_append_left (by rw [hcsR_len]; exact hi)]
    exact getElem?_chunksR n NG.edges hi
  have hcs_S : ∀ j (hj : j < m),
      cs[csP.length + m + n + j]'(by omega) =
        ([symDollar, symEdge j, symEdge j, symEdge j], symHash (m + 1) 0 j 7) := by
    intro j hj
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, hcs_def,
      List.getElem?_append_right (by simp [hcsQ_len, hcsR_len]; omega),
      show csP.length + m + n + j - (csP ++ csQ ++ csR).length = j by
        simp [hcsQ_len, hcsR_len]; omega]
    exact getElem?_chunksS NG.edges hj
  -- 1. P-part lower bound: ≥ 10n + 13m
  have hP_lb : 10 * n + 13 * m ≤ ((lens.drop 0).take csP.length).sum := by
    -- Compute per-vertex sum by induction on k ≤ n
    let pOff : ℕ → ℕ := fun k => ((List.range k).flatMap fun i => chunksPFor NG.edges i).length
    have hpOff_end : pOff n = csP.length := rfl
    have hpOff_succ : ∀ k, pOff (k + 1) = pOff k + (chunksPFor NG.edges k).length := by
      intro k; simp [pOff, List.range_succ]
    have hP_ind : ∀ k ≤ n,
        ((List.range k).map fun i =>
          10 + 6 * (incEdgeIndices NG.edges i).length + outDegreeCount NG.edges i).sum ≤
        ((lens.drop 0).take (pOff k)).sum := by
      intro k hk
      induction k with
      | zero => simp [pOff]
      | succ k ih =>
        have hk_lt : k < n := by omega
        have hp_le_P : pOff (k + 1) ≤ csP.length := by
          have hsub : List.range (k + 1) <+: List.range n := by
            conv_rhs => rw [← Nat.add_sub_of_le hk, List.range_add]
            exact List.prefix_append _ _
          obtain ⟨t, ht⟩ := hsub
          change pOff (k + 1) ≤ ((List.range n).flatMap fun i => chunksPFor NG.edges i).length
          rw [← ht, List.flatMap_append, List.length_append]
          exact Nat.le_add_right _ _
        have hsplit_take : ((lens.drop 0).take (pOff (k + 1))).sum =
            ((lens.drop 0).take (pOff k)).sum +
              ((lens.drop (pOff k)).take (chunksPFor NG.edges k).length).sum := by
          have hp_k_le : pOff k ≤ lens.length := by
            have := hp_le_P; rw [hpOff_succ] at this; omega
          simp only [hpOff_succ, List.drop_zero]
          rw [show lens.take (pOff k + (chunksPFor NG.edges k).length) =
              lens.take (pOff k) ++ (lens.drop (pOff k)).take (chunksPFor NG.edges k).length by
                conv_lhs => rw [← List.take_append_drop (pOff k) lens]
                rw [List.take_append, List.take_of_length_le (by rw [List.length_take]; omega),
                  List.length_take, Nat.min_eq_left hp_k_le, Nat.add_sub_cancel_left],
            List.sum_append]
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, hsplit_take]
        have hih := ih (by omega)
        suffices hk_bound :
            10 + 6 * (incEdgeIndices NG.edges k).length + outDegreeCount NG.edges k ≤
              ((lens.drop (pOff k)).take (chunksPFor NG.edges k).length).sum by omega
        set incK := incEdgeIndices NG.edges k
        set d := incK.length
        have hlen_Pk : (chunksPFor NG.edges k).length = 3 + d + d :=
          length_chunksPFor NG.edges k
        have hpOff_add_le : pOff k + (3 + d + d) ≤ csP.length := by
          have := hp_le_P; rw [hpOff_succ, hlen_Pk] at this; exact this
        have hget_Pk : ∀ off (hoff : off < 3 + d + d),
            cs[pOff k + off]'(by omega) =
              (chunksPFor NG.edges k)[off]'(by omega) := by
          intro off hoff
          have hr_P : pOff k + off < csP.length := by omega
          rw [hcs_P (pOff k + off) hr_P]
          have hP_split : csP = ((List.range k).flatMap fun i => chunksPFor NG.edges i) ++
              chunksPFor NG.edges k ++
              (((List.range (n - (k + 1))).map (fun r => k + 1 + r)).flatMap
                fun i => chunksPFor NG.edges i) :=
            chunksP_split_at n k NG.edges hk_lt
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hr_P, hP_split, List.append_assoc,
            List.getElem?_append_right (by change pOff k ≤ pOff k + off; omega),
            show pOff k + off - ((List.range k).flatMap fun i => chunksPFor NG.edges i).length =
              off by simp [pOff],
            List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
        -- Helper: no earlier chunk r' < pOff k contains symVertex k
        have hno_vk_before : ∀ (r' : ℕ) (hr' : r' < pOff k),
            symVertex k ∉ (cs[r']'(by omega)).1 := by
          intro r' hr' hm
          have hr'_P : r' < csP.length := by omega
          rw [hcs_P r' hr'_P] at hm
          have hmem_pre :
              csP[r']'hr'_P ∈ (List.range k).flatMap fun i => chunksPFor NG.edges i := by
            have hP_pre :
                csP.take (pOff k) = (List.range k).flatMap fun i => chunksPFor NG.edges i :=
              chunksP_take_prefix n k NG.edges (Nat.le_of_lt hk_lt)
            rw [← hP_pre, List.mem_iff_getElem]
            exact ⟨r', by rw [List.length_take]; omega, List.getElem_take⟩
          simp only [List.mem_flatMap, List.mem_range] at hmem_pre
          obtain ⟨i, hi, hc⟩ := hmem_pre
          exact symVertex_not_mem_chunksPFor_of_ne (by omega) hc (List.mem_append_left _ hm)
        -- Helper: no earlier chunk r' < pOff k contains symEdge j if (NG.edges[j]).1 = k
        have hno_ej_before : ∀ (r' : ℕ) (hr' : r' < pOff k), ∀ j, (hj : j < m) →
            (NG.edges[j]'hj).1 = k → symEdge j ∉ (cs[r']'(by omega)).1 := by
          intro r' hr' j hj hfirst hm
          have hr'_P : r' < csP.length := by omega
          rw [hcs_P r' hr'_P] at hm
          have hmem_pre :
              csP[r']'hr'_P ∈ (List.range k).flatMap fun i => chunksPFor NG.edges i := by
            have hP_pre :
                csP.take (pOff k) = (List.range k).flatMap fun i => chunksPFor NG.edges i :=
              chunksP_take_prefix n k NG.edges (Nat.le_of_lt hk_lt)
            rw [← hP_pre, List.mem_iff_getElem]
            exact ⟨r', by rw [List.length_take]; omega, List.getElem_take⟩
          simp only [List.mem_flatMap, List.mem_range] at hmem_pre
          obtain ⟨i, hi, hc⟩ := hmem_pre
          have hord := NG.edges_lt (NG.edges[j]'hj) (List.getElem_mem hj)
          have hj_in_i := symEdge_mem_chunksPFor_imp hc (List.mem_append_left _ hm)
          obtain ⟨_, hinc'⟩ := mem_incEdgeIndices_iff.mp hj_in_i
          omega
        -- Helper: body at pOff k + off
        have hbody0 : (cs[pOff k + 0]'(by omega)).1 =
            [symVertex k, symVertex k, symVertex k] := by
          rw [hget_Pk 0 (by omega)]; rfl
        have hbody1 : (cs[pOff k + 1]'(by omega)).1 =
            [symVertex k, symVertex k, symDollar] := by
          rw [hget_Pk 1 (by omega)]; rfl
        have hbody2 : (cs[pOff k + 2]'(by omega)).1 =
            [symVertex k, symDollar, symDollar] := by
          rw [hget_Pk 2 (by omega)]; rfl
        have hbodyX : ∀ idx (hidx : idx < d),
            (cs[pOff k + (3 + idx)]'(by omega)).1 =
              [symVertex k, symDollar, symEdge (incK[idx]'hidx)] := by
          intro idx hidx
          rw [hget_Pk (3 + idx) (by omega), getElem_chunksPFor_X NG.edges k idx hidx]
        have hbodyY : ∀ idx (hidx : idx < d),
            (cs[pOff k + (3 + d + idx)]'(by omega)).1 =
              [symEdge (incK[idx]'hidx), symEdge (incK[idx]'hidx), symVertex k] := by
          intro idx hidx
          rw [hget_Pk (3 + d + idx) (by omega), getElem_chunksPFor_Y NG.edges k idx hidx]
        have hnd_incK : incK.Nodup := nodup_incEdgeIndices NG.edges k
        -- Lower bound each chunk of P_k
        have hlb0 : 4 ≤ lens[pOff k + 0]'(by omega) := by
          simp only [lens, List.getElem_map]
          have h3 := seg_len_ge_three_of_no_pair hqs hmod hsegs_len hqs_eq hflat hne
            (r := pOff k + 0) (by omega) hbody0
            (fun r' hr' hinf => hno_vk_before r' (by omega) (hinf.subset (by simp)))
            (fun r' hr' hinf => hno_vk_before r' (by omega) (hinf.subset (by simp)))
          omega
        have hlb1 : 3 ≤ lens[pOff k + 1]'(by omega) := by
          simp only [lens, List.getElem_map]
          have h2 := seg_len_ge_two_of_not_infix hqs hmod hsegs_len hqs_eq hflat
            (r := pOff k + 1) (by omega) (by rw [hbody1]; rfl)
            (fun r' hr' hinf => by
              rw [hbody1] at hinf
              by_cases hlt : r' < pOff k
              · exact hno_vk_before r' hlt (hinf.subset (by simp))
              · have heq : r' = pOff k + 0 := by omega
                subst heq; rw [hbody0] at hinf
                have hm := hinf.subset
                  (show symDollar ∈ [symVertex k, symVertex k, symDollar] by simp)
                simp at hm)
          omega
        have hlb2 : 3 ≤ lens[pOff k + 2]'(by omega) := by
          simp only [lens, List.getElem_map]
          have h2 := seg_len_ge_two_of_not_infix hqs hmod hsegs_len hqs_eq hflat
            (r := pOff k + 2) (by omega) (by rw [hbody2]; rfl)
            (fun r' hr' hinf => by
              rw [hbody2] at hinf
              by_cases hlt : r' < pOff k
              · exact hno_vk_before r' hlt (hinf.subset (by simp))
              · have hc := hinf.count_le symDollar
                by_cases h0 : r' = pOff k + 0
                · subst h0; rw [hbody0] at hc
                  simp at hc
                · have h1 : r' = pOff k + 1 := by omega
                  subst h1; rw [hbody1] at hc
                  simp at hc)
          omega
        have hlbX : ∀ idx (hidx : idx < d), 3 ≤ lens[pOff k + (3 + idx)]'(by omega) := by
          intro idx hidx
          simp only [lens, List.getElem_map]
          have h2 := seg_len_ge_two_of_not_infix hqs hmod hsegs_len hqs_eq hflat
            (r := pOff k + (3 + idx)) (by omega)
            (by rw [hbodyX idx hidx]; rfl)
            (fun r' hr' hinf => by
              rw [hbodyX idx hidx] at hinf
              by_cases hlt : r' < pOff k
              · exact hno_vk_before r' hlt (hinf.subset (by simp))
              · have he_in : symEdge (incK[idx]'hidx) ∈ (cs[r']'(by omega)).1 :=
                  hinf.subset (by simp)
                by_cases h0 : r' = pOff k + 0
                · subst h0; rw [hbody0] at he_in; simp at he_in
                · by_cases h1 : r' = pOff k + 1
                  · subst h1; rw [hbody1] at he_in; simp at he_in
                  · by_cases h2' : r' = pOff k + 2
                    · subst h2'; rw [hbody2] at he_in; simp at he_in
                    · set idx' := r' - (pOff k + 3)
                      have hidx' : idx' < idx := by omega
                      have hr'_eq : r' = pOff k + (3 + idx') := by omega
                      have he_in' : symEdge (incK[idx]'hidx) ∈
                          (cs[pOff k + (3 + idx')]'(by omega)).1 := by
                        have : cs[r']'(by omega) = cs[pOff k + (3 + idx')]'(by omega) := by
                          congr 1
                        rwa [← this]
                      rw [hbodyX idx' (Nat.lt_trans hidx' hidx)] at he_in'
                      have hjeq : incK[idx]'hidx = incK[idx']'(Nat.lt_trans hidx' hidx) := by
                        simpa using he_in'
                      have heq_idx : idx = idx' := congrArg Fin.val
                        ((List.nodup_iff_injective_getElem.mp hnd_incK)
                          (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨idx', Nat.lt_trans hidx' hidx⟩) hjeq)
                      omega)
          omega
        have hlbY : ∀ idx (hidx : idx < d),
            3 + (decide ((NG.edges.getD (incK[idx]'hidx) (0, 0)).1 = k)).toNat ≤
              lens[pOff k + (3 + d + idx)]'(by omega) := by
          intro idx hidx
          simp only [lens, List.getElem_map]
          set j := incK[idx]'hidx
          have hj_lt : j < m := (mem_incEdgeIndices_iff.mp (List.getElem_mem hidx)).1
          by_cases hfirst : (NG.edges.getD j (0, 0)).1 = k
          · simp only [decide_eq_true hfirst, Bool.toNat_true]
            have hfirst' : (NG.edges[j]'hj_lt).1 = k := by
              rwa [List.getD_eq_getElem _ _ hj_lt] at hfirst
            have h3 := seg_len_ge_three_of_no_pair hqs hmod hsegs_len hqs_eq hflat hne
              (r := pOff k + (3 + d + idx)) (by omega) (hbodyY idx hidx)
              (fun r' hr' hinf => by
                by_cases hlt : r' < pOff k
                · exact hno_ej_before r' hlt j hj_lt hfirst'
                    (hinf.subset (show symEdge j ∈ [symEdge j, symEdge j] by simp))
                · by_cases h0 : r' = pOff k + 0
                  · subst h0; rw [hbody0] at hinf
                    have hm := hinf.subset (show symEdge j ∈ [symEdge j, symEdge j] by simp)
                    simp at hm
                  · by_cases h1 : r' = pOff k + 1
                    · subst h1; rw [hbody1] at hinf
                      have hm := hinf.subset (show symEdge j ∈ [symEdge j, symEdge j] by simp)
                      simp at hm
                    · by_cases h2' : r' = pOff k + 2
                      · subst h2'; rw [hbody2] at hinf
                        have hm := hinf.subset (show symEdge j ∈ [symEdge j, symEdge j] by simp)
                        simp at hm
                      · by_cases hX : r' < pOff k + (3 + d)
                        · set idx' := r' - (pOff k + 3)
                          have hr'_eq : r' = pOff k + (3 + idx') := by omega
                          have hinf' : [symEdge j, symEdge j] <:+:
                              (cs[pOff k + (3 + idx')]'(by omega)).1 := by
                            have : cs[r']'(by omega) = cs[pOff k + (3 + idx')]'(by omega) := by
                              congr 1
                            rwa [← this]
                          rw [hbodyX idx' (by omega)] at hinf'
                          have hc := hinf'.count_le (symEdge j)
                          by_cases hjj : incK[idx']'(by omega) = j <;> simp [hjj] at hc
                        · set idx' := r' - (pOff k + 3 + d)
                          have hidx' : idx' < idx := by omega
                          have hr'_eq : r' = pOff k + (3 + d + idx') := by omega
                          have hinf' : [symEdge j, symEdge j] <:+:
                              (cs[pOff k + (3 + d + idx')]'(by omega)).1 := by
                            have : cs[r']'(by omega) = cs[pOff k + (3 + d + idx')]'(by omega) := by
                              congr 1
                            rwa [← this]
                          rw [hbodyY idx' (Nat.lt_trans hidx' hidx)] at hinf'
                          have hm := hinf'.subset (show symEdge j ∈ [symEdge j, symEdge j] by simp)
                          have hjeq : incK[idx]'hidx = incK[idx']'(Nat.lt_trans hidx' hidx) := by
                            simpa [j] using hm
                          have heq_idx : idx = idx' := congrArg Fin.val
                            ((List.nodup_iff_injective_getElem.mp hnd_incK)
                              (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨idx', Nat.lt_trans hidx' hidx⟩) hjeq)
                          omega)
              (fun r' hr' hinf => by
                by_cases hlt : r' < pOff k
                · exact hno_ej_before r' hlt j hj_lt hfirst'
                    (hinf.subset (show symEdge j ∈ [symEdge j, symVertex k] by simp))
                · by_cases h0 : r' = pOff k + 0
                  · subst h0; rw [hbody0] at hinf
                    have hm := hinf.subset (show symEdge j ∈ [symEdge j, symVertex k] by simp)
                    simp at hm
                  · by_cases h1 : r' = pOff k + 1
                    · subst h1; rw [hbody1] at hinf
                      have hm := hinf.subset (show symEdge j ∈ [symEdge j, symVertex k] by simp)
                      simp at hm
                    · by_cases h2' : r' = pOff k + 2
                      · subst h2'; rw [hbody2] at hinf
                        have hm := hinf.subset (show symEdge j ∈ [symEdge j, symVertex k] by simp)
                        simp at hm
                      · by_cases hX : r' < pOff k + (3 + d)
                        · set idx' := r' - (pOff k + 3)
                          have hr'_eq : r' = pOff k + (3 + idx') := by omega
                          have hinf' : [symEdge j, symVertex k] <:+:
                              (cs[pOff k + (3 + idx')]'(by omega)).1 := by
                            have : cs[r']'(by omega) = cs[pOff k + (3 + idx')]'(by omega) := by
                              congr 1
                            rwa [← this]
                          rw [hbodyX idx' (by omega)] at hinf'
                          obtain ⟨s, t, hEq⟩ := hinf'
                          have hlen_s : s.length ≤ 1 := by
                            have := congrArg List.length hEq; simp at this; omega
                          cases s with
                          | nil =>
                            have h0' := congrArg List.head? hEq
                            simp at h0'
                          | cons a s' =>
                            cases s' with
                            | nil =>
                              have h1' := congrArg (fun l => l[1]?) hEq
                              simp at h1'
                            | cons _ _ => simp at hlen_s
                        · set idx' := r' - (pOff k + 3 + d)
                          have hidx' : idx' < idx := by omega
                          have hr'_eq : r' = pOff k + (3 + d + idx') := by omega
                          have hinf' : [symEdge j, symVertex k] <:+:
                              (cs[pOff k + (3 + d + idx')]'(by omega)).1 := by
                            have : cs[r']'(by omega) = cs[pOff k + (3 + d + idx')]'(by omega) := by
                              congr 1
                            rwa [← this]
                          rw [hbodyY idx' (Nat.lt_trans hidx' hidx)] at hinf'
                          have hm := hinf'.subset
                            (show symEdge j ∈ [symEdge j, symVertex k] by simp)
                          have hjeq : incK[idx]'hidx = incK[idx']'(Nat.lt_trans hidx' hidx) := by
                            simpa [j] using hm
                          have heq_idx : idx = idx' := congrArg Fin.val
                            ((List.nodup_iff_injective_getElem.mp hnd_incK)
                              (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨idx', Nat.lt_trans hidx' hidx⟩) hjeq)
                          omega)
            omega
          · simp only [decide_eq_false hfirst, Bool.toNat_false, Nat.add_zero]
            have h2 := seg_len_ge_two_of_not_infix hqs hmod hsegs_len hqs_eq hflat
              (r := pOff k + (3 + d + idx)) (by omega)
              (by rw [hbodyY idx hidx]; rfl)
              (fun r' hr' hinf => by
                rw [hbodyY idx hidx] at hinf
                by_cases hlt : r' < pOff k
                · exact hno_vk_before r' hlt (hinf.subset (by simp))
                · by_cases h0 : r' = pOff k + 0
                  · subst h0; rw [hbody0] at hinf
                    have hm := hinf.subset
                      (show symEdge j ∈ [symEdge j, symEdge j, symVertex k] by simp)
                    simp at hm
                  · by_cases h1 : r' = pOff k + 1
                    · subst h1; rw [hbody1] at hinf
                      have hm := hinf.subset
                        (show symEdge j ∈ [symEdge j, symEdge j, symVertex k] by simp)
                      simp at hm
                    · by_cases h2' : r' = pOff k + 2
                      · subst h2'; rw [hbody2] at hinf
                        have hm := hinf.subset
                          (show symEdge j ∈ [symEdge j, symEdge j, symVertex k] by simp)
                        simp at hm
                      · by_cases hX : r' < pOff k + (3 + d)
                        · set idx' := r' - (pOff k + 3)
                          have hr'_eq : r' = pOff k + (3 + idx') := by omega
                          have hinf' : [symEdge j, symEdge j, symVertex k] <:+:
                              (cs[pOff k + (3 + idx')]'(by omega)).1 := by
                            have : cs[r']'(by omega) = cs[pOff k + (3 + idx')]'(by omega) := by
                              congr 1
                            rwa [← this]
                          rw [hbodyX idx' (by omega)] at hinf'
                          have hc := hinf'.count_le (symEdge j)
                          by_cases hjj : incK[idx']'(by omega) = j <;> simp [hjj] at hc
                        · set idx' := r' - (pOff k + 3 + d)
                          have hidx' : idx' < idx := by omega
                          have hr'_eq : r' = pOff k + (3 + d + idx') := by omega
                          have hinf' : [symEdge j, symEdge j, symVertex k] <:+:
                              (cs[pOff k + (3 + d + idx')]'(by omega)).1 := by
                            have : cs[r']'(by omega) = cs[pOff k + (3 + d + idx')]'(by omega) := by
                              congr 1
                            rwa [← this]
                          rw [hbodyY idx' (Nat.lt_trans hidx' hidx)] at hinf'
                          have hm := hinf'.subset
                            (show symEdge j ∈ [symEdge j, symEdge j, symVertex k] by simp)
                          have hjeq : incK[idx]'hidx = incK[idx']'(Nat.lt_trans hidx' hidx) := by
                            simpa [j] using hm
                          have heq_idx : idx = idx' := congrArg Fin.val
                            ((List.nodup_iff_injective_getElem.mp hnd_incK)
                              (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨idx', Nat.lt_trans hidx' hidx⟩) hjeq)
                          omega)
            omega
        -- Sum the bounds across P_k's 3 + d + d chunks
        rw [hlen_Pk, hsum_range lens (pOff k) (3 + d + d) (by omega)]
        have hrange_split : List.range (3 + d + d) =
            [0, 1, 2] ++ ((List.range d).map fun idx => 3 + idx) ++
              ((List.range d).map fun idx => 3 + d + idx) := by
          rw [List.range_add, List.range_add]; rfl
        have hsum_le : ∀ (N : ℕ) (f g : ℕ → ℕ), (∀ idx < N, f idx ≤ g idx) →
            ((List.range N).map f).sum ≤ ((List.range N).map g).sum := by
          intro N f g hfg
          induction N with
          | zero => simp
          | succ N ihN =>
            rw [List.range_succ, List.map_append, List.map_append,
              List.sum_append, List.sum_append, List.map_singleton, List.map_singleton,
              List.sum_singleton, List.sum_singleton]
            have h1 := ihN (fun idx h => hfg idx (by omega))
            have h2 := hfg N (Nat.lt_succ_self N)
            omega
        have hsum_X : 3 * d ≤ ((List.range d).map fun idx =>
            lens.getD (pOff k + (3 + idx)) 0).sum := by
          have h1 := hsum_le d (fun _ => 3) (fun idx => lens.getD (pOff k + (3 + idx)) 0)
            (fun idx h => by rw [List.getD_eq_getElem _ _ (by omega)]; exact hlbX idx h)
          simpa [List.map_const', Nat.mul_comm] using h1
        have hsum_Y : 3 * d + outDegreeCount NG.edges k ≤ ((List.range d).map fun idx =>
            lens.getD (pOff k + (3 + d + idx)) 0).sum := by
          have h1 := hsum_le d
            (fun idx => 3 + (decide ((NG.edges.getD (incK.getD idx 0) (0, 0)).1 = k)).toNat)
            (fun idx => lens.getD (pOff k + (3 + d + idx)) 0)
            (fun idx h => by
              rw [List.getD_eq_getElem lens 0 (by omega), List.getD_eq_getElem incK 0 h]
              exact hlbY idx h)
          have h3 : ((List.range d).map fun idx =>
              3 + (decide ((NG.edges.getD (incK.getD idx 0) (0, 0)).1 = k)).toNat).sum =
              3 * d + outDegreeCount NG.edges k := by
            have hof : ∀ l : List ℕ,
                ((List.range l.length).map fun idx =>
                  3 + (decide ((NG.edges.getD (l.getD idx 0) (0, 0)).1 = k)).toNat).sum =
                3 * l.length + l.countP (fun j => decide ((NG.edges.getD j (0, 0)).1 = k)) := by
              intro l
              induction l with
              | nil => simp
              | cons a l ihl =>
                rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
                  List.map_map, List.countP_cons]
                have hcongr : ((List.range l.length).map
                    ((fun idx => 3 + (decide ((NG.edges.getD ((a :: l).getD idx 0) (0, 0)).1 =
                      k)).toNat) ∘ Nat.succ)) =
                    ((List.range l.length).map fun idx =>
                      3 + (decide ((NG.edges.getD (l.getD idx 0) (0, 0)).1 = k)).toNat) :=
                  List.map_congr_left fun idx _ => by simp
                rw [hcongr, ihl]
                simp only [List.getD_cons_zero]
                cases decide ((NG.edges.getD a (0, 0)).1 = k) <;> simp <;> omega
            exact hof incK
          rw [h3] at h1
          exact h1
        have hmap_split : ((List.range (3 + d + d)).map fun r => lens.getD (pOff k + r) 0).sum =
            lens[pOff k + 0]'(by omega) + lens[pOff k + 1]'(by omega) +
              lens[pOff k + 2]'(by omega) +
              ((List.range d).map fun idx => lens.getD (pOff k + (3 + idx)) 0).sum +
              ((List.range d).map fun idx => lens.getD (pOff k + (3 + d + idx)) 0).sum := by
          rw [hrange_split, List.map_append, List.map_append, List.sum_append,
            List.sum_append, List.map_map, List.map_map]
          have h1 : (List.map (fun r => lens.getD (pOff k + r) 0) [0, 1, 2]).sum =
              lens[pOff k + 0]'(by omega) + lens[pOff k + 1]'(by omega) +
                lens[pOff k + 2]'(by omega) := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              List.getD_eq_getElem lens 0 (by omega : pOff k + 0 < lens.length),
              List.getD_eq_getElem lens 0 (by omega : pOff k + 1 < lens.length),
              List.getD_eq_getElem lens 0 (by omega : pOff k + 2 < lens.length)]
            omega
          rw [h1]
          rfl
        rw [hmap_split]
        omega
    have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
        (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with | nil => simp | cons a l ih => simp [ih]; omega
    have hsum_mul : ∀ (l : List ℕ) (c : ℕ) (f : ℕ → ℕ),
        (l.map fun x => c * f x).sum = c * (l.map f).sum := by
      intro l c f; induction l with | nil => simp | cons a l ih => simp [ih, Nat.mul_add]
    have htot := hP_ind n (le_refl _)
    rw [hpOff_end, hsum_add, hsum_add, hsum_mul, sum_length_incEdgeIndices NG,
      sum_outDegreeCount NG] at htot
    simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at htot
    omega
  -- 2. Q-part lower bound: ≥ 3m
  have hQ_lb : 3 * m ≤ ((lens.drop csP.length).take m).sum := by
    rw [hsum_range lens csP.length m (by omega)]
    have hQ_each : ∀ j (hj : j < m), 3 ≤ lens[csP.length + j]'(by omega) := by
      intro j hj
      simp only [lens, List.getElem_map]
      have h2 := seg_len_ge_two_of_not_infix hqs hmod hsegs_len hqs_eq hflat
        (r := csP.length + j) (by omega)
        (by rw [hcs_Q j hj]; rfl)
        (fun r' hr' hinf => by
          rw [hcs_Q j hj] at hinf
          dsimp only at hinf
          by_cases hP : r' < csP.length
          · rw [hcs_P r' hP] at hinf
            exact not_infix_e3_of_mem_chunksP (List.getElem_mem hP) hinf
          · set j' := r' - csP.length
            have hj' : j' < j := by omega
            have hr'_eq : r' = csP.length + j' := by omega
            have hinf' : [symEdge j, symEdge j, symEdge j] <:+:
                (cs[csP.length + j']'(by omega)).1 := by
              have : cs[r']'(by omega) = cs[csP.length + j']'(by omega) := by congr 1
              rwa [← this]
            rw [hcs_Q j' (Nat.lt_trans hj' hj)] at hinf'
            have hm := hinf'.subset (show symEdge j ∈ [symEdge j, symEdge j, symEdge j] by simp)
            have hjj : j = j' := by simpa using hm
            omega)
      omega
    have hsum_le : ∀ N, N ≤ m → 3 * N ≤
        ((List.range N).map fun j => lens.getD (csP.length + j) 0).sum := by
      intro N hN
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, List.getD_eq_getElem _ _ (by omega)]
        have h1 := ihN (by omega)
        have h2 := hQ_each N (by omega)
        omega
    exact hsum_le m (le_refl _)
  -- 3. R-part lower bound + mod-3 property for every i < n
  have hR_prop : ∀ i (hi : i < n),
      let r := csP.length + m + i
      let seg := segs[r]'(by omega)
      2 * (incEdgeIndices NG.edges i).length + 3 ≤ seg.length + 1 ∧
        (seg.length + 1 = 2 * (incEdgeIndices NG.edges i).length + 3 →
          ∀ k ≤ seg.length, (seg.take k).flatten.length % 3 = 0) := by
    intro i hi
    set r := csP.length + m + i
    have hr_cs : r < cs.length := by omega
    have hr_seg : r < segs.length := by omega
    have hseg_flat : (segs[r]'hr_seg).flatten = blockRBody NG.edges i := by
      have h0 := hflat r hr_cs
      rwa [hcs_R i hi] at h0
    have hstep : ∀ k (hk : k < (segs[r]'hr_seg).length),
        ((segs[r]'hr_seg)[k]'hk).length ≤ 3 ∨
          (((segs[r]'hr_seg)[k]'hk).length = 4 ∧
            ((segs[r]'hr_seg).take k).flatten.length % 3 = 1) := by
      intro k hk
      by_cases hle3 : ((segs[r]'hr_seg)[k]'hk).length ≤ 3
      · exact Or.inl hle3
      · right
        have hge4 : 4 ≤ ((segs[r]'hr_seg)[k]'hk).length := by omega
        set q := (segs[r]'hr_seg)[k]'hk
        set p := ((segs[r]'hr_seg).take k).flatten.length
        have hsplit_seg : blockRBody NG.edges i =
            ((segs[r]'hr_seg).take k).flatten ++ q ++ ((segs[r]'hr_seg).drop (k + 1)).flatten := by
          rw [← hseg_flat]
          have h1 : segs[r]'hr_seg =
              (segs[r]'hr_seg).take k ++ q :: (segs[r]'hr_seg).drop (k + 1) := by
            rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
          conv_lhs => rw [h1]
          simp [List.flatten_append, List.append_assoc]
        have hp_bound : p + q.length ≤ (blockRBody NG.edges i).length := by
          rw [hsplit_seg]; simp [p]
        have hq_get : ∀ d (hd : d < q.length),
            (blockRBody NG.edges i)[p + d]'(by omega) = q[d]'hd := by
          intro d hd
          apply Option.some.inj
          have h2 := congrArg (fun l => l[p + d]?) hsplit_seg
          rw [List.getElem?_eq_getElem (by omega), List.append_assoc,
            List.getElem?_append_right (Nat.le_add_right _ _),
            show p + d - ((segs[r]'hr_seg).take k).flatten.length = d by simp [p],
            List.getElem?_append_left hd, List.getElem?_eq_getElem hd] at h2
          exact h2
        rcases infix_of_seg_phrase_gt_one hqs hmod hsegs_len hqs_eq hflat hr_cs hk
            (Nat.lt_of_lt_of_le (by decide : 1 < 4) hge4) with ⟨r', hr', hinf⟩ | hself
        · by_cases hPQ : r' < csP.length + m
          · exfalso
            have hmemPQ : cs[r']'(by omega) ∈ csP ++ csQ := by
              have hlenPQ : (csP ++ csQ).length = csP.length + m := by simp [hcsQ_len]
              have : cs[r']'(by omega) = (csP ++ csQ)[r']'(by omega) := by
                apply Option.some.inj
                rw [← List.getElem?_eq_getElem, hcs_def, List.append_assoc (csP ++ csQ),
                  List.getElem?_append_left (by omega), List.getElem?_eq_getElem]
              rw [this]
              exact List.getElem_mem (by omega)
            have h3 := mem_chunk_P_or_Q_len3 n NG.edges hmemPQ
            have hle_inf := hinf.length_le
            change q.length ≤ (cs[r']'(by omega)).1.length at hle_inf
            omega
          · set i' := r' - (csP.length + m)
            have hi' : i' < i := by omega
            have hr'_eq : r' = csP.length + m + i' := by omega
            have hinf' : q <:+: blockRBody NG.edges i' := by
              have hcs_r' : cs[r']'(by omega) = cs[csP.length + m + i']'(by omega) := by congr 1
              rw [hcs_r', hcs_R i' (Nat.lt_trans hi' hi)] at hinf
              exact hinf
            have hvfree : ∀ (d : ℕ) (hd : d < q.length),
                (blockRBody NG.edges i)[p + d]'(by omega) ≠ symVertex i := by
              intro d hd hveq
              have hv_in_q : symVertex i ∈ q := by
                rw [← hveq, hq_get d hd]
                exact List.getElem_mem hd
              exact absurd (blockRBody_mem_vertex_eq (hinf'.subset hv_in_q)) (by omega)
            exact blockRBody_vfree_len4 hge4 hp_bound hvfree
        · exfalso
          obtain ⟨s, t, hEq⟩ := hself
          have hq4 : 4 ≤ q.length := hge4
          have hq_len : s.length + 4 ≤ (blockRBody NG.edges i).length := by
            have := congrArg List.length hEq; simp only [List.length_append] at this
            change s.length + q.length + t.length = p at this
            omega
          have hsp : s.length < p := by
            have := congrArg List.length hEq; simp only [List.length_append] at this
            change s.length + q.length + t.length = p at this
            omega
          have heq4 : ∀ (d : ℕ) (hd : d < 4),
              (blockRBody NG.edges i)[p + d]'(by omega) =
                (blockRBody NG.edges i)[s.length + d]'(by omega) := by
            intro d hd
            have h1 := hq_get d (by omega)
            have h2 : (blockRBody NG.edges i)[s.length + d]'(by omega) = q[d]'(by omega) := by
              apply Option.some.inj
              have hget1 := congrArg (fun l => l[s.length + d]?) hsplit_seg
              have hlt_p : s.length + d < p := by
                have := congrArg List.length hEq; simp only [List.length_append] at this
                change s.length + q.length + t.length = p at this
                omega
              have hEq' : s ++ q ++ t = ((segs[r]'hr_seg).take k).flatten := hEq
              rw [List.getElem?_eq_getElem (by omega), List.append_assoc,
                List.getElem?_append_left hlt_p, ← hEq', List.append_assoc,
                List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at hget1
              exact hget1
            exact h1.trans h2.symm
          have := blockRBody_len4_pos_unique (by omega) hq_len heq4
          omega
    have hmod3 := seg_R_mod3_bound (d := (incEdgeIndices NG.edges i).length)
      (by rw [hseg_flat, length_blockRBody]) hstep
    dsimp only
    have hr_def : segs[csP.length + m + i]'(by omega) = segs[r]'hr_seg := rfl
    rw [hr_def]
    exact ⟨by omega, fun heq => hmod3.2 (by omega)⟩
  -- 4. Define V' and E', lower bound R and S sums, and extract vertex cover U
  let V' : Finset ℕ := (Finset.range n).filter fun i =>
    if h : i < n then
      2 * (incEdgeIndices NG.edges i).length + 4 ≤ (segs[csP.length + m + i]'(by omega)).length + 1
    else false
  let E' : Finset ℕ := (Finset.range m).filter fun j =>
    if h : j < m then
      3 ≤ (segs[csP.length + m + n + j]'(by omega)).length + 1
    else false
  have hR_lb : 3 * n + 4 * m + V'.card ≤ ((lens.drop (csP.length + m)).take n).sum := by
    rw [hsum_range lens (csP.length + m) n (by omega)]
    have hV_sum : ∀ N ≤ n,
        ((List.range N).map fun i => 3 + 2 * (incEdgeIndices NG.edges i).length).sum +
          ((List.range N).map fun i => (decide (i ∈ V')).toNat).sum ≤
        ((List.range N).map fun i => lens.getD (csP.length + m + i) 0).sum := by
      intro N hN
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [List.range_succ, List.map_append, List.map_append, List.map_append,
          List.map_singleton, List.map_singleton, List.map_singleton,
          List.sum_append, List.sum_append, List.sum_append,
          List.sum_singleton, List.sum_singleton, List.sum_singleton,
          List.getD_eq_getElem _ _ (by omega)]
        have h1 := ihN (by omega)
        have hN_lt : N < n := by omega
        have hR_N := (hR_prop N hN_lt).1
        have hlens_N : lens[csP.length + m + N]'(by omega) =
            (segs[csP.length + m + N]'(by omega)).length + 1 := by simp [lens]
        rw [hlens_N]
        by_cases hNV : N ∈ V'
        · have hNV' := hNV
          simp only [V', Finset.mem_filter, Finset.mem_range, hN_lt, ↓reduceDIte] at hNV'
          simp only [decide_eq_true hNV, Bool.toNat_true]
          omega
        · simp only [decide_eq_false hNV, Bool.toNat_false]
          omega
    have hV_card : ((List.range n).map fun i => (decide (i ∈ V')).toNat).sum = V'.card := by
      have hcount : ((List.range n).map fun i => (decide (i ∈ V')).toNat).sum =
          (List.range n).countP (fun i => decide (i ∈ V')) := by
        induction List.range n with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
          cases decide (a ∈ V') <;> simp [Nat.add_comm]
      rw [hcount, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      congr 1; ext v
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hv => ⟨Finset.mem_range.mp (Finset.mem_filter.mp hv).1, hv⟩⟩
    have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
        (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with | nil => simp | cons a l ih => simp [ih]; omega
    have hsum_mul : ∀ (l : List ℕ) (c : ℕ) (f : ℕ → ℕ),
        (l.map fun x => c * f x).sum = c * (l.map f).sum := by
      intro l c f; induction l with | nil => simp | cons a l ih => simp [ih, Nat.mul_add]
    have htot := hV_sum n (le_refl _)
    rw [hV_card, hsum_add, hsum_mul, sum_length_incEdgeIndices NG] at htot
    simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at htot
    omega
  have hS_ge1 : ∀ j (hj : j < m), 1 ≤ (segs[csP.length + m + n + j]'(by omega)).length := by
    intro j hj
    by_contra h0
    have hnil : segs[csP.length + m + n + j]'(by omega) = [] :=
      List.eq_nil_of_length_eq_zero (by omega)
    have hfl := hflat (csP.length + m + n + j) (by omega)
    rw [hnil, hcs_S j hj] at hfl
    simp at hfl
  have hS_lb : 2 * m + E'.card ≤ ((lens.drop (csP.length + m + n)).take m).sum := by
    rw [hsum_range lens (csP.length + m + n) m (by omega)]
    have hE_sum : ∀ N ≤ m,
        2 * N + ((List.range N).map fun j => (decide (j ∈ E')).toNat).sum ≤
        ((List.range N).map fun j => lens.getD (csP.length + m + n + j) 0).sum := by
      intro N hN
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [List.range_succ, List.map_append, List.map_append, List.map_singleton,
          List.map_singleton, List.sum_append, List.sum_append, List.sum_singleton,
          List.sum_singleton, List.getD_eq_getElem _ _ (by omega)]
        have h1 := ihN (by omega)
        have hN_lt : N < m := by omega
        have hge := hS_ge1 N hN_lt
        have hlens_N : lens[csP.length + m + n + N]'(by omega) =
            (segs[csP.length + m + n + N]'(by omega)).length + 1 := by simp [lens]
        rw [hlens_N]
        by_cases hNE : N ∈ E'
        · have hNE' := hNE
          simp only [E', Finset.mem_filter, Finset.mem_range, hN_lt, ↓reduceDIte] at hNE'
          simp only [decide_eq_true hNE, Bool.toNat_true]
          omega
        · simp only [decide_eq_false hNE, Bool.toNat_false]
          omega
    have hE_card : ((List.range m).map fun j => (decide (j ∈ E')).toNat).sum = E'.card := by
      have hcount : ((List.range m).map fun j => (decide (j ∈ E')).toNat).sum =
          (List.range m).countP (fun j => decide (j ∈ E')) := by
        induction List.range m with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
          cases decide (a ∈ E') <;> simp [Nat.add_comm]
      rw [hcount, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      congr 1; ext v
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hv => ⟨Finset.mem_range.mp (Finset.mem_filter.mp hv).1, hv⟩⟩
    have htot := hE_sum m (le_refl _)
    rw [hE_card] at htot
    exact htot
  -- Extract a valid vertex cover U of cardinality ≤ V'.card + E'.card
  let U : Finset ℕ := V' ∪ E'.image (fun j => (NG.edges.getD j (0, 0)).1)
  have hU_card : U.card ≤ V'.card + E'.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hU_cov : IsNormVertexCover NG U := by
    refine ⟨?_, ?_⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with hvV | hvE
      · exact Finset.mem_range.mp (Finset.mem_filter.mp hvV).1
      · obtain ⟨j, hjE, rfl⟩ := Finset.mem_image.mp hvE
        have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hjE).1
        rw [List.getD_eq_getElem _ _ hj_lt]
        have hlt := NG.edges_lt (NG.edges[j]'hj_lt) (List.getElem_mem hj_lt)
        exact Nat.lt_trans hlt.1 hlt.2
    · intro e he
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp he
      by_cases hjE : j ∈ E'
      · left
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjE, ?_⟩)
        rw [List.getD_eq_getElem _ _ hj_lt]
      · set rS := csP.length + m + n + j
        have hrS_cs : rS < cs.length := by omega
        have hrS_seg : rS < segs.length := by omega
        have hS_len1 : (segs[rS]'hrS_seg).length = 1 := by
          have hge := hS_ge1 j hj_lt
          have hnot3 : ¬ (3 ≤ (segs[rS]'hrS_seg).length + 1) := by
            intro h3; apply hjE
            have hj_m : j < m := hj_lt
            simp only [E', Finset.mem_filter, Finset.mem_range]
            exact ⟨hj_m, by simpa [hj_m] using h3⟩
          have hge' : 1 ≤ (segs[rS]'hrS_seg).length := hge
          omega
        have hseg_eq : segs[rS]'hrS_seg = [[symDollar, symEdge j, symEdge j, symEdge j]] := by
          match h : segs[rS]'hrS_seg, hS_len1 with
          | [u], _ =>
            have hfl := hflat rS hrS_cs
            rw [h, hcs_S j hj_lt] at hfl
            simpa using hfl
        obtain ⟨r', hr', k, hk_le, hsuf⟩ :=
          suffix_of_seg_singleton_gt_one hqs hmod hsegs_len hqs_eq hflat hrS_cs hseg_eq (by simp)
        -- r' cannot be in P or Q (body length 3 < 4)
        have hr'_ge_PQ : csP.length + m ≤ r' := by
          by_contra hlt
          have hmemPQ : cs[r']'(by omega) ∈ csP ++ csQ := by
            have hlenPQ : (csP ++ csQ).length = csP.length + m := by simp [hcsQ_len]
            have : cs[r']'(by omega) = (csP ++ csQ)[r']'(by omega) := by
              apply Option.some.inj
              rw [← List.getElem?_eq_getElem, hcs_def, List.append_assoc (csP ++ csQ),
                List.getElem?_append_left (by omega), List.getElem?_eq_getElem]
            rw [this]
            exact List.getElem_mem (by omega)
          have h3 := mem_chunk_P_or_Q_len3 n NG.edges hmemPQ
          have hpre : ((segs[r']'(by omega)).take k).flatten <+: (cs[r']'(by omega)).1 := by
            rw [← hflat r' (by omega)]
            exact List.IsPrefix.flatten (List.take_prefix k _)
          have h4 := hsuf.length_le.trans hpre.length_le
          simp only [List.length_cons, List.length_nil] at h4
          omega
        -- r' cannot be in S_{j'} for j' < j (different edge symbol)
        have hr'_lt_S : r' < csP.length + m + n := by
          by_contra hge
          set j' := r' - (csP.length + m + n)
          have hj' : j' < j := by omega
          have hr'_eq : r' = csP.length + m + n + j' := by omega
          have hpre : ((segs[r']'(by omega)).take k).flatten <+: (cs[r']'(by omega)).1 := by
            rw [← hflat r' (by omega)]
            exact List.IsPrefix.flatten (List.take_prefix k _)
          have hm := hpre.subset (hsuf.subset (show symEdge j ∈
            [symDollar, symEdge j, symEdge j, symEdge j] by simp))
          have hcs_r' : cs[r']'(by omega) = cs[csP.length + m + n + j']'(by omega) := by congr 1
          rw [hcs_r', hcs_S j' (Nat.lt_trans hj' hj_lt)] at hm
          have hjj : j = j' := by simpa using hm
          omega
        -- Therefore r' = csP.length + m + i for some i < n
        set i := r' - (csP.length + m)
        have hi : i < n := by omega
        have hr'_eq : r' = csP.length + m + i := by omega
        have hpre : ((segs[r']'(by omega)).take k).flatten <+: blockRBody NG.edges i := by
          have h1 : ((segs[r']'(by omega)).take k).flatten <+: (cs[r']'(by omega)).1 := by
            rw [← hflat r' (by omega)]
            exact List.IsPrefix.flatten (List.take_prefix k _)
          have hcs_r' : cs[r']'(by omega) = cs[csP.length + m + i]'(by omega) := by congr 1
          rwa [hcs_r', hcs_R i hi] at h1
        have htake_eq : ((segs[r']'(by omega)).take k).flatten =
            (blockRBody NG.edges i).take (((segs[r']'(by omega)).take k).flatten.length) :=
          isPrefix_eq_take hpre
        rw [htake_eq] at hsuf
        obtain ⟨hj_inc, hmod2⟩ := blockRBody_dollar_e3_pos hpre.length_le hsuf
        have hi_in_V' : i ∈ V' := by
          simp only [V', Finset.mem_filter, Finset.mem_range]
          refine ⟨hi, ?_⟩
          simp only [hi, ↓reduceDIte]
          have ⟨hgeR, hmod0⟩ := hR_prop i hi
          by_contra hlt4
          have heq3 : (segs[csP.length + m + i]'(by omega)).length + 1 =
              2 * (incEdgeIndices NG.edges i).length + 3 := by omega
          have hseg_eq' : segs[r']'(by omega) = segs[csP.length + m + i]'(by omega) := by congr 1
          have h0 := hmod0 heq3 k (hseg_eq' ▸ hk_le)
          have h0' : ((segs[r']'(by omega)).take k).flatten.length % 3 = 0 := by
            rwa [hseg_eq']
          omega
        obtain ⟨_, hinc_eq⟩ := mem_incEdgeIndices_iff.mp hj_inc
        rcases hinc_eq with h1 | h2
        · exact Or.inl (h1 ▸ Finset.mem_union_left _ hi_in_V')
        · exact Or.inr (h2 ▸ Finset.mem_union_left _ hi_in_V')
  have htau : normVertexCoverNum NG ≤ V'.card + E'.card :=
    (normVertexCoverNum_le_of_isNormVertexCover hU_cov).trans hU_card
  omega

/-- **Exact combinatorial identity (`arXiv:2302.02586` Section 3)**:
`z_end(W_G) = 13n + 22m + τ_G` for every normalized simple graph `G`. -/
theorem optLZEndSize_reductionWord (NG : NormGraph) :
    optLZEndSize (reductionWord NG) =
      13 * NG.numVerts + 22 * NG.edges.length + normVertexCoverNum NG := by
  apply le_antisymm (optLZEndSize_reductionWord_le NG)
  obtain ⟨qs, hqs, hlen⟩ := exists_isLZEndParsing_optLZEndSize (reductionWord NG)
  rw [← hlen]
  exact le_length_of_isLZEndParsing_reductionWord NG hqs

/-- Strict-inequality form stated in `arXiv:2302.02586` Section 3 (lines 259–260):
`z_end(W_G) < 13n + 22m + k ↔ τ_G < k`. -/
theorem optLZEndSize_reductionWord_lt_iff (NG : NormGraph) (k : ℕ) :
    optLZEndSize (reductionWord NG) < 13 * NG.numVerts + 22 * NG.edges.length + k ↔
      normVertexCoverNum NG < k := by
  rw [optLZEndSize_reductionWord]
  omega

/-! ### Figure 2 Witness (`K_3`, `τ(K_3) = 2`, `z_end(W_{K_3}) = 107`) -/

/-- The complete graph `K_3` on `3` vertices from Figure 2 (`fig:gadget`) of `arXiv:2302.02586`. -/
def fig2K3Graph : NormGraph where
  numVerts := 3
  edges := [(0, 1), (1, 2), (0, 2)]
  edges_nodup := by decide
  edges_lt := by decide

/-- The vertex cover number of `K_3` is `2`. -/
theorem normVertexCoverNum_fig2K3 : normVertexCoverNum fig2K3Graph = 2 := by
  apply le_antisymm
  · have hcov : IsNormVertexCover fig2K3Graph {0, 2} := by
      refine ⟨by decide, ?_⟩
      intro e he
      simp only [fig2K3Graph, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide
    exact normVertexCoverNum_le_of_isNormVertexCover hcov
  · obtain ⟨U, hU, hcard⟩ := exists_isNormVertexCover_normVertexCoverNum fig2K3Graph
    rw [← hcard]
    by_contra hlt
    have hle1 : U.card ≤ 1 := by omega
    have h01 : 0 ∈ U ∨ 1 ∈ U := hU.2 (0, 1) (by simp [fig2K3Graph])
    have h12 : 1 ∈ U ∨ 2 ∈ U := hU.2 (1, 2) (by simp [fig2K3Graph])
    have h02 : 0 ∈ U ∨ 2 ∈ U := hU.2 (0, 2) (by simp [fig2K3Graph])
    have h2_le : ∀ a b : ℕ, a ≠ b → a ∈ U → b ∈ U → 2 ≤ U.card := fun a b hne ha hb => by
      have hsub : ({a, b} : Finset ℕ) ⊆ U := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard2 : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hne
      exact hcard2 ▸ Finset.card_le_card hsub
    rcases h01 with h0 | h1
    · rcases h12 with h1 | h2
      · exact absurd (h2_le 0 1 (by decide) h0 h1) (by omega)
      · exact absurd (h2_le 0 2 (by decide) h0 h2) (by omega)
    · rcases h02 with h0 | h2
      · exact absurd (h2_le 0 1 (by decide) h0 h1) (by omega)
      · exact absurd (h2_le 1 2 (by decide) h1 h2) (by omega)

/-- For Figure 2's complete graph `K_3` (`n = 3`, `m = 3`, `τ = 2`), the optimal LZ-End parsing
of `W_{K_3}` has exact size `13 * 3 + 22 * 3 + 2 = 107`. -/
theorem optLZEndSize_fig2K3 : optLZEndSize (reductionWord fig2K3Graph) = 107 := by
  rw [optLZEndSize_reductionWord, normVertexCoverNum_fig2K3]
  rfl

end Papers.arxiv_2302_02586
