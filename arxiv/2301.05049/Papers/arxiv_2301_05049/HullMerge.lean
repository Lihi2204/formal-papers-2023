module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, Maria Saumell, "On Voronoi
   visibility maps of 1.5D terrains with multiple viewpoints", arXiv:2301.05049,
   https://arxiv.org/abs/2301.05049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05049.UpperBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Convex Hull Merging and Discarded Concave Tails

This module merges two horizontally separated AVL `HullTree`s via `Terrain.findBridge`, producing
the merged upper convex hull together with the discarded concave tails `dL` and `dR` satisfying
exact edge conservation `(|H_u| - 1) + (|dL| - 1) + (|dR| - 1) = (|H_L| - 1) + (|H_R| - 1) + 1`.

## Main definitions

* `Terrain.HullMergeResult`, `Terrain.mergeHulls`.

## Main results

* `Terrain.mergeHulls_spec`: verified `O((h_L + h_R)^2 + |dL| + |dR|)` hull merge with concavity,
  half-plane dominance, vertex partition, and exact edge conservation.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean

namespace Terrain

variable {n : ℕ}

/-! ### Merging Two `HullTree`s and Extracting Discarded Concave Tails -/

/-- Result of merging left and right upper hulls: merged `HullTree`, bridge endpoints `(a, b)`,
and discarded concave tails `dL` (starting at `a`) and `dR` (ending at `b`). -/
structure HullMergeResult (n : ℕ) where
  /-- Merged upper convex hull tree. -/
  merged : HullTree n
  /-- Left bridge endpoint (`∈ H_L` and `dL[0] = bridgeL`). -/
  bridgeL : Fin n
  /-- Right bridge endpoint (`∈ H_R` and `dR[last] = bridgeR`). -/
  bridgeR : Fin n
  /-- Discarded right tail of `H_L`, starting at `bridgeL` (strictly concave). -/
  dL : Array (Fin n)
  /-- Discarded left head of `H_R`, ending at `bridgeR` (strictly concave). -/
  dR : Array (Fin n)

/-- Merge two horizontally separated `HullTree`s in `O((hL + hR)^2 + |dL| + |dR|)` ticks. -/
noncomputable def mergeHulls (T : Terrain n) (xSep : ℝ) (tL tR : HullTree n) :
    TimeM ℕ (HullMergeResult n) :=
  T.findBridge xSep tL tR >>= fun p ↦
    tL.splitLe p.1 >>= fun spL ↦
      tR.splitLt p.2 >>= fun spR ↦
        HullTree.join spL.1 spR.2 >>= fun merged ↦
          spL.2.toListM >>= fun tailList ↦
            spR.1.toListM >>= fun headList ↦
              TimeM.tick (tailList.length + headList.length + 2) >>= fun _ ↦
                pure {
                  merged := merged
                  bridgeL := p.1
                  bridgeR := p.2
                  dL := (p.1 :: tailList).toArray
                  dR := (headList ++ [p.2]).toArray
                }

private theorem isConcaveHull_of_sublist (T : Terrain n) {h s : List (Fin n)}
    (hc : IsConcaveHull T h) (hne : s ≠ [])
    (hcont : ∃ pre suf, h = pre ++ s ++ suf) :
    IsConcaveHull T s := by
  obtain ⟨pre, suf, heq⟩ := hcont
  refine ⟨hne, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h1 : h[pre.length + i]'(by rw [heq]; simp; omega) = s[i] := by
      simp only [heq, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      simp
    have h2 : h[pre.length + i + 1]'(by rw [heq]; simp; omega) = s[i + 1] := by
      simp only [heq, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have : pre.length + i + 1 - pre.length = i + 1 := by omega
      simp [this]
    rw [← h1, ← h2]
    exact hc.2.1 (pre.length + i) (by rw [heq]; simp; omega)
  · have h0 : h[pre.length + i]'(by rw [heq]; simp; omega) = s[i] := by
      simp only [heq, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      simp
    have h1 : h[pre.length + i + 1]'(by rw [heq]; simp; omega) = s[i + 1] := by
      simp only [heq, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have : pre.length + i + 1 - pre.length = i + 1 := by omega
      simp [this]
    have h2 : h[pre.length + i + 2]'(by rw [heq]; simp; omega) = s[i + 2] := by
      simp only [heq, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have : pre.length + i + 2 - pre.length = i + 2 := by omega
      simp [this]
    rw [← h0, ← h1, ← h2]
    exact hc.2.2 (pre.length + i) (by rw [heq]; simp; omega)

private theorem split_sorted_at_mem {α : Type*} [LinearOrder α] {l : List α}
    (hpw : l.Pairwise (· < ·)) {a : α} (ha : a ∈ l) :
    ∃ pre suf : List α,
      l = pre ++ a :: suf ∧
      l.filter (fun v ↦ decide (v ≤ a)) = pre ++ [a] ∧
      l.filter (fun v ↦ decide (a < v)) = suf ∧
      l.filter (fun v ↦ decide (v < a)) = pre ∧
      l.filter (fun v ↦ decide (a ≤ v)) = a :: suf := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hcons := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hgt : ∀ v ∈ xs, a < v := hcons.1
      refine ⟨[], xs, rfl, ?_, ?_, ?_, ?_⟩
      · have hnil : xs.filter (fun v ↦ decide (v ≤ a)) = [] :=
          List.filter_eq_nil_iff.mpr fun v hv ↦ by simp [not_le.mpr (hgt v hv)]
        simp [hnil]
      · simp [List.filter_eq_self.mpr fun v hv ↦ decide_eq_true (hgt v hv)]
      · have hnil : xs.filter (fun v ↦ decide (v < a)) = [] :=
          List.filter_eq_nil_iff.mpr fun v hv ↦ by simp [not_lt.mpr (le_of_lt (hgt v hv))]
        simp [hnil]
      · simp [List.filter_eq_self.mpr fun v hv ↦ decide_eq_true (le_of_lt (hgt v hv))]
    · have hxa : x < a := hcons.1 a hmem
      obtain ⟨pre, suf, heq, h1, h2, h3, h4⟩ := ih hcons.2 hmem
      refine ⟨x :: pre, suf, by simp [heq], ?_, ?_, ?_, ?_⟩
      · simp [decide_eq_true (le_of_lt hxa), h1]
      · simp [decide_eq_false (not_lt.mpr (le_of_lt hxa)), h2]
      · simp [decide_eq_true hxa, h3]
      · simp [decide_eq_false (not_le.mpr hxa), h4]

private theorem isConcaveHull_bridge_append (T : Terrain n)
    {hL hR preL sufL preR sufR : List (Fin n)} {a b : Fin n}
    (hcL : IsConcaveHull T hL) (hcR : IsConcaveHull T hR)
    (hpwL : hL.Pairwise (· < ·)) (hpwR : hR.Pairwise (· < ·))
    (heqL : hL = preL ++ a :: sufL) (heqR : hR = preR ++ b :: sufR)
    (hb : T.IsUpperBridge hL hR a b) :
    IsConcaveHull T ((preL ++ [a]) ++ (b :: sufR)) := by
  have hL_pre : IsConcaveHull T (preL ++ [a]) :=
    T.isConcaveHull_of_sublist hcL (by simp) ⟨[], sufL, by simpa using heqL⟩
  have hR_suf : IsConcaveHull T (b :: sufR) :=
    T.isConcaveHull_of_sublist hcR (by simp) ⟨preR, [], by simpa using heqR⟩
  have hlenL : (preL ++ [a]).length = preL.length + 1 := by simp
  refine ⟨by simp, ?_, ?_⟩
  · intro i hi
    by_cases h1 : i + 1 < (preL ++ [a]).length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hL_pre.2.1 i h1
    · by_cases h2 : i < (preL ++ [a]).length
      · have hieq : i = preL.length := by omega
        have hLHS : ((preL ++ [a]) ++ (b :: sufR))[i]'(by omega) = a := by
          rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]; simp [hieq]
        have hRHS : ((preL ++ [a]) ++ (b :: sufR))[i + 1]'hi = b := by
          rw [List.getElem_append_right (by omega)]
          simp [hieq]
        rw [hLHS, hRHS]; exact hb.2.2.1
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hsub : i + 1 - (preL ++ [a]).length = (i - (preL ++ [a]).length) + 1 := by omega
        simp only [hsub]
        exact hR_suf.2.1 (i - (preL ++ [a]).length) (by simp at hi ⊢; omega)
  · intro i hi
    by_cases h1 : i + 2 < (preL ++ [a]).length
    · simp only [List.getElem_append_left (show i < (preL ++ [a]).length by omega),
        List.getElem_append_left (show i + 1 < (preL ++ [a]).length by omega),
        List.getElem_append_left h1]
      exact hL_pre.2.2 i h1
    · by_cases h2 : i + 1 < (preL ++ [a]).length
      · have hieq : i + 1 = preL.length := by omega
        simp only [List.getElem_append_left (show i < (preL ++ [a]).length by omega),
          List.getElem_append_left h2,
          List.getElem_append_right (show (preL ++ [a]).length ≤ i + 2 by omega)]
        have h0 : i + 2 - (preL ++ [a]).length = 0 := by omega
        simp only [h0, List.getElem_cons_zero]
        have hget1 : (preL ++ [a])[i + 1]'h2 = a := by
          rw [List.getElem_append_right (by omega)]; simp [hieq]
        have hget0 : (preL ++ [a])[i]'(by omega) = preL[i]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [hget1, hget0]
        have hv_mem : preL[i]'(by omega) ∈ hL := by
          rw [heqL]; exact List.mem_append_left _ (List.getElem_mem _)
        have hv_lt : preL[i]'(by omega) < a :=
          (List.pairwise_append.mp (heqL ▸ hpwL)).2.2 _ (List.getElem_mem _) a
            (List.mem_cons_self ..)
        have hdx1 : 0 < T.x a - T.x (preL[i]'(by omega)) := sub_pos.mpr (T.x_strictMono hv_lt)
        have hdx2 : 0 < T.x b - T.x a := sub_pos.mpr (T.x_strictMono hb.2.2.1)
        exact (div_lt_div_iff₀ hdx2 hdx1).mpr (hb.2.2.2.1 _ hv_mem hv_lt)
      · by_cases h3 : i < (preL ++ [a]).length
        · have hieq : i = preL.length := by omega
          simp only [List.getElem_append_left h3,
            List.getElem_append_right (show (preL ++ [a]).length ≤ i + 1 by omega),
            List.getElem_append_right (show (preL ++ [a]).length ≤ i + 2 by omega)]
          have h0 : i + 1 - (preL ++ [a]).length = 0 := by omega
          have h1' : i + 2 - (preL ++ [a]).length = 1 := by omega
          simp only [h0, h1', List.getElem_cons_zero]
          have hget0 : (preL ++ [a])[i]'h3 = a := by
            rw [List.getElem_append_right (by omega)]; simp [hieq]
          rw [hget0]
          have hsuf_pos : 0 < sufR.length := by simp at hi; omega
          simp only [List.getElem_cons_succ]
          have hw_mem : sufR[0]'hsuf_pos ∈ hR := by
            rw [heqR]; exact List.mem_append_right _ (List.mem_cons_of_mem b (List.getElem_mem _))
          have hbw : b < sufR[0]'hsuf_pos :=
            (List.pairwise_cons.mp (List.pairwise_append.mp (heqR ▸ hpwR)).2.1).1 _
              (List.getElem_mem hsuf_pos)
          have hdx1 : 0 < T.x b - T.x a := sub_pos.mpr (T.x_strictMono hb.2.2.1)
          have hdx2 : (0 : ℝ) < T.x (sufR[0]'hsuf_pos) - T.x b :=
            sub_pos.mpr (T.x_strictMono hbw)
          exact (div_lt_div_iff₀ hdx2 hdx1).mpr (hb.2.2.2.2.2.2 _ hw_mem hbw)
        · simp only [List.getElem_append_right (show (preL ++ [a]).length ≤ i by omega),
            List.getElem_append_right (show (preL ++ [a]).length ≤ i + 1 by omega),
            List.getElem_append_right (show (preL ++ [a]).length ≤ i + 2 by omega)]
          have hs1 : i + 1 - (preL ++ [a]).length = (i - (preL ++ [a]).length) + 1 := by omega
          have hs2 : i + 2 - (preL ++ [a]).length = (i - (preL ++ [a]).length) + 2 := by omega
          simp only [hs1, hs2]
          exact hR_suf.2.2 (i - (preL ++ [a]).length) (by simp at hi ⊢; omega)

/-- Complete specification of `mergeHulls`: `O((hL + hR)^2 + |dL| + |dR|)` time, AVL validity,
concavity of `merged`, `dL`, `dR`, exact edge conservation, dominance preservation, and exact
vertex partition. -/
theorem mergeHulls_spec (T : Terrain n) {xSep : ℝ} {tL tR : HullTree n}
    (hvL : tL.Valid) (hvR : tR.Valid)
    (hcL : IsConcaveHull T tL.toList) (hcR : IsConcaveHull T tR.toList)
    (hsepL : ∀ v ∈ tL.toList, T.x v ≤ xSep) (hsepR : ∀ w ∈ tR.toList, xSep < T.x w) :
    let res := (T.mergeHulls xSep tL tR).ret
    (T.mergeHulls xSep tL tR).time ≤
      4 * (tL.height + tR.height + 2) ^ 2 + 2 * (res.dL.size + res.dR.size) ∧
    res.merged.Valid ∧
    IsConcaveHull T res.merged.toList ∧
    IsConcaveHull T res.dL.toList ∧
    IsConcaveHull T res.dR.toList ∧
    res.bridgeL < res.bridgeR ∧
    (∃ h0 : 0 < res.dL.size, res.dL[0]'h0 = res.bridgeL) ∧
    (∃ h0 : 0 < res.dR.size, res.dR[res.dR.size - 1]'(by omega) = res.bridgeR) ∧
    (res.merged.toList.length - 1) + (res.dL.size - 1) + (res.dR.size - 1) =
      (tL.toList.length - 1) + (tR.toList.length - 1) + 1 ∧
    (∀ v ∈ tL.toList, (v ≤ res.bridgeL → v ∈ res.merged.toList) ∧
      (res.bridgeL ≤ v → v ∈ res.dL.toList)) ∧
    (∀ w ∈ tR.toList, (res.bridgeR ≤ w → w ∈ res.merged.toList) ∧
      (w ≤ res.bridgeR → w ∈ res.dR.toList)) ∧
    (∀ v ∈ res.merged.toList, v ≤ res.bridgeL ∨ res.bridgeR ≤ v) ∧
    (∀ v ∈ res.dL.toList, v ∈ tL.toList) ∧
    (∀ w ∈ res.dR.toList, w ∈ tR.toList) ∧
    (∀ v ∈ res.merged.toList,
      (v ≤ res.bridgeL → v ∈ tL.toList) ∧ (res.bridgeR ≤ v → v ∈ tR.toList)) ∧
    (∀ (s c : ℝ),
      ((∀ v ∈ res.merged.toList, T.y v < s * T.x v + c) →
        (∀ v ∈ tL.toList, T.y v < s * T.x v + c) ∧ (∀ w ∈ tR.toList, T.y w < s * T.x w + c)) ∧
      ((∀ v ∈ res.merged.toList, T.y v ≤ s * T.x v + c) →
        (∀ v ∈ tL.toList, T.y v ≤ s * T.x v + c) ∧ (∀ w ∈ tR.toList, T.y w ≤ s * T.x w + c))) := by
  intro res
  have hbr := T.findBridge_spec hvL hvR hcL hcR hsepL hsepR
  set a := (T.findBridge xSep tL tR).ret.1
  set b := (T.findBridge xSep tL tR).ret.2
  have hb : T.IsUpperBridge tL.toList tR.toList a b := hbr.2
  have hspL := HullTree.splitLe_spec tL hvL a
  have hspR := HullTree.splitLt_spec tR hvR b
  set leftKeep := (tL.splitLe a).ret.1
  set tailL := (tL.splitLe a).ret.2
  set headR := (tR.splitLt b).ret.1
  set rightKeep := (tR.splitLt b).ret.2
  have hpwL := HullTree.toList_pairwise_lt hvL
  have hpwR := HullTree.toList_pairwise_lt hvR
  obtain ⟨preL, sufL, heqL, hfL1, hfL2, _, _⟩ := split_sorted_at_mem hpwL hb.1
  obtain ⟨preR, sufR, heqR, _, _, hfR1, hfR2⟩ := split_sorted_at_mem hpwR hb.2.1
  have hlk_list : leftKeep.toList = preL ++ [a] := by rw [hspL.2.2.2.1, hfL1]
  have htl_list : tailL.toList = sufL := by rw [hspL.2.2.2.2.1, hfL2]
  have hhr_list : headR.toList = preR := by rw [hspR.2.2.2.1, hfR1]
  have hrk_list : rightKeep.toList = b :: sufR := by rw [hspR.2.2.2.2.1, hfR2]
  have hsep_lr : ∀ u ∈ leftKeep.toList, ∀ w ∈ rightKeep.toList, u < w := fun u hu w hw ↦ by
    have huL : u ∈ tL.toList := by rw [hspL.2.2.2.1, List.mem_filter] at hu; exact hu.1
    have hwR : w ∈ tR.toList := by rw [hspR.2.2.2.2.1, List.mem_filter] at hw; exact hw.1
    exact T.x_strictMono.lt_iff_lt.mp (lt_of_le_of_lt (hsepL u huL) (hsepR w hwR))
  have hjn := HullTree.join_spec leftKeep rightKeep hspL.2.1 hspR.2.2.1 hsep_lr
  have htmL := HullTree.toListM_spec tailL
  have htmR := HullTree.toListM_spec headR
  have hres_merged : res.merged = (HullTree.join leftKeep rightKeep).ret := by
    simp only [res, mergeHulls, TimeM.ret_bind, TimeM.ret_pure, a, b, leftKeep, rightKeep]
  have hres_a : res.bridgeL = a := by simp only [res, mergeHulls, TimeM.ret_bind, TimeM.ret_pure, a]
  have hres_b : res.bridgeR = b := by simp only [res, mergeHulls, TimeM.ret_bind, TimeM.ret_pure, b]
  have hres_dL : res.dL.toList = a :: sufL := by
    simp only [res, mergeHulls, TimeM.ret_bind, TimeM.ret_pure, List.toList_toArray, a, tailL,
      htmL.2, htl_list]
  have hres_dR : res.dR.toList = preR ++ [b] := by
    simp only [res, mergeHulls, TimeM.ret_bind, TimeM.ret_pure, List.toList_toArray, b, headR,
      htmR.2, hhr_list]
  have hmerged_app : res.merged.toList = (preL ++ [a]) ++ (b :: sufR) := by
    rw [hres_merged, hjn.2.2.1, hlk_list, hrk_list]
  have hc_merged : IsConcaveHull T res.merged.toList := by
    rw [hmerged_app]
    exact T.isConcaveHull_bridge_append hcL hcR hpwL hpwR heqL heqR hb
  have hc_dL : IsConcaveHull T res.dL.toList :=
    T.isConcaveHull_of_sublist hcL (by rw [hres_dL]; simp)
      ⟨preL, [], by rw [hres_dL]; simpa using heqL⟩
  have hc_dR : IsConcaveHull T res.dR.toList :=
    T.isConcaveHull_of_sublist hcR (by rw [hres_dR]; simp)
      ⟨[], sufR, by rw [hres_dR]; simpa [List.append_assoc] using heqR⟩
  have hdL_sz : res.dL.size = sufL.length + 1 := by rw [← Array.length_toList, hres_dL]; simp
  have hdR_sz : res.dR.size = preR.length + 1 := by rw [← Array.length_toList, hres_dR]; simp
  refine ⟨?_, ?_, hc_merged, hc_dL, hc_dR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mergeHulls, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    change (T.findBridge xSep tL tR).time + ((tL.splitLe a).time + ((tR.splitLt b).time +
      ((HullTree.join leftKeep rightKeep).time + (tailL.toListM.time + (headR.toListM.time +
        (tailL.toListM.ret.length + headR.toListM.ret.length + 2 + 0)))))) ≤ _
    have ht1 := hbr.1
    have ht2 := hspL.1
    have ht3 := hspR.1
    have ht4 := hjn.1
    have hh1 := hspL.2.2.2.2.2.1
    have hh2 := hspR.2.2.2.2.2.2
    have htm1 := htmL.1; rw [htl_list] at htm1
    have htm2 := htmR.1; rw [hhr_list] at htm2
    have htl_r : tailL.toListM.ret.length = sufL.length := by rw [htmL.2, htl_list]
    have hhr_r : headR.toListM.ret.length = preR.length := by rw [htmR.2, hhr_list]
    nlinarith
  · rw [hres_merged]; exact hjn.2.1
  · rw [hres_a, hres_b]; exact hb.2.2.1
  · refine ⟨by omega, ?_⟩
    have : res.dL[0]'(by omega) = res.dL.toList[0]'(by rw [Array.length_toList]; omega) := by simp
    rw [this, hres_a]; simp [hres_dL]
  · refine ⟨by omega, ?_⟩
    have : res.dR[res.dR.size - 1]'(by omega) =
        res.dR.toList[res.dR.size - 1]'(by rw [Array.length_toList]; omega) := by simp
    rw [this, hres_b]
    simp only [hres_dR, hdR_sz, Nat.add_sub_cancel]
    rw [List.getElem_append_right le_rfl]; simp
  · have h1 : res.merged.toList.length = preL.length + 2 + sufR.length := by
      rw [hmerged_app]; simp; omega
    have h4 : tL.toList.length = preL.length + 1 + sufL.length := by rw [heqL]; simp; omega
    have h5 : tR.toList.length = preR.length + 1 + sufR.length := by rw [heqR]; simp; omega
    omega
  · intro v hv
    rw [hres_a, hres_dL, hmerged_app]
    rw [heqL] at hv
    have hpw_a := List.pairwise_append.mp (heqL ▸ hpwL)
    have hpw_c := List.pairwise_cons.mp hpw_a.2.1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    constructor
    · intro hle
      rcases hv with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact absurd (lt_of_lt_of_le (hpw_c.1 v h) hle) (lt_irrefl _)
    · intro hge
      rcases hv with h | rfl | h
      · exact absurd (lt_of_le_of_lt hge (hpw_a.2.2 v h a (List.mem_cons_self ..))) (lt_irrefl _)
      · exact Or.inl rfl
      · exact Or.inr h
  · intro w hw
    rw [hres_b, hres_dR, hmerged_app]
    rw [heqR] at hw
    have hpw_a := List.pairwise_append.mp (heqR ▸ hpwR)
    have hpw_c := List.pairwise_cons.mp hpw_a.2.1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    constructor
    · intro hge
      rcases hw with h | rfl | h
      · exact absurd (lt_of_le_of_lt hge (hpw_a.2.2 w h b (List.mem_cons_self ..))) (lt_irrefl _)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    · intro hle
      rcases hw with h | rfl | h
      · exact Or.inl h
      · exact Or.inr rfl
      · exact absurd (lt_of_lt_of_le (hpw_c.1 w h) hle) (lt_irrefl _)
  · intro v hv
    rw [hres_a, hres_b]
    rw [hmerged_app] at hv
    have hpw_a := List.pairwise_append.mp (heqL ▸ hpwL)
    have hpw_b := List.pairwise_append.mp (heqR ▸ hpwR)
    have hpw_c := List.pairwise_cons.mp hpw_b.2.1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (h | rfl) | (rfl | h)
    · exact Or.inl (le_of_lt (hpw_a.2.2 v h a (List.mem_cons_self ..)))
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
    · exact Or.inr (le_of_lt (hpw_c.1 v h))
  · intro v hv
    rw [heqL]; rw [hres_dL] at hv; exact List.mem_append_right _ hv
  · intro w hw
    rw [heqR]; rw [hres_dR] at hw
    simp only [List.mem_append, List.mem_singleton] at hw ⊢
    rcases hw with h | rfl
    · exact Or.inl h
    · exact Or.inr (List.mem_cons_self ..)
  · intro v hv
    rw [hres_a, hres_b, heqL, heqR]
    rw [hmerged_app] at hv
    have hpw_a := List.pairwise_append.mp (heqL ▸ hpwL)
    have hpw_b := List.pairwise_append.mp (heqR ▸ hpwR)
    have hpw_c := List.pairwise_cons.mp hpw_b.2.1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    constructor
    · intro hle
      rcases hv with (h | rfl) | (rfl | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact absurd (lt_of_lt_of_le hb.2.2.1 hle) (lt_irrefl _)
      · exact absurd (lt_of_lt_of_le (lt_trans hb.2.2.1 (hpw_c.1 v h)) hle) (lt_irrefl _)
    · intro hge
      rcases hv with (h | rfl) | (rfl | h)
      · exact absurd
          (lt_of_le_of_lt hge (lt_trans (hpw_a.2.2 v h a (List.mem_cons_self ..)) hb.2.2.1))
          (lt_irrefl _)
      · exact absurd (lt_of_le_of_lt hge hb.2.2.1) (lt_irrefl _)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
  · intro s c
    obtain ⟨hbelL, hbelR⟩ := T.upperBridge_below_line hb
    have hdx_ab : 0 < T.x b - T.x a := sub_pos.mpr (T.x_strictMono hb.2.2.1)
    have ha_in : a ∈ res.merged.toList := by rw [hmerged_app]; simp
    have hb_in : b ∈ res.merged.toList := by rw [hmerged_app]; simp
    have haux : ∀ (strict : Bool),
        (∀ v ∈ res.merged.toList, if strict then T.y v < s * T.x v + c else T.y v ≤ s * T.x v + c) →
        (∀ v ∈ tL.toList, if strict then T.y v < s * T.x v + c else T.y v ≤ s * T.x v + c) ∧
        (∀ w ∈ tR.toList, if strict then T.y w < s * T.x w + c else T.y w ≤ s * T.x w + c) := by
      intro strict hall
      have ha_ok := hall a ha_in
      have hb_ok := hall b hb_in
      have hmid_ok : ∀ (v : Fin n), a < v → v < b →
          T.y v ≤ T.y a + (T.y b - T.y a) / (T.x b - T.x a) * (T.x v - T.x a) →
          if strict then T.y v < s * T.x v + c else T.y v ≤ s * T.x v + c := by
        intro v hav hvb hchord
        have h1 : 0 < T.x v - T.x a := sub_pos.mpr (T.x_strictMono hav)
        have h2 : 0 < T.x b - T.x v := sub_pos.mpr (T.x_strictMono hvb)
        have hident : (T.y a + (T.y b - T.y a) / (T.x b - T.x a) * (T.x v - T.x a) -
              (s * T.x v + c)) * (T.x b - T.x a) =
            (T.y a - (s * T.x a + c)) * (T.x b - T.x v) +
            (T.y b - (s * T.x b + c)) * (T.x v - T.x a) := by
          field_simp [ne_of_gt hdx_ab]; ring
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha_ok hb_ok ⊢ <;> nlinarith
      constructor
      · intro v hv
        rcases le_or_gt v a with hle | hgt
        · apply hall v
          rw [hmerged_app]; rw [heqL] at hv
          have hpw_a := List.pairwise_append.mp (heqL ▸ hpwL)
          have hpw_c := List.pairwise_cons.mp hpw_a.2.1
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
          rcases hv with h | rfl | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact absurd (lt_of_lt_of_le (hpw_c.1 v h) hle) (lt_irrefl _)
        · have hvb : v < b :=
            T.x_strictMono.lt_iff_lt.mp (lt_of_le_of_lt (hsepL v hv) (hsepR b hb.2.1))
          exact hmid_ok v hgt hvb (hbelL v hv)
      · intro w hw
        rcases le_or_gt b w with hge | hlt
        · apply hall w
          rw [hmerged_app]; rw [heqR] at hw
          have hpw_a := List.pairwise_append.mp (heqR ▸ hpwR)
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
          rcases hw with h | rfl | h
          · exact absurd (lt_of_le_of_lt hge
              (hpw_a.2.2 w h b (List.mem_cons_self ..))) (lt_irrefl _)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h)
        · have haw : a < w :=
            T.x_strictMono.lt_iff_lt.mp (lt_of_le_of_lt (hsepL a hb.1) (hsepR w hw))
          exact hmid_ok w haw hlt (hbelR w hw)
    exact ⟨by simpa using haux true, by simpa using haux false⟩

end Terrain

end Papers.arxiv_2301_05049
