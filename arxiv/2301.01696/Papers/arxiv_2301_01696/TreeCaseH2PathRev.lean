module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseH2PathFwd
import Papers.arxiv_2301_01696.TreeCaseH2PathDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Unbounded `2`-Paths): Reverse Structure of Rainbow Copies

This module proves the first half of surjectivity of `twoPathForwardMap`:
1. Edge classification (`twoPathHost_adj_cases`) and the exact degree-2 neighbourhood of every
   tag-3 subdivision vertex (`twoPathHost_tag3_nbrs`) in `twoPathHost`.
2. Generic walk slicing (`walkSlice`) for finite trees.
3. For any rainbow copy `S` of `T` in `twoPathHost`, its tag-0 part `V₀` matches `T \ interior`,
   its non-tag-0 part `V₁` has size `twoPathLen m + 1`, every vertex of `V₁` has degree `2` in
   `S.coe`, `4 * q0` and `4 * qL` have unique `V₁`-neighbours `w0` and `wL`, and the unique path
   `P'` in `S.coe` from `w0` to `wL` visits every vertex of `V₁` and no vertex of `V₀` (hence
   has length `twoPathLen m`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity

/-! ### 1. Edge Classification and Tag-3 Neighbourhoods in `twoPathHost` -/

section EdgeCases

/-- Oriented edge classification for `(twoPathHost (((k, m), (T, path)), x)).2.toGraph.edges`. -/
theorem twoPathHost_mem_edges_iff {k m : ℕ} {T : Graph} {path : List ℕ} {x : CpHomInstance}
    {a b : ℕ} :
    (a, b) ∈ (twoPathHost (((k, m), (T, path)), x)).2.toGraph.edges ↔
      (∃ u ∈ x.host.vertices, lookupCol x.host x.colList u < m * m ∧
        a = 4 * u + 1 ∧ b = 4 * u + 2) ∨
      (∃ idx < (validArcInsts m x).length,
        (∃ t < twoPathSubdivLen m - 2,
          a = 4 * (idx * (twoPathSubdivLen m - 1) + t) + 3 ∧
          b = 4 * (idx * (twoPathSubdivLen m - 1) + (t + 1)) + 3) ∨
        (a = 4 * (idx * (twoPathSubdivLen m - 1) + (twoPathSubdivLen m - 2)) + 3 ∧
          b = 4 * ((validArcInsts m x).getD idx (0, 0)).2 + 1)) ∨
      (∃ e ∈ T.edgeList, e.1 ∉ twoPathInterior m path ∧ e.2 ∉ twoPathInterior m path ∧
        a = 4 * e.1 ∧ b = 4 * e.2) ∨
      (∃ u ∈ x.host.vertices, lookupCol x.host x.colList u = m * m ∧
        a = 4 * path.getD 0 0 ∧ b = 4 * u + 2) ∨
      (∃ u ∈ x.host.vertices, lookupCol x.host x.colList u = m * m + 1 ∧
        a = 4 * path.getD (twoPathLen m + 2) 0 ∧ b = 4 * u + 1) ∨
      (∃ idx < (validArcInsts m x).length,
        a = 4 * ((validArcInsts m x).getD idx (0, 0)).1 + 2 ∧
        b = 4 * (idx * (twoPathSubdivLen m - 1)) + 3) := by
  simp only [EdgeColHost.toGraph_def, twoPathHost_def]
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_filter,
    List.mem_singleton, decide_eq_true_eq, Prod.mk.injEq, Graph.mem_distinctVertices]
  constructor
  · intro h
    rcases h with (⟨u, ⟨hu, hlt⟩, ha, hb⟩ | ⟨idx, hidx, ⟨t, ht, ha, hb⟩ | ⟨ha, hb⟩⟩) |
        ⟨⟨⟨e1, e2⟩, c⟩, hcol, heq⟩
    · exact Or.inl ⟨u, hu, hlt, ha.symm, hb.symm⟩
    · exact Or.inr (Or.inl ⟨idx, hidx, Or.inl ⟨t, ht, ha.symm, hb.symm⟩⟩)
    · exact Or.inr (Or.inl ⟨idx, hidx, Or.inr ⟨ha, hb⟩⟩)
    · obtain ⟨rfl, rfl⟩ := heq
      rcases hcol with ((⟨j, hj, h1⟩ | ⟨u, ⟨hu, hcol⟩, h1⟩) |
          ⟨u, ⟨hu, hcol⟩, h1⟩) | ⟨idx, hidx, h1⟩
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨⟨he1, he2⟩, _⟩ := h1
        set eInt := T.edgeList.filter fun e =>
          decide (e.1 ∉ twoPathInterior m path ∧ e.2 ∉ twoPathInterior m path)
        have hmem : eInt[j]'hj ∈ eInt := List.getElem_mem hj
        rw [List.mem_filter] at hmem
        have hnot := of_decide_eq_true hmem.2
        rw [List.getD_eq_getElem _ _ hj] at he1 he2
        exact Or.inr (Or.inr (Or.inl ⟨eInt[j]'hj, hmem.1, hnot.1, hnot.2, he1.symm, he2.symm⟩))
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨⟨he1, he2⟩, _⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, hcol, he1.symm, he2.symm⟩)))
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨⟨he1, he2⟩, _⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, hcol, he1.symm, he2.symm⟩))))
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨⟨he1, he2⟩, _⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨idx, hidx, he1.symm, he2.symm⟩))))
  · rintro (⟨u, hu, hlt, rfl, rfl⟩ |
        ⟨idx, hidx, ⟨t, ht, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨e, he, h1, h2, rfl, rfl⟩ |
        ⟨u, hu, hcol, rfl, rfl⟩ |
        ⟨u, hu, hcol, rfl, rfl⟩ |
        ⟨idx, hidx, rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨u, ⟨hu, hlt⟩, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨idx, hidx, Or.inl ⟨t, ht, rfl, rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨idx, hidx, Or.inr ⟨rfl, rfl⟩⟩)
    · right
      set eInt := T.edgeList.filter fun e =>
        decide (e.1 ∉ twoPathInterior m path ∧ e.2 ∉ twoPathInterior m path)
      have hin : e ∈ eInt := List.mem_filter.mpr ⟨he, decide_eq_true ⟨h1, h2⟩⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hin
      refine ⟨((4 * e.1, 4 * e.2), j),
        Or.inl (Or.inl (Or.inl ⟨j, hj, ?_⟩)), rfl⟩
      rw [List.getD_eq_getElem _ _ hj, hjeq]
    · exact Or.inr ⟨((4 * path.getD 0 0, 4 * u + 2), _),
        Or.inl (Or.inl (Or.inr ⟨u, ⟨hu, hcol⟩, rfl⟩)), rfl⟩
    · exact Or.inr ⟨((4 * path.getD (twoPathLen m + 2) 0, 4 * u + 1), _),
        Or.inl (Or.inr ⟨u, ⟨hu, hcol⟩, rfl⟩), rfl⟩
    · exact Or.inr ⟨((4 * ((validArcInsts m x).getD idx (0, 0)).1 + 2,
          4 * (idx * (twoPathSubdivLen m - 1)) + 3), _),
        Or.inr ⟨idx, hidx, rfl⟩, rfl⟩

/-- Vertex membership classification in `(twoPathHost (((k, m), (T, path)), x)).2.toGraph`. -/
theorem twoPathHost_mem_verts_iff {k m : ℕ} {T : Graph} {path : List ℕ} {x : CpHomInstance}
    {w : ℕ} :
    w ∈ (twoPathHost (((k, m), (T, path)), x)).2.toGraph.vertices ↔
      (∃ v ∈ T.vertices, v ∉ twoPathInterior m path ∧ w = 4 * v) ∨
      (∃ u ∈ x.host.vertices,
        (lookupCol x.host x.colList u < m * m ∨ lookupCol x.host x.colList u = m * m + 1) ∧
        w = 4 * u + 1) ∨
      (∃ u ∈ x.host.vertices,
        (lookupCol x.host x.colList u < m * m ∨ lookupCol x.host x.colList u = m * m) ∧
        w = 4 * u + 2) ∨
      (∃ r < (validArcInsts m x).length * (twoPathSubdivLen m - 1), w = 4 * r + 3) := by
  simp only [EdgeColHost.toGraph_def, twoPathHost_def]
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_filter,
    decide_eq_true_eq, Graph.mem_distinctVertices]
  constructor
  · rintro (((⟨v, ⟨hv, hnot⟩, rfl⟩ | ⟨u, ⟨hu, hc⟩, rfl⟩) | ⟨u, ⟨hu, hc⟩, rfl⟩) | ⟨r, hr, rfl⟩)
    · exact Or.inl ⟨v, hv, hnot, rfl⟩
    · exact Or.inr (Or.inl ⟨u, hu, hc, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, hc, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))
  · rintro (⟨v, hv, hnot, rfl⟩ | ⟨u, hu, hc, rfl⟩ | ⟨u, hu, hc, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨v, ⟨hv, hnot⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨u, ⟨hu, hc⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨u, ⟨hu, hc⟩, rfl⟩)
    · exact Or.inr ⟨r, hr, rfl⟩

/-- The unique pair of neighbours of a tag-3 vertex `4 * (idx * (M - 1) + t) + 3` in
`twoPathHost`. -/
theorem twoPathHost_tag3_adj_iff {k m : ℕ} (hm : 4 ≤ m) {T : Graph} {path : List ℕ}
    {x : CpHomInstance} {idx t y : ℕ}
    (hidx : idx < (validArcInsts m x).length) (ht : t < twoPathSubdivLen m - 1) :
    (twoPathHost (((k, m), (T, path)), x)).2.toGraph.toSimpleGraph.Adj
      (4 * (idx * (twoPathSubdivLen m - 1) + t) + 3) y ↔
      y = (if t = 0 then 4 * ((validArcInsts m x).getD idx (0, 0)).1 + 2
           else 4 * (idx * (twoPathSubdivLen m - 1) + (t - 1)) + 3) ∨
      y = (if t = twoPathSubdivLen m - 2 then 4 * ((validArcInsts m x).getD idx (0, 0)).2 + 1
           else 4 * (idx * (twoPathSubdivLen m - 1) + (t + 1)) + 3) := by
  have hM : 34 ≤ twoPathSubdivLen m := by simp only [twoPathSubdivLen_def]; nlinarith
  set w := 4 * (idx * (twoPathSubdivLen m - 1) + t) + 3
  constructor
  · rintro ⟨hne, hmem | hmem⟩
    · rw [twoPathHost_mem_edges_iff] at hmem
      rcases hmem with ⟨u, _, _, ha, _⟩ |
          ⟨idx', hidx', ⟨t', ht', ha, hb⟩ | ⟨ha, hb⟩⟩ |
          ⟨e, _, _, _, ha, _⟩ |
          ⟨u, _, _, ha, _⟩ |
          ⟨u, _, _, ha, _⟩ |
          ⟨idx', _, ha, _⟩
      · omega
      · obtain ⟨rfl, rfl⟩ := pair_coord_inj (k := twoPathSubdivLen m - 1) ht (by omega) (by omega :
            idx * (twoPathSubdivLen m - 1) + t = idx' * (twoPathSubdivLen m - 1) + t')
        right
        simp only [show ¬(t = twoPathSubdivLen m - 2) by omega, ↓reduceIte]
        exact hb
      · obtain ⟨rfl, ht_eq⟩ := pair_coord_inj (k := twoPathSubdivLen m - 1) ht (by omega)
          (by omega : idx * (twoPathSubdivLen m - 1) + t =
            idx' * (twoPathSubdivLen m - 1) + (twoPathSubdivLen m - 2))
        right
        simp only [ht_eq, ↓reduceIte]
        exact hb
      · omega
      · omega
      · omega
      · omega
    · rw [twoPathHost_mem_edges_iff] at hmem
      rcases hmem with ⟨u, _, _, _, hb⟩ |
          ⟨idx', hidx', ⟨t', ht', ha, hb⟩ | ⟨_, hb⟩⟩ |
          ⟨e, _, _, _, _, hb⟩ |
          ⟨u, _, _, _, hb⟩ |
          ⟨u, _, _, _, hb⟩ |
          ⟨idx', hidx', ha, hb⟩
      · omega
      · obtain ⟨rfl, ht_eq⟩ := pair_coord_inj (k := twoPathSubdivLen m - 1) ht (by omega)
          (by omega : idx * (twoPathSubdivLen m - 1) + t =
            idx' * (twoPathSubdivLen m - 1) + (t' + 1))
        left
        simp only [show ¬(t = 0) by omega, ↓reduceIte]
        rw [ha]; congr 2; omega
      · omega
      · omega
      · omega
      · omega
      · obtain ⟨rfl, ht_eq⟩ := pair_coord_inj (k := twoPathSubdivLen m - 1) ht (by omega)
          (by omega : idx * (twoPathSubdivLen m - 1) + t = idx' * (twoPathSubdivLen m - 1) + 0)
        left
        simp only [ht_eq, ↓reduceIte]
        exact ha
  · rintro (rfl | rfl)
    · by_cases ht0 : t = 0
      · subst ht0
        simp only [↓reduceIte]
        refine ⟨by omega, Or.inr ?_⟩
        dsimp only; rw [twoPathHost_mem_edges_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨idx, hidx, rfl, by simp [w]⟩))))
      · simp only [ht0, ↓reduceIte]
        refine ⟨by omega, Or.inr ?_⟩
        dsimp only; rw [twoPathHost_mem_edges_iff]
        refine Or.inr (Or.inl ⟨idx, hidx, Or.inl ⟨t - 1, by omega, rfl, ?_⟩⟩)
        simp only [w]; congr 2; omega
    · by_cases htM : t = twoPathSubdivLen m - 2
      · subst htM
        simp only [↓reduceIte]
        refine ⟨by omega, Or.inl ?_⟩
        dsimp only; rw [twoPathHost_mem_edges_iff]
        exact Or.inr (Or.inl ⟨idx, hidx, Or.inr ⟨rfl, rfl⟩⟩)
      · simp only [htM, ↓reduceIte]
        refine ⟨by omega, Or.inl ?_⟩
        dsimp only; rw [twoPathHost_mem_edges_iff]
        exact Or.inr (Or.inl ⟨idx, hidx, Or.inl ⟨t, by omega, rfl, rfl⟩⟩)

/-- Classification of `HasEdgeColor` on `twoPathHost`. -/
theorem twoPathHost_hasEdgeColor_iff {k m : ℕ} {T : Graph} {path : List ℕ} {x : CpHomInstance}
    {a b c : ℕ} :
    (twoPathHost (((k, m), (T, path)), x)).2.HasEdgeColor a b c ↔
      let eInt := T.edgeList.filter fun e =>
        decide (e.1 ∉ twoPathInterior m path ∧ e.2 ∉ twoPathInterior m path)
      let nInt := eInt.length
      (∃ (j : ℕ) (hj : j < nInt), c = j ∧
        ((a = 4 * (eInt[j]'hj).1 ∧ b = 4 * (eInt[j]'hj).2) ∨
         (b = 4 * (eInt[j]'hj).1 ∧ a = 4 * (eInt[j]'hj).2))) ∨
      (c = nInt ∧ ∃ u ∈ x.host.vertices, lookupCol x.host x.colList u = m * m ∧
        ((a = 4 * path.getD 0 0 ∧ b = 4 * u + 2) ∨
         (b = 4 * path.getD 0 0 ∧ a = 4 * u + 2))) ∨
      (c = nInt + 1 ∧ ∃ u ∈ x.host.vertices, lookupCol x.host x.colList u = m * m + 1 ∧
        ((a = 4 * path.getD (twoPathLen m + 2) 0 ∧ b = 4 * u + 1) ∨
         (b = 4 * path.getD (twoPathLen m + 2) 0 ∧ a = 4 * u + 1))) ∨
      (∃ idx < (validArcInsts m x).length,
        let e := (validArcInsts m x).getD idx (0, 0)
        c = nInt + 2 + (splitTorusArcs m).idxOf
          (lookupCol x.host x.colList e.1, lookupCol x.host x.colList e.2) ∧
        ((a = 4 * e.1 + 2 ∧ b = 4 * (idx * (twoPathSubdivLen m - 1)) + 3) ∨
         (b = 4 * e.1 + 2 ∧ a = 4 * (idx * (twoPathSubdivLen m - 1)) + 3))) := by
  simp only [EdgeColHost.HasEdgeColor_def, twoPathHost_def]
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq, Graph.mem_distinctVertices]
  set eInt := T.edgeList.filter fun e =>
    decide (e.1 ∉ twoPathInterior m path ∧ e.2 ∉ twoPathInterior m path)
  constructor
  · rintro ((((⟨j, hj, ⟨ha, hb⟩, hc⟩ | ⟨u, ⟨hu, hcol⟩, ⟨ha, hb⟩, hc⟩) |
        ⟨u, ⟨hu, hcol⟩, ⟨ha, hb⟩, hc⟩) | ⟨idx, hidx, ⟨ha, hb⟩, hc⟩) |
        (((⟨j, hj, ⟨hb, ha⟩, hc⟩ | ⟨u, ⟨hu, hcol⟩, ⟨hb, ha⟩, hc⟩) |
        ⟨u, ⟨hu, hcol⟩, ⟨hb, ha⟩, hc⟩) | ⟨idx, hidx, ⟨hb, ha⟩, hc⟩))
    · rw [List.getD_eq_getElem _ _ hj] at ha hb
      exact Or.inl ⟨j, hj, hc.symm, Or.inl ⟨ha.symm, hb.symm⟩⟩
    · exact Or.inr (Or.inl ⟨hc.symm, u, hu, hcol, Or.inl ⟨ha.symm, hb.symm⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hc.symm, u, hu, hcol, Or.inl ⟨ha.symm, hb.symm⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨idx, hidx, hc.symm, Or.inl ⟨ha.symm, hb.symm⟩⟩))
    · rw [List.getD_eq_getElem _ _ hj] at ha hb
      exact Or.inl ⟨j, hj, hc.symm, Or.inr ⟨hb.symm, ha.symm⟩⟩
    · exact Or.inr (Or.inl ⟨hc.symm, u, hu, hcol, Or.inr ⟨hb.symm, ha.symm⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hc.symm, u, hu, hcol, Or.inr ⟨hb.symm, ha.symm⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨idx, hidx, hc.symm, Or.inr ⟨hb.symm, ha.symm⟩⟩))
  · rintro (⟨j, hj, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨rfl, u, hu, hcol, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨rfl, u, hu, hcol, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨idx, hidx, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · left; left; left; left
      exact ⟨c, hj, by rw [List.getD_eq_getElem _ _ hj]; exact ⟨rfl, rfl⟩, rfl⟩
    · right; left; left; left
      exact ⟨c, hj, by rw [List.getD_eq_getElem _ _ hj]; exact ⟨rfl, rfl⟩, rfl⟩
    · left; left; left; right; exact ⟨u, ⟨hu, hcol⟩, ⟨rfl, rfl⟩, rfl⟩
    · right; left; left; right; exact ⟨u, ⟨hu, hcol⟩, ⟨rfl, rfl⟩, rfl⟩
    · left; left; right; exact ⟨u, ⟨hu, hcol⟩, ⟨rfl, rfl⟩, rfl⟩
    · right; left; right; exact ⟨u, ⟨hu, hcol⟩, ⟨rfl, rfl⟩, rfl⟩
    · left; right; exact ⟨idx, hidx, ⟨rfl, rfl⟩, rfl⟩
    · right; right; exact ⟨idx, hidx, ⟨rfl, rfl⟩, rfl⟩

end EdgeCases

/-! ### 2. Walk Slicing and Consecutive Vertices in Trees -/

section WalkTools

/-- Suffix of a walk starting at vertex index `i ≤ p.length`. -/
def walkDrop {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (i : ℕ), G.Walk (p.getVert i) b
  | _, _, .nil, _ => .nil
  | _, _, .cons _ q, 0 => .cons ‹_› q
  | _, _, .cons _ q, i + 1 => walkDrop q i

theorem walkDrop_length {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (i : ℕ), (walkDrop p i).length = p.length - i
  | _, _, .nil, _ => by simp [walkDrop]
  | _, _, .cons _ _, 0 => rfl
  | _, _, .cons _ q, i + 1 => by
    simp only [walkDrop, SimpleGraph.Walk.length_cons, Nat.add_sub_add_right]
    exact walkDrop_length q i

theorem walkDrop_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (i k : ℕ),
      (walkDrop p i).getVert k = p.getVert (i + k)
  | _, _, .nil, _, _ => by simp [walkDrop]
  | _, _, .cons _ _, 0, _ => by simp only [walkDrop, Nat.zero_add] ; rfl
  | _, _, .cons _ q, i + 1, k => by
    simp only [walkDrop, Nat.succ_add, SimpleGraph.Walk.getVert_cons_succ]
    exact walkDrop_getVert q i k

theorem walkDrop_support_subset {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (i : ℕ) {w : V},
      w ∈ (walkDrop p i).support → w ∈ p.support
  | _, _, .nil, _, _, hw => hw
  | _, _, .cons _ _, 0, _, hw => hw
  | _, _, .cons _ q, i + 1, _, hw => List.mem_cons_of_mem _ (walkDrop_support_subset q i hw)

/-- Prefix of a walk ending at vertex index `j`. -/
def walkTake {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (j : ℕ), G.Walk a (p.getVert j)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons h q, j + 1 => .cons h (walkTake q j)

theorem walkTake_length {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (j : ℕ) (_ : j ≤ p.length), (walkTake p j).length = j
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, j + 1, h => by simp at h
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons h q, j + 1, hle => by
    change (SimpleGraph.Walk.cons h (walkTake q j)).length = j + 1
    rw [SimpleGraph.Walk.length_cons,
      walkTake_length q j (by simp only [SimpleGraph.Walk.length_cons] at hle; omega)]

theorem walkTake_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (j k : ℕ) (_ : k ≤ j),
      (walkTake p j).getVert k = p.getVert k
  | _, _, .nil, _, _, _ => by simp [walkTake]
  | _, _, .cons _ _, 0, 0, _ => rfl
  | _, _, .cons _ _, 0, k + 1, h => by omega
  | _, _, .cons _ _, j + 1, 0, _ => rfl
  | _, _, .cons _ q, j + 1, k + 1, h => by
    change (walkTake q j).getVert k = q.getVert k
    exact walkTake_getVert q j k (by omega)

theorem walkTake_support_subset {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (j : ℕ) {w : V},
      w ∈ (walkTake p j).support → w ∈ p.support
  | _, _, .nil, _, _, hw => hw
  | _, _, .cons _ _, 0, _, hw => by
    change _ ∈ SimpleGraph.Walk.nil.support at hw
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    rw [hw]; exact List.mem_cons_self
  | _, _, .cons h q, j + 1, _, hw => by
    change _ ∈ (SimpleGraph.Walk.cons h (walkTake q j)).support at hw
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
    exact hw.imp id (walkTake_support_subset q j)

theorem walk_getVert_inj_of_isPath {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hi' : i < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
  have hj' : j < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
  have h1 := SimpleGraph.Walk.getVert_eq_support_getElem p hi
  have h2 := SimpleGraph.Walk.getVert_eq_support_getElem p hj
  exact hp.support_nodup.getElem_inj_iff.mp (by rw [← h1, ← h2, heq])

theorem walk_adj_getVert_succ {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) {i : ℕ} (_ : i < p.length),
      G.Adj (p.getVert i) (p.getVert (i + 1))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons h _, 0, _ => by simpa using h
  | _, _, .cons _ q, i + 1, hi =>
    walk_adj_getVert_succ q (by simp only [SimpleGraph.Walk.length_cons] at hi; omega)

theorem mem_support_iff_exists_getVert {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (w : V) :
    w ∈ p.support ↔ ∃ i ≤ p.length, p.getVert i = w := by
  constructor
  · intro hw
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hw
    have hil : i ≤ p.length := by rw [SimpleGraph.Walk.length_support] at hi; omega
    exact ⟨i, hil, (SimpleGraph.Walk.getVert_eq_support_getElem p hil).trans heq⟩
  · rintro ⟨i, hi, rfl⟩
    exact SimpleGraph.Walk.getVert_mem_support p i

theorem walkSlice_support_sub {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    let q := walkTake (walkDrop p i) (j - i)
    q.length = j - i ∧
    (∀ k ≤ j - i, q.getVert k = p.getVert (i + k)) ∧
    (∀ w ∈ q.support, ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = w) := by
  intro q
  have hdl : (walkDrop p i).length = p.length - i := walkDrop_length p i
  have hql : q.length = j - i := walkTake_length (walkDrop p i) (j - i) (by omega)
  refine ⟨hql, fun k hk => ?_, fun w hw => ?_⟩
  · rw [walkTake_getVert (walkDrop p i) (j - i) k hk, walkDrop_getVert]
  · obtain ⟨k, hk, hkw⟩ := (mem_support_iff_exists_getVert q w).mp hw
    rw [hql] at hk
    refine ⟨i + k, by omega, by omega, ?_⟩
    rw [← hkw, walkTake_getVert (walkDrop p i) (j - i) k hk, walkDrop_getVert]

end WalkTools

/-! ### 3. Fixed-Part Degree Accounting and Unique Interior Path of a Rainbow Copy -/

section ReverseStructure

/-- Transfer `IsTree` across a graph isomorphism. -/
theorem isTree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : H.IsTree) : G.IsTree := by
  have : Nonempty V := ⟨e.symm hH.1.nonempty.some⟩
  refine ⟨SimpleGraph.Connected.mk fun u v => ?_, fun u c hc => ?_⟩
  · obtain ⟨p⟩ := hH.1 (e u) (e v)
    exact ⟨(p.map e.symm.toHom).copy (by simp) (by simp)⟩
  · exact hH.isAcyclic (c.map e.toHom) (hc.map e.injective)

/-- Every vertex in a connected finite graph with at least `2` vertices has positive degree. -/
theorem degree_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 1 ≤ G.degree v := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => by
      rw [hall x, hall y]
    omega
  obtain ⟨w, hne⟩ := hex
  have hreach := hconn v w
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ =>
    exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩

/-- **Part 1 of Surjectivity (helper)**: Fixed-part preservation, cross-edge uniqueness, and
degree-2 characterization of all non-tag-0 vertices in a rainbow copy `S` of `T`. -/
private theorem twoPath_rainbow_fixed_part {k m : ℕ} (hm : 4 ≤
    m) {T : Graph} (hT : T.induced.IsTree)
    {path : List ℕ} (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance}
    (S : (twoPathHost (((k, m), (T, path)), x)).2.toGraph.induced.Subgraph)
    (e : S.coe ≃g T.induced)
    (hRain : (twoPathHost (((k, m), (T, path)), x)).2.IsRainbow S) :
    let H := (twoPathHost (((k, m), (T, path)), x)).2
    (∀ v ∈ T.vertices, v ∉ twoPathInterior m path →
      ∃ hv : 4 * v ∈ H.toGraph.vertices, ⟨4 * v, hv⟩ ∈ S.verts) ∧
    (∀ u v : {w // w ∈ T.vertices}, u.1 ∉ twoPathInterior m path → v.1 ∉ twoPathInterior m path →
      T.induced.Adj u v →
      ∃ (hu : 4 * u.1 ∈ H.toGraph.vertices) (hv : 4 * v.1 ∈ H.toGraph.vertices),
        S.Adj ⟨4 * u.1, hu⟩ ⟨4 * v.1, hv⟩) ∧
    (∀ w : {z // z ∈ H.toGraph.vertices}, w.1 % 4 = 0 →
      w.1 / 4 ∈ T.vertices ∧ w.1 / 4 ∉ twoPathInterior m path) ∧
    (∀ w₁ w₂ : {z // z ∈ H.toGraph.vertices},
      w₁.1 % 4 = 0 → w₂.1 % 4 = 0 → H.toGraph.induced.Adj w₁ w₂ →
      T.toSimpleGraph.Adj (w₁.1 / 4) (w₂.1 / 4)) ∧
    (∃ (w_q0 w_qL w0 wL : S.verts) (u0 uL : {w // w ∈ x.host.vertices}),
      w_q0.1.1 = 4 * path.getD 0 0 ∧
      w_qL.1.1 = 4 * path.getD (twoPathLen m + 2) 0 ∧
      lookupCol x.host x.colList u0.1 = m * m ∧
      lookupCol x.host x.colList uL.1 = m * m + 1 ∧
      w0.1.1 = 4 * u0.1 + 2 ∧
      wL.1.1 = 4 * uL.1 + 1 ∧
      S.coe.Adj w_q0 w0 ∧
      S.coe.Adj w_qL wL ∧
      (∀ z₀ z₁ : S.verts, z₀.1.1 % 4 = 0 → z₁.1.1 % 4 ≠ 0 → S.coe.Adj z₀ z₁ →
        (z₀ = w_q0 ∧ z₁ = w0) ∨ (z₀ = w_qL ∧ z₁ = wL)) ∧
      (∀ w : S.verts, w.1.1 % 4 ≠ 0 →
        ∃ a b : S.verts, a ≠ b ∧ ∀ z : S.verts, S.coe.Adj w z ↔ z = a ∨ z = b) ∧
      Nat.card {w : S.verts // w.1.1 % 4 ≠ 0} = twoPathLen m + 1) := by
  intro H
  classical
  have hM : 34 ≤ twoPathSubdivLen m := by simp only [twoPathSubdivLen_def]; nlinarith
  have hLpos : 34 ≤ twoPathLen m := by simp only [twoPathLen_def]; nlinarith
  have hSTree : S.coe.IsTree := isTree_of_iso e hT
  set eInt := T.edgeList.filter fun p =>
    decide (p.1 ∉ twoPathInterior m path ∧ p.2 ∉ twoPathInterior m path)
  set nInt := eInt.length
  have hnumC : H.numColors = nInt + 2 + (splitTorusArcs m).length := rfl
  -- Step 1: Every edge of `eInt` is present in `S`.
  have heInt_in_S : ∀ j (hj : j < nInt),
      ∃ (h1 : 4 * (eInt[j]'hj).1 ∈ H.toGraph.vertices)
        (h2 : 4 * (eInt[j]'hj).2 ∈ H.toGraph.vertices),
        S.Adj ⟨4 * (eInt[j]'hj).1, h1⟩ ⟨4 * (eInt[j]'hj).2, h2⟩ := by
    intro j hj
    obtain ⟨u, v, hadj, hcol⟩ := hRain ⟨j, by rw [hnumC]; omega⟩
    rw [twoPathHost_hasEdgeColor_iff] at hcol
    rcases hcol with ⟨j', hj', hjj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, _, hc, _⟩
    · subst hjj
      refine ⟨ha ▸ u.2, hb ▸ v.2, ?_⟩
      convert hadj using 1
      · exact Subtype.ext ha.symm
      · exact Subtype.ext hb.symm
    · subst hjj
      refine ⟨hb ▸ v.2, ha ▸ u.2, ?_⟩
      convert hadj.symm using 1
      · exact Subtype.ext hb.symm
      · exact Subtype.ext ha.symm
    · change j = nInt at hc; omega
    · change j = nInt + 1 at hc; omega
    · change j = nInt + 2 + _ at hc; omega
  have hvFixed_adj_S : ∀ u v : {w // w ∈ T.vertices},
      u.1 ∉ twoPathInterior m path → v.1 ∉ twoPathInterior m path →
      T.induced.Adj u v →
      ∃ (hu : 4 * u.1 ∈ H.toGraph.vertices) (hv : 4 * v.1 ∈ H.toGraph.vertices),
        S.Adj ⟨4 * u.1, hu⟩ ⟨4 * v.1, hv⟩ := by
    intro u v hu hv hadj
    rcases T.exists_mem_edgeList hadj with h12 | h21
    · have hin : (u.1, v.1) ∈ eInt := List.mem_filter.mpr ⟨h12, decide_eq_true ⟨hu, hv⟩⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hin
      obtain ⟨h1, h2, hS⟩ := heInt_in_S j hj
      have h1' : (eInt[j]'hj).1 = u.1 := congrArg Prod.fst hjeq
      have h2' : (eInt[j]'hj).2 = v.1 := congrArg Prod.snd hjeq
      refine ⟨h1' ▸ h1, h2' ▸ h2, ?_⟩
      convert hS using 1
      · exact Subtype.ext (by simp [h1'])
      · exact Subtype.ext (by simp [h2'])
    · have hin : (v.1, u.1) ∈ eInt := List.mem_filter.mpr ⟨h21, decide_eq_true ⟨hv, hu⟩⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hin
      obtain ⟨h1, h2, hS⟩ := heInt_in_S j hj
      have h1' : (eInt[j]'hj).1 = v.1 := congrArg Prod.fst hjeq
      have h2' : (eInt[j]'hj).2 = u.1 := congrArg Prod.snd hjeq
      refine ⟨h2' ▸ h2, h1' ▸ h1, ?_⟩
      have hS' := hS.symm
      convert hS' using 1
      · exact Subtype.ext (by simp [h2'])
      · exact Subtype.ext (by simp [h1'])
  -- Step 2: Every `v ∈ T \ interior` has `4 * v ∈ S.verts`.
  have hvFixed_in_S : ∀ v ∈ T.vertices, v ∉ twoPathInterior m path →
      ∃ hv : 4 * v ∈ H.toGraph.vertices, ⟨4 * v, hv⟩ ∈ S.verts := by
    intro v hv hnot
    obtain ⟨w, hw, hwnot, hadj⟩ := exists_eInt_of_vFixed hT hpath hv hnot
    obtain ⟨h1, _, hS⟩ := hvFixed_adj_S ⟨v, hv⟩ ⟨w, hw⟩ hnot hwnot hadj
    exact ⟨h1, S.edge_vert hS⟩
  have htag0_vert : ∀ w : {z // z ∈ H.toGraph.vertices}, w.1 % 4 = 0 →
      w.1 / 4 ∈ T.vertices ∧ w.1 / 4 ∉ twoPathInterior m path := by
    intro w hmod
    have hw := twoPathHost_mem_verts_iff.mp w.2
    rcases hw with ⟨v, hv, hnot, heq⟩ | ⟨u, _, _, heq⟩ | ⟨u, _, _, heq⟩ | ⟨r, _, heq⟩
    · have : w.1 / 4 = v := by omega
      rw [this]; exact ⟨hv, hnot⟩
    · omega
    · omega
    · omega
  have htag0_adj : ∀ w₁ w₂ : {z // z ∈ H.toGraph.vertices},
      w₁.1 % 4 = 0 → w₂.1 % 4 = 0 → H.toGraph.induced.Adj w₁ w₂ →
      T.toSimpleGraph.Adj (w₁.1 / 4) (w₂.1 / 4) := by
    rintro w₁ w₂ h1 h2 ⟨hne, hmem | hmem⟩
    · change (w₁.1, w₂.1) ∈ H.toGraph.edges at hmem
      rw [twoPathHost_mem_edges_iff] at hmem
      rcases hmem with ⟨_, _, _, ha, _⟩ | ⟨_, _, ⟨_, _, ha, _⟩ | ⟨ha, _⟩⟩ |
          ⟨p, hp, _, _, ha, hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, ha, _⟩
      · omega
      · omega
      · omega
      · have h1e : w₁.1 / 4 = p.1 := by omega
        have h2e : w₂.1 / 4 = p.2 := by omega
        rw [h1e, h2e]
        have hmT := T.of_mem_edgeList hp
        exact ⟨hmT.2.1, Or.inl hmT.1⟩
      · omega
      · omega
      · omega
    · change (w₂.1, w₁.1) ∈ H.toGraph.edges at hmem
      rw [twoPathHost_mem_edges_iff] at hmem
      rcases hmem with ⟨_, _, _, ha, _⟩ | ⟨_, _, ⟨_, _, ha, _⟩ | ⟨ha, _⟩⟩ |
          ⟨p, hp, _, _, ha, hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, ha, _⟩
      · omega
      · omega
      · omega
      · have h1e : w₁.1 / 4 = p.2 := by omega
        have h2e : w₂.1 / 4 = p.1 := by omega
        rw [h1e, h2e]
        have hmT := T.of_mem_edgeList hp
        exact ⟨hmT.2.1.symm, Or.inr hmT.1⟩
      · omega
      · omega
      · omega
  have htag0_cross : ∀ w₀ w₁ : {z // z ∈ H.toGraph.vertices},
      w₀.1 % 4 = 0 → w₁.1 % 4 ≠ 0 → H.toGraph.induced.Adj w₀ w₁ →
      (w₀.1 = 4 * path.getD 0 0 ∧ ∃ u ∈ x.host.vertices,
        lookupCol x.host x.colList u = m * m ∧ w₁.1 = 4 * u + 2) ∨
      (w₀.1 = 4 * path.getD (twoPathLen m + 2) 0 ∧ ∃ u ∈ x.host.vertices,
        lookupCol x.host x.colList u = m * m + 1 ∧ w₁.1 = 4 * u + 1) := by
    rintro w₀ w₁ h0 h1 ⟨_, hmem | hmem⟩
    · change (w₀.1, w₁.1) ∈ H.toGraph.edges at hmem
      rw [twoPathHost_mem_edges_iff] at hmem
      rcases hmem with ⟨_, _, _, ha, _⟩ | ⟨_, _, ⟨_, _, ha, _⟩ | ⟨ha, _⟩⟩ |
          ⟨_, _, _, _, _, hb⟩ | ⟨u, hu, hcol, ha, hb⟩ | ⟨u, hu, hcol, ha, hb⟩ | ⟨_, _, ha, _⟩
      · omega
      · omega
      · omega
      · omega
      · exact Or.inl ⟨ha, u, hu, hcol, hb⟩
      · exact Or.inr ⟨ha, u, hu, hcol, hb⟩
      · omega
    · change (w₁.1, w₀.1) ∈ H.toGraph.edges at hmem
      rw [twoPathHost_mem_edges_iff] at hmem
      rcases hmem with ⟨_, _, _, _, hb⟩ | ⟨_, _, ⟨_, _, _, hb⟩ | ⟨_, hb⟩⟩ |
          ⟨_, _, _, _, ha, _⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩ | ⟨_, _, _, hb⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  -- Define vertex partitions of `S.verts` and `T.vertices`.
  let V₀ : Finset S.verts := Finset.univ.filter fun w => w.1.1 % 4 = 0
  let V₁ : Finset S.verts := Finset.univ.filter fun w => w.1.1 % 4 ≠ 0
  let F₀ : Finset {v // v ∈ T.vertices} :=
    Finset.univ.filter fun v => v.1 ∉ twoPathInterior m path
  let F₁ : Finset {v // v ∈ T.vertices} :=
    Finset.univ.filter fun v => v.1 ∈ twoPathInterior m path
  have hF0_eq_V0 : V₀.card = F₀.card := by
    refine Finset.card_bij (fun (w : S.verts) (hw : w ∈ V₀) =>
        ⟨w.1.1 / 4, (htag0_vert w.1 (Finset.mem_filter.mp hw).2).1⟩)
      (fun w hw => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (htag0_vert w.1 (Finset.mem_filter.mp hw).2).2⟩)
      (fun w₁ hw₁ w₂ hw₂ heq => by
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        have hval : w₁.1.1 / 4 = w₂.1.1 / 4 := congrArg Subtype.val heq
        exact Subtype.ext (Subtype.ext (by omega)))
      (fun v hv => by
        have hnot := (Finset.mem_filter.mp hv).2
        obtain ⟨hH, hS⟩ := hvFixed_in_S v.1 v.2 hnot
        refine ⟨⟨⟨4 * v.1, hH⟩, hS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
        exact Subtype.ext (by dsimp only; omega))
  have hF1_card : F₁.card = twoPathLen m + 1 := by
    have hbij : F₁.card = (Finset.range (twoPathLen m + 1)).card := by
      refine Finset.card_bij (fun (v : {w // w ∈ T.vertices}) (hv : v ∈ F₁) =>
          ((mem_twoPathInterior_iff hpath v.1).mp (Finset.mem_filter.mp hv).2).choose)
        (fun v hv => Finset.mem_range.mpr
          ((mem_twoPathInterior_iff hpath v.1).mp (Finset.mem_filter.mp hv).2).choose_spec.1)
        (fun v₁ hv₁ v₂ hv₂ heq => by
          have hs1 := ((mem_twoPathInterior_iff hpath v₁.1).mp
            (Finset.mem_filter.mp hv₁).2).choose_spec
          have hs2 := ((mem_twoPathInterior_iff hpath v₂.1).mp
            (Finset.mem_filter.mp hv₂).2).choose_spec
          apply Subtype.ext
          rw [← hs1.2, ← hs2.2]
          congr 1; omega)
        (fun i hi => by
          rw [Finset.mem_range] at hi
          have hmem : path[i + 1]'(by rw [hpath.1]; omega) ∈ T.vertices :=
            hpath.2.2.1 _ (List.getElem_mem _)
          have hint : path[i + 1]'(by rw [hpath.1]; omega) ∈ twoPathInterior m path :=
            (mem_twoPathInterior_iff hpath _).mpr ⟨i, hi, rfl⟩
          refine ⟨⟨path[i + 1]'(by rw [hpath.1]; omega), hmem⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint⟩, ?_⟩
          have hs := ((mem_twoPathInterior_iff hpath
            (path[i + 1]'(by rw [hpath.1]; omega))).mp hint).choose_spec
          have hinj := hpath.2.1.getElem_inj_iff.mp hs.2
          omega)
    rw [hbij, Finset.card_range]
  have hcard_eq : Fintype.card S.verts = Fintype.card {v // v ∈ T.vertices} :=
    Fintype.card_congr e.toEquiv
  have hV_split : V₀.card + V₁.card = Fintype.card S.verts := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset S.verts)) (p := fun w => w.1.1 % 4 = 0)
    simpa [V₀, V₁] using this
  have hF_split : F₀.card + F₁.card = Fintype.card {v // v ∈ T.vertices} := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {v // v ∈ T.vertices}))
      (p := fun v => v.1 ∉ twoPathInterior m path)
    simpa [F₀, F₁] using this
  have hV1_card : V₁.card = twoPathLen m + 1 := by omega
  -- Key fixed endpoints `q0` and `qL`.
  set q0v : {v // v ∈ T.vertices} :=
    ⟨path[0]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
  set qLv : {v // v ∈ T.vertices} :=
    ⟨path[twoPathLen m + 2]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
  have hq0_getD : path.getD 0 0 = q0v.1 := List.getD_eq_getElem _ _ (by rw [hpath.1]; omega)
  have hqL_getD : path.getD (twoPathLen m + 2) 0 = qLv.1 :=
    List.getD_eq_getElem _ _ (by rw [hpath.1]; omega)
  have hq0_not : q0v.1 ∉ twoPathInterior m path := q0_not_mem_twoPathInterior hpath
  have hqL_not : qLv.1 ∉ twoPathInterior m path := qL_not_mem_twoPathInterior hpath
  have hq0_ne_qL : q0v ≠ qLv := by
    intro h
    have hinj := hpath.2.1.getElem_inj_iff.mp (congrArg Subtype.val h)
    omega
  let liftF0 (v : {z // z ∈ T.vertices}) (hv : v ∈ F₀) : S.verts :=
    ⟨⟨4 * v.1, (hvFixed_in_S v.1 v.2 (Finset.mem_filter.mp hv).2).choose⟩,
     (hvFixed_in_S v.1 v.2 (Finset.mem_filter.mp hv).2).choose_spec⟩
  have hlift_val : ∀ v hv, (liftF0 v hv).1.1 = 4 * v.1 := fun _ _ => rfl
  let nbrS (w : S.verts) : Finset S.verts := Finset.univ.filter fun z => S.coe.Adj w z
  let degS (w : S.verts) : ℕ := (nbrS w).card
  let nbrT (v : {z // z ∈ T.vertices}) : Finset {z // z ∈ T.vertices} :=
    Finset.univ.filter fun u => T.induced.Adj v u
  let degT (v : {z // z ∈ T.vertices}) : ℕ := (nbrT v).card
  have hdegT_eq : ∀ v : {z // z ∈ T.vertices}, degT v = T.induced.degree v := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact congrArg Finset.card (by ext u; simp [nbrT, SimpleGraph.mem_neighborFinset])
  have hdeg_V0 : ∀ v (hv : v ∈ F₀),
      ((nbrS (liftF0 v hv)).filter fun z => z.1.1 % 4 = 0).card =
        ((nbrT v).filter fun u => u.1 ∉ twoPathInterior m path).card := by
    intro v hv
    have hvnot := (Finset.mem_filter.mp hv).2
    refine Finset.card_bij (fun (z : S.verts) (hz : z ∈ _) =>
        ⟨z.1.1 / 4, (htag0_vert z.1 (Finset.mem_filter.mp hz).2).1⟩)
      (fun z hz => by
        obtain ⟨hzN, hz0⟩ := Finset.mem_filter.mp hz
        have hadjS : S.coe.Adj (liftF0 v hv) z := (Finset.mem_filter.mp hzN).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (htag0_vert z.1 hz0).2⟩
        have hadjH : H.toGraph.induced.Adj (liftF0 v hv).1 z.1 := S.adj_sub hadjS
        have hTadj := htag0_adj (liftF0 v hv).1 z.1 (by simp [hlift_val v hv]) hz0 hadjH
        change T.toSimpleGraph.Adj v.1 (z.1.1 / 4)
        have hdiv : (liftF0 v hv).1.1 / 4 = v.1 := by rw [hlift_val v hv]; omega
        rwa [← hdiv])
      (fun z₁ hz₁ z₂ hz₂ heq => by
        have h1 := (Finset.mem_filter.mp hz₁).2
        have h2 := (Finset.mem_filter.mp hz₂).2
        have hval : z₁.1.1 / 4 = z₂.1.1 / 4 := congrArg Subtype.val heq
        exact Subtype.ext (Subtype.ext (by omega)))
      (fun u hu => by
        obtain ⟨huN, hunot⟩ := Finset.mem_filter.mp hu
        have hadjT : T.induced.Adj v u := (Finset.mem_filter.mp huN).2
        obtain ⟨hvH, huH, hSadj⟩ := hvFixed_adj_S v u hvnot hunot hadjT
        have huS : ⟨4 * u.1, huH⟩ ∈ S.verts := S.edge_vert hSadj.symm
        refine ⟨⟨⟨4 * u.1, huH⟩, huS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSadj⟩,
            by dsimp only; omega⟩,
          Subtype.ext (by dsimp only; omega)⟩)
  have hdeg_split_S : ∀ w : S.verts,
      degS w = ((nbrS w).filter fun z => z.1.1 % 4 = 0).card +
        ((nbrS w).filter fun z => z.1.1 % 4 ≠ 0).card := fun w =>
    (Finset.card_filter_add_card_filter_not _).symm
  have hdeg_split_T : ∀ v : {z // z ∈ T.vertices},
      degT v = ((nbrT v).filter fun u => u.1 ∉ twoPathInterior m path).card +
        ((nbrT v).filter fun u => u.1 ∈ twoPathInterior m path).card := fun v => by
    have := (Finset.card_filter_add_card_filter_not
      (s := nbrT v) (p := fun u => u.1 ∉ twoPathInterior m path)).symm
    simpa [degT] using this
  have hdeg_other : ∀ v (hv : v ∈ F₀), v ≠ q0v → v ≠ qLv →
      degS (liftF0 v hv) = degT v := by
    intro v hv hnq0 hnqL
    have hvnot := (Finset.mem_filter.mp hv).2
    rw [hdeg_split_S (liftF0 v hv), hdeg_split_T v, hdeg_V0 v hv]
    have hS0 : ((nbrS (liftF0 v hv)).filter fun z => z.1.1 % 4 ≠ 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz hmod
      have hadjS : S.coe.Adj (liftF0 v hv) z := (Finset.mem_filter.mp hz).2
      have hcr := htag0_cross (liftF0 v hv).1 z.1 (by simp [hlift_val v hv]) hmod (S.adj_sub hadjS)
      rcases hcr with ⟨h0, _⟩ | ⟨hL, _⟩
      · rw [hlift_val v hv, hq0_getD] at h0; exact hnq0 (Subtype.ext (by omega))
      · rw [hlift_val v hv, hqL_getD] at hL; exact hnqL (Subtype.ext (by omega))
    have hT0 : ((nbrT v).filter fun u => u.1 ∈ twoPathInterior m path).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hint
      have hadjT : T.induced.Adj v u := (Finset.mem_filter.mp hu).2
      rcases adj_vFixed_interior_iff hpath v.2 hvnot hint hadjT with ⟨h0, _⟩ | ⟨hL, _⟩
      · rw [hq0_getD] at h0; exact hnq0 (Subtype.ext h0)
      · rw [hqL_getD] at hL; exact hnqL (Subtype.ext hL)
    omega
  have hq0_mem_F0 : q0v ∈ F₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0_not⟩
  have hqL_mem_F0 : qLv ∈ F₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqL_not⟩
  set w_q0 : S.verts := liftF0 q0v hq0_mem_F0
  set w_qL : S.verts := liftF0 qLv hqL_mem_F0
  set N0 : Finset S.verts := (nbrS w_q0).filter fun z => z.1.1 % 4 ≠ 0
  set NL : Finset S.verts := (nbrS w_qL).filter fun z => z.1.1 % 4 ≠ 0
  have hT_q0_int : ((nbrT q0v).filter fun u => u.1 ∈ twoPathInterior m path).card = 1 := by
    have hset : ((nbrT q0v).filter fun u => u.1 ∈ twoPathInterior m path) =
        {⟨path[1]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩} := by
      ext u
      simp only [nbrT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hint⟩
        rcases adj_vFixed_interior_iff hpath q0v.2 hq0_not hint hadj with ⟨_, hu⟩ | ⟨heq, _⟩
        · exact Subtype.ext hu
        · rw [hqL_getD] at heq; exact absurd (Subtype.ext heq) hq0_ne_qL
      · rintro rfl
        refine ⟨hpath.2.2.2.1 0 (by rw [hpath.1]; omega),
          (mem_twoPathInterior_iff hpath _).mpr ⟨0, by omega, rfl⟩⟩
    rw [hset, Finset.card_singleton]
  have hT_qL_int : ((nbrT qLv).filter fun u => u.1 ∈ twoPathInterior m path).card = 1 := by
    have hset : ((nbrT qLv).filter fun u => u.1 ∈ twoPathInterior m path) =
        {⟨path[twoPathLen m +
          1]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩} := by
      ext u
      simp only [nbrT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hint⟩
        rcases adj_vFixed_interior_iff hpath qLv.2 hqL_not hint hadj with ⟨heq, _⟩ | ⟨_, hu⟩
        · rw [hq0_getD] at heq; exact absurd (Subtype.ext heq.symm) hq0_ne_qL
        · exact Subtype.ext hu
      · rintro rfl
        refine ⟨(hpath.2.2.2.1 (twoPathLen m + 1) (by rw [hpath.1]; omega)).symm,
          (mem_twoPathInterior_iff hpath _).mpr ⟨twoPathLen m, by omega, rfl⟩⟩
    rw [hset, Finset.card_singleton]
  have hN0_pos : 1 ≤ N0.card := by
    obtain ⟨a, b, hadj, hcol⟩ := hRain ⟨nInt, by rw [hnumC]; omega⟩
    rw [twoPathHost_hasEdgeColor_iff] at hcol
    rcases hcol with ⟨j, hj, hc, _⟩ | ⟨_, u, _, _, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ | ⟨hc, _⟩ | ⟨_, _, hc, _⟩
    · change nInt = j at hc; change j < nInt at hj; omega
    · have ha_eq : (⟨a, S.edge_vert hadj⟩ : S.verts) = w_q0 :=
        Subtype.ext (Subtype.ext (ha.trans (congrArg (4 * ·) hq0_getD)))
      have hb_in : (⟨b, S.edge_vert hadj.symm⟩ : S.verts) ∈ N0 := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
        rw [← ha_eq]; exact hadj
      exact Finset.card_pos.mpr ⟨_, hb_in⟩
    · have hb_eq : (⟨b, S.edge_vert hadj.symm⟩ : S.verts) = w_q0 :=
        Subtype.ext (Subtype.ext (hb.trans (congrArg (4 * ·) hq0_getD)))
      have ha_in : (⟨a, S.edge_vert hadj⟩ : S.verts) ∈ N0 := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
        rw [← hb_eq]; exact hadj.symm
      exact Finset.card_pos.mpr ⟨_, ha_in⟩
    · change nInt = nInt + 1 at hc; omega
    · change nInt = nInt + 2 + _ at hc; omega
  have hNL_pos : 1 ≤ NL.card := by
    obtain ⟨a, b, hadj, hcol⟩ := hRain ⟨nInt + 1, by rw [hnumC]; omega⟩
    rw [twoPathHost_hasEdgeColor_iff] at hcol
    rcases hcol with ⟨j, hj, hc, _⟩ | ⟨hc, _⟩ | ⟨_, u, _, _, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ | ⟨_, _, hc, _⟩
    · change nInt + 1 = j at hc; change j < nInt at hj; omega
    · change nInt + 1 = nInt at hc; omega
    · have ha_eq : (⟨a, S.edge_vert hadj⟩ : S.verts) = w_qL :=
        Subtype.ext (Subtype.ext (ha.trans (congrArg (4 * ·) hqL_getD)))
      have hb_in : (⟨b, S.edge_vert hadj.symm⟩ : S.verts) ∈ NL := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
        rw [← ha_eq]; exact hadj
      exact Finset.card_pos.mpr ⟨_, hb_in⟩
    · have hb_eq : (⟨b, S.edge_vert hadj.symm⟩ : S.verts) = w_qL :=
        Subtype.ext (Subtype.ext (hb.trans (congrArg (4 * ·) hqL_getD)))
      have ha_in : (⟨a, S.edge_vert hadj⟩ : S.verts) ∈ NL := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
        rw [← hb_eq]; exact hadj.symm
      exact Finset.card_pos.mpr ⟨_, ha_in⟩
    · change nInt + 1 = nInt + 2 + _ at hc; omega
  have hdeg_q0 : degS w_q0 + 1 = degT q0v + N0.card := by
    have h1 := hdeg_split_S w_q0
    have h2 := hdeg_split_T q0v
    have h3 := hdeg_V0 q0v hq0_mem_F0
    change degS w_q0 = _ + N0.card at h1
    rw [h3] at h1
    rw [hT_q0_int] at h2
    omega
  have hdeg_qL : degS w_qL + 1 = degT qLv + NL.card := by
    have h1 := hdeg_split_S w_qL
    have h2 := hdeg_split_T qLv
    have h3 := hdeg_V0 qLv hqL_mem_F0
    change degS w_qL = _ + NL.card at h1
    rw [h3] at h1
    rw [hT_qL_int] at h2
    omega
  -- Step 3: Leaf-counting forces `∀ w ∈ V₁, 2 ≤ degS w`.
  have he_deg : ∀ w : S.verts, degT (e w) = degS w := fun w => by
    refine Finset.card_bij (fun z _ => e.symm z)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using e.symm.map_rel_iff.mpr (Finset.mem_filter.mp hz).2⟩)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun z hz => ⟨e z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        e.map_rel_iff.mpr (Finset.mem_filter.mp hz).2⟩, by simp⟩)
  have hdeg_T_q0 : degT q0v = 2 :=
    (hdegT_eq q0v).trans (hpath.2.2.2.2 q0v.1 (List.getElem_mem _) q0v.2)
  have hdeg_T_qL : degT qLv = 2 :=
    (hdegT_eq qLv).trans (hpath.2.2.2.2 qLv.1 (List.getElem_mem _) qLv.2)
  have hleaves_eq : (Finset.univ.filter fun w : S.verts => degS w = 1).card =
      (Finset.univ.filter fun v : {z // z ∈ T.vertices} => degT v = 1).card := by
    refine Finset.card_bij (fun w _ => e w)
      (fun w hw => by
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨Finset.mem_univ _, by rw [he_deg w]; exact hw.2⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun v hv => by
        rw [Finset.mem_filter] at hv
        refine ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply v⟩
        rw [← he_deg (e.symm v), e.apply_symm_apply]; exact hv.2)
  have hleaves_V0 :
      (Finset.univ.filter fun v : {z // z ∈ T.vertices} => degT v = 1).card ≤
      (V₀.filter fun w => degS w = 1).card := by
    refine Finset.card_le_card_of_injOn
      (fun v => if hv : v ∈ F₀ then liftF0 v hv else w_q0)
      (fun v hv => by
        have hv1 : degT v = 1 := (Finset.mem_filter.mp hv).2
        have hvF0 : v ∈ F₀ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hint => ?_⟩
          obtain ⟨i, hi, hveq⟩ := (mem_twoPathInterior_iff hpath v.1).mp hint
          have h2 : degT v = 2 := (hdegT_eq v).trans
            (hpath.2.2.2.2 v.1 (by rw [← hveq]; exact List.getElem_mem _) v.2)
          omega
        have hnq0 : v ≠ q0v := fun h => by subst h; omega
        have hnqL : v ≠ qLv := fun h => by subst h; omega
        simp only [hvF0, ↓reduceDIte]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [hlift_val v hvF0]⟩, ?_⟩
        rw [hdeg_other v hvF0 hnq0 hnqL]; exact hv1)
      (fun v₁ hv₁ v₂ hv₂ heq => by
        have hv1F0 : v₁ ∈ F₀ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hint => ?_⟩
          obtain ⟨i, hi, hveq⟩ := (mem_twoPathInterior_iff hpath v₁.1).mp hint
          have h2 : degT v₁ = 2 := (hdegT_eq v₁).trans
            (hpath.2.2.2.2 v₁.1 (by rw [← hveq]; exact List.getElem_mem _) v₁.2)
          have := (Finset.mem_filter.mp hv₁).2; omega
        have hv2F0 : v₂ ∈ F₀ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hint => ?_⟩
          obtain ⟨i, hi, hveq⟩ := (mem_twoPathInterior_iff hpath v₂.1).mp hint
          have h2 : degT v₂ = 2 := (hdegT_eq v₂).trans
            (hpath.2.2.2.2 v₂.1 (by rw [← hveq]; exact List.getElem_mem _) v₂.2)
          have := (Finset.mem_filter.mp hv₂).2; omega
        simp only [hv1F0, hv2F0, ↓reduceDIte] at heq
        have hval : 4 * v₁.1 = 4 * v₂.1 := congrArg (fun z : S.verts => z.1.1) heq
        exact Subtype.ext (by omega))
  have hS_card_ge2 : 2 ≤ Fintype.card S.verts := by
    have : V₁.card ≤ Fintype.card S.verts := by omega
    omega
  have hdegS_pos : ∀ w : S.verts, 1 ≤ degS w := fun w => by
    have hex : ∃ z : S.verts, z ≠ w := by
      by_contra hall
      push Not at hall
      have hle : Fintype.card S.verts ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
      omega
    obtain ⟨z, hne⟩ := hex
    obtain ⟨p⟩ := hSTree.1 w z
    cases p with
    | nil => exact absurd rfl hne
    | cons hadj _ =>
      exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
  have hV1_deg_ge2 : ∀ w ∈ V₁, 2 ≤ degS w := by
    intro w hw
    have hpos := hdegS_pos w
    by_contra hlt
    have h1 : degS w = 1 := by omega
    have hsub : (V₀.filter fun z => degS z = 1) ⊂
        (Finset.univ.filter fun z : S.verts => degS z = 1) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, ?_⟩
      intro heq
      have hw_in : w ∈ V₀.filter fun z => degS z = 1 := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      have h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw_in).1).2
      have hne0 := (Finset.mem_filter.mp hw).2
      exact hne0 h0
    have hlt_card := Finset.card_lt_card hsub
    omega
  -- Step 4: Degree-sum comparison forces `N0.card = 1`, `NL.card = 1`, and `∀ w ∈ V₁, degS w = 2`.
  have hsum_deg_eq : ∑ w : S.verts, degS w =
      ∑ v : {z // z ∈ T.vertices}, degT v := by
    refine Fintype.sum_equiv e.toEquiv _ _ fun w => (he_deg w).symm
  have hsum_S_split : ∑ w : S.verts, degS w =
      (∑ w ∈ V₀, degS w) + ∑ w ∈ V₁, degS w := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S.verts)
      (fun w => w.1.1 % 4 = 0) (fun w => degS w)
    simpa [V₀, V₁] using this.symm
  have hsum_T_split : ∑ v : {z // z ∈ T.vertices}, degT v =
      (∑ v ∈ F₀, degT v) + ∑ v ∈ F₁, degT v := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset {z // z ∈ T.vertices})
      (fun v => v.1 ∉ twoPathInterior m path) (fun v => degT v)
    simpa [F₀, F₁] using this.symm
  have hsum_F1 : ∑ v ∈ F₁, degT v = 2 * (twoPathLen m + 1) := by
    have hconst : ∀ v ∈ F₁, degT v = 2 := by
      intro v hv
      obtain ⟨i, _, hveq⟩ := (mem_twoPathInterior_iff hpath v.1).mp (Finset.mem_filter.mp hv).2
      exact (hdegT_eq v).trans (hpath.2.2.2.2 v.1 (by rw [← hveq]; exact List.getElem_mem _) v.2)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hF1_card, mul_comm]
  have hsum_V0 : (∑ w ∈ V₀, degS w) + 2 =
      (∑ v ∈ F₀, degT v) + N0.card + NL.card := by
    let fLift (v : {z // z ∈ T.vertices}) : S.verts :=
      if hv : v ∈ F₀ then liftF0 v hv else w_q0
    have hbij_sum : ∑ w ∈ V₀, degS w = ∑ v ∈ F₀, degS (fLift v) := by
      refine (Finset.sum_bij (fun (v : {z // z ∈ T.vertices}) (hv : v ∈ F₀) => liftF0 v hv)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hlift_val v hv]⟩)
        (fun v₁ hv₁ v₂ hv₂ heq => by
          have hval : 4 * v₁.1 = 4 * v₂.1 := congrArg (fun z : S.verts => z.1.1) heq
          exact Subtype.ext (by omega))
        (fun w hw => by
          have h0 := (Finset.mem_filter.mp hw).2
          have ⟨hvT, hvnot⟩ := htag0_vert w.1 h0
          refine ⟨⟨w.1.1 / 4, hvT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvnot⟩, ?_⟩
          exact Subtype.ext (Subtype.ext (by dsimp only [liftF0]; omega)))
        (fun v hv => by dsimp only [fLift]; simp only [hv, ↓reduceDIte])).symm
    rw [hbij_sum]
    have hq0_in : q0v ∈ F₀ := hq0_mem_F0
    have hqL_in : qLv ∈ F₀.erase q0v := Finset.mem_erase.mpr ⟨hq0_ne_qL.symm, hqL_mem_F0⟩
    rw [← Finset.add_sum_erase F₀ (fun v => degS (fLift v)) hq0_in,
      ← Finset.add_sum_erase (F₀.erase q0v) (fun v => degS (fLift v)) hqL_in]
    rw [← Finset.add_sum_erase F₀ (fun v => degT v) hq0_in,
      ← Finset.add_sum_erase (F₀.erase q0v) (fun v => degT v) hqL_in]
    have hrest : ∑ v ∈ (F₀.erase q0v).erase qLv, degS (fLift v) =
        ∑ v ∈ (F₀.erase q0v).erase qLv, degT v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvL : v ≠ qLv := (Finset.mem_erase.mp hv).1
      have hv0 : v ≠ q0v := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      have hvF : v ∈ F₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
      dsimp only [fLift]; simp only [hvF, ↓reduceDIte]
      exact hdeg_other v hvF hv0 hvL
    rw [hrest]
    have hf0 : fLift q0v = w_q0 := by dsimp only [fLift]; simp only [hq0_mem_F0, ↓reduceDIte]; rfl
    have hfL : fLift qLv = w_qL := by dsimp only [fLift]; simp only [hqL_mem_F0, ↓reduceDIte]; rfl
    rw [hf0, hfL]
    omega
  have hsum_V1_ge : 2 * (twoPathLen m + 1) ≤ ∑ w ∈ V₁, degS w := by
    calc 2 * (twoPathLen m + 1) = ∑ _w ∈ V₁, 2 := by
          rw [Finset.sum_const, smul_eq_mul, hV1_card, mul_comm]
      _ ≤ ∑ w ∈ V₁, degS w := Finset.sum_le_sum fun w hw => hV1_deg_ge2 w hw
  have hN0_eq1 : N0.card = 1 := by omega
  have hNL_eq1 : NL.card = 1 := by omega
  have hsum_V1_eq : ∑ w ∈ V₁, degS w = ∑ _w ∈ V₁, 2 := by
    rw [Finset.sum_const, smul_eq_mul, hV1_card, mul_comm]; omega
  have hV1_deg_eq2 : ∀ w ∈ V₁, degS w = 2 := fun w hw => by
    have hge := hV1_deg_ge2 w hw
    have hle : degS w ≤ 2 := by
      by_contra hgt
      have hlt : ∑ z ∈ V₁, 2 < ∑ z ∈ V₁, degS z :=
        Finset.sum_lt_sum (fun z hz => hV1_deg_ge2 z hz) ⟨w, hw, by omega⟩
      omega
    omega
  have hV1_nbr2 : ∀ w : S.verts, w.1.1 % 4 ≠ 0 →
      ∃ a b : S.verts, a ≠ b ∧ ∀ z : S.verts, S.coe.Adj w z ↔ z = a ∨ z = b := by
    intro w hw
    have hc2 : (nbrS w).card = 2 := hV1_deg_eq2 w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hc2
    refine ⟨a, b, hab, fun z => ?_⟩
    have hmem : z ∈ nbrS w ↔ S.coe.Adj w z := by simp [nbrS]
    rw [← hmem, hset, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨w0, hN0_eq⟩ := Finset.card_eq_one.mp hN0_eq1
  obtain ⟨wL, hNL_eq⟩ := Finset.card_eq_one.mp hNL_eq1
  have hw0_in_N0 : w0 ∈ N0 := by rw [hN0_eq]; exact Finset.mem_singleton_self _
  have hwL_in_NL : wL ∈ NL := by rw [hNL_eq]; exact Finset.mem_singleton_self _
  have hw0_adj_q0 : S.coe.Adj w_q0 w0 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hw0_in_N0).1).2
  have hwL_adj_qL : S.coe.Adj w_qL wL :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hwL_in_NL).1).2
  have hw0_mod : w0.1.1 % 4 ≠ 0 := (Finset.mem_filter.mp hw0_in_N0).2
  have hwL_mod : wL.1.1 % 4 ≠ 0 := (Finset.mem_filter.mp hwL_in_NL).2
  have hw0_info : ∃ u0 ∈ x.host.vertices, lookupCol x.host x.colList u0 = m * m ∧
      w0.1.1 = 4 * u0 + 2 := by
    rcases htag0_cross w_q0.1 w0.1 (by simp [w_q0, hlift_val q0v hq0_mem_F0]) hw0_mod
        (S.adj_sub hw0_adj_q0) with ⟨_, h⟩ | ⟨hL, _⟩
    · exact h
    · change 4 * q0v.1 = 4 * path.getD (twoPathLen m + 2) 0 at hL
      rw [hqL_getD] at hL; exact absurd (Subtype.ext (by omega)) hq0_ne_qL
  have hwL_info : ∃ uL ∈ x.host.vertices, lookupCol x.host x.colList uL = m * m + 1 ∧
      wL.1.1 = 4 * uL + 1 := by
    rcases htag0_cross w_qL.1 wL.1 (by simp [w_qL, hlift_val qLv hqL_mem_F0]) hwL_mod
        (S.adj_sub hwL_adj_qL) with ⟨h0, _⟩ | ⟨_, h⟩
    · change 4 * qLv.1 = 4 * path.getD 0 0 at h0
      rw [hq0_getD] at h0; exact absurd (Subtype.ext (by omega)) hq0_ne_qL.symm
    · exact h
  obtain ⟨u0, hu0, hcu0, hw0_eq⟩ := hw0_info
  obtain ⟨uL, huL, hcuL, hwL_eq⟩ := hwL_info
  have hcross_S : ∀ z₀ z₁ : S.verts, z₀.1.1 % 4 = 0 → z₁.1.1 % 4 ≠ 0 → S.coe.Adj z₀ z₁ →
      (z₀ = w_q0 ∧ z₁ = w0) ∨ (z₀ = w_qL ∧ z₁ = wL) := by
    intro z₀ z₁ h0 h1 hadj
    rcases htag0_cross z₀.1 z₁.1 h0 h1 (S.adj_sub hadj) with ⟨h0eq, _⟩ | ⟨hLeq, _⟩
    · have hz0 : z₀ = w_q0 := Subtype.ext (Subtype.ext (by rw [h0eq, hq0_getD]))
      subst hz0
      have hz1_in : z₁ ∈ N0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, h1⟩
      rw [hN0_eq, Finset.mem_singleton] at hz1_in
      exact Or.inl ⟨rfl, hz1_in⟩
    · have hz0 : z₀ = w_qL := Subtype.ext (Subtype.ext (by rw [hLeq, hqL_getD]))
      subst hz0
      have hz1_in : z₁ ∈ NL :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, h1⟩
      rw [hNL_eq, Finset.mem_singleton] at hz1_in
      exact Or.inr ⟨rfl, hz1_in⟩
  have hV1_natCard : Nat.card {w : S.verts // w.1.1 % 4 ≠ 0} = twoPathLen m + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hV1_card
  refine ⟨hvFixed_in_S, hvFixed_adj_S, htag0_vert, htag0_adj,
    w_q0, w_qL, w0, wL, ⟨u0, hu0⟩, ⟨uL, huL⟩,
    by rw [hq0_getD], by rw [hqL_getD],
    hcu0, hcuL, hw0_eq, hwL_eq, hw0_adj_q0, hwL_adj_qL, hcross_S, hV1_nbr2, hV1_natCard⟩

/-- **Part 1 + Part 2 of Surjectivity**: For any rainbow subgraph `S` of `twoPathHost` isomorphic
to the tree `T`, the tag-0 vertices of `S` are `{4 * v | v ∈ T \ interior}`, every edge of `eInt`
is in `S`, `4 * q0` and `4 * qL` have unique non-tag-0 neighbours `w0` (`% 4 = 2`, colour `m^2`)
and `wL` (`% 4 = 1`, colour `m^2 + 1`), and the unique path `P'` in `S.coe` from `w0` to `wL`
stays strictly outside tag-0, covers all non-tag-0 vertices of `S`,
  and has length `twoPathLen m`. -/
theorem twoPath_rainbow_structure {k m : ℕ} (hm : 4 ≤ m) {T : Graph} (hT : T.induced.IsTree)
    {path : List ℕ} (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance}
    (S : (twoPathHost (((k, m), (T, path)), x)).2.toGraph.induced.Subgraph)
    (e : S.coe ≃g T.induced)
    (hRain : (twoPathHost (((k, m), (T, path)), x)).2.IsRainbow S) :
    let H := (twoPathHost (((k, m), (T, path)), x)).2
    (∀ v ∈ T.vertices, v ∉ twoPathInterior m path →
      ∃ hv : 4 * v ∈ H.toGraph.vertices, ⟨4 * v, hv⟩ ∈ S.verts) ∧
    (∀ u v : {w // w ∈ T.vertices},
      u.1 ∉ twoPathInterior m path → v.1 ∉ twoPathInterior m path →
      T.induced.Adj u v →
      ∃ (hu : 4 * u.1 ∈ H.toGraph.vertices) (hv : 4 * v.1 ∈ H.toGraph.vertices),
        S.Adj ⟨4 * u.1, hu⟩ ⟨4 * v.1, hv⟩) ∧
    ∃ (u0 uL : {w // w ∈ x.host.vertices})
      (hw0 : 4 * u0.1 + 2 ∈ H.toGraph.vertices) (hwL : 4 * uL.1 + 1 ∈ H.toGraph.vertices)
      (h0S : ⟨4 * u0.1 + 2, hw0⟩ ∈ S.verts) (hLS : ⟨4 * uL.1 + 1, hwL⟩ ∈ S.verts)
      (P' : S.coe.Walk ⟨⟨4 * u0.1 + 2, hw0⟩, h0S⟩ ⟨⟨4 * uL.1 + 1, hwL⟩, hLS⟩),
      lookupCol x.host x.colList u0.1 = m * m ∧
      lookupCol x.host x.colList uL.1 = m * m + 1 ∧
      (∃ hq0 : 4 * path.getD 0 0 ∈ H.toGraph.vertices,
        S.Adj ⟨4 * path.getD 0 0, hq0⟩ ⟨4 * u0.1 + 2, hw0⟩) ∧
      (∃ hqL : 4 * path.getD (twoPathLen m + 2) 0 ∈ H.toGraph.vertices,
        S.Adj ⟨4 * path.getD (twoPathLen m + 2) 0, hqL⟩ ⟨4 * uL.1 + 1, hwL⟩) ∧
      P'.IsPath ∧
      P'.length = twoPathLen m ∧
      (∀ w : S.verts, w.1.1 % 4 ≠ 0 ↔ w ∈ P'.support) := by
  intro H
  classical
  have hSTree : S.coe.IsTree := isTree_of_iso e hT
  obtain ⟨hvFixed_in_S, hvFixed_adj_S, htag0_vert, htag0_adj,
    w_q0, w_qL, w0, wL, u0, uL, hwq0_eq, hwqL_eq,
    hcu0, hcuL, hw0_eq, hwL_eq, hw0_adj_q0, hwL_adj_qL, hcross_S, hV1_nbr2, hV1_natCard⟩ :=
    twoPath_rainbow_fixed_part hm hT hpath S e hRain
  have hV1_card : (Finset.univ.filter fun w : S.verts => w.1.1 % 4 ≠ 0).card =
      twoPathLen m + 1 := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hV1_natCard
  have hLpos : 34 ≤ twoPathLen m := by simp only [twoPathLen_def, twoPathSubdivLen_def]; nlinarith
  set q0v : {v // v ∈ T.vertices} :=
    ⟨path[0]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
  set qLv : {v // v ∈ T.vertices} :=
    ⟨path[twoPathLen m + 2]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
  have hq0_getD : path.getD 0 0 = q0v.1 := List.getD_eq_getElem _ _ (by rw [hpath.1]; omega)
  have hqL_getD : path.getD (twoPathLen m + 2) 0 = qLv.1 :=
    List.getD_eq_getElem _ _ (by rw [hpath.1]; omega)
  have hq0_not : q0v.1 ∉ twoPathInterior m path := q0_not_mem_twoPathInterior hpath
  have hw0_mod : w0.1.1 % 4 ≠ 0 := by omega
  have hwL_mod : wL.1.1 % 4 ≠ 0 := by omega
  have hw0_ne_wL : w0 ≠ wL := fun h => by
    have := congrArg (fun z : S.verts => z.1.1) h; omega
  have hwq0_mod : w_q0.1.1 % 4 = 0 := by omega
  have hwqL_mod : w_qL.1.1 % 4 = 0 := by omega
  -- Step 5 (Part 2): Unique path `P'` in `S.coe` from `w0` to `wL` stays inside `V₁`.
  obtain ⟨P', hP'path, _⟩ := (SimpleGraph.isTree_iff_existsUnique_path.mp hSTree).2 w0 wL
  have hP'_in_V1 : ∀ w ∈ P'.support, w.1.1 % 4 ≠ 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨w_bad, hw_mem, hw_mod⟩ := hnot
    obtain ⟨i_bad, hi_bad, hi_eq⟩ := (mem_support_iff_exists_getVert P' w_bad).mp hw_mem
    have hex0 : ∃ i, i ≤ P'.length ∧ (P'.getVert i).1.1 % 4 = 0 :=
      ⟨i_bad, hi_bad, by rw [hi_eq]; exact hw_mod⟩
    let iFirst := Nat.find hex0
    have hiF_spec := Nat.find_spec hex0
    have hiF_pos : 0 < iFirst := by
      by_contra h0
      have hzero : Nat.find hex0 = 0 := by omega
      have := hiF_spec.2
      rw [hzero, SimpleGraph.Walk.getVert_zero] at this
      exact hw0_mod this
    have hiF_prev_mod : (P'.getVert (iFirst - 1)).1.1 % 4 ≠ 0 := by
      intro h0
      have hlt := Nat.find_min hex0 (m := iFirst - 1) (by omega)
      exact hlt ⟨by omega, h0⟩
    have hadj_F : S.coe.Adj (P'.getVert iFirst) (P'.getVert (iFirst - 1)) := by
      have h := walk_adj_getVert_succ P' (i := iFirst - 1) (by omega)
      rw [show iFirst - 1 + 1 = iFirst by omega] at h
      exact h.symm
    have hF_is_q0 : P'.getVert iFirst = w_q0 ∧ iFirst = 1 := by
      rcases hcross_S _ _ hiF_spec.2 hiF_prev_mod hadj_F with ⟨hq, hw⟩ | ⟨hq, hw⟩
      · have h0 := walk_getVert_inj_of_isPath hP'path (by omega) (by omega)
          (hw.trans (SimpleGraph.Walk.getVert_zero P').symm)
        exact ⟨hq, by omega⟩
      · have hL := walk_getVert_inj_of_isPath hP'path (by omega) le_rfl
          (hw.trans (SimpleGraph.Walk.getVert_length P').symm)
        omega
    have hexL : ∃ d, d ≤ P'.length ∧ (P'.getVert (P'.length - d)).1.1 % 4 = 0 :=
      ⟨P'.length - i_bad, by omega, by
        rw [show P'.length - (P'.length - i_bad) = i_bad by omega, hi_eq]; exact hw_mod⟩
    let dLast := Nat.find hexL
    have hdL_spec := Nat.find_spec hexL
    have hdL_pos : 0 < dLast := by
      by_contra h0
      have hzero : dLast = 0 := by omega
      have hspec2 : (P'.getVert (P'.length - dLast)).1.1 % 4 = 0 := hdL_spec.2
      rw [hzero, Nat.sub_zero, SimpleGraph.Walk.getVert_length] at hspec2
      exact hwL_mod hspec2
    set iLast := P'.length - dLast
    have hiL_lt : iLast < P'.length := by omega
    have hiL_next_mod : (P'.getVert (iLast + 1)).1.1 % 4 ≠ 0 := by
      intro h0
      have hlt := Nat.find_min hexL (m := dLast - 1) (by omega)
      have heq : P'.length - (dLast - 1) = iLast + 1 := by omega
      exact hlt ⟨by omega, by rw [heq]; exact h0⟩
    have hadj_L : S.coe.Adj (P'.getVert iLast) (P'.getVert (iLast + 1)) :=
      walk_adj_getVert_succ P' hiL_lt
    have hL_is_qL : P'.getVert iLast = w_qL ∧ iLast + 1 = P'.length := by
      rcases hcross_S _ _ hdL_spec.2 hiL_next_mod hadj_L with ⟨hq, hw⟩ | ⟨hq, hw⟩
      · have h0 := walk_getVert_inj_of_isPath hP'path (by omega) (by omega)
          (hw.trans (SimpleGraph.Walk.getVert_zero P').symm)
        omega
      · have hL := walk_getVert_inj_of_isPath hP'path (by omega) le_rfl
          (hw.trans (SimpleGraph.Walk.getVert_length P').symm)
        exact ⟨hq, hL⟩
    have h1_le_iL : 1 ≤ iLast := by
      have : iFirst ≤ iLast := by
        by_contra hgt
        have hlt := Nat.find_min hex0 (m := iLast) (by omega)
        exact hlt ⟨by omega, hdL_spec.2⟩
      omega
    let Q := walkTake (walkDrop P' 1) (iLast - 1)
    have hQ := walkSlice_support_sub P' 1 iLast h1_le_iL (by omega)
    have hQ_all0 : ∀ k ≤ iLast - 1, (Q.getVert k).1.1 % 4 = 0 := by
      intro k hk
      induction k with
      | zero =>
        rw [hQ.2.1 0 (by omega), show 1 + 0 = iFirst by omega, hF_is_q0.1]
        exact hwq0_mod
      | succ k ih =>
        have hk0 := ih (by omega)
        have hadj_k : S.coe.Adj (Q.getVert k) (Q.getVert (k + 1)) :=
          walk_adj_getVert_succ Q (by rw [hQ.1]; omega)
        by_contra hne0
        rcases hcross_S _ _ hk0 hne0 hadj_k with ⟨_, h0⟩ | ⟨_, hL⟩
        · rw [hQ.2.1 (k + 1) hk] at h0
          have := walk_getVert_inj_of_isPath hP'path (by omega) (by omega)
            (h0.trans (SimpleGraph.Walk.getVert_zero P').symm)
          omega
        · rw [hQ.2.1 (k + 1) hk] at hL
          have := walk_getVert_inj_of_isPath hP'path (by omega) le_rfl
            (hL.trans (SimpleGraph.Walk.getVert_length P').symm)
          omega
    have hwalk_T : ∀ n (hn : n ≤ iLast - 1),
        ∃ (w : T.induced.Walk q0v
          ⟨(Q.getVert n).1.1 / 4, (htag0_vert (Q.getVert n).1 (hQ_all0 n hn)).1⟩),
          ∀ z ∈ w.support, z.1 ∉ twoPathInterior m path := by
      intro n hn
      induction n with
      | zero =>
        have h0eq : (Q.getVert 0).1.1 / 4 = q0v.1 := by
          rw [hQ.2.1 0 (by omega), show 1 + 0 = iFirst by omega, hF_is_q0.1]
          omega
        refine ⟨SimpleGraph.Walk.copy SimpleGraph.Walk.nil rfl (Subtype.ext h0eq.symm), ?_⟩
        intro z hz
        rw [SimpleGraph.Walk.support_copy] at hz
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz; exact hq0_not
      | succ n ih =>
        obtain ⟨w, hw⟩ := ih (by omega)
        have hadj_n : S.coe.Adj (Q.getVert n) (Q.getVert (n + 1)) :=
          walk_adj_getVert_succ Q (by rw [hQ.1]; omega)
        have hTadj : T.induced.Adj
            ⟨(Q.getVert n).1.1 / 4, (htag0_vert (Q.getVert n).1 (hQ_all0 n (by omega))).1⟩
            ⟨(Q.getVert (n + 1)).1.1 / 4,
              (htag0_vert (Q.getVert (n + 1)).1 (hQ_all0 (n + 1) hn)).1⟩ :=
          htag0_adj (Q.getVert n).1 (Q.getVert (n + 1)).1 (hQ_all0 n (by omega))
            (hQ_all0 (n + 1) hn) (S.adj_sub hadj_n)
        refine ⟨w.append (SimpleGraph.Walk.cons hTadj .nil), ?_⟩
        intro z hz
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
        rcases hz with hz1 | hz2
        · exact hw z hz1
        · have hz2' := List.mem_of_mem_tail hz2
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz2'
          rcases hz2' with rfl | rfl
          · exact (htag0_vert (Q.getVert n).1 (hQ_all0 n (by omega))).2
          · exact (htag0_vert (Q.getVert (n + 1)).1 (hQ_all0 (n + 1) hn)).2
    obtain ⟨wT, hwT⟩ := hwalk_T (iLast - 1) le_rfl
    have hEnd : (Q.getVert (iLast - 1)).1.1 / 4 = qLv.1 := by
      rw [hQ.2.1 (iLast - 1) le_rfl, show 1 + (iLast - 1) = iLast by omega, hL_is_qL.1]
      omega
    exact not_walk_vFixed_q0_qL hT hpath (wT.copy rfl (Subtype.ext hEnd)) (by
      intro z hz; rw [SimpleGraph.Walk.support_copy] at hz; exact hwT z hz)
  -- Step 6: `V₀ ∪ P'.support` is closed under adjacency in `S.coe`, hence covers `S.verts`.
  have hP'_len_pos : 1 ≤ P'.length := by
    by_contra h0
    have hz : P'.length = 0 := by omega
    have h1 := SimpleGraph.Walk.getVert_zero P'
    have h2 := SimpleGraph.Walk.getVert_length P'
    rw [hz] at h2
    exact hw0_ne_wL (h1.symm.trans h2)
  have htwo_nbrs : ∀ (w n₁ n₂ b : S.verts), w.1.1 % 4 ≠ 0 → n₁ ≠ n₂ →
      S.coe.Adj w n₁ → S.coe.Adj w n₂ → S.coe.Adj w b → b = n₁ ∨ b = n₂ := by
    intro w n₁ n₂ b hw hne hn1 hn2 hb
    obtain ⟨x₁, x₂, _, hiff⟩ := hV1_nbr2 w hw
    rcases (hiff n₁).mp hn1 with rfl | rfl <;>
    rcases (hiff n₂).mp hn2 with rfl | rfl <;>
    · first | exact absurd rfl hne | exact (hiff b).mp hb | exact ((hiff b).mp hb).symm
  have hclosed : ∀ a b : S.verts, (a.1.1 % 4 = 0 ∨ a ∈ P'.support) → S.coe.Adj a b →
      (b.1.1 % 4 = 0 ∨ b ∈ P'.support) := by
    intro a b ha hadj
    by_cases hb0 : b.1.1 % 4 = 0
    · exact Or.inl hb0
    · right
      rcases ha with ha0 | haP
      · rcases hcross_S a b ha0 hb0 hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact SimpleGraph.Walk.start_mem_support P'
        · exact SimpleGraph.Walk.end_mem_support P'
      · obtain ⟨i, hi, rfl⟩ := (mem_support_iff_exists_getVert P' a).mp haP
        have ha_mod := hP'_in_V1 _ haP
        by_cases hi0 : i = 0
        · subst hi0
          rw [SimpleGraph.Walk.getVert_zero] at hadj ha_mod
          have hadj1 : S.coe.Adj w0 (P'.getVert 1) := by
            simpa using walk_adj_getVert_succ P' (i := 0) (by omega)
          have hne : w_q0 ≠ P'.getVert 1 := fun h => by
            have h1 := hP'_in_V1 (P'.getVert 1) (SimpleGraph.Walk.getVert_mem_support P' 1)
            rw [← h] at h1; exact h1 hwq0_mod
          rcases htwo_nbrs w0 w_q0 (P'.getVert 1) b ha_mod hne hw0_adj_q0.symm hadj1 hadj with
            rfl | rfl
          · exact absurd hwq0_mod hb0
          · exact SimpleGraph.Walk.getVert_mem_support P' 1
        · by_cases hiL : i = P'.length
          · subst hiL
            rw [SimpleGraph.Walk.getVert_length] at hadj ha_mod
            have hadj1 : S.coe.Adj wL (P'.getVert (P'.length - 1)) := by
              have h := walk_adj_getVert_succ P' (i := P'.length - 1) (by omega)
              rw [show P'.length - 1 + 1 = P'.length by omega,
                SimpleGraph.Walk.getVert_length] at h
              exact h.symm
            have hne : w_qL ≠ P'.getVert (P'.length - 1) := fun h => by
              have h1 := hP'_in_V1 _ (SimpleGraph.Walk.getVert_mem_support P' (P'.length - 1))
              rw [← h] at h1; exact h1 hwqL_mod
            rcases htwo_nbrs wL w_qL (P'.getVert (P'.length - 1)) b ha_mod hne
                hwL_adj_qL.symm hadj1 hadj with rfl | rfl
            · exact absurd hwqL_mod hb0
            · exact SimpleGraph.Walk.getVert_mem_support P' (P'.length - 1)
          · have hadj_prev : S.coe.Adj (P'.getVert i) (P'.getVert (i - 1)) := by
              have h := walk_adj_getVert_succ P' (i := i - 1) (by omega)
              rw [show i - 1 + 1 = i by omega] at h; exact h.symm
            have hadj_next : S.coe.Adj (P'.getVert i) (P'.getVert (i + 1)) :=
              walk_adj_getVert_succ P' (i := i) (by omega)
            have hne : P'.getVert (i - 1) ≠ P'.getVert (i + 1) := fun h => by
              have := walk_getVert_inj_of_isPath hP'path (by omega) (by omega) h; omega
            rcases htwo_nbrs (P'.getVert i) (P'.getVert (i - 1)) (P'.getVert (i + 1)) b
                ha_mod hne hadj_prev hadj_next hadj with rfl | rfl
            · exact SimpleGraph.Walk.getVert_mem_support P' (i - 1)
            · exact SimpleGraph.Walk.getVert_mem_support P' (i + 1)
  have hall_covered : ∀ w : S.verts, w.1.1 % 4 = 0 ∨ w ∈ P'.support := by
    intro w
    obtain ⟨q⟩ := hSTree.1 w0 w
    have hstep : ∀ {a b : S.verts} (q : S.coe.Walk a b),
        (a.1.1 % 4 = 0 ∨ a ∈ P'.support) → (b.1.1 % 4 = 0 ∨ b ∈ P'.support) := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hclosed _ _ ha hadj)
    exact hstep q (Or.inr (SimpleGraph.Walk.start_mem_support P'))
  have hV1_iff_P' : ∀ w : S.verts, w.1.1 % 4 ≠ 0 ↔ w ∈ P'.support := fun w =>
    ⟨fun hne => (hall_covered w).resolve_left hne, fun hw => hP'_in_V1 w hw⟩
  have hP'_len : P'.length = twoPathLen m := by
    have htoFinset : P'.support.toFinset =
        (Finset.univ.filter fun w : S.verts => w.1.1 % 4 ≠ 0) := by
      ext w; simp [hV1_iff_P']
    have hcard : P'.support.length =
        (Finset.univ.filter fun w : S.verts => w.1.1 % 4 ≠ 0).card := by
      rw [← htoFinset, List.toFinset_card_of_nodup hP'path.support_nodup]
    rw [SimpleGraph.Walk.length_support, hV1_card] at hcard
    omega
  have hw0V : 4 * u0.1 + 2 ∈ H.toGraph.vertices := hw0_eq ▸ w0.1.2
  have hwLV : 4 * uL.1 + 1 ∈ H.toGraph.vertices := hwL_eq ▸ wL.1.2
  have hw0S : ⟨4 * u0.1 + 2, hw0V⟩ ∈ S.verts := by
    convert w0.2 using 1; exact Subtype.ext hw0_eq.symm
  have hwLS : ⟨4 * uL.1 + 1, hwLV⟩ ∈ S.verts := by
    convert wL.2 using 1; exact Subtype.ext hwL_eq.symm
  have hw0_cast : w0 = ⟨⟨4 * u0.1 + 2, hw0V⟩, hw0S⟩ := Subtype.ext (Subtype.ext hw0_eq)
  have hwL_cast : wL = ⟨⟨4 * uL.1 + 1, hwLV⟩, hwLS⟩ := Subtype.ext (Subtype.ext hwL_eq)
  refine ⟨hvFixed_in_S, hvFixed_adj_S, u0, uL, hw0V, hwLV, hw0S, hwLS,
    P'.copy hw0_cast hwL_cast, hcu0, hcuL, ?_, ?_, ?_, ?_, ?_⟩
  · have hq0V : 4 * path.getD 0 0 ∈ H.toGraph.vertices := hwq0_eq ▸ w_q0.1.2
    refine ⟨hq0V, ?_⟩
    have h1 : (⟨4 * path.getD 0 0, hq0V⟩ : {z // z ∈ H.toGraph.vertices}) = w_q0.1 :=
      Subtype.ext hwq0_eq.symm
    have h2 : (⟨4 * u0.1 + 2, hw0V⟩ : {z // z ∈ H.toGraph.vertices}) = w0.1 :=
      Subtype.ext hw0_eq.symm
    rw [h1, h2]; exact hw0_adj_q0
  · have hqLV : 4 * path.getD (twoPathLen m + 2) 0 ∈ H.toGraph.vertices := hwqL_eq ▸ w_qL.1.2
    refine ⟨hqLV, ?_⟩
    have h1 : (⟨4 * path.getD (twoPathLen m + 2) 0, hqLV⟩ : {z // z ∈ H.toGraph.vertices}) =
        w_qL.1 := Subtype.ext hwqL_eq.symm
    have h2 : (⟨4 * uL.1 + 1, hwLV⟩ : {z // z ∈ H.toGraph.vertices}) = wL.1 :=
      Subtype.ext hwL_eq.symm
    rw [h1, h2]; exact hwL_adj_qL
  · simpa using hP'path
  · simp [hP'_len]
  · intro w; rw [SimpleGraph.Walk.support_copy]; exact hV1_iff_P' w

end ReverseStructure

end Papers.arxiv_2301_01696
