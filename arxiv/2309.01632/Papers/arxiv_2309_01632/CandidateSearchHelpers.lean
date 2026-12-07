module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.DataStructure.DisjointSet.UnionFind
public import Papers.arxiv_2309_01632.EvaluateTreeAlgorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Candidate Search Helpers: Heap Extraction, Cycle Reconstruction, Kruskal Bridge, and k-Means

This module supplies verified, cost-instrumented subroutines used by Algorithms 1–2
(`main.tex:748-785`) in `HeuristicsAndCycles.lean`:

- `Papers.arxiv_2309_01632.popKCosted_spec`: top-`k` extraction correctness for `BraunHeap`.
- `Papers.arxiv_2309_01632.reconstructCycleAlg`: executable `O(n)` cycle reconstruction
  `cycle(p, u, v)` (`main.tex:760, 781`) returning exact `(fundamentalCycle ...).verts`.
- `Papers.arxiv_2309_01632.kruskalScan_perm_spec`: MST and cycle-edge partitioning guarantees for
  `findSpanningTreeAlg` on any sorted permutation of `graphEdges G w`.
- `Papers.arxiv_2309_01632.kMeansCosted`: Lloyd `k`-means clustering over `{±F_{_,e} : e ∈ E}` in
  exact `iters * (2 * m * k + 2 * m + k)` primitive steps (`main.tex:303-304, 770`).
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators InnerProductSpace
open Cslib.Algorithms.Lean.Kruskal
open Cslib.DataStructure
open Cslib.DataStructure.DisjointSet

section HeapPopKCorrectness

private theorem popKCosted_zero {α : Type*} (ge : α → α → Bool) (h : BraunHeap α) :
    BraunHeap.popKCosted ge 0 h = ⟨[], 0⟩ := rfl

private theorem popKCosted_succ {α : Type*} (ge : α → α → Bool) (k : ℕ) (h : BraunHeap α) :
    BraunHeap.popKCosted ge (k + 1) h =
      let res := BraunHeap.popMaxCosted ge h
      match res.val with
      | none => ⟨[], res.steps⟩
      | some (x, h') =>
        let rest := BraunHeap.popKCosted ge k h'
        ⟨x :: rest.val, res.steps + rest.steps⟩ := rfl

private theorem popMaxCosted_empty {α : Type*} (ge : α → α → Bool) :
    (BraunHeap.popMaxCosted ge (.empty : BraunHeap α)).val = none := rfl

theorem braunHeap_empty_size {α : Type*} : (BraunHeap.empty : BraunHeap α).size = 0 := rfl

theorem braunHeap_empty_toList {α : Type*} :
    (BraunHeap.empty : BraunHeap α).toList = [] := rfl

/-- Functional correctness of `BraunHeap.popKCosted`: extracts `min k h.size` elements from `h`
in descending comparator order, such that every extracted element dominates every remaining element
in `h`. -/
theorem popKCosted_spec {α : Type*} (ge : α → α → Bool)
    (htot : ∀ a b, ge a b = true ∨ ge b a = true)
    (htrans : ∀ a b c, ge a b = true → ge b c = true → ge a c = true)
    (hrefl : ∀ a, ge a a = true) :
    ∀ (k : ℕ) (h : BraunHeap α), h.IsBraun → h.HeapOrdered ge →
      ∃ rem : BraunHeap α,
        rem.IsBraun ∧ rem.HeapOrdered ge ∧
        ((BraunHeap.popKCosted ge k h).val ++ rem.toList).Perm h.toList ∧
        (BraunHeap.popKCosted ge k h).val.Pairwise (fun a b ↦ ge a b = true) ∧
        (∀ x ∈ (BraunHeap.popKCosted ge k h).val, ∀ y ∈ rem.toList, ge x y = true) ∧
        (BraunHeap.popKCosted ge k h).val.length = min k h.size
  | 0, h, hb, ho =>
    ⟨h, hb, ho, List.Perm.refl _, List.Pairwise.nil, fun _ hm ↦ absurd hm List.not_mem_nil,
      by simp [popKCosted_zero]⟩
  | k + 1, h, hb, ho => by
    by_cases hempty : h = .empty
    · subst hempty
      refine ⟨.empty, BraunHeap.isBraun_empty, BraunHeap.heapOrdered_empty ge, ?_, ?_, ?_, ?_⟩
      · simp [popKCosted_succ, popMaxCosted_empty, braunHeap_empty_toList]
      · simp [popKCosted_succ, popMaxCosted_empty]
      · simp [popKCosted_succ, popMaxCosted_empty, braunHeap_empty_toList]
      · simp [popKCosted_succ, popMaxCosted_empty, braunHeap_empty_size]
    · obtain ⟨top, h', hval, hb', hsz', hperm, hspec⟩ :=
        BraunHeap.popMaxCosted_spec ge htot htrans hrefl hb hempty
      obtain ⟨ho', htop⟩ := hspec ho
      obtain ⟨rem, hb_r, ho_r, hperm_r, hpw_r, hdom_r, hlen_r⟩ :=
        popKCosted_spec ge htot htrans hrefl k h' hb' ho'
      have hsucc : (BraunHeap.popKCosted ge (k + 1) h).val =
          top :: (BraunHeap.popKCosted ge k h').val := by
        rw [popKCosted_succ]
        dsimp only
        rw [hval]
      refine ⟨rem, hb_r, ho_r, ?_, ?_, ?_, ?_⟩
      · rw [hsucc, List.cons_append]
        exact (hperm_r.cons top).trans hperm
      · rw [hsucc, List.pairwise_cons]
        refine ⟨fun y hy ↦ htop y ?_, hpw_r⟩
        exact hperm.subset (List.mem_cons_of_mem _ (hperm_r.subset (List.mem_append_left _ hy)))
      · intro x hx y hy
        rw [hsucc, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact htop y (hperm.subset (List.mem_cons_of_mem _
            (hperm_r.subset (List.mem_append_right _ hy))))
        · exact hdom_r x hx y hy
      · rw [hsucc, List.length_cons, hlen_r, ← hsz']
        omega

end HeapPopKCorrectness

section CycleReconstruction

/-- Executable two-pointer tree climb for `cycle(p, u, v)` (`main.tex:760, 781`), walking both
endpoints up toward their LCA using `parent` and `depth` in at most `fuel + 1` steps. -/
@[expose] def climbEqualLoop {n : ℕ} (parent : Fin n → Fin n) :
    ℕ → Fin n → ℕ → Fin n → ℕ → List (Fin n) → List (Fin n) → Costed (List (Fin n))
  | 0, u, _, _, _, leftRev, rightFwd => ⟨leftRev.reverse ++ u :: rightFwd, 1⟩
  | fuel + 1, u, du, v, dv, leftRev, rightFwd =>
    if u = v then ⟨leftRev.reverse ++ u :: rightFwd, 1⟩
    else if dv < du then
      let res := climbEqualLoop parent fuel (parent u) (du - 1) v dv (u :: leftRev) rightFwd
      ⟨res.val, res.steps + 1⟩
    else if du < dv then
      let res := climbEqualLoop parent fuel u du (parent v) (dv - 1) leftRev (v :: rightFwd)
      ⟨res.val, res.steps + 1⟩
    else
      let res :=
        climbEqualLoop parent fuel (parent u) (du - 1) (parent v) (dv - 1)
          (u :: leftRev) (v :: rightFwd)
      ⟨res.val, res.steps + 1⟩

/-- Executable `cycle(p, u, v)` (`main.tex:760, 781`): reconstructs the explicit vertex list
`(treePath hT v u).support` of the fundamental cycle induced by `cand : CandidateEntry n s`. -/
@[expose] def reconstructCycleAlg {n s : ℕ} (cand : CandidateEntry n s) :
    Costed (List (Fin n)) :=
  climbEqualLoop cand.parent (2 * n) cand.v (cand.depth cand.v) cand.u (cand.depth cand.u) [] []

theorem climbEqualLoop_steps_le_fuel {n : ℕ} (parent : Fin n → Fin n) :
    ∀ (fuel : ℕ) (u : Fin n) (du : ℕ) (v : Fin n) (dv : ℕ) (l r : List (Fin n)),
      (climbEqualLoop parent fuel u du v dv l r).steps ≤ fuel + 1
  | 0, _, _, _, _, _, _ => by simp [climbEqualLoop]
  | fuel + 1, u, du, v, dv, l, r => by
    simp only [climbEqualLoop]
    split_ifs <;> dsimp only
    · omega
    · exact Nat.succ_le_succ (climbEqualLoop_steps_le_fuel parent fuel _ _ _ _ _ _)
    · exact Nat.succ_le_succ (climbEqualLoop_steps_le_fuel parent fuel _ _ _ _ _ _)
    · exact Nat.succ_le_succ (climbEqualLoop_steps_le_fuel parent fuel _ _ _ _ _ _)

/-- Unconditional worst-case `O(n)` step bound for `reconstructCycleAlg`. -/
theorem reconstructCycleAlg_steps_le_uncond {n s : ℕ} (cand : CandidateEntry n s) :
    (reconstructCycleAlg cand).steps ≤ 2 * n + 1 :=
  climbEqualLoop_steps_le_fuel cand.parent (2 * n) cand.v (cand.depth cand.v)
    cand.u (cand.depth cand.u) [] []

private theorem treePath_support_cons_parent {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {u v pu : V} (hpu : T.Adj pu u)
    (hdep : treeDepth hT r pu + 1 = treeDepth hT r u)
    (hnot_sub : ¬ inSubtree hT r u v) :
    (treePath hT u v).support = u :: (treePath hT pu v).support := by
  classical
  have hpu_path := (inSubtree_of_child hT hpu hdep).2
  have hu_not : u ∉ (treePath hT pu v).support := by
    intro hmem
    rw [treePath_eq_reverse_append_lca hT r pu v, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_reverse, List.mem_append, List.mem_reverse] at hmem
    set l := treeLCA hT r pu v
    have hl_ca := treeLCA_mem_commonAncestors hT r pu v
    rw [commonAncestors_def, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hl_ca
    rcases hmem with h1 | h2
    · have hp_split : treePath hT r pu = (treePath hT r l).append (treePath hT l pu) :=
        treePath_split_of_mem_support hT hl_ca.1
      have hu_rpu : u ∈ (treePath hT r pu).support := by
        rw [hp_split, SimpleGraph.Walk.support_append]
        rcases eq_or_ne u l with rfl | hne
        · exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
        · refine List.mem_append_right _ ?_
          have hlen_s : (treePath hT l pu).support.length = (treePath hT l pu).length + 1 :=
            SimpleGraph.Walk.length_support _
          have h0 : l = (treePath hT l pu).support[0]'(by omega) := by
            have hg :=
              SimpleGraph.Walk.getVert_eq_support_getElem (treePath hT l pu) (Nat.zero_le _)
            rw [SimpleGraph.Walk.getVert_zero] at hg
            exact hg
          cases hs : (treePath hT l pu).support with
          | nil => simp [hs] at hlen_s
          | cons a tl =>
            simp only [hs, List.tail_cons, List.getElem_cons_zero] at h0 h1 ⊢
            rcases List.mem_cons.mp h1 with rfl | h1'
            · exact absurd h0.symm hne
            · exact h1'
      have hle := inSubtree_depth_le hT hu_rpu
      omega
    · have hp_split : treePath hT r v = (treePath hT r l).append (treePath hT l v) :=
        treePath_split_of_mem_support hT hl_ca.2
      have hu_rv : inSubtree hT r u v := by
        change u ∈ (treePath hT r v).support
        rw [hp_split, SimpleGraph.Walk.support_append]
        exact List.mem_append_right _ h2
      exact hnot_sub hu_rv
  have hp : (SimpleGraph.Walk.cons hpu.symm (treePath hT pu v)).IsPath :=
    SimpleGraph.Walk.IsPath.cons (treePath_isPath hT pu v) hu_not
  rw [← eq_treePath_of_isPath hT hp, SimpleGraph.Walk.support_cons]

private theorem treePath_support_concat_parent {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {u v pv : V} (hpv : T.Adj pv v)
    (hdep : treeDepth hT r pv + 1 = treeDepth hT r v)
    (hnot_sub : ¬ inSubtree hT r v u) :
    (treePath hT u v).support = (treePath hT u pv).support ++ [v] := by
  classical
  have hrev := treePath_support_cons_parent hT r hpv hdep hnot_sub
  have h1 : (treePath hT u v).support = (treePath hT v u).support.reverse := by
    rw [← SimpleGraph.Walk.support_reverse, treePath_reverse]
  have h2 : (treePath hT u pv).support = (treePath hT pv u).support.reverse := by
    rw [← SimpleGraph.Walk.support_reverse, treePath_reverse]
  rw [h1, h2, hrev, List.reverse_cons]

private theorem climbEqualLoop_spec {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (parent : Fin n → Fin n)
    (hparent : ∀ x ≠ r, T.Adj (parent x) x ∧ treeDepth hT r (parent x) + 1 = treeDepth hT r x) :
    ∀ (fuel : ℕ) (u : Fin n) (du : ℕ) (v : Fin n) (dv : ℕ) (l rAcc : List (Fin n)),
      du = treeDepth hT r u → dv = treeDepth hT r v → du + dv ≤ fuel →
      let res := climbEqualLoop parent fuel u du v dv l rAcc
      res.val = l.reverse ++ (treePath hT u v).support ++ rAcc ∧
      res.steps ≤ (treePath hT u v).length + 1
  | 0, u, du, v, dv, l, rAcc, hdu, hdv, hfuel => by
    have hdu0 : treeDepth hT r u = 0 := by omega
    have hdv0 : treeDepth hT r v = 0 := by omega
    rw [treeDepth_def] at hdu0 hdv0
    have hu_r : u = r := (SimpleGraph.Walk.length_eq_zero_iff.mp hdu0).eq.symm
    have hv_r : v = r := (SimpleGraph.Walk.length_eq_zero_iff.mp hdv0).eq.symm
    subst hu_r hv_r
    simp [climbEqualLoop, treePath_self]
  | fuel + 1, u, du, v, dv, l, rAcc, hdu, hdv, hfuel => by
    simp only [climbEqualLoop]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, treePath_self, SimpleGraph.Walk.support_nil,
        SimpleGraph.Walk.length_nil]
      exact ⟨by simp, by omega⟩
    · simp only [huv, ↓reduceIte]
      by_cases hlt1 : dv < du
      · simp only [hlt1, ↓reduceIte]
        have hu_r : u ≠ r := by
          rintro rfl
          rw [treeDepth_self] at hdu
          omega
        obtain ⟨hpu, hdep_u⟩ := hparent u hu_r
        have hnot_sub : ¬ inSubtree hT r u v := fun hsub ↦ by
          have := inSubtree_depth_le hT hsub
          omega
        have hsup := treePath_support_cons_parent hT r hpu hdep_u hnot_sub
        have hlen : (treePath hT u v).length = (treePath hT (parent u) v).length + 1 := by
          have h1 := SimpleGraph.Walk.length_support (treePath hT u v)
          have h2 := SimpleGraph.Walk.length_support (treePath hT (parent u) v)
          rw [hsup, List.length_cons] at h1
          omega
        have ih := climbEqualLoop_spec hT r parent hparent fuel (parent u) (du - 1) v dv
          (u :: l) rAcc (by omega) hdv (by omega)
        refine ⟨?_, ?_⟩
        · rw [ih.1, List.reverse_cons, hsup]
          simp [List.append_assoc]
        · have h2 := ih.2
          omega
      · simp only [hlt1, ↓reduceIte]
        by_cases hlt2 : du < dv
        · simp only [hlt2, ↓reduceIte]
          have hv_r : v ≠ r := by
            rintro rfl
            rw [treeDepth_self] at hdv
            omega
          obtain ⟨hpv, hdep_v⟩ := hparent v hv_r
          have hnot_sub : ¬ inSubtree hT r v u := fun hsub ↦ by
            have := inSubtree_depth_le hT hsub
            omega
          have hsup := treePath_support_concat_parent hT r hpv hdep_v hnot_sub
          have hlen : (treePath hT u v).length = (treePath hT u (parent v)).length + 1 := by
            have h1 := SimpleGraph.Walk.length_support (treePath hT u v)
            have h2 := SimpleGraph.Walk.length_support (treePath hT u (parent v))
            rw [hsup, List.length_append, List.length_singleton] at h1
            omega
          have ih := climbEqualLoop_spec hT r parent hparent fuel u du (parent v) (dv - 1)
            l (v :: rAcc) hdu (by omega) (by omega)
          refine ⟨?_, ?_⟩
          · rw [ih.1, hsup]
            simp [List.append_assoc]
          · have h2 := ih.2
            omega
        · simp only [hlt2, ↓reduceIte]
          have hdeq : du = dv := by omega
          have hu_pos : 0 < du := by
            by_contra h0
            have hdu0 : treeDepth hT r u = 0 := by omega
            have hdv0 : treeDepth hT r v = 0 := by omega
            rw [treeDepth_def] at hdu0 hdv0
            have hu_r : u = r := (SimpleGraph.Walk.length_eq_zero_iff.mp hdu0).eq.symm
            have hv_r : v = r := (SimpleGraph.Walk.length_eq_zero_iff.mp hdv0).eq.symm
            exact huv (hu_r.trans hv_r.symm)
          have hu_r : u ≠ r := by
            rintro rfl
            rw [treeDepth_self] at hdu
            omega
          have hv_r : v ≠ r := by
            rintro rfl
            rw [treeDepth_self] at hdv
            omega
          obtain ⟨hpu, hdep_u⟩ := hparent u hu_r
          obtain ⟨hpv, hdep_v⟩ := hparent v hv_r
          have hnot_uv : ¬ inSubtree hT r u v := fun hsub ↦
            huv (inSubtree_eq_of_depth_eq hT hsub (by omega))
          have hnot_vpu : ¬ inSubtree hT r v (parent u) := fun hsub ↦ by
            have := inSubtree_depth_le hT hsub
            omega
          have hsup1 := treePath_support_cons_parent hT r hpu hdep_u hnot_uv
          have hsup2 := treePath_support_concat_parent hT r hpv hdep_v hnot_vpu
          have hlen : (treePath hT u v).length =
              (treePath hT (parent u) (parent v)).length + 2 := by
            have h1 := SimpleGraph.Walk.length_support (treePath hT u v)
            have h2 := SimpleGraph.Walk.length_support (treePath hT (parent u) (parent v))
            rw [hsup1, hsup2, List.length_cons, List.length_append, List.length_singleton] at h1
            omega
          have ih := climbEqualLoop_spec hT r parent hparent fuel (parent u) (du - 1)
            (parent v) (dv - 1) (u :: l) (v :: rAcc) (by omega) (by omega) (by omega)
          refine ⟨?_, ?_⟩
          · rw [ih.1, List.reverse_cons, hsup1, hsup2]
            simp [List.append_assoc]
          · have h2 := ih.2
            omega

/-- Functional correctness and tight `≤ n` step bound of `reconstructCycleAlg` (`cycle(p, u, v)`):
when `cand` carries valid tree `parent` and `depth` pointers, `(reconstructCycleAlg cand).val`
equals `(fundamentalCycle hTG hT huv hnotT).verts` and takes at most `n` steps. -/
theorem reconstructCycleAlg_spec {n s : ℕ} {G T : SimpleGraph (Fin n)} (hTG : T ≤ G)
    (hT : T.IsTree) (r : Fin n) (cand : CandidateEntry n s)
    (huv : G.Adj cand.u cand.v) (hnotT : ¬ T.Adj cand.u cand.v)
    (hdep : ∀ v : Fin n, cand.depth v = treeDepth hT r v)
    (hparent : ∀ v ≠ r,
      T.Adj (cand.parent v) v ∧ treeDepth hT r (cand.parent v) + 1 = treeDepth hT r v) :
    (reconstructCycleAlg cand).val = (fundamentalCycle hTG hT huv hnotT).verts ∧
    (reconstructCycleAlg cand).steps ≤ n := by
  have hdv_lt := treeDepth_lt_card hT r cand.v
  have hdu_lt := treeDepth_lt_card hT r cand.u
  have hd1 := hdep cand.v
  have hd2 := hdep cand.u
  have hloop := climbEqualLoop_spec hT r cand.parent hparent (2 * n)
    cand.v (cand.depth cand.v) cand.u (cand.depth cand.u) [] [] hd1 hd2 (by omega)
  have hval : (reconstructCycleAlg cand).val = (fundamentalCycle hTG hT huv hnotT).verts := by
    rw [fundamentalCycle_verts]
    simpa [reconstructCycleAlg] using hloop.1
  have hlen_le : (treePath hT cand.v cand.u).length + 1 ≤ n := by
    have hnd := (treePath_isPath hT cand.v cand.u).support_nodup
    have hcard := List.Nodup.length_le_card hnd
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
    exact hcard
  exact ⟨hval, hloop.2.trans hlen_le⟩

end CycleReconstruction

section KruskalBridgeHelpers

/-- Sortedness helper for `mergeSortCosted` on `WeightedEdge n ℝ`. -/
theorem mergeSort_weightedEdge_pairwise {n : ℕ} (edges : List (WeightedEdge n ℝ)) :
    (mergeSortCosted (fun a b ↦ decide (a.weight ≤ b.weight)) edges).val.Pairwise
      (fun a b ↦ a.weight ≤ b.weight) := by
  have hpw := mergeSortCosted_pairwise
    (fun a b : WeightedEdge n ℝ ↦ decide (a.weight ≤ b.weight))
    (fun a b ↦ by simpa using le_total a.weight b.weight)
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc)
    edges
  exact hpw.imp fun h ↦ decide_eq_true_eq.mp h

/-- Accumulate `reconstructCycleAlg` across a candidate list, tracking exact output and steps. -/
theorem foldl_reconstruct_spec {n s : ℕ}
    (cs : List (CandidateEntry n s)) (init : Costed (List (CandidateEntry n s × List (Fin n)))) :
    let res := cs.foldl (fun acc c ↦
      let rc := reconstructCycleAlg c
      ⟨acc.val ++ [(c, rc.val)], acc.steps + rc.steps + 1⟩) init
    res.val = init.val ++ cs.map (fun c ↦ (c, (reconstructCycleAlg c).val)) ∧
    res.steps = init.steps + (cs.map (fun c ↦ (reconstructCycleAlg c).steps + 1)).sum := by
  induction cs generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hih := ih ⟨init.val ++ [(c, (reconstructCycleAlg c).val)],
      init.steps + (reconstructCycleAlg c).steps + 1⟩
    refine ⟨?_, ?_⟩
    · rw [hih.1, List.append_assoc]
      rfl
    · rw [hih.2]
      dsimp only
      omega

/-- Exact MST, tree-adjacency, and non-tree-edge separation properties of `kruskalScan` on any
weight-sorted permutation of `graphEdges G w`. -/
theorem kruskalScan_perm_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [Fintype G.edgeSet] (hconn : G.Connected) (w : Sym2 (Fin n) → ℝ)
    (sorted : List (WeightedEdge n ℝ))
    (hperm : sorted.Perm (graphEdges G w))
    (hsorted : sorted.Pairwise (fun a b ↦ a.weight ≤ b.weight))
    (treeEdges cycleEdges : List (WeightedEdge n ℝ))
    (htree : treeEdges = kruskalScan (Partition.discrete n) sorted)
    (hpart : (treeEdges ++ cycleEdges).Perm sorted) :
    let T := toSimpleGraph treeEdges
    G.IsMST w T ∧
    T.IsTree ∧ T ≤ G ∧
    (∀ u v, (∃ e ∈ treeEdges, (e.u = u ∧ e.v = v) ∨ (e.v = u ∧ e.u = v)) ↔ T.Adj u v) ∧
    (∀ e ∈ cycleEdges, G.Adj e.u e.v ∧ ¬ T.Adj e.u e.v) ∧
    treeEdges.length + cycleEdges.length = G.edgeFinset.card ∧
    cycleEdges.length ≤ G.edgeFinset.card := by
  classical
  subst htree
  set T := toSimpleGraph (kruskalScan (Partition.discrete n) sorted)
  have hpart_edges : edgePartition sorted = edgePartition (graphEdges G w) := by
    rw [edgePartition_eq_iff_reachable_eq, Perm.toSimpleGraph_eq hperm]
  have hsf : IsSpanningForest (graphEdges G w) (kruskalScan (Partition.discrete n) sorted) := by
    refine ⟨(kruskalScan_sublist _ _).subperm.trans hperm.subperm,
      kruskalScan_isAcyclicFrom (Partition.discrete n) sorted, ?_⟩
    change edgePartitionFrom (Partition.discrete n) (kruskalScan (Partition.discrete n) sorted) =
      edgePartition (graphEdges G w)
    rw [edgePartitionFrom_kruskalScan]
    exact hpart_edges
  have hmax : Maximal (fun H ↦ H ≤ G ∧ H.IsAcyclic) T := by
    simpa [T, toSimpleGraph_graphEdges] using hsf.toSimpleGraph_maximal_isAcyclic
  have hTG : T ≤ G := hmax.prop.1
  have hT : T.IsTree := (hconn.maximal_le_isAcyclic_iff_isTree hTG).mp hmax
  have hw_eq : ∀ e ∈ kruskalScan (Partition.discrete n) sorted, e.weight = w e.sym2 := by
    intro e he
    have hm : e ∈ graphEdges G w := hperm.subset ((kruskalScan_sublist _ _).subset he)
    exact ((mem_graphEdges G w e).mp hm).2.2
  have hsum_T : (∑ z ∈ T.edgeFinset, w z) =
      totalWeight (kruskalScan (Partition.discrete n) sorted) :=
    hsf.2.1.sum_edgeFinset_toSimpleGraph w hw_eq
  have hmst : G.IsMST w T := by
    refine ⟨⟨hTG, hT⟩, ?_⟩
    rintro T' ⟨hle', hT'⟩
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
      hsum_T, ← totalWeight_graphEdges T' w]
    have hmax' : Maximal (fun H ↦ H ≤ G ∧ H.IsAcyclic) T' :=
      (hconn.maximal_le_isAcyclic_iff_isTree hle').mpr hT'
    have hsf' := isSpanningForest_graphEdges_of_maximal_isAcyclic w hmax'
    have hsf_from : IsSpanningForestFrom (Partition.discrete n) sorted (graphEdges T' w) := by
      refine ⟨hsf'.1.trans hperm.symm.subperm, hsf'.2.1, ?_⟩
      change edgePartition (graphEdges T' w) = edgePartition sorted
      exact hsf'.2.2.trans hpart_edges.symm
    exact totalWeight_kruskalScan_le (Partition.discrete n) hsorted hsf_from
  have hadj_iff : ∀ u v,
      (∃ e ∈ kruskalScan (Partition.discrete n) sorted,
        (e.u = u ∧ e.v = v) ∨ (e.v = u ∧ e.u = v)) ↔ T.Adj u v := by
    intro u v
    rw [toSimpleGraph_adj]
    constructor
    · rintro ⟨e, he, hcase⟩
      have hm : e ∈ graphEdges G w := hperm.subset ((kruskalScan_sublist _ _).subset he)
      have hlt : e.u < e.v := ((mem_graphEdges G w e).mp hm).1
      have hne_uv : u ≠ v := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ne_of_lt hlt
        · exact (ne_of_lt hlt).symm
      have hs : s(u, v) = e.sym2 := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      exact ⟨hs ▸ List.mem_map_of_mem he, hne_uv⟩
    · rintro ⟨hmem, hne⟩
      obtain ⟨e, he, hes⟩ := List.mem_map.mp hmem
      have hes' : s(e.u, e.v) = s(u, v) := hes
      rw [Sym2.eq_iff] at hes'
      exact ⟨e, he, hes'.imp id And.symm⟩
  have hsymm_perm :
      ((kruskalScan (Partition.discrete n) sorted ++ cycleEdges).map WeightedEdge.sym2).Perm
        ((graphEdges G w).map WeightedEdge.sym2) :=
    (hpart.trans hperm).map WeightedEdge.sym2
  have hnd_all : ((kruskalScan (Partition.discrete n) sorted ++ cycleEdges).map
      WeightedEdge.sym2).Nodup :=
    hsymm_perm.nodup_iff.mpr (nodup_map_sym2_graphEdges G w)
  have hcyc : ∀ e ∈ cycleEdges, G.Adj e.u e.v ∧ ¬ T.Adj e.u e.v := by
    intro e he
    have he_g : e ∈ graphEdges G w :=
      hperm.subset (hpart.subset (List.mem_append_right _ he))
    have hadj : G.Adj e.u e.v := ((mem_graphEdges G w e).mp he_g).2.1
    refine ⟨hadj, ?_⟩
    intro hTadj
    rw [toSimpleGraph_adj] at hTadj
    rw [List.map_append, List.nodup_append] at hnd_all
    exact hnd_all.2.2 e.sym2 hTadj.1 e.sym2 (List.mem_map_of_mem he) rfl
  have hlen_eq : (kruskalScan (Partition.discrete n) sorted).length + cycleEdges.length =
      G.edgeFinset.card := by
    have hl := (hpart.trans hperm).length_eq
    rw [List.length_append, length_graphEdges] at hl
    exact hl
  exact ⟨hmst, hT, hTG, hadj_iff, hcyc, hlen_eq, by omega⟩

end KruskalBridgeHelpers

section KMeansClustering

/-- Construct the `2 * |E|` edge flow vectors `{F_{_,e}, -F_{_,e} : e ∈ E}` clustered by
`k`-means (`main.tex:303, 770`). -/
@[expose] noncomputable def signedEdgeFlowPoints {n s : ℕ}
    (flowFn : Fin n → Fin n → Fin s → ℝ) (edges : List (WeightedEdge n ℝ)) :
    List (Fin s → ℝ) :=
  edges.flatMap fun e ↦ [fun i ↦ flowFn e.u e.v i, fun i ↦ -(flowFn e.u e.v i)]

theorem signedEdgeFlowPoints_length {n s : ℕ}
    (flowFn : Fin n → Fin n → Fin s → ℝ) (edges : List (WeightedEdge n ℝ)) :
    (signedEdgeFlowPoints flowFn edges).length = 2 * edges.length := by
  induction edges with
  | nil => simp [signedEdgeFlowPoints]
  | cons e es ih =>
    simp only [signedEdgeFlowPoints] at ih
    simp only [signedEdgeFlowPoints, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

/-- Squared Euclidean distance `‖x - c‖₂²`. -/
@[expose] noncomputable def sqDistVec {s : ℕ} (x c : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, (x i - c i) ^ 2

/-- Iterative nearest-center search over a list of centers. -/
@[expose] noncomputable def nearestCenterLoop {s : ℕ} (x : Fin s → ℝ) :
    List (Fin s → ℝ) → ℕ → ℕ → ℝ → ℕ → Costed ℕ
  | [], _, bestIdx, _, steps => ⟨bestIdx, steps⟩
  | c :: cs, idx, bestIdx, bestDist, steps =>
    let d := sqDistVec x c
    if decide (d < bestDist) then
      nearestCenterLoop x cs (idx + 1) idx d (steps + 1)
    else
      nearestCenterLoop x cs (idx + 1) bestIdx bestDist (steps + 1)

private theorem nearestCenterLoop_steps {s : ℕ} (x : Fin s → ℝ) :
    ∀ (cs : List (Fin s → ℝ)) (idx bestIdx : ℕ) (bestDist : ℝ) (steps : ℕ),
      (nearestCenterLoop x cs idx bestIdx bestDist steps).steps = steps + cs.length
  | [], _, _, _, steps => by simp [nearestCenterLoop]
  | c :: cs, idx, bestIdx, bestDist, steps => by
    simp only [nearestCenterLoop, List.length_cons]
    split_ifs <;> rw [nearestCenterLoop_steps] <;> omega

/-- Find the nearest cluster center index for `x` in `centers.length` steps. -/
@[expose] noncomputable def nearestCenterCosted {s : ℕ} (x : Fin s → ℝ) :
    List (Fin s → ℝ) → Costed ℕ
  | [] => ⟨0, 0⟩
  | c :: cs => nearestCenterLoop x cs 1 0 (sqDistVec x c) 1

theorem nearestCenterCosted_steps {s : ℕ} (x : Fin s → ℝ) :
    ∀ (cs : List (Fin s → ℝ)), (nearestCenterCosted x cs).steps = cs.length
  | [] => rfl
  | c :: cs => by
    simp only [nearestCenterCosted, List.length_cons]
    rw [nearestCenterLoop_steps]
    omega

/-- One Lloyd `k`-means iteration over `pts` and `centers`, charging `1` step per point-center
comparison plus `pts.length + centers.length` steps to recompute cluster means (`main.tex:770`). -/
@[expose] noncomputable def kMeansStepCosted {s : ℕ}
    (pts centers : List (Fin s → ℝ)) : Costed (List (Fin s → ℝ)) :=
  let assign := pts.foldl (fun (acc : Costed (List (ℕ × (Fin s → ℝ)))) x ↦
    let nc := nearestCenterCosted x centers
    ⟨(nc.val, x) :: acc.val, acc.steps + nc.steps⟩) ⟨([] : List (ℕ × (Fin s → ℝ))), 0⟩
  let accum := assign.val.foldl (fun (acc : (ℕ → (Fin s → ℝ)) × (ℕ → ℕ) × ℕ) px ↦
    (fun j ↦ if j = px.1 then fun i ↦ acc.1 j i + px.2 i else acc.1 j,
     fun j ↦ if j = px.1 then acc.2.1 j + 1 else acc.2.1 j,
     acc.2.2 + 1)) (fun _ _ ↦ 0, fun _ ↦ 0, 0)
  let newCenters := (List.finRange centers.length).map fun j ↦
    let cnt := accum.2.1 j.1
    if cnt = 0 then centers[j] else fun i ↦ accum.1 j.1 i / (cnt : ℝ)
  ⟨newCenters, assign.steps + accum.2.2 + centers.length⟩

theorem kMeansStepCosted_spec {s : ℕ} (pts centers : List (Fin s → ℝ)) :
    (kMeansStepCosted pts centers).val.length = centers.length ∧
    (kMeansStepCosted pts centers).steps = pts.length * centers.length + pts.length +
      centers.length := by
  unfold kMeansStepCosted
  dsimp only
  have hassign : ∀ (xs : List (Fin s → ℝ))
      (init : Costed (List (ℕ × (Fin s → ℝ)))),
      let res := xs.foldl (fun (acc : Costed (List (ℕ × (Fin s → ℝ)))) x ↦
        let nc := nearestCenterCosted x centers
        ⟨(nc.val, x) :: acc.val, acc.steps + nc.steps⟩) init
      res.val.length = init.val.length + xs.length ∧
      res.steps = init.steps + xs.length * centers.length := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      have hih := ih ⟨((nearestCenterCosted x centers).val, x) :: init.val,
        init.steps + (nearestCenterCosted x centers).steps⟩
      refine ⟨?_, ?_⟩
      · rw [hih.1, List.length_cons]; omega
      · rw [hih.2]; dsimp only; rw [nearestCenterCosted_steps]; ring
  have haccum : ∀ (ys : List (ℕ × (Fin s → ℝ)))
      (init : (ℕ → (Fin s → ℝ)) × (ℕ → ℕ) × ℕ),
      (ys.foldl (fun (acc : (ℕ → (Fin s → ℝ)) × (ℕ → ℕ) × ℕ) px ↦
        (fun j ↦ if j = px.1 then fun i ↦ acc.1 j i + px.2 i else acc.1 j,
         fun j ↦ if j = px.1 then acc.2.1 j + 1 else acc.2.1 j,
         acc.2.2 + 1)) init).2.2 = init.2.2 + ys.length := by
    intro ys
    induction ys with
    | nil => intro init; simp
    | cons y ys ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      rw [ih _]
      dsimp only
      omega
  have ha := hassign pts ⟨[], 0⟩
  have hb := haccum (pts.foldl (fun (acc : Costed (List (ℕ × (Fin s → ℝ)))) x ↦
    let nc := nearestCenterCosted x centers
    ⟨(nc.val, x) :: acc.val, acc.steps + nc.steps⟩) ⟨[], 0⟩).val (fun _ _ ↦ 0, fun _ ↦ 0, 0)
  refine ⟨by simp, ?_⟩
  dsimp only at ha
  rw [ha.2, hb, ha.1]
  simp [Nat.add_assoc]

/-- Execute `iters` Lloyd `k`-means iterations on `pts` starting from `initCenters`
(`main.tex:304, 770`). -/
@[expose] noncomputable def kMeansCosted {s : ℕ} :
    ℕ → List (Fin s → ℝ) → List (Fin s → ℝ) → Costed (List (Fin s → ℝ))
  | 0, _, centers => ⟨centers, 0⟩
  | iters + 1, pts, centers =>
    let step := kMeansStepCosted pts centers
    let rest := kMeansCosted iters pts step.val
    ⟨rest.val, step.steps + rest.steps⟩

theorem kMeansCosted_spec {s : ℕ} :
    ∀ (iters : ℕ) (pts initCenters : List (Fin s → ℝ)),
      (kMeansCosted iters pts initCenters).val.length = initCenters.length ∧
      (kMeansCosted iters pts initCenters).steps =
        iters * (pts.length * initCenters.length + pts.length + initCenters.length)
  | 0, _, initCenters => by simp [kMeansCosted]
  | iters + 1, pts, initCenters => by
    simp only [kMeansCosted]
    have hs := kMeansStepCosted_spec pts initCenters
    have hr := kMeansCosted_spec iters pts (kMeansStepCosted pts initCenters).val
    refine ⟨hr.1.trans hs.1, ?_⟩
    rw [hr.2, hs.1, hs.2]
    ring

end KMeansClustering

end Papers.arxiv_2309_01632
