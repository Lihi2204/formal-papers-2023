module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadeem Abdul Hamid, "(Nearest) Neighbors
   You Can Rely On: Formally Verified k-d Tree Construction and Search in Coq",
   arXiv:2311.10965, https://arxiv.org/abs/2311.10965. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10965.KdTree
public import Papers.arxiv_2311_10965.MaxPQ
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.SplitIfs

/-!
# K-Nearest Neighbors Search Verification (`arXiv:2311.10965`, Sections 3.4 & 4.1)

This module formalizes the $K$-nearest neighbors search algorithm on $k$-d trees and its full
correctness proof from Nadeem Abdul Hamid,
*(Nearest) Neighbors You Can Rely On: Formally Verified k-d Tree Construction and Search in Coq*
(`arXiv:2311.10965`, Figure `fig:knn-search`, Section 3.4, Section 4.1, and Appendix A).

## Main definitions

- `allInLeb`: binary list relation $l_1 \doubleleq l_2$ stating that every element of `l1` has
  key at most every element of `l2`.
- `knn`: recursive branch-and-bound $K$-nearest neighbors search maintaining a `MaxPQ` priority
  queue and bounding box `bb`.
- `knnSearch`: top-level $K$-nearest neighbors search initializing an unconstrained bounding box
  and empty priority queue.

## Main results

- `perm_split_rearrange_all_in_leb` (Appendix A): Riesz refinement lemma for permutations
  preserving `allInLeb`.
- `knn_search_build_size_gen` (`prop:knn_search_build_size_gen`) and `knn_search_build_size`:
  exact size characterization of the priority queue produced by `knn`.
- `knn_full_relate_gen` (`prop:knn_full_relate_gen`) and `knn_full_relate`
  (`prop:knn_full_relate`): compositional partition invariant of `knn` and `knnSearch`.
- `knn_search_build_kdtree_correct` (`prop:knn_search_build_kdtree_correct`): end-to-end
  correctness of building a $k$-d tree and running `knnSearch` (strictly generalizing the paper's
  statement by removing the unneeded `0 < K`, `0 < data.length`, and `0 < k` hypotheses).
- `knn_search_fig1_witness` and `knn_search_3d_witness`: concrete non-degenerate intended-domain
  witnesses using `listMaxPQ`.
-/

public section

namespace Papers.arxiv_2311_10965

universe u

/-- List ordering relation `all_in_leb` ($l_1 \doubleleq l_2$, Section 4): every element of `l1`
has key at most every element of `l2`. -/
@[expose] def allInLeb {A : Type u} (key : A → ℕ) (l1 l2 : List A) : Prop :=
  ∀ e1 ∈ l1, ∀ e2 ∈ l2, key e1 ≤ key e2

/-- `allInLeb` is preserved under permutations of the left list. -/
theorem allInLeb_perm_left {A : Type u} {key : A → ℕ} {l1 l1' l2 : List A}
    (hp : l1.Perm l1') (h : allInLeb key l1 l2) : allInLeb key l1' l2 :=
  fun e1 he1 e2 he2 ↦ h e1 (hp.mem_iff.mpr he1) e2 he2

/-- `allInLeb` is preserved under permutations of the right list. -/
theorem allInLeb_perm_right {A : Type u} {key : A → ℕ} {l1 l2 l2' : List A}
    (hp : l2.Perm l2') (h : allInLeb key l1 l2) : allInLeb key l1 l2' :=
  fun e1 he1 e2 he2 ↦ h e1 he1 e2 (hp.mem_iff.mpr he2)

private theorem perm_split_rearrange {A : Type u} (a b c d : List A)
    (h : (a ++ b).Perm (c ++ d)) :
    ∃ a1 a2 b1 b2 : List A,
      (a1 ++ a2).Perm a ∧
      (b1 ++ b2).Perm b ∧
      (a1 ++ b1).Perm c ∧
      (a2 ++ b2).Perm d := by
  induction a generalizing b c d with
  | nil =>
    exact ⟨[], [], c, d, .nil, h.symm, .refl c, .refl d⟩
  | cons x a' ih =>
    have hx : x ∈ c ++ d := h.mem_iff.mp (by simp)
    rcases List.mem_append.mp hx with hxc | hxd
    · rcases List.mem_iff_append.mp hxc with ⟨c1, c2, rfl⟩
      have hc : (c1 ++ x :: c2).Perm (x :: (c1 ++ c2)) := List.perm_middle
      have h' : (x :: (a' ++ b)).Perm (x :: ((c1 ++ c2) ++ d)) := h.trans (hc.append_right d)
      rcases ih b (c1 ++ c2) d h'.cons_inv with ⟨a1, a2, b1, b2, ha, hb, hc', hd'⟩
      refine ⟨x :: a1, a2, b1, b2, ha.cons x, hb, ?_, hd'⟩
      exact (hc'.cons x).trans hc.symm
    · rcases List.mem_iff_append.mp hxd with ⟨d1, d2, rfl⟩
      have hd : (d1 ++ x :: d2).Perm (x :: (d1 ++ d2)) := List.perm_middle
      have hcd : (c ++ (d1 ++ x :: d2)).Perm (x :: (c ++ (d1 ++ d2))) := by
        have h1 : (c ++ (d1 ++ x :: d2)).Perm (c ++ x :: (d1 ++ d2)) := hd.append_left c
        exact h1.trans List.perm_middle
      have h' : (x :: (a' ++ b)).Perm (x :: (c ++ (d1 ++ d2))) := h.trans hcd
      rcases ih b c (d1 ++ d2) h'.cons_inv with ⟨a1, a2, b1, b2, ha, hb, hc', hd'⟩
      refine ⟨a1, x :: a2, b1, b2, ?_, hb, hc', ?_⟩
      · exact List.perm_middle.trans (ha.cons x)
      · exact (hd'.cons x).trans hd.symm

/-- Lemma `perm_split_rearrange_all_in_leb` (Appendix A): Riesz refinement of two two-way
partitions of `lst`, transferring `allInLeb key c d` to the induced splits of `a` and `b`. -/
theorem perm_split_rearrange_all_in_leb {A : Type u} (key : A → ℕ)
    (lst a b c d : List A)
    (hab : (a ++ b).Perm lst) (hcd : (c ++ d).Perm lst)
    (hleb : allInLeb key c d) :
    ∃ a1 a2 b1 b2 : List A,
      (a1 ++ a2).Perm a ∧
      (b1 ++ b2).Perm b ∧
      (a1 ++ b1).Perm c ∧
      (a2 ++ b2).Perm d ∧
      allInLeb key a1 a2 ∧
      allInLeb key b1 b2 := by
  rcases perm_split_rearrange a b c d (hab.trans hcd.symm) with
    ⟨a1, a2, b1, b2, ha, hb, hc, hd⟩
  refine ⟨a1, a2, b1, b2, ha, hb, hc, hd, ?_, ?_⟩
  · intro x hx y hy
    exact hleb x (hc.mem_iff.mp (List.mem_append_left b1 hx))
      y (hd.mem_iff.mp (List.mem_append_left b2 hy))
  · intro x hx y hy
    exact hleb x (hc.mem_iff.mp (List.mem_append_right a1 hx))
      y (hd.mem_iff.mp (List.mem_append_right a2 hy))

/-- Recursive branch-and-bound $K$-nearest neighbors search (`knn`, Figure `fig:knn-search`). -/
@[expose] def knn (PQ : MaxPQ.{0}) (K k : ℕ) (tree : KdTree) (bb : BBox) (query : Datapt)
    (pq : PQ.Priqueue Datapt (sumDist query)) : PQ.Priqueue Datapt (sumDist query) :=
  match tree with
  | .mtTree => pq
  | .node ax pt lft rgt =>
    let body (pq' : PQ.Priqueue Datapt (sumDist query)) :=
      let dx := pt.getD ax 0
      let bbs := bbSplit bb ax dx
      if ithLeb ax pt query then
        knn PQ K k rgt bbs.2 query (knn PQ K k lft bbs.1 query pq')
      else
        knn PQ K k lft bbs.1 query (knn PQ K k rgt bbs.2 query pq')
    match PQ.peekMax pq with
    | none => body (insertBounded PQ K pt pq)
    | some top =>
      if K ≤ PQ.size pq ∧
          sumDist query top < sumDist query (closestEdgePoint query bb) then
        pq
      else
        body (insertBounded PQ K pt pq)

/-- Top-level $K$-nearest neighbors search (`knn_search`, Figure `fig:knn-search`). -/
@[expose] def knnSearch (PQ : MaxPQ.{0}) (K k : ℕ) (tree : KdTree) (query : Datapt) :
    List Datapt :=
  PQ.toList
    (knn PQ K k tree ⟨List.replicate k none, List.replicate k none⟩ query
      (PQ.empty (sumDist query)))

/-- `knn` preserves the priority queue representation invariant `PQ.priq`. -/
theorem knn_priq (PQ : MaxPQ.{0}) (K k : ℕ) (tree : KdTree) (bb : BBox) (query : Datapt)
    (pq : PQ.Priqueue Datapt (sumDist query)) (hpq : PQ.priq pq) :
    PQ.priq (knn PQ K k tree bb query pq) := by
  induction tree generalizing bb pq with
  | mtTree => exact hpq
  | node ax pt lft rgt ihl ihr =>
    simp only [knn]
    have hbody : ∀ pq', PQ.priq pq' →
        PQ.priq (if ithLeb ax pt query then
          knn PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query
            (knn PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query pq')
        else
          knn PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query
            (knn PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query pq')) := by
      intro pq' hpq'
      split_ifs
      · exact ihr _ _ (ihl _ _ hpq')
      · exact ihl _ _ (ihr _ _ hpq')
    cases PQ.peekMax pq with
    | none => exact hbody _ (insertBounded_priq PQ K pt pq hpq)
    | some top =>
      dsimp only
      by_cases hprune : K ≤ PQ.size pq ∧
          sumDist query top < sumDist query (closestEdgePoint query bb)
      · simp only [hprune, and_self, ↓reduceIte]; exact hpq
      · simp only [hprune, ↓reduceIte]; exact hbody _ (insertBounded_priq PQ K pt pq hpq)

/-- `knn` never decreases the size of a valid priority queue. -/
theorem knn_size_ge (PQ : MaxPQ.{0}) (K k : ℕ) (tree : KdTree) (bb : BBox) (query : Datapt)
    (pq : PQ.Priqueue Datapt (sumDist query)) (hpq : PQ.priq pq) :
    PQ.size pq ≤ PQ.size (knn PQ K k tree bb query pq) := by
  induction tree generalizing bb pq with
  | mtTree => exact Nat.le_refl _
  | node ax pt lft rgt ihl ihr =>
    simp only [knn]
    have hbody : ∀ pq', PQ.priq pq' → PQ.size pq ≤ PQ.size pq' →
        PQ.size pq ≤ PQ.size (if ithLeb ax pt query then
          knn PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query
            (knn PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query pq')
        else
          knn PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query
            (knn PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query pq')) := by
      intro pq' hpq' hle
      split_ifs
      · exact Nat.le_trans hle (Nat.le_trans (ihl _ _ hpq')
          (ihr _ _ (knn_priq PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query pq' hpq')))
      · exact Nat.le_trans hle (Nat.le_trans (ihr _ _ hpq')
          (ihl _ _ (knn_priq PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query pq' hpq')))
    cases PQ.peekMax pq with
    | none =>
      exact hbody _ (insertBounded_priq PQ K pt pq hpq) (insertBounded_size_ge PQ K pt pq hpq)
    | some top =>
      dsimp only
      by_cases hprune : K ≤ PQ.size pq ∧
          sumDist query top < sumDist query (closestEdgePoint query bb)
      · simp only [hprune, and_self, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hprune, ↓reduceIte]
        exact hbody _ (insertBounded_priq PQ K pt pq hpq) (insertBounded_size_ge PQ K pt pq hpq)

/-- When `K ≤ PQ.size pq`, `knn` preserves the exact size of `pq`. -/
theorem knn_size_eq_of_ge (PQ : MaxPQ.{0}) (K k : ℕ) (tree : KdTree) (bb : BBox) (query : Datapt)
    (pq : PQ.Priqueue Datapt (sumDist query)) (hpq : PQ.priq pq) (hge : K ≤ PQ.size pq) :
    PQ.size (knn PQ K k tree bb query pq) = PQ.size pq := by
  induction tree generalizing bb pq with
  | mtTree => rfl
  | node ax pt lft rgt ihl ihr =>
    simp only [knn]
    have hbody : ∀ pq', PQ.priq pq' → PQ.size pq' = PQ.size pq →
        PQ.size (if ithLeb ax pt query then
          knn PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query
            (knn PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query pq')
        else
          knn PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query
            (knn PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query pq')) = PQ.size pq := by
      intro pq' hpq' heq
      have hge' : K ≤ PQ.size pq' := by omega
      split_ifs
      · have hl := ihl (bbSplit bb ax (pt.getD ax 0)).1 pq' hpq' hge'
        have hr := ihr (bbSplit bb ax (pt.getD ax 0)).2 _
          (knn_priq PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query pq' hpq') (by omega)
        omega
      · have hr := ihr (bbSplit bb ax (pt.getD ax 0)).2 pq' hpq' hge'
        have hl := ihl (bbSplit bb ax (pt.getD ax 0)).1 _
          (knn_priq PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query pq' hpq') (by omega)
        omega
    cases PQ.peekMax pq with
    | none =>
      exact hbody _ (insertBounded_priq PQ K pt pq hpq)
        (insertBounded_size_eq_of_ge PQ K pt pq hpq hge)
    | some top =>
      dsimp only
      by_cases hprune : K ≤ PQ.size pq ∧
          sumDist query top < sumDist query (closestEdgePoint query bb)
      · simp only [hprune, and_self, ↓reduceIte]
      · simp only [hprune, ↓reduceIte]
        exact hbody _ (insertBounded_priq PQ K pt pq hpq)
          (insertBounded_size_eq_of_ge PQ K pt pq hpq hge)

/-- Lemma `knn_search_build_size_gen` (`prop:knn_search_build_size_gen`, Section 4.1 &
Appendix A): when `PQ.size pq ≤ K` and `ContentsKdTree tree data`, the size of the priority queue
returned by `knn` is `min K (data.length + PQ.size pq)`. Strictly generalizes the appendix
statement by omitting the unneeded `lst` and `PQ.Abs pq lst` hypotheses. -/
theorem knn_search_build_size_gen (PQ : MaxPQ.{0}) (tree : KdTree) (bb : BBox) (K k : ℕ)
    (data : List Datapt) (query : Datapt) (pq : PQ.Priqueue Datapt (sumDist query))
    (hpq : PQ.priq pq) (hc : ContentsKdTree tree data) (hsz : PQ.size pq ≤ K) :
    PQ.size (knn PQ K k tree bb query pq) = min K (data.length + PQ.size pq) := by
  induction hc generalizing bb pq with
  | mt =>
    simp only [knn, List.length_nil, Nat.zero_add]
    omega
  | node ax pt lft rgt ll lr _ _ ihl ihr =>
    simp only [knn, List.length_cons, List.length_append]
    have hbody : ∀ pq', PQ.priq pq' → PQ.size pq' = min K (1 + PQ.size pq) →
        PQ.size (if ithLeb ax pt query then
          knn PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query
            (knn PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query pq')
        else
          knn PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query
            (knn PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query pq')) =
        min K (ll.length + lr.length + 1 + PQ.size pq) := by
      intro pq' hpq' hsz'
      have hle' : PQ.size pq' ≤ K := by omega
      split_ifs
      · have hl := ihl (bbSplit bb ax (pt.getD ax 0)).1 pq' hpq' hle'
        have hr := ihr (bbSplit bb ax (pt.getD ax 0)).2 _
          (knn_priq PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query pq' hpq') (by omega)
        omega
      · have hr := ihr (bbSplit bb ax (pt.getD ax 0)).2 pq' hpq' hle'
        have hl := ihl (bbSplit bb ax (pt.getD ax 0)).1 _
          (knn_priq PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query pq' hpq') (by omega)
        omega
    cases PQ.peekMax pq with
    | none =>
      exact hbody _ (insertBounded_priq PQ K pt pq hpq)
        (insertBounded_size_of_le PQ K pt pq hpq hsz)
    | some top =>
      dsimp only
      by_cases hprune : K ≤ PQ.size pq ∧
          sumDist query top < sumDist query (closestEdgePoint query bb)
      · simp only [hprune, and_self, ↓reduceIte]; omega
      · simp only [hprune, ↓reduceIte]
        exact hbody _ (insertBounded_priq PQ K pt pq hpq)
          (insertBounded_size_of_le PQ K pt pq hpq hsz)

/-- Lemma `knn_search_build_size` (Section 4.1 & Appendix A): running `knn` on `buildKdTree k data`
from an empty priority queue yields a priority queue of size `min K data.length`. Strictly
generalizes the appendix statement by removing the unneeded `0 < k` hypothesis. -/
theorem knn_search_build_size (PQ : MaxPQ.{0}) (K k : ℕ) (data : List Datapt) (query : Datapt) :
    PQ.size (knn PQ K k (buildKdTree k data)
      ⟨List.replicate k none, List.replicate k none⟩ query (PQ.empty (sumDist query))) =
      min K data.length := by
  rcases build_kdtree_contents_perm k data with ⟨lst, hc, hperm⟩
  have h := knn_search_build_size_gen PQ (buildKdTree k data)
    ⟨List.replicate k none, List.replicate k none⟩ K k lst query
    (PQ.empty (sumDist query)) (PQ.empty_priq _) hc (by rw [PQ.size_empty]; exact Nat.zero_le _)
  rw [PQ.size_empty, Nat.add_zero, ← hperm.length_eq] at h
  exact h

private def KnnRelate {A : Type u} (key : A → ℕ) (K szOut : ℕ)
    (lst data result : List A) : Prop :=
  ∃ lstSm lstLg dataSm dataLg leftover : List A,
    (lstSm ++ lstLg).Perm lst ∧
    (dataSm ++ dataLg).Perm data ∧
    (lstSm ++ dataSm).Perm result ∧
    (lstLg ++ dataLg).Perm leftover ∧
    (szOut < K → leftover = []) ∧
    allInLeb key result leftover

private theorem knnRelate_perm_data {A : Type u} {key : A → ℕ} {K szOut : ℕ}
    {lst d1 d2 result : List A}
    (h : KnnRelate key K szOut lst d1 result) (hp : d1.Perm d2) :
    KnnRelate key K szOut lst d2 result := by
  rcases h with ⟨lstSm, lstLg, dataSm, dataLg, leftover, h1, h2, h3, h4, h5, h6⟩
  exact ⟨lstSm, lstLg, dataSm, dataLg, leftover, h1, h2.trans hp, h3, h4, h5, h6⟩

private theorem knnRelate_comp {A : Type u} {key : A → ℕ} {K : ℕ}
    {lst d1 d2 r1 r2 : List A}
    (h1 : KnnRelate key K r1.length lst d1 r1)
    (h2 : KnnRelate key K r2.length r1 d2 r2)
    (hle : r1.length ≤ r2.length)
    (heq_ge : K ≤ r1.length → r2.length = r1.length) :
    KnnRelate key K r2.length lst (d1 ++ d2) r2 := by
  rcases h1 with ⟨a1, a2, d1s, d1l, L1, ha, hd1, hr1, hL1, hsz1, hord1⟩
  rcases h2 with ⟨r1s, r1l, d2s, d2l, L2, hr1_split, hd2, hr2, hL2, hsz2, hord2⟩
  rcases perm_split_rearrange a1 d1s r1s r1l (hr1.trans hr1_split.symm) with
    ⟨a1s, a1l, d1ss, d1sl, ha1, hd1s, hr1s, hr1l⟩
  refine ⟨a1s, a1l ++ a2, d1ss ++ d2s, d1sl ++ d1l ++ d2l, L1 ++ L2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hstep : (a1s ++ (a1l ++ a2)).Perm ((a1s ++ a1l) ++ a2) := by
      simp only [List.append_assoc]; exact .refl _
    exact (hstep.trans (ha1.append_right a2)).trans ha
  · have hstep1 : ((d1ss ++ d2s) ++ (d1sl ++ d1l ++ d2l)).Perm
        (((d1ss ++ d1sl) ++ d1l) ++ (d2s ++ d2l)) := by
      have hcomm1 : (d2s ++ (d1sl ++ d1l)).Perm ((d1sl ++ d1l) ++ d2s) := List.perm_append_comm
      have hmid : (d1ss ++ ((d2s ++ (d1sl ++ d1l)) ++ d2l)).Perm
          (d1ss ++ (((d1sl ++ d1l) ++ d2s) ++ d2l)) :=
        (hcomm1.append_right d2l).append_left d1ss
      simpa [List.append_assoc] using hmid
    have hstep2 : (((d1ss ++ d1sl) ++ d1l) ++ (d2s ++ d2l)).Perm (d1 ++ d2) :=
      ((hd1s.append_right d1l).trans hd1).append hd2
    exact hstep1.trans hstep2
  · have hstep : (a1s ++ (d1ss ++ d2s)).Perm ((a1s ++ d1ss) ++ d2s) := by
      simp only [List.append_assoc]; exact .refl _
    exact (hstep.trans (hr1s.append_right d2s)).trans hr2
  · have hstep1 : ((a1l ++ a2) ++ (d1sl ++ d1l ++ d2l)).Perm
        ((a2 ++ d1l) ++ ((a1l ++ d1sl) ++ d2l)) := by
      have h1 : (a1l ++ a2).Perm (a2 ++ a1l) := List.perm_append_comm
      have h2 : (a1l ++ d1sl ++ d1l).Perm (d1l ++ (a1l ++ d1sl)) := List.perm_append_comm
      have h3 : (a2 ++ (a1l ++ d1sl ++ d1l) ++ d2l).Perm
          (a2 ++ (d1l ++ (a1l ++ d1sl)) ++ d2l) :=
        (h2.append_left a2).append_right d2l
      have h4 : ((a1l ++ a2) ++ (d1sl ++ d1l ++ d2l)).Perm
          ((a2 ++ a1l) ++ (d1sl ++ d1l ++ d2l)) :=
        h1.append_right (d1sl ++ d1l ++ d2l)
      exact h4.trans (by simpa [List.append_assoc] using h3)
    exact hstep1.trans (hL1.append ((hr1l.append_right d2l).trans hL2))
  · intro hlt2
    have hlt1 : r1.length < K := by omega
    rw [hsz1 hlt1, hsz2 hlt2]
    rfl
  · intro x hx y hy
    rcases List.mem_append.mp hy with hy1 | hy2
    · have hge1 : K ≤ r1.length := by
        by_contra hlt1
        have hnil := hsz1 (Nat.lt_of_not_ge hlt1)
        rw [hnil] at hy1
        simp at hy1
      have hlen_eq : r2.length = r1.length := heq_ge hge1
      have hx' : x ∈ r1s ++ d2s := hr2.mem_iff.mpr hx
      rcases List.mem_append.mp hx' with hxr1s | hxd2s
      · have hxr1 : x ∈ r1 := hr1_split.mem_iff.mp (List.mem_append_left r1l hxr1s)
        exact hord1 x hxr1 y hy1
      · have hr1l_len : r1l.length = d2s.length := by
          have hl1 := hr1_split.length_eq
          have hl2 := hr2.length_eq
          simp only [List.length_append] at hl1 hl2
          omega
        have hd2s_pos : 0 < d2s.length := List.length_pos_of_mem hxd2s
        cases hr1l_eq : r1l with
        | nil => rw [hr1l_eq] at hr1l_len; simp at hr1l_len; omega
        | cons z zs =>
          have hzr1l : z ∈ r1l := by rw [hr1l_eq]; simp
          have hzr1 : z ∈ r1 := hr1_split.mem_iff.mp (List.mem_append_right r1s hzr1l)
          have hzL2 : z ∈ L2 := hL2.mem_iff.mp (List.mem_append_left d2l hzr1l)
          exact Nat.le_trans (hord2 x hx z hzL2) (hord1 z hzr1 y hy1)
    · exact hord2 x hx y hy2

private theorem knnRelate_insertBounded (PQ : MaxPQ.{0}) (K : ℕ) {A : Type} {key : A → ℕ}
    (pt : A) (pq : PQ.Priqueue A key) (lst r1 : List A)
    (hpq : PQ.priq pq) (hlst : PQ.Abs pq lst)
    (hr1 : PQ.Abs (insertBounded PQ K pt pq) r1) :
    KnnRelate key K r1.length lst [pt] r1 := by
  have hpq1 := insertBounded_priq PQ K pt pq hpq
  have hsz1 := PQ.size_relate _ r1 hpq1 hr1
  rcases insertBounded_relate PQ K pt pq lst r1 hpq hlst hr1 with ⟨disc, hperm, hord, hlt⟩
  have hab : (lst ++ [pt]).Perm (pt :: lst) := List.perm_append_singleton pt lst
  rcases perm_split_rearrange_all_in_leb key (pt :: lst) lst [pt] r1 disc hab hperm.symm hord with
    ⟨lstSm, lstLg, ptSm, ptLg, h1, h2, h3, h4, _, _⟩
  refine ⟨lstSm, lstLg, ptSm, ptLg, disc, h1, h2, h3, h4, ?_, hord⟩
  intro hlt_len
  exact hlt (by omega)

/-- Lemma `knn_full_relate_gen` (`prop:knn_full_relate_gen`, Section 4.1 & Appendix A):
generalized partition invariant for `knn`. Strictly generalizes the appendix statement by dropping
the unneeded `0 < K` and `PQ.priq (knn ...)` hypotheses (the latter follows from `knn_priq`). -/
theorem knn_full_relate_gen (PQ : MaxPQ.{0}) (K k : ℕ) (tree : KdTree) (bb : BBox)
    (query : Datapt) (pq : PQ.Priqueue Datapt (sumDist query))
    (lst data result : List Datapt)
    (hb : kdtreeBounded tree bb = true)
    (hc : ContentsKdTree tree data)
    (hpq : PQ.priq pq)
    (hlst : PQ.Abs pq lst)
    (hres : PQ.Abs (knn PQ K k tree bb query pq) result) :
    ∃ lstSm lstLg dataSm dataLg leftover : List Datapt,
      (lstSm ++ lstLg).Perm lst ∧
      (dataSm ++ dataLg).Perm data ∧
      (lstSm ++ dataSm).Perm result ∧
      (lstLg ++ dataLg).Perm leftover ∧
      (PQ.size (knn PQ K k tree bb query pq) < K → leftover = []) ∧
      allInLeb (sumDist query) result leftover := by
  have hpq_out := knn_priq PQ K k tree bb query pq hpq
  have hsz_out := PQ.size_relate _ result hpq_out hres
  rw [hsz_out]
  change KnnRelate (sumDist query) K result.length lst data result
  induction hc generalizing bb pq lst result with
  | mt =>
    simp only [knn] at hres
    have hperm := PQ.abs_perm pq lst result hpq hlst hres
    exact ⟨lst, [], [], [], [], by simp, .nil, by simpa using hperm, .nil,
      fun _ ↦ rfl, by simp [allInLeb]⟩
  | node ax pt lft rgt ll lr hcl hcr ihl ihr =>
    have hb_parts := (kdtreeBounded_node_iff ax pt lft rgt bb).mp hb
    -- Step 1: factor the unpruned recursive body into one shared proof for both subtree orders.
    have hbody : ∀ (res : List Datapt),
        PQ.Abs (if ithLeb ax pt query then
          knn PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query
            (knn PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query (insertBounded PQ K pt pq))
        else
          knn PQ K k lft (bbSplit bb ax (pt.getD ax 0)).1 query
            (knn PQ K k rgt (bbSplit bb ax (pt.getD ax 0)).2 query (insertBounded PQ K pt pq)))
          res →
        KnnRelate (sumDist query) K res.length lst (pt :: (ll ++ lr)) res := by
      intro res hres_body
      set pq1 := insertBounded PQ K pt pq
      have hpq1 : PQ.priq pq1 := insertBounded_priq PQ K pt pq hpq
      set r1 := PQ.toList pq1
      have hr1 : PQ.Abs pq1 r1 := PQ.toList_relate pq1 hpq1
      have hsz1 : PQ.size pq1 = r1.length := PQ.size_relate pq1 r1 hpq1 hr1
      have hrel1 : KnnRelate (sumDist query) K r1.length lst [pt] r1 :=
        knnRelate_insertBounded PQ K pt pq lst r1 hpq hlst hr1
      have hseq : ∀ (t1 t2 : KdTree) (bb1 bb2 : BBox) (d1 d2 : List Datapt)
          (ih1 : ∀ (bb' : BBox) (pq' : PQ.Priqueue Datapt (sumDist query))
            (lst' res' : List Datapt),
            kdtreeBounded t1 bb' = true → PQ.priq pq' → PQ.Abs pq' lst' →
            PQ.Abs (knn PQ K k t1 bb' query pq') res' →
            PQ.priq (knn PQ K k t1 bb' query pq') →
            PQ.size (knn PQ K k t1 bb' query pq') = res'.length →
            KnnRelate (sumDist query) K res'.length lst' d1 res')
          (ih2 : ∀ (bb' : BBox) (pq' : PQ.Priqueue Datapt (sumDist query))
            (lst' res' : List Datapt),
            kdtreeBounded t2 bb' = true → PQ.priq pq' → PQ.Abs pq' lst' →
            PQ.Abs (knn PQ K k t2 bb' query pq') res' →
            PQ.priq (knn PQ K k t2 bb' query pq') →
            PQ.size (knn PQ K k t2 bb' query pq') = res'.length →
            KnnRelate (sumDist query) K res'.length lst' d2 res'),
          kdtreeBounded t1 bb1 = true → kdtreeBounded t2 bb2 = true →
          PQ.Abs (knn PQ K k t2 bb2 query (knn PQ K k t1 bb1 query pq1)) res →
          (([pt] ++ d1) ++ d2).Perm (pt :: (ll ++ lr)) →
          KnnRelate (sumDist query) K res.length lst (pt :: (ll ++ lr)) res := by
        intro t1 t2 bb1 bb2 d1 d2 ih1 ih2 hb1 hb2 hres3 hperm_d
        set pq2 := knn PQ K k t1 bb1 query pq1
        have hpq2 : PQ.priq pq2 := knn_priq PQ K k t1 bb1 query pq1 hpq1
        set r2 := PQ.toList pq2
        have hr2 : PQ.Abs pq2 r2 := PQ.toList_relate pq2 hpq2
        have hsz2 : PQ.size pq2 = r2.length := PQ.size_relate pq2 r2 hpq2 hr2
        have hrel2 : KnnRelate (sumDist query) K r2.length r1 d1 r2 :=
          ih1 bb1 pq1 r1 r2 hb1 hpq1 hr1 hr2 hpq2 hsz2
        have hpq3 : PQ.priq (knn PQ K k t2 bb2 query pq2) :=
          knn_priq PQ K k t2 bb2 query pq2 hpq2
        have hsz3 : PQ.size (knn PQ K k t2 bb2 query pq2) = res.length :=
          PQ.size_relate _ res hpq3 hres3
        have hrel3 : KnnRelate (sumDist query) K res.length r2 d2 res :=
          ih2 bb2 pq2 r2 res hb2 hpq2 hr2 hres3 hpq3 hsz3
        have hle12 : r1.length ≤ r2.length := by
          have hge12 : PQ.size pq1 ≤ PQ.size pq2 := knn_size_ge PQ K k t1 bb1 query pq1 hpq1
          omega
        have heq12 : K ≤ r1.length → r2.length = r1.length := by
          intro hge
          have heq : PQ.size pq2 = PQ.size pq1 :=
            knn_size_eq_of_ge PQ K k t1 bb1 query pq1 hpq1 (by omega)
          omega
        have hle23 : r2.length ≤ res.length := by
          have hge23 : PQ.size pq2 ≤ PQ.size (knn PQ K k t2 bb2 query pq2) :=
            knn_size_ge PQ K k t2 bb2 query pq2 hpq2
          omega
        have heq23 : K ≤ r2.length → res.length = r2.length := by
          intro hge
          have heq : PQ.size (knn PQ K k t2 bb2 query pq2) = PQ.size pq2 :=
            knn_size_eq_of_ge PQ K k t2 bb2 query pq2 hpq2 (by omega)
          omega
        have hcomp := knnRelate_comp (knnRelate_comp hrel1 hrel2 hle12 heq12) hrel3 hle23 heq23
        exact knnRelate_perm_data hcomp hperm_d
      split_ifs at hres_body
      · exact hseq lft rgt (bbSplit bb ax (pt.getD ax 0)).1 (bbSplit bb ax (pt.getD ax 0)).2
          ll lr ihl ihr hb_parts.2.1 hb_parts.2.2 hres_body (by simp)
      · exact hseq rgt lft (bbSplit bb ax (pt.getD ax 0)).2 (bbSplit bb ax (pt.getD ax 0)).1
          lr ll ihr ihl hb_parts.2.2 hb_parts.2.1 hres_body
          (by simpa using (List.perm_append_comm (l₁ := lr) (l₂ := ll)).cons pt)
    -- Step 2: dispatch on peekMax and the pruning guard.
    simp only [knn] at hres
    cases hpeek : PQ.peekMax pq with
    | none =>
      rw [hpeek] at hres
      dsimp only at hres
      exact hbody result hres
    | some top =>
      rw [hpeek] at hres
      dsimp only at hres
      by_cases hprune : K ≤ PQ.size pq ∧
          sumDist query top < sumDist query (closestEdgePoint query bb)
      · simp only [hprune, and_self, ↓reduceIte] at hres
        -- Pruned branch: every point in the subtree is strictly farther than `top`, hence farther
        -- than every element currently in `pq`.
        have hperm := PQ.abs_perm pq lst result hpq hlst hres
        have hsz_res : PQ.size pq = result.length := PQ.size_relate pq result hpq hres
        have htop_max := (PQ.peekMax_some_relate pq top result hpq hres hpeek).2
        have hc_node : ContentsKdTree (.node ax pt lft rgt) (pt :: (ll ++ lr)) :=
          .node ax pt lft rgt ll lr hcl hcr
        refine ⟨lst, [], [], pt :: (ll ++ lr), pt :: (ll ++ lr),
          by simp, by simp, by simpa using hperm, by simp, ?_, ?_⟩
        · intro hlt; omega
        · intro x hx p hp
          have hx_le : sumDist query x ≤ sumDist query top := htop_max x hx
          have hp_in : InKdTree p (.node ax pt lft rgt) :=
            (contentsKdTree_mem_iff_inKdTree hc_node p).mp hp
          have hp_bb : bbContains bb p = true :=
            in_kdtree_bounded_bb_contains (.node ax pt lft rgt) bb p hb hp_in
          have hcep_le : sumDist query (closestEdgePoint query bb) ≤ sumDist query p :=
            cep_min_dist query bb.min bb.max (closestEdgePoint query bb) rfl p hp_bb
          exact Nat.le_trans hx_le (Nat.le_trans (Nat.le_of_lt hprune.2) hcep_le)
      · simp only [hprune, ↓reduceIte] at hres
        exact hbody result hres

/-- Lemma `knn_full_relate` (`prop:knn_full_relate`, Section 4.1 & Appendix A):
partitioning correctness of `knn` invoked on `buildKdTree k data` with an empty priority queue and
unconstrained bounding box. Strictly generalizes the appendix statement by dropping the unneeded
`0 < K`, `0 < data.length`, and `0 < k` hypotheses. -/
theorem knn_full_relate (PQ : MaxPQ.{0}) (K k : ℕ) (data : List Datapt) (query : Datapt)
    (hdim : ∀ v' ∈ data, v'.length = k)
    (pq : PQ.Priqueue Datapt (sumDist query))
    (hpq : pq = knn PQ K k (buildKdTree k data)
      ⟨List.replicate k none, List.replicate k none⟩ query (PQ.empty (sumDist query))) :
    ∃ result leftover : List Datapt,
      data.Perm (result ++ leftover) ∧
      PQ.Abs pq result ∧
      allInLeb (sumDist query) result leftover := by
  subst hpq
  rcases build_kdtree_contents_perm k data with ⟨tdata, hc, hperm_data⟩
  have hb := build_kdtree_bounded k data hdim
  have hpq0 : PQ.priq (PQ.empty (sumDist query)) := PQ.empty_priq _
  have hpq1 := knn_priq PQ K k (buildKdTree k data)
    ⟨List.replicate k none, List.replicate k none⟩ query (PQ.empty (sumDist query)) hpq0
  have habs1 := PQ.toList_relate _ hpq1
  rcases knn_full_relate_gen PQ K k (buildKdTree k data)
      ⟨List.replicate k none, List.replicate k none⟩ query
      (PQ.empty (sumDist query)) [] tdata _ hb hc hpq0 (PQ.empty_relate _) habs1 with
    ⟨lstSm, lstLg, dataSm, dataLg, leftover, hnil, hd, hres, hleft, _, hord⟩
  have hnil_len := hnil.length_eq
  simp only [List.length_append, List.length_nil] at hnil_len
  have hsm_nil : lstSm = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hlg_nil : lstLg = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hsm_nil; subst hlg_nil
  simp only [List.nil_append] at hres hleft
  refine ⟨_, leftover, ?_, habs1, hord⟩
  exact hperm_data.trans (hd.symm.trans (hres.append hleft))

/-- Theorem `knn_search_build_kdtree_correct` (`prop:knn_search_build_kdtree_correct`, Section 4.1
& Appendix A): end-to-end correctness of $k$-d tree construction followed by $K$-nearest neighbors
search. Strictly generalizes the paper's theorem by removing the unneeded `0 < K`,
`0 < data.length`, and `0 < k` hypotheses while preserving every required precondition and
conclusion. -/
theorem knn_search_build_kdtree_correct (PQ : MaxPQ.{0}) (K k : ℕ) (data : List Datapt)
    (hdim : ∀ v' ∈ data, v'.length = k)
    (tree : KdTree) (query : Datapt) (result : List Datapt)
    (htree : tree = buildKdTree k data)
    (hres : knnSearch PQ K k tree query = result) :
    ∃ leftover : List Datapt,
      result.length = min K data.length ∧
      data.Perm (result ++ leftover) ∧
      allInLeb (sumDist query) result leftover := by
  subst htree; subst hres
  set pq := knn PQ K k (buildKdTree k data)
    ⟨List.replicate k none, List.replicate k none⟩ query (PQ.empty (sumDist query))
  have hpq : PQ.priq pq :=
    knn_priq PQ K k (buildKdTree k data)
      ⟨List.replicate k none, List.replicate k none⟩ query _ (PQ.empty_priq _)
  have htoList : PQ.Abs pq (PQ.toList pq) := PQ.toList_relate pq hpq
  have hlen : (PQ.toList pq).length = min K data.length := by
    have hsz := PQ.size_relate pq (PQ.toList pq) hpq htoList
    have hbuild : PQ.size pq = min K data.length := knn_search_build_size PQ K k data query
    omega
  rcases knn_full_relate PQ K k data query hdim pq rfl with
    ⟨res', leftover, hperm, habs', hord⟩
  have hres_perm : res'.Perm (PQ.toList pq) := PQ.abs_perm pq res' (PQ.toList pq) hpq habs' htoList
  refine ⟨leftover, hlen, hperm.trans (hres_perm.append_right leftover),
    allInLeb_perm_left hres_perm hord⟩

/-- Concrete non-degenerate intended-domain witness using the 10-point 2D dataset from Figure 1 /
Section 3.2, `K = 3`, `k = 2`, `query = [52, 70]`, and the verified `listMaxPQ` implementation. -/
theorem knn_search_fig1_witness :
    let data : List Datapt :=
      [[51, 75], [25, 40], [10, 30], [1, 10], [50, 50],
       [35, 90], [60, 80], [70, 70], [55, 1], [55, 95]]
    let query : Datapt := [52, 70]
    let result := knnSearch listMaxPQ 3 2 (buildKdTree 2 data) query
    (0 < 3 ∧ 0 < data.length ∧ 0 < 2 ∧ ∀ v' ∈ data, v'.length = 2) ∧
    ([51, 75] ∈ result ∧ [60, 80] ∈ result ∧ [70, 70] ∈ result) ∧
    ∃ leftover : List Datapt,
      result.length = min 3 data.length ∧
      data.Perm (result ++ leftover) ∧
      allInLeb (sumDist query) result leftover := by
  refine ⟨⟨by omega, by decide, by omega, by decide⟩, by decide, ?_⟩
  exact knn_search_build_kdtree_correct listMaxPQ 3 2
    [[51, 75], [25, 40], [10, 30], [1, 10], [50, 50],
     [35, 90], [60, 80], [70, 70], [55, 1], [55, 95]]
    (by decide) _ [52, 70] _ rfl rfl

/-- Concrete 3D non-degenerate intended-domain witness (`K = 2`, `k = 3`) exercising multi-axis
splitting and branch-and-bound pruning. -/
theorem knn_search_3d_witness :
    let data : List Datapt :=
      [[0, 0, 0], [10, 10, 10], [1, 2, 1], [50, 50, 50], [2, 1, 2], [100, 0, 100]]
    let query : Datapt := [1, 1, 1]
    let result := knnSearch listMaxPQ 2 3 (buildKdTree 3 data) query
    (0 < 2 ∧ 0 < data.length ∧ 0 < 3 ∧ ∀ v' ∈ data, v'.length = 3) ∧
    ∃ leftover : List Datapt,
      result.length = min 2 data.length ∧
      data.Perm (result ++ leftover) ∧
      allInLeb (sumDist query) result leftover := by
  refine ⟨⟨by omega, by decide, by omega, by decide⟩, ?_⟩
  exact knn_search_build_kdtree_correct listMaxPQ 2 3
    [[0, 0, 0], [10, 10, 10], [1, 2, 1], [50, 50, 50], [2, 1, 2], [100, 0, 100]]
    (by decide) _ [1, 1, 1] _ rfl rfl

end Papers.arxiv_2311_10965

end
