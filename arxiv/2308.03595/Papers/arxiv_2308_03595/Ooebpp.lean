module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Rafael C. S.
   Schouery, "Solving Cutting Stock Problems via an Extended Ryan-Foster Branching Scheme and
   Fast Column Generation", arXiv:2308.03595, https://arxiv.org/abs/2308.03595. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03595.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Application: Ordered Open-End Bin Packing Problem (OOEBPP)
Section 8.3 (`article.tex:569-584`) of `arXiv:2308.03595` under standard Lean axioms.

## Main declarations
- `OoebppInstance`, `IsLastInBin`, `IsValidOoebppBin`, `ValidOoebppPattern`.
- `OoebppTriple`, `SuperitemTree`, `ooebpp_superitem_invariant`,
  `ooebpp_residual_capacity_iff`, `ooebpp_bin_valid_iff_residual`.
- `bfdtPack`, `bfdtPack_valid` (Best-Fit Decreasing-Time heuristic, `article.tex:579`).
- `lastItemUsage`, `ooebpp_lastItem_branch_integrality`,
  `ooebpp_hierarchical_branching_dichotomy`.
-/

public section
namespace Papers.arxiv_2308_03595
open scoped Papers.arxiv_2308_03595

/-! ### Ordered Open-End Bin Packing Problem (`article.tex:569-584`) -/
section OOEBPP

/-- OOEBPP instance: capacity `W > 0`, weights `w_i > 0`, injective arrival times `p_i`. -/
@[ext] structure OoebppInstance (ι : Type*) where
  /-- Bin capacity `W > 0`. -/ capacity : ℕ
  /-- Item weights `w_i`. -/ weight : ι → ℕ
  /-- Distinct arrival times `p_i`. -/ arrival : ι → ℕ
  /-- Positivity of `W`. -/ cap_pos : 0 < capacity
  /-- Positivity of `w_i`. -/ weight_pos : ∀ i, 0 < weight i
  /-- Injectivity of `p_i`. -/ arrival_inj : Function.Injective arrival

variable {ι : Type*}

/-- `i` is the last (overflow) item in bin `B`, i.e., `i ∈ B` maximizes arrival time `p_i`. -/
def IsLastInBin (inst : OoebppInstance ι) (B : Finset ι) (i : ι) : Prop :=
  i ∈ B ∧ ∀ j ∈ B, inst.arrival j ≤ inst.arrival i
@[simp] lemma isLastInBin_iff {inst : OoebppInstance ι} {B : Finset ι} {i : ι} :
    IsLastInBin inst B i ↔ i ∈ B ∧ ∀ j ∈ B, inst.arrival j ≤ inst.arrival i := Iff.rfl
theorem isLastInBin_unique {inst : OoebppInstance ι} {B : Finset ι} {i j : ι}
    (hi : IsLastInBin inst B i) (hj : IsLastInBin inst B j) : i = j :=
  inst.arrival_inj (le_antisymm ((isLastInBin_iff.mp hj).2 i (isLastInBin_iff.mp hi).1)
    ((isLastInBin_iff.mp hi).2 j (isLastInBin_iff.mp hj).1))

/-- Open-end bin validity (`article.tex:570`): either `B = ∅` or `∑ w_j - w_{last} < W`. -/
def IsValidOoebppBin (inst : OoebppInstance ι) (B : Finset ι) : Prop :=
  B = ∅ ∨ ∃ i, IsLastInBin inst B i ∧ (∑ j ∈ B, inst.weight j) - inst.weight i < inst.capacity
@[simp] lemma isValidOoebppBin_iff {inst : OoebppInstance ι} {B : Finset ι} :
    IsValidOoebppBin inst B ↔ B = ∅ ∨ ∃ i, IsLastInBin inst B i ∧
      (∑ j ∈ B, inst.weight j) - inst.weight i < inst.capacity := Iff.rfl
theorem isValidOoebppBin_iff_erase_sum_lt [DecidableEq ι] {inst : OoebppInstance ι}
    {B : Finset ι} (hB : B.Nonempty) :
    IsValidOoebppBin inst B ↔
      ∃ i, IsLastInBin inst B i ∧ ∑ j ∈ B.erase i, inst.weight j < inst.capacity := by
  simp only [isValidOoebppBin_iff, hB.ne_empty, false_or]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ by
    have := Finset.add_sum_erase B inst.weight (isLastInBin_iff.mp hi).1; omega

/-- OOEBPP superitem triple `(w, y, p)` (`article.tex:574`). -/
@[ext] structure OoebppTriple where
  /-- Total weight `w`. -/ weight : ℕ
  /-- Required bin capacity `y` when packed as the last item. -/ reqCap : ℕ
  /-- Arrival time `p` (maximum among constituent items). -/ arrival : ℕ

/-- Original item triple `(w_i, 1, p_i)`. -/
def ooebppLeaf (w p : ι → ℕ) (i : ι) : OoebppTriple := ⟨w i, 1, p i⟩
/-- Superitem merge `(w_i + w_j, w_i + y_j, p_j)` (`article.tex:574`). -/
def ooebppMerge (a b : OoebppTriple) : OoebppTriple :=
  ⟨a.weight + b.weight, a.weight + b.reqCap, b.arrival⟩
@[simp] lemma ooebppLeaf_weight (w p : ι → ℕ) (i : ι) :
    (ooebppLeaf w p i).weight = w i := by rfl
@[simp] lemma ooebppLeaf_reqCap (w p : ι → ℕ) (i : ι) : (ooebppLeaf w p i).reqCap = 1 := by rfl
@[simp] lemma ooebppLeaf_arrival (w p : ι → ℕ) (i : ι) :
    (ooebppLeaf w p i).arrival = p i := by rfl
@[simp] lemma ooebppMerge_weight (a b : OoebppTriple) :
    (ooebppMerge a b).weight = a.weight + b.weight := by rfl
@[simp] lemma ooebppMerge_reqCap (a b : OoebppTriple) :
    (ooebppMerge a b).reqCap = a.weight + b.reqCap := by rfl
@[simp] lemma ooebppMerge_arrival (a b : OoebppTriple) :
    (ooebppMerge a b).arrival = b.arrival := by rfl

/-- Binary merge tree representing OOEBPP superitems formed along Ryan-Foster branches. -/
inductive SuperitemTree (ι : Type*) where
  | leaf (i : ι) | merge (left right : SuperitemTree ι)
/-- Evaluate a `SuperitemTree` to its `(w, y, p)` triple. -/
def SuperitemTree.eval (w p : ι → ℕ) : SuperitemTree ι → OoebppTriple
  | .leaf i => ooebppLeaf w p i | .merge l r => ooebppMerge (l.eval w p) (r.eval w p)
/-- Constituent item list of a `SuperitemTree`. -/
def SuperitemTree.toList : SuperitemTree ι → List ι
  | .leaf i => [i] | .merge l r => l.toList ++ r.toList
/-- Rightmost (latest-arriving) constituent item of a `SuperitemTree`. -/
def SuperitemTree.rightmostLeaf : SuperitemTree ι → ι
  | .leaf i => i | .merge _ r => r.rightmostLeaf
/-- Ordering condition `p_i < p_j` at every merge in a `SuperitemTree`. -/
def SuperitemTree.IsOrdered (p : ι → ℕ) : SuperitemTree ι → Prop
  | .leaf _ => True
  | .merge l r => l.IsOrdered p ∧ r.IsOrdered p ∧ p l.rightmostLeaf < p r.rightmostLeaf
namespace SuperitemTree
@[simp] lemma eval_leaf (w p : ι → ℕ) (i : ι) : (leaf i).eval w p = ooebppLeaf w p i := by rfl
@[simp] lemma eval_merge (w p : ι → ℕ) (l r : SuperitemTree ι) :
    (merge l r).eval w p = ooebppMerge (l.eval w p) (r.eval w p) := by rfl
@[simp] lemma toList_leaf (i : ι) : (leaf i).toList = [i] := by rfl
@[simp] lemma toList_merge (l r : SuperitemTree ι) :
    (merge l r).toList = l.toList ++ r.toList := by rfl
@[simp] lemma rightmostLeaf_leaf (i : ι) : (leaf i).rightmostLeaf = i := by rfl
@[simp] lemma rightmostLeaf_merge (l r : SuperitemTree ι) :
    (merge l r).rightmostLeaf = r.rightmostLeaf := by rfl
@[simp] lemma isOrdered_leaf (p : ι → ℕ) (i : ι) : (leaf i).IsOrdered p := by trivial
@[simp] lemma isOrdered_merge (p : ι → ℕ) (l r : SuperitemTree ι) :
    (merge l r).IsOrdered p ↔
      l.IsOrdered p ∧ r.IsOrdered p ∧ p l.rightmostLeaf < p r.rightmostLeaf := Iff.rfl
end SuperitemTree

/-- **OOEBPP Superitem Invariance Theorem (`article.tex:574, 577`)**: for every ordered merge tree
`t`, `w` equals the sum of constituent weights, `p` equals the maximum constituent arrival time
(`p t.rightmostLeaf`), and `y` equals `(sum of non-last weights) + 1`. -/
theorem ooebpp_superitem_invariant (w p : ι → ℕ) (t : SuperitemTree ι) (ht : t.IsOrdered p) :
    (t.eval w p).weight = (t.toList.map w).sum ∧ (t.eval w p).arrival = p t.rightmostLeaf ∧
      t.rightmostLeaf ∈ t.toList ∧ (∀ i ∈ t.toList, p i ≤ (t.eval w p).arrival) ∧
      (t.eval w p).reqCap + w t.rightmostLeaf = (t.toList.map w).sum + 1 := by
  induction t with
  | leaf i => simp [add_comm]
  | merge l r ihl ihr =>
    obtain ⟨hl_ord, hr_ord, hlt⟩ := (SuperitemTree.isOrdered_merge p l r).mp ht
    obtain ⟨hlw, hla, _, hlmax, hly⟩ := ihl hl_ord
    obtain ⟨hrw, hra, hrmem, hrmax, hry⟩ := ihr hr_ord
    refine ⟨by simp [hlw, hrw], by simp [hra], List.mem_append_right _ hrmem, fun i hi ↦ ?_,
      by simp only [SuperitemTree.eval_merge, ooebppMerge_reqCap, SuperitemTree.rightmostLeaf_merge,
        SuperitemTree.toList_merge, List.map_append, List.sum_append]; omega⟩
    rcases List.mem_append.mp hi with hiL | hiR
    · exact ((hlmax i hiL).trans_eq hla).trans (Nat.le_of_lt (hra ▸ hlt))
    · exact (hrmax i hiR).trans_eq (by simp [hra])

/-- **OOEBPP Capacity Matching (`article.tex:577`)**: packing an ordered superitem as the overflow
(last) item after preceding weight `prevSum` satisfies open-end capacity `< W` iff
`prevSum + y ≤ W`. -/
theorem ooebpp_residual_capacity_iff (w p : ι → ℕ) {t : SuperitemTree ι} (ht : t.IsOrdered p)
    (prevSum W : ℕ) :
    prevSum + (t.eval w p).weight - w t.rightmostLeaf < W ↔
      prevSum + (t.eval w p).reqCap ≤ W := by
  obtain ⟨hw, _, hmem, _, hy⟩ := ooebpp_superitem_invariant w p t ht
  have := hw ▸ List.le_sum_of_mem (List.mem_map_of_mem hmem (f := w)); omega

/-- Bin-level OOEBPP capacity equivalence for merging an ordered superitem after `S_prev`. -/
theorem ooebpp_bin_valid_iff_residual [DecidableEq ι] {inst : OoebppInstance ι}
    {t : SuperitemTree ι} (ht : t.IsOrdered inst.arrival) (hnod : t.toList.Nodup)
    {S_prev : Finset ι} (hdisj : Disjoint S_prev t.toList.toFinset)
    (hprev : ∀ j ∈ S_prev, inst.arrival j < (t.eval inst.weight inst.arrival).arrival) :
    IsValidOoebppBin inst (S_prev ∪ t.toList.toFinset) ↔
      (∑ j ∈ S_prev, inst.weight j) +
        (t.eval inst.weight inst.arrival).reqCap ≤ inst.capacity := by
  obtain ⟨hw, ha, hmem, hmax, _⟩ := ooebpp_superitem_invariant inst.weight inst.arrival t ht
  have hlast : IsLastInBin inst (S_prev ∪ t.toList.toFinset) t.rightmostLeaf :=
    isLastInBin_iff.mpr ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hmem), fun j hj ↦
      (Finset.mem_union.mp hj).elim (fun h ↦ ha ▸ (hprev j h).le)
        (fun h ↦ ha ▸ hmax j (List.mem_toFinset.mp h))⟩
  have hsum : ∑ j ∈ S_prev ∪ t.toList.toFinset, inst.weight j =
      (∑ j ∈ S_prev, inst.weight j) + (t.eval inst.weight inst.arrival).weight := by
    rw [Finset.sum_union hdisj, List.sum_toFinset _ hnod, hw]
  have hne : (S_prev ∪ t.toList.toFinset).Nonempty :=
    ⟨t.rightmostLeaf, (isLastInBin_iff.mp hlast).1⟩
  rw [isValidOoebppBin_iff, or_iff_right hne.ne_empty]; constructor
  · rintro ⟨i, hi, hlt⟩; obtain rfl := isLastInBin_unique hi hlast; rw [hsum] at hlt
    exact (ooebpp_residual_capacity_iff inst.weight inst.arrival ht _ _).mp hlt
  · intro hle; exact ⟨t.rightmostLeaf, hlast, hsum ▸
      (ooebpp_residual_capacity_iff inst.weight inst.arrival ht _ _).mpr hle⟩

private noncomputable def bfdtNonLast (inst : OoebppInstance ι)
    (b : ι × Finset ι) : ℕ :=
  (∑ j ∈ b.2, inst.weight j) - inst.weight b.1

private noncomputable def bfdtMaxScore [DecidableEq ι] (inst : OoebppInstance ι) (x : ι) :
    List (ι × Finset ι) → Option ℕ
  | [] => none
  | b :: bs =>
    let tail := bfdtMaxScore inst x bs
    if bfdtNonLast inst b + inst.weight x < inst.capacity then
      let s := ∑ j ∈ b.2, inst.weight j
      some (match tail with | none => s | some m => max s m)
    else tail

private noncomputable def bfdtInsertTarget [DecidableEq ι] (inst : OoebppInstance ι) (x : ι)
    (target : ℕ) : List (ι × Finset ι) → List (ι × Finset ι)
  | [] => [(x, {x})]
  | b :: bs =>
    if bfdtNonLast inst b + inst.weight x < inst.capacity ∧
        ∑ j ∈ b.2, inst.weight j = target then
      (b.1, insert x b.2) :: bs
    else b :: bfdtInsertTarget inst x target bs

private noncomputable def bfdtInsert [DecidableEq ι] (inst : OoebppInstance ι) (x : ι)
    (bins : List (ι × Finset ι)) : List (ι × Finset ι) :=
  match bfdtMaxScore inst x bins with
  | none => (x, {x}) :: bins
  | some target => bfdtInsertTarget inst x target bins

private lemma bfdtInsertTarget_spec [DecidableEq ι] (inst : OoebppInstance ι) (x : ι)
    (target : ℕ) : ∀ (bins : List (ι × Finset ι)) (S : Finset ι),
    (∀ b ∈ bins, IsLastInBin inst b.2 b.1 ∧ IsValidOoebppBin inst b.2 ∧
      inst.arrival x ≤ inst.arrival b.1) →
    (bins.Pairwise fun a b ↦ Disjoint a.2 b.2) →
    (∀ b ∈ bins, b.2 ⊆ S) → (∀ j ∈ S, ∃ b ∈ bins, j ∈ b.2) → x ∉ S →
    let bins' := bfdtInsertTarget inst x target bins
    (∀ b ∈ bins', IsLastInBin inst b.2 b.1 ∧ IsValidOoebppBin inst b.2) ∧
    (bins'.Pairwise fun a b ↦ Disjoint a.2 b.2) ∧
    (∀ b ∈ bins', b.2 ⊆ insert x S) ∧ (∀ j ∈ insert x S, ∃ b ∈ bins', j ∈ b.2)
  | [], S, _, _, _, hcov, _ => by
    refine ⟨fun b hb ↦ ?_, by simp [bfdtInsertTarget], fun b hb ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [bfdtInsertTarget, List.mem_singleton] at hb; subst hb
      refine ⟨isLastInBin_iff.mpr ⟨Finset.mem_singleton_self _, fun _ h ↦
        (Finset.mem_singleton.mp h) ▸ le_rfl⟩, isValidOoebppBin_iff.mpr (Or.inr ⟨x,
        isLastInBin_iff.mpr ⟨Finset.mem_singleton_self _, fun _ h ↦
          (Finset.mem_singleton.mp h) ▸ le_rfl⟩, by simp [inst.cap_pos]⟩)⟩
    · simp only [bfdtInsertTarget, List.mem_singleton] at hb; subst hb
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    · rcases Finset.mem_insert.mp hj with hjx | hjS
      · exact ⟨(x, {x}), by simp [bfdtInsertTarget], hjx ▸ Finset.mem_singleton_self x⟩
      · obtain ⟨b, hb, _⟩ := hcov j hjS; simp at hb
  | b :: bs, S, hinv, hdisj, hsub, hcov, hxS => by
    simp only [bfdtInsertTarget]; split_ifs with hfit
    · have hb0 := hinv b List.mem_cons_self
      have hxb : x ∉ b.2 := fun hm ↦ hxS (hsub b List.mem_cons_self hm)
      have hlast' : IsLastInBin inst (insert x b.2) b.1 :=
        isLastInBin_iff.mpr ⟨Finset.mem_insert_of_mem hb0.1.1, fun j hj ↦
          (Finset.mem_insert.mp hj).elim (· ▸ hb0.2.2) (hb0.1.2 j)⟩
      have hwle : inst.weight b.1 ≤ ∑ j ∈ b.2, inst.weight j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hb0.1.1
      have hsum : ∑ j ∈ insert x b.2, inst.weight j =
          inst.weight x + ∑ j ∈ b.2, inst.weight j := Finset.sum_insert hxb
      have hval' : IsValidOoebppBin inst (insert x b.2) := isValidOoebppBin_iff.mpr (Or.inr ⟨b.1,
        hlast', by dsimp [bfdtNonLast] at hfit; omega⟩)
      have hdp := List.pairwise_cons.mp hdisj
      refine ⟨fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ ⟨hlast', hval'⟩)
        (fun hm ↦ ⟨(hinv c (List.mem_cons_of_mem _ hm)).1,
          (hinv c (List.mem_cons_of_mem _ hm)).2.1⟩),
        List.pairwise_cons.mpr ⟨fun c hc ↦ Finset.disjoint_insert_left.mpr
          ⟨fun hxc ↦ hxS (hsub c (List.mem_cons_of_mem _ hc) hxc), hdp.1 c hc⟩, hdp.2⟩,
        fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ Finset.insert_subset_insert x
          (hsub b List.mem_cons_self)) (fun hm ↦ (hsub c (List.mem_cons_of_mem _ hm)).trans
          (Finset.subset_insert _ _)),
        fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with hjx | hjS
      · exact ⟨(b.1, insert x b.2), List.mem_cons_self, hjx ▸ Finset.mem_insert_self x b.2⟩
      · obtain ⟨c, hc, hjc⟩ := hcov j hjS
        rcases List.mem_cons.mp hc with hcb | hc'
        · exact ⟨(b.1, insert x b.2), List.mem_cons_self,
            Finset.mem_insert_of_mem (hcb ▸ hjc)⟩
        · exact ⟨c, List.mem_cons_of_mem _ hc', hjc⟩
    · have hdp := List.pairwise_cons.mp hdisj
      have hS_b : ∀ j ∈ S \ b.2, ∃ c ∈ bs, j ∈ c.2 := fun j hj ↦ by
        obtain ⟨c, hc, hjc⟩ := hcov j (Finset.mem_sdiff.mp hj).1
        rcases List.mem_cons.mp hc with hcb | hc'
        · exact absurd (hcb ▸ hjc) (Finset.mem_sdiff.mp hj).2
        · exact ⟨c, hc', hjc⟩
      have hrec := bfdtInsertTarget_spec inst x target bs (S \ b.2)
        (fun c hc ↦ hinv c (List.mem_cons_of_mem _ hc)) hdp.2
        (fun c hc ↦ Finset.subset_sdiff.mpr
          ⟨hsub c (List.mem_cons_of_mem _ hc), (hdp.1 c hc).symm⟩)
        hS_b (fun hm ↦ hxS (Finset.mem_sdiff.mp hm).1)
      have hxb : x ∉ b.2 := fun hm ↦ hxS (hsub b List.mem_cons_self hm)
      refine ⟨fun c hc ↦ (List.mem_cons.mp hc).elim
          (· ▸ ⟨(hinv b List.mem_cons_self).1, (hinv b List.mem_cons_self).2.1⟩) (hrec.1 c),
        List.pairwise_cons.mpr ⟨fun c hc ↦ Finset.disjoint_left.mpr fun y hyb hyc ↦ ?_,
          hrec.2.1⟩,
        fun c hc ↦ (List.mem_cons.mp hc).elim
          (· ▸ (hsub b List.mem_cons_self).trans (Finset.subset_insert _ _))
          (fun hc' ↦ (hrec.2.2.1 c hc').trans (Finset.insert_subset_insert _ Finset.sdiff_subset)),
        fun j hj ↦ ?_⟩
      · have hy' := Finset.mem_insert.mp (hrec.2.2.1 c hc hyc)
        rcases hy' with hyx | hyS
        · exact hxb (hyx ▸ hyb)
        · exact (Finset.mem_sdiff.mp hyS).2 hyb
      · rcases Finset.mem_insert.mp hj with hjx | hjS
        · obtain ⟨c, hc, hxc⟩ := hrec.2.2.2 x (Finset.mem_insert_self _ _)
          exact ⟨c, List.mem_cons_of_mem _ hc, hjx ▸ hxc⟩
        · by_cases hjb : j ∈ b.2
          · exact ⟨b, List.mem_cons_self, hjb⟩
          · obtain ⟨c, hc, hjc⟩ := hrec.2.2.2 j
              (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hjS, hjb⟩))
            exact ⟨c, List.mem_cons_of_mem _ hc, hjc⟩

private lemma bfdtInsert_spec [DecidableEq ι] (inst : OoebppInstance ι) (x : ι)
    (bins : List (ι × Finset ι)) (S : Finset ι)
    (hinv : ∀ b ∈ bins, IsLastInBin inst b.2 b.1 ∧ IsValidOoebppBin inst b.2 ∧
      inst.arrival x ≤ inst.arrival b.1)
    (hdisj : bins.Pairwise fun a b ↦ Disjoint a.2 b.2)
    (hsub : ∀ b ∈ bins, b.2 ⊆ S) (hcov : ∀ j ∈ S, ∃ b ∈ bins, j ∈ b.2) (hxS : x ∉ S) :
    let bins' := bfdtInsert inst x bins
    (∀ b ∈ bins', IsLastInBin inst b.2 b.1 ∧ IsValidOoebppBin inst b.2) ∧
    (bins'.Pairwise fun a b ↦ Disjoint a.2 b.2) ∧
    (∀ b ∈ bins', b.2 ⊆ insert x S) ∧ (∀ j ∈ insert x S, ∃ b ∈ bins', j ∈ b.2) := by
  dsimp [bfdtInsert]
  cases bfdtMaxScore inst x bins with
  | none =>
    refine ⟨fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ ⟨isLastInBin_iff.mpr
        ⟨Finset.mem_singleton_self _, fun _ h ↦ (Finset.mem_singleton.mp h) ▸ le_rfl⟩,
        isValidOoebppBin_iff.mpr (Or.inr ⟨x, isLastInBin_iff.mpr ⟨Finset.mem_singleton_self _,
        fun _ h ↦ (Finset.mem_singleton.mp h) ▸ le_rfl⟩, by simp [inst.cap_pos]⟩)⟩)
        (fun hm ↦ ⟨(hinv b hm).1, (hinv b hm).2.1⟩),
      List.pairwise_cons.mpr ⟨fun b hb ↦ Finset.disjoint_singleton_left.mpr
        fun hx ↦ hxS (hsub b hb hx), hdisj⟩,
      fun b hb ↦ (List.mem_cons.mp hb).elim
        (· ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        (fun hm ↦ (hsub b hm).trans (Finset.subset_insert _ _)),
      fun j hj ↦ (Finset.mem_insert.mp hj).elim
        (fun hjx ↦ ⟨(x, {x}), List.mem_cons_self, hjx ▸ Finset.mem_singleton_self x⟩)
        (fun hjS ↦ let ⟨b, hb, hjb⟩ := hcov j hjS; ⟨b, List.mem_cons_of_mem _ hb, hjb⟩)⟩
  | some target => exact bfdtInsertTarget_spec inst x target bins S hinv hdisj hsub hcov hxS

/-- Best-Fit Decreasing-Time (BFDT) packing heuristic (`article.tex:579`): processes items in
descending arrival-time order, placing each item into the fullest valid bin or opening a new one. -/
noncomputable def bfdtPack [Fintype ι] [DecidableEq ι] (inst : OoebppInstance ι) :
    List (Finset ι) :=
  let ord := Finset.univ.toList.mergeSort (fun a b ↦ decide (inst.arrival b ≤ inst.arrival a))
  (ord.foldl (fun bins x ↦ bfdtInsert inst x bins) []).map Prod.snd

/-- **BFDT Heuristic Validity (`article.tex:579`)**: `bfdtPack inst` produces valid nonempty
open-end bins that pairwise disjointly cover every item in `Finset.univ`. -/
theorem bfdtPack_valid [Fintype ι] [DecidableEq ι] (inst : OoebppInstance ι) :
    (∀ B ∈ bfdtPack inst, B.Nonempty ∧ IsValidOoebppBin inst B) ∧
    (bfdtPack inst).Pairwise Disjoint ∧ (∀ i : ι, ∃ B ∈ bfdtPack inst, i ∈ B) := by
  classical
  let ord := Finset.univ.toList.mergeSort (fun a b ↦ decide (inst.arrival b ≤ inst.arrival a))
  have hperm : ord.Perm Finset.univ.toList := List.mergeSort_perm _ _
  have hnod : ord.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsort : ord.Pairwise (fun a b ↦ inst.arrival b ≤ inst.arrival a) := by
    dsimp [ord]
    simpa using List.pairwise_mergeSort (le := fun a b ↦ decide (inst.arrival b ≤ inst.arrival a))
      (fun {a b c} h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hfold : ∀ (L : List ι) (bins : List (ι × Finset ι)) (S : Finset ι),
      L.Nodup → L.Pairwise (fun a b ↦ inst.arrival b ≤ inst.arrival a) →
      (∀ x ∈ L, x ∉ S) →
      (∀ b ∈ bins, IsLastInBin inst b.2 b.1 ∧ IsValidOoebppBin inst b.2) →
      (∀ x ∈ L, ∀ b ∈ bins, inst.arrival x ≤ inst.arrival b.1) →
      (bins.Pairwise fun a b ↦ Disjoint a.2 b.2) →
      (∀ b ∈ bins, b.2 ⊆ S) → (∀ j ∈ S, ∃ b ∈ bins, j ∈ b.2) →
      let res := L.foldl (fun acc x ↦ bfdtInsert inst x acc) bins
      (∀ b ∈ res, IsLastInBin inst b.2 b.1 ∧ IsValidOoebppBin inst b.2) ∧
      (res.Pairwise fun a b ↦ Disjoint a.2 b.2) ∧
      (∀ j ∈ S ∪ L.toFinset, ∃ b ∈ res, j ∈ b.2) := by
    intro L; induction L with
    | nil =>
      intro bins S _ _ _ hinv _ hdisj _ hcov
      refine ⟨hinv, hdisj, fun j hj ↦ ?_⟩
      simp only [List.toFinset_nil, Finset.union_empty] at hj; exact hcov j hj
    | cons x xs ih =>
      intro bins S hnodL hsortL hdisjS hinv harr hdisjB hsub hcov
      obtain ⟨hx_xs, hnod_xs⟩ := List.nodup_cons.mp hnodL
      obtain ⟨hx_sort, hsort_xs⟩ := List.pairwise_cons.mp hsortL
      have hstep := bfdtInsert_spec inst x bins S
        (fun b hb ↦ ⟨(hinv b hb).1, (hinv b hb).2, harr x List.mem_cons_self b hb⟩)
        hdisjB hsub hcov (hdisjS x List.mem_cons_self)
      have harr' : ∀ y ∈ xs, ∀ b ∈ bfdtInsert inst x bins, inst.arrival y ≤ inst.arrival b.1 := by
        intro y hy b hb; dsimp [bfdtInsert] at hb
        have hy_le_x : inst.arrival y ≤ inst.arrival x := hx_sort y hy
        cases hm : bfdtMaxScore inst x bins with
        | none =>
          rw [hm] at hb; rcases List.mem_cons.mp hb with hbx | hb'
          · exact hbx ▸ hy_le_x
          · exact harr y (List.mem_cons_of_mem _ hy) b hb'
        | some target =>
          rw [hm] at hb
          have hkeep : ∀ bs : List (ι × Finset ι),
              (∀ c ∈ bs, inst.arrival y ≤ inst.arrival c.1) →
              ∀ c ∈ bfdtInsertTarget inst x target bs, inst.arrival y ≤ inst.arrival c.1 := by
            intro bs; induction bs with
            | nil => intro _ c hc; simp only [bfdtInsertTarget, List.mem_singleton] at hc
                     subst hc; exact hy_le_x
            | cons c cs ihc =>
              intro hcs d hd; simp only [bfdtInsertTarget] at hd; split_ifs at hd
              · rcases List.mem_cons.mp hd with hdc | hd'
                exacts [hdc ▸ hcs c List.mem_cons_self, hcs d (List.mem_cons_of_mem _ hd')]
              · rcases List.mem_cons.mp hd with hdc | hd'
                exacts [hdc ▸ hcs c List.mem_cons_self,
                  ihc (fun e he ↦ hcs e (List.mem_cons_of_mem _ he)) d hd']
          exact hkeep bins (fun c hc ↦ harr y (List.mem_cons_of_mem _ hy) c hc) b hb
      have hrec := ih (bfdtInsert inst x bins) (insert x S) hnod_xs hsort_xs
        (fun y hy hm ↦ (Finset.mem_insert.mp hm).elim (fun e ↦ hx_xs (e ▸ hy))
          (hdisjS y (List.mem_cons_of_mem _ hy)))
        hstep.1 harr' hstep.2.1 hstep.2.2.1 hstep.2.2.2
      refine ⟨hrec.1, hrec.2.1, fun j hj ↦ hrec.2.2 j ?_⟩
      simpa [Finset.insert_union, Finset.union_insert] using hj
  have hres := hfold ord [] ∅ hnod hsort (fun _ _ ↦ Finset.notMem_empty _)
    (fun _ h ↦ by simp at h) (fun _ _ _ h ↦ by simp at h) List.Pairwise.nil
    (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
  change (∀ b ∈ ord.foldl (fun bins x ↦ bfdtInsert inst x bins) [],
      IsLastInBin inst b.2 b.1 ∧ IsValidOoebppBin inst b.2) ∧
    ((ord.foldl (fun bins x ↦ bfdtInsert inst x bins) []).Pairwise fun a b ↦ Disjoint a.2 b.2) ∧
    (∀ j ∈ ∅ ∪ ord.toFinset, ∃ b ∈ ord.foldl (fun bins x ↦ bfdtInsert inst x bins) [],
      j ∈ b.2) at hres
  refine ⟨fun B hB ↦ ?_, ?_, fun i ↦ ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
    exact ⟨⟨b.1, (hres.1 b hb).1.1⟩, (hres.1 b hb).2⟩
  · exact List.pairwise_map.mpr hres.2.1
  · obtain ⟨b, hb, hib⟩ := hres.2.2 i (Finset.mem_union_right _
      (List.mem_toFinset.mpr (hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ i)))))
    exact ⟨b.2, List.mem_map.mpr ⟨b, hb, rfl⟩, hib⟩

/-- Valid binary OOEBPP pattern (`P.count i ≤ 1` and open-end bin condition). -/
def IsValidOoebppPattern [Fintype ι] (inst : OoebppInstance ι) (P : CspPattern ι) : Prop :=
  (∀ i, P.count i ≤ 1) ∧ IsValidOoebppBin inst (Finset.univ.filter fun i ↦ 0 < P.count i)
@[simp] lemma isValidOoebppPattern_iff [Fintype ι] {inst : OoebppInstance ι} {P : CspPattern ι} :
    IsValidOoebppPattern inst P ↔ (∀ i, P.count i ≤ 1) ∧
      IsValidOoebppBin inst (Finset.univ.filter fun i ↦ 0 < P.count i) := Iff.rfl
/-- Subtype of valid OOEBPP patterns. -/
@[expose] def ValidOoebppPattern [Fintype ι] (inst : OoebppInstance ι) : Type _ :=
  {P : CspPattern ι // IsValidOoebppPattern inst P}
@[ext] theorem ValidOoebppPattern.ext [Fintype ι] {inst : OoebppInstance ι}
    {P Q : ValidOoebppPattern inst} (h : P.1 = Q.1) : P = Q := Subtype.ext h
noncomputable scoped instance instFiniteValidOoebppPattern [Fintype ι] (inst : OoebppInstance ι) :
    Finite (ValidOoebppPattern inst) :=
  Finite.of_injective (fun P i ↦ (⟨P.1.count i, Nat.lt_succ_of_le (P.2.1 i)⟩ : Fin 2))
    fun _ _ h ↦ ValidOoebppPattern.ext (CspPattern.ext (funext fun i ↦
      congrArg Fin.val (congr_fun h i)))
/-- Scoped `Fintype` instance on `ValidOoebppPattern inst`. -/
noncomputable scoped instance instFintypeValidOoebppPattern [Fintype ι] (inst : OoebppInstance ι) :
    Fintype (ValidOoebppPattern inst) := Fintype.ofFinite _
/-- Item `i` is the last (overflow) item of OOEBPP pattern `P` (`P ∈ P_i`). -/
def IsLastInPattern [Fintype ι] (inst : OoebppInstance ι) (P : CspPattern ι) (i : ι) : Prop :=
  IsLastInBin inst (Finset.univ.filter fun j ↦ 0 < P.count j) i
lemma isLastInPattern_iff [Fintype ι] {inst : OoebppInstance ι} {P : CspPattern ι} {i : ι} :
    IsLastInPattern inst P i ↔ IsLastInBin inst (Finset.univ.filter fun j ↦ 0 < P.count j) i :=
  Iff.rfl
private lemma count_pos_of_isLastInPattern [Fintype ι] {inst : OoebppInstance ι}
    {P : CspPattern ι} {i : ι} (h : IsLastInPattern inst P i) : 0 < P.count i :=
  (Finset.mem_filter.mp (isLastInBin_iff.mp (isLastInPattern_iff.mp h)).1).2
/-- Last-item usage `σ_i = ∑_{P ∈ P_i} λ_P` (`article.tex:583`). -/
noncomputable def lastItemUsage [Fintype ι] {inst : OoebppInstance ι}
    (lam : ValidOoebppPattern inst → ℝ) (i : ι) : ℝ :=
  let _ := Classical.propDecidable
  ∑ P : ValidOoebppPattern inst, if IsLastInPattern inst P.1 i then lam P else 0

/-- Any binary exact-cover integer solution has integer last-item usage `σ_i ∈ {0, 1}`. -/
theorem ooebpp_lastItem_branch_integrality [Fintype ι] {inst : OoebppInstance ι}
    {x : ValidOoebppPattern inst → ℕ}
    (hexact : ∀ i, ∑ P : ValidOoebppPattern inst, P.1.count i * x P = 1) (i : ι) :
    lastItemUsage (fun P ↦ (x P : ℝ)) i = 0 ∨ lastItemUsage (fun P ↦ (x P : ℝ)) i = 1 := by
  let _ := Classical.propDecidable
  have hle : ∑ P : ValidOoebppPattern inst, (if IsLastInPattern inst P.1 i then x P else 0) ≤ 1 :=
    (Finset.sum_le_sum fun P _ ↦ by
      split_ifs with hL
      · simp [Nat.le_antisymm (P.2.1 i) (count_pos_of_isLastInPattern hL)]
      · exact Nat.zero_le _).trans_eq (hexact i)
  have hnat : lastItemUsage (fun P ↦ (x P : ℝ)) i =
      ((∑ P : ValidOoebppPattern inst, if IsLastInPattern inst P.1 i then x P else 0 : ℕ) : ℝ) := by
    rw [lastItemUsage, Nat.cast_sum]; exact Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> simp
  rw [hnat]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> [left; right] <;> simp [h]

/-- **OOEBPP Hierarchical Branching Invariant (`article.tex:581-583`)**: for fractional binary
exact-cover `λ`, either `∃ i, 0 < σ_i < 1`, or `∀ i, σ_i = 0 ∨ 1 ≤ σ_i` and Ryan-Foster
finds `(i, j)` with `p_i < p_j` and `δ_{ij} ∉ ℤ`. -/
theorem ooebpp_hierarchical_branching_dichotomy [Fintype ι] {inst : OoebppInstance ι}
    {lam : ValidOoebppPattern inst → ℝ} (hnn : ∀ P, 0 ≤ lam P)
    (hnonempty : ∀ P, 0 < lam P → ∃ i, 0 < P.1.count i)
    (hexact : ∀ i, ∑ P : ValidOoebppPattern inst, (P.1.count i : ℝ) * lam P = 1)
    (hfrac : ∃ P : ValidOoebppPattern inst, ¬ ∃ z : ℤ, (z : ℝ) = lam P) :
    (∃ i : ι, 0 < lastItemUsage lam i ∧ lastItemUsage lam i < 1) ∨
      ((∀ i : ι, lastItemUsage lam i = 0 ∨ 1 ≤ lastItemUsage lam i) ∧
        ∃ i j : ι, inst.arrival i < inst.arrival j ∧ ¬ ∃ z : ℤ, (z : ℝ) =
          ∑ P : ValidOoebppPattern inst, (P.1.count i : ℝ) * (P.1.count j : ℝ) * lam P) := by
  classical
  by_cases hσ : ∃ i : ι, 0 < lastItemUsage lam i ∧ lastItemUsage lam i < 1
  · exact Or.inl hσ
  · right
    have hσ_all : ∀ i : ι, lastItemUsage lam i = 0 ∨ 1 ≤ lastItemUsage lam i := fun i ↦ by
      have h0 : 0 ≤ lastItemUsage lam i :=
        Finset.sum_nonneg fun P _ ↦ by split_ifs <;> [exact hnn P; exact le_rfl]
      by_contra hbad; push Not at hbad
      exact hσ ⟨i, lt_of_le_of_ne h0 (Ne.symm hbad.1), hbad.2⟩
    refine ⟨hσ_all, ?_⟩
    let inst' : CspInstance ι := ⟨1 + ∑ i : ι, inst.weight i, inst.weight, fun _ ↦ 1,
      by omega, inst.weight_pos, fun i ↦ by
        have := Finset.single_le_sum (f := inst.weight) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i); omega⟩
    let toCsp : ValidOoebppPattern inst → ValidPattern inst' (ConflictSpec.empty ι) := fun P ↦
      ⟨P.1, isValidPattern_iff.mpr ⟨by
        rw [patternWeight_def]
        exact (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (P.2.1 i)).trans
          (by simp [inst']), P.2.1, fun _ _ _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩⟩
    have hInj : Function.Injective toCsp :=
      fun _ _ h ↦ ValidOoebppPattern.ext (congrArg (fun Q : ValidPattern _ _ ↦ Q.1) h)
    let lam' : ValidPattern inst' (ConflictSpec.empty ι) → ℝ := fun Q ↦
      if h : ∃ P : ValidOoebppPattern inst, toCsp P = Q then lam (Classical.choose h) else 0
    have hlam'_eq : ∀ P : ValidOoebppPattern inst, lam' (toCsp P) = lam P := fun P ↦ by
      have hex : ∃ P' : ValidOoebppPattern inst, toCsp P' = toCsp P := ⟨P, rfl⟩
      simp only [lam', hex, ↓reduceDIte]; rw [hInj (Classical.choose_spec hex)]
    have hsum_eq : ∀ f : CspPattern ι → ℝ,
        ∑ Q : ValidPattern inst' (ConflictSpec.empty ι), f Q.1 * lam' Q =
          ∑ P : ValidOoebppPattern inst, f P.1 * lam P := fun f ↦ by
      have h0 : ∀ Q ∈ (Finset.univ : Finset (ValidPattern inst' (ConflictSpec.empty ι))),
          Q ∉ Finset.univ.image toCsp → f Q.1 * lam' Q = 0 := fun Q _ hQ ↦ by
        have hnex : ¬ ∃ P, toCsp P = Q :=
          fun ⟨P, hP⟩ ↦ hQ (Finset.mem_image.mpr ⟨P, Finset.mem_univ _, hP⟩)
        simp [lam', hnex]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image toCsp)) h0,
        Finset.sum_image (fun a _ b _ hab ↦ hInj hab)]
      exact Finset.sum_congr rfl fun P _ ↦ by rw [hlam'_eq P]
    obtain ⟨i, j, hij_frac⟩ := exists_nonInt_affinity_of_binary_fractional
      (inst := inst') (C := ConflictSpec.empty ι) (lam := lam') (fun _ ↦ rfl)
      (fun Q ↦ by dsimp only [lam']; split_ifs <;> [exact hnn _; exact le_rfl])
      (fun Q hQ ↦ by
        dsimp only [lam'] at hQ; split_ifs at hQ with h
        · exact (Classical.choose_spec h) ▸ hnonempty _ hQ
        · exact absurd hQ (lt_irrefl 0))
      (fun i ↦ by rw [hsum_eq (fun P ↦ (P.count i : ℝ))]; exact hexact i)
      (let ⟨P₀, hP₀⟩ := hfrac; ⟨toCsp P₀, fun ⟨z, hz⟩ ↦ hP₀ ⟨z, hz.trans (hlam'_eq P₀)⟩⟩)
    have hne : i ≠ j := by
      rintro rfl; apply hij_frac; refine ⟨0, ?_⟩; rw [affinity_self, Int.cast_zero]; symm
      refine Finset.sum_eq_zero fun Q _ ↦ ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((isValidPattern_iff.mp Q.2).2.1 i) with h | h <;>
        simp [h]
    have haff_eq : affinity lam' i j =
        ∑ P : ValidOoebppPattern inst, (P.1.count i : ℝ) * (P.1.count j : ℝ) * lam P := by
      rw [affinity_ne lam' hne, ← hsum_eq (fun P ↦ (P.count i : ℝ) * (P.count j : ℝ))]
    rw [haff_eq] at hij_frac
    rcases lt_or_gt_of_ne (fun heq ↦ hne (inst.arrival_inj heq)) with hlt | hgt
    · exact ⟨i, j, hlt, hij_frac⟩
    · exact ⟨j, i, hgt, fun h ↦ hij_frac (by simpa [mul_comm (_ : ℝ) _] using h)⟩

/-- Unconditional non-degenerate `Fin 3` joint witness (`W = 5`, `w = [2, 2, 2]`,
`p = [0, 1, 2]`) realizing `SuperitemTree.IsOrdered`, `ooebpp_bin_valid_iff_residual`,
`bfdtPack_valid`, an integer exact-cover `x` (`1` on `{0, 1}` and `{2}`) for
`ooebpp_lastItem_branch_integrality`, and a fractional exact-cover `lam` (`1/2` on `{0, 1}`,
`{0, 2}`, `{1, 2}`) jointly witnessing every hypothesis of
`ooebpp_hierarchical_branching_dichotomy` (with `σ_1 = 1 / 2 ∈ (0, 1)`). -/
theorem ooebpp_joint_witness :
    ∃ (inst : OoebppInstance (Fin 3))
      (t : SuperitemTree (Fin 3)) (S_prev : Finset (Fin 3))
      (x : ValidOoebppPattern inst → ℕ) (lam : ValidOoebppPattern inst → ℝ),
      inst.capacity = 5 ∧ inst.weight = ![2, 2, 2] ∧ inst.arrival = (fun i ↦ i.val) ∧
      t = .merge (.leaf 1) (.leaf 2) ∧ S_prev = {0} ∧
      t.IsOrdered inst.arrival ∧ t.toList.Nodup ∧ Disjoint S_prev t.toList.toFinset ∧
      (∀ j ∈ S_prev, inst.arrival j < (t.eval inst.weight inst.arrival).arrival) ∧
      IsValidOoebppBin inst (S_prev ∪ t.toList.toFinset) ∧
      (∑ j ∈ S_prev, inst.weight j) + (t.eval inst.weight inst.arrival).reqCap ≤
        inst.capacity ∧
      (∀ B ∈ bfdtPack inst, B.Nonempty ∧ IsValidOoebppBin inst B) ∧
      (bfdtPack inst).Pairwise Disjoint ∧
      (∀ i : Fin 3, ∃ B ∈ bfdtPack inst, i ∈ B) ∧
      (∃ P01 P2 : ValidOoebppPattern inst,
        P01.1.count = ![1, 1, 0] ∧ P2.1.count = ![0, 0, 1] ∧
        x P01 = 1 ∧ x P2 = 1 ∧ ∀ P, P ≠ P01 → P ≠ P2 → x P = 0) ∧
      (∀ i, ∑ P : ValidOoebppPattern inst, P.1.count i * x P = 1) ∧
      (∀ i, lastItemUsage (fun P ↦ (x P : ℝ)) i = 0 ∨
        lastItemUsage (fun P ↦ (x P : ℝ)) i = 1) ∧
      (∃ P01 P02 P12 : ValidOoebppPattern inst,
        P01.1.count = ![1, 1, 0] ∧ P02.1.count = ![1, 0, 1] ∧ P12.1.count = ![0, 1, 1] ∧
        lam P01 = 1 / 2 ∧ lam P02 = 1 / 2 ∧ lam P12 = 1 / 2 ∧
        ∀ P, P ≠ P01 → P ≠ P02 → P ≠ P12 → lam P = 0) ∧
      (∀ P, 0 ≤ lam P) ∧
      (∀ P, 0 < lam P → ∃ i, 0 < P.1.count i) ∧
      (∀ i, ∑ P : ValidOoebppPattern inst, (P.1.count i : ℝ) * lam P = 1) ∧
      (∃ P : ValidOoebppPattern inst, ¬ ∃ z : ℤ, (z : ℝ) = lam P) ∧
      (∃ i : Fin 3, 0 < lastItemUsage lam i ∧ lastItemUsage lam i < 1) := by
  classical
  let inst : OoebppInstance (Fin 3) :=
    { capacity := 5
      weight := ![2, 2, 2]
      arrival := fun i ↦ i.val
      cap_pos := by decide
      weight_pos := fun i ↦ by fin_cases i <;> decide
      arrival_inj := fun _ _ h ↦ Fin.ext h }
  let t : SuperitemTree (Fin 3) := .merge (.leaf 1) (.leaf 2)
  let S_prev : Finset (Fin 3) := {0}
  have ht_ord : t.IsOrdered inst.arrival := by simp [t, inst]
  have ht_nod : t.toList.Nodup := by simp [t]
  have hdisj : Disjoint S_prev t.toList.toFinset := by
    simp [S_prev, t, Finset.disjoint_singleton_left]
  have hprev : ∀ j ∈ S_prev, inst.arrival j < (t.eval inst.weight inst.arrival).arrival := by
    intro j hj
    simp only [S_prev, Finset.mem_singleton] at hj
    subst hj
    simp [t, inst]
  have hcap : (∑ j ∈ S_prev, inst.weight j) + (t.eval inst.weight inst.arrival).reqCap ≤
      inst.capacity := by
    simp [S_prev, t, inst]
  have hbin_t : IsValidOoebppBin inst (S_prev ∪ t.toList.toFinset) :=
    (ooebpp_bin_valid_iff_residual ht_ord ht_nod hdisj hprev).mpr hcap
  have hbfdt := bfdtPack_valid inst
  have hbin_valid : ∀ B : Finset (Fin 3), IsValidOoebppBin inst B := fun B ↦ by
    by_cases hB : B.Nonempty
    · refine Or.inr ⟨B.max' hB, isLastInBin_iff.mpr ⟨B.max'_mem hB, fun j hj ↦ ?_⟩, ?_⟩
      · exact Finset.le_max' B j hj
      · have hw2 : ∀ k : Fin 3, inst.weight k = 2 := fun k ↦ by fin_cases k <;> rfl
        have hsum : ∑ j ∈ B, inst.weight j = B.card * 2 := by
          calc ∑ j ∈ B, inst.weight j = ∑ _j ∈ B, 2 :=
                Finset.sum_congr rfl fun j _ ↦ hw2 j
            _ = B.card * 2 := Finset.sum_const _
        have hcard : B.card ≤ 3 := (Finset.card_le_univ B).trans_eq (Fintype.card_fin 3)
        rw [hsum, hw2 (B.max' hB)]; dsimp [inst]; omega
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hB)
  let P01 : ValidOoebppPattern inst :=
    ⟨⟨![1, 1, 0]⟩, ⟨fun i ↦ by fin_cases i <;> decide, hbin_valid _⟩⟩
  let P02 : ValidOoebppPattern inst :=
    ⟨⟨![1, 0, 1]⟩, ⟨fun i ↦ by fin_cases i <;> decide, hbin_valid _⟩⟩
  let P12 : ValidOoebppPattern inst :=
    ⟨⟨![0, 1, 1]⟩, ⟨fun i ↦ by fin_cases i <;> decide, hbin_valid _⟩⟩
  let P2 : ValidOoebppPattern inst :=
    ⟨⟨![0, 0, 1]⟩, ⟨fun i ↦ by fin_cases i <;> decide, hbin_valid _⟩⟩
  have h01_02 : P01 ≠ P02 := fun h ↦ by
    have := congrArg (fun P : ValidOoebppPattern inst ↦ P.1.count 1) h
    simp [P01, P02] at this
  have h01_12 : P01 ≠ P12 := fun h ↦ by
    have := congrArg (fun P : ValidOoebppPattern inst ↦ P.1.count 0) h
    simp [P01, P12] at this
  have h02_12 : P02 ≠ P12 := fun h ↦ by
    have := congrArg (fun P : ValidOoebppPattern inst ↦ P.1.count 0) h
    simp [P02, P12] at this
  have h01_2 : P01 ≠ P2 := fun h ↦ by
    have := congrArg (fun P : ValidOoebppPattern inst ↦ P.1.count 0) h
    simp [P01, P2] at this
  let x : ValidOoebppPattern inst → ℕ :=
    fun P ↦ if P = P01 then 1 else if P = P2 then 1 else 0
  have hexact_x : ∀ i, ∑ P : ValidOoebppPattern inst, P.1.count i * x P = 1 := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P01)]
    have hmem2 : P2 ∈ Finset.univ.erase P01 := Finset.mem_erase.mpr ⟨h01_2.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ P ∈ (Finset.univ.erase P01).erase P2, P.1.count i * x P = 0 :=
      Finset.sum_eq_zero fun P hP ↦ by
        have hp2 : P ≠ P2 := (Finset.mem_erase.mp hP).1
        have hp01 : P ≠ P01 := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).1
        simp [x, hp01, hp2]
    rw [hrest, add_zero]
    simp only [x, ↓reduceIte, h01_2.symm]
    fin_cases i <;> simp [P01, P2]
  have hx_int : ∀ i, lastItemUsage (fun P ↦ (x P : ℝ)) i = 0 ∨
      lastItemUsage (fun P ↦ (x P : ℝ)) i = 1 :=
    ooebpp_lastItem_branch_integrality hexact_x
  let lam : ValidOoebppPattern inst → ℝ :=
    fun P ↦ if P = P01 ∨ P = P02 ∨ P = P12 then (1 / 2 : ℝ) else 0
  have hnn : ∀ P, 0 ≤ lam P := fun P ↦ by dsimp [lam]; split_ifs <;> norm_num
  have hnonempty : ∀ P, 0 < lam P → ∃ i, 0 < P.1.count i := fun P hP ↦ by
    dsimp [lam] at hP; split_ifs at hP with h
    · rcases h with rfl | rfl | rfl
      · exact ⟨0, by simp [P01]⟩
      · exact ⟨0, by simp [P02]⟩
      · exact ⟨1, by simp [P12]⟩
    · exact absurd hP (lt_irrefl 0)
  have hexact_lam : ∀ i, ∑ P : ValidOoebppPattern inst, (P.1.count i : ℝ) * lam P = 1 :=
    fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P01)]
      have hm02 : P02 ∈ Finset.univ.erase P01 :=
        Finset.mem_erase.mpr ⟨h01_02.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hm02]
      have hm12 : P12 ∈ (Finset.univ.erase P01).erase P02 :=
        Finset.mem_erase.mpr ⟨h02_12.symm, Finset.mem_erase.mpr ⟨h01_12.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hm12]
      have hrest :
          ∑ P ∈ ((Finset.univ.erase P01).erase P02).erase P12, (P.1.count i : ℝ) * lam P = 0 :=
        Finset.sum_eq_zero fun P hP ↦ by
          have hp12 : P ≠ P12 := (Finset.mem_erase.mp hP).1
          have hp02 : P ≠ P02 := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).1
          have hp01 : P ≠ P01 :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).2).1
          simp [lam, hp01, hp02, hp12]
      rw [hrest, add_zero]
      have hlam01 : lam P01 = 1 / 2 := by simp [lam]
      have hlam02 : lam P02 = 1 / 2 := by simp [lam]
      have hlam12 : lam P12 = 1 / 2 := by simp [lam]
      rw [hlam01, hlam02, hlam12]
      fin_cases i <;> simp [P01, P02, P12] <;> norm_num
  have hfrac : ∃ P : ValidOoebppPattern inst, ¬ ∃ z : ℤ, (z : ℝ) = lam P := ⟨P01, by
    rintro ⟨z, hz⟩
    have hlam01 : lam P01 = 1 / 2 := by simp [lam]
    rw [hlam01] at hz
    have h2 : (2 : ℝ) * (z : ℝ) = 1 := by linarith
    have h2z : 2 * z = 1 := by exact_mod_cast h2
    omega⟩
  have hlast1 : IsLastInPattern inst P01.1 1 := by
    rw [isLastInPattern_iff, isLastInBin_iff]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [P01]⟩, fun j hj ↦ ?_⟩
    have hjc := (Finset.mem_filter.mp hj).2
    fin_cases j <;> simp [P01] at hjc <;> simp [inst]
  have hlast02 : ¬ IsLastInPattern inst P02.1 1 := fun h ↦ by
    have := count_pos_of_isLastInPattern h
    simp [P02] at this
  have hlast12 : ¬ IsLastInPattern inst P12.1 1 := fun h ↦ by
    have h2 := (isLastInBin_iff.mp (isLastInPattern_iff.mp h)).2 2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [P12]⟩)
    simp [inst] at h2
  have hσ1 : lastItemUsage lam 1 = 1 / 2 := by
    rw [lastItemUsage, ← Finset.add_sum_erase _ _ (Finset.mem_univ P01)]
    have hm02 : P02 ∈ Finset.univ.erase P01 :=
      Finset.mem_erase.mpr ⟨h01_02.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm02]
    have hm12 : P12 ∈ (Finset.univ.erase P01).erase P02 :=
      Finset.mem_erase.mpr ⟨h02_12.symm, Finset.mem_erase.mpr ⟨h01_12.symm, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hm12]
    have hrest : ∑ P ∈ ((Finset.univ.erase P01).erase P02).erase P12,
        (if IsLastInPattern inst P.1 1 then lam P else 0) = 0 :=
      Finset.sum_eq_zero fun P hP ↦ by
        have hp12 : P ≠ P12 := (Finset.mem_erase.mp hP).1
        have hp02 : P ≠ P02 := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).1
        have hp01 : P ≠ P01 :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).2).1
        simp [lam, hp01, hp02, hp12]
    rw [hrest, add_zero]
    simp [hlast1, hlast02, hlast12, lam]
  refine ⟨inst, t, S_prev, x, lam, rfl, rfl, rfl, rfl, rfl, ht_ord, ht_nod, hdisj, hprev,
    hbin_t, hcap, hbfdt.1, hbfdt.2.1, hbfdt.2.2,
    ⟨P01, P2, rfl, rfl, by simp [x], by simp [x, h01_2.symm], fun P h1 h2 ↦ by simp [x, h1, h2]⟩,
    hexact_x, hx_int,
    ⟨P01, P02, P12, rfl, rfl, rfl, by simp [lam], by simp [lam], by simp [lam],
      fun P h1 h2 h3 ↦ by simp [lam, h1, h2, h3]⟩,
    hnn, hnonempty, hexact_lam, hfrac, ⟨1, hσ1 ▸ by norm_num, hσ1 ▸ by norm_num⟩⟩

end OOEBPP
end Papers.arxiv_2308_03595
