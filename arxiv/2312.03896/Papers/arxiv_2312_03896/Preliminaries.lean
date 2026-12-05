

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunny Atalig, Marek Chrobak, "A Tight
   Threshold Bound for Search Trees with 2-way Comparisons", arXiv:2312.03896,
   https://arxiv.org/abs/2312.03896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ComparisonSearchTree.Basic
public import PaperLib.Combinatorics.SimpleGraph.ComparisonSearchTree.Irreducible
public import PaperLib.Combinatorics.SimpleGraph.ComparisonSearchTree.SideWeight
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Preliminaries for the 3/7 Root Comparison Threshold Bound

Paper-specific preliminaries supporting the formalization of Sunny Atalig and Marek Chrobak,
*A Tight Threshold Bound for Search Trees with 2-way Comparisons* (`arXiv:2312.03896v1`), building
on the 2-way comparison search tree library in
`PaperLib.Combinatorics.SimpleGraph.ComparisonSearchTree`.

## Main declarations

- `Papers.arxiv_2312_03896.exampleTree`, `Papers.arxiv_2312_03896.exampleWeights`,
  `Papers.arxiv_2312_03896.exampleTree_isIrreducibleOn`,
  `Papers.arxiv_2312_03896.exampleTree_isSearchTreeOn`,
  `Papers.arxiv_2312_03896.exampleTree_cost_eq`: concrete 8-key example tree and cost calculation
  (`127`).
- `Papers.arxiv_2312_03896.doubleOutcome1_isSearchTreeOn_iff`,
  `Papers.arxiv_2312_03896.doubleOutcome1_isSearchTreeOn_of_isIrreducibleOn`,
  `Papers.arxiv_2312_03896.doubleOutcome2_isSearchTreeOn_iff`,
  `Papers.arxiv_2312_03896.doubleOutcome2_isSearchTreeOn_of_isIrreducibleOn`: validity of the two
  double-outcome rotations involving an unspecified comparison node `mkNode kind b Y Z`.
- `Papers.arxiv_2312_03896.weight_eq_add_erase_mem`,
  `Papers.arxiv_2312_03896.weight_union_of_disjoint`,
  `Papers.arxiv_2312_03896.weight_filter_add_filter_not`,
  `Papers.arxiv_2312_03896.cost_filter_add_filter_not`,
  `Papers.arxiv_2312_03896.cost_filter_lt_add_ge`,
  `Papers.arxiv_2312_03896.cost_eqGeKeys_add_neLtKeys`,
  `Papers.arxiv_2312_03896.cost_union_of_disjoint`,
  `Papers.arxiv_2312_03896.cost_erase_add`, `Papers.arxiv_2312_03896.cost_eq_add_erase_mem`:
  partition and fracturing cost invariance lemmas.
- `Papers.arxiv_2312_03896.exists_eqNode_of_ltNode_card_left_eq_one`,
  `Papers.arxiv_2312_03896.exists_eqNode_of_ltNode_card_right_eq_one`,
  `Papers.arxiv_2312_03896.exists_mkNode_nonleaf_neLt_of_three_le`: singleton-branch replacement of
  a less-than comparison by an equal-to test, and structural reduction ensuring a non-leaf
  `≠ / <` second child on normalized trees of size at least `3`.

## Source correspondence

- Section 1, Figure 1: `Papers.arxiv_2312_03896.exampleTree`,
  `Papers.arxiv_2312_03896.exampleWeights`, `Papers.arxiv_2312_03896.exampleTree_isIrreducibleOn`,
  `Papers.arxiv_2312_03896.exampleTree_isSearchTreeOn`,
  `Papers.arxiv_2312_03896.exampleTree_cost_eq`.
- Section 2, Figure 3 (3a–3b): `Papers.arxiv_2312_03896.doubleOutcome1_isSearchTreeOn_iff`,
  `Papers.arxiv_2312_03896.doubleOutcome1_isSearchTreeOn_of_isIrreducibleOn`,
  `Papers.arxiv_2312_03896.doubleOutcome2_isSearchTreeOn_iff`,
  `Papers.arxiv_2312_03896.doubleOutcome2_isSearchTreeOn_of_isIrreducibleOn`.
- Section 3 (fracturing and structural reductions):
  `Papers.arxiv_2312_03896.cost_filter_lt_add_ge`,
  `Papers.arxiv_2312_03896.exists_eqNode_of_ltNode_card_left_eq_one`,
  `Papers.arxiv_2312_03896.exists_eqNode_of_ltNode_card_right_eq_one`,
  `Papers.arxiv_2312_03896.exists_mkNode_nonleaf_neLt_of_three_le`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03896

open PaperLib
open PaperLib.TwoWaySearchTree

section ExampleTree

/-- Concrete eight-key 2-way comparison search tree handling natural-number keys `1, ..., 8`. -/
def exampleTree : TwoWaySearchTree ℕ :=
  .ltNode 6
    (.eqNode 1 (.leaf 1)
      (.ltNode 4
        (.eqNode 3 (.leaf 3) (.leaf 2))
        (.eqNode 4 (.leaf 4) (.leaf 5))))
    (.eqNode 6 (.leaf 6)
      (.eqNode 7 (.leaf 7) (.leaf 8)))

lemma exampleTree_def :
    exampleTree =
      .ltNode 6
        (.eqNode 1 (.leaf 1)
          (.ltNode 4
            (.eqNode 3 (.leaf 3) (.leaf 2))
            (.eqNode 4 (.leaf 4) (.leaf 5))))
        (.eqNode 6 (.leaf 6)
          (.eqNode 7 (.leaf 7) (.leaf 8))) := rfl

/-- Key weights for the eight-key example tree: `1 ↦ 8, 2 ↦ 3, 3 ↦ 4, 4 ↦ 3, 5 ↦ 2, 6 ↦ 9,
7 ↦ 8, 8 ↦ 7`, and `0` elsewhere. -/
noncomputable def exampleWeights : ℕ → ℝ
  | 1 => 8
  | 2 => 3
  | 3 => 4
  | 4 => 3
  | 5 => 2
  | 6 => 9
  | 7 => 8
  | 8 => 7
  | _ => 0

lemma exampleWeights_def (k : ℕ) :
    exampleWeights k =
      match k with
      | 1 => 8
      | 2 => 3
      | 3 => 4
      | 4 => 3
      | 5 => 2
      | 6 => 9
      | 7 => 8
      | 8 => 7
      | _ => 0 := by
  cases k <;> rfl

/-- The eight-key example tree is irreducible on `Finset.Icc 1 8`. -/
theorem exampleTree_isIrreducibleOn : exampleTree.IsIrreducibleOn (Finset.Icc 1 8) := by
  rw [exampleTree_def, isIrreducibleOn_ltNode_iff]
  have hL : (Finset.Icc 1 8).filter (· < 6) = {1, 2, 3, 4, 5} := by decide
  have hR : (Finset.Icc 1 8).filter (6 ≤ ·) = {6, 7, 8} := by decide
  have hL1 : ({1, 2, 3, 4, 5} : Finset ℕ).erase 1 = {2, 3, 4, 5} := by decide
  have hL2 : ({2, 3, 4, 5} : Finset ℕ).filter (· < 4) = {2, 3} := by decide
  have hL3 : ({2, 3, 4, 5} : Finset ℕ).filter (4 ≤ ·) = {4, 5} := by decide
  have hL4 : ({2, 3} : Finset ℕ).erase 3 = {2} := by decide
  have hL5 : ({4, 5} : Finset ℕ).erase 4 = {5} := by decide
  have hR1 : ({6, 7, 8} : Finset ℕ).erase 6 = {7, 8} := by decide
  have hR2 : ({7, 8} : Finset ℕ).erase 7 = {8} := by decide
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [hL, isIrreducibleOn_eqNode_iff, hL1]
    refine ⟨by decide, by decide, (by simp only [isIrreducibleOn_leaf]), ?_⟩
    rw [isIrreducibleOn_ltNode_iff, hL2, hL3]
    refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [isIrreducibleOn_eqNode_iff, hL4]
      exact ⟨by decide, by decide, (by simp only [isIrreducibleOn_leaf]),
        (by simp only [isIrreducibleOn_leaf])⟩
    · rw [isIrreducibleOn_eqNode_iff, hL5]
      exact ⟨by decide, by decide, (by simp only [isIrreducibleOn_leaf]),
        (by simp only [isIrreducibleOn_leaf])⟩
  · rw [hR, isIrreducibleOn_eqNode_iff, hR1]
    refine ⟨by decide, by decide, (by simp only [isIrreducibleOn_leaf]), ?_⟩
    rw [isIrreducibleOn_eqNode_iff, hR2]
    exact ⟨by decide, by decide, (by simp only [isIrreducibleOn_leaf]),
      (by simp only [isIrreducibleOn_leaf])⟩

/-- The eight-key example tree is a valid 2-way comparison search tree on `Finset.Icc 1 8`. -/
theorem exampleTree_isSearchTreeOn : exampleTree.IsSearchTreeOn (Finset.Icc 1 8) :=
  exampleTree_isIrreducibleOn.isSearchTreeOn

/-- The weighted search cost of `exampleTree` under `exampleWeights` on `Finset.Icc 1 8` is
`127`. -/
theorem exampleTree_cost_eq : exampleTree.cost exampleWeights (Finset.Icc 1 8) = 127 := by
  have hIcc : Finset.Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide
  rw [cost_def, hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    exampleTree_def, depthOf_ltNode, depthOf_eqNode, depthOf_leaf, exampleWeights_def]
  norm_num

end ExampleTree

section DoubleOutcomeRotations
variable {α : Type*} [LinearOrder α]

private theorem doubleOutcome1_search_eq (a b : α) (kind : TestKind)
    (X Y Z : TwoWaySearchTree α) (s : Finset α) {q : α} (hqs : q ∈ s)
    (hab : q ∈ eqGeKeys kind b s → a ≤ q) :
    (TwoWaySearchTree.ltNode a X (mkNode kind b Y Z)).search q =
      (mkNode kind b Y (TwoWaySearchTree.ltNode a X Z)).search q := by
  rw [search_ltNode, search_mkNode, search_mkNode]
  cases kind
  · dsimp only
    by_cases hqb : q = b
    · have hmem : q ∈ eqGeKeys .eq b s := mem_eqGeKeys.mpr ⟨hqs, hqb⟩
      have haq : ¬ q < a := not_lt_of_ge (hab hmem)
      rw [ite_eq_right haq, ite_eq_left hqb, ite_eq_left hqb]
    · rw [ite_eq_right hqb, ite_eq_right hqb, search_ltNode]
  · dsimp only
    by_cases hqb : q < b
    · rw [ite_eq_left hqb, ite_eq_left hqb, search_ltNode]
    · have hmem : q ∈ eqGeKeys .lt b s := mem_eqGeKeys.mpr ⟨hqs, le_of_not_gt hqb⟩
      have haq : ¬ q < a := not_lt_of_ge (hab hmem)
      rw [ite_eq_right haq, ite_eq_right hqb, ite_eq_right hqb]

/-- First double-outcome rotation validity equivalence: rotating an unspecified comparison
`mkNode kind b Y Z` above a parent less-than test `ltNode a` preserves `IsSearchTreeOn s`
whenever every key of `s` routed to `Y` satisfies `a ≤ q`. -/
theorem doubleOutcome1_isSearchTreeOn_iff (a b : α) (kind : TestKind)
    (X Y Z : TwoWaySearchTree α) (s : Finset α)
    (hab : ∀ q ∈ s, q ∈ eqGeKeys kind b s → a ≤ q) :
    (TwoWaySearchTree.ltNode a X (mkNode kind b Y Z)).IsSearchTreeOn s ↔
      (mkNode kind b Y (TwoWaySearchTree.ltNode a X Z)).IsSearchTreeOn s := by
  simp only [isSearchTreeOn_iff]
  refine ⟨fun h q hqs ↦ ?_, fun h q hqs ↦ ?_⟩
  · rw [← doubleOutcome1_search_eq a b kind X Y Z s hqs (hab q hqs)]
    exact h q hqs
  · rw [doubleOutcome1_search_eq a b kind X Y Z s hqs (hab q hqs)]
    exact h q hqs

/-- The first double-outcome rotation produces a valid search tree on `s` whenever the original
tree `ltNode a X (mkNode kind b Y Z)` is irreducible on `s`. -/
theorem doubleOutcome1_isSearchTreeOn_of_isIrreducibleOn {a b : α} {kind : TestKind}
    {X Y Z : TwoWaySearchTree α} {s : Finset α}
    (hT : (TwoWaySearchTree.ltNode a X (mkNode kind b Y Z)).IsIrreducibleOn s) :
    (mkNode kind b Y (TwoWaySearchTree.ltNode a X Z)).IsSearchTreeOn s := by
  obtain ⟨-, -, -, hR_irr⟩ := isIrreducibleOn_ltNode_iff.mp hT
  obtain ⟨h_eqGe, h_neLt, -, -⟩ := isIrreducibleOn_mkNode_iff.mp hR_irr
  have hab : ∀ q ∈ s, q ∈ eqGeKeys kind b s → a ≤ q := by
    intro q _ hq
    rw [mem_eqGeKeys] at hq
    cases kind
    · obtain ⟨x, hx⟩ := h_eqGe
      rw [mem_eqGeKeys] at hx
      obtain ⟨hx_ge, hxb⟩ := hx
      have ha_le : a ≤ x := (Finset.mem_filter.mp hx_ge).2
      rw [hq.2, ← hxb]
      exact ha_le
    · obtain ⟨x, hx⟩ := h_neLt
      rw [mem_neLtKeys] at hx
      obtain ⟨hx_ge, hxb⟩ := hx
      have hax : a ≤ x := (Finset.mem_filter.mp hx_ge).2
      exact le_trans hax (le_trans (le_of_lt hxb) hq.2)
  exact (doubleOutcome1_isSearchTreeOn_iff a b kind X Y Z s hab).mp hT.isSearchTreeOn

private theorem doubleOutcome2_search_eq (a b : α) (kind : TestKind)
    (X Y Z : TwoWaySearchTree α) (s : Finset α) {q : α} (hqs : q ∈ s)
    (hab : q ∈ eqGeKeys kind b s → q ≠ a) :
    (TwoWaySearchTree.eqNode a X (mkNode kind b Y Z)).search q =
      (mkNode kind b Y (TwoWaySearchTree.eqNode a X Z)).search q := by
  rw [search_eqNode, search_mkNode, search_mkNode]
  cases kind
  · dsimp only
    by_cases hqb : q = b
    · have hmem : q ∈ eqGeKeys .eq b s := mem_eqGeKeys.mpr ⟨hqs, hqb⟩
      have hqa : q ≠ a := hab hmem
      rw [ite_eq_right hqa, ite_eq_left hqb, ite_eq_left hqb]
    · rw [ite_eq_right hqb, ite_eq_right hqb, search_eqNode]
  · dsimp only
    by_cases hqb : q < b
    · rw [ite_eq_left hqb, ite_eq_left hqb, search_eqNode]
    · have hmem : q ∈ eqGeKeys .lt b s := mem_eqGeKeys.mpr ⟨hqs, le_of_not_gt hqb⟩
      have hqa : q ≠ a := hab hmem
      rw [ite_eq_right hqa, ite_eq_right hqb, ite_eq_right hqb]

/-- Second double-outcome rotation validity equivalence: rotating an unspecified comparison
`mkNode kind b Y Z` above a parent equal-to test `eqNode a` preserves `IsSearchTreeOn s`
whenever every key of `s` routed to `Y` satisfies `q ≠ a`. -/
theorem doubleOutcome2_isSearchTreeOn_iff (a b : α) (kind : TestKind)
    (X Y Z : TwoWaySearchTree α) (s : Finset α)
    (hab : ∀ q ∈ s, q ∈ eqGeKeys kind b s → q ≠ a) :
    (TwoWaySearchTree.eqNode a X (mkNode kind b Y Z)).IsSearchTreeOn s ↔
      (mkNode kind b Y (TwoWaySearchTree.eqNode a X Z)).IsSearchTreeOn s := by
  simp only [isSearchTreeOn_iff]
  refine ⟨fun h q hqs ↦ ?_, fun h q hqs ↦ ?_⟩
  · rw [← doubleOutcome2_search_eq a b kind X Y Z s hqs (hab q hqs)]
    exact h q hqs
  · rw [doubleOutcome2_search_eq a b kind X Y Z s hqs (hab q hqs)]
    exact h q hqs

/-- The second double-outcome rotation produces a valid search tree on `s` whenever the original
tree `eqNode a X (mkNode kind b Y Z)` is irreducible on `s` and either `a < b` or `kind = .eq`. -/
theorem doubleOutcome2_isSearchTreeOn_of_isIrreducibleOn {a b : α} {kind : TestKind}
    {X Y Z : TwoWaySearchTree α} {s : Finset α}
    (hT : (TwoWaySearchTree.eqNode a X (mkNode kind b Y Z)).IsIrreducibleOn s)
    (hcond : a < b ∨ kind = .eq) :
    (mkNode kind b Y (TwoWaySearchTree.eqNode a X Z)).IsSearchTreeOn s := by
  obtain ⟨-, -, -, hR_irr⟩ := isIrreducibleOn_eqNode_iff.mp hT
  obtain ⟨h_eqGe, -, -, -⟩ := isIrreducibleOn_mkNode_iff.mp hR_irr
  have hab : ∀ q ∈ s, q ∈ eqGeKeys kind b s → q ≠ a := by
    intro q _ hq
    rw [mem_eqGeKeys] at hq
    cases kind
    · obtain ⟨x, hx⟩ := h_eqGe
      rw [mem_eqGeKeys] at hx
      obtain ⟨hx_er, hxb⟩ := hx
      have hxa : x ≠ a := (Finset.mem_erase.mp hx_er).1
      rw [hq.2, ← hxb]
      exact hxa
    · rcases hcond with hlt | h_eq
      · exact ne_of_gt (lt_of_lt_of_le hlt hq.2)
      · cases h_eq
  exact (doubleOutcome2_isSearchTreeOn_iff a b kind X Y Z s hab).mp hT.isSearchTreeOn

end DoubleOutcomeRotations

section FracturingAndPartitions

/-- Weight decomposition splitting off a member `k ∈ s` on the left. -/
theorem weight_eq_add_erase_mem {α : Type*} [DecidableEq α] {w : α → ℝ} {s : Finset α}
    {k : α} (hk : k ∈ s) :
    weight w s = w k + weight w (s.erase k) := by
  rw [← weight_erase_add hk, add_comm]

/-- Weight additivity over disjoint key sets. -/
theorem weight_union_of_disjoint {α : Type*} [DecidableEq α] (w : α → ℝ) {s₁ s₂ : Finset α}
    (hd : Disjoint s₁ s₂) :
    weight w (s₁ ∪ s₂) = weight w s₁ + weight w s₂ := by
  rw [weight_def, weight_def, weight_def, Finset.sum_union hd]

/-- Weight additivity across an arbitrary predicate partition `p` and `¬ p`. -/
theorem weight_filter_add_filter_not {α : Type*} (w : α → ℝ) (p : α → Prop)
    [DecidablePred p] (s : Finset α) :
    weight w (s.filter p) + weight w (s.filter (fun q ↦ ¬ p q)) = weight w s := by
  rw [weight_def, weight_def, weight_def, Finset.sum_filter_add_sum_filter_not]

variable {α : Type*} [LinearOrder α]

/-- Fracturing cost invariance over an arbitrary predicate partition `p` and `¬ p`. -/
theorem cost_filter_add_filter_not (T : TwoWaySearchTree α) (w : α → ℝ) (p : α → Prop)
    [DecidablePred p] (s : Finset α) :
    T.cost w (s.filter p) + T.cost w (s.filter (fun q ↦ ¬ p q)) = T.cost w s := by
  rw [cost_def, cost_def, cost_def, Finset.sum_filter_add_sum_filter_not]

/-- Fracturing cost invariance across a threshold cut `k`: the sum of the costs of `T` on the
`< k` and `k ≤ ·` parts of `s` equals the cost of `T` on `s`. -/
theorem cost_filter_lt_add_ge (T : TwoWaySearchTree α) (w : α → ℝ) (k : α) (s : Finset α) :
    T.cost w (s.filter (· < k)) + T.cost w (s.filter (k ≤ ·)) = T.cost w s := by
  have hfilt : s.filter (fun q ↦ ¬ q < k) = s.filter (k ≤ ·) := by
    ext q
    simp [not_lt]
  rw [← hfilt]
  exact cost_filter_add_filter_not T w (· < k) s

/-- Fracturing cost invariance across the `eqGeKeys` / `neLtKeys` split of an unspecified
comparison node. -/
theorem cost_eqGeKeys_add_neLtKeys (T : TwoWaySearchTree α) (w : α → ℝ)
    (kind : TestKind) (k : α) (s : Finset α) :
    T.cost w (eqGeKeys kind k s) + T.cost w (neLtKeys kind k s) = T.cost w s := by
  cases kind
  · by_cases hk : k ∈ s
    · rw [eqGeKeys_eq, neLtKeys_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), cost_def,
        cost_def, cost_def, Finset.sum_singleton]
      exact Finset.add_sum_erase s (fun q ↦ w q * (T.depthOf q : ℝ)) hk
    · rw [eqGeKeys_eq, neLtKeys_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        Finset.erase_eq_of_notMem hk, cost_def, Finset.sum_empty, zero_add]
  · rw [eqGeKeys_lt, neLtKeys_lt, add_comm]
    exact cost_filter_lt_add_ge T w k s

/-- Cost additivity over disjoint key sets. -/
theorem cost_union_of_disjoint (T : TwoWaySearchTree α) (w : α → ℝ) {s₁ s₂ : Finset α}
    (hd : Disjoint s₁ s₂) :
    T.cost w (s₁ ∪ s₂) = T.cost w s₁ + T.cost w s₂ := by
  rw [cost_def, cost_def, cost_def, Finset.sum_union hd]

/-- Cost decomposition splitting off a member `k ∈ s` on the right. -/
theorem cost_erase_add (T : TwoWaySearchTree α) {w : α → ℝ} {s : Finset α} {k : α}
    (hk : k ∈ s) :
    T.cost w (s.erase k) + w k * (T.depthOf k : ℝ) = T.cost w s := by
  rw [cost_def, cost_def, Finset.sum_erase_add s _ hk]

/-- Cost decomposition splitting off a member `k ∈ s` on the left. -/
theorem cost_eq_add_erase_mem (T : TwoWaySearchTree α) {w : α → ℝ} {s : Finset α} {k : α}
    (hk : k ∈ s) :
    T.cost w s = w k * (T.depthOf k : ℝ) + T.cost w (s.erase k) := by
  rw [← cost_erase_add T hk, add_comm]

end FracturingAndPartitions

section StructuralReduction
variable {α : Type*} [LinearOrder α]

/-- If the `<`-branch of a key-normalized less-than root `ltNode r l R` has size `1`, then
replacing the root by an equal-to test on that unique left key preserves `IsNormalOn s` and
total cost on `s`. -/
theorem exists_eqNode_of_ltNode_card_left_eq_one {r : α} {l R : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α} (hT : (TwoWaySearchTree.ltNode r l R).IsNormalOn s)
    (h1 : (s.filter (· < r)).card = 1) :
    ∃ a ∈ s, (TwoWaySearchTree.eqNode a (.leaf a) R).IsNormalOn s ∧
      (TwoWaySearchTree.eqNode a (.leaf a) R).cost w s =
        (TwoWaySearchTree.ltNode r l R).cost w s := by
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
  have ha_filt : a ∈ s.filter (· < r) := by
    rw [ha_eq]
    exact Finset.mem_singleton_self a
  have has : a ∈ s := (Finset.mem_filter.mp ha_filt).1
  obtain ⟨-, -, hge_ne, hl_norm, hR_norm⟩ := isNormalOn_ltNode_iff.mp hT
  have hl_eq : l = .leaf a := by
    rw [ha_eq] at hl_norm
    exact hl_norm.eq_leaf_singleton
  have her_eq : s.erase a = s.filter (r ≤ ·) := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hqa, hqs⟩
      refine ⟨hqs, le_of_not_gt fun hqr ↦ hqa ?_⟩
      have hq_mem : q ∈ s.filter (· < r) := Finset.mem_filter.mpr ⟨hqs, hqr⟩
      rw [ha_eq, Finset.mem_singleton] at hq_mem
      exact hq_mem
    · rintro ⟨hqs, hrq⟩
      refine ⟨fun hqa ↦ ?_, hqs⟩
      have ha_lt : a < r := (Finset.mem_filter.mp ha_filt).2
      exact not_lt_of_ge (hqa ▸ hrq) ha_lt
  refine ⟨a, has, ?_, ?_⟩
  · rw [isNormalOn_eqNode_iff, her_eq]
    exact ⟨has, hge_ne, (by simp only [isNormalOn_leaf]), hR_norm⟩
  · rw [cost_eqNode_mem has, cost_ltNode, cost_leaf, hl_eq, ha_eq, cost_leaf, her_eq]

/-- If the `≥`-branch of a key-normalized less-than root `ltNode r L r'` has size `1`, then
replacing the root by an equal-to test on that unique right key preserves `IsNormalOn s` and
total cost on `s`. -/
theorem exists_eqNode_of_ltNode_card_right_eq_one {r : α} {L r' : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α} (hT : (TwoWaySearchTree.ltNode r L r').IsNormalOn s)
    (h1 : (s.filter (r ≤ ·)).card = 1) :
    ∃ b ∈ s, (TwoWaySearchTree.eqNode b (.leaf b) L).IsNormalOn s ∧
      (TwoWaySearchTree.eqNode b (.leaf b) L).cost w s =
        (TwoWaySearchTree.ltNode r L r').cost w s := by
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h1
  have hb_filt : b ∈ s.filter (r ≤ ·) := by
    rw [hb_eq]
    exact Finset.mem_singleton_self b
  have hbs : b ∈ s := (Finset.mem_filter.mp hb_filt).1
  obtain ⟨-, hlt_ne, -, hL_norm, hr'_norm⟩ := isNormalOn_ltNode_iff.mp hT
  have hr'_eq : r' = .leaf b := by
    rw [hb_eq] at hr'_norm
    exact hr'_norm.eq_leaf_singleton
  have her_eq : s.erase b = s.filter (· < r) := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hqb, hqs⟩
      refine ⟨hqs, lt_of_not_ge fun hrq ↦ hqb ?_⟩
      have hq_mem : q ∈ s.filter (r ≤ ·) := Finset.mem_filter.mpr ⟨hqs, hrq⟩
      rw [hb_eq, Finset.mem_singleton] at hq_mem
      exact hq_mem
    · rintro ⟨hqs, hqr⟩
      refine ⟨fun hqb ↦ ?_, hqs⟩
      have hrb : r ≤ b := (Finset.mem_filter.mp hb_filt).2
      exact not_lt_of_ge (hqb ▸ hrb) hqr
  refine ⟨b, hbs, ?_, ?_⟩
  · rw [isNormalOn_eqNode_iff, her_eq]
    exact ⟨hbs, hlt_ne, (by simp only [isNormalOn_leaf]), hL_norm⟩
  · rw [cost_eqNode_mem hbs, cost_ltNode, cost_leaf, hr'_eq, hb_eq, cost_leaf, her_eq,
      add_zero, add_zero]

private theorem exists_mkNode_of_isNormalOn_of_two_le_card {T : TwoWaySearchTree α}
    {s : Finset α} (hT : T.IsNormalOn s) (hs : 2 ≤ s.card) :
    ∃ (kind : TestKind) (k : α) (eqGe neLt : TwoWaySearchTree α), T = mkNode kind k eqGe neLt := by
  cases T with
  | leaf x =>
      rw [isNormalOn_leaf] at hT
      subst hT
      simp at hs
  | eqNode k l r =>
      exact ⟨.eq, k, l, r, (mkNode_eq k l r).symm⟩
  | ltNode k l r =>
      exact ⟨.lt, k, r, l, (mkNode_lt k r l).symm⟩

/-- Any key-normalized tree `T₄` on a key set `s₄` with `3 ≤ s₄.card` can be converted (without
changing cost or `IsNormalOn s₄`) into `mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)` whose
`≠ / <` child is an internal comparison node. -/
theorem exists_mkNode_nonleaf_neLt_of_three_le {T₄ : TwoWaySearchTree α} {w : α → ℝ}
    {s₄ : Finset α} (hnorm : T₄.IsNormalOn s₄) (h3 : 3 ≤ s₄.card) :
    ∃ (kind_j : TestKind) (j : α) (T₅ : TwoWaySearchTree α)
      (kind_k : TestKind) (k : α) (T₆ T₇ : TwoWaySearchTree α),
      let T₄' := mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇);
      T₄'.IsNormalOn s₄ ∧ T₄'.cost w s₄ = T₄.cost w s₄ := by
  cases T₄ with
  | leaf x =>
      rw [isNormalOn_leaf] at hnorm
      subst hnorm
      simp at h3
  | eqNode j l r =>
      obtain ⟨hj, -, -, hr_norm⟩ := isNormalOn_eqNode_iff.mp hnorm
      have her_card : 2 ≤ (s₄.erase j).card := by
        rw [Finset.card_erase_of_mem hj]
        omega
      obtain ⟨kind_k, k, T₆, T₇, rfl⟩ :=
        exists_mkNode_of_isNormalOn_of_two_le_card hr_norm her_card
      refine ⟨.eq, j, l, kind_k, k, T₆, T₇, ?_, ?_⟩
      · simpa only [mkNode_eq] using hnorm
      · rw [mkNode_eq]
  | ltNode r l R =>
      obtain ⟨-, hlt_ne, -, hl_norm, -⟩ := isNormalOn_ltNode_iff.mp hnorm
      have hpos : 1 ≤ (s₄.filter (· < r)).card := Finset.card_pos.mpr hlt_ne
      rcases eq_or_lt_of_le hpos with h1 | h2
      · obtain ⟨a, has, h_eq_norm, h_eq_cost⟩ :=
          exists_eqNode_of_ltNode_card_left_eq_one hnorm (w := w) h1.symm
        obtain ⟨-, -, -, hR_norm⟩ := isNormalOn_eqNode_iff.mp h_eq_norm
        have her_card : 2 ≤ (s₄.erase a).card := by
          rw [Finset.card_erase_of_mem has]
          omega
        obtain ⟨kind_k, k, T₆, T₇, hR_eq⟩ :=
          exists_mkNode_of_isNormalOn_of_two_le_card hR_norm her_card
        refine ⟨.eq, a, .leaf a, kind_k, k, T₆, T₇, ?_, ?_⟩
        · simpa only [mkNode_eq, ← hR_eq] using h_eq_norm
        · simpa only [mkNode_eq, ← hR_eq] using h_eq_cost
      · obtain ⟨kind_k, k, T₆, T₇, rfl⟩ :=
          exists_mkNode_of_isNormalOn_of_two_le_card hl_norm h2
        refine ⟨.lt, r, R, kind_k, k, T₆, T₇, ?_, ?_⟩
        · simpa only [mkNode_lt] using hnorm
        · rw [mkNode_lt]

end StructuralReduction

end Papers.arxiv_2312_03896
