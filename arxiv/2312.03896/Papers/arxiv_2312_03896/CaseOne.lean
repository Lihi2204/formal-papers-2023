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

/-!
# Case 1 Rotation, Cost Bound, and Small Right-Branch Reductions for the $3/7$ Threshold

Formalizes the first case of the inductive step and the small-$T_4$ reductions of the second case
in Sunny Atalig and Marek Chrobak, *A Tight Threshold Bound for Search Trees with 2-way Comparisons*
(`arXiv:2312.03896v1`), Section 3.

## Main declarations

- `Papers.arxiv_2312_03896.caseOne_rotated_isSearchTreeOn`: validity of the rotated search tree
  `eqNode m (.leaf m) (mkNode kind_i i T₃ (ltNode r T₁ T₄))` on `s`.
- `Papers.arxiv_2312_03896.caseOne_rotated_cost_diff`: exact cost difference
  `weight w ((s.filter (· < r)).erase m) + weight w (neLtKeys kind_i i (s.filter (r ≤ ·))) - w m`
  between the rotated and original trees.
- `Papers.arxiv_2312_03896.caseOne_exists_eqNode`: existence of a valid equal-to-rooted search tree
  at `m` with cost at most that of `T` when `(3 / 7 : ℝ) * weight w s ≤ w m` and
  `(1 / 3 : ℝ) * weight w s₂ ≤ weight w s₃`.
- `Papers.arxiv_2312_03896.caseTwo_card_one_T4_exists_eqNode`: reduction of the singleton-$T_4$
  subcase (`s₄.card = 1`) by replacing `mkNode kind_i i T₃ T₄` with `eqNode j (.leaf j) T₃` and
  invoking `Papers.arxiv_2312_03896.caseOne_exists_eqNode`.
- `Papers.arxiv_2312_03896.caseTwo_card_two_T4_le`: upper bound `weight w s₂ ≤ 3 * weight w s₃`
  when `s₄.card = 2`.

## Source correspondence

- Section 3, Case 1 (Figure 4): `Papers.arxiv_2312_03896.caseOne_rotated_isSearchTreeOn`,
  `Papers.arxiv_2312_03896.caseOne_rotated_cost_diff`,
  `Papers.arxiv_2312_03896.caseOne_exists_eqNode`.
- Section 3, Case 2 (singleton and two-leaf $T_4$ subcases):
  `Papers.arxiv_2312_03896.caseTwo_card_one_T4_exists_eqNode`,
  `Papers.arxiv_2312_03896.caseTwo_card_two_T4_le`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03896

open PaperLib
open PaperLib.TwoWaySearchTree

section CaseOne
variable {α : Type*} [LinearOrder α]

private theorem caseOne_r_rel_i {r i : α} {kind_i : TestKind} {s : Finset α}
    (hs₃ : (eqGeKeys kind_i i (s.filter (r ≤ ·))).Nonempty)
    (hs₄ : (neLtKeys kind_i i (s.filter (r ≤ ·))).Nonempty) :
    match kind_i with
    | .eq => i ∈ s ∧ r ≤ i
    | .lt => r < i := by
  cases kind_i
  · obtain ⟨x, hx⟩ := hs₃
    rw [mem_eqGeKeys] at hx
    obtain ⟨hx_mem, rfl⟩ := hx
    exact Finset.mem_filter.mp hx_mem
  · obtain ⟨x, hx⟩ := hs₄
    rw [mem_neLtKeys] at hx
    exact lt_of_le_of_lt (Finset.mem_filter.mp hx.1).2 hx.2

private theorem caseOne_eqGeKeys_erase {r m i : α} {kind_i : TestKind} {s : Finset α}
    (hm_lt : m ∈ s.filter (· < r))
    (hs₃ : (eqGeKeys kind_i i (s.filter (r ≤ ·))).Nonempty)
    (hs₄ : (neLtKeys kind_i i (s.filter (r ≤ ·))).Nonempty) :
    eqGeKeys kind_i i (s.erase m) = eqGeKeys kind_i i (s.filter (r ≤ ·)) := by
  have hm_lt_r : m < r := (Finset.mem_filter.mp hm_lt).2
  have hri := caseOne_r_rel_i hs₃ hs₄
  ext q
  simp only [mem_eqGeKeys, Finset.mem_erase, Finset.mem_filter]
  cases kind_i
  · rcases hri with ⟨_, hri⟩
    constructor
    · rintro ⟨⟨hqm, hqs⟩, rfl⟩
      exact ⟨⟨hqs, hri⟩, rfl⟩
    · rintro ⟨⟨hqs, _⟩, rfl⟩
      exact ⟨⟨ne_of_gt (lt_of_lt_of_le hm_lt_r hri), hqs⟩, rfl⟩
  · constructor
    · rintro ⟨⟨_, hqs⟩, hiq⟩
      exact ⟨⟨hqs, le_of_lt (lt_of_lt_of_le hri hiq)⟩, hiq⟩
    · rintro ⟨⟨hqs, _⟩, hiq⟩
      exact ⟨⟨ne_of_gt (lt_trans hm_lt_r (lt_of_lt_of_le hri hiq)), hqs⟩, hiq⟩

private theorem caseOne_neLtKeys_erase_filter_lt {r m i : α} {kind_i : TestKind} {s : Finset α}
    (hs₃ : (eqGeKeys kind_i i (s.filter (r ≤ ·))).Nonempty)
    (hs₄ : (neLtKeys kind_i i (s.filter (r ≤ ·))).Nonempty) :
    (neLtKeys kind_i i (s.erase m)).filter (· < r) = (s.filter (· < r)).erase m := by
  have hri := caseOne_r_rel_i hs₃ hs₄
  ext q
  simp only [Finset.mem_filter, mem_neLtKeys, Finset.mem_erase]
  cases kind_i
  · rcases hri with ⟨_, hri⟩
    refine ⟨fun ⟨⟨⟨hqm, hqs⟩, _⟩, hqr⟩ ↦ ⟨hqm, hqs, hqr⟩, ?_⟩
    rintro ⟨hqm, hqs, hqr⟩
    exact ⟨⟨⟨hqm, hqs⟩, ne_of_lt (lt_of_lt_of_le hqr hri)⟩, hqr⟩
  · refine ⟨fun ⟨⟨⟨hqm, hqs⟩, _⟩, hqr⟩ ↦ ⟨hqm, hqs, hqr⟩, ?_⟩
    rintro ⟨hqm, hqs, hqr⟩
    exact ⟨⟨⟨hqm, hqs⟩, lt_trans hqr hri⟩, hqr⟩

private theorem caseOne_neLtKeys_erase_filter_ge {r m i : α} {kind_i : TestKind} {s : Finset α}
    (hm_lt : m ∈ s.filter (· < r)) :
    (neLtKeys kind_i i (s.erase m)).filter (r ≤ ·) = neLtKeys kind_i i (s.filter (r ≤ ·)) := by
  have hm_lt_r : m < r := (Finset.mem_filter.mp hm_lt).2
  ext q
  simp only [Finset.mem_filter, mem_neLtKeys, Finset.mem_erase]
  cases kind_i
  · exact ⟨fun ⟨⟨⟨_, hqs⟩, hqi⟩, hrq⟩ ↦ ⟨⟨hqs, hrq⟩, hqi⟩,
      fun ⟨⟨hqs, hrq⟩, hqi⟩ ↦ ⟨⟨⟨ne_of_gt (lt_of_lt_of_le hm_lt_r hrq), hqs⟩, hqi⟩, hrq⟩⟩
  · exact ⟨fun ⟨⟨⟨_, hqs⟩, hqi⟩, hrq⟩ ↦ ⟨⟨hqs, hrq⟩, hqi⟩,
      fun ⟨⟨hqs, hrq⟩, hqi⟩ ↦ ⟨⟨⟨ne_of_gt (lt_of_lt_of_le hm_lt_r hrq), hqs⟩, hqi⟩, hrq⟩⟩

/-- Rotating the equal-to test at `m` to the root and `mkNode kind_i i` above `ltNode r` preserves
search-tree validity on `s` whenever the original tree `ltNode r (eqNode m (.leaf m) T₁)
(mkNode kind_i i T₃ T₄)` is irreducible on `s`. -/
theorem caseOne_rotated_isSearchTreeOn
    {r m : α} {kind_i : TestKind} {i : α} {T₁ T₃ T₄ : TwoWaySearchTree α} {s : Finset α}
    (hirr : (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ T₄)).IsIrreducibleOn s) :
    (TwoWaySearchTree.eqNode m (.leaf m)
      (mkNode kind_i i T₃ (TwoWaySearchTree.ltNode r T₁ T₄))).IsSearchTreeOn s := by
  obtain ⟨-, -, hL_irr, hR_irr⟩ := isIrreducibleOn_ltNode_iff.mp hirr
  obtain ⟨hm_lt, -, -, hT₁_irr⟩ := isIrreducibleOn_eqNode_iff.mp hL_irr
  obtain ⟨hs₃_ne, hs₄_ne, hT₃_irr, hT₄_irr⟩ := isIrreducibleOn_mkNode_iff.mp hR_irr
  have hm_mem : m ∈ s := (Finset.mem_filter.mp hm_lt).1
  rw [isSearchTreeOn_eqNode_iff, ite_eq_left_iff.mpr (fun h ↦ absurd hm_mem h)]
  refine ⟨isSearchTreeOn_singleton_leaf m, ?_⟩
  rw [isSearchTreeOn_mkNode_iff, caseOne_eqGeKeys_erase hm_lt hs₃_ne hs₄_ne]
  refine ⟨hT₃_irr.isSearchTreeOn, ?_⟩
  rw [isSearchTreeOn_ltNode_iff, caseOne_neLtKeys_erase_filter_lt hs₃_ne hs₄_ne,
    caseOne_neLtKeys_erase_filter_ge hm_lt]
  exact ⟨hT₁_irr.isSearchTreeOn, hT₄_irr.isSearchTreeOn⟩

/-- Exact cost change of the rotation placing `eqNode m` at the root and `mkNode kind_i i` above
`ltNode r`, relative to the irreducible tree `ltNode r (eqNode m (.leaf m) T₁)
(mkNode kind_i i T₃ T₄)` on `s`. -/
theorem caseOne_rotated_cost_diff
    {r m : α} {kind_i : TestKind} {i : α} {T₁ T₃ T₄ : TwoWaySearchTree α} {s : Finset α}
    (hirr : (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ T₄)).IsIrreducibleOn s)
    (w : α → ℝ) :
    (TwoWaySearchTree.eqNode m (.leaf m)
      (mkNode kind_i i T₃ (TwoWaySearchTree.ltNode r T₁ T₄))).cost w s -
        (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
          (mkNode kind_i i T₃ T₄)).cost w s =
      weight w ((s.filter (· < r)).erase m) +
        weight w (neLtKeys kind_i i (s.filter (r ≤ ·))) - w m := by
  obtain ⟨-, -, hL_irr, hR_irr⟩ := isIrreducibleOn_ltNode_iff.mp hirr
  obtain ⟨hm_lt, -, -, -⟩ := isIrreducibleOn_eqNode_iff.mp hL_irr
  obtain ⟨hs₃_ne, hs₄_ne, -, -⟩ := isIrreducibleOn_mkNode_iff.mp hR_irr
  have hm_mem : m ∈ s := (Finset.mem_filter.mp hm_lt).1
  rw [cost_eqNode_mem hm_mem, cost_leaf, add_zero, cost_mkNode,
    caseOne_eqGeKeys_erase hm_lt hs₃_ne hs₄_ne, cost_ltNode,
    caseOne_neLtKeys_erase_filter_lt hs₃_ne hs₄_ne,
    caseOne_neLtKeys_erase_filter_ge hm_lt]
  rw [cost_ltNode, cost_eqNode_mem hm_lt, cost_leaf, add_zero, cost_mkNode]
  have hw_er_s := weight_erase_add hm_mem (w := w)
  have hw_er_lt := weight_erase_add hm_lt (w := w)
  have hw_r := weight_filter_lt_add_ge w r s
  have hw_s₂ := weight_eqGeKeys_add_neLtKeys w kind_i i (s.filter (r ≤ ·))
  have hw_er_m := weight_eqGeKeys_add_neLtKeys w kind_i i (s.erase m)
  rw [caseOne_eqGeKeys_erase hm_lt hs₃_ne hs₄_ne] at hw_er_m
  linarith

/-- If an irreducible optimal tree `ltNode r (eqNode m (.leaf m) T₁) (mkNode kind_i i T₃ T₄)`
on `(s, w)` with nonnegative weights satisfies `(3 / 7 : ℝ) * weight w s ≤ w m` and
`(1 / 3 : ℝ) * weight w (s.filter (r ≤ ·)) ≤ weight w (eqGeKeys kind_i i (s.filter (r ≤ ·)))`,
then there exists a valid search tree on `s` rooted at `eqNode m` of no greater cost. -/
theorem caseOne_exists_eqNode
    {r m : α} {kind_i : TestKind} {i : α} {T₁ T₃ T₄ : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (hirr : (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ T₄)).IsIrreducibleOn s)
    (hopt : (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ T₄)).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hm : (3 / 7 : ℝ) * weight w s ≤ w m)
    (hT₃ : (1 / 3 : ℝ) * weight w (s.filter (r ≤ ·)) ≤
      weight w (eqGeKeys kind_i i (s.filter (r ≤ ·)))) :
    ∃ T' : TwoWaySearchTree α,
      T'.IsSearchTreeOn s ∧
      T'.cost w s ≤ (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
        (mkNode kind_i i T₃ T₄)).cost w s ∧
      ∃ l r', T' = .eqNode m l r' := by
  let T' : TwoWaySearchTree α :=
    .eqNode m (.leaf m) (mkNode kind_i i T₃ (.ltNode r T₁ T₄))
  refine ⟨T', caseOne_rotated_isSearchTreeOn hirr, ?_,
    .leaf m, mkNode kind_i i T₃ (.ltNode r T₁ T₄), rfl⟩
  have hmono := hopt.hasMonotoneSideWeights hirr hw
  have hsw_left := (hasMonotoneSideWeights_ltNode_iff.mp hmono).1
  rw [sideWeight_eqNode] at hsw_left
  have hsw_right := sideWeight_ltNode_le_right r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
    (mkNode kind_i i T₃ T₄) w s
  rw [sideWeight_ltNode] at hsw_right
  have hm_le_s₂ : w m ≤ weight w (s.filter (r ≤ ·)) := le_trans hsw_left hsw_right
  obtain ⟨-, -, hL_irr, -⟩ := isIrreducibleOn_ltNode_iff.mp hirr
  obtain ⟨hm_lt, -, -, -⟩ := isIrreducibleOn_eqNode_iff.mp hL_irr
  have hdiff := caseOne_rotated_cost_diff hirr w
  have hw_er_lt := weight_erase_add hm_lt (w := w)
  have hw_r := weight_filter_lt_add_ge w r s
  have hw_s₂ := weight_eqGeKeys_add_neLtKeys w kind_i i (s.filter (r ≤ ·))
  linarith

end CaseOne

section CaseTwoSmallT4
variable {α : Type*} [LinearOrder α]

/-- When `neLtKeys kind_i i (s.filter (r ≤ ·))` is a singleton and
`weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) < (1 / 3 : ℝ) * weight w (s.filter (r ≤ ·))` for
an irreducible optimal tree `ltNode r (eqNode m (.leaf m) T₁) (mkNode kind_i i T₃ T₄)` on `(s, w)`
with nonnegative weights and `(3 / 7 : ℝ) * weight w s ≤ w m`, replacing `mkNode kind_i i T₃ T₄`
by `eqNode j (.leaf j) T₃` and rotating produces a valid search tree on `s` rooted at `eqNode m`
of no greater cost. -/
theorem caseTwo_card_one_T4_exists_eqNode
    {r m : α} {kind_i : TestKind} {i : α} {T₁ T₃ T₄ : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (hirr : (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ T₄)).IsIrreducibleOn s)
    (hopt : (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ T₄)).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hm : (3 / 7 : ℝ) * weight w s ≤ w m)
    (hT₃ : weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) <
      (1 / 3 : ℝ) * weight w (s.filter (r ≤ ·)))
    (h4 : (neLtKeys kind_i i (s.filter (r ≤ ·))).card = 1) :
    ∃ T' : TwoWaySearchTree α,
      T'.IsSearchTreeOn s ∧
      T'.cost w s ≤ (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
        (mkNode kind_i i T₃ T₄)).cost w s ∧
      ∃ l r', T' = .eqNode m l r' := by
  obtain ⟨hs_lt, hs₂, hL_irr, hR_irr⟩ := isIrreducibleOn_ltNode_iff.mp hirr
  obtain ⟨hs₃_ne, -, hT₃_irr, hT₄_irr⟩ := isIrreducibleOn_mkNode_iff.mp hR_irr
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp h4
  have hj_mem : j ∈ s.filter (r ≤ ·) :=
    neLtKeys_subset kind_i i (s.filter (r ≤ ·)) (hj_eq ▸ Finset.mem_singleton_self j)
  have hT₄_eq : T₄ = .leaf j := by
    rw [hj_eq] at hT₄_irr
    exact hT₄_irr.eq_leaf_singleton
  have hs₂_er_j : (s.filter (r ≤ ·)).erase j = eqGeKeys kind_i i (s.filter (r ≤ ·)) := by
    have hunion := eqGeKeys_union_neLtKeys kind_i i (s.filter (r ≤ ·))
    have hdisj := disjoint_eqGeKeys_neLtKeys kind_i i (s.filter (r ≤ ·))
    have hj_not_mem : j ∉ eqGeKeys kind_i i (s.filter (r ≤ ·)) :=
      Finset.disjoint_right.mp hdisj (hj_eq ▸ Finset.mem_singleton_self j)
    ext q
    conv_lhs => rw [Finset.mem_erase, ← hunion, Finset.mem_union, hj_eq, Finset.mem_singleton]
    exact ⟨fun ⟨hqj, hq⟩ ↦ hq.resolve_right hqj,
      fun hq ↦ ⟨fun h ↦ hj_not_mem (h ▸ hq), Or.inl hq⟩⟩
  let T_swap : TwoWaySearchTree α :=
    .ltNode r (.eqNode m (.leaf m) T₁) (mkNode .eq j (.leaf j) T₃)
  have hswap_irr : T_swap.IsIrreducibleOn s := by
    rw [isIrreducibleOn_ltNode_iff]
    refine ⟨hs_lt, hs₂, hL_irr, ?_⟩
    rw [isIrreducibleOn_mkNode_iff, eqGeKeys_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hj_mem h), neLtKeys_eq, hs₂_er_j]
    exact ⟨Finset.singleton_nonempty j, hs₃_ne, (by simp only [isIrreducibleOn_leaf]), hT₃_irr⟩
  have hswap_cost : T_swap.cost w s =
      (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
        (mkNode kind_i i T₃ T₄)).cost w s := by
    dsimp only [T_swap]
    rw [cost_ltNode, cost_ltNode, cost_mkNode, cost_mkNode, eqGeKeys_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hj_mem h), neLtKeys_eq, hs₂_er_j,
      hT₄_eq, cost_leaf, cost_leaf, add_zero, add_zero]
  have hswap_opt : T_swap.IsOptimalOn w s :=
    hopt.of_cost_eq hswap_irr.isSearchTreeOn hswap_cost
  have hswap_T₃ : (1 / 3 : ℝ) * weight w (s.filter (r ≤ ·)) ≤
      weight w (eqGeKeys .eq j (s.filter (r ≤ ·))) := by
    rw [eqGeKeys_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hj_mem h)]
    have hw_s₂ := weight_eqGeKeys_add_neLtKeys w kind_i i (s.filter (r ≤ ·))
    rw [hj_eq] at hw_s₂
    have hw_nonneg : 0 ≤ weight w (s.filter (r ≤ ·)) :=
      weight_nonneg (fun q hq ↦ hw q (Finset.filter_subset _ _ hq))
    linarith
  obtain ⟨T', hT'_st, hT'_cost, l, r', hT'_eq⟩ :=
    caseOne_exists_eqNode hswap_irr hswap_opt hw hm hswap_T₃
  exact ⟨T', hT'_st, hswap_cost ▸ hT'_cost, l, r', hT'_eq⟩

private theorem weight_le_eqGeKeys_of_neLtKeys_eq_pair
    {kind_i : TestKind} {i : α} {T₃ T₄ : TwoWaySearchTree α}
    {w : α → ℝ} {s₂ : Finset α} {j k : α}
    (hR_irr : (mkNode kind_i i T₃ T₄).IsIrreducibleOn s₂)
    (hR_opt : (mkNode kind_i i T₃ T₄).IsOptimalOn w s₂)
    (hw₂ : ∀ q ∈ s₂, 0 ≤ w q) (hjk : j ≠ k) (hs₄ : neLtKeys kind_i i s₂ = {j, k}) :
    w j ≤ weight w (eqGeKeys kind_i i s₂) := by
  obtain ⟨hs₃_ne, hs₄_ne, hT₃_irr, hT₄_irr⟩ := isIrreducibleOn_mkNode_iff.mp hR_irr
  have hT₄_opt := hR_opt.neLt_of_mkNode
  let U : TwoWaySearchTree α := .eqNode j (.leaf j) (.leaf k)
  have hs₄_er : (neLtKeys kind_i i s₂).erase j = {k} := by
    rw [hs₄]
    ext q
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hqj, h⟩ ↦ h.resolve_left hqj, fun h ↦ ⟨h ▸ hjk.symm, Or.inr h⟩⟩
  have hj_mem : j ∈ neLtKeys kind_i i s₂ := by rw [hs₄]; simp
  have hU_irr : U.IsIrreducibleOn (neLtKeys kind_i i s₂) := by
    rw [isIrreducibleOn_eqNode_iff, hs₄_er]
    exact ⟨hj_mem, Finset.singleton_nonempty k, (by simp only [isIrreducibleOn_leaf]),
      (by simp only [isIrreducibleOn_leaf])⟩
  have hU_cost : U.cost w (neLtKeys kind_i i s₂) = weight w (neLtKeys kind_i i s₂) := by
    dsimp only [U]
    rw [cost_eqNode_mem hj_mem, cost_leaf, hs₄_er, cost_leaf, add_zero, add_zero]
  have hT₄_cost : T₄.cost w (neLtKeys kind_i i s₂) = weight w (neLtKeys kind_i i s₂) := by
    have h4_card : (neLtKeys kind_i i s₂).card = 2 := by rw [hs₄, Finset.card_pair hjk]
    have hw₄ : ∀ q ∈ neLtKeys kind_i i s₂, 0 ≤ w q :=
      fun q hq ↦ hw₂ q (neLtKeys_subset kind_i i s₂ hq)
    have h_ge := cost_ge_weight_of_two_le_card hT₄_irr.isSearchTreeOn hw₄ (by omega)
    have h_le := hT₄_opt.cost_le hU_irr.isSearchTreeOn
    rw [hU_cost] at h_le
    exact le_antisymm h_le h_ge
  let R' : TwoWaySearchTree α := mkNode kind_i i T₃ U
  have hR'_irr : R'.IsIrreducibleOn s₂ :=
    isIrreducibleOn_mkNode_iff.mpr ⟨hs₃_ne, hs₄_ne, hT₃_irr, hU_irr⟩
  have hR'_cost : R'.cost w s₂ = (mkNode kind_i i T₃ T₄).cost w s₂ := by
    dsimp only [R']
    rw [cost_mkNode, cost_mkNode, hU_cost, hT₄_cost]
  have hR'_opt : R'.IsOptimalOn w s₂ := hR_opt.of_cost_eq hR'_irr.isSearchTreeOn hR'_cost
  have hsw_neLt := (hR'_opt.hasMonotoneSideWeights hR'_irr hw₂).neLt_sideWeight_le
  dsimp only [R', U] at hsw_neLt
  rw [sideWeight_eqNode] at hsw_neLt
  have hk_eq : kind_i = .eq → i ∈ s₂ := by
    rintro rfl
    by_contra hi
    have h_empty : eqGeKeys .eq i s₂ = ∅ := by
      rw [eqGeKeys_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    rw [h_empty] at hs₃_ne
    exact hs₃_ne.ne_empty rfl
  exact le_trans hsw_neLt (sideWeight_le_weight_eqGeKeys hk_eq)

/-- When `neLtKeys kind_i i (s.filter (r ≤ ·))` has cardinality `2` in an irreducible optimal tree
`ltNode r (eqNode m (.leaf m) T₁) (mkNode kind_i i T₃ T₄)` on `(s, w)` with nonnegative weights,
the right-subtree weight satisfies `weight w (s.filter (r ≤ ·)) ≤
3 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·)))`. -/
theorem caseTwo_card_two_T4_le
    {r m : α} {kind_i : TestKind} {i : α} {T₁ T₃ T₄ : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (hirr : (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ T₄)).IsIrreducibleOn s)
    (hopt : (TwoWaySearchTree.ltNode r (TwoWaySearchTree.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ T₄)).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (h4 : (neLtKeys kind_i i (s.filter (r ≤ ·))).card = 2) :
    weight w (s.filter (r ≤ ·)) ≤ 3 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) := by
  obtain ⟨-, -, -, hR_irr⟩ := isIrreducibleOn_ltNode_iff.mp hirr
  have hR_opt := hopt.right_of_ltNode
  have hw₂ : ∀ q ∈ s.filter (r ≤ ·), 0 ≤ w q :=
    fun q hq ↦ hw q (Finset.filter_subset _ _ hq)
  obtain ⟨j, k, hjk, hs₄⟩ := Finset.card_eq_two.mp h4
  have hj_le := weight_le_eqGeKeys_of_neLtKeys_eq_pair hR_irr hR_opt hw₂ hjk hs₄
  have hs₄' : neLtKeys kind_i i (s.filter (r ≤ ·)) = {k, j} := by
    rw [hs₄, Finset.pair_comm]
  have hk_le := weight_le_eqGeKeys_of_neLtKeys_eq_pair hR_irr hR_opt hw₂ hjk.symm hs₄'
  have hw_s₄ : weight w (neLtKeys kind_i i (s.filter (r ≤ ·))) = w j + w k := by
    rw [hs₄, weight_def, Finset.sum_pair hjk]
  have hw_s₂ := weight_eqGeKeys_add_neLtKeys w kind_i i (s.filter (r ≤ ·))
  linarith

end CaseTwoSmallT4

end Papers.arxiv_2312_03896
