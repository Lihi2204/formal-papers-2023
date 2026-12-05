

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

public import Papers.arxiv_2312_03896.Preliminaries

/-!
# Case 2 Rebalancing and Cost Bound for the $3/7$ Threshold

Formalizes Case 2 of the inductive step ($w(T_3) < \frac{1}{3} w(T_2)$ when $T_4$ has at least
three leaves and a non-leaf $\neq / <$ child) in Sunny Atalig and Marek Chrobak, *A Tight
Threshold Bound for Search Trees with 2-way Comparisons* (`arXiv:2312.03896v1`), Section 3.

## Main declarations

- `Papers.arxiv_2312_03896.sortThree`, `Papers.arxiv_2312_03896.middleTestKind`: sorted key triple
  `(b₁, b₂, b₃)` and test kind assigned to the middle key `b₂`.
- `Papers.arxiv_2312_03896.caseTwo_r_lt_b2`: strict separation `r < b₂` between the original root
  less-than key `r` and the middle key `b₂` of `{i, j, k}`.
- `Papers.arxiv_2312_03896.caseTwo_cost_le_of_j1`,
  `Papers.arxiv_2312_03896.caseTwo_cost_le_of_j2`: cost-change upper bound
  `weight w s₁ - w m + 2 * weight w s₃` from depth bounds `(j1)` and `(j2)`.
- `Papers.arxiv_2312_03896.caseTwo_cost_le_zero_of_claim`: reduction of
  `T'.cost w s ≤ T.cost w s` from Claim 3.1 together with `(3 / 7 : ℝ) * weight w s ≤ w m` and
  `weight w s₃ < (1 / 3 : ℝ) * weight w s₂`.
- `Papers.arxiv_2312_03896.caseTwo_subcase1_exists_eqNode`,
  `Papers.arxiv_2312_03896.caseTwo_subcase2_exists_eqNode`,
  `Papers.arxiv_2312_03896.caseTwo_claim_exists_eqNode`,
  `Papers.arxiv_2312_03896.caseTwo_exists_eqNode`: construction of a valid `eqNode m`-rooted
  search tree with cost at most `T.cost w s` across Subcases 2.1 and 2.2.

## Source correspondence

- Section 3, Claim 3.2: `Papers.arxiv_2312_03896.caseTwo_r_lt_b2`.
- Section 3, Claim 3.1 and Conditions `(j1)`–`(j2)`:
  `Papers.arxiv_2312_03896.caseTwo_cost_le_of_j1`,
  `Papers.arxiv_2312_03896.caseTwo_cost_le_of_j2`,
  `Papers.arxiv_2312_03896.caseTwo_cost_le_zero_of_claim`,
  `Papers.arxiv_2312_03896.caseTwo_claim_exists_eqNode`.
- Section 3, Case 2.1 (Figure 6): `Papers.arxiv_2312_03896.caseTwo_subcase1_exists_eqNode`.
- Section 3, Case 2.2 (Figure 7): `Papers.arxiv_2312_03896.caseTwo_subcase2_exists_eqNode`.
- Section 3, Case 2: `Papers.arxiv_2312_03896.caseTwo_exists_eqNode`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03896

open PaperLib
open PaperLib.TwoWaySearchTree

section TripleOrdering

/-- Sort three keys `i, j, k` in nondecreasing order `(b₁, b₂, b₃)`. -/
def sortThree {α : Type*} [LinearOrder α] (i j k : α) : α × α × α :=
  if i ≤ j then
    if k ≤ i then (k, i, j)
    else if k ≤ j then (i, k, j)
    else (i, j, k)
  else
    if k ≤ j then (k, j, i)
    else if k ≤ i then (j, k, i)
    else (j, i, k)

lemma sortThree_def {α : Type*} [LinearOrder α] (i j k : α) :
    sortThree i j k =
      if i ≤ j then
        if k ≤ i then (k, i, j)
        else if k ≤ j then (i, k, j)
        else (i, j, k)
      else
        if k ≤ j then (k, j, i)
        else if k ≤ i then (j, k, i)
        else (j, i, k) := rfl

/-- Comparison test kind assigned to the middle key `(sortThree i j k).2.1`. -/
def middleTestKind {α : Type*} [LinearOrder α] (i j k : α)
    (kind_i kind_j kind_k : TestKind) : TestKind :=
  if i ≤ j then
    if k ≤ i then kind_i
    else if k ≤ j then kind_k
    else kind_j
  else
    if k ≤ j then kind_j
    else if k ≤ i then kind_k
    else kind_i

lemma middleTestKind_def {α : Type*} [LinearOrder α] (i j k : α)
    (kind_i kind_j kind_k : TestKind) :
    middleTestKind i j k kind_i kind_j kind_k =
      if i ≤ j then
        if k ≤ i then kind_i
        else if k ≤ j then kind_k
        else kind_j
      else
        if k ≤ j then kind_j
        else if k ≤ i then kind_k
        else kind_i := rfl

end TripleOrdering

section CaseTwo
variable {α : Type*} [LinearOrder α]

private theorem isNormalOn_mkNode_iff {kind : TestKind} {k : α} {eqGe neLt : TwoWaySearchTree α}
    {s : Finset α} :
    (mkNode kind k eqGe neLt).IsNormalOn s ↔
      k ∈ s ∧ (eqGeKeys kind k s).Nonempty ∧ (neLtKeys kind k s).Nonempty ∧
        eqGe.IsNormalOn (eqGeKeys kind k s) ∧ neLt.IsNormalOn (neLtKeys kind k s) := by
  cases kind
  · rw [mkNode_eq, isNormalOn_eqNode_iff (α := α), eqGeKeys_eq, neLtKeys_eq]
    by_cases hk : k ∈ s <;> simp [hk]
  · rw [mkNode_lt, isNormalOn_ltNode_iff (α := α), eqGeKeys_lt, neLtKeys_lt]
    tauto

private abbrev caseTwoTree (r m : α) (kind_i : TestKind) (i : α) (kind_j : TestKind) (j : α)
    (kind_k : TestKind) (k : α) (T₁ T₃ T₅ T₆ T₇ : TwoWaySearchTree α) :
    TwoWaySearchTree α :=
  .ltNode r (.eqNode m (.leaf m) T₁)
    (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))

private theorem caseTwo_structure
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ : TwoWaySearchTree α} {s : Finset α}
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s) :
    (m ∈ s.filter (· < r) ∧ T₁.IsNormalOn ((s.filter (· < r)).erase m)) ∧
      (i ∈ s.filter (r ≤ ·) ∧
        j ∈ neLtKeys kind_i i (s.filter (r ≤ ·)) ∧
        k ∈ neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))) ∧
      (T₃.IsNormalOn (eqGeKeys kind_i i (s.filter (r ≤ ·))) ∧
        T₅.IsNormalOn (eqGeKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))) ∧
        T₆.IsNormalOn (eqGeKeys kind_k k
          (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))))) ∧
        T₇.IsNormalOn (neLtKeys kind_k k
          (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))))) ∧
      (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
      (r ≤ i ∧ r ≤ j ∧ r ≤ k) ∧
      ((kind_i = .lt → j < i ∧ k < i) ∧ (kind_j = .lt → k < j)) := by
  obtain ⟨-, -, -, hL_norm, hR_norm⟩ := isNormalOn_ltNode_iff.mp hnorm
  obtain ⟨hm_lt, -, -, hT₁_norm⟩ := isNormalOn_eqNode_iff.mp hL_norm
  obtain ⟨hi_mem, -, -, hT₃_norm, h4_norm⟩ := isNormalOn_mkNode_iff.mp hR_norm
  obtain ⟨hj_mem, -, -, hT₅_norm, h67_norm⟩ := isNormalOn_mkNode_iff.mp h4_norm
  obtain ⟨hk_mem, -, -, hT₆_norm, hT₇_norm⟩ := isNormalOn_mkNode_iff.mp h67_norm
  have hj_s₂ : j ∈ s.filter (r ≤ ·) := neLtKeys_subset kind_i i _ hj_mem
  have hk_s₄ : k ∈ neLtKeys kind_i i (s.filter (r ≤ ·)) :=
    neLtKeys_subset kind_j j _ hk_mem
  have hk_s₂ : k ∈ s.filter (r ≤ ·) := neLtKeys_subset kind_i i _ hk_s₄
  have hne : ∀ {kind : TestKind} {a b : α} {t : Finset α}, b ∈ neLtKeys kind a t → a ≠ b := by
    intro kind a b t h
    have h1 := (mem_neLtKeys.mp h).2
    cases kind
    · exact Ne.symm h1
    · exact ne_of_gt h1
  have hki_lt : kind_i = .lt → j < i ∧ k < i := by
    rintro rfl
    exact ⟨(mem_neLtKeys.mp hj_mem).2, (mem_neLtKeys.mp hk_s₄).2⟩
  have hkj_lt : kind_j = .lt → k < j := by
    rintro rfl
    exact (mem_neLtKeys.mp hk_mem).2
  exact ⟨⟨hm_lt, hT₁_norm⟩, ⟨hi_mem, hj_mem, hk_mem⟩,
    ⟨hT₃_norm, hT₅_norm, hT₆_norm, hT₇_norm⟩, ⟨hne hj_mem, hne hk_s₄, hne hk_mem⟩,
    ⟨(Finset.mem_filter.mp hi_mem).2, (Finset.mem_filter.mp hj_s₂).2,
      (Finset.mem_filter.mp hk_s₂).2⟩,
    ⟨hki_lt, hkj_lt⟩⟩

/-- In any key-normalized four-level tree `ltNode r (.eqNode m (.leaf m) T₁) (mkNode kind_i i T₃
(mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))`, the root less-than key `r` is strictly smaller
than the middle key `(sortThree i j k).2.1`. -/
theorem caseTwo_r_lt_b2
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ : TwoWaySearchTree α} {s : Finset α}
    (hnorm : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsNormalOn s) :
    r < (sortThree i j k).2.1 := by
  obtain ⟨-, -, -, ⟨hij, hik, hjk⟩, ⟨hri, hrj, hrk⟩, -⟩ := caseTwo_structure hnorm
  rw [sortThree_def]
  split_ifs with h1 h2 h3 h4 h5
  · exact lt_of_le_of_lt hrk (lt_of_le_of_ne h2 hik.symm)
  · exact lt_of_le_of_lt hri (lt_of_not_ge h2)
  · exact lt_of_le_of_lt hri (lt_of_le_of_ne h1 hij)
  · exact lt_of_le_of_lt hrk (lt_of_le_of_ne h4 hjk.symm)
  · exact lt_of_le_of_lt hrj (lt_of_not_ge h4)
  · exact lt_of_le_of_lt hrj (lt_of_lt_of_le (lt_of_not_ge h1) le_rfl)

private theorem caseTwo_cost_eq
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s) :
    (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).cost w s =
      2 * w m +
        (2 * weight w ((s.filter (· < r)).erase m) + T₁.cost w ((s.filter (· < r)).erase m)) +
        (2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) +
          T₃.cost w (eqGeKeys kind_i i (s.filter (r ≤ ·)))) +
        (3 * weight w (eqGeKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))) +
          T₅.cost w (eqGeKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))))) +
        (4 * weight w (eqGeKeys kind_k k
            (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))))) +
          T₆.cost w (eqGeKeys kind_k k
            (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))))) +
        (4 * weight w (neLtKeys kind_k k
            (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))))) +
          T₇.cost w (neLtKeys kind_k k
            (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))))) := by
  obtain ⟨⟨hm_lt, -⟩, -, -, -, -, -⟩ := caseTwo_structure hnorm
  dsimp only [caseTwoTree]
  rw [cost_ltNode, cost_eqNode_mem hm_lt, cost_leaf, add_zero, cost_mkNode, cost_mkNode,
    cost_mkNode]
  have hw1 := weight_filter_lt_add_ge w r s
  have hw2 := weight_erase_add hm_lt (w := w)
  have hw3 := weight_eqGeKeys_add_neLtKeys w kind_i i (s.filter (r ≤ ·))
  have hw4 := weight_eqGeKeys_add_neLtKeys w kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))
  have hw5 := weight_eqGeKeys_add_neLtKeys w kind_k k
    (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))))
  linarith

private theorem caseTwo_target_cost_eq
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ : TwoWaySearchTree α}
    (T' : TwoWaySearchTree α) {w : α → ℝ} {s : Finset α}
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s) :
    T'.cost w s =
      w m * (T'.depthOf m : ℝ) +
        T'.cost w ((s.filter (· < r)).erase m) +
        T'.cost w (eqGeKeys kind_i i (s.filter (r ≤ ·))) +
        T'.cost w (eqGeKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))) +
        T'.cost w (eqGeKeys kind_k k (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))))) +
        T'.cost w (neLtKeys kind_k k
          (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))))) := by
  obtain ⟨⟨hm_lt, -⟩, -, -, -, -, -⟩ := caseTwo_structure hnorm
  have hc1 := cost_filter_lt_add_ge T' w r s
  have hc2 := cost_eq_add_erase_mem T' hm_lt (w := w)
  have hc3 := cost_eqGeKeys_add_neLtKeys T' w kind_i i (s.filter (r ≤ ·))
  have hc4 := cost_eqGeKeys_add_neLtKeys T' w kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))
  have hc5 := cost_eqGeKeys_add_neLtKeys T' w kind_k k
    (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))))
  linarith

private theorem cost_le_cost_add_mul_weight {T' U : TwoWaySearchTree α} {w : α → ℝ}
    {t : Finset α} (hw : ∀ q ∈ t, 0 ≤ w q) (d : ℕ)
    (hdep : ∀ q ∈ t, T'.depthOf q ≤ U.depthOf q + d) :
    T'.cost w t ≤ U.cost w t + (d : ℝ) * weight w t := by
  have hmul : ∀ u : Finset α, (d : ℝ) * weight w u = ∑ q ∈ u, (d : ℝ) * w q := by
    intro u
    rw [weight_def]
    induction u using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, mul_add, ih]
  rw [cost_def, cost_def, hmul t, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun q hq ↦ ?_)
  have h1 : (T'.depthOf q : ℝ) ≤ (U.depthOf q : ℝ) + (d : ℝ) := by
    exact_mod_cast hdep q hq
  calc
    w q * (T'.depthOf q : ℝ) ≤ w q * ((U.depthOf q : ℝ) + (d : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (hw q hq)
    _ = w q * (U.depthOf q : ℝ) + (d : ℝ) * w q := by ring

private theorem caseTwo_cost_diff_le_of_depths
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ T' : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α} {d₃ d₅ : ℕ}
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hm_dep : T'.depthOf m ≤ 1)
    (hs₁_dep : ∀ q ∈ (s.filter (· < r)).erase m, T'.depthOf q ≤ T₁.depthOf q + 3)
    (hs₃_dep : ∀ q ∈ eqGeKeys kind_i i (s.filter (r ≤ ·)), T'.depthOf q ≤ T₃.depthOf q + d₃)
    (hs₅_dep : ∀ q ∈ eqGeKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))),
      T'.depthOf q ≤ T₅.depthOf q + d₅)
    (hs₆_dep : ∀ q ∈ eqGeKeys kind_k k (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))),
      T'.depthOf q ≤ T₆.depthOf q + 4)
    (hs₇_dep : ∀ q ∈ neLtKeys kind_k k (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))),
      T'.depthOf q ≤ T₇.depthOf q + 4) :
    T'.cost w s - (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).cost w s ≤
      weight w ((s.filter (· < r)).erase m) - w m +
        ((d₃ : ℝ) - 2) * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) +
        ((d₅ : ℝ) - 3) * weight w (eqGeKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))) := by
  obtain ⟨⟨hm_lt, -⟩, -, -, -, -, -⟩ := caseTwo_structure hnorm
  have hm_mem : m ∈ s := (Finset.mem_filter.mp hm_lt).1
  have hs₂_sub : s.filter (r ≤ ·) ⊆ s := Finset.filter_subset _ _
  have hs₄_sub : neLtKeys kind_i i (s.filter (r ≤ ·)) ⊆ s :=
    Finset.Subset.trans (neLtKeys_subset _ _ _) hs₂_sub
  have hs₆₇_sub : neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))) ⊆ s :=
    Finset.Subset.trans (neLtKeys_subset _ _ _) hs₄_sub
  have hc₁ := cost_le_cost_add_mul_weight
    (fun q hq ↦ hw q (Finset.filter_subset _ _ (Finset.erase_subset _ _ hq))) 3 hs₁_dep
  have hc₃ := cost_le_cost_add_mul_weight
    (fun q hq ↦ hw q (hs₂_sub (eqGeKeys_subset _ _ _ hq))) d₃ hs₃_dep
  have hc₅ := cost_le_cost_add_mul_weight
    (fun q hq ↦ hw q (hs₄_sub (eqGeKeys_subset _ _ _ hq))) d₅ hs₅_dep
  have hc₆ := cost_le_cost_add_mul_weight
    (fun q hq ↦ hw q (hs₆₇_sub (eqGeKeys_subset _ _ _ hq))) 4 hs₆_dep
  have hc₇ := cost_le_cost_add_mul_weight
    (fun q hq ↦ hw q (hs₆₇_sub (neLtKeys_subset _ _ _ hq))) 4 hs₇_dep
  have hcm : w m * (T'.depthOf m : ℝ) ≤ w m * 1 :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hm_dep) (hw m hm_mem)
  have hT := caseTwo_cost_eq (w := w) hnorm
  have hT' := caseTwo_target_cost_eq T' (w := w) hnorm
  simp only [Nat.cast_ofNat] at hc₁ hc₆ hc₇
  linarith

/-- For any key-normalized four-level tree `ltNode r (.eqNode m (.leaf m) T₁) (mkNode kind_i i T₃
(mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))` on `s` with nonnegative weights `w`, if `T'` places
`m` at depth `≤ 1`, keys of `(s.filter (· < r)).erase m` at depth `≤ T₁.depthOf q + 3`, keys of
`eqGeKeys kind_i i (s.filter (r ≤ ·))` at depth `≤ T₃.depthOf q + 4`, keys routed to `T₅` at depth
`≤ T₅.depthOf q + 3`, and keys routed to `T₆` and `T₇` at depth `≤ T₆.depthOf q + 4` and
`≤ T₇.depthOf q + 4`, then the cost of `T'` minus the cost of the original tree is at most
`weight w ((s.filter (· < r)).erase m) - w m +`
`2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·)))`. -/
theorem caseTwo_cost_le_of_j1
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ T' : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (hnorm : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsNormalOn s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hm_dep : T'.depthOf m ≤ 1)
    (hs₁_dep : ∀ q ∈ (s.filter (· < r)).erase m, T'.depthOf q ≤ T₁.depthOf q + 3)
    (hs₃_dep : ∀ q ∈ eqGeKeys kind_i i (s.filter (r ≤ ·)), T'.depthOf q ≤ T₃.depthOf q + 4)
    (hs₅_dep : ∀ q ∈ eqGeKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))),
      T'.depthOf q ≤ T₅.depthOf q + 3)
    (hs₆_dep : ∀ q ∈ eqGeKeys kind_k k (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))),
      T'.depthOf q ≤ T₆.depthOf q + 4)
    (hs₇_dep : ∀ q ∈ neLtKeys kind_k k (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))),
      T'.depthOf q ≤ T₇.depthOf q + 4) :
    T'.cost w s -
        (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
          (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).cost w s ≤
      weight w ((s.filter (· < r)).erase m) - w m +
        2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) := by
  have h := caseTwo_cost_diff_le_of_depths hnorm hw hm_dep hs₁_dep hs₃_dep hs₅_dep hs₆_dep hs₇_dep
  simp only [Nat.cast_ofNat] at h
  dsimp only [caseTwoTree] at h
  linarith

/-- For any key-normalized optimal four-level tree `ltNode r (.eqNode m (.leaf m) T₁)
(mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))` on `(s, w)` with nonnegative
weights `w` and `kind_j = .eq`, if `T'` places `m` at depth `≤ 1`, keys of
`(s.filter (· < r)).erase m` at depth `≤ T₁.depthOf q + 3`, keys of
`eqGeKeys kind_i i (s.filter (r ≤ ·))` at depth `≤ T₃.depthOf q + 3`, and keys routed to `T₅`,
`T₆`, `T₇` at depth `≤ T₅.depthOf q + 4`, `≤ T₆.depthOf q + 4`, `≤ T₇.depthOf q + 4`, then the
cost change is at most
`weight w ((s.filter (· < r)).erase m) - w m +`
`2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·)))`. -/
theorem caseTwo_cost_le_of_j2
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ T' : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (hnorm : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsNormalOn s)
    (hopt : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hkind_j : kind_j = .eq)
    (hm_dep : T'.depthOf m ≤ 1)
    (hs₁_dep : ∀ q ∈ (s.filter (· < r)).erase m, T'.depthOf q ≤ T₁.depthOf q + 3)
    (hs₃_dep : ∀ q ∈ eqGeKeys kind_i i (s.filter (r ≤ ·)), T'.depthOf q ≤ T₃.depthOf q + 3)
    (hs₅_dep : ∀ q ∈ eqGeKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))),
      T'.depthOf q ≤ T₅.depthOf q + 4)
    (hs₆_dep : ∀ q ∈ eqGeKeys kind_k k (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))),
      T'.depthOf q ≤ T₆.depthOf q + 4)
    (hs₇_dep : ∀ q ∈ neLtKeys kind_k k (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))),
      T'.depthOf q ≤ T₇.depthOf q + 4) :
    T'.cost w s -
        (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
          (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).cost w s ≤
      weight w ((s.filter (· < r)).erase m) - w m +
        2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) := by
  subst hkind_j
  obtain ⟨-, ⟨hi_mem, hj_mem, -⟩, -, -, -, -⟩ := caseTwo_structure hnorm
  have hs₂_sub : s.filter (r ≤ ·) ⊆ s := Finset.filter_subset _ _
  have hR_irr : (mkNode kind_i i T₃ (mkNode .eq j T₅ (mkNode kind_k k T₆ T₇))).IsIrreducibleOn
      (s.filter (r ≤ ·)) :=
    (isIrreducibleOn_ltNode_iff.mp hnorm.isIrreducibleOn).2.2.2
  have hR_opt : (mkNode kind_i i T₃ (mkNode .eq j T₅ (mkNode kind_k k T₆ T₇))).IsOptimalOn
      w (s.filter (r ≤ ·)) := hopt.right_of_ltNode
  have hmono := hR_opt.hasMonotoneSideWeights hR_irr (fun q hq ↦ hw q (hs₂_sub hq))
  have hsw_neLt := hmono.neLt_sideWeight_le
  rw [sideWeight_mkNode] at hsw_neLt
  have hsw_le_s₃ : (mkNode kind_i i T₃ (mkNode .eq j T₅ (mkNode kind_k k T₆ T₇))).sideWeight
      w (s.filter (r ≤ ·)) ≤ weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) :=
    sideWeight_le_weight_eqGeKeys (fun _ ↦ hi_mem)
  have hs₅_eq : eqGeKeys .eq j (neLtKeys kind_i i (s.filter (r ≤ ·))) = {j} := by
    rw [eqGeKeys_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hj_mem h)]
  have hw₅_le : weight w (eqGeKeys .eq j (neLtKeys kind_i i (s.filter (r ≤ ·)))) ≤
      weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) := by
    rw [hs₅_eq, weight_singleton]
    exact le_trans hsw_neLt hsw_le_s₃
  have h := caseTwo_cost_diff_le_of_depths hnorm hw hm_dep hs₁_dep hs₃_dep hs₅_dep hs₆_dep hs₇_dep
  simp only [Nat.cast_ofNat] at h
  dsimp only [caseTwoTree] at h
  linarith

/-- Given a key-normalized optimal four-level tree `ltNode r (.eqNode m (.leaf m) T₁)
(mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))` on `(s, w)` with nonnegative
weights `w`, `(3 / 7 : ℝ) * weight w s ≤ w m`, and
`weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) < (1 / 3 : ℝ) * weight w (s.filter (r ≤ ·))`,
any tree `T'` whose cost change over the original tree is bounded above by
`weight w ((s.filter (· < r)).erase m) - w m + 2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·)))`
has cost on `s` no greater than that of the original tree. -/
theorem caseTwo_cost_le_zero_of_claim
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ T' : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (hnorm : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsNormalOn s)
    (hopt : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hm : (3 / 7 : ℝ) * weight w s ≤ w m)
    (hT₃ : weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) <
      (1 / 3 : ℝ) * weight w (s.filter (r ≤ ·)))
    (hclaim : T'.cost w s -
        (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
          (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).cost w s ≤
      weight w ((s.filter (· < r)).erase m) - w m +
        2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·)))) :
    T'.cost w s ≤
      (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
        (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).cost w s := by
  obtain ⟨⟨hm_lt, -⟩, -, -, -, -, -⟩ := caseTwo_structure hnorm
  have hmono := hopt.hasMonotoneSideWeights hnorm.isIrreducibleOn hw
  have hsw_left := (hasMonotoneSideWeights_ltNode_iff.mp hmono).1
  rw [sideWeight_eqNode] at hsw_left
  have hsw_right := sideWeight_ltNode_le_right r (.eqNode m (.leaf m) T₁)
    (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇))) w s
  rw [sideWeight_ltNode] at hsw_right
  have hm_le_s₂ : w m ≤ weight w (s.filter (r ≤ ·)) := le_trans hsw_left hsw_right
  have hw_r := weight_filter_lt_add_ge w r s
  have hw_lt := weight_erase_add hm_lt (w := w)
  have hw_s₂ := weight_eqGeKeys_add_neLtKeys w kind_i i (s.filter (r ≤ ·))
  linarith

private def caseTwoTarget (m r b₂ : α) (T₁ leftGe rightGe : TwoWaySearchTree α) :
    TwoWaySearchTree α :=
  .eqNode m (.leaf m) (.ltNode b₂ (.ltNode r T₁ leftGe) rightGe)

private def tailSub (kind_k : TestKind) (T₆ T₇ : TwoWaySearchTree α) : TwoWaySearchTree α :=
  match kind_k with
  | .eq => T₇
  | .lt => T₆

private theorem eqGe_eq_leaf_of_eq {x : α} {eqGe : TwoWaySearchTree α} {t : Finset α}
    (hx : x ∈ t) (hnorm : eqGe.IsNormalOn (eqGeKeys .eq x t)) :
    eqGeKeys .eq x t = {x} ∧ eqGe = .leaf x := by
  have h1 : eqGeKeys .eq x t = {x} := by
    rw [eqGeKeys_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
  rw [h1] at hnorm
  exact ⟨h1, hnorm.eq_leaf_singleton⟩

private theorem mem_neLtKeys_of_lt {kind : TestKind} {a q : α} {t : Finset α}
    (hq : q ∈ t) (hlt : q < a) : q ∈ neLtKeys kind a t := by
  rw [mem_neLtKeys]
  cases kind
  · exact ⟨hq, ne_of_lt hlt⟩
  · exact ⟨hq, hlt⟩

private theorem lt_of_lt_of_mem_eqGeKeys {kind : TestKind} {a b q : α} {t : Finset α}
    (hab : a < b) (hq : q ∈ eqGeKeys kind b t) : a < q := by
  rw [mem_eqGeKeys] at hq
  cases kind
  · exact hq.2 ▸ hab
  · exact lt_of_lt_of_le hab hq.2

private theorem mem_eqGeKeys_or_mem_neLtKeys {kind : TestKind} {a q : α} {t : Finset α}
    (hq : q ∈ t) : q ∈ eqGeKeys kind a t ∨ q ∈ neLtKeys kind a t := by
  rw [← Finset.mem_union, eqGeKeys_union_neLtKeys]
  exact hq

private theorem search_mkNode_of_mem_eqGe {kind : TestKind} {k : α}
    {eqGe neLt : TwoWaySearchTree α} {t : Finset α} {q : α} (hq : q ∈ eqGeKeys kind k t) :
    (mkNode kind k eqGe neLt).search q = eqGe.search q := by
  rw [mem_eqGeKeys] at hq
  rw [search_mkNode]
  cases kind
  · simp [hq.2]
  · simp [not_lt_of_ge hq.2]

private theorem search_mkNode_of_mem_neLt {kind : TestKind} {k : α}
    {eqGe neLt : TwoWaySearchTree α} {t : Finset α} {q : α} (hq : q ∈ neLtKeys kind k t) :
    (mkNode kind k eqGe neLt).search q = neLt.search q := by
  rw [mem_neLtKeys] at hq
  rw [search_mkNode]
  cases kind
  · simp [hq.2]
  · simp [hq.2]

private theorem depthOf_mkNode_of_mem_eqGe {kind : TestKind} {k : α}
    {eqGe neLt : TwoWaySearchTree α} {t : Finset α} {q : α} (hq : q ∈ eqGeKeys kind k t) :
    (mkNode kind k eqGe neLt).depthOf q = eqGe.depthOf q + 1 := by
  rw [mem_eqGeKeys] at hq
  rw [depthOf_mkNode]
  cases kind
  · simp [hq.2, Nat.add_comm]
  · simp [not_lt_of_ge hq.2, Nat.add_comm]

private theorem depthOf_mkNode_of_mem_neLt {kind : TestKind} {k : α}
    {eqGe neLt : TwoWaySearchTree α} {t : Finset α} {q : α} (hq : q ∈ neLtKeys kind k t) :
    (mkNode kind k eqGe neLt).depthOf q = neLt.depthOf q + 1 := by
  rw [mem_neLtKeys] at hq
  rw [depthOf_mkNode]
  cases kind
  · simp [hq.2, Nat.add_comm]
  · simp [hq.2, Nat.add_comm]

private theorem tailSub_search_eq {kind_k : TestKind} {k q : α} {T₆ T₇ : TwoWaySearchTree α}
    {s₆₇ : Finset α} (hT₆ : T₆.IsSearchTreeOn (eqGeKeys kind_k k s₆₇))
    (hT₇ : T₇.IsSearchTreeOn (neLtKeys kind_k k s₆₇)) (hkq : k < q) (hq : q ∈ s₆₇) :
    (tailSub kind_k T₆ T₇).search q = q := by
  cases kind_k
  · exact isSearchTreeOn_iff.mp hT₇ q (mem_neLtKeys.mpr ⟨hq, ne_of_gt hkq⟩)
  · exact isSearchTreeOn_iff.mp hT₆ q (mem_eqGeKeys.mpr ⟨hq, le_of_lt hkq⟩)

private theorem tailSub_depthOf_eqGe {kind_k : TestKind} {k q : α} {T₆ T₇ : TwoWaySearchTree α}
    {s₆₇ : Finset α} (hkq : k < q) (hq : q ∈ eqGeKeys kind_k k s₆₇) :
    (tailSub kind_k T₆ T₇).depthOf q = T₆.depthOf q := by
  rw [mem_eqGeKeys] at hq
  cases kind_k
  · exact absurd hq.2 (ne_of_gt hkq)
  · rfl

private theorem tailSub_depthOf_neLt {kind_k : TestKind} {k q : α} {T₆ T₇ : TwoWaySearchTree α}
    {s₆₇ : Finset α} (hkq : k < q) (hq : q ∈ neLtKeys kind_k k s₆₇) :
    (tailSub kind_k T₆ T₇).depthOf q = T₇.depthOf q := by
  rw [mem_neLtKeys] at hq
  cases kind_k
  · rfl
  · exact absurd hq.2 (not_lt_of_gt hkq)

private theorem caseTwoTarget_isSearchTreeOn
    {m r b₂ : α} {T₁ leftGe rightGe : TwoWaySearchTree α} {s : Finset α}
    (hr_b₂ : r < b₂)
    (hT₁ : T₁.IsSearchTreeOn ((s.filter (· < r)).erase m))
    (hleft : leftGe.IsSearchTreeOn ((s.filter (r ≤ ·)).filter (· < b₂)))
    (hright : rightGe.IsSearchTreeOn ((s.filter (r ≤ ·)).filter (b₂ ≤ ·))) :
    (caseTwoTarget m r b₂ T₁ leftGe rightGe).IsSearchTreeOn s := by
  rw [isSearchTreeOn_iff]
  intro q hqs
  dsimp only [caseTwoTarget]
  rw [search_eqNode]
  by_cases hqm : q = m
  · subst hqm; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqm), search_ltNode]
    rcases lt_or_ge q r with hqr | hrq
    · have hqb₂ : q < b₂ := lt_trans hqr hr_b₂
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqb₂ h), search_ltNode,
        ite_eq_left_iff.mpr (fun h ↦ absurd hqr h)]
      exact isSearchTreeOn_iff.mp hT₁ q
        (Finset.mem_erase.mpr ⟨hqm, Finset.mem_filter.mpr ⟨hqs, hqr⟩⟩)
    · rcases lt_or_ge q b₂ with hqb₂ | hb₂q
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqb₂ h), search_ltNode,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge hrq))]
        exact isSearchTreeOn_iff.mp hleft q
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqs, hrq⟩, hqb₂⟩)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge hb₂q))]
        exact isSearchTreeOn_iff.mp hright q
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqs, hrq⟩, hb₂q⟩)

private theorem caseTwoTarget_depthOf_m (m r b₂ : α) (T₁ leftGe rightGe : TwoWaySearchTree α) :
    (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf m = 1 := by
  dsimp only [caseTwoTarget]
  rw [depthOf_eqNode]
  simp

private theorem caseTwoTarget_depthOf_s₁
    {m r b₂ : α} {T₁ leftGe rightGe : TwoWaySearchTree α} {s : Finset α}
    (hr_b₂ : r < b₂) {q : α} (hq : q ∈ (s.filter (· < r)).erase m) :
    (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf q = T₁.depthOf q + 3 := by
  obtain ⟨hqm, hq_filt⟩ := Finset.mem_erase.mp hq
  have hqr : q < r := (Finset.mem_filter.mp hq_filt).2
  have hqb₂ : q < b₂ := lt_trans hqr hr_b₂
  dsimp only [caseTwoTarget]
  rw [depthOf_eqNode, ite_eq_right_iff.mpr (fun h ↦ absurd h hqm),
    depthOf_ltNode, ite_eq_left_iff.mpr (fun h ↦ absurd hqb₂ h),
    depthOf_ltNode, ite_eq_left_iff.mpr (fun h ↦ absurd hqr h)]
  omega

private theorem caseTwoTarget_depthOf_lt
    {m r b₂ : α} {T₁ leftGe rightGe : TwoWaySearchTree α} {s : Finset α}
    (hm_lt : m < r) {q : α} (hq : q ∈ s.filter (r ≤ ·)) (hqb₂ : q < b₂) :
    (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf q = leftGe.depthOf q + 3 := by
  have hrq : r ≤ q := (Finset.mem_filter.mp hq).2
  have hqm : q ≠ m := ne_of_gt (lt_of_lt_of_le hm_lt hrq)
  dsimp only [caseTwoTarget]
  rw [depthOf_eqNode, ite_eq_right_iff.mpr (fun h ↦ absurd h hqm),
    depthOf_ltNode, ite_eq_left_iff.mpr (fun h ↦ absurd hqb₂ h),
    depthOf_ltNode, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge hrq))]
  omega

private theorem caseTwoTarget_depthOf_ge
    {m r b₂ : α} {T₁ leftGe rightGe : TwoWaySearchTree α} {s : Finset α}
    (hm_lt : m < r) {q : α} (hq : q ∈ s.filter (r ≤ ·)) (hb₂q : b₂ ≤ q) :
    (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf q = rightGe.depthOf q + 2 := by
  have hrq : r ≤ q := (Finset.mem_filter.mp hq).2
  have hqm : q ≠ m := ne_of_gt (lt_of_lt_of_le hm_lt hrq)
  dsimp only [caseTwoTarget]
  rw [depthOf_eqNode, ite_eq_right_iff.mpr (fun h ↦ absurd h hqm),
    depthOf_ltNode, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge hb₂q))]
  omega

private theorem depthOf_eqNode_self (b : α) (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.eqNode b l r).depthOf b = l.depthOf b + 1 := by
  rw [depthOf_eqNode, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; omega

private theorem depthOf_eqNode_of_ne {b q : α} (hq : q ≠ b) (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.eqNode b l r).depthOf q = r.depthOf q + 1 := by
  rw [depthOf_eqNode, ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]; omega

private theorem search_eqNode_leaf_of {b q : α} {R : TwoWaySearchTree α}
    (h : q ≠ b → R.search q = q) :
    (TwoWaySearchTree.eqNode b (.leaf b) R).search q = q := by
  rw [search_eqNode]
  by_cases hqb : q = b
  · subst hqb; simp
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hqb)]; exact h hqb

private abbrev CaseTwoGoal (r m : α) (kind_i : TestKind) (i : α) (kind_j : TestKind) (j : α)
    (kind_k : TestKind) (k : α) (T₁ T₃ T₅ T₆ T₇ : TwoWaySearchTree α)
    (w : α → ℝ) (s : Finset α) : Prop :=
  ∃ T' : TwoWaySearchTree α, T'.IsSearchTreeOn s ∧
    T'.cost w s - (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).cost w s ≤
      weight w ((s.filter (· < r)).erase m) - w m +
        2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) ∧
    ∃ l r', T' = .eqNode m l r'

private theorem rightGe_mkNode_isSearchTreeOn
    {kind : TestKind} {b b₂ : α} {S R : TwoWaySearchTree α} (s₂ t : Finset α)
    (hS : S.IsSearchTreeOn (eqGeKeys kind b t))
    (hR : ∀ q ∈ s₂, b₂ ≤ q → q ∈ neLtKeys kind b t → R.search q = q)
    (hmem : ∀ q ∈ s₂, b₂ ≤ q → q ∈ t) :
    (mkNode kind b S R).IsSearchTreeOn (s₂.filter (b₂ ≤ ·)) := by
  rw [isSearchTreeOn_iff]
  intro q hq
  obtain ⟨hq₂, hb₂q⟩ := Finset.mem_filter.mp hq
  rcases mem_eqGeKeys_or_mem_neLtKeys (kind := kind) (a := b) (hmem q hq₂ hb₂q) with h1 | h2
  · rw [search_mkNode_of_mem_eqGe h1]; exact isSearchTreeOn_iff.mp hS q h1
  · rw [search_mkNode_of_mem_neLt h2]; exact hR q hq₂ hb₂q h2

private theorem rightGe_eq_k_isSearchTreeOn
    {kind_k : TestKind} {k b₂ : α} {T₆ T₇ : TwoWaySearchTree α} {s₂ s₆₇ : Finset α}
    (hT₆ : T₆.IsSearchTreeOn (eqGeKeys kind_k k s₆₇))
    (hT₇ : T₇.IsSearchTreeOn (neLtKeys kind_k k s₆₇))
    (hmem : ∀ q ∈ s₂, b₂ ≤ q → q ≠ b₂ → q ∈ s₆₇) :
    (TwoWaySearchTree.eqNode b₂ (.leaf b₂) (mkNode kind_k k T₆ T₇)).IsSearchTreeOn
      (s₂.filter (b₂ ≤ ·)) := by
  have hst : (mkNode kind_k k T₆ T₇).IsSearchTreeOn s₆₇ :=
    isSearchTreeOn_mkNode_iff.mpr ⟨hT₆, hT₇⟩
  rw [isSearchTreeOn_iff]
  intro q hq
  obtain ⟨hq₂, hb₂q⟩ := Finset.mem_filter.mp hq
  rw [search_eqNode]
  by_cases hqb₂ : q = b₂
  · subst hqb₂; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqb₂)]
    exact isSearchTreeOn_iff.mp hst q (hmem q hq₂ hb₂q hqb₂)

section SubcasePrivate
variable {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
  {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}

private theorem caseTwo_target_j1_goal {b₂ : α} {leftGe rightGe : TwoWaySearchTree α}
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hw : ∀ q ∈ s, 0 ≤ w q) (hr_b₂ : r < b₂)
    (hleft : leftGe.IsSearchTreeOn ((s.filter (r ≤ ·)).filter (· < b₂)))
    (hright : rightGe.IsSearchTreeOn ((s.filter (r ≤ ·)).filter (b₂ ≤ ·)))
    (hs₃_dep : ∀ q ∈ eqGeKeys kind_i i (s.filter (r ≤ ·)),
      (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf q ≤ T₃.depthOf q + 4)
    (hs₅_dep : ∀ q ∈ eqGeKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))),
      (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf q ≤ T₅.depthOf q + 3)
    (hs₆_dep : ∀ q ∈ eqGeKeys kind_k k
        (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))),
      (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf q ≤ T₆.depthOf q + 4)
    (hs₇_dep : ∀ q ∈ neLtKeys kind_k k
        (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))),
      (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf q ≤ T₇.depthOf q + 4) :
    CaseTwoGoal r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇ w s := by
  obtain ⟨⟨-, hT₁_norm⟩, -, -, -, -, -⟩ := caseTwo_structure hnorm
  refine ⟨caseTwoTarget m r b₂ T₁ leftGe rightGe,
    caseTwoTarget_isSearchTreeOn hr_b₂ hT₁_norm.isSearchTreeOn hleft hright,
    caseTwo_cost_le_of_j1 hnorm hw (le_of_eq (caseTwoTarget_depthOf_m m r b₂ T₁ leftGe rightGe))
      (fun q hq ↦ le_of_eq (caseTwoTarget_depthOf_s₁ hr_b₂ hq))
      hs₃_dep hs₅_dep hs₆_dep hs₇_dep,
    .leaf m, .ltNode b₂ (.ltNode r T₁ leftGe) rightGe, rfl⟩

private theorem caseTwo_target_j2_goal {b₂ : α} {leftGe rightGe : TwoWaySearchTree α}
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hopt : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q) (hr_b₂ : r < b₂) (hkind_j : kind_j = .eq)
    (hleft : leftGe.IsSearchTreeOn ((s.filter (r ≤ ·)).filter (· < b₂)))
    (hright : rightGe.IsSearchTreeOn ((s.filter (r ≤ ·)).filter (b₂ ≤ ·)))
    (hs₃_dep : ∀ q ∈ eqGeKeys kind_i i (s.filter (r ≤ ·)),
      (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf q ≤ T₃.depthOf q + 3)
    (hs₅_dep : ∀ q ∈ eqGeKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·))),
      (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf q ≤ T₅.depthOf q + 4)
    (hs₆_dep : ∀ q ∈ eqGeKeys kind_k k
        (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))),
      (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf q ≤ T₆.depthOf q + 4)
    (hs₇_dep : ∀ q ∈ neLtKeys kind_k k
        (neLtKeys kind_j j (neLtKeys kind_i i (s.filter (r ≤ ·)))),
      (caseTwoTarget m r b₂ T₁ leftGe rightGe).depthOf q ≤ T₇.depthOf q + 4) :
    CaseTwoGoal r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇ w s := by
  obtain ⟨⟨-, hT₁_norm⟩, -, -, -, -, -⟩ := caseTwo_structure hnorm
  refine ⟨caseTwoTarget m r b₂ T₁ leftGe rightGe,
    caseTwoTarget_isSearchTreeOn hr_b₂ hT₁_norm.isSearchTreeOn hleft hright,
    caseTwo_cost_le_of_j2 hnorm hopt hw hkind_j
      (le_of_eq (caseTwoTarget_depthOf_m m r b₂ T₁ leftGe rightGe))
      (fun q hq ↦ le_of_eq (caseTwoTarget_depthOf_s₁ hr_b₂ hq))
      hs₃_dep hs₅_dep hs₆_dep hs₇_dep,
    .leaf m, .ltNode b₂ (.ltNode r T₁ leftGe) rightGe, rfl⟩

private theorem leftGe_k_isSearchTreeOn {s₂ : Finset α}
    (hT₆ : T₆.IsSearchTreeOn (eqGeKeys kind_k k (neLtKeys kind_j j (neLtKeys kind_i i s₂))))
    (hT₇ : T₇.IsSearchTreeOn (neLtKeys kind_k k (neLtKeys kind_j j (neLtKeys kind_i i s₂))))
    {b₂ : α} (hb₂i : b₂ ≤ i) (hb₂j : b₂ ≤ j) :
    (mkNode kind_k k T₆ T₇).IsSearchTreeOn (s₂.filter (· < b₂)) := by
  refine isSearchTreeOn_mono (fun q hq ↦ ?_) (isSearchTreeOn_mkNode_iff.mpr ⟨hT₆, hT₇⟩)
  obtain ⟨hq₂, hqb₂⟩ := Finset.mem_filter.mp hq
  exact mem_neLtKeys_of_lt (mem_neLtKeys_of_lt hq₂ (lt_of_lt_of_le hqb₂ hb₂i))
    (lt_of_lt_of_le hqb₂ hb₂j)

private theorem leftGe_i_isSearchTreeOn {s₂ : Finset α} (hkind_i : kind_i = .eq)
    (hT₇ : T₇.IsSearchTreeOn (neLtKeys kind_k k (neLtKeys kind_j j (neLtKeys kind_i i s₂))))
    {b₂ : α} (hb₂j : b₂ ≤ j) (hb₂k : b₂ ≤ k) :
    (TwoWaySearchTree.eqNode i (.leaf i) T₇).IsSearchTreeOn (s₂.filter (· < b₂)) := by
  subst hkind_i
  rw [isSearchTreeOn_iff]
  intro q hq
  obtain ⟨hq₂, hqb₂⟩ := Finset.mem_filter.mp hq
  rw [search_eqNode]
  by_cases hqi : q = i
  · subst hqi; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqi)]
    have hq₆₇ := mem_neLtKeys_of_lt (kind := kind_j)
      ((mem_neLtKeys (kind := .eq)).mpr ⟨hq₂, hqi⟩) (lt_of_lt_of_le hqb₂ hb₂j)
    exact isSearchTreeOn_iff.mp hT₇ q
      (mem_neLtKeys_of_lt (kind := kind_k) hq₆₇ (lt_of_lt_of_le hqb₂ hb₂k))

private theorem leftGe_j_isSearchTreeOn {s₂ : Finset α} (hkind_j : kind_j = .eq)
    (hT₇ : T₇.IsSearchTreeOn (neLtKeys kind_k k (neLtKeys kind_j j (neLtKeys kind_i i s₂))))
    {b₂ : α} (hb₂i : b₂ ≤ i) (hb₂k : b₂ ≤ k) :
    (TwoWaySearchTree.eqNode j (.leaf j) T₇).IsSearchTreeOn (s₂.filter (· < b₂)) := by
  subst hkind_j
  rw [isSearchTreeOn_iff]
  intro q hq
  obtain ⟨hq₂, hqb₂⟩ := Finset.mem_filter.mp hq
  rw [search_eqNode]
  by_cases hqj : q = j
  · subst hqj; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqj)]
    have hq₄ := mem_neLtKeys_of_lt (kind := kind_i) hq₂ (lt_of_lt_of_le hqb₂ hb₂i)
    exact isSearchTreeOn_iff.mp hT₇ q (mem_neLtKeys_of_lt (kind := kind_k)
      (mem_neLtKeys.mpr ⟨hq₄, hqj⟩) (lt_of_lt_of_le hqb₂ hb₂k))

private theorem depthOf_target_right_mkNode_eqGe
    {b₂ : α} {leftGe S R : TwoWaySearchTree α} {t : Finset α} {kind : TestKind} {b q : α}
    (hm_lt : m < r) (hq₂ : q ∈ s.filter (r ≤ ·)) (hb₂q : b₂ ≤ q) (hq_eq : q ∈ eqGeKeys kind b t) :
    (caseTwoTarget m r b₂ T₁ leftGe (mkNode kind b S R)).depthOf q ≤ S.depthOf q + 3 := by
  rw [caseTwoTarget_depthOf_ge hm_lt hq₂ hb₂q, depthOf_mkNode_of_mem_eqGe hq_eq]

private theorem depthOf_target_tailSub_s₆ {b₂ b q : α} {kind : TestKind} {S : TwoWaySearchTree α}
    {s₆₇ t : Finset α} (hm_lt : m < r) (hkb₂ : k < b₂) (hq : q ∈ eqGeKeys kind_k k s₆₇)
    (hq₂ : q ∈ s.filter (r ≤ ·)) (h_ge : b₂ ≤ q → q ∈ neLtKeys kind b t ∧ q ≠ b₂) :
    (caseTwoTarget m r b₂ T₁ (mkNode kind_k k T₆ T₇)
      (mkNode kind b S (.eqNode b₂ (.leaf b₂) (tailSub kind_k T₆ T₇)))).depthOf q ≤
      T₆.depthOf q + 4 := by
  rcases lt_or_ge q b₂ with hqb₂ | hb₂q
  · rw [caseTwoTarget_depthOf_lt hm_lt hq₂ hqb₂, depthOf_mkNode_of_mem_eqGe hq]
  · obtain ⟨hq_ne, hqb₂_ne⟩ := h_ge hb₂q
    rw [caseTwoTarget_depthOf_ge hm_lt hq₂ hb₂q, depthOf_mkNode_of_mem_neLt hq_ne,
      depthOf_eqNode_of_ne hqb₂_ne, tailSub_depthOf_eqGe (lt_of_lt_of_le hkb₂ hb₂q) hq]

private theorem depthOf_target_tailSub_s₇ {b₂ b q : α} {kind : TestKind} {S : TwoWaySearchTree α}
    {s₆₇ t : Finset α} (hm_lt : m < r) (hkb₂ : k < b₂) (hq : q ∈ neLtKeys kind_k k s₆₇)
    (hq₂ : q ∈ s.filter (r ≤ ·)) (h_ge : b₂ ≤ q → q ∈ neLtKeys kind b t ∧ q ≠ b₂) :
    (caseTwoTarget m r b₂ T₁ (mkNode kind_k k T₆ T₇)
      (mkNode kind b S (.eqNode b₂ (.leaf b₂) (tailSub kind_k T₆ T₇)))).depthOf q ≤
      T₇.depthOf q + 4 := by
  rcases lt_or_ge q b₂ with hqb₂ | hb₂q
  · rw [caseTwoTarget_depthOf_lt hm_lt hq₂ hqb₂, depthOf_mkNode_of_mem_neLt hq]
  · obtain ⟨hq_ne, hqb₂_ne⟩ := h_ge hb₂q
    rw [caseTwoTarget_depthOf_ge hm_lt hq₂ hb₂q, depthOf_mkNode_of_mem_neLt hq_ne,
      depthOf_eqNode_of_ne hqb₂_ne, tailSub_depthOf_neLt (lt_of_lt_of_le hkb₂ hb₂q) hq]

private theorem depthOf_target_left_eq_right_eq_k_s₇
    {b₁ b₂ q : α} {s₆₇ : Finset α} (hm_lt : m < r) (hq₂ : q ∈ s.filter (r ≤ ·))
    (hqb₁ : q ≠ b₁) (hqb₂ : q ≠ b₂) (hq₇ : q ∈ neLtKeys kind_k k s₆₇) :
    (caseTwoTarget m r b₂ T₁ (.eqNode b₁ (.leaf b₁) T₇)
      (.eqNode b₂ (.leaf b₂) (mkNode kind_k k T₆ T₇))).depthOf q ≤ T₇.depthOf q + 4 := by
  rcases lt_or_ge q b₂ with hlt | hge
  · rw [caseTwoTarget_depthOf_lt hm_lt hq₂ hlt, depthOf_eqNode_of_ne hqb₁]
  · rw [caseTwoTarget_depthOf_ge hm_lt hq₂ hge, depthOf_eqNode_of_ne hqb₂,
      depthOf_mkNode_of_mem_neLt hq₇]

private theorem depthOf_target_left_eq_right_mkNode_eq_s₇
    {b₁ b q : α} {kind : TestKind} {S : TwoWaySearchTree α} {t : Finset α}
    (hm_lt : m < r) (hq₂ : q ∈ s.filter (r ≤ ·)) (hqb₁ : q ≠ b₁) (hqk : q ≠ k)
    (hq_ne : q ∈ neLtKeys kind b t) :
    (caseTwoTarget m r k T₁ (.eqNode b₁ (.leaf b₁) T₇)
      (mkNode kind b S (.eqNode k (.leaf k) T₇))).depthOf q ≤ T₇.depthOf q + 4 := by
  rcases lt_or_ge q k with hlt | hge
  · rw [caseTwoTarget_depthOf_lt hm_lt hq₂ hlt, depthOf_eqNode_of_ne hqb₁]
  · rw [caseTwoTarget_depthOf_ge hm_lt hq₂ hge, depthOf_mkNode_of_mem_neLt hq_ne,
      depthOf_eqNode_of_ne hqk]

private theorem caseTwo_subcase1_j
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hw : ∀ q ∈ s, 0 ≤ w q) (hkj : k < j) (hji : j < i) (hkind_j : kind_j = .lt) :
    CaseTwoGoal r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇ w s := by
  subst hkind_j
  obtain ⟨⟨hm_lt, -⟩, -, ⟨hT₃_norm, hT₅_norm, hT₆_norm, hT₇_norm⟩, -, ⟨-, -, hrk⟩, -⟩ :=
    caseTwo_structure hnorm
  have hm_lt_r : m < r := (Finset.mem_filter.mp hm_lt).2
  have hleft := leftGe_k_isSearchTreeOn hT₆_norm.isSearchTreeOn hT₇_norm.isSearchTreeOn
    (le_of_lt hji) le_rfl
  have hright := rightGe_mkNode_isSearchTreeOn (kind := kind_i) (b := i) (b₂ := j)
    (s.filter (r ≤ ·)) (s.filter (r ≤ ·)) hT₃_norm.isSearchTreeOn
    (fun q _ hjq hq₄ ↦
      isSearchTreeOn_iff.mp hT₅_norm.isSearchTreeOn q (mem_eqGeKeys.mpr ⟨hq₄, hjq⟩))
    (fun _ hq₂ _ ↦ hq₂)
  refine caseTwo_target_j1_goal hnorm hw (lt_of_le_of_lt hrk hkj) hleft hright ?_ ?_ ?_ ?_
  · intro q hq
    exact le_trans (depthOf_target_right_mkNode_eqGe hm_lt_r (eqGeKeys_subset _ _ _ hq)
      (le_of_lt (lt_of_lt_of_mem_eqGeKeys hji hq)) hq) (Nat.le_add_right _ 1)
  · intro q hq
    have hq₄ := eqGeKeys_subset _ _ _ hq
    rw [caseTwoTarget_depthOf_ge hm_lt_r (neLtKeys_subset _ _ _ hq₄) (mem_eqGeKeys.mp hq).2,
      depthOf_mkNode_of_mem_neLt hq₄]
  · intro q hq
    have hq₆₇ := eqGeKeys_subset _ _ _ hq
    rw [caseTwoTarget_depthOf_lt hm_lt_r (neLtKeys_subset _ _ _ (neLtKeys_subset _ _ _ hq₆₇))
      (mem_neLtKeys.mp hq₆₇).2, depthOf_mkNode_of_mem_eqGe hq]
  · intro q hq
    have hq₆₇ := neLtKeys_subset _ _ _ hq
    rw [caseTwoTarget_depthOf_lt hm_lt_r (neLtKeys_subset _ _ _ (neLtKeys_subset _ _ _ hq₆₇))
      (mem_neLtKeys.mp hq₆₇).2, depthOf_mkNode_of_mem_neLt hq]

private theorem caseTwo_subcase1_k_ij
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hik : i < k) (hkj : k < j) (hkind_i : kind_i = .eq) (hkind_k : kind_k = .lt) :
    CaseTwoGoal r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇ w s := by
  subst hkind_i hkind_k
  obtain ⟨⟨hm_lt, -⟩, ⟨hi_mem, -, -⟩, ⟨hT₃_norm, hT₅_norm, hT₆_norm, hT₇_norm⟩,
    -, ⟨hri, -, -⟩, -⟩ := caseTwo_structure hnorm
  have hm_lt_r : m < r := (Finset.mem_filter.mp hm_lt).2
  obtain ⟨hs₃_eq, hT₃_eq⟩ := eqGe_eq_leaf_of_eq hi_mem hT₃_norm
  have hleft := leftGe_i_isSearchTreeOn rfl hT₇_norm.isSearchTreeOn (le_of_lt hkj) le_rfl
  have hright := rightGe_mkNode_isSearchTreeOn (kind := kind_j) (b := j) (b₂ := k)
    (s.filter (r ≤ ·)) (neLtKeys .eq i (s.filter (r ≤ ·))) hT₅_norm.isSearchTreeOn
    (fun q _ hkq hq₆₇ ↦
      isSearchTreeOn_iff.mp hT₆_norm.isSearchTreeOn q (mem_eqGeKeys.mpr ⟨hq₆₇, hkq⟩))
    (fun _ hq₂ hkq ↦ mem_neLtKeys.mpr ⟨hq₂, ne_of_gt (lt_of_lt_of_le hik hkq)⟩)
  refine caseTwo_target_j1_goal hnorm hw (lt_of_le_of_lt hri hik) hleft hright ?_ ?_ ?_ ?_
  · intro q hq
    rw [hs₃_eq, Finset.mem_singleton] at hq; subst hq
    rw [caseTwoTarget_depthOf_lt hm_lt_r hi_mem hik, depthOf_eqNode_self, hT₃_eq, depthOf_leaf]
  · intro q hq
    exact depthOf_target_right_mkNode_eqGe hm_lt_r
      (neLtKeys_subset _ _ _ (eqGeKeys_subset _ _ _ hq))
      (le_of_lt (lt_of_lt_of_mem_eqGeKeys hkj hq)) hq
  · intro q hq
    have hq₆₇ := eqGeKeys_subset _ _ _ hq
    rw [caseTwoTarget_depthOf_ge hm_lt_r (neLtKeys_subset _ _ _ (neLtKeys_subset _ _ _ hq₆₇))
      (mem_eqGeKeys.mp hq).2, depthOf_mkNode_of_mem_neLt hq₆₇]; omega
  · intro q hq
    have hq₄ := neLtKeys_subset _ _ _ (neLtKeys_subset _ _ _ hq)
    rw [caseTwoTarget_depthOf_lt hm_lt_r (neLtKeys_subset _ _ _ hq₄) (mem_neLtKeys.mp hq).2,
      depthOf_eqNode_of_ne (mem_neLtKeys.mp hq₄).2]

private theorem caseTwo_subcase1_k_ji
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hopt : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hjk : j < k) (hki : k < i) (hkind_j : kind_j = .eq) (hkind_k : kind_k = .lt) :
    CaseTwoGoal r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇ w s := by
  subst hkind_j hkind_k
  obtain ⟨⟨hm_lt, -⟩, ⟨-, hj_mem, -⟩, ⟨hT₃_norm, hT₅_norm, hT₆_norm, hT₇_norm⟩,
    -, ⟨-, hrj, -⟩, -⟩ := caseTwo_structure hnorm
  have hm_lt_r : m < r := (Finset.mem_filter.mp hm_lt).2
  have hj_s₂ : j ∈ s.filter (r ≤ ·) := neLtKeys_subset _ _ _ hj_mem
  obtain ⟨hs₅_eq, hT₅_eq⟩ := eqGe_eq_leaf_of_eq hj_mem hT₅_norm
  have hleft := leftGe_j_isSearchTreeOn rfl hT₇_norm.isSearchTreeOn (le_of_lt hki) le_rfl
  have hright := rightGe_mkNode_isSearchTreeOn (kind := kind_i) (b := i) (b₂ := k)
    (s.filter (r ≤ ·)) (s.filter (r ≤ ·)) hT₃_norm.isSearchTreeOn
    (fun q _ hkq hq₄ ↦ isSearchTreeOn_iff.mp hT₆_norm.isSearchTreeOn q
      (mem_eqGeKeys.mpr ⟨mem_neLtKeys.mpr ⟨hq₄, ne_of_gt (lt_of_lt_of_le hjk hkq)⟩, hkq⟩))
    (fun _ hq₂ _ ↦ hq₂)
  refine caseTwo_target_j2_goal hnorm hopt hw (lt_of_le_of_lt hrj hjk) rfl hleft hright ?_ ?_ ?_ ?_
  · intro q hq
    exact depthOf_target_right_mkNode_eqGe hm_lt_r (eqGeKeys_subset _ _ _ hq)
      (le_of_lt (lt_of_lt_of_mem_eqGeKeys hki hq)) hq
  · intro q hq
    rw [hs₅_eq, Finset.mem_singleton] at hq; subst hq
    rw [caseTwoTarget_depthOf_lt hm_lt_r hj_s₂ hjk, depthOf_eqNode_self, hT₅_eq, depthOf_leaf]
  · intro q hq
    have hq₄ := neLtKeys_subset _ _ _ (eqGeKeys_subset _ _ _ hq)
    rw [caseTwoTarget_depthOf_ge hm_lt_r (neLtKeys_subset _ _ _ hq₄) (mem_eqGeKeys.mp hq).2,
      depthOf_mkNode_of_mem_neLt hq₄]; omega
  · intro q hq
    have hq₆₇ := neLtKeys_subset _ _ _ hq
    rw [caseTwoTarget_depthOf_lt hm_lt_r (neLtKeys_subset _ _ _ (neLtKeys_subset _ _ _ hq₆₇))
      (mem_neLtKeys.mp hq).2, depthOf_eqNode_of_ne (mem_neLtKeys.mp hq₆₇).2]

private theorem caseTwo_subcase2_j_lt_i_lt_k
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hopt : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q) (hji : j < i) (hik : i < k)
    (hkind_i : kind_i = .eq) (hkind_j : kind_j = .eq) :
    CaseTwoGoal r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇ w s := by
  subst hkind_i hkind_j
  obtain ⟨⟨hm_lt, -⟩, ⟨hi_mem, hj_mem, -⟩, ⟨hT₃_norm, hT₅_norm, hT₆_norm, hT₇_norm⟩,
    -, ⟨-, hrj, -⟩, -⟩ := caseTwo_structure hnorm
  have hm_lt_r : m < r := (Finset.mem_filter.mp hm_lt).2
  have hj_s₂ : j ∈ s.filter (r ≤ ·) := neLtKeys_subset _ _ _ hj_mem
  obtain ⟨hs₃_eq, hT₃_eq⟩ := eqGe_eq_leaf_of_eq hi_mem hT₃_norm
  obtain ⟨hs₅_eq, hT₅_eq⟩ := eqGe_eq_leaf_of_eq hj_mem hT₅_norm
  have hleft := leftGe_j_isSearchTreeOn rfl hT₇_norm.isSearchTreeOn le_rfl (le_of_lt hik)
  have hright := rightGe_eq_k_isSearchTreeOn hT₆_norm.isSearchTreeOn hT₇_norm.isSearchTreeOn
    fun q hq₂ hiq hqi ↦ mem_neLtKeys.mpr
      ⟨mem_neLtKeys.mpr ⟨hq₂, hqi⟩, ne_of_gt (lt_of_lt_of_le hji hiq)⟩
  refine caseTwo_target_j2_goal hnorm hopt hw (lt_of_le_of_lt hrj hji) rfl hleft hright ?_ ?_ ?_ ?_
  · intro q hq
    rw [hs₃_eq, Finset.mem_singleton] at hq; subst hq
    rw [caseTwoTarget_depthOf_ge hm_lt_r hi_mem le_rfl, depthOf_eqNode_self, hT₃_eq, depthOf_leaf]
  · intro q hq
    rw [hs₅_eq, Finset.mem_singleton] at hq; subst hq
    rw [caseTwoTarget_depthOf_lt hm_lt_r hj_s₂ hji, depthOf_eqNode_self, hT₅_eq, depthOf_leaf]
  · intro q hq
    have hq₂ := neLtKeys_subset _ _ _ (neLtKeys_subset _ _ _ (eqGeKeys_subset _ _ _ hq))
    have hiq : i < q := lt_of_lt_of_mem_eqGeKeys hik hq
    rw [caseTwoTarget_depthOf_ge hm_lt_r hq₂ (le_of_lt hiq), depthOf_eqNode_of_ne (ne_of_gt hiq),
      depthOf_mkNode_of_mem_eqGe hq]
  · intro q hq
    have hq₆₇ := neLtKeys_subset _ _ _ hq
    have hq₄ := neLtKeys_subset _ _ _ hq₆₇
    exact depthOf_target_left_eq_right_eq_k_s₇ hm_lt_r (neLtKeys_subset _ _ _ hq₄)
      (mem_neLtKeys.mp hq₆₇).2 (mem_neLtKeys.mp hq₄).2 hq

private theorem caseTwo_subcase2_i_lt_j_lt_k
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hw : ∀ q ∈ s, 0 ≤ w q) (hij : i < j) (hjk : j < k)
    (hkind_i : kind_i = .eq) (hkind_j : kind_j = .eq) :
    CaseTwoGoal r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇ w s := by
  subst hkind_i hkind_j
  obtain ⟨⟨hm_lt, -⟩, ⟨hi_mem, hj_mem, -⟩, ⟨hT₃_norm, hT₅_norm, hT₆_norm, hT₇_norm⟩,
    -, ⟨hri, -, -⟩, -⟩ := caseTwo_structure hnorm
  have hm_lt_r : m < r := (Finset.mem_filter.mp hm_lt).2
  have hj_s₂ : j ∈ s.filter (r ≤ ·) := neLtKeys_subset _ _ _ hj_mem
  obtain ⟨hs₃_eq, hT₃_eq⟩ := eqGe_eq_leaf_of_eq hi_mem hT₃_norm
  obtain ⟨hs₅_eq, hT₅_eq⟩ := eqGe_eq_leaf_of_eq hj_mem hT₅_norm
  have hleft := leftGe_i_isSearchTreeOn rfl hT₇_norm.isSearchTreeOn le_rfl (le_of_lt hjk)
  have hright := rightGe_eq_k_isSearchTreeOn hT₆_norm.isSearchTreeOn hT₇_norm.isSearchTreeOn
    fun q hq₂ hjq hqj ↦ mem_neLtKeys.mpr
      ⟨mem_neLtKeys.mpr ⟨hq₂, ne_of_gt (lt_of_lt_of_le hij hjq)⟩, hqj⟩
  refine caseTwo_target_j1_goal hnorm hw (lt_of_le_of_lt hri hij) hleft hright ?_ ?_ ?_ ?_
  · intro q hq
    rw [hs₃_eq, Finset.mem_singleton] at hq; subst hq
    rw [caseTwoTarget_depthOf_lt hm_lt_r hi_mem hij, depthOf_eqNode_self, hT₃_eq, depthOf_leaf]
  · intro q hq
    rw [hs₅_eq, Finset.mem_singleton] at hq; subst hq
    rw [caseTwoTarget_depthOf_ge hm_lt_r hj_s₂ le_rfl, depthOf_eqNode_self, hT₅_eq, depthOf_leaf]
  · intro q hq
    have hq₂ := neLtKeys_subset _ _ _ (neLtKeys_subset _ _ _ (eqGeKeys_subset _ _ _ hq))
    have hjq : j < q := lt_of_lt_of_mem_eqGeKeys hjk hq
    rw [caseTwoTarget_depthOf_ge hm_lt_r hq₂ (le_of_lt hjq), depthOf_eqNode_of_ne (ne_of_gt hjq),
      depthOf_mkNode_of_mem_eqGe hq]
  · intro q hq
    have hq₆₇ := neLtKeys_subset _ _ _ hq
    have hq₄ := neLtKeys_subset _ _ _ hq₆₇
    exact depthOf_target_left_eq_right_eq_k_s₇ hm_lt_r (neLtKeys_subset _ _ _ hq₄)
      (mem_neLtKeys.mp hq₄).2 (mem_neLtKeys.mp hq₆₇).2 hq

private theorem caseTwo_subcase2_k_lt_i_lt_j
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hw : ∀ q ∈ s, 0 ≤ w q) (hki : k < i) (hij : i < j) (hkind_i : kind_i = .eq) :
    CaseTwoGoal r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇ w s := by
  subst hkind_i
  obtain ⟨⟨hm_lt, -⟩, ⟨hi_mem, -, -⟩, ⟨hT₃_norm, hT₅_norm, hT₆_norm, hT₇_norm⟩,
    -, ⟨-, -, hrk⟩, -⟩ := caseTwo_structure hnorm
  have hm_lt_r : m < r := (Finset.mem_filter.mp hm_lt).2
  obtain ⟨hs₃_eq, hT₃_eq⟩ := eqGe_eq_leaf_of_eq hi_mem hT₃_norm
  have hleft := leftGe_k_isSearchTreeOn hT₆_norm.isSearchTreeOn hT₇_norm.isSearchTreeOn
    le_rfl (le_of_lt hij)
  have hright : (mkNode kind_j j T₅ (.eqNode i (.leaf i) (tailSub kind_k T₆ T₇))).IsSearchTreeOn
      ((s.filter (r ≤ ·)).filter (i ≤ ·)) := by
    rw [isSearchTreeOn_iff]
    intro q hq
    obtain ⟨hq₂, hiq⟩ := Finset.mem_filter.mp hq
    by_cases hqi : q = i
    · subst hqi; rw [search_mkNode]; cases kind_j <;> simp [hij, ne_of_lt hij]
    · have hq₄ := (mem_neLtKeys (kind := .eq)).mpr ⟨hq₂, hqi⟩
      rcases mem_eqGeKeys_or_mem_neLtKeys (kind := kind_j) (a := j) hq₄ with hq₅ | hq₆₇
      · rw [search_mkNode_of_mem_eqGe hq₅]
        exact isSearchTreeOn_iff.mp hT₅_norm.isSearchTreeOn q hq₅
      · rw [search_mkNode_of_mem_neLt hq₆₇, search_eqNode,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hqi)]
        exact tailSub_search_eq hT₆_norm.isSearchTreeOn hT₇_norm.isSearchTreeOn
          (lt_of_lt_of_le hki hiq) hq₆₇
  refine caseTwo_target_j1_goal hnorm hw (lt_of_le_of_lt hrk hki) hleft hright ?_ ?_ ?_ ?_
  · intro q hq
    rw [hs₃_eq, Finset.mem_singleton] at hq; subst hq
    rw [caseTwoTarget_depthOf_ge hm_lt_r hi_mem le_rfl, depthOf_mkNode]
    cases kind_j
    · simp only [ne_of_lt hij, ↓reduceIte, depthOf_eqNode_self, hT₃_eq, depthOf_leaf]; omega
    · simp only [hij, ↓reduceIte, depthOf_eqNode_self, hT₃_eq, depthOf_leaf]; omega
  · intro q hq
    exact depthOf_target_right_mkNode_eqGe hm_lt_r
      (neLtKeys_subset _ _ _ (eqGeKeys_subset _ _ _ hq))
      (le_of_lt (lt_of_lt_of_mem_eqGeKeys hij hq)) hq
  · intro q hq
    have hq₆₇ := eqGeKeys_subset _ _ _ hq
    have hq₄ := neLtKeys_subset _ _ _ hq₆₇
    exact depthOf_target_tailSub_s₆ hm_lt_r hki hq (neLtKeys_subset _ _ _ hq₄)
      fun _ ↦ ⟨hq₆₇, (mem_neLtKeys.mp hq₄).2⟩
  · intro q hq
    have hq₆₇ := neLtKeys_subset _ _ _ hq
    have hq₄ := neLtKeys_subset _ _ _ hq₆₇
    exact depthOf_target_tailSub_s₇ hm_lt_r hki hq (neLtKeys_subset _ _ _ hq₄)
      fun _ ↦ ⟨hq₆₇, (mem_neLtKeys.mp hq₄).2⟩

private theorem caseTwo_subcase2_k_lt_j_lt_i
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hopt : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q) (hkj : k < j) (hji : j < i) (hkind_j : kind_j = .eq) :
    CaseTwoGoal r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇ w s := by
  subst hkind_j
  obtain ⟨⟨hm_lt, -⟩, ⟨-, hj_mem, -⟩, ⟨hT₃_norm, hT₅_norm, hT₆_norm, hT₇_norm⟩,
    -, ⟨-, -, hrk⟩, -⟩ := caseTwo_structure hnorm
  have hm_lt_r : m < r := (Finset.mem_filter.mp hm_lt).2
  have hj_s₂ : j ∈ s.filter (r ≤ ·) := neLtKeys_subset _ _ _ hj_mem
  obtain ⟨hs₅_eq, hT₅_eq⟩ := eqGe_eq_leaf_of_eq hj_mem hT₅_norm
  have hleft := leftGe_k_isSearchTreeOn hT₆_norm.isSearchTreeOn hT₇_norm.isSearchTreeOn
    (le_of_lt hji) le_rfl
  have hright := rightGe_mkNode_isSearchTreeOn (kind := kind_i) (b := i) (b₂ := j)
    (R := .eqNode j (.leaf j) (tailSub kind_k T₆ T₇))
    (s.filter (r ≤ ·)) (s.filter (r ≤ ·)) hT₃_norm.isSearchTreeOn
    (fun q _ hjq hq₄ ↦ search_eqNode_leaf_of fun hqj ↦
      tailSub_search_eq hT₆_norm.isSearchTreeOn hT₇_norm.isSearchTreeOn
        (lt_of_lt_of_le hkj hjq) (mem_neLtKeys.mpr ⟨hq₄, hqj⟩))
    (fun _ hq₂ _ ↦ hq₂)
  refine caseTwo_target_j2_goal hnorm hopt hw (lt_of_le_of_lt hrk hkj) rfl hleft hright ?_ ?_ ?_ ?_
  · intro q hq
    exact depthOf_target_right_mkNode_eqGe hm_lt_r (eqGeKeys_subset _ _ _ hq)
      (le_of_lt (lt_of_lt_of_mem_eqGeKeys hji hq)) hq
  · intro q hq
    rw [hs₅_eq, Finset.mem_singleton] at hq; subst hq
    rw [caseTwoTarget_depthOf_ge hm_lt_r hj_s₂ le_rfl, depthOf_mkNode_of_mem_neLt hj_mem,
      depthOf_eqNode_self, hT₅_eq, depthOf_leaf]
  · intro q hq
    have hq₆₇ := eqGeKeys_subset _ _ _ hq
    have hq₄ := neLtKeys_subset _ _ _ hq₆₇
    exact depthOf_target_tailSub_s₆ hm_lt_r hkj hq (neLtKeys_subset _ _ _ hq₄)
      fun _ ↦ ⟨hq₄, (mem_neLtKeys.mp hq₆₇).2⟩
  · intro q hq
    have hq₆₇ := neLtKeys_subset _ _ _ hq
    have hq₄ := neLtKeys_subset _ _ _ hq₆₇
    exact depthOf_target_tailSub_s₇ hm_lt_r hkj hq (neLtKeys_subset _ _ _ hq₄)
      fun _ ↦ ⟨hq₄, (mem_neLtKeys.mp hq₆₇).2⟩

private theorem caseTwo_subcase2_i_lt_k_lt_j
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hik : i < k) (hkj : k < j) (hkind_i : kind_i = .eq) (hkind_k : kind_k = .eq) :
    CaseTwoGoal r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇ w s := by
  subst hkind_i hkind_k
  obtain ⟨⟨hm_lt, -⟩, ⟨hi_mem, -, hk_mem⟩, ⟨hT₃_norm, hT₅_norm, hT₆_norm, hT₇_norm⟩,
    -, ⟨hri, -, -⟩, -⟩ := caseTwo_structure hnorm
  have hm_lt_r : m < r := (Finset.mem_filter.mp hm_lt).2
  obtain ⟨hs₃_eq, hT₃_eq⟩ := eqGe_eq_leaf_of_eq hi_mem hT₃_norm
  obtain ⟨hs₆_eq, hT₆_eq⟩ := eqGe_eq_leaf_of_eq hk_mem hT₆_norm
  have hleft := leftGe_i_isSearchTreeOn rfl hT₇_norm.isSearchTreeOn (le_of_lt hkj) le_rfl
  have hright := rightGe_mkNode_isSearchTreeOn (kind := kind_j) (b := j) (b₂ := k)
    (R := .eqNode k (.leaf k) T₇)
    (s.filter (r ≤ ·)) (neLtKeys .eq i (s.filter (r ≤ ·))) hT₅_norm.isSearchTreeOn
    (fun q _ _ hq₆₇ ↦ search_eqNode_leaf_of fun hqk ↦
      isSearchTreeOn_iff.mp hT₇_norm.isSearchTreeOn q (mem_neLtKeys.mpr ⟨hq₆₇, hqk⟩))
    (fun _ hq₂ hkq ↦ mem_neLtKeys.mpr ⟨hq₂, ne_of_gt (lt_of_lt_of_le hik hkq)⟩)
  refine caseTwo_target_j1_goal hnorm hw (lt_of_le_of_lt hri hik) hleft hright ?_ ?_ ?_ ?_
  · intro q hq
    rw [hs₃_eq, Finset.mem_singleton] at hq; subst hq
    rw [caseTwoTarget_depthOf_lt hm_lt_r hi_mem hik, depthOf_eqNode_self, hT₃_eq, depthOf_leaf]
  · intro q hq
    exact depthOf_target_right_mkNode_eqGe hm_lt_r
      (neLtKeys_subset _ _ _ (eqGeKeys_subset _ _ _ hq))
      (le_of_lt (lt_of_lt_of_mem_eqGeKeys hkj hq)) hq
  · intro q hq
    rw [hs₆_eq, Finset.mem_singleton] at hq
    have hk_s₂ := neLtKeys_subset _ _ _ (neLtKeys_subset _ _ _ hk_mem)
    rw [hq, caseTwoTarget_depthOf_ge hm_lt_r hk_s₂ le_rfl, depthOf_mkNode_of_mem_neLt hk_mem,
      depthOf_eqNode_self, hT₆_eq, depthOf_leaf]
  · intro q hq
    have hq₆₇ := neLtKeys_subset _ _ _ hq
    have hq₄ := neLtKeys_subset _ _ _ hq₆₇
    exact depthOf_target_left_eq_right_mkNode_eq_s₇ hm_lt_r (neLtKeys_subset _ _ _ hq₄)
      (mem_neLtKeys.mp hq₄).2 (mem_neLtKeys.mp hq).2 hq₆₇

private theorem caseTwo_subcase2_j_lt_k_lt_i
    (hnorm : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsNormalOn s)
    (hopt : (caseTwoTree r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hjk : j < k) (hki : k < i) (hkind_j : kind_j = .eq) (hkind_k : kind_k = .eq) :
    CaseTwoGoal r m kind_i i kind_j j kind_k k T₁ T₃ T₅ T₆ T₇ w s := by
  subst hkind_j hkind_k
  obtain ⟨⟨hm_lt, -⟩, ⟨-, hj_mem, hk_mem⟩, ⟨hT₃_norm, hT₅_norm, hT₆_norm, hT₇_norm⟩,
    -, ⟨-, hrj, -⟩, -⟩ := caseTwo_structure hnorm
  have hm_lt_r : m < r := (Finset.mem_filter.mp hm_lt).2
  have hj_s₂ : j ∈ s.filter (r ≤ ·) := neLtKeys_subset _ _ _ hj_mem
  obtain ⟨hs₅_eq, hT₅_eq⟩ := eqGe_eq_leaf_of_eq hj_mem hT₅_norm
  obtain ⟨hs₆_eq, hT₆_eq⟩ := eqGe_eq_leaf_of_eq hk_mem hT₆_norm
  have hleft := leftGe_j_isSearchTreeOn rfl hT₇_norm.isSearchTreeOn (le_of_lt hki) le_rfl
  have hright := rightGe_mkNode_isSearchTreeOn (kind := kind_i) (b := i) (b₂ := k)
    (R := .eqNode k (.leaf k) T₇)
    (s.filter (r ≤ ·)) (s.filter (r ≤ ·)) hT₃_norm.isSearchTreeOn
    (fun q _ hkq hq₄ ↦ search_eqNode_leaf_of fun hqk ↦
      isSearchTreeOn_iff.mp hT₇_norm.isSearchTreeOn q (mem_neLtKeys.mpr
        ⟨(mem_neLtKeys (kind := .eq)).mpr ⟨hq₄, ne_of_gt (lt_of_lt_of_le hjk hkq)⟩, hqk⟩))
    (fun _ hq₂ _ ↦ hq₂)
  refine caseTwo_target_j2_goal hnorm hopt hw (lt_of_le_of_lt hrj hjk) rfl hleft hright ?_ ?_ ?_ ?_
  · intro q hq
    exact depthOf_target_right_mkNode_eqGe hm_lt_r (eqGeKeys_subset _ _ _ hq)
      (le_of_lt (lt_of_lt_of_mem_eqGeKeys hki hq)) hq
  · intro q hq
    rw [hs₅_eq, Finset.mem_singleton] at hq; subst hq
    rw [caseTwoTarget_depthOf_lt hm_lt_r hj_s₂ hjk, depthOf_eqNode_self, hT₅_eq, depthOf_leaf]
  · intro q hq
    rw [hs₆_eq, Finset.mem_singleton] at hq
    have hk_s₄ := neLtKeys_subset _ _ _ hk_mem
    rw [hq, caseTwoTarget_depthOf_ge hm_lt_r (neLtKeys_subset _ _ _ hk_s₄) le_rfl,
      depthOf_mkNode_of_mem_neLt hk_s₄, depthOf_eqNode_self, hT₆_eq, depthOf_leaf]
  · intro q hq
    have hq₆₇ := neLtKeys_subset _ _ _ hq
    have hq₄ := neLtKeys_subset _ _ _ hq₆₇
    exact depthOf_target_left_eq_right_mkNode_eq_s₇ hm_lt_r (neLtKeys_subset _ _ _ hq₄)
      (mem_neLtKeys.mp hq₆₇).2 (mem_neLtKeys.mp hq).2 hq₄

end SubcasePrivate

/-- For any key-normalized optimal four-level tree `ltNode r (.eqNode m (.leaf m) T₁)
(mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))` on `(s, w)` with nonnegative
weights `w` and `middleTestKind i j k kind_i kind_j kind_k = .lt`, there exists a valid search
tree `T'` on `s` rooted at `eqNode m` whose cost minus that of the original tree is at most
`weight w ((s.filter (· < r)).erase m) - w m +`
`2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·)))`. -/
theorem caseTwo_subcase1_exists_eqNode
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (hnorm : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsNormalOn s)
    (hopt : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hb₂ : middleTestKind i j k kind_i kind_j kind_k = .lt) :
    ∃ T' : TwoWaySearchTree α,
      T'.IsSearchTreeOn s ∧
      T'.cost w s -
          (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
            (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).cost w s ≤
        weight w ((s.filter (· < r)).erase m) - w m +
          2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) ∧
      ∃ l r', T' = .eqNode m l r' := by
  obtain ⟨-, -, -, ⟨-, hik, hjk⟩, -, ⟨hki_lt, hkj_lt⟩⟩ := caseTwo_structure hnorm
  rw [middleTestKind_def] at hb₂
  split_ifs at hb₂ with h1 h2 h3 h4 h5
  · exact absurd (hki_lt hb₂).1 (not_lt_of_ge h1)
  · have hik' : i < k := lt_of_not_ge h2
    have hki_eq : kind_i = .eq := by
      cases kind_i
      · rfl
      · exact absurd (hki_lt rfl).2 (not_lt_of_gt hik')
    exact caseTwo_subcase1_k_ij hnorm hw hik' (lt_of_le_of_ne h3 hjk.symm) hki_eq hb₂
  · exact absurd (hkj_lt hb₂) (not_lt_of_ge (le_of_not_ge h3))
  · exact caseTwo_subcase1_j hnorm hw (lt_of_le_of_ne h4 hjk.symm) (lt_of_not_ge h1) hb₂
  · have hjk' : j < k := lt_of_not_ge h4
    have hkj_eq : kind_j = .eq := by
      cases kind_j
      · rfl
      · exact absurd (hkj_lt rfl) (not_lt_of_gt hjk')
    exact caseTwo_subcase1_k_ji hnorm hopt hw hjk' (lt_of_le_of_ne h5 hik.symm) hkj_eq hb₂
  · exact absurd (hki_lt hb₂).2 (not_lt_of_gt (lt_of_not_ge h5))

/-- For any key-normalized optimal four-level tree `ltNode r (.eqNode m (.leaf m) T₁)
(mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))` on `(s, w)` with nonnegative
weights `w` and `middleTestKind i j k kind_i kind_j kind_k = .eq`, there exists a valid search
tree `T'` on `s` rooted at `eqNode m` whose cost minus that of the original tree is at most
`weight w ((s.filter (· < r)).erase m) - w m +`
`2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·)))`. -/
theorem caseTwo_subcase2_exists_eqNode
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (hnorm : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsNormalOn s)
    (hopt : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hb₂ : middleTestKind i j k kind_i kind_j kind_k = .eq) :
    ∃ T' : TwoWaySearchTree α,
      T'.IsSearchTreeOn s ∧
      T'.cost w s -
          (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
            (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).cost w s ≤
        weight w ((s.filter (· < r)).erase m) - w m +
          2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) ∧
      ∃ l r', T' = .eqNode m l r' := by
  obtain ⟨-, -, -, ⟨hij, hik, hjk⟩, -, ⟨hki_lt, hkj_lt⟩⟩ := caseTwo_structure hnorm
  rw [middleTestKind_def] at hb₂
  split_ifs at hb₂ with h1 h2 h3 h4 h5
  · have hki' : k < i := lt_of_le_of_ne h2 hik.symm
    have hij' : i < j := lt_of_le_of_ne h1 hij
    exact caseTwo_subcase2_k_lt_i_lt_j hnorm hw hki' hij' hb₂
  · have hik' : i < k := lt_of_not_ge h2
    have hkj' : k < j := lt_of_le_of_ne h3 hjk.symm
    have hki_eq : kind_i = .eq := by
      cases kind_i
      · rfl
      · exact absurd (hki_lt rfl).2 (not_lt_of_gt hik')
    exact caseTwo_subcase2_i_lt_k_lt_j hnorm hw hik' hkj' hki_eq hb₂
  · have hij' : i < j := lt_of_le_of_ne h1 hij
    have hjk' : j < k := lt_of_not_ge h3
    have hki_eq : kind_i = .eq := by
      cases kind_i
      · rfl
      · exact absurd (hki_lt rfl).1 (not_lt_of_gt hij')
    exact caseTwo_subcase2_i_lt_j_lt_k hnorm hw hij' hjk' hki_eq hb₂
  · have hkj' : k < j := lt_of_le_of_ne h4 hjk.symm
    have hji' : j < i := lt_of_not_ge h1
    exact caseTwo_subcase2_k_lt_j_lt_i hnorm hopt hw hkj' hji' hb₂
  · have hjk' : j < k := lt_of_not_ge h4
    have hki' : k < i := lt_of_le_of_ne h5 hik.symm
    have hkj_eq : kind_j = .eq := by
      cases kind_j
      · rfl
      · exact absurd (hkj_lt rfl) (not_lt_of_gt hjk')
    exact caseTwo_subcase2_j_lt_k_lt_i hnorm hopt hw hjk' hki' hkj_eq hb₂
  · have hji' : j < i := lt_of_not_ge h1
    have hik' : i < k := lt_of_not_ge h5
    have hkj_eq : kind_j = .eq := by
      cases kind_j
      · rfl
      · exact absurd (hkj_lt rfl) (not_lt_of_gt (lt_trans hji' hik'))
    exact caseTwo_subcase2_j_lt_i_lt_k hnorm hopt hw hji' hik' hb₂ hkj_eq

/-- For any key-normalized optimal four-level tree `ltNode r (.eqNode m (.leaf m) T₁)
(mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))` on `(s, w)` with nonnegative
weights `w`, there exists a valid search tree `T'` on `s` rooted at `eqNode m` whose cost minus
that of the original tree is at most
`weight w ((s.filter (· < r)).erase m) - w m +`
`2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·)))`. -/
theorem caseTwo_claim_exists_eqNode
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (hnorm : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsNormalOn s)
    (hopt : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q) :
    ∃ T' : TwoWaySearchTree α,
      T'.IsSearchTreeOn s ∧
      T'.cost w s -
          (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
            (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).cost w s ≤
        weight w ((s.filter (· < r)).erase m) - w m +
          2 * weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) ∧
      ∃ l r', T' = .eqNode m l r' := by
  cases hkind : middleTestKind i j k kind_i kind_j kind_k
  · exact caseTwo_subcase2_exists_eqNode hnorm hopt hw hkind
  · exact caseTwo_subcase1_exists_eqNode hnorm hopt hw hkind

/-- For any key-normalized optimal four-level tree `ltNode r (.eqNode m (.leaf m) T₁)
(mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))` on `(s, w)` with nonnegative
weights `w`, `(3 / 7 : ℝ) * weight w s ≤ w m`, and
`weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) < (1 / 3 : ℝ) * weight w (s.filter (r ≤ ·))`,
there exists a valid search tree on `s` rooted at `eqNode m` of no greater cost. -/
theorem caseTwo_exists_eqNode
    {r m : α} {kind_i : TestKind} {i : α} {kind_j : TestKind} {j : α}
    {kind_k : TestKind} {k : α} {T₁ T₃ T₅ T₆ T₇ : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α}
    (hnorm : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsNormalOn s)
    (hopt : (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
      (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hm : (3 / 7 : ℝ) * weight w s ≤ w m)
    (hT₃ : weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) <
      (1 / 3 : ℝ) * weight w (s.filter (r ≤ ·))) :
    ∃ T' : TwoWaySearchTree α,
      T'.IsSearchTreeOn s ∧
      T'.cost w s ≤
        (TwoWaySearchTree.ltNode r (.eqNode m (.leaf m) T₁)
          (mkNode kind_i i T₃ (mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)))).cost w s ∧
      ∃ l r', T' = .eqNode m l r' := by
  obtain ⟨T', hT'_st, hclaim, l, r', hT'_eq⟩ := caseTwo_claim_exists_eqNode hnorm hopt hw
  exact ⟨T', hT'_st, caseTwo_cost_le_zero_of_claim hnorm hopt hw hm hT₃ hclaim, l, r', hT'_eq⟩

end CaseTwo

end Papers.arxiv_2312_03896
