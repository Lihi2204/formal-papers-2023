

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

public import Papers.arxiv_2312_03896.CaseOne
public import Papers.arxiv_2312_03896.CaseTwo

/-!
# Tight 3/7 Upper Bound on the Root Comparison Threshold

Assembles the inductive proof of the tight `3/7` upper bound on the higher root comparison weight
threshold `λ⁺` (`TwoWaySearchTree.upperRootThreshold`) for 2-way comparison search trees in
Sunny Atalig and Marek Chrobak, *A Tight Threshold Bound for Search Trees with 2-way Comparisons*
(`arXiv:2312.03896v1`), Theorem 1.1 and Section 3.

## Main declarations

- `Papers.arxiv_2312_03896.exists_normal_optimal_eqNode_of_three_sevenths`: inductive theorem
  producing a key-normalized optimal equal-to-rooted search tree whenever `2 ≤ s.card` and some
  key `m ∈ s` has weight at least `(3 / 7 : ℝ) * weight w s`.
- `Papers.arxiv_2312_03896.exists_optimal_eqNode_of_three_sevenths`,
  `Papers.arxiv_2312_03896.exists_optimal_eqNode_of_three_sevenths_fin`,
  `Papers.arxiv_2312_03896.exists_optimal_eqNode_of_three_sevenths_Icc`: general, `Fin n`, and
  `Finset.Icc 1 n` formulations of the `3/7` equal-to root theorem.
- `Papers.arxiv_2312_03896.isUpperRootThreshold_three_sevenths`,
  `Papers.arxiv_2312_03896.upperRootThreshold_le_three_sevenths`,
  `Papers.arxiv_2312_03896.upperRootThreshold_mem_Icc`: verification that `(3 : ℝ) / 7` is an
  upper root comparison threshold, yielding `upperRootThreshold ≤ 3 / 7` and
  `upperRootThreshold ∈ Set.Icc (1 / 4) (3 / 7)`.
- `Papers.arxiv_2312_03896.boundaryFiveWeights`,
  `Papers.arxiv_2312_03896.boundaryFive_exists_optimal_eqNode`: tight `n = 5` boundary instance
  with `w 0 = 3 = (3 / 7) * 7` demonstrating non-vacuity of the main theorem on an inductive-step
  size instance.

## Source correspondence

- Section 1, Theorem 1.1: `Papers.arxiv_2312_03896.exists_optimal_eqNode_of_three_sevenths`,
  `Papers.arxiv_2312_03896.exists_optimal_eqNode_of_three_sevenths_fin`,
  `Papers.arxiv_2312_03896.exists_optimal_eqNode_of_three_sevenths_Icc`,
  `Papers.arxiv_2312_03896.isUpperRootThreshold_three_sevenths`,
  `Papers.arxiv_2312_03896.upperRootThreshold_le_three_sevenths`,
  `Papers.arxiv_2312_03896.upperRootThreshold_mem_Icc`.
- Section 3: `Papers.arxiv_2312_03896.exists_normal_optimal_eqNode_of_three_sevenths`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03896

open PaperLib
open PaperLib.TwoWaySearchTree

section InductiveAssembly

private theorem isNormalOn_mkNode_iff {α : Type*} [LinearOrder α]
    {kind : TestKind} {k : α} {eqGe neLt : TwoWaySearchTree α} {s : Finset α} :
    (mkNode kind k eqGe neLt).IsNormalOn s ↔
      k ∈ s ∧ (eqGeKeys kind k s).Nonempty ∧ (neLtKeys kind k s).Nonempty ∧
        eqGe.IsNormalOn (eqGeKeys kind k s) ∧ neLt.IsNormalOn (neLtKeys kind k s) := by
  cases kind
  · rw [mkNode_eq, isNormalOn_eqNode_iff (α := α), eqGeKeys_eq, neLtKeys_eq]
    by_cases hk : k ∈ s <;> simp [hk]
  · rw [mkNode_lt, isNormalOn_ltNode_iff (α := α), eqGeKeys_lt, neLtKeys_lt]
    tauto

private theorem exists_mkNode_of_isNormalOn_of_two_le_card {α : Type*} [LinearOrder α]
    {T : TwoWaySearchTree α} {s : Finset α} (hT : T.IsNormalOn s) (hs : 2 ≤ s.card) :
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

private theorem max'_lt_iff_le {α : Type*} [LinearOrder α] {s : Finset α} {k : α}
    (h : (s.filter (· < k)).Nonempty) {q : α} (hq : q ∈ s) :
    (s.filter (· < k)).max' h < q ↔ k ≤ q := by
  have hm_lt : (s.filter (· < k)).max' h < k :=
    (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  constructor
  · intro hlt
    by_contra hnk
    have hq_lt : q < k := lt_of_not_ge hnk
    have hle : q ≤ (s.filter (· < k)).max' h :=
      Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hq, hq_lt⟩)
    exact not_lt_of_ge hle hlt
  · intro hkq
    exact lt_of_lt_of_le hm_lt hkq

private theorem dual_filter_lt_max' {α : Type*} [LinearOrder α] {s : Finset α} {k : α}
    (hlt : (s.filter (· < k)).Nonempty) :
    (s.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩).filter
        (· < OrderDual.toDual ((s.filter (· < k)).max' hlt)) =
      (s.filter (k ≤ ·)).map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩ := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨x, hxs, rfl⟩, hxy⟩
    exact ⟨x, ⟨hxs, (max'_lt_iff_le hlt hxs).mp (OrderDual.toDual_lt_toDual.mp hxy)⟩, rfl⟩
  · rintro ⟨x, ⟨hxs, hxk⟩, rfl⟩
    exact ⟨⟨x, hxs, rfl⟩, OrderDual.toDual_lt_toDual.mpr ((max'_lt_iff_le hlt hxs).mpr hxk)⟩

private theorem dual_filter_ge_max' {α : Type*} [LinearOrder α] {s : Finset α} {k : α}
    (hlt : (s.filter (· < k)).Nonempty) :
    (s.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩).filter
        (OrderDual.toDual ((s.filter (· < k)).max' hlt) ≤ ·) =
      (s.filter (· < k)).map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩ := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨x, hxs, rfl⟩, hxy⟩
    refine ⟨x, ⟨hxs, ?_⟩, rfl⟩
    by_contra hnl
    have hxm : (s.filter (· < k)).max' hlt < x := (max'_lt_iff_le hlt hxs).mpr (le_of_not_gt hnl)
    exact not_lt_of_ge (OrderDual.toDual_le_toDual.mp hxy) hxm
  · rintro ⟨x, ⟨hxs, hxk⟩, rfl⟩
    exact ⟨⟨x, hxs, rfl⟩,
      OrderDual.toDual_le_toDual.mpr (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hxs, hxk⟩))⟩

private theorem dualTree_isNormalOn {α : Type*} [LinearOrder α] {T : TwoWaySearchTree α}
    {s : Finset α} (h : T.IsIrreducibleOn s) :
    (T.dualTree s).IsNormalOn (s.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩) := by
  let emb : α ↪ αᵒᵈ := ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
  change (T.dualTree s).IsNormalOn (s.map emb)
  induction T generalizing s with
  | leaf k =>
      rw [isIrreducibleOn_leaf] at h
      subst h
      simp [emb]
  | eqNode k l r ihl ihr =>
      obtain ⟨hk, hne, hl, hr⟩ := isIrreducibleOn_eqNode_iff.mp h
      rw [dualTree_eqNode, isNormalOn_eqNode_iff]
      have her : (s.map emb).erase (OrderDual.toDual k) = (s.erase k).map emb := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨hne', x, hxs, hx⟩ ↦ ⟨x, ⟨fun hxk ↦ hne' (hxk ▸ hx.symm), hxs⟩, hx⟩,
          fun ⟨x, ⟨hne', hxs⟩, hx⟩ ↦ ⟨fun h' ↦ hne' (OrderDual.toDual.injective (hx.trans h')),
            x, hxs, hx⟩⟩
      have hsing : ({OrderDual.toDual k} : Finset αᵒᵈ) = ({k} : Finset α).map emb := by
        simp [Finset.map_singleton, emb]
      rw [her]
      refine ⟨Finset.mem_map_of_mem emb hk, Finset.map_nonempty.mpr hne, ?_, ihr hr⟩
      rw [hsing]
      exact ihl hl
  | ltNode k l r ihl ihr =>
      obtain ⟨hlt, hge, hl, hr⟩ := isIrreducibleOn_ltNode_iff.mp h
      rw [dualTree_ltNode_of_nonempty l r hlt, isNormalOn_ltNode_iff]
      have hm_mem : (s.filter (· < k)).max' hlt ∈ s :=
        (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).1
      rw [dual_filter_lt_max' hlt, dual_filter_ge_max' hlt]
      exact ⟨Finset.mem_map_of_mem emb hm_mem, Finset.map_nonempty.mpr hge,
        Finset.map_nonempty.mpr hlt, ihr hr, ihl hl⟩

private theorem leftHeavy_step {α : Type*} [LinearOrder α] {s : Finset α} {w : α → ℝ}
    {m r : α} {L R : TwoWaySearchTree α}
    (hnorm : (TwoWaySearchTree.ltNode r L R).IsNormalOn s)
    (hopt : (TwoWaySearchTree.ltNode r L R).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q)
    (hm_bound : (3 / 7 : ℝ) * weight w s ≤ w m)
    (hR2 : 2 ≤ (s.filter (r ≤ ·)).card)
    (hL_ex : ∃ L' : TwoWaySearchTree α,
      L'.IsNormalOn (s.filter (· < r)) ∧ L'.IsOptimalOn w (s.filter (· < r)) ∧
        ∃ (m' : α) (l' r' : TwoWaySearchTree α),
          m' ∈ s.filter (· < r) ∧ w m ≤ w m' ∧ L' = .eqNode m' l' r') :
    ∃ T : TwoWaySearchTree α, T.IsNormalOn s ∧ T.IsOptimalOn w s ∧
      ∃ (m' : α) (l r' : TwoWaySearchTree α), m' ∈ s ∧ w m ≤ w m' ∧ T = .eqNode m' l r' := by
  obtain ⟨hr_mem, hsL_ne, hsR_ne, hL_norm, hR_norm⟩ := isNormalOn_ltNode_iff.mp hnorm
  obtain ⟨L', hL'_norm, hL'_opt, m', l', T₁, hm'L, hwm, rfl⟩ := hL_ex
  have hl'_eq : l' = .leaf m' := hL'_norm.isIrreducibleOn.left_eq_leaf_of_eqNode
  subst hl'_eq
  have hm's : m' ∈ s := (Finset.mem_filter.mp hm'L).1
  have hm'_bound : (3 / 7 : ℝ) * weight w s ≤ w m' := le_trans hm_bound hwm
  have hL_cost : (TwoWaySearchTree.eqNode m' (.leaf m') T₁).cost w (s.filter (· < r)) =
      L.cost w (s.filter (· < r)) :=
    le_antisymm (hL'_opt.cost_le hL_norm.isSearchTreeOn)
      (hopt.left_of_ltNode.cost_le hL'_norm.isSearchTreeOn)
  obtain ⟨kind_i, i, T₃, T₄, rfl⟩ := exists_mkNode_of_isNormalOn_of_two_le_card hR_norm hR2
  let T₁_tree : TwoWaySearchTree α :=
    .ltNode r (.eqNode m' (.leaf m') T₁) (mkNode kind_i i T₃ T₄)
  have hT₁_norm : T₁_tree.IsNormalOn s :=
    isNormalOn_ltNode_iff.mpr ⟨hr_mem, hsL_ne, hsR_ne, hL'_norm, hR_norm⟩
  have hT₁_cost : T₁_tree.cost w s =
      (TwoWaySearchTree.ltNode r L (mkNode kind_i i T₃ T₄)).cost w s := by
    dsimp only [T₁_tree]
    rw [cost_ltNode, cost_ltNode, hL_cost]
  have hT₁_opt : T₁_tree.IsOptimalOn w s :=
    hopt.of_cost_eq hT₁_norm.isSearchTreeOn hT₁_cost
  obtain ⟨hi_mem, hs₃_ne, hs₄_ne, hT₃_norm, hT₄_norm⟩ := isNormalOn_mkNode_iff.mp hR_norm
  have hex_raw : ∃ T' : TwoWaySearchTree α, T'.IsSearchTreeOn s ∧
      T'.cost w s ≤ T₁_tree.cost w s ∧ ∃ l r', T' = .eqNode m' l r' := by
    by_cases hT₃ :
        (1 / 3 : ℝ) * weight w (s.filter (r ≤ ·)) ≤
          weight w (eqGeKeys kind_i i (s.filter (r ≤ ·)))
    · exact caseOne_exists_eqNode hT₁_norm.isIrreducibleOn hT₁_opt hw hm'_bound hT₃
    · have hT₃_lt : weight w (eqGeKeys kind_i i (s.filter (r ≤ ·))) <
          (1 / 3 : ℝ) * weight w (s.filter (r ≤ ·)) := lt_of_not_ge hT₃
      have h4_pos : 1 ≤ (neLtKeys kind_i i (s.filter (r ≤ ·))).card := Finset.card_pos.mpr hs₄_ne
      rcases eq_or_lt_of_le h4_pos with h4_1 | h4_gt1
      · exact caseTwo_card_one_T4_exists_eqNode hT₁_norm.isIrreducibleOn hT₁_opt hw hm'_bound
          hT₃_lt h4_1.symm
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h4_gt1) with h4_2 | h4_gt2
        · have hle := caseTwo_card_two_T4_le hT₁_norm.isIrreducibleOn hT₁_opt hw h4_2.symm
          linarith
        · obtain ⟨kind_j, j, T₅, kind_k, k, T₆, T₇, hT₄'_norm, hT₄'_cost⟩ :=
            exists_mkNode_nonleaf_neLt_of_three_le hT₄_norm h4_gt2 (w := w)
          let T₄' : TwoWaySearchTree α := mkNode kind_j j T₅ (mkNode kind_k k T₆ T₇)
          let T₂_tree : TwoWaySearchTree α :=
            .ltNode r (.eqNode m' (.leaf m') T₁) (mkNode kind_i i T₃ T₄')
          have hT₂_norm : T₂_tree.IsNormalOn s :=
            isNormalOn_ltNode_iff.mpr ⟨hr_mem, hsL_ne, hsR_ne, hL'_norm,
              isNormalOn_mkNode_iff.mpr ⟨hi_mem, hs₃_ne, hs₄_ne, hT₃_norm, hT₄'_norm⟩⟩
          have hT₂_cost : T₂_tree.cost w s = T₁_tree.cost w s := by
            dsimp only [T₂_tree, T₁_tree]
            rw [cost_ltNode, cost_ltNode, cost_mkNode kind_i, cost_mkNode kind_i, hT₄'_cost]
          have hT₂_opt : T₂_tree.IsOptimalOn w s :=
            hT₁_opt.of_cost_eq hT₂_norm.isSearchTreeOn hT₂_cost
          obtain ⟨T', hT'_st, hT'_le, l, r', hT'_eq⟩ :=
            caseTwo_exists_eqNode hT₂_norm hT₂_opt hw hm'_bound hT₃_lt
          exact ⟨T', hT'_st, hT₂_cost ▸ hT'_le, l, r', hT'_eq⟩
  obtain ⟨T', hT'_st, hT'_cost, l_raw, r_raw, rfl⟩ := hex_raw
  have hT'_opt : (TwoWaySearchTree.eqNode m' l_raw r_raw).IsOptimalOn w s :=
    hT₁_opt.of_cost_eq hT'_st (le_antisymm hT'_cost (hT₁_opt.cost_le hT'_st))
  have h2s : 2 ≤ s.card := hT₁_norm.isIrreducibleOn.two_le_card_ltNode
  have hne_er : (s.erase m').Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hm's]
    omega
  obtain ⟨hsp_irr, hsp_opt⟩ := hT'_opt.spliceRedundant hw ⟨m', hm's⟩
  obtain ⟨hnm_norm, hnm_opt⟩ := hsp_opt.normalizeKeys hsp_irr
  rw [spliceRedundant_root_eqNode hm's hne_er, normalizeKeys_eqNode] at hnm_norm hnm_opt
  exact ⟨_, hnm_norm, hnm_opt, m', _, _, hm's, hwm, rfl⟩

private theorem rightHeavy_step {α : Type*} [LinearOrder α] {s : Finset α} {w : α → ℝ}
    {m r : α} {L R : TwoWaySearchTree α}
    (hnorm : (TwoWaySearchTree.ltNode r L R).IsNormalOn s)
    (hopt : (TwoWaySearchTree.ltNode r L R).IsOptimalOn w s)
    (hw : ∀ q ∈ s, 0 ≤ w q) (hm : m ∈ s)
    (hm_bound : (3 / 7 : ℝ) * weight w s ≤ w m)
    (hL2 : 2 ≤ (s.filter (· < r)).card) (hmL : m ∉ s.filter (· < r))
    (h_ih_dual : ∀ (s' : Finset αᵒᵈ) (w' : αᵒᵈ → ℝ) (m' : αᵒᵈ),
      s'.card = (s.filter (r ≤ ·)).card → (∀ q ∈ s', 0 ≤ w' q) → m' ∈ s' →
      (3 / 7 : ℝ) * weight w' s' ≤ w' m' →
      ∃ T : TwoWaySearchTree αᵒᵈ, T.IsNormalOn s' ∧ T.IsOptimalOn w' s' ∧
        ∃ (k : αᵒᵈ) (l r' : TwoWaySearchTree αᵒᵈ), k ∈ s' ∧ w' m' ≤ w' k ∧ T = .eqNode k l r') :
    ∃ T : TwoWaySearchTree α, T.IsNormalOn s ∧ T.IsOptimalOn w s ∧
      ∃ (m' : α) (l r' : TwoWaySearchTree α), m' ∈ s ∧ w m ≤ w m' ∧ T = .eqNode m' l r' := by
  obtain ⟨-, hsL_ne, -, -, -⟩ := isNormalOn_ltNode_iff.mp hnorm
  let emb : α ↪ αᵒᵈ := ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
  let sDual : Finset αᵒᵈ := s.map emb
  let wDual : αᵒᵈ → ℝ := fun x ↦ w (OrderDual.ofDual x)
  have hDual_norm : ((TwoWaySearchTree.ltNode r L R).dualTree s).IsNormalOn sDual :=
    dualTree_isNormalOn hnorm.isIrreducibleOn
  have hDual_opt : ((TwoWaySearchTree.ltNode r L R).dualTree s).IsOptimalOn wDual sDual :=
    hopt.dualTree hw
  rw [dualTree_ltNode_of_nonempty L R hsL_ne] at hDual_norm hDual_opt
  set rMax := (s.filter (· < r)).max' hsL_ne
  have hsDual_lt : sDual.filter (· < OrderDual.toDual rMax) = (s.filter (r ≤ ·)).map emb :=
    dual_filter_lt_max' hsL_ne
  have hsDual_ge : sDual.filter (OrderDual.toDual rMax ≤ ·) = (s.filter (· < r)).map emb :=
    dual_filter_ge_max' hsL_ne
  have hDual_L_card :
      (sDual.filter (· < OrderDual.toDual rMax)).card = (s.filter (r ≤ ·)).card := by
    rw [hsDual_lt, Finset.card_map]
  have hDual_R_2 : 2 ≤ (sDual.filter (OrderDual.toDual rMax ≤ ·)).card := by
    rw [hsDual_ge, Finset.card_map]
    exact hL2
  have hmR : m ∈ s.filter (r ≤ ·) :=
    Finset.mem_filter.mpr ⟨hm, le_of_not_gt fun hmr ↦ hmL (Finset.mem_filter.mpr ⟨hm, hmr⟩)⟩
  have hmDual_L : OrderDual.toDual m ∈ sDual.filter (· < OrderDual.toDual rMax) := by
    rw [hsDual_lt]
    exact Finset.mem_map_of_mem emb hmR
  have hwDual : ∀ q ∈ sDual, 0 ≤ wDual q := by
    intro q hq
    rcases Finset.mem_map.mp hq with ⟨x, hx, rfl⟩
    exact hw x hx
  have hw_dual_eq : weight wDual sDual = weight w s := by
    simp [weight_def, sDual, wDual, emb]
  have hmDual_bound : (3 / 7 : ℝ) * weight wDual sDual ≤ wDual (OrderDual.toDual m) := by
    rw [hw_dual_eq]
    exact hm_bound
  have hw_dual_L_le :
      weight wDual (sDual.filter (· < OrderDual.toDual rMax)) ≤ weight wDual sDual :=
    weight_le_weight_of_subset (Finset.filter_subset _ _) hwDual
  have hL_dual_ex := h_ih_dual (sDual.filter (· < OrderDual.toDual rMax)) wDual
    (OrderDual.toDual m) hDual_L_card (fun q hq ↦ hwDual q (Finset.filter_subset _ _ hq)) hmDual_L
    (le_trans (mul_le_mul_of_nonneg_left hw_dual_L_le (by norm_num)) hmDual_bound)
  obtain ⟨T_dual', hT_dual'_norm, hT_dual'_opt, m_dual', l_d, r_d, hm_dual's, hwm_dual, rfl⟩ :=
    leftHeavy_step hDual_norm hDual_opt hwDual hmDual_bound hDual_R_2 hL_dual_ex
  let embDual : αᵒᵈ ↪ αᵒᵈᵒᵈ := ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
  let sDD : Finset αᵒᵈᵒᵈ := sDual.map embDual
  let e : αᵒᵈᵒᵈ ≃o α :=
    ⟨⟨fun x ↦ OrderDual.ofDual (OrderDual.ofDual x),
      fun x ↦ OrderDual.toDual (OrderDual.toDual x),
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ Iff.rfl⟩
  have hsDD : sDD.map e.toEmbedding = s := by
    ext q
    simp only [Finset.mem_map, sDD, sDual, embDual, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hx'⟩
      change x = q at hx'
      exact hx' ▸ hx
    · intro hq
      exact ⟨OrderDual.toDual (OrderDual.toDual q), ⟨OrderDual.toDual q, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
  let T_back_pre : TwoWaySearchTree α :=
    ((TwoWaySearchTree.eqNode m_dual' l_d r_d).dualTree sDual).mapOrderIso e
  have hT_back_irr : T_back_pre.IsIrreducibleOn s := by
    rw [← hsDD, isIrreducibleOn_mapOrderIso_iff]
    exact hT_dual'_norm.isIrreducibleOn.dualTree
  have hT_back_opt_pre : T_back_pre.IsOptimalOn w s := by
    rw [← hsDD, isOptimalOn_mapOrderIso_iff]
    exact hT_dual'_opt.dualTree hwDual
  obtain ⟨hT_back_norm, hT_back_opt⟩ := hT_back_opt_pre.normalizeKeys hT_back_irr
  have hm'_mem : OrderDual.ofDual m_dual' ∈ s := by
    rcases Finset.mem_map.mp hm_dual's with ⟨x, hx, hx_eq⟩
    have hx' : OrderDual.ofDual m_dual' = x := by rw [← hx_eq]; rfl
    exact hx' ▸ hx
  have hwm' : w m ≤ w (OrderDual.ofDual m_dual') := by
    simpa [wDual] using hwm_dual
  have hT_back_eq :
      T_back_pre.normalizeKeys s =
        .eqNode (OrderDual.ofDual m_dual')
          (((l_d.dualTree {m_dual'}).mapOrderIso e).normalizeKeys {OrderDual.ofDual m_dual'})
          (((r_d.dualTree (sDual.erase m_dual')).mapOrderIso e).normalizeKeys
            (s.erase (OrderDual.ofDual m_dual'))) := by
    dsimp only [T_back_pre]
    rw [dualTree_eqNode, mapOrderIso_eqNode, normalizeKeys_eqNode]
    rfl
  exact ⟨T_back_pre.normalizeKeys s, hT_back_norm, hT_back_opt,
    OrderDual.ofDual m_dual', _, _, hm'_mem, hwm', hT_back_eq⟩

/-- Strong-induction threshold theorem: on every finite key set `s` with `2 ≤ s.card`,
nonnegative weights `w`, and a key `m ∈ s` satisfying `(3 / 7 : ℝ) * weight w s ≤ w m`, there
exists a key-normalized optimal 2-way comparison search tree rooted at an equal-to test on some key
`m' ∈ s` with `w m ≤ w m'`. -/
theorem exists_normal_optimal_eqNode_of_three_sevenths :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ {α : Type*} [LinearOrder α] {s : Finset α} {w : α → ℝ} {m : α},
        s.card = n → (∀ q ∈ s, 0 ≤ w q) → m ∈ s → (3 / 7 : ℝ) * weight w s ≤ w m →
        ∃ T : TwoWaySearchTree α, T.IsNormalOn s ∧ T.IsOptimalOn w s ∧
          ∃ (m' : α) (l r : TwoWaySearchTree α), m' ∈ s ∧ w m ≤ w m' ∧ T = .eqNode m' l r := by
  intro n
  refine Nat.strong_induction_on n (fun n ih hn α _ s w m hcard hw hm hm_bound ↦ ?_)
  by_cases hn2 : n = 2
  · subst hn2
    obtain ⟨T, hT_irr, hT_opt, l, r, rfl⟩ := exists_optimal_eqNode_of_card_eq_two hcard hw hm
    obtain ⟨hnorm, hopt⟩ := hT_opt.normalizeKeys hT_irr
    rw [normalizeKeys_eqNode] at hnorm hopt
    exact ⟨_, hnorm, hopt, m, _, _, hm, le_rfl, rfl⟩
  · by_cases hn3 : n = 3
    · subst hn3
      obtain ⟨m', hm's, hm'_max⟩ := Finset.exists_max_image s w ⟨m, hm⟩
      obtain ⟨T, hT_irr, hT_opt, l, r, rfl⟩ :=
        exists_optimal_eqNode_of_card_eq_three hcard hw hm's hm'_max
      obtain ⟨hnorm, hopt⟩ := hT_opt.normalizeKeys hT_irr
      rw [normalizeKeys_eqNode] at hnorm hopt
      exact ⟨_, hnorm, hopt, m', _, _, hm's, hm'_max m hm, rfl⟩
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨T₀, hT₀_norm, hT₀_opt⟩ := exists_optimal_isNormalOn hw ⟨m, hm⟩
      cases T₀ with
      | leaf x =>
          rw [isNormalOn_leaf] at hT₀_norm
          subst hT₀_norm
          simp at hcard
          omega
      | eqNode k l r =>
          have hk : k ∈ s := (isNormalOn_eqNode_iff.mp hT₀_norm).1
          have hwm : w m ≤ w k :=
            hT₀_opt.le_root_eqNode (by omega) hw (Or.inl hT₀_norm.isIrreducibleOn) m hm
          exact ⟨.eqNode k l r, hT₀_norm, hT₀_opt, k, l, r, hk, hwm, rfl⟩
      | ltNode r L R =>
          obtain ⟨-, hsL_ne, hsR_ne, -, -⟩ := isNormalOn_ltNode_iff.mp hT₀_norm
          have hL_pos : 1 ≤ (s.filter (· < r)).card := Finset.card_pos.mpr hsL_ne
          have hR_pos : 1 ≤ (s.filter (r ≤ ·)).card := Finset.card_pos.mpr hsR_ne
          rcases eq_or_lt_of_le hL_pos with hL1 | hL_gt1
          · obtain ⟨a, has, ha_norm, ha_cost⟩ :=
              exists_eqNode_of_ltNode_card_left_eq_one hT₀_norm hL1.symm (w := w)
            have ha_opt : (TwoWaySearchTree.eqNode a (.leaf a) R).IsOptimalOn w s :=
              hT₀_opt.of_cost_eq ha_norm.isSearchTreeOn ha_cost
            have hwm : w m ≤ w a := ha_opt.le_root_eqNode (by omega) hw (Or.inr has) m hm
            exact ⟨.eqNode a (.leaf a) R, ha_norm, ha_opt, a, .leaf a, R, has, hwm, rfl⟩
          · rcases eq_or_lt_of_le hR_pos with hR1 | hR_gt1
            · obtain ⟨b, hbs, hb_norm, hb_cost⟩ :=
                exists_eqNode_of_ltNode_card_right_eq_one hT₀_norm hR1.symm (w := w)
              have hb_opt : (TwoWaySearchTree.eqNode b (.leaf b) L).IsOptimalOn w s :=
                hT₀_opt.of_cost_eq hb_norm.isSearchTreeOn hb_cost
              have hwm : w m ≤ w b := hb_opt.le_root_eqNode (by omega) hw (Or.inr hbs) m hm
              exact ⟨.eqNode b (.leaf b) L, hb_norm, hb_opt, b, .leaf b, L, hbs, hwm, rfl⟩
            · have hsplit := card_eqGeKeys_add_card_neLtKeys .lt r s
              rw [eqGeKeys_lt, neLtKeys_lt, hcard] at hsplit
              have hL2 : 2 ≤ (s.filter (· < r)).card := hL_gt1
              have hR2 : 2 ≤ (s.filter (r ≤ ·)).card := hR_gt1
              have hL_lt : (s.filter (· < r)).card < n := by omega
              have hR_lt : (s.filter (r ≤ ·)).card < n := by omega
              by_cases hmL : m ∈ s.filter (· < r)
              · have hwL_le : weight w (s.filter (· < r)) ≤ weight w s :=
                  weight_le_weight_of_subset (Finset.filter_subset _ _) hw
                have hL_ex := ih (s.filter (· < r)).card hL_lt hL2 rfl
                  (fun q hq ↦ hw q (Finset.filter_subset _ _ hq)) hmL
                  (le_trans (mul_le_mul_of_nonneg_left hwL_le (by norm_num)) hm_bound)
                exact leftHeavy_step hT₀_norm hT₀_opt hw hm_bound hR2 hL_ex
              · exact rightHeavy_step hT₀_norm hT₀_opt hw hm hm_bound hL2 hmL
                  (fun s' w' m' hc' hw' hm' hbd' ↦
                    ih (s.filter (r ≤ ·)).card hR_lt hR2 hc' hw' hm' hbd')

end InductiveAssembly

section MainTheorems

/-- Equal-to root threshold theorem: for any finite key set `s` with `2 ≤ s.card`, nonnegative key
weights `w`, and a key `m ∈ s` with `(3 / 7 : ℝ) * weight w s ≤ w m`, there exists an optimal 2-way
comparison search tree on `(s, w)` rooted at an equal-to test. -/
theorem exists_optimal_eqNode_of_three_sevenths {α : Type*} [LinearOrder α] {s : Finset α}
    {w : α → ℝ} {m : α} (hs : 2 ≤ s.card) (hw : ∀ q ∈ s, 0 ≤ w q) (hm : m ∈ s)
    (hm_bound : (3 / 7 : ℝ) * weight w s ≤ w m) :
    ∃ T : TwoWaySearchTree α, T.IsOptimalOn w s ∧ ∃ k l r, T = .eqNode k l r := by
  obtain ⟨T, -, hopt, k, l, r, -, -, hEq⟩ :=
    exists_normal_optimal_eqNode_of_three_sevenths s.card hs rfl hw hm hm_bound
  exact ⟨T, hopt, k, l, r, hEq⟩

/-- `Fin n` formulation of the `3/7` root comparison threshold theorem. -/
theorem exists_optimal_eqNode_of_three_sevenths_fin {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ q, 0 ≤ w q) (m : Fin n) (hm_bound : (3 / 7 : ℝ) * weight w Finset.univ ≤ w m) :
    ∃ T : TwoWaySearchTree (Fin n), T.IsOptimalOn w Finset.univ ∧ ∃ k l r, T = .eqNode k l r :=
  exists_optimal_eqNode_of_three_sevenths (by simpa) (fun q _ ↦ hw q) (Finset.mem_univ m) hm_bound

/-- `{1, ..., n}` (`Finset.Icc 1 n`) formulation of the `3/7` root comparison threshold theorem. -/
theorem exists_optimal_eqNode_of_three_sevenths_Icc {n : ℕ} (hn : 2 ≤ n) (w : ℕ → ℝ)
    (hw : ∀ q ∈ Finset.Icc 1 n, 0 ≤ w q) {m : ℕ} (hm : m ∈ Finset.Icc 1 n)
    (hm_bound : (3 / 7 : ℝ) * weight w (Finset.Icc 1 n) ≤ w m) :
    ∃ T : TwoWaySearchTree ℕ, T.IsOptimalOn w (Finset.Icc 1 n) ∧ ∃ k l r, T = .eqNode k l r :=
  exists_optimal_eqNode_of_three_sevenths (by simpa using hn) hw hm hm_bound

/-- `3 / 7` is an upper root comparison threshold (`IsUpperRootThreshold ((3 : ℝ) / 7)`). -/
theorem isUpperRootThreshold_three_sevenths : IsUpperRootThreshold ((3 : ℝ) / 7) := by
  rw [isUpperRootThreshold_iff]
  intro α _ s w hs hw m hm hwm
  obtain ⟨T, hopt, k, l, r, rfl⟩ := exists_optimal_eqNode_of_three_sevenths hs hw hm hwm
  exact ⟨k, l, r, hopt⟩

/-- Upper bound `upperRootThreshold ≤ 3 / 7` (`λ⁺ ≤ 3/7`). -/
theorem upperRootThreshold_le_three_sevenths : upperRootThreshold ≤ (3 : ℝ) / 7 :=
  upperRootThreshold_le_of_isUpperRootThreshold isUpperRootThreshold_three_sevenths

/-- Containment of the upper root comparison threshold `upperRootThreshold` in `[1 / 4, 3 / 7]`. -/
theorem upperRootThreshold_mem_Icc :
    upperRootThreshold ∈ Set.Icc ((1 : ℝ) / 4) ((3 : ℝ) / 7) :=
  ⟨one_quarter_le_upperRootThreshold, upperRootThreshold_le_three_sevenths⟩

end MainTheorems

section BoundaryWitness

/-- Five-key `3/7`-tight weight function on `Fin 5` assigning weight `3` to key `0` and `1` to each
remaining key, giving total weight `7` and `w 0 = 3 = (3 / 7) * 7`. -/
noncomputable def boundaryFiveWeights : Fin 5 → ℝ :=
  fun i ↦ if i = 0 then 3 else 1

lemma boundaryFiveWeights_def (i : Fin 5) :
    boundaryFiveWeights i = if i = 0 then 3 else 1 := rfl

private theorem boundaryFiveWeights_nonneg (q : Fin 5) : 0 ≤ boundaryFiveWeights q := by
  rw [boundaryFiveWeights_def]
  split_ifs <;> norm_num

private theorem boundaryFiveWeights_weight :
    weight boundaryFiveWeights Finset.univ = 7 := by
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  rw [weight_def, huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_singleton, boundaryFiveWeights_def, ↓reduceIte]
  norm_num

/-- Non-vacuity witness on the `3/7`-tight five-key instance (`n = 5 ≥ 4`): `boundaryFiveWeights`
admits an optimal 2-way comparison search tree on `Fin 5` rooted at an equal-to test. -/
theorem boundaryFive_exists_optimal_eqNode :
    ∃ T : TwoWaySearchTree (Fin 5),
      T.IsOptimalOn boundaryFiveWeights Finset.univ ∧ ∃ k l r, T = .eqNode k l r := by
  refine exists_optimal_eqNode_of_three_sevenths_fin (n := 5) (by decide) boundaryFiveWeights
    boundaryFiveWeights_nonneg 0 ?_
  rw [boundaryFiveWeights_weight, boundaryFiveWeights_def]
  norm_num

end BoundaryWitness

end Papers.arxiv_2312_03896
