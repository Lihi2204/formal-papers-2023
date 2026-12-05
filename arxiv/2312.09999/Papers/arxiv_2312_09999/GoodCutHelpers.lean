module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09999.MinCounterexample
public import Papers.arxiv_2312_09999.CycleArcs
public import Papers.arxiv_2312_09999.GoodCutCycle

import Papers.arxiv_2312_09999.NoGoodCutPaths
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Shared Helpers for Claim 5

Provides $2$-cut separation maximality, path-bridge $\varTheta$-extraction, cyclic index arithmetic,
component tripods, and degree-$2$ cycle-edge helpers used across Subclaims 5.1–5.6 and Claim 5
of Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`).

## Main declarations

* `sep_B_from_C_implies`: if a vertex pair $\{x', y'\}$ disjoint from $B$ separates $B$ from a
  long cycle $C$, then the $B$-side component of $G - \{x', y'\}$ equals $B$ and $\{x', y'\} =
  \{x, y\}$.
* `exists_even_isCycle_of_nested_bridges`, `exists_even_isCycle_of_crossed_bridges`,
  `exists_even_isCycle_of_path_two_chords`: extract an even cycle from two overlapping or crossed
  bridges along a simple path $L$.
* `cyclicDist_eq_ite`, `exists_three_distinct_of_three_le_ncard`, `cyclicDist_shift`,
  `exists_tripod_in_comp`, `theta_of_tripod_and_two_arcs`, `odd_of_tripod_arc`,
  `degree_ne_two_edge_outside_cycle`: tripod and cyclic-order helpers for Subclaim 5.1.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 408–504.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Separation-Maximality and Path-Theta Helpers -/

section Helpers

/-- If $\{x', y'\}$ is a pair of distinct vertices disjoint from $B$ separating $B$ from a cycle $C$
of length at least $6$, then the component $B'$ of $G - \{x', y'\}$ containing $B$ equals $B$ and
$\{x', y'\} = \{x, y\}$. -/
theorem sep_B_from_C_implies {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {C : List V} (hC : IsCycleList G C) (hC6 : 6 ≤ C.length)
    {x' y' : V} (hxy' : x' ≠ y')
    (hx'B : x' ∉ compVerts G {x, y} B) (hy'B : y' ∉ compVerts G {x, y} B)
    (hsep : ∀ b ∈ compVerts G {x, y} B, ∀ c ∈ C, ∀ p : G.Walk b c,
      ∃ z ∈ p.support, z ∈ ({x', y'} : Set V)) :
    (∃ B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent,
        compVerts G {x', y'} B' = compVerts G {x, y} B) ∧
      ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) := by
  classical
  have h2 := clTwoConnected hG
  have hdisjB : Disjoint (compVerts G {x, y} B) ({x', y'} : Set V) :=
    Set.disjoint_right.mpr fun z hz hB ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | h
      · exact hx'B hB
      · exact hy'B (Set.mem_singleton_iff.mp h ▸ hB)
  obtain ⟨B', hBsubB'⟩ := exists_comp_subset_of_connected (compVerts_nonempty G {x, y} B)
    (connected_induce_compVerts G {x, y} B).preconnected hdisjB
  obtain ⟨b₀, hb₀⟩ := compVerts_nonempty G {x, y} B
  have hC_notB' : ∀ c ∈ C, c ∉ compVerts G {x', y'} B' := fun c hcC hcB' ↦ by
    obtain ⟨p⟩ :=
      (connected_induce_compVerts G {x', y'} B').preconnected ⟨b₀, hBsubB' hb₀⟩ ⟨c, hcB'⟩
    obtain ⟨z, hz, hzpair⟩ := hsep b₀ hb₀ c hcC (liftInduceWalk p)
    exact (liftInduceWalk_mem p hz).1 hzpair
  have hC_lt : ({x', y'} : Finset V).card < C.toFinset.card := by
    rw [List.toFinset_card_of_nodup hC.2.1]
    have := Finset.card_le_two (a := x') (b := y'); omega
  obtain ⟨c₀, hc₀C, hc₀xy⟩ := Finset.exists_mem_notMem_of_card_lt_card hC_lt
  have hc₀_not : c₀ ∉ ({x', y'} : Set V) := by simpa using hc₀xy
  have hcut' : IsTwoCut G x' y' := by
    refine ⟨hxy', fun hconn ↦ ?_⟩
    obtain ⟨p⟩ := hconn.preconnected ⟨b₀, (hBsubB' hb₀).1⟩ ⟨c₀, hc₀_not⟩
    obtain ⟨z, hz, hzpair⟩ := hsep b₀ hb₀ c₀ (List.mem_toFinset.mp hc₀C) (liftInduceWalk p)
    exact liftInduceWalk_mem p hz hzpair
  let D' := (G.induce ({x', y'}ᶜ : Set V)).connectedComponentMk ⟨c₀, hc₀_not⟩
  have hD'B' : D' ≠ B' := fun h ↦ hC_notB' c₀ (List.mem_toFinset.mp hc₀C) ⟨hc₀_not, h⟩
  have hD'card : 2 ≤ (compVerts G {x', y'} D').ncard := by
    have hsub : ((C.toFinset \ {x', y'} : Finset V) : Set V) ⊆ compVerts G {x', y'} D' := by
      intro v hv
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, List.mem_toFinset,
        Finset.mem_insert, Finset.mem_singleton] at hv
      have hv_not : v ∉ ({x', y'} : Set V) := fun h ↦ by
        rcases h with rfl | rfl <;> simp at hv
      exact ⟨hv_not, (comp_eq_or_eq_of_isTwoCut hG hcut' hD'B'.symm
        ((G.induce ({x', y'}ᶜ : Set V)).connectedComponentMk ⟨v, hv_not⟩)).resolve_left
          fun h ↦ hC_notB' v hv.1 ⟨hv_not, h⟩⟩
    have hcard_sdiff : 2 ≤ (C.toFinset \ {x', y'}).card := by
      have h1 := Finset.card_sdiff_add_card_inter C.toFinset ({x', y'} : Finset V)
      have h2 : (C.toFinset ∩ ({x', y'} : Finset V)).card ≤ ({x', y'} : Finset V).card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [List.toFinset_card_of_nodup hC.2.1] at h1
      have h3 := Finset.card_le_two (a := x') (b := y')
      omega
    calc 2 ≤ (C.toFinset \ {x', y'}).card := hcard_sdiff
      _ = ((C.toFinset \ {x', y'} : Finset V) : Set V).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (compVerts G {x', y'} D').ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hBeq : compVerts G {x', y'} B' = compVerts G {x, y} B := by
    by_cases hB'2 : 2 ≤ (compVerts G {x', y'} B').ncard
    · have hgood' : IsGoodCut G x' y' :=
        (isGoodCut_iff_adj_or_nontrivial hG hcut').mpr (Or.inr fun c ↦ by
          rcases comp_eq_or_eq_of_isTwoCut hG hcut' hD'B'.symm c with rfl | rfl
          exacts [hB'2, hD'card])
      have hle := hmax x' y' hgood' (fun h ↦ hx'B (hB₀sub h)) (fun h ↦ hy'B (hB₀sub h)) B'
        (hB₀sub.trans hBsubB')
      exact (Set.eq_of_subset_of_ncard_le hBsubB' hle (Set.toFinite _)).symm
    · have hB'pos : 0 < (compVerts G {x', y'} B').ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨b₀, hBsubB' hb₀⟩
      have hBpos : 0 < (compVerts G {x, y} B).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨b₀, hb₀⟩
      have hle : (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard := by omega
      exact (Set.eq_of_subset_of_ncard_le hBsubB' hle (Set.toFinite _)).symm
  refine ⟨⟨B', hBeq⟩, ?_⟩
  have hmem : ∀ w : V, w ∉ compVerts G {x, y} B → (∃ b ∈ compVerts G {x, y} B, G.Adj w b) →
      w = x' ∨ w = y' := fun w hwB ⟨b, hbB, hwb⟩ ↦
    (mem_compVerts_or_mem_of_adj (hBeq.symm ▸ hbB) hwb.symm).resolve_left fun h ↦
      hwB (hBeq ▸ h)
  have hx := hmem x (fun h ↦ h.1 (Or.inl rfl)) (exists_adj_mem_compVerts_left h2 hcut.1.1 B)
  have hy := hmem y (fun h ↦ h.1 (Or.inr rfl)) (exists_adj_mem_compVerts_right h2 hcut.1.1 B)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [(hcut.1.1 rfl).elim, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, (hcut.1.1 rfl).elim]

/-- Nested bridges on a simple path `L` yield an even cycle inside `L ∪ P₁ ∪ P₂`. -/
lemma exists_even_isCycle_of_nested_bridges {V : Type*} {G : SimpleGraph V}
    {s t : V} {L : G.Walk s t} (hL : L.IsPath)
    {i₁ i₂ i₃ i₄ : ℕ} (h12 : i₁ ≤ i₂) (h23 : i₂ < i₃) (h34 : i₃ ≤ i₄) (h4L : i₄ ≤ L.length)
    (hne_ends : ¬ (i₁ = i₂ ∧ i₃ = i₄))
    {P₁ : G.Walk (L.getVert i₁) (L.getVert i₄)}
    {P₂ : G.Walk (L.getVert i₂) (L.getVert i₃)}
    (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (h1L : ∀ z ∈ P₁.support, z ∈ L.support → z = L.getVert i₁ ∨ z = L.getVert i₄)
    (h2L : ∀ z ∈ P₂.support, z ∈ L.support → z = L.getVert i₂ ∨ z = L.getVert i₃)
    (h12_int : ∀ z ∈ P₁.support, z ∈ P₂.support →
      (z = L.getVert i₁ ∨ z = L.getVert i₄) ∧ (z = L.getVert i₂ ∨ z = L.getVert i₃))
    (hP₂len : 2 ≤ P₂.length ∨ i₂ + 1 < i₃) :
    ∃ (v₀ : V) (c : G.Walk v₀ v₀), c.IsCycle ∧ Even c.length ∧
      ∀ z ∈ c.support, z ∈ L.support ∨ z ∈ P₁.support ∨ z ∈ P₂.support := by
  have h1L_le : i₁ ≤ L.length := by omega
  have h2L_le : i₂ ≤ L.length := by omega
  have h3L_le : i₃ ≤ L.length := by omega
  have hu23 : L.getVert i₂ ≠ L.getVert i₃ := fun heq ↦ by
    have := (getVert_eq_iff_of_isPath hL h2L_le h3L_le).mp heq; omega
  let S₁ := walkSeg L i₂ i₃ (le_of_lt h23)
  let S₂L := (walkSeg L i₁ i₂ h12).reverse
  let S₂R := (walkSeg L i₃ i₄ h34).reverse
  let S₂ := S₂L.append (P₁.append S₂R)
  have hS₁ : S₁.IsPath := walkSeg_isPath hL (le_of_lt h23)
  have hS₂L_P₁ : ∀ z ∈ S₂L.support, z ∈ P₁.support → z = L.getVert i₁ := fun z hzL hzP ↦ by
    rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L h12 h2L_le] at hzL
    obtain ⟨m, hm1, hm2, rfl⟩ := hzL
    rcases h1L _ hzP (Walk.getVert_mem_support L m) with heq | heq
    · exact heq
    · have := (getVert_eq_iff_of_isPath hL (by omega) h4L).mp heq; omega
  have hP₁_S₂R : ∀ z ∈ P₁.support, z ∈ S₂R.support → z = L.getVert i₄ := fun z hzP hzR ↦ by
    rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L h34 h4L] at hzR
    obtain ⟨m, hm3, hm4, rfl⟩ := hzR
    rcases h1L _ hzP (Walk.getVert_mem_support L m) with heq | heq
    · have := (getVert_eq_iff_of_isPath hL (by omega) h1L_le).mp heq; omega
    · exact heq
  have hS₂L_S₂R : ∀ z ∈ S₂L.support, z ∉ S₂R.support := fun z hzL hzR ↦ by
    rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L h12 h2L_le] at hzL
    rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L h34 h4L] at hzR
    obtain ⟨m₁, _, hm₂, rfl⟩ := hzL; obtain ⟨m₂, hm₃, _, heq⟩ := hzR
    have := (getVert_eq_iff_of_isPath hL (by omega) (by omega)).mp heq; omega
  have hS₂_path : S₂.IsPath := by
    refine isPath_append_of_support_inter (walkSeg_isPath hL h12).reverse
      (isPath_append_of_support_inter hP₁ (walkSeg_isPath hL h34).reverse hP₁_S₂R)
      fun z hzL hzPR ↦ ?_
    rcases (Walk.mem_support_append_iff P₁ S₂R).mp hzPR with hzP | hzR
    · exact hS₂L_P₁ z hzL hzP
    · exact (hS₂L_S₂R z hzL hzR).elim
  have hd12 : ∀ z ∈ S₁.support, z ∈ S₂.support → z = L.getVert i₂ ∨ z = L.getVert i₃ := by
    intro z hz1 hz2
    rw [mem_support_walkSeg_iff L (le_of_lt h23) h3L_le] at hz1
    obtain ⟨m, hm2, hm3, rfl⟩ := hz1
    rcases (Walk.mem_support_append_iff S₂L _).mp hz2 with hzL | hzPR
    · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L h12 h2L_le] at hzL
      obtain ⟨k, _, hk2, heq⟩ := hzL
      have := (getVert_eq_iff_of_isPath hL (by omega) (by omega)).mp heq
      exact Or.inl (by congr 1; omega)
    · rcases (Walk.mem_support_append_iff P₁ S₂R).mp hzPR with hzP | hzR
      · rcases h1L _ hzP (Walk.getVert_mem_support L m) with heq | heq
        · have := (getVert_eq_iff_of_isPath hL (by omega) h1L_le).mp heq
          exact Or.inl (by congr 1; omega)
        · have := (getVert_eq_iff_of_isPath hL (by omega) h4L).mp heq
          exact Or.inr (by congr 1; omega)
      · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L h34 h4L] at hzR
        obtain ⟨k, hk3, _, heq⟩ := hzR
        have := (getVert_eq_iff_of_isPath hL (by omega) (by omega)).mp heq
        exact Or.inr (by congr 1; omega)
  have hd13 : ∀ z ∈ S₁.support, z ∈ P₂.support → z = L.getVert i₂ ∨ z = L.getVert i₃ := by
    intro z hz1 hz3
    rw [mem_support_walkSeg_iff L (le_of_lt h23) h3L_le] at hz1
    obtain ⟨m, _, _, rfl⟩ := hz1
    exact h2L _ hz3 (Walk.getVert_mem_support L m)
  have hd23 : ∀ z ∈ S₂.support, z ∈ P₂.support → z = L.getVert i₂ ∨ z = L.getVert i₃ := by
    intro z hz2 hz3
    rcases (Walk.mem_support_append_iff S₂L _).mp hz2 with hzL | hzPR
    · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L h12 h2L_le] at hzL
      obtain ⟨m, hm1, hm2, rfl⟩ := hzL
      rcases h2L _ hz3 (Walk.getVert_mem_support L m) with heq | heq
      · exact Or.inl heq
      · have := (getVert_eq_iff_of_isPath hL (by omega) h3L_le).mp heq; omega
    · rcases (Walk.mem_support_append_iff P₁ S₂R).mp hzPR with hzP | hzR
      · exact (h12_int z hzP hz3).2
      · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L h34 h4L] at hzR
        obtain ⟨m, hm3, hm4, rfl⟩ := hzR
        rcases h2L _ hz3 (Walk.getVert_mem_support L m) with heq | heq
        · have := (getVert_eq_iff_of_isPath hL (by omega) h2L_le).mp heq; omega
        · exact Or.inr heq
  have hne12 : S₁ ≠ S₂ := by
    intro heq
    have hnot1 : i₁ < i₂ → L.getVert i₁ ∉ S₁.support := fun hlt hm ↦ by
      rw [mem_support_walkSeg_iff L (le_of_lt h23) h3L_le] at hm
      obtain ⟨m, _, _, hm_eq⟩ := hm
      have := (getVert_eq_iff_of_isPath hL h1L_le (by omega)).mp hm_eq.symm; omega
    have hnot4 : i₃ < i₄ → L.getVert i₄ ∉ S₁.support := fun hlt hm ↦ by
      rw [mem_support_walkSeg_iff L (le_of_lt h23) h3L_le] at hm
      obtain ⟨m, _, _, hm_eq⟩ := hm
      have := (getVert_eq_iff_of_isPath hL h4L (by omega)).mp hm_eq.symm; omega
    by_cases h12' : i₁ < i₂
    · apply hnot1 h12'; rw [heq]; simp only [S₂, S₂L, S₂R, Walk.mem_support_append_iff,
        Walk.support_reverse, List.mem_reverse]
      exact Or.inl ((mem_support_walkSeg_iff L h12 h2L_le).mpr ⟨i₁, le_rfl, h12, rfl⟩)
    · have h34' : i₃ < i₄ := by omega
      apply hnot4 h34'; rw [heq]; simp only [S₂, S₂L, S₂R, Walk.mem_support_append_iff,
        Walk.support_reverse, List.mem_reverse]
      exact Or.inr (Or.inr ((mem_support_walkSeg_iff L h34 h4L).mpr ⟨i₄, h34, le_rfl, rfl⟩))
  have hne23 : S₂ ≠ P₂ := by
    intro heq
    by_cases h12' : i₁ < i₂
    · have hm : L.getVert i₁ ∈ P₂.support := by
        rw [← heq]; simp only [S₂, S₂L, S₂R, Walk.mem_support_append_iff, Walk.support_reverse,
          List.mem_reverse]
        exact Or.inl ((mem_support_walkSeg_iff L h12 h2L_le).mpr ⟨i₁, le_rfl, h12, rfl⟩)
      rcases h2L _ hm (Walk.getVert_mem_support L i₁) with h | h <;>
        have := (getVert_eq_iff_of_isPath hL h1L_le (by omega)).mp h <;> omega
    · have h34' : i₃ < i₄ := by omega
      have hm : L.getVert i₄ ∈ P₂.support := by
        rw [← heq]; simp only [S₂, S₂L, S₂R, Walk.mem_support_append_iff, Walk.support_reverse,
          List.mem_reverse]
        exact Or.inr (Or.inr ((mem_support_walkSeg_iff L h34 h4L).mpr ⟨i₄, h34, le_rfl, rfl⟩))
      rcases h2L _ hm (Walk.getVert_mem_support L i₄) with h | h <;>
        have := (getVert_eq_iff_of_isPath hL h4L (by omega)).mp h <;> omega
  have hne13 : S₁ ≠ P₂ := by
    rcases hP₂len with hlen2 | hgap
    · by_cases hlen1 : 2 ≤ S₁.length
      · exact ne_of_two_le_length_of_internallyDisjoint hS₁ hlen1 hd13
      · intro h; have := congrArg Walk.length h; omega
    · exact ne_of_two_le_length_of_internallyDisjoint hS₁
        (by simp only [S₁, walkSeg_length L (le_of_lt h23) h3L_le]; omega) hd13
  obtain ⟨c, hc, hceven, hcsupp⟩ :=
    exists_even_isCycle_of_theta hu23 hS₁ hS₂_path hP₂ hne12 hne23 hne13 hd12 hd23 hd13
  refine ⟨L.getVert i₂, c, hc, hceven, fun z hz ↦ ?_⟩
  rcases hcsupp z hz with h1 | h2 | h3
  · exact Or.inl (by
      rw [mem_support_walkSeg_iff L (le_of_lt h23) h3L_le] at h1
      obtain ⟨m, _, _, rfl⟩ := h1; exact Walk.getVert_mem_support L m)
  · rcases (Walk.mem_support_append_iff S₂L _).mp h2 with hzL | hzPR
    · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L h12 h2L_le] at hzL
      obtain ⟨m, _, _, rfl⟩ := hzL; exact Or.inl (Walk.getVert_mem_support L m)
    · rcases (Walk.mem_support_append_iff P₁ S₂R).mp hzPR with hzP | hzR
      · exact Or.inr (Or.inl hzP)
      · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L h34 h4L] at hzR
        obtain ⟨m, _, _, rfl⟩ := hzR; exact Or.inl (Walk.getVert_mem_support L m)
  · exact Or.inr (Or.inr h3)

/-- Crossed bridges on a simple path `L` yield an even cycle inside `L ∪ P₁ ∪ P₂`. -/
lemma exists_even_isCycle_of_crossed_bridges {V : Type*} {G : SimpleGraph V}
    {s t : V} {L : G.Walk s t} (hL : L.IsPath)
    {i₁ i₂ i₃ i₄ : ℕ} (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h34 : i₃ < i₄) (h4L : i₄ ≤ L.length)
    {P₁ : G.Walk (L.getVert i₁) (L.getVert i₃)}
    {P₂ : G.Walk (L.getVert i₂) (L.getVert i₄)}
    (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (h1L : ∀ z ∈ P₁.support, z ∈ L.support → z = L.getVert i₁ ∨ z = L.getVert i₃)
    (h2L : ∀ z ∈ P₂.support, z ∈ L.support → z = L.getVert i₂ ∨ z = L.getVert i₄)
    (h12_int : ∀ z ∈ P₁.support, z ∈ P₂.support →
      (z = L.getVert i₁ ∨ z = L.getVert i₃) ∧ (z = L.getVert i₂ ∨ z = L.getVert i₄)) :
    ∃ (v₀ : V) (c : G.Walk v₀ v₀), c.IsCycle ∧ Even c.length ∧
      ∀ z ∈ c.support, z ∈ L.support ∨ z ∈ P₁.support ∨ z ∈ P₂.support := by
  have h1L_le : i₁ ≤ L.length := by omega
  have h2L_le : i₂ ≤ L.length := by omega
  have h3L_le : i₃ ≤ L.length := by omega
  have hu23 : L.getVert i₂ ≠ L.getVert i₃ := fun heq ↦ by
    have := (getVert_eq_iff_of_isPath hL h2L_le h3L_le).mp heq; omega
  let S₁ := walkSeg L i₂ i₃ (le_of_lt h23)
  let S₂ := (walkSeg L i₁ i₂ (le_of_lt h12)).reverse.append P₁
  let S₃ := P₂.append (walkSeg L i₃ i₄ (le_of_lt h34)).reverse
  have hS₁ : S₁.IsPath := walkSeg_isPath hL (le_of_lt h23)
  have hS₂ : S₂.IsPath := isPath_append_of_support_inter (walkSeg_isPath hL (le_of_lt h12)).reverse
    hP₁ fun z hzL hzP ↦ by
      rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L (le_of_lt h12) h2L_le]
        at hzL
      obtain ⟨m, hm1, hm2, rfl⟩ := hzL
      rcases h1L _ hzP (Walk.getVert_mem_support L m) with heq | heq
      · exact heq
      · have := (getVert_eq_iff_of_isPath hL (by omega) h3L_le).mp heq; omega
  have hS₃ : S₃.IsPath :=
    isPath_append_of_support_inter hP₂ (walkSeg_isPath hL (le_of_lt h34)).reverse
    fun z hzP hzL ↦ by
      rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L (le_of_lt h34) h4L]
        at hzL
      obtain ⟨m, hm3, hm4, rfl⟩ := hzL
      rcases h2L _ hzP (Walk.getVert_mem_support L m) with heq | heq
      · have := (getVert_eq_iff_of_isPath hL (by omega) h2L_le).mp heq; omega
      · exact heq
  have hd12 : ∀ z ∈ S₁.support, z ∈ S₂.support → z = L.getVert i₂ ∨ z = L.getVert i₃ := by
    intro z hz1 hz2
    rw [mem_support_walkSeg_iff L (le_of_lt h23) h3L_le] at hz1
    obtain ⟨m, hm2, hm3, rfl⟩ := hz1
    rcases (Walk.mem_support_append_iff _ P₁).mp hz2 with hzL | hzP
    · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L (le_of_lt h12) h2L_le]
        at hzL
      obtain ⟨k, _, hk2, heq⟩ := hzL
      have := (getVert_eq_iff_of_isPath hL (by omega) (by omega)).mp heq
      exact Or.inl (by congr 1; omega)
    · rcases h1L _ hzP (Walk.getVert_mem_support L m) with heq | heq
      · have := (getVert_eq_iff_of_isPath hL (by omega) h1L_le).mp heq; omega
      · exact Or.inr heq
  have hd13 : ∀ z ∈ S₁.support, z ∈ S₃.support → z = L.getVert i₂ ∨ z = L.getVert i₃ := by
    intro z hz1 hz3
    rw [mem_support_walkSeg_iff L (le_of_lt h23) h3L_le] at hz1
    obtain ⟨m, hm2, hm3, rfl⟩ := hz1
    rcases (Walk.mem_support_append_iff P₂ _).mp hz3 with hzP | hzL
    · rcases h2L _ hzP (Walk.getVert_mem_support L m) with heq | heq
      · exact Or.inl heq
      · have := (getVert_eq_iff_of_isPath hL (by omega) h4L).mp heq; omega
    · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L (le_of_lt h34) h4L]
        at hzL
      obtain ⟨k, hk3, _, heq⟩ := hzL
      have := (getVert_eq_iff_of_isPath hL (by omega) (by omega)).mp heq
      exact Or.inr (by congr 1; omega)
  have hd23 : ∀ z ∈ S₂.support, z ∈ S₃.support → z = L.getVert i₂ ∨ z = L.getVert i₃ := by
    intro z hz2 hz3
    rcases (Walk.mem_support_append_iff _ P₁).mp hz2 with hzL2 | hzP1 <;>
      rcases (Walk.mem_support_append_iff P₂ _).mp hz3 with hzP2 | hzL3
    · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L (le_of_lt h12) h2L_le]
        at hzL2
      obtain ⟨m, hm1, hm2, rfl⟩ := hzL2
      rcases h2L _ hzP2 (Walk.getVert_mem_support L m) with heq | heq
      · exact Or.inl heq
      · have := (getVert_eq_iff_of_isPath hL (by omega) h4L).mp heq; omega
    · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L (le_of_lt h12) h2L_le]
        at hzL2
      rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L (le_of_lt h34) h4L]
        at hzL3
      obtain ⟨m₁, _, hm₂, rfl⟩ := hzL2; obtain ⟨m₂, hm₃, _, heq⟩ := hzL3
      have := (getVert_eq_iff_of_isPath hL (by omega) (by omega)).mp heq; omega
    · rcases (h12_int z hzP1 hzP2).1 with h1 | h1 <;>
        rcases (h12_int z hzP1 hzP2).2 with h | h
      · have := (getVert_eq_iff_of_isPath hL h1L_le h2L_le).mp (h1.symm.trans h); omega
      · have := (getVert_eq_iff_of_isPath hL h1L_le h4L).mp (h1.symm.trans h); omega
      · have := (getVert_eq_iff_of_isPath hL h3L_le h2L_le).mp (h1.symm.trans h); omega
      · have := (getVert_eq_iff_of_isPath hL h3L_le h4L).mp (h1.symm.trans h); omega
    · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L (le_of_lt h34) h4L]
        at hzL3
      obtain ⟨m, hm3, hm4, rfl⟩ := hzL3
      rcases h1L _ hzP1 (Walk.getVert_mem_support L m) with heq | heq
      · have := (getVert_eq_iff_of_isPath hL (by omega) h1L_le).mp heq; omega
      · exact Or.inr heq
  have hu1_S2 : L.getVert i₁ ∈ S₂.support := by
    simp only [S₂, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
    exact Or.inl
      ((mem_support_walkSeg_iff L (le_of_lt h12) h2L_le).mpr ⟨i₁, le_rfl, le_of_lt h12, rfl⟩)
  have hu4_S3 : L.getVert i₄ ∈ S₃.support := by
    simp only [S₃, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
    exact Or.inr
      ((mem_support_walkSeg_iff L (le_of_lt h34) h4L).mpr ⟨i₄, le_of_lt h34, le_rfl, rfl⟩)
  have hu1_n1 : L.getVert i₁ ∉ S₁.support := fun hm ↦ by
    rw [mem_support_walkSeg_iff L (le_of_lt h23) h3L_le] at hm
    obtain ⟨m, _, _, heq⟩ := hm
    have := (getVert_eq_iff_of_isPath hL h1L_le (by omega)).mp heq.symm; omega
  have hu4_n1 : L.getVert i₄ ∉ S₁.support := fun hm ↦ by
    rw [mem_support_walkSeg_iff L (le_of_lt h23) h3L_le] at hm
    obtain ⟨m, _, _, heq⟩ := hm
    have := (getVert_eq_iff_of_isPath hL h4L (by omega)).mp heq.symm; omega
  have hu1_n3 : L.getVert i₁ ∉ S₃.support := fun hm ↦ by
    rcases (Walk.mem_support_append_iff P₂ _).mp hm with hzP | hzL
    · rcases h2L _ hzP (Walk.getVert_mem_support L i₁) with heq | heq <;>
        have := (getVert_eq_iff_of_isPath hL h1L_le (by omega)).mp heq <;> omega
    · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L (le_of_lt h34) h4L]
        at hzL
      obtain ⟨m, _, _, heq⟩ := hzL
      have := (getVert_eq_iff_of_isPath hL h1L_le (by omega)).mp heq.symm; omega
  have hne12 : S₁ ≠ S₂ := fun h ↦ hu1_n1 (h ▸ hu1_S2)
  have hne23 : S₂ ≠ S₃ := fun h ↦ hu1_n3 (h ▸ hu1_S2)
  have hne13 : S₁ ≠ S₃ := fun h ↦ hu4_n1 (h ▸ hu4_S3)
  obtain ⟨c, hc, hceven, hcsupp⟩ :=
    exists_even_isCycle_of_theta hu23 hS₁ hS₂ hS₃ hne12 hne23 hne13 hd12 hd23 hd13
  refine ⟨L.getVert i₂, c, hc, hceven, fun z hz ↦ ?_⟩
  rcases hcsupp z hz with h1 | h2 | h3
  · exact Or.inl (by
      rw [mem_support_walkSeg_iff L (le_of_lt h23) h3L_le] at h1
      obtain ⟨m, _, _, rfl⟩ := h1; exact Walk.getVert_mem_support L m)
  · rcases (Walk.mem_support_append_iff _ P₁).mp h2 with hzL | hzP
    · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L (le_of_lt h12) h2L_le]
        at hzL
      obtain ⟨m, _, _, rfl⟩ := hzL; exact Or.inl (Walk.getVert_mem_support L m)
    · exact Or.inr (Or.inl hzP)
  · rcases (Walk.mem_support_append_iff P₂ _).mp h3 with hzP | hzL
    · exact Or.inr (Or.inr hzP)
    · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff L (le_of_lt h34) h4L]
        at hzL
      obtain ⟨m, _, _, rfl⟩ := hzL; exact Or.inl (Walk.getVert_mem_support L m)

/-- Unified extraction of an even cycle from two overlapping or crossed bridges `Q` and `P` on a
simple path `L`. -/
lemma exists_even_isCycle_of_path_two_chords {V : Type*} {G : SimpleGraph V}
    {s t : V} {L : G.Walk s t} (hL : L.IsPath)
    {i_a i_b i_w i_z : ℕ} (hab : i_a < i_b) (hbL : i_b ≤ L.length)
    (hwz : i_w < i_z) (hzL : i_z ≤ L.length) (haz : i_a < i_z) (hwb : i_w < i_b)
    (hne_abwz : ¬ (i_a = i_w ∧ i_b = i_z))
    {Q : G.Walk (L.getVert i_a) (L.getVert i_b)}
    {P : G.Walk (L.getVert i_w) (L.getVert i_z)}
    (hQ : Q.IsPath) (hP : P.IsPath)
    (hQL : ∀ v ∈ Q.support, v ∈ L.support → v = L.getVert i_a ∨ v = L.getVert i_b)
    (hPL : ∀ v ∈ P.support, v ∈ L.support → v = L.getVert i_w ∨ v = L.getVert i_z)
    (hQP : ∀ v ∈ Q.support, v ∈ P.support →
      (v = L.getVert i_a ∨ v = L.getVert i_b) ∧ (v = L.getVert i_w ∨ v = L.getVert i_z))
    (hQlen : 2 ≤ Q.length ∨ i_a + 1 < i_b) (hPlen : 2 ≤ P.length ∨ i_w + 1 < i_z) :
    ∃ (v₀ : V) (c : G.Walk v₀ v₀), c.IsCycle ∧ Even c.length ∧
      ∀ z ∈ c.support, z ∈ L.support ∨ z ∈ Q.support ∨ z ∈ P.support := by
  by_cases h1 : i_a ≤ i_w ∧ i_z ≤ i_b
  · exact exists_even_isCycle_of_nested_bridges hL h1.1 hwz h1.2 hbL
      (fun ⟨h1', h2'⟩ ↦ hne_abwz ⟨h1', h2'.symm⟩) hQ hP hQL hPL hQP hPlen
  · by_cases h2 : i_w ≤ i_a ∧ i_b ≤ i_z
    · obtain ⟨v₀, c, hc, hce, hcs⟩ := exists_even_isCycle_of_nested_bridges hL h2.1 hab h2.2 hzL
        (fun ⟨h1', h2'⟩ ↦ hne_abwz ⟨h1'.symm, h2'⟩) hP hQ hPL hQL
        (fun z h1' h2' ↦ (hQP z h2' h1').symm) hQlen
      exact ⟨v₀, c, hc, hce, fun z hz ↦ (hcs z hz).imp_right fun h ↦ h.symm⟩
    · by_cases h3 : i_a < i_w
      · have hbz : i_b < i_z := by omega
        exact exists_even_isCycle_of_crossed_bridges hL h3 hwb hbz hzL hQ hP hQL hPL hQP
      · have hwa : i_w < i_a := by omega
        have hzb : i_z < i_b := by omega
        obtain ⟨v₀, c, hc, hce, hcs⟩ :=
          exists_even_isCycle_of_crossed_bridges hL hwa haz hzb hbL hP hQ hPL hQL
            (fun z h1' h2' ↦ (hQP z h2' h1').symm)
        exact ⟨v₀, c, hc, hce, fun z hz ↦ (hcs z hz).imp_right fun h ↦ h.symm⟩

end Helpers

/-! ### 2. Cyclic Order, Tripods, and Degree-2 Cycle-Edge Helpers -/

section TripodAndCycleHelpers

/-- Normal form of cyclic distance `(b + n - a) % n` for `a, b < n`. -/
lemma cyclicDist_eq_ite {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (b + n - a) % n = if a ≤ b then b - a else b + n - a := by
  split_ifs with h
  · rw [show b + n - a = (b - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Extract three pairwise distinct elements from a finite set of cardinality at least `3`. -/
lemma exists_three_distinct_of_three_le_ncard {V : Type*} [Finite V] {S : Set V}
    (hS : 3 ≤ S.ncard) :
    ∃ u₁ u₂ u₃ : V, u₁ ∈ S ∧ u₂ ∈ S ∧ u₃ ∈ S ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
  classical
  have h1 : 1 < S.ncard := by omega
  obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := (Set.one_lt_ncard (Set.toFinite S)).mp h1
  have hlt : ({u₁, u₂} : Set V).ncard < S.ncard := by rw [Set.ncard_pair h12]; exact hS
  obtain ⟨u₃, hu₃, hu₃not⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu₃not
  exact ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12, Ne.symm hu₃not.1, Ne.symm hu₃not.2⟩

/-- Cyclic rotation of a strictly ordered triple `(i₁, i₂, i₃)`. -/
lemma cyclicDist_shift {n i₁ i₂ i₃ : ℕ} (hi₁ : i₁ < n) (hi₂ : i₂ < n) (hi₃ : i₃ < n)
    (h12 : 0 < (i₂ + n - i₁) % n) (h23 : (i₂ + n - i₁) % n < (i₃ + n - i₁) % n) :
    (0 < (i₃ + n - i₂) % n ∧ (i₃ + n - i₂) % n < (i₁ + n - i₂) % n) ∧
      (0 < (i₁ + n - i₃) % n ∧ (i₁ + n - i₃) % n < (i₂ + n - i₃) % n) := by
  simp only [cyclicDist_eq_ite hi₁ hi₂, cyclicDist_eq_ite hi₁ hi₃, cyclicDist_eq_ite hi₂ hi₃,
    cyclicDist_eq_ite hi₂ hi₁, cyclicDist_eq_ite hi₃ hi₁, cyclicDist_eq_ite hi₃ hi₂] at *
  split_ifs at * <;> omega

/-- Extract a tripod from a vertex in `D₁` to three distinct neighbors of `D₁` on `C`. -/
lemma exists_tripod_in_comp {V : Type*} {G : SimpleGraph V} {C : List V}
    (D₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent)
    {u₁ u₂ u₃ : V} (hu₁ : u₁ ∈ compNeighbors G {v : V | v ∈ C} D₁)
    (hu₂ : u₂ ∈ compNeighbors G {v : V | v ∈ C} D₁)
    (hu₃ : u₃ ∈ compNeighbors G {v : V | v ∈ C} D₁)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    ∃ (z : V) (π₁ : G.Walk z u₁) (π₂ : G.Walk z u₂) (π₃ : G.Walk z u₃),
      z ∈ compVerts G {v : V | v ∈ C} D₁ ∧
      π₁.IsPath ∧ π₂.IsPath ∧ π₃.IsPath ∧
      1 ≤ π₁.length ∧ 1 ≤ π₂.length ∧ 1 ≤ π₃.length ∧
      (∀ w ∈ π₁.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨ w = u₁) ∧
      (∀ w ∈ π₂.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨ w = u₂) ∧
      (∀ w ∈ π₃.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨ w = u₃) ∧
      (∀ w ∈ π₁.support, w ∈ π₂.support → w = z) ∧
      (∀ w ∈ π₁.support, w ∈ π₃.support → w = z) ∧
      (∀ w ∈ π₂.support, w ∈ π₃.support → w = z) := by
  obtain ⟨hu₁C, w₁, hw₁, hadj₁⟩ := hu₁
  obtain ⟨hu₂C, w₂, hw₂, hadj₂⟩ := hu₂
  obtain ⟨hu₃C, w₃, hw₃, hadj₃⟩ := hu₃
  obtain ⟨z, hzC, π₁, π₂, π₃, hzD, hp₁, hp₂, hp₃, hd₁, hd₂, hd₃,
      hs₁, hs₂, hs₃, ht12, ht13, ht23⟩ :=
    exists_tripod_of_component D₁ hu₁C hu₂C hu₃C h12 h13 h23
      ⟨⟨w₁, hw₁.1⟩, hw₁.2, hadj₁⟩ ⟨⟨w₂, hw₂.1⟩, hw₂.2, hadj₂⟩ ⟨⟨w₃, hw₃.1⟩, hw₃.2, hadj₃⟩
  have hlen1 : ∀ {a b : V} (p : G.Walk a b), p.darts ≠ [] → 1 ≤ p.length := by
    intro a b p hp; cases p with | nil => exact (hp rfl).elim | cons _ _ => simp
  have hmem : ∀ {b : V} (p : G.Walk z b),
      (∀ w ∈ p.support.dropLast, ∃ hx : w ∉ {v : V | v ∈ C},
        (G.induce {v : V | v ∈ C}ᶜ).connectedComponentMk ⟨w, hx⟩ = D₁) →
      ∀ w ∈ p.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨ w = b := by
    intro b p hp w hw
    have hsup : p.support = p.support.dropLast ++ [b] := by
      conv_lhs => rw [← List.dropLast_append_getLast p.support_ne_nil]
      rw [Walk.getLast_support]
    rw [hsup, List.mem_append, List.mem_singleton] at hw
    exact hw.imp (fun h ↦ let ⟨hx, hD⟩ := hp w h; ⟨hx, hD⟩) id
  have hinter : ∀ {b₁ b₂ : V} (p : G.Walk z b₁) (q : G.Walk z b₂),
      (∀ w ∈ p.support.tail, w ∉ q.support) → ∀ w ∈ p.support, w ∈ q.support → w = z := by
    intro b₁ b₂ p q hpq w hwp hwq
    by_contra hne
    have htail : w ∈ p.support.tail := by
      cases p with
      | nil => exact (hne (by simpa using hwp)).elim
      | cons _ r => simp only [Walk.support_cons, List.mem_cons] at hwp; exact hwp.resolve_left hne
    exact hpq w htail hwq
  exact ⟨z, π₁, π₂, π₃, ⟨hzC, hzD⟩, hp₁, hp₂, hp₃,
    hlen1 π₁ hd₁, hlen1 π₂ hd₂, hlen1 π₃ hd₃,
    hmem π₁ hs₁, hmem π₂ hs₂, hmem π₃ hs₃,
    hinter π₁ π₂ ht12, hinter π₁ π₃ ht13, hinter π₂ π₃ ht23⟩

/-- A tripod `(π₁, π₂, π₃)` from `z ∉ C` to cyclically ordered `(C[i₁], C[i₂], C[i₃])` together
with the arc `C[i₁, i₃]` forms a $\varTheta$ containing an even cycle supported in
`C[i₁, i₃] ∪ π₁ ∪ π₂ ∪ π₃`. -/
lemma theta_of_tripod_and_two_arcs {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) {i₁ i₂ i₃ : ℕ}
    (hi₁ : i₁ < C.length) (hi₂ : i₂ < C.length) (hi₃ : i₃ < C.length)
    (h12_pos : 0 < (i₂ + C.length - i₁) % C.length)
    (h123 : (i₂ + C.length - i₁) % C.length < (i₃ + C.length - i₁) % C.length)
    {z : V} (hzC : z ∉ C)
    {π₁ : G.Walk z (C[i₁]'hi₁)} {π₂ : G.Walk z (C[i₂]'hi₂)} {π₃ : G.Walk z (C[i₃]'hi₃)}
    (hp₁ : π₁.IsPath) (hp₂ : π₂.IsPath) (hp₃ : π₃.IsPath)
    (h1C : ∀ w ∈ π₁.support, w ∈ C → w = C[i₁]'hi₁)
    (h2C : ∀ w ∈ π₂.support, w ∈ C → w = C[i₂]'hi₂)
    (h3C : ∀ w ∈ π₃.support, w ∈ C → w = C[i₃]'hi₃)
    (ht12 : ∀ w ∈ π₁.support, w ∈ π₂.support → w = z)
    (ht13 : ∀ w ∈ π₁.support, w ∈ π₃.support → w = z)
    (ht23 : ∀ w ∈ π₂.support, w ∈ π₃.support → w = z) :
    ∃ (v₀ : V) (c : G.Walk v₀ v₀), c.IsCycle ∧ Even c.length ∧
      ∀ w ∈ c.support,
        w ∈ (cycleArc G hC i₁ i₃ hi₁ hi₃).support ∨
          w ∈ π₁.support ∨ w ∈ π₂.support ∨ w ∈ π₃.support := by
  have hne12 : i₁ ≠ i₂ := fun h ↦ by subst h; rw [cyclicDist_self] at h12_pos; omega
  have hne13 : i₁ ≠ i₃ := fun h ↦ by subst h; rw [cyclicDist_self] at h123; omega
  have hne23 : i₂ ≠ i₃ := fun h ↦ by subst h; omega
  have hu12 : C[i₁]'hi₁ ≠ C[i₂]'hi₂ := fun h ↦ hne12 (hC.getElem_inj hi₁ hi₂ h)
  have hu13 : C[i₁]'hi₁ ≠ C[i₃]'hi₃ := fun h ↦ hne13 (hC.getElem_inj hi₁ hi₃ h)
  have hu23 : C[i₂]'hi₂ ≠ C[i₃]'hi₃ := fun h ↦ hne23 (hC.getElem_inj hi₂ hi₃ h)
  have hzu₂ : z ≠ C[i₂]'hi₂ := fun h ↦ hzC (h ▸ List.getElem_mem hi₂)
  let A₁₂ := cycleArc G hC i₁ i₂ hi₁ hi₂
  let A₂₃ := cycleArc G hC i₂ i₃ hi₂ hi₃
  let A₁₃ := cycleArc G hC i₁ i₃ hi₁ hi₃
  have hsplit := cycleArc_split G hC hi₁ hi₂ hi₃ (le_of_lt h123)
  have hu1_not23 : C[i₁]'hi₁ ∉ A₂₃.support := fun h ↦ by
    obtain ⟨k, hk, heq, hle⟩ := (cycleArc_mem_support_iff G hC hi₂ hi₃ _).mp h
    obtain rfl : i₁ = k := hC.getElem_inj hi₁ hk heq
    have := (cyclicDist_shift hi₁ hi₂ hi₃ h12_pos h123).1.2; omega
  have hu3_not12 : C[i₃]'hi₃ ∉ A₁₂.support := fun h ↦ by
    obtain ⟨k, hk, heq, hle⟩ := (cycleArc_mem_support_iff G hC hi₁ hi₂ _).mp h
    obtain rfl : i₃ = k := hC.getElem_inj hi₃ hk heq; omega
  let p₁ : G.Walk z (C[i₂]'hi₂) := π₁.append A₁₂
  let p₃ : G.Walk z (C[i₂]'hi₂) := π₃.append A₂₃.reverse
  have hp₁' : p₁.IsPath := isPath_append_of_support_inter hp₁ (cycleArc_isPath G hC i₁ i₂ hi₁ hi₂)
    fun w hw1 hwA ↦ h1C w hw1 (cycleArc_mem_list G hC hi₁ hi₂ hwA)
  have hp₃' : p₃.IsPath :=
    isPath_append_of_support_inter hp₃ (cycleArc_isPath G hC i₂ i₃ hi₂ hi₃).reverse
      fun w hw3 hwA ↦ h3C w hw3 (cycleArc_mem_list G hC hi₂ hi₃ (by simpa using hwA))
  have hd12 : ∀ w ∈ p₁.support, w ∈ π₂.support → w = z ∨ w = C[i₂]'hi₂ := fun w hw1 hw2 ↦ by
    rcases (Walk.mem_support_append_iff π₁ A₁₂).mp hw1 with h | h
    · exact Or.inl (ht12 w h hw2)
    · exact Or.inr (h2C w hw2 (cycleArc_mem_list G hC hi₁ hi₂ h))
  have hd23 : ∀ w ∈ π₂.support, w ∈ p₃.support → w = z ∨ w = C[i₂]'hi₂ := fun w hw2 hw3 ↦ by
    rcases (Walk.mem_support_append_iff π₃ A₂₃.reverse).mp hw3 with h | h
    · exact Or.inl (ht23 w hw2 h)
    · exact Or.inr (h2C w hw2 (cycleArc_mem_list G hC hi₂ hi₃ (by simpa using h)))
  have hd13 : ∀ w ∈ p₁.support, w ∈ p₃.support → w = z ∨ w = C[i₂]'hi₂ := fun w hw1 hw3 ↦ by
    rcases (Walk.mem_support_append_iff π₁ A₁₂).mp hw1 with h1 | h1 <;>
      rcases (Walk.mem_support_append_iff π₃ A₂₃.reverse).mp hw3 with h3 | h3
    · exact Or.inl (ht13 w h1 h3)
    · have := h1C w h1 (cycleArc_mem_list G hC hi₂ hi₃ (by simpa using h3))
      exact (hu1_not23 (this ▸ by simpa using h3)).elim
    · have := h3C w h3 (cycleArc_mem_list G hC hi₁ hi₂ h1)
      exact (hu3_not12 (this ▸ h1)).elim
    · exact Or.inr (hsplit.2.2 w h1 (by simpa using h3))
  have hu1_p1 : C[i₁]'hi₁ ∈ p₁.support :=
    (Walk.mem_support_append_iff π₁ A₁₂).mpr (Or.inl (Walk.end_mem_support π₁))
  have hu1_np2 : C[i₁]'hi₁ ∉ π₂.support := fun h ↦
    hu12 (h2C _ h (List.getElem_mem hi₁))
  have hu1_np3 : C[i₁]'hi₁ ∉ p₃.support := fun h ↦ by
    rcases (Walk.mem_support_append_iff π₃ A₂₃.reverse).mp h with h3 | hA
    · exact hu13 (h3C _ h3 (List.getElem_mem hi₁))
    · exact hu1_not23 (by simpa using hA)
  have hu3_p3 : C[i₃]'hi₃ ∈ p₃.support :=
    (Walk.mem_support_append_iff π₃ A₂₃.reverse).mpr (Or.inl (Walk.end_mem_support π₃))
  have hu3_np2 : C[i₃]'hi₃ ∉ π₂.support := fun h ↦
    hu23.symm (h2C _ h (List.getElem_mem hi₃))
  obtain ⟨c, hc, hce, hcs⟩ := exists_even_isCycle_of_theta hzu₂ hp₁' hp₂ hp₃'
    (fun h ↦ hu1_np2 (h ▸ hu1_p1)) (fun h ↦ hu3_np2 (h.symm ▸ hu3_p3))
    (fun h ↦ hu1_np3 (h ▸ hu1_p1)) hd12 hd23 hd13
  refine ⟨z, c, hc, hce, fun w hw ↦ ?_⟩
  rcases hcs w hw with h1 | h2 | h3
  · rcases (Walk.mem_support_append_iff π₁ A₁₂).mp h1 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl ((hsplit.2.1 w).mp ((Walk.mem_support_append_iff A₁₂ A₂₃).mpr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h2))
  · rcases (Walk.mem_support_append_iff π₃ A₂₃.reverse).mp h3 with h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl ((hsplit.2.1 w).mp
        ((Walk.mem_support_append_iff A₁₂ A₂₃).mpr (Or.inr (by simpa using h))))

/-- If a vertex `uc ∈ N_C(B₁)` lies outside the cycle `πa ∪ C[ia, ib] ∪ πb`, then that cycle must
have odd length by `B₁`-maximality. -/
lemma odd_of_tripod_arc {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : V} {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent}
    {C₀ : List V} {B₁ : (G.induce {v : V | v ∈ C₀}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C₀} B₁)
    (hC₀G1 : ∀ v ∈ C₀, v ∈ compVerts G {x, y} D ∪ {x, y})
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C₀} B₁).ncard)
    {C : List V} (hC : IsCycleList G C) (hCmem : ∀ v : V, v ∈ C ↔ v ∈ C₀)
    {ia ib : ℕ} (hia : ia < C.length) (hib : ib < C.length) (hab : ia ≠ ib)
    {z : V} {πa : G.Walk z (C[ia]'hia)} {πb : G.Walk z (C[ib]'hib)}
    (hp_a : πa.IsPath) (hp_b : πb.IsPath)
    (haC : ∀ w ∈ πa.support, w ∈ C → w = C[ia]'hia)
    (hbC : ∀ w ∈ πb.support, w ∈ C → w = C[ib]'hib)
    (haG1 : ∀ w ∈ πa.support, w ∈ compVerts G {x, y} D ∪ {x, y})
    (hbG1 : ∀ w ∈ πb.support, w ∈ compVerts G {x, y} D ∪ {x, y})
    (ha_nB1 : ∀ w ∈ πa.support, w ∉ compVerts G {v : V | v ∈ C₀} B₁)
    (hb_nB1 : ∀ w ∈ πb.support, w ∉ compVerts G {v : V | v ∈ C₀} B₁)
    (htab : ∀ w ∈ πa.support, w ∈ πb.support → w = z)
    {uc : V} (hucN : uc ∈ compNeighbors G {v : V | v ∈ C₀} B₁)
    (huca : uc ≠ C[ia]'hia) (hucb : uc ≠ C[ib]'hib)
    (huc_notA : uc ∉ (cycleArc G hC ia ib hia hib).support) :
    Odd (πa.length + (cycleArc G hC ia ib hia hib).length + πb.length) := by
  classical
  by_contra hnot
  have heven : Even (πa.length + (cycleArc G hC ia ib hia hib).length + πb.length) := by
    rw [Nat.even_iff]; rw [Nat.odd_iff] at hnot; omega
  let A := cycleArc G hC ia ib hia hib
  let Q : G.Walk z (C[ib]'hib) := πa.append A
  have hQ : Q.IsPath := isPath_append_of_support_inter hp_a (cycleArc_isPath G hC ia ib hia hib)
    fun w hw1 hw2 ↦ haC w hw1 (cycleArc_mem_list G hC hia hib hw2)
  have hzb : z ≠ C[ib]'hib := fun h ↦ by
    have hz1 := haC z (Walk.start_mem_support πa) (h ▸ List.getElem_mem hib)
    exact hab (hC.getElem_inj hia hib (hz1.symm.trans h))
  have hne : Q ≠ πb := fun heq ↦ by
    have hm : C[ia]'hia ∈ πb.support :=
      heq ▸ (Walk.mem_support_append_iff πa A).mpr (Or.inl (Walk.end_mem_support πa))
    exact hab (hC.getElem_inj hia hib (hbC _ hm (List.getElem_mem hia)))
  have hdisj : ∀ w ∈ Q.support, w ∈ πb.support → w = z ∨ w = C[ib]'hib := fun w hwQ hwb ↦ by
    rcases (Walk.mem_support_append_iff πa A).mp hwQ with h | h
    · exact Or.inl (htab w h hwb)
    · exact Or.inr (hbC w hwb (cycleArc_mem_list G hC hia hib h))
  have hc := isCycle_append_reverse_of_internallyDisjoint hzb hQ hp_b hne hdisj
  have hlen : (Q.append πb.reverse).length = πa.length + A.length + πb.length := by
    simp [Q, A, Walk.length_append, Walk.length_reverse]
  refine not_exists_evenCycle_avoiding_neighbor_of_B1 hBsubB₁ hCmax hc (hlen ▸ heven)
    (fun w hw ↦ ?_) (fun w hw ↦ ?_) hucN fun hmem ↦ ?_
  · rcases (Walk.mem_support_append_iff Q πb.reverse).mp hw with h | h
    · rcases (Walk.mem_support_append_iff πa A).mp h with h1 | h2
      · exact haG1 w h1
      · exact hC₀G1 w ((hCmem w).mp (cycleArc_mem_list G hC hia hib h2))
    · exact hbG1 w (by simpa using h)
  · rcases (Walk.mem_support_append_iff Q πb.reverse).mp hw with h | h
    · rcases (Walk.mem_support_append_iff πa A).mp h with h1 | h2
      · exact ha_nB1 w h1
      · exact fun hB ↦ hB.1 ((hCmem w).mp (cycleArc_mem_list G hC hia hib h2))
    · exact hb_nB1 w (by simpa using h)
  · rcases (Walk.mem_support_append_iff Q πb.reverse).mp hmem with h | h
    · rcases (Walk.mem_support_append_iff πa A).mp h with h1 | h2
      · exact huca (haC uc h1 ((hCmem uc).mpr hucN.1))
      · exact huc_notA h2
    · exact hucb (hbC uc (by simpa using h) ((hCmem uc).mpr hucN.1))

/-- For any two adjacent vertices on a cycle $C$ in a minimal counterexample, at least one has an
incident edge outside `cycleEdgeSet C`. -/
lemma degree_ne_two_edge_outside_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {C : List V} (hC : IsCycleList G C) {k₁ k₂ : ℕ} (hk₁ : k₁ < C.length) (hk₂ : k₂ < C.length)
    (hadj : G.Adj (C[k₁]'hk₁) (C[k₂]'hk₂)) :
    ∃ k : ℕ, ∃ hk : k < C.length, (k = k₁ ∨ k = k₂) ∧
      ∃ v : V, G.Adj (C[k]'hk) v ∧ s(C[k]'hk, v) ∉ cycleEdgeSet C := by
  have hnot_both : ¬ (G.degree (C[k₁]'hk₁) = 2 ∧ G.degree (C[k₂]'hk₂) = 2) := fun ⟨h1, h2⟩ ↦
    not_adj_of_degree_two hG h1 h2 hadj
  by_cases h1 : G.degree (C[k₁]'hk₁) = 2
  · have h2 : G.degree (C[k₂]'hk₂) ≠ 2 := fun h ↦ hnot_both ⟨h1, h⟩
    by_contra hnone; push Not at hnone
    exact h2 (degree_eq_two_of_no_chord_in_cycle hC hk₂ fun v hv ↦ hnone k₂ hk₂ (Or.inr rfl) v hv)
  · by_contra hnone; push Not at hnone
    exact h1 (degree_eq_two_of_no_chord_in_cycle hC hk₁ fun v hv ↦ hnone k₁ hk₁ (Or.inl rfl) v hv)

end TripodAndCycleHelpers

end Papers.arxiv_2312_09999
