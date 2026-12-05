module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriëlle Zwaneveld, "Recognizing Trees
   From Incomplete Decks", arXiv:2311.16665, https://arxiv.org/abs/2311.16665, DOI:
   https://doi.org/10.1002/jgt.23274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16665.GreenVertices

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Green-Vertex Gap and `M_G` Outer-Depth Analysis (`arXiv:2311.16665`, Section 3.1.2)

This module proves the three structural lemmas supporting Theorem 1
from Subsection 3.1.2 of Gabriëlle Zwaneveld, *"Recognizing Trees From Incomplete Decks"*,
`arXiv:2311.16665` (*Journal of Graph Theory*, 2025), under standard Lean axioms:
1. At most `3` cards of the tree `T` have `maxCompSize (T - v) = n - 1 - K` (so `≤ 21` cycle
   vertices have branch size `K`).
2. Cyclic pigeonhole gap: any `1 ≤ |G_idx| ≤ 21` subset of `Fin L` (`L ≥ 2502`) leaves a cyclic
   gap of `s ≥ 119` consecutive non-green vertices.
3. On any common card `G - w'` inside the gap (`30 ≤ i` and `i + 29 ≤ s`), the unique large
   component `M_G` is a tree whose intrinsic green vertices coincide with the cycle's `K`-branch
   vertices, whose short components have size `≤ K`, and whose outer long components satisfy the
   depth bounds `[i - 1, i + 4]` or `[s - i, s - i + 5]`.

## Main declarations

* `Papers.arxiv_2311_16665.card_maxCompSize_deleteVertex_tree_le_three`
* `Papers.arxiv_2311_16665.exists_cyclic_green_gap`
* `Papers.arxiv_2311_16665.mG_intrinsic_and_outer`

## Source correspondence (`main.tex`)

* Lines 319–345: `card_maxCompSize_deleteVertex_tree_le_three`, `exists_cyclic_green_gap`,
  `mG_intrinsic_and_outer`.
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 1. Step 1: At Most Three Cards of `T` Have Largest Component `n - 1 - K` -/

/-- At most three vertices `v` of `T` have `maxCompSize (T.deleteVertex v) = |V| - 1 - K`. -/
theorem card_maxCompSize_deleteVertex_tree_le_three {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {K : ℕ} (hK1 : 1 ≤ K)
    (hbr_le : ∀ w ∈ cycleSet G, (branchNonRoot G w).ncard ≤ K)
    (h2K : 2 * K + 2 < Fintype.card V) :
    {v : V | maxCompSize (T.deleteVertex v) = Fintype.card V - 1 - K}.ncard ≤ 3 := by
  classical
  have hL3 := three_le_cycleLen_of_isUnicyclic hG
  obtain ⟨v₀, w₀, hv₀_deg, hw₀_deg, ⟨e₀⟩⟩ :=
    exists_commonCard_leaf_of_hasCommonCards hT hG hk hcomm
  have hw₀_cyc : w₀ ∈ cycleSet G := commonCard_mem_cycleSet hT.isAcyclic hG ⟨e₀⟩
  have hbnr0 : branchNonRoot G w₀ = ∅ :=
    branchNonRoot_eq_empty_of_degree_eq_two hG hw₀_cyc hw₀_deg
  obtain ⟨cycIso0, h0⟩ := exists_cycleGraph_iso_induce_cycleSet_at hG hw₀_cyc
  obtain ⟨u₀_val, hu₀_mem⟩ : (T.neighborFinset v₀).Nonempty := by
    rw [← Finset.card_pos, T.card_neighborFinset_eq_degree, hv₀_deg]; exact Nat.one_pos
  have hu₀_adj : T.Adj v₀ u₀_val := (T.mem_neighborFinset v₀ u₀_val).mp hu₀_mem
  let u₀ : {x : V // x ≠ v₀} := ⟨u₀_val, (T.ne_of_adj hu₀_adj).symm⟩
  have huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1 := fun z hz ↦
    Finset.card_le_one.mp (by rw [T.card_neighborFinset_eq_degree, hv₀_deg]) z
      ((T.mem_neighborFinset v₀ z).mpr hz) u₀_val hu₀_mem
  let r₀ := leafTRoot hG u₀ e₀ cycIso0 v₀
  have hr₀ : 1 ≤ r₀.1 := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 v₀
  let IsBlue (v : V) : Prop :=
    ∃ (j : Fin (cycleLen G)) (hj : 1 ≤ j.1), v = leafBlueVert hG e₀ cycIso0 h0 j hj
  have nonblue_imp : ∀ {v : V} (hv_nb : ¬ IsBlue v),
      maxCompSize (T.deleteVertex v) = Fintype.card V - 1 - K →
      leafTRoot hG u₀ e₀ cycIso0 v = r₀ ∧
      ∀ y ∈ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 r₀ hr₀, y ≠ v →
        ∃ hy : y ≠ v, ¬ (T.deleteVertex v).Reachable ⟨y, hy⟩
          ⟨leafBlueVert hG e₀ cycIso0 h0 r₀ hr₀, fun h ↦ hv_nb ⟨r₀, hr₀, h.symm⟩⟩ := by
    intro v hv_nb hmax
    have hv_not_blue : ∀ (j : Fin (cycleLen G)) (hj : 1 ≤ j.1),
        v ≠ leafBlueVert hG e₀ cycIso0 h0 j hj := fun j hj h ↦ hv_nb ⟨j, hj, h⟩
    let jv := leafTRoot hG u₀ e₀ cycIso0 v
    have hjv : 1 ≤ jv.1 := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 v
    let cb := (T.deleteVertex v).connectedComponentMk
      ⟨leafBlueVert hG e₀ cycIso0 h0 jv hjv, (hv_not_blue jv hjv).symm⟩
    let F_in := Finset.univ.filter fun z : {u : V // u ≠ v} ↦ z ∈ cb.supp
    let F_out := Finset.univ.filter fun z : {u : V // u ≠ v} ↦ z ∉ cb.supp
    have hF_sum : F_in.card + F_out.card = Fintype.card V - 1 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]
    have hcb_eq : cb.supp.ncard = F_in.card := by
      rw [← Set.ncard_coe_finset F_in]; congr 1; ext z; simp [F_in]
    have hcb_le : cb.supp.ncard ≤ Fintype.card V - 1 - K := hmax ▸ ncard_le_maxCompSize cb
    let B_fin := Finset.univ.filter fun y : V ↦
      y ∈ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 jv hjv
    let B_out := B_fin.erase v
    have hv_in_B : v ∈ B_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_leafBranchNonRoot_iff.mpr ⟨rfl, hv_not_blue jv hjv⟩⟩
    have hB_card : B_fin.card = (leafBranchNonRoot hG u₀ e₀ cycIso0 h0 jv hjv).ncard := by
      rw [← Set.ncard_coe_finset B_fin]; congr 1; ext y; simp [B_fin]
    have hBout_card : B_out.card + 1 =
        (leafBranchNonRoot hG u₀ e₀ cycIso0 h0 jv hjv).ncard := by
      rw [← hB_card]; exact Finset.card_erase_add_one hv_in_B
    have hbr_nc := ncard_leafBranchNonRoot hG u₀ e₀ cycIso0 h0 jv hjv
    have hbr_cyc : (branchNonRoot G (cycIso0 jv).1).ncard ≤ K := hbr_le _ (cycIso0 jv).2
    have hsub_out : F_out.image Subtype.val ⊆ B_out := fun y hy ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hz_not : z ∉ cb.supp := (Finset.mem_filter.mp hz).2
      have hz_root : leafTRoot hG u₀ e₀ cycIso0 z.1 = jv := by
        by_contra hne
        rw [ConnectedComponent.mem_supp_iff] at hz_not
        exact hz_not (ConnectedComponent.eq.mpr
          (reachable_leafBlueVert_of_nonBlue hG hbnr0 u₀ hu₀_adj e₀ cycIso0 h0 hv_not_blue hne))
      have hz_neb : z.1 ≠ leafBlueVert hG e₀ cycIso0 h0 jv hjv := fun hzb ↦ by
        have hzeq : z = ⟨leafBlueVert hG e₀ cycIso0 h0 jv hjv,
            (hv_not_blue jv hjv).symm⟩ := Subtype.ext hzb
        rw [hzeq, ConnectedComponent.mem_supp_iff] at hz_not; exact hz_not rfl
      exact Finset.mem_erase.mpr ⟨z.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_leafBranchNonRoot_iff.mpr ⟨hz_root, hz_neb⟩⟩⟩
    have hF_out_le : F_out.card ≤ B_out.card := by
      rw [← Finset.card_image_of_injective F_out Subtype.val_injective]
      exact Finset.card_le_card hsub_out
    have hjv_eq : jv = r₀ := by
      by_contra hne; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hbr_nc; omega
    have hBout_eq_K : B_out.card = K := by
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hjv_eq).elim)] at hbr_nc; omega
    have himg_eq : F_out.image Subtype.val = B_out := Finset.eq_of_subset_of_card_le hsub_out
      (by rw [Finset.card_image_of_injective F_out Subtype.val_injective]; omega)
    refine ⟨hjv_eq, fun y hyB hy_ne ↦ ⟨hy_ne, fun hreach ↦ ?_⟩⟩
    have hy_in_Bout : y ∈ B_out := Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [hjv_eq] using hyB⟩⟩
    obtain ⟨z, hz_out, rfl⟩ := Finset.mem_image.mp (himg_eq ▸ hy_in_Bout)
    have hz_not : z ∉ cb.supp := (Finset.mem_filter.mp hz_out).2
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hz_not
    have hcongr : ∀ {a b : Fin (cycleLen G)} {ha : 1 ≤ a.1} {hb : 1 ≤ b.1}, a = b →
        leafBlueVert hG e₀ cycIso0 h0 a ha = leafBlueVert hG e₀ cycIso0 h0 b hb := by
      rintro a _ _ _ rfl; rfl
    have hbeq : (⟨leafBlueVert hG e₀ cycIso0 h0 r₀ hr₀, fun h ↦
        hv_nb ⟨r₀, hr₀, h.symm⟩⟩ : {u : V // u ≠ v}) =
        ⟨leafBlueVert hG e₀ cycIso0 h0 jv hjv, (hv_not_blue jv hjv).symm⟩ :=
      Subtype.ext (hcongr hjv_eq.symm)
    exact hz_not ((show (⟨z.1, hy_ne⟩ : {u : V // u ≠ v}) = z from Subtype.ext rfl) ▸
      hbeq ▸ hreach)
  let S_nb := Finset.univ.filter fun v : V ↦
    ¬ IsBlue v ∧ maxCompSize (T.deleteVertex v) = Fintype.card V - 1 - K
  have hSnb_le : S_nb.card ≤ 1 := by
    rw [Finset.card_le_one]; intro v₁ hv₁ v₂ hv₂; by_contra hne
    obtain ⟨hv₁_nb, hm₁⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨hv₂_nb, hm₂⟩ := (Finset.mem_filter.mp hv₂).2
    obtain ⟨hr₁, hsep₁⟩ := nonblue_imp hv₁_nb hm₁
    obtain ⟨hr₂, hsep₂⟩ := nonblue_imp hv₂_nb hm₂
    have hv₁_nb₀ : v₁ ≠ leafBlueVert hG e₀ cycIso0 h0 r₀ hr₀ := fun h ↦ hv₁_nb ⟨r₀, hr₀, h⟩
    have hv₂_nb₀ : v₂ ≠ leafBlueVert hG e₀ cycIso0 h0 r₀ hr₀ := fun h ↦ hv₂_nb ⟨r₀, hr₀, h⟩
    obtain ⟨hy₂₁, hnreach₁⟩ :=
      hsep₁ v₂ (mem_leafBranchNonRoot_iff.mpr ⟨hr₂, hv₂_nb₀⟩) (fun h ↦ hne h.symm)
    obtain ⟨hy₁₂, hnreach₂⟩ := hsep₂ v₁ (mem_leafBranchNonRoot_iff.mpr ⟨hr₁, hv₁_nb₀⟩) hne
    let b₀ := leafBlueVert hG e₀ cycIso0 h0 r₀ hr₀
    obtain ⟨P₁, hP₁, -⟩ := hT.existsUnique_path b₀ v₁
    obtain ⟨P₂, hP₂, -⟩ := hT.existsUnique_path b₀ v₂
    have walk_lt : ∀ {a b : V} (p : T.Walk b₀ a) (q : T.Walk b₀ b),
        p.IsPath → q.IsPath → a ≠ b → a ∈ q.support → p.length < q.length := by
      intro a b p q hp hq hne_ab ha
      have hspec := congrArg Walk.length (Walk.take_spec q ha)
      rw [Walk.length_append, ← (hT.existsUnique_path b₀ a).unique hp (hq.takeUntil ha)] at hspec
      have : 0 < (q.dropUntil a ha).length := by
        cases q.dropUntil a ha with
        | nil => exact absurd rfl hne_ab
        | cons _ _ => simp
      omega
    have hv₁_P₂ : v₁ ∈ P₂.support := by
      by_contra hnot; exact hnreach₁ ⟨(liftWalkDeleteVertex P₂ hv₁_nb₀.symm hy₂₁ hnot).reverse⟩
    have hv₂_P₁ : v₂ ∈ P₁.support := by
      by_contra hnot; exact hnreach₂ ⟨(liftWalkDeleteVertex P₁ hv₂_nb₀.symm hy₁₂ hnot).reverse⟩
    have h1 := walk_lt P₁ P₂ hP₁ hP₂ hne hv₁_P₂
    have h2 := walk_lt P₂ P₁ hP₂ hP₁ (fun h ↦ hne h.symm) hv₂_P₁
    omega
  have blue_sides : ∀ {j : Fin (cycleLen G)} (hj : 1 ≤ j.1),
      maxCompSize (T.deleteVertex (leafBlueVert hG e₀ cycIso0 h0 j hj)) =
        Fintype.card V - 1 - K →
      (leafLeftSet hG u₀ e₀ cycIso0 j).ncard = Fintype.card V - 1 - K ∨
        (leafRightSet hG u₀ e₀ cycIso0 j).ncard = Fintype.card V - 1 - K := by
    intro j hj hmax
    let b := leafBlueVert hG e₀ cycIso0 h0 j hj
    have : Nonempty {u : V // u ≠ b} :=
      Fintype.card_pos_iff.mp (by rw [Fintype.card_subtype_compl]; simp; omega)
    obtain ⟨c, hc⟩ := exists_comp_ncard_eq_maxCompSize (T.deleteVertex b)
    obtain ⟨y₀, hy₀⟩ := c.nonempty_supp
    have hc_val : c.supp.ncard = Fintype.card V - 1 - K := hc.trans hmax
    rcases lt_trichotomy (leafTRoot hG u₀ e₀ cycIso0 y₀.1).1 j.1 with hlt | heq | hgt
    · left
      have hj2 : 2 ≤ j.1 := by have := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 y₀.1; omega
      obtain ⟨cL, hcL⟩ := leafLeftSet_component hG hbnr0 u₀ hu₀_adj huniq e₀ cycIso0 h0 hj2
      have hceq : c = cL := by
        rw [← (ConnectedComponent.mem_supp_iff c y₀).mp hy₀,
          ← (ConnectedComponent.mem_supp_iff cL y₀).mp ((hcL y₀).mpr (mem_leafLeftSet_iff.mpr hlt))]
      rw [← ncard_comp_eq_of_supp_iff cL (leafLeftSet hG u₀ e₀ cycIso0 j) (fun h ↦ by
        rw [mem_leafLeftSet_iff, leafTRoot_leafBlueVert] at h; omega) hcL, ← hceq, hc_val]
    · exfalso
      have hle := Set.ncard_le_ncard
        (blue_comp_subset_leafBranchNonRoot hG hbnr0 u₀ huniq e₀ cycIso0 h0 hj c hy₀ (Fin.ext heq))
        (Set.toFinite _)
      rw [Set.ncard_image_of_injective c.supp Subtype.val_injective] at hle
      have hbr := ncard_leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj
      have hbr_cyc := hbr_le _ (cycIso0 j).2
      have : (leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj).ncard ≤ K + 1 := by
        split_ifs at hbr <;> omega
      omega
    · right
      have hjL : j.1 + 1 < cycleLen G := by
        have := (leafTRoot hG u₀ e₀ cycIso0 y₀.1).2; omega
      obtain ⟨cR, hcR⟩ := leafRightSet_component hG hbnr0 u₀ hu₀_adj huniq e₀ cycIso0 h0 hj hjL
      have hceq : c = cR := by
        rw [← (ConnectedComponent.mem_supp_iff c y₀).mp hy₀,
          ← (ConnectedComponent.mem_supp_iff cR y₀).mp
            ((hcR y₀).mpr (mem_leafRightSet_iff.mpr hgt))]
      rw [← ncard_comp_eq_of_supp_iff cR (leafRightSet hG u₀ e₀ cycIso0 j) (fun h ↦ by
        rw [mem_leafRightSet_iff, leafTRoot_leafBlueVert] at h; omega) hcR, ← hceq, hc_val]
  let S_L := Finset.univ.filter fun v : V ↦
    ∃ (j : Fin (cycleLen G)) (hj : 1 ≤ j.1), v = leafBlueVert hG e₀ cycIso0 h0 j hj ∧
      (leafLeftSet hG u₀ e₀ cycIso0 j).ncard = Fintype.card V - 1 - K
  let S_R := Finset.univ.filter fun v : V ↦
    ∃ (j : Fin (cycleLen G)) (hj : 1 ≤ j.1), v = leafBlueVert hG e₀ cycIso0 h0 j hj ∧
      (leafRightSet hG u₀ e₀ cycIso0 j).ncard = Fintype.card V - 1 - K
  have side_card_le : ∀ (F : Finset V) (Side : Fin (cycleLen G) → Set V)
      (hSide_mono : ∀ {j₁ j₂ : Fin (cycleLen G)} (h₁ : 1 ≤ j₁.1) (h₂ : 1 ≤ j₂.1),
        j₁.1 < j₂.1 → (Side j₁).ncard ≠ (Side j₂).ncard),
      (∀ v ∈ F, ∃ (j : Fin (cycleLen G)) (hj : 1 ≤ j.1),
        v = leafBlueVert hG e₀ cycIso0 h0 j hj ∧ (Side j).ncard = Fintype.card V - 1 - K) →
      F.card ≤ 1 := fun F Side hMono hF ↦ by
    rw [Finset.card_le_one]; intro v₁ hv₁ v₂ hv₂
    obtain ⟨j₁, h₁, rfl, hS₁⟩ := hF v₁ hv₁
    obtain ⟨j₂, h₂, rfl, hS₂⟩ := hF v₂ hv₂
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
    · exact absurd (hS₁.trans hS₂.symm) (hMono h₁ h₂ hlt)
    · have : j₁ = j₂ := Fin.ext heq; subst this; rfl
    · exact absurd (hS₂.trans hS₁.symm) (hMono h₂ h₁ hgt)
  have hSL_le : S_L.card ≤ 1 := side_card_le S_L (leafLeftSet hG u₀ e₀ cycIso0)
    (fun {j₁ j₂} h₁ _ hlt ↦ Nat.ne_of_lt (Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset fun _ hx ↦ by rw [mem_leafLeftSet_iff] at hx ⊢; omega).mpr
        ⟨leafBlueVert hG e₀ cycIso0 h0 j₁ h₁,
          by rw [mem_leafLeftSet_iff, leafTRoot_leafBlueVert]; exact hlt,
          fun h ↦ by rw [mem_leafLeftSet_iff, leafTRoot_leafBlueVert] at h; omega⟩)
      (Set.toFinite _)))
    fun _ hv ↦ (Finset.mem_filter.mp hv).2
  have hSR_le : S_R.card ≤ 1 := side_card_le S_R (leafRightSet hG u₀ e₀ cycIso0)
    (fun {j₁ j₂} _ h₂ hlt ↦ (Nat.ne_of_lt (Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset fun _ hx ↦ by rw [mem_leafRightSet_iff] at hx ⊢; omega).mpr
        ⟨leafBlueVert hG e₀ cycIso0 h0 j₂ h₂,
          by rw [mem_leafRightSet_iff, leafTRoot_leafBlueVert]; exact hlt,
          fun h ↦ by rw [mem_leafRightSet_iff, leafTRoot_leafBlueVert] at h; omega⟩)
      (Set.toFinite _))).symm)
    fun _ hv ↦ (Finset.mem_filter.mp hv).2
  let A_fin := Finset.univ.filter fun v : V ↦
    maxCompSize (T.deleteVertex v) = Fintype.card V - 1 - K
  have hA_sub : A_fin ⊆ S_nb ∪ (S_L ∪ S_R) := fun v hv ↦ by
    have hmax := (Finset.mem_filter.mp hv).2
    by_cases hbl : IsBlue v
    · obtain ⟨j, hj, rfl⟩ := hbl
      rcases blue_sides hj hmax with hL | hR
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, rfl, hL⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, rfl, hR⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbl, hmax⟩)
  have hA_eq : {v : V | maxCompSize (T.deleteVertex v) = Fintype.card V - 1 - K}.ncard =
      A_fin.card := by
    rw [← Set.ncard_coe_finset A_fin]; congr 1; ext v; simp [A_fin]
  have hcard_le := (Finset.card_le_card hA_sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

/-! ### 2. Step 2: Cyclic Pigeonhole Gap (`s ≥ 119`) -/

/-- Any nonempty subset `G_idx ⊆ Fin L` with `|G_idx| ≤ 21` and `L ≥ 2502` leaves a cyclic gap
of `s ≥ 119` consecutive elements outside `G_idx`. -/
theorem exists_cyclic_green_gap (L : ℕ) (hL : 2502 ≤ L)
    (G_idx : Finset (Fin L)) (hG_pos : 1 ≤ G_idx.card) (hG_le : G_idx.card ≤ 21) :
    ∃ (g₀ : Fin L) (s : ℕ),
      g₀ ∈ G_idx ∧ 119 ≤ s ∧ s + 1 ≤ L ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ s → g₀ + finMod L (by omega) t ∉ G_idx) ∧
      g₀ + finMod L (by omega) (s + 1) ∈ G_idx := by
  classical
  have : NeZero L := ⟨by omega⟩
  have hLpos : 0 < L := by omega
  have hfinMod_add : ∀ a b : ℕ,
      finMod L hLpos a + finMod L hLpos b = finMod L hLpos (a + b) := fun a b ↦ by
    ext; rw [Fin.val_add, finMod_val, finMod_val, finMod_val, Nat.add_mod_mod, Nat.mod_add_mod]
  have hfinMod_L : finMod L hLpos L = 0 := by ext; simp [finMod_val]
  have hex_step : ∀ g : Fin L, g ∈ G_idx → ∃ t : ℕ, 1 ≤ t ∧ g + finMod L hLpos t ∈ G_idx :=
    fun g hg ↦ ⟨L, by omega, by rwa [hfinMod_L, add_zero]⟩
  let step : Fin L → ℕ := fun g ↦ if hg : g ∈ G_idx then Nat.find (hex_step g hg) else 0
  have hstep_pos : ∀ g ∈ G_idx, 1 ≤ step g := fun g hg ↦ by
    dsimp only [step]; split_ifs; exact (Nat.find_spec (hex_step g hg)).1
  have hstep_mem : ∀ g ∈ G_idx, g + finMod L hLpos (step g) ∈ G_idx := fun g hg ↦ by
    dsimp only [step]; split_ifs; exact (Nat.find_spec (hex_step g hg)).2
  have hstep_le : ∀ g ∈ G_idx, step g ≤ L := fun g hg ↦ by
    dsimp only [step]; split_ifs; exact Nat.find_le ⟨by omega, by rwa [hfinMod_L, add_zero]⟩
  have hstep_min : ∀ g ∈ G_idx, ∀ t : ℕ, 1 ≤ t → t < step g →
      g + finMod L hLpos t ∉ G_idx := fun g hg t ht1 hlt hmem ↦ by
    have hlt' : t < Nat.find (hex_step g hg) := by
      dsimp only [step] at hlt; split_ifs at hlt; exact hlt
    exact Nat.find_min (hex_step g hg) hlt' ⟨ht1, hmem⟩
  obtain ⟨g_any, hg_any⟩ := Finset.card_pos.mp hG_pos
  have huniv_sub : Finset.univ ⊆ G_idx.biUnion fun g : Fin L ↦
      (Finset.range (step g)).image fun d : ℕ ↦ g + finMod L hLpos d := fun j _ ↦ by
    let S_j := (Finset.range L).filter fun d : ℕ ↦ j - finMod L hLpos d ∈ G_idx
    have hSj_ne : S_j.Nonempty := ⟨(j - g_any).1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (j - g_any).2, by
        have hfm : finMod L hLpos (j - g_any).1 = j - g_any := by
          ext; simp [finMod_val, Nat.mod_eq_of_lt (j - g_any).2]
        rw [hfm, sub_sub_cancel]; exact hg_any⟩⟩
    let d := S_j.min' hSj_ne
    have hd_mem := Finset.min'_mem S_j hSj_ne
    have hd_L : d < L := Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1
    let g := j - finMod L hLpos d
    have hg_G : g ∈ G_idx := (Finset.mem_filter.mp hd_mem).2
    have hd_lt : d < step g := by
      by_contra! hge
      have hs1 := hstep_pos g hg_G; let d' := d - step g
      have hfm_sum : finMod L hLpos d' + finMod L hLpos (step g) = finMod L hLpos d := by
        rw [hfinMod_add, show d' + step g = d by omega]
      have hg'_eq : j - finMod L hLpos d' = g + finMod L hLpos (step g) := by
        calc j - finMod L hLpos d'
          _ = j - (finMod L hLpos d' + finMod L hLpos (step g)) + finMod L hLpos (step g) := by
                abel
          _ = g + finMod L hLpos (step g) := by rw [hfm_sum]
      have := Finset.min'_le S_j d' (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hg'_eq ▸ hstep_mem g hg_G⟩)
      omega
    exact Finset.mem_biUnion.mpr ⟨g, hg_G, Finset.mem_image.mpr
      ⟨d, Finset.mem_range.mpr hd_lt, by dsimp only [g]; rw [sub_add_cancel]⟩⟩
  have hsum_ge : L ≤ ∑ g ∈ G_idx, step g := calc
    L = (Finset.univ : Finset (Fin L)).card := (Finset.card_fin L).symm
    _ ≤ (G_idx.biUnion fun g ↦ (Finset.range (step g)).image
          fun d ↦ g + finMod L hLpos d).card := Finset.card_le_card huniv_sub
    _ ≤ ∑ g ∈ G_idx, ((Finset.range (step g)).image
          fun d ↦ g + finMod L hLpos d).card := Finset.card_biUnion_le
    _ ≤ ∑ g ∈ G_idx, step g := Finset.sum_le_sum fun g _ ↦
          (Finset.card_image_le).trans (Finset.card_range (step g)).le
  have hex_big : ∃ g₀ ∈ G_idx, 120 ≤ step g₀ := by
    by_contra! hsmall
    have hsum_le : ∑ g ∈ G_idx, step g ≤ G_idx.card * 119 := calc
      ∑ g ∈ G_idx, step g ≤ ∑ _g ∈ G_idx, 119 :=
        Finset.sum_le_sum fun g hg ↦ Nat.le_of_lt_succ (hsmall g hg)
      _ = G_idx.card * 119 := by simp
    omega
  obtain ⟨g₀, hg₀, h120⟩ := hex_big
  refine ⟨g₀, step g₀ - 1, hg₀, by omega, by have := hstep_le g₀ hg₀; omega,
    fun t ht1 hts ↦ hstep_min g₀ hg₀ t ht1 (by omega),
    by rw [show step g₀ - 1 + 1 = step g₀ by omega]; exact hstep_mem g₀ hg₀⟩

/-! ### 3. Step 3A: Intrinsic Green Vertices and Outer Component Depth in `M_G` -/

/-- Intrinsic tree, green-vertex, short-component, and outer-component depth invariants for the
unique large component `M_G` of a gap card `G - w'`. -/
theorem mG_intrinsic_and_outer {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {K : ℕ}
    (hbr_le : ∀ w ∈ cycleSet G, (branchNonRoot G w).ncard ≤ K)
    (greenFinset : Finset W)
    (hgreen : ∀ w : W, w ∈ greenFinset ↔ w ∈ cycleSet G ∧ (branchNonRoot G w).ncard = K)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (s : ℕ) (hs119 : 119 ≤ s) (hsL : s + 1 ≤ cycleLen G)
    (hg0 : (cycIso ⟨0, cycleLen_pos hG⟩).1 ∈ greenFinset)
    (hgs : (cycIso ⟨(s + 1) % cycleLen G, Nat.mod_lt _ (cycleLen_pos hG)⟩).1 ∈ greenFinset)
    (hgap : ∀ (t : ℕ), 1 ≤ t → (hts : t ≤ s) → (cycIso ⟨t, by omega⟩).1 ∉ greenFinset)
    {i : ℕ} (hi30 : 30 ≤ i) (his : i + 29 ≤ s)
    {v' : V} (he : T.deleteVertex v' ≃g G.deleteVertex (cycIso ⟨i, by omega⟩).1) :
    let w' := (cycIso ⟨i, by omega⟩).1
    let hw' : w' ∈ cycleSet G := (cycIso ⟨i, by omega⟩).2
    let M_G := (G.deleteVertex w').induce (cycRootNeComp hG hw').supp
    M_G.IsTree ∧
    (∀ y : ↥(cycRootNeComp hG hw').supp, IsIntrinsicGreen M_G K y ↔ y.1.1 ∈ greenFinset) ∧
    (∀ y : ↥(cycRootNeComp hG hw').supp, HasTwoLongComps M_G y → shortCompVerts M_G y ≤ K) ∧
    (∀ (y : ↥(cycRootNeComp hG hw').supp) (c : (M_G.deleteVertex y).ConnectedComponent),
      IsIntrinsicGreen M_G K y → IsLongComp M_G y c →
      (∀ z ∈ c.supp, ¬ IsIntrinsicGreen M_G K z.1) →
      (i - 1 ≤ compDepth M_G y c ∧ compDepth M_G y c ≤ i + 4) ∨
      (s - i ≤ compDepth M_G y c ∧ compDepth M_G y c ≤ s - i + 5)) := by
  classical
  have hLpos := cycleLen_pos hG
  have hL3 := three_le_cycleLen_of_isUnicyclic hG
  have := neZero_cycleLen hG
  let L := cycleLen G
  let w' := (cycIso ⟨i, by omega⟩).1
  have hw' : w' ∈ cycleSet G := (cycIso ⟨i, by omega⟩).2
  let C_w' := cycRootNeComp hG hw'
  let M_G := (G.deleteVertex w').induce C_w'.supp
  let M_G_iso : M_G ≃g G.induce {z : W | cycRoot G z ≠ w'} :=
    { toFun := fun y ↦ ⟨y.1.1, (mem_supp_cycRootNeComp_iff hG hw').mp y.2⟩
      invFun := fun u ↦
        ⟨⟨u.1, fun h ↦ u.2 (by rw [h, cycRoot_of_mem_cycleSet hG hw'])⟩,
          (mem_supp_cycRootNeComp_iff hG hw').mpr u.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have hMG_tree : M_G.IsTree := (M_G_iso.isTree_iff).mpr (isTree_induce_cycRoot_ne hG hw')
  let iFin : Fin L := ⟨i, by omega⟩
  let cycIso' := rotateCycleIso hG cycIso iFin
  have h0' : (cycIso' ⟨0, hLpos⟩).1 = w' := by
    rw [rotateCycleIso_apply]; congr 1; simp [iFin]
  have hcyc_ne_w' : ∀ (t : Fin L), 1 ≤ t.1 → (cycIso' t).1 ≠ w' := fun t ht heq ↦ by
    have := congrArg Fin.val (cycIso'.injective (Subtype.ext (heq.trans h0'.symm)))
    dsimp at this; omega
  let cPt (t : Fin L) (ht : 1 ≤ t.1) : ↥C_w'.supp :=
    ⟨⟨(cycIso' t).1, hcyc_ne_w' t ht⟩, (mem_supp_cycRootNeComp_iff hG hw').mpr (by
      rw [cycRoot_of_mem_cycleSet hG (cycIso' t).2]; exact hcyc_ne_w' t ht)⟩
  let cycIdxOf (z : ↥C_w'.supp) : Fin L :=
    cycIso'.symm ⟨cycRoot G z.1.1, cycRoot_mem_cycleSet hG _⟩
  have hcycIdx_pos : ∀ z : ↥C_w'.supp, 1 ≤ (cycIdxOf z).1 := fun z ↦
    Nat.pos_of_ne_zero fun h ↦ by
      have hv := congrArg (fun j ↦ (cycIso' j).1) (Fin.ext h : cycIdxOf z = ⟨0, hLpos⟩)
      rw [Subtype.ext_iff.mp (cycIso'.apply_symm_apply _), h0'] at hv
      exact (mem_supp_cycRootNeComp_iff hG hw').mp z.2 hv
  have hcycIdx_cPt : ∀ (t : Fin L) (ht : 1 ≤ t.1), cycIdxOf (cPt t ht) = t := fun t ht ↦ by
    apply cycIso'.injective; apply Subtype.ext
    rw [Subtype.ext_iff.mp (cycIso'.apply_symm_apply _)]
    exact cycRoot_of_mem_cycleSet hG (cycIso' t).2
  have hcPt_inj : ∀ {t₁ t₂ : Fin L} (h₁ : 1 ≤ t₁.1) (h₂ : 1 ≤ t₂.1),
      cPt t₁ h₁ = cPt t₂ h₂ → t₁ = t₂ := fun h₁ h₂ heq ↦
    cycIso'.injective (Subtype.ext (congrArg (fun z : ↥C_w'.supp ↦ z.1.1) heq))
  have h1val : (1 : Fin L).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hMG_adj_cases : ∀ {a b : ↥C_w'.supp}, M_G.Adj a b →
      cycIdxOf a = cycIdxOf b ∨
        ∃ (t₁ t₂ : Fin L) (h₁ : 1 ≤ t₁.1) (h₂ : 1 ≤ t₂.1),
          a = cPt t₁ h₁ ∧ b = cPt t₂ h₂ ∧ (t₂.1 = t₁.1 + 1 ∨ t₁.1 = t₂.1 + 1) := by
    intro a b hadj
    by_cases hboth : a.1.1 ∈ cycleSet G ∧ b.1.1 ∈ cycleSet G
    · right; let t₁ := cycIdxOf a; let t₂ := cycIdxOf b
      have ht₁ := hcycIdx_pos a; have ht₂ := hcycIdx_pos b
      have ha_eq : a.1.1 = (cycIso' t₁).1 := (cycRoot_of_mem_cycleSet hG hboth.1).symm.trans
        (Subtype.ext_iff.mp (cycIso'.apply_symm_apply
          ⟨cycRoot G a.1.1, cycRoot_mem_cycleSet hG a.1.1⟩)).symm
      have hb_eq : b.1.1 = (cycIso' t₂).1 := (cycRoot_of_mem_cycleSet hG hboth.2).symm.trans
        (Subtype.ext_iff.mp (cycIso'.apply_symm_apply
          ⟨cycRoot G b.1.1, cycRoot_mem_cycleSet hG b.1.1⟩)).symm
      have hadj_c : (cycleGraph L).Adj t₁ t₂ := by
        rw [← cycIso'.map_adj_iff]
        change G.Adj (cycIso' t₁).1 (cycIso' t₂).1
        rw [← ha_eq, ← hb_eq]; exact hadj
      have step_val : ∀ u v : Fin L, 1 ≤ v.1 → v = u + 1 → v.1 = u.1 + 1 := fun u v hv heq ↦ by
        have h := congrArg Fin.val heq; rw [Fin.val_add, h1val] at h
        by_cases hw : u.1 + 1 < L
        · rwa [Nat.mod_eq_of_lt hw] at h
        · have : u.1 + 1 = L := by have := u.2; omega
          rw [this, Nat.mod_self] at h; omega
      refine ⟨t₁, t₂, ht₁, ht₂, Subtype.ext (Subtype.ext ha_eq),
        Subtype.ext (Subtype.ext hb_eq), ?_⟩
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_c with heq | heq
      · exact Or.inl (step_val t₁ t₂ ht₂ heq)
      · exact Or.inr (step_val t₂ t₁ ht₁ heq)
    · left; apply cycIso'.injective; apply Subtype.ext
      rw [Subtype.ext_iff.mp (cycIso'.apply_symm_apply _),
        Subtype.ext_iff.mp (cycIso'.apply_symm_apply _)]
      exact cycRoot_eq_of_adj_not_both_cycleSet hG hadj hboth
  have comp_eq_of_mem : ∀ {y : ↥C_w'.supp} (c₁ c₂ : (M_G.deleteVertex y).ConnectedComponent)
      (z : {u : ↥C_w'.supp // u ≠ y}), z ∈ c₁.supp → z ∈ c₂.supp → c₁ = c₂ :=
    fun c₁ c₂ z h1 h2 ↦ by
      rw [← (ConnectedComponent.mem_supp_iff c₁ z).mp h1,
        ← (ConnectedComponent.mem_supp_iff c₂ z).mp h2]
  have walk_const_idx : ∀ {j : Fin L} (hj : 1 ≤ j.1) {a b : {u : ↥C_w'.supp // u ≠ cPt j hj}},
      (M_G.deleteVertex (cPt j hj)).Walk a b → cycIdxOf a.1 = j → cycIdxOf b.1 = j := by
    intro j hj a b q ha; induction q with
    | nil => exact ha
    | @cons u v _ hadj _ ih =>
      apply ih; rcases hMG_adj_cases hadj with h | ⟨t₁, _, ht₁, _, hu_b, _, _⟩
      · exact h ▸ ha
      · exfalso; change u.1 = cPt t₁ ht₁ at hu_b
        have ht₁_eq : t₁ = j := by rw [← ha, hu_b, hcycIdx_cPt t₁ ht₁]
        subst ht₁_eq; exact u.2 hu_b
  have cPt_seg : ∀ (a b : ℕ) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbL : b < L),
      ∃ p : M_G.Walk (cPt ⟨a, lt_of_le_of_lt hab hbL⟩ ha1) (cPt ⟨b, hbL⟩ (le_trans ha1 hab)),
        p.IsPath ∧ p.length = b - a ∧
        ∀ z ∈ p.support, ∃ (t : Fin L) (ht : 1 ≤ t.1), a ≤ t.1 ∧ t.1 ≤ b ∧ z = cPt t ht := by
    intro a b ha1 hab hbL; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero =>
      refine ⟨Walk.nil, Walk.IsPath.nil, by simp, fun z hz ↦ ?_⟩
      rw [List.mem_singleton.mp hz]; exact ⟨⟨a, hbL⟩, ha1, le_rfl, Nat.le_add_right a 0, rfl⟩
    | succ d ih =>
      have h2 : a ≤ a + d := Nat.le_add_right a d
      obtain ⟨p, hp, hplen, hpsup⟩ := ih h2 (Nat.lt_of_succ_lt hbL)
      have hadj : M_G.Adj (cPt ⟨a + d, Nat.lt_of_succ_lt hbL⟩ (le_trans ha1 h2))
          (cPt ⟨a + d + 1, hbL⟩ (le_trans ha1 (Nat.le_add_right a (d + 1)))) := by
        change (G.induce (cycleSet G)).Adj
          (cycIso' ⟨a + d, Nat.lt_of_succ_lt hbL⟩) (cycIso' ⟨a + d + 1, hbL⟩)
        rw [cycIso'.map_adj_iff]
        have hstep := TauCeti.cycleGraph_adj_add_one hL3 (⟨a + d, Nat.lt_of_succ_lt hbL⟩ : Fin L)
        rwa [show (⟨a + d, Nat.lt_of_succ_lt hbL⟩ : Fin L) + 1 = ⟨a + d + 1, hbL⟩ by
          ext; rw [Fin.val_add, h1val]; dsimp; exact Nat.mod_eq_of_lt hbL] at hstep
      have hnot : cPt ⟨a + d + 1, hbL⟩ (le_trans ha1 (Nat.le_add_right a (d + 1))) ∉
          p.support := fun hm ↦ by
        obtain ⟨t, ht, _, htb, heq⟩ := hpsup _ hm
        have := congrArg Fin.val (hcPt_inj (le_trans ha1 (Nat.le_add_right a (d + 1))) ht heq)
        dsimp at this; omega
      refine ⟨p.concat hadj, hp.concat hnot hadj, by rw [Walk.length_concat, hplen]; omega,
        fun z hz ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hzp | rfl
      · obtain ⟨t, ht, hta, htb, rfl⟩ := hpsup z hzp
        exact ⟨t, ht, hta, le_trans htb (Nat.le_succ _), rfl⟩
      · exact ⟨⟨a + d + 1, hbL⟩, le_trans ha1 (Nat.le_add_right a (d + 1)),
          Nat.le_add_right a (d + 1), le_rfl, rfl⟩
  have walk_branch_to_cPt : ∀ z : ↥C_w'.supp,
      ∃ p : M_G.Walk z (cPt (cycIdxOf z) (hcycIdx_pos z)),
        ∀ u ∈ p.support, cycIdxOf u = cycIdxOf z := fun z ↦ by
    let j := cycIdxOf z
    have hj_eq : (cycIso' j).1 = cycRoot G z.1.1 := Subtype.ext_iff.mp (cycIso'.apply_symm_apply _)
    obtain ⟨pG, -, hpG_br⟩ := exists_branchSet_path hG (cycIso' j).2
      (mem_branchSet_iff.mpr hj_eq.symm) (self_mem_branchSet hG (cycIso' j).2)
    have hpG_M : ∀ u ∈ pG.support, u ∈ {w : W | cycRoot G w ≠ w'} := fun u hu heq ↦ by
      have hcr : cycRoot G u = (cycIso' j).1 := mem_branchSet_iff.mp (hpG_br u hu)
      rw [heq, hj_eq] at hcr; exact (mem_supp_cycRootNeComp_iff hG hw').mp z.2 hcr.symm
    let p_ind := pG.induce {w : W | cycRoot G w ≠ w'} hpG_M
    let q := p_ind.map M_G_iso.symm.toHom
    refine ⟨q.copy rfl (Subtype.ext (Subtype.ext rfl)), fun u hu ↦ ?_⟩
    have hu' : u ∈ q.support :=
      Walk.support_copy q rfl (Subtype.ext (Subtype.ext rfl)) ▸ hu
    rw [Walk.support_map, List.mem_map] at hu'
    rcases hu' with ⟨v, hv, rfl⟩
    have hv_sup : v.1 ∈ pG.support :=
      (walk_induce_support_map pG hpG_M) ▸ List.mem_map_of_mem (f := Subtype.val) hv
    exact cycIso'.injective (Subtype.ext ((Subtype.ext_iff.mp (cycIso'.apply_symm_apply _)).trans
      (mem_branchSet_iff.mp (hpG_br v.1 hv_sup))))
  have comp_branch_not_long : ∀ {y : ↥C_w'.supp} (c : (M_G.deleteVertex y).ConnectedComponent)
      (j : Fin L), (∀ z ∈ c.supp, cycIdxOf z.1 = j ∧ z.1.1.1 ≠ (cycIso' j).1) →
      ¬ IsLongComp M_G y c := fun {y} c j hbr hlong ↦ by
    have : Nonempty ↥c := by obtain ⟨z, hz⟩ := c.nonempty_supp; exact ⟨⟨z, hz⟩⟩
    rw [isLongComp_iff, maxPathVerts_eq_add_one] at hlong
    obtain ⟨_, _, p, hp, _⟩ := exists_isPath_length_eq_maxPathEdges c.toSimpleGraph
    let emb_G : c.toSimpleGraph ↪g G :=
      { toFun := fun u ↦ u.1.1.1.1
        inj' := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext h)))
        map_rel_iff' := by intro _ _; rw [ConnectedComponent.toSimpleGraph_adj]; rfl }
    have hpG_br : ∀ w ∈ (p.map emb_G.toHom).support, w ∈ branchNonRoot G (cycIso' j).1 :=
      fun w hw ↦ by
        rw [Walk.support_map, List.mem_map] at hw; rcases hw with ⟨u, _, rfl⟩
        obtain ⟨hidx, hne⟩ := hbr u.1 u.2
        refine mem_branchNonRoot_iff.mpr ⟨?_, hne⟩
        have := congrArg (fun t ↦ (cycIso' t).1) hidx
        rwa [Subtype.ext_iff.mp (cycIso'.apply_symm_apply _)] at this
    have h27 := support_length_le_27_of_isPath_branchNonRoot hT hG hk hcomm (cycIso' j).2
      (hp.map emb_G.injective) hpG_br
    rw [Walk.length_support, Walk.length_map] at h27; omega
  have non_cyc_not_two_long : ∀ y : ↥C_w'.supp, y.1.1 ∉ cycleSet G →
      ¬ HasTwoLongComps M_G y := fun y hy_nc htwo ↦ by
    obtain ⟨c₁, c₂, hc₁₂, hc₁, hc₂⟩ := hasTwoLongComps_iff.mp htwo
    let j := cycIdxOf y; have hj := hcycIdx_pos y
    have hy_ne_cPt : y ≠ cPt j hj := fun h ↦ hy_nc (h ▸ (cycIso' j).2)
    let cb := (M_G.deleteVertex y).connectedComponentMk ⟨cPt j hj, hy_ne_cPt.symm⟩
    have not_long_ne : ∀ c : (M_G.deleteVertex y).ConnectedComponent,
        c ≠ cb → ¬ IsLongComp M_G y c := fun c hne ↦ by
      refine comp_branch_not_long c j fun z hz ↦ ?_
      have hz_eq : cycIdxOf z.1 = j := by
        by_contra hdiff
        obtain ⟨p₁, hp₁⟩ := walk_branch_to_cPt z.1
        have hy_not_p₁ : y ∉ p₁.support := fun hm ↦ hdiff (hp₁ y hm).symm
        let jz := cycIdxOf z.1; have hjz := hcycIdx_pos z.1
        have hseg : (M_G.deleteVertex y).Reachable
            ⟨cPt jz hjz, fun h ↦ hy_nc (h ▸ (cycIso' jz).2)⟩ ⟨cPt j hj, hy_ne_cPt.symm⟩ := by
          rcases lt_or_gt_of_ne (fun h ↦ hdiff (Fin.ext h)) with hlt | hgt
          · obtain ⟨p₂, _, _, hp₂⟩ := cPt_seg jz.1 j.1 hjz hlt.le j.2
            exact ⟨(liftWalkDeleteVertex p₂ _ hy_ne_cPt.symm fun hm ↦ by
              obtain ⟨_, _, _, _, rfl⟩ := hp₂ y hm; exact hy_nc (cycIso' _).2).copy
              (Subtype.ext rfl) (Subtype.ext rfl)⟩
          · obtain ⟨p₂, _, _, hp₂⟩ := cPt_seg j.1 jz.1 hj hgt.le jz.2
            exact ⟨(liftWalkDeleteVertex p₂.reverse _ hy_ne_cPt.symm fun hm ↦ by
              rw [Walk.support_reverse, List.mem_reverse] at hm
              obtain ⟨_, _, _, _, rfl⟩ := hp₂ y hm; exact hy_nc (cycIso' _).2).copy
              (Subtype.ext rfl) (Subtype.ext rfl)⟩
        have hreach := Reachable.trans ⟨liftWalkDeleteVertex p₁ z.2
          (fun h ↦ hy_nc (h ▸ (cycIso' jz).2)) hy_not_p₁⟩ hseg
        exact hne (comp_eq_of_mem c cb z hz
          ((ConnectedComponent.mem_supp_iff cb z).mpr (ConnectedComponent.eq.mpr hreach)))
      exact ⟨hz_eq, fun heq ↦ by
        have hzeq : z = ⟨cPt j hj, hy_ne_cPt.symm⟩ := Subtype.ext (Subtype.ext (Subtype.ext heq))
        exact hne (comp_eq_of_mem c cb z hz
          (hzeq ▸ (ConnectedComponent.mem_supp_iff cb _).mpr rfl))⟩
    by_cases h1 : c₁ = cb
    · exact not_long_ne c₂ (fun h ↦ hc₁₂ (h1.trans h.symm)) hc₂
    · exact not_long_ne c₁ h1 hc₁
  have cyc_adj_closed : ∀ (j : Fin L) (hj : 1 ≤ j.1) {a b : ↥C_w'.supp},
      M_G.Adj a b → b ≠ cPt j hj →
      (((cycIdxOf a).1 < j.1 → (cycIdxOf b).1 < j.1) ∧
       (j.1 < (cycIdxOf a).1 → j.1 < (cycIdxOf b).1)) := fun j hj a b hadj hb ↦ by
    rcases hMG_adj_cases hadj with heq | ⟨t₁, t₂, ht₁, ht₂, rfl, rfl, hstep⟩
    · simp [heq]
    · rw [hcycIdx_cPt t₁ ht₁, hcycIdx_cPt t₂ ht₂]
      constructor <;> intro ha <;> rcases hstep with h12 | h21
      · by_contra! hle; have ht₂_eq : t₂ = j := Fin.ext (by omega)
        exact hb (by subst ht₂_eq; rfl)
      · omega
      · omega
      · by_contra! hle; have ht₂_eq : t₂ = j := Fin.ext (by omega)
        exact hb (by subst ht₂_eq; rfl)
  have side_comp : ∀ (y : ↥C_w'.supp) (P : ↥C_w'.supp → Prop) (p₀ : ↥C_w'.supp)
      (hp₀_ne : p₀ ≠ y) (hp₀_P : P p₀)
      (hclosed : ∀ {u v : {x : ↥C_w'.supp // x ≠ y}}, M_G.Adj u.1 v.1 → P u.1 → P v.1)
      (hreach : ∀ z : {u : ↥C_w'.supp // u ≠ y}, P z.1 →
        (M_G.deleteVertex y).Reachable z ⟨p₀, hp₀_ne⟩)
      (a b : ℕ) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbL : b < L)
      (hseg_avoid : ∀ t : Fin L, a ≤ t.1 → t.1 ≤ b → (ht : 1 ≤ t.1) →
        cPt t ht ≠ y ∧ P (cPt t ht)),
      ∃ c : (M_G.deleteVertex y).ConnectedComponent,
        (∀ z : {u : ↥C_w'.supp // u ≠ y}, z ∈ c.supp ↔ P z.1) ∧
        b - a + 1 ≤ maxPathVerts c.toSimpleGraph := by
    intro y P p₀ hp₀_ne hp₀_P hclosed hreach a b ha1 hab hbL hseg_avoid
    let c := (M_G.deleteVertex y).connectedComponentMk ⟨p₀, hp₀_ne⟩
    have hmem : ∀ z : {u : ↥C_w'.supp // u ≠ y}, z ∈ c.supp ↔ P z.1 := fun z ↦ by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; constructor
      · rintro ⟨q⟩
        have hwalk : ∀ {u v : {x : ↥C_w'.supp // x ≠ y}},
            (M_G.deleteVertex y).Walk u v → P u.1 → P v.1 := fun q hu ↦ by
          induction q with
          | nil => exact hu
          | @cons _ _ _ hadj _ ih => exact ih (hclosed hadj hu)
        exact hwalk q.reverse hp₀_P
      · exact hreach z
    refine ⟨c, hmem, ?_⟩
    obtain ⟨seg, hseg_p, hseg_len, hseg_sup⟩ := cPt_seg a b ha1 hab hbL
    have hy_not : y ∉ seg.support := fun hm ↦ by
      obtain ⟨t, ht, hta, htb, rfl⟩ := hseg_sup y hm; exact (hseg_avoid t hta htb ht).1 rfl
    let seg_del := liftWalkDeleteVertex seg (hseg_avoid _ le_rfl hab ha1).1
      (hseg_avoid _ hab le_rfl (le_trans ha1 hab)).1 hy_not
    have hmem_seg : ∀ u ∈ seg_del.support, u ∈ c.supp := fun u hu ↦ by
      rw [hmem]
      have hu_sup : u.1 ∈ seg.support :=
        (liftWalkDeleteVertex_support_map seg _ _ hy_not) ▸ List.mem_map_of_mem hu
      obtain ⟨t, ht, hta, htb, htu⟩ := hseg_sup u.1 hu_sup
      exact htu ▸ (hseg_avoid t hta htb ht).2
    have hc_ne : Nonempty ↥c.supp := ⟨⟨⟨p₀, hp₀_ne⟩, (hmem _).mpr hp₀_P⟩⟩
    rw [maxPathVerts_eq_add_one]
    have hle := length_le_maxPathEdges_of_isPath (walk_induce_isPath
      (liftWalkDeleteVertex_isPath hseg_p _ _ hy_not) hmem_seg)
    have hlen := (walk_induce_length seg_del hmem_seg).trans
      ((liftWalkDeleteVertex_length seg _ _ hy_not).trans hseg_len)
    change (seg_del.induce c.supp hmem_seg).length ≤ maxPathEdges c.toSimpleGraph at hle; omega
  have left_comp : ∀ (j : Fin L) (hj : 2 ≤ j.1),
      ∃ cL : (M_G.deleteVertex (cPt j (by omega))).ConnectedComponent,
        (∀ z : {u : ↥C_w'.supp // u ≠ cPt j (by omega)}, z ∈ cL.supp ↔ (cycIdxOf z.1).1 < j.1) ∧
        j.1 - 1 ≤ maxPathVerts cL.toSimpleGraph := by
    intro j hj; let y := cPt j (by omega); let p₁ := cPt ⟨1, by omega⟩ le_rfl
    have hp₁_ne : p₁ ≠ y := fun h ↦ by
      have := congrArg Fin.val (hcPt_inj le_rfl (by omega) h); dsimp at this; omega
    obtain ⟨cL, hmem, hlen⟩ := side_comp y (fun u ↦ (cycIdxOf u).1 < j.1) p₁ hp₁_ne
      (by dsimp [p₁]; rw [hcycIdx_cPt _ le_rfl]; exact hj)
      (fun {u v} hadj hu ↦ (cyc_adj_closed j (by omega) hadj v.2).1 hu)
      (fun z hz ↦ by
        let jz := cycIdxOf z.1; have hjz := hcycIdx_pos z.1
        obtain ⟨q₁, hq₁⟩ := walk_branch_to_cPt z.1
        obtain ⟨q₂, _, _, hq₂⟩ := cPt_seg 1 jz.1 le_rfl hjz jz.2
        have hy_not : y ∉ (q₁.append q₂.reverse).support := fun hm ↦ by
          rw [Walk.support_append, List.mem_append] at hm; rcases hm with hm₁ | hm₂
          · have := congrArg Fin.val (hq₁ y hm₁); rw [hcycIdx_cPt j (by omega)] at this; omega
          · have hm₂' : y ∈ q₂.support := by
              have := List.mem_of_mem_tail hm₂; rwa [Walk.support_reverse, List.mem_reverse] at this
            obtain ⟨t, ht, _, _, hyt⟩ := hq₂ y hm₂'
            have := congrArg Fin.val (hcPt_inj (by omega) ht hyt); omega
        exact ⟨liftWalkDeleteVertex (q₁.append q₂.reverse) z.2 hp₁_ne hy_not⟩)
      1 (j.1 - 1) le_rfl (by omega) (by omega)
      (fun t _ htb ht ↦ ⟨fun h ↦ by
        have := congrArg Fin.val (hcPt_inj ht (by omega) h); omega,
        by rw [hcycIdx_cPt t ht]; omega⟩)
    exact ⟨cL, hmem, by omega⟩
  have right_comp : ∀ (j : Fin L) (hj1 : 1 ≤ j.1) (hjL : j.1 + 1 < L),
      ∃ cR : (M_G.deleteVertex (cPt j hj1)).ConnectedComponent,
        (∀ z : {u : ↥C_w'.supp // u ≠ cPt j hj1}, z ∈ cR.supp ↔ j.1 < (cycIdxOf z.1).1) ∧
        L - 1 - j.1 ≤ maxPathVerts cR.toSimpleGraph := by
    intro j hj1 hjL; let y := cPt j hj1; let p_last := cPt ⟨L - 1, by omega⟩ (by dsimp; omega)
    have hp_last_ne : p_last ≠ y := fun h ↦ by
      have := congrArg Fin.val (hcPt_inj (by dsimp; omega) hj1 h); dsimp at this; omega
    obtain ⟨cR, hmem, hlen⟩ := side_comp y (fun u ↦ j.1 < (cycIdxOf u).1) p_last hp_last_ne
      (by dsimp [p_last]; rw [hcycIdx_cPt _ (by dsimp; omega)]; dsimp; omega)
      (fun {u v} hadj hu ↦ (cyc_adj_closed j hj1 hadj v.2).2 hu)
      (fun z hz ↦ by
        let jz := cycIdxOf z.1; have hjz := hcycIdx_pos z.1
        obtain ⟨q₁, hq₁⟩ := walk_branch_to_cPt z.1
        obtain ⟨q₂, _, _, hq₂⟩ := cPt_seg jz.1 (L - 1) hjz (by have := jz.2; omega) (by omega)
        have hy_not : y ∉ (q₁.append q₂).support := fun hm ↦ by
          rw [Walk.support_append, List.mem_append] at hm; rcases hm with hm₁ | hm₂
          · have := congrArg Fin.val (hq₁ y hm₁); rw [hcycIdx_cPt j hj1] at this; omega
          · obtain ⟨t, ht, _, _, hyt⟩ := hq₂ y (List.mem_of_mem_tail hm₂)
            have := congrArg Fin.val (hcPt_inj hj1 ht hyt); omega
        exact ⟨liftWalkDeleteVertex (q₁.append q₂) z.2 hp_last_ne hy_not⟩)
      (j.1 + 1) (L - 1) (by omega) (by omega) (by omega)
      (fun t hta _ ht ↦ ⟨fun h ↦ by
        have := congrArg Fin.val (hcPt_inj ht hj1 h); omega,
        by rw [hcycIdx_cPt t ht]; omega⟩)
    exact ⟨cR, hmem, by omega⟩
  have cyc_two_long_imp : ∀ (j : Fin L) (hj : 1 ≤ j.1), HasTwoLongComps M_G (cPt j hj) →
      2 ≤ j.1 ∧ j.1 + 1 < L ∧
      shortCompVerts M_G (cPt j hj) = (branchNonRoot G (cycIso' j).1).ncard ∧
      ∀ c : (M_G.deleteVertex (cPt j hj)).ConnectedComponent, IsLongComp M_G (cPt j hj) c →
        (∀ z ∈ c.supp, (cycIdxOf z.1).1 < j.1) ∨ (∀ z ∈ c.supp, j.1 < (cycIdxOf z.1).1) := by
    intro j hj htwo; obtain ⟨c₁, c₂, hc₁₂, hc₁, hc₂⟩ := hasTwoLongComps_iff.mp htwo
    let y := cPt j hj
    have comp_side : ∀ c : (M_G.deleteVertex y).ConnectedComponent, IsLongComp M_G y c →
        (∀ z ∈ c.supp, (cycIdxOf z.1).1 < j.1) ∨ (∀ z ∈ c.supp, j.1 < (cycIdxOf z.1).1) := by
      intro c hc_long; obtain ⟨z₀, hz₀⟩ := c.nonempty_supp
      rcases lt_trichotomy (cycIdxOf z₀.1).1 j.1 with hlt | heq | hgt
      · obtain ⟨cL, hcL, _⟩ := left_comp j (by have := hcycIdx_pos z₀.1; omega)
        exact Or.inl fun z hz ↦ (hcL z).mp (comp_eq_of_mem c cL z₀ hz₀ ((hcL z₀).mpr hlt) ▸ hz)
      · exfalso; refine comp_branch_not_long c j (fun z hz ↦ ?_) hc_long
        rw [ConnectedComponent.mem_supp_iff] at hz₀ hz
        obtain ⟨q⟩ := ConnectedComponent.eq.mp (hz₀.trans hz.symm)
        exact ⟨walk_const_idx hj q (Fin.ext heq), fun hval ↦ z.2 (Subtype.ext (Subtype.ext hval))⟩
      · obtain ⟨cR, hcR, _⟩ := right_comp j hj (by have := (cycIdxOf z₀.1).2; omega)
        exact Or.inr fun z hz ↦ (hcR z).mp (comp_eq_of_mem c cR z₀ hz₀ ((hcR z₀).mpr hgt) ▸ hz)
    have pick_LR : ∃ (cL_long cR_long : (M_G.deleteVertex y).ConnectedComponent),
        IsLongComp M_G y cL_long ∧ (∀ z ∈ cL_long.supp, (cycIdxOf z.1).1 < j.1) ∧
        IsLongComp M_G y cR_long ∧ (∀ z ∈ cR_long.supp, j.1 < (cycIdxOf z.1).1) := by
      rcases comp_side c₁ hc₁ with h1L | h1R <;> rcases comp_side c₂ hc₂ with h2L | h2R
      · exfalso; obtain ⟨z₁, hz₁⟩ := c₁.nonempty_supp; obtain ⟨z₂, hz₂⟩ := c₂.nonempty_supp
        obtain ⟨cL, hcL, _⟩ := left_comp j (by have := hcycIdx_pos z₁.1; have := h1L z₁ hz₁; omega)
        exact hc₁₂ ((comp_eq_of_mem c₁ cL z₁ hz₁ ((hcL z₁).mpr (h1L z₁ hz₁))).trans
          (comp_eq_of_mem c₂ cL z₂ hz₂ ((hcL z₂).mpr (h2L z₂ hz₂))).symm)
      · exact ⟨c₁, c₂, hc₁, h1L, hc₂, h2R⟩
      · exact ⟨c₂, c₁, hc₂, h2L, hc₁, h1R⟩
      · exfalso; obtain ⟨z₁, hz₁⟩ := c₁.nonempty_supp; obtain ⟨z₂, hz₂⟩ := c₂.nonempty_supp
        obtain ⟨cR, hcR, _⟩ :=
          right_comp j hj (by have := (cycIdxOf z₁.1).2; have := h1R z₁ hz₁; omega)
        exact hc₁₂ ((comp_eq_of_mem c₁ cR z₁ hz₁ ((hcR z₁).mpr (h1R z₁ hz₁))).trans
          (comp_eq_of_mem c₂ cR z₂ hz₂ ((hcR z₂).mpr (h2R z₂ hz₂))).symm)
    obtain ⟨cL_long, cR_long, hcL_long, hcL_mem, hcR_long, hcR_mem⟩ := pick_LR
    obtain ⟨zL, hzL⟩ := cL_long.nonempty_supp; obtain ⟨zR, hzR⟩ := cR_long.nonempty_supp
    have hj2 : 2 ≤ j.1 := by have := hcycIdx_pos zL.1; have := hcL_mem zL hzL; omega
    have hjL : j.1 + 1 < L := by have := (cycIdxOf zR.1).2; have := hcR_mem zR hzR; omega
    obtain ⟨cL, hcL, _⟩ := left_comp j hj2; obtain ⟨cR, hcR, _⟩ := right_comp j hj hjL
    have hcL_eq := comp_eq_of_mem cL_long cL zL hzL ((hcL zL).mpr (hcL_mem zL hzL))
    have hcR_eq := comp_eq_of_mem cR_long cR zR hzR ((hcR zR).mpr (hcR_mem zR hzR))
    have hshort_eq : shortCompVerts M_G y = (branchNonRoot G (cycIso' j).1).ncard := by
      rw [shortCompVerts_def]
      let S_sh : Set {u : ↥C_w'.supp // u ≠ y} :=
        {z | ¬ IsLongComp M_G y ((M_G.deleteVertex y).connectedComponentMk z)}
      have hmem_br : ∀ z : {u : ↥C_w'.supp // u ≠ y},
          z ∈ S_sh ↔ z.1.1.1 ∈ branchNonRoot G (cycIso' j).1 := fun z ↦ by
        simp only [S_sh, Set.mem_ofPred_eq, mem_branchNonRoot_iff]; constructor
        · intro hz
          have hidx_eq : cycIdxOf z.1 = j := by
            by_contra hne; rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
            · exact hz ((ConnectedComponent.mem_supp_iff cL z).mp ((hcL z).mpr hlt) ▸
                hcL_eq ▸ hcL_long)
            · exact hz ((ConnectedComponent.mem_supp_iff cR z).mp ((hcR z).mpr hgt) ▸
                hcR_eq ▸ hcR_long)
          refine ⟨?_, fun hval ↦ z.2 (Subtype.ext (Subtype.ext hval))⟩
          have := congrArg (fun t ↦ (cycIso' t).1) hidx_eq
          rwa [Subtype.ext_iff.mp (cycIso'.apply_symm_apply _)] at this
        · rintro ⟨hcr, hne⟩
          refine comp_branch_not_long ((M_G.deleteVertex y).connectedComponentMk z) j
            fun u hu ↦ ?_
          rw [ConnectedComponent.mem_supp_iff] at hu; obtain ⟨q⟩ := ConnectedComponent.eq.mp hu
          have hz_idx : cycIdxOf z.1 = j := cycIso'.injective (Subtype.ext
            ((Subtype.ext_iff.mp (cycIso'.apply_symm_apply _)).trans hcr))
          exact ⟨walk_const_idx hj q.reverse hz_idx,
            fun hval ↦ u.2 (Subtype.ext (Subtype.ext hval))⟩
      let f : ↥S_sh → ↥(branchNonRoot G (cycIso' j).1) :=
        fun z ↦ ⟨z.1.1.1.1, (hmem_br z.1).mp z.2⟩
      have hbij : Function.Bijective f := by
        refine ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
          (congrArg (fun u : ↥(branchNonRoot G (cycIso' j).1) ↦ u.1) h)))), fun ⟨w, hw⟩ ↦ ?_⟩
        obtain ⟨hcr, hne⟩ := mem_branchNonRoot_iff.mp hw
        have hww' : w ≠ w' := fun h ↦ by
          rw [h, cycRoot_of_mem_cycleSet hG hw'] at hcr; exact hcyc_ne_w' j hj hcr.symm
        let z_sub : {u : ↥C_w'.supp // u ≠ y} := ⟨⟨⟨w, hww'⟩,
          (mem_supp_cycRootNeComp_iff hG hw').mpr (by rw [hcr]; exact hcyc_ne_w' j hj)⟩,
          fun h ↦ hne (congrArg (fun u : ↥C_w'.supp ↦ u.1.1) h)⟩
        exact ⟨⟨z_sub, (hmem_br z_sub).mpr hw⟩, Subtype.ext rfl⟩
      change S_sh.ncard = _; rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.ofBijective f hbij)
    exact ⟨hj2, hjL, hshort_eq, comp_side⟩
  let t_R := s + 1 - i; let t_L := L - i
  have htR_30 : 30 ≤ t_R := by omega
  have htR_L : t_R < L := by omega
  have htL_L : t_L < L := by omega
  let tRFin : Fin L := ⟨t_R, htR_L⟩; let tLFin : Fin L := ⟨t_L, htL_L⟩
  have htR_green : (cycIso' tRFin).1 ∈ greenFinset := by
    rw [rotateCycleIso_apply]
    rwa [show tRFin + iFin = ⟨(s + 1) % L, Nat.mod_lt _ hLpos⟩ by
      ext; rw [Fin.val_add]; dsimp [tRFin, iFin, t_R]; congr 1; omega]
  have htL_green : (cycIso' tLFin).1 ∈ greenFinset := by
    rw [rotateCycleIso_apply]
    rwa [show tLFin + iFin = ⟨0, hLpos⟩ by
      ext; rw [Fin.val_add]; dsimp [tLFin, iFin, t_L]
      rw [show L - i + i = L by omega, Nat.mod_self]]
  have hgreen_range : ∀ (j : Fin L), 1 ≤ j.1 → (cycIso' j).1 ∈ greenFinset →
      t_R ≤ j.1 ∧ j.1 ≤ t_L := fun j hj hjg ↦ by
    rw [rotateCycleIso_apply] at hjg; constructor
    · by_contra! hlt; dsimp [t_R] at hlt
      have hsum : j + iFin = ⟨j.1 + i, by omega⟩ := by
        ext; rw [Fin.val_add]; dsimp [iFin]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsum] at hjg; exact hgap (j.1 + i) (by omega) (by omega) hjg
    · by_contra! hgt; dsimp [t_L] at hgt; have hj_lt := j.2
      have hsum : j + iFin = ⟨j.1 + i - L, by omega⟩ := Fin.ext (by
        calc ((j + iFin : Fin L) : ℕ) = (j.1 + i) % L := by simp [Fin.val_add, iFin]
          _ = (j.1 + i - L + L) % L := by congr 1; omega
          _ = (j.1 + i - L) % L := Nat.add_mod_right _ _
          _ = j.1 + i - L := Nat.mod_eq_of_lt (by omega))
      rw [hsum] at hjg; exact hgap (j.1 + i - L) (by omega) (by omega) hjg
  have cPt_cycIdxOf : ∀ y : ↥C_w'.supp, y.1.1 ∈ cycleSet G →
      y = cPt (cycIdxOf y) (hcycIdx_pos y) := fun y hy_cyc ↦
    Subtype.ext (Subtype.ext ((cycRoot_of_mem_cycleSet hG hy_cyc).symm.trans
      (Subtype.ext_iff.mp (cycIso'.apply_symm_apply
        ⟨cycRoot G y.1.1, cycRoot_mem_cycleSet hG y.1.1⟩)).symm))
  have cyc_short : ∀ y : ↥C_w'.supp, HasTwoLongComps M_G y →
      ∃ hy_cyc : y.1.1 ∈ cycleSet G,
        shortCompVerts M_G y = (branchNonRoot G y.1.1).ncard := fun y htwo ↦ by
    have hy_cyc : y.1.1 ∈ cycleSet G := by by_contra hnc; exact non_cyc_not_two_long y hnc htwo
    let j := cycIdxOf y; have hj := hcycIdx_pos y; have hy_eq := cPt_cycIdxOf y hy_cyc
    obtain ⟨_, _, hsh, _⟩ := cyc_two_long_imp j hj (hy_eq ▸ htwo)
    have hj_val : (cycIso' j).1 = y.1.1 := by rw [hy_eq]
    exact ⟨hy_cyc, by rw [hy_eq, hsh, hj_val]⟩
  have hintr_iff : ∀ y : ↥C_w'.supp, IsIntrinsicGreen M_G K y ↔ y.1.1 ∈ greenFinset := fun y ↦ by
    rw [isIntrinsicGreen_iff]; constructor
    · rintro ⟨htwo, hshort⟩
      obtain ⟨hy_cyc, hsh⟩ := cyc_short y htwo
      exact (hgreen y.1.1).mpr ⟨hy_cyc, by rw [← hsh, hshort]⟩
    · intro hy_gr
      obtain ⟨hy_cyc, hy_K⟩ := (hgreen y.1.1).mp hy_gr
      let j := cycIdxOf y; have hj := hcycIdx_pos y; have hy_eq := cPt_cycIdxOf y hy_cyc
      have hj_val : (cycIso' j).1 = y.1.1 := by rw [hy_eq]
      obtain ⟨hj_ge, hj_le⟩ := hgreen_range j hj (hj_val ▸ hy_gr)
      obtain ⟨cL, hcL, hcL_len⟩ := left_comp j (by omega)
      obtain ⟨cR, hcR, hcR_len⟩ := right_comp j hj (by omega)
      have hne : cL ≠ cR := fun h ↦ by
        obtain ⟨z, hz⟩ := cL.nonempty_supp
        have h1 := (hcL z).mp hz; have h2 := (hcR z).mp (h ▸ hz); omega
      have htwo : HasTwoLongComps M_G y := by
        rw [hy_eq, hasTwoLongComps_iff]
        exact ⟨cL, cR, hne, isLongComp_iff.mpr (by omega), isLongComp_iff.mpr (by omega)⟩
      obtain ⟨_, hsh⟩ := cyc_short y htwo; exact ⟨htwo, hsh.trans hy_K⟩
  have hshort_le : ∀ y : ↥C_w'.supp, HasTwoLongComps M_G y → shortCompVerts M_G y ≤ K :=
    fun y htwo ↦ let ⟨hy_cyc, hsh⟩ := cyc_short y htwo; hsh ▸ hbr_le y.1.1 hy_cyc
  have depth_add_seg_le : ∀ {y endPt : ↥C_w'.supp} (c : (M_G.deleteVertex y).ConnectedComponent)
      (q_seg : M_G.Walk y endPt), q_seg.IsPath → (∀ z ∈ c.supp, z.1 ∉ q_seg.support) →
      compDepth M_G y c + q_seg.length ≤ L + 3 := by
    intro y endPt c q_seg hq_path hq_disj
    obtain ⟨z₀, p, hz₀, hp, hplen⟩ := exists_isPath_length_eq_compDepth hMG_tree.connected y c
    have hcat_path : (p.reverse.append q_seg).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hp.reverse.support_nodup, ?_, fun a ha b hb heq ↦ ?_⟩
      · cases q_seg with
        | nil => simp
        | @cons _ _ _ _ r => simpa using hq_path.support_nodup.of_cons
      · subst heq
        have ha_p : a ∈ p.support := by rwa [Walk.support_reverse, List.mem_reverse] at ha
        have ha_ne : a ≠ y := by
          cases hq : q_seg with
          | nil => simp [hq] at hb
          | @cons _ _ _ _ r =>
            rw [hq, Walk.support_cons, List.tail_cons] at hb
            have hnd := hq_path.support_nodup; rw [hq, Walk.support_cons, List.nodup_cons] at hnd
            exact fun h ↦ hnd.1 (h ▸ hb)
        obtain ⟨hne, hmem⟩ := mem_supp_of_isPath_end_mem_supp hz₀ hp ha_p ha_ne
        exact hq_disj ⟨a, hne⟩ hmem (List.mem_of_mem_tail hb)
    let emb_del : M_G →g G.deleteVertex w' := ⟨Subtype.val, fun h ↦ h⟩
    have hqG_le := length_le_maxPathEdges_of_isPath
      (hcat_path.map (f := emb_del) Subtype.val_injective)
    have hmax : maxPathEdges (G.deleteVertex w') ≤ cycleLen G + 3 :=
      maxPathEdges_deleteVertex_le_cycleLen_add_three hT hG hk hcomm ⟨he⟩
    rw [Walk.length_map, Walk.length_append, Walk.length_reverse, hplen] at hqG_le; omega
  refine ⟨hMG_tree, hintr_iff, hshort_le, fun y c hy_gr hc_long hc_no_gr ↦ ?_⟩
  change IsIntrinsicGreen M_G K y at hy_gr
  change IsLongComp M_G y c at hc_long
  change ∀ z ∈ c.supp, ¬ IsIntrinsicGreen M_G K z.1 at hc_no_gr
  change (i - 1 ≤ compDepth M_G y c ∧ compDepth M_G y c ≤ i + 4) ∨
    (s - i ≤ compDepth M_G y c ∧ compDepth M_G y c ≤ s - i + 5)
  have hy_gr_W := (hintr_iff y).mp hy_gr
  have hy_cyc := ((hgreen y.1.1).mp hy_gr_W).1
  obtain ⟨j, hj, rfl⟩ : ∃ (j : Fin L) (hj : 1 ≤ j.1), y = cPt j hj :=
    ⟨cycIdxOf y, hcycIdx_pos y, cPt_cycIdxOf y hy_cyc⟩
  obtain ⟨hj_ge, hj_le⟩ := hgreen_range j hj hy_gr_W
  obtain ⟨_, _, _, comp_side⟩ := cyc_two_long_imp j hj (isIntrinsicGreen_iff.mp hy_gr).1
  have outer_side_bound : ∀ {cSide : (M_G.deleteVertex (cPt j hj)).ConnectedComponent}
      {P : ↥C_w'.supp → Prop}
      (hcSide : ∀ z : {u : ↥C_w'.supp // u ≠ cPt j hj}, z ∈ cSide.supp ↔ P z.1)
      (hside : ∀ z ∈ c.supp, P z.1) {t_gr t_in t_out : Fin L}
      (ht_gr : 1 ≤ t_gr.1) (ht_in : 1 ≤ t_in.1) (ht_out : 1 ≤ t_out.1)
      (hgr_pt : IsIntrinsicGreen M_G K (cPt t_gr ht_gr))
      (hP_gr : j ≠ t_gr → P (cPt t_gr ht_gr))
      (ht_in_ne : cPt t_in ht_in ≠ cPt j hj) (hP_in : P (cPt t_in ht_in))
      (p_in : M_G.Walk (cPt j hj) (cPt t_in ht_in)) (hp_in : p_in.IsPath)
      (p_out : M_G.Walk (cPt j hj) (cPt t_out ht_out)) (hp_out : p_out.IsPath)
      (hp_out_disj : ∀ z ∈ p_out.support, ¬ P z),
      j = t_gr ∧ p_in.length ≤ compDepth M_G (cPt j hj) c ∧
        compDepth M_G (cPt j hj) c + p_out.length ≤ L + 3 := by
    intro cSide P hcSide hside t_gr t_in t_out ht_gr ht_in ht_out hgr_pt hP_gr ht_in_ne hP_in
      p_in hp_in p_out hp_out hp_out_disj
    obtain ⟨z₀, hz₀⟩ := c.nonempty_supp
    have hceq := comp_eq_of_mem c cSide z₀ hz₀ ((hcSide z₀).mpr (hside z₀ hz₀))
    have hj_eq : j = t_gr := by
      by_contra hne
      have hne_pt : cPt t_gr ht_gr ≠ cPt j hj := fun h ↦ hne (hcPt_inj ht_gr hj h).symm
      exact hc_no_gr ⟨cPt t_gr ht_gr, hne_pt⟩ (hceq ▸ (hcSide _).mpr (hP_gr hne)) hgr_pt
    have h_in := le_compDepth_of_isPath (c := c)
      (by rw [hceq, hcSide]; exact hP_in : ⟨cPt t_in ht_in, ht_in_ne⟩ ∈ c.supp) hp_in
    change p_in.length ≤ compDepth M_G (cPt j hj) c at h_in
    have h_out := depth_add_seg_le c p_out hp_out fun z hz hm ↦ hp_out_disj z.1 hm (hside z hz)
    exact ⟨hj_eq, h_in, h_out⟩
  rcases comp_side c hc_long with hsideL | hsideR
  · right
    obtain ⟨cL, hcL, _⟩ := left_comp j (by omega)
    obtain ⟨p_lo, hp_lo, hlen_lo, _⟩ := cPt_seg 1 j.1 le_rfl hj j.2
    obtain ⟨seg, hseg_p, hseg_len, hseg_sup⟩ := cPt_seg j.1 (L - 1) hj (by omega) (by omega)
    have hne1 : cPt ⟨1, by omega⟩ le_rfl ≠ cPt j hj := fun h ↦ by
      have := congrArg Fin.val (hcPt_inj le_rfl hj h); dsimp at this; omega
    obtain ⟨hj_eq, h1, h2⟩ := outer_side_bound
      (P := fun x : ↥C_w'.supp ↦ (cycIdxOf x).1 < j.1) hcL hsideL
      (by dsimp [tRFin]; omega) le_rfl (by dsimp; omega) ((hintr_iff _).mpr htR_green)
      (fun hne ↦ by
        have hne' : j.1 ≠ t_R := fun h ↦ hne (Fin.ext (by dsimp [tRFin]; exact h))
        rw [hcycIdx_cPt _ (by dsimp [tRFin]; omega)]; dsimp [tRFin]; omega)
      hne1 (by rw [hcycIdx_cPt _ le_rfl]; dsimp; omega)
      (p_lo.reverse.copy rfl rfl)
      (by rw [Walk.isPath_def, Walk.support_copy]; exact hp_lo.reverse.support_nodup)
      (seg.copy rfl rfl)
      (by rw [Walk.isPath_def, Walk.support_copy]; exact hseg_p.support_nodup)
      (fun z hm hP ↦ by
        rw [Walk.support_copy] at hm; obtain ⟨t, ht, _, _, rfl⟩ := hseg_sup z hm
        rw [hcycIdx_cPt t ht] at hP; omega)
    have hj_val : j.1 = t_R := congrArg Fin.val hj_eq
    rw [Walk.length_copy, Walk.length_reverse, hlen_lo] at h1
    rw [Walk.length_copy, hseg_len] at h2; omega
  · left
    obtain ⟨cR, hcR, _⟩ := right_comp j hj (by omega)
    obtain ⟨p_hi, hp_hi, hlen_hi, _⟩ := cPt_seg j.1 (L - 1) hj (by omega) (by omega)
    obtain ⟨seg, hseg_p, hseg_len, hseg_sup⟩ := cPt_seg 1 j.1 le_rfl hj j.2
    have hneL : cPt ⟨L - 1, by omega⟩ (by dsimp; omega) ≠ cPt j hj := fun h ↦ by
      have := congrArg Fin.val (hcPt_inj (by dsimp; omega) hj h); dsimp at this; omega
    obtain ⟨hj_eq, h1, h2⟩ := outer_side_bound
      (P := fun x : ↥C_w'.supp ↦ j.1 < (cycIdxOf x).1) hcR hsideR
      (by dsimp [tLFin]; omega) (by dsimp; omega) le_rfl ((hintr_iff _).mpr htL_green)
      (fun hne ↦ by
        have hne' : j.1 ≠ t_L := fun h ↦ hne (Fin.ext (by dsimp [tLFin]; exact h))
        rw [hcycIdx_cPt _ (by dsimp [tLFin]; omega)]; dsimp [tLFin]; omega)
      hneL (by rw [hcycIdx_cPt _ (by dsimp; omega)]; dsimp; omega)
      (p_hi.copy rfl rfl)
      (by rw [Walk.isPath_def, Walk.support_copy]; exact hp_hi.support_nodup)
      (seg.reverse.copy rfl rfl)
      (by rw [Walk.isPath_def, Walk.support_copy]; exact hseg_p.reverse.support_nodup)
      (fun z hm hP ↦ by
        rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hm
        obtain ⟨t, ht, _, _, rfl⟩ := hseg_sup z hm; rw [hcycIdx_cPt t ht] at hP; omega)
    have hj_val : j.1 = t_L := congrArg Fin.val hj_eq
    rw [Walk.length_copy, hlen_hi] at h1
    rw [Walk.length_copy, Walk.length_reverse, hseg_len] at h2; omega

end Papers.arxiv_2311_16665
