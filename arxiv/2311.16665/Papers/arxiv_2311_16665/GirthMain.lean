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

public import Papers.arxiv_2311_16665.GirthRecognition
public import Papers.arxiv_2311_16665.UnicyclicStructure

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Adversary Recognition of Girth from `(2n / 3) + 1` Cards

This module completes the formalization of Section 5 of Gabriëlle Zwaneveld, *"Recognizing Trees
From Incomplete Decks"*, `arXiv:2311.16665` (Theorem `\label{thm girth}`), under standard Lean
axioms: for any `n`-vertex graphs `G` and `H`, any `k` common cards with `2 * n + 3 ≤ 3 * k`
(i.e. `k ≥ 2n / 3 + 1`) uniquely determine the girth (`egirth` and `girth`).

## Main declarations

* `Papers.arxiv_2311_16665.exists_isCycle_length_eq_of_hasCommonCards`,
  `Papers.arxiv_2311_16665.egirth_eq_of_hasCommonCards_of_lt`,
  `Papers.arxiv_2311_16665.girth_eq_of_hasCommonCards_of_lt`: small-cycle visibility on
  subdecks of `k` cards (`egirth < k`).
* `Papers.arxiv_2311_16665.exists_mem_cycle_maxPathEdges_deleteVertex_eq`,
  `Papers.arxiv_2311_16665.exists_mem_cycle_maxPathVerts_deleteVertex_eq`: white-vertex cycle
  coloring lemma showing that when `G` has a unique cycle of length `L ≥ k` and all `k` subdeck
  vertices lie on the cycle, some subdeck card has maximum path vertex count `L - 1` (edge
  count `L - 2`), pinning the minimum across the subdeck to `L - 1`.
* `Papers.arxiv_2311_16665.egirth_eq_of_hasCommonCards`,
  `Papers.arxiv_2311_16665.girth_eq_of_hasCommonCards`,
  `Papers.arxiv_2311_16665.egirth_eq_of_hasCommonCards_rat`,
  `Papers.arxiv_2311_16665.girth_eq_of_hasCommonCards_rat`,
  `Papers.arxiv_2311_16665.egirth_isRecognizableFromCards`,
  `Papers.arxiv_2311_16665.girth_isRecognizableFromCards`: main theorem `\label{thm girth}`.

## Source correspondence

* `main.tex` (`arXiv:2311.16665`):
  * Lines 148–150 & 534–549:
    * Line 538 (small cycles `≤ 2n / 3` appear on at least one card):
      `exists_isCycle_length_eq_of_hasCommonCards`, `egirth_eq_of_hasCommonCards_of_lt`.
    * Lines 540–548 (white-vertex cycle coloring for a unique large cycle):
      `exists_mem_cycle_maxPathEdges_deleteVertex_eq`,
      `exists_mem_cycle_maxPathVerts_deleteVertex_eq`.
    * Lines 148–150 & 534–549 (main theorem):
      `egirth_eq_of_hasCommonCards`, `girth_eq_of_hasCommonCards`,
      `egirth_eq_of_hasCommonCards_rat`, `girth_eq_of_hasCommonCards_rat`,
      `egirth_isRecognizableFromCards`, `girth_isRecognizableFromCards`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 1. Small-Cycle Visibility on `k`-Card Subdecks -/

private lemma liftWalkDeleteVertex_isCycle {V : Type*} {G : SimpleGraph V} {w u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hu : u ≠ w) (hw : w ∉ c.support) :
    (liftWalkDeleteVertex c hu hu hw).IsCycle := by
  let c' := liftWalkDeleteVertex c hu hu hw
  have hmap : c'.map (deleteVertexHom G w) = c :=
    Walk.ext_support ((Walk.support_map _ c').trans (liftWalkDeleteVertex_support_map c hu hu hw))
  rw [← hmap] at hc
  exact hc.of_map

/-- If `G` and `H` share `k` common cards and `G` has a simple cycle of length strictly less than
`k`, then `H` also has a simple cycle of the same length. -/
theorem exists_isCycle_length_eq_of_hasCommonCards {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hGH : G.HasCommonCards H k) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hlen : c.length < k) :
    ∃ (v : W) (c' : H.Walk v v), c'.IsCycle ∧ c'.length = c.length := by
  classical
  obtain ⟨S, _, φ, hScard, hiso⟩ := hGH
  have hnot_sub : ¬ S ⊆ c.support.toFinset := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    rw [support_toFinset_card_of_isCycle hc, hScard] at hle
    omega
  obtain ⟨w, hwS, hw_not⟩ := Finset.not_subset.mp hnot_sub
  rw [List.mem_toFinset] at hw_not
  have hu : u ≠ w := fun h ↦ hw_not (h ▸ c.start_mem_support)
  let cw := liftWalkDeleteVertex c hu hu hw_not
  have hcw : cw.IsCycle := liftWalkDeleteVertex_isCycle hc hu hw_not
  obtain ⟨e⟩ := hiso ⟨w, hwS⟩
  let c₁ := cw.map e.toHom
  let cH : H.Walk ((e ⟨u, hu⟩).1) ((e ⟨u, hu⟩).1) :=
    c₁.map (deleteVertexHom H (φ ⟨w, hwS⟩).1)
  have hcH : cH.IsCycle := (hcw.map e.injective).map Subtype.val_injective
  refine ⟨(e ⟨u, hu⟩).1, cH, hcH, ?_⟩
  calc cH.length = c₁.length := Walk.length_map _ _
    _ = cw.length := Walk.length_map _ _
    _ = c.length := liftWalkDeleteVertex_length c hu hu hw_not

private lemma egirth_le_of_hasCommonCards_of_lt {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hGH : G.HasCommonCards H k) (hlt : G.egirth < (k : ℕ∞)) :
    H.egirth ≤ G.egirth := by
  have hne_top : G.egirth ≠ ⊤ := ne_top_of_lt hlt
  have hnot_acyc : ¬ G.IsAcyclic := egirth_eq_top.not.mp hne_top
  obtain ⟨_, c, hc, hce⟩ := exists_egirth_eq_length.mpr hnot_acyc
  have hlen : c.length < k := by rw [hce] at hlt; exact_mod_cast hlt
  obtain ⟨_, c', hc', hlen'⟩ := exists_isCycle_length_eq_of_hasCommonCards hGH hc hlen
  calc H.egirth ≤ (c'.length : ℕ∞) := hc'.egirth_le_length
    _ = (c.length : ℕ∞) := by rw [hlen']
    _ = G.egirth := hce.symm

/-- If `G` and `H` share `k` common cards and either graph has extended girth strictly less than
`k`, then `G` and `H` have the same extended girth. -/
theorem egirth_eq_of_hasCommonCards_of_lt {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hGH : G.HasCommonCards H k) (hlt : G.egirth < (k : ℕ∞) ∨ H.egirth < (k : ℕ∞)) :
    G.egirth = H.egirth := by
  rcases hlt with hG | hH
  · have hle := egirth_le_of_hasCommonCards_of_lt hGH hG
    have hH : H.egirth < (k : ℕ∞) := hle.trans_lt hG
    exact le_antisymm (egirth_le_of_hasCommonCards_of_lt hGH.symm hH) hle
  · have hle := egirth_le_of_hasCommonCards_of_lt hGH.symm hH
    have hG : G.egirth < (k : ℕ∞) := hle.trans_lt hH
    exact le_antisymm hle (egirth_le_of_hasCommonCards_of_lt hGH hG)

/-- If `G` and `H` share `k` common cards and either graph has extended girth strictly less than
`k`, then `G` and `H` have the same girth. -/
theorem girth_eq_of_hasCommonCards_of_lt {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hGH : G.HasCommonCards H k) (hlt : G.egirth < (k : ℕ∞) ∨ H.egirth < (k : ℕ∞)) :
    G.girth = H.girth :=
  congrArg ENat.toNat (egirth_eq_of_hasCommonCards_of_lt hGH hlt)

/-! ### 2. White-Vertex Cycle Coloring for Graphs with a Unique Large Cycle -/

private lemma sym2_map_inj {α β : Type*} {g : α → β} (hg : Function.Injective g) :
    Function.Injective (Sym2.map g) := fun e₁ e₂ h ↦ by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      change s(g a, g b) = s(g c, g d) at h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hg h1, hg h2]
      · rw [hg h1, hg h2, Sym2.eq_swap]

private def induceHom {V : Type*} (G : SimpleGraph V) (U : Set V) : G.induce U →g G where
  toFun x := x.1
  map_rel' h := h

private lemma walk_induce_support_map {V : Type*} {G : SimpleGraph V} {U : Set V}
    {x y : V} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ U) :
    (p.induce U hp).support.map Subtype.val = p.support := by
  rw [Walk.support_induce, List.map_attachWith]
  simp

private lemma walk_induce_map_eq {V : Type*} {G : SimpleGraph V} {U : Set V}
    {x y : V} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ U) :
    (p.induce U hp).map (induceHom G U) = p := by
  refine Walk.ext_support ?_
  rw [Walk.support_map]
  exact walk_induce_support_map p hp

private lemma mem_cycleComponent_of_mem_support {V : Type*} {G : SimpleGraph V}
    {u₀ z : V} {c : G.Walk u₀ u₀} (hz : z ∈ c.support) :
    z ∈ (G.connectedComponentMk u₀).supp := by
  classical
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact (c.takeUntil z hz).reachable.symm

private lemma connected_induce_connectedComponent {V : Type*} {G : SimpleGraph V} (u₀ : V) :
    (G.induce (G.connectedComponentMk u₀).supp).Connected := by
  classical
  let V₁ := (G.connectedComponentMk u₀).supp
  have hu₀ : u₀ ∈ V₁ := by simp [V₁, ConnectedComponent.mem_supp_iff]
  have : Nonempty V₁ := ⟨⟨u₀, hu₀⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  have reach_u₀ : ∀ x : V₁, (G.induce V₁).Reachable ⟨u₀, hu₀⟩ x := fun x ↦ by
    have hrx : G.Reachable u₀ x.1 := by
      have hx := x.2
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx
      exact hx.symm
    obtain ⟨p⟩ := hrx
    refine ⟨p.induce V₁ fun z hz ↦ ?_⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (p.takeUntil z hz).reachable.symm
  exact (reach_u₀ a).symm.trans (reach_u₀ b)

private lemma not_hasAtLeastTwoCycles_induce {V : Type*} {G : SimpleGraph V}
    (h1 : ¬ HasAtLeastTwoCycles G) (U : Set V) :
    ¬ HasAtLeastTwoCycles (G.induce U) := by
  rw [hasAtLeastTwoCycles_iff]
  rintro ⟨E₁, E₂, hne, hE₁, hE₂⟩
  obtain ⟨u₁, c₁, hc₁, rfl⟩ := isCycleEdgeSet_iff.mp hE₁
  obtain ⟨u₂, c₂, hc₂, rfl⟩ := isCycleEdgeSet_iff.mp hE₂
  let f : G.induce U ↪g G := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  have hc₁' : (c₁.map f.toHom).IsCycle := hc₁.map f.injective
  have hc₂' : (c₂.map f.toHom).IsCycle := hc₂.map f.injective
  refine h1 (hasAtLeastTwoCycles_iff.mpr ⟨_, _, ?_,
    isCycleEdgeSet_iff.mpr ⟨_, _, hc₁', rfl⟩, isCycleEdgeSet_iff.mpr ⟨_, _, hc₂', rfl⟩⟩)
  intro heq
  apply hne
  ext e
  change e ∈ c₁.edges ↔ e ∈ c₂.edges
  have hedges : e.map f.toHom ∈ (c₁.map f.toHom).edges ↔
      e.map f.toHom ∈ (c₂.map f.toHom).edges := Set.ext_iff.mp heq (e.map f.toHom)
  have hfinj : Function.Injective ⇑f.toHom := f.injective
  rw [Walk.edges_map, Walk.edges_map, List.mem_map_of_injective (sym2_map_inj hfinj),
    List.mem_map_of_injective (sym2_map_inj hfinj)] at hedges
  exact hedges

private lemma isUnicyclic_of_connected_single_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (h1 : ¬ HasAtLeastTwoCycles G) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    G.IsUnicyclic := by
  classical
  cases hcons : c with
  | nil => exact (hc.ne_nil hcons).elim
  | @cons _ b _ hadj p =>
    rw [hcons] at hc
    obtain ⟨_, hub_not⟩ := (Walk.cons_isCycle_iff p hadj).mp hc
    let e₀ : Sym2 V := s(u₀, b)
    let T₀ : SimpleGraph V := G.deleteEdges {e₀}
    have hbu : T₀.Reachable b u₀ := ⟨p.transfer T₀ fun e he ↦ by
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨p.edges_subset_edgeSet he, fun h ↦ hub_not (by dsimp only [e₀] at h; exact h ▸ he)⟩⟩
    have hT₀_conn : T₀.Connected := by
      have : Nonempty V := hconn.nonempty
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨w⟩ := hconn.preconnected x y
      induction w with
      | nil => exact Reachable.refl _
      | @cons x₁ y₁ _ hadj₁ _ ih =>
        refine Reachable.trans ?_ ih
        by_cases heq : s(x₁, y₁) = e₀
        · exact (Sym2.eq_iff.mp heq).elim
            (fun ⟨h1', h2'⟩ ↦ h1' ▸ h2' ▸ hbu.symm)
            (fun ⟨h1', h2'⟩ ↦ h1' ▸ h2' ▸ hbu)
        · exact Adj.reachable (deleteEdges_adj.mpr ⟨hadj₁, heq⟩)
    have hT₀_acyc : T₀.IsAcyclic := fun x d hd ↦ by
      let dG : G.Walk x x := d.map ⟨id, fun h ↦ deleteEdges_le _ h⟩
      have he₀_not : e₀ ∉ dG.edges := by
        have hed : dG.edges = d.edges := by dsimp [dG]; rw [Walk.edges_map]; simp
        rw [hed]
        intro hm
        have hs := Walk.edges_subset_edgeSet d hm
        simp [T₀] at hs
      exact h1 (hasAtLeastTwoCycles_iff.mpr ⟨{e | e ∈ c.edges}, {e | e ∈ dG.edges},
        fun heq ↦ he₀_not ((Set.ext_iff.mp heq e₀).mp (by simp [hcons, e₀])),
        isCycleEdgeSet_iff.mpr ⟨u₀, _, hc, by simp [hcons]⟩,
        isCycleEdgeSet_iff.mpr ⟨x, dG, hd.map Function.injective_id, rfl⟩⟩)
    have hT₀_edges := (⟨hT₀_conn, hT₀_acyc⟩ : T₀.IsTree).card_edgeFinset
    have he₀_not_T₀ : e₀ ∉ T₀.edgeFinset := by rw [mem_edgeFinset]; simp [T₀]
    have hG_edges_eq : G.edgeFinset = insert e₀ T₀.edgeFinset := by
      ext e
      simp only [Finset.mem_insert, mem_edgeFinset]
      exact ⟨fun heG ↦ if h : e = e₀ then Or.inl h else Or.inr (by simp [T₀, heG, h]),
        fun h ↦ h.elim (fun h' ↦ h' ▸ G.mem_edgeSet.mpr hadj)
          fun heT ↦ edgeSet_mono (deleteEdges_le _) heT⟩
    rw [isUnicyclic_iff, hG_edges_eq, Finset.card_insert_of_notMem he₀_not_T₀]
    exact ⟨hconn, by omega⟩

private lemma length_le_card_branchNonRoot {W : Type*} [Fintype W] {G₁ : SimpleGraph W}
    {w x y : W} [DecidablePred (· ∈ branchNonRoot G₁ w)] {p : G₁.Walk x y} (hp : p.IsPath)
    (hbr : ∀ z ∈ p.support, z ∈ branchSet G₁ w) :
    p.length ≤ (Finset.univ.filter fun z : W ↦ z ∈ branchNonRoot G₁ w).card := by
  classical
  have hsub : p.support.toFinset.erase w ⊆
      Finset.univ.filter fun z : W ↦ z ∈ branchNonRoot G₁ w := fun z hz ↦ by
    obtain ⟨hzw, hzp⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, mem_branchNonRoot_iff.mpr
        ⟨mem_branchSet_iff.mp (hbr z (List.mem_toFinset.mp hzp)), hzw⟩⟩
  have hle := Finset.card_le_card hsub
  have hpred := Finset.pred_card_le_card_erase (s := p.support.toFinset) (a := w)
  have hcard : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  omega

private lemma card_redArc_le {L : ℕ} [NeZero L] (j : Fin L) (b : ℕ) :
    (Finset.univ.filter fun i : Fin L ↦
      1 ≤ min (i - j).1 (j - i).1 ∧ min (i - j).1 (j - i).1 ≤ b).card ≤ 2 * b := by
  let R := Finset.univ.filter fun i : Fin L ↦
    1 ≤ min (i - j).1 (j - i).1 ∧ min (i - j).1 (j - i).1 ≤ b
  let A := Finset.univ.filter fun x : Fin L ↦ 1 ≤ x.1 ∧ x.1 ≤ b
  let B := Finset.univ.filter fun x : Fin L ↦ 1 ≤ (-x).1 ∧ (-x).1 ≤ b
  have hR_le : R.card ≤ (A ∪ B).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ i - j) (fun i hi ↦ ?_)
      fun i₁ _ i₂ _ h ↦ sub_left_inj.mp h
    have hi' := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_coe, Finset.mem_union]
    by_cases hle : (i - j).1 ≤ (j - i).1
    · rw [min_eq_left hle] at hi'
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
    · have hlt : (j - i).1 ≤ (i - j).1 := Nat.le_of_not_ge hle
      rw [min_eq_right hlt] at hi'
      refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      simpa [neg_sub] using hi'
  have hA_le : A.card ≤ b := by
    calc A.card ≤ (Finset.Icc 1 b).card :=
        Finset.card_le_card_of_injOn (fun x ↦ x.1)
          (fun x hx ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hx).2)
          fun _ _ _ _ h ↦ Fin.ext h
      _ = b := by simp [Nat.card_Icc]
  have hB_le : B.card ≤ b := by
    calc B.card ≤ (Finset.Icc 1 b).card :=
        Finset.card_le_card_of_injOn (fun x ↦ (-x).1)
          (fun x hx ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hx).2)
          fun x₁ _ x₂ _ h ↦ neg_inj.mp (Fin.ext h)
      _ = b := by simp [Nat.card_Icc]
  have hu := Finset.card_union_le A B
  dsimp only [R] at hR_le
  omega

private lemma fin_neg_val_of_pos {L : ℕ} [NeZero L] {t : Fin L} (ht : 0 < t.1) :
    (-t).1 = L - t.1 := by
  rw [Fin.val_neg, ite_eq_right_iff]
  intro h
  subst h
  simp at ht

private lemma exists_white_cycle_vertex_maxPathEdges {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hV : Fintype.card V = n)
    (h1 : ¬ HasAtLeastTwoCycles G) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hk : 2 * n + 3 ≤ 3 * k) (hkL : k ≤ c.length)
    {S : Finset V} (hScard : S.card = k) (hS_sub : ∀ w ∈ S, w ∈ c.support) :
    ∃ w ∈ S, maxPathEdges (G.deleteVertex w) ≤ c.length - 2 := by
  classical
  set L := c.length
  have hL3 : 3 ≤ L := hc.three_le_length
  let K₀ := G.connectedComponentMk u₀
  let V₁ : Set V := K₀.supp
  let G₁ : SimpleGraph V₁ := G.induce V₁
  have hG₁_conn : G₁.Connected := connected_induce_connectedComponent u₀
  have hG₁_not2 : ¬ HasAtLeastTwoCycles G₁ := not_hasAtLeastTwoCycles_induce h1 V₁
  have hc_V₁ : ∀ z ∈ c.support, z ∈ V₁ := fun _ hz ↦ mem_cycleComponent_of_mem_support hz
  let c₁ : G₁.Walk ⟨u₀, hc_V₁ u₀ c.start_mem_support⟩ ⟨u₀, hc_V₁ u₀ c.start_mem_support⟩ :=
    c.induce V₁ hc_V₁
  have hmap_c₁ : c₁.map (induceHom G V₁) = c := walk_induce_map_eq c hc_V₁
  have hc₁ : c₁.IsCycle := by
    have hc' := hc
    rw [← hmap_c₁] at hc'
    exact hc'.of_map
  have hc₁_len : c₁.length = L := by
    have := congrArg Walk.length hmap_c₁
    rwa [Walk.length_map] at this
  have hG₁_uni : G₁.IsUnicyclic := isUnicyclic_of_connected_single_cycle hG₁_conn hG₁_not2 hc₁
  have hL'_eq : cycleLen G₁ = L :=
    (length_eq_cycleLen_of_isUnicyclic hG₁_uni hc₁).symm.trans hc₁_len
  set L' := cycleLen G₁
  have : NeZero L' := ⟨by omega⟩
  have hn₁_le : Fintype.card V₁ ≤ n := hV ▸ Fintype.card_subtype_le (· ∈ V₁)
  have hL_le_n₁ : L ≤ Fintype.card V₁ := by
    have hsub : c₁.support.toFinset.card ≤ Fintype.card V₁ := Finset.card_le_univ _
    rwa [support_toFinset_card_of_isCycle hc₁, hc₁_len] at hsub
  obtain ⟨cycIso₀⟩ := exists_cycleGraph_iso_induce_cycleSet hG₁_uni
  let br : Fin L' → Finset V₁ := fun j ↦
    Finset.univ.filter fun x : V₁ ↦ x ∈ branchNonRoot G₁ (cycIso₀ j).1
  have hbr_disj : ∀ i ∈ (Finset.univ : Finset (Fin L')),
      ∀ j ∈ (Finset.univ : Finset (Fin L')), i ≠ j → Disjoint (br i) (br j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [br, Finset.mem_filter, Finset.mem_univ, true_and, mem_branchNonRoot_iff]
      at hxi hxj
    exact hij (cycIso₀.injective (Subtype.ext (hxi.1.symm.trans hxj.1)))
  have hsum_br : ∑ j : Fin L', (br j).card ≤ n - L := by
    rw [← Finset.card_biUnion hbr_disj]
    have hsub : Finset.univ.biUnion br ⊆ Finset.univ.filter fun x : V₁ ↦ x ∉ cycleSet G₁ := by
      intro x hx
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        not_mem_cycleSet_of_mem_branchNonRoot hG₁_uni (Finset.mem_filter.mp hxj).2⟩
    have hfilt_cyc : (Finset.univ.filter fun x : V₁ ↦ x ∈ cycleSet G₁).card = L := by
      have hset : (Finset.univ.filter fun x : V₁ ↦ x ∈ cycleSet G₁) = (cycleSet G₁).toFinset := by
        ext x; simp
      rw [hset, ← Set.ncard_eq_toFinset_card', ← cycleLen_def]
      exact hL'_eq
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V₁))
      (p := fun x : V₁ ↦ x ∈ cycleSet G₁)
    rw [Finset.card_univ, hfilt_cyc] at hsplit
    have hle := Finset.card_le_card hsub
    omega
  let redFrom : Fin L' → Finset (Fin L') := fun j ↦
    Finset.univ.filter fun i : Fin L' ↦
      1 ≤ min (i - j).1 (j - i).1 ∧ min (i - j).1 (j - i).1 ≤ (br j).card
  let Red : Finset (Fin L') := Finset.univ.biUnion redFrom
  let White : Finset (Fin L') := Finset.univ \ Red
  have hRed_le : Red.card ≤ 2 * (n - L) := by
    calc Red.card ≤ ∑ j : Fin L', (redFrom j).card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin L', 2 * (br j).card :=
        Finset.sum_le_sum fun j _ ↦ card_redArc_le j (br j).card
      _ = 2 * ∑ j : Fin L', (br j).card := (Finset.mul_sum ..).symm
      _ ≤ 2 * (n - L) := Nat.mul_le_mul_left 2 hsum_br
  let S₁ : Finset (Fin L') := Finset.univ.filter fun i : Fin L' ↦ (cycIso₀ i).1.1 ∈ S
  have hS₁_card : S₁.card = k := by
    rw [← hScard]
    refine Finset.card_bij (fun i _ ↦ (cycIso₀ i).1.1)
      (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ cycIso₀.injective (Subtype.ext (Subtype.ext h)))
      fun w hw ↦ ?_
    have hw_V₁ : w ∈ V₁ := hc_V₁ w (hS_sub w hw)
    have hw_c₁ : (⟨w, hw_V₁⟩ : V₁) ∈ c₁.support := by
      have hm : w ∈ c₁.support.map Subtype.val := by
        rw [walk_induce_support_map c hc_V₁]
        exact hS_sub w hw
      rcases List.mem_map.mp hm with ⟨z, hz, rfl⟩
      exact hz
    have hw_cyc : (⟨w, hw_V₁⟩ : V₁) ∈ cycleSet G₁ :=
      (Set.ext_iff.mp (support_eq_cycleSet_of_isUnicyclic hG₁_uni hc₁) _).mp hw_c₁
    let i := cycIso₀.symm ⟨⟨w, hw_V₁⟩, hw_cyc⟩
    have hi_val : (cycIso₀ i).1.1 = w :=
      congrArg Subtype.val (congrArg Subtype.val (cycIso₀.apply_symm_apply _))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_val ▸ hw⟩, hi_val⟩
  have hWhite_gt : (Finset.univ \ S₁).card < White.card := by
    have h1_sdiff : (Finset.univ \ S₁).card = L' - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hS₁_card]
    have h2_sdiff : White.card = L' - Red.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hnot_sub : ¬ White ⊆ Finset.univ \ S₁ := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨i₀, hi₀W, hi₀S⟩ := Finset.not_subset.mp hnot_sub
  have hi₀_S₁ : i₀ ∈ S₁ := by simpa using hi₀S
  have hi₀_notRed : i₀ ∉ Red := (Finset.mem_sdiff.mp hi₀W).2
  have hw₀_S : (cycIso₀ i₀).1.1 ∈ S := (Finset.mem_filter.mp hi₀_S₁).2
  let rot : cycleGraph L' ≃g cycleGraph L' :=
    { toEquiv := ⟨fun t ↦ t + i₀, fun t ↦ t - i₀, fun t ↦ by simp, fun t ↦ by simp⟩
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, cycleGraph_adj', add_sub_add_right_eq_sub] }
  let cycIso : cycleGraph L' ≃g G₁.induce (cycleSet G₁) := rot.trans cycIso₀
  let w₀ : V := (cycIso₀ i₀).1.1
  let w₀₁ : V₁ := (cycIso₀ i₀).1
  have hcyc0 : (cycIso ⟨0, by omega⟩).1 = w₀₁ := by
    change (cycIso₀ (⟨0, by omega⟩ + i₀)).1 = w₀₁
    simp [w₀₁]
  have hwhite_bound : ∀ t : Fin L', 1 ≤ t.1 → (br (t + i₀)).card < min (L' - t.1) t.1 := by
    intro t ht1
    have hnot : i₀ ∉ redFrom (t + i₀) := fun hmem ↦
      hi₀_notRed (Finset.mem_biUnion.mpr ⟨t + i₀, Finset.mem_univ _, hmem⟩)
    simp only [redFrom, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
    have hneg : i₀ - (t + i₀) = -t := by
      rw [add_comm t i₀, sub_add_eq_sub_sub, sub_self, zero_sub]
    have hpos : (t + i₀) - i₀ = t := add_sub_cancel_right t i₀
    rw [hneg, hpos, fin_neg_val_of_pos ht1] at hnot
    have hmin_pos : 1 ≤ min (L' - t.1) t.1 := Nat.le_min.mpr ⟨by omega, ht1⟩
    exact Nat.lt_of_not_ge (hnot hmin_pos)
  have hG₁_path_le : ∀ {x y : V₁} (P : G₁.Walk x y), P.IsPath → w₀₁ ∉ P.support →
      P.length ≤ L - 2 := by
    intro x y P hP hw₀_not
    have h0_not : (cycIso ⟨0, by omega⟩).1 ∉ P.support := hcyc0 ▸ hw₀_not
    rcases unicyclic_path_decomp_avoiding hG₁_uni cycIso hP h0_not with
      ⟨i, hbr⟩ | ⟨a, b, ha1, hab, u_end, v_end, pa, pb, hpa, hpabr, hpb, hpbbr, hlen, -⟩
    · have hsub : P.support.toFinset ⊆
          insert (cycIso i).1
            (Finset.univ.filter fun z : V₁ ↦ z ∈ branchNonRoot G₁ (cycIso i).1) :=
        fun z hz ↦ by
          rw [Finset.mem_insert, Finset.mem_filter]
          by_cases hze : z = (cycIso i).1
          · exact Or.inl hze
          · exact Or.inr ⟨Finset.mem_univ z, mem_branchNonRoot_iff.mpr
              ⟨mem_branchSet_iff.mp (hbr z (List.mem_toFinset.mp hz)), hze⟩⟩
      have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hsup : P.support.toFinset.card = P.length + 1 := by
        rw [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support]
      have hbr_eq : (Finset.univ.filter fun z : V₁ ↦ z ∈ branchNonRoot G₁ (cycIso i).1) =
          br (i + i₀) := rfl
      have hbi_le : (br (i + i₀)).card ≤ n - L := by
        have h1' : (br (i + i₀)).card ≤ ∑ j : Fin L', (br j).card :=
          Finset.single_le_sum (f := fun j : Fin L' ↦ (br j).card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (i + i₀))
        exact h1'.trans hsum_br
      have hn2L : n + 2 ≤ 2 * L := by
        have h4 : 4 * n + 6 ≤ 6 * L := by omega
        omega
      rw [hbr_eq] at hcard_le
      omega
    · have hpa_le : pa.length ≤ (br (a + i₀)).card := length_le_card_branchNonRoot hpa hpabr
      have hpb_le : pb.length ≤ (br (b + i₀)).card := length_le_card_branchNonRoot hpb hpbbr
      have hwa := hwhite_bound a ha1
      have hwb := hwhite_bound b (by omega)
      have hpa_bound : pa.length ≤ a.1 - 1 := by
        have := lt_of_le_of_lt hpa_le hwa
        omega
      have hpb_bound : pb.length ≤ L' - b.1 - 1 := by
        have := lt_of_le_of_lt hpb_le hwb
        omega
      omega
  refine ⟨w₀, hw₀_S, ?_⟩
  have hdel_ne : Nonempty {z : V // z ≠ w₀} := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_unique]
    omega
  rw [maxPathEdges_le_iff]
  intro x y Q hQ
  let Q' : G.Walk x.1 y.1 := Q.map (deleteVertexHom G w₀)
  have hQ' : Q'.IsPath := hQ.map Subtype.val_injective
  have hQ'_supp : Q'.support = Q.support.map Subtype.val :=
    Walk.support_map (deleteVertexHom G w₀) Q
  have hw₀_not_Q' : w₀ ∉ Q'.support := fun hw ↦ by
    rw [hQ'_supp, List.mem_map] at hw
    obtain ⟨z, _, hzw⟩ := hw
    exact z.2 hzw
  have hlenQ' : Q'.length = Q.length := Walk.length_map _ _
  rw [← hlenQ']
  by_cases hxV₁ : x.1 ∈ V₁
  · have hQ'_V₁ : ∀ z ∈ Q'.support, z ∈ V₁ := fun z hz ↦ by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hxV₁ ⊢
      exact (Q'.takeUntil z hz).reachable.symm.trans hxV₁
    let P₁ := Q'.induce V₁ hQ'_V₁
    have hmap_P₁ : P₁.map (induceHom G V₁) = Q' := walk_induce_map_eq Q' hQ'_V₁
    have hP₁_path : P₁.IsPath := by
      rw [Walk.isPath_def]
      exact List.Nodup.of_map Subtype.val
        ((walk_induce_support_map Q' hQ'_V₁).symm ▸ hQ'.support_nodup)
    have hP₁_len : P₁.length = Q'.length := by
      have := congrArg Walk.length hmap_P₁
      rwa [Walk.length_map] at this
    have hw₀₁_not : w₀₁ ∉ P₁.support := fun hw ↦
      hw₀_not_Q' ((walk_induce_support_map Q' hQ'_V₁) ▸ List.mem_map_of_mem hw)
    exact hP₁_len ▸ hG₁_path_le P₁ hP₁_path hw₀₁_not
  · have hQ'_notV₁ : ∀ z ∈ Q'.support, z ∉ V₁ := fun z hz hzV₁ ↦ by
      apply hxV₁
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hzV₁ ⊢
      exact (Q'.takeUntil z hz).reachable.trans hzV₁
    have hsub : Q'.support.toFinset ⊆ Finset.univ.filter fun z : V ↦ z ∉ V₁ := fun z hz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hQ'_notV₁ z (List.mem_toFinset.mp hz)⟩
    have hc_card : c.support.toFinset.card = L := support_toFinset_card_of_isCycle hc
    have hV₁_ge : L ≤ (Finset.univ.filter fun z : V ↦ z ∈ V₁).card := by
      rw [← hc_card]
      exact Finset.card_le_card fun z hz ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, hc_V₁ z (List.mem_toFinset.mp hz)⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun z : V ↦ z ∈ V₁)
    rw [Finset.card_univ, hV] at hsplit
    have hcard_le := Finset.card_le_card hsub
    have hsup : Q'.support.toFinset.card = Q'.length + 1 := by
      rw [List.toFinset_card_of_nodup hQ'.support_nodup, Walk.length_support]
    have hn2L : n + 2 ≤ 2 * L := by
      have h4 : 4 * n + 6 ≤ 6 * L := by omega
      omega
    omega

/-- White-vertex cycle coloring lemma (edge count): when `G` has a unique cycle `c` of length
`L ≥ k` with `2 * n + 3 ≤ 3 * k` and every vertex of a `k`-element subset `S` lies on `c`, some
vertex `w ∈ S` satisfies `maxPathEdges (G.deleteVertex w) = c.length - 2`. -/
theorem exists_mem_cycle_maxPathEdges_deleteVertex_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hV : Fintype.card V = n)
    (h1 : ¬ HasAtLeastTwoCycles G) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hk : 2 * n + 3 ≤ 3 * k) (hkL : k ≤ c.length)
    {S : Finset V} (hScard : S.card = k) (hS_sub : ∀ w ∈ S, w ∈ c.support) :
    ∃ w ∈ S, maxPathEdges (G.deleteVertex w) = c.length - 2 := by
  obtain ⟨w, hwS, hle⟩ := exists_white_cycle_vertex_maxPathEdges hV h1 hc hk hkL hScard hS_sub
  exact ⟨w, hwS, le_antisymm hle (cycle_length_sub_two_le_maxPathEdges_deleteVertex hc w)⟩

/-- White-vertex cycle coloring lemma (vertex count): when `G` has a unique cycle `c` of length
`L ≥ k` with `2 * n + 3 ≤ 3 * k` and every vertex of a `k`-element subset `S` lies on `c`, some
vertex `w ∈ S` satisfies `maxPathVerts (G.deleteVertex w) = c.length - 1`. -/
theorem exists_mem_cycle_maxPathVerts_deleteVertex_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hV : Fintype.card V = n)
    (h1 : ¬ HasAtLeastTwoCycles G) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hk : 2 * n + 3 ≤ 3 * k) (hkL : k ≤ c.length)
    {S : Finset V} (hScard : S.card = k) (hS_sub : ∀ w ∈ S, w ∈ c.support) :
    ∃ w ∈ S, maxPathVerts (G.deleteVertex w) = c.length - 1 := by
  classical
  obtain ⟨w, hwS, hed⟩ :=
    exists_mem_cycle_maxPathEdges_deleteVertex_eq hV h1 hc hk hkL hScard hS_sub
  have hL3 := hc.three_le_length
  have hL_le : c.length ≤ n := by
    rw [← hV, ← support_toFinset_card_of_isCycle hc]
    exact Finset.card_le_univ _
  have : Nonempty {z : V // z ≠ w} := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_unique]
    omega
  refine ⟨w, hwS, ?_⟩
  rw [maxPathVerts_eq_add_one, hed]
  omega

/-! ### 3. Main Theorem: Girth Recognition from `(2n / 3) + 1` Cards -/

private lemma length_eq_girth_of_not_hasAtLeastTwoCycles {V : Type*} {G : SimpleGraph V}
    (h1 : ¬ HasAtLeastTwoCycles G) {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.length = G.girth := by
  classical
  obtain ⟨_, c₀, hc₀, hg₀⟩ := exists_girth_eq_length.mpr fun h ↦ h c hc
  have hedges : {e | e ∈ c.edges} = {e | e ∈ c₀.edges} := by
    by_contra hne
    exact h1 (hasAtLeastTwoCycles_iff.mpr ⟨_, _, hne,
      isCycleEdgeSet_iff.mpr ⟨_, c, hc, rfl⟩, isCycleEdgeSet_iff.mpr ⟨_, c₀, hc₀, rfl⟩⟩)
  have hfin : c.edges.toFinset = c₀.edges.toFinset := Finset.ext fun e ↦ by
    simp only [List.mem_toFinset]
    exact Set.ext_iff.mp hedges e
  have hcard := congrArg Finset.card hfin
  rw [List.toFinset_card_of_nodup hc.edges_nodup, List.toFinset_card_of_nodup hc₀.edges_nodup,
    Walk.length_edges, Walk.length_edges, ← hg₀] at hcard
  exact hcard

/-- On `n`-vertex graphs, any `k` common cards with `2 * n + 3 ≤ 3 * k` (i.e. `k ≥ 2n / 3 + 1`)
uniquely determine the extended girth `egirth`. -/
theorem egirth_eq_of_hasCommonCards {V W : Type*} [Fintype V] [Fintype W]
    {n k : ℕ} (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hk : 2 * n + 3 ≤ 3 * k) (hGH : G.HasCommonCards H k) :
    G.egirth = H.egirth := by
  classical
  by_cases hGa : G.IsAcyclic
  · by_cases hHa : H.IsAcyclic
    · simp [hGa.egirth_eq_top, hHa.egirth_eq_top]
    · exact (not_hasCommonCards_of_isAcyclic_not_isAcyclic hV hW hGa hHa hk hGH).elim
  · by_cases hHa : H.IsAcyclic
    · exact (not_hasCommonCards_of_isAcyclic_not_isAcyclic hW hV hHa hGa hk hGH.symm).elim
    · by_cases hlt : G.egirth < (k : ℕ∞) ∨ H.egirth < (k : ℕ∞)
      · exact egirth_eq_of_hasCommonCards_of_lt hGH hlt
      · push Not at hlt
        have hGc : (G.girth : ℕ∞) = G.egirth := ENat.natCast_toNat (egirth_eq_top.not.mpr hGa)
        have hHc : (H.girth : ℕ∞) = H.egirth := ENat.natCast_toNat (egirth_eq_top.not.mpr hHa)
        have hkG : k ≤ G.girth := Nat.cast_le.mp (hlt.1.trans_eq hGc.symm)
        have hkH : k ≤ H.girth := Nat.cast_le.mp (hlt.2.trans_eq hHc.symm)
        have h1G : ¬ HasAtLeastTwoCycles G :=
          not_hasAtLeastTwoCycles_of_three_mul_girth_ge (by omega)
        have h1H : ¬ HasAtLeastTwoCycles H :=
          not_hasAtLeastTwoCycles_of_three_mul_girth_ge (by omega)
        obtain ⟨uG, cG, hcG, hgG⟩ := exists_girth_eq_length.mpr hGa
        obtain ⟨uH, cH, hcH, hgH⟩ := exists_girth_eq_length.mpr hHa
        obtain ⟨S, T, φ, hScard, hiso⟩ := hGH
        have hTcard : T.card = k := by
          have := Fintype.card_congr φ
          simp only [Fintype.card_coe] at this
          omega
        by_cases hvis : ∃ v ∈ S, ¬ (G.deleteVertex v).IsAcyclic
        · obtain ⟨v, hvS, hnot_acyc⟩ := hvis
          rw [SimpleGraph.IsAcyclic] at hnot_acyc
          push Not at hnot_acyc
          obtain ⟨_, c_del, hc_del⟩ := hnot_acyc
          have hlenG : c_del.length = G.girth := by
            have h := length_eq_girth_of_not_hasAtLeastTwoCycles h1G
              (hc_del.map (f := deleteVertexHom G v) Subtype.val_injective)
            simpa using h
          obtain ⟨e⟩ := hiso ⟨v, hvS⟩
          have hlenH : c_del.length = H.girth := by
            have hcH_del : (c_del.map e.toHom).IsCycle := hc_del.map e.injective
            have h := length_eq_girth_of_not_hasAtLeastTwoCycles h1H
              (hcH_del.map (f := deleteVertexHom H (φ ⟨v, hvS⟩).1) Subtype.val_injective)
            rw [Walk.length_map, Walk.length_map] at h
            exact h
          rw [← hGc, ← hHc, ← hlenG, hlenH]
        · push Not at hvis
          have hTacyc : ∀ w ∈ T, (H.deleteVertex w).IsAcyclic := fun w hwT ↦ by
            obtain ⟨e⟩ := hiso (φ.symm ⟨w, hwT⟩)
            have hvw : (φ (φ.symm ⟨w, hwT⟩)).1 = w :=
              congrArg Subtype.val (φ.apply_symm_apply ⟨w, hwT⟩)
            rw [hvw] at e
            exact e.isAcyclic_iff.mp (hvis (φ.symm ⟨w, hwT⟩).1 (φ.symm ⟨w, hwT⟩).2)
          have hS_sub : ∀ v ∈ S, v ∈ cG.support := fun v hvS ↦
            mem_cycle_support_of_isAcyclic_deleteVertex hcG (hvis v hvS)
          have hT_sub : ∀ w ∈ T, w ∈ cH.support := fun w hwT ↦
            mem_cycle_support_of_isAcyclic_deleteVertex hcH (hTacyc w hwT)
          obtain ⟨wG, hwGS, hmaxG⟩ := exists_mem_cycle_maxPathVerts_deleteVertex_eq
            hV h1G hcG hk (by omega) hScard hS_sub
          obtain ⟨wH, hwHT, hmaxH⟩ := exists_mem_cycle_maxPathVerts_deleteVertex_eq
            hW h1H hcH hk (by omega) hTcard hT_sub
          have hGH_le : H.girth ≤ G.girth := by
            obtain ⟨e⟩ := hiso ⟨wG, hwGS⟩
            have hiso_eq := maxPathVerts_eq_of_iso e
            dsimp only at hiso_eq
            rw [hmaxG] at hiso_eq
            have hlo := cycle_length_sub_one_le_maxPathVerts_deleteVertex hcH (φ ⟨wG, hwGS⟩).1
            have h3H := hcH.three_le_length
            omega
          have hHG_le : G.girth ≤ H.girth := by
            obtain ⟨e⟩ := hiso (φ.symm ⟨wH, hwHT⟩)
            have hvw : (φ (φ.symm ⟨wH, hwHT⟩)).1 = wH :=
              congrArg Subtype.val (φ.apply_symm_apply ⟨wH, hwHT⟩)
            rw [hvw] at e
            have hiso_eq := maxPathVerts_eq_of_iso e
            rw [hmaxH] at hiso_eq
            have hlo := cycle_length_sub_one_le_maxPathVerts_deleteVertex hcG
              (φ.symm ⟨wH, hwHT⟩).1
            have h3G := hcG.three_le_length
            omega
          rw [← hGc, ← hHc, le_antisymm hHG_le hGH_le]

/-- On `n`-vertex graphs, any `k` common cards with `2 * n + 3 ≤ 3 * k` uniquely determine
the girth `girth`. -/
theorem girth_eq_of_hasCommonCards {V W : Type*} [Fintype V] [Fintype W]
    {n k : ℕ} (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hk : 2 * n + 3 ≤ 3 * k) (hGH : G.HasCommonCards H k) :
    G.girth = H.girth :=
  congrArg ENat.toNat (egirth_eq_of_hasCommonCards hV hW hk hGH)

/-- Rational-threshold formulation of girth recognition: on `n`-vertex graphs, any `k` common
cards with `2n / 3 + 1 ≤ k` uniquely determine `egirth`. -/
theorem egirth_eq_of_hasCommonCards_rat {V W : Type*} [Fintype V] [Fintype W]
    {n k : ℕ} (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hk : (2 * (n : ℚ) / 3 + 1) ≤ (k : ℚ)) (hGH : G.HasCommonCards H k) :
    G.egirth = H.egirth := by
  have hnat : 2 * n + 3 ≤ 3 * k := by
    have hq : (2 * n + 3 : ℚ) ≤ (3 * k : ℚ) := by linarith
    exact_mod_cast hq
  exact egirth_eq_of_hasCommonCards hV hW hnat hGH

/-- Rational-threshold formulation of girth recognition (`girth` version): on `n`-vertex graphs,
any `k` common cards with `2n / 3 + 1 ≤ k` uniquely determine `girth`. -/
theorem girth_eq_of_hasCommonCards_rat {V W : Type*} [Fintype V] [Fintype W]
    {n k : ℕ} (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hk : (2 * (n : ℚ) / 3 + 1) ≤ (k : ℚ)) (hGH : G.HasCommonCards H k) :
    G.girth = H.girth :=
  congrArg ENat.toNat (egirth_eq_of_hasCommonCards_rat hV hW hk hGH)

/-- For every target extended girth `g : ℕ∞`, the property `G.egirth = g` on `n`-vertex graphs
is recognizable from any `(2 * n + 2) / 3 + 1` (`= ⌈2n / 3⌉ + 1`) cards. -/
theorem egirth_isRecognizableFromCards.{u} (g : ℕ∞) (n : ℕ) :
    IsRecognizableFromCards.{u}
      (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G.egirth = g)
      n ((2 * n + 2) / 3 + 1) := by
  intro V W _ _ hV hW G H hGH
  dsimp only
  rw [egirth_eq_of_hasCommonCards hV hW (by omega) hGH]

/-- For every target girth `g : ℕ`, the property `G.girth = g` on `n`-vertex graphs is
recognizable from any `(2 * n + 2) / 3 + 1` cards. -/
theorem girth_isRecognizableFromCards.{u} (g : ℕ) (n : ℕ) :
    IsRecognizableFromCards.{u}
      (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G.girth = g)
      n ((2 * n + 2) / 3 + 1) := by
  intro V W _ _ hV hW G H hGH
  dsimp only
  rw [girth_eq_of_hasCommonCards hV hW (by omega) hGH]

end Papers.arxiv_2311_16665
