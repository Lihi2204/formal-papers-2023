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

public import Papers.arxiv_2311_16665.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Unicyclic Counterexample Structure (`arXiv:2311.16665`, Section 3.1)

This module formalizes the reduction to connected unicyclic graphs and the canonical cycle-branch
decomposition from Section 3.1 of Gabriëlle Zwaneveld, *"Recognizing Trees From Incomplete
Decks"*, `arXiv:2311.16665`, under standard Lean axioms. Cycle-length and branch-height bounds
(`maxCompSize_deleteVertex_*` and Subsection 3.1.1) continue in
`Papers/arxiv_2311_16665/CycleLengthBounds.lean`.

## Source correspondence

* `main.tex` (`arXiv:2311.16665`, lines 178–200):
  * Lines 184–189:
    `ncard_isAcyclic_deleteVertex_le_two_of_hasAtLeastTwoCycles`,
    `not_hasCommonCards_three_of_hasAtLeastTwoCycles_of_isAcyclic`,
    `isUnicyclic_of_isTree_hasCommonCards`, `four_le_card_of_isTree_hasCommonCards`.
  * Lines 191–200 (canonical cycle set, `cycleLen`, and path of length `L - 1` on cards):
    `cycleSet`, `cycleLen`, `cycleLen_sub_one_le_maxPathVerts_deleteVertex`,
    `cycleLen_sub_two_le_maxPathEdges_deleteVertex`, `exists_cycleGraph_iso_induce_cycleSet_at`,
    `IsCycleStem`, `cycRoot`, `branchSet`, `branchNonRoot`, `isTree_induce_branchSet`,
    `branchHeight`, `branchDeg2At`, `branchDeg2Count`, `unicyclic_path_decomp_avoiding`.
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 1. Multi-Cycle Card Overlap (`main.tex:184-189`) and Reduction to Unicyclic `G` -/

private lemma isAcyclic_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : H.IsAcyclic) : G.IsAcyclic :=
  fun _ c hc ↦ hH (c.map f.toHom) (hc.map f.injective)

private lemma mem_support_of_isAcyclic_deleteVertex {W : Type*} {G : SimpleGraph W}
    {u w : W} {c : G.Walk u u} (hc : c.IsCycle) (hac : (G.deleteVertex w).IsAcyclic) :
    w ∈ c.support := by
  by_contra hw
  have hu : u ≠ w := fun h ↦ hw (h ▸ c.start_mem_support)
  let c' := liftWalkDeleteVertex c hu hu hw
  have hc'_map : c'.map ⟨Subtype.val, fun h ↦ h⟩ = c := Walk.ext_support
    ((Walk.support_map _ c').trans (liftWalkDeleteVertex_support_map c hu hu hw))
  exact hac c' (by rw [← hc'_map] at hc; exact hc.of_map)

private lemma walk_induce_support_map {W : Type*} {G : SimpleGraph W} {U : Set W}
    {x y : W} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ U) :
    (p.induce U hp).support.map Subtype.val = p.support := by
  rw [Walk.support_induce, List.map_attachWith]
  simp

private lemma walk_induce_map_eq {W : Type*} {G : SimpleGraph W} {U : Set W}
    {x y : W} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ U) :
    (p.induce U hp).map ⟨Subtype.val, fun h ↦ h⟩ = p :=
  Walk.ext_support ((Walk.support_map _ _).trans (walk_induce_support_map p hp))

private lemma walk_induce_length {W : Type*} {G : SimpleGraph W} {U : Set W}
    {x y : W} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ U) :
    (p.induce U hp).length = p.length := by
  have := congrArg Walk.length (walk_induce_map_eq p hp)
  rwa [Walk.length_map] at this

private lemma walk_induce_isPath {W : Type*} {G : SimpleGraph W} {U : Set W}
    {x y : W} {p : G.Walk x y} (hp_path : p.IsPath) (hp : ∀ z ∈ p.support, z ∈ U) :
    (p.induce U hp).IsPath := by
  rw [Walk.isPath_def]
  exact List.Nodup.of_map Subtype.val (by rw [walk_induce_support_map]; exact hp_path.support_nodup)

private lemma walk_induce_isCycle {W : Type*} {G : SimpleGraph W} {U : Set W}
    {u : W} {c : G.Walk u u} (hc : c.IsCycle) (hp : ∀ z ∈ c.support, z ∈ U) :
    (c.induce U hp).IsCycle := by
  have hmap := walk_induce_map_eq c hp
  rw [← hmap] at hc; exact hc.of_map

private lemma walk_eq_of_isTree_induce {W : Type*} {G : SimpleGraph W} {M : Set W}
    (hM : (G.induce M).IsTree) {u v : W} {P R : G.Walk u v} (hP : P.IsPath) (hR : R.IsPath)
    (hPM : ∀ z ∈ P.support, z ∈ M) (hRM : ∀ z ∈ R.support, z ∈ M) : P = R := by
  have heq : P.induce M hPM = R.induce M hRM :=
    (hM.existsUnique_path _ _).unique (walk_induce_isPath hP hPM) (walk_induce_isPath hR hRM)
  rw [← walk_induce_map_eq P hPM, ← walk_induce_map_eq R hRM, heq]

private lemma deleteEdge_connected_of_mem_cycle {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {e₀ : Sym2 V} (he₀ : e₀ ∈ c.edges) : (G.deleteEdges {e₀}).Connected := by
  induction e₀ using Sym2.ind with
  | _ x y =>
    have hnb : ¬ G.IsBridge s(x, y) := fun hb ↦
      (isBridge_iff_forall_cycle_notMem (Walk.edges_subset_edgeSet c he₀)).mp hb c hc he₀
    have hreach_xy : (G.deleteEdges {s(x, y)}).Reachable x y :=
      Classical.not_not.mp (mt isBridge_iff.mpr hnb)
    have step : ∀ {a b : V}, G.Adj a b → (G.deleteEdges {s(x, y)}).Reachable a b := by
      intro a b hadj
      by_cases he : s(a, b) = s(x, y)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach_xy
        · exact hreach_xy.symm
      · exact Adj.reachable (deleteEdges_adj.mpr ⟨hadj, he⟩)
    have : Nonempty V := hconn.nonempty
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected a b
    induction w with
    | nil => exact Reachable.refl _
    | cons hadj _ ih => exact (step hadj).trans ih

private lemma card_lt_card_edgeFinset_of_connected_deleteEdge_not_isAcyclic {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {e₀ : Sym2 V} (he₀ : e₀ ∈ c.edges)
    (hnot_acyc : ¬ (G.deleteEdges {e₀}).IsAcyclic) :
    Fintype.card V + 1 ≤ G.edgeFinset.card := by
  classical
  let G' := G.deleteEdges {e₀}
  have hG'_conn : G'.Connected := deleteEdge_connected_of_mem_cycle hconn hc he₀
  have hG'_edges : Fintype.card V ≤ G'.edgeFinset.card := by
    by_contra! hlt
    have : Nonempty V := hconn.nonempty
    have hle := hG'_conn.card_vert_le_card_edgeSet_add_one
    have hnat_e : Nat.card G'.edgeSet = G'.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
    have hnat_v : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    exact hnot_acyc (isTree_iff_connected_and_card.mpr ⟨hG'_conn, by omega⟩).isAcyclic
  have he_not : e₀ ∉ G'.edgeFinset := by rw [mem_edgeFinset]; simp [G']
  have hsub : insert e₀ G'.edgeFinset ⊆ G.edgeFinset := fun e he ↦
    (Finset.mem_insert.mp he).elim
      (fun h ↦ h ▸ mem_edgeFinset.mpr (Walk.edges_subset_edgeSet c he₀))
      fun he' ↦ mem_edgeFinset.mpr (edgeSet_mono (deleteEdges_le _) (mem_edgeFinset.mp he'))
  have hcard_ins := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem he_not] at hcard_ins; omega

private lemma card_lt_card_edgeFinset_of_connected_hasAtLeastTwoCycles {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (h2 : HasAtLeastTwoCycles G) :
    Fintype.card V + 1 ≤ G.edgeFinset.card := by
  obtain ⟨E₁, E₂, hEne, hE₁, hE₂⟩ := hasAtLeastTwoCycles_iff.mp h2
  obtain ⟨u₁, c₁, hc₁, rfl⟩ := isCycleEdgeSet_iff.mp hE₁
  obtain ⟨u₂, c₂, hc₂, rfl⟩ := isCycleEdgeSet_iff.mp hE₂
  have hdiff : (∃ e ∈ c₁.edges, e ∉ c₂.edges) ∨ (∃ e ∈ c₂.edges, e ∉ c₁.edges) := by
    by_contra! h; exact hEne (Set.ext fun e ↦ ⟨h.1 e, h.2 e⟩)
  rcases hdiff with ⟨e₀, he₁, he₂⟩ | ⟨e₀, he₂, he₁⟩
  · exact card_lt_card_edgeFinset_of_connected_deleteEdge_not_isAcyclic hconn hc₁ he₁
      fun hac ↦ hac (c₂.toDeleteEdges {e₀} fun e he hmem ↦ he₂ (hmem ▸ he))
        (Walk.IsCycle.toDeleteEdges G {e₀} hc₂ _)
  · exact card_lt_card_edgeFinset_of_connected_deleteEdge_not_isAcyclic hconn hc₂ he₂
      fun hac ↦ hac (c₁.toDeleteEdges {e₀} fun e he hmem ↦ he₁ (hmem ▸ he))
        (Walk.IsCycle.toDeleteEdges G {e₀} hc₁ _)

/-- A finite graph containing at least two distinct cycles has at most two acyclic vertex-deleted
cards. -/
theorem ncard_isAcyclic_deleteVertex_le_two_of_hasAtLeastTwoCycles {W : Type*} [Finite W]
    {G : SimpleGraph W} (h2 : HasAtLeastTwoCycles G) :
    {w : W | (G.deleteVertex w).IsAcyclic}.ncard ≤ 2 := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨E₁, E₂, hEne, hE₁, hE₂⟩ := hasAtLeastTwoCycles_iff.mp h2
  obtain ⟨u₁, c₁, hc₁, rfl⟩ := isCycleEdgeSet_iff.mp hE₁
  obtain ⟨u₂, c₂, hc₂, rfl⟩ := isCycleEdgeSet_iff.mp hE₂
  by_contra! hgt
  let A : Finset W := Finset.univ.filter fun w : W ↦ (G.deleteVertex w).IsAcyclic
  have hA_card : 3 ≤ A.card := by
    have hnc : {w : W | (G.deleteVertex w).IsAcyclic}.ncard = A.card := by
      rw [← Set.ncard_coe_finset A]; congr 1; ext w; simp [A]
    omega
  obtain ⟨B, hBA, hB3⟩ := Finset.exists_subset_card_eq hA_card
  obtain ⟨w₁, w₂, w₃, hw₁₂, hw₁₃, hw₂₃, rfl⟩ := Finset.card_eq_three.mp hB3
  have hac₁ : (G.deleteVertex w₁).IsAcyclic := (Finset.mem_filter.mp (hBA (by simp))).2
  have hac₂ : (G.deleteVertex w₂).IsAcyclic := (Finset.mem_filter.mp (hBA (by simp))).2
  have hac₃ : (G.deleteVertex w₃).IsAcyclic := (Finset.mem_filter.mp (hBA (by simp))).2
  have hw₁_c₁ := mem_support_of_isAcyclic_deleteVertex hc₁ hac₁
  have hw₁_c₂ := mem_support_of_isAcyclic_deleteVertex hc₂ hac₁
  let U : Set W := {x : W | x ∈ c₁.support ∨ x ∈ c₂.support}
  let H : SimpleGraph U := G.induce U
  have hw₁U : w₁ ∈ U := Or.inl hw₁_c₁
  let c₁' := c₁.induce U fun _ hz ↦ Or.inl hz
  let c₂' := c₂.induce U fun _ hz ↦ Or.inr hz
  have hc₁' : c₁'.IsCycle := walk_induce_isCycle hc₁ _
  have hc₂' : c₂'.IsCycle := walk_induce_isCycle hc₂ _
  have mem_ind : ∀ {a : W} {c : G.Walk a a} (hcU : ∀ z ∈ c.support, z ∈ U)
      {z : W} (hz : z ∈ c.support) (hzU : z ∈ U), (⟨z, hzU⟩ : U) ∈ (c.induce U hcU).support := by
    intro a c hcU z hz _
    rcases List.mem_map.mp ((walk_induce_support_map c hcU).symm ▸ hz) with ⟨b, hb, rfl⟩
    exact hb
  have hH_conn : H.Connected := by
    have : Nonempty U := ⟨⟨w₁, hw₁U⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have reach_w₁ : ∀ z : U, H.Reachable ⟨w₁, hw₁U⟩ z := by
      rintro ⟨z, hz | hz⟩
      · exact (c₁'.takeUntil _ (mem_ind _ hw₁_c₁ hw₁U)).reverse.reachable.trans
          (c₁'.takeUntil _ (mem_ind _ hz (Or.inl hz))).reachable
      · exact (c₂'.takeUntil _ (mem_ind _ hw₁_c₂ hw₁U)).reverse.reachable.trans
          (c₂'.takeUntil _ (mem_ind _ hz (Or.inr hz))).reachable
    exact (reach_w₁ x).symm.trans (reach_w₁ y)
  have hH_two : HasAtLeastTwoCycles H := by
    rw [hasAtLeastTwoCycles_iff]
    refine ⟨{e | e ∈ c₁'.edges}, {e | e ∈ c₂'.edges}, fun heq ↦ hEne ?_,
      isCycleEdgeSet_iff.mpr ⟨_, c₁', hc₁', rfl⟩, isCycleEdgeSet_iff.mpr ⟨_, c₂', hc₂', rfl⟩⟩
    ext e; change e ∈ c₁.edges ↔ e ∈ c₂.edges
    have hmap₁ := walk_induce_map_eq (U := U) c₁ (fun _ hz ↦ Or.inl hz)
    have hmap₂ := walk_induce_map_eq (U := U) c₂ (fun _ hz ↦ Or.inr hz)
    conv_lhs => rw [← hmap₁]
    conv_rhs => rw [← hmap₂]
    rw [Walk.edges_map, Walk.edges_map]
    simp only [List.mem_map]
    have hedges : ∀ e' : Sym2 U, e' ∈ c₁'.edges ↔ e' ∈ c₂'.edges :=
      fun e' ↦ by simpa using Set.ext_iff.mp heq e'
    exact ⟨fun ⟨e', he', hm⟩ ↦ ⟨e', (hedges e').mp he', hm⟩,
      fun ⟨e', he', hm⟩ ↦ ⟨e', (hedges e').mpr he', hm⟩⟩
  have hH_edges := card_lt_card_edgeFinset_of_connected_hasAtLeastTwoCycles hH_conn hH_two
  have hdeg_ge_two : ∀ x : U, 2 ≤ H.degree x := by
    rintro ⟨z, hz | hz⟩
    · exact two_le_degree_of_mem_cycle_support hc₁' (mem_ind _ hz (Or.inl hz))
    · exact two_le_degree_of_mem_cycle_support hc₂' (mem_ind _ hz (Or.inr hz))
  let x₁ : U := ⟨w₁, hw₁U⟩
  let x₂ : U := ⟨w₂, Or.inl (mem_support_of_isAcyclic_deleteVertex hc₁ hac₂)⟩
  let x₃ : U := ⟨w₃, Or.inl (mem_support_of_isAcyclic_deleteVertex hc₁ hac₃)⟩
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hw₁₂ (congrArg Subtype.val h)
  have hx₁₃ : x₁ ≠ x₃ := fun h ↦ hw₁₃ (congrArg Subtype.val h)
  have hx₂₃ : x₂ ≠ x₃ := fun h ↦ hw₂₃ (congrArg Subtype.val h)
  let T₃ : Finset U := {x₁, x₂, x₃}
  have hT₃_card : T₃.card = 3 := Finset.card_eq_three.mpr ⟨x₁, x₂, x₃, hx₁₂, hx₁₃, hx₂₃, rfl⟩
  have hcardU_ge_3 : 3 ≤ Fintype.card U := hT₃_card ▸ Finset.card_le_univ T₃
  have hdeg_del : ∀ x : U, (G.deleteVertex x.1).IsAcyclic →
      H.edgeFinset.card + 2 ≤ H.degree x + Fintype.card U := fun x hac_x ↦ by
    let emb_x : H.deleteVertex x ↪g G.deleteVertex x.1 :=
      { toFun := fun z ↦ ⟨z.1.1, fun h ↦ z.2 (Subtype.ext h)⟩
        inj' := fun a b h ↦ Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : {y : W // y ≠ x.1} → W) h))
        map_rel_iff' := Iff.rfl }
    have hac_Hx : (H.deleteVertex x).IsAcyclic := isAcyclic_of_embedding emb_x hac_x
    have hcard_del : Fintype.card {z : U // z ≠ x} = Fintype.card U - 1 := by
      rw [Fintype.card_subtype_compl]; simp
    have : Nonempty {z : U // z ≠ x} := Fintype.card_pos_iff.mp (by omega)
    have hnc := hac_Hx.ncard_edgeSet_add_one_le_card
    rw [Nat.card_eq_fintype_card, hcard_del, ← coe_edgeFinset, Set.ncard_coe_finset] at hnc
    have := card_edgeFinset_deleteVertex_add_degree H x; omega
  have hd₁ := hdeg_del x₁ hac₁; have hd₂ := hdeg_del x₂ hac₂; have hd₃ := hdeg_del x₃ hac₃
  have hsum_all := H.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ x : U, H.degree x =
      ∑ x ∈ T₃, H.degree x + ∑ x ∈ Finset.univ \ T₃, H.degree x := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]; congr 1; ext x; simp
  have hsum_T₃ : ∑ x ∈ T₃, H.degree x = H.degree x₁ + H.degree x₂ + H.degree x₃ := by
    simp [T₃, hx₁₂, hx₁₃, hx₂₃, add_assoc]
  have hsum_rest : 2 * (Fintype.card U - 3) ≤ ∑ x ∈ Finset.univ \ T₃, H.degree x := by
    have hcard_rest : (Finset.univ \ T₃).card = Fintype.card U - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hT₃_card]
    rw [← hcard_rest, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ ↦ hdeg_ge_two x
  omega

/-- A finite forest `F` and a finite graph `G` containing at least two distinct cycles share at
most two common cards. -/
theorem not_hasCommonCards_three_of_hasAtLeastTwoCycles_of_isAcyclic {V W : Type*}
    [Finite V] [Finite W] {F : SimpleGraph V} {G : SimpleGraph W}
    (hF : F.IsAcyclic) (h2 : HasAtLeastTwoCycles G) : ¬ F.HasCommonCards G 3 := by
  classical
  have := Fintype.ofFinite V; have := Fintype.ofFinite W
  rintro ⟨S, T, φ, hScard, hiso⟩
  have hT_sub : (T : Set W) ⊆ {w : W | (G.deleteVertex w).IsAcyclic} := fun w hw ↦ by
    let v := φ.symm ⟨w, hw⟩
    obtain ⟨e⟩ := hiso v
    rw [congrArg Subtype.val (φ.apply_symm_apply ⟨w, hw⟩)] at e
    exact isAcyclic_of_embedding e.symm.toEmbedding
      (isAcyclic_of_embedding (deleteVertexEmbedding F v.1) hF)
  have hT_card : T.card = 3 := by
    have := Fintype.card_congr φ; simp only [Fintype.card_coe] at this; omega
  have hle := Set.ncard_le_ncard hT_sub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hT_card] at hle
  have := ncard_isAcyclic_deleteVertex_le_two_of_hasAtLeastTwoCycles h2; omega

/-- Having at least `n / 2 + 2` common cards forces `3 ≤ n`. -/
theorem three_le_card_of_hasCommonCards_half_add_two {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hcomm : G.HasCommonCards H (Fintype.card V / 2 + 2)) : 3 ≤ Fintype.card V := by
  obtain ⟨S, _, _, hScard, _⟩ := hcomm
  have := Finset.card_le_univ S; omega

/-- If an `n`-vertex tree `T` and an `n`-vertex non-tree `G` share at least `n / 2 + 2` common
cards, then `G` is connected and unicyclic. -/
theorem isUnicyclic_of_isTree_hasCommonCards {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : ¬ G.IsTree) (hcard : Fintype.card V = Fintype.card W)
    (hcomm : T.HasCommonCards G (Fintype.card V / 2 + 2)) : G.IsUnicyclic := by
  classical
  have hn3 := three_le_card_of_hasCommonCards_half_add_two hcomm
  have hG_conn : G.Connected := by
    by_contra hnc; exact not_hasCommonCards_of_connected_not_connected hcard hT.connected hnc hcomm
  have hG_not_acyc : ¬ G.IsAcyclic := fun hac ↦ hG ⟨hG_conn, hac⟩
  have hnot_two : ¬ HasAtLeastTwoCycles G := fun h2 ↦
    not_hasCommonCards_three_of_hasAtLeastTwoCycles_of_isAcyclic hT.isAcyclic h2
      (HasCommonCards.mono (by omega) hcomm)
  rw [SimpleGraph.IsAcyclic] at hG_not_acyc; push Not at hG_not_acyc
  obtain ⟨u, c, hc⟩ := hG_not_acyc
  have he_ne : c.edges ≠ [] := by
    have := hc.three_le_length; have hlen := Walk.length_edges c
    intro hnil; simp [hnil] at hlen; omega
  let e₀ := c.edges.head he_ne
  have he₀ : e₀ ∈ c.edges := List.head_mem he_ne
  let T₀ := G.deleteEdges {e₀}
  have hT₀_conn : T₀.Connected := deleteEdge_connected_of_mem_cycle hG_conn hc he₀
  have hT₀_acyc : T₀.IsAcyclic := fun v d hd ↦ by
    let dG : G.Walk v v := d.map ⟨id, fun h ↦ deleteEdges_le _ h⟩
    have he₀_not_dG : e₀ ∉ dG.edges := by
      have hed : dG.edges = d.edges := by dsimp [dG]; rw [Walk.edges_map]; simp
      rw [hed]; intro hm; have hs := Walk.edges_subset_edgeSet d hm; simp [T₀] at hs
    exact hnot_two (hasAtLeastTwoCycles_iff.mpr ⟨{e | e ∈ c.edges}, {e | e ∈ dG.edges},
      fun heq ↦ he₀_not_dG ((Set.ext_iff.mp heq e₀).mp he₀),
      isCycleEdgeSet_iff.mpr ⟨u, c, hc, rfl⟩,
      isCycleEdgeSet_iff.mpr ⟨v, dG, hd.map Function.injective_id, rfl⟩⟩)
  have hT₀_card := (⟨hT₀_conn, hT₀_acyc⟩ : T₀.IsTree).card_edgeFinset
  have he₀_not_T₀ : e₀ ∉ T₀.edgeFinset := by rw [mem_edgeFinset]; simp [T₀]
  have hG_edges_eq : G.edgeFinset = insert e₀ T₀.edgeFinset := by
    ext e; simp only [Finset.mem_insert, mem_edgeFinset]
    exact ⟨fun heG ↦ if h : e = e₀ then Or.inl h else Or.inr (by simp [T₀, heG, h]),
      fun h ↦ h.elim (fun h' ↦ h' ▸ Walk.edges_subset_edgeSet c he₀)
        fun heT ↦ edgeSet_mono (deleteEdges_le _) heT⟩
  rw [isUnicyclic_iff, hG_edges_eq, Finset.card_insert_of_notMem he₀_not_T₀]
  exact ⟨hG_conn, by omega⟩

/-- If an `n`-vertex tree `T` and an `n`-vertex non-tree `G` share at least `n / 2 + 2` common
cards, then `4 ≤ n`. -/
theorem four_le_card_of_isTree_hasCommonCards {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} (hT : T.IsTree) (hG : ¬ G.IsTree)
    (hcard : Fintype.card V = Fintype.card W)
    (hcomm : T.HasCommonCards G (Fintype.card V / 2 + 2)) : 4 ≤ Fintype.card V := by
  classical
  have hn3 := three_le_card_of_hasCommonCards_half_add_two hcomm
  have hG_uni := isUnicyclic_of_isTree_hasCommonCards hT hG hcard hcomm
  by_contra! hlt
  have hn_eq : Fintype.card V = 3 := by omega
  obtain ⟨S, _, φ, hScard, hiso⟩ := hcomm
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
  have hT_edges : T.edgeFinset.card = 2 := Nat.succ_inj.mp (hT.card_edgeFinset.trans hn_eq)
  have hG_edges : G.edgeFinset.card = 3 := (isUnicyclic_iff.mp hG_uni).2.trans (by omega)
  have hdeg_le : ∀ v : V, T.degree v ≤ 1 := fun v ↦ by
    have hvS : v ∈ S := hS_univ ▸ Finset.mem_univ v
    have hbal := degree_add_card_edgeFinset_eq_of_deleteVertex (hiso ⟨v, hvS⟩)
    dsimp only at hbal; rw [hG_edges, hT_edges] at hbal
    have := G.degree_lt_card_verts (φ ⟨v, hvS⟩).1; omega
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hsum_le : ∑ v : V, T.degree v ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ ↦ hdeg_le v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum_le; omega

/-! ### 2. Canonical Cycle-Branch Decomposition of Unicyclic Graphs -/

/-- The set of vertices lying on at least one simple cycle of `G`. -/
def cycleSet {W : Type*} (G : SimpleGraph W) : Set W :=
  {w : W | ∃ c : G.Walk w w, c.IsCycle}

theorem cycleSet_def {W : Type*} (G : SimpleGraph W) :
    cycleSet G = {w : W | ∃ c : G.Walk w w, c.IsCycle} := by rfl

@[simp, grind =]
theorem mem_cycleSet_iff {W : Type*} {G : SimpleGraph W} {w : W} :
    w ∈ cycleSet G ↔ ∃ c : G.Walk w w, c.IsCycle := by rfl

theorem mem_cycleSet_iff_exists_cycle_mem_support {W : Type*} {G : SimpleGraph W} {w : W} :
    w ∈ cycleSet G ↔ ∃ (u : W) (c : G.Walk u u), c.IsCycle ∧ w ∈ c.support := by
  classical
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨w, c, hc, c.start_mem_support⟩,
    fun ⟨_, c, hc, hw⟩ ↦ ⟨c.rotate w hw, hc.rotate hw⟩⟩

/-- The number of cycle vertices of `G` (the length `L` of the unique cycle when `G` is
unicyclic). -/
noncomputable def cycleLen {W : Type*} (G : SimpleGraph W) : ℕ := (cycleSet G).ncard

theorem cycleLen_def {W : Type*} (G : SimpleGraph W) : cycleLen G = (cycleSet G).ncard := by rfl

theorem exists_isCycle_of_isUnicyclic {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) : ∃ (u : W) (c : G.Walk u u), c.IsCycle := by
  have h := hG.not_isAcyclic; rw [SimpleGraph.IsAcyclic] at h; push Not at h; exact h

theorem not_hasAtLeastTwoCycles_of_isUnicyclic {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) : ¬ HasAtLeastTwoCycles G := fun h2 ↦ by
  rw [isUnicyclic_iff] at hG
  have := card_lt_card_edgeFinset_of_connected_hasAtLeastTwoCycles hG.1 h2; omega

/-- In a unicyclic graph `G`, any two simple cycles have the same edge set. -/
theorem edges_eq_of_isUnicyclic {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {u₁ u₂ : W}
    {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) :
    {e | e ∈ c₁.edges} = {e | e ∈ c₂.edges} := by
  by_contra hne
  exact not_hasAtLeastTwoCycles_of_isUnicyclic hG (hasAtLeastTwoCycles_iff.mpr
    ⟨_, _, hne, isCycleEdgeSet_iff.mpr ⟨u₁, c₁, hc₁, rfl⟩,
      isCycleEdgeSet_iff.mpr ⟨u₂, c₂, hc₂, rfl⟩⟩)

/-- In a unicyclic graph `G`, every simple cycle has support equal to `cycleSet G`. -/
theorem support_eq_cycleSet_of_isUnicyclic {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {u : W} {c : G.Walk u u} (hc : c.IsCycle) :
    {w : W | w ∈ c.support} = cycleSet G := by
  ext w; change w ∈ c.support ↔ w ∈ cycleSet G
  rw [mem_cycleSet_iff_exists_cycle_mem_support]
  refine ⟨fun hw ↦ ⟨u, c, hc, hw⟩, fun ⟨u', c', hc', hw'⟩ ↦ ?_⟩
  have hedges := edges_eq_of_isUnicyclic hG hc hc'
  classical
  let r := c'.rotate w hw'
  have hr : r.IsCycle := hc'.rotate hw'
  cases hcons : r with
  | nil => have := hr.three_le_length; simp [hcons] at this
  | @cons _ z _ _ _ =>
    have he_r : s(w, z) ∈ r.edges := by simp [hcons]
    have he_c' := (Walk.rotate_edges c' w hw').perm.subset he_r
    exact Walk.fst_mem_support_of_mem_edges c ((Set.ext_iff.mp hedges s(w, z)).mpr he_c')

/-- In a unicyclic graph `G`, every simple cycle has edge length equal to `cycleLen G`. -/
theorem length_eq_cycleLen_of_isUnicyclic {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {u : W} {c : G.Walk u u} (hc : c.IsCycle) :
    c.length = cycleLen G := by
  classical
  rw [cycleLen_def, ← support_eq_cycleSet_of_isUnicyclic hG hc]
  have htail : {w : W | w ∈ c.support} = (c.support.tail.toFinset : Set W) := by
    ext w; change w ∈ c.support ↔ w ∈ (c.support.tail.toFinset : Set W)
    simp only [Finset.mem_coe, List.mem_toFinset]
    cases hsup : c.support with
    | nil => exact absurd hsup (Walk.support_ne_nil c)
    | cons x l =>
      simp only [List.tail_cons, List.mem_cons]
      refine ⟨?_, Or.inr⟩; rintro (rfl | hw)
      · have hhd := Walk.head_support c; simp only [hsup, List.head_cons] at hhd; subst hhd
        have hlen := hc.three_le_length
        have hlen_l : l ≠ [] := fun hnil ↦ by
          have hl := Walk.length_support c; rw [hsup, hnil, List.length_singleton] at hl; omega
        have hlast := Walk.getLast_support c
        rw [← hlast]; simp only [hsup, List.getLast_cons hlen_l]; exact List.getLast_mem hlen_l
      · exact hw
  rw [htail, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.support_nodup,
    List.length_tail, Walk.length_support]
  omega

theorem three_le_cycleLen_of_isUnicyclic {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) : 3 ≤ cycleLen G := by
  obtain ⟨_, c, hc⟩ := exists_isCycle_of_isUnicyclic hG
  rw [← length_eq_cycleLen_of_isUnicyclic hG hc]; exact hc.three_le_length

theorem cycleLen_le_card {W : Type*} [Fintype W] (G : SimpleGraph W) :
    cycleLen G ≤ Fintype.card W := by
  rw [cycleLen_def, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- Every card of a unicyclic graph `G` has a simple path of at least `cycleLen G - 2` edges. -/
theorem cycleLen_sub_two_le_maxPathEdges_deleteVertex {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (w : W) :
    cycleLen G - 2 ≤ maxPathEdges (G.deleteVertex w) := by
  obtain ⟨_, c, hc⟩ := exists_isCycle_of_isUnicyclic hG
  rw [← length_eq_cycleLen_of_isUnicyclic hG hc]
  exact cycle_length_sub_two_le_maxPathEdges_deleteVertex hc w

/-- Every card of a unicyclic graph `G` has a simple path of at least `cycleLen G - 1` vertices. -/
theorem cycleLen_sub_one_le_maxPathVerts_deleteVertex {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (w : W) :
    cycleLen G - 1 ≤ maxPathVerts (G.deleteVertex w) := by
  obtain ⟨_, c, hc⟩ := exists_isCycle_of_isUnicyclic hG
  rw [← length_eq_cycleLen_of_isUnicyclic hG hc]
  exact cycle_length_sub_one_le_maxPathVerts_deleteVertex hc w

private lemma getVert_eq_support_getElem {W : Type*} {G : SimpleGraph W} :
    ∀ {a b : W} (p : G.Walk a b) (k : ℕ) (hk : k < p.support.length), p.getVert k = p.support[k]
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ q, k + 1, hk =>
    getVert_eq_support_getElem q k (by simp only [Walk.support_cons, List.length_cons] at hk; omega)

private lemma exists_getVert_of_mem_edges {W : Type*} {G : SimpleGraph W} :
    ∀ {a b : W} (p : G.Walk a b) {e : Sym2 W}, e ∈ p.edges →
      ∃ k < p.length, e = s(p.getVert k, p.getVert (k + 1))
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons _ q, _, h => by
    rcases List.mem_cons.mp h with he | hq
    · exact ⟨0, Nat.succ_pos _, by simpa using he⟩
    · obtain ⟨k, hk, rfl⟩ := exists_getVert_of_mem_edges q hq
      exact ⟨k + 1, Nat.succ_lt_succ hk, rfl⟩

/-- The subgraph induced by `cycleSet G` in a unicyclic graph `G` is isomorphic to
`cycleGraph (cycleLen G)`. -/
theorem exists_cycleGraph_iso_induce_cycleSet {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    Nonempty (cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) := by
  classical
  set L := cycleLen G
  have hL : 3 ≤ L := three_le_cycleLen_of_isUnicyclic hG
  have : NeZero L := ⟨by omega⟩
  have h1val : (1 : Fin L).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u₀, c₀, hc₀⟩ := exists_isCycle_of_isUnicyclic hG
  have hc₀_len : c₀.length = L := length_eq_cycleLen_of_isUnicyclic hG hc₀
  have hmem_c₀ : ∀ {z : W}, z ∈ c₀.support ↔ z ∈ cycleSet G :=
    fun {z} ↦ Set.ext_iff.mp (support_eq_cycleSet_of_isUnicyclic hG hc₀) z
  let g : Fin L → cycleSet G := fun i ↦ ⟨c₀.getVert i.1, hmem_c₀.mp (c₀.getVert_mem_support i.1)⟩
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hv : c₀.getVert i.1 = c₀.getVert j.1 := congrArg Subtype.val hij
    have hsup_len : c₀.support.length = L + 1 := by rw [Walk.length_support, hc₀_len]
    have htail_len : c₀.support.tail.length = L := by rw [List.length_tail, hsup_len]; omega
    let m : Fin L → ℕ := fun k ↦ if k.1 = 0 then L else k.1
    have hm_bounds : ∀ k : Fin L, 1 ≤ m k ∧ m k ≤ L := fun k ↦ by dsimp [m]; split_ifs <;> omega
    have hget_eq : ∀ k : Fin L,
        c₀.getVert k.1 = c₀.support.tail[m k - 1]'(by have := hm_bounds k; omega) := fun k ↦ by
      have hb := hm_bounds k
      have hgv : c₀.getVert k.1 = c₀.getVert (m k) := by
        dsimp [m]; split_ifs with hk0
        · rw [hk0, Walk.getVert_zero, ← hc₀_len, Walk.getVert_length]
        · rfl
      have hm_succ : (m k - 1) + 1 = m k := by omega
      rw [hgv]; conv_lhs => rw [← hm_succ]
      rw [getVert_eq_support_getElem c₀ _ (by omega), ← List.getElem_tail]
    rw [hget_eq i, hget_eq j, hc₀.support_nodup.getElem_inj_iff] at hv
    dsimp [m] at hv; ext; split_ifs at hv <;> omega
  have hcard_cyc : Fintype.card (cycleSet G) = L := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; rfl
  let e₀ : Fin L ≃ cycleSet G := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hcard_cyc]⟩)
  have he₀_val : ∀ i : Fin L, (e₀ i).1 = c₀.getVert i.1 := fun _ ↦ rfl
  have hget_succ : ∀ i : Fin L, c₀.getVert (i.1 + 1) = (e₀ (i + 1)).1 := fun i ↦ by
    rw [he₀_val]
    by_cases hwrap : i.1 + 1 < L
    · rw [show (i + 1 : Fin L).1 = i.1 + 1 by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hwrap]]
    · have hiL : i.1 + 1 = L := by omega
      rw [show (i + 1 : Fin L).1 = 0 by rw [Fin.val_add, h1val, hiL, Nat.mod_self], hiL,
        ← hc₀_len, Walk.getVert_length, Walk.getVert_zero]
  refine ⟨{ toEquiv := e₀, map_rel_iff' := fun {i j} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩ }⟩
  · have he_c₀ : s((e₀ i).1, (e₀ j).1) ∈ c₀.edges := by
      by_contra hnot
      have hj_c₀ : (e₀ j).1 ∈ c₀.support := hmem_c₀.mpr (e₀ j).2
      let r := c₀.rotate (e₀ j).1 hj_c₀
      have hr : r.IsCycle := hc₀.rotate hj_c₀
      have hi_r : (e₀ i).1 ∈ r.support :=
        (c₀.mem_support_rotate_iff _ hj_c₀).mpr (hmem_c₀.mpr (e₀ i).2)
      let Q := r.takeUntil (e₀ i).1 hi_r
      have hnot_Q : s((e₀ i).1, (e₀ j).1) ∉ Q.edges := fun hm ↦ hnot <|
        (Walk.rotate_edges c₀ _ hj_c₀).perm.subset <| by
          change s((e₀ i).1, (e₀ j).1) ∈ r.edges
          rw [← Walk.take_spec r hi_r, Walk.edges_append]; exact List.mem_append_left _ hm
      have hadjG : G.Adj (e₀ i).1 (e₀ j).1 := hadj
      have hC : (Walk.cons hadjG Q).IsCycle := by
        rw [Walk.cons_isCycle_iff]; exact ⟨hr.isPath_takeUntil hi_r, hnot_Q⟩
      exact hnot ((Set.ext_iff.mp (edges_eq_of_isUnicyclic hG hC hc₀) _).mp (by simp))
    obtain ⟨k, hk, hek⟩ := exists_getVert_of_mem_edges c₀ he_c₀
    let ik : Fin L := ⟨k, hc₀_len ▸ hk⟩
    have hek' : s((e₀ i).1, (e₀ j).1) = s((e₀ ik).1, (e₀ (ik + 1)).1) := by
      rw [hek, ← hget_succ ik]; rfl
    rcases Sym2.eq_iff.mp hek' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [e₀.injective (Subtype.ext h₁), e₀.injective (Subtype.ext h₂)]
      exact TauCeti.cycleGraph_adj_add_one hL ik
    · rw [e₀.injective (Subtype.ext h₁), e₀.injective (Subtype.ext h₂)]
      exact (TauCeti.cycleGraph_adj_add_one hL ik).symm
  · have step : ∀ k : Fin L, G.Adj (e₀ k).1 (e₀ (k + 1)).1 := fun k ↦ by
      rw [← hget_succ k, he₀_val]; exact c₀.adj_getVert_succ (by omega)
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact step i
    · exact (step j).symm

/-- For any basepoint `w₀ ∈ cycleSet G`, there is a cyclic isomorphism
`cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)` sending `0` to `⟨w₀, hw₀⟩`. -/
theorem exists_cycleGraph_iso_induce_cycleSet_at {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w₀ : W} (hw₀ : w₀ ∈ cycleSet G) :
    ∃ cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G),
      (cycIso ⟨0, Nat.lt_of_lt_of_le (by decide) (three_le_cycleLen_of_isUnicyclic hG)⟩).1 =
        w₀ := by
  obtain ⟨e⟩ := exists_cycleGraph_iso_induce_cycleSet hG
  set L := cycleLen G
  have hL : 3 ≤ L := three_le_cycleLen_of_isUnicyclic hG
  have : NeZero L := ⟨by omega⟩
  let i₀ : Fin L := e.symm ⟨w₀, hw₀⟩
  let rot : cycleGraph L ≃g cycleGraph L :=
    { toEquiv := ⟨fun i ↦ i + i₀, fun i ↦ i - i₀, fun i ↦ by simp, fun i ↦ by simp⟩
      map_rel_iff' := fun {i j} ↦ by
        simp only [Equiv.coe_fn_mk, cycleGraph_adj', add_sub_add_right_eq_sub] }
  refine ⟨rot.trans e, ?_⟩
  change (e ((0 : Fin L) + i₀)).1 = w₀; rw [zero_add, e.apply_symm_apply]

private lemma mem_support_and_ne_of_mem_tail {W : Type*} {G : SimpleGraph W} {u v z : W}
    {p : G.Walk u v} (hp : p.IsPath) (hz : z ∈ p.support.tail) : z ∈ p.support ∧ z ≠ u := by
  cases hs : p.support with
  | nil => exact absurd hs (Walk.support_ne_nil p)
  | cons a tl =>
    have ha : a = u := by simpa [hs] using Walk.head_support p
    subst ha; rw [hs, List.tail_cons] at hz
    have hnd := hp.support_nodup; rw [hs, List.nodup_cons] at hnd
    exact ⟨hs ▸ List.mem_cons_of_mem _ hz, fun h ↦ hnd.1 (h ▸ hz)⟩

/-- A *cycle-stem* from `x` to `w` in `G` is a walk from `x` to `w ∈ cycleSet G` whose only vertex
in `cycleSet G` is `w`. -/
def IsCycleStem {W : Type*} (G : SimpleGraph W) (x w : W) : Prop :=
  w ∈ cycleSet G ∧ ∃ p : G.Walk x w, ∀ z ∈ p.support, z ∈ cycleSet G → z = w

theorem isCycleStem_def {W : Type*} (G : SimpleGraph W) (x w : W) :
    IsCycleStem G x w =
      (w ∈ cycleSet G ∧ ∃ p : G.Walk x w, ∀ z ∈ p.support, z ∈ cycleSet G → z = w) := by rfl

@[simp, grind =]
theorem isCycleStem_iff {W : Type*} {G : SimpleGraph W} {x w : W} :
    IsCycleStem G x w ↔
      w ∈ cycleSet G ∧ ∃ p : G.Walk x w, ∀ z ∈ p.support, z ∈ cycleSet G → z = w := by rfl

private lemma exists_isCycleStem_of_walk {W : Type*} {G : SimpleGraph W} {u₀ : W}
    (hu₀ : u₀ ∈ cycleSet G) : ∀ {x : W}, G.Walk x u₀ → ∃ w : W, IsCycleStem G x w
  | _, .nil => ⟨u₀, hu₀, .nil, fun _ hz _ ↦ List.mem_singleton.mp hz⟩
  | a, .cons hadj q => by
    by_cases ha : a ∈ cycleSet G
    · exact ⟨a, ha, .nil, fun _ hz _ ↦ List.mem_singleton.mp hz⟩
    · obtain ⟨w, hw, p, hp⟩ := exists_isCycleStem_of_walk hu₀ q
      exact ⟨w, hw, .cons hadj p, fun z hz hzc ↦
        (List.mem_cons.mp hz).elim (fun h ↦ (ha (h ▸ hzc)).elim) fun h ↦ hp z h hzc⟩

theorem exists_isCycleStem_of_isUnicyclic {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (x : W) : ∃ w : W, IsCycleStem G x w := by
  obtain ⟨u₀, c₀, hc₀⟩ := exists_isCycle_of_isUnicyclic hG
  obtain ⟨q⟩ := (isUnicyclic_iff.mp hG).1.preconnected x u₀
  exact exists_isCycleStem_of_walk ⟨c₀, hc₀⟩ q

theorem isCycleStem_unique_of_isUnicyclic {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x w₁ w₂ : W}
    (h₁ : IsCycleStem G x w₁) (h₂ : IsCycleStem G x w₂) : w₁ = w₂ := by
  classical
  obtain ⟨hw₁, p₁, hp₁⟩ := h₁; obtain ⟨hw₂, p₂, hp₂⟩ := h₂
  by_cases hx : x ∈ cycleSet G
  · exact (hp₁ x p₁.start_mem_support hx).symm.trans (hp₂ x p₂.start_mem_support hx)
  · by_contra hne
    let r₁ := p₁.bypass.reverse
    have hr₁_path : r₁.IsPath := (Walk.bypass_isPath p₁).reverse
    cases hr₁ : r₁ with
    | nil => exact hx hw₁
    | @cons _ a _ hadj_w₁a q₁ =>
      have hw₁_not_q₁ : w₁ ∉ q₁.support :=
        (List.nodup_cons.mp (Walk.support_cons _ _ ▸ hr₁ ▸ hr₁_path.support_nodup)).1
      have ha_bp₁ : a ∈ p₁.bypass.support := by
        have : a ∈ r₁.support := by simp [hr₁]
        rwa [Walk.support_reverse, List.mem_reverse] at this
      have ha_not_cyc : a ∉ cycleSet G := fun hac ↦ hw₁_not_q₁
        (hp₁ a (Walk.support_bypass_subset_support p₁ ha_bp₁) hac ▸ q₁.start_mem_support)
      have hbr : G.IsBridge s(w₁, a) :=
        (isBridge_iff_forall_cycle_notMem hadj_w₁a).mpr fun u c hc he ↦
          ha_not_cyc (mem_cycleSet_iff_exists_cycle_mem_support.mpr
            ⟨u, c, hc, Walk.snd_mem_support_of_mem_edges c he⟩)
      obtain ⟨c₁, hc₁⟩ := hw₁
      have hw₂_c₁ : w₂ ∈ c₁.support :=
        (Set.ext_iff.mp (support_eq_cycleSet_of_isUnicyclic hG hc₁) w₂).mpr hw₂
      let pc : G.Walk w₂ w₁ := (c₁.takeUntil w₂ hw₂_c₁).reverse
      let W_alt : G.Walk a w₁ := (q₁.append p₂).append pc
      have hno_edge : ∀ e ∈ W_alt.edges, e ∉ ({s(w₁, a)} : Set (Sym2 W)) := by
        intro e he hmem; rw [Set.mem_singleton_iff] at hmem; subst hmem
        rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at he
        rcases he with (he₁ | he₂) | he₃
        · exact hw₁_not_q₁ (Walk.fst_mem_support_of_mem_edges q₁ he₁)
        · exact hne (hp₂ w₁ (Walk.fst_mem_support_of_mem_edges p₂ he₂) ⟨c₁, hc₁⟩)
        · have ha_pc : a ∈ pc.support := Walk.snd_mem_support_of_mem_edges pc he₃
          rw [Walk.support_reverse, List.mem_reverse] at ha_pc
          exact ha_not_cyc (mem_cycleSet_iff_exists_cycle_mem_support.mpr
            ⟨w₁, c₁, hc₁, Walk.support_takeUntil_subset_support c₁ hw₂_c₁ ha_pc⟩)
      exact isBridge_iff.mp hbr (W_alt.toDeleteEdges {s(w₁, a)} hno_edge).reachable.symm

/-- Canonical root projection of a vertex `x` onto `cycleSet G` (`x` itself if no cycle-stem from
`x` exists). -/
noncomputable def cycRoot {W : Type*} (G : SimpleGraph W) (x : W) : W := by
  classical exact if h : ∃ w : W, IsCycleStem G x w then h.choose else x

theorem cycRoot_def {W : Type*} (G : SimpleGraph W) (x : W) :
    cycRoot G x =
      @dite _ (∃ w : W, IsCycleStem G x w) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ x) := by
  rfl

theorem isCycleStem_cycRoot {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (x : W) : IsCycleStem G x (cycRoot G x) := by
  classical
  rw [cycRoot_def]; split_ifs with hex
  · exact hex.choose_spec
  · exact (hex (exists_isCycleStem_of_isUnicyclic hG x)).elim

theorem cycRoot_eq_iff_isCycleStem {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x w : W} :
    cycRoot G x = w ↔ IsCycleStem G x w :=
  ⟨fun h ↦ h ▸ isCycleStem_cycRoot hG x,
    fun hw ↦ isCycleStem_unique_of_isUnicyclic hG (isCycleStem_cycRoot hG x) hw⟩

theorem cycRoot_mem_cycleSet {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (x : W) : cycRoot G x ∈ cycleSet G :=
  (isCycleStem_cycRoot hG x).1

theorem cycRoot_of_mem_cycleSet {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G) : cycRoot G w = w :=
  (cycRoot_eq_iff_isCycleStem hG).mpr ⟨hw, .nil, fun _ hz _ ↦ List.mem_singleton.mp hz⟩

/-- Any non-cycle edge of a unicyclic graph lies inside a single `cycRoot` fiber. -/
theorem cycRoot_eq_of_adj_not_both_cycleSet {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x y : W} (hadj : G.Adj x y)
    (hnot : ¬ (x ∈ cycleSet G ∧ y ∈ cycleSet G)) : cycRoot G x = cycRoot G y := by
  by_cases hx : x ∈ cycleSet G
  · have hy : y ∉ cycleSet G := fun hy ↦ hnot ⟨hx, hy⟩
    symm; rw [cycRoot_of_mem_cycleSet hG hx, cycRoot_eq_iff_isCycleStem hG]
    exact ⟨hx, Walk.cons hadj.symm .nil, fun z hz hzc ↦
      (List.mem_cons.mp hz).elim (fun h ↦ (hy (h ▸ hzc)).elim) fun hz' ↦ by simpa using hz'⟩
  · obtain ⟨hw, p, hp⟩ := isCycleStem_cycRoot hG y
    exact (cycRoot_eq_iff_isCycleStem hG).mpr ⟨hw, Walk.cons hadj p, fun z hz hzc ↦
      (List.mem_cons.mp hz).elim (fun h ↦ (hx (h ▸ hzc)).elim) fun h ↦ hp z h hzc⟩

/-- The rooted branch fiber `{x : W | cycRoot G x = w}` at `w`. -/
def branchSet {W : Type*} (G : SimpleGraph W) (w : W) : Set W := {x : W | cycRoot G x = w}

theorem branchSet_def {W : Type*} (G : SimpleGraph W) (w : W) :
    branchSet G w = {x : W | cycRoot G x = w} := by rfl

@[simp, grind =]
theorem mem_branchSet_iff {W : Type*} {G : SimpleGraph W} {w x : W} :
    x ∈ branchSet G w ↔ cycRoot G x = w := by rfl

/-- The non-root branch vertices `{x : W | cycRoot G x = w ∧ x ≠ w}` attached to `w`. -/
def branchNonRoot {W : Type*} (G : SimpleGraph W) (w : W) : Set W :=
  {x : W | cycRoot G x = w ∧ x ≠ w}

theorem branchNonRoot_def {W : Type*} (G : SimpleGraph W) (w : W) :
    branchNonRoot G w = {x : W | cycRoot G x = w ∧ x ≠ w} := by rfl

@[simp, grind =]
theorem mem_branchNonRoot_iff {W : Type*} {G : SimpleGraph W} {w x : W} :
    x ∈ branchNonRoot G w ↔ cycRoot G x = w ∧ x ≠ w := by rfl

theorem self_mem_branchSet {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G) :
    w ∈ branchSet G w := cycRoot_of_mem_cycleSet hG hw

theorem branchSet_inter_cycleSet {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G) :
    branchSet G w ∩ cycleSet G = {w} := by
  ext x; simp only [Set.mem_inter_iff, mem_branchSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxw, hxc⟩ ↦ (cycRoot_of_mem_cycleSet hG hxc).symm.trans hxw,
    fun h ↦ h.symm ▸ ⟨cycRoot_of_mem_cycleSet hG hw, hw⟩⟩

theorem not_mem_cycleSet_of_mem_branchNonRoot {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w x : W} (hx : x ∈ branchNonRoot G w) :
    x ∉ cycleSet G := fun hxc ↦ hx.2 ((cycRoot_of_mem_cycleSet hG hxc).symm.trans hx.1)

/-- For every `w ∈ cycleSet G`, `G.induce (branchSet G w)` is a tree. -/
theorem isTree_induce_branchSet {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G) :
    (G.induce (branchSet G w)).IsTree := by
  have hw_mem : w ∈ branchSet G w := self_mem_branchSet hG hw
  have : Nonempty (branchSet G w) := ⟨⟨w, hw_mem⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, fun u c hc ↦ ?_⟩
  · have reach_w : ∀ x : branchSet G w, (G.induce (branchSet G w)).Reachable x ⟨w, hw_mem⟩ := by
      rintro ⟨x, hx⟩
      obtain ⟨_, p, hp⟩ := (cycRoot_eq_iff_isCycleStem hG).mp hx
      have hp_br : ∀ z ∈ p.support, z ∈ branchSet G w := fun z hz ↦ by
        classical
        exact (cycRoot_eq_iff_isCycleStem hG).mpr
          ⟨hw, p.dropUntil z hz, fun u hu ↦ hp u (Walk.support_dropUntil_subset_support p hz hu)⟩
      exact (p.induce (branchSet G w) hp_br).reachable
    exact (reach_w a).trans (reach_w b).symm
  · let cG : G.Walk u.1 u.1 := c.map ⟨Subtype.val, fun h ↦ h⟩
    have hcG : cG.IsCycle := hc.map Subtype.val_injective
    have hsup := support_eq_cycleSet_of_isUnicyclic hG hcG
    obtain ⟨e⟩ := exists_cycleGraph_iso_induce_cycleSet hG
    have hL : 3 ≤ cycleLen G := three_le_cycleLen_of_isUnicyclic hG
    let i₀ := e.symm ⟨w, hw⟩
    let i₁ : Fin (cycleLen G) := ⟨(i₀.1 + 1) % cycleLen G, Nat.mod_lt _ (by omega)⟩
    have hi₁_ne : i₁ ≠ i₀ := fun h ↦ by
      have hv := congrArg Fin.val h; have := i₀.2; dsimp [i₁] at hv
      by_cases hlt : i₀.1 + 1 < cycleLen G
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show i₀.1 + 1 = cycleLen G by omega, Nat.mod_self] at hv; omega
    have hw' : (e i₁).1 ∈ cG.support := (Set.ext_iff.mp hsup (e i₁).1).mpr (e i₁).2
    rw [Walk.support_map] at hw'
    rcases List.mem_map.mp hw' with ⟨z, _, hze⟩
    have h_eq : (e i₁).1 = w := (cycRoot_of_mem_cycleSet hG (e i₁).2).symm.trans (hze ▸ z.2)
    have h_symm : (e i₀).1 = w := Subtype.ext_iff.mp (e.apply_symm_apply ⟨w, hw⟩)
    exact hi₁_ne (e.injective (Subtype.ext (h_eq.trans h_symm.symm)))

private lemma exists_branch_path {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w x y : W} (hw : w ∈ cycleSet G)
    (hx : x ∈ branchSet G w) (hy : y ∈ branchSet G w) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ branchSet G w := by
  obtain ⟨P, hP, -⟩ := (isTree_induce_branchSet hG hw).existsUnique_path ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨P.map ⟨Subtype.val, fun h ↦ h⟩, hP.map Subtype.val_injective, fun z hz ↦ ?_⟩
  rw [Walk.support_map] at hz; rcases List.mem_map.mp hz with ⟨v, _, rfl⟩; exact v.2

/-! ### 2C. Branch Heights, Branch Degree Counts, Path Decomposition, and Card Components -/

/-- Edge lengths of simple paths in `branchSet G w` ending at `w`. -/
def branchPathLengths {W : Type*} (G : SimpleGraph W) (w : W) : Set ℕ :=
  {k : ℕ | ∃ (x : W) (p : G.Walk x w), p.IsPath ∧ (∀ z ∈ p.support, z ∈ branchSet G w) ∧
    p.length = k}

@[simp, grind =]
theorem mem_branchPathLengths_iff {W : Type*} {G : SimpleGraph W} {w : W} {k : ℕ} :
    k ∈ branchPathLengths G w ↔
      ∃ (x : W) (p : G.Walk x w), p.IsPath ∧ (∀ z ∈ p.support, z ∈ branchSet G w) ∧
        p.length = k := by rfl

private lemma branchPathLengths_bddAbove {W : Type*} [Finite W] (G : SimpleGraph W) (w : W) :
    BddAbove (branchPathLengths G w) := by
  have := Fintype.ofFinite W
  refine ⟨Fintype.card W, ?_⟩; rintro k ⟨_, p, hp, -, rfl⟩; exact Nat.le_of_lt hp.length_lt

/-- Maximum edge length of a simple path in `branchSet G w` ending at `w`. -/
noncomputable def branchHeight {W : Type*} (G : SimpleGraph W) (w : W) : ℕ :=
  sSup (branchPathLengths G w)

theorem branchHeight_def {W : Type*} (G : SimpleGraph W) (w : W) :
    branchHeight G w = sSup (branchPathLengths G w) := by rfl

theorem length_le_branchHeight_of_isPath {W : Type*} [Finite W] {G : SimpleGraph W}
    {x w : W} {p : G.Walk x w} (hp : p.IsPath) (hbr : ∀ z ∈ p.support, z ∈ branchSet G w) :
    p.length ≤ branchHeight G w :=
  le_csSup (branchPathLengths_bddAbove G w) ⟨x, p, hp, hbr, rfl⟩

theorem exists_isPath_length_eq_branchHeight {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G) :
    ∃ (x : W) (p : G.Walk x w), p.IsPath ∧ (∀ z ∈ p.support, z ∈ branchSet G w) ∧
      p.length = branchHeight G w := by
  have hne : (branchPathLengths G w).Nonempty := ⟨0, w, .nil, Walk.IsPath.nil,
    fun _ hz ↦ (List.mem_singleton.mp hz).symm ▸ self_mem_branchSet hG hw, rfl⟩
  exact Nat.sSup_mem hne (branchPathLengths_bddAbove G w)

/-- Number of non-root branch vertices in `branchNonRoot G w` of degree at least `2` in `G`. -/
noncomputable def branchDeg2At {W : Type*} [Fintype W] (G : SimpleGraph W) (w : W) : ℕ := by
  classical exact (Finset.univ.filter fun x : W ↦ x ∈ branchNonRoot G w ∧ 2 ≤ G.degree x).card

theorem branchDeg2At_def {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (w : W) [DecidablePred (· ∈ branchNonRoot G w)] :
    branchDeg2At G w =
      (Finset.univ.filter fun x : W ↦ x ∈ branchNonRoot G w ∧ 2 ≤ G.degree x).card := by
  unfold branchDeg2At; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; congr!

/-- Total number of vertices outside `cycleSet G` of degree at least `2` in `G`. -/
noncomputable def branchDeg2Count {W : Type*} [Fintype W] (G : SimpleGraph W) : ℕ := by
  classical exact (Finset.univ.filter fun x : W ↦ x ∉ cycleSet G ∧ 2 ≤ G.degree x).card

theorem branchDeg2Count_def {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    [DecidablePred (· ∈ cycleSet G)] :
    branchDeg2Count G =
      (Finset.univ.filter fun x : W ↦ x ∉ cycleSet G ∧ 2 ≤ G.degree x).card := by
  unfold branchDeg2Count; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; congr!

theorem sum_branchDeg2At_eq_branchDeg2Count {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) :
    ∑ i : Fin (cycleLen G), branchDeg2At G (cycIso i).1 = branchDeg2Count G := by
  classical
  let F : Fin (cycleLen G) → Finset W := fun i ↦
    Finset.univ.filter fun x : W ↦ x ∈ branchNonRoot G (cycIso i).1 ∧ 2 ≤ G.degree x
  simp_rw [show ∀ i, branchDeg2At G (cycIso i).1 = (F i).card from fun _ ↦ branchDeg2At_def G _]
  rw [← Finset.card_biUnion, branchDeg2Count_def G]
  · congr 1; ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, F,
      mem_branchNonRoot_iff]
    refine ⟨fun ⟨_, ⟨hcr, hne⟩, hd⟩ ↦
      ⟨not_mem_cycleSet_of_mem_branchNonRoot hG ⟨hcr, hne⟩, hd⟩, fun ⟨hxnc, hd⟩ ↦ ?_⟩
    let i := cycIso.symm ⟨cycRoot G x, cycRoot_mem_cycleSet hG x⟩
    have hi : (cycIso i).1 = cycRoot G x := congrArg Subtype.val (cycIso.apply_symm_apply _)
    exact ⟨i, ⟨hi.symm, fun h ↦ hxnc (h ▸ hi ▸ cycRoot_mem_cycleSet hG x)⟩, hd⟩
  · intro i _ j _ hij; change Disjoint (F i) (F j); rw [Finset.disjoint_left]; intro x hxi hxj
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_branchNonRoot_iff] at hxi hxj
    exact hij (cycIso.injective (Subtype.ext (hxi.1.1.symm.trans hxj.1.1)))

private lemma two_le_degree_of_internal_isPath {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] :
    ∀ {x y : W} {p : G.Walk x y}, p.IsPath → ∀ {z : W}, z ∈ p.support → z ≠ x → z ≠ y →
      2 ≤ G.degree z
  | _, _, .nil, _, _, hz, hzx, _ => (hzx (List.mem_singleton.mp hz)).elim
  | a, _, @Walk.cons _ _ _ b _ hadj q, hp, z, hz, hza, hzy => by
    classical
    have hq : q.IsPath := hp.of_cons
    have ha_not : a ∉ q.support :=
      (List.nodup_cons.mp (Walk.support_cons _ _ ▸ hp.support_nodup)).1
    have hzq : z ∈ q.support := (List.mem_cons.mp hz).resolve_left hza
    by_cases hzb : z = b
    · subst hzb
      cases hq_cons : q with
      | nil => exact (hzy rfl).elim
      | @cons _ c _ hadj₂ _ =>
        have hac : a ≠ c := fun h ↦ ha_not (by simp [hq_cons, h])
        have hsub : ({a, c} : Finset W) ⊆ G.neighborFinset z := by
          intro u hu; rw [mem_neighborFinset]
          exact (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ hadj.symm)
            fun hu' ↦ Finset.mem_singleton.mp hu' ▸ hadj₂
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_pair hac, card_neighborFinset_eq_degree] at hle
    · exact two_le_degree_of_internal_isPath hq hzq hzb hzy

/-- Every branch of height `h` contains at least `h - 1` non-root vertices of degree `≥ 2`. -/
theorem branchHeight_le_branchDeg2At_add_one {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G) :
    branchHeight G w ≤ branchDeg2At G w + 1 := by
  classical
  obtain ⟨x, p, hp, hbr, hlen⟩ := exists_isPath_length_eq_branchHeight hG hw
  rw [← hlen, branchDeg2At_def G w]
  let S := (p.support.toFinset.erase x).erase w
  have hsub : S ⊆ Finset.univ.filter fun z : W ↦ z ∈ branchNonRoot G w ∧ 2 ≤ G.degree z := by
    intro z hz
    obtain ⟨hzw, hzx, hzm⟩ : z ≠ w ∧ z ≠ x ∧ z ∈ p.support := by simpa [S] using hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨hbr z hzm, hzw⟩, two_le_degree_of_internal_isPath hp hzm hzx hzw⟩
  have hcard_le := Finset.card_le_card hsub
  have hc1 := Finset.pred_card_le_card_erase (s := p.support.toFinset) (a := x)
  have hc2 := Finset.pred_card_le_card_erase (s := p.support.toFinset.erase x) (a := w)
  have hsup_card : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  dsimp [S] at hcard_le; omega

/-- Every simple path inside `branchSet G w` has edge length at most `branchDeg2At G w + 2`. -/
theorem length_le_branchDeg2At_add_two_of_isPath_branchSet {W : Type*} [Fintype W]
    {G : SimpleGraph W} {w x y : W} {p : G.Walk x y}
    (hp : p.IsPath) (hbr : ∀ z ∈ p.support, z ∈ branchSet G w) :
    p.length ≤ branchDeg2At G w + 2 := by
  classical
  rw [branchDeg2At_def G w]
  let S := ((p.support.toFinset.erase x).erase y).erase w
  have hsub : S ⊆ Finset.univ.filter fun z : W ↦ z ∈ branchNonRoot G w ∧ 2 ≤ G.degree z := by
    intro z hz
    obtain ⟨hzw, hzy, hzx, hzm⟩ : z ≠ w ∧ z ≠ y ∧ z ≠ x ∧ z ∈ p.support := by simpa [S] using hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨hbr z hzm, hzw⟩, two_le_degree_of_internal_isPath hp hzm hzx hzy⟩
  have hcard_le := Finset.card_le_card hsub
  have hc1 := Finset.pred_card_le_card_erase (s := p.support.toFinset) (a := x)
  have hc2 := Finset.pred_card_le_card_erase (s := p.support.toFinset.erase x) (a := y)
  have hc3 := Finset.pred_card_le_card_erase (s := (p.support.toFinset.erase x).erase y) (a := w)
  have hsup_card : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  dsimp [S] at hcard_le; omega

/-- When `branchDeg2At G w = 0`, every vertex `z ∈ branchNonRoot G w` is a degree-`1` leaf of `G`
adjacent to `w`, hence isolated in `G.deleteVertex w`. -/
theorem adj_and_degree_eq_one_of_branchDeg2At_eq_zero {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w z : W}
    (hw : w ∈ cycleSet G) (hk0 : branchDeg2At G w = 0) (hz : z ∈ branchNonRoot G w) :
    G.Adj w z ∧ G.degree z = 1 ∧
      ∀ y : {u : W // u ≠ w},
        ¬ (G.deleteVertex w).Adj ⟨z, (mem_branchNonRoot_iff.mp hz).2⟩ y := by
  classical
  obtain ⟨hz_br, hzw⟩ := mem_branchNonRoot_iff.mp hz
  obtain ⟨p, hp, hp_br⟩ := exists_branch_path hG hw hz_br (self_mem_branchSet hG hw)
  have hlen_le : p.length ≤ 1 := by
    have hle := (length_le_branchHeight_of_isPath hp hp_br).trans
      (branchHeight_le_branchDeg2At_add_one hG hw)
    omega
  have hadj_wz : G.Adj w z := by
    cases hp_cons : p with
    | nil => exact (hzw rfl).elim
    | @cons _ _ _ hadj q =>
      have hp_len : p.length = q.length + 1 := by rw [hp_cons]; rfl
      cases q with
      | nil => exact hadj.symm
      | cons _ _ => simp at hp_len; omega
  have hdeg_lt : ¬ (2 ≤ G.degree z) := fun hd2 ↦ by
    have h0 := hk0; rw [branchDeg2At_def G w] at h0
    have hne_f : (Finset.univ.filter fun x : W ↦ x ∈ branchNonRoot G w ∧ 2 ≤ G.degree x).Nonempty :=
      ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hd2⟩⟩
    have := Finset.card_pos.mpr hne_f; omega
  have hdeg_pos : 1 ≤ G.degree z := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, by rw [mem_neighborFinset]; exact hadj_wz.symm⟩
  refine ⟨hadj_wz, by omega, fun y hadj_y ↦ hdeg_lt ?_⟩
  have hsub : ({w, y.1} : Finset W) ⊆ G.neighborFinset z := by
    intro u hu; rw [mem_neighborFinset]
    exact (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ hadj_wz.symm)
      fun hu' ↦ Finset.mem_singleton.mp hu' ▸ hadj_y
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_pair y.2.symm, card_neighborFinset_eq_degree] at hle

private lemma length_le_branchHeight_of_induce_isPath {W : Type*} [Finite W] {G : SimpleGraph W}
    {w : W} {hw : w ∈ branchSet G w} {u : branchSet G w}
    (Q : (G.induce (branchSet G w)).Walk u ⟨w, hw⟩) (hQ : Q.IsPath) :
    Q.length ≤ branchHeight G w := by
  let qG : G.Walk u.1 w := Q.map ⟨Subtype.val, fun h ↦ h⟩
  have hle := length_le_branchHeight_of_isPath (p := qG) (hQ.map Subtype.val_injective)
    fun z hz ↦ by
      rw [Walk.support_map] at hz; rcases List.mem_map.mp hz with ⟨v, _, rfl⟩; exact v.2
  rwa [Walk.length_map] at hle

/-- Every simple path inside `branchSet G w` has edge length at most `2 * branchHeight G w`. -/
theorem length_le_two_mul_branchHeight_of_isPath_branchSet {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w x y : W}
    (hw : w ∈ cycleSet G) {p : G.Walk x y} (hp : p.IsPath)
    (hbr : ∀ z ∈ p.support, z ∈ branchSet G w) : p.length ≤ 2 * branchHeight G w := by
  classical
  have hB := isTree_induce_branchSet hG hw
  let r : branchSet G w := ⟨w, self_mem_branchSet hG hw⟩
  let P := p.induce (branchSet G w) hbr
  obtain ⟨Px, hPx, -⟩ := hB.existsUnique_path ⟨x, hbr x p.start_mem_support⟩ r
  obtain ⟨Py, hPy, -⟩ := hB.existsUnique_path ⟨y, hbr y p.end_mem_support⟩ r
  have hP_eq : P = (Px.append Py.reverse).bypass :=
    (hB.existsUnique_path _ _).unique (walk_induce_isPath hp hbr) (Walk.bypass_isPath _)
  have hlen : P.length ≤ Px.length + Py.length := by
    rw [hP_eq]; exact (Walk.length_bypass_le_length _).trans (by simp)
  have := length_le_branchHeight_of_induce_isPath Px hPx
  have := length_le_branchHeight_of_induce_isPath Py hPy
  dsimp only [P] at hlen; rw [walk_induce_length] at hlen; omega

/-- Every simple path inside `branchNonRoot G w` has edge length at most
`2 * (branchHeight G w - 1)`. -/
theorem length_le_two_mul_branchHeight_sub_one_of_isPath_branchNonRoot {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w x y : W}
    (hw : w ∈ cycleSet G) {p : G.Walk x y} (hp : p.IsPath)
    (hbr : ∀ z ∈ p.support, z ∈ branchNonRoot G w) :
    p.length ≤ 2 * (branchHeight G w - 1) := by
  classical
  have hB := isTree_induce_branchSet hG hw
  let r : branchSet G w := ⟨w, self_mem_branchSet hG hw⟩
  have hbr' : ∀ z ∈ p.support, z ∈ branchSet G w :=
    fun z hz ↦ (mem_branchNonRoot_iff.mp (hbr z hz)).1
  let P := p.induce (branchSet G w) hbr'
  have hP : P.IsPath := walk_induce_isPath hp hbr'
  have hr_not_P : r ∉ P.support := fun hr ↦
    (hbr w (walk_induce_support_map p hbr' ▸ List.mem_map_of_mem hr)).2 rfl
  obtain ⟨Px, hPx, -⟩ := hB.existsUnique_path ⟨x, hbr' x p.start_mem_support⟩ r
  obtain ⟨Py, hPy, -⟩ := hB.existsUnique_path ⟨y, hbr' y p.end_mem_support⟩ r
  have hPx_len := length_le_branchHeight_of_induce_isPath Px hPx
  have hPy_len := length_le_branchHeight_of_induce_isPath Py hPy
  have split_first : ∀ {b : branchSet G w} (R : (G.induce (branchSet G w)).Walk r b),
      b ≠ r → ∃ (z : branchSet G w) (hadj : (G.induce (branchSet G w)).Adj r z)
        (Q : (G.induce (branchSet G w)).Walk z b), R = .cons hadj Q := fun R hne ↦ by
    cases R with
    | nil => exact (hne rfl).elim
    | cons hadj Q => exact ⟨_, hadj, Q, rfl⟩
  obtain ⟨zx, hadj_x, Qx, hc_x⟩ := split_first Px.reverse
    fun h ↦ (hbr x p.start_mem_support).2 (congrArg Subtype.val h)
  obtain ⟨zy, hadj_y, Qy, hc_y⟩ := split_first Py.reverse
    fun h ↦ (hbr y p.end_mem_support).2 (congrArg Subtype.val h)
  have hPx_rev : (Walk.cons hadj_x Qx).IsPath := hc_x ▸ hPx.reverse
  have hPy_rev : (Walk.cons hadj_y Qy).IsPath := hc_y ▸ hPy.reverse
  have hr_not_Qx : r ∉ Qx.support :=
    (List.nodup_cons.mp (Walk.support_cons _ _ ▸ hPx_rev.support_nodup)).1
  let Q' := (Qx.append P).bypass
  have hr_not_Q' : r ∉ Q'.support := fun hm ↦ by
    have hs := Walk.support_bypass_subset_support _ hm
    rw [Walk.support_append, List.mem_append] at hs
    exact hs.elim hr_not_Qx fun h₂ ↦ hr_not_P (List.mem_of_mem_tail h₂)
  have hcons_path : (Walk.cons hadj_x Q').IsPath := by
    rw [Walk.cons_isPath_iff]; exact ⟨Walk.bypass_isPath _, hr_not_Q'⟩
  have hzz : zx = zy := by
    have hv := congrArg (fun w ↦ w.getVert 1)
      ((hB.existsUnique_path r _).unique hcons_path hPy_rev)
    simpa using hv
  subst hzz
  have hQx_len : Qx.length + 1 = Px.length := by simpa using (congrArg Walk.length hc_x).symm
  have hQy_len : Qy.length + 1 = Py.length := by simpa using (congrArg Walk.length hc_y).symm
  have hP_eq : P = (Qx.reverse.append Qy).bypass :=
    (hB.existsUnique_path _ _).unique hP (Walk.bypass_isPath _)
  have hlen : P.length ≤ Qx.length + Qy.length := by
    rw [hP_eq]; exact (Walk.length_bypass_le_length _).trans (by simp)
  dsimp only [P] at hlen; rw [walk_induce_length] at hlen; omega

/-- Cyclic vertex indexing `k ↦ (cycIso (k mod L)).1` along `cycleSet G`. -/
noncomputable def cycVertNat {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) (k : ℕ) : W :=
  (cycIso ⟨k % cycleLen G,
    Nat.mod_lt k (Nat.lt_of_lt_of_le (by decide) (three_le_cycleLen_of_isUnicyclic hG))⟩).1

theorem cycVertNat_fin {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (i : Fin (cycleLen G)) : cycVertNat hG cycIso i.1 = (cycIso i).1 := by
  dsimp [cycVertNat]; congr 2; ext; exact Nat.mod_eq_of_lt i.2

theorem cycVertNat_mem_cycleSet {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) (k : ℕ) :
    cycVertNat hG cycIso k ∈ cycleSet G := (cycIso _).2

private lemma cycVertNat_adj_succ {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) (k : ℕ) :
    G.Adj (cycVertNat hG cycIso k) (cycVertNat hG cycIso (k + 1)) := by
  have hL : 3 ≤ cycleLen G := three_le_cycleLen_of_isUnicyclic hG
  have : NeZero (cycleLen G) := ⟨by omega⟩
  have h1 : (1 : Fin (cycleLen G)).1 = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  let ik : Fin (cycleLen G) := ⟨k % cycleLen G, Nat.mod_lt k (by omega)⟩
  have hik_succ : ik + 1 = ⟨(k + 1) % cycleLen G, Nat.mod_lt _ (by omega)⟩ := by
    ext; rw [Fin.val_add, h1]; dsimp [ik]; rw [Nat.mod_add_mod]
  have hadj_c := TauCeti.cycleGraph_adj_add_one hL ik
  rw [hik_succ] at hadj_c; exact cycIso.map_adj_iff.mpr hadj_c

private noncomputable def cycleWalkNat {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (a : ℕ) : ∀ d : ℕ, G.Walk (cycVertNat hG cycIso a) (cycVertNat hG cycIso (a + d))
  | 0 => .nil
  | d + 1 => (cycleWalkNat hG cycIso a d).concat (cycVertNat_adj_succ hG cycIso (a + d))

private lemma cycleWalkNat_length {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) (a d : ℕ) :
    (cycleWalkNat hG cycIso a d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [cycleWalkNat, ih]

private lemma cycleWalkNat_support {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) (a d : ℕ) :
    (cycleWalkNat hG cycIso a d).support =
      (List.range (d + 1)).map fun t ↦ cycVertNat hG cycIso (a + t) := by
  induction d with
  | zero => simp [cycleWalkNat]
  | succ d ih => simp [cycleWalkNat, Walk.support_concat, ih, List.range_succ, Nat.add_assoc]

private lemma cycleWalkNat_isPath {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (a : ℕ) {d : ℕ} (hd : d < cycleLen G) : (cycleWalkNat hG cycIso a d).IsPath := by
  have hL : 3 ≤ cycleLen G := three_le_cycleLen_of_isUnicyclic hG
  have : NeZero (cycleLen G) := ⟨by omega⟩
  rw [Walk.isPath_def, cycleWalkNat_support, List.nodup_map_iff_inj_on List.nodup_range]
  intro t₁ ht₁ t₂ ht₂ heq
  rw [List.mem_range] at ht₁ ht₂
  have hmod : (a + t₁) % cycleLen G = (a + t₂) % cycleLen G :=
    congrArg Fin.val (cycIso.injective (Subtype.ext heq))
  let fa : Fin (cycleLen G) := ⟨a % cycleLen G, Nat.mod_lt a (by omega)⟩
  have hf : fa + ⟨t₁, by omega⟩ = fa + ⟨t₂, by omega⟩ := by
    ext; simp only [Fin.val_add, fa]; rw [Nat.mod_add_mod, Nat.mod_add_mod, hmod]
  exact congrArg Fin.val (add_left_cancel hf)

/-- Gluing a simple path in `branchSet G (u a)` ending at `u a` with a cycle walk of length
`d < cycleLen G` produces a simple path in `G` of length `p.length + d`. -/
theorem exists_path_branch_append_cycleWalk {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (a : ℕ) {d : ℕ} (hd : d < cycleLen G) {x : W} {p : G.Walk x (cycVertNat hG cycIso a)}
    (hp : p.IsPath) (hbr : ∀ z ∈ p.support, z ∈ branchSet G (cycVertNat hG cycIso a)) :
    ∃ q : G.Walk x (cycVertNat hG cycIso (a + d)),
      q.IsPath ∧ q.length = p.length + d ∧
      ∀ z, z ∈ q.support ↔ z ∈ p.support ∨ ∃ t ≤ d, z = cycVertNat hG cycIso (a + t) := by
  let arc := cycleWalkNat hG cycIso a d
  have harc_path : arc.IsPath := cycleWalkNat_isPath hG cycIso a hd
  have htail : arc.support.tail =
      (List.range d).map fun s ↦ cycVertNat hG cycIso (a + (s + 1)) := by
    rw [cycleWalkNat_support, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rfl
  refine ⟨p.append arc, ?_, by simp [arc, cycleWalkNat_length], fun z ↦ ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hp.support_nodup, harc_path.support_nodup.tail, fun z hz₁ y hz₂ hzy ↦ ?_⟩
    subst hzy
    obtain ⟨hz_arc, hza⟩ := mem_support_and_ne_of_mem_tail harc_path hz₂
    rw [cycleWalkNat_support, List.mem_map] at hz_arc
    rcases hz_arc with ⟨t, _, rfl⟩
    exact hza ((cycRoot_of_mem_cycleSet hG (cycVertNat_mem_cycleSet hG cycIso _)).symm.trans
      (hbr _ hz₁))
  · rw [Walk.support_append, List.mem_append, htail, List.mem_map]
    refine ⟨fun hz ↦ hz.elim Or.inl fun ⟨s, hs, hzs⟩ ↦
      Or.inr ⟨s + 1, by rw [List.mem_range] at hs; omega, hzs.symm⟩, ?_⟩
    rintro (hzp | ⟨t, ht, rfl⟩)
    · exact Or.inl hzp
    · by_cases ht0 : t = 0
      · subst ht0; simp only [Nat.add_zero]; exact Or.inl p.end_mem_support
      · exact Or.inr ⟨t - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩

/-- Removing `branchSet G w` (for `w ∈ cycleSet G`) from a unicyclic graph `G` leaves a tree. -/
theorem isTree_induce_cycRoot_ne {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G) :
    (G.induce {z : W | cycRoot G z ≠ w}).IsTree := by
  classical
  obtain ⟨cycIso, h0⟩ := exists_cycleGraph_iso_induce_cycleSet_at hG hw
  have hL : 3 ≤ cycleLen G := three_le_cycleLen_of_isUnicyclic hG
  let M : Set W := {z : W | cycRoot G z ≠ w}
  have hu_ne : ∀ k : ℕ, 1 ≤ k → k < cycleLen G → cycVertNat hG cycIso k ∈ M := by
    intro k hk1 hkL heq
    rw [cycRoot_of_mem_cycleSet hG (cycVertNat_mem_cycleSet hG cycIso k)] at heq
    have h0' : cycVertNat hG cycIso 0 = w := (cycVertNat_fin hG cycIso ⟨0, by omega⟩).trans h0
    have hv := congrArg Fin.val (cycIso.injective (Subtype.ext (heq.trans h0'.symm)))
    dsimp at hv; rw [Nat.mod_eq_of_lt hkL] at hv; omega
  let m₁ : M := ⟨cycVertNat hG cycIso 1, hu_ne 1 (by omega) (by omega)⟩
  have : Nonempty M := ⟨m₁⟩
  refine ⟨⟨fun a b ↦ ?_⟩, fun u c hc ↦ ?_⟩
  · have reach_m₁ : ∀ x : M, (G.induce M).Reachable m₁ x := by
      rintro ⟨x, hx⟩
      let ix := cycIso.symm ⟨cycRoot G x, cycRoot_mem_cycleSet hG x⟩
      have hix_val : (cycIso ix).1 = cycRoot G x :=
        congrArg Subtype.val (cycIso.apply_symm_apply _)
      have hix_ne0 : ix.1 ≠ 0 := fun h0v ↦
        hx (hix_val.symm.trans ((Fin.ext h0v : ix = ⟨0, by omega⟩) ▸ h0))
      have hix_M : (cycIso ix).1 ∈ M := by
        change cycRoot G (cycIso ix).1 ≠ w
        rw [cycRoot_of_mem_cycleSet hG (cycIso ix).2, hix_val]; exact hx
      have hend : 1 + (ix.1 - 1) = ix.1 := by have := ix.2; omega
      let arc := (cycleWalkNat hG cycIso 1 (ix.1 - 1)).copy rfl (by rw [hend, cycVertNat_fin])
      have harc_M : ∀ z ∈ arc.support, z ∈ M := fun z hz ↦ by
        rw [Walk.support_copy, cycleWalkNat_support, List.mem_map] at hz
        rcases hz with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
        exact hu_ne (1 + t) (by omega) (by have := ix.2; omega)
      obtain ⟨pb, -, hpb_br⟩ := exists_branch_path hG (cycRoot_mem_cycleSet hG x)
        (by rw [mem_branchSet_iff, cycRoot_of_mem_cycleSet hG (cycIso ix).2, hix_val])
        (mem_branchSet_iff.mpr rfl : x ∈ branchSet G (cycRoot G x))
      have hpb_M : ∀ z ∈ pb.support, z ∈ M := fun z hz hzw ↦ hx ((hpb_br z hz).symm.trans hzw)
      exact (arc.induce M harc_M).reachable.trans (pb.induce M hpb_M).reachable
    exact (reach_m₁ a).symm.trans (reach_m₁ b)
  · let cG : G.Walk u.1 u.1 := c.map ⟨Subtype.val, fun h ↦ h⟩
    have hcG : cG.IsCycle := hc.map Subtype.val_injective
    have hw_in : w ∈ cG.support :=
      (Set.ext_iff.mp (support_eq_cycleSet_of_isUnicyclic hG hcG) w).mpr hw
    rw [Walk.support_map] at hw_in
    rcases List.mem_map.mp hw_in with ⟨v, _, hvw⟩
    exact v.2 (by
      rw [show v.1 = w from hvw]
      exact cycRoot_of_mem_cycleSet hG hw)

/-- If `q` is a walk avoiding `w`, then `cycRoot G` agrees on endpoints modulo `= w`. -/
theorem cycRoot_eq_iff_of_walk_avoid {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} :
    ∀ {u v : W} (q : G.Walk u v), w ∉ q.support → (cycRoot G u = w ↔ cycRoot G v = w)
  | _, _, .nil, _ => Iff.rfl
  | c, _, @Walk.cons _ _ _ d _ hadj q', hq => by
    have hc_ne : c ≠ w := fun h ↦ hq (by simp [h])
    have hd_ne : d ≠ w := fun h ↦ hq (List.mem_cons_of_mem _ (h ▸ q'.start_mem_support))
    have hcd : cycRoot G c = w ↔ cycRoot G d = w :=
      ⟨fun hcr ↦ (cycRoot_eq_of_adj_not_both_cycleSet hG hadj
        fun h ↦ not_mem_cycleSet_of_mem_branchNonRoot hG ⟨hcr, hc_ne⟩ h.1).symm.trans hcr,
       fun hcr ↦ (cycRoot_eq_of_adj_not_both_cycleSet hG hadj
        fun h ↦ not_mem_cycleSet_of_mem_branchNonRoot hG ⟨hcr, hd_ne⟩ h.2).trans hcr⟩
    exact hcd.trans (cycRoot_eq_iff_of_walk_avoid hG q' fun hm ↦ hq (List.mem_cons_of_mem _ hm))

/-- Helper path-existence inside `branchSet G w`, re-exported for `CycleLengthBounds`. -/
theorem exists_branchSet_path {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w x y : W} (hw : w ∈ cycleSet G)
    (hx : x ∈ branchSet G w) (hy : y ∈ branchSet G w) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ branchSet G w :=
  exists_branch_path hG hw hx hy

/-- Canonical decomposition of any simple path `P` in `G` avoiding `(cycIso 0).1`: either `P`
lies inside a single branch `branchSet G (cycIso i).1`, or `P` decomposes into a branch path at
`a`, the cycle arc `a ... b` (`1 ≤ a < b < cycleLen G`), and a branch path at `b`. -/
theorem unicyclic_path_decomp_avoiding {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    {x y : W} {P : G.Walk x y} (hP : P.IsPath)
    (h0_not : (cycIso ⟨0, Nat.lt_of_lt_of_le (by decide)
      (three_le_cycleLen_of_isUnicyclic hG)⟩).1 ∉ P.support) :
    (∃ i : Fin (cycleLen G), ∀ z ∈ P.support, z ∈ branchSet G (cycIso i).1) ∨
    (∃ a b : Fin (cycleLen G), 1 ≤ a.1 ∧ a.1 < b.1 ∧
      ∃ (u_end v_end : W) (pa : G.Walk u_end (cycIso a).1) (pb : G.Walk v_end (cycIso b).1),
        pa.IsPath ∧ (∀ z ∈ pa.support, z ∈ branchSet G (cycIso a).1) ∧
        pb.IsPath ∧ (∀ z ∈ pb.support, z ∈ branchSet G (cycIso b).1) ∧
        P.length = pa.length + (b.1 - a.1) + pb.length ∧
        (∀ k : Fin (cycleLen G), (cycIso k).1 ∈ P.support ↔ a.1 ≤ k.1 ∧ k.1 ≤ b.1)) := by
  classical
  have hL : 3 ≤ cycleLen G := three_le_cycleLen_of_isUnicyclic hG
  let i₀ : Fin (cycleLen G) := ⟨0, Nat.lt_of_lt_of_le (by decide) hL⟩
  let w₀ : W := (cycIso i₀).1
  by_cases hx₀ : cycRoot G x = w₀
  · exact Or.inl ⟨i₀, fun z hz ↦ (cycRoot_eq_iff_of_walk_avoid hG (P.takeUntil z hz)
      fun hm ↦ h0_not (Walk.support_takeUntil_subset_support P hz hm)).mp hx₀⟩
  · let M : Set W := {z : W | cycRoot G z ≠ w₀}
    have hP_M : ∀ z ∈ P.support, z ∈ M := fun z hz hzw₀ ↦
      hx₀ ((cycRoot_eq_iff_of_walk_avoid hG (P.takeUntil z hz)
        fun hm ↦ h0_not (Walk.support_takeUntil_subset_support P hz hm)).mpr hzw₀)
    have hM_tree : (G.induce M).IsTree := isTree_induce_cycRoot_ne hG (cycIso i₀).2
    let ix := cycIso.symm ⟨cycRoot G x, cycRoot_mem_cycleSet hG x⟩
    let iy := cycIso.symm ⟨cycRoot G y, cycRoot_mem_cycleSet hG y⟩
    have hix_eq : (cycIso ix).1 = cycRoot G x := congrArg Subtype.val (cycIso.apply_symm_apply _)
    have hiy_eq : (cycIso iy).1 = cycRoot G y := congrArg Subtype.val (cycIso.apply_symm_apply _)
    have hix_pos : 1 ≤ ix.1 := by
      by_contra! h0x; exact hx₀ (hix_eq.symm.trans
        (congrArg (fun j ↦ (cycIso j).1) (Fin.ext (by dsimp [i₀]; omega) : ix = i₀)))
    have hiy_pos : 1 ≤ iy.1 := by
      by_contra! h0y; exact (hP_M y P.end_mem_support) (hiy_eq.symm.trans
        (congrArg (fun j ↦ (cycIso j).1) (Fin.ext (by dsimp [i₀]; omega) : iy = i₀)))
    by_cases h_eq : ix = iy
    · refine Or.inl ⟨ix, fun z hz ↦ ?_⟩
      obtain ⟨qG, hqG, hqG_br⟩ := exists_branch_path hG (cycIso ix).2 hix_eq.symm
        (h_eq ▸ hiy_eq).symm
      have hqG_M : ∀ u ∈ qG.support, u ∈ M := fun u hu ↦ by
        change cycRoot G u ≠ w₀; rw [hqG_br u hu, hix_eq]; exact hx₀
      exact hqG_br z (walk_eq_of_isTree_induce hM_tree hP hqG hP_M hqG_M ▸ hz)
    · have build_lt : ∀ {u v : W} (Q : G.Walk u v) (hQ : Q.IsPath)
          (hQM : ∀ z ∈ Q.support, z ∈ M) (a b : Fin (cycleLen G)),
          1 ≤ a.1 → a.1 < b.1 → (cycIso a).1 = cycRoot G u → (cycIso b).1 = cycRoot G v →
          ∃ (pa : G.Walk u (cycIso a).1) (pb : G.Walk v (cycIso b).1),
            pa.IsPath ∧ (∀ z ∈ pa.support, z ∈ branchSet G (cycIso a).1) ∧
            pb.IsPath ∧ (∀ z ∈ pb.support, z ∈ branchSet G (cycIso b).1) ∧
            Q.length = pa.length + (b.1 - a.1) + pb.length ∧
            (∀ k : Fin (cycleLen G), (cycIso k).1 ∈ Q.support ↔ a.1 ≤ k.1 ∧ k.1 ≤ b.1) := by
        intro u v Q hQ hQM a b _ hab ha_eq hb_eq
        obtain ⟨pa, hpa_path, hpa_br⟩ := exists_branch_path hG (cycIso a).2 ha_eq.symm
          (self_mem_branchSet hG (cycIso a).2)
        obtain ⟨pb, hpb_path, hpb_br⟩ := exists_branch_path hG (cycIso b).2 hb_eq.symm
          (self_mem_branchSet hG (cycIso b).2)
        have hua : cycVertNat hG cycIso a.1 = (cycIso a).1 := cycVertNat_fin hG cycIso a
        have hub : cycVertNat hG cycIso (a.1 + (b.1 - a.1)) = (cycIso b).1 := by
          rw [show a.1 + (b.1 - a.1) = b.1 by omega, cycVertNat_fin]
        let pa_c := pa.copy rfl hua.symm
        obtain ⟨q₁, hq₁_path, hq₁_len, hq₁_sup⟩ :=
          exists_path_branch_append_cycleWalk hG cycIso a.1 (d := b.1 - a.1)
            (by have := b.2; omega) (p := pa_c) (by simp [pa_c, hpa_path])
            fun z hz ↦ hua.symm ▸ hpa_br z (Walk.support_copy pa rfl hua.symm ▸ hz)
        let q₁' : G.Walk u (cycIso b).1 := q₁.copy rfl hub
        let R : G.Walk u v := q₁'.append pb.reverse
        have hR_path : R.IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨(by simp [q₁', hq₁_path] : q₁'.IsPath).support_nodup,
            hpb_path.reverse.support_nodup.tail, fun z hz₁ w' hz₂ hzw ↦ ?_⟩
          subst hzw
          obtain ⟨hz_rev, hzb⟩ := mem_support_and_ne_of_mem_tail hpb_path.reverse hz₂
          have hz_bnr : z ∈ branchNonRoot G (cycIso b).1 :=
            ⟨hpb_br z (by rwa [Walk.support_reverse, List.mem_reverse] at hz_rev), hzb⟩
          rw [Walk.support_copy, hq₁_sup, Walk.support_copy] at hz₁
          rcases hz₁ with hzpa | ⟨t, _, rfl⟩
          · have := congrArg Fin.val
              (cycIso.injective (Subtype.ext ((hpa_br z hzpa).symm.trans hz_bnr.1)))
            omega
          · exact not_mem_cycleSet_of_mem_branchNonRoot hG hz_bnr
              (cycVertNat_mem_cycleSet hG cycIso _)
        have hR_M : ∀ z ∈ R.support, z ∈ M := fun z hz ↦ by
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hzq | hzb
          · rw [Walk.support_copy, hq₁_sup, Walk.support_copy] at hzq
            rcases hzq with hzpa | ⟨t, ht, rfl⟩
            · change cycRoot G z ≠ w₀; rw [hpa_br z hzpa, ha_eq]; exact hQM u Q.start_mem_support
            · change cycRoot G _ ≠ w₀
              rw [cycRoot_of_mem_cycleSet hG (cycVertNat_mem_cycleSet hG cycIso _)]
              intro heq; have hv := congrArg Fin.val (cycIso.injective (Subtype.ext heq))
              dsimp [i₀] at hv; rw [Nat.mod_eq_of_lt (by have := b.2; omega)] at hv; omega
          · have hz_pb : z ∈ pb.support := by
              have := List.mem_of_mem_tail hzb; rwa [Walk.support_reverse, List.mem_reverse] at this
            change cycRoot G z ≠ w₀; rw [hpb_br z hz_pb, hb_eq]; exact hQM v Q.end_mem_support
        have hQR := walk_eq_of_isTree_induce hM_tree hQ hR_path hQM hR_M
        refine ⟨pa, pb, hpa_path, hpa_br, hpb_path, hpb_br, ?_, fun k ↦ ?_⟩
        · rw [hQR]; dsimp [R, q₁', pa_c] at hq₁_len ⊢
          rw [Walk.length_append, Walk.length_copy, hq₁_len, Walk.length_copy, Walk.length_reverse]
        · rw [hQR]; dsimp [R, q₁']
          rw [Walk.support_append, List.mem_append, Walk.support_copy, hq₁_sup, Walk.support_copy]
          constructor
          · rintro ((hkpa | ⟨t, ht, hkt⟩) | hkpb)
            · have hk_eq : k = a := cycIso.injective (Subtype.ext
                ((cycRoot_of_mem_cycleSet hG (cycIso k).2).symm.trans (hpa_br _ hkpa)))
              subst hk_eq; exact ⟨le_rfl, Nat.le_of_lt hab⟩
            · have hv := congrArg Fin.val (cycIso.injective (Subtype.ext hkt))
              dsimp at hv; rw [Nat.mod_eq_of_lt (by have := b.2; omega)] at hv; omega
            · have hk_pb : (cycIso k).1 ∈ pb.support := by
                have := List.mem_of_mem_tail hkpb
                rwa [Walk.support_reverse, List.mem_reverse] at this
              have hk_eq : k = b := cycIso.injective (Subtype.ext
                ((cycRoot_of_mem_cycleSet hG (cycIso k).2).symm.trans (hpb_br _ hk_pb)))
              subst hk_eq; exact ⟨Nat.le_of_lt hab, le_rfl⟩
          · rintro ⟨hka, hkb⟩
            exact Or.inl (Or.inr ⟨k.1 - a.1, by omega,
              by rw [show a.1 + (k.1 - a.1) = k.1 by omega, cycVertNat_fin]⟩)
      rcases lt_trichotomy ix.1 iy.1 with hlt | hv_eq | hgt
      · obtain ⟨pa, pb, hpa, hpabr, hpb, hpbbr, hlen, hcyc⟩ :=
          build_lt P hP hP_M ix iy hix_pos hlt hix_eq hiy_eq
        exact Or.inr ⟨ix, iy, hix_pos, hlt, x, y, pa, pb, hpa, hpabr, hpb, hpbbr, hlen, hcyc⟩
      · exact (h_eq (Fin.ext hv_eq)).elim
      · have hPrev_M : ∀ z ∈ P.reverse.support, z ∈ M := fun z hz ↦
          hP_M z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)
        obtain ⟨pa, pb, hpa, hpabr, hpb, hpbbr, hlen, hcyc⟩ :=
          build_lt P.reverse hP.reverse hPrev_M iy ix hiy_pos hgt hiy_eq hix_eq
        rw [Walk.length_reverse] at hlen
        exact Or.inr ⟨iy, ix, hiy_pos, hgt, y, x, pa, pb, hpa, hpabr, hpb, hpbbr, hlen,
          fun k ↦ by rw [← hcyc k, Walk.support_reverse, List.mem_reverse]⟩

end Papers.arxiv_2311_16665
