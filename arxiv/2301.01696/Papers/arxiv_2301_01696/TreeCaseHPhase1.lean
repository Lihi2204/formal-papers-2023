module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseHCore

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.1 Phase 1: Tree Sector Depth, Even Core Subtree, and Off-Spine Depth Bound

This module provides the structural Phase-1 machinery for Lemma `lem:unique_fracture_caseH`
(`arXiv:2301.01696`, Section 4.1, `main.tex:1138–1209`):
1. `sector_depth_le_of_no_fork_no_longRay`: in any finite tree `G`, if a branch `hG.sector u w`
   off a vertex `u` of degree `≥ 3` contains no fork of `G` and does not start a ray of length
   `> d`, then every vertex in `hG.sector u w` is at distance `≤ d` from `u`.
2. `isTree_of_isAcyclic_and_card_edges`: any finite nonempty acyclic graph with `|E| + 1 = |V|`
   is a tree.
3. `caseH_core_aux`: core-membership, cross-edge, and outside-set (`Out`) facts for a
   `CaseHWitness`, showing all forks and all rays of length `> d` in `T` lie strictly in `Out`.
4. `caseH_rainbow_phase1`: in any rainbow `T`-copy `S`, the induced subgraph `S_even` on even
   vertices is a tree, and every off-spine branch of `S_even` off the unique path `P_even`
   between the left and right cross-targets `a0, aL` has depth `≤ d`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Universal Finite-Tree Lemmas -/

section TreeAux

/-- In any finite tree `G`, if `u` has degree `≥ 3`, `G.Adj u w`, no vertex in `hG.sector u w`
is a fork of `G`, and `w` does not start a ray of length `> d` from `u`, then every vertex
`z ∈ hG.sector u w` satisfies `G.dist u z ≤ d`. -/
theorem sector_depth_le_of_no_fork_no_longRay {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) {u w : V}
    (hadj : G.Adj u w) (hdegu : 3 ≤ G.degree u) {d : ℕ}
    (hnofork : ∀ v ∈ hG.sector u w, ¬IsFork G v)
    (hnolong : ∀ a, d < a → ¬IsRayNbrLen G u w a) :
    ∀ z ∈ hG.sector u w, G.dist u z ≤ d := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hchild_uw : hG.IsChild u u w := ⟨hadj, hG.isAncestor_root u w⟩
  have hdeg_le2 : ∀ v ∈ hG.sector u w, G.degree v ≤ 2 := by
    by_contra hnot
    push Not at hnot
    let S_src : Finset V := Finset.univ.filter fun v => v ∈ hG.sector u w ∧ 3 ≤ G.degree v
    have hne : S_src.Nonempty := by
      rcases hnot with ⟨v, hv_sec, hv_deg⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_sec, hv_deg⟩⟩
    obtain ⟨f, hf_mem, hf_max⟩ := Finset.exists_max_image S_src (G.dist u) hne
    have hf_f := (Finset.mem_filter.mp hf_mem).2
    have hf_sec : f ∈ hG.sector u w := hf_f.1
    have hf_deg : 3 ≤ G.degree f := hf_f.2
    have hf_ne_u : f ≠ u := fun h =>
      hG.notMem_sector_of_isChild hchild_uw (h ▸ hf_sec)
    -- Show `IsFork G f`: every neighbour `y ≠ treeParent u f` starts a ray from `f`.
    have hfork : IsFork G f := by
      refine ⟨hf_deg, ?_⟩
      rw [degnl_eq_card_filter G]
      have hsub : (G.neighborFinset f).filter (fun y => ¬IsRayNbr G f y) ⊆
          {hG.treeParent u f} := by
        intro y hy
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
        rw [Finset.mem_singleton]
        by_contra hne_p
        have hfy : hG.IsChild u f y := by
          rcases (hG.adj_iff_isChild_or_isChild (o := u)).mp hy.1 with hc | hp
          · exact hc
          · exact absurd ((hG.treeParent_eq_iff hf_ne_u).mpr hp).symm hne_p
        have hsec_eq : hG.sector f y = hG.sector u y := sector_eq_sector_of_isChild hG hfy
        have hray_fy : IsRayNbr G f y := by
          rw [isRayNbr_iff_sector hG hf_deg hy.1, hsec_eq]
          intro z hz
          have hz_sec : z ∈ hG.sector u w :=
            hG.isAncestor_trans hf_sec (hG.isAncestor_trans hfy.isAncestor hz)
          have hdist_lt : G.dist u f < G.dist u z := by
            have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp hz
            have h2 := hG.isAncestor_iff_dist_add_dist_eq.mp hfy.isAncestor
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hfy.adj] at h2
            omega
          by_contra hgt
          have hz_in : z ∈ S_src :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_sec, by omega⟩
          have := hf_max z hz_in
          omega
        exact hy.2 hray_fy
      have hmem_p : hG.treeParent u f ∈
          (G.neighborFinset f).filter (fun y => ¬IsRayNbr G f y) := by
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        have hp_child : hG.IsChild u (hG.treeParent u f) f := hG.isChild_treeParent hf_ne_u
        refine ⟨hp_child.adj.symm, ?_⟩
        intro hray_p
        have hu_sec : u ∈ hG.sector f (hG.treeParent u f) := by
          rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
          have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp hp_child.isAncestor
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hp_child.adj] at h1
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hp_child.adj.symm,
            SimpleGraph.dist_comm (u := hG.treeParent u f) (v := u),
            SimpleGraph.dist_comm (u := f) (v := u)]
          omega
        have := ((isRayNbr_iff_sector hG hf_deg hp_child.adj.symm).mp hray_p) u hu_sec
        omega
      have heq_f : (G.neighborFinset f).filter (fun y => ¬IsRayNbr G f y) =
          {hG.treeParent u f} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem_p)
      rw [heq_f, Finset.card_singleton]
    exact hnofork f hf_sec hfork
  have hray_len : IsRayNbrLen G u w (Finset.univ.filter (· ∈ hG.sector u w)).card :=
    (isRayNbrLen_iff_sector hG hdegu hadj _).mpr ⟨hdeg_le2, rfl⟩
  have hcard_le : (Finset.univ.filter (· ∈ hG.sector u w)).card ≤ d := by
    by_contra hgt
    exact hnolong _ (by omega) hray_len
  intro z hz_sec
  set p := hG.uniquePath u z
  have hp_len : p.length = G.dist u z := hG.uniquePath_length_eq_dist u z
  have hp_path : p.IsPath := hG.uniquePath_isPath u z
  have hcp : ∀ {a a' b b' : V} (h1 : a = a') (h2 : b = b') (q : G.Walk a b),
      q.IsPath → (q.copy h1 h2).IsPath := by intros; subst_vars; assumption
  have hprefix_eq : ∀ (i : ℕ) (hi : i ≤ p.length),
      let x : Fin (i + 1) → V := fun t => p.getVert t.1
      let hadj' : ∀ t : Fin i, G.Adj (x t.castSucc) (x t.succ) := fun t =>
        p.adj_getVert_succ (by dsimp only [Fin.val_castSucc]; omega)
      (walkOfPath x hadj').copy
        (by simp [x])
        (rfl : x ⟨i, Nat.lt_succ_self i⟩ = p.getVert i) =
        hG.uniquePath u (p.getVert i) := by
    intro i hi
    refine hG.uniquePath_eq_of_isPath (hcp _ _ _ (walkOfPath_isPath _ (fun a b hab => by
      rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
        SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at hab
      exact Fin.ext (hp_path.support_nodup.getElem_inj_iff.mp hab)) _))
  have hdist_getVert : ∀ i ≤ p.length, G.dist u (p.getVert i) = i := by
    intro i hi
    rw [← hG.uniquePath_length_eq_dist, ← hprefix_eq i hi,
      SimpleGraph.Walk.length_copy, walkOfPath_length]
  have hw_gv1 : p.getVert 1 = w := by
    have hw_mem : w ∈ p.support := hz_sec
    obtain ⟨j, hj_eq, hj_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw_mem
    have hdj := hdist_getVert j hj_le
    rw [hj_eq, SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hdj
    rwa [← hdj] at hj_eq
  -- Inject `Fin p.length` into `Finset.univ.filter (· ∈ hG.sector u w)` via `i ↦ p.getVert (i+1)`.
  have hinj_card : p.length ≤ (Finset.univ.filter (· ∈ hG.sector u w)).card := by
    have hle := Finset.card_le_card_of_injOn
      (s := (Finset.univ : Finset (Fin p.length)))
      (t := Finset.univ.filter (· ∈ hG.sector u w))
      (fun i : Fin p.length => p.getVert (i.1 + 1))
      (fun i _ => by
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def,
          ← hprefix_eq (i.1 + 1) i.2, SimpleGraph.Walk.support_copy, walkOfPath_support,
          List.mem_map]
        exact ⟨⟨1, by omega⟩, List.mem_finRange _, hw_gv1⟩)
      (fun i₁ _ i₂ _ heq => by
        dsimp only at heq
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p i₁.2,
          SimpleGraph.Walk.getVert_eq_support_getElem p i₂.2] at heq
        have := hp_path.support_nodup.getElem_inj_iff.mp heq
        exact Fin.ext (by omega))
    simpa [Finset.card_univ, Fintype.card_fin] using hle
  omega

/-- Any finite nonempty acyclic graph `G` with `|E(G)| + 1 = |V(G)|` is connected, hence a tree. -/
theorem isTree_of_isAcyclic_and_card_edges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) (hV : 1 ≤ Fintype.card V)
    (hcard : G.edgeFinset.card + 1 = Fintype.card V) :
    G.IsTree := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  -- Each connected component `c` induces a tree, so `|E(c)| + 1 = |V(c)|`.
  have hcomp_tree : ∀ c : G.ConnectedComponent, (G.induce c.supp).IsTree := by
    intro c
    obtain ⟨v₀, rfl⟩ := c.exists_rep
    have hconn : (G.induce (G.connectedComponentMk v₀).supp).Connected := by
      have : Nonempty (G.connectedComponentMk v₀).supp := ⟨⟨v₀, rfl⟩⟩
      refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
      have hru : G.Reachable v₀ u := (SimpleGraph.ConnectedComponent.exact
        (by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hu)).symm
      have hrv : G.Reachable v₀ v := (SimpleGraph.ConnectedComponent.exact
        (by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hv)).symm
      obtain ⟨w⟩ := hru.symm.trans hrv
      refine ⟨w.induce (G.connectedComponentMk v₀).supp fun z hz => ?_⟩
      have hrz : G.Reachable u z := ⟨w.takeUntil z hz⟩
      simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using
        SimpleGraph.ConnectedComponent.sound (hru.trans hrz).symm
    have hac : (G.induce (G.connectedComponentMk v₀).supp).IsAcyclic := by
      intro u p hp
      exact hacyc (p.map (SimpleGraph.Embedding.induce _).toHom) (by
        rw [SimpleGraph.Walk.isCycle_def] at hp ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
          exact hp.1.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        · cases p with
          | nil => exact absurd rfl hp.2.1
          | cons _ _ => intro h; cases h
        · rw [SimpleGraph.Walk.support_map]
          cases hsp : p.support with
          | nil => exact absurd hsp (SimpleGraph.Walk.support_ne_nil p)
          | cons a l =>
            rw [hsp] at hp
            simpa using hp.2.2.map Subtype.val_injective)
    exact ⟨hconn, hac⟩
  -- Sum `|E(c)| + 1 = |V(c)|` over all connected components `c`.
  have hsum_V : ∑ c : G.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun p => p.2.1
        invFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := fun ⟨c, ⟨v, hv⟩⟩ => by
          have hc : G.connectedComponentMk v = c := hv
          subst hc; rfl
        right_inv := fun _ => rfl }
  have hsum_E : ∑ c : G.ConnectedComponent, (G.induce c.supp).edgeFinset.card =
      G.edgeFinset.card := by
    let f : G.ConnectedComponent → Finset (Sym2 V) := fun c =>
      (G.induce c.supp).edgeFinset.image (Sym2.map Subtype.val)
    have hf_card : ∀ c, (f c).card = (G.induce c.supp).edgeFinset.card := fun c =>
      Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
    have hf_disj : (↑(Finset.univ : Finset G.ConnectedComponent) : Set _).PairwiseDisjoint f := by
      intro c₁ _ c₂ _ hne
      change Disjoint (f c₁) (f c₂)
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨e₂, _, heq⟩
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hmem : a₁.1 ∈ Sym2.map Subtype.val s(a₂, b₂) := by
            rw [heq]; exact Sym2.mem_mk_left a₁.1 b₁.1
          rcases Sym2.mem_iff.mp hmem with h | h
          · exact hne (a₁.2.symm.trans (h ▸ a₂.2))
          · exact hne (a₁.2.symm.trans (h ▸ b₂.2))
    have hf_union : Finset.univ.biUnion f = G.edgeFinset := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_image,
        SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨c, e', he', heq⟩
          rw [← heq]
          induction e' using Sym2.ind with
          | _ x y => exact he'
        · intro hab
          have hbc : b ∈ (G.connectedComponentMk a).supp :=
            SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hab).symm
          exact ⟨G.connectedComponentMk a, s(⟨a, rfl⟩, ⟨b, hbc⟩), hab, rfl⟩
    rw [← hf_union, Finset.card_biUnion hf_disj]
    exact Finset.sum_congr rfl fun c _ => (hf_card c).symm
  have hsum_eq : G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card V := by
    rw [← hsum_E, ← hsum_V, show Fintype.card G.ConnectedComponent =
      ∑ _ : G.ConnectedComponent, 1 by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (hcomp_tree c).card_edgeFinset
  have hcomp_one : Fintype.card G.ConnectedComponent = 1 := by omega
  have hsub : Subsingleton G.ConnectedComponent :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  refine ⟨⟨fun u v => ?_⟩, hacyc⟩
  exact SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)

end TreeAux

/-! ### 2. Structural Properties of `CaseHWitness` and the Outside Set `Out` -/

section CaseHStructure

/-- The "outside" vertex set `S = V(T₁) ∪ V(T₂)` (`main.tex:1159`) of a `CaseHWitness`: the two
subtrees attached strictly before the first junction `path[i0]` and strictly after the last
junction `path[i0 + L]`. -/
@[expose]
def caseHOut {T : Graph} (hT : T.induced.IsTree) {k d : ℕ} {path juncs : List ℕ}
    {rays : List (List ℕ)} (hw : CaseHWitness T k d path juncs rays)
    (v : {u // u ∈ T.vertices}) : Prop :=
  let N := 2 * k * (2 * k)
  let i0 := juncs.getD 0 0
  let iN := juncs.getD (N - 1) 0
  have hN4 : 4 ≤ N := by have := hw.hk; dsimp only [N]; nlinarith
  have hi0_pos : 0 < i0 := by have := hw.hbounds.1; have := hw.hd; omega
  have hi0_lt : i0 < path.length := by
    have h0N := caseHJPos_strictMono hw.hjunc (by omega : 0 < N - 1) (by omega)
    have hbd := hw.hbounds.2
    simp only [caseHJPos_def] at h0N
    dsimp only [N, i0] at *; omega
  have hiN_lt : iN + 1 < path.length := by have := hw.hbounds.2; dsimp only [N, iN]; omega
  v ∈ hT.sector ⟨path[i0]'hi0_lt, hw.hpath_mem _ (List.getElem_mem _)⟩
      ⟨path[i0 - 1]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩ ∨
    v ∈ hT.sector ⟨path[iN]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩
      ⟨path[iN + 1]'hiN_lt, hw.hpath_mem _ (List.getElem_mem _)⟩

private theorem caseHWitness_ray_out_aux {T : Graph} (hT : T.induced.IsTree) {k d : ℕ}
    {path juncs : List ℕ} {rays : List (List ℕ)}
    (hw : CaseHWitness T k d path juncs rays)
    (hL_eq : caseHCoreLen k juncs = juncs.getD (2 * k * (2 * k) - 1) 0 - juncs.getD 0 0)
    (hi0_pos : 0 < juncs.getD 0 0)
    (h0_lt_N : juncs.getD 0 0 + 2 * d < juncs.getD (2 * k * (2 * k) - 1) 0)
    (hiN_lt : juncs.getD (2 * k * (2 * k) - 1) 0 + 1 < path.length)
    (hpV_uniquePath_dist : ∀ a b (ha : a < path.length) (hb : b < path.length),
      T.induced.dist ⟨path[a]'ha, hw.hpath_mem _ (List.getElem_mem _)⟩
        ⟨path[b]'hb, hw.hpath_mem _ (List.getElem_mem _)⟩ = if a ≤ b then b - a else a - b) :
    have : T.induced.LocallyFinite := by classical infer_instance
    (3 ≤ T.induced.degree
      ⟨path[juncs.getD 0 0]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩) →
    (3 ≤ T.induced.degree
      ⟨path[juncs.getD (2 * k * (2 * k) - 1) 0]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩) →
    (∀ v : {u // u ∈ T.vertices}, ¬caseHOut hT hw v →
      (∃ (p : ℕ) (_ : p ≤ caseHCoreLen k juncs),
        v = ⟨path[juncs.getD 0 0 + p]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩) ∨
      (∃ (p : ℕ) (_ : p ≤ caseHCoreLen k juncs), ∃ w : {u // u ∈ T.vertices},
        T.induced.Adj
          ⟨path[juncs.getD 0 0 + p]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩ w ∧
        w ≠ ⟨path[juncs.getD 0 0 + p - 1]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩ ∧
        w ≠ ⟨path[juncs.getD 0 0 + p + 1]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩ ∧
        v ∈ hT.sector
          ⟨path[juncs.getD 0 0 + p]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩ w ∧
        ∃ a ≤ d, IsRayNbrLen T.induced
          ⟨path[juncs.getD 0 0 + p]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩ w a)) →
    (∀ p (hp : p ≤ caseHCoreLen k juncs),
      ¬IsFork T.induced
        ⟨path[juncs.getD 0 0 + p]'(by omega), hw.hpath_mem _ (List.getElem_mem _)⟩) →
    ∀ u w a, d < a → IsRayNbrLen T.induced u w a →
      caseHOut hT hw u ∧ caseHOut hT hw w ∧ ∀ z ∈ hT.sector u w, caseHOut hT hw z := by
  classical
  intro _ hdeg_i0₀ hdeg_iN₀ hnonOut_cases hspine_not_fork
  let L := caseHCoreLen k juncs
  let i0 := juncs.getD 0 0
  let iN := juncs.getD (2 * k * (2 * k) - 1) 0
  have hd := hw.hd
  have hi0_lt : i0 < path.length := by omega
  have hL_pos : 0 < L := by omega
  let pV : ∀ i (hi : i < path.length), {u // u ∈ T.vertices} := fun i hi =>
    ⟨path[i]'hi, hw.hpath_mem _ (List.getElem_mem _)⟩
  have hdeg_i0 : 3 ≤ T.induced.degree (pV i0 hi0_lt) := hdeg_i0₀
  have hdeg_iN : 3 ≤ T.induced.degree (pV iN (by omega)) := hdeg_iN₀
  have hpV_adj : ∀ i (hi : i + 1 < path.length), T.induced.Adj (pV i (by omega)) (pV (i + 1) hi) :=
    fun i hi => hw.hpath_adj i hi
  have hsrc_of_ray : ∀ {u w a}, IsRayNbrLen T.induced u w a → IsSource T.induced u := by
    intro u w a hr; rcases hr.2 with ⟨_, _, hp, _⟩; exact hp.2.1
  intro u w a hda hray
  have hsrc_u := hsrc_of_ray hray
  have hu_out : caseHOut hT hw u := by
    by_contra hnot
    rcases hnonOut_cases u hnot with ⟨p, hp, rfl⟩ | ⟨p, hp, w₀, huw₀, _, _, hu_sec, b, _, hray₀⟩
    · by_cases hwl : w = pV (i0 + p - 1) (by omega)
      · subst hwl
        by_cases hp0 : p = 0
        · apply hspine_not_fork 0 (Nat.zero_le _)
          have hsrc0 : IsSource T.induced (pV (i0 + 0) (by omega)) := by
            simpa [IsSource_def] using hdeg_i0
          refine ⟨hsrc0, ?_⟩
          rw [degnl_eq_card_filter T.induced]
          have hsub : (T.induced.neighborFinset (pV (i0 + 0) (by omega))).filter
              (fun y => ¬IsRayNbr T.induced (pV (i0 + 0) (by omega)) y) ⊆
              {pV (i0 + 1) (by omega)} := by
            intro y hy
            rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
            rw [Finset.mem_singleton]
            by_contra hne_r
            by_cases hyl : y = pV (i0 - 1) (by omega)
            · apply hy.2; rw [hyl]; subst hp0; exact ⟨a, hray⟩
            · have hhal0 := hw.hhal i0 (by omega) (by omega)
              rw [List.getD_eq_getElem path 0 hi0_lt] at hhal0
              have hdeg3 : 3 ≤ (treeNbrs T (path[i0]'hi0_lt)).length := by
                rw [treeNbrs_length_eq_degree T (pV i0 hi0_lt)]; exact hdeg_i0
              rcases hhal0 with h2 | ⟨_, hoff⟩
              · omega
              · obtain ⟨r, hr_eq, _⟩ := hoff y.1
                  ((mem_treeNbrs_iff T _ _).mpr ⟨y.2, by simpa [pV] using hy.1⟩)
                  (by rw [List.getD_eq_getElem path 0 (by omega)]
                      exact fun h => hyl (Subtype.ext h))
                  (by rw [List.getD_eq_getElem path 0 (by omega)]
                      exact fun h => hne_r (Subtype.ext h))
                have hry := (rayEndLen_eq_some_props hT (pV i0 hi0_lt).2 y.2 hr_eq).1
                exact hy.2 ⟨r.length - 1, by simpa using hry⟩
          have hmem_r : pV (i0 + 1) (by omega) ∈
              (T.induced.neighborFinset (pV (i0 + 0) (by omega))).filter
                (fun y => ¬IsRayNbr T.induced (pV (i0 + 0) (by omega)) y) := by
            rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            have hadj01 : T.induced.Adj (pV (i0 + 0) (by omega)) (pV (i0 + 1) (by omega)) := by
              simpa using hpV_adj i0 (by omega)
            refine ⟨hadj01, fun hray01 => ?_⟩
            have h2 := ((isRayNbr_iff_sector hT hsrc0 hadj01).mp hray01) (pV iN (by omega)) (by
              rw [SimpleGraph.IsTree.mem_sector_iff,
                SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
              rw [hpV_uniquePath_dist (i0 + 0) (i0 + 1) _ _,
                hpV_uniquePath_dist (i0 + 1) iN _ _, hpV_uniquePath_dist (i0 + 0) iN _ _]
              simp only [show i0 + 0 ≤ i0 + 1 by omega, show i0 + 1 ≤ iN by omega,
                show i0 + 0 ≤ iN by omega, ↓reduceIte]
              omega)
            omega
          have heq_f := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem_r)
          rw [heq_f, Finset.card_singleton]
        · have hdeg2 := ((isRayNbrLen_iff_sector hT hsrc_u hray.1 a).mp hray).1
            (pV i0 hi0_lt) (by
              rw [SimpleGraph.IsTree.mem_sector_iff,
                SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
              rw [hpV_uniquePath_dist (i0 + p) (i0 + p - 1) _ _,
                hpV_uniquePath_dist (i0 + p - 1) i0 _ _,
                hpV_uniquePath_dist (i0 + p) i0 _ _]
              by_cases hp1 : p = 1
              · subst hp1; simp [show i0 + 1 - 1 = i0 by omega]
              · simp only [show ¬(i0 + p ≤ i0 + p - 1) by omega,
                  show ¬(i0 + p - 1 ≤ i0) by omega, show ¬(i0 + p ≤ i0) by omega, ↓reduceIte]
                omega)
          omega
      · by_cases hwr : w = pV (i0 + p + 1) (by omega)
        · subst hwr
          by_cases hpL : p = L
          · apply hspine_not_fork L le_rfl
            have heq_u : pV (i0 + L) (by omega) = pV iN (by omega) :=
              Subtype.ext (by dsimp only [pV]; congr 1; omega)
            have hsrcL : IsSource T.induced (pV (i0 + L) (by omega)) := by
              rw [heq_u]; exact hdeg_iN
            refine ⟨hsrcL, ?_⟩
            rw [degnl_eq_card_filter T.induced]
            have hsub : (T.induced.neighborFinset (pV (i0 + L) (by omega))).filter
                (fun y => ¬IsRayNbr T.induced (pV (i0 + L) (by omega)) y) ⊆
                {pV (i0 + L - 1) (by omega)} := by
              intro y hy
              rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
              rw [Finset.mem_singleton]
              by_contra hne_l
              by_cases hyr : y = pV (i0 + L + 1) (by omega)
              · apply hy.2; rw [hyr]; subst hpL; exact ⟨a, hray⟩
              · have hhalL := hw.hhal (i0 + L) (by omega) (by omega)
                rw [List.getD_eq_getElem path 0 (by omega)] at hhalL
                have hdeg3 : 3 ≤ (treeNbrs T (path[i0 + L]'(by omega))).length := by
                  rw [treeNbrs_length_eq_degree T (pV (i0 + L) (by omega)), heq_u]; exact hdeg_iN
                rcases hhalL with h2 | ⟨_, hoff⟩
                · omega
                · obtain ⟨r, hr_eq, _⟩ := hoff y.1
                    ((mem_treeNbrs_iff T _ _).mpr ⟨y.2, hy.1⟩)
                    (by rw [List.getD_eq_getElem path 0 (by omega)]
                        exact fun h => hne_l (Subtype.ext h))
                    (by rw [List.getD_eq_getElem path 0 (by omega)]
                        exact fun h => hyr (Subtype.ext h))
                  have hry := (rayEndLen_eq_some_props hT
                    (pV (i0 + L) (by omega)).2 y.2 hr_eq).1
                  exact hy.2 ⟨r.length - 1, hry⟩
            have hmem_l : pV (i0 + L - 1) (by omega) ∈
                (T.induced.neighborFinset (pV (i0 + L) (by omega))).filter
                  (fun y => ¬IsRayNbr T.induced (pV (i0 + L) (by omega)) y) := by
              rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              have hadjL : T.induced.Adj (pV (i0 + L) (by omega))
                  (pV (i0 + L - 1) (by omega)) := by
                have h := hpV_adj (i0 + L - 1) (by omega)
                have h' : pV (i0 + L - 1 + 1) (by omega) = pV (i0 + L) (by omega) :=
                  Subtype.ext (by dsimp only [pV]; congr 1; omega)
                rw [h'] at h; exact h.symm
              refine ⟨hadjL, fun hrayL => ?_⟩
              have h2 := ((isRayNbr_iff_sector hT hsrcL hadjL).mp hrayL) (pV i0 hi0_lt) (by
                rw [SimpleGraph.IsTree.mem_sector_iff,
                  SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
                rw [hpV_uniquePath_dist (i0 + L) (i0 + L - 1) _ _,
                  hpV_uniquePath_dist (i0 + L - 1) i0 _ _, hpV_uniquePath_dist (i0 + L) i0 _ _]
                by_cases hL1 : L = 1
                · rw [hL1]; simp [show i0 + 1 - 1 = i0 by omega]
                · simp only [show ¬(i0 + L ≤ i0 + L - 1) by omega,
                    show ¬(i0 + L - 1 ≤ i0) by omega, show ¬(i0 + L ≤ i0) by omega, ↓reduceIte]
                  omega)
              omega
            have heq_f := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem_l)
            rw [heq_f, Finset.card_singleton]
          · have hdeg2 := ((isRayNbrLen_iff_sector hT hsrc_u hray.1 a).mp hray).1
              (pV iN (by omega)) (by
                rw [SimpleGraph.IsTree.mem_sector_iff,
                  SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
                rw [hpV_uniquePath_dist (i0 + p) (i0 + p + 1) _ _,
                  hpV_uniquePath_dist (i0 + p + 1) iN _ _,
                  hpV_uniquePath_dist (i0 + p) iN _ _]
                simp only [show i0 + p ≤ i0 + p + 1 by omega, show i0 + p + 1 ≤ iN by omega,
                  show i0 + p ≤ iN by omega, ↓reduceIte]
                omega)
            omega
        · have hhal_p := hw.hhal (i0 + p) (by omega) (by omega)
          rw [List.getD_eq_getElem path 0 (by omega)] at hhal_p
          have hdeg3 : 3 ≤ (treeNbrs T (path[i0 + p]'(by omega))).length := by
            rw [treeNbrs_length_eq_degree T (pV (i0 + p) (by omega))]; exact hsrc_u
          rcases hhal_p with h2 | ⟨_, hoff⟩
          · omega
          · obtain ⟨r, hr_eq, hr_len⟩ := hoff w.1
              ((mem_treeNbrs_iff T _ _).mpr ⟨w.2, hray.1⟩)
              (by rw [List.getD_eq_getElem path 0 (by omega)]; exact fun h => hwl (Subtype.ext h))
              (by rw [List.getD_eq_getElem path 0 (by omega)]; exact fun h => hwr (Subtype.ext h))
            have hrb := (rayEndLen_eq_some_props hT (pV (i0 + p) (by omega)).2 w.2 hr_eq).1
            have hab := isRayNbrLen_unique hT hray hrb
            omega
    · have hdeg2 := ((isRayNbrLen_iff_sector hT (hsrc_of_ray hray₀) huw₀ b).mp hray₀).1 u hu_sec
      have h3 : 3 ≤ T.induced.degree u := hsrc_u
      omega
  have hsec_out : ∀ z ∈ hT.sector u w, caseHOut hT hw z := by
    intro z hz
    have hdeg2 : ∀ y ∈ hT.sector u w, T.induced.degree y ≤ 2 :=
      ((isRayNbrLen_iff_sector hT hsrc_u hray.1 a).mp hray).1
    rcases hu_out with huL | huR
    · left
      have hi0_not : pV i0 hi0_lt ∉ hT.sector u w := fun hm => by have := hdeg2 _ hm; omega
      have huw_child : hT.IsChild (pV i0 hi0_lt) u w := by
        rcases (hT.adj_iff_isChild_or_isChild (o := pV i0 hi0_lt)).mp hray.1 with hc | hp
        · exact hc
        · exfalso; apply hi0_not
          rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
          have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hp.isAncestor
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hray.1.symm] at h1
          rw [SimpleGraph.dist_comm (u := u) (v := pV i0 hi0_lt),
            SimpleGraph.dist_comm (u := w) (v := pV i0 hi0_lt),
            SimpleGraph.dist_eq_one_iff_adj.mpr hray.1]
          omega
      have hz' : z ∈ hT.sector (pV i0 hi0_lt) w := by
        rwa [← sector_eq_sector_of_isChild hT huw_child]
      exact hT.isAncestor_trans huL (hT.isAncestor_trans huw_child.isAncestor hz')
    · right
      have hiN_not : pV iN (by omega) ∉ hT.sector u w := fun hm => by have := hdeg2 _ hm; omega
      have huw_child : hT.IsChild (pV iN (by omega)) u w := by
        rcases (hT.adj_iff_isChild_or_isChild (o := pV iN (by omega))).mp hray.1 with hc | hp
        · exact hc
        · exfalso; apply hiN_not
          rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
          have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hp.isAncestor
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hray.1.symm] at h1
          rw [SimpleGraph.dist_comm (u := u) (v := pV iN (by omega)),
            SimpleGraph.dist_comm (u := w) (v := pV iN (by omega)),
            SimpleGraph.dist_eq_one_iff_adj.mpr hray.1]
          omega
      have hz' : z ∈ hT.sector (pV iN (by omega)) w := by
        rwa [← sector_eq_sector_of_isChild hT huw_child]
      exact hT.isAncestor_trans huR (hT.isAncestor_trans huw_child.isAncestor hz')
  exact ⟨hu_out, hsec_out w (hT.isAncestor_refl u w), hsec_out⟩

/-- In any `CaseHWitness`, every vertex in `caseHOut` is non-core (`∉ coreVerts`), every fork of
`T` lies in `caseHOut`, and every ray of length `> d` in `T` lies entirely in `caseHOut`. -/
theorem caseHWitness_out_props {T : Graph} (hT : T.induced.IsTree) {k d : ℕ}
    {path juncs : List ℕ} {rays : List (List ℕ)}
    (hw : CaseHWitness T k d path juncs rays) :
    let coreMap := caseHCoreMap k d path juncs rays
    let C := coreVerts coreMap
    let L := caseHCoreLen k juncs
    let i0 := juncs.getD 0 0
    have : T.induced.LocallyFinite := by classical infer_instance
    (∀ v, caseHOut hT hw v → v.1 ∉ C) ∧
    (∀ v, IsFork T.induced v → caseHOut hT hw v) ∧
    (∀ u w a, d < a → IsRayNbrLen T.induced u w a →
      caseHOut hT hw u ∧ caseHOut hT hw w ∧
        ∀ z ∈ hT.sector u w, caseHOut hT hw z) ∧
    (T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ C}).IsTree ∧
    (∀ z y, z ∈ T.vertices → z ∉ C → y ∈ C → T.toSimpleGraph.Adj z y →
      ∃ p ≤ L, y = path.getD (i0 + p) 0) := by
  classical
  set N := 2 * k * (2 * k) with hN
  set L := caseHCoreLen k juncs with hL
  set i0 := juncs.getD 0 0 with hi0
  set iN := juncs.getD (N - 1) 0 with hiN
  let coreMap := caseHCoreMap k d path juncs rays
  let C := coreVerts coreMap
  have hk := hw.hk
  have hd := hw.hd
  have hN4 : 4 ≤ N := by rw [hN]; nlinarith
  have hi_le : ∀ r, r < N → i0 ≤ juncs.getD r 0 := fun r hr => by
    by_cases hr0 : r = 0
    · subst hr0; exact le_rfl
    · have := caseHJPos_strictMono hw.hjunc (by omega : 0 < r) hr
      simp only [caseHJPos_def] at this; omega
  have h0_lt_N : i0 + 2 * d < iN := by
    have := caseHJPos_strictMono hw.hjunc (by omega : 0 < N - 1) (by omega)
    have h0 := hi_le (N - 1) (by omega)
    simp only [caseHJPos_def] at this; omega
  have hi0_pos : 0 < i0 := by have := hw.hbounds.1; omega
  have hiN_lt : iN + 1 < path.length := by have := hw.hbounds.2; rw [← hN] at this; omega
  have hi0_lt : i0 < path.length := by omega
  have hL_eq : L = iN - i0 := by rw [hL, hi0, hiN]; simp only [caseHCoreLen_def]; rw [← hN]
  have hL_pos : 0 < L := by omega
  have hi0L : i0 + L = iN := by omega
  have hL_lt : i0 + L < path.length := by omega
  have hj_lt : ∀ r, r < N → juncs.getD r 0 + 1 < path.length := fun r hr => by
    have hle := caseHJPos_le_coreLen hw.hjunc hr
    have h0 := hi_le r hr
    simp only [caseHCoreLen_def, caseHJPos_def] at hle; rw [← hN] at hle; omega
  have hj_eq : ∀ r, r < N → i0 + caseHJPos juncs r = juncs.getD r 0 := fun r hr => by
    have := hi_le r hr; simp only [caseHJPos_def]; omega
  -- Membership characterization of `C = coreVerts coreMap`.
  have hmem_C : ∀ x, x ∈ C ↔
      (∃ p ≤ L, x = path.getD (i0 + p) 0) ∨
      (∃ r < N, ∃ s < d, x = (rays.getD r []).getD (s + 1) 0) := by
    intro x
    simp only [C, coreMap, coreVerts_def, caseHCoreMap_def, List.mem_map, List.mem_append,
      List.mem_range, List.mem_flatMap, Prod.exists]
    constructor
    · rintro ⟨a, q, (⟨p, hp, hpe⟩ | ⟨r, hr, s, hs, hre⟩), rfl⟩
      · left; exact ⟨p, by omega, (Prod.mk.inj hpe).1.symm⟩
      · right; exact ⟨r, hr, s, hs, (Prod.mk.inj hre).1.symm⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨r, hr, s, hs, rfl⟩)
      · exact ⟨_, p, Or.inl ⟨p, by omega, rfl⟩, rfl⟩
      · exact ⟨_, caseHRayImg k L d r s, Or.inr ⟨r, hr, s, hs, rfl⟩, rfl⟩
  -- Helper: spine vertices as elements of `{u // u ∈ T.vertices}`.
  let pV : ∀ i (hi : i < path.length), {u // u ∈ T.vertices} := fun i hi =>
    ⟨path[i]'hi, hw.hpath_mem _ (List.getElem_mem _)⟩
  have hpV_adj : ∀ i (hi : i + 1 < path.length), T.induced.Adj (pV i (by omega)) (pV (i + 1) hi) :=
    fun i hi => hw.hpath_adj i hi
  have hpV_inj : ∀ i j (hi : i < path.length) (hj : j < path.length),
      pV i hi = pV j hj → i = j := fun i j hi hj heq =>
    hw.hpath_nd.getElem_inj_iff.mp (congrArg Subtype.val heq)
  -- `pV i` for `i0 ≤ i ≤ iN` has `pV (i0 - 1)` in sector of `pV i0`? More directly,
  -- path `pV` is the unique path between any two `pV a`, `pV b`.
  have hpV_uniquePath_dist : ∀ a b (ha : a < path.length) (hb : b < path.length),
      T.induced.dist (pV a ha) (pV b hb) = if a ≤ b then b - a else a - b := by
    have hle_dist : ∀ a b (ha : a < path.length) (hb : b < path.length), a ≤ b →
        T.induced.dist (pV a ha) (pV b hb) = b - a := by
      intro a b ha hb hab
      let x : Fin (b - a + 1) → {u // u ∈ T.vertices} := fun t => pV (a + t.1) (by omega)
      have hx_inj : Function.Injective x := fun t₁ t₂ h =>
        Fin.ext (by have := hpV_inj _ _ _ _ h; omega)
      have hx_adj : ∀ t : Fin (b - a), T.induced.Adj (x t.castSucc) (x t.succ) := fun t => by
        have h1 := hpV_adj (a + t.1) (by omega)
        exact h1
      have hx0 : x 0 = pV a ha := Subtype.ext (by dsimp only [x, pV]; congr 1)
      have hx1 : x ⟨b - a, by omega⟩ = pV b hb :=
        Subtype.ext (by dsimp only [x, pV]; congr 1; omega)
      have hpath : ((walkOfPath x hx_adj).copy hx0 hx1).IsPath := by
        have hcp : ∀ {u u' v v'} (h1 : u = u') (h2 : v = v') (q : T.induced.Walk u v),
            q.IsPath → (q.copy h1 h2).IsPath := by intros; subst_vars; assumption
        exact hcp _ _ _ (walkOfPath_isPath x hx_inj hx_adj)
      have heq := hT.uniquePath_eq_of_isPath hpath
      rw [← hT.uniquePath_length_eq_dist, ← heq, SimpleGraph.Walk.length_copy, walkOfPath_length]
    intro a b ha hb
    split_ifs with hab
    · exact hle_dist a b ha hb hab
    · rw [SimpleGraph.dist_comm]; exact hle_dist b a hb ha (by omega)
  -- Helper: `pV i0` and `pV iN` both have degree `≥ 3` (they are junctions!).
  have hdeg_junc : ∀ r (hr : r < N),
      3 ≤ T.induced.degree (pV (juncs.getD r 0) (by have := hj_lt r hr; omega)) := by
    intro r hr
    obtain ⟨hl, w, hwn, hwp, hwn', _⟩ := hw.hray_at r hr
    have hjlt := hj_lt r hr
    have hjpos : 0 < juncs.getD r 0 := by have := hi_le r hr; omega
    have h1 := (mem_treeNbrs_iff T _ _).mp hwn
    have hdeg_eq := treeNbrs_length_eq_degree T (pV (juncs.getD r 0) (by omega))
    rw [← hdeg_eq]
    have hm1 : path[juncs.getD r 0 - 1]'(by omega) ∈ treeNbrs T (path[juncs.getD r 0]'(by omega)) :=
      (mem_treeNbrs_iff T _ _).mpr ⟨hw.hpath_mem _ (List.getElem_mem _), by
        have h := hw.hpath_adj (juncs.getD r 0 - 1) (by omega)
        have h' : path[juncs.getD r 0 - 1 + 1]'(by omega) = path[juncs.getD r 0]'(by omega) := by
          congr 1; omega
        rw [h'] at h
        exact h.symm⟩
    have hm2 : path[juncs.getD r 0 + 1]'(by omega) ∈ treeNbrs T (path[juncs.getD r 0]'(by omega)) :=
      (mem_treeNbrs_iff T _ _).mpr ⟨hw.hpath_mem _ (List.getElem_mem _),
        hw.hpath_adj (juncs.getD r 0) (by omega)⟩
    have hm3 : w ∈ treeNbrs T (path[juncs.getD r 0]'(by omega)) := by
      rwa [List.getD_eq_getElem _ _ (by omega)] at hwn
    have hne12 : path[juncs.getD r 0 - 1]'(by omega) ≠ path[juncs.getD r 0 + 1]'(by omega) :=
      fun h => by have := hw.hpath_nd.getElem_inj_iff.mp h; omega
    have hne31 : w ≠ path[juncs.getD r 0 - 1]'(by omega) := by
      rwa [List.getD_eq_getElem _ _ (by omega)] at hwp
    have hne32 : w ≠ path[juncs.getD r 0 + 1]'(by omega) := by
      rwa [List.getD_eq_getElem _ _ (by omega)] at hwn'
    have hsub : ({path[juncs.getD r 0 - 1]'(by omega), path[juncs.getD r 0 + 1]'(by omega), w} :
        Finset ℕ) ⊆ (treeNbrs T (path[juncs.getD r 0]'(by omega))).toFinset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [List.mem_toFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne12, hne31.symm⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]; exact hne32.symm),
      Finset.card_singleton,
      List.toFinset_card_of_nodup (treeNbrs_nodup T _)] at hcard3
    exact hcard3
  have hdeg_i0 : 3 ≤ T.induced.degree (pV i0 hi0_lt) := by
    simpa [hi0] using hdeg_junc 0 (by omega)
  have hdeg_iN : 3 ≤ T.induced.degree (pV iN (by omega)) := by
    simpa [hiN] using hdeg_junc (N - 1) (by omega)
  -- Helper: every designated ray vertex `rays[r][s+1]` (`0 ≤ s < d`) lies in `hT.sector (pV j) w`
  -- where `w = rays[r][1]` is an off-path neighbour of `pV (juncs[r])`.
  have hray_sec : ∀ r (hr : r < N) s (hs : s < d),
      ∃ (hv : (rays.getD r []).getD (s + 1) 0 ∈ T.vertices)
        (hwm : (rays.getD r []).getD 1 0 ∈ T.vertices),
        T.induced.Adj (pV (juncs.getD r 0) (by have := hj_lt r hr; omega)) ⟨_, hwm⟩ ∧
        (rays.getD r []).getD 1 0 ≠ path[juncs.getD r 0 - 1]'(by have := hj_lt r hr; omega) ∧
        (rays.getD r []).getD 1 0 ≠ path[juncs.getD r 0 + 1]'(by have := hj_lt r hr; omega) ∧
        ⟨(rays.getD r []).getD (s + 1) 0, hv⟩ ∈
          hT.sector (pV (juncs.getD r 0) (by have := hj_lt r hr; omega)) ⟨_, hwm⟩ := by
    intro r hr s hs
    obtain ⟨hl, w, hwn, hwp, hwn', hrel⟩ := hw.hray_at r hr
    have hjlt := hj_lt r hr
    have hwsp := (mem_treeNbrs_iff T _ _).mp hwn
    rw [List.getD_eq_getElem _ _ (by omega)] at hrel hwp hwn' hwsp
    have hrp := rayEndLen_eq_some_props hT (hw.hpath_mem _ (List.getElem_mem _)) hwsp.1 hrel
    set ray := rays.getD r []
    have hr0 : ray[0]'(by omega) = path[juncs.getD r 0]'(by omega) := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hrp.2.2.2.2.1]
    have hr1 : ray[1]'(by omega) = w := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hrp.2.2.2.2.2.1]
    have hg1 : ray.getD 1 0 = w := (List.getD_eq_getElem ray 0 (by omega)).trans hr1
    have hgs : ray.getD (s + 1) 0 = ray[s + 1]'(by omega) := List.getD_eq_getElem ray 0 (by omega)
    have hvs : ray.getD (s + 1) 0 ∈ T.vertices := hgs ▸ hrp.2.2.2.1 _ (List.getElem_mem _)
    have hwm : ray.getD 1 0 ∈ T.vertices := hg1 ▸ hwsp.1
    refine ⟨hvs, hwm, by
      change T.toSimpleGraph.Adj (path[juncs.getD r 0]'(by omega)) (ray.getD 1 0)
      rw [hg1]; exact hwsp.2,
      by rw [hg1]; exact hwp, by rw [hg1]; exact hwn', ?_⟩
    -- The prefix `ray[0], ..., ray[s+1]` is a simple path from `pV (juncs[r])` through `w`!
    let y : Fin (s + 2) → {u // u ∈ T.vertices} := fun t =>
      ⟨ray[t.1]'(by omega), hrp.2.2.2.1 _ (List.getElem_mem _)⟩
    have hy_inj : Function.Injective y := fun a b hab =>
      Fin.ext (hrp.2.2.1.getElem_inj_iff.mp (congrArg Subtype.val hab))
    have hy_adj : ∀ t : Fin (s + 1), T.induced.Adj (y t.castSucc) (y t.succ) := fun t =>
      hrp.2.2.2.2.2.2.1 t.1 (by omega)
    have hy0 : y 0 = pV (juncs.getD r 0) (by omega) := Subtype.ext hr0
    have hyL : y ⟨s + 1, by omega⟩ = ⟨ray.getD (s + 1) 0, hvs⟩ := Subtype.ext hgs.symm
    have hwp_path : ((walkOfPath y hy_adj).copy hy0 hyL).IsPath := by
      have hcp : ∀ {u u' v v'} (h1 : u = u') (h2 : v = v') (q : T.induced.Walk u v),
          q.IsPath → (q.copy h1 h2).IsPath := by intros; subst_vars; assumption
      exact hcp _ _ _ (walkOfPath_isPath y hy_inj hy_adj)
    have hup := hT.uniquePath_eq_of_isPath hwp_path
    rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def, ← hup]
    rw [SimpleGraph.Walk.support_copy, walkOfPath_support, List.mem_map]
    exact ⟨⟨1, by omega⟩, List.mem_finRange _, Subtype.ext (hr1.trans hg1.symm)⟩
  -- Helper: no vertex `z ∉ C` is adjacent to any designated ray vertex `rays[r][s+1]`.
  have hcross_spine : ∀ z y, z ∈ T.vertices → z ∉ C → y ∈ C → T.toSimpleGraph.Adj z y →
      ∃ p ≤ L, y = path.getD (i0 + p) 0 := by
    intro z y hzV hzNC hyC hzy
    rcases (hmem_C y).mp hyC with ⟨p, hp, rfl⟩ | ⟨r, hr, s, hs, rfl⟩
    · exact ⟨p, hp, rfl⟩
    · exfalso
      obtain ⟨hl, w, hwn, _, _, hrel⟩ := hw.hray_at r hr
      have hjlt := hj_lt r hr
      have hwsp := (mem_treeNbrs_iff T _ _).mp hwn
      rw [List.getD_eq_getElem _ _ (by omega)] at hrel hwsp
      have hrp := rayEndLen_eq_some_props hT (hw.hpath_mem _ (List.getElem_mem _)) hwsp.1 hrel
      set ray := rays.getD r []
      rw [List.getD_eq_getElem _ _ (by omega)] at hzy
      have hr0 : ray[0]'(by omega) = path[juncs.getD r 0]'(by omega) := by
        rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hrp.2.2.2.2.1]
      have hprev_in : ray[s]'(by omega) ∈ C := by
        by_cases hs0 : s = 0
        · subst hs0
          refine (hmem_C _).mpr (Or.inl ⟨caseHJPos juncs r, caseHJPos_le_coreLen hw.hjunc hr, ?_⟩)
          rw [hj_eq r hr, List.getD_eq_getElem _ _ (by omega), hr0]
        · refine (hmem_C _).mpr (Or.inr ⟨r, hr, s - 1, by omega, ?_⟩)
          have hse : s - 1 + 1 = s := by omega
          change ray[s]'(by omega) = ray.getD (s - 1 + 1) 0
          rw [hse]; exact (List.getD_eq_getElem ray 0 (by omega)).symm
      by_cases hlast : s + 1 = d
      · have hdeg1 : (treeNbrs T (ray[s + 1]'(by omega))).length = 1 := by
          have hlrev : ray.reverse.headD w = ray[d]'(by omega) := by
            cases hlr : ray.reverse with
            | nil => exact absurd (List.reverse_eq_nil_iff.mp hlr) (by intro h; simp [h] at hl)
            | cons b bs =>
              have hrev : ray = bs.reverse ++ [b] := by simpa using congrArg List.reverse hlr
              have hlen_r : ray.length = bs.reverse.length + 1 := by simp [hrev]
              have hde : d = bs.reverse.length := by omega
              simp [hrev, hde]
          have h1 := hrp.2.2.2.2.2.2.2.2
          rw [hlrev] at h1; simpa [hlast] using h1
        have hm1 : ray[s]'(by omega) ∈ treeNbrs T (ray[s + 1]'(by omega)) :=
          (mem_treeNbrs_iff T _ _).mpr ⟨hrp.2.2.2.1 _ (List.getElem_mem _),
            (hrp.2.2.2.2.2.2.1 s (by omega)).symm⟩
        have hm2 : z ∈ treeNbrs T (ray[s + 1]'(by omega)) :=
          (mem_treeNbrs_iff T _ _).mpr ⟨hzV, hzy.symm⟩
        rcases List.length_eq_one_iff.mp hdeg1 with ⟨a, ha⟩
        rw [ha] at hm1 hm2
        simp only [List.mem_singleton] at hm1 hm2
        exact hzNC (by rw [hm2, ← hm1]; exact hprev_in)
      · have hdeg2 := hrp.2.2.2.2.2.2.2.1 (s + 1) (by omega) (by omega)
        have hm_p : ray[s]'(by omega) ∈ treeNbrs T (ray[s + 1]'(by omega)) :=
          (mem_treeNbrs_iff T _ _).mpr ⟨hrp.2.2.2.1 _ (List.getElem_mem _),
            (hrp.2.2.2.2.2.2.1 s (by omega)).symm⟩
        have hm_n : ray[s + 2]'(by omega) ∈ treeNbrs T (ray[s + 1]'(by omega)) :=
          (mem_treeNbrs_iff T _ _).mpr ⟨hrp.2.2.2.1 _ (List.getElem_mem _),
            hrp.2.2.2.2.2.2.1 (s + 1) (by omega)⟩
        have hm_z : z ∈ treeNbrs T (ray[s + 1]'(by omega)) :=
          (mem_treeNbrs_iff T _ _).mpr ⟨hzV, hzy.symm⟩
        have hne_pn : ray[s]'(by omega) ≠ ray[s + 2]'(by omega) := fun h => by
          have := hrp.2.2.1.getElem_inj_iff.mp h; omega
        rcases List.length_eq_two.mp hdeg2 with ⟨a1, a2, heql⟩
        rw [heql] at hm_p hm_n hm_z
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_p hm_n hm_z
        have hz_or : z = ray[s]'(by omega) ∨ z = ray[s + 2]'(by omega) := by
          rcases hm_p with rfl | rfl <;> rcases hm_n with h | h
          · exact absurd h.symm hne_pn
          · subst h; exact hm_z
          · subst h; exact hm_z.symm
          · exact absurd h.symm hne_pn
        rcases hz_or with hz_eq | hz_eq
        · rw [hz_eq] at hzNC; exact hzNC hprev_in
        · rw [hz_eq] at hzNC
          exact hzNC ((hmem_C _).mpr (Or.inr ⟨r, hr, s + 1, by omega,
            (List.getD_eq_getElem ray 0 (by omega)).symm⟩))
  -- Part 4: `T.induced.induce {v | v.1 ∈ C}` is a tree (connected + acyclic).
  have hC_tree : (T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ C}).IsTree := by
    have hconn : (T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ C}).Connected := by
      have hroot_mem : (pV i0 hi0_lt).1 ∈ C := (hmem_C _).mpr (Or.inl ⟨0, Nat.zero_le _, by
        simpa using (List.getD_eq_getElem path 0 hi0_lt).symm⟩)
      let root : {v : {u // u ∈ T.vertices} // v.1 ∈ C} := ⟨pV i0 hi0_lt, hroot_mem⟩
      have : Nonempty {v : {u // u ∈ T.vertices} // v.1 ∈ C} := ⟨root⟩
      have hreach_spine : ∀ p (hp : p ≤ L),
          (T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ C}).Reachable root
            ⟨pV (i0 + p) (by omega), (hmem_C _).mpr (Or.inl ⟨p, hp,
              (List.getD_eq_getElem path 0 (by omega)).symm⟩)⟩ := by
        intro p
        induction p with
        | zero =>
          intro _; exact SimpleGraph.Reachable.refl _
        | succ p ih =>
          intro hp
          refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
          exact hw.hpath_adj (i0 + p) (by omega)
      have hreach_all : ∀ v : {v : {u // u ∈ T.vertices} // v.1 ∈ C},
          (T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ C}).Reachable root v := by
        intro ⟨v, hvC⟩
        rcases (hmem_C v.1).mp hvC with ⟨p, hp, hveq⟩ | ⟨r, hr, s, hs, hveq⟩
        · have hv' : v = pV (i0 + p) (by omega) :=
            Subtype.ext (hveq.trans (List.getD_eq_getElem path 0 (by omega)))
          have hsub : (⟨v, hvC⟩ : {v : {u // u ∈ T.vertices} // v.1 ∈ C}) =
              ⟨pV (i0 + p) (by omega), (hmem_C _).mpr (Or.inl ⟨p, hp,
                (List.getD_eq_getElem path 0 (by omega)).symm⟩)⟩ := Subtype.ext hv'
          rw [hsub]; exact hreach_spine p hp
        · obtain ⟨hl, w, hwn, _, _, hrel⟩ := hw.hray_at r hr
          have hjlt := hj_lt r hr
          have hwsp := (mem_treeNbrs_iff T _ _).mp hwn
          rw [List.getD_eq_getElem _ _ (by omega)] at hrel hwsp
          have hrp := rayEndLen_eq_some_props hT (hw.hpath_mem _ (List.getElem_mem _)) hwsp.1 hrel
          set ray := rays.getD r []
          have hr0 : ray[0]'(by omega) = path[juncs.getD r 0]'(by omega) := by
            rw [← Option.some.injEq, ← List.getElem?_eq_getElem (by omega), hrp.2.2.2.2.1]
          have hstep_ray : ∀ t (ht : t ≤ d),
              (T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ C}).Reachable root
                ⟨⟨ray[t]'(by omega), hrp.2.2.2.1 _ (List.getElem_mem _)⟩,
                  by
                    change ray[t]'(by omega) ∈ C
                    by_cases ht0 : t = 0
                    · have h0 : ray[t]'(by omega) = path[juncs.getD r 0]'(by omega) := by
                        simpa [ht0] using hr0
                      rw [h0]
                      refine (hmem_C _).mpr
                        (Or.inl ⟨caseHJPos juncs r, caseHJPos_le_coreLen hw.hjunc hr, ?_⟩)
                      rw [hj_eq r hr]
                      exact (List.getD_eq_getElem path 0 (by omega)).symm
                    · refine (hmem_C _).mpr (Or.inr ⟨r, hr, t - 1, by omega, ?_⟩)
                      have hte : t - 1 + 1 = t := by omega
                      change ray[t]'(by omega) = ray.getD (t - 1 + 1) 0
                      rw [hte]; exact (List.getD_eq_getElem ray 0 (by omega)).symm⟩ := by
            intro t
            induction t with
            | zero =>
              intro _
              have h0 := hreach_spine (caseHJPos juncs r) (caseHJPos_le_coreLen hw.hjunc hr)
              have hsub : (⟨pV (i0 + caseHJPos juncs r) (by have := hj_eq r hr; omega),
                  (hmem_C _).mpr (Or.inl ⟨caseHJPos juncs r, caseHJPos_le_coreLen hw.hjunc hr,
                    (List.getD_eq_getElem path 0 (by have := hj_eq r hr; omega)).symm⟩)⟩ :
                    {v : {u // u ∈ T.vertices} // v.1 ∈ C}) =
                  ⟨⟨ray[0]'(by omega), hrp.2.2.2.1 _ (List.getElem_mem _)⟩, by
                    change ray[0]'(by omega) ∈ C; rw [hr0]
                    refine (hmem_C _).mpr
                      (Or.inl ⟨caseHJPos juncs r, caseHJPos_le_coreLen hw.hjunc hr, ?_⟩)
                    rw [hj_eq r hr]; exact (List.getD_eq_getElem path 0 (by omega)).symm⟩ := by
                apply Subtype.ext; apply Subtype.ext
                dsimp only [pV]; rw [hr0]; congr 1; exact hj_eq r hr
              rwa [hsub] at h0
            | succ t iht =>
              intro ht
              exact (iht (by omega)).trans
                (SimpleGraph.Adj.reachable (hrp.2.2.2.2.2.2.1 t (by omega)))
          have hfin := hstep_ray (s + 1) (by omega)
          have hsub : (⟨v, hvC⟩ : {v : {u // u ∈ T.vertices} // v.1 ∈ C}) =
              ⟨⟨ray[s + 1]'(by omega), hrp.2.2.2.1 _ (List.getElem_mem _)⟩, by
                change ray[s + 1]'(by omega) ∈ C
                exact (hmem_C _).mpr
                  (Or.inr ⟨r, hr, s, hs, (List.getD_eq_getElem ray 0 (by omega)).symm⟩)⟩ := by
            apply Subtype.ext; apply Subtype.ext
            exact hveq.trans (List.getD_eq_getElem ray 0 (by omega))
          rwa [hsub]
      exact ⟨fun u v => (hreach_all u).symm.trans (hreach_all v)⟩
    have hac : (T.induced.induce {v : {u // u ∈ T.vertices} | v.1 ∈ C}).IsAcyclic := by
      intro u p hp
      exact hT.2 (p.map (SimpleGraph.Embedding.induce _).toHom) (by
        rw [SimpleGraph.Walk.isCycle_def] at hp ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
          exact hp.1.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        · cases p with
          | nil => exact absurd rfl hp.2.1
          | cons _ _ => intro h; cases h
        · rw [SimpleGraph.Walk.support_map]
          cases hsp : p.support with
          | nil => exact absurd hsp (SimpleGraph.Walk.support_ne_nil p)
          | cons a l =>
            rw [hsp] at hp
            simpa using hp.2.2.map (SimpleGraph.Embedding.induce _).injective)
    exact ⟨hconn, hac⟩
  -- Part 1: every vertex in `caseHOut` is NOT in `C`!
  have hout_nc : ∀ v, caseHOut hT hw v → v.1 ∉ C := by
    intro v hvOut hvC
    have hnot_left : (pV (i0 - 1) (by omega)).1 ∉ C := by
      intro hm
      rcases (hmem_C _).mp hm with ⟨p, hp, hpe⟩ | ⟨r, hr, s, hs, hre⟩
      · rw [List.getD_eq_getElem _ _ (by omega)] at hpe
        have := hw.hpath_nd.getElem_inj_iff.mp hpe; omega
      · obtain ⟨hvs, hwm, hadj_w, hne_p, hne_n, hsec_s⟩ := hray_sec r hr s hs
        have hjeq : (⟨(rays.getD r []).getD (s + 1) 0, hvs⟩ : {u // u ∈ T.vertices}) =
            pV (i0 - 1) (by omega) := Subtype.ext hre.symm
        rw [hjeq, SimpleGraph.IsTree.mem_sector_iff,
          SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq] at hsec_s
        have hjlt := hj_lt r hr
        have h0r := hi_le r hr
        have hdist_w : T.induced.dist (pV (juncs.getD r 0) (by omega)) ⟨_, hwm⟩ = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj_w
        have hmem_w : (⟨(rays.getD r []).getD 1 0, hwm⟩ : {u // u ∈ T.vertices}) ∈
            (hT.uniquePath (pV (juncs.getD r 0) (by omega)) (pV (i0 - 1) (by omega))).support :=
          hT.isAncestor_iff_dist_add_dist_eq.mpr hsec_s
        set m := juncs.getD r 0 - (i0 - 1)
        let x : Fin (m + 1) → {u // u ∈ T.vertices} := fun t =>
          pV (juncs.getD r 0 - t.1) (by omega)
        have hx_inj : Function.Injective x := fun a b hab =>
          Fin.ext (by have := hpV_inj _ _ _ _ hab; omega)
        have hx_adj : ∀ t : Fin m, T.induced.Adj (x t.castSucc) (x t.succ) := fun t => by
          have h := hpV_adj (juncs.getD r 0 - t.1 - 1) (by omega)
          have h1 : path[juncs.getD r 0 - t.1 - 1 + 1]'(by omega) =
              path[juncs.getD r 0 - t.1]'(by omega) := by congr 1; omega
          have h2 : path[juncs.getD r 0 - t.1 - 1]'(by omega) =
              path[juncs.getD r 0 - (t.1 + 1)]'(by omega) := by congr 1
          change T.toSimpleGraph.Adj (path[juncs.getD r 0 - t.1 - 1]'(by omega))
            (path[juncs.getD r 0 - t.1 - 1 + 1]'(by omega)) at h
          rw [h1, h2] at h
          exact h.symm
        have hx0 : x 0 = pV (juncs.getD r 0) (by omega) :=
          Subtype.ext (by dsimp only [x, pV]; congr 1)
        have hx1 : x ⟨m, by omega⟩ = pV (i0 - 1) (by omega) :=
          Subtype.ext (by dsimp only [x, pV]; congr 1; omega)
        have hpath_x : ((walkOfPath x hx_adj).copy hx0 hx1).IsPath := by
          have hcp : ∀ {u u' v v'} (h1 : u = u') (h2 : v = v') (q : T.induced.Walk u v),
              q.IsPath → (q.copy h1 h2).IsPath := by intros; subst_vars; assumption
          exact hcp _ _ _ (walkOfPath_isPath x hx_inj hx_adj)
        rw [← hT.uniquePath_eq_of_isPath hpath_x, SimpleGraph.Walk.support_copy,
          walkOfPath_support, List.mem_map] at hmem_w
        rcases hmem_w with ⟨t, _, ht⟩
        have htd : T.induced.dist (pV (juncs.getD r 0) (by omega)) (x t) = t.1 := by
          have := hpV_uniquePath_dist (juncs.getD r 0) (juncs.getD r 0 - t.1) (by omega) (by omega)
          by_cases ht0 : t.1 = 0
          · dsimp only [x]; rw [this]; simp [ht0]
          · simp only [show ¬(juncs.getD r 0 ≤ juncs.getD r 0 - t.1) by omega, ↓reduceIte] at this
            dsimp only [x]; omega
        rw [ht] at htd
        have ht1 : t.1 = 1 := by omega
        have heq1 : (rays.getD r []).getD 1 0 = path[juncs.getD r 0 - 1]'(by omega) := by
          have htv := congrArg Subtype.val ht
          dsimp only [x, pV] at htv
          rw [← htv]; congr 1; omega
        exact hne_p heq1
    have hnot_right : (pV (iN + 1) hiN_lt).1 ∉ C := by
      intro hm
      rcases (hmem_C _).mp hm with ⟨p, hp, hpe⟩ | ⟨r, hr, s, hs, hre⟩
      · rw [List.getD_eq_getElem _ _ (by omega)] at hpe
        have := hw.hpath_nd.getElem_inj_iff.mp hpe; omega
      · obtain ⟨hvs, hwm, hadj_w, hne_p, hne_n, hsec_s⟩ := hray_sec r hr s hs
        have hjeq : (⟨(rays.getD r []).getD (s + 1) 0, hvs⟩ : {u // u ∈ T.vertices}) =
            pV (iN + 1) hiN_lt := Subtype.ext hre.symm
        rw [hjeq, SimpleGraph.IsTree.mem_sector_iff] at hsec_s
        have hjlt := hj_lt r hr
        have hleN : juncs.getD r 0 ≤ iN := by
          have := caseHJPos_le_coreLen hw.hjunc hr; have := hi_le r hr
          simp only [caseHCoreLen_def, caseHJPos_def] at *; rw [← hN] at *; omega
        have hdist_w : T.induced.dist (pV (juncs.getD r 0) (by omega)) ⟨_, hwm⟩ = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj_w
        have hmem_w : (⟨(rays.getD r []).getD 1 0, hwm⟩ : {u // u ∈ T.vertices}) ∈
            (hT.uniquePath (pV (juncs.getD r 0) (by omega)) (pV (iN + 1) hiN_lt)).support := hsec_s
        set m := iN + 1 - juncs.getD r 0
        let x : Fin (m + 1) → {u // u ∈ T.vertices} := fun t =>
          pV (juncs.getD r 0 + t.1) (by omega)
        have hx_inj : Function.Injective x := fun a b hab =>
          Fin.ext (by have := hpV_inj _ _ _ _ hab; omega)
        have hx_adj : ∀ t : Fin m, T.induced.Adj (x t.castSucc) (x t.succ) := fun t =>
          hpV_adj (juncs.getD r 0 + t.1) (by omega)
        have hx0 : x 0 = pV (juncs.getD r 0) (by omega) :=
          Subtype.ext (by dsimp only [x, pV]; congr 1)
        have hx1 : x ⟨m, by omega⟩ = pV (iN + 1) hiN_lt :=
          Subtype.ext (by dsimp only [x, pV]; congr 1; omega)
        have hpath_x : ((walkOfPath x hx_adj).copy hx0 hx1).IsPath := by
          have hcp : ∀ {u u' v v'} (h1 : u = u') (h2 : v = v') (q : T.induced.Walk u v),
              q.IsPath → (q.copy h1 h2).IsPath := by intros; subst_vars; assumption
          exact hcp _ _ _ (walkOfPath_isPath x hx_inj hx_adj)
        rw [← hT.uniquePath_eq_of_isPath hpath_x, SimpleGraph.Walk.support_copy,
          walkOfPath_support, List.mem_map] at hmem_w
        rcases hmem_w with ⟨t, _, ht⟩
        have htd : T.induced.dist (pV (juncs.getD r 0) (by omega)) (x t) = t.1 := by
          have := hpV_uniquePath_dist (juncs.getD r 0) (juncs.getD r 0 + t.1) (by omega) (by omega)
          simp only [Nat.le_add_right, ↓reduceIte] at this; dsimp only [x]; omega
        rw [ht] at htd
        have ht1 : t.1 = 1 := by omega
        have heq1 : (rays.getD r []).getD 1 0 = path[juncs.getD r 0 + 1]'(by omega) := by
          have htv := congrArg Subtype.val ht
          dsimp only [x, pV] at htv
          rw [← htv]; congr 1; omega
        exact hne_n heq1
    -- For any `a ∈ C` and `v ∈ C`, every vertex on `hT.uniquePath a v` is in `C`!
    have hC_convex : ∀ (a b : {u // u ∈ T.vertices}), a.1 ∈ C → b.1 ∈ C →
        ∀ z ∈ (hT.uniquePath a b).support, z.1 ∈ C := by
      intro a b ha hb z hz
      obtain ⟨q⟩ := hC_tree.1.preconnected ⟨a, ha⟩ ⟨b, hb⟩
      let q' := q.toPath
      let embC := SimpleGraph.Embedding.induce (G := T.induced)
        {v : {u // u ∈ T.vertices} | v.1 ∈ C}
      have hae : embC.toHom ⟨a, ha⟩ = a := rfl
      have hbe : embC.toHom ⟨b, hb⟩ = b := rfl
      let qp : T.induced.Walk a b := (q'.1.map embC.toHom).copy hae hbe
      have hmap_path : qp.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        dsimp only [qp]
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
        exact q'.2.support_nodup.map embC.injective
      have hup : qp = hT.uniquePath a b := hT.uniquePath_eq_of_isPath hmap_path
      rw [← hup] at hz
      dsimp only [qp] at hz
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨z', _, rfl⟩
      exact z'.2
    rcases hvOut with hL_sec | hR_sec
    · have hi0_C : (pV i0 hi0_lt).1 ∈ C := (hmem_C _).mpr (Or.inl ⟨0, Nat.zero_le _, by
        simpa using (List.getD_eq_getElem path 0 hi0_lt).symm⟩)
      exact hnot_left (hC_convex (pV i0 hi0_lt) v hi0_C hvC _ hL_sec)
    · have hiN_C : (pV iN (by omega)).1 ∈ C := (hmem_C _).mpr (Or.inl ⟨L, le_rfl, by
        change path[iN]'(by omega) = path.getD (i0 + L) 0
        rw [List.getD_eq_getElem path 0 (by omega)]; congr 1; omega⟩)
      exact hnot_right (hC_convex (pV iN (by omega)) v hiN_C hvC _ hR_sec)
  -- Helper: any vertex `v ∉ caseHOut` either lies on spine `pV (i0 + p)` (`0 ≤ p ≤ L`) OR lies
  -- on an off-path ray of length `≤ d` attached to some `pV (i0 + p)` (`0 ≤ p ≤ L`).
  have hnonOut_cases : ∀ v : {u // u ∈ T.vertices}, ¬caseHOut hT hw v →
      (∃ (p : ℕ) (_ : p ≤ L), v = pV (i0 + p) (by omega)) ∨
      (∃ (p : ℕ) (_ : p ≤ L), ∃ w : {u // u ∈ T.vertices},
        T.induced.Adj (pV (i0 + p) (by omega)) w ∧
        w ≠ pV (i0 + p - 1) (by omega) ∧ w ≠ pV (i0 + p + 1) (by omega) ∧
        v ∈ hT.sector (pV (i0 + p) (by omega)) w ∧
        ∃ a ≤ d, IsRayNbrLen T.induced (pV (i0 + p) (by omega)) w a) := by
    intro v hv_nOut
    let Sp : Finset (Fin (L + 1)) := Finset.univ
    obtain ⟨p, _, hp_min⟩ := Finset.exists_min_image Sp
      (fun q : Fin (L + 1) => T.induced.dist (pV (i0 + q.1) (by omega)) v)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    by_cases hv_eq : v = pV (i0 + p.1) (by omega)
    · exact Or.inl ⟨p.1, by omega, hv_eq⟩
    · right
      set u := pV (i0 + p.1) (by omega)
      set q := hT.uniquePath u v
      have hq_pos : 0 < q.length := by
        rw [hT.uniquePath_length_eq_dist]
        exact hT.1.pos_dist_of_ne (Ne.symm hv_eq)
      set w := q.getVert 1
      have huw : T.induced.Adj u w := by
        simpa [w, SimpleGraph.Walk.getVert_zero] using q.adj_getVert_succ hq_pos
      have hv_sec : v ∈ hT.sector u w := by
        rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def]
        exact q.getVert_mem_support 1
      have hne_prev : w ≠ pV (i0 + p.1 - 1) (by omega) := by
        intro hweq
        by_cases hp0 : p.1 = 0
        · apply hv_nOut; left
          have hu0 : u = pV i0 hi0_lt := Subtype.ext (by dsimp only [u, pV]; congr 1; omega)
          have hw0 : w = pV (i0 - 1) (by omega) :=
            Subtype.ext (by rw [hweq]; dsimp only [pV]; congr 1; omega)
          rwa [hu0, hw0] at hv_sec
        · have hdist_drop : T.induced.dist w v + 1 = T.induced.dist u v := by
            have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hv_sec
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr huw] at h1; omega
          have hmin := hp_min ⟨p.1 - 1, by omega⟩ (Finset.mem_univ _)
          have heq' : pV (i0 + (p.1 - 1)) (by omega) = w :=
            Subtype.ext (by rw [hweq]; dsimp only [pV]; congr 1; omega)
          rw [heq'] at hmin; omega
      have hne_next : w ≠ pV (i0 + p.1 + 1) (by omega) := by
        intro hweq
        by_cases hpL : p.1 = L
        · apply hv_nOut; right
          have huL : u = pV iN (by omega) := Subtype.ext (by dsimp only [u, pV]; congr 1; omega)
          have hwL : w = pV (iN + 1) hiN_lt :=
            Subtype.ext (by rw [hweq]; dsimp only [pV]; congr 1; omega)
          rwa [huL, hwL] at hv_sec
        · have hdist_drop : T.induced.dist w v + 1 = T.induced.dist u v := by
            have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hv_sec
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr huw] at h1; omega
          have hmin := hp_min ⟨p.1 + 1, by omega⟩ (Finset.mem_univ _)
          have heq' : pV (i0 + (p.1 + 1)) (by omega) = w :=
            Subtype.ext (by rw [hweq]; dsimp only [pV]; congr 1)
          rw [heq'] at hmin; omega
      have hhal_u := hw.hhal (i0 + p.1) (by omega) (by omega)
      rw [List.getD_eq_getElem path 0 (by omega)] at hhal_u
      have hdeg_ge3 : 3 ≤ (treeNbrs T (path[i0 + p.1]'(by omega))).length := by
        have hm1 : path[i0 + p.1 - 1]'(by omega) ∈ treeNbrs T (path[i0 + p.1]'(by omega)) :=
          (mem_treeNbrs_iff T _ _).mpr ⟨hw.hpath_mem _ (List.getElem_mem _), by
            have h := hw.hpath_adj (i0 + p.1 - 1) (by omega)
            have h' : path[i0 + p.1 - 1 + 1]'(by omega) = path[i0 + p.1]'(by omega) := by
              congr 1; omega
            rw [h'] at h
            exact h.symm⟩
        have hm2 : path[i0 + p.1 + 1]'(by omega) ∈ treeNbrs T (path[i0 + p.1]'(by omega)) :=
          (mem_treeNbrs_iff T _ _).mpr ⟨hw.hpath_mem _ (List.getElem_mem _),
            hw.hpath_adj (i0 + p.1) (by omega)⟩
        have hm3 : w.1 ∈ treeNbrs T (path[i0 + p.1]'(by omega)) :=
          (mem_treeNbrs_iff T _ _).mpr ⟨w.2, huw⟩
        have hne12 : path[i0 + p.1 - 1]'(by omega) ≠ path[i0 + p.1 + 1]'(by omega) :=
          fun h => by have := hw.hpath_nd.getElem_inj_iff.mp h; omega
        have hne31 : w.1 ≠ path[i0 + p.1 - 1]'(by omega) := fun h => hne_prev (Subtype.ext h)
        have hne32 : w.1 ≠ path[i0 + p.1 + 1]'(by omega) := fun h => hne_next (Subtype.ext h)
        have hsub : ({path[i0 + p.1 - 1]'(by omega), path[i0 + p.1 + 1]'(by omega), w.1} :
            Finset ℕ) ⊆ (treeNbrs T (path[i0 + p.1]'(by omega))).toFinset := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [List.mem_toFinset]
          rcases hz with rfl | rfl | rfl <;> assumption
        have hcard3 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne12, hne31.symm⟩),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_singleton]; exact hne32.symm),
          Finset.card_singleton,
          List.toFinset_card_of_nodup (treeNbrs_nodup T _)] at hcard3
        exact hcard3
      rcases hhal_u with h2 | ⟨_, hoff⟩
      · omega
      · obtain ⟨r, hr_eq, hr_len⟩ := hoff w.1 ((mem_treeNbrs_iff T _ _).mpr ⟨w.2, huw⟩)
          (by rw [List.getD_eq_getElem path 0 (by omega)]; exact fun h => hne_prev (Subtype.ext h))
          (by rw [List.getD_eq_getElem path 0 (by omega)]; exact fun h => hne_next (Subtype.ext h))
        have hray_w : IsRayNbrLen T.induced u w (r.length - 1) :=
          (rayEndLen_eq_some_props hT (pV (i0 + p.1) (by omega)).2 w.2 hr_eq).1
        exact ⟨p.1, by omega, w, huw, hne_prev, hne_next, hv_sec, r.length - 1, by omega, hray_w⟩
  -- Helper: extract `IsSource` from `IsRayNbrLen`.
  have hsrc_of_ray : ∀ {u w a}, IsRayNbrLen T.induced u w a → IsSource T.induced u := by
    intro u w a hr; rcases hr.2 with ⟨_, _, hp, _⟩; exact hp.2.1
  -- Helper: NO spine vertex `pV (i0 + p)` (`0 ≤ p ≤ L`) is a fork of `T`!
  have hspine_not_fork : ∀ p (hp : p ≤ L), ¬IsFork T.induced (pV (i0 + p) (by omega)) := by
    intro p hp hf
    by_cases hp0 : p = 0
    · subst hp0
      have hnf := hw.hclosed.1
      rw [← hi0, List.getD_eq_getElem path 0 hi0_lt] at hnf
      have hf' : IsFork T.induced (pV i0 hi0_lt) := by simpa using hf
      exact hnf ((isForkBool_eq_true_iff hT (pV i0 hi0_lt).2).mpr hf')
    · by_cases hpL : p = L
      · subst hpL
        have hnf := hw.hclosed.2
        rw [← hN, ← hiN, List.getD_eq_getElem path 0 (by omega)] at hnf
        have hf' : IsFork T.induced (pV iN (by omega)) := by
          have heq : pV (i0 + L) (by omega) = pV iN (by omega) :=
            Subtype.ext (by dsimp only [pV]; congr 1)
          rwa [heq] at hf
        exact hnf ((isForkBool_eq_true_iff hT (pV iN (by omega)).2).mpr hf')
      · have hnr_l : ¬IsRayNbr T.induced (pV (i0 + p) (by omega)) (pV (i0 + p - 1) (by omega)) := by
          have hadj_l : T.induced.Adj (pV (i0 + p) (by omega)) (pV (i0 + p - 1) (by omega)) := by
            have h := hpV_adj (i0 + p - 1) (by omega)
            change T.toSimpleGraph.Adj _ _
            have h' : T.toSimpleGraph.Adj (path[i0 + p - 1]'(by omega))
                (path[i0 + p]'(by omega)) := by
              simpa [pV, show i0 + p - 1 + 1 = i0 + p by omega] using h
            exact h'.symm
          intro hray_l
          have h2 := ((isRayNbr_iff_sector hT hf.1 hadj_l).mp hray_l) (pV i0 hi0_lt) (by
            rw [SimpleGraph.IsTree.mem_sector_iff,
              SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
            rw [hpV_uniquePath_dist (i0 + p) (i0 + p - 1) _ _,
              hpV_uniquePath_dist (i0 + p - 1) i0 _ _,
              hpV_uniquePath_dist (i0 + p) i0 _ _]
            by_cases hp1 : p = 1
            · subst hp1; simp [show i0 + 1 - 1 = i0 by omega]
            · simp only [show ¬(i0 + p ≤ i0 + p - 1) by omega,
                show ¬(i0 + p - 1 ≤ i0) by omega, show ¬(i0 + p ≤ i0) by omega, ↓reduceIte]
              omega)
          omega
        have hnr_r : ¬IsRayNbr T.induced (pV (i0 + p) (by omega)) (pV (i0 + p + 1) (by omega)) := by
          have hadj_r := hpV_adj (i0 + p) (by omega)
          intro hray_r
          have h2 := ((isRayNbr_iff_sector hT hf.1 hadj_r).mp hray_r) (pV iN (by omega)) (by
            rw [SimpleGraph.IsTree.mem_sector_iff,
              SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq]
            rw [hpV_uniquePath_dist (i0 + p) (i0 + p + 1) _ _,
              hpV_uniquePath_dist (i0 + p + 1) iN _ _,
              hpV_uniquePath_dist (i0 + p) iN _ _]
            simp only [show i0 + p ≤ i0 + p + 1 by omega, show i0 + p + 1 ≤ iN by omega,
              show i0 + p ≤ iN by omega, ↓reduceIte]
            omega)
          omega
        have hadj_l : T.induced.Adj (pV (i0 + p) (by omega)) (pV (i0 + p - 1) (by omega)) := by
          have h := hpV_adj (i0 + p - 1) (by omega)
          change T.toSimpleGraph.Adj _ _
          have h' : T.toSimpleGraph.Adj (path[i0 + p - 1]'(by omega))
              (path[i0 + p]'(by omega)) := by
            simpa [pV, show i0 + p - 1 + 1 = i0 + p by omega] using h
          exact h'.symm
        have hadj_r := hpV_adj (i0 + p) (by omega)
        have hne_lr : pV (i0 + p - 1) (by omega) ≠ pV (i0 + p + 1) (by omega) := fun h => by
          have := hpV_inj _ _ _ _ h; omega
        have hsub : ({pV (i0 + p - 1) (by omega), pV (i0 + p + 1) (by omega)} :
            Finset {u // u ∈ T.vertices}) ⊆
            (T.induced.neighborFinset (pV (i0 + p) (by omega))).filter
              (fun w => ¬IsRayNbr T.induced (pV (i0 + p) (by omega)) w) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact ⟨hadj_l, hnr_l⟩
          · exact ⟨hadj_r, hnr_r⟩
        have hge2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne_lr, ← degnl_eq_card_filter T.induced] at hge2
        have := hf.2; omega
  -- Part 2: every fork of `T` lies in `caseHOut`!
  have hfork_out : ∀ v, IsFork T.induced v → caseHOut hT hw v := by
    intro v hfv
    by_contra hnot
    rcases hnonOut_cases v hnot with ⟨p, hp, rfl⟩ | ⟨p, hp, w, huw, _, _, hv_sec, a, _, hray⟩
    · exact hspine_not_fork p hp hfv
    · have hsrc := hsrc_of_ray hray
      have hdeg2 := ((isRayNbrLen_iff_sector hT hsrc huw a).mp hray).1 v hv_sec
      have h3 : 3 ≤ T.induced.degree v := hfv.1
      omega
  -- Part 3: every ray of length `> d` in `T` lies entirely in `caseHOut`!
  have hray_out : ∀ u w a, d < a → IsRayNbrLen T.induced u w a →
      caseHOut hT hw u ∧ caseHOut hT hw w ∧ ∀ z ∈ hT.sector u w, caseHOut hT hw z :=
    caseHWitness_ray_out_aux hT hw hL_eq hi0_pos h0_lt_N hiN_lt hpV_uniquePath_dist
      hdeg_i0 hdeg_iN hnonOut_cases hspine_not_fork
  exact ⟨hout_nc, hfork_out, hray_out, hC_tree, hcross_spine⟩

end CaseHStructure

end Papers.arxiv_2301_01696
