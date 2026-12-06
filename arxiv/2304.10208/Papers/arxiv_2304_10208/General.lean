module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Stawiski, "A note on the 1-2-3
   Theorem for infinite graphs", arXiv:2304.10208, https://arxiv.org/abs/2304.10208v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall
public import Papers.arxiv_2304_10208.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.Compactness.InverseSystem

/-!
# General Compactness Extensions for Infinitary Total List Weightings

Formalization of Section 2 (`\section{General result}`) of Marcin Stawiski,
*A note on the 1-2-3 Theorem for infinite graphs* (`arXiv:2304.10208`, `arXiv:2304.10208v1`),
proved in Lean under standard Lean axioms.

This module proves:
1. One-step isolated-edge-free finite superset augmentation
   (`exists_finite_superset_hasNoIsolatedEdge`).
2. The locally finite extension lemma (`\label{lem}`, `main.tex` lines 88–96) via sequential
   König compactness (`TauCeti.exists_forall_map_succ_eq_of_finite`) over closed metric balls
   `H.closedBallSet v (k + 2)` of radius `≥ 2` on each infinite connected component, both for
   finite induced subgraphs without isolated edges (`lem_locallyFinite_of_hasNoIsolatedEdge`) and
   for finite induced subgraphs not isomorphic to $K_2$ (`lem_locallyFinite`).
3. The general compactness extension theorem (`\label{thm:general}`, `main.tex` lines 80–81 and
   98–110) via Tychonoff product compactness over discrete finite list fibers restricting closed
   separation constraints to edges whose two endpoints both have finite degree
   (`thm_general_of_hasNoIsolatedEdge`, `thm_general_of_hasNoIsolatedEdge_of_bound`, `thm_general`,
   `thm_general_of_bound`).

## Main declarations

- `Papers.arxiv_2304_10208.exists_finite_superset_hasNoIsolatedEdge`: every finite vertex subset
  of a graph without isolated edges extends to a finite superset inducing no isolated edges.
- `Papers.arxiv_2304_10208.lem_locallyFinite_of_hasNoIsolatedEdge`,
  `Papers.arxiv_2304_10208.lem_locallyFinite`: König ball-compactness extension for locally
  finite graphs.
- `Papers.arxiv_2304_10208.thm_general_of_hasNoIsolatedEdge`,
  `Papers.arxiv_2304_10208.thm_general_of_hasNoIsolatedEdge_of_bound`,
  `Papers.arxiv_2304_10208.thm_general`,
  `Papers.arxiv_2304_10208.thm_general_of_bound`: general compactness extension for arbitrary
  graphs.

## Source correspondence

Corresponds to Section 2 (`\section{General result}`, lines 80–81 and 85–110) of
`main.tex` (`arXiv:2304.10208v1`):
- `\label{lem}` (lines 88–96): `lem_locallyFinite` and sharpened variant
  `lem_locallyFinite_of_hasNoIsolatedEdge`.
- `\label{thm:general}` (lines 80–81, 98–110): `thm_general`, `thm_general_of_bound`, and
  sharpened variants `thm_general_of_hasNoIsolatedEdge`,
  `thm_general_of_hasNoIsolatedEdge_of_bound`.

## Formalization Notes

See `Papers/arxiv_2304_10208/Errata.lean` for the counterexample to the intermediate
vertex-splitting step in lines 103–108 of the proof of `\label{thm:general}` (repaired here by
proving `\label{thm:general}` directly via Tychonoff compactness over finite-degree edges) and the
disconnected $K_2 \sqcup K_1$ induced-subgraph note motivating `thm_general_of_hasNoIsolatedEdge`.
-/

public section

open scoped Finset Cardinal

namespace Papers.arxiv_2304_10208

universe u

/-! ### 1. Finite Superset Augmentation Avoiding Isolated Edges -/

/-- Every finite vertex subset `B` of a graph without isolated edges extends to a finite superset
`S ⊇ B` whose induced subgraph `G[S]` also has no isolated edge. -/
theorem exists_finite_superset_hasNoIsolatedEdge {V : Type*} {G : SimpleGraph V}
    (hno : G.HasNoIsolatedEdge) (B : Finset V) :
    ∃ S : Finset V, B ⊆ S ∧ (G.induce (S : Set V)).HasNoIsolatedEdge := by
  classical
  have hadj_ex : ∀ u v : V, G.Adj u v →
      ∃ w : V, (w ≠ v ∧ G.Adj u w) ∨ (w ≠ u ∧ G.Adj v w) := fun u v huv ↦ by
    rcases (SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_exists_other_adj G).mp hno u v huv with
      ⟨w, hw⟩ | ⟨w, hw⟩
    · exact ⟨w, Or.inl hw⟩
    · exact ⟨w, Or.inr hw⟩
  let witness (p : V × V) : Finset V :=
    if h : G.Adj p.1 p.2 then {(hadj_ex p.1 p.2 h).choose} else ∅
  let S : Finset V := B ∪ (B ×ˢ B).biUnion witness
  refine ⟨S, Finset.subset_union_left, ?_⟩
  have hnotB : ∀ x y : (S : Set V), G.Adj x.1 y.1 → x.1 ∉ B →
      (∃ z : (S : Set V), z ≠ y ∧ (G.induce (S : Set V)).Adj x z) ∨
        (∃ z : (S : Set V), z ≠ x ∧ (G.induce (S : Set V)).Adj y z) := fun x y _ hxB ↦ by
    rcases Finset.mem_union.mp x.2 with hbad | hxU
    · exact absurd hbad hxB
    · obtain ⟨p, hpB, hxp⟩ := Finset.mem_biUnion.mp hxU
      rcases Finset.mem_product.mp hpB with ⟨hp1B, hp2B⟩
      have hpadj : G.Adj p.1 p.2 := by by_contra hnot; simp [witness, hnot] at hxp
      have hxw : x.1 = (hadj_ex p.1 p.2 hpadj).choose := by simpa [witness, hpadj] using hxp
      have hw_spec := (hadj_ex p.1 p.2 hpadj).choose_spec
      rw [← hxw] at hw_spec
      rcases hw_spec with ⟨_, hp1x⟩ | ⟨_, hp2x⟩
      · by_cases hyp1 : y.1 = p.1
        · exact Or.inr ⟨⟨p.2, Finset.mem_union_left _ hp2B⟩,
            fun heq ↦ hxB (congrArg Subtype.val heq ▸ hp2B),
            show G.Adj y.1 p.2 from hyp1.symm ▸ hpadj⟩
        · exact Or.inl ⟨⟨p.1, Finset.mem_union_left _ hp1B⟩,
            fun heq ↦ hyp1 (congrArg Subtype.val heq).symm, hp1x.symm⟩
      · by_cases hyp2 : y.1 = p.2
        · exact Or.inr ⟨⟨p.1, Finset.mem_union_left _ hp1B⟩,
            fun heq ↦ hxB (congrArg Subtype.val heq ▸ hp1B),
            show G.Adj y.1 p.1 from hyp2.symm ▸ hpadj.symm⟩
        · exact Or.inl ⟨⟨p.2, Finset.mem_union_left _ hp2B⟩,
            fun heq ↦ hyp2 (congrArg Subtype.val heq).symm, hp2x.symm⟩
  rw [SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  intro a b hab
  by_cases haB : a.1 ∈ B
  · by_cases hbB : b.1 ∈ B
    · have hab' : G.Adj a.1 b.1 := hab
      have hwS : (hadj_ex a.1 b.1 hab').choose ∈ S := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(a.1, b.1), Finset.mem_product.mpr ⟨haB, hbB⟩, by
          dsimp only [witness]; rw [dite_eq_left hab']; exact Finset.mem_singleton_self _⟩)
      rcases (hadj_ex a.1 b.1 hab').choose_spec with ⟨hwb, haw⟩ | ⟨hwa, hbw⟩
      · exact Or.inl ⟨⟨_, hwS⟩, fun heq ↦ hwb (congrArg Subtype.val heq), haw⟩
      · exact Or.inr ⟨⟨_, hwS⟩, fun heq ↦ hwa (congrArg Subtype.val heq), hbw⟩
    · exact (hnotB b a hab.symm hbB).symm
  · exact hnotB a b hab haB

/-! ### 2. Closed-Ball Geometry and Induced-Degree Helpers -/

private lemma three_le_natCard_closedBallSet_of_connected_infinite {W : Type*}
    {H : SimpleGraph W} (hconn : H.Connected) (hlf : H.IsLocallyFinite) (hinf : Infinite W)
    (v : W) {r : ℕ} (hr : 2 ≤ r) : 3 ≤ Nat.card (H.closedBallSet v r) := by
  have hstep : ∃ z ∈ H.closedBallSet v 2, z ∉ H.closedBallSet v 1 := by
    by_contra hsub
    push Not at hsub
    have hball_le : ∀ n : ℕ, H.closedBallSet v n ⊆ H.closedBallSet v 1 := fun n ↦ by
      induction n with
      | zero => exact H.closedBallSet_mono v (Nat.zero_le 1)
      | succ n ih =>
        rcases n with _ | _
        · exact Set.Subset.rfl
        · rw [H.closedBallSet_succ_eq_biUnion]; intro z hz
          rcases Set.mem_iUnion₂.mp hz with ⟨w, hw, hzw⟩
          exact hsub z (by
            rw [H.closedBallSet_succ_eq_biUnion]; exact Set.mem_iUnion₂.mpr ⟨w, ih hw, hzw⟩)
    exact Set.infinite_univ ((hlf.finite_closedBallSet v 1).subset fun w _ ↦
      hball_le (H.dist v w) (by rw [SimpleGraph.mem_closedBallSet, (hconn v w).coe_dist_eq_edist]))
  obtain ⟨z, hz2, hz1⟩ := hstep
  have hz2' := hz2
  rw [H.closedBallSet_succ_eq_biUnion] at hz2'
  rcases Set.mem_iUnion₂.mp hz2' with ⟨y, hy1, hzy⟩
  have hzy_ne : y ≠ z := fun heq ↦ hz1 (heq ▸ hy1)
  have hadj : H.Adj y z := (Set.mem_insert_iff.mp hzy).resolve_left hzy_ne.symm
  have hy_ne_v : y ≠ v := fun heq ↦ hz1 (by
    rw [SimpleGraph.mem_closedBallSet]
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr (heq ▸ hadj)).le)
  have hz_ne_v : z ≠ v := fun heq ↦ hz1 (by simp [heq])
  have hcard2 : 3 ≤ Nat.card (H.closedBallSet v 2) := by
    let f : Fin 3 → H.closedBallSet v 2
      | 0 => ⟨v, H.closedBallSet_mono v (Nat.zero_le 2) (by simp)⟩
      | 1 => ⟨y, H.closedBallSet_mono v (Nat.le_succ 1) hy1⟩
      | 2 => ⟨z, hz2⟩
    have hinj : Function.Injective f := fun i j hij ↦ by
      have hv : ∀ {a b : H.closedBallSet v 2}, a = b → a.1 = b.1 := congrArg Subtype.val
      fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first | rfl | exact absurd (hv hij) hy_ne_v | exact absurd (hv hij).symm hy_ne_v |
        exact absurd (hv hij) hz_ne_v | exact absurd (hv hij).symm hz_ne_v |
        exact absurd (hv hij) hzy_ne | exact absurd (hv hij).symm hzy_ne
    have _ : Finite (H.closedBallSet v 2) := (hlf.finite_closedBallSet v 2).to_subtype
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hinj
  have _ : Finite (H.closedBallSet v r) := (hlf.finite_closedBallSet v r).to_subtype
  exact hcard2.trans (Nat.card_le_card_of_injective
    (fun x : H.closedBallSet v 2 ↦ (⟨x.1, H.closedBallSet_mono v hr x.2⟩ : H.closedBallSet v r))
    (fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)))

private lemma hasNoIsolatedEdge_of_connected_three_le {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 3 ≤ Nat.card W) : H.HasNoIsolatedEdge := by
  intro c ⟨φ⟩
  obtain ⟨u, hu⟩ := c.nonempty_supp
  have hbij : Function.Bijective (Subtype.val : c.supp → W) := ⟨Subtype.val_injective, fun w ↦
    ⟨⟨w, (c.mem_supp_iff w).mpr
      ((SimpleGraph.ConnectedComponent.sound (hconn u w)).symm.trans
        ((c.mem_supp_iff u).mp hu))⟩, rfl⟩⟩
  have hw2 : Nat.card W = 2 := (Nat.card_eq_of_bijective _ hbij).symm.trans
    (by simpa [Nat.card_fin] using Nat.card_congr φ.toEquiv : Nat.card (c.supp : Type _) = 2)
  omega

private def induceFinsetIsoInduceSet {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hfin : S.Finite) : G.induce S ≃g G.induce (hfin.toFinset : Set V) where
  toEquiv := ⟨fun x ↦ ⟨x.1, hfin.mem_toFinset.mpr x.2⟩,
    fun x ↦ ⟨x.1, hfin.mem_toFinset.mp x.2⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  map_rel_iff' := Iff.rfl

private lemma hasNoIsolatedEdge_induce_component {V : Type*} {G : SimpleGraph V}
    (hno : G.HasNoIsolatedEdge) (c : G.ConnectedComponent) :
    (G.induce c.supp).HasNoIsolatedEdge := by
  intro d ⟨φ⟩
  have hconn : (G.induce c.supp).Connected := c.connected_toSimpleGraph
  obtain ⟨u, hu⟩ := d.nonempty_supp
  let eqv : d.supp ≃ c.supp := Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun x ↦
    ⟨⟨x, (d.mem_supp_iff x).mpr
      ((SimpleGraph.ConnectedComponent.sound (hconn u x)).symm.trans
        ((d.mem_supp_iff u).mp hu))⟩, rfl⟩⟩
  exact hno c ⟨(SimpleGraph.Iso.symm ⟨eqv, fun {_ _} ↦ Iff.rfl⟩).trans φ⟩

private lemma closedBallSet_mem_succ_of_adj {W : Type*} {H : SimpleGraph W}
    {v x w : W} {r : ℕ} (hx : x ∈ H.closedBallSet v r) (hadj : H.Adj x w) :
    w ∈ H.closedBallSet v (r + 1) := by
  rw [H.closedBallSet_succ_eq_biUnion]
  exact Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_insert_of_mem _ hadj⟩

private lemma restrictEdgeLists_mapEdgeSet_eq {V W M : Type*} {G : SimpleGraph V}
    {S : Set V} {K : SimpleGraph W} (L_E : G.edgeSet → Finset M)
    (e : K ≃g G.induce S) (f : K →g G) (hf : ∀ x : W, f x = (e x).1) :
    (fun ed : K.edgeSet ↦ SimpleGraph.restrictEdgeLists G L_E S (e.toHom.mapEdgeSet ed)) =
      fun ed ↦ L_E (f.mapEdgeSet ed) := by
  funext ⟨ed, _⟩
  refine congrArg L_E (Subtype.ext ?_)
  induction ed using Sym2.inductionOn with
  | _ x y => simp [hf]

private lemma cardinalWeightedDegree_eq_induce_weightedDegree {V : Type u} {G : SimpleGraph V}
    {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    (ω₁ : G.TotalWeighting ℕ) (ω₂ : (G.induce S).TotalWeighting ℕ)
    {z : V} (hzS : z ∈ S) (hzf : (G.neighborSet z).Finite)
    (hN : ∀ w, G.Adj z w → w ∈ S) (hv : ω₁.vertex z = ω₂.vertex ⟨z, hzS⟩)
    (he : ∀ w, ∀ h : G.Adj z w, ω₁.edge.get z w h = ω₂.edge.get ⟨z, hzS⟩ ⟨w, hN w h⟩ h) :
    cardinalWeightedDegree ω₁ z = (ω₂.weightedDegree ⟨z, hzS⟩ : Cardinal.{u}) := by
  rw [cardinalWeightedDegree_eq_natCast_of_finite ω₁ hzf,
    SimpleGraph.TotalWeighting.weightedDegree_def, hv]
  congr 2
  rw [SimpleGraph.EdgeLabeling.weightedDegree_def]
  refine Finset.sum_bij
    (fun w _ ↦ ⟨⟨w.1, hN w.1 (hzf.mem_toFinset.mp w.2)⟩,
      ((G.induce S).mem_neighborFinset _ _).mpr (hzf.mem_toFinset.mp w.2)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ by simp only [Subtype.ext_iff] at h ⊢; exact h)
    (fun w _ ↦ ⟨⟨w.1.1, hzf.mem_toFinset.mpr (((G.induce S).mem_neighborFinset _ _).mp w.2)⟩,
      Finset.mem_attach _ _, Subtype.ext (Subtype.ext rfl)⟩)
    (fun w _ ↦ he w.1 (hzf.mem_toFinset.mp w.2))

/-! ### 3. Locally Finite König Ball-Compactness Lemma -/

/-- Locally finite compactness extension from finite induced subgraphs without isolated edges:
if `G` is locally finite with no isolated edge and every finite induced subgraph of `G` without
isolated edges admits a total list weighting from the restricted lists, then `G` admits an
infinitary total list weighting (`\label{lem}`, `main.tex` lines 88–96). -/
theorem lem_locallyFinite_of_hasNoIsolatedEdge {V : Type u} {G : SimpleGraph V}
    (hlf : G.IsLocallyFinite) (hno : G.HasNoIsolatedEdge)
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hfin : ∀ S : Finset V, (G.induce (S : Set V)).HasNoIsolatedEdge →
      (G.induce (S : Set V)).HasTotalListWeighting
        (SimpleGraph.restrictVertexLists L_V (S : Set V))
        (SimpleGraph.restrictEdgeLists G L_E (S : Set V))) :
    HasInfTotalListWeighting G L_V L_E := by
  classical
  rw [hasInfTotalListWeighting_iff_forall_connectedComponent]
  intro c
  let H := G.induce c.supp
  have hH_conn : H.Connected := c.connected_toSimpleGraph
  have hH_lf : H.IsLocallyFinite := hlf.induce c.supp
  by_cases hc_fin : c.supp.Finite
  · have _ : Finite c.supp := hc_fin.to_subtype
    rw [hasInfTotalListWeighting_iff_hasTotalListWeighting]
    let e := induceFinsetIsoInduceSet (G := G) hc_fin
    have hS_no : (G.induce (hc_fin.toFinset : Set V)).HasNoIsolatedEdge :=
      e.hasNoIsolatedEdge_iff.mp (hasNoIsolatedEdge_induce_component hno c)
    have hbase := (e.hasTotalListWeighting_iff
      (SimpleGraph.restrictVertexLists L_V (hc_fin.toFinset : Set V))
      (SimpleGraph.restrictEdgeLists G L_E (hc_fin.toFinset : Set V))).mpr
      (hfin hc_fin.toFinset hS_no)
    rwa [restrictEdgeLists_mapEdgeSet_eq L_E e
      (SimpleGraph.Embedding.induce c.supp).toHom (fun _ ↦ rfl)] at hbase
  · have hH_inf : Infinite c.supp := Set.infinite_coe_iff.mpr hc_fin
    obtain ⟨v⟩ := hH_conn.nonempty
    let B (r : ℕ) := H.closedBallSet v r
    have hB_fin : ∀ r, (B r).Finite := fun r ↦ hH_lf.finite_closedBallSet v r
    let L_Vc : c.supp → Finset ℕ := fun x ↦ L_V x.1
    let L_Ec : H.edgeSet → Finset ℕ :=
      fun e ↦ L_E ((SimpleGraph.Embedding.induce c.supp).toHom.mapEdgeSet e)
    let _ (r : ℕ) : Fintype (B r) := (hB_fin r).fintype
    let _ (r : ℕ) : DecidableRel (H.induce (B r)).Adj := Classical.decRel _
    let S_type (k : ℕ) : Type u :=
      { ω : (H.induce (B (k + 2))).TotalWeighting ℕ //
        ω.IsFromLists (SimpleGraph.restrictVertexLists L_Vc (B (k + 2)))
          (SimpleGraph.restrictEdgeLists H L_Ec (B (k + 2))) ∧
          ∀ ⦃x y : B (k + 1)⦄, (H.induce (B (k + 1))).Adj x y →
            ω.weightedDegree ⟨x.1, H.closedBallSet_mono v (Nat.le_succ (k + 1)) x.2⟩ ≠
              ω.weightedDegree ⟨y.1, H.closedBallSet_mono v (Nat.le_succ (k + 1)) y.2⟩ }
    have hS_finite : ∀ k, Finite (S_type k) := fun k ↦ by
      have _ (x : B (k + 2)) : Finite (L_Vc x.1) := Finset.finite_toSet _
      have _ (e : (H.induce (B (k + 2))).edgeSet) :
          Finite (SimpleGraph.restrictEdgeLists H L_Ec (B (k + 2)) e) := Finset.finite_toSet _
      have _ : Fintype (H.induce (B (k + 2))).edgeSet := inferInstance
      let f : S_type k → (∀ x : B (k + 2), {n : ℕ // n ∈ L_Vc x.1}) ×
          (∀ e : (H.induce (B (k + 2))).edgeSet,
            {n : ℕ // n ∈ SimpleGraph.restrictEdgeLists H L_Ec (B (k + 2)) e}) :=
        fun ω ↦ (fun x ↦ ⟨ω.1.vertex x, ω.2.1.1 x⟩, fun e ↦ ⟨ω.1.edge e, ω.2.1.2 e⟩)
      refine Finite.of_injective f fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext
        (SimpleGraph.TotalWeighting.ext
          (funext fun x ↦ congrArg Subtype.val (congrFun (congrArg Prod.fst h) x))
          (funext fun e ↦ congrArg Subtype.val (congrFun (congrArg Prod.snd h) e)))
    have hS_nonempty : ∀ k, Nonempty (S_type k) := fun k ↦ by
      let S_fin : Finset V := (hB_fin (k + 2)).toFinset.image Subtype.val
      have hS_no : (H.induce (B (k + 2))).HasNoIsolatedEdge := by
        rw [← H.closedBallGraph_def v (k + 2)]
        exact hasNoIsolatedEdge_of_connected_three_le (H.connected_closedBallGraph v (k + 2))
          (three_le_natCard_closedBallSet_of_connected_infinite hH_conn hH_lf hH_inf v (by omega))
      let φ : H.induce (B (k + 2)) ≃g G.induce (S_fin : Set V) :=
        { toEquiv :=
            { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨x.1, (hB_fin (k + 2)).mem_toFinset.mpr x.2, rfl⟩)⟩
              invFun := fun y ↦ ⟨(Finset.mem_image.mp (Finset.mem_coe.mp y.2)).choose,
                (hB_fin (k + 2)).mem_toFinset.mp
                  (Finset.mem_image.mp (Finset.mem_coe.mp y.2)).choose_spec.1⟩
              left_inv := fun x ↦ Subtype.ext (Subtype.ext (Finset.mem_image.mp (Finset.mem_coe.mp
                (Finset.mem_coe.mpr (Finset.mem_image.mpr
                  ⟨x.1, (hB_fin (k + 2)).mem_toFinset.mpr x.2, rfl⟩)))).choose_spec.2)
              right_inv := fun y ↦
                Subtype.ext (Finset.mem_image.mp (Finset.mem_coe.mp y.2)).choose_spec.2 }
          map_rel_iff' := Iff.rfl }
      have hball := (φ.hasTotalListWeighting_iff
        (SimpleGraph.restrictVertexLists L_V (S_fin : Set V))
        (SimpleGraph.restrictEdgeLists G L_E (S_fin : Set V))).mpr
        (hfin S_fin (φ.hasNoIsolatedEdge_iff.mp hS_no))
      have hedge_eq : (fun ed : (H.induce (B (k + 2))).edgeSet ↦
          SimpleGraph.restrictEdgeLists G L_E (S_fin : Set V) (φ.toHom.mapEdgeSet ed)) =
          SimpleGraph.restrictEdgeLists H L_Ec (B (k + 2)) := by
        funext ⟨ed, _⟩; refine congrArg L_E (Subtype.ext ?_)
        induction ed using Sym2.inductionOn; rfl
      rw [hedge_eq] at hball
      obtain ⟨ω, hlists, hcol⟩ := SimpleGraph.hasTotalListWeighting_iff.mp hball
      exact ⟨⟨ω, hlists, fun x y hxy ↦ hcol hxy⟩⟩
    have hdeg_restrict : ∀ {r s : ℕ} (hrs : r + 1 ≤ s) (ω : (H.induce (B s)).TotalWeighting ℕ)
        (x : B r), (ω.pullback (H.induceHomOfLE (H.closedBallSet_mono v hrs)).toHom).weightedDegree
            ⟨x.1, H.closedBallSet_mono v (Nat.le_succ r) x.2⟩ = ω.weightedDegree
            ⟨x.1, H.closedBallSet_mono v (Nat.le_trans (Nat.le_succ r) hrs) x.2⟩ := by
      intro r s hrs ω x
      rw [SimpleGraph.TotalWeighting.weightedDegree_def,
        SimpleGraph.TotalWeighting.weightedDegree_def,
        SimpleGraph.TotalWeighting.pullback_vertex]
      congr 1
      rw [SimpleGraph.EdgeLabeling.weightedDegree_def, SimpleGraph.EdgeLabeling.weightedDegree_def]
      refine Finset.sum_bij (fun y _ ↦ ⟨⟨y.1.1, H.closedBallSet_mono v hrs y.1.2⟩,
          ((H.induce (B s)).mem_neighborFinset _ _).mpr
            (((H.induce (B (r + 1))).mem_neighborFinset _ _).mp y.2)⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ by simp only [Subtype.ext_iff] at h ⊢; exact h)
        (fun w _ ↦ have hadj : H.Adj x.1 w.1.1 := ((H.induce (B s)).mem_neighborFinset _ _).mp w.2
          ⟨⟨⟨w.1.1, closedBallSet_mem_succ_of_adj x.2 hadj⟩,
            ((H.induce (B (r + 1))).mem_neighborFinset _ _).mpr hadj⟩,
            Finset.mem_attach _ _, Subtype.ext (Subtype.ext rfl)⟩)
        (fun _ _ ↦ rfl)
    let β (k : ℕ) : S_type (k + 1) → S_type k := fun ω ↦
      let hle : k + 2 ≤ k + 1 + 2 := by omega
      let inc := H.induceHomOfLE (H.closedBallSet_mono v hle)
      ⟨ω.1.pullback inc.toHom, ⟨fun x ↦ ω.2.1.1 (inc x), fun ⟨e, he⟩ ↦ by
          have heq : (SimpleGraph.Embedding.induce (B (k + 2))).toHom.mapEdgeSet ⟨e, he⟩ =
              (SimpleGraph.Embedding.induce (B (k + 1 + 2))).toHom.mapEdgeSet
                (inc.toHom.mapEdgeSet ⟨e, he⟩) := by
            apply Subtype.ext; induction e using Sym2.inductionOn; rfl
          change ω.1.edge (inc.toHom.mapEdgeSet ⟨e, he⟩) ∈
            L_Ec ((SimpleGraph.Embedding.induce (B (k + 2))).toHom.mapEdgeSet ⟨e, he⟩)
          rw [heq]; exact ω.2.1.2 (inc.toHom.mapEdgeSet ⟨e, he⟩)⟩,
        fun x y hxy ↦ by
          change (ω.1.pullback inc.toHom).weightedDegree _ ≠
            (ω.1.pullback inc.toHom).weightedDegree _
          rw [hdeg_restrict hle ω.1 x, hdeg_restrict hle ω.1 y]
          exact ω.2.2 (x := ⟨x.1, H.closedBallSet_mono v (Nat.le_succ (k + 1)) x.2⟩)
            (y := ⟨y.1, H.closedBallSet_mono v (Nat.le_succ (k + 1)) y.2⟩) hxy⟩
    obtain ⟨seq, hseq⟩ := TauCeti.exists_forall_map_succ_eq_of_finite β
    have hcompat_v : ∀ m n (hmn : m ≤ n) (x : B (m + 2)),
        (seq n).1.vertex ⟨x.1, H.closedBallSet_mono v (Nat.add_le_add_right hmn 2) x.2⟩ =
          (seq m).1.vertex x := fun m n hmn x ↦ by
      induction hmn with
      | refl => rfl
      | @step n hmn ih =>
        exact (congrArg (fun s : S_type n ↦ s.1.vertex
          ⟨x.1, H.closedBallSet_mono v (Nat.add_le_add_right hmn 2) x.2⟩) (hseq n)).trans ih
    have hcompat_e : ∀ m n (hmn : m ≤ n) (x y : B (m + 2)) (h : H.Adj x.1 y.1),
        (seq n).1.edge.get ⟨x.1, H.closedBallSet_mono v (Nat.add_le_add_right hmn 2) x.2⟩
            ⟨y.1, H.closedBallSet_mono v (Nat.add_le_add_right hmn 2) y.2⟩ h =
          (seq m).1.edge.get x y h := fun m n hmn x y h ↦ by
      induction hmn with
      | refl => rfl
      | @step n hmn ih =>
        exact (congrArg (fun s : S_type n ↦ s.1.edge.get
          ⟨x.1, H.closedBallSet_mono v (Nat.add_le_add_right hmn 2) x.2⟩
          ⟨y.1, H.closedBallSet_mono v (Nat.add_le_add_right hmn 2) y.2⟩ h) (hseq n)).trans ih
    have hmem_ball : ∀ x : c.supp, x ∈ B (H.dist v x + 2) := fun x ↦
      H.closedBallSet_mono v (Nat.le_add_right _ 2)
        (by rw [SimpleGraph.mem_closedBallSet, (hH_conn v x).coe_dist_eq_edist])
    have hsym_aux : ∀ (x y : c.supp) (h : H.Adj x y) (r₁ r₂ : ℕ) (_ : r₁ = r₂)
        (hx₁ : x ∈ B (r₁ + 2)) (hy₁ : y ∈ B (r₁ + 2)) (hx₂ : x ∈ B (r₂ + 2))
        (hy₂ : y ∈ B (r₂ + 2)), (seq r₁).1.edge.get ⟨y, hy₁⟩ ⟨x, hx₁⟩ h.symm =
          (seq r₂).1.edge.get ⟨x, hx₂⟩ ⟨y, hy₂⟩ h := by
      rintro x y h r _ rfl _ _ _ _
      exact SimpleGraph.EdgeLabeling.get_comm (C := (seq r).1.edge) _ _ _
    let ω : H.TotalWeighting ℕ :=
      { vertex := fun x ↦ (seq (H.dist v x)).1.vertex ⟨x, hmem_ball x⟩
        edge := SimpleGraph.EdgeLabeling.mk (fun x y h ↦ let r := max (H.dist v x) (H.dist v y)
            (seq r).1.edge.get
              ⟨x, H.closedBallSet_mono v (Nat.add_le_add_right (le_max_left _ _) 2) (hmem_ball x)⟩
              ⟨y, H.closedBallSet_mono v (Nat.add_le_add_right (le_max_right _ _) 2) (hmem_ball y)⟩
              h)
          (fun x y h ↦ hsym_aux x y h _ _ (max_comm _ _) _ _ _ _) }
    have hω_v : ∀ r (x : B (r + 2)), ω.vertex x.1 = (seq r).1.vertex x := fun r x ↦
      (hcompat_v _ (max (H.dist v x.1) r) (le_max_left _ _) ⟨x.1, hmem_ball x.1⟩).symm.trans
        (hcompat_v r _ (le_max_right _ _) x)
    have hω_e : ∀ r (x y : B (r + 2)) (h : H.Adj x.1 y.1),
        ω.edge.get x.1 y.1 h = (seq r).1.edge.get x y h := fun r x y h ↦ by
      dsimp only [ω, SimpleGraph.EdgeLabeling.get_mk]
      exact (hcompat_e _ (max (max (H.dist v x.1) (H.dist v y.1)) r) (le_max_left _ _)
        ⟨x.1, H.closedBallSet_mono v (Nat.add_le_add_right (le_max_left _ _) 2) (hmem_ball x.1)⟩
        ⟨y.1, H.closedBallSet_mono v (Nat.add_le_add_right (le_max_right _ _) 2) (hmem_ball y.1)⟩
        h).symm.trans (hcompat_e r _ (le_max_right _ _) x y h)
    have hω_deg : ∀ r (x : B (r + 1)), cardinalWeightedDegree ω x.1 = ((seq r).1.weightedDegree
        ⟨x.1, H.closedBallSet_mono v (Nat.le_succ (r + 1)) x.2⟩ : Cardinal.{u}) := fun r x ↦
      cardinalWeightedDegree_eq_induce_weightedDegree ω (seq r).1
        (H.closedBallSet_mono v (Nat.le_succ (r + 1)) x.2) (hH_lf x.1)
        (fun _ hadj ↦ closedBallSet_mem_succ_of_adj x.2 hadj)
        (hω_v r ⟨x.1, H.closedBallSet_mono v (Nat.le_succ (r + 1)) x.2⟩)
        (fun w hadj ↦ hω_e r ⟨x.1, H.closedBallSet_mono v (Nat.le_succ (r + 1)) x.2⟩
          ⟨w, closedBallSet_mem_succ_of_adj x.2 hadj⟩ hadj)
    rw [hasInfTotalListWeighting_iff]
    refine ⟨ω, ⟨fun x ↦ (seq (H.dist v x)).2.1.1 ⟨x, hmem_ball x⟩, ?_⟩,
      isInfTotalColoring_iff.mpr fun x y hxy ↦ ?_⟩
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        exact (seq (max (H.dist v x) (H.dist v y))).2.1.2 ⟨s(
          ⟨x, H.closedBallSet_mono v (Nat.add_le_add_right (le_max_left _ _) 2) (hmem_ball x)⟩,
          ⟨y, H.closedBallSet_mono v (Nat.add_le_add_right (le_max_right _ _) 2) (hmem_ball y)⟩),
          he⟩
    · let r := max (H.dist v x) (H.dist v y)
      have hxr : x ∈ B (r + 1) := H.closedBallSet_mono v
        (Nat.le_trans (le_max_left _ _) (Nat.le_succ r))
        (by rw [SimpleGraph.mem_closedBallSet, (hH_conn v x).coe_dist_eq_edist])
      have hyr : y ∈ B (r + 1) := H.closedBallSet_mono v
        (Nat.le_trans (le_max_right _ _) (Nat.le_succ r))
        (by rw [SimpleGraph.mem_closedBallSet, (hH_conn v y).coe_dist_eq_edist])
      left
      rw [hω_deg r ⟨x, hxr⟩, hω_deg r ⟨y, hyr⟩]
      exact Nat.cast_injective.ne ((seq r).2.2 hxy)

/-- Locally finite extension lemma (`\label{lem}`, `main.tex` lines 88–89): if `G` is locally
finite with no isolated edge and every finite induced subgraph of `G` not isomorphic to $K_2$
admits a total list weighting from the restricted lists, then `G` admits an infinitary total list
weighting. -/
theorem lem_locallyFinite {V : Type*} {G : SimpleGraph V}
    (hlf : G.IsLocallyFinite) (hno : G.HasNoIsolatedEdge)
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hfin : ∀ S : Finset V,
      ¬ Nonempty ((G.induce (S : Set V)) ≃g (⊤ : SimpleGraph (Fin 2))) →
      (G.induce (S : Set V)).HasTotalListWeighting
        (SimpleGraph.restrictVertexLists L_V (S : Set V))
        (SimpleGraph.restrictEdgeLists G L_E (S : Set V))) :
    HasInfTotalListWeighting G L_V L_E :=
  lem_locallyFinite_of_hasNoIsolatedEdge hlf hno L_V L_E
    fun S hSno ↦ hfin S hSno.not_nonempty_iso_top_fin_two

/-! ### 4. General Tychonoff Compactness Extension -/

/-- General compactness extension from finite induced subgraphs without isolated edges: if `G`
has no isolated edge, `(L_V, L_E)` is positive, and every finite induced subgraph of `G` without
isolated edges admits a total list weighting from the restricted lists, then `G` admits an
infinitary total list weighting. -/
theorem thm_general_of_hasNoIsolatedEdge {V : Type u} {G : SimpleGraph V}
    (hno : G.HasNoIsolatedEdge) (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hpos : IsPositiveWeightLists G L_V L_E)
    (hfin : ∀ S : Finset V, (G.induce (S : Set V)).HasNoIsolatedEdge →
      (G.induce (S : Set V)).HasTotalListWeighting
        (SimpleGraph.restrictVertexLists L_V (S : Set V))
        (SimpleGraph.restrictEdgeLists G L_E (S : Set V))) :
    HasInfTotalListWeighting G L_V L_E := by
  classical
  have hpos' := isPositiveWeightLists_iff.mp hpos
  have hLV_ne : ∀ v : V, (L_V v).Nonempty := fun v ↦ by
    have hno1 : (G.induce (({v} : Finset V) : Set V)).HasNoIsolatedEdge := by
      rw [SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
      intro a b hab
      exact absurd (Subtype.ext ((Finset.mem_singleton.mp (Finset.mem_coe.mp a.2)).trans
        (Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)).symm))
        (G.ne_of_adj hab ∘ congrArg Subtype.val)
    let _ : Fintype (({v} : Finset V) : Set V) := inferInstance
    let _ : DecidableRel (G.induce (({v} : Finset V) : Set V)).Adj := Classical.decRel _
    obtain ⟨ω, hlists, _⟩ := SimpleGraph.hasTotalListWeighting_iff.mp (hfin {v} hno1)
    exact ⟨ω.vertex ⟨v, Finset.mem_coe.mpr (Finset.mem_singleton_self v)⟩,
      hlists.1 ⟨v, Finset.mem_coe.mpr (Finset.mem_singleton_self v)⟩⟩
  have hLE_ne : ∀ e : G.edgeSet, (L_E e).Nonempty := fun ⟨ed, hed⟩ ↦ by
    induction ed using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨S, hBS, hSno⟩ := exists_finite_superset_hasNoIsolatedEdge hno {x, y}
      let _ : Fintype (S : Set V) := inferInstance
      let _ : DecidableRel (G.induce (S : Set V)).Adj := Classical.decRel _
      obtain ⟨ω, hlists, _⟩ := SimpleGraph.hasTotalListWeighting_iff.mp (hfin S hSno)
      let eS : (G.induce (S : Set V)).edgeSet :=
        ⟨s(⟨x, hBS (Finset.mem_insert_self x _)⟩,
          ⟨y, hBS (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩), hed⟩
      exact ⟨ω.edge eS, hlists.2 eS⟩
  let A_v (v : V) : Type := {n : ℕ // n ∈ L_V v}
  let B_e (e : G.edgeSet) : Type := {n : ℕ // n ∈ L_E e}
  let _ (v : V) : TopologicalSpace (A_v v) := ⊥
  let _ (e : G.edgeSet) : TopologicalSpace (B_e e) := ⊥
  have _ (v : V) : DiscreteTopology (A_v v) := ⟨rfl⟩
  have _ (e : G.edgeSet) : DiscreteTopology (B_e e) := ⟨rfl⟩
  have _ (v : V) : Finite (A_v v) := Finset.finite_toSet (L_V v)
  have _ (e : G.edgeSet) : Finite (B_e e) := Finset.finite_toSet (L_E e)
  let _ (v : V) : Fintype (A_v v) := Fintype.ofFinite _
  let _ (e : G.edgeSet) : Fintype (B_e e) := Fintype.ofFinite _
  let X : Type u := (∀ v : V, A_v v) × (∀ e : G.edgeSet, B_e e)
  have _ : CompactSpace X := inferInstance
  let toW (p : X) : G.TotalWeighting ℕ := ⟨fun v ↦ (p.1 v).1, fun e ↦ (p.2 e).1⟩
  let ι : Type u := {q : V × V // G.Adj q.1 q.2 ∧ (G.neighborSet q.1).Finite ∧
    (G.neighborSet q.2).Finite}
  let t (i : ι) : Set X :=
    {p : X | cardinalWeightedDegree (toW p) i.1.1 ≠ cardinalWeightedDegree (toW p) i.1.2}
  have ht_closed : ∀ i : ι, IsClosed (t i) := by
    rintro ⟨⟨u₁, u₂⟩, _, hu₁, hu₂⟩
    let K₁ : Finset V := {u₁, u₂}
    let K₂ : Finset G.edgeSet :=
      hu₁.toFinset.attach.image (fun w ↦ (⟨s(u₁, w.1), hu₁.mem_toFinset.mp w.2⟩ : G.edgeSet)) ∪
        hu₂.toFinset.attach.image (fun w ↦ (⟨s(u₂, w.1), hu₂.mem_toFinset.mp w.2⟩ : G.edgeSet))
    let Y : Type u := (∀ v : K₁, A_v v.1) × (∀ e : K₂, B_e e.1)
    let π : X → Y := fun p ↦ (fun v ↦ p.1 v.1, fun e ↦ p.2 e.1)
    have hfiber_closed : ∀ y : Y, IsClosed (π ⁻¹' {y}) := fun y ↦ by
      have heq : π ⁻¹' {y} = (⋂ v : K₁, (fun p : X ↦ p.1 v.1) ⁻¹' {y.1 v}) ∩
          (⋂ e : K₂, (fun p : X ↦ p.2 e.1) ⁻¹' {y.2 e}) := by
        ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_inter_iff, Set.mem_iInter]
        exact ⟨fun h ↦ ⟨fun v ↦ congrFun (congrArg Prod.fst h) v,
          fun e ↦ congrFun (congrArg Prod.snd h) e⟩,
          fun ⟨h1, h2⟩ ↦ Prod.ext (funext h1) (funext h2)⟩
      rw [heq]
      exact IsClosed.inter
        (isClosed_iInter fun v ↦ (isClosed_discrete {y.1 v}).preimage
          ((continuous_apply v.1).comp continuous_fst))
        (isClosed_iInter fun e ↦ (isClosed_discrete {y.2 e}).preimage
          ((continuous_apply e.1).comp continuous_snd))
    let good (y : Y) : Prop :=
      (y.1 ⟨u₁, Finset.mem_insert_self u₁ _⟩).1 + ∑ w ∈ hu₁.toFinset.attach,
        (y.2 ⟨⟨s(u₁, w.1), hu₁.mem_toFinset.mp w.2⟩,
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, Finset.mem_attach _ _, rfl⟩)⟩).1 ≠
      (y.1 ⟨u₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)⟩).1 +
        ∑ w ∈ hu₂.toFinset.attach, (y.2 ⟨⟨s(u₂, w.1), hu₂.mem_toFinset.mp w.2⟩,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, Finset.mem_attach _ _, rfl⟩)⟩).1
    have ht_eq : t ⟨(u₁, u₂), ‹_›, hu₁, hu₂⟩ = ⋃ y ∈ Finset.univ.filter good, π ⁻¹' {y} := by
      ext p
      have hp_iff : p ∈ t ⟨(u₁, u₂), ‹_›, hu₁, hu₂⟩ ↔ good (π p) := by
        change cardinalWeightedDegree (toW p) u₁ ≠ cardinalWeightedDegree (toW p) u₂ ↔ good (π p)
        rw [cardinalWeightedDegree_eq_natCast_of_finite (toW p) hu₁,
          cardinalWeightedDegree_eq_natCast_of_finite (toW p) hu₂]
        exact Nat.cast_injective.ne_iff
      rw [hp_iff]
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨π p, h, rfl⟩, fun ⟨y, hy, hpy⟩ ↦ hpy ▸ hy⟩
    rw [ht_eq]
    exact isClosed_biUnion_finset fun y _ ↦ hfiber_closed y
  have hfip : ∀ s : Finset ι, (⋂ i ∈ s, t i).Nonempty := fun s ↦ by
    let A : Finset V := s.biUnion fun i ↦ {i.1.1, i.1.2}
    have ha_fin : ∀ a ∈ A, (G.neighborSet a).Finite := fun a ha ↦ by
      obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp ha
      rcases Finset.mem_insert.mp hai with rfl | hai'
      · exact i.2.2.1
      · rw [Finset.mem_singleton.mp hai']; exact i.2.2.2
    let B : Finset V := A ∪ A.attach.biUnion fun a ↦ (ha_fin a.1 a.2).toFinset
    obtain ⟨S, hBS, hSno⟩ := exists_finite_superset_hasNoIsolatedEdge hno B
    let _ : Fintype (S : Set V) := inferInstance
    let _ : DecidableRel (G.induce (S : Set V)).Adj := Classical.decRel _
    obtain ⟨ωS, hS_lists, hS_col⟩ := SimpleGraph.hasTotalListWeighting_iff.mp (hfin S hSno)
    let p : X :=
      (fun v ↦ if hv : v ∈ S then ⟨ωS.vertex ⟨v, hv⟩, hS_lists.1 ⟨v, hv⟩⟩
        else ⟨(hLV_ne v).choose, (hLV_ne v).choose_spec⟩,
       fun e ↦ if he : ∃ eS : (G.induce (S : Set V)).edgeSet,
            (SimpleGraph.Embedding.induce (S : Set V)).toHom.mapEdgeSet eS = e
          then ⟨ωS.edge he.choose, by
            have hm := hS_lists.2 he.choose
            rwa [SimpleGraph.restrictEdgeLists_apply, he.choose_spec] at hm⟩
          else ⟨(hLE_ne e).choose, (hLE_ne e).choose_spec⟩)
    refine ⟨p, Set.mem_iInter₂.mpr fun i his ↦ ?_⟩
    have hu₁A : i.1.1 ∈ A := Finset.mem_biUnion.mpr ⟨i, his, Finset.mem_insert_self _ _⟩
    have hu₂A : i.1.2 ∈ A :=
      Finset.mem_biUnion.mpr ⟨i, his, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hu₁S : i.1.1 ∈ (S : Set V) := hBS (Finset.mem_union_left _ hu₁A)
    have hu₂S : i.1.2 ∈ (S : Set V) := hBS (Finset.mem_union_left _ hu₂A)
    have hdeg_eq : ∀ (z : V) (hzA : z ∈ A) (hzS : z ∈ (S : Set V)),
        cardinalWeightedDegree (toW p) z = (ωS.weightedDegree ⟨z, hzS⟩ : Cardinal.{u}) :=
      fun z hzA hzS ↦ cardinalWeightedDegree_eq_induce_weightedDegree (toW p) ωS hzS (ha_fin z hzA)
        (fun w hadj ↦ hBS (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨⟨z, hzA⟩, Finset.mem_attach _ _, (ha_fin z hzA).mem_toFinset.mpr hadj⟩)))
        (by change (p.1 z).1 = ωS.vertex ⟨z, hzS⟩
            dsimp only [p]; rw [dite_eq_left (Finset.mem_coe.mp hzS)])
        (fun w hadj ↦ by
          have hwS : w ∈ (S : Set V) := hBS (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨⟨z, hzA⟩, Finset.mem_attach _ _, (ha_fin z hzA).mem_toFinset.mpr hadj⟩))
          let eS : (G.induce (S : Set V)).edgeSet := ⟨s(⟨z, hzS⟩, ⟨w, hwS⟩), hadj⟩
          let eG : G.edgeSet := ⟨s(z, w), G.mem_edgeSet.mpr hadj⟩
          have hex : ∃ eS' : (G.induce (S : Set V)).edgeSet,
              (SimpleGraph.Embedding.induce (S : Set V)).toHom.mapEdgeSet eS' = eG := ⟨eS, rfl⟩
          have hinj : Function.Injective
              (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom.mapEdgeSet :=
            fun _ _ heq ↦ Subtype.ext
              (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq))
          change (p.2 eG).1 = ωS.edge.get ⟨z, hzS⟩ ⟨w, hwS⟩ hadj
          dsimp only [p]; rw [dite_eq_left hex]; exact congrArg ωS.edge (hinj hex.choose_spec))
    change cardinalWeightedDegree (toW p) i.1.1 ≠ cardinalWeightedDegree (toW p) i.1.2
    rw [hdeg_eq i.1.1 hu₁A hu₁S, hdeg_eq i.1.2 hu₂A hu₂S]
    exact Nat.cast_injective.ne (hS_col (u := ⟨i.1.1, hu₁S⟩) (v := ⟨i.1.2, hu₂S⟩) i.2.1)
  obtain ⟨p, hp⟩ := CompactSpace.iInter_nonempty ht_closed hfip
  let ω : G.TotalWeighting ℕ := toW p
  have hω_pos : ∀ e : G.edgeSet, 1 ≤ ω.edge e := fun e ↦ hpos'.2 e (ω.edge e) (p.2 e).2
  rw [hasInfTotalListWeighting_iff]
  refine ⟨ω, ⟨fun v ↦ (p.1 v).2, fun e ↦ (p.2 e).2⟩,
    (isInfTotalColoring_iff_finite_endpoints ω hω_pos).mpr fun u v huv hu hv ↦ ?_⟩
  exact Set.mem_iInter.mp hp ⟨(u, v), huv, hu, hv⟩

/-- Bounded-list variant of `thm_general_of_hasNoIsolatedEdge` for lists contained in
`{1, ..., k}`. -/
theorem thm_general_of_hasNoIsolatedEdge_of_bound {V : Type*} {G : SimpleGraph V}
    (hno : G.HasNoIsolatedEdge) {k : ℕ}
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hbnd : IsWeightListBound G k L_V L_E)
    (hfin : ∀ S : Finset V, (G.induce (S : Set V)).HasNoIsolatedEdge →
      (G.induce (S : Set V)).HasTotalListWeighting
        (SimpleGraph.restrictVertexLists L_V (S : Set V))
        (SimpleGraph.restrictEdgeLists G L_E (S : Set V))) :
    HasInfTotalListWeighting G L_V L_E :=
  thm_general_of_hasNoIsolatedEdge hno L_V L_E hbnd.isPositiveWeightLists hfin

/-- General extension theorem (`\label{thm:general}`, `main.tex` lines 80–81): if `G` has no
isolated edge, `(L_V, L_E)` is positive, and every finite induced subgraph of `G` not isomorphic
to $K_2$ admits a total list weighting from the restricted lists, then `G` admits an infinitary
total list weighting. -/
theorem thm_general {V : Type*} {G : SimpleGraph V}
    (hno : G.HasNoIsolatedEdge) (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hpos : IsPositiveWeightLists G L_V L_E)
    (hfin : ∀ S : Finset V,
      ¬ Nonempty ((G.induce (S : Set V)) ≃g (⊤ : SimpleGraph (Fin 2))) →
      (G.induce (S : Set V)).HasTotalListWeighting
        (SimpleGraph.restrictVertexLists L_V (S : Set V))
        (SimpleGraph.restrictEdgeLists G L_E (S : Set V))) :
    HasInfTotalListWeighting G L_V L_E :=
  thm_general_of_hasNoIsolatedEdge hno L_V L_E hpos
    fun S hSno ↦ hfin S hSno.not_nonempty_iso_top_fin_two

/-- Bounded-list variant of `thm_general` for lists contained in `{1, ..., k}`
(`\label{thm:general}`, `main.tex` lines 65 and 80–81). -/
theorem thm_general_of_bound {V : Type*} {G : SimpleGraph V}
    (hno : G.HasNoIsolatedEdge) {k : ℕ}
    (L_V : V → Finset ℕ) (L_E : G.edgeSet → Finset ℕ)
    (hbnd : IsWeightListBound G k L_V L_E)
    (hfin : ∀ S : Finset V,
      ¬ Nonempty ((G.induce (S : Set V)) ≃g (⊤ : SimpleGraph (Fin 2))) →
      (G.induce (S : Set V)).HasTotalListWeighting
        (SimpleGraph.restrictVertexLists L_V (S : Set V))
        (SimpleGraph.restrictEdgeLists G L_E (S : Set V))) :
    HasInfTotalListWeighting G L_V L_E :=
  thm_general hno L_V L_E hbnd.isPositiveWeightLists hfin

end Papers.arxiv_2304_10208
