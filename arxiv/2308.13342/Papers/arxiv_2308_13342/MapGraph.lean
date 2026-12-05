module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
public import Papers.arxiv_2308_13342.CombinatorialMap
public import TauCeti.Combinatorics.Graph.Orientation.Basic

import PaperLib.Combinatorics.Graph.Tree
import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision

/-!
# Underlying Abstract Graphs, Map Components, Orientations, and Examples

This module establishes the bridge between combinatorial maps and their underlying abstract
multigraphs (`underlyingGraph`), spanning tree versus spanning quasi-tree comparison on plane and
non-plane maps, connected component submaps (`MapComponent`, `componentMap`, and dart/edge
disjoint-union equivalences), edge orientations (`MapOrientation`), and the running four-edge torus
map example (`exampleMap1`) from Criel Merino, Iain Moffatt, and Steven Noble, *The critical group
of a combinatorial map* (`arXiv:2308.13342v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.13342».underlyingGraph`,
  `Papers.«arxiv-2308.13342».isLink_underlyingGraph_iff`,
  `Papers.«arxiv-2308.13342».connected_underlyingGraph_iff`,
  `Papers.«arxiv-2308.13342».mem_spanningTreeSets_underlyingGraph_iff`:
  abstract multigraph of a combinatorial map and spanning-tree characterization.
* `Papers.«arxiv-2308.13342».IsSpanningQuasiTree.of_mem_spanningTreeSets`,
  `Papers.«arxiv-2308.13342».IsConnectedMap.exists_isSpanningQuasiTree`,
  `Papers.«arxiv-2308.13342».mapGenus_inducedSubmap_add_compl_eq`,
  `Papers.«arxiv-2308.13342».IsPlaneMap.isSpanningQuasiTree_iff_mem_spanningTreeSets`,
  `Papers.«arxiv-2308.13342».IsPlaneMap.spanningQuasiTreeCount_eq_spanningTreeCount`,
  `Papers.«arxiv-2308.13342».spanningTreeCount_lt_spanningQuasiTreeCount_of_not_isPlaneMap`:
  existence of spanning quasi-trees, dual genus decomposition, and exact comparison with spanning
  trees in plane and non-plane maps.
* `Papers.«arxiv-2308.13342».MapComponent`, `Papers.«arxiv-2308.13342».componentMap`,
  `Papers.«arxiv-2308.13342».componentDartSigmaEquiv`,
  `Papers.«arxiv-2308.13342».componentEdgeSigmaEquiv`:
  connected map components and dart/edge partition equivalences.
* `Papers.«arxiv-2308.13342».MapOrientation`, `Papers.«arxiv-2308.13342».defaultMapOrientation`:
  edge orientations on combinatorial maps and transport across partial duals, induced submaps,
  mirror maps, and abstract multigraphs.
* `Papers.«arxiv-2308.13342».exampleMap1`, `Papers.«arxiv-2308.13342».exampleMap1EdgeEquiv`,
  `Papers.«arxiv-2308.13342».exampleMap1Orientation`,
  `Papers.«arxiv-2308.13342».spanningQuasiTrees_exampleMap1`,
  `Papers.«arxiv-2308.13342».rot_partialDual_exampleMap1_c`,
  `Papers.«arxiv-2308.13342».rot_partialDual_exampleMap1_abc`:
  the four-edge torus map example, its invariants, six spanning quasi-trees, and explicit
  partial-dual bouquet cycles.
-/

public section

namespace Papers.arxiv_2308_13342

open Equiv
open scoped Graph

universe u

/-! ### Underlying Abstract Graph and Spanning Tree Comparison -/

private def nonemptyUnderlyingGraph (M : PaperLib.RibbonGraph.{u}) :
    Graph (Option M.Vertex) M.Edge where
  vertexSet := Set.range Option.some
  edgeSet := Set.univ
  IsLink e x y := ∃ d : M.D,
    M.edgeOf d = e ∧ x = some (M.vertexOf d) ∧ y = some (M.vertexOf (M.edgeRev d))
  isLink_symm _ _ :=
    ⟨fun _ _ ⟨d, he, hx, hy⟩ ↦
      ⟨M.edgeRev d, by rw [M.edgeOf_edgeRev, he], hy, by rw [M.edgeRev_apply_apply]; exact hx⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨d₁, he₁, hx, _⟩ ⟨d₂, he₂, hv, hw⟩ ↦ by
    rcases M.edgeOf_eq_edgeOf_iff.mp (he₁.trans he₂.symm) with rfl | rfl
    · exact Or.inl (hx.trans hv.symm)
    · exact Or.inr (hx.trans hw.symm)
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ Set.mem_univ e⟩
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    exact ⟨some (M.vertexOf d), some (M.vertexOf (M.edgeRev d)), d, rfl, rfl, rfl⟩
  left_mem_of_isLink := fun _ _ _ ⟨d, _, hx, _⟩ ↦ ⟨M.vertexOf d, hx.symm⟩

/-- The underlying abstract multigraph of a combinatorial map `M`, having vertex `{none}` and no
edges when `M.D` is empty, and vertex set `Option.some '' univ` with dart-endpoint incidence on
`M.Edge` when `M.D` is nonempty. -/
noncomputable def underlyingGraph (M : PaperLib.RibbonGraph.{u}) :
    Graph (Option M.Vertex) M.Edge :=
  @ite _ (IsEmpty M.D) (Classical.propDecidable _)
    (Graph.noEdge {none} M.Edge) (nonemptyUnderlyingGraph M)

/-- Link characterization on `underlyingGraph M` (valid unconditionally whether `M.D` is empty or
nonempty). -/
@[simp]
theorem isLink_underlyingGraph_iff (M : PaperLib.RibbonGraph.{u}) (e : M.Edge)
    (x y : Option M.Vertex) :
    (underlyingGraph M).IsLink e x y ↔ ∃ d : M.D,
      M.edgeOf d = e ∧ x = some (M.vertexOf d) ∧ y = some (M.vertexOf (M.edgeRev d)) := by
  by_cases h : IsEmpty M.D
  · simp only [underlyingGraph, h, ↓reduceIte, Graph.noEdge_isLink, false_iff]
    rintro ⟨d, -⟩
    exact h.false d
  · simp [underlyingGraph, h, nonemptyUnderlyingGraph]

/-- The edge set of `underlyingGraph M` is always `Set.univ`. -/
@[simp]
theorem edgeSet_underlyingGraph (M : PaperLib.RibbonGraph.{u}) :
    E(underlyingGraph M) = Set.univ := by
  by_cases h : IsEmpty M.D
  · have hE : IsEmpty M.Edge :=
      ⟨fun e ↦ by obtain ⟨d, _⟩ := M.edgeOf_surjective e; exact h.false d⟩
    ext e
    exact hE.elim e
  · simp [underlyingGraph, h, nonemptyUnderlyingGraph]

/-- Vertex set of `underlyingGraph M` when `M.D` is nonempty. -/
theorem vertexSet_underlyingGraph_of_nonempty (M : PaperLib.RibbonGraph.{u}) [Nonempty M.D] :
    V(underlyingGraph M) = Set.range Option.some := by
  simp [underlyingGraph, nonemptyUnderlyingGraph]

/-- The number of vertices of `underlyingGraph M` equals `mapVertexCount M`. -/
@[simp]
theorem ncard_vertexSet_underlyingGraph (M : PaperLib.RibbonGraph.{u}) :
    V(underlyingGraph M).ncard = mapVertexCount M := by
  by_cases h : IsEmpty M.D
  · simp [underlyingGraph, h]
  · rw [not_isEmpty_iff] at h
    rw [vertexSet_underlyingGraph_of_nonempty, mapVertexCount_of_nonempty,
      Set.ncard_range_of_injective (Option.some_injective M.Vertex), Nat.card_eq_fintype_card,
      M.vertexCount_def]

private theorem walk_restrict_to_submap (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge)
    {y : Option M.Vertex} (a : (inducedSubmap M T).D)
    (p : ((underlyingGraph M).restrict (T : Set M.Edge)).Walk (some (M.vertexOf a.1)) y) :
    ∃ b : (inducedSubmap M T).D, y = some (M.vertexOf b.1) ∧
      (inducedSubmap M T).componentOf a = (inducedSubmap M T).componentOf b := by
  generalize hx : (some (M.vertexOf a.1) : Option M.Vertex) = x at p
  induction p generalizing a with
  | nil => exact ⟨a, hx.symm, rfl⟩
  | @cons x w z e hlink q ih =>
    subst hx
    rw [Graph.restrict_isLink, isLink_underlyingGraph_iff] at hlink
    obtain ⟨heT, d, rfl, hxa, rfl⟩ := hlink
    let d' : (inducedSubmap M T).D := ⟨d, heT⟩
    let d'' : (inducedSubmap M T).D := (inducedSubmap M T).edgeRev d'
    have hrot : (inducedSubmap M T).rot.SameCycle a d' :=
      sameCycle_firstReturn_iff.mpr (M.vertexOf_eq_vertexOf_iff.mp (Option.some.inj hxa))
    obtain ⟨k, hk⟩ := hrot
    have hca : (inducedSubmap M T).componentOf a = (inducedSubmap M T).componentOf d' :=
      ((inducedSubmap M T).componentOf_eq_componentOf_iff.mpr
        ⟨⟨(inducedSubmap M T).rot ^ k,
          zpow_mem (inducedSubmap M T).rot_mem_monodromyGroup k⟩, hk⟩).symm
    have hcd : (inducedSubmap M T).componentOf d' = (inducedSubmap M T).componentOf d'' :=
      ((inducedSubmap M T).componentOf_edgeRev d').symm
    obtain ⟨b, hb, hcb⟩ := ih d'' rfl
    exact ⟨b, hb, hca.trans (hcd.trans hcb)⟩

private theorem submap_to_reachable_restrict (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge)
    [Nonempty M.D] {a b : (inducedSubmap M T).D}
    (hab : (inducedSubmap M T).componentOf a = (inducedSubmap M T).componentOf b) :
    ((underlyingGraph M).restrict (T : Set M.Edge)).Reachable
      (some (M.vertexOf a.1)) (some (M.vertexOf b.1)) := by
  let H := (underlyingGraph M).restrict (T : Set M.Edge)
  have hmemV (v : M.Vertex) : some v ∈ V(H) := by
    rw [Graph.vertexSet_restrict, vertexSet_underlyingGraph_of_nonempty]
    exact ⟨v, rfl⟩
  obtain ⟨g, hg⟩ := (inducedSubmap M T).componentOf_eq_componentOf_iff.mp hab
  have hgmem : (g : Equiv.Perm (inducedSubmap M T).D) ∈
      Subgroup.closure {(inducedSubmap M T).rot, (inducedSubmap M T).edgeRev} := by
    rw [← (inducedSubmap M T).monodromyGroup_def]
    exact g.2
  have hind : ∀ τ ∈ Subgroup.closure {(inducedSubmap M T).rot, (inducedSubmap M T).edgeRev},
      ∀ u v : (inducedSubmap M T).D, τ v = u →
        H.Reachable (some (M.vertexOf u.1)) (some (M.vertexOf v.1)) := by
    intro τ hτ
    refine Subgroup.closure_induction (fun ρ hρ u v h ↦ ?_)
      (fun u v h ↦ by subst h; exact Graph.Reachable.refl (hmemV _))
      (fun ρ₁ ρ₂ _ _ ih₁ ih₂ u v h ↦ (ih₁ u (ρ₂ v) h).trans (ih₂ (ρ₂ v) v rfl))
      (fun ρ _ ih u v h ↦
        (ih v u (by rw [← h, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])).symm)
      hτ
    rcases hρ with rfl | rfl
    · subst h
      have hsc0 : ((inducedSubmap M T).rot).SameCycle v ((inducedSubmap M T).rot v) :=
        Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ v)
      have hsc : M.rot.SameCycle v.1 ((inducedSubmap M T).rot v).1 :=
        (@sameCycle_firstReturn_iff M.D _ M.rot {d | M.edgeOf d ∈ T} v
          ((inducedSubmap M T).rot v)).mp hsc0
      rw [M.vertexOf_eq_vertexOf_iff.mpr hsc.symm]
      exact Graph.Reachable.refl (hmemV _)
    · subst h
      have hlink : H.IsLink (M.edgeOf v.1) (some (M.vertexOf (M.edgeRev v.1)))
          (some (M.vertexOf v.1)) := by
        rw [Graph.restrict_isLink, isLink_underlyingGraph_iff]
        exact ⟨v.2, M.edgeRev v.1, M.edgeOf_edgeRev v.1, rfl, by simp⟩
      exact hlink.reachable
  exact hind g.1 hgmem a b hg

/-- `underlyingGraph M` is connected if and only if `M` is a connected combinatorial map. -/
@[simp]
theorem connected_underlyingGraph_iff (M : PaperLib.RibbonGraph.{u}) :
    (underlyingGraph M).Connected ↔ IsConnectedMap M := by
  by_cases hD : IsEmpty M.D
  · simp only [isConnectedMap_of_isEmpty, iff_true]
    have hEq : underlyingGraph M = Graph.noEdge {none} M.Edge := by
      simp [underlyingGraph, hD]
    rw [hEq]
    exact Graph.connected_of_vertexSet_eq_singleton rfl
  · rw [not_isEmpty_iff] at hD
    obtain ⟨d₀⟩ := hD
    have : Nonempty M.D := ⟨d₀⟩
    have hrest : (underlyingGraph M).restrict ((Finset.univ : Finset M.Edge) : Set M.Edge) =
        underlyingGraph M := by
      simp
    constructor
    · intro hG
      rw [isConnectedMap_iff_isEmpty_or_isConnected]
      refine Or.inr ((M.isConnected_iff).mpr ⟨⟨d₀⟩, ⟨fun x y ↦ ?_⟩⟩)
      have hr :
          ((underlyingGraph M).restrict ((Finset.univ : Finset M.Edge) : Set M.Edge)).Reachable
          (some (M.vertexOf x)) (some (M.vertexOf y)) := by
        rw [hrest]
        exact hG.reachable (by rw [vertexSet_underlyingGraph_of_nonempty]; exact ⟨_, rfl⟩)
          (by rw [vertexSet_underlyingGraph_of_nonempty]; exact ⟨_, rfl⟩)
      refine hr.elim fun p ↦ ?_
      obtain ⟨b, hb, hcomp⟩ := walk_restrict_to_submap M Finset.univ ⟨x, Finset.mem_univ _⟩ p
      obtain ⟨g, hg⟩ := (inducedSubmap M Finset.univ).componentOf_eq_componentOf_iff.mp hcomp.symm
      have hsc : M.rot.SameCycle b.1 y := M.vertexOf_eq_vertexOf_iff.mp (Option.some.inj hb).symm
      obtain ⟨k, hk⟩ := hsc
      have hsub_mono : ∀ τ ∈ (inducedSubmap M Finset.univ).monodromyGroup,
          ∀ z : (inducedSubmap M Finset.univ).D, M.componentOf (τ z).1 = M.componentOf z.1 := by
        intro τ hτ
        rw [(inducedSubmap M Finset.univ).monodromyGroup_def] at hτ
        refine Subgroup.closure_induction (fun ρ hρ z ↦ ?_) (fun _ ↦ rfl)
          (fun _ _ _ _ ih₁ ih₂ z ↦ (ih₁ _).trans (ih₂ z))
          (fun ρ _ ih z ↦ (ih (ρ⁻¹ z)).symm.trans
            (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])) hτ
        rcases hρ with rfl | rfl
        · have hsc0 :
              ((inducedSubmap M Finset.univ).rot).SameCycle z
                ((inducedSubmap M Finset.univ).rot z) :=
            Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ z)
          obtain ⟨m, hm⟩ := (@sameCycle_firstReturn_iff M.D _ M.rot
            {d | M.edgeOf d ∈ Finset.univ} z ((inducedSubmap M Finset.univ).rot z)).mp hsc0
          exact M.componentOf_eq_componentOf_iff.mpr
            ⟨⟨M.rot ^ m, zpow_mem M.rot_mem_monodromyGroup m⟩, hm⟩
        · exact M.componentOf_edgeRev z.1
      have hcx : M.componentOf b.1 = M.componentOf x := by
        have := hsub_mono g.1 g.2 ⟨x, Finset.mem_univ _⟩
        rwa [hg] at this
      have hcy : M.componentOf y = M.componentOf b.1 :=
        M.componentOf_eq_componentOf_iff.mpr
          ⟨⟨M.rot ^ k, zpow_mem M.rot_mem_monodromyGroup k⟩, hk⟩
      obtain ⟨h, hh⟩ := M.componentOf_eq_componentOf_iff.mp (hcy.trans hcx)
      exact ⟨h, hh⟩
    · intro hM
      rw [Graph.connected_iff_forall_reachable]
      refine ⟨⟨some (M.vertexOf d₀),
        by rw [vertexSet_underlyingGraph_of_nonempty]; exact ⟨_, rfl⟩⟩, ?_⟩
      intro x y hx hy
      rw [vertexSet_underlyingGraph_of_nonempty] at hx hy
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      obtain ⟨du, rfl⟩ := M.vertexOf_surjective u
      obtain ⟨dv, rfl⟩ := M.vertexOf_surjective v
      have hsub_conn : (inducedSubmap M Finset.univ).componentOf ⟨du, Finset.mem_univ _⟩ =
          (inducedSubmap M Finset.univ).componentOf ⟨dv, Finset.mem_univ _⟩ := by
        obtain ⟨g, hg⟩ := hM.exists_smul_eq dv du
        have hmem : (g : Equiv.Perm M.D) ∈ Subgroup.closure {M.rot, M.edgeRev} := by
          rw [← M.monodromyGroup_def]
          exact g.2
        have hreach : ∀ τ ∈ Subgroup.closure {M.rot, M.edgeRev}, ∀ z : M.D,
            (inducedSubmap M Finset.univ).componentOf ⟨τ z, Finset.mem_univ _⟩ =
              (inducedSubmap M Finset.univ).componentOf ⟨z, Finset.mem_univ _⟩ := by
          intro τ hτ
          refine Subgroup.closure_induction (fun ρ hρ z ↦ ?_) (fun _ ↦ rfl)
            (fun _ _ _ _ ih₁ ih₂ z ↦ (ih₁ _).trans (ih₂ z))
            (fun ρ _ ih z ↦ (ih (ρ⁻¹ z)).symm.trans (by
              have hz : ρ (ρ⁻¹ z) = z := by
                rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
              simp only [hz])) hτ
          rcases hρ with rfl | rfl
          · have hsc : (inducedSubmap M Finset.univ).rot.SameCycle
                ⟨z, Finset.mem_univ _⟩ ⟨M.rot z, Finset.mem_univ _⟩ :=
              sameCycle_firstReturn_iff.mpr
                (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ z))
            obtain ⟨m, hm⟩ := hsc
            exact (inducedSubmap M Finset.univ).componentOf_eq_componentOf_iff.mpr
              ⟨⟨(inducedSubmap M Finset.univ).rot ^ m,
                zpow_mem (inducedSubmap M Finset.univ).rot_mem_monodromyGroup m⟩, hm⟩
          · exact (inducedSubmap M Finset.univ).componentOf_edgeRev ⟨z, Finset.mem_univ _⟩
        have hstep := hreach g.1 hmem dv
        change (g : Equiv.Perm M.D) dv = du at hg
        rwa [hg] at hstep
      rw [← hrest]
      exact submap_to_reachable_restrict M Finset.univ hsub_conn

/-- Spanning trees of `underlyingGraph M` are precisely the spanning quasi-trees `T` of `M` of
cardinality `mapVertexCount M - 1`. -/
theorem mem_spanningTreeSets_underlyingGraph_iff (M : PaperLib.RibbonGraph.{u})
    (T : Finset M.Edge) :
    (T : Set M.Edge) ∈ (underlyingGraph M).spanningTreeSets ↔
      IsSpanningQuasiTree M T ∧ T.card + 1 = mapVertexCount M := by
  let _ : Finite V(underlyingGraph M) := Set.toFinite _
  let _ : Finite E(underlyingGraph M) := Set.toFinite _
  rw [Graph.mem_spanningTreeSets_iff_connected_and_ncard, edgeSet_underlyingGraph,
    Set.ncard_coe_finset, ncard_vertexSet_underlyingGraph]
  simp only [Set.subset_univ, true_and]
  rcases T.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp only [Finset.coe_empty, Finset.card_empty, zero_add]
    have hsub : IsEmpty (inducedSubmap M ∅).D := ⟨fun x ↦ Finset.notMem_empty _ x.2⟩
    refine ⟨fun ⟨_, hv⟩ ↦ ⟨(isSpanningQuasiTree_iff M ∅).mpr ⟨by simp, by simp [hv]⟩, hv⟩,
      fun ⟨_, hv⟩ ↦ ⟨?_, hv⟩⟩
    have hnc : V((underlyingGraph M).restrict (∅ : Set M.Edge)).ncard = 1 := by
      rw [Graph.vertexSet_restrict, ncard_vertexSet_underlyingGraph, ← hv]
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc
    exact Graph.connected_of_vertexSet_eq_singleton hx
  · obtain ⟨d₀, rfl⟩ := M.edgeOf_surjective e₀
    have hD : Nonempty M.D := ⟨d₀⟩
    let d₀' : (inducedSubmap M T).D := ⟨d₀, he₀⟩
    have hsubD : Nonempty (inducedSubmap M T).D := ⟨d₀'⟩
    let ι : (inducedSubmap M T).Vertex → M.Vertex :=
      Quotient.lift (fun x : (inducedSubmap M T).D ↦ M.vertexOf x.1)
        (fun _ _ h ↦ M.vertexOf_eq_vertexOf_iff.mpr (sameCycle_firstReturn_iff.mp h))
    have hι_inj : Function.Injective ι := by
      intro u₁ u₂ h
      obtain ⟨x₁, rfl⟩ := Quotient.exists_rep u₁
      obtain ⟨x₂, rfl⟩ := Quotient.exists_rep u₂
      exact Quotient.sound (sameCycle_firstReturn_iff.mpr (M.vertexOf_eq_vertexOf_iff.mp h))
    have hmem (w : M.Vertex) :
        some w ∈ V((underlyingGraph M).restrict (T : Set M.Edge)) := by
      rw [Graph.vertexSet_restrict, vertexSet_underlyingGraph_of_nonempty]; exact ⟨w, rfl⟩
    constructor
    · rintro ⟨hH, hcard⟩
      have hsurj : Function.Surjective ι := fun v ↦ by
        have hr := hH.reachable (hmem (M.vertexOf d₀)) (hmem v)
        refine hr.elim fun p ↦ ?_
        obtain ⟨b, hb, _⟩ := walk_restrict_to_submap M T d₀' p
        exact ⟨(inducedSubmap M T).vertexOf b, (Option.some.inj hb).symm⟩
      have hv_eq : mapVertexCount (inducedSubmap M T) = mapVertexCount M := by
        rw [mapVertexCount_of_nonempty, mapVertexCount_of_nonempty,
          (inducedSubmap M T).vertexCount_def, M.vertexCount_def]
        exact Fintype.card_of_bijective ⟨hι_inj, hsurj⟩
      have hsub_conn : (inducedSubmap M T).IsConnected := by
        rw [(inducedSubmap M T).isConnected_iff]
        refine ⟨hsubD, ⟨fun x y ↦ ?_⟩⟩
        have hr1 := hH.reachable (hmem (M.vertexOf d₀)) (hmem (M.vertexOf x.1))
        have hr2 := hH.reachable (hmem (M.vertexOf d₀)) (hmem (M.vertexOf y.1))
        refine hr1.elim fun p1 ↦ hr2.elim fun p2 ↦ ?_
        obtain ⟨b1, hb1, hc1⟩ := walk_restrict_to_submap M T d₀' p1
        obtain ⟨b2, hb2, hc2⟩ := walk_restrict_to_submap M T d₀' p2
        obtain ⟨k1, hk1⟩ := (@sameCycle_firstReturn_iff M.D _ M.rot {d | M.edgeOf d ∈ T} b1 x).mpr
          (M.vertexOf_eq_vertexOf_iff.mp (Option.some.inj hb1).symm)
        obtain ⟨k2, hk2⟩ := (@sameCycle_firstReturn_iff M.D _ M.rot {d | M.edgeOf d ∈ T} b2 y).mpr
          (M.vertexOf_eq_vertexOf_iff.mp (Option.some.inj hb2).symm)
        have hcx : (inducedSubmap M T).componentOf b1 = (inducedSubmap M T).componentOf x :=
          ((inducedSubmap M T).componentOf_eq_componentOf_iff.mpr
            ⟨⟨(inducedSubmap M T).rot ^ k1,
              zpow_mem (inducedSubmap M T).rot_mem_monodromyGroup k1⟩, hk1⟩).symm
        have hcy : (inducedSubmap M T).componentOf b2 = (inducedSubmap M T).componentOf y :=
          ((inducedSubmap M T).componentOf_eq_componentOf_iff.mpr
            ⟨⟨(inducedSubmap M T).rot ^ k2,
              zpow_mem (inducedSubmap M T).rot_mem_monodromyGroup k2⟩, hk2⟩).symm
        obtain ⟨g, hg⟩ := (inducedSubmap M T).componentOf_eq_componentOf_iff.mp
          ((hc2.trans hcy).symm.trans (hc1.trans hcx))
        exact ⟨g, hg⟩
      have heul := hsub_conn.eulerChar_le_two
      have hfpos : 0 < (inducedSubmap M T).faceCount := by
        rw [(inducedSubmap M T).faceCount_eq_orbitCount]
        exact Equiv.Perm.orbitCount_pos _
      rw [(inducedSubmap M T).eulerChar_def, edgeCount_inducedSubmap] at heul
      have hv_raw : (inducedSubmap M T).vertexCount = T.card + 1 := by
        rw [← mapVertexCount_of_nonempty, hv_eq, ← hcard]
      have hf1 : (inducedSubmap M T).faceCount = 1 := by omega
      exact ⟨(isSpanningQuasiTree_iff M T).mpr
        ⟨by rw [isQuasiTree_iff, mapFaceCount_of_nonempty, hf1], hv_eq⟩, hcard⟩
    · rintro ⟨hT, hcard⟩
      obtain ⟨hqt, hv_eq⟩ := (isSpanningQuasiTree_iff M T).mp hT
      refine ⟨?_, hcard⟩
      have hbij : Function.Bijective ι := by
        refine (Fintype.bijective_iff_injective_and_card ι).mpr ⟨hι_inj, ?_⟩
        rw [← (inducedSubmap M T).vertexCount_def, ← M.vertexCount_def,
          ← mapVertexCount_of_nonempty, ← mapVertexCount_of_nonempty, hv_eq]
      have hconn_sub : IsConnectedMap (inducedSubmap M T) := hqt.isConnectedMap
      rw [Graph.connected_iff_forall_reachable]
      refine ⟨⟨some (M.vertexOf d₀), hmem (M.vertexOf d₀)⟩, ?_⟩
      intro x y hx hy
      rw [Graph.vertexSet_restrict, vertexSet_underlyingGraph_of_nonempty] at hx hy
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      obtain ⟨u', rfl⟩ := hbij.2 u
      obtain ⟨v', rfl⟩ := hbij.2 v
      obtain ⟨du, rfl⟩ := (inducedSubmap M T).vertexOf_surjective u'
      obtain ⟨dv, rfl⟩ := (inducedSubmap M T).vertexOf_surjective v'
      obtain ⟨g, hg⟩ := hconn_sub.exists_smul_eq dv du
      exact submap_to_reachable_restrict M T
        ((inducedSubmap M T).componentOf_eq_componentOf_iff.mpr ⟨g, hg⟩)

/-- Every spanning tree of `underlyingGraph M` is a spanning quasi-tree of `M`. -/
theorem IsSpanningQuasiTree.of_mem_spanningTreeSets {M : PaperLib.RibbonGraph.{u}}
    {T : Finset M.Edge} (hT : (T : Set M.Edge) ∈ (underlyingGraph M).spanningTreeSets) :
    IsSpanningQuasiTree M T :=
  ((mem_spanningTreeSets_underlyingGraph_iff M T).mp hT).1

/-- Every connected combinatorial map possesses at least one spanning quasi-tree. -/
theorem IsConnectedMap.exists_isSpanningQuasiTree {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) : ∃ T : Finset M.Edge, IsSpanningQuasiTree M T := by
  classical
  let _ : Finite E(underlyingGraph M) := Set.toFinite _
  have hconn : (underlyingGraph M).Connected := (connected_underlyingGraph_iff M).mpr hM
  have hpos := hconn.spanningTreeCount_pos
  rw [Graph.spanningTreeCount_def, Set.ncard_pos ((underlyingGraph M).finite_spanningTreeSets)]
    at hpos
  obtain ⟨S, hS⟩ := hpos
  exact ⟨S.toFinset, IsSpanningQuasiTree.of_mem_spanningTreeSets (by rwa [Set.coe_toFinset])⟩

/-- Exact genus decomposition `g(M[T]) + g(M^*[Tᶜ]) = g(M)` for any spanning quasi-tree `T` of
`M`. -/
theorem mapGenus_inducedSubmap_add_compl_eq {M : PaperLib.RibbonGraph.{u}} {T : Finset M.Edge}
    (hT : IsSpanningQuasiTree M T) :
    mapGenus (inducedSubmap M T) + mapGenus (inducedSubmap (chmutovDual M) Tᶜ) = mapGenus M := by
  have hM : IsConnectedMap M := hT.isConnectedMap
  have hTc : IsSpanningQuasiTree (chmutovDual M) Tᶜ := by
    have h : IsSpanningQuasiTree (chmutovDual M) (symmDiff T Finset.univ) :=
      (isSpanningQuasiTree_partialDual_symmDiff_iff M Finset.univ T).mp hT
    have hcompl : symmDiff T Finset.univ = Tᶜ := by ext e; simp [Finset.mem_symmDiff]
    exact hcompl ▸ h
  obtain ⟨hT_qt, hT_v⟩ := (isSpanningQuasiTree_iff M T).mp hT
  obtain ⟨hTc_qt, hTc_v⟩ := (isSpanningQuasiTree_iff (chmutovDual M) Tᶜ).mp hTc
  have hgM := two_mul_mapGenus_eq hM
  have hg1 := two_mul_mapGenus_eq hT_qt.isConnectedMap
  have hg2 := two_mul_mapGenus_eq hTc_qt.isConnectedMap
  rw [hT_v, edgeCount_inducedSubmap, (isQuasiTree_iff _).mp hT_qt] at hg1
  rw [hTc_v, mapVertexCount_chmutovDual, edgeCount_inducedSubmap (chmutovDual M) Tᶜ,
    (isQuasiTree_iff _).mp hTc_qt] at hg2
  change 2 * (mapGenus (inducedSubmap (chmutovDual M) Tᶜ) : ℤ) =
    2 - (mapFaceCount M : ℤ) + ((Tᶜ : Finset M.Edge).card : ℤ) - 1 at hg2
  have hcards : T.card + (Tᶜ).card = M.edgeCount := by
    rw [Finset.card_compl, Nat.add_sub_of_le (Finset.card_le_univ T), M.edgeCount_def]
  omega

/-- On a plane map, the spanning quasi-trees coincide with the spanning trees of the underlying
abstract multigraph. -/
theorem IsPlaneMap.isSpanningQuasiTree_iff_mem_spanningTreeSets {M : PaperLib.RibbonGraph.{u}}
    (hM : IsPlaneMap M) (T : Finset M.Edge) :
    IsSpanningQuasiTree M T ↔ (T : Set M.Edge) ∈ (underlyingGraph M).spanningTreeSets := by
  rw [mem_spanningTreeSets_underlyingGraph_iff]
  refine ⟨fun hT ↦ ⟨hT, ?_⟩, And.left⟩
  obtain ⟨_, hM_g⟩ := (isPlaneMap_iff M).mp hM
  obtain ⟨hT_qt, hT_v⟩ := (isSpanningQuasiTree_iff M T).mp hT
  have hg0 : mapGenus (inducedSubmap M T) = 0 := by
    have hsum := mapGenus_inducedSubmap_add_compl_eq hT
    rw [hM_g] at hsum; omega
  have hg1 := two_mul_mapGenus_eq hT_qt.isConnectedMap
  rw [hg0, hT_v, edgeCount_inducedSubmap, (isQuasiTree_iff _).mp hT_qt] at hg1
  omega

/-- On a plane map, `spanningQuasiTreeCount M` equals `(underlyingGraph M).spanningTreeCount`. -/
theorem IsPlaneMap.spanningQuasiTreeCount_eq_spanningTreeCount {M : PaperLib.RibbonGraph.{u}}
    (hM : IsPlaneMap M) :
    spanningQuasiTreeCount M = (underlyingGraph M).spanningTreeCount := by
  classical
  rw [spanningQuasiTreeCount_def, Graph.spanningTreeCount_def]
  have hEq : (underlyingGraph M).spanningTreeSets =
      (Finset.image (fun T : Finset M.Edge ↦ (T : Set M.Edge)) (spanningQuasiTreeFinset M) :
        Set (Set M.Edge)) := by
    ext S
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_spanningQuasiTreeFinset_iff]
    refine ⟨fun hS ↦ ⟨S.toFinset, ?_, Set.coe_toFinset S⟩, ?_⟩
    · rw [hM.isSpanningQuasiTree_iff_mem_spanningTreeSets, Set.coe_toFinset]
      exact hS
    · rintro ⟨T, hT, rfl⟩
      exact (hM.isSpanningQuasiTree_iff_mem_spanningTreeSets T).mp hT
  rw [hEq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.coe_injective]

/-- Every connected non-plane map has strictly more spanning quasi-trees than spanning trees in
its underlying abstract multigraph. -/
theorem spanningTreeCount_lt_spanningQuasiTreeCount_of_not_isPlaneMap
    {M : PaperLib.RibbonGraph.{u}} (hM : IsConnectedMap M) (hnp : ¬ IsPlaneMap M) :
    (underlyingGraph M).spanningTreeCount < spanningQuasiTreeCount M := by
  classical
  have hg_pos : 0 < mapGenus M := by
    rw [isPlaneMap_iff, not_and] at hnp
    exact Nat.pos_of_ne_zero (hnp hM)
  let _ : Finite E(underlyingGraph (chmutovDual M)) := Set.toFinite _
  have hdual_conn : (underlyingGraph (chmutovDual M)).Connected :=
    (connected_underlyingGraph_iff _).mpr ((isConnectedMap_chmutovDual_iff M).mpr hM)
  have hpos := hdual_conn.spanningTreeCount_pos
  rw [Graph.spanningTreeCount_def,
    Set.ncard_pos ((underlyingGraph (chmutovDual M)).finite_spanningTreeSets)] at hpos
  obtain ⟨S₀, hS₀⟩ := hpos
  let S_dual : Finset (chmutovDual M).Edge := S₀.toFinset
  have hS_mem : (S_dual : Set (chmutovDual M).Edge) ∈
      (underlyingGraph (chmutovDual M)).spanningTreeSets := by
    rwa [Set.coe_toFinset]
  obtain ⟨hS_qt, hS_card⟩ :=
    (mem_spanningTreeSets_underlyingGraph_iff (chmutovDual M) S_dual).mp hS_mem
  let S : Finset M.Edge := S_dual
  let T : Finset M.Edge := Sᶜ
  have hT_qt : IsSpanningQuasiTree M T := by
    have hsymm : symmDiff T Finset.univ = S := by ext e; simp [T, Finset.mem_symmDiff]
    have hS' : IsSpanningQuasiTree (partialDual M Finset.univ) (symmDiff T Finset.univ) :=
      hsymm.symm ▸ hS_qt
    exact (isSpanningQuasiTree_partialDual_symmDiff_iff M Finset.univ T).mpr hS'
  have hT_not_tree : (T : Set M.Edge) ∉ (underlyingGraph M).spanningTreeSets := by
    rw [mem_spanningTreeSets_underlyingGraph_iff]
    rintro ⟨_, hT_card⟩
    change S.card + 1 = mapVertexCount (chmutovDual M) at hS_card
    rw [mapVertexCount_chmutovDual] at hS_card
    have hcards : T.card + S.card = M.edgeCount := by
      dsimp only [T]
      rw [add_comm, Finset.card_compl, Nat.add_sub_of_le (Finset.card_le_univ S), M.edgeCount_def]
    have hg := two_mul_mapGenus_eq hM
    omega
  let treeFinset : Finset (Finset M.Edge) :=
    Finset.univ.filter
      fun X : Finset M.Edge ↦ (X : Set M.Edge) ∈ (underlyingGraph M).spanningTreeSets
  have htree_eq : (underlyingGraph M).spanningTreeSets =
      (Finset.image (fun X : Finset M.Edge ↦ (X : Set M.Edge)) treeFinset : Set (Set M.Edge)) := by
    ext X
    simp only [treeFinset, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hX ↦ ⟨X.toFinset, by rwa [Set.coe_toFinset], Set.coe_toFinset X⟩,
      fun ⟨Y, hY, hYX⟩ ↦ hYX ▸ hY⟩
  have hcount : (underlyingGraph M).spanningTreeCount = treeFinset.card := by
    rw [Graph.spanningTreeCount_def, htree_eq, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ Finset.coe_injective]
  rw [hcount, spanningQuasiTreeCount_def]
  refine Finset.card_lt_card ⟨fun X hX ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [treeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hX
    exact (mem_spanningQuasiTreeFinset_iff M X).mpr (IsSpanningQuasiTree.of_mem_spanningTreeSets hX)
  · have hTin : T ∈ treeFinset := hsub ((mem_spanningQuasiTreeFinset_iff M T).mpr hT_qt)
    simp only [treeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hTin
    exact hT_not_tree hTin

/-! ### Connected Components of a Combinatorial Map -/

/-- The non-isolated connected components of a combinatorial map `M`, given by the orbits of its
monodromy group on darts. -/
abbrev MapComponent (M : PaperLib.RibbonGraph.{u}) : Type u :=
  M.ConnectedComponent

/-- The connected submap obtained by restricting `M.rot` and `M.edgeRev` to the darts in a single
monodromy component `c : MapComponent M`. -/
@[expose]
noncomputable def componentMap (M : PaperLib.RibbonGraph.{u}) (c : MapComponent M) :
    PaperLib.RibbonGraph.{u} :=
  M.restrict (fun d ↦ M.componentOf d = c)
    (fun d ↦ by rw [M.componentOf_rot])
    (fun d ↦ by rw [M.componentOf_edgeRev])

/-- Action of `rot` on a dart of `componentMap M c`. -/
@[simp]
theorem coe_rot_componentMap (M : PaperLib.RibbonGraph.{u}) (c : MapComponent M)
    (d : (componentMap M c).D) :
    ((componentMap M c).rot d).1 = M.rot d.1 :=
  rfl

/-- Action of `edgeRev` on a dart of `componentMap M c`. -/
@[simp]
theorem coe_edgeRev_componentMap (M : PaperLib.RibbonGraph.{u}) (c : MapComponent M)
    (d : (componentMap M c).D) :
    ((componentMap M c).edgeRev d).1 = M.edgeRev d.1 :=
  rfl

/-- Every component submap `componentMap M c` is connected as a nonempty ribbon graph. -/
theorem isConnected_componentMap (M : PaperLib.RibbonGraph.{u}) (c : MapComponent M) :
    (componentMap M c).IsConnected := by
  rw [(componentMap M c).isConnected_iff]
  obtain ⟨d₀, hd₀⟩ := M.componentOf_surjective c
  refine ⟨⟨⟨d₀, hd₀⟩⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := M.componentOf_eq_componentOf_iff.mp (y.2.trans x.2.symm)
  have hgmem : (g : Equiv.Perm M.D) ∈ Subgroup.closure {M.rot, M.edgeRev} := by
    rw [← M.monodromyGroup_def]
    exact g.2
  have hreach : ∀ τ ∈ Subgroup.closure {M.rot, M.edgeRev},
      ∀ (a : (componentMap M c).D) (ha : M.componentOf (τ a.1) = c),
      ∃ h : (componentMap M c).monodromyGroup,
        (h : Equiv.Perm (componentMap M c).D) a = ⟨τ a.1, ha⟩ := by
    intro τ hτ
    refine Subgroup.closure_induction
      (fun ρ hρ a ha ↦ ?_) (fun _ _ ↦ ⟨1, Subtype.ext rfl⟩)
      (fun ρ₁ ρ₂ _ h₂mem ih₁ ih₂ a ha ↦ ?_)
      (fun ρ _ ih a ha ↦ ?_) hτ
    · rcases hρ with rfl | rfl
      · exact ⟨⟨(componentMap M c).rot, (componentMap M c).rot_mem_monodromyGroup⟩,
          Subtype.ext rfl⟩
      · exact ⟨⟨(componentMap M c).edgeRev, (componentMap M c).edgeRev_mem_monodromyGroup⟩,
          Subtype.ext rfl⟩
    · have ha₂ : M.componentOf (ρ₂ a.1) = c :=
        (M.componentOf_eq_componentOf_iff.mpr ⟨⟨ρ₂, by rwa [M.monodromyGroup_def]⟩, rfl⟩).trans a.2
      obtain ⟨h₂, hh₂⟩ := ih₂ a ha₂
      obtain ⟨h₁, hh₁⟩ := ih₁ ⟨ρ₂ a.1, ha₂⟩ ha
      refine ⟨h₁ * h₂, ?_⟩
      change (h₁ : Equiv.Perm _) ((h₂ : Equiv.Perm _) a) = ⟨ρ₁ (ρ₂ a.1), ha⟩
      rw [hh₂, hh₁]
    · have ha' : M.componentOf (ρ (ρ⁻¹ a.1)) = c := by simp [a.2]
      obtain ⟨h, hh⟩ := ih ⟨ρ⁻¹ a.1, ha⟩ ha'
      refine ⟨h⁻¹, ?_⟩
      let b : (componentMap M c).D := ⟨ρ⁻¹ a.1, ha⟩
      have hh' : (h : Equiv.Perm _) b = a := hh.trans (Subtype.ext (by simp))
      have hinv : (h : Equiv.Perm _)⁻¹ ((h : Equiv.Perm _) b) = b :=
        (h : Equiv.Perm _).symm_apply_apply b
      exact (congrArg (⇑(h : Equiv.Perm _)⁻¹) hh'.symm).trans hinv
  obtain ⟨h, hh⟩ := hreach g.1 hgmem x (by rw [hg]; exact y.2)
  exact ⟨h, hh.trans (Subtype.ext hg)⟩

/-- Every component submap `componentMap M c` is a connected combinatorial map. -/
theorem isConnectedMap_componentMap (M : PaperLib.RibbonGraph.{u}) (c : MapComponent M) :
    IsConnectedMap (componentMap M c) :=
  (isConnectedMap_iff_isEmpty_or_isConnected _).mpr (Or.inr (isConnected_componentMap M c))

/-- The darts of `componentMap M c` across `c : MapComponent M` partition `M.D`. -/
@[expose]
def componentDartSigmaEquiv (M : PaperLib.RibbonGraph.{u}) :
    (Σ c : MapComponent M, (componentMap M c).D) ≃ M.D where
  toFun p := p.2.1
  invFun d := ⟨M.componentOf d, ⟨d, rfl⟩⟩
  left_inv := fun ⟨_, ⟨d, hd⟩⟩ ↦ by subst hd; rfl
  right_inv _ := rfl

/-- `componentDartSigmaEquiv` forgets the component index and subtype proof. -/
@[simp]
theorem componentDartSigmaEquiv_apply (M : PaperLib.RibbonGraph.{u})
    (c : MapComponent M) (d : (componentMap M c).D) :
    componentDartSigmaEquiv M ⟨c, d⟩ = d.1 :=
  rfl

/-- Inverse of `componentDartSigmaEquiv` sends a dart `d` to its component `M.componentOf d`. -/
@[simp]
theorem componentDartSigmaEquiv_symm_apply (M : PaperLib.RibbonGraph.{u}) (d : M.D) :
    (componentDartSigmaEquiv M).symm d = ⟨M.componentOf d, ⟨d, rfl⟩⟩ :=
  rfl

/-- The edge sets `(componentMap M c).Edge` across `c : MapComponent M` partition `M.Edge`. -/
noncomputable def componentEdgeSigmaEquiv (M : PaperLib.RibbonGraph.{u}) :
    (Σ c : MapComponent M, (componentMap M c).Edge) ≃ M.Edge := by
  let φ : (Σ c : MapComponent M, (componentMap M c).Edge) → M.Edge :=
    fun ⟨c, e⟩ ↦ Quotient.lift (fun d : (componentMap M c).D ↦ M.edgeOf d.1)
      (fun d₁ d₂ h ↦ by
        rcases ((componentMap M c).involutive_edgeRev.sameCycle_iff d₁ d₂).mp h with rfl | hrev
        · rfl
        · have hc : d₁.1 = M.edgeRev d₂.1 := congrArg Subtype.val hrev
          rw [hc, M.edgeOf_edgeRev]) e
  refine Equiv.ofBijective φ ⟨fun ⟨c₁, e₁⟩ ⟨c₂, e₂⟩ h ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨d₁, rfl⟩ := Quotient.exists_rep e₁
    obtain ⟨d₂, rfl⟩ := Quotient.exists_rep e₂
    rcases M.edgeOf_eq_edgeOf_iff.mp h with hd | hd
    · have hc : c₁ = c₂ := d₁.2.symm.trans ((congrArg M.componentOf hd).trans d₂.2)
      subst hc
      exact congrArg (Sigma.mk c₁) (congrArg Quotient.mk'' (Subtype.ext hd))
    · have hc : c₁ = c₂ := d₁.2.symm.trans
        ((congrArg M.componentOf hd).trans ((M.componentOf_edgeRev d₂.1).trans d₂.2))
      subst hc
      have hrev : d₁ = (componentMap M c₁).edgeRev d₂ := Subtype.ext hd
      rw [hrev]
      exact congrArg (Sigma.mk c₁) ((componentMap M c₁).edgeOf_edgeRev d₂)
  · obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    exact ⟨⟨M.componentOf d, (componentMap M (M.componentOf d)).edgeOf ⟨d, rfl⟩⟩, rfl⟩

/-- `componentEdgeSigmaEquiv` sends `(componentMap M c).edgeOf d` to `M.edgeOf d.1`. -/
@[simp]
theorem componentEdgeSigmaEquiv_edgeOf (M : PaperLib.RibbonGraph.{u}) (c : MapComponent M)
    (d : (componentMap M c).D) :
    componentEdgeSigmaEquiv M ⟨c, (componentMap M c).edgeOf d⟩ = M.edgeOf d.1 := by
  rfl

/-- Total edge count of `M` equals the sum of edge counts across its connected map components. -/
theorem sum_edgeCount_componentMap (M : PaperLib.RibbonGraph.{u}) :
    ∑ c : MapComponent M, (componentMap M c).edgeCount = M.edgeCount := by
  simp_rw [PaperLib.RibbonGraph.edgeCount_def]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (componentEdgeSigmaEquiv M)

/-- An empty-dart map has no `MapComponent`s. -/
theorem isEmpty_mapComponent_of_isEmpty (M : PaperLib.RibbonGraph.{u}) [IsEmpty M.D] :
    IsEmpty (MapComponent M) :=
  ⟨fun c ↦ by obtain ⟨d, _⟩ := M.componentOf_surjective c; exact IsEmpty.false d⟩

/-- On a connected combinatorial map, `MapComponent M` is a subsingleton. -/
theorem subsingleton_mapComponent_of_isConnectedMap {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) : Subsingleton (MapComponent M) := by
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  obtain ⟨d₁, rfl⟩ := M.componentOf_surjective c₁
  obtain ⟨d₂, rfl⟩ := M.componentOf_surjective c₂
  obtain ⟨g, hg⟩ := hM.exists_smul_eq d₂ d₁
  exact M.componentOf_eq_componentOf_iff.mpr ⟨g, hg⟩

/-- On a connected map containing a component `c`, `componentMap M c` is canonically isomorphic to
`M`. -/
noncomputable def componentMapIsoOfIsConnected {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) (c : MapComponent M) :
    (componentMap M c).Iso M where
  dart :=
    { toFun := Subtype.val
      invFun := fun d ↦ ⟨d, (subsingleton_mapComponent_of_isConnectedMap hM).elim _ _⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  map_rot _ := rfl
  map_edgeRev _ := rfl

/-! ### Directed Combinatorial Maps (`MapOrientation`) -/

/-- A direction (edge orientation) on a combinatorial map `M`, assigning to each edge `e` its
chosen head dart `e⁺` (`head e`) and hence its tail dart `e⁻ = edgeRev (head e)`. -/
structure MapOrientation (M : PaperLib.RibbonGraph.{u}) where
  /-- Assigned head dart `e⁺` of each edge `e`. -/
  head : M.Edge → M.D
  /-- Each assigned head dart belongs to the edge `e`. -/
  edgeOf_head : ∀ e : M.Edge, M.edgeOf (head e) = e

scoped[Papers.arxiv_2308_13342] attribute [simp] MapOrientation.edgeOf_head

namespace MapOrientation

variable {M : PaperLib.RibbonGraph.{u}}

/-- Two map orientations are equal if and only if they choose the same head dart on every edge. -/
@[ext]
theorem ext {ω₁ ω₂ : MapOrientation M} (h : ∀ e : M.Edge, ω₁.head e = ω₂.head e) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂; congr; funext e; exact h e

/-- Assigned tail dart `e⁻ = M.edgeRev (ω.head e)` of an edge `e`. -/
def tail (ω : MapOrientation M) (e : M.Edge) : M.D :=
  M.edgeRev (ω.head e)

/-- Definitional expansion of `MapOrientation.tail`. -/
theorem tail_def (ω : MapOrientation M) (e : M.Edge) :
    ω.tail e = M.edgeRev (ω.head e) := by
  rfl

/-- Each assigned tail dart belongs to the edge `e`. -/
@[simp]
theorem edgeOf_tail (ω : MapOrientation M) (e : M.Edge) :
    M.edgeOf (ω.tail e) = e := by
  rw [tail_def, M.edgeOf_edgeRev, ω.edgeOf_head]

/-- The head and tail darts of any edge are distinct. -/
@[simp]
theorem head_ne_tail (ω : MapOrientation M) (e : M.Edge) :
    ω.head e ≠ ω.tail e :=
  (M.edgeRev_ne (ω.head e)).symm

/-- The tail and head darts of any edge are distinct. -/
@[simp]
theorem tail_ne_head (ω : MapOrientation M) (e : M.Edge) :
    ω.tail e ≠ ω.head e :=
  M.edgeRev_ne (ω.head e)

/-- Applying `M.edgeRev` to `ω.head e` gives `ω.tail e`. -/
@[simp]
theorem edgeRev_head (ω : MapOrientation M) (e : M.Edge) :
    M.edgeRev (ω.head e) = ω.tail e := by
  rfl

/-- Applying `M.edgeRev` to `ω.tail e` gives `ω.head e`. -/
@[simp]
theorem edgeRev_tail (ω : MapOrientation M) (e : M.Edge) :
    M.edgeRev (ω.tail e) = ω.head e :=
  M.edgeRev_apply_apply (ω.head e)

/-- Every dart of `M` is either the head dart or the tail dart of its underlying edge. -/
theorem eq_head_or_eq_tail (ω : MapOrientation M) (d : M.D) :
    d = ω.head (M.edgeOf d) ∨ d = ω.tail (M.edgeOf d) :=
  M.edgeOf_eq_edgeOf_iff.mp (ω.edgeOf_head (M.edgeOf d)).symm

/-- Equivalence `M.Edge × Bool ≃ M.D` sending `(e, true)` to `e⁺ = ω.head e` and `(e, false)` to
`e⁻ = ω.tail e`. -/
def dartEquiv (ω : MapOrientation M) : M.Edge × Bool ≃ M.D where
  toFun p := if p.2 then ω.head p.1 else ω.tail p.1
  invFun d := (M.edgeOf d, d == ω.head (M.edgeOf d))
  left_inv := fun ⟨e, b⟩ ↦ by cases b <;> simp [ω.tail_ne_head e]
  right_inv d := by
    rcases ω.eq_head_or_eq_tail d with h | h
    · simp [← h]
    · have hne : d ≠ ω.head (M.edgeOf d) := fun hd ↦ ω.tail_ne_head (M.edgeOf d) (h.symm.trans hd)
      simp [hne, h.symm]

/-- `ω.dartEquiv` maps `(e, true)` to `ω.head e`. -/
@[simp]
theorem dartEquiv_true (ω : MapOrientation M) (e : M.Edge) :
    ω.dartEquiv (e, true) = ω.head e := by
  rfl

/-- `ω.dartEquiv` maps `(e, false)` to `ω.tail e`. -/
@[simp]
theorem dartEquiv_false (ω : MapOrientation M) (e : M.Edge) :
    ω.dartEquiv (e, false) = ω.tail e := by
  rfl

/-- Reversing the directions of all edges in `A : Finset M.Edge` by swapping `head` and `tail` on
`A`. -/
def reverseEdges (ω : MapOrientation M) (A : Finset M.Edge) : MapOrientation M where
  head e := if e ∈ A then ω.tail e else ω.head e
  edgeOf_head e := by split_ifs <;> simp

/-- Head dart after reversing edges in `A`. -/
@[simp]
theorem reverseEdges_head (ω : MapOrientation M) (A : Finset M.Edge) (e : M.Edge) :
    (ω.reverseEdges A).head e = if e ∈ A then ω.tail e else ω.head e := by
  rfl

/-- Tail dart after reversing edges in `A`. -/
@[simp]
theorem reverseEdges_tail (ω : MapOrientation M) (A : Finset M.Edge) (e : M.Edge) :
    (ω.reverseEdges A).tail e = if e ∈ A then ω.head e else ω.tail e := by
  rw [tail_def, reverseEdges_head]; split_ifs <;> simp

/-- Reversing the empty edge set leaves `ω` unchanged. -/
@[simp]
theorem reverseEdges_empty (ω : MapOrientation M) :
    ω.reverseEdges ∅ = ω := by
  ext e; simp

/-- Reversing `A` and then `B` equals reversing `symmDiff A B`. -/
theorem reverseEdges_reverseEdges (ω : MapOrientation M) (A B : Finset M.Edge) :
    (ω.reverseEdges A).reverseEdges B = ω.reverseEdges (symmDiff A B) := by
  ext e
  simp only [reverseEdges_head, reverseEdges_tail, Finset.mem_symmDiff]
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> simp [hA, hB]

/-- Under signed-edge dart coordinates `Edge × Bool`, reversing the edges in `A` conjugates the
vertex rotation `M.rot` by `edgeRevRestrict M A`. -/
theorem dartEquiv_symm_permCongr_rot_reverseEdges (ω : MapOrientation M) (A : Finset M.Edge) :
    (ω.reverseEdges A).dartEquiv.symm.permCongr M.rot =
      ω.dartEquiv.symm.permCongr (edgeRevRestrict M A * M.rot * edgeRevRestrict M A) := by
  have hd' (p : M.Edge × Bool) :
      (ω.reverseEdges A).dartEquiv p = edgeRevRestrict M A (ω.dartEquiv p) := by
    rcases p with ⟨e, b⟩
    cases b <;> by_cases hA : e ∈ A <;>
      simp [dartEquiv_true, dartEquiv_false, reverseEdges_head, reverseEdges_tail,
        edgeRevRestrict_apply, hA]
  have hd (d : M.D) :
      (ω.reverseEdges A).dartEquiv.symm d = ω.dartEquiv.symm (edgeRevRestrict M A d) := by
    apply (ω.reverseEdges A).dartEquiv.injective
    rw [Equiv.apply_symm_apply, hd', Equiv.apply_symm_apply, edgeRevRestrict_apply_apply]
  refine Equiv.ext fun p ↦ ?_
  simp [Equiv.permCongr_apply, hd, hd']

/-- Transporting a map orientation across `partialDual M A` with the identical head assignment. -/
def toPartialDual (ω : MapOrientation M) (A : Finset M.Edge) :
    MapOrientation (partialDual M A) where
  head := ω.head
  edgeOf_head := ω.edgeOf_head

/-- Head dart of `ω.toPartialDual A`. -/
@[simp]
theorem toPartialDual_head (ω : MapOrientation M) (A : Finset M.Edge) (e : M.Edge) :
    (ω.toPartialDual A).head e = ω.head e := by
  rfl

/-- Tail dart of `ω.toPartialDual A`. -/
@[simp]
theorem toPartialDual_tail (ω : MapOrientation M) (A : Finset M.Edge) (e : M.Edge) :
    (ω.toPartialDual A).tail e = ω.tail e := by
  rfl

/-- Transporting a map orientation to `mirrorMap M` with the identical head assignment on every
edge (matching surface orientation reversal). -/
def toMirrorMap (ω : MapOrientation M) :
    MapOrientation (mirrorMap M) where
  head := ω.head
  edgeOf_head := ω.edgeOf_head

/-- Head dart of `ω.toMirrorMap`. -/
@[simp]
theorem toMirrorMap_head (ω : MapOrientation M) (e : M.Edge) :
    ω.toMirrorMap.head e = ω.head e := by
  rfl

/-- Tail dart of `ω.toMirrorMap`. -/
@[simp]
theorem toMirrorMap_tail (ω : MapOrientation M) (e : M.Edge) :
    ω.toMirrorMap.tail e = ω.tail e := by
  rfl

/-- Restricting a map orientation `ω` to an induced submap `inducedSubmap M X`. -/
noncomputable def toInducedSubmap (ω : MapOrientation M) (X : Finset M.Edge) :
    MapOrientation (inducedSubmap M X) where
  head e := ⟨ω.head (inducedSubmapEdgeEquiv M X e).1, by
    rw [ω.edgeOf_head]; exact (inducedSubmapEdgeEquiv M X e).2⟩
  edgeOf_head e := by
    let d : (inducedSubmap M X).D := ⟨ω.head (inducedSubmapEdgeEquiv M X e).1, by
      rw [ω.edgeOf_head]; exact (inducedSubmapEdgeEquiv M X e).2⟩
    refine (inducedSubmapEdgeEquiv M X).injective ?_
    change inducedSubmapEdgeEquiv M X ((inducedSubmap M X).edgeOf d) = _
    rw [inducedSubmapEdgeEquiv_edgeOf]
    exact Subtype.ext (ω.edgeOf_head _)

/-- Underlying dart of `(ω.toInducedSubmap X).head e`. -/
@[simp]
theorem coe_toInducedSubmap_head (ω : MapOrientation M) (X : Finset M.Edge)
    (e : (inducedSubmap M X).Edge) :
    ((ω.toInducedSubmap X).head e).1 = ω.head (inducedSubmapEdgeEquiv M X e).1 := by
  rfl

/-- Underlying dart of `(ω.toInducedSubmap X).tail e`. -/
@[simp]
theorem coe_toInducedSubmap_tail (ω : MapOrientation M) (X : Finset M.Edge)
    (e : (inducedSubmap M X).Edge) :
    ((ω.toInducedSubmap X).tail e).1 = ω.tail (inducedSubmapEdgeEquiv M X e).1 := by
  rfl

/-- Restricting a map orientation `ω` to a connected component submap `componentMap M c`. -/
noncomputable def toComponentMap (ω : MapOrientation M) (c : MapComponent M) :
    MapOrientation (componentMap M c) where
  head e := ⟨ω.head (componentEdgeSigmaEquiv M ⟨c, e⟩), by
    obtain ⟨d, rfl⟩ := (componentMap M c).edgeOf_surjective e
    rw [componentEdgeSigmaEquiv_edgeOf]
    rcases M.edgeOf_eq_edgeOf_iff.mp (ω.edgeOf_head (M.edgeOf d.1)) with hd | hd
    · rw [hd]; exact d.2
    · rw [hd, M.componentOf_edgeRev]; exact d.2⟩
  edgeOf_head e := by
    have hmem : M.componentOf (ω.head (componentEdgeSigmaEquiv M ⟨c, e⟩)) = c := by
      obtain ⟨d₀, rfl⟩ := (componentMap M c).edgeOf_surjective e
      rw [componentEdgeSigmaEquiv_edgeOf]
      rcases M.edgeOf_eq_edgeOf_iff.mp (ω.edgeOf_head (M.edgeOf d₀.1)) with hd | hd
      · rw [hd]; exact d₀.2
      · rw [hd, M.componentOf_edgeRev]; exact d₀.2
    let d : (componentMap M c).D := ⟨ω.head (componentEdgeSigmaEquiv M ⟨c, e⟩), hmem⟩
    have hsig : componentEdgeSigmaEquiv M ⟨c, (componentMap M c).edgeOf d⟩ =
        componentEdgeSigmaEquiv M ⟨c, e⟩ := by
      rw [componentEdgeSigmaEquiv_edgeOf]; exact ω.edgeOf_head _
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((componentEdgeSigmaEquiv M).injective hsig)).2

/-- The orientation induced by `ω` on `underlyingGraph M`, directing each edge from the vertex of
its tail dart `e⁻` to the vertex of its head dart `e⁺`. -/
noncomputable def underlyingOrientation (ω : MapOrientation M) :
    (underlyingGraph M).Orientation :=
  let hlink (e : M.Edge) : (underlyingGraph M).IsLink e
      (some (M.vertexOf (ω.tail e))) (some (M.vertexOf (ω.head e))) :=
    (isLink_underlyingGraph_iff M e _ _).mpr ⟨ω.tail e, ω.edgeOf_tail e, rfl, by simp⟩
  { tail := fun e ↦ ⟨some (M.vertexOf (ω.tail e.1)), (hlink e.1).left_mem⟩
    head := fun e ↦ ⟨some (M.vertexOf (ω.head e.1)), (hlink e.1).right_mem⟩
    isLink := fun e ↦ hlink e.1 }

/-- Tail vertex of `ω.underlyingOrientation` on edge `e`. -/
@[simp]
theorem coe_underlyingOrientation_tail (ω : MapOrientation M) (e : E(underlyingGraph M)) :
    (ω.underlyingOrientation.tail e).1 = some (M.vertexOf (ω.tail e.1)) := by
  rfl

/-- Head vertex of `ω.underlyingOrientation` on edge `e`. -/
@[simp]
theorem coe_underlyingOrientation_head (ω : MapOrientation M) (e : E(underlyingGraph M)) :
    (ω.underlyingOrientation.head e).1 = some (M.vertexOf (ω.head e.1)) := by
  rfl

end MapOrientation

/-- Canonical noncomputable choice of edge orientation on any combinatorial map `M`. -/
noncomputable def defaultMapOrientation (M : PaperLib.RibbonGraph.{u}) : MapOrientation M where
  head e := Quotient.out e
  edgeOf_head e := Quotient.out_eq e

/-! ### Running Four-Edge Torus Map Example -/

/-- The four-edge torus combinatorial map on `Fin 4 × Bool` (`0 = a, 1 = b, 2 = c, 3 = d`,
`false = -`, `true = +`) with `rot = (a⁻ b⁺ c⁻ b⁻ d⁻)(a⁺ c⁺ d⁺)` and
`edgeRev = (a⁻ a⁺)(b⁻ b⁺)(c⁻ c⁺)(d⁻ d⁺)`. -/
@[expose]
def exampleMap1 : PaperLib.RibbonGraph.{0} where
  D := Fin 4 × Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot :=
    { toFun := fun
        | (0, false) => (1, true) | (1, true) => (2, false) | (2, false) => (1, false)
        | (1, false) => (3, false) | (3, false) => (0, false) | (0, true) => (2, true)
        | (2, true) => (3, true) | (3, true) => (0, true)
      invFun := fun
        | (1, true) => (0, false) | (2, false) => (1, true) | (1, false) => (2, false)
        | (3, false) => (1, false) | (0, false) => (3, false) | (2, true) => (0, true)
        | (3, true) => (2, true) | (0, true) => (3, true)
      left_inv := by decide
      right_inv := by decide }
  edgeRev :=
    { toFun := fun (i, s) ↦ (i, !s)
      invFun := fun (i, s) ↦ (i, !s)
      left_inv := by decide
      right_inv := by decide }
  isPerfectMatching_edgeRev := by
    rw [TauCeti.isPerfectMatching_iff]
    decide

/-- Equivalence identifying the edges of `exampleMap1` with `Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`).
-/
@[expose]
def exampleMap1EdgeEquiv : exampleMap1.Edge ≃ Fin 4 where
  toFun := Quotient.lift Prod.fst fun (i, s) (j, t) h ↦ by
    rcases (exampleMap1.involutive_edgeRev.sameCycle_iff (i, s) (j, t)).mp h with h1 | h2
    · exact congrArg Prod.fst h1
    · change (i, s) = (j, !t) at h2; exact (Prod.mk.inj h2).1
  invFun i := exampleMap1.edgeOf (i, true)
  left_inv q := by
    obtain ⟨⟨i, s⟩, rfl⟩ := Quotient.exists_rep q
    cases s
    · exact exampleMap1.edgeOf_edgeRev (i, false)
    · rfl
  right_inv _ := rfl

/-- Canonical edge orientation of `exampleMap1` with head `(i, true)` (`e⁺`) and tail `(i, false)`
(`e⁻`). -/
@[expose]
def exampleMap1Orientation : MapOrientation exampleMap1 where
  head e := (exampleMap1EdgeEquiv e, true)
  edgeOf_head e := exampleMap1EdgeEquiv.left_inv e

/-- Exact face permutation `(a⁻ d⁺ b⁻)(a⁺ d⁻ c⁺ b⁺ c⁻)` of `exampleMap1`. -/
theorem facePerm_exampleMap1_apply (x : Fin 4 × Bool) :
    exampleMap1.facePerm x =
      (([(0, false), (3, true), (1, false)] : List (Fin 4 × Bool)).formPerm *
        ([(0, true), (3, false), (2, true), (1, true), (2, false)] :
          List (Fin 4 × Bool)).formPerm) x := by
  rw [exampleMap1.facePerm_eq_rot_inv_mul_edgeRev]
  apply Prod.ext <;> (revert x; decide)

/-- `exampleMap1` has `2` vertices, `4` edges, `2` faces, and genus `1`. -/
theorem invariants_exampleMap1 :
    mapVertexCount exampleMap1 = 2 ∧
      exampleMap1.edgeCount = 4 ∧
      mapFaceCount exampleMap1 = 2 ∧
      mapGenus exampleMap1 = 1 := by
  have : Nonempty exampleMap1.D := ⟨(0, true)⟩
  rw [mapVertexCount_of_nonempty, mapFaceCount_of_nonempty, mapGenus_eq_genus]
  decide

private def exampleMap1EdgeRevRestrict (S : Finset (Fin 4)) : Equiv.Perm (Fin 4 × Bool) where
  toFun p := if p.1 ∈ S then (p.1, !p.2) else p
  invFun p := if p.1 ∈ S then (p.1, !p.2) else p
  left_inv := fun ⟨i, b⟩ ↦ by by_cases h : i ∈ S <;> simp [h]
  right_inv := fun ⟨i, b⟩ ↦ by by_cases h : i ∈ S <;> simp [h]

private theorem exampleMap1EdgeRevRestrict_apply (S : Finset (Fin 4)) (i : Fin 4) (s : Bool) :
    exampleMap1EdgeRevRestrict S (i, s) = if i ∈ S then (i, !s) else (i, s) := rfl

private theorem edgeRevRestrict_exampleMap1 (S : Finset (Fin 4)) :
    edgeRevRestrict exampleMap1 (S.map exampleMap1EdgeEquiv.symm.toEmbedding) =
      exampleMap1EdgeRevRestrict S := by
  refine Equiv.ext fun ⟨i, s⟩ ↦ ?_
  have hmem : exampleMap1.edgeOf (i, s) ∈ S.map exampleMap1EdgeEquiv.symm.toEmbedding ↔
      i ∈ S := by
    rw [Finset.mem_map_equiv]
    cases s <;> rfl
  have hlhs := edgeRevRestrict_apply exampleMap1
    (S.map exampleMap1EdgeEquiv.symm.toEmbedding) (i, s)
  have hrhs := exampleMap1EdgeRevRestrict_apply S i s
  change (edgeRevRestrict exampleMap1 (S.map exampleMap1EdgeEquiv.symm.toEmbedding) (i, s) :
    Fin 4 × Bool) = exampleMap1EdgeRevRestrict S (i, s)
  rw [hlhs, hrhs]
  by_cases hi : i ∈ S
  · have hm : exampleMap1.edgeOf (i, s) ∈ S.map exampleMap1EdgeEquiv.symm.toEmbedding :=
      hmem.mpr hi
    simp only [hm, hi, ↓reduceIte]; rfl
  · have hm : exampleMap1.edgeOf (i, s) ∉ S.map exampleMap1EdgeEquiv.symm.toEmbedding :=
      fun h ↦ hi (hmem.mp h)
    simp only [hm, hi, ↓reduceIte]; rfl

/-- The spanning quasi-trees of `exampleMap1` (under `exampleMap1EdgeEquiv : Edge ≃ Fin 4`) are
precisely `{a}, {c}, {d}, {a,b,c}, {a,c,d}, {b,c,d}`. -/
theorem spanningQuasiTrees_exampleMap1 (S : Finset (Fin 4)) :
    IsSpanningQuasiTree exampleMap1 (S.map exampleMap1EdgeEquiv.symm.toEmbedding) ↔
      S ∈ ({({0} : Finset (Fin 4)), {2}, {3}, {0, 1, 2}, {0, 2, 3}, {1, 2, 3}} :
        Finset (Finset (Fin 4))) := by
  rw [isSpanningQuasiTree_iff_isCyclicPerm, edgeRevRestrict_exampleMap1, isCyclicPerm_iff]
  revert S; decide

/-- `exampleMap1` has `6` spanning quasi-trees. -/
theorem spanningQuasiTreeCount_exampleMap1 :
    spanningQuasiTreeCount exampleMap1 = 6 := by
  rw [spanningQuasiTreeCount_def]
  have hmap : spanningQuasiTreeFinset exampleMap1 =
      ({({0} : Finset (Fin 4)), {2}, {3}, {0, 1, 2}, {0, 2, 3}, {1, 2, 3}} :
        Finset (Finset (Fin 4))).map
        ⟨fun S ↦ S.map exampleMap1EdgeEquiv.symm.toEmbedding,
          fun _ _ h ↦ Finset.map_injective exampleMap1EdgeEquiv.symm.toEmbedding h⟩ := by
    ext T
    simp only [mem_spanningQuasiTreeFinset_iff, Finset.mem_map]
    refine ⟨fun hT ↦ ⟨T.map exampleMap1EdgeEquiv.toEmbedding, ?_, ?_⟩, ?_⟩
    · rw [← spanningQuasiTrees_exampleMap1]
      have hEq : (T.map exampleMap1EdgeEquiv.toEmbedding).map
          exampleMap1EdgeEquiv.symm.toEmbedding = T := by
        ext e; simp [exampleMap1EdgeEquiv]
      rwa [hEq]
    · ext e; simp [exampleMap1EdgeEquiv]
    · rintro ⟨S, hS, rfl⟩
      exact (spanningQuasiTrees_exampleMap1 S).mpr hS
  rw [hmap, Finset.card_map]
  decide

/-- Explicit single-cycle vertex rotation `(a⁻ b⁺ c⁺ d⁺ a⁺ c⁻ b⁻ d⁻)` of the partial dual
`partialDual exampleMap1 {c}`. -/
theorem rot_partialDual_exampleMap1_c :
    (partialDual exampleMap1
      (({2} : Finset (Fin 4)).map exampleMap1EdgeEquiv.symm.toEmbedding)).rot =
      [(0, false), (1, true), (2, true), (3, true),
        (0, true), (2, false), (1, false), (3, false)].formPerm := by
  change edgeRevRestrict exampleMap1 _ * exampleMap1.rot = _
  rw [edgeRevRestrict_exampleMap1]
  ext x; revert x; decide

/-- Explicit single-cycle vertex rotation `(a⁻ b⁻ d⁻ a⁺ c⁻ b⁺ c^+ d^+)` of the partial dual
`partialDual exampleMap1 {a, b, c}`. -/
theorem rot_partialDual_exampleMap1_abc :
    (partialDual exampleMap1
      (({0, 1, 2} : Finset (Fin 4)).map exampleMap1EdgeEquiv.symm.toEmbedding)).rot =
      [(0, false), (1, false), (3, false), (0, true),
        (2, false), (1, true), (2, true), (3, true)].formPerm := by
  change edgeRevRestrict exampleMap1 _ * exampleMap1.rot = _
  rw [edgeRevRestrict_exampleMap1]
  ext x; revert x; decide

/-- Both `partialDual exampleMap1 {c}` and `partialDual exampleMap1 {a, b, c}` are bouquets. -/
theorem isBouquet_partialDual_exampleMap1 :
    IsBouquet (partialDual exampleMap1
        (({2} : Finset (Fin 4)).map exampleMap1EdgeEquiv.symm.toEmbedding)) ∧
      IsBouquet (partialDual exampleMap1
        (({0, 1, 2} : Finset (Fin 4)).map exampleMap1EdgeEquiv.symm.toEmbedding)) := by
  simp only [← isSpanningQuasiTree_iff_isBouquet_partialDual, spanningQuasiTrees_exampleMap1]
  decide

end Papers.arxiv_2308_13342
