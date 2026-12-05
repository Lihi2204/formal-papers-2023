module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Trinity Vittadello, "Transformations
   on hypergraph families", arXiv:2309.13641 (v1), https://arxiv.org/abs/2309.13641v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13641.Hypergraph
public import PaperLib.Combinatorics.Hypergraph.Quotient

/-!
# Quotient Hypergraphs, Vertex-Augmented Quotients, and Connectivity Bridges

This module formalizes the quotient-hypergraph constructions from Section 2 (definitions of the
intrinsic quotient `X / R`, vertex-augmented hypergraphs, vertex-augmented quotients `X // R_F`,
and their canonical isomorphism) together with ambient-quotient bridge lemmas needed for quotient
hypergraph transformations in Section 4 of Sean Trinity Vittadello,
*Transformations on hypergraph families* (`arXiv:2309.13641v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_13641.FinHypergraph.quotient`,
  `Papers.arxiv_2309_13641.FinHypergraph.quotientProj`,
  `Papers.arxiv_2309_13641.FinHypergraph.mem_quotient_edges_iff`,
  `Papers.arxiv_2309_13641.FinHypergraph.mem_quotient_edges_iff_inter_subset`,
  `Papers.arxiv_2309_13641.FinHypergraph.quotient_toSimpleHypergraph`: intrinsic quotient
  hypergraph `X / R`, projection, hyperedge characterizations, and bridge to
  `Hypergraph.quotient`.
- `Papers.arxiv_2309_13641.FinHypergraph.vertexAugmented`,
  `Papers.arxiv_2309_13641.FinHypergraph.vaugQuotient`,
  `Papers.arxiv_2309_13641.FinHypergraph.vaugQuotientProj`,
  `Papers.arxiv_2309_13641.FinHypergraph.vaugQuotient_toSimpleHypergraph`: vertex-augmented
  hypergraph `(F, E(X))` and vertex-augmented quotient `X // R_F` bridged to
  `Hypergraph.vaugQuotient`.
- `Papers.arxiv_2309_13641.FinHypergraph.quotientIsoVaugQuotient`,
  `Papers.arxiv_2309_13641.FinHypergraph.quotientVaugMap`,
  `Papers.arxiv_2309_13641.FinHypergraph.quotientVaugInv`,
  `Papers.arxiv_2309_13641.FinHypergraph.quotientVaugInv_eq_of_mem`,
  `Papers.arxiv_2309_13641.FinHypergraph.mem_quotient_edges_iff_map_mem_vaugQuotient`: canonical
  isomorphism `X / R ≃ X // R_F` via `Hypergraph.quotientIsoVaugQuotient` (`prop:IsoQuot`).
- `Papers.arxiv_2309_13641.FinHypergraph.ambQuotient`,
  `Papers.arxiv_2309_13641.FinHypergraph.ambQuotientFamily`,
  `Papers.arxiv_2309_13641.TaggedEdge.quotient`,
  `Papers.arxiv_2309_13641.FinHypergraph.VertConnected.ambQuotient`,
  `Papers.arxiv_2309_13641.FinHypergraph.IsConnected.ambQuotient`,
  `Papers.arxiv_2309_13641.FinHypergraph.ambQuotient_mem_components_of_components_subset`,
  `Papers.arxiv_2309_13641.FinHypergraph.exists_components_subset_of_mem_ambQuotient_components`,
  `Papers.arxiv_2309_13641.FinHypergraph.ambQuotient_directDiff_of_vertDisjoint`: ambient
  quotient `X // R` (`R : Setoid V`) and preservation of unions, direct sums, connectivity,
  components, and direct differences.

## Source correspondence

- `main.tex` (`arXiv:2309.13641v1`):
  - `\label{def:QuotHyp}`: `FinHypergraph.quotient`, `FinHypergraph.quotient_verts`,
    `FinHypergraph.mem_quotient_edges_iff`, `FinHypergraph.mem_quotient_edges_iff_inter_subset`,
    `FinHypergraph.quotientProj`, `FinHypergraph.quotient_toSimpleHypergraph`.
  - `\label{def:VaugH}`: `FinHypergraph.vertexAugmented`, `FinHypergraph.vaugQuotient`,
    `FinHypergraph.vaugQuotient_verts`, `FinHypergraph.mem_vaugQuotient_edges_iff`,
    `FinHypergraph.vaugQuotientProj`, `FinHypergraph.vaugQuotient_toSimpleHypergraph`.
  - `\label{prop:IsoQuot}`: `FinHypergraph.quotientIsoVaugQuotient`,
    `FinHypergraph.quotientVaugMap`, `FinHypergraph.quotientVaugInv`,
    `FinHypergraph.quotientVaugInv_eq_of_mem`,
    `FinHypergraph.mem_quotient_edges_iff_map_mem_vaugQuotient`.
  - Section 2 ambient quotient notation and Section 4 bridges:
    `FinHypergraph.ambQuotient`, `FinHypergraph.ambQuotientFamily`, `TaggedEdge.quotient`,
    `FinHypergraph.ambQuotient_null`, `FinHypergraph.ambQuotient_null_iff`,
    `FinHypergraph.ambQuotient_mono`, `FinHypergraph.ambQuotient_union`,
    `FinHypergraph.ambQuotient_oplus`, `FinHypergraph.ambQuotient_directSum`,
    `FinHypergraph.VertConnected.ambQuotient`, `FinHypergraph.IsConnected.ambQuotient`,
    `FinHypergraph.ambQuotient_mem_components_of_components_subset`,
    `FinHypergraph.exists_components_subset_of_mem_ambQuotient_components`,
    `FinHypergraph.ambQuotient_directDiff_of_vertDisjoint`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2309_13641

namespace FinHypergraph

/-! ### Intrinsic Quotient Hypergraphs -/

section IntrinsicQuotient

variable {V M : Type*} {loops : Bool}

/-- The *quotient hypergraph* `X / R` of `X` under an equivalence relation `R` on `X.verts`, whose
vertices are all `R`-equivalence classes on `X.verts` and whose hyperedges are the projected
images of hyperedges of `X` having cardinality at least `minEdgeCard loops`. -/
noncomputable def quotient (X : FinHypergraph V M loops) (R : Setoid X.verts) :
    FinHypergraph (Quotient R) Unit loops :=
  let _ := Classical.decEq (Quotient R)
  let _ := Classical.decEq (Finset (Quotient R))
  let _ := Classical.decEq (TaggedEdge (Quotient R) Unit loops)
  let rawEdges : Finset (Finset (Quotient R)) :=
    X.edges.attach.image fun e ↦
      e.1.verts.attach.image fun v ↦ Quotient.mk R ⟨v.1, X.edge_subset e.1 e.2 v.2⟩
  { verts := X.verts.attach.image (Quotient.mk R)
    edges := (rawEdges.filter (fun g ↦ minEdgeCard loops ≤ g.card)).attach.image
      fun f ↦ ⟨f.1, (), ((Finset.mem_filter (p := fun g : Finset (Quotient R) ↦
        minEdgeCard loops ≤ g.card)).mp f.2).2⟩
    edge_subset := by
      intro f hf q hq
      rcases Finset.mem_image.mp hf with ⟨⟨s, hs⟩, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hs).1 with ⟨⟨e, he⟩, -, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨⟨v, hv⟩, -, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, X.edge_subset e he hv⟩) }

@[simp] theorem mem_quotient_verts {X : FinHypergraph V M loops} {R : Setoid X.verts}
    (q : Quotient R) : q ∈ (X.quotient R).verts := by
  classical
  induction q using Quotient.inductionOn with
  | _ x =>
    dsimp [quotient]
    rw [Subsingleton.elim (Classical.decEq (Quotient R)) inferInstance]
    exact Finset.mem_image_of_mem _ (Finset.mem_attach _ x)

theorem quotient_verts (X : FinHypergraph V M loops) (R : Setoid X.verts)
    [DecidableEq (Quotient R)] :
    (X.quotient R).verts = X.verts.attach.image (Quotient.mk R) := by
  ext q
  simp only [mem_quotient_verts, true_iff, Finset.mem_image, Finset.mem_attach, true_and]
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨x, rfl⟩

@[simp] theorem coe_quotient_verts (X : FinHypergraph V M loops) (R : Setoid X.verts) :
    ((X.quotient R).verts : Set (Quotient R)) = Set.univ := by
  ext q; simp

theorem quotient_verts_eq_univ (X : FinHypergraph V M loops) (R : Setoid X.verts)
    [Fintype (Quotient R)] : (X.quotient R).verts = Finset.univ := by
  ext q; simp

private lemma quotient_image_eq_of_forall {X : FinHypergraph V M loops} {R : Setoid X.verts}
    [DecidableEq (Quotient R)] {f : TaggedEdge (Quotient R) Unit loops}
    {e : TaggedEdge V M loops} (he : e ∈ X.edges)
    (h : ∀ q : Quotient R,
      q ∈ f.verts ↔ ∃ v, ∃ hv : v ∈ e.verts, Quotient.mk R ⟨v, X.edge_subset e he hv⟩ = q) :
    f.verts = e.verts.attach.image (fun v ↦ Quotient.mk R ⟨v.1, X.edge_subset e he v.2⟩) := by
  ext q; rw [h q, Finset.mem_image]
  exact ⟨fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, hv⟩, Finset.mem_attach _ _, hq⟩,
    fun ⟨⟨v, hv⟩, _, hq⟩ ↦ ⟨v, hv, hq⟩⟩

theorem mem_quotient_edges_iff_forall {X : FinHypergraph V M loops} {R : Setoid X.verts}
    {f : TaggedEdge (Quotient R) Unit loops} :
    f ∈ (X.quotient R).edges ↔
      ∃ (e : TaggedEdge V M loops) (he : e ∈ X.edges), ∀ q : Quotient R,
        q ∈ f.verts ↔
          ∃ v, ∃ hv : v ∈ e.verts, Quotient.mk R ⟨v, X.edge_subset e he hv⟩ = q := by
  let _ := Classical.decEq (Quotient R)
  dsimp [quotient]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨s, ⟨⟨e, he, rfl⟩, -⟩, rfl⟩
    refine ⟨e, he, fun q ↦ ?_⟩
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  · rintro ⟨e, he, hf⟩
    let s : Finset (Quotient R) :=
      e.verts.attach.image fun v ↦ Quotient.mk R ⟨v.1, X.edge_subset e he v.2⟩
    have hsf : f.verts = s := by
      ext q; rw [hf q, Finset.mem_image]
      exact ⟨fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, hv⟩, Finset.mem_attach _ _, hq⟩,
        fun ⟨⟨v, hv⟩, _, hq⟩ ↦ ⟨v, hv, hq⟩⟩
    exact ⟨s, ⟨⟨e, he, rfl⟩, hsf ▸ f.card_ge⟩, TaggedEdge.ext hsf.symm (Subsingleton.elim () _)⟩

@[simp, grind =] theorem mem_quotient_edges_iff {X : FinHypergraph V M loops} {R : Setoid X.verts}
    [DecidableEq (Quotient R)] {f : TaggedEdge (Quotient R) Unit loops} :
    f ∈ (X.quotient R).edges ↔
      ∃ (e : TaggedEdge V M loops) (he : e ∈ X.edges),
        f.verts =
          e.verts.attach.image (fun v ↦ Quotient.mk R ⟨v.1, X.edge_subset e he v.2⟩) := by
  rw [mem_quotient_edges_iff_forall]
  refine exists₂_congr fun e he ↦ ⟨quotient_image_eq_of_forall he, fun h q ↦ ?_⟩
  rw [h, Finset.mem_image]
  exact ⟨fun ⟨⟨v, hv⟩, _, hq⟩ ↦ ⟨v, hv, hq⟩,
    fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, hv⟩, Finset.mem_attach _ _, hq⟩⟩

/-- Elementwise incidence characterization of hyperedges in `X.quotient R`: `f` belongs to
`(X.quotient R).edges` iff there exists `e ∈ X.edges` meeting every class `[v_i]_R ∈ f`
(`(e ∩ [v_i]_R).Nonempty`) and contained in the union `⋃_{q ∈ f} [q]_R`. -/
theorem mem_quotient_edges_iff_inter_subset {X : FinHypergraph V M loops} {R : Setoid X.verts}
    {f : TaggedEdge (Quotient R) Unit loops} :
    f ∈ (X.quotient R).edges ↔
      ∃ e ∈ X.edges,
        (∀ q ∈ f.verts,
          ((e.verts : Set V) ∩
            {v : V | ∃ hv : v ∈ X.verts, Quotient.mk R ⟨v, hv⟩ = q}).Nonempty) ∧
        (e.verts : Set V) ⊆
          ⋃ q ∈ f.verts, {v : V | ∃ hv : v ∈ X.verts, Quotient.mk R ⟨v, hv⟩ = q} := by
  rw [mem_quotient_edges_iff_forall]
  constructor
  · rintro ⟨e, he, hf⟩
    refine ⟨e, he, fun q hq ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨v, hve, hvq⟩ := (hf q).mp hq
      exact ⟨v, hve, X.edge_subset e he hve, hvq⟩
    · refine Set.mem_iUnion₂.mpr ⟨Quotient.mk R ⟨v, X.edge_subset e he hv⟩, ?_,
        X.edge_subset e he hv, rfl⟩
      exact (hf _).mpr ⟨v, hv, rfl⟩
  · rintro ⟨e, he, h1, h2⟩
    refine ⟨e, he, fun q ↦ ⟨fun hq ↦ ?_, ?_⟩⟩
    · obtain ⟨v, hve, _, hvq⟩ := h1 q hq
      exact ⟨v, hve, hvq⟩
    · rintro ⟨v, hve, rfl⟩
      obtain ⟨q', hq', _, hqq'⟩ := Set.mem_iUnion₂.mp (h2 hve)
      exact hqq' ▸ hq'

/-- The canonical projection `θ : V(X) → V(X / R)` sending `v` to `[v]_R`. -/
def quotientProj (X : FinHypergraph V M loops) (R : Setoid X.verts) :
    X.verts → (X.quotient R).verts :=
  fun v ↦ ⟨Quotient.mk R v, mem_quotient_verts _⟩

@[simp] lemma quotientProj_coe (X : FinHypergraph V M loops) (R : Setoid X.verts)
    (v : X.verts) : (X.quotientProj R v : Quotient R) = Quotient.mk R v := rfl

theorem quotientProj_surjective (X : FinHypergraph V M loops) (R : Setoid X.verts) :
    Function.Surjective (X.quotientProj R) := by
  rintro ⟨q, _⟩
  induction q using Quotient.inductionOn with | _ x => exact ⟨x, Subtype.ext rfl⟩

/-- Canonical bridge identifying `(X.quotient R).toSimpleHypergraph` with
`X.toSimpleHypergraph.quotient R (minEdgeCard loops)`. -/
theorem quotient_toSimpleHypergraph (X : FinHypergraph V M loops) (R : Setoid X.verts) :
    (X.quotient R).toSimpleHypergraph = X.toSimpleHypergraph.quotient R (minEdgeCard loops) := by
  classical
  apply Hypergraph.ext
  · ext q; change q ∈ (X.quotient R).verts ↔ q ∈ Set.univ; simp
  · ext s
    change (∃ f ∈ (X.quotient R).edges, (f.verts : Set _) = s) ↔
      (minEdgeCard loops : ENat) ≤ s.encard ∧ ∃ e ∈ E(X.toSimpleHypergraph),
        s = (fun x : V(X.toSimpleHypergraph) ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' e)
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← f.verts.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset, Nat.cast_le]
        exact f.card_ge
      obtain ⟨e, he, hfe⟩ := mem_quotient_edges_iff.mp hf
      refine ⟨(e.verts : Set V), mem_toSimpleHypergraph_edgeSet_iff.mpr ⟨e, he, rfl⟩, ?_⟩
      ext q; simp only [Finset.mem_coe, hfe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨v, hv, hq⟩ ↦ ⟨v, X.edge_subset e he hv, hv, hq⟩,
        fun ⟨v, _, hv, hq⟩ ↦ ⟨v, hv, hq⟩⟩
    · rintro ⟨hcard, eSet, heSet, rfl⟩
      obtain ⟨e, he, rfl⟩ := mem_toSimpleHypergraph_edgeSet_iff.mp heSet
      let sFin : Finset (Quotient R) :=
        e.verts.attach.image fun v ↦ Quotient.mk R ⟨v.1, X.edge_subset e he v.2⟩
      have hcoe : (sFin : Set (Quotient R)) =
          (fun x : V(X.toSimpleHypergraph) ↦ Quotient.mk R x) ''
            (Subtype.val ⁻¹' (e.verts : Set V)) := by
        ext q; simp only [sFin, Finset.coe_image, Finset.coe_attach, Set.image_univ,
          Set.mem_range, Subtype.exists, Set.mem_image, Set.mem_preimage, Finset.mem_coe]
        exact ⟨fun ⟨v, hv, hq⟩ ↦ ⟨v, X.edge_subset e he hv, hv, hq⟩,
          fun ⟨v, _, hv, hq⟩ ↦ ⟨v, hv, hq⟩⟩
      have hsFin_card : minEdgeCard loops ≤ sFin.card := by
        have hcard' : (minEdgeCard loops : ENat) ≤ (sFin : Set (Quotient R)).encard := hcoe ▸ hcard
        rwa [← sFin.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset, Nat.cast_le] at hcard'
      exact ⟨⟨sFin, (), hsFin_card⟩, mem_quotient_edges_iff.mpr ⟨e, he, rfl⟩, hcoe⟩

end IntrinsicQuotient

/-! ### Vertex-Augmented Hypergraphs, Quotients, and Canonical Isomorphism (`prop:IsoQuot`) -/

section VertexAugmented

variable {V M : Type*} {loops : Bool}

/-- The *vertex-augmented hypergraph* `Z := (F, E(X))` of `X` with respect to a finite superset
`F ⊇ X.verts`. -/
def vertexAugmented (X : FinHypergraph V M loops) (F : Finset V) (hVF : X.verts ⊆ F) :
    FinHypergraph V M loops where
  verts := F
  edges := X.edges
  edge_subset e he := (X.edge_subset e he).trans hVF

lemma vertexAugmented_def (X : FinHypergraph V M loops) (F : Finset V) (hVF : X.verts ⊆ F) :
    X.vertexAugmented F hVF =
      ⟨F, X.edges, fun e he ↦ (X.edge_subset e he).trans hVF⟩ := rfl

@[simp, grind =] theorem vertexAugmented_verts (X : FinHypergraph V M loops) (F : Finset V)
    (hVF : X.verts ⊆ F) : (X.vertexAugmented F hVF).verts = F := rfl

@[simp, grind =] theorem vertexAugmented_edges (X : FinHypergraph V M loops) (F : Finset V)
    (hVF : X.verts ⊆ F) : (X.vertexAugmented F hVF).edges = X.edges := rfl

theorem isStrongSub_vertexAugmented (X : FinHypergraph V M loops) (F : Finset V)
    (hVF : X.verts ⊆ F) : X.IsStrongSub (X.vertexAugmented F hVF) :=
  ⟨hVF, Finset.Subset.refl _⟩

/-- The *vertex-augmented quotient hypergraph* `X // R_F` of `X` under an equivalence relation
`R_F : Setoid F` on a superset `F ⊇ X.verts`, having vertex set `{[v]_{R_F} | v ∈ X.verts}` and
hyperedges given by projections of `X.edges` of cardinality at least `minEdgeCard loops`. -/
noncomputable def vaugQuotient (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F) :
    FinHypergraph (Quotient R_F) Unit loops :=
  let _ := Classical.decEq (Quotient R_F)
  let _ := Classical.decEq (Finset (Quotient R_F))
  let _ := Classical.decEq (TaggedEdge (Quotient R_F) Unit loops)
  let rawEdges : Finset (Finset (Quotient R_F)) :=
    X.edges.attach.image fun e ↦
      e.1.verts.attach.image fun v ↦ Quotient.mk R_F ⟨v.1, hVF (X.edge_subset e.1 e.2 v.2)⟩
  { verts := X.verts.attach.image fun v ↦ Quotient.mk R_F ⟨v.1, hVF v.2⟩
    edges := (rawEdges.filter (fun g ↦ minEdgeCard loops ≤ g.card)).attach.image
      fun f ↦ ⟨f.1, (), ((Finset.mem_filter (p := fun g : Finset (Quotient R_F) ↦
        minEdgeCard loops ≤ g.card)).mp f.2).2⟩
    edge_subset := by
      intro f hf q hq
      rcases Finset.mem_image.mp hf with ⟨⟨s, hs⟩, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hs).1 with ⟨⟨e, he⟩, -, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨⟨v, hv⟩, -, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, X.edge_subset e he hv⟩) }

@[simp, grind =] theorem mem_vaugQuotient_verts_iff {X : FinHypergraph V M loops} {F : Set V}
    {hVF : (X.verts : Set V) ⊆ F} {R_F : Setoid F} {q : Quotient R_F} :
    q ∈ (X.vaugQuotient F hVF R_F).verts ↔
      ∃ v, ∃ hv : v ∈ X.verts, Quotient.mk R_F ⟨v, hVF hv⟩ = q := by
  classical
  dsimp [vaugQuotient]
  rw [Subsingleton.elim (Classical.decEq (Quotient R_F)) inferInstance]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]

theorem vaugQuotient_verts (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F) [DecidableEq (Quotient R_F)] :
    (X.vaugQuotient F hVF R_F).verts =
      X.verts.attach.image fun v ↦ Quotient.mk R_F ⟨v.1, hVF v.2⟩ := by
  ext q
  simp only [mem_vaugQuotient_verts_iff, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]

private lemma vaugQuotient_image_eq_of_forall {X : FinHypergraph V M loops} {F : Set V}
    {hVF : (X.verts : Set V) ⊆ F} {R_F : Setoid F} [DecidableEq (Quotient R_F)]
    {f : TaggedEdge (Quotient R_F) Unit loops} {e : TaggedEdge V M loops} (he : e ∈ X.edges)
    (h : ∀ q : Quotient R_F, q ∈ f.verts ↔
      ∃ v, ∃ hv : v ∈ e.verts, Quotient.mk R_F ⟨v, hVF (X.edge_subset e he hv)⟩ = q) :
    f.verts =
      e.verts.attach.image (fun v ↦ Quotient.mk R_F ⟨v.1, hVF (X.edge_subset e he v.2)⟩) := by
  ext q; rw [h q, Finset.mem_image]
  exact ⟨fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, hv⟩, Finset.mem_attach _ _, hq⟩,
    fun ⟨⟨v, hv⟩, _, hq⟩ ↦ ⟨v, hv, hq⟩⟩

theorem mem_vaugQuotient_edges_iff_forall {X : FinHypergraph V M loops} {F : Set V}
    {hVF : (X.verts : Set V) ⊆ F} {R_F : Setoid F}
    {f : TaggedEdge (Quotient R_F) Unit loops} :
    f ∈ (X.vaugQuotient F hVF R_F).edges ↔
      ∃ (e : TaggedEdge V M loops) (he : e ∈ X.edges), ∀ q : Quotient R_F,
        q ∈ f.verts ↔
          ∃ v, ∃ hv : v ∈ e.verts, Quotient.mk R_F ⟨v, hVF (X.edge_subset e he hv)⟩ = q := by
  let _ := Classical.decEq (Quotient R_F)
  dsimp [vaugQuotient]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨s, ⟨⟨e, he, rfl⟩, -⟩, rfl⟩
    refine ⟨e, he, fun q ↦ ?_⟩
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  · rintro ⟨e, he, hf⟩
    let s : Finset (Quotient R_F) :=
      e.verts.attach.image fun v ↦ Quotient.mk R_F ⟨v.1, hVF (X.edge_subset e he v.2)⟩
    have hsf : f.verts = s := by
      ext q; rw [hf q, Finset.mem_image]
      exact ⟨fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, hv⟩, Finset.mem_attach _ _, hq⟩,
        fun ⟨⟨v, hv⟩, _, hq⟩ ↦ ⟨v, hv, hq⟩⟩
    exact ⟨s, ⟨⟨e, he, rfl⟩, hsf ▸ f.card_ge⟩, TaggedEdge.ext hsf.symm (Subsingleton.elim () _)⟩

@[simp, grind =] theorem mem_vaugQuotient_edges_iff {X : FinHypergraph V M loops} {F : Set V}
    {hVF : (X.verts : Set V) ⊆ F} {R_F : Setoid F} [DecidableEq (Quotient R_F)]
    {f : TaggedEdge (Quotient R_F) Unit loops} :
    f ∈ (X.vaugQuotient F hVF R_F).edges ↔
      ∃ (e : TaggedEdge V M loops) (he : e ∈ X.edges),
        f.verts = e.verts.attach.image
          (fun v ↦ Quotient.mk R_F ⟨v.1, hVF (X.edge_subset e he v.2)⟩) := by
  rw [mem_vaugQuotient_edges_iff_forall]
  refine exists₂_congr fun e he ↦ ⟨vaugQuotient_image_eq_of_forall he, fun h q ↦ ?_⟩
  rw [h, Finset.mem_image]
  exact ⟨fun ⟨⟨v, hv⟩, _, hq⟩ ↦ ⟨v, hv, hq⟩, fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, hv⟩, Finset.mem_attach _ _, hq⟩⟩

/-- The canonical projection `θ : V(X) → V(X // R_F)` sending `v` to `[v]_{R_F}`. -/
def vaugQuotientProj (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F) :
    X.verts → (X.vaugQuotient F hVF R_F).verts :=
  fun v ↦ ⟨Quotient.mk R_F ⟨v.1, hVF v.2⟩, mem_vaugQuotient_verts_iff.mpr ⟨v.1, v.2, rfl⟩⟩

@[simp] lemma vaugQuotientProj_coe (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F) (v : X.verts) :
    (X.vaugQuotientProj F hVF R_F v : Quotient R_F) = Quotient.mk R_F ⟨v.1, hVF v.2⟩ := rfl

theorem vaugQuotientProj_surjective (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F) :
    Function.Surjective (X.vaugQuotientProj F hVF R_F) := by
  rintro ⟨q, hq⟩
  obtain ⟨v, hv, rfl⟩ := mem_vaugQuotient_verts_iff.mp hq
  exact ⟨⟨v, hv⟩, Subtype.ext rfl⟩

/-- Canonical bridge identifying `(X.vaugQuotient F hVF R_F).toSimpleHypergraph` with
`X.toSimpleHypergraph.vaugQuotient F hVF R_F (minEdgeCard loops)`. -/
theorem vaugQuotient_toSimpleHypergraph (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F) :
    (X.vaugQuotient F hVF R_F).toSimpleHypergraph =
      X.toSimpleHypergraph.vaugQuotient F hVF R_F (minEdgeCard loops) := by
  classical
  apply Hypergraph.ext
  · ext q
    change q ∈ (X.vaugQuotient F hVF R_F).verts ↔
      q ∈ (fun x : V(X.toSimpleHypergraph) ↦ Quotient.mk R_F ⟨x.1, hVF x.2⟩) '' Set.univ
    simp [mem_vaugQuotient_verts_iff]
  · ext s
    change (∃ f ∈ (X.vaugQuotient F hVF R_F).edges, (f.verts : Set _) = s) ↔
      (minEdgeCard loops : ENat) ≤ s.encard ∧ ∃ e ∈ E(X.toSimpleHypergraph),
        s = (fun x : F ↦ Quotient.mk R_F x) '' (Subtype.val ⁻¹' e)
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← f.verts.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset, Nat.cast_le]
        exact f.card_ge
      obtain ⟨e, he, hfe⟩ := mem_vaugQuotient_edges_iff.mp hf
      refine ⟨(e.verts : Set V), mem_toSimpleHypergraph_edgeSet_iff.mpr ⟨e, he, rfl⟩, ?_⟩
      ext q; simp only [Finset.mem_coe, hfe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨v, hv, hq⟩ ↦ ⟨v, hVF (X.edge_subset e he hv), hv, hq⟩,
        fun ⟨v, _, hv, hq⟩ ↦ ⟨v, hv, hq⟩⟩
    · rintro ⟨hcard, eSet, heSet, rfl⟩
      obtain ⟨e, he, rfl⟩ := mem_toSimpleHypergraph_edgeSet_iff.mp heSet
      let sFin : Finset (Quotient R_F) :=
        e.verts.attach.image fun v ↦ Quotient.mk R_F ⟨v.1, hVF (X.edge_subset e he v.2)⟩
      have hcoe : (sFin : Set (Quotient R_F)) =
          (fun x : F ↦ Quotient.mk R_F x) '' (Subtype.val ⁻¹' (e.verts : Set V)) := by
        ext q; simp only [sFin, Finset.coe_image, Finset.coe_attach, Set.image_univ,
          Set.mem_range, Subtype.exists, Set.mem_image, Set.mem_preimage, Finset.mem_coe]
        exact ⟨fun ⟨v, hv, hq⟩ ↦ ⟨v, hVF (X.edge_subset e he hv), hv, hq⟩,
          fun ⟨v, _, hv, hq⟩ ↦ ⟨v, hv, hq⟩⟩
      have hsFin_card : minEdgeCard loops ≤ sFin.card := by
        have hcard' : (minEdgeCard loops : ENat) ≤ (sFin : Set (Quotient R_F)).encard :=
          hcoe ▸ hcard
        rwa [← sFin.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset, Nat.cast_le] at hcard'
      exact ⟨⟨sFin, (), hsFin_card⟩, mem_vaugQuotient_edges_iff.mpr ⟨e, he, rfl⟩, hcoe⟩

/-- When `F` is finite, `X // R_F` has the exact same hyperedges as the intrinsic quotient
`(X.vertexAugmented F hVF) / R_F` of the vertex-augmented hypergraph. -/
theorem vaugQuotient_edges_eq_vertexAugmented_quotient (X : FinHypergraph V M loops)
    (F : Finset V) (hVF : X.verts ⊆ F) (R_F : Setoid F) :
    (X.vaugQuotient (F : Set V) (Finset.coe_subset.mpr hVF) R_F).edges =
      ((X.vertexAugmented F hVF).quotient R_F).edges := by
  ext f
  exact mem_vaugQuotient_edges_iff_forall.trans
    (@mem_quotient_edges_iff_forall V M loops (X.vertexAugmented F hVF) R_F f).symm

/-- When `F` is finite, `X // R_F` is a strong subhypergraph of
`(X.vertexAugmented F hVF) / R_F`. -/
theorem vaugQuotient_isStrongSub_vertexAugmented_quotient (X : FinHypergraph V M loops)
    (F : Finset V) (hVF : X.verts ⊆ F) (R_F : Setoid F) :
    (X.vaugQuotient (F : Set V) (Finset.coe_subset.mpr hVF) R_F).IsStrongSub
      ((X.vertexAugmented F hVF).quotient R_F) :=
  ⟨fun q _ ↦ mem_quotient_verts (X := X.vertexAugmented F hVF) q,
    (vaugQuotient_edges_eq_vertexAugmented_quotient X F hVF R_F).subset⟩

/-- Raw quotient-level vertex map `[v]_R ↦ [v]_{R_F}` where `R` is the restriction of `R_F` to
`X.verts`. -/
def quotientVaugLift (X : FinHypergraph V M loops) (F : Set V) (hVF : (X.verts : Set V) ⊆ F)
    (R_F : Setoid F) :
    Quotient (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩) → Quotient R_F :=
  Quotient.lift (fun v : X.verts ↦ Quotient.mk R_F ⟨v.1, hVF v.2⟩) fun _ _ h ↦ Quotient.sound h

@[simp] lemma quotientVaugLift_mk (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F) (v : X.verts) :
    X.quotientVaugLift F hVF R_F
      (Quotient.mk (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩) v) =
      Quotient.mk R_F ⟨v.1, hVF v.2⟩ := rfl

theorem quotientVaugLift_injective (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F) :
    Function.Injective (X.quotientVaugLift F hVF R_F) := by
  intro p q hpq
  induction p using Quotient.inductionOn with | _ x =>
  induction q using Quotient.inductionOn with | _ y =>
  have hrel : (⟨x.1, hVF x.2⟩ : F) ≈ ⟨y.1, hVF y.2⟩ :=
    Quotient.exact (hpq : Quotient.mk R_F ⟨x.1, hVF x.2⟩ = Quotient.mk R_F ⟨y.1, hVF y.2⟩)
  exact Quotient.sound hrel

/-- Canonical vertex map `φ : V(X / R) → V(X // R_F)` given by `[v]_R ↦ [v]_{R_F}`. -/
def quotientVaugMap (X : FinHypergraph V M loops) (F : Set V) (hVF : (X.verts : Set V) ⊆ F)
    (R_F : Setoid F) :
    (X.quotient (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩)).verts →
      (X.vaugQuotient F hVF R_F).verts :=
  fun q ↦ ⟨X.quotientVaugLift F hVF R_F q.1, by
    rcases q with ⟨q, _⟩
    induction q using Quotient.inductionOn with
    | _ v => exact mem_vaugQuotient_verts_iff.mpr ⟨v.1, v.2, rfl⟩⟩

@[simp] lemma quotientVaugMap_coe (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F)
    (q : (X.quotient (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩)).verts) :
    (X.quotientVaugMap F hVF R_F q : Quotient R_F) = X.quotientVaugLift F hVF R_F q.1 := rfl

/-- Inverse vertex map `φ⁻¹ : V(X // R_F) → V(X / R)` choosing a representative in `V(X)`. -/
noncomputable def quotientVaugInv (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F) :
    (X.vaugQuotient F hVF R_F).verts →
      (X.quotient (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩)).verts :=
  fun w ↦
    let h := mem_vaugQuotient_verts_iff.mp w.2
    let v := Classical.choose h
    ⟨Quotient.mk (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩) ⟨v, (Classical.choose_spec h).1⟩,
      mem_quotient_verts _⟩

/-- Any representative `v ∈ [w]_{R_F} ∩ V(X)` gives the same value `φ⁻¹([w]_{R_F}) = [v]_R`. -/
theorem quotientVaugInv_eq_of_mem (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F)
    (w : (X.vaugQuotient F hVF R_F).verts) {v : V} (hv : v ∈ X.verts)
    (hw : Quotient.mk R_F ⟨v, hVF hv⟩ = w.1) :
    X.quotientVaugInv F hVF R_F w =
      ⟨Quotient.mk (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩) ⟨v, hv⟩,
        mem_quotient_verts _⟩ := by
  apply Subtype.ext; dsimp [quotientVaugInv]
  have hspec := Classical.choose_spec (mem_vaugQuotient_verts_iff.mp w.2)
  have hrel : (⟨Classical.choose (mem_vaugQuotient_verts_iff.mp w.2), hVF hspec.1⟩ : F) ≈
      ⟨v, hVF hv⟩ := Quotient.exact (hspec.2.trans hw.symm)
  exact Quotient.sound hrel

@[simp] theorem quotientVaugInv_quotientVaugMap (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F)
    (q : (X.quotient (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩)).verts) :
    X.quotientVaugInv F hVF R_F (X.quotientVaugMap F hVF R_F q) = q := by
  rcases q with ⟨q, hq⟩
  induction q using Quotient.inductionOn with
  | _ x => exact X.quotientVaugInv_eq_of_mem F hVF R_F _ x.2 rfl

@[simp] theorem quotientVaugMap_quotientVaugInv (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F)
    (w : (X.vaugQuotient F hVF R_F).verts) :
    X.quotientVaugMap F hVF R_F (X.quotientVaugInv F hVF R_F w) = w :=
  Subtype.ext (Classical.choose_spec (mem_vaugQuotient_verts_iff.mp w.2)).2

/-- Edge-image equivalence: a hyperedge belongs to `X / R` if and only if its image under `φ`
belongs to `X // R_F`. -/
theorem mem_quotient_edges_iff_map_mem_vaugQuotient (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F) [DecidableEq (Quotient R_F)]
    (f : TaggedEdge (Quotient (R_F.comap fun x : X.verts ↦ (⟨x.1, hVF x.2⟩ : F)))
      Unit loops) :
    f ∈ (X.quotient (R_F.comap fun x : X.verts ↦ (⟨x.1, hVF x.2⟩ : F))).edges ↔
      ⟨f.verts.image (X.quotientVaugLift F hVF R_F), (), by
        rw [Finset.card_image_of_injective _ (X.quotientVaugLift_injective F hVF R_F)]
        exact f.card_ge⟩ ∈ (X.vaugQuotient F hVF R_F).edges := by
  classical
  rw [mem_quotient_edges_iff, mem_vaugQuotient_edges_iff]
  refine exists₂_congr fun e he ↦ ?_
  have himg :
      (e.verts.attach.image fun v ↦
        Quotient.mk (R_F.comap fun x : X.verts ↦ (⟨x.1, hVF x.2⟩ : F))
          ⟨v.1, X.edge_subset e he v.2⟩).image (X.quotientVaugLift F hVF R_F) =
      e.verts.attach.image fun v ↦ Quotient.mk R_F ⟨v.1, hVF (X.edge_subset e he v.2)⟩ := by
    rw [Finset.image_image]; rfl
  refine ⟨fun hf ↦ by dsimp only; rw [hf, himg], fun hf ↦ ?_⟩
  dsimp only at hf; apply Finset.ext; intro q
  have hf' := Finset.ext_iff.mp hf (X.quotientVaugLift F hVF R_F q)
  rw [← himg] at hf'
  simpa [Finset.mem_image, (X.quotientVaugLift_injective F hVF R_F).eq_iff] using hf'

private lemma iso_cast_toEquiv_coe {α β : Type*} {G₁ G₂ : Hypergraph α} {H₁ H₂ : Hypergraph β}
    (hG : G₁ = G₂) (hH : H₁ = H₂) (φ : G₂.Iso H₂) (x : V(G₁)) (y : V(G₂))
    (hxy : (x : α) = (y : α)) :
    ((hG ▸ hH ▸ φ : G₁.Iso H₁).toEquiv x : β) = (φ.toEquiv y : β) := by
  subst hG; subst hH; obtain rfl := Subtype.ext hxy; rfl

/-- Canonical isomorphism between the intrinsic quotient `X / R` and the vertex-augmented
quotient `X // R_F` via `Hypergraph.quotientIsoVaugQuotient`. -/
noncomputable def quotientIsoVaugQuotient (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F) :
    (X.quotient (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩)).toSimpleHypergraph.Iso
      (X.vaugQuotient F hVF R_F).toSimpleHypergraph :=
  (X.quotient_toSimpleHypergraph (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩)) ▸
    (X.vaugQuotient_toSimpleHypergraph F hVF R_F) ▸
      (X.toSimpleHypergraph.quotientIsoVaugQuotient F hVF R_F (minEdgeCard loops))

theorem quotientIsoVaugQuotient_apply (X : FinHypergraph V M loops) (F : Set V)
    (hVF : (X.verts : Set V) ⊆ F) (R_F : Setoid F)
    (q : V((X.quotient (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩)).toSimpleHypergraph)) :
    ((X.quotientIsoVaugQuotient F hVF R_F).toEquiv q : Quotient R_F) =
      X.quotientVaugLift F hVF R_F q.1 := by
  let R := R_F.comap (fun x : X.verts ↦ ⟨x.1, hVF x.2⟩)
  obtain ⟨qval, hq⟩ := q
  induction qval using Quotient.inductionOn with
  | _ x =>
    have heq := iso_cast_toEquiv_coe (X.quotient_toSimpleHypergraph R)
      (X.vaugQuotient_toSimpleHypergraph F hVF R_F)
      (X.toSimpleHypergraph.quotientIsoVaugQuotient F hVF R_F (minEdgeCard loops))
      ⟨Quotient.mk R x, hq⟩ ⟨Quotient.mk R x, Set.mem_univ _⟩ rfl
    change ((X.quotientIsoVaugQuotient F hVF R_F).toEquiv ⟨Quotient.mk R x, hq⟩ : Quotient R_F) =
      X.quotientVaugLift F hVF R_F (Quotient.mk R x)
    rw [show ((X.quotientIsoVaugQuotient F hVF R_F).toEquiv ⟨Quotient.mk R x, hq⟩ : Quotient R_F) =
      _ from heq]
    erw [Hypergraph.quotientIsoVaugQuotient_apply]; rfl

end VertexAugmented

end FinHypergraph

/-! ### Ambient Quotients (`R : Setoid V`) and Section 4 Bridge Lemmas -/

section AmbientQuotient

variable {V M : Type*} {loops : Bool}

namespace TaggedEdge

/-- The projected vertex set of a tagged hyperedge `e` in `Quotient R`, defined without requiring
`[DecidableEq (Quotient R)]`. -/
noncomputable def quotientVerts (e : TaggedEdge V M loops) (R : Setoid V) : Finset (Quotient R) :=
  let _ := Classical.decEq (Quotient R)
  e.verts.image (Quotient.mk R)

@[simp, grind =] theorem mem_quotientVerts_iff {e : TaggedEdge V M loops} {R : Setoid V}
    {q : Quotient R} :
    q ∈ e.quotientVerts R ↔ ∃ v ∈ e.verts, Quotient.mk R v = q := by
  classical
  dsimp [quotientVerts]
  rw [Subsingleton.elim (Classical.decEq (Quotient R)) inferInstance]
  exact Finset.mem_image

theorem quotientVerts_eq_image (e : TaggedEdge V M loops) (R : Setoid V)
    [DecidableEq (Quotient R)] :
    e.quotientVerts R = e.verts.image (Quotient.mk R) := by
  ext q; simp

/-- The quotient hyperedge `e // R` of a tagged hyperedge `e` under `R : Setoid V`, given that the
projected image `e.quotientVerts R` still satisfies the minimum-cardinality bound
`minEdgeCard loops`. -/
noncomputable def quotient (e : TaggedEdge V M loops) (R : Setoid V)
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card) :
    TaggedEdge (Quotient R) Unit loops where
  verts := e.quotientVerts R
  label := ()
  card_ge := hcard

@[simp, grind =] theorem quotient_verts (e : TaggedEdge V M loops) (R : Setoid V)
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card) :
    (e.quotient R hcard).verts = e.quotientVerts R := rfl

theorem quotient_verts_eq_image (e : TaggedEdge V M loops) (R : Setoid V)
    [DecidableEq (Quotient R)]
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card) :
    (e.quotient R hcard).verts = e.verts.image (Quotient.mk R) :=
  e.quotientVerts_eq_image R

@[simp] theorem quotient_label (e : TaggedEdge V M loops) (R : Setoid V)
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card) :
    (e.quotient R hcard).label = () := rfl

theorem one_le_card_quotientVerts (e : TaggedEdge V M loops) (R : Setoid V) :
    1 ≤ (e.quotientVerts R).card := by
  classical
  rw [e.quotientVerts_eq_image R]
  exact Finset.card_pos.mpr (Finset.Nonempty.image e.verts_nonempty _)

theorem one_le_card_image_quotient (e : TaggedEdge V M loops) (R : Setoid V)
    [DecidableEq (Quotient R)] : 1 ≤ (e.verts.image (Quotient.mk R)).card :=
  Finset.card_pos.mpr (Finset.Nonempty.image e.verts_nonempty _)

end TaggedEdge

namespace FinHypergraph

/-- Ambient quotient hypergraph `X // R` with respect to an equivalence relation `R : Setoid V` on
the ambient vertex type `V`, with vertex set `X.verts.image (Quotient.mk R)` and hyperedges
given by projected hyperedges of `X` having cardinality at least `minEdgeCard loops`. -/
noncomputable def ambQuotient (X : FinHypergraph V M loops) (R : Setoid V) :
    FinHypergraph (Quotient R) Unit loops :=
  let _ := Classical.decEq (Quotient R)
  let _ := Classical.decEq (Finset (Quotient R))
  let _ := Classical.decEq (TaggedEdge (Quotient R) Unit loops)
  let rawEdges : Finset (Finset (Quotient R)) :=
    X.edges.image fun e ↦ e.verts.image (Quotient.mk R)
  { verts := X.verts.image (Quotient.mk R)
    edges := (rawEdges.filter (fun g ↦ minEdgeCard loops ≤ g.card)).attach.image
      fun f ↦ ⟨f.1, (), ((Finset.mem_filter (p := fun g : Finset (Quotient R) ↦
        minEdgeCard loops ≤ g.card)).mp f.2).2⟩
    edge_subset := by
      intro f hf q hq
      rcases Finset.mem_image.mp hf with ⟨⟨s, hs⟩, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hs).1 with ⟨e, he, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
      exact Finset.mem_image_of_mem _ (X.edge_subset e he hv) }

@[simp, grind =] theorem mem_ambQuotient_verts_iff {X : FinHypergraph V M loops} {R : Setoid V}
    {q : Quotient R} :
    q ∈ (X.ambQuotient R).verts ↔ ∃ v ∈ X.verts, Quotient.mk R v = q := by
  classical
  dsimp [ambQuotient]
  rw [Subsingleton.elim (Classical.decEq (Quotient R)) inferInstance]
  exact Finset.mem_image

theorem ambQuotient_verts (X : FinHypergraph V M loops) (R : Setoid V)
    [DecidableEq (Quotient R)] : (X.ambQuotient R).verts = X.verts.image (Quotient.mk R) := by
  ext q; simp

private lemma ambQuotient_image_eq_of_forall {R : Setoid V} [DecidableEq (Quotient R)]
    {f : TaggedEdge (Quotient R) Unit loops} {e : TaggedEdge V M loops}
    (h : ∀ q : Quotient R, q ∈ f.verts ↔ ∃ v ∈ e.verts, Quotient.mk R v = q) :
    f.verts = e.verts.image (Quotient.mk R) := by
  ext q; rw [h q, Finset.mem_image]

theorem mem_ambQuotient_edges_iff_forall {X : FinHypergraph V M loops} {R : Setoid V}
    {f : TaggedEdge (Quotient R) Unit loops} :
    f ∈ (X.ambQuotient R).edges ↔
      ∃ e ∈ X.edges, ∀ q : Quotient R, q ∈ f.verts ↔ ∃ v ∈ e.verts, Quotient.mk R v = q := by
  let _ := Classical.decEq (Quotient R)
  dsimp [ambQuotient]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨s, ⟨⟨e, he, rfl⟩, -⟩, rfl⟩
    exact ⟨e, he, fun q ↦ Finset.mem_image⟩
  · rintro ⟨e, he, hf⟩
    let s : Finset (Quotient R) := e.verts.image (Quotient.mk R)
    have hsf : f.verts = s := by ext q; rw [hf q, Finset.mem_image]
    exact ⟨s, ⟨⟨e, he, rfl⟩, hsf ▸ f.card_ge⟩, TaggedEdge.ext hsf.symm (Subsingleton.elim () _)⟩

@[simp, grind =] theorem mem_ambQuotient_edges_iff {X : FinHypergraph V M loops} {R : Setoid V}
    [DecidableEq (Quotient R)] {f : TaggedEdge (Quotient R) Unit loops} :
    f ∈ (X.ambQuotient R).edges ↔
      ∃ e ∈ X.edges, f.verts = e.verts.image (Quotient.mk R) := by
  rw [mem_ambQuotient_edges_iff_forall]
  constructor
  · rintro ⟨e, he, hf⟩; exact ⟨e, he, ambQuotient_image_eq_of_forall hf⟩
  · rintro ⟨e, he, hf⟩; exact ⟨e, he, fun q ↦ by rw [hf, Finset.mem_image]⟩

theorem quotient_mem_ambQuotient_edges {X : FinHypergraph V M loops} {R : Setoid V}
    {e : TaggedEdge V M loops} (he : e ∈ X.edges)
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card) :
    e.quotient R hcard ∈ (X.ambQuotient R).edges := by
  classical
  exact mem_ambQuotient_edges_iff.mpr ⟨e, he, e.quotient_verts_eq_image R hcard⟩

/-- The ambient quotient hypergraph family `𝔛 / R := {X // R | X ∈ 𝔛}`. -/
noncomputable def ambQuotientFamily (𝔛 : Set (FinHypergraph V M loops)) (R : Setoid V) :
    Set (FinHypergraph (Quotient R) Unit loops) :=
  (fun X ↦ X.ambQuotient R) '' 𝔛

lemma ambQuotientFamily_def (𝔛 : Set (FinHypergraph V M loops)) (R : Setoid V) :
    ambQuotientFamily 𝔛 R = (fun X ↦ X.ambQuotient R) '' 𝔛 := rfl

@[simp, grind =] theorem mem_ambQuotientFamily_iff {𝔛 : Set (FinHypergraph V M loops)}
    {R : Setoid V} {X' : FinHypergraph (Quotient R) Unit loops} :
    X' ∈ ambQuotientFamily 𝔛 R ↔ ∃ X ∈ 𝔛, X.ambQuotient R = X' := Iff.rfl

@[simp] theorem ambQuotient_null (R : Setoid V) :
    (null : FinHypergraph V M loops).ambQuotient R = null := by
  rw [null_iff, Finset.eq_empty_iff_forall_notMem]
  intro q hq; obtain ⟨v, hv, -⟩ := mem_ambQuotient_verts_iff.mp hq; exact Finset.notMem_empty v hv

@[simp] theorem ambQuotient_null_iff {X : FinHypergraph V M loops} {R : Setoid V} :
    X.ambQuotient R = null ↔ X = null := by
  simp only [null_iff, Finset.eq_empty_iff_forall_notMem, mem_ambQuotient_verts_iff]
  exact ⟨fun h v hv ↦ h (Quotient.mk R v) ⟨v, hv, rfl⟩, fun h q ⟨v, hv, _⟩ ↦ h v hv⟩

theorem ambQuotient_mono {X Y : FinHypergraph V M loops} (R : Setoid V) (h : X.IsStrongSub Y) :
    (X.ambQuotient R).IsStrongSub (Y.ambQuotient R) := by
  refine ⟨fun q hq ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := mem_ambQuotient_verts_iff.mp hq
    exact mem_ambQuotient_verts_iff.mpr ⟨v, h.1 hv, rfl⟩
  · obtain ⟨e, he, hfe⟩ := mem_ambQuotient_edges_iff_forall.mp hf
    exact mem_ambQuotient_edges_iff_forall.mpr ⟨e, h.2 he, hfe⟩

theorem ambQuotient_union (X Y : FinHypergraph V M loops) (R : Setoid V) :
    (X.union Y).ambQuotient R = (X.ambQuotient R).union (Y.ambQuotient R) := by
  classical
  apply FinHypergraph.ext
  · ext q; simp only [mem_ambQuotient_verts_iff, mem_union_verts_iff]
    exact ⟨fun ⟨v, hv, hq⟩ ↦ hv.elim (fun h ↦ Or.inl ⟨v, h, hq⟩) (fun h ↦ Or.inr ⟨v, h, hq⟩),
      fun h ↦ h.elim (fun ⟨v, hv, hq⟩ ↦ ⟨v, Or.inl hv, hq⟩)
        (fun ⟨v, hv, hq⟩ ↦ ⟨v, Or.inr hv, hq⟩)⟩
  · ext f; simp only [mem_ambQuotient_edges_iff, mem_union_edges_iff]
    exact ⟨fun ⟨e, he, hf⟩ ↦ he.elim (fun h ↦ Or.inl ⟨e, h, hf⟩) (fun h ↦ Or.inr ⟨e, h, hf⟩),
      fun h ↦ h.elim (fun ⟨e, he, hf⟩ ↦ ⟨e, Or.inl he, hf⟩)
        (fun ⟨e, he, hf⟩ ↦ ⟨e, Or.inr he, hf⟩)⟩

theorem ambQuotient_oplus (X Y : FinHypergraph V M loops) (R : Setoid V) :
    (X.oplus Y).ambQuotient R = (X.ambQuotient R).oplus (Y.ambQuotient R) :=
  ambQuotient_union X Y R

theorem ambQuotient_directSum (ℱ : Finset (FinHypergraph V M loops)) (R : Setoid V)
    [DecidableEq (FinHypergraph (Quotient R) Unit loops)] :
    (directSum ℱ).ambQuotient R = directSum (ℱ.image (·.ambQuotient R)) := by
  classical
  apply FinHypergraph.ext
  · ext q; simp only [mem_ambQuotient_verts_iff, mem_directSum_verts_iff, Finset.mem_image]
    exact ⟨fun ⟨v, ⟨X, hX, hv⟩, hq⟩ ↦ ⟨X.ambQuotient R, ⟨X, hX, rfl⟩,
        mem_ambQuotient_verts_iff.mpr ⟨v, hv, hq⟩⟩,
      fun ⟨X', ⟨X, hX, hEq⟩, hq⟩ ↦ let ⟨v, hv, hqv⟩ := mem_ambQuotient_verts_iff.mp (hEq ▸ hq)
        ⟨v, ⟨X, hX, hv⟩, hqv⟩⟩
  · ext f; simp only [mem_ambQuotient_edges_iff, mem_directSum_edges_iff, Finset.mem_image]
    exact ⟨fun ⟨e, ⟨X, hX, he⟩, hf⟩ ↦ ⟨X.ambQuotient R, ⟨X, hX, rfl⟩,
        mem_ambQuotient_edges_iff.mpr ⟨e, he, hf⟩⟩,
      fun ⟨X', ⟨X, hX, hEq⟩, hf⟩ ↦ let ⟨e, he, hfe⟩ := mem_ambQuotient_edges_iff.mp (hEq ▸ hf)
        ⟨e, ⟨X, hX, he⟩, hfe⟩⟩

/-- Quotient projection preserves vertex connectivity. -/
theorem VertConnected.ambQuotient {X : FinHypergraph V M loops} (R : Setoid V) {u v : V}
    (h : X.VertConnected u v) :
    (X.ambQuotient R).VertConnected (Quotient.mk R u) (Quotient.mk R v) := by
  classical
  obtain ⟨w, -⟩ := h
  induction w with
  | nil hu => exact VertConnected.refl (mem_ambQuotient_verts_iff.mpr ⟨_, hu, rfl⟩)
  | @cons a b c e he ha hb p ih =>
    by_cases hab : Quotient.mk R a = Quotient.mk R b
    · exact hab ▸ ih
    · have hcard : minEdgeCard loops ≤ (e.quotientVerts R).card := by
        rw [e.quotientVerts_eq_image R]
        have hsub : ({Quotient.mk R a, Quotient.mk R b} : Finset (Quotient R)) ⊆
            e.verts.image (Quotient.mk R) := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqb
          · exact Finset.mem_image_of_mem _ ha
          · rw [Finset.mem_singleton.mp hqb]; exact Finset.mem_image_of_mem _ hb
        have h2 : 2 ≤ (e.verts.image (Quotient.mk R)).card :=
          (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
        exact (by cases loops <;> decide : minEdgeCard loops ≤ 2).trans h2
      exact (VertConnected.of_mem_edges (quotient_mem_ambQuotient_edges he hcard)
        (TaggedEdge.mem_quotientVerts_iff.mpr ⟨a, ha, rfl⟩)
        (TaggedEdge.mem_quotientVerts_iff.mpr ⟨b, hb, rfl⟩)).trans ih

/-- Quotient projection preserves connectedness of hypergraphs. -/
theorem IsConnected.ambQuotient {X : FinHypergraph V M loops} (R : Setoid V)
    (h : X.IsConnected) : (X.ambQuotient R).IsConnected := by
  refine ⟨mt ambQuotient_null_iff.mp h.1, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_ambQuotient_verts_iff.mp hq₁
  obtain ⟨v, hv, rfl⟩ := mem_ambQuotient_verts_iff.mp hq₂
  exact (h.2 u hu v hv).ambQuotient R

/-- If `C` is a connected component of `X` and `(C // R).components ⊆ (X // R).components`,
then `C // R` is a connected component of `X // R`. -/
theorem ambQuotient_mem_components_of_components_subset {X C : FinHypergraph V M loops}
    {R : Setoid V} (hC : C ∈ X.components)
    (hsub : (C.ambQuotient R).components ⊆ (X.ambQuotient R).components) :
    C.ambQuotient R ∈ (X.ambQuotient R).components :=
  hsub (((mem_components_isConnected hC).ambQuotient R).components_eq_singleton ▸
    Finset.mem_singleton_self _)

/-- Every connected component `C'` of `X // R` is a direct sum of quotients `C // R` over a
nonempty subset `B ⊆ X.components`. -/
theorem exists_components_subset_of_mem_ambQuotient_components
    {X : FinHypergraph V M loops} {R : Setoid V} [DecidableEq (Quotient R)]
    {C' : FinHypergraph (Quotient R) Unit loops} (hC' : C' ∈ (X.ambQuotient R).components) :
    ∃ B ⊆ X.components,
      B.Nonempty ∧
        (∀ C ∈ B, (C.ambQuotient R).IsStrongSub C') ∧
        C'.verts = B.biUnion (fun C ↦ (C.ambQuotient R).verts) ∧
        C' = directSum (B.image (·.ambQuotient R)) := by
  classical
  let B : Finset (FinHypergraph V M loops) :=
    X.components.filter fun C ↦ ¬ Disjoint (C.ambQuotient R).verts C'.verts
  have hBsub : B ⊆ X.components := Finset.filter_subset _ _
  have hstrong : ∀ C ∈ B, (C.ambQuotient R).IsStrongSub C' := by
    intro C hCB
    have hCX : C ∈ X.components := hBsub hCB
    obtain ⟨q₀, hq₀C, hq₀C'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hCB).2
    have hC'eq := eq_componentOf_of_isComponent (mem_components_iff.mp hC') hq₀C'
    have hCconn := (mem_components_isConnected hCX).ambQuotient R
    have hCXsub := ambQuotient_mono R (mem_components_isStrongSub hCX)
    rw [hC'eq]
    exact ⟨fun q hq ↦ mem_componentOf_verts_iff.mpr ((hCconn.2 q₀ hq₀C q hq).ofStrongSub hCXsub),
      fun f hf ↦ mem_componentOf_edges_iff.mpr ⟨hCXsub.2 hf, fun q hq ↦
        (hCconn.2 q₀ hq₀C q ((C.ambQuotient R).edge_subset f hf hq)).ofStrongSub hCXsub⟩⟩
  have hBne : B.Nonempty := by
    obtain ⟨q₀, hq₀C'⟩ := (mem_components_isConnected hC').nonempty_verts
    obtain ⟨v, hvX, hvq₀⟩ := mem_ambQuotient_verts_iff.mp ((mem_components_isStrongSub hC').1 hq₀C')
    exact ⟨X.componentOf v, Finset.mem_filter.mpr ⟨componentOf_mem_components hvX,
      Finset.not_disjoint_iff.mpr ⟨q₀, mem_ambQuotient_verts_iff.mpr
        ⟨v, mem_componentOf_verts_iff.mpr (VertConnected.refl hvX), hvq₀⟩, hq₀C'⟩⟩⟩
  have hverts : C'.verts = B.biUnion (fun C ↦ (C.ambQuotient R).verts) := by
    ext q
    refine ⟨fun hqC' ↦ ?_, fun hq ↦ let ⟨C, hCB, hqC⟩ := Finset.mem_biUnion.mp hq
      (hstrong C hCB).1 hqC⟩
    obtain ⟨v, hvX, hvq⟩ := mem_ambQuotient_verts_iff.mp ((mem_components_isStrongSub hC').1 hqC')
    have hqC : q ∈ ((X.componentOf v).ambQuotient R).verts := mem_ambQuotient_verts_iff.mpr
      ⟨v, mem_componentOf_verts_iff.mpr (VertConnected.refl hvX), hvq⟩
    exact Finset.mem_biUnion.mpr ⟨X.componentOf v, Finset.mem_filter.mpr
      ⟨componentOf_mem_components hvX, Finset.not_disjoint_iff.mpr ⟨q, hqC, hqC'⟩⟩, hqC⟩
  have hsum : C' = directSum (B.image (·.ambQuotient R)) := by
    apply FinHypergraph.ext
    · rw [hverts]; ext q; simp [mem_directSum_verts_iff]
    · ext f; rw [mem_directSum_edges_iff]
      refine ⟨fun hfC' ↦ ?_, fun ⟨_, hC₁img, hfC₁⟩ ↦
        let ⟨C, hCB, hEq⟩ := Finset.mem_image.mp hC₁img; (hstrong C hCB).2 (hEq ▸ hfC₁)⟩
      have hfX : f ∈ (X.ambQuotient R).edges := (mem_components_isStrongSub hC').2 hfC'
      have hXeq : X.ambQuotient R = directSum (X.components.image (·.ambQuotient R)) := by
        conv_lhs => rw [eq_directSum_components X]; exact ambQuotient_directSum X.components R
      rw [hXeq, mem_directSum_edges_iff] at hfX
      rcases hfX with ⟨_, hC₁img, hfC₁⟩
      rcases Finset.mem_image.mp hC₁img with ⟨C, hCX, rfl⟩
      obtain ⟨q, hqf⟩ := f.verts_nonempty
      have hCB : C ∈ B := Finset.mem_filter.mpr ⟨hCX, Finset.not_disjoint_iff.mpr
        ⟨q, (C.ambQuotient R).edge_subset f hfC₁ hqf, C'.edge_subset f hfC' hqf⟩⟩
      exact ⟨C.ambQuotient R, Finset.mem_image_of_mem _ hCB, hfC₁⟩
  exact ⟨B, hBsub, hBne, hstrong, hverts, hsum⟩

/-- When `𝒞(Z) ⊆ 𝒞(X)` and `(X ⊖ Z) // R` is vertex disjoint from `Z // R`, ambient quotient
commutes with direct difference: `(X ⊖ Z) // R = (X // R) ⊖ (Z // R)`. -/
theorem ambQuotient_directDiff_of_vertDisjoint {X Z : FinHypergraph V M loops} {R : Setoid V}
    (hZ : Z.components ⊆ X.components)
    (hdisj : ((X.directDiff Z).ambQuotient R).VertDisjoint (Z.ambQuotient R)) :
    (X.directDiff Z).ambQuotient R = (X.ambQuotient R).directDiff (Z.ambQuotient R) := by
  have hX : X = (X.directDiff Z).union Z :=
    (directDiff_oplus_cancel_of_components_subset hZ).symm
  have hq : X.ambQuotient R = ((X.directDiff Z).ambQuotient R).union (Z.ambQuotient R) := by
    rw [← ambQuotient_union, ← hX]
  exact (directDiff_spec hdisj hq).1.symm

end FinHypergraph

end AmbientQuotient

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witnesses on `Fin 4`:
1. With `loops = false`, collapsing `{0, 1}` in `{{0, 1}, {1, 2, 3}}` drops the collapsed loop
   `{⟦0⟧}` while retaining `{⟦0⟧, ⟦2⟧, ⟦3⟧}`, and `quotientIsoVaugQuotient` identifies `X / R`
   with `X // R_F`.
2. Under `ambQuotient`, identifying one vertex from each of two disjoint edges merges the two
   connected components of `X` into a single connected component of `X // R`. -/
theorem exists_nontrivial_quotient_witnesses :
    (∃ (X : FinHypergraph (Fin 4) Unit false) (F : Set (Fin 4)) (hVF : (X.verts : Set (Fin 4)) ⊆ F)
        (R_F : Setoid F),
      Nonempty ((X.quotient (R_F.comap fun x : X.verts ↦ ⟨x.1, hVF x.2⟩)).toSimpleHypergraph.Iso
        (X.vaugQuotient F hVF R_F).toSimpleHypergraph) ∧
        (X.vaugQuotient F hVF R_F).edges.card = 1 ∧
        (X.ambQuotient (Setoid.ker fun v : Fin 4 ↦ if v = 0 ∨ v = 1 then (0 : Fin 3) else
          if v = 2 then 1 else 2)).edges.card = 1) ∧
    (∃ (C₁ C₂ : FinHypergraph (Fin 4) Unit false) (R : Setoid (Fin 4)),
      C₁.IsConnected ∧ C₂.IsConnected ∧ C₁.VertDisjoint C₂ ∧
        ((C₁.oplus C₂).ambQuotient R).IsConnected) := by
  classical
  let e01 : TaggedEdge (Fin 4) Unit false := ⟨{0, 1}, (), by decide⟩
  let e123 : TaggedEdge (Fin 4) Unit false := ⟨{1, 2, 3}, (), by decide⟩
  let X : FinHypergraph (Fin 4) Unit false := ⟨{0, 1, 2, 3}, {e01, e123}, fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | h
    · decide
    · rw [Finset.mem_singleton.mp h]; decide⟩
  let cl : Fin 4 → Fin 3 := fun v ↦ if v = 0 ∨ v = 1 then 0 else if v = 2 then 1 else 2
  let R : Setoid (Fin 4) := Setoid.ker cl
  let F : Set (Fin 4) := Set.univ
  have hVF : (X.verts : Set (Fin 4)) ⊆ F := Set.subset_univ _
  let R_F : Setoid F := Setoid.ker (fun x : F ↦ cl x.1)
  let gF : e123.verts → Quotient R_F := fun v ↦ Quotient.mk R_F
    ⟨v.1, hVF (X.edge_subset e123 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) v.2)⟩
  have h1 : (X.vaugQuotient F hVF R_F).edges.card = 1 := by
    let f₀ : TaggedEdge (Quotient R_F) Unit false := ⟨e123.verts.attach.image gF, (), by
      have h12 : Quotient.mk R_F ⟨1, Set.mem_univ _⟩ ≠ Quotient.mk R_F ⟨2, Set.mem_univ _⟩ :=
        fun h ↦ by have h' := Quotient.exact h; simp [R_F, cl] at h'
      have hsub : ({Quotient.mk R_F ⟨1, Set.mem_univ _⟩,
          Quotient.mk R_F ⟨2, Set.mem_univ _⟩} : Finset (Quotient R_F)) ⊆
          e123.verts.attach.image gF := fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_image_of_mem gF (Finset.mem_attach _ ⟨1, by decide⟩)
        · rw [Finset.mem_singleton.mp hq']
          exact Finset.mem_image_of_mem gF (Finset.mem_attach _ ⟨2, by decide⟩)
      exact (Finset.card_pair h12).symm.trans_le (Finset.card_le_card hsub)⟩
    have hedges : (X.vaugQuotient F hVF R_F).edges = {f₀} := by
      ext f; rw [FinHypergraph.mem_vaugQuotient_edges_iff, Finset.mem_singleton]
      refine ⟨fun ⟨e, he, hf⟩ ↦ ?_, fun h ↦ h ▸ ⟨e123, by simp [X], rfl⟩⟩
      rcases Finset.mem_insert.mp he with rfl | h
      · have h01F : Quotient.mk R_F ⟨0, Set.mem_univ _⟩ = Quotient.mk R_F ⟨1, Set.mem_univ _⟩ :=
          Quotient.sound (by simp [R_F, cl])
        have hsub : f.verts = {Quotient.mk R_F ⟨1, Set.mem_univ _⟩} := by
          ext q; rw [hf]; simp only [Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_singleton]
          refine ⟨fun ⟨v, hv, hq⟩ ↦ ?_, fun hq ↦ ⟨1, by decide, hq.symm⟩⟩
          rcases (by simpa [e01] using hv : v = 0 ∨ v = 1) with rfl | rfl <;>
            simp [← hq, h01F]
        have hc := f.card_ge; rw [hsub, Finset.card_singleton] at hc; exact absurd hc (by decide)
      · obtain rfl := Finset.mem_singleton.mp h; exact TaggedEdge.ext hf (Subsingleton.elim _ _)
    rw [hedges, Finset.card_singleton]
  have h2 : (X.ambQuotient R).edges.card = 1 := by
    have hc123 : minEdgeCard false ≤ (e123.quotientVerts R).card := by
      have h12 : Quotient.mk R 1 ≠ Quotient.mk R 2 :=
        fun h ↦ by have h' := Quotient.exact h; simp [R, cl] at h'
      have hsub : ({Quotient.mk R 1, Quotient.mk R 2} : Finset (Quotient R)) ⊆
          e123.verts.image (Quotient.mk R) := fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_image_of_mem _ (by decide)
        · rw [Finset.mem_singleton.mp hq']; exact Finset.mem_image_of_mem _ (by decide)
      rw [e123.quotientVerts_eq_image R]
      exact (Finset.card_pair h12).symm.trans_le (Finset.card_le_card hsub)
    let f₁ : TaggedEdge (Quotient R) Unit false := e123.quotient R hc123
    have hedges : (X.ambQuotient R).edges = {f₁} := by
      ext f; rw [FinHypergraph.mem_ambQuotient_edges_iff, Finset.mem_singleton]
      refine ⟨fun ⟨e, he, hf⟩ ↦ ?_,
        fun h ↦ h ▸ ⟨e123, by simp [X], e123.quotient_verts_eq_image R hc123⟩⟩
      rcases Finset.mem_insert.mp he with rfl | h
      · have h01 : Quotient.mk R 0 = Quotient.mk R 1 := Quotient.sound (by simp [R, cl])
        have hsub : f.verts = {Quotient.mk R 1} := by simp [hf, e01, h01]
        have hc := f.card_ge; rw [hsub, Finset.card_singleton] at hc; exact absurd hc (by decide)
      · obtain rfl := Finset.mem_singleton.mp h
        exact TaggedEdge.ext (hf.trans (e123.quotient_verts_eq_image R hc123).symm)
          (Subsingleton.elim _ _)
    rw [hedges, Finset.card_singleton]
  let e23 : TaggedEdge (Fin 4) Unit false := ⟨{2, 3}, (), by decide⟩
  let C₁ : FinHypergraph (Fin 4) Unit false := ⟨{0, 1}, {e01}, by simp [e01]⟩
  let C₂ : FinHypergraph (Fin 4) Unit false := ⟨{2, 3}, {e23}, by simp [e23]⟩
  have hC₁ : C₁.IsConnected := ⟨by simp [FinHypergraph.null_iff, C₁], fun u hu v hv ↦
    FinHypergraph.VertConnected.of_mem_edges (Finset.mem_singleton_self e01)
      (by simpa [C₁, e01] using hu) (by simpa [C₁, e01] using hv)⟩
  have hC₂ : C₂.IsConnected := ⟨by simp [FinHypergraph.null_iff, C₂], fun u hu v hv ↦
    FinHypergraph.VertConnected.of_mem_edges (Finset.mem_singleton_self e23)
      (by simpa [C₂, e23] using hu) (by simpa [C₂, e23] using hv)⟩
  have hDisj : C₁.VertDisjoint C₂ := by rw [FinHypergraph.vertDisjoint_iff]; decide
  let cl₂ : Fin 4 → Fin 3 := fun v ↦ if v = 1 ∨ v = 2 then 1 else if v = 0 then 0 else 2
  let R₂ : Setoid (Fin 4) := Setoid.ker cl₂
  have hQconn : ((C₁.oplus C₂).ambQuotient R₂).IsConnected := by
    refine ⟨mt FinHypergraph.ambQuotient_null_iff.mp (fun h ↦ by
      have h0 : (0 : Fin 4) ∈ (C₁.oplus C₂).verts :=
        FinHypergraph.mem_union_verts_iff.mpr (Or.inl (by decide))
      rw [h] at h0; exact Finset.notMem_empty _ h0), fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    have hconn01 := ((hC₁.2 0 (by decide) 1 (by decide)).ambQuotient R₂).ofStrongSub
      (FinHypergraph.ambQuotient_mono R₂ (FinHypergraph.isStrongSub_union_left C₁ C₂))
    have hconn23 := ((hC₂.2 2 (by decide) 3 (by decide)).ambQuotient R₂).ofStrongSub
      (FinHypergraph.ambQuotient_mono R₂ (FinHypergraph.isStrongSub_union_right C₁ C₂))
    have h12 : Quotient.mk R₂ 1 = Quotient.mk R₂ 2 := Quotient.sound (by simp [R₂, cl₂])
    have hall : ∀ v : Fin 4,
        ((C₁.oplus C₂).ambQuotient R₂).VertConnected (Quotient.mk R₂ 1) (Quotient.mk R₂ v) := by
      have h1_mem := hconn01.mem_right
      intro v; match v with
      | 0 => exact hconn01.symm
      | 1 => exact FinHypergraph.VertConnected.refl h1_mem
      | 2 => exact h12 ▸ FinHypergraph.VertConnected.refl h1_mem
      | 3 => exact h12 ▸ hconn23
    obtain ⟨u, -, rfl⟩ := FinHypergraph.mem_ambQuotient_verts_iff.mp hq₁
    obtain ⟨v, -, rfl⟩ := FinHypergraph.mem_ambQuotient_verts_iff.mp hq₂
    exact (hall u).symm.trans (hall v)
  exact ⟨⟨X, F, hVF, R_F, ⟨X.quotientIsoVaugQuotient F hVF R_F⟩, h1, h2⟩,
    ⟨C₁, C₂, R₂, hC₁, hC₂, hDisj, hQconn⟩⟩

end Witnesses

end Papers.arxiv_2309_13641
