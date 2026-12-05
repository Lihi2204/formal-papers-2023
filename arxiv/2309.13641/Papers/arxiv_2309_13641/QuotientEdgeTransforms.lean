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

public import Papers.arxiv_2309_13641.HyperedgeExamples
public import Papers.arxiv_2309_13641.QuotientAmenable

/-!
# Quotients of Hyperedge Addition Hypergraph Transformations

Formalization of Section 4.2.1 (`subsubsec:QTransformations_Ex_HE`: `def:vertaugquot` and Remark,
`def:RequivEdges`, Notation, `prop:EquivEdges`, `π_{\widetilde{e}}`, closedness and amenability
predicates, and `prop:eHEat`) of Sean Trinity Vittadello, *Transformations on hypergraph families*
(`arXiv:2309.13641v1`, `main.tex`, lines 901-1019), under standard Lean axioms.

## Formalization notes and main declarations

- `equivEdges`, `equivEdgesInSet`, and all seven parts of `prop:EquivEdges`
  (`quotient_verts_subset_iff_equivEdgesInSet_nonempty`, `quotient_mem_ambQuotient_edges_iff`,
  `equivEdgesInSet_subset_of_components_subset`, `equivEdgesInSet_eq_of_eq_meetEdgesSet`,
  `equivEdgesInSet_nonempty_iff_of_ambQuotient_verts_eq`,
  `equivEdgesInSet_inter_edges_nonempty_iff_of_ambQuotient_edges_eq`,
  `meetEdgesSet_equivEdgesInSet_ambQuotient`) are proved without `[Finite M]` via
  `FinHypergraph.meetEdgesSet`.
- Under `[Finite M]` (ensuring `\widetilde{e}_X` is finite so `X ⊞ \widetilde{e}_X` has finitely
  many hyperedges; see `README.md#formalization-notes` and `Errata.lean`), `equivEdgesIn`,
  `partialEquivEdgesAdd`, `IsEquivEdgesClosedAdd`, `IsEquivEdgesAmenableAdd`, `equivEdgesDist`,
  `equivEdgesMaxSubset`, and `equivEdgesHT` formalize `prop:eHEat` Part (1);
  `equivEdges_ambQuotient_isEdgeClosedAdd`, `equivEdgesHT_isAmenable`, and
  `equivEdgesHT_quotTransform_eq_supportReduction` formalize Parts (2) and (4).
- Part (3) (`ambQuotientFamily_equivEdgesDist_subset_edgeAddDist` and
  `ambQuotientFamily_equivEdgesDist_isUpwardClosed`) is proved unconditionally without
  `IsDistPreserving` via `FinHypergraph.exists_components_subset_of_mem_ambQuotient_components`.
- `exists_nontrivial_equivEdgesHT_witness` and
  `exists_strict_equivEdgesDist_subset_edgeAddDist_witness` provide concrete `Fin 4` non-vacuity
  and strict-inclusion witnesses.
-/

public section

namespace Papers.arxiv_2309_13641

open scoped Finset

/-! ### `R`-Equivalent Hyperedges (`def:vertaugquot`, `def:RequivEdges`, lines 904-920) -/

section EquivEdgesDef

variable {V M : Type*} {loops : Bool}

/-- Remark (`def:vertaugquot`): if `X ∈ 𝔛` and `e ∈ X.edges` projects to cardinality at least
`minEdgeCard loops`, then `e.quotient R hcard` belongs to `(X.ambQuotient R).edges` and to
`familyEdges (ambQuotientFamily 𝔛 R)`. -/
theorem mem_ambQuotientFamily_edges_of_mem_edges {𝔛 : Set (FinHypergraph V M loops)}
    {X : FinHypergraph V M loops} (hX : X ∈ 𝔛) (R : Setoid V)
    {e : TaggedEdge V M loops} (he : e ∈ X.edges)
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card) :
    e.quotient R hcard ∈ (X.ambQuotient R).edges ∧
      e.quotient R hcard ∈ FinHypergraph.familyEdges (FinHypergraph.ambQuotientFamily 𝔛 R) :=
  ⟨FinHypergraph.quotient_mem_ambQuotient_edges he hcard, FinHypergraph.mem_familyEdges_iff.mpr
    ⟨X.ambQuotient R, FinHypergraph.mem_ambQuotientFamily_iff.mpr ⟨X, hX, rfl⟩,
      FinHypergraph.quotient_mem_ambQuotient_edges he hcard⟩⟩

/-- The set `\widetilde{e}` of `R`-equivalent hyperedges (`def:RequivEdges`): hyperedges `f` whose
vertex-projection image under `Quotient.mk R` equals that of `e`. -/
def equivEdges (R : Setoid V) (e : TaggedEdge V M loops) : Set (TaggedEdge V M loops) :=
  { f | let _ := Classical.decEq (Quotient R)
    f.verts.image (Quotient.mk R) = e.verts.image (Quotient.mk R) }

lemma equivEdges_def (R : Setoid V) (e : TaggedEdge V M loops) :
    equivEdges R e = { f | let _ := Classical.decEq (Quotient R)
      f.verts.image (Quotient.mk R) = e.verts.image (Quotient.mk R) } := by rfl

theorem mem_equivEdges_iff_forall {R : Setoid V} {e f : TaggedEdge V M loops} :
    f ∈ equivEdges R e ↔ ∀ q : Quotient R,
      (∃ v ∈ f.verts, Quotient.mk R v = q) ↔ (∃ v ∈ e.verts, Quotient.mk R v = q) := by
  classical
  change (let _ := Classical.decEq (Quotient R)
    f.verts.image (Quotient.mk R) = e.verts.image (Quotient.mk R)) ↔ _
  rw [Subsingleton.elim (Classical.decEq (Quotient R)) inferInstance, Finset.ext_iff]
  simp only [Finset.mem_image]

@[simp, grind =] theorem mem_equivEdges_iff {R : Setoid V} [DecidableEq (Quotient R)]
    {e f : TaggedEdge V M loops} :
    f ∈ equivEdges R e ↔ f.verts.image (Quotient.mk R) = e.verts.image (Quotient.mk R) := by
  classical
  change (let _ := Classical.decEq (Quotient R)
    f.verts.image (Quotient.mk R) = e.verts.image (Quotient.mk R)) ↔ _
  rw [Subsingleton.elim (Classical.decEq (Quotient R)) inferInstance]

@[simp] theorem mem_equivEdges_self (R : Setoid V) (e : TaggedEdge V M loops) :
    e ∈ equivEdges R e := by classical exact mem_equivEdges_iff.mpr rfl
theorem equivEdges_symm {R : Setoid V} {e f : TaggedEdge V M loops} (h : f ∈ equivEdges R e) :
    e ∈ equivEdges R f := by classical exact mem_equivEdges_iff.mpr (mem_equivEdges_iff.mp h).symm
theorem equivEdges_eq_of_mem {R : Setoid V} {e f : TaggedEdge V M loops}
    (h : f ∈ equivEdges R e) : equivEdges R f = equivEdges R e := by
  classical ext g; rw [mem_equivEdges_iff, mem_equivEdges_iff, mem_equivEdges_iff.mp h]

/-- The set `\widetilde{e}_X := { f ∈ \widetilde{e} | f.verts ⊆ X.verts }` (`Notation`, L919),
defined unconditionally without `[Finite M]`. -/
def equivEdgesInSet (R : Setoid V) (e : TaggedEdge V M loops) (X : FinHypergraph V M loops) :
    Set (TaggedEdge V M loops) := { f ∈ equivEdges R e | f.verts ⊆ X.verts }
lemma equivEdgesInSet_def (R : Setoid V) (e : TaggedEdge V M loops)
    (X : FinHypergraph V M loops) :
    equivEdgesInSet R e X = { f ∈ equivEdges R e | f.verts ⊆ X.verts } := by rfl
@[simp, grind =] theorem mem_equivEdgesInSet_iff {R : Setoid V} {e : TaggedEdge V M loops}
    {X : FinHypergraph V M loops} {f : TaggedEdge V M loops} :
    f ∈ equivEdgesInSet R e X ↔ f ∈ equivEdges R e ∧ f.verts ⊆ X.verts := by
  rw [equivEdgesInSet_def]; rfl
theorem equivEdgesInSet_subset_equivEdges (R : Setoid V) (e : TaggedEdge V M loops)
    (X : FinHypergraph V M loops) : equivEdgesInSet R e X ⊆ equivEdges R e :=
  fun _ h ↦ (mem_equivEdgesInSet_iff.mp h).1
theorem equivEdgesInSet_eq_of_mem {R : Setoid V} {e f : TaggedEdge V M loops}
    (X : FinHypergraph V M loops) (h : f ∈ equivEdges R e) :
    equivEdgesInSet R f X = equivEdgesInSet R e X := by
  ext g; simp only [mem_equivEdgesInSet_iff, equivEdges_eq_of_mem h]
@[simp] theorem equivEdgesInSet_null (R : Setoid V) (e : TaggedEdge V M loops) :
    equivEdgesInSet R e FinHypergraph.null = ∅ :=
  Set.eq_empty_of_forall_notMem fun f hf ↦ let ⟨v, hv⟩ := f.verts_nonempty
    Finset.notMem_empty v ((mem_equivEdgesInSet_iff.mp hf).2 hv)

end EquivEdgesDef

/-! ### Characterization of `R`-Equivalent Hyperedges (`prop:EquivEdges`, lines 924-953) -/

section PropEquivEdges

variable {V M : Type*} {loops : Bool}

/-- `prop:EquivEdges` Part (1): `e // R ⊆ V(X // R)` iff `\widetilde{e}_X ≠ ∅` (without
`[Finite M]`). -/
theorem quotient_verts_subset_iff_equivEdgesInSet_nonempty {R : Setoid V}
    {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    {X : FinHypergraph V M loops} :
    (e.quotient R hcard).verts ⊆ (X.ambQuotient R).verts ↔ (equivEdgesInSet R e X).Nonempty := by
  classical
  refine ⟨fun hsub ↦ ?_, fun ⟨f, hf⟩ q hq ↦ ?_⟩
  · let eqv := e.verts.image (Quotient.mk R)
    have hcard' : minEdgeCard loops ≤ eqv.card := by rwa [e.quotientVerts_eq_image R] at hcard
    have hex : ∀ q ∈ eqv, ∃ v ∈ X.verts, Quotient.mk R v = q :=
      fun _ hq ↦ FinHypergraph.mem_ambQuotient_verts_iff.mp
        (hsub ((e.quotient_verts_eq_image R hcard).symm ▸ hq))
    let fv : Finset V := eqv.attach.image fun q ↦ Classical.choose (hex q.1 q.2)
    have hfv_sub : fv ⊆ X.verts := fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩
      exact (Classical.choose_spec (hex q.1 q.2)).1
    have hfv_img : fv.image (Quotient.mk R) = eqv := by
      ext q; simp only [Finset.mem_image, fv]
      refine ⟨?_, fun hq ↦ ⟨Classical.choose (hex q hq), ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩,
        (Classical.choose_spec (hex q hq)).2⟩⟩
      rintro ⟨v, ⟨q', _, rfl⟩, rfl⟩
      rw [(Classical.choose_spec (hex q'.1 q'.2)).2]; exact q'.2
    exact ⟨⟨fv, e.label, hcard'.trans (by change eqv.card ≤ fv.card; rw [← hfv_img]; exact
      Finset.card_image_le)⟩, mem_equivEdgesInSet_iff.mpr
        ⟨mem_equivEdges_iff.mpr hfv_img, hfv_sub⟩⟩
  · rw [mem_equivEdgesInSet_iff, mem_equivEdges_iff] at hf
    rw [e.quotient_verts_eq_image R hcard, ← hf.1, Finset.mem_image] at hq
    obtain ⟨v, hv, rfl⟩ := hq; exact FinHypergraph.mem_ambQuotient_verts_iff.mpr ⟨v, hf.2 hv, rfl⟩

/-- `prop:EquivEdges` Part (2): `e // R ∈ E(X // R)` iff `\widetilde{e}_X ∩ E(X) ≠ ∅` (without
`[Finite M]`). -/
theorem quotient_mem_ambQuotient_edges_iff {R : Setoid V}
    {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    {X : FinHypergraph V M loops} :
    e.quotient R hcard ∈ (X.ambQuotient R).edges ↔
      (equivEdgesInSet R e X ∩ (X.edges : Set (TaggedEdge V M loops))).Nonempty := by
  classical
  refine ⟨fun he ↦ ?_, fun ⟨f, hf, hfX⟩ ↦ ?_⟩
  · obtain ⟨f, hfX, hfe⟩ := FinHypergraph.mem_ambQuotient_edges_iff.mp he
    rw [e.quotient_verts_eq_image R hcard] at hfe
    exact ⟨f, mem_equivEdgesInSet_iff.mpr ⟨mem_equivEdges_iff.mpr hfe.symm, X.edge_subset f hfX⟩,
      hfX⟩
  · rw [mem_equivEdgesInSet_iff, mem_equivEdges_iff] at hf
    refine FinHypergraph.mem_ambQuotient_edges_iff.mpr ⟨f, hfX, ?_⟩
    rw [e.quotient_verts_eq_image R hcard, hf.1]

/-- `prop:EquivEdges` Part (3): `𝒞(X) ⊆ 𝒞(Y)` implies `\widetilde{e}_X ⊆ \widetilde{e}_Y`. -/
theorem equivEdgesInSet_subset_of_components_subset {R : Setoid V} {e : TaggedEdge V M loops}
    {X Y : FinHypergraph V M loops} (hcomp : X.components ⊆ Y.components) :
    equivEdgesInSet R e X ⊆ equivEdgesInSet R e Y := fun _ hf ↦
  mem_equivEdgesInSet_iff.mpr ⟨(mem_equivEdgesInSet_iff.mp hf).1,
    (mem_equivEdgesInSet_iff.mp hf).2.trans
      (FinHypergraph.isStrongSub_of_components_subset hcomp).1⟩

/-- `prop:EquivEdges` Part (4): if `X = Y ∧ \widetilde{e}_Y`, then `\widetilde{e}_X =
\widetilde{e}_Y` and `\widetilde{e}_X ∩ E(X) = \widetilde{e}_Y ∩ E(Y)`. -/
theorem equivEdgesInSet_eq_of_eq_meetEdgesSet {R : Setoid V} {e : TaggedEdge V M loops}
    {X Y : FinHypergraph V M loops} (hXY : X = Y.meetEdgesSet (equivEdgesInSet R e Y)) :
    equivEdgesInSet R e X = equivEdgesInSet R e Y ∧
      equivEdgesInSet R e X ∩ (X.edges : Set (TaggedEdge V M loops)) =
        equivEdgesInSet R e Y ∩ (Y.edges : Set (TaggedEdge V M loops)) := by
  have hcomp : X.components ⊆ Y.components :=
    hXY ▸ Y.meetEdgesSet_components_subset (equivEdgesInSet R e Y)
  have hstrong : X.IsStrongSub Y := FinHypergraph.isStrongSub_of_components_subset hcomp
  have hset : equivEdgesInSet R e X = equivEdgesInSet R e Y :=
    Set.Subset.antisymm (equivEdgesInSet_subset_of_components_subset hcomp) fun f hf ↦
      mem_equivEdgesInSet_iff.mpr ⟨(mem_equivEdgesInSet_iff.mp hf).1, hXY ▸
        FinHypergraph.subset_meetEdgesSet_verts_of_subset
          (fun _ hg ↦ (mem_equivEdgesInSet_iff.mp hg).2) f hf⟩
  refine ⟨hset, Set.ext fun f ↦ ?_⟩
  simp only [Set.mem_inter_iff, Finset.mem_coe]
  refine ⟨fun ⟨hfX, hfE⟩ ↦ ⟨hset ▸ hfX, hstrong.2 hfE⟩, fun ⟨hfY, hfE⟩ ↦ ⟨hset.symm ▸ hfY, ?_⟩⟩
  obtain ⟨v, hv⟩ := f.verts_nonempty
  exact FinHypergraph.mem_edges_of_components_subset_of_not_disjoint hcomp hfE
    (Finset.not_disjoint_iff.mpr ⟨v, hv, (mem_equivEdgesInSet_iff.mp (hset.symm ▸ hfY)).2 hv⟩)

/-- `prop:EquivEdges` Part (5): `V(X // R) = V(Y // R)` implies `\widetilde{e}_X ≠ ∅ ↔
\widetilde{e}_Y ≠ ∅`. -/
theorem equivEdgesInSet_nonempty_iff_of_ambQuotient_verts_eq {R : Setoid V}
    {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    {X Y : FinHypergraph V M loops} (hV : (X.ambQuotient R).verts = (Y.ambQuotient R).verts) :
    (equivEdgesInSet R e X).Nonempty ↔ (equivEdgesInSet R e Y).Nonempty := by
  rw [← quotient_verts_subset_iff_equivEdgesInSet_nonempty hcard, hV,
    quotient_verts_subset_iff_equivEdgesInSet_nonempty hcard]

/-- `prop:EquivEdges` Part (6): `E(X // R) = E(Y // R)` implies `\widetilde{e}_X ∩ E(X) ≠ ∅ ↔
\widetilde{e}_Y ∩ E(Y) ≠ ∅`. -/
theorem equivEdgesInSet_inter_edges_nonempty_iff_of_ambQuotient_edges_eq {R : Setoid V}
    {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    {X Y : FinHypergraph V M loops} (hE : (X.ambQuotient R).edges = (Y.ambQuotient R).edges) :
    (equivEdgesInSet R e X ∩ (X.edges : Set (TaggedEdge V M loops))).Nonempty ↔
      (equivEdgesInSet R e Y ∩ (Y.edges : Set (TaggedEdge V M loops))).Nonempty := by
  rw [← quotient_mem_ambQuotient_edges_iff hcard, hE, quotient_mem_ambQuotient_edges_iff hcard]

private lemma not_disjoint_quotient_of_mem_ambQuotient_components_meetEdgesSet
    {R : Setoid V} {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    {S : FinHypergraph V M loops} {C' : FinHypergraph (Quotient R) Unit loops}
    (hC' : C' ∈ ((S.meetEdgesSet (equivEdgesInSet R e S)).ambQuotient R).components) :
    ¬ Disjoint (e.quotient R hcard).verts C'.verts := by
  classical
  obtain ⟨B, hBM, ⟨C, hCB⟩, _, hC'verts, _⟩ :=
    FinHypergraph.exists_components_subset_of_mem_ambQuotient_components hC'
  obtain ⟨_, f, hf, hndisj⟩ := FinHypergraph.mem_meetEdgesSet_components_iff.mp (hBM hCB)
  obtain ⟨v, hvf, hvC⟩ := Finset.not_disjoint_iff.mp hndisj
  refine Finset.not_disjoint_iff.mpr ⟨Quotient.mk R v, ?_, ?_⟩
  · rw [e.quotient_verts_eq_image R hcard,
      ← mem_equivEdges_iff.mp (mem_equivEdgesInSet_iff.mp hf).1]
    exact Finset.mem_image_of_mem _ hvf
  · rw [hC'verts, Finset.mem_biUnion]
    exact ⟨C, hCB, FinHypergraph.mem_ambQuotient_verts_iff.mpr ⟨v, hvC, rfl⟩⟩

/-- `prop:EquivEdges` Part (7): if `R` is `S`-preserving with respect to `𝔛`, `X ∈ 𝔛`,
`\widetilde{e}_X ≠ ∅`, and `X ∧ \widetilde{e}_X ∈ S`, then
`(X ∧ \widetilde{e}_X) // R = (X // R) ∧ {e // R}` (without `[Finite M]`). -/
theorem meetEdgesSet_equivEdgesInSet_ambQuotient {R : Setoid V}
    {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    {S 𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ 𝔛) (hne : (equivEdgesInSet R e X).Nonempty)
    (hmeetS : X.meetEdgesSet (equivEdgesInSet R e X) ∈ S)
    (hpres : IsDistPreserving R S 𝔛) :
    (X.meetEdgesSet (equivEdgesInSet R e X)).ambQuotient R =
      (X.ambQuotient R).meetEdges {e.quotient R hcard} := by
  classical
  let eQ := e.quotient R hcard; let M_X := X.meetEdgesSet (equivEdgesInSet R e X)
  have hMsub : (M_X.ambQuotient R).components ⊆ (X.ambQuotient R).components :=
    (isDistPreserving_iff.mp hpres) M_X hmeetS X hX
      (X.meetEdgesSet_components_subset (equivEdgesInSet R e X))
  apply FinHypergraph.eq_of_components_eq; ext C'
  rw [FinHypergraph.mem_meetEdges_components_iff]
  refine ⟨fun hC' ↦ ⟨hMsub hC', eQ, Finset.mem_singleton_self eQ,
    not_disjoint_quotient_of_mem_ambQuotient_components_meetEdgesSet hcard hC'⟩, ?_⟩
  rintro ⟨hC'X, f', hf', hndisj⟩; rw [Finset.mem_singleton] at hf'; subst hf'
  obtain ⟨q, hqe, hqC'⟩ := Finset.not_disjoint_iff.mp hndisj
  obtain ⟨f, hf⟩ := hne
  have hqf : q ∈ f.verts.image (Quotient.mk R) := by
    rw [mem_equivEdges_iff.mp (mem_equivEdgesInSet_iff.mp hf).1,
      ← e.quotient_verts_eq_image R hcard]
    exact hqe
  obtain ⟨v, hvf, rfl⟩ := Finset.mem_image.mp hqf
  have hqM : Quotient.mk R v ∈ (M_X.ambQuotient R).verts :=
    FinHypergraph.mem_ambQuotient_verts_iff.mpr
      ⟨v, FinHypergraph.subset_meetEdgesSet_verts_of_subset
        (fun _ hg ↦ (mem_equivEdgesInSet_iff.mp hg).2) f hf hvf, rfl⟩
  rw [FinHypergraph.eq_directSum_components (M_X.ambQuotient R),
    FinHypergraph.mem_directSum_verts_iff] at hqM
  obtain ⟨C₁, hC₁M, hqC₁⟩ := hqM
  exact ((FinHypergraph.mem_components_verts_disjoint_or_eq (hMsub hC₁M) hC'X).resolve_left
    (Finset.not_disjoint_iff.mpr ⟨Quotient.mk R v, hqC₁, hqC'⟩)) ▸ hC₁M

end PropEquivEdges

/-! ### Finite `equivEdgesIn`, `π_{\widetilde{e}}`, and Predicates (`[Finite M]`, L955-969) -/

section FiniteEquivEdges

variable {V M : Type*} {loops : Bool}

/-- When `[Finite M]`, `equivEdgesInSet R e X` is finite via injection into
`X.verts.powerset × Set.univ`. -/
theorem equivEdgesInSet_finite (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (X : FinHypergraph V M loops) : (equivEdgesInSet R e X).Finite := by
  refine ((X.verts.powerset.finite_toSet.prod Set.finite_univ).subset ?_).of_finite_image
    (f := fun f : TaggedEdge V M loops ↦ (f.verts, f.label)) fun f₁ _ f₂ _ h ↦
    TaggedEdge.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨Finset.mem_powerset.mpr (mem_equivEdgesInSet_iff.mp hf).2, Set.mem_univ _⟩

/-- Under `[Finite M]`, the finite set `\widetilde{e}_X : Finset (TaggedEdge V M loops)`. -/
noncomputable def equivEdgesIn (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (X : FinHypergraph V M loops) : Finset (TaggedEdge V M loops) :=
  (equivEdgesInSet_finite R e X).toFinset
lemma equivEdgesIn_def (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (X : FinHypergraph V M loops) :
    equivEdgesIn R e X = (equivEdgesInSet_finite R e X).toFinset := by rfl
@[simp, grind =] theorem coe_equivEdgesIn (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (X : FinHypergraph V M loops) :
    (equivEdgesIn R e X : Set (TaggedEdge V M loops)) = equivEdgesInSet R e X :=
  (equivEdgesInSet_finite R e X).coe_toFinset
@[simp, grind =] theorem mem_equivEdgesIn_iff {R : Setoid V} [Finite M]
    {e : TaggedEdge V M loops} {X : FinHypergraph V M loops} {f : TaggedEdge V M loops} :
    f ∈ equivEdgesIn R e X ↔ f ∈ equivEdges R e ∧ f.verts ⊆ X.verts :=
  Finset.mem_coe.symm.trans ((coe_equivEdgesIn R e X).symm ▸ mem_equivEdgesInSet_iff)
theorem equivEdgesIn_subset_verts {R : Setoid V} [Finite M] {e : TaggedEdge V M loops}
    {X : FinHypergraph V M loops} : ∀ f ∈ equivEdgesIn R e X, f.verts ⊆ X.verts :=
  fun _ hf ↦ (mem_equivEdgesIn_iff.mp hf).2
theorem equivEdgesIn_nonempty_iff {R : Setoid V} [Finite M] {e : TaggedEdge V M loops}
    {X : FinHypergraph V M loops} :
    (equivEdgesIn R e X).Nonempty ↔ (equivEdgesInSet R e X).Nonempty :=
  Finset.coe_nonempty.symm.trans ((coe_equivEdgesIn R e X).symm ▸ Iff.rfl)
theorem disjoint_equivEdgesIn_edges_iff {R : Setoid V} [Finite M] {e : TaggedEdge V M loops}
    {X : FinHypergraph V M loops} : Disjoint (equivEdgesIn R e X) X.edges ↔
      Disjoint (equivEdgesInSet R e X) (X.edges : Set (TaggedEdge V M loops)) :=
  Finset.disjoint_coe.symm.trans ((coe_equivEdgesIn R e X).symm ▸ Iff.rfl)
theorem not_disjoint_equivEdgesIn_edges_iff {R : Setoid V} [Finite M] {e : TaggedEdge V M loops}
    {X : FinHypergraph V M loops} : ¬ Disjoint (equivEdgesIn R e X) X.edges ↔
      (equivEdgesInSet R e X ∩ (X.edges : Set (TaggedEdge V M loops))).Nonempty :=
  (not_congr disjoint_equivEdgesIn_edges_iff).trans Set.not_disjoint_iff_nonempty_inter
theorem meetEdges_equivEdgesIn_eq (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (X : FinHypergraph V M loops) :
    X.meetEdges (equivEdgesIn R e X) = X.meetEdgesSet (equivEdgesInSet R e X) :=
  (FinHypergraph.meetEdges_def X _).trans ((coe_equivEdgesIn R e X).symm ▸ rfl)
theorem equivEdgesIn_subset_of_components_subset {R : Setoid V} [Finite M]
    {e : TaggedEdge V M loops} {X Y : FinHypergraph V M loops}
    (hcomp : X.components ⊆ Y.components) : equivEdgesIn R e X ⊆ equivEdgesIn R e Y := fun _ hf ↦
  mem_equivEdgesIn_iff.mpr
    (equivEdgesInSet_subset_of_components_subset hcomp (mem_equivEdgesIn_iff.mp hf))
theorem equivEdgesIn_eq_of_eq_meetEdges {R : Setoid V} [Finite M] {e : TaggedEdge V M loops}
    {X Y : FinHypergraph V M loops} (hXY : X = Y.meetEdges (equivEdgesIn R e Y)) :
    equivEdgesIn R e X = equivEdgesIn R e Y ∧
      (Disjoint (equivEdgesIn R e X) X.edges ↔ Disjoint (equivEdgesIn R e Y) Y.edges) := by
  rw [meetEdges_equivEdgesIn_eq] at hXY
  obtain ⟨hset, hinter⟩ := equivEdgesInSet_eq_of_eq_meetEdgesSet hXY
  refine ⟨Finset.coe_injective (by rw [coe_equivEdgesIn, coe_equivEdgesIn, hset]), ?_⟩
  rw [disjoint_equivEdgesIn_edges_iff, disjoint_equivEdgesIn_edges_iff,
    Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty, hinter]

/-- The equivalent-hyperedges addition partial transformation `\pi_{\widetilde{e}}`
(`main.tex`, lines 955-965). -/
noncomputable def partialEquivEdgesAdd (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : PartialTransform V M loops where
  dom := 𝔛
  toFun X :=
    let _ := Classical.propDecidable
      ((equivEdgesIn R e X.1).Nonempty ∧ Disjoint (equivEdgesIn R e X.1) X.1.edges)
    if (equivEdgesIn R e X.1).Nonempty ∧ Disjoint (equivEdgesIn R e X.1) X.1.edges then
      X.1.edgeXor (equivEdgesIn R e X.1) equivEdgesIn_subset_verts else X.1
lemma partialEquivEdgesAdd_def (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : partialEquivEdgesAdd R e 𝔛 =
      { dom := 𝔛, toFun := fun X ↦
          let _ := Classical.propDecidable
            ((equivEdgesIn R e X.1).Nonempty ∧ Disjoint (equivEdgesIn R e X.1) X.1.edges)
          if (equivEdgesIn R e X.1).Nonempty ∧ Disjoint (equivEdgesIn R e X.1) X.1.edges then
            X.1.edgeXor (equivEdgesIn R e X.1) equivEdgesIn_subset_verts else X.1 } := by rfl
@[simp, grind =] theorem partialEquivEdgesAdd_dom (R : Setoid V) [Finite M]
    (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops)) :
    (partialEquivEdgesAdd R e 𝔛).dom = 𝔛 := by rfl

theorem partialEquivEdgesAdd_apply_of_nonempty_disjoint {R : Setoid V} [Finite M]
    {e : TaggedEdge V M loops} {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialEquivEdgesAdd R e 𝔛).dom) (hne : (equivEdgesIn R e X).Nonempty)
    (hdisj : Disjoint (equivEdgesIn R e X) X.edges) :
    (partialEquivEdgesAdd R e 𝔛).apply X hX =
      X.edgeXor (equivEdgesIn R e X) equivEdgesIn_subset_verts := by
  classical
  let P := (equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges
  rw [PartialTransform.apply_def]
  change (let _ := Classical.propDecidable P; if P then _ else X) = _
  rw [Subsingleton.elim (Classical.propDecidable P) inferInstance]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hne, hdisj⟩ h

theorem partialEquivEdgesAdd_apply_of_not {R : Setoid V} [Finite M]
    {e : TaggedEdge V M loops} {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialEquivEdgesAdd R e 𝔛).dom)
    (hnot : ¬ ((equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges)) :
    (partialEquivEdgesAdd R e 𝔛).apply X hX = X := by
  classical
  let P := (equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges
  rw [PartialTransform.apply_def]
  change (let _ := Classical.propDecidable P; if P then _ else X) = X
  rw [Subsingleton.elim (Classical.propDecidable P) inferInstance]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- `𝔛` is `\widetilde{e}`-closed for addition if whenever `X ∈ 𝔛`, `\widetilde{e}_X ≠ ∅`,
and `\widetilde{e}_X ∩ E(X) = ∅`, we have `X ∧ \widetilde{e}_X ∈ 𝔛` (`main.tex`, line 968). -/
def IsEquivEdgesClosedAdd (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : Prop :=
  ∀ ⦃X⦄, X ∈ 𝔛 → (equivEdgesIn R e X).Nonempty → Disjoint (equivEdgesIn R e X) X.edges →
    X.meetEdges (equivEdgesIn R e X) ∈ 𝔛
lemma isEquivEdgesClosedAdd_def (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : IsEquivEdgesClosedAdd R e 𝔛 ↔
      ∀ ⦃X⦄, X ∈ 𝔛 → (equivEdgesIn R e X).Nonempty → Disjoint (equivEdgesIn R e X) X.edges →
        X.meetEdges (equivEdgesIn R e X) ∈ 𝔛 := Iff.rfl
@[simp, grind =] theorem isEquivEdgesClosedAdd_iff {R : Setoid V} [Finite M]
    {e : TaggedEdge V M loops} {𝔛 : Set (FinHypergraph V M loops)} :
    IsEquivEdgesClosedAdd R e 𝔛 ↔ ∀ ⦃X⦄, X ∈ 𝔛 → (equivEdgesIn R e X).Nonempty →
      Disjoint (equivEdgesIn R e X) X.edges → X.meetEdges (equivEdgesIn R e X) ∈ 𝔛 := Iff.rfl

/-- The distinguished hypergraph collection `\widetilde{𝒮}` for `equivEdgesHT`
(`prop:eHEat`, Eq. `prop:eHEat3`). -/
def equivEdgesDist (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : Set (FinHypergraph V M loops) :=
  { S ∈ 𝔛 | (equivEdgesIn R e S).Nonempty ∧ Disjoint (equivEdgesIn R e S) S.edges ∧
    S = S.meetEdges (equivEdgesIn R e S) }
lemma equivEdgesDist_def (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : equivEdgesDist R e 𝔛 =
      { S ∈ 𝔛 | (equivEdgesIn R e S).Nonempty ∧ Disjoint (equivEdgesIn R e S) S.edges ∧
        S = S.meetEdges (equivEdgesIn R e S) } := by rfl
@[simp, grind =] theorem mem_equivEdgesDist_iff {R : Setoid V} [Finite M]
    {e : TaggedEdge V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    {S : FinHypergraph V M loops} : S ∈ equivEdgesDist R e 𝔛 ↔ S ∈ 𝔛 ∧
      (equivEdgesIn R e S).Nonempty ∧ Disjoint (equivEdgesIn R e S) S.edges ∧
        S = S.meetEdges (equivEdgesIn R e S) := by rw [equivEdgesDist_def]; rfl
theorem equivEdgesDist_subset_dom (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : equivEdgesDist R e 𝔛 ⊆ 𝔛 :=
  fun _ hS ↦ (mem_equivEdgesDist_iff.mp hS).1
theorem null_notMem_equivEdgesDist (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : FinHypergraph.null ∉ equivEdgesDist R e 𝔛 := fun hm ↦
  let ⟨f, hf⟩ := (mem_equivEdgesDist_iff.mp hm).2.1
  let ⟨v, hv⟩ := f.verts_nonempty
  Finset.notMem_empty v ((mem_equivEdgesIn_iff.mp hf).2 hv)

/-- `𝔛` is `\widetilde{e}`-amenable for addition if every `S ∈ \widetilde{𝒮}` has
`𝒞(S) ⊈ 𝒞(X)` whenever `X ∈ 𝔛` and `\widetilde{e}_X ∩ E(X) ≠ ∅` (`main.tex`, line 968). -/
def IsEquivEdgesAmenableAdd (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : Prop :=
  ∀ ⦃S⦄, S ∈ equivEdgesDist R e 𝔛 → ∀ ⦃X⦄, X ∈ 𝔛 → ¬ Disjoint (equivEdgesIn R e X) X.edges →
    ¬ S.components ⊆ X.components
lemma isEquivEdgesAmenableAdd_def (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : IsEquivEdgesAmenableAdd R e 𝔛 ↔
      ∀ ⦃S⦄, S ∈ equivEdgesDist R e 𝔛 → ∀ ⦃X⦄, X ∈ 𝔛 →
        ¬ Disjoint (equivEdgesIn R e X) X.edges → ¬ S.components ⊆ X.components := Iff.rfl
@[simp, grind =] theorem isEquivEdgesAmenableAdd_iff {R : Setoid V} [Finite M]
    {e : TaggedEdge V M loops} {𝔛 : Set (FinHypergraph V M loops)} :
    IsEquivEdgesAmenableAdd R e 𝔛 ↔ ∀ ⦃S⦄, S ∈ equivEdgesDist R e 𝔛 → ∀ ⦃X⦄, X ∈ 𝔛 →
      ¬ Disjoint (equivEdgesIn R e X) X.edges → ¬ S.components ⊆ X.components := Iff.rfl

/-- The `\widetilde{𝒮}`-maximal subset `\widetilde{D}_X` (`prop:eHEat`, Eq. `prop:eHEat4`). -/
noncomputable def equivEdgesMaxSubset (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (X : FinHypergraph V M loops) : Finset (FinHypergraph V M loops) :=
  let _ := Classical.propDecidable
    ((equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges)
  if (equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges then
    {X.meetEdges (equivEdgesIn R e X)} else ∅

lemma equivEdgesMaxSubset_def (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (X : FinHypergraph V M loops) : equivEdgesMaxSubset R e X =
      (let _ := Classical.propDecidable
        ((equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges)
      if (equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges then
        {X.meetEdges (equivEdgesIn R e X)} else ∅) := by rfl

@[simp, grind =] theorem mem_equivEdgesMaxSubset_iff {R : Setoid V} [Finite M]
    {e : TaggedEdge V M loops} {X S : FinHypergraph V M loops} :
    S ∈ equivEdgesMaxSubset R e X ↔
      ((equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges) ∧
        S = X.meetEdges (equivEdgesIn R e X) := by
  classical
  rw [equivEdgesMaxSubset_def, Subsingleton.elim (Classical.propDecidable _) inferInstance]
  split_ifs with h <;> [exact Finset.mem_singleton.trans ⟨fun hs ↦ ⟨h, hs⟩, And.right⟩; simp [h]]

theorem equivEdgesMaxSubset_of_nonempty_disjoint {R : Setoid V} [Finite M]
    {e : TaggedEdge V M loops} {X : FinHypergraph V M loops}
    (hne : (equivEdgesIn R e X).Nonempty) (hdisj : Disjoint (equivEdgesIn R e X) X.edges) :
    equivEdgesMaxSubset R e X = {X.meetEdges (equivEdgesIn R e X)} := by
  ext S; rw [mem_equivEdgesMaxSubset_iff, Finset.mem_singleton]
  exact ⟨And.right, fun hs ↦ ⟨⟨hne, hdisj⟩, hs⟩⟩

theorem equivEdgesMaxSubset_of_not {R : Setoid V} [Finite M] {e : TaggedEdge V M loops}
    {X : FinHypergraph V M loops}
    (hnot : ¬ ((equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges)) :
    equivEdgesMaxSubset R e X = ∅ := by ext S; simp [hnot]

end FiniteEquivEdges

/-! ### Main Proposition `prop:eHEat` Parts (1)-(4) (`main.tex`, lines 971-1019) -/

section PropEHEat

open FinHypergraph

variable {V M : Type*} {loops : Bool}

theorem isCompMaxSubset_equivEdgesMaxSubset {R : Setoid V} [Finite M] {e : TaggedEdge V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hamen : IsEquivEdgesAmenableAdd R e 𝔛) {X : FinHypergraph V M loops} (hX : X ∈ 𝔛) :
    IsCompMaxSubset (equivEdgesDist R e 𝔛) X (equivEdgesMaxSubset R e X) := by
  by_cases hcond : (equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges
  · rw [equivEdgesMaxSubset_of_nonempty_disjoint hcond.1 hcond.2]
    let S := X.meetEdges (equivEdgesIn R e X)
    obtain ⟨hS_eq, hS_disj⟩ := equivEdgesIn_eq_of_eq_meetEdges (rfl : S = _)
    refine ⟨fun U hU ↦ ?_, by simp, fun h0 ↦ absurd h0 (null_notMem_equivEdgesDist R e 𝔛),
      fun T hT ↦ Finset.mem_singleton.mp hT ▸ meetEdges_components_subset X _,
      fun T hT hcomp ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_singleton] at hU; subst hU
      exact mem_equivEdgesDist_iff.mpr ⟨hclosed hX hcond.1 hcond.2, hS_eq.symm ▸ hcond.1,
        hS_disj.mpr hcond.2, by rw [hS_eq]; exact (meetEdges_idemp X _).symm⟩
    · refine ⟨S, Finset.mem_singleton_self S, fun C hCT ↦ ?_⟩
      have hCT' := mem_meetEdges_components_iff.mp ((mem_equivEdgesDist_iff.mp hT).2.2.2 ▸ hCT)
      exact mem_meetEdges_components_iff.mpr ⟨hcomp hCT'.1,
        let ⟨f, hfT, hnd⟩ := hCT'.2; ⟨f, equivEdgesIn_subset_of_components_subset hcomp hfT, hnd⟩⟩
  · rw [equivEdgesMaxSubset_of_not hcond]
    refine ⟨by simp, by simp, fun h0 ↦ absurd h0 (null_notMem_equivEdgesDist R e 𝔛), by simp,
      fun S hS hcomp ↦ absurd hcomp (hamen hS hX fun hd ↦ hcond
        ⟨(mem_equivEdgesDist_iff.mp hS).2.1.mono (equivEdgesIn_subset_of_components_subset hcomp),
          hd⟩)⟩

theorem isCompMax_equivEdgesDist {R : Setoid V} [Finite M] {e : TaggedEdge V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hamen : IsEquivEdgesAmenableAdd R e 𝔛) : IsCompMax (equivEdgesDist R e 𝔛) 𝔛 :=
  ⟨equivEdgesDist_subset_dom R e 𝔛, fun _ hX ↦ ⟨equivEdgesMaxSubset R e _,
    isCompMaxSubset_equivEdgesMaxSubset hclosed hamen hX⟩⟩

theorem isHypergraphTransform_partialEquivEdgesAdd {R : Setoid V} [Finite M]
    {e : TaggedEdge V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛) (hamen : IsEquivEdgesAmenableAdd R e 𝔛) :
    IsHypergraphTransform (partialEquivEdgesAdd R e 𝔛) (equivEdgesDist R e 𝔛) := by
  have hsub := equivEdgesDist_subset_dom R e 𝔛
  have hmax : IsCompMax (equivEdgesDist R e 𝔛) (partialEquivEdgesAdd R e 𝔛).dom :=
    isCompMax_equivEdgesDist hclosed hamen
  refine ⟨hsub, ⟨fun S hS ↦ ?_, fun h0 ↦ absurd h0 (null_notMem_equivEdgesDist R e 𝔛)⟩,
    hmax, fun X hX ↦ ?_⟩
  · have hS' := mem_equivEdgesDist_iff.mp hS
    rw [partialEquivEdgesAdd_apply_of_nonempty_disjoint (hsub hS) hS'.2.1 hS'.2.2.1]
    exact compDisjoint_edgeXor_of_eq_meetEdges equivEdgesIn_subset_verts hS'.2.2.2
  · have hcmax := isCompMaxSubset_equivEdgesMaxSubset hclosed hamen hX
    have hD : compMaxSubset (equivEdgesDist R e 𝔛) (partialEquivEdgesAdd R e 𝔛).dom X hmax hX =
        equivEdgesMaxSubset R e X := compMaxSubset_eq hmax hX hcmax
    have hSX : distSet (partialEquivEdgesAdd R e 𝔛) (equivEdgesMaxSubset R e X) X =
        equivEdgesMaxSubset R e X := by
      ext S; rw [mem_distSet_iff]; refine ⟨And.left, fun hS ↦ ⟨hS, ?_⟩⟩
      have hSdist := hcmax.1 (Finset.mem_coe.mpr hS)
      have hS' := mem_equivEdgesDist_iff.mp hSdist; refine ⟨hsub hSdist, ?_⟩
      rw [partialEquivEdgesAdd_apply_of_nonempty_disjoint (hsub hSdist) hS'.2.1 hS'.2.2.1,
        vertDisjoint_iff, edgeXor_verts, ← vertDisjoint_iff]
      exact (directDiff_vertDisjoint_of_components_subset (hcmax.2.2.2.1 S hS)).symm
    dsimp only; rw [hD, hSX]
    by_cases hcond : (equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges
    · rw [equivEdgesMaxSubset_of_nonempty_disjoint hcond.1 hcond.2]
      let S := X.meetEdges (equivEdgesIn R e X)
      obtain ⟨hS_eq, hS_disj⟩ := equivEdgesIn_eq_of_eq_meetEdges (rfl : S = _)
      have hSdom : S ∈ (partialEquivEdgesAdd R e 𝔛).dom := hclosed hX hcond.1 hcond.2
      rw [PartialTransform.imageFinset_singleton hSdom, directSum_singleton, directSum_singleton,
        partialEquivEdgesAdd_apply_of_nonempty_disjoint hSdom (hS_eq ▸ hcond.1)
          (hS_disj.mpr hcond.2),
        partialEquivEdgesAdd_apply_of_nonempty_disjoint hX hcond.1 hcond.2]
      refine ⟨by simp, by simp, ?_⟩
      have hcomp := meetEdges_components_subset X (equivEdgesIn R e X)
      have hX_eq := directDiff_oplus_cancel_of_components_subset hcomp
      have hsubS := subset_meetEdges_verts_of_subset
        (equivEdgesIn_subset_verts (R := R) (e := e) (X := X))
      have hXorS : S.edgeXor (equivEdgesIn R e S) equivEdgesIn_subset_verts =
          S.edgeXor (equivEdgesIn R e X) hsubS := by
        ext v <;> simp [mem_edgeXor_edges_iff, hS_eq]
      rw [hXorS, ← oplus_edgeXor_right (directDiff_vertDisjoint_of_components_subset hcomp) hsubS
        (fun f hf ↦ hX_eq.symm ▸ equivEdgesIn_subset_verts f hf)]
      ext v <;> [rw [edgeXor_verts, edgeXor_verts, hX_eq];
        simp only [mem_edgeXor_edges_iff, hX_eq]]
    · rw [equivEdgesMaxSubset_of_not hcond, PartialTransform.imageFinset_empty,
        directSum_empty, directDiff_null, oplus_eq_union, union_null,
        partialEquivEdgesAdd_apply_of_not hX hcond]
      exact ⟨by simp, by simp, rfl⟩

/-- `prop:eHEat` Part (1): the equivalent-hyperedges addition hypergraph transformation
`\mathcal{T}_{\widetilde{e}} := (\mathfrak{X}, \pi_{\widetilde{e}}, \widetilde{\mathcal{S}})`. -/
noncomputable def equivEdgesHT (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hamen : IsEquivEdgesAmenableAdd R e 𝔛) : HypergraphTransform V M loops :=
  ⟨partialEquivEdgesAdd R e 𝔛, equivEdgesDist R e 𝔛,
    isHypergraphTransform_partialEquivEdgesAdd hclosed hamen⟩

lemma equivEdgesHT_def (R : Setoid V) [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hamen : IsEquivEdgesAmenableAdd R e 𝔛) : equivEdgesHT R e 𝔛 hclosed hamen =
      ⟨partialEquivEdgesAdd R e 𝔛, equivEdgesDist R e 𝔛,
        isHypergraphTransform_partialEquivEdgesAdd hclosed hamen⟩ := by rfl

@[simp, grind =] theorem equivEdgesHT_partialMap (R : Setoid V) [Finite M]
    (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops))
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛) (hamen : IsEquivEdgesAmenableAdd R e 𝔛) :
    (equivEdgesHT R e 𝔛 hclosed hamen).partialMap = partialEquivEdgesAdd R e 𝔛 := by rfl

@[simp, grind =] theorem equivEdgesHT_dom (R : Setoid V) [Finite M]
    (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops))
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛) (hamen : IsEquivEdgesAmenableAdd R e 𝔛) :
    (equivEdgesHT R e 𝔛 hclosed hamen).dom = 𝔛 := by rfl

@[simp, grind =] theorem equivEdgesHT_dist (R : Setoid V) [Finite M]
    (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops))
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛) (hamen : IsEquivEdgesAmenableAdd R e 𝔛) :
    (equivEdgesHT R e 𝔛 hclosed hamen).dist = equivEdgesDist R e 𝔛 := by rfl

theorem equivEdgesHT_D_eq {R : Setoid V} [Finite M] {e : TaggedEdge V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hamen : IsEquivEdgesAmenableAdd R e 𝔛) {X : FinHypergraph V M loops}
    (hX : X ∈ (equivEdgesHT R e 𝔛 hclosed hamen).dom) :
    (equivEdgesHT R e 𝔛 hclosed hamen).D X hX = equivEdgesMaxSubset R e X :=
  compMaxSubset_eq (equivEdgesHT R e 𝔛 hclosed hamen).isCompMax hX
    (isCompMaxSubset_equivEdgesMaxSubset hclosed hamen hX)

private lemma partialTransform_apply_congr {U N : Type*} {b : Bool}
    {π₁ π₂ : PartialTransform U N b} (heq : π₁ = π₂) {X : FinHypergraph U N b}
    (h₁ : X ∈ π₁.dom) (h₂ : X ∈ π₂.dom) : π₁.apply X h₁ = π₂.apply X h₂ := by subst heq; rfl

private lemma partialTransform_apply_arg_congr {U N : Type*} {b : Bool}
    {π : PartialTransform U N b} {X Y : FinHypergraph U N b} (h : X = Y)
    (hX : X ∈ π.dom) (hY : Y ∈ π.dom) : π.apply X hX = π.apply Y hY := by subst h; rfl

theorem equivEdgesHT_apply {R : Setoid V} [Finite M] {e : TaggedEdge V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hamen : IsEquivEdgesAmenableAdd R e 𝔛) {X : FinHypergraph V M loops}
    (hX : X ∈ (equivEdgesHT R e 𝔛 hclosed hamen).dom) :
    (equivEdgesHT R e 𝔛 hclosed hamen).apply X hX =
      (partialEquivEdgesAdd R e 𝔛).apply X
        (by rw [partialEquivEdgesAdd_dom, ← equivEdgesHT_dom R e 𝔛 hclosed hamen]; exact hX) :=
  (HypergraphTransform.apply_def _ X hX).trans
    (partialTransform_apply_congr (equivEdgesHT_partialMap R e 𝔛 hclosed hamen) hX _)

theorem equivEdgesHT_apply_of_nonempty_disjoint {R : Setoid V} [Finite M]
    {e : TaggedEdge V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛) (hamen : IsEquivEdgesAmenableAdd R e 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (equivEdgesHT R e 𝔛 hclosed hamen).dom)
    (hne : (equivEdgesIn R e X).Nonempty) (hdisj : Disjoint (equivEdgesIn R e X) X.edges) :
    (equivEdgesHT R e 𝔛 hclosed hamen).apply X hX =
      X.edgeXor (equivEdgesIn R e X) equivEdgesIn_subset_verts :=
  (equivEdgesHT_apply hclosed hamen hX).trans
    (partialEquivEdgesAdd_apply_of_nonempty_disjoint _ hne hdisj)

theorem equivEdgesHT_apply_of_not {R : Setoid V} [Finite M] {e : TaggedEdge V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hamen : IsEquivEdgesAmenableAdd R e 𝔛) {X : FinHypergraph V M loops}
    (hX : X ∈ (equivEdgesHT R e 𝔛 hclosed hamen).dom)
    (hnot : ¬ ((equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges)) :
    (equivEdgesHT R e 𝔛 hclosed hamen).apply X hX = X :=
  (equivEdgesHT_apply hclosed hamen hX).trans (partialEquivEdgesAdd_apply_of_not _ hnot)

private lemma meetEdges_equivEdgesIn_ambQuotient {R : Setoid V}
    [Finite M] {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    {𝔛 : Set (FinHypergraph V M loops)} (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ 𝔛)
    (hne : (equivEdgesIn R e X).Nonempty) (hdisj : Disjoint (equivEdgesIn R e X) X.edges) :
    (X.meetEdges (equivEdgesIn R e X)).ambQuotient R =
      (X.ambQuotient R).meetEdges {e.quotient R hcard} := by
  let S := X.meetEdges (equivEdgesIn R e X)
  obtain ⟨hS_eq, hS_disj⟩ := equivEdgesIn_eq_of_eq_meetEdges (rfl : S = _)
  have hSdist : S ∈ equivEdgesDist R e 𝔛 := mem_equivEdgesDist_iff.mpr
    ⟨hclosed hX hne hdisj, hS_eq.symm ▸ hne, hS_disj.mpr hdisj,
      by dsimp only [S]; rw [hS_eq]; exact (meetEdges_idemp X _).symm⟩
  rw [meetEdges_equivEdgesIn_eq]
  exact meetEdgesSet_equivEdgesInSet_ambQuotient hcard hX
    (equivEdgesIn_nonempty_iff.mp hne) ((meetEdges_equivEdgesIn_eq R e X) ▸ hSdist) hpres

private lemma quotient_verts_subset_iff_equivEdgesIn_nonempty {R : Setoid V}
    [Finite M] {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (X : FinHypergraph V M loops) :
    (∀ f' ∈ ({e.quotient R hcard} : Finset _), f'.verts ⊆ (X.ambQuotient R).verts) ↔
      (equivEdgesIn R e X).Nonempty := by
  simp only [Finset.mem_singleton, forall_eq]; rw [equivEdgesIn_nonempty_iff]
  exact quotient_verts_subset_iff_equivEdgesInSet_nonempty hcard

private lemma disjoint_quotient_edges_iff_equivEdgesIn {R : Setoid V}
    [Finite M] {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (X : FinHypergraph V M loops) :
    Disjoint ({e.quotient R hcard} : Finset _) (X.ambQuotient R).edges ↔
      Disjoint (equivEdgesIn R e X) X.edges := by
  rw [Finset.disjoint_singleton_left, quotient_mem_ambQuotient_edges_iff hcard,
    ← not_disjoint_equivEdgesIn_edges_iff, not_not]

/-- `prop:eHEat` Part (2): if `𝔛` is `\widetilde{e}`-closed for addition and `R` is
`\widetilde{𝒮}`-preserving with respect to `𝔛`, then `𝔛 / R` is `{e // R}`-closed for addition. -/
theorem equivEdges_ambQuotient_isEdgeClosedAdd (R : Setoid V)
    [Finite M] (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops))
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛) :
    IsEdgeClosedAdd {e.quotient R hcard} (ambQuotientFamily 𝔛 R) := by
  rw [isEdgeClosedAdd_iff]; rintro X' hX' hsub hdisj
  obtain ⟨X, hX, rfl⟩ := mem_ambQuotientFamily_iff.mp hX'
  have hne := (quotient_verts_subset_iff_equivEdgesIn_nonempty hcard X).mp hsub
  have hdisjX := (disjoint_quotient_edges_iff_equivEdgesIn hcard X).mp hdisj
  rw [← meetEdges_equivEdgesIn_ambQuotient hcard hclosed hpres hX hne hdisjX]
  exact mem_ambQuotientFamily_iff.mpr
    ⟨X.meetEdges (equivEdgesIn R e X), hclosed hX hne hdisjX, rfl⟩

/-- `prop:eHEat` Part (2): the hyperedge-addition hypergraph transformation
`\mathcal{T}^+_{e // R}` on `𝔛 / R`. -/
noncomputable def equivEdgesQuotEdgeAddHT (R : Setoid V) [Finite M]
    (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops))
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛) :
    HypergraphTransform (Quotient R) Unit loops :=
  edgeAddHT {e.quotient R hcard} (ambQuotientFamily 𝔛 R) (Finset.singleton_nonempty _)
    (equivEdges_ambQuotient_isEdgeClosedAdd R e 𝔛 hcard hclosed hpres)

@[simp, grind =] theorem equivEdgesQuotEdgeAddHT_dist (R : Setoid V)
    [Finite M] (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops))
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛) :
    (equivEdgesQuotEdgeAddHT R e 𝔛 hcard hclosed hpres).dist =
      edgeAddDist {e.quotient R hcard} (ambQuotientFamily 𝔛 R) := edgeAddHT_dist ..

@[simp, grind =] theorem equivEdgesQuotEdgeAddHT_dom (R : Setoid V)
    [Finite M] (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops))
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛) :
    (equivEdgesQuotEdgeAddHT R e 𝔛 hcard hclosed hpres).dom = ambQuotientFamily 𝔛 R :=
  edgeAddHT_dom ..

@[simp, grind =] theorem equivEdgesQuotEdgeAddHT_partialMap (R : Setoid V)
    [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops))
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛) :
    (equivEdgesQuotEdgeAddHT R e 𝔛 hcard hclosed hpres).partialMap =
      partialEdgeAdd {e.quotient R hcard} (ambQuotientFamily 𝔛 R) := edgeAddHT_partialMap ..

/-- `prop:eHEat` Part (2): `𝒮^+`-maximal subsets `D^+_{X // R}` of `equivEdgesQuotEdgeAddHT`. -/
theorem equivEdgesQuotEdgeAddHT_D_eq (R : Setoid V) [Finite M]
    (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops))
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛)
    (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛)
    {X' : FinHypergraph (Quotient R) Unit loops}
    (hX' : X' ∈ (equivEdgesQuotEdgeAddHT R e 𝔛 hcard hclosed hpres).dom) :
    (equivEdgesQuotEdgeAddHT R e 𝔛 hcard hclosed hpres).D X' hX' =
      edgeAddMaxSubset {e.quotient R hcard} X' :=
  edgeAddHT_D_eq (Finset.singleton_nonempty _) _ hX'

private lemma ambQuotient_meetEdges_quotient_of_mem_equivEdgesDist {R : Setoid V}
    [Finite M] {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    {𝔛 : Set (FinHypergraph V M loops)} {S : FinHypergraph V M loops}
    (hS : S ∈ equivEdgesDist R e 𝔛) :
    S.ambQuotient R = (S.ambQuotient R).meetEdges {e.quotient R hcard} := by
  have hMeetEq : S.meetEdgesSet (equivEdgesInSet R e S) = S := by
    rw [← meetEdges_equivEdgesIn_eq]; exact (mem_equivEdgesDist_iff.mp hS).2.2.2.symm
  apply FinHypergraph.eq_of_components_eq; ext C'; rw [mem_meetEdges_components_iff]
  exact ⟨fun hC' ↦ ⟨hC', e.quotient R hcard, Finset.mem_singleton_self _,
    not_disjoint_quotient_of_mem_ambQuotient_components_meetEdgesSet hcard (hMeetEq.symm ▸ hC')⟩,
    And.left⟩

/-- `prop:eHEat` Part (3), inclusion: `\widetilde{\mathcal{S}} / R ⊆ \mathcal{S}^+`, proved
unconditionally without `IsDistPreserving` via
`FinHypergraph.exists_components_subset_of_mem_ambQuotient_components`. -/
theorem ambQuotientFamily_equivEdgesDist_subset_edgeAddDist (R : Setoid V)
    [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops))
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card) :
    ambQuotientFamily (equivEdgesDist R e 𝔛) R ⊆
      edgeAddDist {e.quotient R hcard} (ambQuotientFamily 𝔛 R) := by
  rintro S' hS'; obtain ⟨S, hS, rfl⟩ := mem_ambQuotientFamily_iff.mp hS'
  have hSprops := mem_equivEdgesDist_iff.mp hS; rw [mem_edgeAddDist_iff]
  exact ⟨mem_ambQuotientFamily_iff.mpr ⟨S, hSprops.1, rfl⟩,
    (quotient_verts_subset_iff_equivEdgesIn_nonempty hcard S).mpr hSprops.2.1,
    (disjoint_quotient_edges_iff_equivEdgesIn hcard S).mpr hSprops.2.2.1,
    ambQuotient_meetEdges_quotient_of_mem_equivEdgesDist hcard hS⟩

/-- `prop:eHEat` Part (3), upward closure: `\widetilde{\mathcal{S}} / R` is upward closed with
respect to `\mathcal{S}^+`, proved unconditionally without `IsDistPreserving`. -/
theorem ambQuotientFamily_equivEdgesDist_isUpwardClosed (R : Setoid V)
    [Finite M] (e : TaggedEdge V M loops)
    (𝔛 : Set (FinHypergraph V M loops))
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card) :
    IsUpwardClosed (ambQuotientFamily (equivEdgesDist R e 𝔛) R)
      (edgeAddDist {e.quotient R hcard} (ambQuotientFamily 𝔛 R)) := by
  rw [isUpwardClosed_iff]; intro U' T' hU' hT' hcomp
  have hU'_add := mem_edgeAddDist_iff.mp
    (ambQuotientFamily_equivEdgesDist_subset_edgeAddDist R e 𝔛 hcard hU')
  have hT'_add := mem_edgeAddDist_iff.mp hT'
  suffices hEq : T' = U' from hEq ▸ hU'
  apply FinHypergraph.eq_of_components_eq
  refine Finset.Subset.antisymm (fun C' hC'T ↦ ?_) hcomp
  obtain ⟨_, f', hf', hndisj⟩ := mem_meetEdges_components_iff.mp (hT'_add.2.2.2 ▸ hC'T)
  rw [Finset.mem_singleton.mp hf'] at hndisj
  obtain ⟨q, hqe, hqC'⟩ := Finset.not_disjoint_iff.mp hndisj
  have hqU' : q ∈ U'.verts := hU'_add.2.1 _ (Finset.mem_singleton_self _) hqe
  rw [eq_directSum_components U', mem_directSum_verts_iff] at hqU'
  obtain ⟨C₀, hC₀U, hqC₀⟩ := hqU'
  exact ((mem_components_verts_disjoint_or_eq (hcomp hC₀U) hC'T).resolve_left
    (Finset.not_disjoint_iff.mpr ⟨q, hqC₀, hqC'⟩)) ▸ hC₀U

private lemma edgeXor_equivEdgesIn_ambQuotient {R : Setoid V}
    [Finite M] {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    {X : FinHypergraph V M loops} (hne : (equivEdgesIn R e X).Nonempty)
    (hdisj : Disjoint (equivEdgesIn R e X) X.edges)
    (hqsub : ∀ f' ∈ ({e.quotient R hcard} : Finset _), f'.verts ⊆ (X.ambQuotient R).verts) :
    (X.edgeXor (equivEdgesIn R e X) equivEdgesIn_subset_verts).ambQuotient R =
      (X.ambQuotient R).edgeXor {e.quotient R hcard} hqsub := by
  classical
  let eQ := e.quotient R hcard; apply FinHypergraph.ext
  · ext q; simp [mem_ambQuotient_verts_iff]
  · ext f'; rw [mem_ambQuotient_edges_iff, mem_edgeXor_edges_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, hf'⟩; rcases mem_edgeXor_edges_iff.mp hg with ⟨hgX, hgnot⟩ | ⟨hgE, _⟩
      · refine Or.inl ⟨mem_ambQuotient_edges_iff.mpr ⟨g, hgX, hf'⟩, fun hfe ↦ hgnot ?_⟩
        refine mem_equivEdgesIn_iff.mpr ⟨mem_equivEdges_iff.mpr ?_, X.edge_subset g hgX⟩
        rw [← hf', hfe, e.quotient_verts_eq_image R hcard]
      · have hfeq : f' = eQ := TaggedEdge.ext
          (by rw [hf', mem_equivEdges_iff.mp (mem_equivEdgesIn_iff.mp hgE).1,
            ← e.quotient_verts_eq_image R hcard])
          (Subsingleton.elim _ _)
        refine Or.inr ⟨hfeq, fun hmem ↦ ?_⟩
        obtain ⟨h, hh, hhX⟩ := (quotient_mem_ambQuotient_edges_iff hcard).mp (hfeq ▸ hmem)
        exact Finset.disjoint_left.mp hdisj
          (mem_equivEdgesIn_iff.mpr (mem_equivEdgesInSet_iff.mp hh)) hhX
    · rintro (⟨hf'X, hf'ne⟩ | ⟨rfl, _⟩)
      · obtain ⟨g, hgX, hf'⟩ := mem_ambQuotient_edges_iff.mp hf'X
        refine ⟨g, mem_edgeXor_edges_iff.mpr (Or.inl ⟨hgX, fun hge ↦ hf'ne ?_⟩), hf'⟩
        exact TaggedEdge.ext
          (by rw [hf', mem_equivEdges_iff.mp (mem_equivEdgesIn_iff.mp hge).1,
            ← e.quotient_verts_eq_image R hcard])
          (Subsingleton.elim _ _)
      · obtain ⟨g, hg⟩ := hne
        refine ⟨g, mem_edgeXor_edges_iff.mpr (Or.inr ⟨hg, Finset.disjoint_left.mp hdisj hg⟩), ?_⟩
        rw [e.quotient_verts_eq_image R hcard,
          mem_equivEdges_iff.mp (mem_equivEdgesIn_iff.mp hg).1]

private lemma partialEquivEdgesAdd_ambQuotient {R : Setoid V}
    [Finite M] {e : TaggedEdge V M loops}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialEquivEdgesAdd R e 𝔛).dom)
    (hXq : X.ambQuotient R ∈ (partialEdgeAdd {e.quotient R hcard} (ambQuotientFamily 𝔛 R)).dom) :
    ((partialEquivEdgesAdd R e 𝔛).apply X hX).ambQuotient R =
      (partialEdgeAdd {e.quotient R hcard} (ambQuotientFamily 𝔛 R)).apply
        (X.ambQuotient R) hXq := by
  let eQ := e.quotient R hcard
  have hsub_iff := quotient_verts_subset_iff_equivEdgesIn_nonempty hcard X
  have hdisj_iff := disjoint_quotient_edges_iff_equivEdgesIn hcard X
  by_cases hcond : (equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges
  · have hqcond : (∀ f' ∈ ({eQ} : Finset _), f'.verts ⊆ (X.ambQuotient R).verts) ∧
        Disjoint ({eQ} : Finset _) (X.ambQuotient R).edges :=
      ⟨hsub_iff.mpr hcond.1, hdisj_iff.mpr hcond.2⟩
    rw [partialEquivEdgesAdd_apply_of_nonempty_disjoint hX hcond.1 hcond.2,
      partialEdgeAdd_apply_of_subset_disjoint hXq hqcond.1 hqcond.2]
    exact edgeXor_equivEdgesIn_ambQuotient hcard hcond.1 hcond.2 hqcond.1
  · have hqnot : ¬ ((∀ f' ∈ ({eQ} : Finset _), f'.verts ⊆ (X.ambQuotient R).verts) ∧
        Disjoint ({eQ} : Finset _) (X.ambQuotient R).edges) := fun h ↦
      hcond ⟨hsub_iff.mp h.1, hdisj_iff.mp h.2⟩
    rw [partialEquivEdgesAdd_apply_of_not hX hcond, partialEdgeAdd_apply_of_not hXq hqnot]

theorem equivEdgesHT_quotWellDefined (R : Setoid V) [Finite M]
    (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops))
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛) (hamen : IsEquivEdgesAmenableAdd R e 𝔛) :
    (equivEdgesHT R e 𝔛 hclosed hamen).QuotWellDefined R := by
  rw [HypergraphTransform.quotWellDefined_iff]; intro X Y hX hY heq
  have hX𝔛 : X ∈ 𝔛 := (equivEdgesHT_dom R e 𝔛 hclosed hamen) ▸ hX
  have hY𝔛 : Y ∈ 𝔛 := (equivEdgesHT_dom R e 𝔛 hclosed hamen) ▸ hY
  have hX' : X ∈ (partialEquivEdgesAdd R e 𝔛).dom := (partialEquivEdgesAdd_dom R e 𝔛).symm ▸ hX𝔛
  have hY' : Y ∈ (partialEquivEdgesAdd R e 𝔛).dom := (partialEquivEdgesAdd_dom R e 𝔛).symm ▸ hY𝔛
  have hXq : X.ambQuotient R ∈
      (partialEdgeAdd {e.quotient R hcard} (ambQuotientFamily 𝔛 R)).dom :=
    (partialEdgeAdd_dom {e.quotient R hcard} (ambQuotientFamily 𝔛 R)).symm ▸
      mem_ambQuotientFamily_iff.mpr ⟨X, hX𝔛, rfl⟩
  have hYq : Y.ambQuotient R ∈
      (partialEdgeAdd {e.quotient R hcard} (ambQuotientFamily 𝔛 R)).dom :=
    (partialEdgeAdd_dom {e.quotient R hcard} (ambQuotientFamily 𝔛 R)).symm ▸
      mem_ambQuotientFamily_iff.mpr ⟨Y, hY𝔛, rfl⟩
  rw [equivEdgesHT_apply, equivEdgesHT_apply, partialEquivEdgesAdd_ambQuotient hcard hX' hXq,
    partialEquivEdgesAdd_ambQuotient hcard hY' hYq]
  exact partialTransform_apply_arg_congr heq hXq hYq

private lemma equivEdgesHT_DQuot_eq_edgeAddMaxSubset {R : Setoid V}
    [Finite M] {e : TaggedEdge V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛) (hamen : IsEquivEdgesAmenableAdd R e 𝔛)
    (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (equivEdgesHT R e 𝔛 hclosed hamen).dom) :
    (equivEdgesHT R e 𝔛 hclosed hamen).DQuot R X hX =
      edgeAddMaxSubset {e.quotient R hcard} (X.ambQuotient R) := by
  classical
  have hX𝔛 : X ∈ 𝔛 := (equivEdgesHT_dom R e 𝔛 hclosed hamen) ▸ hX
  have hsub_iff := quotient_verts_subset_iff_equivEdgesIn_nonempty hcard X
  have hdisj_iff := disjoint_quotient_edges_iff_equivEdgesIn hcard X
  rw [HypergraphTransform.DQuot_def, equivEdgesHT_D_eq hclosed hamen hX]; ext U
  rw [mem_edgeAddMaxSubset_iff, Subsingleton.elim (Classical.decEq _) inferInstance,
    Finset.mem_image]
  refine ⟨fun ⟨S, hS, hU⟩ ↦ ?_, fun ⟨hqcond, hU⟩ ↦ ?_⟩
  · rw [mem_equivEdgesMaxSubset_iff] at hS
    exact ⟨⟨hsub_iff.mpr hS.1.1, hdisj_iff.mpr hS.1.2⟩,
      hU ▸ hS.2 ▸ meetEdges_equivEdgesIn_ambQuotient hcard hclosed hpres hX𝔛 hS.1.1 hS.1.2⟩
  · have hcond := (⟨hsub_iff.mp hqcond.1, hdisj_iff.mp hqcond.2⟩ :
      (equivEdgesIn R e X).Nonempty ∧ Disjoint (equivEdgesIn R e X) X.edges)
    exact ⟨X.meetEdges (equivEdgesIn R e X), mem_equivEdgesMaxSubset_iff.mpr ⟨hcond, rfl⟩,
      hU ▸ meetEdges_equivEdgesIn_ambQuotient hcard hclosed hpres hX𝔛 hcond.1 hcond.2⟩

private lemma supportReduction_equivEdgesQuotEdgeAddHT_partialMap {R : Setoid V}
    [Finite M] {e : TaggedEdge V M loops}
    {𝔛 : Set (FinHypergraph V M loops)}
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛) (hamen : IsEquivEdgesAmenableAdd R e 𝔛)
    (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛) :
    ((equivEdgesQuotEdgeAddHT R e 𝔛 hcard hclosed hpres).supportReduction
        (ambQuotientFamily (equivEdgesDist R e 𝔛) R)
        ((equivEdgesQuotEdgeAddHT_dist R e 𝔛 hcard hclosed hpres).symm ▸
          ambQuotientFamily_equivEdgesDist_subset_edgeAddDist R e 𝔛 hcard)
        ((equivEdgesQuotEdgeAddHT_dist R e 𝔛 hcard hclosed hpres).symm ▸
          ambQuotientFamily_equivEdgesDist_isUpwardClosed R e 𝔛 hcard)).partialMap =
      (equivEdgesHT R e 𝔛 hclosed hamen).partialQuot R := by
  let T := equivEdgesHT R e 𝔛 hclosed hamen
  let Tplus := equivEdgesQuotEdgeAddHT R e 𝔛 hcard hclosed hpres
  let Q𝒮 := ambQuotientFamily (equivEdgesDist R e 𝔛) R
  have hsub : Q𝒮 ⊆ Tplus.dist := (equivEdgesQuotEdgeAddHT_dist R e 𝔛 hcard hclosed hpres).symm ▸
    ambQuotientFamily_equivEdgesDist_subset_edgeAddDist R e 𝔛 hcard
  have hup : IsUpwardClosed Q𝒮 Tplus.dist :=
    (equivEdgesQuotEdgeAddHT_dist R e 𝔛 hcard hclosed hpres).symm ▸
      ambQuotientFamily_equivEdgesDist_isUpwardClosed R e 𝔛 hcard
  let Tred := Tplus.supportReduction Q𝒮 hsub hup
  have hdom_eq : Tred.partialMap.dom = (T.partialQuot R).dom := by
    change Tred.dom = _; rw [HypergraphTransform.supportReduction_dom,
      equivEdgesQuotEdgeAddHT_dom, HypergraphTransform.partialQuot_dom, equivEdgesHT_dom]
  refine PartialTransform.ext hdom_eq fun X' hX'₁ hX'₂ ↦ ?_
  have hX'q : X' ∈ ambQuotientFamily 𝔛 R := by
    rwa [HypergraphTransform.partialQuot_dom, equivEdgesHT_dom] at hX'₂
  obtain ⟨X, hX, rfl⟩ := mem_ambQuotientFamily_iff.mp hX'q
  have hXdom : X ∈ T.dom := (equivEdgesHT_dom R e 𝔛 hclosed hamen).symm ▸ hX
  have hX'plus : X.ambQuotient R ∈ Tplus.dom :=
    (equivEdgesQuotEdgeAddHT_dom R e 𝔛 hcard hclosed hpres).symm ▸ hX'q
  have hSX_eq : Tred.S_X (X.ambQuotient R) hX'₁ = Tplus.S_X (X.ambQuotient R) hX'plus := by
    ext U'; rw [Tplus.mem_S_X_supportReduction_iff Q𝒮 hsub hup hX'₁ hX'plus]
    refine ⟨And.left, fun hU' ↦ ⟨hU', HypergraphTransform.DQuot_subset_ambQuotientFamily_dist
      T R hXdom (Finset.mem_coe.mpr ?_)⟩⟩
    exact ((equivEdgesQuotEdgeAddHT_D_eq R e 𝔛 hcard hclosed hpres hX'plus).trans
      (equivEdgesHT_DQuot_eq_edgeAddMaxSubset hcard hclosed hamen hpres hXdom).symm) ▸
        Tplus.S_X_subset_D hX'plus hU'
  change Tred.apply (X.ambQuotient R) hX'₁ = (T.partialQuot R).apply (X.ambQuotient R) hX'₂
  have hXpe : X ∈ (partialEquivEdgesAdd R e 𝔛).dom := (partialEquivEdgesAdd_dom R e 𝔛).symm ▸ hX
  have hXqpe : X.ambQuotient R ∈
      (partialEdgeAdd {e.quotient R hcard} (ambQuotientFamily 𝔛 R)).dom :=
    (partialEdgeAdd_dom {e.quotient R hcard} (ambQuotientFamily 𝔛 R)).symm ▸ hX'q
  rw [Tplus.supportReduction_apply Q𝒮 hsub hup hX'₁,
    HypergraphTransform.partialQuot_apply (equivEdgesHT_quotWellDefined R e 𝔛 hcard hclosed hamen)
      hXdom hX'₂, equivEdgesHT_apply hclosed hamen hXdom,
    partialTransform_apply_arg_congr rfl _ hXpe,
    partialEquivEdgesAdd_ambQuotient hcard hXpe hXqpe, hSX_eq,
    ← HypergraphTransform.resid_def Tplus (X.ambQuotient R) hX'plus]
  exact (Tplus.apply_eq_resid_oplus_directSum hX'plus).symm.trans
    ((edgeAddHT_apply (Finset.singleton_nonempty _) _ hX'plus).trans
      (partialTransform_apply_arg_congr rfl _ hXqpe))

/-- `prop:eHEat` Part (4), amenability: if `R` is `\widetilde{𝒮}`-preserving with respect to
`𝔛`, then `\mathcal{T}_{\widetilde{e}}` is amenable with respect to `R`. -/
theorem equivEdgesHT_isAmenable (R : Setoid V) [Finite M]
    (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops))
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛) (hamen : IsEquivEdgesAmenableAdd R e 𝔛)
    (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛) :
    (equivEdgesHT R e 𝔛 hclosed hamen).IsAmenable R := by
  let T := equivEdgesHT R e 𝔛 hclosed hamen
  let Tplus := equivEdgesQuotEdgeAddHT R e 𝔛 hcard hclosed hpres
  let Q𝒮 := ambQuotientFamily (equivEdgesDist R e 𝔛) R
  have hsub : Q𝒮 ⊆ Tplus.dist := (equivEdgesQuotEdgeAddHT_dist R e 𝔛 hcard hclosed hpres).symm ▸
    ambQuotientFamily_equivEdgesDist_subset_edgeAddDist R e 𝔛 hcard
  have hup : IsUpwardClosed Q𝒮 Tplus.dist :=
    (equivEdgesQuotEdgeAddHT_dist R e 𝔛 hcard hclosed hpres).symm ▸
      ambQuotientFamily_equivEdgesDist_isUpwardClosed R e 𝔛 hcard
  let Tred := Tplus.supportReduction Q𝒮 hsub hup
  have hpm : Tred.partialMap = T.partialQuot R :=
    supportReduction_equivEdgesQuotEdgeAddHT_partialMap hcard hclosed hamen hpres
  have hdist_eq : Tred.dist = ambQuotientFamily T.dist R := by
    change (Tplus.supportReduction Q𝒮 hsub hup).dist = _
    rw [HypergraphTransform.supportReduction_dist, equivEdgesHT_dist]
  refine HypergraphTransform.isAmenable_iff.mpr
    ⟨equivEdgesHT_quotWellDefined R e 𝔛 hcard hclosed hamen, by have h := Tred.isHT; rwa [hpm,
      hdist_eq] at h, fun X hX ↦ ?_⟩
  have hXqPlus : X.ambQuotient R ∈ Tplus.dom :=
    (equivEdgesQuotEdgeAddHT_dom R e 𝔛 hcard hclosed hpres).symm ▸
      mem_ambQuotientFamily_iff.mpr ⟨X, (equivEdgesHT_dom R e 𝔛 hclosed hamen) ▸ hX, rfl⟩
  have hXq : X.ambQuotient R ∈ Tred.dom := by
    change X.ambQuotient R ∈ (Tplus.supportReduction Q𝒮 hsub hup).dom
    rwa [HypergraphTransform.supportReduction_dom]
  have hDred : Tred.D (X.ambQuotient R) hXq = T.DQuot R X hX := Finset.coe_injective <| by
    dsimp only [Tred]; rw [Tplus.D_supportReduction Q𝒮 hsub hup hXq hXqPlus,
      equivEdgesQuotEdgeAddHT_D_eq R e 𝔛 hcard hclosed hpres hXqPlus,
      ← equivEdgesHT_DQuot_eq_edgeAddMaxSubset hcard hclosed hamen hpres hX,
      Set.inter_eq_left.mpr
        ((HypergraphTransform.DQuot_subset_ambQuotientFamily_dist T R hX).trans
          (by rw [equivEdgesHT_dist]))]
  rw [← hDred, ← hdist_eq]; exact Tred.D_spec hXq

/-- `prop:eHEat` Part (4), support-reduction identification: `\mathcal{T}_{\widetilde{e}} / R`
equals the support reduction of `\mathcal{T}^+_{e // R}` corresponding to `\widetilde{\mathcal{S}}
/ R`. -/
theorem equivEdgesHT_quotTransform_eq_supportReduction (R : Setoid V)
    [Finite M] (e : TaggedEdge V M loops) (𝔛 : Set (FinHypergraph V M loops))
    (hcard : minEdgeCard loops ≤ (e.quotientVerts R).card)
    (hclosed : IsEquivEdgesClosedAdd R e 𝔛) (hamen : IsEquivEdgesAmenableAdd R e 𝔛)
    (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛) :
    (equivEdgesHT R e 𝔛 hclosed hamen).quotTransform R
        (equivEdgesHT_isAmenable R e 𝔛 hcard hclosed hamen hpres) =
      (equivEdgesQuotEdgeAddHT R e 𝔛 hcard hclosed hpres).supportReduction
        (ambQuotientFamily (equivEdgesDist R e 𝔛) R)
        ((equivEdgesQuotEdgeAddHT_dist R e 𝔛 hcard hclosed hpres).symm ▸
          ambQuotientFamily_equivEdgesDist_subset_edgeAddDist R e 𝔛 hcard)
        ((equivEdgesQuotEdgeAddHT_dist R e 𝔛 hcard hclosed hpres).symm ▸
          ambQuotientFamily_equivEdgesDist_isUpwardClosed R e 𝔛 hcard) :=
  HypergraphTransform.ext
    ((HypergraphTransform.quotTransform_partialMap ..).trans
      (supportReduction_equivEdgesQuotEdgeAddHT_partialMap hcard hclosed hamen hpres).symm)
    (by rw [HypergraphTransform.quotTransform_dist, HypergraphTransform.supportReduction_dist,
      equivEdgesHT_dist])

end PropEHEat

/-! ### Concrete Non-Vacuity and Strict-Inclusion Witnesses on `Fin 4` -/

section Witness

open FinHypergraph

private def collapse01 : Fin 4 → Fin 4 := fun x ↦ if x = 0 then 1 else x
private def R01 : Setoid (Fin 4) := Setoid.ker collapse01

private lemma image_mk_R01_eq_iff [DecidableEq (Quotient R01)] (A B : Finset (Fin 4)) :
    A.image (Quotient.mk R01) = B.image (Quotient.mk R01) ↔
      A.image collapse01 = B.image collapse01 := by
  simp only [Finset.ext_iff, Finset.mem_image]
  refine ⟨fun h y ↦ ⟨fun ⟨a, ha, hy⟩ ↦ ?_, fun ⟨b, hb, hy⟩ ↦ ?_⟩, fun h q ↦ ?_⟩
  · subst hy; obtain ⟨b, hb, hab⟩ := (h (Quotient.mk R01 a)).mp ⟨a, ha, rfl⟩
    exact ⟨b, hb, (Quotient.exact hab : collapse01 b = collapse01 a)⟩
  · subst hy; obtain ⟨a, ha, hab⟩ := (h (Quotient.mk R01 b)).mpr ⟨b, hb, rfl⟩
    exact ⟨a, ha, (Quotient.exact hab : collapse01 a = collapse01 b)⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    simpa only [Quotient.eq, show ∀ u v : Fin 4, R01.r u v ↔ collapse01 u = collapse01 v
      from fun _ _ ↦ Iff.rfl] using h (collapse01 x)

private def emptyHG4 {V M : Type*} {loops : Bool} (vs : Finset V) : FinHypergraph V M loops :=
  ⟨vs, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

private lemma emptyHG4_ambQuotient [DecidableEq (Quotient R01)] {loops : Bool}
    (vs : Finset (Fin 4)) : (emptyHG4 (M := Unit) (loops := loops) vs).ambQuotient R01 =
      emptyHG4 (vs.image (Quotient.mk R01)) := by
  apply FinHypergraph.ext <;> ext _ <;> simp [emptyHG4]

private lemma mem_components_iff_of_edges_empty {V M : Type*} {loops : Bool}
    {W : FinHypergraph V M loops} (hW : W.edges = ∅) {C : FinHypergraph V M loops} :
    C ∈ W.components ↔ ∃ v ∈ W.verts, C = emptyHG4 {v} := by
  have hvc : ∀ {X : FinHypergraph V M loops}, X.edges = ∅ → ∀ {u v : V},
      X.VertConnected u v → u = v := fun hX _ _ ⟨w, _⟩ ↦ match w with
    | .nil _ => rfl | .cons _ he _ _ _ => absurd (hX ▸ he) (Finset.notMem_empty _)
  refine ⟨fun hC ↦ ?_, fun ⟨v, hv, hC⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := (mem_components_isConnected hC).nonempty_verts
    have hsub := mem_components_isStrongSub hC
    have hCe := Finset.eq_empty_of_forall_notMem fun e he ↦ by simpa [hW] using hsub.2 he
    exact ⟨v, hsub.1 hv, FinHypergraph.ext (Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨⟨v, hv⟩, fun u hu ↦ (hvc hCe ((mem_components_isConnected hC).2 v hv u hu)).symm⟩) hCe⟩
  · subst hC
    have hCe := Finset.eq_empty_of_forall_notMem fun e he ↦ by
      simpa [hW] using (componentOf_isStrongSub W v).2 he
    have hEq : W.componentOf v = emptyHG4 {v} := FinHypergraph.ext
      (Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨⟨v, mem_componentOf_verts_iff.mpr (VertConnected.refl hv)⟩,
          fun u hu ↦ (hvc hW (mem_componentOf_verts_iff.mp hu)).symm⟩) hCe
    exact hEq ▸ componentOf_mem_components hv

private lemma emptyHG4_notMem_components_of_edge {V M : Type*} {loops : Bool}
    {W : FinHypergraph V M loops} {e : TaggedEdge V M loops} (he : e ∈ W.edges)
    {u v : V} (hu : u ∈ e.verts) (hv : v ∈ e.verts) (hne : v ≠ u) :
    emptyHG4 {u} ∉ W.components := fun hmem ↦ by
  have heq := eq_componentOf_of_isComponent (mem_components_iff.mp hmem)
    (Finset.mem_singleton_self u)
  have hvm := mem_componentOf_verts_iff.mpr (VertConnected.of_mem_edges he hu hv)
  rw [← heq] at hvm; exact hne (Finset.mem_singleton.mp hvm)

private def singleHG4 {V : Type*} {loops : Bool} (vs : Finset V)
    (hvs : minEdgeCard loops ≤ vs.card) : FinHypergraph V Unit loops :=
  ⟨vs, {⟨vs, (), hvs⟩}, fun _ h ↦ by rw [Finset.mem_singleton.mp h]⟩

private lemma singleHG4_isConnected {V : Type*} {loops : Bool} (vs : Finset V)
    (hvs : minEdgeCard loops ≤ vs.card) (hne : vs.Nonempty) : (singleHG4 vs hvs).IsConnected :=
  ⟨ne_null_iff_verts_nonempty.mpr hne, fun _ hu _ hv ↦
    VertConnected.of_mem_edges (Finset.mem_singleton_self _) hu hv⟩

private lemma mem_equivEdges_e12_iff (f : TaggedEdge (Fin 4) Unit false) :
    f ∈ equivEdges R01 ⟨{1, 2}, (), by decide⟩ ↔
      f = ⟨{0, 2}, (), by decide⟩ ∨ f = ⟨{1, 2}, (), by decide⟩ ∨
        f = ⟨{0, 1, 2}, (), by decide⟩ := by
  classical
  rw [mem_equivEdges_iff, image_mk_R01_eq_iff,
    show ({1, 2} : Finset (Fin 4)).image collapse01 = {1, 2} from by decide]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> decide⟩
  have h2 : (2 : Fin 4) ∈ f.verts := by
    obtain ⟨u, hu, hu2⟩ := Finset.mem_image.mp (by rw [h]; decide : (2 : Fin 4) ∈ _)
    exact (by fin_cases u <;> simp [collapse01] at hu2; rfl : u = 2) ▸ hu
  have h3 : (3 : Fin 4) ∉ f.verts := fun hv ↦ by
    have h3m : collapse01 3 ∈ ({1, 2} : Finset (Fin 4)) := h ▸ Finset.mem_image_of_mem _ hv
    revert h3m; decide
  by_cases h0 : (0 : Fin 4) ∈ f.verts <;> by_cases h1 : (1 : Fin 4) ∈ f.verts
  · exact Or.inr (Or.inr (TaggedEdge.ext (by ext x; fin_cases x <;> simp [h0, h1, h2, h3]) rfl))
  · exact Or.inl (TaggedEdge.ext (by ext x; fin_cases x <;> simp [h0, h1, h2, h3]) rfl)
  · exact Or.inr (Or.inl (TaggedEdge.ext (by ext x; fin_cases x <;> simp [h0, h1, h2, h3]) rfl))
  · have hle : f.verts.card ≤ ({2} : Finset (Fin 4)).card :=
      Finset.card_le_card fun x hx ↦ by fin_cases x <;> simp [h0, h1, h3] at hx ⊢
    have hge : 2 ≤ f.verts.card := by simpa [minEdgeCard_def] using f.card_ge
    simp at hle; omega

private lemma mem_equivEdges_e2_iff (f : TaggedEdge (Fin 4) Unit true) :
    f ∈ equivEdges R01 ⟨{2}, (), by decide⟩ ↔ f = ⟨{2}, (), by decide⟩ := by
  classical
  rw [mem_equivEdges_iff, image_mk_R01_eq_iff,
    show ({2} : Finset (Fin 4)).image collapse01 = {2} from by decide]
  refine ⟨fun h ↦ TaggedEdge.ext (Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨f.verts_nonempty, fun v hv ↦ ?_⟩) rfl, fun h ↦ by subst h; rfl⟩
  have hvm : collapse01 v ∈ ({2} : Finset (Fin 4)) := h ▸ Finset.mem_image_of_mem _ hv
  (fin_cases v <;> simp [collapse01] at hvm); rfl

/-- Concrete `Fin 4` non-vacuity witness (`loops = false`) with equivalence relation `R`
collapsing `{0, 1}` and edge `e = {1, 2}`: exhibits `IsEquivEdgesClosedAdd`,
`IsEquivEdgesAmenableAdd`, `IsDistPreserving`, `(equivEdgesIn R e X).card = 3`, strict support
vs. distinguished set, two distinct hypergraphs with the same quotient, amenability of
`equivEdgesHT`, and equality of its quotient with the support reduction of
`equivEdgesQuotEdgeAddHT`. -/
theorem exists_nontrivial_equivEdgesHT_witness :
    ∃ (R : Setoid (Fin 4))
      (e : TaggedEdge (Fin 4) Unit false)
      (hcard : minEdgeCard false ≤ (e.quotientVerts R).card)
      (𝔛 : Set (FinHypergraph (Fin 4) Unit false))
      (hclosed : IsEquivEdgesClosedAdd R e 𝔛) (hamen : IsEquivEdgesAmenableAdd R e 𝔛)
      (hpres : IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛)
      (S X X' Y Z : FinHypergraph (Fin 4) Unit false),
      ¬ R.r 0 2 ∧ R.r 0 1 ∧ e.verts = {1, 2} ∧
        S ∈ 𝔛 ∧ X ∈ 𝔛 ∧ X' ∈ 𝔛 ∧ Y ∈ 𝔛 ∧ Z ∈ 𝔛 ∧
        Y ≠ X' ∧ Y.ambQuotient R = X'.ambQuotient R ∧ (equivEdgesIn R e X).card = 3 ∧
        S ∈ (equivEdgesHT R e 𝔛 hclosed hamen).dist ∧
        X ∉ (equivEdgesHT R e 𝔛 hclosed hamen).dist ∧
        X ∈ (equivEdgesHT R e 𝔛 hclosed hamen).support ∧
        (∀ hX : X ∈ (equivEdgesHT R e 𝔛 hclosed hamen).dom,
          (equivEdgesHT R e 𝔛 hclosed hamen).apply X hX = X') ∧
        X' ∉ (equivEdgesHT R e 𝔛 hclosed hamen).support ∧
        Z ∉ (equivEdgesHT R e 𝔛 hclosed hamen).support ∧
        (equivEdgesHT R e 𝔛 hclosed hamen).IsAmenable R ∧
        (equivEdgesHT R e 𝔛 hclosed hamen).quotTransform R
            (equivEdgesHT_isAmenable R e 𝔛 hcard hclosed hamen hpres) =
          (equivEdgesQuotEdgeAddHT R e 𝔛 hcard hclosed hpres).supportReduction
            (ambQuotientFamily (equivEdgesDist R e 𝔛) R)
            ((equivEdgesQuotEdgeAddHT_dist R e 𝔛 hcard hclosed hpres).symm ▸
              ambQuotientFamily_equivEdgesDist_subset_edgeAddDist R e 𝔛 hcard)
            ((equivEdgesQuotEdgeAddHT_dist R e 𝔛 hcard hclosed hpres).symm ▸
              ambQuotientFamily_equivEdgesDist_isUpwardClosed R e 𝔛 hcard) := by
  classical
  let e₀₂ : TaggedEdge (Fin 4) Unit false := ⟨{0, 2}, (), by decide⟩
  let e₁₂ : TaggedEdge (Fin 4) Unit false := ⟨{1, 2}, (), by decide⟩
  let e₀₁₂ : TaggedEdge (Fin 4) Unit false := ⟨{0, 1, 2}, (), by decide⟩
  have hcard : minEdgeCard false ≤ (e₁₂.quotientVerts R01).card := by
    have hq12 : Quotient.mk R01 1 ≠ Quotient.mk R01 2 := fun h ↦
      absurd (Quotient.exact h) (by decide : collapse01 1 ≠ collapse01 2)
    rw [e₁₂.quotientVerts_eq_image R01,
      show e₁₂.verts.image (Quotient.mk R01) = {Quotient.mk R01 1, Quotient.mk R01 2} from by
        ext q; simp [e₁₂], Finset.card_pair hq12]; decide
  let S := emptyHG4 (M := Unit) (loops := false) ({0, 1, 2} : Finset (Fin 4))
  let X := emptyHG4 (M := Unit) (loops := false) ({0, 1, 2, 3} : Finset (Fin 4))
  let X' : FinHypergraph (Fin 4) Unit false := ⟨{0, 1, 2, 3}, {e₀₂, e₁₂, e₀₁₂}, fun f hf ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> decide⟩
  let Y : FinHypergraph (Fin 4) Unit false :=
    ⟨{0, 1, 2, 3}, {e₁₂}, fun f hf ↦ by rw [Finset.mem_singleton.mp hf]; decide⟩
  let Z := emptyHG4 (M := Unit) (loops := false) ({0, 1, 3} : Finset (Fin 4))
  let 𝔛 : Set (FinHypergraph (Fin 4) Unit false) := {S, X, X', Y, Z}
  have heq_sub : ∀ W : FinHypergraph (Fin 4) Unit false,
      ({0, 1, 2} : Finset (Fin 4)) ⊆ W.verts → equivEdgesIn R01 e₁₂ W = {e₀₂, e₁₂, e₀₁₂} :=
    fun W hW ↦ by
      ext f; rw [mem_equivEdgesIn_iff, mem_equivEdges_e12_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨And.left, fun h ↦ ⟨h, by
        rcases h with rfl | rfl | rfl <;> exact Finset.Subset.trans (by decide) hW⟩⟩
  have heq_Z : equivEdgesIn R01 e₁₂ Z = ∅ := by
    ext f; rw [mem_equivEdgesIn_iff, mem_equivEdges_e12_iff]
    simp only [Finset.notMem_empty, iff_false, not_and]; rintro (rfl | rfl | rfl) hsub <;>
      exact absurd (hsub (by decide : (2 : Fin 4) ∈ _)) (by decide)
  have he12_mem : ∀ W : FinHypergraph (Fin 4) Unit false,
      e₁₂ ∈ W.edges → e₁₂ ∈ equivEdgesIn R01 e₁₂ W ∧ e₁₂ ∈ W.edges := fun W hW ↦
    ⟨mem_equivEdgesIn_iff.mpr ⟨mem_equivEdges_self _ _,
      Finset.Subset.trans (by decide) (W.edge_subset _ hW)⟩, hW⟩
  have hmeet_empty : ∀ W : FinHypergraph (Fin 4) Unit false, W.edges = ∅ →
      ({0, 1, 2} : Finset (Fin 4)) ⊆ W.verts → W.meetEdges (equivEdgesIn R01 e₁₂ W) = S := by
    intro W hWe hW; apply FinHypergraph.eq_of_components_eq; ext C
    rw [mem_meetEdges_components_iff, heq_sub W hW, mem_components_iff_of_edges_empty hWe,
      mem_components_iff_of_edges_empty (rfl : S.edges = ∅)]
    refine ⟨fun ⟨⟨v, _, hC⟩, f, hf, hnd⟩ ↦ ?_, fun ⟨v, hv, hC⟩ ↦ ⟨⟨v, hW hv, hC⟩, e₀₁₂, by simp,
      hC ▸ Finset.not_disjoint_iff.mpr ⟨v, hv, Finset.mem_singleton_self v⟩⟩⟩
    subst hC; obtain ⟨w, hwf, hwv⟩ := Finset.not_disjoint_iff.mp hnd
    rw [Finset.mem_singleton.mp hwv] at hwf; refine ⟨v, ?_, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> fin_cases v <;> simp_all [S, emptyHG4, e₀₂, e₁₂, e₀₁₂]
  have hclosed : IsEquivEdgesClosedAdd R01 e₁₂ 𝔛 := by
    rw [isEquivEdgesClosedAdd_iff]; rintro W (rfl | rfl | rfl | rfl | hW) hne hdisjW
    · exact (hmeet_empty S rfl (by decide)).symm ▸ Or.inl rfl
    · exact (hmeet_empty X rfl (by decide)).symm ▸ Or.inl rfl
    · have h := he12_mem X' (by simp [X']); exact absurd h.2 (Finset.disjoint_left.mp hdisjW h.1)
    · have h := he12_mem Y (by simp [Y]); exact absurd h.2 (Finset.disjoint_left.mp hdisjW h.1)
    · rw [Set.mem_singleton_iff.mp hW, heq_Z] at hne; exact absurd hne (by simp)
  have hdist_eq : equivEdgesDist R01 e₁₂ 𝔛 = {S} := by
    ext W; rw [Set.mem_singleton_iff, mem_equivEdgesDist_iff]
    refine ⟨fun ⟨hW, hneW, hdisjW, hmeetW⟩ ↦ ?_, fun h ↦ h ▸ ⟨Or.inl rfl,
      by rw [heq_sub S (by decide)]; simp, by simp [S, emptyHG4],
      (hmeet_empty S rfl (by decide)).symm⟩⟩
    rcases hW with rfl | rfl | rfl | rfl | hW
    · rfl
    · exact (hmeet_empty X rfl (by decide)) ▸ hmeetW
    · have h := he12_mem X' (by simp [X']); exact absurd h.2 (Finset.disjoint_left.mp hdisjW h.1)
    · have h := he12_mem Y (by simp [Y]); exact absurd h.2 (Finset.disjoint_left.mp hdisjW h.1)
    · rw [Set.mem_singleton_iff.mp hW, heq_Z] at hneW; exact absurd hneW (by simp)
  have hS2 : emptyHG4 {2} ∈ S.components :=
    (mem_components_iff_of_edges_empty (rfl : S.edges = ∅)).mpr ⟨2, by decide, rfl⟩
  have hns : ∀ A : FinHypergraph (Fin 4) Unit false,
      e₁₂ ∈ A.edges → ¬ S.components ⊆ A.components := fun A heA h ↦
    emptyHG4_notMem_components_of_edge heA (by decide : (2 : Fin 4) ∈ e₁₂.verts)
      (by decide : (1 : Fin 4) ∈ e₁₂.verts) (by decide) (h hS2)
  have hamen : IsEquivEdgesAmenableAdd R01 e₁₂ 𝔛 := by
    rw [isEquivEdgesAmenableAdd_iff]; rintro U hU W (rfl | rfl | rfl | rfl | hW) hndisjW
    all_goals rw [hdist_eq, Set.mem_singleton_iff] at hU; subst hU
    · exact absurd (by simp [S, emptyHG4]) hndisjW
    · exact absurd (by simp [X, emptyHG4]) hndisjW
    · exact hns X' (by simp [X'])
    · exact hns Y (by simp [Y])
    · rw [Set.mem_singleton_iff.mp hW, heq_Z] at hndisjW
      exact absurd (Finset.disjoint_empty_left _) hndisjW
  have hpres : IsDistPreserving R01 (equivEdgesDist R01 e₁₂ 𝔛) 𝔛 := by
    rw [isDistPreserving_iff]; rintro U hU W (rfl | rfl | rfl | rfl | hW)
    all_goals rw [hdist_eq, Set.mem_singleton_iff] at hU; subst hU
    · exact fun _ ↦ Finset.Subset.rfl
    · intro _ C hC; rw [emptyHG4_ambQuotient] at hC ⊢
      rw [mem_components_iff_of_edges_empty (rfl : (emptyHG4 _).edges = ∅)] at hC ⊢
      rcases hC with ⟨q, hq, rfl⟩; exact ⟨q, Finset.image_subset_image (by decide) hq, rfl⟩
    · exact fun h ↦ absurd h (hns X' (by simp [X']))
    · exact fun h ↦ absurd h (hns Y (by simp [Y]))
    · rw [Set.mem_singleton_iff.mp hW]
      exact fun h ↦ absurd ((mem_components_isStrongSub (h hS2)).1
        (Finset.mem_singleton_self 2)) (by decide)
  have hYX'_q : Y.ambQuotient R01 = X'.ambQuotient R01 := by
    apply FinHypergraph.ext; · ext q; simp [Y, X']
    · ext f; simp only [mem_ambQuotient_edges_iff]
      refine ⟨fun ⟨g, hg, hf⟩ ↦ ⟨e₁₂, by simp [X'], (by simpa [Y] using hg : g = e₁₂) ▸ hf⟩,
        fun ⟨g, hg, hf⟩ ↦ ⟨e₁₂, by simp [Y], hf.trans ?_⟩⟩
      rcases (by simpa [X'] using hg : g = e₀₂ ∨ g = e₁₂ ∨ g = e₀₁₂) with rfl | rfl | rfl <;>
        rw [image_mk_R01_eq_iff] <;> decide
  have hX_xor : X.edgeXor (equivEdgesIn R01 e₁₂ X) equivEdgesIn_subset_verts = X' := by
    apply FinHypergraph.ext; · rw [edgeXor_verts]; rfl
    · ext f; rw [mem_edgeXor_edges_iff, heq_sub X (by decide)]; simp [X, emptyHG4, X']
  refine ⟨R01, e₁₂, hcard, 𝔛, hclosed, hamen, hpres, S, X, X', Y, Z,
    show collapse01 0 ≠ collapse01 2 from by decide, rfl, rfl,
    Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr rfl))),
    fun h ↦ absurd ((by simpa [Y] using (h ▸ (by simp [X'] : e₀₂ ∈ X'.edges)) : e₀₂ = e₁₂) ▸
      (by decide : (0 : Fin 4) ∈ e₀₂.verts)) (by decide),
    hYX'_q, ?_, by rw [equivEdgesHT_dist, hdist_eq]; exact Set.mem_singleton S,
    fun hXd ↦ absurd ((by rwa [equivEdgesHT_dist, hdist_eq, Set.mem_singleton_iff] at hXd :
      X = S) ▸ (by decide : (3 : Fin 4) ∈ X.verts)) (by decide), ?_,
    fun hX ↦ by rw [equivEdgesHT_apply_of_nonempty_disjoint hclosed hamen hX
      (by rw [heq_sub X (by decide)]; simp) (by simp [X, emptyHG4]), hX_xor],
    fun hm ↦ (HypergraphTransform.mem_support_iff.mp hm).2 (equivEdgesHT_apply_of_not hclosed
      hamen (HypergraphTransform.mem_support_iff.mp hm).1 fun h ↦
        Finset.disjoint_left.mp h.2 (he12_mem X' (by simp [X'])).1 (by simp [X'])),
    fun hm ↦ (HypergraphTransform.mem_support_iff.mp hm).2 (equivEdgesHT_apply_of_not hclosed
      hamen (HypergraphTransform.mem_support_iff.mp hm).1
        fun h ↦ by rw [heq_Z] at h; exact Finset.not_nonempty_empty h.1),
    equivEdgesHT_isAmenable R01 e₁₂ 𝔛 hcard hclosed hamen hpres,
    equivEdgesHT_quotTransform_eq_supportReduction R01 e₁₂ 𝔛 hcard hclosed hamen hpres⟩
  · rw [heq_sub X (by decide)]
    have hne : e₀₂ ≠ e₁₂ ∧ e₀₂ ≠ e₀₁₂ ∧ e₁₂ ≠ e₀₁₂ :=
      ⟨fun h ↦ by have hv := congrArg TaggedEdge.verts h; revert hv; decide,
       fun h ↦ by have hv := congrArg TaggedEdge.verts h; revert hv; decide,
       fun h ↦ by have hv := congrArg TaggedEdge.verts h; revert hv; decide⟩
    simp [Finset.card_insert_of_notMem, hne.1, hne.2.1, hne.2.2]
  · refine HypergraphTransform.mem_support_iff.mpr ⟨Or.inr (Or.inl rfl), ?_⟩
    rw [equivEdgesHT_apply_of_nonempty_disjoint hclosed hamen (Or.inr (Or.inl rfl))
      (by rw [heq_sub X (by decide)]; simp) (by simp [X, emptyHG4]), hX_xor]
    exact fun h ↦ by have : e₁₂ ∈ X.edges := h ▸ (by simp [X']); revert this; simp [X, emptyHG4]

/-- Concrete `Fin 4` strict-inclusion witness (`loops = true`, `R` collapsing `{0, 1}`,
`e = {2}`): exhibits `IsEquivEdgesClosedAdd` and `IsEquivEdgesAmenableAdd` (without
`IsDistPreserving`) where `\widetilde{\mathcal{S}} / R` is strictly contained in
`\mathcal{S}^+` while remaining upward closed with respect to `\mathcal{S}^+`. -/
theorem exists_strict_equivEdgesDist_subset_edgeAddDist_witness :
    ∃ (R : Setoid (Fin 4))
      (e : TaggedEdge (Fin 4) Unit true)
      (hcard : minEdgeCard true ≤ (e.quotientVerts R).card)
      (𝔛 : Set (FinHypergraph (Fin 4) Unit true)),
      IsEquivEdgesClosedAdd R e 𝔛 ∧ IsEquivEdgesAmenableAdd R e 𝔛 ∧
        ¬ IsDistPreserving R (equivEdgesDist R e 𝔛) 𝔛 ∧
        ambQuotientFamily (equivEdgesDist R e 𝔛) R ⊂
          edgeAddDist {e.quotient R hcard} (ambQuotientFamily 𝔛 R) ∧
        IsUpwardClosed (ambQuotientFamily (equivEdgesDist R e 𝔛) R)
          (edgeAddDist {e.quotient R hcard} (ambQuotientFamily 𝔛 R)) := by
  classical
  let e₂ : TaggedEdge (Fin 4) Unit true := ⟨{2}, (), by decide⟩
  have hcard : minEdgeCard true ≤ (e₂.quotientVerts R01).card := by
    rw [e₂.quotientVerts_eq_image R01,
      show (e₂.verts.image (Quotient.mk R01)).card = 1 from by simp [e₂]]; decide
  have hpair_card : ∀ a b : Fin 4, collapse01 a ≠ collapse01 b →
      minEdgeCard true ≤ ((⟨{a, b}, (), Finset.card_pos.mpr ⟨a, Finset.mem_insert_self a _⟩⟩ :
        TaggedEdge (Fin 4) Unit true).quotientVerts R01).card :=
    fun a b h ↦ by
      rw [TaggedEdge.quotientVerts_eq_image, Finset.image_insert, Finset.image_singleton,
        Finset.card_pair (fun hq ↦ h (Quotient.exact hq))]; decide
  let S := singleHG4 ({1, 2} : Finset (Fin 4)) (by decide : minEdgeCard true ≤ _)
  let C₀₃ := singleHG4 ({0, 3} : Finset (Fin 4)) (by decide : minEdgeCard true ≤ _)
  let X := S.oplus C₀₃
  let 𝔛 : Set (FinHypergraph (Fin 4) Unit true) := {S, X}
  have hSconn : S.IsConnected := singleHG4_isConnected _ _ ⟨1, by decide⟩
  have hXcomp : X.components = {S, C₀₃} := by
    rw [show X = S.union C₀₃ from rfl,
      components_union_of_vertDisjoint (by rw [vertDisjoint_iff]; decide : S.VertDisjoint C₀₃),
      hSconn.components_eq_singleton,
      (singleHG4_isConnected _ _ ⟨0, by decide⟩).components_eq_singleton]
    ext C; simp [C₀₃]
  have heq_of_mem : ∀ W : FinHypergraph (Fin 4) Unit true, (2 : Fin 4) ∈ W.verts →
      equivEdgesIn R01 e₂ W = {e₂} := fun W h2 ↦ by
    ext f; rw [mem_equivEdgesIn_iff, mem_equivEdges_e2_iff, Finset.mem_singleton]
    exact ⟨And.left, fun h ↦ ⟨h, h ▸ by simpa [e₂] using h2⟩⟩
  have heq_S : equivEdgesIn R01 e₂ S = {e₂} := heq_of_mem S (by decide)
  have heq_X : equivEdgesIn R01 e₂ X = {e₂} :=
    heq_of_mem X (by simp [X, S, singleHG4, oplus_eq_union])
  have hdisjS : Disjoint (equivEdgesIn R01 e₂ S) S.edges := by
    rw [heq_S, Finset.disjoint_singleton_left]; intro h
    have h1 : (1 : Fin 4) ∈ e₂.verts := (by simpa [S, singleHG4] using h : e₂ = _) ▸ by decide
    revert h1; decide
  have hdisjX : Disjoint (equivEdgesIn R01 e₂ X) X.edges := by
    rw [heq_X, Finset.disjoint_singleton_left]; intro h
    simp only [X, oplus_eq_union, mem_union_edges_iff] at h
    rcases h with hS | hC
    · exact absurd hS (Finset.disjoint_singleton_left.mp (heq_S ▸ hdisjS))
    · have hv : (0 : Fin 4) ∈ e₂.verts :=
        (by simpa [C₀₃, singleHG4] using hC : e₂ = _) ▸ by decide
      revert hv; decide
  have hS_meet : S.meetEdges (equivEdgesIn R01 e₂ S) = S := by
    apply FinHypergraph.eq_of_components_eq; ext C
    rw [mem_meetEdges_components_iff, heq_S, hSconn.components_eq_singleton, Finset.mem_singleton]
    exact ⟨And.left, fun hC ↦ ⟨hC, e₂, Finset.mem_singleton_self _, hC ▸
      Finset.not_disjoint_iff.mpr ⟨2, by decide, by simp [S, singleHG4]⟩⟩⟩
  have hX_meet : X.meetEdges (equivEdgesIn R01 e₂ X) = S := by
    apply FinHypergraph.eq_of_components_eq; ext C
    rw [mem_meetEdges_components_iff, heq_X, hXcomp, hSconn.components_eq_singleton,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
    refine ⟨fun ⟨hC, f, hf, hnd⟩ ↦ hC.resolve_right fun hC03 ↦ ?_, fun hC ↦ ⟨Or.inl hC, e₂,
      Finset.mem_singleton_self _, hC ▸
        Finset.not_disjoint_iff.mpr ⟨2, by decide, by simp [S, singleHG4]⟩⟩⟩
    rw [Finset.mem_singleton.mp hf, hC03] at hnd
    obtain ⟨v, hv2, hv03⟩ := Finset.not_disjoint_iff.mp hnd
    rw [Finset.mem_singleton.mp hv2] at hv03; revert hv03; simp [C₀₃, singleHG4]
  have hclosed : IsEquivEdgesClosedAdd R01 e₂ 𝔛 := by
    rw [isEquivEdgesClosedAdd_iff]; rintro W (rfl | hW) _ _
    · exact hS_meet.symm ▸ Or.inl rfl
    · exact (Set.mem_singleton_iff.mp hW ▸ hX_meet).symm ▸ Or.inl rfl
  have hdist_eq : equivEdgesDist R01 e₂ 𝔛 = {S} := by
    ext W; rw [Set.mem_singleton_iff, mem_equivEdgesDist_iff]
    refine ⟨fun ⟨hW, _, _, hmeetW⟩ ↦ ?_, fun h ↦
      h ▸ ⟨Or.inl rfl, by rw [heq_S]; simp, hdisjS, hS_meet.symm⟩⟩
    rcases hW with rfl | hW; · rfl
    exact (Set.mem_singleton_iff.mp hW ▸ hX_meet) ▸ hmeetW
  have hamen : IsEquivEdgesAmenableAdd R01 e₂ 𝔛 := by
    rw [isEquivEdgesAmenableAdd_iff]; rintro U hU W (rfl | hW) hndisjW _
    · exact hndisjW hdisjS
    · exact (Set.mem_singleton_iff.mp hW ▸ hndisjW) hdisjX
  have hqv : ∀ {g : TaggedEdge (Fin 4) Unit true} {v : Fin 4}
      {hc : minEdgeCard true ≤ (g.quotientVerts R01).card},
      v ∈ g.verts → Quotient.mk R01 v ∈ (g.quotient R01 hc).verts := fun hv ↦
    TaggedEdge.mem_quotientVerts_iff.mpr ⟨_, hv, rfl⟩
  have hXq_conn : (X.ambQuotient R01).IsConnected := by
    have he12X : (⟨{1, 2}, (), by decide⟩ : TaggedEdge (Fin 4) Unit true) ∈ X.edges := by
      dsimp only [X]; rw [oplus_eq_union, mem_union_edges_iff]
      exact Or.inl (Finset.mem_singleton_self _)
    have he03X : (⟨{0, 3}, (), by decide⟩ : TaggedEdge (Fin 4) Unit true) ∈ X.edges := by
      dsimp only [X]; rw [oplus_eq_union, mem_union_edges_iff]
      exact Or.inr (Finset.mem_singleton_self _)
    have he12q := quotient_mem_ambQuotient_edges (X := X) (R := R01) he12X
      (hpair_card 1 2 (by decide))
    have he03q := quotient_mem_ambQuotient_edges (X := X) (R := R01) he03X
      (hpair_card 0 3 (by decide))
    have hq1 : Quotient.mk R01 1 ∈ (X.ambQuotient R01).verts :=
      mem_ambQuotient_verts_iff.mpr ⟨1, by simp [X, S, singleHG4, oplus_eq_union], rfl⟩
    have hq01 : Quotient.mk R01 0 = Quotient.mk R01 1 := Quotient.sound rfl
    have h1 : ∀ q ∈ (X.ambQuotient R01).verts,
        (X.ambQuotient R01).VertConnected q (Quotient.mk R01 1) := by
      rintro _ hq; obtain ⟨v, hv, rfl⟩ := mem_ambQuotient_verts_iff.mp hq
      simp only [X, S, C₀₃, singleHG4, oplus_eq_union, mem_union_verts_iff,
        Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with (rfl | rfl) | (rfl | rfl)
      · exact VertConnected.refl hq1
      · exact VertConnected.of_mem_edges he12q (hqv (by decide)) (hqv (by decide))
      · rw [← hq01]; exact VertConnected.refl (hq01 ▸ hq1)
      · rw [← hq01]; exact VertConnected.of_mem_edges he03q (hqv (by decide)) (hqv (by decide))
    exact ⟨ne_null_iff_verts_nonempty.mpr ⟨Quotient.mk R01 1, hq1⟩,
      fun q₁ hq₁ q₂ hq₂ ↦ (h1 q₁ hq₁).trans (h1 q₂ hq₂).symm⟩
  have hXq_dist : X.ambQuotient R01 ∈
      edgeAddDist {e₂.quotient R01 hcard} (ambQuotientFamily 𝔛 R01) := by
    rw [mem_edgeAddDist_iff]
    refine ⟨mem_ambQuotientFamily_iff.mpr ⟨X, Or.inr rfl, rfl⟩,
      (quotient_verts_subset_iff_equivEdgesIn_nonempty hcard X).mpr (by rw [heq_X]; simp),
      (disjoint_quotient_edges_iff_equivEdgesIn hcard X).mpr hdisjX, ?_⟩
    apply FinHypergraph.eq_of_components_eq; ext C
    rw [mem_meetEdges_components_iff, hXq_conn.components_eq_singleton, Finset.mem_singleton]
    refine ⟨fun hC ↦ ⟨hC, e₂.quotient R01 hcard, Finset.mem_singleton_self _, ?_⟩, And.left⟩
    subst hC; exact Finset.not_disjoint_iff.mpr ⟨Quotient.mk R01 2, hqv (by decide),
      mem_ambQuotient_verts_iff.mpr ⟨2, by simp [X, S, singleHG4, oplus_eq_union], rfl⟩⟩
  have hXq_not_qdist : X.ambQuotient R01 ∉ ambQuotientFamily (equivEdgesDist R01 e₂ 𝔛) R01 := by
    rw [hdist_eq, mem_ambQuotientFamily_iff]
    rintro ⟨U, hU, hUX⟩; rw [Set.mem_singleton_iff.mp hU] at hUX
    have h3 : Quotient.mk R01 3 ∈ (S.ambQuotient R01).verts := hUX ▸
      mem_ambQuotient_verts_iff.mpr ⟨3, by simp [X, C₀₃, singleHG4, oplus_eq_union], rfl⟩
    obtain ⟨v, hv, hv3⟩ := mem_ambQuotient_verts_iff.mp h3
    have h3e := Quotient.exact hv3
    have hv_eq : v = 3 := by
      (fin_cases v <;> simp [show R01.r _ 3 ↔ collapse01 _ = collapse01 3 from Iff.rfl,
        collapse01] at h3e); rfl
    rw [hv_eq] at hv; revert hv; decide
  have hnot_pres : ¬ IsDistPreserving R01 (equivEdgesDist R01 e₂ 𝔛) 𝔛 := fun hp ↦ by
    have hmem := (isDistPreserving_iff.mp hp) S (hdist_eq ▸ Set.mem_singleton S) X (Or.inr rfl)
      (by rw [hSconn.components_eq_singleton, hXcomp]; simp)
      ((hSconn.ambQuotient R01).components_eq_singleton ▸ Finset.mem_singleton_self _)
    rw [hXq_conn.components_eq_singleton, Finset.mem_singleton] at hmem
    exact hXq_not_qdist (mem_ambQuotientFamily_iff.mpr ⟨S, hdist_eq ▸ Set.mem_singleton S, hmem⟩)
  exact ⟨R01, e₂, hcard, 𝔛, hclosed, hamen, hnot_pres,
    ⟨ambQuotientFamily_equivEdgesDist_subset_edgeAddDist R01 e₂ 𝔛 hcard,
      fun hsub ↦ hXq_not_qdist (hsub hXq_dist)⟩,
    ambQuotientFamily_equivEdgesDist_isUpwardClosed R01 e₂ 𝔛 hcard⟩

end Witness

end Papers.arxiv_2309_13641
