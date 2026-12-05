module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Papers.arxiv_2310_00557.Defs
public import Papers.arxiv_2310_00557.EdgeMaximal
public import Papers.arxiv_2310_00557.InnerFacesEuler
public import Papers.arxiv_2310_00557.OuterplanarEquiv
public import Papers.arxiv_2310_00557.PeripheralLobes

import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2310_00557.FaceBoundary
import Papers.arxiv_2310_00557.InnerFaceCycle
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve

/-!
# Triangular Blocks, Terminal Triangular Blocks, and the Block-Face Tree

This module formalizes triangular blocks (`IsTriangularBlock`, `IsTrivialTriangularBlock`),
unique edge partitioning (`existsUnique_triangularBlock_of_mem_edgeSet`, `triangularBlockOfEdge`),
peripheral lobe containment (`existsUnique_innerFaceLobe_of_triangularBlock`,
`triangularBlock_inter_innerFaceEdges_eq`), terminal triangular blocks
(`IsTerminalTriangularBlock`), acyclicity of `blockFaceGraph`, and the terminal-block existence
theorems (`exists_innerFace_terminalTriangularBlocks`,
`exists_innerFace_consecutive_terminalTriangularBlocks`) of `arXiv:2310.00557v1` under standard
Lean axioms.

## Source correspondence

- `outerplanarck.tex`, lines 127–178.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_00557

open Complex Function Set SimpleGraph Topology

/-! ### 1. Triangular blocks, inducedness, and unique edge partition -/

section TriangularBlocks

variable {V : Type*}

/-- A **triangular block** of `G` is a subgraph `B : G.Subgraph` on at least `2` vertices whose
coercion `B.coe` is edge-maximal outerplanar and which is maximal (under `≤`) among subgraphs
of `G` with edge-maximal outerplanar coercion. -/
@[expose]
def IsTriangularBlock (G : SimpleGraph V) (B : G.Subgraph) : Prop :=
  2 ≤ B.verts.ncard ∧ IsEdgeMaximalOuterplanar B.coe ∧
    ∀ B' : G.Subgraph, B ≤ B' → IsEdgeMaximalOuterplanar B'.coe → B' = B

/-- Explicit unfolding of `IsTriangularBlock`. -/
theorem isTriangularBlock_def (G : SimpleGraph V) (B : G.Subgraph) :
    IsTriangularBlock G B ↔ 2 ≤ B.verts.ncard ∧ IsEdgeMaximalOuterplanar B.coe ∧
      ∀ B' : G.Subgraph, B ≤ B' → IsEdgeMaximalOuterplanar B'.coe → B' = B := by rfl

/-- Characterization of `IsTriangularBlock`. -/
@[simp, grind =]
theorem isTriangularBlock_iff {G : SimpleGraph V} {B : G.Subgraph} :
    IsTriangularBlock G B ↔ 2 ≤ B.verts.ncard ∧ IsEdgeMaximalOuterplanar B.coe ∧
      ∀ B' : G.Subgraph, B ≤ B' → IsEdgeMaximalOuterplanar B'.coe → B' = B := by rfl

/-- A **trivial triangular block** of `G` is a triangular block with exactly `2` vertices (and
hence `1` edge and no innerface). -/
@[expose]
def IsTrivialTriangularBlock (G : SimpleGraph V) (B : G.Subgraph) : Prop :=
  IsTriangularBlock G B ∧ B.verts.ncard = 2

/-- Explicit unfolding of `IsTrivialTriangularBlock`. -/
theorem isTrivialTriangularBlock_def (G : SimpleGraph V) (B : G.Subgraph) :
    IsTrivialTriangularBlock G B ↔ IsTriangularBlock G B ∧ B.verts.ncard = 2 := by rfl

/-- Characterization of `IsTrivialTriangularBlock`. -/
@[simp, grind =]
theorem isTrivialTriangularBlock_iff {G : SimpleGraph V} {B : G.Subgraph} :
    IsTrivialTriangularBlock G B ↔ IsTriangularBlock G B ∧ B.verts.ncard = 2 := by rfl

private lemma ncard_edgeSet_coe {G : SimpleGraph V} (B : G.Subgraph) :
    B.coe.edgeSet.ncard = B.edgeSet.ncard := by
  rw [← B.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private lemma subgraph_coe_isOuterplanar {G : SimpleGraph V} (hO : G.IsOuterplanar)
    (B : G.Subgraph) : B.coe.IsOuterplanar :=
  (hO.induce B.verts).mono fun _ _ h ↦ B.coe_adj_sub _ _ h

/-- A triangular block of a finite graph is trivial if and only if it has exactly `1` edge. -/
theorem isTrivialTriangularBlock_iff_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    {B : G.Subgraph} :
    IsTrivialTriangularBlock G B ↔ IsTriangularBlock G B ∧ B.edgeSet.ncard = 1 := by
  rw [isTrivialTriangularBlock_iff]
  refine and_congr_right fun hB ↦ ?_
  have hEq := (isEdgeMaximalOuterplanar_iff_ncard_edgeSet hB.2.1.1
    (by rw [Nat.card_coe_set_eq]; exact hB.1)).mp hB.2.1
  rw [ncard_edgeSet_coe, Nat.card_coe_set_eq] at hEq; omega

/-- Any edge-maximal outerplanar subgraph `B` of an outerplanar graph `G` is an induced
subgraph of `G`. -/
theorem IsEdgeMaximalOuterplanar.subgraph_induced {G : SimpleGraph V} (hO : G.IsOuterplanar)
    {B : G.Subgraph} (hB : IsEdgeMaximalOuterplanar B.coe)
    {x y : V} (hx : x ∈ B.verts) (hy : y ∈ B.verts) (hadj : G.Adj x y) : B.Adj x y := by
  by_contra hnot
  let u : B.verts := ⟨x, hx⟩; let v : B.verts := ⟨y, hy⟩
  have hle : B.coe ⊔ SimpleGraph.fromEdgeSet {s(u, v)} ≤ G.induce B.verts :=
    sup_le (fun _ _ h ↦ B.coe_adj_sub _ _ h) fun _ _ h ↦ by
      rw [fromEdgeSet_adj, mem_singleton_iff, Sym2.eq_iff] at h
      rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj; exact hadj.symm]
  exact hB.2 (fun h ↦ hadj.ne (congrArg Subtype.val h))
    (show ¬ B.coe.Adj u v from hnot) ((hO.induce B.verts).mono hle)

/-- If two edge-maximal outerplanar subgraphs `B₁, B₂` of an outerplanar graph `G` each have at
least `2` vertices and intersect in at least `2` vertices, then `(B₁ ⊔ B₂).coe` is also
edge-maximal outerplanar. -/
theorem isEdgeMaximalOuterplanar_sup_subgraph [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) {B₁ B₂ : G.Subgraph}
    (h₁ : 2 ≤ B₁.verts.ncard) (hB₁ : IsEdgeMaximalOuterplanar B₁.coe)
    (h₂ : 2 ≤ B₂.verts.ncard) (hB₂ : IsEdgeMaximalOuterplanar B₂.coe)
    (hinter : 2 ≤ (B₁.verts ∩ B₂.verts).ncard) :
    IsEdgeMaximalOuterplanar (B₁ ⊔ B₂).coe := by
  have hO_sup := subgraph_coe_isOuterplanar hO (B₁ ⊔ B₂)
  have h2_sup : 2 ≤ Nat.card (B₁ ⊔ B₂).verts := by
    rw [Nat.card_coe_set_eq, Subgraph.verts_sup]
    exact h₁.trans (Set.ncard_le_ncard subset_union_left (Set.toFinite _))
  rw [isEdgeMaximalOuterplanar_iff_ncard_edgeSet hO_sup h2_sup]
  have hle_sup := IsOuterplanar.ncard_edgeSet_add_three_le hO_sup h2_sup
  have heq₁ := (isEdgeMaximalOuterplanar_iff_ncard_edgeSet hB₁.1
    (by rw [Nat.card_coe_set_eq]; exact h₁)).mp hB₁
  have heq₂ := (isEdgeMaximalOuterplanar_iff_ncard_edgeSet hB₂.1
    (by rw [Nat.card_coe_set_eq]; exact h₂)).mp hB₂
  have hle_inf := IsOuterplanar.ncard_edgeSet_add_three_le
    (subgraph_coe_isOuterplanar hO (B₁ ⊓ B₂))
    (by rw [Nat.card_coe_set_eq, Subgraph.verts_inf]; exact hinter)
  rw [ncard_edgeSet_coe, Nat.card_coe_set_eq] at hle_sup heq₁ heq₂ hle_inf ⊢
  rw [Subgraph.verts_sup] at hle_sup ⊢; rw [Subgraph.verts_inf] at hle_inf
  have hv := Set.ncard_union_add_ncard_inter B₁.verts B₂.verts (Set.toFinite _) (Set.toFinite _)
  have he := Set.ncard_union_add_ncard_inter
    B₁.edgeSet B₂.edgeSet (Set.toFinite _) (Set.toFinite _)
  rw [← Subgraph.edgeSet_sup, ← Subgraph.edgeSet_inf] at he; omega

/-- Every edge `e ∈ G.edgeSet` of a finite outerplanar graph `G` belongs to a unique triangular
block of `G`. -/
theorem existsUnique_triangularBlock_of_mem_edgeSet [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃! B : G.Subgraph, IsTriangularBlock G B ∧ e ∈ B.edgeSet := by
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he; let B₀ : G.Subgraph := G.subgraphOfAdj huv
  have hB₀_verts : B₀.verts = {u, v} := G.subgraphOfAdj_verts huv
  have hB₀_2 : 2 ≤ B₀.verts.ncard := by rw [hB₀_verts, Set.ncard_pair huv.ne]
  have hB₀_edges : B₀.edgeSet = {s(u, v)} := G.edgeSet_subgraphOfAdj huv
  have hB₀_max : IsEdgeMaximalOuterplanar B₀.coe := by
    rw [isEdgeMaximalOuterplanar_iff_ncard_edgeSet (subgraph_coe_isOuterplanar hO B₀)
      (by rw [Nat.card_coe_set_eq]; exact hB₀_2), ncard_edgeSet_coe, hB₀_edges,
      Set.ncard_singleton, Nat.card_coe_set_eq, hB₀_verts, Set.ncard_pair huv.ne]
  let S : Set ℕ := {m | ∃ B : G.Subgraph,
    B₀ ≤ B ∧ IsEdgeMaximalOuterplanar B.coe ∧ B.verts.ncard + B.edgeSet.ncard = m}
  have hS_ne : S.Nonempty := ⟨_, B₀, le_rfl, hB₀_max, rfl⟩
  have hS_bdd : BddAbove S := ⟨Nat.card V + G.edgeSet.ncard, by
    rintro m ⟨B, _, _, rfl⟩
    have hv := Set.ncard_le_ncard (subset_univ B.verts) (Set.toFinite _)
    rw [Set.ncard_univ] at hv
    have := Set.ncard_le_ncard B.edgeSet_subset (Set.toFinite _); omega⟩
  obtain ⟨B, hB₀B, hB_max, hB_sz⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hB_2 : 2 ≤ B.verts.ncard := hB₀_2.trans (Set.ncard_le_ncard hB₀B.1 (Set.toFinite _))
  have he_B : s(u, v) ∈ B.edgeSet := Subgraph.edgeSet_mono hB₀B (hB₀_edges ▸ mem_singleton _)
  have hB_tri : IsTriangularBlock G B := ⟨hB_2, hB_max, fun B' hBB' hB'_max ↦ by
    have hle := hB_sz ▸ le_csSup hS_bdd ⟨B', hB₀B.trans hBB', hB'_max, rfl⟩
    have hv := Set.ncard_le_ncard hBB'.1 (Set.toFinite B'.verts)
    have he := Set.ncard_le_ncard (Subgraph.edgeSet_mono hBB') (Set.toFinite B'.edgeSet)
    have hv_eq := Set.eq_of_subset_of_ncard_le hBB'.1 (by omega) (Set.toFinite _)
    have he_eq := Set.eq_of_subset_of_ncard_le (Subgraph.edgeSet_mono hBB') (by omega)
      (Set.toFinite _)
    refine Subgraph.ext hv_eq.symm ?_; ext x y
    rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet, he_eq]⟩
  refine ⟨B, ⟨hB_tri, he_B⟩, fun B' ⟨hB'_tri, he_B'⟩ ↦ ?_⟩
  have hinter : 2 ≤ (B'.verts ∩ B.verts).ncard := by
    have hsub : ({u, v} : Set V) ⊆ B'.verts ∩ B.verts := fun z hz ↦ by
      rcases hz with rfl | rfl <;> exact ⟨
        B'.mem_verts_of_mem_edge he_B' (by simp), B.mem_verts_of_mem_edge he_B (by simp)⟩
    simpa [Set.ncard_pair huv.ne] using Set.ncard_le_ncard hsub (Set.toFinite _)
  have hsup := isEdgeMaximalOuterplanar_sup_subgraph hO
    hB'_tri.1 hB'_tri.2.1 hB_tri.1 hB_tri.2.1 hinter
  exact (hB'_tri.2.2 _ le_sup_left hsup).symm.trans (hB_tri.2.2 _ le_sup_right hsup)

/-- The unique triangular block of a finite outerplanar graph `G` containing an edge
`he : e ∈ G.edgeSet`. -/
noncomputable def triangularBlockOfEdge [Finite V] {G : SimpleGraph V} (hO : G.IsOuterplanar)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : G.Subgraph :=
  (existsUnique_triangularBlock_of_mem_edgeSet hO he).choose

/-- `triangularBlockOfEdge hO he` is a triangular block of `G`. -/
theorem isTriangularBlock_triangularBlockOfEdge [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsTriangularBlock G (triangularBlockOfEdge hO he) :=
  (existsUnique_triangularBlock_of_mem_edgeSet hO he).choose_spec.1.1

/-- The given edge `e` belongs to `(triangularBlockOfEdge hO he).edgeSet`. -/
theorem mem_edgeSet_triangularBlockOfEdge [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e ∈ (triangularBlockOfEdge hO he).edgeSet :=
  (existsUnique_triangularBlock_of_mem_edgeSet hO he).choose_spec.1.2

/-- Any triangular block `B` containing `e` equals
`triangularBlockOfEdge hO (B.edgeSet_subset he)`. -/
theorem triangularBlockOfEdge_eq_of_isTriangularBlock [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) {B : G.Subgraph} (hB : IsTriangularBlock G B)
    {e : Sym2 V} (he : e ∈ B.edgeSet) :
    triangularBlockOfEdge hO (B.edgeSet_subset he) = B :=
  (existsUnique_triangularBlock_of_mem_edgeSet hO (B.edgeSet_subset he)).unique
    ⟨isTriangularBlock_triangularBlockOfEdge hO _, mem_edgeSet_triangularBlockOfEdge hO _⟩
    ⟨hB, he⟩

/-- Distinct triangular blocks of a finite outerplanar graph intersect in at most `1` vertex. -/
theorem ncard_inter_le_one_of_ne_triangularBlock [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) {B₁ B₂ : G.Subgraph}
    (hB₁ : IsTriangularBlock G B₁) (hB₂ : IsTriangularBlock G B₂) (hne : B₁ ≠ B₂) :
    (B₁.verts ∩ B₂.verts).ncard ≤ 1 := by
  by_contra hgt
  have hsup := isEdgeMaximalOuterplanar_sup_subgraph hO hB₁.1 hB₁.2.1 hB₂.1 hB₂.2.1 (by omega)
  exact hne ((hB₁.2.2 _ le_sup_left hsup).symm.trans (hB₂.2.2 _ le_sup_right hsup))

/-- Distinct triangular blocks of a finite outerplanar graph have disjoint edge sets. -/
theorem disjoint_edgeSet_of_ne_triangularBlock [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) {B₁ B₂ : G.Subgraph}
    (hB₁ : IsTriangularBlock G B₁) (hB₂ : IsTriangularBlock G B₂) (hne : B₁ ≠ B₂) :
    Disjoint B₁.edgeSet B₂.edgeSet :=
  Set.disjoint_left.mpr fun _ he₁ he₂ ↦ hne <|
    (triangularBlockOfEdge_eq_of_isTriangularBlock hO hB₁ he₁).symm.trans
      (triangularBlockOfEdge_eq_of_isTriangularBlock hO hB₂ he₂)

end TriangularBlocks

/-! ### 2. Lobe containment, terminal triangular blocks, and the block-face tree -/

section LobeContainmentAndTerminalBlocks

variable {V : Type*}

/-- No edge-maximal outerplanar subgraph `B` (`2 ≤ B.verts.ncard`) can contain all boundary
vertices of a `(4+)`-innerface `f`. -/
theorem not_range_innerFaceCycleVert_subset_of_isEdgeMaximalOuterplanar [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) {f : InnerFace G ν γ} (hf : 4 ≤ faceSize f)
    {B : G.Subgraph} (h2B : 2 ≤ B.verts.ncard) (hB : IsEdgeMaximalOuterplanar B.coe) :
    ¬ Set.range (innerFaceCycleVert hO f) ⊆ B.verts := by
  classical
  intro hsub
  let νB : B.verts → ℂ := ν ∘ Subtype.val
  let γB : ∀ ⦃u v : B.verts⦄, B.coe.Adj u v → _root_.Path (νB u) (νB v) :=
    fun _ _ hadj ↦ γ (B.coe_adj_sub _ _ hadj)
  have hOB := hO.subgraph B; have hDB := hOB.isPlanarDrawing; have hD := hO.isPlanarDrawing
  obtain ⟨_, hv_adj, hv_edges, he_inj, _⟩ := innerFaceLobe_spec hO f
  let v := innerFaceCycleVert hO f
  obtain ⟨_, c, C, hc, _, hC_eq, _, _, hedges, _, _, hfr_f⟩ :=
    exists_bounding_cycle_of_innerFace hO f
  have hce := (walk_cycle_to_simpleCycle_list hc).2.2.2; rw [← hC_eq] at hce
  have hDB_sub_DG : planarDrawingSet B.coe νB γB ⊆ planarDrawingSet G ν γ := fun z hz ↦ by
    rw [mem_planarDrawingSet_iff] at hz ⊢
    rcases hz with ⟨u, rfl⟩ | ⟨u, w, huw, hzg⟩
    · exact Or.inl ⟨u.1, rfl⟩
    · exact Or.inr ⟨u.1, w.1, B.coe_adj_sub _ _ huw, hzg⟩
  have hfr_sub : frontier (innerFaceSet f) ⊆ planarDrawingSet B.coe νB γB := fun z hz ↦ by
    rw [hfr_f, ChenYuPlanar.mem_cycleCurve_iff] at hz
    obtain ⟨a, b, hab, heC, hzab⟩ := hz
    have he_f : s(a, b) ∈ innerFaceEdges f := by rw [hedges, ← hce]; exact heC
    rw [hv_edges] at he_f; obtain ⟨i, hi⟩ := he_f
    rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact mem_planarDrawingSet_iff.mpr
      (Or.inr ⟨⟨_, hsub (mem_range_self _)⟩, ⟨_, hsub (mem_range_self _)⟩,
        hB.subgraph_induced hO.isOuterplanar
          (hsub (mem_range_self _)) (hsub (mem_range_self _)) hab, hzab⟩)
  obtain ⟨x, hx⟩ := nonempty_innerFaceSet f
  have hx_not_DB : x ∈ (planarDrawingSet B.coe νB γB)ᶜ :=
    fun hz ↦ (disjoint_innerFaceSet_planarDrawingSet f).notMem_of_mem_left hx (hDB_sub_DG hz)
  let fB₀ : ConnectedComponents ↥(planarDrawingSet B.coe νB γB)ᶜ :=
    ConnectedComponents.mk ⟨x, hx_not_DB⟩
  have hf_conn : IsPreconnected (innerFaceSet f) := by
    obtain ⟨xf, _, _, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f.1
    rw [innerFaceSet_def, hfeq]; exact isPreconnected_connectedComponentIn
  have hcomp_eq : faceSet (planarDrawingSet B.coe νB γB) fB₀ = innerFaceSet f := by
    rw [faceSet_mk hx_not_DB]
    refine Subset.antisymm ?_ (hf_conn.subset_connectedComponentIn hx fun _ hz hzDB ↦
      (disjoint_innerFaceSet_planarDrawingSet f).notMem_of_mem_left hz (hDB_sub_DG hzDB))
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (isOpen_innerFaceSet f) ⟨x, mem_connectedComponentIn hx_not_DB, hx⟩
      fun z ⟨hzcl, hzcomp⟩ ↦ ?_
    rw [closure_eq_self_union_frontier] at hzcl
    exact hzcl.elim id fun hzfr ↦ (connectedComponentIn_subset _ _ hzcomp (hfr_sub hzfr)).elim
  have hne_out : faceSet (planarDrawingSet B.coe νB γB) fB₀ ≠ outerFace B.coe νB γB := by
    intro hEq; obtain ⟨y, hy⟩ := nonempty_faceSet (outerFaceComponent G ν γ)
    rw [faceSet_outerFaceComponent] at hy
    have hy_outB : y ∈ outerFace B.coe νB γB :=
      compl_subset_compl.mpr (TauCeti.filledHull_mono hDB_sub_DG) hy
    rw [← hEq, hcomp_eq] at hy_outB
    exact (mem_outerFace_iff.mp hy) (innerFaceSet_subset_filledHull_sdiff f hy_outB).1
  let fB : InnerFace B.coe νB γB := ⟨fB₀, hne_out⟩
  let eOf : Fin (faceSize f) → Sym2 B.verts := fun i ↦
    s(⟨v i, hsub (mem_range_self i)⟩, ⟨v (cycNext i), hsub (mem_range_self (cycNext i))⟩)
  have heOf_inj : Injective eOf := fun i j hij ↦
    he_inj (by simpa [eOf] using congrArg (Sym2.map Subtype.val) hij)
  have heOf_sub : Set.range eOf ⊆ innerFaceEdges fB := by
    rintro _ ⟨i, rfl⟩
    have hadj_B : B.coe.Adj ⟨v i, hsub (mem_range_self i)⟩
        ⟨v (cycNext i), hsub (mem_range_self (cycNext i))⟩ := hB.subgraph_induced
      hO.isOuterplanar (hsub (mem_range_self i)) (hsub (mem_range_self (cycNext i))) (hv_adj i)
    have he_f : s(v i, v (cycNext i)) ∈ innerFaceEdges f := by
      rw [hv_edges]; exact mem_range_self i
    refine ⟨hadj_B, ?_⟩
    rw [hDB.edgeInterior_mk hadj_B, show innerFaceSet fB = innerFaceSet f from hcomp_eq]
    have he_f2 := he_f.2; rw [hD.edgeInterior_mk (B.coe_adj_sub _ _ hadj_B)] at he_f2
    exact he_f2
  have hle_size : faceSize f ≤ faceSize fB := by
    rw [faceSize_def]; have hcard := Set.ncard_le_ncard heOf_sub (Set.toFinite _)
    rwa [Set.ncard_range_of_injective heOf_inj, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hcard
  have htri := ((isEdgeMaximalOuterplanar_iff_biconnected_and_triangular hOB
    (by rw [Nat.card_coe_set_eq]; exact h2B)).mp hB).2 fB
  omega

/-- Every triangular block `B` of `(G, ν, γ)` has its vertex set `B.verts` contained in a unique
peripheral lobe `innerFaceLobe hO f i` around any `(4+)`-innerface `f`. -/
theorem existsUnique_innerFaceLobe_of_triangularBlock [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) {f : InnerFace G ν γ} (hf : 4 ≤ faceSize f)
    {B : G.Subgraph} (hB : IsTriangularBlock G B) :
    ∃! i : Fin (faceSize f), B.verts ⊆ innerFaceLobe hO f i := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h_edge_unique, _, _⟩ := innerFaceLobe_spec hO f
  by_cases h2 : B.verts.ncard = 2
  · obtain ⟨x, y, hxy_ne, hB_eq⟩ := Set.ncard_eq_two.mp h2
    have hx : x ∈ B.verts := hB_eq ▸ Or.inl rfl; have hy : y ∈ B.verts := hB_eq ▸ Or.inr rfl
    have hbi := ((isEdgeMaximalOuterplanar_iff_biconnected_and_triangular (hO.subgraph B)
      (by rw [Nat.card_coe_set_eq, h2])).mp hB.2.1).1
    have hB_adj : B.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [(isBiconnected_iff_eq_top_of_card_eq_two (by rw [Nat.card_coe_set_eq, h2])).mp hbi]
      exact fun h ↦ hxy_ne (congrArg Subtype.val h)
    obtain ⟨i₀, hi₀, huniq⟩ := h_edge_unique (B.coe_adj_sub _ _ hB_adj)
    refine ⟨i₀, ?_, fun j hj ↦ huniq j ⟨hj hx, hj hy⟩⟩
    rintro z hz; rw [hB_eq] at hz; rcases hz with rfl | rfl <;> [exact hi₀.1; exact hi₀.2]
  · have h3 : 3 ≤ B.verts.ncard := by have := hB.1; omega
    obtain ⟨w₀, cB, hcB, hlenB⟩ := exists_cycle_of_isEdgeMaximalOuterplanar (hO.subgraph B)
      (by rw [Nat.card_coe_set_eq]; exact hB.1) hB.2.1 (i := B.verts.ncard) h3
      (by rw [Nat.card_coe_set_eq])
    let c := cB.map B.hom; have hc : c.IsCycle := hcB.map Subtype.val_injective
    have hsupp_eq : {x : V | x ∈ c.support} = B.verts := by
      let _ : Fintype B.verts := Fintype.ofFinite B.verts
      have hfin : cB.support.dropLast.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [List.toFinset_card_of_nodup (walk_cycle_to_simpleCycle_list hcB).1.1,
          (walk_cycle_to_simpleCycle_list hcB).2.1, hlenB, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq])
      ext x; dsimp only [c]; rw [Set.mem_ofPred_eq, Walk.support_map, List.mem_map]
      refine ⟨fun ⟨w, _, hEq⟩ ↦ hEq ▸ w.2, fun hx ↦ ⟨⟨x, hx⟩, List.dropLast_subset _ ?_, rfl⟩⟩
      rw [← List.mem_toFinset, hfin]; exact Finset.mem_univ _
    rcases range_subset_or_existsUnique_innerFaceLobe_of_isCycle hO f hc with hspan | ⟨i, hi, hu⟩
    · exact (not_range_innerFaceCycleVert_subset_of_isEdgeMaximalOuterplanar
        hO hf hB.1 hB.2.1 (hsupp_eq ▸ hspan)).elim
    · exact ⟨i, fun x hx ↦ hi x (hsupp_eq.symm.subset hx),
        fun j hj ↦ hu j fun x hx ↦ hj (hsupp_eq.subset hx)⟩

/-- If a triangular block `B` contains the `i`-th boundary edge of a `(4+)`-innerface `f`, then
`B.verts ⊆ innerFaceLobe hO f i` and `innerFaceEdges f ∩ B.edgeSet` consists solely of that
edge. -/
theorem triangularBlock_inter_innerFaceEdges_eq [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) {f : InnerFace G ν γ} (hf : 4 ≤ faceSize f)
    {B : G.Subgraph} (hB : IsTriangularBlock G B) {i : Fin (faceSize f)}
    (hmem : s(innerFaceCycleVert hO f i, innerFaceCycleVert hO f (cycNext i)) ∈ B.edgeSet) :
    B.verts ⊆ innerFaceLobe hO f i ∧
      innerFaceEdges f ∩ B.edgeSet =
        {s(innerFaceCycleVert hO f i, innerFaceCycleVert hO f (cycNext i))} := by
  obtain ⟨_, hv_adj, hv_edges, _, _, h_ends, _, _, _, _, _, _, h_edge_unique, _, h_face_edge⟩ :=
    innerFaceLobe_spec hO f
  set v := innerFaceCycleVert hO f; set L := innerFaceLobe hO f
  obtain ⟨j, hj_sub, _⟩ := existsUnique_innerFaceLobe_of_triangularBlock hO hf hB
  have hij : j = i := (h_edge_unique (hv_adj i)).unique
    ⟨hj_sub (B.mem_verts_of_mem_edge hmem (Sym2.mem_mk_left _ _)),
     hj_sub (B.mem_verts_of_mem_edge hmem (Sym2.mem_mk_right _ _))⟩ (h_ends i)
  have hB_sub : B.verts ⊆ L i := hij ▸ hj_sub
  refine ⟨hB_sub, Subset.antisymm ?_ ?_⟩
  · rintro e ⟨he_f, he_B⟩; induction e using Sym2.ind with | _ x y =>
    exact mem_singleton_iff.mpr ((h_face_edge i s(x, y) he_f).mp
      ⟨x, hB_sub (B.mem_verts_of_mem_edge he_B (Sym2.mem_mk_left x y)),
       y, hB_sub (B.mem_verts_of_mem_edge he_B (Sym2.mem_mk_right x y)), rfl⟩)
  · rintro _ rfl; exact ⟨by rw [hv_edges]; exact mem_range_self i, hmem⟩

/-- A **terminal triangular block** of `(G, ν, γ)` is a triangular block of `G` that shares
edges with at most one `(4+)`-innerface of `(G, ν, γ)`. -/
@[expose]
def IsTerminalTriangularBlock (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (B : G.Subgraph) : Prop :=
  IsTriangularBlock G B ∧
    {f : InnerFace G ν γ | 4 ≤ faceSize f ∧ (innerFaceEdges f ∩ B.edgeSet).Nonempty}.Subsingleton

/-- Explicit unfolding of `IsTerminalTriangularBlock`. -/
theorem isTerminalTriangularBlock_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (B : G.Subgraph) :
    IsTerminalTriangularBlock G ν γ B ↔ IsTriangularBlock G B ∧
      {f : InnerFace G ν γ |
        4 ≤ faceSize f ∧ (innerFaceEdges f ∩ B.edgeSet).Nonempty}.Subsingleton := by rfl

/-- Characterization of `IsTerminalTriangularBlock`. -/
@[simp, grind =]
theorem isTerminalTriangularBlock_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {B : G.Subgraph} :
    IsTerminalTriangularBlock G ν γ B ↔ IsTriangularBlock G B ∧
      {f : InnerFace G ν γ |
        4 ≤ faceSize f ∧ (innerFaceEdges f ∩ B.edgeSet).Nonempty}.Subsingleton := by rfl

/-- The bipartite **block-face incidence graph** between `(4+)`-innerfaces and triangular blocks
of `(G, ν, γ)`, connecting `.inl f` and `.inr B` iff
`(innerFaceEdges f.1 ∩ B.1.edgeSet).Nonempty`. -/
@[expose]
def blockFaceGraph (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    SimpleGraph (Sum {f : InnerFace G ν γ // 4 ≤ faceSize f}
      {B : G.Subgraph // IsTriangularBlock G B}) where
  Adj x y := match x, y with
    | .inl f, .inr B => (innerFaceEdges f.1 ∩ B.1.edgeSet).Nonempty
    | .inr B, .inl f => (innerFaceEdges f.1 ∩ B.1.edgeSet).Nonempty
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by rintro (f | B) (f' | B') h <;> exact h⟩
  loopless := ⟨by rintro (f | B) h <;> exact h⟩

/-- Explicit unfolding of `blockFaceGraph`. -/
theorem blockFaceGraph_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    blockFaceGraph G ν γ =
      { Adj := fun x y ↦ match x, y with
          | .inl f, .inr B => (innerFaceEdges f.1 ∩ B.1.edgeSet).Nonempty
          | .inr B, .inl f => (innerFaceEdges f.1 ∩ B.1.edgeSet).Nonempty
          | .inl _, .inl _ => False
          | .inr _, .inr _ => False
        symm := ⟨by rintro (f | B) (f' | B') h <;> exact h⟩
        loopless := ⟨by rintro (f | B) h <;> exact h⟩ } := rfl

/-- Adjacency characterization for `blockFaceGraph G ν γ`. -/
@[simp, grind =]
theorem blockFaceGraph_adj {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {x y : Sum {f : InnerFace G ν γ // 4 ≤ faceSize f}
      {B : G.Subgraph // IsTriangularBlock G B}} :
    (blockFaceGraph G ν γ).Adj x y ↔
      match x, y with
      | .inl f, .inr B => (innerFaceEdges f.1 ∩ B.1.edgeSet).Nonempty
      | .inr B, .inl f => (innerFaceEdges f.1 ∩ B.1.edgeSet).Nonempty
      | .inl _, .inl _ => False
      | .inr _, .inr _ => False := Iff.rfl

/-- **Acyclicity of the block-face incidence graph**: for any finite outerplanar plane drawing
`(G, ν, γ)`, `blockFaceGraph G ν γ` is acyclic. -/
theorem isAcyclic_blockFaceGraph [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) : (blockFaceGraph G ν γ).IsAcyclic := by
  classical
  intro v₀ cw₀ hcw₀
  have hex_inl : ∃ (f₀ : {f : InnerFace G ν γ // 4 ≤ faceSize f})
      (cw : (blockFaceGraph G ν γ).Walk (.inl f₀) (.inl f₀)), cw.IsCycle := by
    rcases v₀ with f₀ | B₀
    · exact ⟨f₀, cw₀, hcw₀⟩
    · cases cw₀ with
      | nil => exact (hcw₀.not_nil Walk.Nil.nil).elim
      | @cons _ w _ h0w p =>
        rcases w with f₀ | B₁
        · exact ⟨f₀, (Walk.cons h0w p).rotate (.inl f₀)
            (List.mem_cons_of_mem _ (Walk.start_mem_support _)), hcw₀.rotate _⟩
        · exact False.elim h0w
  obtain ⟨f₀, cw, hcw⟩ := hex_inl
  have hlen3 : 3 ≤ cw.length := hcw.three_le_length
  cases cw with
  | nil => exact hcw.not_nil Walk.Nil.nil
  | @cons _ x₁ _ h01 p =>
    rcases x₁ with f₁ | B₁
    · exact False.elim h01
    · have hrev_len : 2 ≤ p.reverse.length := by
        rw [Walk.length_reverse]; simp only [Walk.length_cons] at hlen3; omega
      have hrev_nodup : p.reverse.support.Nodup := by
        rw [Walk.support_reverse]; exact List.nodup_reverse.mpr
          (by simpa only [Walk.support_cons, List.tail_cons] using hcw.support_nodup)
      cases hrev : p.reverse with
      | @cons _ x₂ _ h02 q =>
        rw [hrev] at hrev_len hrev_nodup
        rcases List.nodup_cons.mp hrev_nodup with ⟨hf₀_not_q, hq_nodup⟩
        rcases x₂ with f₂ | B₂
        · exact False.elim h02
        · have hB₂_ne_B₁ : B₂ ≠ B₁ := by
            rintro rfl; cases q with
            | nil => simp at hrev_len
            | @cons _ _ _ _ r => exact (List.nodup_cons.mp hq_nodup).1 (Walk.end_mem_support r)
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h_edge_unique, _, h_face_edge⟩ :=
            innerFaceLobe_spec hO f₀.1
          let v := innerFaceCycleVert hO f₀.1; let L := innerFaceLobe hO f₀.1
          let vertEdges : Sum {f : InnerFace G ν γ // 4 ≤ faceSize f}
              {B : G.Subgraph // IsTriangularBlock G B} → Set (Sym2 V)
            | .inl f' => innerFaceEdges f'.1 | .inr B' => B'.1.edgeSet
          have hex_idx : ∀ w, w ≠ .inl f₀ → ∃ i : Fin (faceSize f₀.1), ∀ e ∈ vertEdges w,
              ∃ x ∈ L i, ∃ y ∈ L i, G.Adj x y ∧ e = s(x, y) := by
            rintro (f' | B') hw
            · exact (existsUnique_innerFaceLobe_of_innerFace_ne hO
                fun hEq ↦ hw (congrArg Sum.inl (Subtype.ext hEq))).exists
            · obtain ⟨i, hi, _⟩ := existsUnique_innerFaceLobe_of_triangularBlock hO f₀.2 B'.2
              refine ⟨i, fun e he ↦ ?_⟩; induction e using Sym2.ind with | _ x y =>
              exact ⟨x, hi (B'.1.mem_verts_of_mem_edge he (Sym2.mem_mk_left x y)),
                y, hi (B'.1.mem_verts_of_mem_edge he (Sym2.mem_mk_right x y)),
                B'.1.adj_sub he, rfl⟩
          let idxOf (w) (hw : w ≠ .inl f₀) : Fin (faceSize f₀.1) := (hex_idx w hw).choose
          have hidx_spec (w) (hw : w ≠ .inl f₀) : ∀ e ∈ vertEdges w,
              ∃ x ∈ L (idxOf w hw), ∃ y ∈ L (idxOf w hw), G.Adj x y ∧ e = s(x, y) :=
            (hex_idx w hw).choose_spec
          have hwalk_idx : ∀ {a b} (r : (blockFaceGraph G ν γ).Walk a b),
              (∀ w ∈ r.support, w ≠ .inl f₀) → ∀ ha hb, idxOf a ha = idxOf b hb := by
            intro a b r hr ha hb; induction r with
            | nil => rfl
            | @cons x y _ hxy _ ih =>
              have hy : y ≠ .inl f₀ := hr y (List.mem_cons_of_mem _ (Walk.start_mem_support _))
              have hshare : (vertEdges x ∩ vertEdges y).Nonempty := by
                rcases x with fx | Bx <;> rcases y with fy | By <;> rw [blockFaceGraph_adj] at hxy
                all_goals first | exact hxy.elim | exact hxy |
                  simpa [vertEdges, Set.inter_comm] using hxy
              obtain ⟨e, hex, hey⟩ := hshare
              obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁, rfl⟩ := hidx_spec x ha e hex
              obtain ⟨x₂, hx₂, y₂, hy₂, _, hEq⟩ := hidx_spec y hy s(x₁, y₁) hey
              obtain ⟨k, _, hk_uniq⟩ := h_edge_unique hxy₁
              have hk2 : idxOf y hy = k := by
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  [exact hk_uniq _ ⟨hx₂, hy₂⟩; exact hk_uniq _ ⟨hy₂, hx₂⟩]
              exact ((hk_uniq _ ⟨hx₁, hy₁⟩).trans hk2.symm).trans
                (ih (fun w hw ↦ hr w (List.mem_cons_of_mem _ hw)) hy hb)
          have hidx_eq := hwalk_idx q (fun w hw hEq ↦ hf₀_not_q (hEq ▸ hw))
            Sum.inr_ne_inl Sum.inr_ne_inl
          let i₀ := idxOf (.inr B₁) Sum.inr_ne_inl; let e₀ := s(v i₀, v (cycNext i₀))
          have he₀_B₁ : e₀ ∈ B₁.1.edgeSet := by
            obtain ⟨e₁, hf₁, hB₁⟩ := blockFaceGraph_adj.mp h01
            obtain ⟨x, hx, y, hy, _, hEq⟩ := hidx_spec (.inr B₁) Sum.inr_ne_inl e₁ hB₁
            rwa [show e₀ = e₁ from ((h_face_edge i₀ e₁ hf₁).mp ⟨x, hx, y, hy, hEq⟩).symm]
          have he₀_B₂ : e₀ ∈ B₂.1.edgeSet := by
            obtain ⟨e₂, hf₂, hB₂⟩ := blockFaceGraph_adj.mp h02
            obtain ⟨x, hx, y, hy, _, hEq⟩ := hidx_spec (.inr B₂) Sum.inr_ne_inl e₂ hB₂
            rw [hidx_eq] at hx hy
            rwa [show e₀ = e₂ from ((h_face_edge i₀ e₂ hf₂).mp ⟨x, hx, y, hy, hEq⟩).symm]
          exact Set.disjoint_left.mp (disjoint_edgeSet_of_ne_triangularBlock hO.isOuterplanar
            B₁.2 B₂.2 (fun h ↦ hB₂_ne_B₁ (Subtype.ext h.symm))) he₀_B₁ he₀_B₂

/-- If `(G, ν, γ)` is a finite outerplanar plane drawing with at least one `(4+)`-innerface,
then there exists a `(4+)`-innerface `f` such that at most one of its `faceSize f` surrounding
triangular blocks fails to be a terminal triangular block. -/
theorem exists_innerFace_terminalTriangularBlocks [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (hex : ∃ f : InnerFace G ν γ, 4 ≤ faceSize f) :
    ∃ f : InnerFace G ν γ, 4 ≤ faceSize f ∧
      ({i : Fin (faceSize f) | ¬ IsTerminalTriangularBlock G ν γ
        (triangularBlockOfEdge hO.isOuterplanar
          (G.mem_edgeSet.mpr ((innerFaceLobe_spec hO f).2.1 i)))}).ncard ≤ 1 := by
  classical
  let V' := Sum {f : InnerFace G ν γ // 4 ≤ faceSize f}
    {B : G.Subgraph // IsTriangularBlock G B ∧ ¬ IsTerminalTriangularBlock G ν γ B}
  have : Finite (InnerFace G ν γ) := finite_innerFace hO.isPlanarDrawing
  have : Finite G.Subgraph := Finite.of_injective (fun B : G.Subgraph ↦ (B.verts, B.edgeSet))
    fun B₁ B₂ hEq ↦ Subgraph.ext (congrArg Prod.fst hEq) (by
      ext x y; rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet]
      exact iff_of_eq (congrArg (s(x, y) ∈ ·) (congrArg Prod.snd hEq)))
  let _ : Fintype V' := Fintype.ofFinite V'
  let ι : V' → Sum {f : InnerFace G ν γ // 4 ≤ faceSize f}
      {B : G.Subgraph // IsTriangularBlock G B} := Sum.map id fun B ↦ ⟨B.1, B.2.1⟩
  have hι_inj : Injective ι := by
    rintro (f₁ | B₁) (f₂ | B₂) h <;>
      simp only [ι, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj h))
  let H' : SimpleGraph V' := (blockFaceGraph G ν γ).comap ι
  have hH'_acyc : H'.IsAcyclic := (isAcyclic_blockFaceGraph hO).comap ⟨ι, fun h ↦ h⟩ hι_inj
  obtain ⟨f_init, hf_init⟩ := hex
  have : Nonempty V' := ⟨.inl ⟨f_init, hf_init⟩⟩
  have hdeg_lt : ∃ x₀ : V', H'.degree x₀ < 2 := by
    by_contra! hall
    have hsum_le : ∑ _ : V', 2 ≤ ∑ x : V', H'.degree x := Finset.sum_le_sum fun x _ ↦ hall x
    rw [H'.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card] at hsum_le
    have hacyc_bd := hH'_acyc.ncard_edgeSet_add_one_le_card
    rw [← H'.coe_edgeFinset, Set.ncard_coe_finset] at hacyc_bd; omega
  obtain ⟨x₀, hx₀⟩ := hdeg_lt
  rcases x₀ with ⟨f, hf⟩ | ⟨B, hB, hnot_term⟩
  · refine ⟨f, hf, ?_⟩
    let edgeOf := fun i : Fin (faceSize f) ↦ G.mem_edgeSet.mpr ((innerFaceLobe_spec hO f).2.1 i)
    let bad : Set (Fin (faceSize f)) :=
      {i | ¬ IsTerminalTriangularBlock G ν γ (triangularBlockOfEdge hO.isOuterplanar (edgeOf i))}
    let φ : bad → H'.neighborSet (.inl ⟨f, hf⟩) := fun ⟨i, hi⟩ ↦
      ⟨.inr ⟨triangularBlockOfEdge hO.isOuterplanar (edgeOf i),
        isTriangularBlock_triangularBlockOfEdge hO.isOuterplanar _, hi⟩, by
        rw [SimpleGraph.mem_neighborSet]
        change (innerFaceEdges f ∩
          (triangularBlockOfEdge hO.isOuterplanar (edgeOf i)).edgeSet).Nonempty
        refine ⟨s(innerFaceCycleVert hO f i, innerFaceCycleVert hO f (cycNext i)), ?_,
          mem_edgeSet_triangularBlockOfEdge hO.isOuterplanar (edgeOf i)⟩
        rw [(innerFaceLobe_spec hO f).2.2.1]; exact mem_range_self i⟩
    have hφ_inj : Injective φ := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hEq
      have hB_eq : triangularBlockOfEdge hO.isOuterplanar (edgeOf i) =
          triangularBlockOfEdge hO.isOuterplanar (edgeOf j) :=
        congrArg Subtype.val (Sum.inr.inj (congrArg Subtype.val hEq))
      have hmem_j := hB_eq ▸ mem_edgeSet_triangularBlockOfEdge hO.isOuterplanar (edgeOf j)
      have hinter := (triangularBlock_inter_innerFaceEdges_eq hO hf
        (isTriangularBlock_triangularBlockOfEdge hO.isOuterplanar (edgeOf i))
        (mem_edgeSet_triangularBlockOfEdge hO.isOuterplanar (edgeOf i))).2
      have he_j : s(innerFaceCycleVert hO f j, innerFaceCycleVert hO f (cycNext j)) ∈
          innerFaceEdges f := by rw [(innerFaceLobe_spec hO f).2.2.1]; exact mem_range_self j
      exact Subtype.ext ((innerFaceLobe_spec hO f).2.2.2.1
        (mem_singleton_iff.mp (hinter.subset ⟨he_j, hmem_j⟩))).symm
    have hle_deg : bad.ncard ≤ H'.degree (.inl ⟨f, hf⟩) := by
      let _ : Fintype bad := Fintype.ofFinite bad
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← H'.card_neighborFinset_eq_degree,
        ← Fintype.card_coe]
      exact Fintype.card_le_of_injective
        (fun x ↦ ⟨(φ x).1, (H'.mem_neighborFinset _ _).mpr (φ x).2⟩) fun a b hEq ↦
        hφ_inj (Subtype.ext (congrArg (fun z : H'.neighborFinset _ ↦ z.1) hEq))
    change bad.ncard ≤ 1; omega
  · exfalso
    have hnot_sub := (not_and.mp (isTerminalTriangularBlock_iff.not.mp hnot_term)) hB
    rw [Set.not_subsingleton_iff] at hnot_sub
    obtain ⟨f₁, hf₁, f₂, hf₂, hf₁₂⟩ := hnot_sub
    let w₁ : V' := .inl ⟨f₁, hf₁.1⟩; let w₂ : V' := .inl ⟨f₂, hf₂.1⟩
    have hw_ne : w₁ ≠ w₂ := fun h ↦ hf₁₂ (congrArg Subtype.val (Sum.inl.inj h))
    have h2_le : 2 ≤ H'.degree (.inr ⟨B, hB, hnot_term⟩) := by
      rw [← H'.card_neighborFinset_eq_degree, ← Finset.card_pair hw_ne]
      exact Finset.card_le_card fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · rw [mem_neighborFinset]; exact hf₁.2
        · rw [Finset.mem_singleton.mp hz', mem_neighborFinset]; exact hf₂.2
    omega

private def rotEquiv {ℓ : ℕ} (k : Fin ℓ) : Fin ℓ ≃ Fin ℓ where
  toFun j := ⟨(k.val + j.val) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)⟩
  invFun j :=
    ⟨(j.val + ℓ - k.val) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)⟩
  left_inv j := by
    have hk := k.isLt; have hj := j.isLt; ext; dsimp
    by_cases h : k.val + j.val < ℓ
    · rw [Nat.mod_eq_of_lt h, show k.val + j.val + ℓ - k.val = j.val + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hm : (k.val + j.val) % ℓ = k.val + j.val - ℓ := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm, show k.val + j.val - ℓ + ℓ - k.val = j.val by omega, Nat.mod_eq_of_lt hj]
  right_inv j := by
    have hk := k.isLt; have hj := j.isLt; ext; dsimp; rw [Nat.add_mod_mod,
      show k.val + (j.val + ℓ - k.val) = j.val + ℓ by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma rotEquiv_cycNext {ℓ : ℕ} (k j : Fin ℓ) :
    cycNext (rotEquiv k j) = rotEquiv k (cycNext j) := by
  ext; simp [rotEquiv, val_cycNext, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma rotEquiv_last {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i₀ : Fin ℓ) :
    rotEquiv (cycNext i₀) ⟨ℓ - 1, by omega⟩ = i₀ := by
  have hi := i₀.isLt; ext; simp only [rotEquiv, val_cycNext, Equiv.coe_fn_mk]
  rw [Nat.mod_add_mod, show i₀.val + 1 + (ℓ - 1) = i₀.val + ℓ by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Rotated terminal-block existence around a `(4+)`-innerface: if `(G, ν, γ)` has a
`(4+)`-innerface, there exist a `(4+)`-innerface `f`, cyclic boundary enumeration
`v : Fin (faceSize f) → V`, and peripheral lobes `L : Fin (faceSize f) → Set V` such that every
edge `s(v i, v (cycNext i))` with `i.val < faceSize f - 1` lies in a terminal triangular block. -/
theorem exists_innerFace_consecutive_terminalTriangularBlocks [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (hex : ∃ f : InnerFace G ν γ, 4 ≤ faceSize f) :
    ∃ (f : InnerFace G ν γ) (v : Fin (faceSize f) → V) (L : Fin (faceSize f) → Set V),
      4 ≤ faceSize f ∧
      Injective v ∧ (∀ i, G.Adj (v i) (v (cycNext i))) ∧
      innerFaceEdges f = Set.range (fun i ↦ s(v i, v (cycNext i))) ∧
      (∀ i, v i ∈ L i ∧ v (cycNext i) ∈ L i) ∧
      (⋃ i, L i) = Set.univ ∧
      (∀ i, L i ∩ L (cycNext i) = {v (cycNext i)}) ∧
      (∀ i j, i ≠ j → j ≠ cycNext i → i ≠ cycNext j → L i ∩ L j = ∅) ∧
      (∀ i, 2 ≤ (L i).ncard ∧ (L i).ncard < Nat.card V) ∧
      (∑ i, (L i).ncard) = Nat.card V + faceSize f ∧
      (∀ ⦃x y : V⦄, G.Adj x y → ∃! i, x ∈ L i ∧ y ∈ L i) ∧
      (∑ i, (G.induce (L i)).edgeSet.ncard) = G.edgeSet.ncard ∧
      (∀ i, ∀ e ∈ innerFaceEdges f,
        (∃ x ∈ L i, ∃ y ∈ L i, e = s(x, y)) ↔ e = s(v i, v (cycNext i))) ∧
      ∀ (i : Fin (faceSize f)) (hadj : G.Adj (v i) (v (cycNext i))),
        i.val < faceSize f - 1 →
        IsTerminalTriangularBlock G ν γ
          (triangularBlockOfEdge hO.isOuterplanar (G.mem_edgeSet.mpr hadj)) := by
  classical
  obtain ⟨f, hf, hbad⟩ := exists_innerFace_terminalTriangularBlocks hO hex
  set ℓ := faceSize f; set v₀ := innerFaceCycleVert hO f; set L₀ := innerFaceLobe hO f
  obtain ⟨hv_inj, hv_adj, hv_edges, _, _, h_ends, _, h_cov, h_inter_next, h_inter_disj,
    h_bounds, h_sum_V, h_edge_unique, h_sum_E, h_face_edge⟩ := innerFaceLobe_spec hO f
  let bad : Set (Fin ℓ) := {i : Fin ℓ | ¬ IsTerminalTriangularBlock G ν γ
    (triangularBlockOfEdge hO.isOuterplanar (G.mem_edgeSet.mpr (hv_adj i)))}
  have hbad_sub : bad.Subsingleton := (Set.ncard_le_one (Set.toFinite bad)).mp hbad
  let i₀ : Fin ℓ := if hne : bad.Nonempty then hne.some else ⟨0, by omega⟩
  have hi₀_uniq : ∀ j ∈ bad, j = i₀ := fun j hj ↦ by
    dsimp [i₀]; split_ifs with hne <;> [exact hbad_sub hj hne.some_mem; exact (hne ⟨j, hj⟩).elim]
  let rot : Fin ℓ ≃ Fin ℓ := rotEquiv (cycNext i₀)
  have hrot_next : ∀ j : Fin ℓ, cycNext (rot j) = rot (cycNext j) := rotEquiv_cycNext _
  have hrot_last : rot ⟨ℓ - 1, by omega⟩ = i₀ := rotEquiv_last (by omega) i₀
  refine ⟨f, v₀ ∘ rot, L₀ ∘ rot, hf, hv_inj.comp rot.injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro i; dsimp; rw [← hrot_next]; exact hv_adj (rot i)
  · rw [hv_edges]; ext e; simp only [mem_range, Function.comp_apply]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨rot.symm k, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨rot i, ?_⟩⟩
    · rw [← hrot_next, Equiv.apply_symm_apply]; exact hk
    · rw [← hrot_next] at hi; exact hi
  · intro i; dsimp; rw [← hrot_next]; exact h_ends (rot i)
  · rw [← h_cov]; ext x; simp only [mem_iUnion, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨rot i, hi⟩, fun ⟨k, hk⟩ ↦ ⟨rot.symm k, by simpa using hk⟩⟩
  · intro i; dsimp; rw [← hrot_next]; exact h_inter_next (rot i)
  · intro i j hij hjni hinj
    exact h_inter_disj (rot i) (rot j) (rot.injective.ne hij)
      (hrot_next i ▸ rot.injective.ne hjni) (hrot_next j ▸ rot.injective.ne hinj)
  · intro i; exact h_bounds (rot i)
  · simpa [Function.comp_apply] using (Equiv.sum_comp rot fun k ↦ (L₀ k).ncard).trans h_sum_V
  · intro x y hxy; obtain ⟨k, hk, huniq⟩ := h_edge_unique hxy
    exact ⟨rot.symm k, by simpa using hk, fun i hi ↦ rot.eq_symm_apply.mpr (huniq (rot i) hi)⟩
  · simpa [Function.comp_apply] using
      (Equiv.sum_comp rot fun k ↦ (G.induce (L₀ k)).edgeSet.ncard).trans h_sum_E
  · intro i e he; dsimp; rw [← hrot_next]; exact h_face_edge (rot i) e he
  · intro i hadj hi_lt
    have hrot_ne : rot i ≠ i₀ := fun h ↦ by
      have := congrArg Fin.val (rot.injective (h.trans hrot_last.symm)); dsimp at this; omega
    refine (show ∀ {e : Sym2 V} (he : e ∈ G.edgeSet),
      s(v₀ (rot i), v₀ (cycNext (rot i))) = e → IsTerminalTriangularBlock G ν γ
        (triangularBlockOfEdge hO.isOuterplanar he) from ?_) _ (by simp [hrot_next])
    rintro _ _ rfl; exact by_contra fun hnot ↦ hrot_ne (hi₀_uniq (rot i) hnot)

end LobeContainmentAndTerminalBlocks

end Papers.arxiv_2310_00557
