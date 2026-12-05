module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Bérczi-Kovács, András Frank, "A
   network flow approach to a common generalization of Clar and Fries numbers",
   arXiv:2307.03285, https://arxiv.org/abs/2307.03285, DOI:
   https://doi.org/10.1016/j.disc.2024.114145. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03285.MinMax

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Primal Cut Min-Max Formula for the Clar Number

This module formalizes under standard Lean axioms the primal cut min-max consequence for the
Clar number of a perfectly matchable 2-connected plane bipartite graph $G = (S, T; E)$ in
E. Bérczi-Kovács and A. Frank, *A network flow approach to a common generalization of Clar and
Fries numbers* (`arXiv:2307.03285`).

Given a reference perfect matching $M$ of $G$, the value of a primal vertex cut $[Z, \overline{Z}]$
is the in-degree $\varrho_{\overrightarrow{G}_M}(Z)$ (`inDegreeSet (G.primalHom M) Z`) in the
primal matching orientation $\overrightarrow{G}_M$. We prove that this cut value is independent of
the choice of perfect matching $M$, establish weak duality against clockwise-aligned Clar-sets,
convert dual one-way circuits of $\overleftrightarrow{D_M}$ into primal cut families via planar
`1`-cochain coboundary exactness, refine arbitrary primal cuts into minimal primal cuts (bonds)
preserving both covered faces and total cut value, and establish the `IsLeast` min-max formulas
for `G.clarNumberWithin U` and `G.clarNumber` over both arbitrary and minimal primal cut covers,
together with concrete verification on `dominoPlaneGraph`.

## Main declarations

* `Papers.arxiv_2307_03285.PlaneBipartiteGraph.toSimpleGraph`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.underlyingSimpleGraph_primalHom_eq`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.connected_toSimpleGraph`: underlying undirected
  simple graph of $G$, independence from $M$, and connectedness.
* `Papers.arxiv_2307_03285.PlaneBipartiteGraph.cutEdges`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.CutIntersectsFace`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.cutIntersectsFace_iff`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.IsMinimalPrimalCut`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isMinimalPrimalCut_iff_induce_connected`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.isMinimalPrimalCut_iff_minimal_cutEdges`: primal
  edge cuts, face intersection characterization, and minimal primal cuts (bonds).
* `Papers.arxiv_2307_03285.PlaneBipartiteGraph.primalCutFamilyValue`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.IsPrimalCutCover`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.IsMinimalPrimalCutCover`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.inDegreeSet_primalHom_eq_of_isPerfectMatching`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.exists_minimalPrimalCut_decomposition`: cut-family
  value, covering predicates, perfect-matching invariance, and signed bond decomposition.
* `Papers.arxiv_2307_03285.PlaneBipartiteGraph.clarNumberWithin_eq_min_primalCutCover`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.clarNumberWithin_eq_min_minimalPrimalCutCover`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.clarNumber_eq_min_primalCutCover`,
  `Papers.arxiv_2307_03285.PlaneBipartiteGraph.clarNumber_eq_min_minimalPrimalCutCover`,
  `Papers.arxiv_2307_03285.dominoPlaneGraph_clarNumber_primalCut`: primal cut min-max formulas
  for `clarNumberWithin` and `clarNumber`, and benchmark verification on `dominoPlaneGraph`.

## Source correspondence

* Section 5.4, Remark 5.6 (`main.tex`, lines 1696–1706):
  `PlaneBipartiteGraph.clarNumber_eq_min_primalCutCover`,
  `PlaneBipartiteGraph.clarNumber_eq_min_minimalPrimalCutCover`,
  `PlaneBipartiteGraph.clarNumberWithin_eq_min_primalCutCover`,
  `PlaneBipartiteGraph.clarNumberWithin_eq_min_minimalPrimalCutCover`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_03285

open Finset
universe u

namespace PlaneBipartiteGraph

/-! ### 1. Underlying Simple Graph, Primal Cuts, Minimal Cuts, and Face Intersection -/

/-- Underlying undirected simple graph of the ribbon map `G.map` on `G.map.Vertex`. -/
def toSimpleGraph (G : PlaneBipartiteGraph.{u}) : SimpleGraph G.map.Vertex where
  Adj u v := ∃ d : G.map.D, G.map.vertexOf d = u ∧ G.map.vertexOf (G.map.edgeRev d) = v
  symm := ⟨fun _ _ ⟨d, hu, hv⟩ ↦
    ⟨G.map.edgeRev d, hv, (congrArg G.map.vertexOf (G.map.edgeRev_apply_apply d)).trans hu⟩⟩
  loopless := ⟨fun _ ⟨d, hu, hv⟩ ↦ G.vertexOf_edgeRev_ne d (hv.trans hu.symm)⟩

/-- Adjacency characterization in `G.toSimpleGraph`. -/
@[simp, grind =] theorem toSimpleGraph_adj (G : PlaneBipartiteGraph.{u}) (u v : G.map.Vertex) :
    G.toSimpleGraph.Adj u v ↔
      ∃ d : G.map.D, G.map.vertexOf d = u ∧ G.map.vertexOf (G.map.edgeRev d) = v := Iff.rfl

/-- The underlying undirected simple graph of `G.primalHom M` equals `G.toSimpleGraph`, independent
of the edge subset `M`. -/
theorem underlyingSimpleGraph_primalHom_eq (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    underlyingSimpleGraph (G.primalHom M) = G.toSimpleGraph := by
  ext u v
  rw [underlyingSimpleGraph_adj, G.toSimpleGraph_adj]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨d, hu, hv⟩ ↦ ⟨fun huv ↦ G.vertexOf_edgeRev_ne d
      (hv.trans (huv ▸ hu).symm), ?_⟩⟩
  · rcases h with ⟨⟨d, _, hu, hv⟩⟩ | ⟨⟨d, _, hv, hu⟩⟩
    · exact ⟨d, hu, hv⟩
    · exact ⟨G.map.edgeRev d, hu, (congrArg G.map.vertexOf (G.map.edgeRev_apply_apply d)).trans hv⟩
  · cases hp : G.isPrimalArc M d
    · refine .inr ⟨⟨G.map.edgeRev d, by rw [G.isPrimalArc_edgeRev, hp]; rfl, hv, ?_⟩⟩
      exact (congrArg G.map.vertexOf (G.map.edgeRev_apply_apply d)).trans hu
    · exact .inl ⟨⟨d, hp, hu, hv⟩⟩

/-- The underlying simple graph `G.toSimpleGraph` of a `PlaneBipartiteGraph` is connected. -/
theorem connected_toSimpleGraph (G : PlaneBipartiteGraph.{u}) : G.toSimpleGraph.Connected := by
  obtain ⟨⟨d₀⟩, hpre⟩ := G.map.isConnected_iff.mp G.isConnected
  let H : Subgroup (Equiv.Perm G.map.D) :=
    { carrier := {τ | ∀ d : G.map.D,
        G.toSimpleGraph.Reachable (G.map.vertexOf d) (G.map.vertexOf (τ d))}
      one_mem' := fun _ ↦ .refl _
      mul_mem' := fun h₁ h₂ d ↦ (h₂ d).trans (h₁ _)
      inv_mem' := fun {τ} h d ↦ by
        have hd := (h (τ⁻¹ d)).symm
        rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hd }
  have hle : G.map.monodromyGroup ≤ H := by
    rw [G.map.monodromyGroup_def, Subgroup.closure_le]
    intro ρ hρ d
    rcases hρ with rfl | rfl
    · rw [G.map.vertexOf_rot]
    · exact SimpleGraph.Adj.reachable ⟨d, rfl, rfl⟩
  have : Nonempty G.map.Vertex := ⟨G.map.vertexOf d₀⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := G.map.vertexOf_surjective u
  obtain ⟨x₂, rfl⟩ := G.map.vertexOf_surjective v
  obtain ⟨g, hg⟩ := hpre.exists_smul_eq x₁ x₂
  have hg' : (g : Equiv.Perm G.map.D) x₁ = x₂ := hg
  rw [← hg']
  exact hle g.2 x₁

/-- For every edge subset `M`, the primal digraph `G.primalHom M` is weakly connected. -/
theorem isWeaklyConnected_primalHom (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    IsWeaklyConnected (G.primalHom M) := by
  rw [isWeaklyConnected_iff, G.underlyingSimpleGraph_primalHom_eq]
  exact G.connected_toSimpleGraph

/-- Finite set of unoriented edges of `G.map` crossing the vertex cut $[Z, \overline{Z}]$. -/
def cutEdges (G : PlaneBipartiteGraph.{u}) (Z : Finset G.map.Vertex) : Finset G.map.Edge :=
  (univ.filter fun d : G.map.D ↦
    G.map.vertexOf d ∈ Z ∧ G.map.vertexOf (G.map.edgeRev d) ∉ Z).image G.map.edgeOf

/-- Definitional expansion of `cutEdges`. -/
theorem cutEdges_def (G : PlaneBipartiteGraph.{u}) (Z : Finset G.map.Vertex) :
    G.cutEdges Z = (univ.filter fun d : G.map.D ↦
      G.map.vertexOf d ∈ Z ∧ G.map.vertexOf (G.map.edgeRev d) ∉ Z).image G.map.edgeOf := rfl

/-- Membership characterization for `G.cutEdges Z`. -/
@[simp, grind =] theorem mem_cutEdges (G : PlaneBipartiteGraph.{u}) {Z : Finset G.map.Vertex}
    {e : G.map.Edge} :
    e ∈ G.cutEdges Z ↔ ∃ d : G.map.D, G.map.edgeOf d = e ∧
      G.map.vertexOf d ∈ Z ∧ G.map.vertexOf (G.map.edgeRev d) ∉ Z := by
  simp only [cutEdges_def, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨d, ⟨hu, hv⟩, he⟩ ↦ ⟨d, he, hu, hv⟩, fun ⟨d, he, hu, hv⟩ ↦ ⟨d, ⟨hu, hv⟩, he⟩⟩

/-- Dart-endpoint characterization of `G.map.edgeOf d ∈ G.cutEdges Z`. -/
theorem edgeOf_mem_cutEdges_iff (G : PlaneBipartiteGraph.{u}) {Z : Finset G.map.Vertex}
    {d : G.map.D} :
    G.map.edgeOf d ∈ G.cutEdges Z ↔
      (G.map.vertexOf d ∈ Z ∧ G.map.vertexOf (G.map.edgeRev d) ∉ Z) ∨
      (G.map.vertexOf d ∉ Z ∧ G.map.vertexOf (G.map.edgeRev d) ∈ Z) := by
  rw [G.mem_cutEdges]
  refine ⟨fun ⟨d', hed, hu, hv⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases G.map.edgeOf_eq_edgeOf_iff.mp hed with rfl | rfl
    · exact .inl ⟨hu, hv⟩
    · rw [G.map.edgeRev_apply_apply] at hv
      exact .inr ⟨hv, hu⟩
  · rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨d, rfl, hu, hv⟩
    · refine ⟨G.map.edgeRev d, G.map.edgeOf_edgeRev d, hv, ?_⟩
      rwa [G.map.edgeRev_apply_apply]

/-- Complement symmetry of `G.cutEdges`. -/
@[simp, grind =] theorem cutEdges_compl (G : PlaneBipartiteGraph.{u}) (Z : Finset G.map.Vertex) :
    G.cutEdges Zᶜ = G.cutEdges Z := by
  ext e
  obtain ⟨d, rfl⟩ := G.map.edgeOf_surjective e
  simp only [G.edgeOf_mem_cutEdges_iff, mem_compl, not_not, or_comm]

/-- The empty vertex set determines the empty edge cut. -/
@[simp, grind =] theorem cutEdges_empty (G : PlaneBipartiteGraph.{u}) : G.cutEdges ∅ = ∅ := by
  ext e; simp

/-- The full vertex set determines the empty edge cut. -/
@[simp, grind =] theorem cutEdges_univ (G : PlaneBipartiteGraph.{u}) : G.cutEdges univ = ∅ := by
  rw [← compl_empty, G.cutEdges_compl, G.cutEdges_empty]

/-- Unordered endpoint pair in `Sym2 G.map.Vertex` of an edge `e : G.map.Edge`. -/
private def edgeSym2 (G : PlaneBipartiteGraph.{u}) : G.map.Edge → Sym2 G.map.Vertex :=
  Quotient.lift (fun d ↦ s(G.map.vertexOf d, G.map.vertexOf (G.map.edgeRev d))) fun a b hab ↦ by
    rcases (G.map.involutive_edgeRev.sameCycle_iff a b).mp hab with rfl | rfl
    · rfl
    · rw [G.map.edgeRev_apply_apply, Sym2.eq_swap]

private theorem mem_cutEdges_iff_edgeSym2_mem_graphCut (G : PlaneBipartiteGraph.{u})
    (Z : Finset G.map.Vertex) (e : G.map.Edge) :
    e ∈ G.cutEdges Z ↔ G.edgeSym2 e ∈ graphCut G.toSimpleGraph (Z : Set G.map.Vertex) := by
  obtain ⟨d, rfl⟩ := G.map.edgeOf_surjective e
  change G.map.edgeOf d ∈ G.cutEdges Z ↔
    s(G.map.vertexOf d, G.map.vertexOf (G.map.edgeRev d)) ∈
      graphCut G.toSimpleGraph (Z : Set G.map.Vertex)
  rw [G.edgeOf_mem_cutEdges_iff, mem_graphCut_iff]
  simp only [mem_coe]
  exact ⟨fun h ↦ ⟨⟨d, rfl, rfl⟩, h⟩, And.right⟩

private theorem cutEdges_nonempty_iff_graphCut (G : PlaneBipartiteGraph.{u})
    (Z : Finset G.map.Vertex) :
    (G.cutEdges Z).Nonempty ↔
      (graphCut G.toSimpleGraph (Z : Set G.map.Vertex)).Nonempty := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨G.edgeSym2 e,
      (G.mem_cutEdges_iff_edgeSym2_mem_graphCut Z e).mp he⟩,
    fun ⟨p, hp⟩ ↦ ?_⟩
  induction p using Sym2.ind with | _ u v =>
    obtain ⟨⟨d, rfl, rfl⟩, hside⟩ := mem_graphCut_iff.mp hp
    exact ⟨G.map.edgeOf d, (G.mem_cutEdges_iff_edgeSym2_mem_graphCut Z _).mpr
      (mem_graphCut_iff.mpr ⟨⟨d, rfl, rfl⟩, hside⟩)⟩

private theorem cutEdges_subset_iff_graphCut_subset (G : PlaneBipartiteGraph.{u})
    (W Z : Finset G.map.Vertex) :
    G.cutEdges W ⊆ G.cutEdges Z ↔
      graphCut G.toSimpleGraph (W : Set G.map.Vertex) ⊆
        graphCut G.toSimpleGraph (Z : Set G.map.Vertex) := by
  refine ⟨fun hsub p hp ↦ ?_, fun hsub e he ↦
    (G.mem_cutEdges_iff_edgeSym2_mem_graphCut Z e).mpr
      (hsub ((G.mem_cutEdges_iff_edgeSym2_mem_graphCut W e).mp he))⟩
  induction p using Sym2.ind with | _ u v =>
    obtain ⟨⟨d, rfl, rfl⟩, hside⟩ := mem_graphCut_iff.mp hp
    have heW : G.map.edgeOf d ∈ G.cutEdges W :=
      (G.mem_cutEdges_iff_edgeSym2_mem_graphCut W _).mpr
        (mem_graphCut_iff.mpr ⟨⟨d, rfl, rfl⟩, hside⟩)
    exact (G.mem_cutEdges_iff_edgeSym2_mem_graphCut Z _).mp (hsub heW)

/-- A primal cut $[Z, \overline{Z}]$ *intersects* a face `F` when at least one boundary edge of `F`
belongs to `G.cutEdges Z`. -/
def CutIntersectsFace (G : PlaneBipartiteGraph.{u}) (Z : Finset G.map.Vertex)
    (F : G.map.Face) : Prop :=
  (G.cutEdges Z ∩ G.faceEdges F).Nonempty

/-- Definitional expansion of `CutIntersectsFace`. -/
theorem cutIntersectsFace_def (G : PlaneBipartiteGraph.{u}) (Z : Finset G.map.Vertex)
    (F : G.map.Face) :
    G.CutIntersectsFace Z F = (G.cutEdges Z ∩ G.faceEdges F).Nonempty := rfl

/-- Computable decidability of `CutIntersectsFace`. -/
instance instDecidableRelCutIntersectsFace (G : PlaneBipartiteGraph.{u}) :
    DecidableRel G.CutIntersectsFace :=
  fun Z F ↦ inferInstanceAs (Decidable (G.cutEdges Z ∩ G.faceEdges F).Nonempty)

private theorem exists_boundary_dart_leaving (G : PlaneBipartiteGraph.{u})
    {Z : Finset G.map.Vertex} {F : G.map.Face}
    (hin : (G.faceVertices F ∩ Z).Nonempty) (hout : (G.faceVertices F \ Z).Nonempty) :
    ∃ d : G.map.D, G.map.faceOf d = F ∧
      G.map.vertexOf d ∈ Z ∧ G.map.vertexOf (G.map.edgeRev d) ∉ Z := by
  obtain ⟨u, hu⟩ := hin
  obtain ⟨v, hv⟩ := hout
  obtain ⟨huF, huZ⟩ := mem_inter.mp hu
  obtain ⟨hvF, hvZ⟩ := mem_sdiff.mp hv
  obtain ⟨d₁, hd₁F, rfl⟩ := G.mem_faceVertices.mp huF
  obtain ⟨d₂, hd₂F, rfl⟩ := G.mem_faceVertices.mp hvF
  have hsc : G.map.facePerm.SameCycle d₁ d₂ :=
    G.map.faceOf_eq_faceOf_iff.mp (hd₁F.trans hd₂F.symm)
  obtain ⟨n, _, hn⟩ := hsc.exists_pos_pow_eq_of_mem_periodicPts
    (G.map.facePerm.injective.mem_periodicPts d₁)
  rw [← hn] at hvZ
  have hstep : ∀ k : ℕ, G.map.vertexOf ((G.map.facePerm ^ k) d₁) ∉ Z →
      ∃ j < k, G.map.vertexOf ((G.map.facePerm ^ j) d₁) ∈ Z ∧
        G.map.vertexOf (G.map.facePerm ((G.map.facePerm ^ j) d₁)) ∉ Z := by
    intro k
    induction k with
    | zero => intro h0; exact absurd huZ h0
    | succ k ih =>
      intro hk1
      by_cases hk : G.map.vertexOf ((G.map.facePerm ^ k) d₁) ∈ Z
      · refine ⟨k, Nat.lt_succ_self k, hk, ?_⟩
        rwa [show G.map.facePerm ((G.map.facePerm ^ k) d₁) = (G.map.facePerm ^ (k + 1)) d₁ by
          rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, Function.iterate_succ_apply']]
      · obtain ⟨j, hjk, hj1, hj2⟩ := ih hk
        exact ⟨j, Nat.lt_succ_of_lt hjk, hj1, hj2⟩
  obtain ⟨j, _, hj_in, hj_out⟩ := hstep n hvZ
  refine ⟨(G.map.facePerm ^ j) d₁, ?_, hj_in, ?_⟩
  · exact (G.map.faceOf_eq_faceOf_iff.mpr (Equiv.Perm.SameCycle.symm ⟨(j : ℤ), by simp⟩)).trans hd₁F
  · rwa [← vertexOf_facePerm]

/-- Vertex-separation characterization: a cut $[Z, \overline{Z}]$ intersects a face `F` if and only
if `F` has boundary vertices both inside `Z` and outside `Z`. -/
@[simp, grind =] theorem cutIntersectsFace_iff (G : PlaneBipartiteGraph.{u})
    {Z : Finset G.map.Vertex} {F : G.map.Face} :
    G.CutIntersectsFace Z F ↔
      (G.faceVertices F ∩ Z).Nonempty ∧ (G.faceVertices F \ Z).Nonempty := by
  rw [G.cutIntersectsFace_def]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨hin, hout⟩ ↦ ?_⟩
  · obtain ⟨he_cut, he_face⟩ := mem_inter.mp he
    obtain ⟨d, rfl, huZ, hvZ⟩ := G.mem_cutEdges.mp he_cut
    have hsub := G.subset_faceVertices_of_mem_faceEdges he_face
    rw [G.incidentVertices_edgeOf] at hsub
    have huF : G.map.vertexOf d ∈ G.faceVertices F := hsub (mem_insert_self _ _)
    have hvF : G.map.vertexOf (G.map.edgeRev d) ∈ G.faceVertices F :=
      hsub (mem_insert_of_mem (mem_singleton_self _))
    exact ⟨⟨_, mem_inter.mpr ⟨huF, huZ⟩⟩, ⟨_, mem_sdiff.mpr ⟨hvF, hvZ⟩⟩⟩
  · obtain ⟨d, hdF, huZ, hvZ⟩ := G.exists_boundary_dart_leaving hin hout
    exact ⟨G.map.edgeOf d, mem_inter.mpr
      ⟨G.mem_cutEdges.mpr ⟨d, rfl, huZ, hvZ⟩, G.mem_faceEdges.mpr ⟨d, hdF, rfl⟩⟩⟩

/-- `Z` is a *minimal primal cut* (*bond*) of `G` if the undirected cut induced by `Z` on
`G.toSimpleGraph` is an inclusionwise minimal nonempty cut. -/
def IsMinimalPrimalCut (G : PlaneBipartiteGraph.{u}) (Z : Finset G.map.Vertex) : Prop :=
  IsMinimalGraphCut G.toSimpleGraph (graphCut G.toSimpleGraph (Z : Set G.map.Vertex))

/-- Definitional expansion of `IsMinimalPrimalCut`. -/
theorem isMinimalPrimalCut_def (G : PlaneBipartiteGraph.{u}) (Z : Finset G.map.Vertex) :
    G.IsMinimalPrimalCut Z =
      IsMinimalGraphCut G.toSimpleGraph (graphCut G.toSimpleGraph (Z : Set G.map.Vertex)) := rfl

/-- Definitional equivalence for `IsMinimalPrimalCut`. -/
@[simp, grind =] theorem isMinimalPrimalCut_iff (G : PlaneBipartiteGraph.{u})
    {Z : Finset G.map.Vertex} :
    G.IsMinimalPrimalCut Z ↔
      IsMinimalGraphCut G.toSimpleGraph (graphCut G.toSimpleGraph (Z : Set G.map.Vertex)) :=
  Iff.rfl

/-- Induced-connectivity characterization of `IsMinimalPrimalCut`: `Z` defines a minimal primal cut
iff `Z` and `Zᶜ` are nonempty and induce connected subgraphs of `G.toSimpleGraph`. -/
theorem isMinimalPrimalCut_iff_induce_connected (G : PlaneBipartiteGraph.{u})
    {Z : Finset G.map.Vertex} :
    G.IsMinimalPrimalCut Z ↔ Z.Nonempty ∧ Zᶜ.Nonempty ∧
      (G.toSimpleGraph.induce (Z : Set G.map.Vertex)).Connected ∧
      (G.toSimpleGraph.induce ((Zᶜ : Finset G.map.Vertex) : Set G.map.Vertex)).Connected := by
  rw [G.isMinimalPrimalCut_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨hZ, hZc, hcZ, hcZc⟩ ↦ ?_⟩
  · have hne_cut : (graphCut G.toSimpleGraph (Z : Set G.map.Vertex)).Nonempty := hmin.1.1
    have hZ : Z.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, coe_empty, graphCut_empty] at hne_cut
      exact Set.not_nonempty_empty hne_cut
    have hZc : Zᶜ.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hZuniv : Z = univ := by
        ext v; simp only [mem_univ, iff_true]
        by_contra hv; exact (eq_empty_iff_forall_notMem.mp hempty v) (mem_compl.mpr hv)
      rw [hZuniv, coe_univ, graphCut_univ] at hne_cut
      exact Set.not_nonempty_empty hne_cut
    have hZ_set : (Z : Set G.map.Vertex).Nonempty := coe_nonempty.mpr hZ
    have hZc_set : (Z : Set G.map.Vertex)ᶜ.Nonempty := by
      rw [← coe_compl]; exact coe_nonempty.mpr hZc
    obtain ⟨hc1, hc2⟩ :=
      (isMinimalGraphCut_iff_induce_connected G.connected_toSimpleGraph hZ_set hZc_set).mp hmin
    rw [coe_compl]
    exact ⟨hZ, hZc, hc1, hc2⟩
  · have hZ_set : (Z : Set G.map.Vertex).Nonempty := coe_nonempty.mpr hZ
    have hZc_set : (Z : Set G.map.Vertex)ᶜ.Nonempty := by
      rw [← coe_compl]; exact coe_nonempty.mpr hZc
    rw [coe_compl] at hcZc
    exact (isMinimalGraphCut_iff_induce_connected G.connected_toSimpleGraph hZ_set hZc_set).mpr
      ⟨hcZ, hcZc⟩

/-- Edge-cut inclusion-minimality characterization: `G.IsMinimalPrimalCut Z` holds iff
`G.cutEdges Z` is minimal among nonempty edge cuts `G.cutEdges W` of `G.map`. -/
theorem isMinimalPrimalCut_iff_minimal_cutEdges (G : PlaneBipartiteGraph.{u})
    {Z : Finset G.map.Vertex} :
    G.IsMinimalPrimalCut Z ↔
      Minimal (fun E : Finset G.map.Edge ↦ E.Nonempty ∧ ∃ W : Finset G.map.Vertex, E = G.cutEdges W)
        (G.cutEdges Z) := by
  rw [G.isMinimalPrimalCut_iff]
  change Minimal (fun D ↦ D.Nonempty ∧ ∃ S : Set G.map.Vertex, D = graphCut G.toSimpleGraph S)
      (graphCut G.toSimpleGraph (Z : Set G.map.Vertex)) ↔ _
  refine ⟨fun hmin ↦ ⟨⟨(G.cutEdges_nonempty_iff_graphCut Z).mpr hmin.1.1, Z, rfl⟩, ?_⟩,
    fun hmin ↦
      ⟨⟨(G.cutEdges_nonempty_iff_graphCut Z).mp hmin.1.1, (Z : Set G.map.Vertex), rfl⟩, ?_⟩⟩
  · rintro E ⟨hE_ne, W, rfl⟩ hsub
    exact (G.cutEdges_subset_iff_graphCut_subset Z W).mpr
      (hmin.2 ⟨(G.cutEdges_nonempty_iff_graphCut W).mp hE_ne, (W : Set G.map.Vertex), rfl⟩
        ((G.cutEdges_subset_iff_graphCut_subset W Z).mp hsub))
  · rintro D ⟨hD_ne, S, rfl⟩ hsub
    classical
    let W : Finset G.map.Vertex := S.toFinset
    have hWS : (W : Set G.map.Vertex) = S := Set.coe_toFinset S
    rw [← hWS] at hD_ne hsub ⊢
    exact (G.cutEdges_subset_iff_graphCut_subset Z W).mp
      (hmin.2 ⟨(G.cutEdges_nonempty_iff_graphCut W).mpr hD_ne, W, rfl⟩
        ((G.cutEdges_subset_iff_graphCut_subset W Z).mpr hsub))

/-- Total value $\sum_{Z \in \mathcal{F}} \varrho_{\overrightarrow{G}_M}(Z)$ of a finite family
(allowing repeated cuts) of primal cuts in $\overrightarrow{G}_M$. -/
def primalCutFamilyValue (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (fam : List (Finset G.map.Vertex)) : ℕ :=
  (fam.map (inDegreeSet (G.primalHom M))).sum

/-- Definitional expansion of `primalCutFamilyValue`. -/
theorem primalCutFamilyValue_def (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (fam : List (Finset G.map.Vertex)) :
    G.primalCutFamilyValue M fam = (fam.map (inDegreeSet (G.primalHom M))).sum := rfl

/-- The empty primal cut family has total value `0`. -/
@[simp, grind =] theorem primalCutFamilyValue_nil (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) :
    G.primalCutFamilyValue M [] = 0 := rfl

/-- Cons identity for `primalCutFamilyValue`. -/
@[simp, grind =] theorem primalCutFamilyValue_cons (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) (Z : Finset G.map.Vertex) (fam : List (Finset G.map.Vertex)) :
    G.primalCutFamilyValue M (Z :: fam) =
      inDegreeSet (G.primalHom M) Z + G.primalCutFamilyValue M fam := rfl

/-- Append additivity for `primalCutFamilyValue`. -/
@[simp, grind =] theorem primalCutFamilyValue_append (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) (fam₁ fam₂ : List (Finset G.map.Vertex)) :
    G.primalCutFamilyValue M (fam₁ ++ fam₂) =
      G.primalCutFamilyValue M fam₁ + G.primalCutFamilyValue M fam₂ := by
  simp [primalCutFamilyValue_def]

/-- `fam` is a *primal cut cover* of `U` when every face `F ∈ U` is intersected by at least one cut
`Z ∈ fam`. -/
def IsPrimalCutCover (G : PlaneBipartiteGraph.{u}) (U : Finset G.map.Face)
    (fam : List (Finset G.map.Vertex)) : Prop :=
  ∀ F ∈ U, ∃ Z ∈ fam, G.CutIntersectsFace Z F

/-- Definitional expansion of `IsPrimalCutCover`. -/
theorem isPrimalCutCover_def (G : PlaneBipartiteGraph.{u}) (U : Finset G.map.Face)
    (fam : List (Finset G.map.Vertex)) :
    G.IsPrimalCutCover U fam = ∀ F ∈ U, ∃ Z ∈ fam, G.CutIntersectsFace Z F := rfl

/-- Definitional equivalence for `IsPrimalCutCover`. -/
@[simp, grind =] theorem isPrimalCutCover_iff (G : PlaneBipartiteGraph.{u})
    {U : Finset G.map.Face} {fam : List (Finset G.map.Vertex)} :
    G.IsPrimalCutCover U fam ↔ ∀ F ∈ U, ∃ Z ∈ fam, G.CutIntersectsFace Z F := Iff.rfl

/-- `fam` is a *minimal primal cut cover* of `U` when every member of `fam` is a minimal primal cut
and `fam` covers `U`. -/
def IsMinimalPrimalCutCover (G : PlaneBipartiteGraph.{u}) (U : Finset G.map.Face)
    (fam : List (Finset G.map.Vertex)) : Prop :=
  (∀ Z ∈ fam, G.IsMinimalPrimalCut Z) ∧ G.IsPrimalCutCover U fam

/-- Definitional expansion of `IsMinimalPrimalCutCover`. -/
theorem isMinimalPrimalCutCover_def (G : PlaneBipartiteGraph.{u}) (U : Finset G.map.Face)
    (fam : List (Finset G.map.Vertex)) :
    G.IsMinimalPrimalCutCover U fam =
      ((∀ Z ∈ fam, G.IsMinimalPrimalCut Z) ∧ G.IsPrimalCutCover U fam) := rfl

/-- Definitional equivalence for `IsMinimalPrimalCutCover`. -/
@[simp, grind =] theorem isMinimalPrimalCutCover_iff (G : PlaneBipartiteGraph.{u})
    {U : Finset G.map.Face} {fam : List (Finset G.map.Vertex)} :
    G.IsMinimalPrimalCutCover U fam ↔
      (∀ Z ∈ fam, G.IsMinimalPrimalCut Z) ∧ G.IsPrimalCutCover U fam := Iff.rfl

/-! ### 2. Perfect-Matching Invariance of Cut Values and Weak Duality -/

/-- For every edge subset `M` and vertex set `Z`, the sum of `inDegreeSet` and `outDegreeSet` of `Z`
in `G.primalHom M` equals `#(G.cutEdges Z)`. -/
theorem inDegreeSet_add_outDegreeSet_primalHom_eq_card_cutEdges (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) (Z : Finset G.map.Vertex) :
    inDegreeSet (G.primalHom M) Z + outDegreeSet (G.primalHom M) Z = #(G.cutEdges Z) := by
  rw [← card_arcsEntering_eq_inDegreeSet, ← card_arcsLeaving_eq_outDegreeSet]
  have hdisj : Disjoint (arcsEntering (G.primalHom M) Z) (arcsLeaving (G.primalHom M) Z) :=
    disjoint_left.mpr fun a ha₁ ha₂ ↦
      ((mem_arcsEntering_iff _).mp ha₁).1 ((mem_arcsLeaving_iff _).mp ha₂).1
  rw [← card_union_of_disjoint hdisj]
  have himg : (arcsEntering (G.primalHom M) Z ∪ arcsLeaving (G.primalHom M) Z).image
      (G.arcPrimalHomEquivEdge M) = G.cutEdges Z := by
    ext e
    simp only [mem_image, mem_union, mem_arcsEntering_iff, mem_arcsLeaving_iff]
    refine ⟨fun ⟨a, hside, heq⟩ ↦ ?_, fun he ↦ ?_⟩
    · rcases a with ⟨u, v, d, hp, rfl, rfl⟩
      rw [← heq, G.arcPrimalHomEquivEdge_apply, G.edgeOf_mem_cutEdges_iff]
      exact hside.symm
    · let a := (G.arcPrimalHomEquivEdge M).symm e
      have ha_eq : G.map.edgeOf a.2.2.1 = e :=
        (G.arcPrimalHomEquivEdge_apply M a).symm.trans
          ((G.arcPrimalHomEquivEdge M).apply_symm_apply e)
      have ha_app : G.arcPrimalHomEquivEdge M a = e :=
        (G.arcPrimalHomEquivEdge M).apply_symm_apply e
      rw [← ha_eq, G.edgeOf_mem_cutEdges_iff] at he
      rcases a with ⟨u, v, d, hp, rfl, rfl⟩
      exact ⟨⟨_, _, d, hp, rfl, rfl⟩, he.symm, ha_app⟩
  rw [← himg, card_image_of_injective _ (G.arcPrimalHomEquivEdge M).injective]

private theorem int_inDegreeSet_sub_outDegreeSet_eq_sum (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) (Z : Finset G.map.Vertex) :
    (inDegreeSet (G.primalHom M) Z : ℤ) - (outDegreeSet (G.primalHom M) Z : ℤ) =
      ∑ v ∈ Z, ((inDegreeNode (G.primalHom M) v : ℤ) - (outDegreeNode (G.primalHom M) v : ℤ)) := by
  let z1 : TauCeti.Assignment (G.primalHom M) ℤ := 1
  have hex := (TauCeti.sum_excessAt_eq_arrowSum_sub z1 Z).symm
  have hin : TauCeti.arrowSum z1 Zᶜ Z = (inDegreeSet (G.primalHom M) Z : ℤ) := by
    rw [inDegreeSet_def, inWeight_def, TauCeti.arrowSum_def, TauCeti.arrowSum_def, Nat.cast_sum]
    exact sum_congr rfl fun _ _ ↦ by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun _ _ ↦ by rw [Nat.cast_sum]; rfl
  have hout : TauCeti.arrowSum z1 Z Zᶜ = (outDegreeSet (G.primalHom M) Z : ℤ) := by
    rw [outDegreeSet_def, outWeight_def, TauCeti.arrowSum_def, TauCeti.arrowSum_def, Nat.cast_sum]
    exact sum_congr rfl fun _ _ ↦ by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun _ _ ↦ by rw [Nat.cast_sum]; rfl
  have hv : ∀ v : G.map.Vertex, TauCeti.excessAt z1 v =
      (inDegreeNode (G.primalHom M) v : ℤ) - (outDegreeNode (G.primalHom M) v : ℤ) := fun v ↦ by
    rw [excessAt_eq_inWeightNode_sub_outWeightNode]
    congr 1
    · change ∑ u, ∑ e : G.primalHom M u v, (1 : ℤ) =
        ((∑ u, ∑ e : G.primalHom M u v, (1 : ℕ) : ℕ) : ℤ)
      simp
    · change ∑ u, ∑ e : G.primalHom M v u, (1 : ℤ) =
        ((∑ u, ∑ e : G.primalHom M v u, (1 : ℕ) : ℕ) : ℤ)
      simp
  rw [← hin, ← hout, hex]
  exact sum_congr rfl fun v _ ↦ hv v

/-- **Perfect-matching invariance of primal cut values.** For any two perfect matchings `M` and `M'`
of `G` and any vertex subset `Z`, $\varrho_{\overrightarrow{G}_{M'}}(Z) =
\varrho_{\overrightarrow{G}_M}(Z)$. -/
theorem inDegreeSet_primalHom_eq_of_isPerfectMatching {G : PlaneBipartiteGraph.{u}}
    {M M' : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (hM' : G.IsPerfectMatching M')
    (Z : Finset G.map.Vertex) :
    inDegreeSet (G.primalHom M') Z = inDegreeSet (G.primalHom M) Z := by
  have hsum_M := G.inDegreeSet_add_outDegreeSet_primalHom_eq_card_cutEdges M Z
  have hsum_M' := G.inDegreeSet_add_outDegreeSet_primalHom_eq_card_cutEdges M' Z
  have hdiff_eq : (inDegreeSet (G.primalHom M') Z : ℤ) - (outDegreeSet (G.primalHom M') Z : ℤ) =
      (inDegreeSet (G.primalHom M) Z : ℤ) - (outDegreeSet (G.primalHom M) Z : ℤ) := by
    rw [G.int_inDegreeSet_sub_outDegreeSet_eq_sum M' Z,
      G.int_inDegreeSet_sub_outDegreeSet_eq_sum M Z]
    refine sum_congr rfl fun v _ ↦ ?_
    have hin : inDegreeNode (G.primalHom M') v = inDegreeNode (G.primalHom M) v :=
      (hM'.inDegreeNode_primalHom_eq v).trans (hM.inDegreeNode_primalHom_eq v).symm
    have hdeg1 := G.inDegreeNode_add_outDegreeNode_primalHom M' v
    have hdeg2 := G.inDegreeNode_add_outDegreeNode_primalHom M v
    have hout : outDegreeNode (G.primalHom M') v = outDegreeNode (G.primalHom M) v := by omega
    rw [hin, hout]
  omega

/-- Total cut-family value is invariant under changing the reference perfect matching `M`. -/
theorem primalCutFamilyValue_eq_of_isPerfectMatching {G : PlaneBipartiteGraph.{u}}
    {M M' : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (hM' : G.IsPerfectMatching M')
    (fam : List (Finset G.map.Vertex)) :
    G.primalCutFamilyValue M' fam = G.primalCutFamilyValue M fam := by
  rw [G.primalCutFamilyValue_def, G.primalCutFamilyValue_def]
  exact congrArg List.sum (List.map_congr_left fun Z _ ↦
    G.inDegreeSet_primalHom_eq_of_isPerfectMatching hM hM' Z)

/-- A single primal cut `Z` intersects at most `inDegreeSet (G.primalHom M) Z` faces of any Clar-set
`C'`. -/
theorem card_filter_cutIntersectsFace_le_inDegreeSet {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) {C' : Finset G.map.Face}
    (hC' : G.IsClarSet C') (Z : Finset G.map.Vertex) :
    #(C'.filter (G.CutIntersectsFace Z)) ≤ inDegreeSet (G.primalHom M) Z := by
  obtain ⟨M', hM', hcw⟩ := hC'.exists_isPerfectMatching_forall_isClockwiseFace
  rw [← G.inDegreeSet_primalHom_eq_of_isPerfectMatching hM hM' Z,
    ← card_arcsEntering_eq_inDegreeSet]
  let rightFace : Arc (G.primalHom M') → G.map.Face :=
    fun a ↦ G.map.faceOf (G.map.edgeRev a.2.2.1)
  have hsub : C'.filter (G.CutIntersectsFace Z) ⊆
      (arcsEntering (G.primalHom M') Z).image rightFace := by
    intro F hF
    obtain ⟨hFC', hint⟩ := mem_filter.mp hF
    obtain ⟨hin, hout⟩ := (G.cutIntersectsFace_iff).mp hint
    obtain ⟨d, hdF, huZ, hvZ⟩ := G.exists_boundary_dart_leaving hin hout
    have hpr_false : G.isPrimalArc M' d = false :=
      G.isClockwiseFace_iff_isPrimalArc_eq_false.mp (hcw F hFC') d hdF
    have hpr_rev : G.isPrimalArc M' (G.map.edgeRev d) = true := by
      rw [G.isPrimalArc_edgeRev, hpr_false]; rfl
    let a : Arc (G.primalHom M') :=
      ⟨G.map.vertexOf (G.map.edgeRev d), G.map.vertexOf (G.map.edgeRev (G.map.edgeRev d)),
        ⟨G.map.edgeRev d, hpr_rev, rfl, rfl⟩⟩
    have ha_in : a ∈ arcsEntering (G.primalHom M') Z := by
      rw [mem_arcsEntering_iff]
      exact ⟨hvZ, by simpa only [a, G.map.edgeRev_apply_apply] using huZ⟩
    refine mem_image.mpr ⟨a, ha_in, ?_⟩
    dsimp only [rightFace, a]
    rwa [G.map.edgeRev_apply_apply]
  exact (card_le_card hsub).trans card_image_le

private theorem card_le_sum_map_card_filter {α β : Type*} (S : Finset α)
    (fam : List β) (R : β → α → Prop) [∀ b a, Decidable (R b a)]
    (hcov : ∀ x ∈ S, ∃ b ∈ fam, R b x) :
    #S ≤ (fam.map fun b ↦ #(S.filter (R b))).sum := by
  classical
  induction fam generalizing S with
  | nil =>
    have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨_, hb, _⟩ := hcov x hx; exact List.not_mem_nil hb
    simp [hS]
  | cons b bs ih =>
    have hsplit := card_filter_add_card_filter_not (s := S) (R b)
    let S' := S.filter fun x ↦ ¬ R b x
    have hcov' : ∀ x ∈ S', ∃ b' ∈ bs, R b' x := fun x hx ↦ by
      obtain ⟨hxS, hnot⟩ := mem_filter.mp hx
      obtain ⟨b', hb', hR⟩ := hcov x hxS
      exact ⟨b', (List.mem_cons.mp hb').resolve_left fun h ↦ hnot (h ▸ hR), hR⟩
    have hle_ih := ih S' hcov'
    have hmono : (bs.map fun b' ↦ #(S'.filter (R b'))).sum ≤
        (bs.map fun b' ↦ #(S.filter (R b'))).sum :=
      List.sum_le_sum fun b' _ ↦ card_le_card (filter_subset_filter _ (filter_subset _ _))
    rw [List.map_cons, List.sum_cons, ← hsplit]
    exact Nat.add_le_add_left (hle_ih.trans hmono) _

/-- Weak duality for Clar-sets: if `C' ⊆ U` is a Clar-set and `fam` is a primal cut cover of `U`,
then `#C' ≤ G.primalCutFamilyValue M fam`. -/
theorem card_le_primalCutFamilyValue_of_isClarSet {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) {U C' : Finset G.map.Face}
    (hsub : C' ⊆ U) (hC' : G.IsClarSet C') {fam : List (Finset G.map.Vertex)}
    (hfam : G.IsPrimalCutCover U fam) :
    #C' ≤ G.primalCutFamilyValue M fam := by
  have h1 := card_le_sum_map_card_filter C' fam G.CutIntersectsFace fun F hF ↦ hfam F (hsub hF)
  rw [G.primalCutFamilyValue_def]
  exact h1.trans (List.sum_le_sum fun Z _ ↦ G.card_filter_cutIntersectsFace_le_inDegreeSet hM hC' Z)

/-- Weak duality bound: `G.clarNumberWithin U ≤ G.primalCutFamilyValue M fam` for every primal cut
cover `fam` of `U`. -/
theorem clarNumberWithin_le_primalCutFamilyValue {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) {U : Finset G.map.Face}
    {fam : List (Finset G.map.Vertex)} (hfam : G.IsPrimalCutCover U fam) :
    G.clarNumberWithin U ≤ G.primalCutFamilyValue M fam :=
  Finset.sup_le fun _ hS ↦
    let ⟨_, hSU, hSC⟩ := mem_filter.mp hS
    G.card_le_primalCutFamilyValue_of_isClarSet hM hSU hSC hfam

/-! ### 3. Dual One-Way Circuits to Primal Cut Families -/

private theorem vertices_two_of_isDiCircuitWalk_opposites {V : Type*} {R : V → V → Type*}
    {v₀ x y : V} {γ : TauCeti.ArrowWalk R v₀ v₀} (hγ : IsDiCircuitWalk R γ) (hne : x ≠ y)
    {b₁ : R x y} {b₂ : R y x} (hb₁ : (⟨x, y, b₁⟩ : Arc R) ∈ γ.arrows)
    (hb₂ : (⟨y, x, b₂⟩ : Arc R) ∈ γ.arrows) :
    ∀ z ∈ γ.vertices, z = x ∨ z = y := by
  obtain ⟨p₁, p₂, rfl⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hb₁
  let p : TauCeti.ArrowWalk R y x := p₂.comp p₁
  have hγ_arr : (p₁.comp (((TauCeti.ArrowWalk.nil x).cons b₁).comp p₂)).arrows =
      p₁.arrows ++ (⟨x, y, b₁⟩ :: p₂.arrows) := by
    rw [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_comp,
      TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
      List.singleton_append]
  have hp_arr : p.arrows = p₂.arrows ++ p₁.arrows := TauCeti.ArrowWalk.arrows_comp p₂ p₁
  have hb₂_p : (⟨y, x, b₂⟩ : Arc R) ∈ p.arrows := by
    rw [hγ_arr, List.mem_append, List.mem_cons] at hb₂
    rw [hp_arr, List.mem_append]
    rcases hb₂ with h1 | h_eq | h2
    · exact .inr h1
    · exact absurd (congrArg Sigma.fst h_eq) hne.symm
    · exact .inl h2
  have hγ_tail : (p₁.comp (((TauCeti.ArrowWalk.nil x).cons b₁).comp p₂)).vertices.tail =
      p₁.arrows.map (fun a ↦ a.2.1) ++ (y :: p₂.arrows.map (fun a ↦ a.2.1)) := by
    rw [← TauCeti.ArrowWalk.map_target_arrows, hγ_arr, List.map_append, List.map_cons]
  have hp_vert : p.vertices =
      (y :: p₂.arrows.map (fun a ↦ a.2.1)) ++ p₁.arrows.map (fun a ↦ a.2.1) := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, hp_arr, List.map_append,
      List.cons_append]
  have hp_path : p.IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def, hp_vert, List.nodup_append_comm, ← hγ_tail]
    exact ((TauCeti.ArrowWalk.isCycle_def _).mp (isDiCircuitWalk_iff.mp hγ)).2
  have hp_eq : p = (TauCeti.ArrowWalk.nil y).cons b₂ := hp_path.eq_cons_of_mem_arrows hb₂_p
  have hp_pair : p.vertices = [y, x] := by
    rw [hp_eq, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; rfl
  intro z hz
  have hzt : z ∈ (p₁.comp (((TauCeti.ArrowWalk.nil x).cons b₁).comp p₂)).vertices.tail :=
    (mem_vertices_iff_mem_tail_of_isDiCircuitWalk hγ).mp hz
  rw [hγ_tail, List.mem_append] at hzt
  have hzp : z ∈ p.vertices := by
    rw [hp_vert, List.mem_append]
    exact hzt.symm
  rw [hp_pair, List.mem_cons, List.mem_singleton] at hzp
  exact hzp.symm

private def resArcOfDart (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) (d : G.map.D) :
    Arc (TauCeti.ResidualHom (G.dualHom M)) :=
  if hp : G.isPrimalArc M d = true then
    ⟨G.map.faceOf d, G.map.faceOf (G.map.edgeRev d), .inl ⟨d, hp, rfl, rfl⟩⟩
  else
    ⟨G.map.faceOf d, G.map.faceOf (G.map.edgeRev d),
      .inr ⟨G.map.edgeRev d, by
        rw [G.isPrimalArc_edgeRev]
        cases h : G.isPrimalArc M d with
        | false => rfl
        | true => exact absurd h hp, rfl,
        congrArg G.map.faceOf (G.map.edgeRev_apply_apply d)⟩⟩

private def dartOfResArc (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    Arc (TauCeti.ResidualHom (G.dualHom M)) → G.map.D
  | ⟨_, _, .inl a⟩ => a.1
  | ⟨_, _, .inr a⟩ => G.map.edgeRev a.1

private theorem dartOfResArc_resArcOfDart (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (d : G.map.D) :
    dartOfResArc G M (resArcOfDart G M d) = d := by
  unfold resArcOfDart
  split_ifs
  · rfl
  · exact G.map.edgeRev_apply_apply d

private theorem dartOfResArc_injective (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge) :
    Function.Injective (dartOfResArc G M) := by
  rintro ⟨F₁, F₂, a₁ | a₁⟩ ⟨F₃, F₄, a₂ | a₂⟩ h
  · rcases a₁ with ⟨d₁, hp₁, rfl, rfl⟩
    rcases a₂ with ⟨d₂, hp₂, rfl, rfl⟩
    dsimp only [dartOfResArc] at h
    subst h; rfl
  · dsimp only [dartOfResArc] at h
    have hp := a₁.2.1
    rw [h, G.isPrimalArc_edgeRev, a₂.2.1] at hp
    exact absurd hp Bool.false_ne_true
  · dsimp only [dartOfResArc] at h
    have hp := a₂.2.1
    rw [← h, G.isPrimalArc_edgeRev, a₁.2.1] at hp
    exact absurd hp Bool.false_ne_true
  · rcases a₁ with ⟨d₁, hp₁, rfl, rfl⟩
    rcases a₂ with ⟨d₂, hp₂, rfl, rfl⟩
    have hd : d₁ = d₂ := G.map.edgeRev.injective h
    subst hd; rfl

private theorem resArcOfDart_dartOfResArc (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (x : Arc (TauCeti.ResidualHom (G.dualHom M))) :
    resArcOfDart G M (dartOfResArc G M x) = x :=
  dartOfResArc_injective G M (dartOfResArc_resArcOfDart G M (dartOfResArc G M x))

private theorem resArcOfDart_fst (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (d : G.map.D) : (resArcOfDart G M d).1 = G.map.faceOf d := by
  unfold resArcOfDart; split_ifs <;> rfl

private theorem resArcOfDart_inl_of_primal (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    {d : G.map.D} (hp : G.isPrimalArc M d = true) :
    resArcOfDart G M d =
      ⟨G.map.faceOf d, G.map.faceOf (G.map.edgeRev d), .inl ⟨d, hp, rfl, rfl⟩⟩ :=
  dartOfResArc_injective G M (dartOfResArc_resArcOfDart G M d)

private theorem resArcOfDart_edgeRev_of_primal (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) {d : G.map.D} (hp : G.isPrimalArc M d = true) :
    resArcOfDart G M (G.map.edgeRev d) =
      ⟨G.map.faceOf (G.map.edgeRev d), G.map.faceOf d, .inr ⟨d, hp, rfl, rfl⟩⟩ :=
  dartOfResArc_injective G M (dartOfResArc_resArcOfDart G M (G.map.edgeRev d))

private theorem resArcOfDart_snd_fst (G : PlaneBipartiteGraph.{u}) (M : Finset G.map.Edge)
    (d : G.map.D) : (resArcOfDart G M d).2.1 = G.map.faceOf (G.map.edgeRev d) := by
  cases hp : G.isPrimalArc M d
  · have hpr : G.isPrimalArc M (G.map.edgeRev d) = true := by
      rw [G.isPrimalArc_edgeRev, hp]; rfl
    have h := congrArg (fun x : Arc _ ↦ x.2.1) (resArcOfDart_edgeRev_of_primal G M hpr)
    dsimp only at h
    rwa [G.map.edgeRev_apply_apply] at h
  · rw [resArcOfDart_inl_of_primal G M hp]

private theorem sum_filter_fst_arc_eq_outWeightNode {V K : Type*} [Fintype V] [DecidableEq V]
    {R : V → V → Type*} [∀ u v, Fintype (R u v)] [AddCommMonoid K] (z : TauCeti.Assignment R K)
    (v₀ : V) :
    (∑ x ∈ univ.filter (fun x : Arc R ↦ x.1 = v₀), z x.2.2) = outWeightNode z v₀ := by
  rw [sum_filter, outWeightNode_def]
  change (∑ x : Σ u : V, Σ w : V, R u w, if x.1 = v₀ then z x.2.2 else 0) = _
  rw [Fintype.sum_sigma, sum_eq_single v₀]
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun w _ ↦ sum_congr rfl fun r _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · intro u _ hne
    rw [Fintype.sum_sigma]
    exact sum_eq_zero fun w _ ↦ sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne
  · intro h; exact absurd (mem_univ v₀) h

private theorem sum_filter_snd_arc_eq_inWeightNode {V K : Type*} [Fintype V] [DecidableEq V]
    {R : V → V → Type*} [∀ u v, Fintype (R u v)] [AddCommMonoid K] (z : TauCeti.Assignment R K)
    (v₀ : V) :
    (∑ x ∈ univ.filter (fun x : Arc R ↦ x.2.1 = v₀), z x.2.2) = inWeightNode z v₀ := by
  rw [sum_filter, inWeightNode_def]
  change (∑ x : Σ u : V, Σ w : V, R u w, if x.2.1 = v₀ then z x.2.2 else 0) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_sigma, sum_eq_single v₀]
  · exact sum_congr rfl fun r _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · intro w _ hne
    exact sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne
  · intro h; exact absurd (mem_univ v₀) h

/-- Every one-way circuit `γ` of `TauCeti.ResidualHom (G.dualHom M)` induces a finite family `Zs`
of primal cuts intersecting every face visited by `γ`, with total cut value at most the $A$-value
`diCircuitAValue (G.dualHom M) γ`. -/
theorem exists_primalCutFamily_of_isDiCircuitWalk {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) {F₀ : G.map.Face}
    {γ : TauCeti.ArrowWalk (TauCeti.ResidualHom (G.dualHom M)) F₀ F₀}
    (hγ : IsDiCircuitWalk (TauCeti.ResidualHom (G.dualHom M)) γ) :
    ∃ Zs : List (Finset G.map.Vertex),
      (∀ F ∈ γ.vertices, ∃ Z ∈ Zs, G.CutIntersectsFace Z F) ∧
      G.primalCutFamilyValue M Zs ≤ diCircuitAValue (G.dualHom M) γ := by
  classical
  by_cases hopp : ∃ (F₁ F₂ : G.map.Face) (a : G.dualHom M F₁ F₂),
      (⟨F₁, F₂, .inl a⟩ : Arc (TauCeti.ResidualHom (G.dualHom M))) ∈ γ.arrows ∧
      (⟨F₂, F₁, .inr a⟩ : Arc (TauCeti.ResidualHom (G.dualHom M))) ∈ γ.arrows
  · -- Subcase A: `γ` traverses both `.inl a` and `.inr a` for a dual arc `a : G.dualHom M F₁ F₂`.
    obtain ⟨F₁, F₂, a, hinl, hinr⟩ := hopp
    have hF_ne : F₁ ≠ F₂ := ne_of_arc (G.isLoopless_dualHom M) a
    have hvert := vertices_two_of_isDiCircuitWalk_opposites hγ hF_ne hinl hinr
    let d := a.1
    let dS : G.map.D := if G.part (G.map.vertexOf d) = true then d else G.map.edgeRev d
    let s : G.map.Vertex := G.map.vertexOf dS
    have hs_part : G.part s = true := by
      dsimp only [s, dS]
      split_ifs with hp
      · exact hp
      · rw [G.part_edgeRev]
        cases h : G.part (G.map.vertexOf d)
        · rfl
        · exact absurd h hp
    have ht_not : G.map.vertexOf (G.map.edgeRev dS) ∉ ({s} : Finset G.map.Vertex) := by
      rw [mem_singleton]
      exact G.vertexOf_edgeRev_ne dS
    have hed_eq : G.map.edgeOf dS = G.map.edgeOf d := by
      dsimp only [dS]; split_ifs; exacts [rfl, G.map.edgeOf_edgeRev d]
    have he_cut : G.map.edgeOf d ∈ G.cutEdges {s} :=
      G.mem_cutEdges.mpr ⟨dS, hed_eq, mem_singleton_self s, ht_not⟩
    have hint₁ : G.CutIntersectsFace {s} F₁ :=
      ⟨G.map.edgeOf d, mem_inter.mpr ⟨he_cut, G.mem_faceEdges.mpr ⟨d, a.2.2.1, rfl⟩⟩⟩
    have hint₂ : G.CutIntersectsFace {s} F₂ :=
      ⟨G.map.edgeOf d, mem_inter.mpr ⟨he_cut,
        (G.edgeOf_mem_faceEdges_iff).mpr (.inr a.2.2.2)⟩⟩
    have hval_one : G.primalCutFamilyValue M [{s}] = 1 := by
      rw [G.primalCutFamilyValue_cons, G.primalCutFamilyValue_nil, add_zero,
        inDegreeSet_singleton_eq_inDegreeNode (G.isLoopless_primalHom M) s,
        hM.inDegreeNode_primalHom_eq s, hs_part]
      rfl
    have hAval : 1 ≤ diCircuitAValue (G.dualHom M) γ := by
      rw [diCircuitAValue_eq_filter_length]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hinl, rfl⟩)
    refine ⟨[{s}], fun F hF ↦ ⟨{s}, List.mem_singleton_self _, ?_⟩, hval_one.trans_le hAval⟩
    exact (hvert F hF).elim (fun h ↦ h ▸ hint₁) (fun h ↦ h ▸ hint₂)
  · -- Subcase B: no dual arc is traversed in both directions by `γ`.
    push Not at hopp
    let z : TauCeti.Assignment (TauCeti.ResidualHom (G.dualHom M)) ℤ :=
      TauCeti.walkAssignment γ (1 : ℤ)
    let g : G.map.D → ℤ :=
      fun d ↦ z (resArcOfDart G M d).2.2 - z (resArcOfDart G M (G.map.edgeRev d)).2.2
    have hg_skew : ∀ d : G.map.D, g (G.map.edgeRev d) = -g d := fun d ↦ by
      dsimp only [g]
      rw [G.map.edgeRev_apply_apply, neg_sub]
    have hg_face : ∀ F : G.map.Face, dartFaceSum G.map g F = 0 := fun F ↦ by
      rw [dartFaceSum_def, sum_sub_distrib]
      have hs1 : (∑ d ∈ univ.filter (fun d : G.map.D ↦ G.map.faceOf d = F),
          z (resArcOfDart G M d).2.2) = outWeightNode z F := by
        rw [← sum_filter_fst_arc_eq_outWeightNode z F]
        refine sum_bij (fun d _ ↦ resArcOfDart G M d)
          (fun d hd ↦ mem_filter.mpr ⟨mem_univ _,
            (resArcOfDart_fst G M d).trans (mem_filter.mp hd).2⟩)
          (fun d₁ _ d₂ _ h ↦ by
            simpa only [dartOfResArc_resArcOfDart] using congrArg (dartOfResArc G M) h)
          (fun x hx ↦ ⟨dartOfResArc G M x, mem_filter.mpr ⟨mem_univ _, by
            have hf := resArcOfDart_fst G M (dartOfResArc G M x)
            rw [resArcOfDart_dartOfResArc] at hf
            exact hf.symm.trans (mem_filter.mp hx).2⟩, resArcOfDart_dartOfResArc G M x⟩)
          (fun _ _ ↦ rfl)
      have hs2 : (∑ d ∈ univ.filter (fun d : G.map.D ↦ G.map.faceOf d = F),
          z (resArcOfDart G M (G.map.edgeRev d)).2.2) = inWeightNode z F := by
        rw [← sum_filter_snd_arc_eq_inWeightNode z F]
        refine sum_bij (fun d _ ↦ resArcOfDart G M (G.map.edgeRev d))
          (fun d hd ↦ mem_filter.mpr ⟨mem_univ _, by
            rw [resArcOfDart_snd_fst, G.map.edgeRev_apply_apply]
            exact (mem_filter.mp hd).2⟩)
          (fun d₁ _ d₂ _ h ↦ G.map.edgeRev.injective (by
            simpa only [dartOfResArc_resArcOfDart] using congrArg (dartOfResArc G M) h))
          (fun x hx ↦ ⟨G.map.edgeRev (dartOfResArc G M x), mem_filter.mpr ⟨mem_univ _, by
            have hf := resArcOfDart_snd_fst G M (dartOfResArc G M x)
            rw [resArcOfDart_dartOfResArc] at hf
            exact hf.symm.trans (mem_filter.mp hx).2⟩, by
              rw [G.map.edgeRev_apply_apply, resArcOfDart_dartOfResArc]⟩)
          (fun _ _ ↦ rfl)
      have hcirc := (isCirculation_iff_inWeightNode_eq_outWeightNode z).mp
        (TauCeti.isCirculation_walkAssignment γ (1 : ℤ)) F
      rw [hs1, hs2, hcirc, sub_self]
    obtain ⟨π, hπ⟩ :=
      (exists_vertexPotential_iff_forall_dartFaceSum_eq_zero G.isPlanar hg_skew).mpr hg_face
    have hnodup := (isDiCircuitWalk_iff.mp hγ).nodup_arrows
    have hz_val : ∀ x : Arc (TauCeti.ResidualHom (G.dualHom M)),
        z x.2.2 = if x ∈ γ.arrows then 1 else 0 := by
      rintro ⟨F₁, F₂, r⟩
      by_cases hx : (⟨F₁, F₂, r⟩ : Arc (TauCeti.ResidualHom (G.dualHom M))) ∈ γ.arrows
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
        exact TauCeti.walkAssignment_eq_of_mem hnodup 1 hx
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        exact TauCeti.walkAssignment_eq_zero_of_notMem γ 1 hx
    have hnot_both_dart : ∀ d : G.map.D, ¬ (resArcOfDart G M d ∈ γ.arrows ∧
        resArcOfDart G M (G.map.edgeRev d) ∈ γ.arrows) := by
      intro d ⟨h1, h2⟩
      cases hp : G.isPrimalArc M d
      · have hpr : G.isPrimalArc M (G.map.edgeRev d) = true := by
          rw [G.isPrimalArc_edgeRev, hp]; rfl
        rw [resArcOfDart_inl_of_primal G M hpr] at h2
        have h1' : resArcOfDart G M (G.map.edgeRev (G.map.edgeRev d)) ∈ γ.arrows := by
          rwa [G.map.edgeRev_apply_apply]
        rw [resArcOfDart_edgeRev_of_primal G M hpr] at h1'
        exact hopp _ _ ⟨G.map.edgeRev d, hpr, rfl, rfl⟩ h2 h1'
      · rw [resArcOfDart_inl_of_primal G M hp] at h1
        rw [resArcOfDart_edgeRev_of_primal G M hp] at h2
        exact hopp _ _ ⟨d, hp, rfl, rfl⟩ h1 h2
    have hg_bounds : ∀ d : G.map.D, -1 ≤ g d ∧ g d ≤ 1 := fun d ↦ by
      dsimp only [g]
      rw [hz_val (resArcOfDart G M d), hz_val (resArcOfDart G M (G.map.edgeRev d))]
      have hnb := hnot_both_dart d
      split_ifs <;> omega
    have hg_primal_one : ∀ {d : G.map.D} (hp : G.isPrimalArc M d = true),
        (if g d = 1 then (1 : ℤ) else 0) =
          z (.inl ⟨d, hp, rfl, rfl⟩ : TauCeti.ResidualHom (G.dualHom M) _ _) := by
      intro d hp
      let a : G.dualHom M (G.map.faceOf d) (G.map.faceOf (G.map.edgeRev d)) := ⟨d, hp, rfl, rfl⟩
      have hgd : g d = z (.inl a) - z (.inr a) := by
        dsimp only [g]
        rw [resArcOfDart_inl_of_primal G M hp, resArcOfDart_edgeRev_of_primal G M hp]
      have hz1 := hz_val ⟨_, _, .inl a⟩
      have hz2 := hz_val ⟨_, _, .inr a⟩
      dsimp only at hz1 hz2
      rw [hgd, hz1, hz2]
      by_cases h1 : (⟨G.map.faceOf d, G.map.faceOf (G.map.edgeRev d), .inl a⟩ :
          Arc (TauCeti.ResidualHom (G.dualHom M))) ∈ γ.arrows <;>
        by_cases h2 : (⟨G.map.faceOf (G.map.edgeRev d), G.map.faceOf d, .inr a⟩ :
          Arc (TauCeti.ResidualHom (G.dualHom M))) ∈ γ.arrows
      · exact absurd h2 (hopp _ _ a h1)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    obtain ⟨⟨d₀⟩, _⟩ := G.map.isConnected_iff.mp G.isConnected
    have hV_ne : (univ : Finset G.map.Vertex).Nonempty := ⟨G.map.vertexOf d₀, mem_univ _⟩
    let m : ℤ := univ.inf' hV_ne π
    let M_top : ℤ := univ.sup' hV_ne π
    let K : ℕ := (M_top - m).toNat
    let cutAt (j : ℕ) : Finset G.map.Vertex := univ.filter fun v ↦ m + (j : ℤ) + 1 ≤ π v
    let Zs : List (Finset G.map.Vertex) := (List.range K).map cutAt
    refine ⟨Zs, fun F hF ↦ ?_, ?_⟩
    · -- Every face `F ∈ γ.vertices` is intersected by some `cutAt j ∈ Zs`.
      have hFt : F ∈ γ.vertices.tail :=
        (mem_vertices_iff_mem_tail_of_isDiCircuitWalk hγ).mp hF
      rw [← TauCeti.ArrowWalk.map_target_arrows] at hFt
      obtain ⟨x, hx_mem, rfl⟩ := List.mem_map.mp hFt
      let d := dartOfResArc G M x
      have hrx : resArcOfDart G M d = x := resArcOfDart_dartOfResArc G M x
      have hdF : G.map.faceOf (G.map.edgeRev d) = x.2.1 := by
        rw [← resArcOfDart_snd_fst G M d, hrx]
      have hnot_rev : resArcOfDart G M (G.map.edgeRev d) ∉ γ.arrows :=
        fun hrev ↦ hnot_both_dart d ⟨hrx ▸ hx_mem, hrev⟩
      have hgd1 : g d = 1 := by
        dsimp only [g]
        rw [hz_val (resArcOfDart G M d), hz_val (resArcOfDart G M (G.map.edgeRev d)), hrx]
        simp [hx_mem, hnot_rev]
      let u := G.map.vertexOf d
      let v := G.map.vertexOf (G.map.edgeRev d)
      have hdrop : π v - π u = 1 := (hπ d).symm.trans hgd1
      have hmu : m ≤ π u := inf'_le π (mem_univ u)
      have hvM : π v ≤ M_top := le_sup' π (mem_univ v)
      let j₀ : ℕ := (π u - m).toNat
      have hj₀_lt : j₀ < K := by change (π u - m).toNat < (M_top - m).toNat; omega
      have hu_out : u ∉ cutAt j₀ := by
        simp only [cutAt, mem_filter, mem_univ, true_and]
        change ¬ m + ((π u - m).toNat : ℤ) + 1 ≤ π u; omega
      have hv_in : v ∈ cutAt j₀ := by
        simp only [cutAt, mem_filter, mem_univ, true_and]
        change m + ((π u - m).toNat : ℤ) + 1 ≤ π v; omega
      refine ⟨cutAt j₀, List.mem_map.mpr ⟨j₀, List.mem_range.mpr hj₀_lt, rfl⟩,
        G.map.edgeOf d, mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (G.edgeOf_mem_cutEdges_iff).mpr (.inr ⟨hu_out, hv_in⟩)
      · exact (G.edgeOf_mem_faceEdges_iff).mpr (.inr hdF)
    · -- Total cut-family value equals `diCircuitAValue (G.dualHom M) γ`.
      apply le_of_eq
      apply Nat.cast_injective (R := ℤ)
      have hsum_val : (G.primalCutFamilyValue M Zs : ℤ) =
          ∑ j ∈ Finset.range K, (#(arcsEntering (G.primalHom M) (cutAt j)) : ℤ) := by
        rw [G.primalCutFamilyValue_def]
        simp only [Zs, List.map_map, Function.comp_def, ← card_arcsEntering_eq_inDegreeSet]
        clear *-
        induction K with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, Nat.cast_add, Finset.sum_range_succ, ih]
      rw [hsum_val]
      have hcard_as_sum : ∀ j : ℕ, (#(arcsEntering (G.primalHom M) (cutAt j)) : ℤ) =
          ∑ p : Arc (G.primalHom M),
            if p ∈ arcsEntering (G.primalHom M) (cutAt j) then (1 : ℤ) else 0 := fun j ↦ by
        rw [sum_boole]
        congr 2
        ext p; simp
      simp_rw [hcard_as_sum]
      rw [sum_comm]
      have harc_sum : ∀ p : Arc (G.primalHom M),
          (∑ j ∈ Finset.range K,
              if p ∈ arcsEntering (G.primalHom M) (cutAt j) then (1 : ℤ) else 0) =
            if g p.2.2.1 = 1 then 1 else 0 := by
        rintro ⟨u, v, d, hp, rfl, rfl⟩
        have hdrop := hπ d
        have hb := hg_bounds d
        have hmu : m ≤ π (G.map.vertexOf d) := inf'_le π (mem_univ _)
        have hvM : π (G.map.vertexOf (G.map.edgeRev d)) ≤ M_top := le_sup' π (mem_univ _)
        by_cases hg1 : g d = 1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hg1 h]
          let j₀ : ℕ := (π (G.map.vertexOf d) - m).toNat
          have hj₀_mem : j₀ ∈ Finset.range K := mem_range.mpr
            (by change (π (G.map.vertexOf d) - m).toNat < (M_top - m).toNat; omega)
          rw [sum_eq_single j₀]
          · refine ite_eq_left_iff.mpr fun hnot ↦ absurd ?_ hnot
            rw [mem_arcsEntering_iff]
            simp only [cutAt, mem_filter, mem_univ, true_and]
            change ¬ m + ((π (G.map.vertexOf d) - m).toNat : ℤ) + 1 ≤ π (G.map.vertexOf d) ∧
              m + ((π (G.map.vertexOf d) - m).toNat : ℤ) + 1 ≤ π (G.map.vertexOf (G.map.edgeRev d))
            omega
          · intro j _ hne
            refine ite_eq_right_iff.mpr fun hin ↦ absurd ?_ hne
            rw [mem_arcsEntering_iff] at hin
            simp only [cutAt, mem_filter, mem_univ, true_and] at hin
            change j = (π (G.map.vertexOf d) - m).toNat
            omega
          · intro h; exact absurd hj₀_mem h
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg1]
          refine sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hin ↦ ?_
          rw [mem_arcsEntering_iff] at hin
          simp only [cutAt, mem_filter, mem_univ, true_and] at hin
          omega
      simp_rw [harc_sum]
      let ePD : Arc (G.primalHom M) ≃ Arc (G.dualHom M) :=
        { toFun := fun p ↦ ⟨G.map.faceOf p.2.2.1, G.map.faceOf (G.map.edgeRev p.2.2.1),
            ⟨p.2.2.1, p.2.2.2.1, rfl, rfl⟩⟩
          invFun := fun q ↦ ⟨G.map.vertexOf q.2.2.1, G.map.vertexOf (G.map.edgeRev q.2.2.1),
            ⟨q.2.2.1, q.2.2.2.1, rfl, rfl⟩⟩
          left_inv := by rintro ⟨_, _, ⟨_, _, rfl, rfl⟩⟩; rfl
          right_inv := by rintro ⟨_, _, ⟨_, _, rfl, rfl⟩⟩; rfl }
      have hbij_dual : (∑ p : Arc (G.primalHom M), if g p.2.2.1 = 1 then (1 : ℤ) else 0) =
          ∑ q : Arc (G.dualHom M), z (.inl q.2.2) := by
        rw [← Equiv.sum_comp ePD.symm]
        refine sum_congr rfl fun ⟨F₁, F₂, ⟨d, hp, hd₁, hd₂⟩⟩ _ ↦ ?_
        subst hd₁; subst hd₂
        exact hg_primal_one hp
      have hcost_eq : (∑ q : Arc (G.dualHom M), z (.inl q.2.2)) =
          TauCeti.assignmentCost (arcCost (G.dualHom M) ℤ) z := by
        rw [TauCeti.assignmentCost_def]
        change (∑ q : Σ F₁ : G.map.Face, Σ F₂ : G.map.Face, G.dualHom M F₁ F₂, z (.inl q.2.2)) = _
        rw [Fintype.sum_sigma]
        refine sum_congr rfl fun F₁ _ ↦ ?_
        rw [Fintype.sum_sigma]
        refine sum_congr rfl fun F₂ _ ↦ ?_
        rw [Fintype.sum_sum_type]
        simp only [arcCost_inl, arcCost_inr, smul_eq_mul, mul_one, mul_zero, sum_const_zero,
          add_zero]
      rw [hbij_dual, hcost_eq, TauCeti.assignmentCost_walkAssignment, one_smul,
        ← intCast_diCircuitAValue]

/-! ### 4. Refinement from Arbitrary Cuts to Minimal Primal Cuts -/

private noncomputable def reachComp (G : PlaneBipartiteGraph.{u}) (S : Finset G.map.Vertex)
    (x₀ : G.map.Vertex) (hx₀ : x₀ ∈ S) : Finset G.map.Vertex := by
  classical
  exact univ.filter fun v ↦ ∃ hv : v ∈ S,
    (G.toSimpleGraph.induce (S : Set G.map.Vertex)).Reachable ⟨x₀, hx₀⟩ ⟨v, hv⟩

private theorem mem_reachComp_iff (G : PlaneBipartiteGraph.{u}) {S : Finset G.map.Vertex}
    {x₀ : G.map.Vertex} (hx₀ : x₀ ∈ S) {v : G.map.Vertex} :
    v ∈ reachComp G S x₀ hx₀ ↔ ∃ hv : v ∈ S,
      (G.toSimpleGraph.induce (S : Set G.map.Vertex)).Reachable ⟨x₀, hx₀⟩ ⟨v, hv⟩ := by
  unfold reachComp
  simp

private theorem exists_reachComp (G : PlaneBipartiteGraph.{u}) {S : Finset G.map.Vertex}
    {x₀ : G.map.Vertex} (hx₀ : x₀ ∈ S) :
    ∃ C : Finset G.map.Vertex,
      x₀ ∈ C ∧ C ⊆ S ∧
      (G.toSimpleGraph.induce (C : Set G.map.Vertex)).Connected ∧
      ∀ ⦃u v : G.map.Vertex⦄, u ∈ C → v ∈ S \ C → ¬ G.toSimpleGraph.Adj u v := by
  let C := reachComp G S x₀ hx₀
  have hx₀C : x₀ ∈ C := (mem_reachComp_iff G hx₀).mpr ⟨hx₀, .refl _⟩
  have hsub : C ⊆ S := fun v hv ↦ ((mem_reachComp_iff G hx₀).mp hv).1
  have hno_cross : ∀ ⦃u v : G.map.Vertex⦄, u ∈ C → v ∈ S \ C → ¬ G.toSimpleGraph.Adj u v := by
    intro u v huC hvSC hadj
    obtain ⟨huS, hreach⟩ := (mem_reachComp_iff G hx₀).mp huC
    obtain ⟨hvS, hvnotC⟩ := mem_sdiff.mp hvSC
    exact hvnotC ((mem_reachComp_iff G hx₀).mpr
      ⟨hvS, hreach.trans (SimpleGraph.Adj.reachable (G := G.toSimpleGraph.induce _)
        (u := ⟨u, huS⟩) (v := ⟨v, hvS⟩) hadj)⟩)
  have hlift : ∀ {w : S} (p : (G.toSimpleGraph.induce (S : Set G.map.Vertex)).Walk ⟨x₀, hx₀⟩ w)
      (hwC : w.1 ∈ C),
      (G.toSimpleGraph.induce (C : Set G.map.Vertex)).Reachable ⟨x₀, hx₀C⟩ ⟨w.1, hwC⟩ := by
    intro w p
    suffices hgen : ∀ {a b : S}
        (q : (G.toSimpleGraph.induce (S : Set G.map.Vertex)).Walk a b)
        (haC : a.1 ∈ C) (hbC : b.1 ∈ C),
        (G.toSimpleGraph.induce (C : Set G.map.Vertex)).Reachable ⟨a.1, haC⟩ ⟨b.1, hbC⟩ from
      fun hwC ↦ hgen p hx₀C hwC
    intro a b q
    induction q with
    | nil => intro haC _; exact SimpleGraph.Reachable.refl _
    | @cons a y b hadj q ih =>
      intro haC hbC
      have hyC : y.1 ∈ C := by
        by_contra hynot
        exact hno_cross haC (mem_sdiff.mpr ⟨y.2, hynot⟩) hadj
      exact (SimpleGraph.Adj.reachable (G := G.toSimpleGraph.induce (C : Set G.map.Vertex))
        (u := ⟨a.1, haC⟩) (v := ⟨y.1, hyC⟩) hadj).trans (ih hyC hbC)
  have hconn : (G.toSimpleGraph.induce (C : Set G.map.Vertex)).Connected := by
    have : Nonempty (C : Set G.map.Vertex) := ⟨⟨x₀, hx₀C⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨haS, ⟨pa⟩⟩ := (mem_reachComp_iff G hx₀).mp a.2
    obtain ⟨hbS, ⟨pb⟩⟩ := (mem_reachComp_iff G hx₀).mp b.2
    exact (hlift pa a.2).symm.trans (hlift pb b.2)
  exact ⟨C, hx₀C, hsub, hconn, hno_cross⟩

private theorem induce_reachable_mono {V : Type*} {H : SimpleGraph V} {A B : Set V} (hAB : A ⊆ B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (hr : (H.induce A).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (H.induce B).Reachable ⟨u, hAB hu⟩ ⟨v, hAB hv⟩ := by
  suffices hwalk : ∀ {a b : A}, (H.induce A).Walk a b →
      (H.induce B).Reachable ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ by
    obtain ⟨p⟩ := hr
    exact hwalk p
  intro a b p
  induction p with
  | nil => exact .refl _
  | @cons x y z hadj q ih =>
    exact (SimpleGraph.Adj.reachable (G := H.induce B)
      (u := ⟨x.1, hAB x.2⟩) (v := ⟨y.1, hAB y.2⟩) hadj).trans ih

private theorem exists_minimalPrimalCut_of_induce_connected (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) :
    ∀ (n : ℕ) (C : Finset G.map.Vertex), #Cᶜ = n →
      (G.toSimpleGraph.induce (C : Set G.map.Vertex)).Connected →
      ∃ Bs : List (Finset G.map.Vertex),
        (∀ W ∈ Bs, G.IsMinimalPrimalCut W) ∧
        Bs.foldr (fun W acc ↦ G.cutEdges W ∪ acc) ∅ = G.cutEdges C ∧
        G.primalCutFamilyValue M Bs = inDegreeSet (G.primalHom M) C := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hn hC_conn
    by_cases hCc : Cᶜ.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hCc
      obtain ⟨⟨c₀, hc₀⟩⟩ := hC_conn.nonempty
      have hc₀C : c₀ ∈ C := hc₀
      obtain ⟨K, hx₀K, hK_sub, hK_conn, hno_cross⟩ := exists_reachComp G hx₀
      have hCK_disj : Disjoint C K := disjoint_compl_right.mono_right hK_sub
      let W : Finset G.map.Vertex := Kᶜ
      have hCW : C ⊆ W := fun x hx ↦ mem_compl.mpr fun hxK ↦ disjoint_left.mp hCK_disj hx hxK
      have hc₀W : c₀ ∈ W := hCW hc₀C
      -- Every neighbor of `K` outside `K` lies in `C`.
      have h_nbr_in_C : ∀ ⦃a b : G.map.Vertex⦄, a ∉ K → b ∈ K →
          G.toSimpleGraph.Adj a b → a ∈ C := by
        intro a b haK hbK hadj
        by_contra haC
        exact hno_cross hbK (mem_sdiff.mpr ⟨mem_compl.mpr haC, haK⟩) hadj.symm
      -- `W = Kᶜ` induces a connected subgraph of `G.toSimpleGraph`.
      have hW_conn : (G.toSimpleGraph.induce (W : Set G.map.Vertex)).Connected := by
        have : Nonempty (W : Set G.map.Vertex) := ⟨⟨c₀, hc₀W⟩⟩
        have hwalk_to : ∀ {a b : G.map.Vertex} (p : G.toSimpleGraph.Walk a b) (haW : a ∈ W),
            b = c₀ →
              (G.toSimpleGraph.induce (W : Set G.map.Vertex)).Reachable ⟨a, haW⟩ ⟨c₀, hc₀W⟩ := by
          intro a b p
          induction p with
          | nil =>
            intro haW hbc
            subst hbc
            exact SimpleGraph.Reachable.refl _
          | @cons a b d hadj q ihp =>
            intro haW hdc
            by_cases hbW : b ∈ W
            · exact (SimpleGraph.Adj.reachable
                (G := G.toSimpleGraph.induce (W : Set G.map.Vertex))
                (u := ⟨a, haW⟩) (v := ⟨b, hbW⟩) hadj).trans (ihp hbW hdc)
            · have hbK : b ∈ K := not_not.mp (mem_compl.not.mp hbW)
              have haC : a ∈ C := h_nbr_in_C (mem_compl.mp haW) hbK hadj
              exact induce_reachable_mono (coe_subset.mpr hCW) haC hc₀C
                (hC_conn.preconnected ⟨a, haC⟩ ⟨c₀, hc₀C⟩)
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨pa⟩ := G.connected_toSimpleGraph.preconnected a.1 c₀
        obtain ⟨pb⟩ := G.connected_toSimpleGraph.preconnected b.1 c₀
        exact (hwalk_to pa a.2 rfl).trans (hwalk_to pb b.2 rfl).symm
      have hW_min : G.IsMinimalPrimalCut W := by
        rw [G.isMinimalPrimalCut_iff_induce_connected]
        have hWc : Wᶜ = K := compl_compl K
        rw [hWc]
        exact ⟨⟨c₀, hc₀W⟩, ⟨x₀, hx₀K⟩, hW_conn, hK_conn⟩
      -- There is an edge between `K` and `C`, so `C₁ = C ∪ K` induces a connected subgraph.
      have hex_edge_KC : ∃ u ∈ C, ∃ v ∈ K, G.toSimpleGraph.Adj u v := by
        obtain ⟨p⟩ := G.connected_toSimpleGraph.preconnected x₀ c₀
        have hstep : ∀ {a b : G.map.Vertex} (q : G.toSimpleGraph.Walk a b),
            a ∈ K → b ∉ K → ∃ v ∈ K, ∃ u ∉ K, G.toSimpleGraph.Adj v u := by
          intro a b q
          induction q with
          | nil => intro ha hb; exact absurd ha hb
          | @cons a y b hadj q ihq =>
            intro ha hb
            by_cases hyK : y ∈ K
            · exact ihq hyK hb
            · exact ⟨a, ha, y, hyK, hadj⟩
        obtain ⟨v, hvK, u, huK, hadj⟩ := hstep p hx₀K (mem_compl.mp hc₀W)
        exact ⟨u, h_nbr_in_C huK hvK hadj.symm, v, hvK, hadj.symm⟩
      let C₁ := C ∪ K
      have hC₁_conn : (G.toSimpleGraph.induce (C₁ : Set G.map.Vertex)).Connected := by
        obtain ⟨u₀, hu₀C, v₀, hv₀K, hadj₀⟩ := hex_edge_KC
        have hu₀1 : u₀ ∈ C₁ := mem_union_left K hu₀C
        have hv₀1 : v₀ ∈ C₁ := mem_union_right C hv₀K
        have hstep0 : (G.toSimpleGraph.induce (C₁ : Set G.map.Vertex)).Reachable
            ⟨u₀, hu₀1⟩ ⟨v₀, hv₀1⟩ := SimpleGraph.Adj.reachable hadj₀
        have hto_u₀ : ∀ a : G.map.Vertex, ∀ ha : a ∈ C₁,
            (G.toSimpleGraph.induce (C₁ : Set G.map.Vertex)).Reachable ⟨a, ha⟩ ⟨u₀, hu₀1⟩ := by
          intro a ha
          rcases mem_union.mp ha with haC | haK
          · exact induce_reachable_mono (coe_subset.mpr subset_union_left) haC hu₀C
              (hC_conn.preconnected ⟨a, haC⟩ ⟨u₀, hu₀C⟩)
          · exact (induce_reachable_mono (coe_subset.mpr subset_union_right) haK hv₀K
              (hK_conn.preconnected ⟨a, haK⟩ ⟨v₀, hv₀K⟩)).trans hstep0.symm
        have : Nonempty (C₁ : Set G.map.Vertex) := ⟨⟨u₀, hu₀1⟩⟩
        exact ⟨fun a b ↦ (hto_u₀ a.1 a.2).trans (hto_u₀ b.1 b.2).symm⟩
      have hC₁c_lt : #C₁ᶜ < n := by
        rw [← hn]
        refine card_lt_card ⟨compl_subset_compl.mpr subset_union_left, fun hsub ↦ ?_⟩
        exact (mem_compl.mp (hsub hx₀)) (mem_union_right C hx₀K)
      obtain ⟨Bs₁, hmin₁, hcut₁, hval₁⟩ := ih #C₁ᶜ hC₁c_lt C₁ rfl hC₁_conn
      -- Partition `cutEdges C` and `arcsEntering C` across `W = Kᶜ` and `C₁ = C ∪ K`.
      have henter_iff : ∀ {u v : G.map.Vertex}, G.toSimpleGraph.Adj u v →
          ((u ∉ W ∧ v ∈ W) ∨ (u ∉ C₁ ∧ v ∈ C₁) ↔ u ∉ C ∧ v ∈ C) := by
        intro u v hadj
        simp only [W, C₁, mem_compl, not_not, mem_union, not_or]
        refine ⟨fun h ↦ ?_, fun ⟨huC, hvC⟩ ↦ ?_⟩
        · rcases h with ⟨huK, hvK⟩ | ⟨⟨huC, huK⟩, hvCK⟩
          · exact ⟨fun huC ↦ disjoint_left.mp hCK_disj huC huK,
              h_nbr_in_C hvK huK hadj.symm⟩
          · exact ⟨huC, hvCK.elim id fun hvK ↦ absurd (h_nbr_in_C huK hvK hadj) huC⟩
        · have hvK : v ∉ K := fun hk ↦ disjoint_left.mp hCK_disj hvC hk
          by_cases huK : u ∈ K
          · exact .inl ⟨huK, hvK⟩
          · exact .inr ⟨⟨huC, huK⟩, .inl hvC⟩
      have hcut_eq : G.cutEdges W ∪ G.cutEdges C₁ = G.cutEdges C := by
        ext e
        obtain ⟨d, rfl⟩ := G.map.edgeOf_surjective e
        rw [mem_union, G.edgeOf_mem_cutEdges_iff, G.edgeOf_mem_cutEdges_iff,
          G.edgeOf_mem_cutEdges_iff]
        have hadj : G.toSimpleGraph.Adj (G.map.vertexOf d) (G.map.vertexOf (G.map.edgeRev d)) :=
          ⟨d, rfl, rfl⟩
        have he1 := henter_iff hadj
        have he2 := henter_iff hadj.symm
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with (h1 | h2) | (h3 | h4)
          exacts [.inl (he2.mp (.inl h1.symm)).symm, .inr (he1.mp (.inl h2)),
            .inl (he2.mp (.inr h3.symm)).symm, .inr (he1.mp (.inr h4))]
        · rcases h with h1 | h2
          exacts [(he2.mpr h1.symm).imp (fun h' ↦ .inl h'.symm) (fun h' ↦ .inl h'.symm),
            (he1.mpr h2).imp .inr .inr]
      have hval_eq : inDegreeSet (G.primalHom M) W + inDegreeSet (G.primalHom M) C₁ =
          inDegreeSet (G.primalHom M) C := by
        rw [← card_arcsEntering_eq_inDegreeSet, ← card_arcsEntering_eq_inDegreeSet,
          ← card_arcsEntering_eq_inDegreeSet]
        have hdisj_in : Disjoint (arcsEntering (G.primalHom M) W)
            (arcsEntering (G.primalHom M) C₁) := by
          refine disjoint_left.mpr fun a haW ha1 ↦ ?_
          have haK : a.1 ∈ K := not_not.mp (mem_compl.not.mp ((mem_arcsEntering_iff _).mp haW).1)
          exact ((mem_arcsEntering_iff _).mp ha1).1 (mem_union_right C haK)
        rw [← card_union_of_disjoint hdisj_in]
        congr 1
        ext ⟨u, v, d, hp, rfl, rfl⟩
        simp only [mem_union, mem_arcsEntering_iff]
        exact henter_iff ⟨d, rfl, rfl⟩
      refine ⟨W :: Bs₁, fun X hX ↦ (List.mem_cons.mp hX).elim (fun h ↦ h ▸ hW_min) (hmin₁ X),
        ?_, ?_⟩
      · rw [List.foldr_cons, hcut₁, hcut_eq]
      · rw [G.primalCutFamilyValue_cons, hval₁, hval_eq]
    · have hC_univ : C = univ := by
        ext v; simp only [mem_univ, iff_true]
        by_contra hv; exact hCc ⟨v, mem_compl.mpr hv⟩
      subst hC_univ
      have hin0 : inDegreeSet (G.primalHom M) univ = 0 := by
        have h := G.inDegreeSet_add_outDegreeSet_primalHom_eq_card_cutEdges M univ
        rw [G.cutEdges_univ, card_empty] at h; omega
      exact ⟨[], fun _ h ↦ absurd h List.not_mem_nil, G.cutEdges_univ.symm, hin0.symm⟩

/-- **Signed bond decomposition of a primal cut.** Every primal vertex set `Z` decomposes into a
finite list `Bs` of minimal primal cuts whose edge cuts have union `G.cutEdges Z` and whose
cut-family value in $\overrightarrow{G}_M$ equals `inDegreeSet (G.primalHom M) Z`. -/
theorem exists_minimalPrimalCut_decomposition (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) (Z : Finset G.map.Vertex) :
    ∃ Bs : List (Finset G.map.Vertex),
      (∀ W ∈ Bs, G.IsMinimalPrimalCut W) ∧
      Bs.foldr (fun W acc ↦ G.cutEdges W ∪ acc) ∅ = G.cutEdges Z ∧
      G.primalCutFamilyValue M Bs = inDegreeSet (G.primalHom M) Z := by
  suffices hgen : ∀ (n : ℕ) (S : Finset G.map.Vertex), #S = n →
      ∃ Bs : List (Finset G.map.Vertex),
        (∀ W ∈ Bs, G.IsMinimalPrimalCut W) ∧
        Bs.foldr (fun W acc ↦ G.cutEdges W ∪ acc) ∅ = G.cutEdges S ∧
        G.primalCutFamilyValue M Bs = inDegreeSet (G.primalHom M) S from
    hgen #Z Z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn
    by_cases hS : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hS
      obtain ⟨C, hx₀C, hC_sub, hC_conn, hno_cross⟩ := exists_reachComp G hx₀
      let S' := S \ C
      have hlt : #S' < n := by
        rw [← hn]
        exact card_lt_card ⟨sdiff_subset, fun hsub ↦ (mem_sdiff.mp (hsub hx₀)).2 hx₀C⟩
      obtain ⟨Bs_C, hmin_C, hcut_C, hval_C⟩ :=
        exists_minimalPrimalCut_of_induce_connected G M #Cᶜ C rfl hC_conn
      obtain ⟨Bs', hmin', hcut', hval'⟩ := ih #S' hlt S' rfl
      have hdisj : Disjoint C S' := disjoint_sdiff_self_right
      have hunion_CS : C ∪ S' = S := union_sdiff_of_subset hC_sub
      have henter_split : ∀ {u v : G.map.Vertex}, G.toSimpleGraph.Adj u v →
          ((u ∉ C ∧ v ∈ C) ∨ (u ∉ S' ∧ v ∈ S') ↔ u ∉ C ∪ S' ∧ v ∈ C ∪ S') := by
        intro u v hadj
        simp only [mem_union, not_or]
        refine ⟨fun h ↦ ?_, fun ⟨⟨huC, huS'⟩, hv⟩ ↦ ?_⟩
        · rcases h with ⟨huC, hvC⟩ | ⟨huS', hvS'⟩
          · exact ⟨⟨huC, fun huS' ↦ hno_cross hvC huS' hadj.symm⟩, .inl hvC⟩
          · exact ⟨⟨fun huC ↦ hno_cross huC hvS' hadj, huS'⟩, .inr hvS'⟩
        · exact hv.elim (fun hvC ↦ .inl ⟨huC, hvC⟩) (fun hvS' ↦ .inr ⟨huS', hvS'⟩)
      have hcut_split : G.cutEdges C ∪ G.cutEdges S' = G.cutEdges S := by
        rw [← hunion_CS]
        ext e
        obtain ⟨d, rfl⟩ := G.map.edgeOf_surjective e
        rw [mem_union, G.edgeOf_mem_cutEdges_iff, G.edgeOf_mem_cutEdges_iff,
          G.edgeOf_mem_cutEdges_iff]
        have hadj : G.toSimpleGraph.Adj (G.map.vertexOf d) (G.map.vertexOf (G.map.edgeRev d)) :=
          ⟨d, rfl, rfl⟩
        have hs1 := henter_split hadj
        have hs2 := henter_split hadj.symm
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with (h1 | h2) | (h3 | h4)
          exacts [.inl (hs2.mp (.inl h1.symm)).symm, .inr (hs1.mp (.inl h2)),
            .inl (hs2.mp (.inr h3.symm)).symm, .inr (hs1.mp (.inr h4))]
        · rcases h with h1 | h2
          exacts [(hs2.mpr h1.symm).imp (fun h' ↦ .inl h'.symm) (fun h' ↦ .inl h'.symm),
            (hs1.mpr h2).imp .inr .inr]
      have hval_split : inDegreeSet (G.primalHom M) C + inDegreeSet (G.primalHom M) S' =
          inDegreeSet (G.primalHom M) S := by
        rw [← hunion_CS, ← card_arcsEntering_eq_inDegreeSet, ← card_arcsEntering_eq_inDegreeSet,
          ← card_arcsEntering_eq_inDegreeSet]
        have hdisj_in : Disjoint (arcsEntering (G.primalHom M) C)
            (arcsEntering (G.primalHom M) S') :=
          disjoint_left.mpr fun a ha1 ha2 ↦
            disjoint_left.mp hdisj ((mem_arcsEntering_iff _).mp ha1).2
              ((mem_arcsEntering_iff _).mp ha2).2
        rw [← card_union_of_disjoint hdisj_in]
        congr 1
        ext ⟨u, v, d, hp, rfl, rfl⟩
        rw [mem_union, mem_arcsEntering_iff, mem_arcsEntering_iff, mem_arcsEntering_iff]
        exact henter_split ⟨d, rfl, rfl⟩
      have hfold_append : ∀ l₁ l₂ : List (Finset G.map.Vertex),
          (l₁ ++ l₂).foldr (fun W acc ↦ G.cutEdges W ∪ acc) ∅ =
            l₁.foldr (fun W acc ↦ G.cutEdges W ∪ acc) ∅ ∪
              l₂.foldr (fun W acc ↦ G.cutEdges W ∪ acc) ∅ := by
        intro l₁ l₂
        induction l₁ with
        | nil => simp
        | cons a l ih_l =>
          rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih_l, union_assoc]
      refine ⟨Bs_C ++ Bs',
        fun W hW ↦ (List.mem_append.mp hW).elim (hmin_C W) (hmin' W), ?_, ?_⟩
      · rw [hfold_append, hcut_C, hcut', hcut_split]
      · rw [G.primalCutFamilyValue_append, hval_C, hval', hval_split]
    · have hS_eq : S = ∅ := not_nonempty_iff_eq_empty.mp hS
      subst hS_eq
      have hin0 : inDegreeSet (G.primalHom M) ∅ = 0 := by
        have h := G.inDegreeSet_add_outDegreeSet_primalHom_eq_card_cutEdges M ∅
        rw [G.cutEdges_empty, card_empty] at h; omega
      exact ⟨[], fun _ h ↦ absurd h List.not_mem_nil, G.cutEdges_empty.symm, hin0.symm⟩

private theorem mem_foldr_cutEdges_iff (G : PlaneBipartiteGraph.{u})
    (Bs : List (Finset G.map.Vertex)) (e : G.map.Edge) :
    e ∈ Bs.foldr (fun W acc ↦ G.cutEdges W ∪ acc) ∅ ↔ ∃ W ∈ Bs, e ∈ G.cutEdges W := by
  induction Bs with
  | nil => simp
  | cons W Ws ih => simp [ih]

/-- Every primal cut cover `fam` of `U` refines to a minimal primal cut cover `fam'` of `U` with
the exact same `primalCutFamilyValue`. -/
theorem exists_isMinimalPrimalCutCover_eq_value (G : PlaneBipartiteGraph.{u})
    (M : Finset G.map.Edge) {U : Finset G.map.Face} {fam : List (Finset G.map.Vertex)}
    (hfam : G.IsPrimalCutCover U fam) :
    ∃ fam' : List (Finset G.map.Vertex),
      G.IsMinimalPrimalCutCover U fam' ∧
      G.primalCutFamilyValue M fam' = G.primalCutFamilyValue M fam := by
  choose Bs hBs_min hBs_cut hBs_val using G.exists_minimalPrimalCut_decomposition M
  let fam' : List (Finset G.map.Vertex) := fam.flatMap Bs
  have hval : ∀ l : List (Finset G.map.Vertex),
      G.primalCutFamilyValue M (l.flatMap Bs) = G.primalCutFamilyValue M l := by
    intro l
    induction l with
    | nil => rfl
    | cons Z Zs ih =>
      rw [List.flatMap_cons, G.primalCutFamilyValue_append, G.primalCutFamilyValue_cons,
        hBs_val Z, ih]
  refine ⟨fam', ⟨fun W hW ↦ ?_, fun F hFU ↦ ?_⟩, hval fam⟩
  · obtain ⟨Z, _, hWZ⟩ := List.mem_flatMap.mp hW
    exact hBs_min Z W hWZ
  · obtain ⟨Z, hZ_mem, e, he⟩ := hfam F hFU
    obtain ⟨he_cut, he_face⟩ := mem_inter.mp he
    rw [← hBs_cut Z, G.mem_foldr_cutEdges_iff] at he_cut
    obtain ⟨W, hWZ, heW⟩ := he_cut
    exact ⟨W, List.mem_flatMap.mpr ⟨Z, hZ_mem, hWZ⟩, e, mem_inter.mpr ⟨heW, he_face⟩⟩

/-! ### 5. Primal Cut Min-Max Theorems for the Clar Number and Domino Benchmark -/

/-- **Primal cut min-max theorem for `clarNumberWithin`.** In a perfectly matchable plane bipartite
graph `G` with reference perfect matching `M`, `G.clarNumberWithin U` equals the minimum total
value `G.primalCutFamilyValue M fam` of a family of primal cuts intersecting all faces in `U`. -/
theorem clarNumberWithin_eq_min_primalCutCover {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (U : Finset G.map.Face) :
    IsLeast {k : ℕ | ∃ fam : List (Finset G.map.Vertex),
        G.IsPrimalCutCover U fam ∧ G.primalCutFamilyValue M fam = k}
      (G.clarNumberWithin U) := by
  obtain ⟨⟨fam₀, hcov₀, hval₀⟩, _⟩ := G.clarNumberWithin_eq_min_diCircuitFamily hM U
  choose Zs hZs_cov hZs_val using
    fun c : (Σ F : G.map.Face, {γ : TauCeti.ArrowWalk (TauCeti.ResidualHom (G.dualHom M)) F F //
      IsDiCircuitWalk (TauCeti.ResidualHom (G.dualHom M)) γ}) ↦
        G.exists_primalCutFamily_of_isDiCircuitWalk hM c.2.2
  let fam : List (Finset G.map.Vertex) := fam₀.flatMap Zs
  have hcov : G.IsPrimalCutCover U fam := by
    intro F hFU
    have hpos : 1 ≤ (fam₀.filter fun c ↦ F ∈ c.2.1.vertices).length := by
      have h1 := (isDiCircuitFamilyCover_iff_mem_vertices (G.dualHom M)).mp hcov₀ F
      simpa [hFU] using h1
    obtain ⟨c, hc_filt⟩ := List.exists_mem_of_length_pos hpos
    obtain ⟨hc_mem, hFc⟩ := List.mem_filter.mp hc_filt
    obtain ⟨Z, hZ_mem, hint⟩ := hZs_cov c F (of_decide_eq_true hFc)
    exact ⟨Z, List.mem_flatMap.mpr ⟨c, hc_mem, hZ_mem⟩, hint⟩
  have hval_le : G.primalCutFamilyValue M fam ≤ circuitFamilyAValueSum (G.dualHom M) fam₀ := by
    dsimp only [fam]
    clear hcov hval₀ hcov₀
    induction fam₀ with
    | nil => simp
    | cons c cs ih =>
      rw [List.flatMap_cons, G.primalCutFamilyValue_append, circuitFamilyAValueSum_cons]
      exact Nat.add_le_add (hZs_val c) ih
  have hval_eq : G.primalCutFamilyValue M fam = G.clarNumberWithin U :=
    le_antisymm (hval_le.trans_eq hval₀) (G.clarNumberWithin_le_primalCutFamilyValue hM hcov)
  exact ⟨⟨fam, hcov, hval_eq⟩,
    fun _ ⟨fam', hcov', hEq⟩ ↦ hEq ▸ G.clarNumberWithin_le_primalCutFamilyValue hM hcov'⟩

/-- **Minimal primal cut min-max theorem for `clarNumberWithin`.** In a perfectly matchable plane
bipartite graph `G` with reference perfect matching `M`, `G.clarNumberWithin U` equals the minimum
total value `G.primalCutFamilyValue M fam` of a family of minimal primal cuts intersecting all
faces in `U`. -/
theorem clarNumberWithin_eq_min_minimalPrimalCutCover {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (U : Finset G.map.Face) :
    IsLeast {k : ℕ | ∃ fam : List (Finset G.map.Vertex),
        G.IsMinimalPrimalCutCover U fam ∧ G.primalCutFamilyValue M fam = k}
      (G.clarNumberWithin U) := by
  obtain ⟨⟨fam, hcov, hval⟩, _⟩ := G.clarNumberWithin_eq_min_primalCutCover hM U
  obtain ⟨fam', hmin', hval'⟩ := G.exists_isMinimalPrimalCutCover_eq_value M hcov
  exact ⟨⟨fam', hmin', hval'.trans hval⟩,
    fun _ ⟨fam'', hmin'', hEq⟩ ↦ hEq ▸ G.clarNumberWithin_le_primalCutFamilyValue hM hmin''.2⟩

/-- **Primal cut min-max theorem for the Clar number.** In a perfectly matchable plane bipartite
graph `G` with reference perfect matching `M`, `G.clarNumber` equals the minimum total value of a
family of primal cuts intersecting all bounded faces `G.innerFaces`. -/
theorem clarNumber_eq_min_primalCutCover {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) :
    IsLeast {k : ℕ | ∃ fam : List (Finset G.map.Vertex),
        G.IsPrimalCutCover G.innerFaces fam ∧ G.primalCutFamilyValue M fam = k}
      G.clarNumber :=
  G.clarNumberWithin_eq_min_primalCutCover hM G.innerFaces

/-- **Minimal primal cut min-max theorem for the Clar number.** In a perfectly matchable plane
bipartite graph `G` with reference perfect matching `M`, `G.clarNumber` equals the minimum total
value of a family of minimal primal cuts (bonds) intersecting all bounded faces `G.innerFaces`. -/
theorem clarNumber_eq_min_minimalPrimalCutCover {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) :
    IsLeast {k : ℕ | ∃ fam : List (Finset G.map.Vertex),
        G.IsMinimalPrimalCutCover G.innerFaces fam ∧ G.primalCutFamilyValue M fam = k}
      G.clarNumber :=
  G.clarNumberWithin_eq_min_minimalPrimalCutCover hM G.innerFaces

end PlaneBipartiteGraph

/-- Concrete benchmark verification on `dominoPlaneGraph` with `dominoCenterMatching`: both the
minimum primal cut cover value and the minimum minimal-primal-cut (bond) cover value over
`dominoPlaneGraph.innerFaces` equal `1`. -/
theorem dominoPlaneGraph_clarNumber_primalCut :
    IsLeast {k : ℕ | ∃ fam : List (Finset dominoPlaneGraph.map.Vertex),
        dominoPlaneGraph.IsPrimalCutCover dominoPlaneGraph.innerFaces fam ∧
          dominoPlaneGraph.primalCutFamilyValue dominoCenterMatching fam = k} 1 ∧
    IsLeast {k : ℕ | ∃ fam : List (Finset dominoPlaneGraph.map.Vertex),
        dominoPlaneGraph.IsMinimalPrimalCutCover dominoPlaneGraph.innerFaces fam ∧
          dominoPlaneGraph.primalCutFamilyValue dominoCenterMatching fam = k} 1 := by
  have h1 :=
    dominoPlaneGraph.clarNumber_eq_min_primalCutCover isPerfectMatching_dominoCenterMatching
  have h2 :=
    dominoPlaneGraph.clarNumber_eq_min_minimalPrimalCutCover isPerfectMatching_dominoCenterMatching
  rw [clarNumber_dominoPlaneGraph] at h1 h2
  exact ⟨h1, h2⟩

end Papers.arxiv_2307_03285
