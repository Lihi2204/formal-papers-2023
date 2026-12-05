module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henry-Louis de Kergorlay and Desmond John Higham, "Connectivity of Random Geometric Hypergraphs",
arXiv:2309.09305 (v1), https://arxiv.org/abs/2309.09305. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Probability.PointProcess.EuclideanPointConfig

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bipartite-Hypergraph Equivalence and the Random Geometric Hypergraph Model

This module formalizes the bipartite-graph/hypergraph equivalence from Section 2 and the random
geometric hypergraph model $G(n_1, n_2, r)$ from Section 3 of de Kergorlay and Higham,
*Connectivity of Random Geometric Hypergraphs* (`arXiv:2309.09305v1`).

## Main declarations

- **Bipartite incidence graph & induced hypergraph**:
  - `SimpleGraph.bipartiteGraph`, `SimpleGraph.bipartiteGraphColoring`,
    `SimpleGraph.isBipartite_bipartiteGraph`, `SimpleGraph.bipartiteGraph_mono`.
  - `Hypergraph.ofBipartiteRel`, `Hypergraph.isConnected_ofBipartiteRel_mono`,
    `Hypergraph.isConnected_ofBipartiteRel_iff_of_equiv`, `MultiHypergraph.ofBipartiteRel`,
    `MultiHypergraph.leviGraphOfBipartiteRelIso`,
    `MultiHypergraph.leviGraph_ofBipartiteRel_connected_iff`,
    `MultiHypergraph.leviGraph_ofBipartiteRel_connected_iff_isConnected`.
  - `SimpleGraph.bipartiteGraph_reachable_inl_iff`,
    `SimpleGraph.connected_bipartiteGraph_iff_isConnected_ofBipartiteRel`,
    `Hypergraph.isConnected_ofBipartiteRel_of_connected_bipartiteGraph`.
  - Concrete Figure 1 example: `Hypergraph.fig1R`, `Hypergraph.fig1BipartiteGraph`,
    `Hypergraph.fig1Hypergraph`, `Hypergraph.fig1Hypergraph_edgeSet`,
    `Hypergraph.not_isConnected_fig1Hypergraph`, `Hypergraph.not_connected_fig1BipartiteGraph`.
- **Geometric bipartite graph, density intensity measure, & Definition 1**:
  - `SimpleGraph.geomBipartiteGraph`, `SimpleGraph.geomBipartiteGraph_mono`,
    `SimpleGraph.connected_geomBipartiteGraph_mono`,
    `SimpleGraph.isBipartite_geomBipartiteGraph`.
  - `Hypergraph.geomInducedHypergraph`, `Hypergraph.isConnected_geomInducedHypergraph_mono`,
    `Hypergraph.connected_geomBipartiteGraph_iff_isConnected_geomInducedHypergraph`,
    `Hypergraph.isConnected_geomInducedHypergraph_of_connected_geomBipartiteGraph`.
  - `MeasureTheory.densityMeasure`, `MeasureTheory.densityMeasure_apply`,
    `MeasureTheory.densityMeasure_compl_eq_zero`,
    `MeasureTheory.isProbabilityMeasure_densityMeasure`,
    `MeasureTheory.isProbabilityMeasure_densityMeasure_of_integral`,
    `MeasureTheory.nullSingletonClass_densityMeasure`,
    `MeasureTheory.ofReal_mul_volume_le_densityMeasure`, `MeasureTheory.densityMeasure_real_ge`.
  - `ProbabilityTheory.randomGeomHypergraphLaw`,
    `ProbabilityTheory.isProbabilityMeasure_randomGeomHypergraphLaw`,
    `ProbabilityTheory.ae_pts_subset_of_measure_compl_eq_zero`,
    `ProbabilityTheory.ae_pts_subset_randomGeomHypergraphLaw`.
- **Measurability of connectedness events**:
  - `ProbabilityTheory.measurableSet_pts_subset_of_measurableSet`,
    `ProbabilityTheory.measurableSet_pts_subset_of_isOpen`,
    `ProbabilityTheory.measurable_tsum_distinctTuples_prod`,
    `ProbabilityTheory.measurableSet_connected_geomBipartiteGraph_window`,
    `ProbabilityTheory.measurableSet_subset_and_connected_geomBipartiteGraph`,
    `ProbabilityTheory.nullMeasurableSet_connected_geomBipartiteGraph`,
    `ProbabilityTheory.measure_connected_geomBipartiteGraph_eq_window`,
    `ProbabilityTheory.measurableSet_isConnected_geomInducedHypergraph_window`,
    `ProbabilityTheory.measurableSet_subset_and_isConnected_geomInducedHypergraph`,
    `ProbabilityTheory.nullMeasurableSet_isConnected_geomInducedHypergraph`,
    `ProbabilityTheory.measure_isConnected_geomInducedHypergraph_eq_window`.
- **Non-vacuity witnesses**:
  - `Hypergraph.exists_connected_geomBipartiteGraph_euclidean`,
    `Hypergraph.exists_not_connected_geomBipartiteGraph_euclidean`,
    `ProbabilityTheory.exists_randomGeomHypergraphLaw_densityMeasure_unitCube`.

## Source correspondence

- `RandomGeomHypergraph.tex`:
  - Section 2 (lines 211–266, `\label{sec:model}`): `SimpleGraph.bipartiteGraph`,
    `Hypergraph.ofBipartiteRel`, `MultiHypergraph.ofBipartiteRel`,
    `SimpleGraph.connected_bipartiteGraph_iff_isConnected_ofBipartiteRel`,
    `Hypergraph.isConnected_ofBipartiteRel_of_connected_bipartiteGraph`.
  - Figure 1 (`\label{fig:rgh}`, lines 245–259): `Hypergraph.fig1R`,
    `Hypergraph.fig1BipartiteGraph`, `Hypergraph.fig1Hypergraph`,
    `Hypergraph.fig1Hypergraph_edgeSet`.
  - Section 3, Definition 1 (`defn`, lines 349–357): `SimpleGraph.geomBipartiteGraph`,
    `Hypergraph.geomInducedHypergraph`, `MeasureTheory.densityMeasure`,
    `ProbabilityTheory.randomGeomHypergraphLaw`, and event measurability.

-/

set_option linter.style.longFile 1700

@[expose] public section

noncomputable section

open Bornology MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_09305

/-! ### 1. Bipartite Incidence Graphs and Induced Hypergraphs -/

namespace SimpleGraph

section BipartiteRelation

variable {α β : Type*}

/-- The undirected bipartite simple graph on `α ⊕ β` determined by a relation `R : α → β → Prop`,
joining `Sum.inl a` and `Sum.inr b` if and only if `R a b`. -/
def bipartiteGraph (R : α → β → Prop) : _root_.SimpleGraph (α ⊕ β) where
  Adj
    | Sum.inl a, Sum.inr b => R a b
    | Sum.inr b, Sum.inl a => R a b
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.bipartiteGraph`. -/
lemma bipartiteGraph_def (R : α → β → Prop) :
    (bipartiteGraph R).Adj = fun u v ↦ match u, v with
      | Sum.inl a, Sum.inr b => R a b
      | Sum.inr b, Sum.inl a => R a b
      | _, _ => False := rfl

/-- `Sum.inl a` and `Sum.inr b` are adjacent in `bipartiteGraph R` iff `R a b`. -/
@[simp, grind =]
theorem bipartiteGraph_adj_inl_inr (R : α → β → Prop) (a : α) (b : β) :
    (bipartiteGraph R).Adj (Sum.inl a) (Sum.inr b) ↔ R a b := Iff.rfl

/-- `Sum.inr b` and `Sum.inl a` are adjacent in `bipartiteGraph R` iff `R a b`. -/
@[simp, grind =]
theorem bipartiteGraph_adj_inr_inl (R : α → β → Prop) (b : β) (a : α) :
    (bipartiteGraph R).Adj (Sum.inr b) (Sum.inl a) ↔ R a b := Iff.rfl

/-- No two left vertices `Sum.inl a₁` and `Sum.inl a₂` are adjacent in `bipartiteGraph R`. -/
@[simp]
theorem not_bipartiteGraph_adj_inl_inl (R : α → β → Prop) (a₁ a₂ : α) :
    ¬ (bipartiteGraph R).Adj (Sum.inl a₁) (Sum.inl a₂) := id

/-- No two right vertices `Sum.inr b₁` and `Sum.inr b₂` are adjacent in `bipartiteGraph R`. -/
@[simp]
theorem not_bipartiteGraph_adj_inr_inr (R : α → β → Prop) (b₁ b₂ : β) :
    ¬ (bipartiteGraph R).Adj (Sum.inr b₁) (Sum.inr b₂) := id

/-- Adjacency in `SimpleGraph.bipartiteGraph R` as an explicit disjunction. -/
theorem bipartiteGraph_adj_iff (R : α → β → Prop) (u v : α ⊕ β) :
    (bipartiteGraph R).Adj u v ↔
      (∃ a b, u = Sum.inl a ∧ v = Sum.inr b ∧ R a b) ∨
      (∃ b a, u = Sum.inr b ∧ v = Sum.inl a ∧ R a b) := by
  cases u <;> cases v <;> simp

/-- Decidability of adjacency in `SimpleGraph.bipartiteGraph R` from decidability of `R`. -/
instance instDecidableRelBipartiteGraphAdj (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    DecidableRel (bipartiteGraph R).Adj
  | Sum.inl a, Sum.inr b => decidable_of_iff (R a b) (bipartiteGraph_adj_inl_inr R a b).symm
  | Sum.inr b, Sum.inl a => decidable_of_iff (R a b) (bipartiteGraph_adj_inr_inl R b a).symm
  | Sum.inl a₁, Sum.inl a₂ =>
    decidable_of_iff False ⟨False.elim, not_bipartiteGraph_adj_inl_inl R a₁ a₂⟩
  | Sum.inr b₁, Sum.inr b₂ =>
    decidable_of_iff False ⟨False.elim, not_bipartiteGraph_adj_inr_inr R b₁ b₂⟩

/-- Canonical `Bool`-coloring of `SimpleGraph.bipartiteGraph R` assigning `false` to `Sum.inl`
and `true` to `Sum.inr`. -/
def bipartiteGraphColoring (R : α → β → Prop) : (bipartiteGraph R).Coloring Bool :=
  _root_.SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) fun {u v} hadj ↦ by
    cases u <;> cases v <;> simp_all

/-- Definitional unfolding of the color map of `SimpleGraph.bipartiteGraphColoring`. -/
lemma bipartiteGraphColoring_def (R : α → β → Prop) :
    (bipartiteGraphColoring R : α ⊕ β → Bool) = Sum.elim (fun _ ↦ false) (fun _ ↦ true) := rfl

/-- `bipartiteGraphColoring R` sends `Sum.inl a` to `false`. -/
@[simp, grind =] theorem bipartiteGraphColoring_apply_inl (R : α → β → Prop) (a : α) :
    bipartiteGraphColoring R (Sum.inl a) = false := rfl

/-- `bipartiteGraphColoring R` sends `Sum.inr b` to `true`. -/
@[simp, grind =] theorem bipartiteGraphColoring_apply_inr (R : α → β → Prop) (b : β) :
    bipartiteGraphColoring R (Sum.inr b) = true := rfl

/-- Every `SimpleGraph.bipartiteGraph R` is bipartite (`2`-colorable). -/
theorem isBipartite_bipartiteGraph (R : α → β → Prop) : (bipartiteGraph R).IsBipartite := by
  simpa using (bipartiteGraphColoring R).colorable

/-- Monotonicity of `SimpleGraph.bipartiteGraph` under pointwise implication of incidence
relations. -/
theorem bipartiteGraph_mono {R₁ R₂ : α → β → Prop} (h : ∀ a b, R₁ a b → R₂ a b) :
    bipartiteGraph R₁ ≤ bipartiteGraph R₂ := fun u v huv ↦ by cases u <;> cases v <;> simp_all

end BipartiteRelation

end SimpleGraph

namespace Hypergraph

open _root_.Hypergraph

section BipartiteRelation

variable {α β : Type*}

/-- The hypergraph on `α` induced by a bipartite incidence relation `R : α → β → Prop`, with
`vertexSet = Set.univ` and one hyperedge `{a : α | R a b}` for each center `b : β`. -/
def ofBipartiteRel (R : α → β → Prop) : _root_.Hypergraph α where
  vertexSet := Set.univ
  edgeSet := {e : Set α | ∃ b : β, e = {a : α | R a b}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.ofBipartiteRel`. -/
lemma ofBipartiteRel_def (R : α → β → Prop) :
    ofBipartiteRel R =
      ⟨Set.univ, {e : Set α | ∃ b : β, e = {a : α | R a b}}, fun _ _ ↦ Set.subset_univ _⟩ := rfl

/-- The vertex set of `Hypergraph.ofBipartiteRel R` is `Set.univ`. -/
@[simp, grind =]
theorem ofBipartiteRel_vertexSet (R : α → β → Prop) : V(ofBipartiteRel R) = Set.univ := rfl

/-- The hyperedge set of `Hypergraph.ofBipartiteRel R` consists of all sets `{a : α | R a b}`. -/
theorem ofBipartiteRel_edgeSet (R : α → β → Prop) :
    E(ofBipartiteRel R) = {e : Set α | ∃ b : β, e = {a : α | R a b}} := rfl

/-- Membership characterization for `E(Hypergraph.ofBipartiteRel R)`. -/
@[simp, grind =]
theorem mem_ofBipartiteRel_edgeSet_iff {R : α → β → Prop} {e : Set α} :
    e ∈ E(ofBipartiteRel R) ↔ ∃ b : β, e = {a : α | R a b} := Iff.rfl

/-- Two vertices `u, v : α` are adjacent in `ofBipartiteRel R` iff some `b : β` relates to both. -/
@[simp, grind =]
theorem ofBipartiteRel_adj_iff {R : α → β → Prop} {u v : α} :
    (ofBipartiteRel R).Adj u v ↔ ∃ b : β, R u b ∧ R v b := by
  refine ⟨fun ⟨e, he, hu, hv⟩ ↦ ?_, fun ⟨b, hu, hv⟩ ↦ ?_⟩
  · rw [mem_ofBipartiteRel_edgeSet_iff] at he
    obtain ⟨b, rfl⟩ := he
    exact ⟨b, hu, hv⟩
  · exact ⟨{a : α | R a b}, mem_ofBipartiteRel_edgeSet_iff.mpr ⟨b, rfl⟩, hu, hv⟩

/-- Monotonicity of `Hypergraph.VertReachable` in `Hypergraph.ofBipartiteRel` under pointwise
implication of incidence relations. -/
theorem ofBipartiteRel_vertReachable_mono {R₁ R₂ : α → β → Prop}
    (h : ∀ a b, R₁ a b → R₂ a b) {u v : α} (hr : (ofBipartiteRel R₁).VertReachable u v) :
    (ofBipartiteRel R₂).VertReachable u v := by
  rw [vertReachable_def] at hr ⊢
  obtain ⟨-, -, hrel⟩ := hr
  refine ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩
  induction hrel with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨c, ha, hb⟩ := ofBipartiteRel_adj_iff.mp hab
    exact ih.tail (ofBipartiteRel_adj_iff.mpr ⟨c, h a c ha, h b c hb⟩)

/-- Monotonicity of connectedness of `Hypergraph.ofBipartiteRel` under pointwise implication of
incidence relations. -/
theorem isConnected_ofBipartiteRel_mono {R₁ R₂ : α → β → Prop}
    (h : ∀ a b, R₁ a b → R₂ a b) (hc : (ofBipartiteRel R₁).IsConnected) :
    (ofBipartiteRel R₂).IsConnected := by
  rw [isConnected_def] at hc ⊢
  refine ⟨by simpa only [ofBipartiteRel_vertexSet] using hc.1, fun u _ v _ ↦ ?_⟩
  exact ofBipartiteRel_vertReachable_mono h (hc.2 (Set.mem_univ u) (Set.mem_univ v))

/-- Connectedness of `Hypergraph.ofBipartiteRel` is invariant under equivalences preserving the
incidence relation. -/
theorem isConnected_ofBipartiteRel_iff_of_equiv {α₁ α₂ β₁ β₂ : Type*}
    {R₁ : α₁ → β₁ → Prop} {R₂ : α₂ → β₂ → Prop}
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) (hR : ∀ a b, R₁ a b ↔ R₂ (e₁ a) (e₂ b)) :
    (ofBipartiteRel R₁).IsConnected ↔ (ofBipartiteRel R₂).IsConnected := by
  have hadj {x y : α₁} : (ofBipartiteRel R₁).Adj x y ↔ (ofBipartiteRel R₂).Adj (e₁ x) (e₁ y) := by
    simp only [ofBipartiteRel_adj_iff]
    exact ⟨fun ⟨b, hx, hy⟩ ↦ ⟨e₂ b, (hR x b).mp hx, (hR y b).mp hy⟩,
      fun ⟨b', hx, hy⟩ ↦ ⟨e₂.symm b', (hR x _).mpr (by simpa using hx),
        (hR y _).mpr (by simpa using hy)⟩⟩
  have hfwd {u v : α₁} (h : Relation.ReflTransGen (ofBipartiteRel R₁).Adj u v) :
      Relation.ReflTransGen (ofBipartiteRel R₂).Adj (e₁ u) (e₁ v) := by
    induction h with
    | refl => exact .refl
    | @tail x y _ hxy ih => exact ih.tail (hadj.mp hxy)
  have hbwd {x y : α₂} (h : Relation.ReflTransGen (ofBipartiteRel R₂).Adj x y) :
      Relation.ReflTransGen (ofBipartiteRel R₁).Adj (e₁.symm x) (e₁.symm y) := by
    induction h with
    | refl => exact .refl
    | @tail w z _ hwz ih => exact ih.tail (hadj.mpr (by simpa using hwz))
  rw [isConnected_def, isConnected_def]
  refine ⟨fun ⟨⟨a₀, _⟩, hconn⟩ ↦ ⟨⟨e₁ a₀, Set.mem_univ _⟩, fun u _ v _ ↦ ?_⟩,
    fun ⟨⟨b₀, _⟩, hconn⟩ ↦ ⟨⟨e₁.symm b₀, Set.mem_univ _⟩, fun u _ v _ ↦ ?_⟩⟩
  · have hc := hconn (Set.mem_univ (e₁.symm u)) (Set.mem_univ (e₁.symm v))
    rw [vertReachable_def] at hc ⊢
    exact ⟨Set.mem_univ _, Set.mem_univ _, by simpa using hfwd hc.2.2⟩
  · have hc := hconn (Set.mem_univ (e₁ u)) (Set.mem_univ (e₁ v))
    rw [vertReachable_def] at hc ⊢
    exact ⟨Set.mem_univ _, Set.mem_univ _, by simpa using hbwd hc.2.2⟩

end BipartiteRelation

end Hypergraph

namespace MultiHypergraph

open _root_.MultiHypergraph

section BipartiteRelation

variable {α β : Type*}

/-- The edge-indexed finite multi-hypergraph on vertex set `A : Finset α` and edge-index set
`B : Finset β` induced by `R : α → β → Prop`, retaining multiplicity across distinct centers
`b ∈ B` that induce the same vertex subset. -/
noncomputable def ofBipartiteRel (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    _root_.MultiHypergraph α β where
  verts := A
  edges := B
  inc b := by
    classical
    exact if b ∈ B then A.filter (fun a ↦ R a b) else ∅
  inc_subset_verts b hb := by
    classical
    rw [ite_eq_left hb]
    exact Finset.filter_subset _ _
  inc_eq_empty_of_notMem b hb := by
    classical
    rw [ite_eq_right hb]

/-- Definitional unfolding of `MultiHypergraph.ofBipartiteRel`. -/
lemma ofBipartiteRel_def (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (ofBipartiteRel A B R).verts = A ∧
      (ofBipartiteRel A B R).edges = B ∧
      ∀ b, (ofBipartiteRel A B R).inc b = by
        classical
        exact if b ∈ B then A.filter (fun a ↦ R a b) else ∅ := ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The vertex set of `MultiHypergraph.ofBipartiteRel A B R` is `A`. -/
@[simp, grind =]
theorem ofBipartiteRel_verts (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (ofBipartiteRel A B R).verts = A := rfl

/-- The edge-index set of `MultiHypergraph.ofBipartiteRel A B R` is `B`. -/
@[simp, grind =]
theorem ofBipartiteRel_edges (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (ofBipartiteRel A B R).edges = B := rfl

/-- Membership characterization for the incident vertices of `b` in
`MultiHypergraph.ofBipartiteRel A B R`. -/
@[simp, grind =]
theorem mem_ofBipartiteRel_inc_iff {A : Finset α} {B : Finset β} {R : α → β → Prop}
    {a : α} {b : β} :
    a ∈ (ofBipartiteRel A B R).inc b ↔ b ∈ B ∧ a ∈ A ∧ R a b := by
  classical
  change a ∈ (if b ∈ B then A.filter (fun x ↦ R x b) else ∅) ↔ _
  by_cases hb : b ∈ B
  · simp [hb]
  · simp [hb]

/-- Graph isomorphism between the Levi incidence graph of `MultiHypergraph.ofBipartiteRel A B R`
and `SimpleGraph.bipartiteGraph (fun (a : A) (b : B) ↦ R a.1 b.1)`. -/
def leviGraphOfBipartiteRelIso (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (ofBipartiteRel A B R).leviGraph ≃g
      SimpleGraph.bipartiteGraph (fun (a : A) (b : B) ↦ R a.1 b.1) where
  toFun
    | Sum.inl a => Sum.inl ⟨a.1, a.2⟩
    | Sum.inr b => Sum.inr ⟨b.1, b.2⟩
  invFun
    | Sum.inl a => Sum.inl ⟨a.1, a.2⟩
    | Sum.inr b => Sum.inr ⟨b.1, b.2⟩
  left_inv u := by cases u <;> rfl
  right_inv v := by cases v <;> rfl
  map_rel_iff' {u v} := by
    cases u with
    | inl a =>
      cases v with
      | inl a' =>
        change (SimpleGraph.bipartiteGraph _).Adj (Sum.inl _) (Sum.inl _) ↔ _
        simp only [SimpleGraph.not_bipartiteGraph_adj_inl_inl, not_leviGraph_adj_inl_inl]
      | inr b =>
        change (SimpleGraph.bipartiteGraph _).Adj (Sum.inl _) (Sum.inr _) ↔ _
        rw [SimpleGraph.bipartiteGraph_adj_inl_inr, leviGraph_adj_inl_inr,
          mem_ofBipartiteRel_inc_iff]
        exact ⟨fun h ↦ ⟨b.2, a.2, h⟩, fun h ↦ h.2.2⟩
    | inr b =>
      cases v with
      | inl a =>
        change (SimpleGraph.bipartiteGraph _).Adj (Sum.inr _) (Sum.inl _) ↔ _
        rw [SimpleGraph.bipartiteGraph_adj_inr_inl, leviGraph_adj_inr_inl,
          mem_ofBipartiteRel_inc_iff]
        exact ⟨fun h ↦ ⟨b.2, a.2, h⟩, fun h ↦ h.2.2⟩
      | inr b' =>
        change (SimpleGraph.bipartiteGraph _).Adj (Sum.inr _) (Sum.inr _) ↔ _
        simp only [SimpleGraph.not_bipartiteGraph_adj_inr_inr, not_leviGraph_adj_inr_inr]

/-- Connectivity of the Levi incidence graph of `MultiHypergraph.ofBipartiteRel A B R` coincides
with connectivity of `SimpleGraph.bipartiteGraph (fun (a : A) (b : B) ↦ R a.1 b.1)`. -/
theorem leviGraph_ofBipartiteRel_connected_iff (A : Finset α) (B : Finset β)
    (R : α → β → Prop) :
    (ofBipartiteRel A B R).leviGraph.Connected ↔
      (SimpleGraph.bipartiteGraph (fun (a : A) (b : B) ↦ R a.1 b.1)).Connected :=
  (leviGraphOfBipartiteRelIso A B R).connected_iff

end BipartiteRelation

end MultiHypergraph

/-! ### 2. Exact Connectivity Equivalence and Figure 1 Witness -/

namespace SimpleGraph

section ConnectivityEquivalence

variable {α β : Type*}

/-- Reachability between `Sum.inl u` and `Sum.inl v` in `SimpleGraph.bipartiteGraph R` coincides
with vertex reachability between `u` and `v` in `Hypergraph.ofBipartiteRel R`. -/
theorem bipartiteGraph_reachable_inl_iff (R : α → β → Prop) (u v : α) :
    (bipartiteGraph R).Reachable (Sum.inl u) (Sum.inl v) ↔
      (Hypergraph.ofBipartiteRel R).VertReachable u v := by
  constructor
  · rintro ⟨p⟩
    suffices h : ∀ (n : ℕ) {u v : α} (q : (bipartiteGraph R).Walk (Sum.inl u) (Sum.inl v)),
        q.length = n → (Hypergraph.ofBipartiteRel R).VertReachable u v from h p.length p rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v q hq
      cases q with
      | nil => exact _root_.Hypergraph.VertReachable.refl (Set.mem_univ u)
      | @cons _ y _ h1 q1 =>
        cases y with
        | inl a => exact False.elim ((not_bipartiteGraph_adj_inl_inl R u a) h1)
        | inr b =>
          cases q1 with
          | @cons _ z _ h2 q2 =>
            cases z with
            | inr b' => exact False.elim ((not_bipartiteGraph_adj_inr_inr R b b') h2)
            | inl w =>
              have hlen : q2.length < n := by
                subst hq; simp only [_root_.SimpleGraph.Walk.length_cons]; omega
              have hadj : (Hypergraph.ofBipartiteRel R).Adj u w :=
                (Hypergraph.ofBipartiteRel_adj_iff).mpr
                  ⟨b, (bipartiteGraph_adj_inl_inr R u b).mp h1,
                    (bipartiteGraph_adj_inr_inl R b w).mp h2⟩
              exact (_root_.Hypergraph.VertReachable.of_adj hadj).trans (ih q2.length hlen q2 rfl)
  · intro h
    rw [_root_.Hypergraph.vertReachable_def] at h
    obtain ⟨-, -, hrel⟩ := h
    induction hrel with
    | refl => exact _root_.SimpleGraph.Reachable.rfl
    | @tail x y _ hadj ih =>
      obtain ⟨b, hx, hy⟩ := (Hypergraph.ofBipartiteRel_adj_iff).mp hadj
      exact ih.trans (((bipartiteGraph_adj_inl_inr R x b).mpr hx).reachable.trans
        ((bipartiteGraph_adj_inr_inl R b y).mpr hy).reachable)

/-- **Bipartite-hypergraph connectivity equivalence**: when `α` is nonempty and every
hyperedge center `b : β` has at least one incident vertex `a : α`, `SimpleGraph.bipartiteGraph R` is
connected if and only if `Hypergraph.ofBipartiteRel R` is connected. -/
theorem connected_bipartiteGraph_iff_isConnected_ofBipartiteRel (R : α → β → Prop)
    (hα : Nonempty α) (hcov : ∀ b : β, ∃ a : α, R a b) :
    (bipartiteGraph R).Connected ↔ (Hypergraph.ofBipartiteRel R).IsConnected := by
  have hne_sum : Nonempty (α ⊕ β) := hα.map Sum.inl
  have hne_V : (Hypergraph.ofBipartiteRel R).vertexSet.Nonempty := by
    rw [Hypergraph.ofBipartiteRel_vertexSet]; exact Set.univ_nonempty
  constructor
  · intro hc
    rw [_root_.Hypergraph.isConnected_def]
    exact ⟨hne_V, fun u _ v _ ↦
      (bipartiteGraph_reachable_inl_iff R u v).mp (hc (Sum.inl u) (Sum.inl v))⟩
  · intro hc
    rw [_root_.Hypergraph.isConnected_def] at hc
    refine ⟨fun x y ↦ ?_⟩
    have hlift : ∀ z : α ⊕ β, ∃ a : α, (bipartiteGraph R).Reachable z (Sum.inl a) := by
      rintro (a | b)
      · exact ⟨a, _root_.SimpleGraph.Reachable.rfl⟩
      · obtain ⟨a, ha⟩ := hcov b
        exact ⟨a, ((bipartiteGraph_adj_inr_inl R b a).mpr ha).reachable⟩
    obtain ⟨ax, hax⟩ := hlift x
    obtain ⟨ay, hay⟩ := hlift y
    exact hax.trans (((bipartiteGraph_reachable_inl_iff R ax ay).mpr
      (hc.2 (Set.mem_univ ax) (Set.mem_univ ay))).trans hay.symm)

end ConnectivityEquivalence

end SimpleGraph

/-- When `A` is nonempty and every center `b ∈ B` meets some `a ∈ A`, the Levi graph of
`MultiHypergraph.ofBipartiteRel A B R` is connected iff the induced hypergraph on `A` is
connected. -/
theorem MultiHypergraph.leviGraph_ofBipartiteRel_connected_iff_isConnected {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) (hA : A.Nonempty)
    (hcov : ∀ b : B, ∃ a : A, R a.1 b.1) :
    (MultiHypergraph.ofBipartiteRel A B R).leviGraph.Connected ↔
      (Hypergraph.ofBipartiteRel (fun (a : A) (b : B) ↦ R a.1 b.1)).IsConnected :=
  (MultiHypergraph.leviGraph_ofBipartiteRel_connected_iff A B R).trans
    (SimpleGraph.connected_bipartiteGraph_iff_isConnected_ofBipartiteRel _
      (let ⟨a, ha⟩ := hA; ⟨⟨a, ha⟩⟩) hcov)

namespace Hypergraph

open _root_.Hypergraph

/-- If `SimpleGraph.bipartiteGraph R` is connected and `α` is nonempty, then the induced hypergraph
`Hypergraph.ofBipartiteRel R` is connected (without explicitly assuming the coverage condition,
since connectivity of `bipartiteGraph R` forces every center `b : β` to reach `Sum.inl a₀`). -/
theorem isConnected_ofBipartiteRel_of_connected_bipartiteGraph {α β : Type*} (R : α → β → Prop)
    (hc : (SimpleGraph.bipartiteGraph R).Connected) (hα : Nonempty α) :
    (ofBipartiteRel R).IsConnected := by
  rw [isConnected_def]
  refine ⟨by rw [ofBipartiteRel_vertexSet]; exact Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
  exact (SimpleGraph.bipartiteGraph_reachable_inl_iff R u v).mp (hc (Sum.inl u) (Sum.inl v))

/-! #### Figure 1 Example (`\label{fig:rgh}`) -/

/-- Concrete bipartite incidence relation on `Fin 7` vertices and `Fin 4` hyperedge centers
inducing the hyperedges `{0}`, `{1, 2}`, `{3, 4, 5, 6}`, and `{4, 5, 6}` (0-indexed representation
of `{1}, {2, 3}, {4, 5, 6, 7}, {5, 6, 7}`). -/
def fig1R (a : Fin 7) (b : Fin 4) : Prop :=
  (b = 0 ∧ a = 0) ∨
  (b = 1 ∧ (a = 1 ∨ a = 2)) ∨
  (b = 2 ∧ (a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6)) ∨
  (b = 3 ∧ (a = 4 ∨ a = 5 ∨ a = 6))

/-- Definitional unfolding of `Hypergraph.fig1R`. -/
lemma fig1R_def (a : Fin 7) (b : Fin 4) :
    fig1R a b ↔
      (b = 0 ∧ a = 0) ∨
      (b = 1 ∧ (a = 1 ∨ a = 2)) ∨
      (b = 2 ∧ (a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6)) ∨
      (b = 3 ∧ (a = 4 ∨ a = 5 ∨ a = 6)) := Iff.rfl

/-- Decidability of `Hypergraph.fig1R`. -/
instance instDecidableRelFig1R : DecidableRel fig1R := fun a b ↦
  decidable_of_iff _ (fig1R_def a b).symm

/-- The bipartite simple graph induced by `Hypergraph.fig1R` on `Fin 7 ⊕ Fin 4`. -/
def fig1BipartiteGraph : _root_.SimpleGraph (Fin 7 ⊕ Fin 4) :=
  SimpleGraph.bipartiteGraph fig1R

/-- Definitional unfolding of `Hypergraph.fig1BipartiteGraph`. -/
lemma fig1BipartiteGraph_def : fig1BipartiteGraph = SimpleGraph.bipartiteGraph fig1R := rfl

/-- `fig1BipartiteGraph` is bipartite. -/
theorem fig1BipartiteGraph_isBipartite : fig1BipartiteGraph.IsBipartite :=
  SimpleGraph.isBipartite_bipartiteGraph fig1R

/-- The induced hypergraph `ofBipartiteRel fig1R` on `Fin 7`. -/
def fig1Hypergraph : _root_.Hypergraph (Fin 7) :=
  ofBipartiteRel fig1R

/-- Definitional unfolding of `Hypergraph.fig1Hypergraph`. -/
lemma fig1Hypergraph_def : fig1Hypergraph = ofBipartiteRel fig1R := rfl

/-- The hyperedge set of `fig1Hypergraph` is `{{0}, {1, 2}, {3, 4, 5, 6}, {4, 5, 6}}`. -/
theorem fig1Hypergraph_edgeSet :
    E(fig1Hypergraph) =
      ({({0} : Set (Fin 7)), {1, 2}, {3, 4, 5, 6}, {4, 5, 6}} : Set (Set (Fin 7))) := by
  rw [fig1Hypergraph_def]
  ext e
  rw [mem_ofBipartiteRel_edgeSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩
    fin_cases b
    · left; ext a; simp [fig1R_def]
    · right; left; ext a; simp [fig1R_def]
    · right; right; left; ext a; simp [fig1R_def]
    · right; right; right; ext a; simp [fig1R_def]
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨0, by ext a; simp [fig1R_def]⟩
    · refine ⟨1, by ext a; simp [fig1R_def]⟩
    · refine ⟨2, by ext a; simp [fig1R_def]⟩
    · refine ⟨3, by ext a; simp [fig1R_def]⟩

/-- `fig1Hypergraph` is not connected (since `{0}` is an isolated component). -/
theorem not_isConnected_fig1Hypergraph : ¬ fig1Hypergraph.IsConnected := by
  intro hc
  rw [isConnected_def] at hc
  have h01 : fig1Hypergraph.VertReachable 0 1 := hc.2 (Set.mem_univ 0) (Set.mem_univ 1)
  rw [vertReachable_def] at h01
  have hzero : ∀ {y : Fin 7}, Relation.ReflTransGen fig1Hypergraph.Adj 0 y → y = 0 := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail x y _ hadj ih =>
      subst ih
      rw [fig1Hypergraph_def, ofBipartiteRel_adj_iff] at hadj
      obtain ⟨b, h0b, hyb⟩ := hadj
      fin_cases b
      · simp only [fig1R_def, Fin.isValue] at hyb
        rcases hyb with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rfl
        all_goals exact absurd h (by decide)
      all_goals exact absurd h0b (by simp only [fig1R_def, Fin.isValue]; decide)
  exact absurd (hzero h01.2.2) (by decide)

/-- `fig1BipartiteGraph` is not connected. -/
theorem not_connected_fig1BipartiteGraph : ¬ fig1BipartiteGraph.Connected := fun hc ↦
  not_isConnected_fig1Hypergraph
    (isConnected_ofBipartiteRel_of_connected_bipartiteGraph fig1R hc ⟨0⟩)

end Hypergraph

/-! ### 3. Geometric Bipartite Graph, Density Intensity Measure, and Definition 1 -/

namespace SimpleGraph

section GeometricBipartite

variable {E : Type*} [Dist E]

/-- The geometric bipartite graph on `A ⊕ B` at threshold radius `r : ℝ`, joining `a : A` and
`b : B` by an edge iff `Dist.dist a.1 b.1 < r`. -/
def geomBipartiteGraph (A B : Set E) (r : ℝ) : _root_.SimpleGraph (A ⊕ B) :=
  bipartiteGraph (fun (a : A) (b : B) ↦ Dist.dist a.1 b.1 < r)

/-- Definitional unfolding of `SimpleGraph.geomBipartiteGraph`. -/
lemma geomBipartiteGraph_def (A B : Set E) (r : ℝ) :
    geomBipartiteGraph A B r =
      bipartiteGraph (fun (a : A) (b : B) ↦ Dist.dist a.1 b.1 < r) := rfl

/-- `Sum.inl a` and `Sum.inr b` are adjacent in `geomBipartiteGraph A B r` iff
`Dist.dist a.1 b.1 < r`. -/
@[simp, grind =]
theorem geomBipartiteGraph_adj_inl_inr {A B : Set E} {r : ℝ} {a : A} {b : B} :
    (geomBipartiteGraph A B r).Adj (Sum.inl a) (Sum.inr b) ↔ Dist.dist a.1 b.1 < r := Iff.rfl

/-- `Sum.inr b` and `Sum.inl a` are adjacent in `geomBipartiteGraph A B r` iff
`Dist.dist a.1 b.1 < r`. -/
@[simp, grind =]
theorem geomBipartiteGraph_adj_inr_inl {A B : Set E} {r : ℝ} {b : B} {a : A} :
    (geomBipartiteGraph A B r).Adj (Sum.inr b) (Sum.inl a) ↔ Dist.dist a.1 b.1 < r := Iff.rfl

/-- No two vertices in `A` are adjacent in `geomBipartiteGraph A B r`. -/
@[simp]
theorem not_geomBipartiteGraph_adj_inl_inl {A B : Set E} {r : ℝ} {a₁ a₂ : A} :
    ¬ (geomBipartiteGraph A B r).Adj (Sum.inl a₁) (Sum.inl a₂) := id

/-- No two centers in `B` are adjacent in `geomBipartiteGraph A B r`. -/
@[simp]
theorem not_geomBipartiteGraph_adj_inr_inr {A B : Set E} {r : ℝ} {b₁ b₂ : B} :
    ¬ (geomBipartiteGraph A B r).Adj (Sum.inr b₁) (Sum.inr b₂) := id

/-- Monotonicity of `SimpleGraph.geomBipartiteGraph` in the threshold radius `r`. -/
theorem geomBipartiteGraph_mono {A B : Set E} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    geomBipartiteGraph A B r₁ ≤ geomBipartiteGraph A B r₂ :=
  bipartiteGraph_mono fun _ _ h ↦ lt_of_lt_of_le h hr

/-- Monotonicity of connectedness of `SimpleGraph.geomBipartiteGraph` in the radius `r`. -/
theorem connected_geomBipartiteGraph_mono {A B : Set E} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (h : (geomBipartiteGraph A B r₁).Connected) : (geomBipartiteGraph A B r₂).Connected :=
  h.mono (geomBipartiteGraph_mono hr)

/-- Every `SimpleGraph.geomBipartiteGraph A B r` is bipartite. -/
theorem isBipartite_geomBipartiteGraph (A B : Set E) (r : ℝ) :
    (geomBipartiteGraph A B r).IsBipartite :=
  isBipartite_bipartiteGraph _

end GeometricBipartite

end SimpleGraph

namespace Hypergraph

open _root_.Hypergraph

section GeometricHypergraph

variable {E : Type*} [Dist E]

/-- The geometric hypergraph on vertex set `A` induced by centers `B` at threshold radius `r : ℝ`,
with hyperedges `{a : A | dist a.1 b.1 < r}` for `b : B`. -/
def geomInducedHypergraph (A B : Set E) (r : ℝ) : _root_.Hypergraph A :=
  ofBipartiteRel (fun (a : A) (b : B) ↦ dist a.1 b.1 < r)

/-- Definitional unfolding of `Hypergraph.geomInducedHypergraph`. -/
lemma geomInducedHypergraph_def (A B : Set E) (r : ℝ) :
    geomInducedHypergraph A B r = ofBipartiteRel (fun (a : A) (b : B) ↦ dist a.1 b.1 < r) := rfl

/-- The vertex set of `Hypergraph.geomInducedHypergraph A B r` is `Set.univ : Set A`. -/
@[simp, grind =]
theorem geomInducedHypergraph_vertexSet (A B : Set E) (r : ℝ) :
    V(geomInducedHypergraph A B r) = Set.univ := rfl

/-- Membership characterization for hyperedges of `Hypergraph.geomInducedHypergraph A B r`. -/
@[simp, grind =]
theorem mem_geomInducedHypergraph_edgeSet_iff {A B : Set E} {r : ℝ} {e : Set A} :
    e ∈ E(geomInducedHypergraph A B r) ↔ ∃ b : B, e = {a : A | dist a.1 b.1 < r} := Iff.rfl

/-- Adjacency characterization in `Hypergraph.geomInducedHypergraph A B r`. -/
@[simp, grind =]
theorem geomInducedHypergraph_adj_iff {A B : Set E} {r : ℝ} {u v : A} :
    (geomInducedHypergraph A B r).Adj u v ↔ ∃ b : B, dist u.1 b.1 < r ∧ dist v.1 b.1 < r :=
  ofBipartiteRel_adj_iff

/-- Monotonicity of connectedness of `Hypergraph.geomInducedHypergraph` in the radius `r`. -/
theorem isConnected_geomInducedHypergraph_mono {A B : Set E} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (h : (geomInducedHypergraph A B r₁).IsConnected) :
    (geomInducedHypergraph A B r₂).IsConnected :=
  isConnected_ofBipartiteRel_mono (fun _ _ hlt ↦ lt_of_lt_of_le hlt hr) h

/-- Exact connectivity equivalence between `SimpleGraph.geomBipartiteGraph A B r` and
`Hypergraph.geomInducedHypergraph A B r` when `A` is nonempty and every center in `B` is within
distance `< r` of some point in `A`. -/
theorem connected_geomBipartiteGraph_iff_isConnected_geomInducedHypergraph {A B : Set E} {r : ℝ}
    (hA : Nonempty A) (hcov : ∀ b : B, ∃ a : A, dist a.1 b.1 < r) :
    (SimpleGraph.geomBipartiteGraph A B r).Connected ↔
      (geomInducedHypergraph A B r).IsConnected :=
  SimpleGraph.connected_bipartiteGraph_iff_isConnected_ofBipartiteRel _ hA hcov

/-- Connectivity of `SimpleGraph.geomBipartiteGraph A B r` implies connectedness of
`Hypergraph.geomInducedHypergraph A B r` whenever `A` is nonempty. -/
theorem isConnected_geomInducedHypergraph_of_connected_geomBipartiteGraph {A B : Set E} {r : ℝ}
    (hc : (SimpleGraph.geomBipartiteGraph A B r).Connected) (hA : Nonempty A) :
    (geomInducedHypergraph A B r).IsConnected :=
  isConnected_ofBipartiteRel_of_connected_bipartiteGraph _ hc hA

end GeometricHypergraph

end Hypergraph

namespace MeasureTheory

section DensityMeasure

/-- The sampling intensity measure `(volume.restrict D).withDensity (fun x ↦ ENNReal.ofReal (f x))`
supported on `D ⊆ EuclideanSpace ℝ (Fin d)` with Lebesgue density `f`. -/
def densityMeasure {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict D).withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional unfolding of `MeasureTheory.densityMeasure`. -/
lemma densityMeasure_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure D f = (volume.restrict D).withDensity (fun x ↦ ENNReal.ofReal (f x)) := rfl

/-- Evaluation of `MeasureTheory.densityMeasure D f` on a measurable set `A`. -/
@[simp, grind =]
theorem densityMeasure_apply {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    densityMeasure D f A = ∫⁻ x in A, ENNReal.ofReal (f x) ∂(volume.restrict D) :=
  withDensity_apply _ hA

/-- Evaluation of `MeasureTheory.densityMeasure D f` on a measurable set `A` as a Lebesgue integral
over `A ∩ D`. -/
theorem densityMeasure_apply_of_measurableSet {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    densityMeasure D f A = ∫⁻ x in A ∩ D, ENNReal.ofReal (f x) := by
  rw [densityMeasure_apply D f hA, Measure.restrict_restrict hA]

/-- The complement of a measurable domain `D` has zero measure under `densityMeasure D f`. -/
theorem densityMeasure_compl_eq_zero {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure D f Dᶜ = 0 := by
  rw [densityMeasure_apply_of_measurableSet D f hD.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

/-- `densityMeasure D f` is a finite measure whenever `∫⁻ x in D, ENNReal.ofReal (f x) ≠ ⊤`. -/
theorem isFiniteMeasure_densityMeasure {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hfin : ∫⁻ x in D, ENNReal.ofReal (f x) ≠ ⊤) :
    IsFiniteMeasure (densityMeasure D f) :=
  isFiniteMeasure_withDensity hfin

/-- `densityMeasure D f` is a probability measure whenever `∫⁻ x in D, ENNReal.ofReal (f x) = 1`. -/
theorem isProbabilityMeasure_densityMeasure {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (h1 : ∫⁻ x in D, ENNReal.ofReal (f x) = 1) :
    IsProbabilityMeasure (densityMeasure D f) :=
  ⟨by rw [densityMeasure_apply D f MeasurableSet.univ, Measure.restrict_univ, h1]⟩

/-- Convenient Bochner-integral criterion for `densityMeasure D f` to be a probability measure:
`D` measurable, `0 ≤ f` on `D`, `IntegrableOn f D volume`, and `∫ x in D, f x = 1`. -/
theorem isProbabilityMeasure_densityMeasure_of_integral {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nonneg : ∀ x ∈ D, 0 ≤ f x)
    (hf_int : IntegrableOn f D volume) (hf_one : ∫ x in D, f x = 1) :
    IsProbabilityMeasure (densityMeasure D f) := by
  refine isProbabilityMeasure_densityMeasure D f ?_
  have hae : 0 ≤ᵐ[volume.restrict D] f := ae_restrict_of_forall_mem hD hf_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hae, hf_one, ENNReal.ofReal_one]

private lemma nontrivial_euclideanSpace_of_pos {d : ℕ} (hd : 0 < d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine ⟨⟨0, WithLp.toLp 2 fun _ ↦ 1, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h; simp at h0

/-- When `d` is nonzero, `densityMeasure D f` has no atoms (`NullSingletonClass`). -/
instance instNullSingletonClassDensityMeasure {d : ℕ} [NeZero d]
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    NullSingletonClass (densityMeasure D f) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    nontrivial_euclideanSpace_of_pos (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [densityMeasure_def]; infer_instance

/-- Explicit `0 < d` version of `NullSingletonClass (densityMeasure D f)`. -/
theorem nullSingletonClass_densityMeasure {d : ℕ} (hd : 0 < d)
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    NullSingletonClass (densityMeasure D f) :=
  @instNullSingletonClassDensityMeasure d ⟨hd.ne'⟩ D f

/-- Pointwise lower density bound `∀ x ∈ A, f_min ≤ f x` on a measurable subset `A ⊆ D` implies
`ENNReal.ofReal f_min * volume A ≤ densityMeasure D f A`. -/
theorem ofReal_mul_volume_le_densityMeasure {d : ℕ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min : ℝ}
    (hA : MeasurableSet A) (hAD : A ⊆ D) (hf : ∀ x ∈ A, f_min ≤ f x) :
    ENNReal.ofReal f_min * volume A ≤ densityMeasure D f A := by
  rw [densityMeasure_apply_of_measurableSet D f hA, Set.inter_eq_left.mpr hAD]
  calc ENNReal.ofReal f_min * volume A
      = ∫⁻ _ in A, ENNReal.ofReal f_min := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in A, ENNReal.ofReal (f x) :=
        setLIntegral_mono_ae' hA
          (Filter.Eventually.of_forall fun x hx ↦ ENNReal.ofReal_le_ofReal (hf x hx))

/-- Real-valued density lower bound `f_min * volume.real A ≤ (densityMeasure D f).real A` on a
measurable subset `A ⊆ D` with `(densityMeasure D f) A ≠ ⊤`. -/
theorem densityMeasure_real_ge {d : ℕ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min : ℝ}
    (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hf0 : 0 ≤ f_min) (hf : ∀ x ∈ A, f_min ≤ f x)
    (hμ_fin : densityMeasure D f A ≠ ⊤) :
    f_min * volume.real A ≤ (densityMeasure D f).real A := by
  have hle := ENNReal.toReal_mono hμ_fin (ofReal_mul_volume_le_densityMeasure hA hAD hf)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hf0] at hle
  simpa [Measure.real] using hle

/-- Finite-measure specialization of `MeasureTheory.densityMeasure_real_ge`. -/
theorem densityMeasure_real_ge_of_isFiniteMeasure {d : ℕ}
    {D A : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {f_min : ℝ}
    [IsFiniteMeasure (densityMeasure D f)]
    (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hf0 : 0 ≤ f_min) (hf : ∀ x ∈ A, f_min ≤ f x) :
    f_min * volume.real A ≤ (densityMeasure D f).real A :=
  densityMeasure_real_ge hA hAD hf0 hf (measure_ne_top _ A)

end DensityMeasure

end MeasureTheory

namespace ProbabilityTheory

open _root_.ProbabilityTheory
open MeasureTheory

section RandomGeomHypergraphLaw

/-- Configuration law of the random geometric hypergraph model `G(n₁, n₂, ·)`: the independent
product of two Poisson point-process configuration laws `poissonConfigMeasure n₁ ν` and
`poissonConfigMeasure n₂ ν` on `EuclideanSpace ℝ (Fin d)`. -/
def randomGeomHypergraphLaw {d : ℕ} (n₁ n₂ : ℝ≥0)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure ν] :
    Measure (PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d))) :=
  (poissonConfigMeasure n₁ ν).prod (poissonConfigMeasure n₂ ν)

/-- Definitional unfolding of `ProbabilityTheory.randomGeomHypergraphLaw`. -/
lemma randomGeomHypergraphLaw_def {d : ℕ} (n₁ n₂ : ℝ≥0)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure ν] :
    randomGeomHypergraphLaw n₁ n₂ ν =
      (poissonConfigMeasure n₁ ν).prod (poissonConfigMeasure n₂ ν) := rfl

/-- `randomGeomHypergraphLaw n₁ n₂ ν` is a probability measure. -/
instance instIsProbabilityMeasureRandomGeomHypergraphLaw {d : ℕ} (n₁ n₂ : ℝ≥0)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure ν] :
    IsProbabilityMeasure (randomGeomHypergraphLaw n₁ n₂ ν) := by
  rw [randomGeomHypergraphLaw_def]
  infer_instance

/-- Named theorem confirming `IsProbabilityMeasure (randomGeomHypergraphLaw n₁ n₂ ν)`. -/
theorem isProbabilityMeasure_randomGeomHypergraphLaw {d : ℕ} (n₁ n₂ : ℝ≥0)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure ν] :
    IsProbabilityMeasure (randomGeomHypergraphLaw n₁ n₂ ν) :=
  inferInstance

/-- If `D` is measurable and `ν Dᶜ = 0`, then under `poissonConfigMeasure z ν` almost every
configuration satisfies `ω.pts ⊆ D`. -/
theorem ae_pts_subset_of_measure_compl_eq_zero {S : Type*}
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (z : ℝ≥0) (ν : Measure S) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    {D : Set S} (hDm : MeasurableSet D) (hD0 : ν Dᶜ = 0) :
    ∀ᵐ ω ∂poissonConfigMeasure z ν, ω.pts ⊆ D := by
  have hvoid := poissonConfigMeasure_inter_eq_empty z ν hDm.compl
  rw [hD0, mul_zero, ENNReal.expNeg_zero, ENNReal.coe_one] at hvoid
  have hcompl : poissonConfigMeasure z ν {ω : PointConfig S | ω.pts ∩ Dᶜ = ∅}ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_pts_inter_eq_empty hDm.compl)).mpr hvoid
  rw [ae_iff]
  convert hcompl using 2
  ext ω
  simp [Set.subset_def, Set.eq_empty_iff_forall_notMem]

/-- If `D` is measurable and `ν Dᶜ = 0`, then under `randomGeomHypergraphLaw n₁ n₂ ν` almost every
pair `(ω₁, ω₂)` satisfies `ω₁.pts ⊆ D ∧ ω₂.pts ⊆ D`. -/
theorem ae_pts_subset_randomGeomHypergraphLaw {d : ℕ} (n₁ n₂ : ℝ≥0)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D) (hD0 : ν Dᶜ = 0) :
    ∀ᵐ p ∂randomGeomHypergraphLaw n₁ n₂ ν, p.1.pts ⊆ D ∧ p.2.pts ⊆ D := by
  rw [randomGeomHypergraphLaw_def]
  have h1 := ae_pts_subset_of_measure_compl_eq_zero n₁ ν hDm hD0
  have h2 := ae_pts_subset_of_measure_compl_eq_zero n₂ ν hDm hD0
  exact (Measure.quasiMeasurePreserving_fst.ae h1).and
    (Measure.quasiMeasurePreserving_snd.ae h2)

end RandomGeomHypergraphLaw

/-! ### 4. Measurability of Connectedness Events -/

section ConnectednessMeasurability

/-- For any measurable subset `D` of a pseudometric space with measurable open sets, the
containment event `{ω : PointConfig S | ω.pts ⊆ D}` is measurable. -/
theorem measurableSet_pts_subset_of_measurableSet {S : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {D : Set S} (hD : MeasurableSet D) :
    MeasurableSet {ω : PointConfig S | ω.pts ⊆ D} := by
  have heq : {ω : PointConfig S | ω.pts ⊆ D} = {ω : PointConfig S | ω.pts ∩ Dᶜ = ∅} := by
    ext ω
    simp [Set.subset_def, Set.eq_empty_iff_forall_notMem]
  rw [heq]
  exact measurableSet_pts_inter_eq_empty hD.compl

/-- For any open subset `D ⊆ EuclideanSpace ℝ (Fin d)`, the containment event
`{ω : PointConfig (EuclideanSpace ℝ (Fin d)) | ω.pts ⊆ D}` is measurable. -/
theorem measurableSet_pts_subset_of_isOpen {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    MeasurableSet {ω : PointConfig (EuclideanSpace ℝ (Fin d)) | ω.pts ⊆ D} :=
  measurableSet_pts_subset_of_measurableSet hD.measurableSet

private lemma measurable_snoc_fin {α S : Type*} [MeasurableSpace α] [MeasurableSpace S]
    {m : ℕ} {u : α → Fin m → S} {v : α → S} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ S) (u a) (v a) := by
  refine Measurable.of_eval fun j ↦ ?_
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · convert (measurable_pi_apply i).comp hu using 1; ext a; simp
  · convert hv using 1; ext a; simp

private lemma measurable_tsum_pts_prod_aux (X : Type*) [MeasurableSpace X] {S : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {g : X × S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.1) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    let A : ℕ → Set S := disjointed fun k ↦ Metric.closedBall x₀ k
    have hAb (k : ℕ) : Bornology.IsBounded (A k) :=
      Metric.isBounded_closedBall.subset (disjointed_subset _ k)
    have hAm (k : ℕ) : MeasurableSet (A k) :=
      MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k
    have hdisj := disjoint_disjointed (fun k : ℕ ↦ Metric.closedBall x₀ k)
    have hcov : ⋃ k : ℕ, A k = Set.univ := by rw [iUnion_disjointed]; ext x; simp
    have heq : (fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.1)) =
        fun p ↦ ∑' k : ℕ, ∑' y : ↑(p.2.pts ∩ A k), g (p.1, y.1) := by
      classical
      ext ⟨a, ω⟩
      let idx : ω.pts → ℕ := fun y ↦ Nat.find (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ y.1))
      have hidx (y : ω.pts) : y.1 ∈ A (idx y) :=
        Nat.find_spec (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ y.1))
      have hidx_eq (y : ω.pts) (k : ℕ) (hyk : y.1 ∈ A k) : idx y = k := by
        by_contra hne'; exact (hdisj hne').le_bot ⟨hidx y, hyk⟩
      rw [← (Equiv.sigmaFiberEquiv idx).tsum_eq, tsum_sigma']
      refine tsum_congr fun k ↦ ?_
      let e : {y : ω.pts // idx y = k} ≃ ↑(ω.pts ∩ A k) :=
        { toFun := fun y ↦ ⟨y.1.1, y.1.2, (congrArg (fun j ↦ y.1.1 ∈ A j) y.2).mp (hidx y.1)⟩
          invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, hidx_eq ⟨y.1, y.2.1⟩ k y.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact e.tsum_eq fun y ↦ g (a, y.1)
    rw [heq]
    exact Measurable.tsum fun k ↦ measurable_tsum_window_prod (hAb k) (hAm k) hg
  · have : IsEmpty S := not_nonempty_iff.mp hne
    convert (measurable_const : Measurable fun _ : X × PointConfig S ↦ (0 : ℝ≥0∞)) using 1
    ext ⟨a, ω⟩; exact tsum_empty

private lemma measurable_tsum_distinctTuples_aux {S : Type*}
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    {X : Type*} [MeasurableSpace X] (m : ℕ) :
    ∀ {k : ℕ} {f : X × (Fin k → S) × (Fin m → S) → ℝ≥0∞}, Measurable f →
      Measurable fun p : X × (Fin k → S) × PointConfig S ↦
        ∑' x : distinctTuples m p.2.2.pts, f (p.1, p.2.1, x.1) := by
  induction m with
  | zero =>
    intro k f hf
    convert hf.comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_const (a := Fin.elim0)))) using 1
    ext ⟨a, b, ω⟩
    let u₀ : distinctTuples 0 ω.pts := ⟨Fin.elim0, by simp [distinctTuples_zero]⟩
    rw [tsum_eq_single u₀ (fun u hu ↦ False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i))))]
    rfl
  | succ m ih =>
    intro k f hf
    let f' : X × (Fin (k + 1) → S) × (Fin m → S) → ℝ≥0∞ :=
      fun q ↦ f (q.1, Fin.init q.2.1, Fin.snoc q.2.2 (q.2.1 (Fin.last k)))
    have hinit : Measurable fun q : X × (Fin (k + 1) → S) × (Fin m → S) ↦ Fin.init q.2.1 :=
      Measurable.of_eval fun i ↦
        (measurable_pi_apply i.castSucc).comp (measurable_fst.comp measurable_snd)
    have hf' : Measurable f' := hf.comp (measurable_fst.prodMk (hinit.prodMk
      (measurable_snoc_fin (measurable_snd.comp measurable_snd)
        ((measurable_pi_apply (Fin.last k)).comp (measurable_fst.comp measurable_snd)))))
    let step : (X × (Fin k → S) × PointConfig S) × S →
        X × (Fin (k + 1) → S) × PointConfig S :=
      fun r ↦ (r.1.1, Fin.snoc r.1.2.1 r.2, r.1.2.2.erasePt r.2)
    have hstep : Measurable step := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snoc_fin (measurable_fst.comp (measurable_snd.comp measurable_fst))
        measurable_snd).prodMk (measurable_erasePt_pair.comp
          (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
    have hg : Measurable fun r : (X × (Fin k → S) × PointConfig S) × S ↦
        ∑' x : distinctTuples m (r.1.2.2.erasePt r.2).pts,
          f (r.1.1, r.1.2.1, Fin.snoc x.1 r.2) := by
      convert (ih hf').comp hstep using 1
      ext ⟨⟨a, b, ω⟩, y⟩
      refine tsum_congr fun x ↦ ?_
      have h1 : Fin.init (Fin.snoc (α := fun _ ↦ S) b y) = b := by ext i; simp [Fin.init]
      dsimp only [f', step, Function.comp_apply]; rw [h1, Fin.snoc_last]
    convert (measurable_tsum_pts_prod_aux (X × (Fin k → S) × PointConfig S) hg).comp
      (measurable_id.prodMk (measurable_snd.comp measurable_snd)) using 1
    ext ⟨a, b, ω⟩; exact tsum_distinctTuples_succ_eq ω (fun z _ ↦ f (a, b, z))

private lemma measurable_tsum_distinctTuples_param {S : Type*}
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (m : ℕ)
    {X : Type*} [MeasurableSpace X] {f : X × (Fin m → S) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : X × PointConfig S ↦
      ∑' x : distinctTuples m p.2.pts, f (p.1, x.1) := by
  let F : X × (Fin 0 → S) × (Fin m → S) → ℝ≥0∞ := fun q ↦ f (q.1, q.2.2)
  have hF : Measurable F := hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact (measurable_tsum_distinctTuples_aux m hF).comp
    (measurable_fst.prodMk
      ((measurable_const (a := (Fin.elim0 : Fin 0 → S))).prodMk measurable_snd))

/-- Summing a measurable function `g : (Fin k₁ → S) × (Fin k₂ → S) → ℝ≥0∞` over
`distinctTuples k₁ p.1.pts × distinctTuples k₂ p.2.pts` yields a measurable function on
`PointConfig S × PointConfig S`. -/
theorem measurable_tsum_distinctTuples_prod {S : Type*}
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (k₁ k₂ : ℕ) {g : (Fin k₁ → S) × (Fin k₂ → S) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : PointConfig S × PointConfig S ↦
      ∑' q : distinctTuples k₁ p.1.pts × distinctTuples k₂ p.2.pts, g (q.1.1, q.2.1) := by
  have heq : (fun p : PointConfig S × PointConfig S ↦
      ∑' q : distinctTuples k₁ p.1.pts × distinctTuples k₂ p.2.pts, g (q.1.1, q.2.1)) =
      fun p ↦ ∑' x : distinctTuples k₁ p.1.pts,
        ∑' y : distinctTuples k₂ p.2.pts, g (x.1, y.1) := funext fun _ ↦ tsum_prod'
  rw [heq]
  let F : (PointConfig S × PointConfig S) × (Fin k₁ → S) → ℝ≥0∞ :=
    fun r ↦ ∑' y : distinctTuples k₂ r.1.2.pts, g (r.2, y.1)
  have hF : Measurable F := (measurable_tsum_distinctTuples_param k₂ hg).comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact (measurable_tsum_distinctTuples_param k₁ hF).comp (measurable_id.prodMk measurable_fst)

private lemma isOpen_bipartiteDist_of_mono {S : Type*} [PseudoMetricSpace S]
    (k₁ k₂ : ℕ) (r : ℝ) (P : (Fin k₁ → Fin k₂ → Prop) → Prop)
    (hmono : ∀ {R₁ R₂ : Fin k₁ → Fin k₂ → Prop}, (∀ i j, R₁ i j → R₂ i j) → P R₁ → P R₂) :
    IsOpen {p : (Fin k₁ → S) × (Fin k₂ → S) |
      P (fun i j ↦ dist (p.1 i) (p.2 j) < r)} := by
  rw [isOpen_iff_forall_mem_open]
  intro p₀ hp₀
  let O : Set ((Fin k₁ → S) × (Fin k₂ → S)) :=
    ⋂ (i : Fin k₁) (j : Fin k₂),
      if dist (p₀.1 i) (p₀.2 j) < r then
        {p : (Fin k₁ → S) × (Fin k₂ → S) | dist (p.1 i) (p.2 j) < r}
      else Set.univ
  refine ⟨O, fun p hp ↦ hmono (fun i j hij ↦ ?_) hp₀, ?_, by simp [O]⟩
  · have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hp i) j
    simpa [hij] using hmem
  · refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    split_ifs
    · exact isOpen_lt
        (((continuous_apply i).comp continuous_fst).dist
          ((continuous_apply j).comp continuous_snd))
        continuous_const
    · exact isOpen_univ

private lemma isOpen_connected_bipartiteGraph_dist {S : Type*} [PseudoMetricSpace S]
    (k₁ k₂ : ℕ) (r : ℝ) :
    IsOpen {p : (Fin k₁ → S) × (Fin k₂ → S) |
      (SimpleGraph.bipartiteGraph (fun i j ↦ dist (p.1 i) (p.2 j) < r)).Connected} :=
  isOpen_bipartiteDist_of_mono k₁ k₂ r (fun R ↦ (SimpleGraph.bipartiteGraph R).Connected)
    fun h hc ↦ hc.mono (SimpleGraph.bipartiteGraph_mono h)

private lemma isOpen_isConnected_ofBipartiteRel_dist {S : Type*} [PseudoMetricSpace S]
    (k₁ k₂ : ℕ) (r : ℝ) :
    IsOpen {p : (Fin k₁ → S) × (Fin k₂ → S) |
      (Hypergraph.ofBipartiteRel (fun i j ↦ dist (p.1 i) (p.2 j) < r)).IsConnected} :=
  isOpen_bipartiteDist_of_mono k₁ k₂ r (fun R ↦ (Hypergraph.ofBipartiteRel R).IsConnected)
    fun h hc ↦ Hypergraph.isConnected_ofBipartiteRel_mono h hc

private lemma distinctTuples_equiv {S : Type*} {A : Set S} (hA : A.Finite) {k : ℕ}
    (hk : A.ncard = k) {x : Fin k → S} (hx : x ∈ distinctTuples k A) :
    ∃ e : Fin k ≃ A, ∀ i, (e i).1 = x i := by
  have hfinA : Fintype A := hA.fintype
  rw [mem_distinctTuples_iff] at hx
  let f : Fin k → A := fun i ↦ ⟨x i, hx.2 ⟨i, rfl⟩⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ hx.1 (congrArg Subtype.val h)
  have hcardA : Fintype.card (Fin k) = Fintype.card A := by
    rw [Fintype.card_fin, ← hk, Set.ncard_eq_toFinset_card A hA, ← Set.Finite.card_toFinset hA]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcardA⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun _ ↦ rfl⟩

private lemma bipartiteGraph_iso_geomBipartiteGraph {S : Type*} [PseudoMetricSpace S]
    {A B : Set S} (hA : A.Finite) (hB : B.Finite) {k₁ k₂ : ℕ}
    (hk₁ : A.ncard = k₁) (hk₂ : B.ncard = k₂)
    {x : Fin k₁ → S} (hx : x ∈ distinctTuples k₁ A)
    {y : Fin k₂ → S} (hy : y ∈ distinctTuples k₂ B) (r : ℝ) :
    Nonempty (SimpleGraph.bipartiteGraph (fun i j ↦ dist (x i) (y j) < r) ≃g
      SimpleGraph.geomBipartiteGraph A B r) := by
  obtain ⟨e₁, he₁⟩ := distinctTuples_equiv hA hk₁ hx
  obtain ⟨e₂, he₂⟩ := distinctTuples_equiv hB hk₂ hy
  refine ⟨⟨Equiv.sumCongr e₁ e₂, ?_⟩⟩
  intro u v
  cases u with
  | inl i =>
    cases v with
    | inl i' => simp
    | inr j =>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        SimpleGraph.geomBipartiteGraph_adj_inl_inr, SimpleGraph.bipartiteGraph_adj_inl_inr,
        he₁ i, he₂ j]
  | inr j =>
    cases v with
    | inl i =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
        SimpleGraph.geomBipartiteGraph_adj_inr_inl, SimpleGraph.bipartiteGraph_adj_inr_inl,
        he₁ i, he₂ j]
    | inr j' => simp

private lemma ofBipartiteRel_isConnected_iff_geomInducedHypergraph {S : Type*}
    [PseudoMetricSpace S] {A B : Set S} (hA : A.Finite) (hB : B.Finite) {k₁ k₂ : ℕ}
    (hk₁ : A.ncard = k₁) (hk₂ : B.ncard = k₂)
    {x : Fin k₁ → S} (hx : x ∈ distinctTuples k₁ A)
    {y : Fin k₂ → S} (hy : y ∈ distinctTuples k₂ B) (r : ℝ) :
    (Hypergraph.ofBipartiteRel (fun i j ↦ dist (x i) (y j) < r)).IsConnected ↔
      (Hypergraph.geomInducedHypergraph A B r).IsConnected := by
  obtain ⟨e₁, he₁⟩ := distinctTuples_equiv hA hk₁ hx
  obtain ⟨e₂, he₂⟩ := distinctTuples_equiv hB hk₂ hy
  rw [Hypergraph.geomInducedHypergraph_def]
  exact Hypergraph.isConnected_ofBipartiteRel_iff_of_equiv e₁ e₂
    fun i j ↦ by simp only [he₁ i, he₂ j]

private lemma exists_mem_distinctTuples_ncard {S : Type*} {A : Set S} (hA : A.Finite) :
    ∃ x : Fin A.ncard → S, x ∈ distinctTuples A.ncard A := by
  have hfinA : Fintype A := hA.fintype
  have hcard : Fintype.card A = A.ncard := by
    rw [Set.ncard_eq_toFinset_card A hA, ← Set.Finite.card_toFinset hA]
  let e : Fin A.ncard ≃ A := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i).1, ?_⟩
  rw [mem_distinctTuples_iff]
  exact ⟨Subtype.val_injective.comp e.injective, fun _ ⟨i, hi⟩ ↦ hi ▸ (e i).2⟩

private lemma measurableSet_window_of_ncard_tuples {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (P : Set (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) → Prop)
    (U : ∀ k₁ k₂ : ℕ,
      Set ((Fin k₁ → EuclideanSpace ℝ (Fin d)) × (Fin k₂ → EuclideanSpace ℝ (Fin d))))
    (hU_meas : ∀ k₁ k₂, MeasurableSet (U k₁ k₂))
    (hiff : ∀ {A B : Set (EuclideanSpace ℝ (Fin d))} {k₁ k₂ : ℕ}
      {x : Fin k₁ → EuclideanSpace ℝ (Fin d)} {y : Fin k₂ → EuclideanSpace ℝ (Fin d)},
      A.Finite → B.Finite → A.ncard = k₁ → B.ncard = k₂ →
      x ∈ distinctTuples k₁ A → y ∈ distinctTuples k₂ B → ((x, y) ∈ U k₁ k₂ ↔ P A B)) :
    MeasurableSet {p : PointConfig (EuclideanSpace ℝ (Fin d)) ×
        PointConfig (EuclideanSpace ℝ (Fin d)) |
      P (p.1.window D).pts (p.2.window D).pts} := by
  let E := EuclideanSpace ℝ (Fin d)
  let Φ (k₁ k₂ : ℕ) (p : PointConfig E × PointConfig E) : ℝ≥0∞ :=
    ∑' q : distinctTuples k₁ (p.1.window D).pts × distinctTuples k₂ (p.2.window D).pts,
      (U k₁ k₂).indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.1, q.2.1)
  have hwin_meas : Measurable fun p : PointConfig E × PointConfig E ↦
      (p.1.window D, p.2.window D) :=
    ((measurable_window_of_measurableSet hDm).comp measurable_fst).prodMk
      ((measurable_window_of_measurableSet hDm).comp measurable_snd)
  have hΦ_meas (k₁ k₂ : ℕ) : Measurable (Φ k₁ k₂) :=
    (measurable_tsum_distinctTuples_prod k₁ k₂
      (measurable_one.indicator (hU_meas k₁ k₂))).comp hwin_meas
  let E_card (k₁ k₂ : ℕ) : Set (PointConfig E × PointConfig E) :=
    {p | (p.1.window D).pts.ncard = k₁ ∧ (p.2.window D).pts.ncard = k₂}
  have hE_card_meas (k₁ k₂ : ℕ) : MeasurableSet (E_card k₁ k₂) := by
    have hm1 : Measurable fun p : PointConfig E × PointConfig E ↦ (p.1.window D).pts.ncard := by
      convert (measurable_ncard_inter_of_isBounded hDb hDm).comp measurable_fst using 1
      ext p; simp [PointConfig.pts_window]
    have hm2 : Measurable fun p : PointConfig E × PointConfig E ↦ (p.2.window D).pts.ncard := by
      convert (measurable_ncard_inter_of_isBounded hDb hDm).comp measurable_snd using 1
      ext p; simp [PointConfig.pts_window]
    exact (hm1 (measurableSet_singleton k₁)).inter (hm2 (measurableSet_singleton k₂))
  have heq : {p : PointConfig E × PointConfig E | P (p.1.window D).pts (p.2.window D).pts} =
      ⋃ (k₁ : ℕ) (k₂ : ℕ), E_card k₁ k₂ ∩ {p | 0 < Φ k₁ k₂ p} := by
    have hfin (ω : PointConfig E) : (ω.window D).pts.Finite := by
      rw [PointConfig.pts_window]; exact ω.finite_inter hDb
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, E_card]
    constructor
    · intro hP
      refine ⟨(p.1.window D).pts.ncard, (p.2.window D).pts.ncard, ⟨rfl, rfl⟩, ?_⟩
      obtain ⟨x, hx⟩ := exists_mem_distinctTuples_ncard (hfin p.1)
      obtain ⟨y, hy⟩ := exists_mem_distinctTuples_ncard (hfin p.2)
      have hxyU : (x, y) ∈ U (p.1.window D).pts.ncard (p.2.window D).pts.ncard :=
        (hiff (hfin p.1) (hfin p.2) rfl rfl hx hy).mpr hP
      let g₀ : distinctTuples (p.1.window D).pts.ncard (p.1.window D).pts ×
          distinctTuples (p.2.window D).pts.ncard (p.2.window D).pts → ℝ≥0∞ :=
        fun q ↦ (U _ _).indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.1, q.2.1)
      let q₀ : distinctTuples (p.1.window D).pts.ncard (p.1.window D).pts ×
          distinctTuples (p.2.window D).pts.ncard (p.2.window D).pts := (⟨x, hx⟩, ⟨y, hy⟩)
      have hle : (1 : ℝ≥0∞) ≤ Φ (p.1.window D).pts.ncard (p.2.window D).pts.ncard p := by
        calc (1 : ℝ≥0∞) = g₀ q₀ := by dsimp only [g₀]; rw [Set.indicator_of_mem hxyU]
          _ ≤ ∑' q, g₀ q := le_tsum g₀ q₀
      exact zero_lt_one.trans_le hle
    · rintro ⟨k₁, k₂, ⟨hk₁, hk₂⟩, hpos⟩
      by_contra hnot
      apply hpos.ne'
      rw [tsum_eq_zero_iff]
      intro q
      have hnotU : (q.1.1, q.2.1) ∉ U k₁ k₂ := fun hqU ↦
        hnot ((hiff (hfin p.1) (hfin p.2) hk₁ hk₂ q.1.2 q.2.2).mp hqU)
      rw [Set.indicator_of_notMem hnotU]
  rw [heq]
  exact MeasurableSet.iUnion fun k₁ ↦ MeasurableSet.iUnion fun k₂ ↦
    (hE_card_meas k₁ k₂).inter (measurableSet_lt measurable_const (hΦ_meas k₁ k₂))

/-- For any bounded measurable window `D ⊆ EuclideanSpace ℝ (Fin d)` and threshold `r : ℝ`, the
windowed connectedness event
`{p | (geomBipartiteGraph (p.1.window D).pts (p.2.window D).pts r).Connected}`
is measurable on `PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig _`. -/
theorem measurableSet_connected_geomBipartiteGraph_window {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (r : ℝ) :
    MeasurableSet {p : PointConfig _ × PointConfig _ |
      (SimpleGraph.geomBipartiteGraph (p.1.window D).pts (p.2.window D).pts r).Connected} :=
  measurableSet_window_of_ncard_tuples hDb hDm
    (fun A B ↦ (SimpleGraph.geomBipartiteGraph A B r).Connected)
    (fun _ _ ↦ {q | (SimpleGraph.bipartiteGraph (fun i j ↦ dist (q.1 i) (q.2 j) < r)).Connected})
    (fun k₁ k₂ ↦ (isOpen_connected_bipartiteGraph_dist k₁ k₂ r).measurableSet)
    fun hA hB hk₁ hk₂ hx hy ↦
      (bipartiteGraph_iso_geomBipartiteGraph hA hB hk₁ hk₂ hx hy r).some.connected_iff

/-- For any bounded measurable window `D ⊆ EuclideanSpace ℝ (Fin d)` and threshold `r : ℝ`, the
windowed hypergraph connectedness event
`{p | (Hypergraph.geomInducedHypergraph (p.1.window D).pts (p.2.window D).pts r).IsConnected}`
is measurable on `PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig _`. -/
theorem measurableSet_isConnected_geomInducedHypergraph_window {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (r : ℝ) :
    MeasurableSet {p : PointConfig _ × PointConfig _ |
      (Hypergraph.geomInducedHypergraph
        (p.1.window D).pts (p.2.window D).pts r).IsConnected} :=
  measurableSet_window_of_ncard_tuples hDb hDm
    (fun A B ↦ (Hypergraph.geomInducedHypergraph A B r).IsConnected)
    (fun _ _ ↦
      {q | (Hypergraph.ofBipartiteRel (fun i j ↦ dist (q.1 i) (q.2 j) < r)).IsConnected})
    (fun k₁ k₂ ↦ (isOpen_isConnected_ofBipartiteRel_dist k₁ k₂ r).measurableSet)
    fun hA hB hk₁ hk₂ hx hy ↦
      ofBipartiteRel_isConnected_iff_geomInducedHypergraph hA hB hk₁ hk₂ hx hy r

private lemma measurableSet_subset_and_of_window {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D)
    (P : Set (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) → Prop)
    (hwin : MeasurableSet {p : PointConfig (EuclideanSpace ℝ (Fin d)) ×
        PointConfig (EuclideanSpace ℝ (Fin d)) |
      P (p.1.window D).pts (p.2.window D).pts}) :
    MeasurableSet {p : PointConfig (EuclideanSpace ℝ (Fin d)) ×
        PointConfig (EuclideanSpace ℝ (Fin d)) |
      p.1.pts ⊆ D ∧ p.2.pts ⊆ D ∧ P p.1.pts p.2.pts} := by
  have hw {ω : PointConfig (EuclideanSpace ℝ (Fin d))} (h : ω.pts ⊆ D) :
      (ω.window D).pts = ω.pts := by rw [PointConfig.pts_window, Set.inter_eq_left.mpr h]
  have heq : {p : PointConfig _ × PointConfig _ | p.1.pts ⊆ D ∧ p.2.pts ⊆ D ∧ P p.1.pts p.2.pts} =
      ({p : PointConfig _ × PointConfig _ | p.1.pts ⊆ D} ∩
          {p : PointConfig _ × PointConfig _ | p.2.pts ⊆ D}) ∩
        {p : PointConfig _ × PointConfig _ | P (p.1.window D).pts (p.2.window D).pts} := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨h1, h2, hc⟩ ↦ ⟨⟨h1, h2⟩, by rwa [hw h1, hw h2]⟩,
      fun ⟨⟨h1, h2⟩, hc⟩ ↦ ⟨h1, h2, by rwa [hw h1, hw h2] at hc⟩⟩
  rw [heq]
  exact ((measurable_fst (measurableSet_pts_subset_of_measurableSet hDm)).inter
    (measurable_snd (measurableSet_pts_subset_of_measurableSet hDm))).inter hwin

/-- For a bounded measurable set `D ⊆ EuclideanSpace ℝ (Fin d)`, the event that both point
configurations lie in `D` and form a connected geometric bipartite graph is measurable. -/
theorem measurableSet_subset_and_connected_geomBipartiteGraph_of_measurableSet {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (r : ℝ) :
    MeasurableSet {p : PointConfig _ × PointConfig _ |
      p.1.pts ⊆ D ∧ p.2.pts ⊆ D ∧ (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts r).Connected} :=
  measurableSet_subset_and_of_window hDm
    (fun A B ↦ (SimpleGraph.geomBipartiteGraph A B r).Connected)
    (measurableSet_connected_geomBipartiteGraph_window hDb hDm r)

/-- For a bounded measurable set `D ⊆ EuclideanSpace ℝ (Fin d)`, the event that both point
configurations lie in `D` and induce a connected geometric hypergraph is measurable. -/
theorem measurableSet_subset_and_isConnected_geomInducedHypergraph_of_measurableSet {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (r : ℝ) :
    MeasurableSet {p : PointConfig _ × PointConfig _ | p.1.pts ⊆ D ∧ p.2.pts ⊆ D ∧
      (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts r).IsConnected} :=
  measurableSet_subset_and_of_window hDm
    (fun A B ↦ (Hypergraph.geomInducedHypergraph A B r).IsConnected)
    (measurableSet_isConnected_geomInducedHypergraph_window hDb hDm r)

/-- For an open bounded set `D ⊆ EuclideanSpace ℝ (Fin d)`, the event that both point
configurations lie in `D` and form a connected geometric bipartite graph is measurable. -/
theorem measurableSet_subset_and_connected_geomBipartiteGraph {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (r : ℝ) :
    MeasurableSet {p : PointConfig _ × PointConfig _ |
      p.1.pts ⊆ D ∧ p.2.pts ⊆ D ∧ (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts r).Connected} :=
  measurableSet_subset_and_connected_geomBipartiteGraph_of_measurableSet hDb hDo.measurableSet r

/-- For an open bounded set `D ⊆ EuclideanSpace ℝ (Fin d)`, the event that both point
configurations lie in `D` and induce a connected geometric hypergraph is measurable. -/
theorem measurableSet_subset_and_isConnected_geomInducedHypergraph {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (r : ℝ) :
    MeasurableSet {p : PointConfig _ × PointConfig _ | p.1.pts ⊆ D ∧ p.2.pts ⊆ D ∧
      (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts r).IsConnected} :=
  measurableSet_subset_and_isConnected_geomInducedHypergraph_of_measurableSet
    hDb hDo.measurableSet r

private lemma ae_eq_window_pts {d : ℕ} (n₁ n₂ : ℝ≥0)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D) (hD0 : ν Dᶜ = 0)
    (P : Set (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) → Prop) :
    ({p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
        P p.1.pts p.2.pts} : Set _) =ᵐ[randomGeomHypergraphLaw n₁ n₂ ν]
      {p : PointConfig (EuclideanSpace ℝ (Fin d)) × PointConfig (EuclideanSpace ℝ (Fin d)) |
        P (p.1.window D).pts (p.2.window D).pts} := by
  filter_upwards [ae_pts_subset_randomGeomHypergraphLaw n₁ n₂ ν hDm hD0] with ⟨ω₁, ω₂⟩ ⟨h1, h2⟩
  have hw1 : (ω₁.window D).pts = ω₁.pts := by rw [PointConfig.pts_window, Set.inter_eq_left.mpr h1]
  have hw2 : (ω₂.window D).pts = ω₂.pts := by rw [PointConfig.pts_window, Set.inter_eq_left.mpr h2]
  simp only [hw1, hw2]

/-- Under `randomGeomHypergraphLaw n₁ n₂ ν`, when `ν` is supported on a bounded measurable set `D`
(`ν Dᶜ = 0`), the unwindowed connectedness event is null-measurable. -/
theorem nullMeasurableSet_connected_geomBipartiteGraph {d : ℕ} (n₁ n₂ : ℝ≥0)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (hD0 : ν Dᶜ = 0) (r : ℝ) :
    NullMeasurableSet {p | (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts r).Connected}
      (randomGeomHypergraphLaw n₁ n₂ ν) :=
  (measurableSet_connected_geomBipartiteGraph_window hDb hDm r).nullMeasurableSet.congr
    (ae_eq_window_pts n₁ n₂ ν hDm hD0
      (fun A B ↦ (SimpleGraph.geomBipartiteGraph A B r).Connected)).symm

/-- Under `randomGeomHypergraphLaw n₁ n₂ ν`, when `ν` is supported on a bounded measurable set `D`
(`ν Dᶜ = 0`), the unwindowed hypergraph connectedness event is null-measurable. -/
theorem nullMeasurableSet_isConnected_geomInducedHypergraph {d : ℕ} (n₁ n₂ : ℝ≥0)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (hD0 : ν Dᶜ = 0) (r : ℝ) :
    NullMeasurableSet {p | (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts r).IsConnected}
      (randomGeomHypergraphLaw n₁ n₂ ν) :=
  (measurableSet_isConnected_geomInducedHypergraph_window hDb hDm r).nullMeasurableSet.congr
    (ae_eq_window_pts n₁ n₂ ν hDm hD0
      (fun A B ↦ (Hypergraph.geomInducedHypergraph A B r).IsConnected)).symm

/-- Under `randomGeomHypergraphLaw n₁ n₂ ν` with `ν Dᶜ = 0` on a measurable set `D`, the
probability of connectedness equals the probability of windowed connectedness on `D`. -/
theorem measure_connected_geomBipartiteGraph_eq_window {d : ℕ} (n₁ n₂ : ℝ≥0)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D) (hD0 : ν Dᶜ = 0) (r : ℝ) :
    randomGeomHypergraphLaw n₁ n₂ ν
        {p | (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts r).Connected} =
      randomGeomHypergraphLaw n₁ n₂ ν
        {p | (SimpleGraph.geomBipartiteGraph (p.1.window D).pts (p.2.window D).pts r).Connected} :=
  measure_congr
    (ae_eq_window_pts n₁ n₂ ν hDm hD0 (fun A B ↦ (SimpleGraph.geomBipartiteGraph A B r).Connected))

/-- Under `randomGeomHypergraphLaw n₁ n₂ ν` with `ν Dᶜ = 0` on a measurable set `D`, the
probability of hypergraph connectedness equals the probability of windowed hypergraph connectedness
on `D`. -/
theorem measure_isConnected_geomInducedHypergraph_eq_window {d : ℕ} (n₁ n₂ : ℝ≥0)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D) (hD0 : ν Dᶜ = 0) (r : ℝ) :
    randomGeomHypergraphLaw n₁ n₂ ν
        {p | (Hypergraph.geomInducedHypergraph p.1.pts p.2.pts r).IsConnected} =
      randomGeomHypergraphLaw n₁ n₂ ν
        {p | (Hypergraph.geomInducedHypergraph
          (p.1.window D).pts (p.2.window D).pts r).IsConnected} :=
  measure_congr
    (ae_eq_window_pts n₁ n₂ ν hDm hD0
      (fun A B ↦ (Hypergraph.geomInducedHypergraph A B r).IsConnected))

end ConnectednessMeasurability

end ProbabilityTheory

/-! ### 5. Domain-Authentic Non-Vacuity and Non-Tautology Witnesses -/

namespace Hypergraph

open _root_.Hypergraph

section GeometricWitnesses

private lemma norm_euclidean_e1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: two points `0` and `e₁` joined via the
midpoint center `(1 / 2) • e₁` at threshold radius `r = 1` yield a connected geometric bipartite
graph and a connected geometric hypergraph. -/
theorem exists_connected_geomBipartiteGraph_euclidean :
    ∃ (A B : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ),
      A.Nonempty ∧ B.Nonempty ∧ 0 < r ∧
        (SimpleGraph.geomBipartiteGraph A B r).Connected ∧
        (geomInducedHypergraph A B r).IsConnected := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₁
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {0, e₁}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {m}
  have hm0 : dist (0 : EuclideanSpace ℝ (Fin 2)) m < 1 := by
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (by norm_num), norm_euclidean_e1]; norm_num
  have hme₁ : dist e₁ m < 1 := by
    have hsub : e₁ - m = (1 / 2 : ℝ) • e₁ := by dsimp [m]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by norm_num), norm_euclidean_e1]
    norm_num
  have hcov : ∀ b : B, ∃ a : A, dist a.1 b.1 < 1 := fun b ↦
    ⟨⟨0, Set.mem_insert 0 {e₁}⟩, (Set.mem_singleton_iff.mp b.2).symm ▸ hm0⟩
  have hconnH : (geomInducedHypergraph A B 1).IsConnected := by
    rw [isConnected_def]
    refine ⟨by rw [geomInducedHypergraph_vertexSet]; exact Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
    have hu : dist u.1 m < 1 := by
      rcases u.2 with h | h <;> [exact h.symm ▸ hm0; exact h.symm ▸ hme₁]
    have hv : dist v.1 m < 1 := by
      rcases v.2 with h | h <;> [exact h.symm ▸ hm0; exact h.symm ▸ hme₁]
    exact VertReachable.of_adj
      (geomInducedHypergraph_adj_iff.mpr ⟨⟨m, Set.mem_singleton m⟩, hu, hv⟩)
  have hconnG : (SimpleGraph.geomBipartiteGraph A B 1).Connected :=
    (connected_geomBipartiteGraph_iff_isConnected_geomInducedHypergraph
      ⟨⟨0, Set.mem_insert 0 {e₁}⟩⟩ hcov).mpr hconnH
  exact ⟨A, B, 1, ⟨0, Set.mem_insert 0 _⟩, ⟨m, Set.mem_singleton m⟩, zero_lt_one, hconnG, hconnH⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the same configuration `{0, e₁}` and `{m}` is
disconnected at threshold radius `r = 1 / 3`. -/
theorem exists_not_connected_geomBipartiteGraph_euclidean :
    ∃ (A B : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ),
      A.Nonempty ∧ B.Nonempty ∧ 0 < r ∧
        ¬ (SimpleGraph.geomBipartiteGraph A B r).Connected ∧
        ¬ (geomInducedHypergraph A B r).IsConnected := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₁
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {0, e₁}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {m}
  have hm0_ge : (1 / 3 : ℝ) ≤ dist (0 : EuclideanSpace ℝ (Fin 2)) m := by
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (by norm_num), norm_euclidean_e1]; norm_num
  have hnotH : ¬ (geomInducedHypergraph A B (1 / 3)).IsConnected := by
    intro hc
    rw [isConnected_def] at hc
    have h0e := hc.2 (Set.mem_univ ⟨0, Set.mem_insert 0 {e₁}⟩)
      (Set.mem_univ ⟨e₁, Set.mem_insert_of_mem 0 rfl⟩)
    rw [vertReachable_def] at h0e
    have hzero : ∀ {v : A}, Relation.ReflTransGen (geomInducedHypergraph A B (1 / 3)).Adj
        ⟨0, Set.mem_insert 0 {e₁}⟩ v → v = ⟨0, Set.mem_insert 0 {e₁}⟩ := by
      intro v hv
      induction hv with
      | refl => rfl
      | @tail x y _ hadj ih =>
        subst ih
        obtain ⟨b, h0b, _⟩ := geomInducedHypergraph_adj_iff.mp hadj
        exact absurd ((Set.mem_singleton_iff.mp b.2) ▸ h0b) (not_lt.mpr hm0_ge)
    have h0ne1 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₁ := fun h ↦ by
      have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      simp [e₁] at hcoord
    exact h0ne1.symm (congrArg Subtype.val (hzero h0e.2.2))
  have hnotG : ¬ (SimpleGraph.geomBipartiteGraph A B (1 / 3)).Connected := fun hc ↦
    hnotH (isConnected_geomInducedHypergraph_of_connected_geomBipartiteGraph hc
      ⟨⟨0, Set.mem_insert 0 _⟩⟩)
  exact ⟨A, B, 1 / 3, ⟨0, Set.mem_insert 0 _⟩, ⟨m, Set.mem_singleton m⟩, by norm_num, hnotG, hnotH⟩

end GeometricWitnesses

end Hypergraph

namespace ProbabilityTheory

open _root_.ProbabilityTheory
open MeasureTheory

section ModelWitness

/-- Positive non-vacuity witness for `randomGeomHypergraphLaw`: uniform density `f = 1` on the unit
cube `unitCube 2 ⊆ EuclideanSpace ℝ (Fin 2)` defines an atomless probability intensity measure `ν`
with `ν (unitCube 2)ᶜ = 0`, inducing the probability law `randomGeomHypergraphLaw 4 2 ν` whose
unwindowed connectedness event at radius `r = 1` is null-measurable. -/
theorem exists_randomGeomHypergraphLaw_densityMeasure_unitCube :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsLocallyFiniteMeasure ν) (_ : NullSingletonClass ν),
      IsProbabilityMeasure ν ∧
      ν (unitCube 2)ᶜ = 0 ∧
      IsProbabilityMeasure (randomGeomHypergraphLaw 4 2 ν) ∧
      NullMeasurableSet
        {p : PointConfig (EuclideanSpace ℝ (Fin 2)) × PointConfig (EuclideanSpace ℝ (Fin 2)) |
          (SimpleGraph.geomBipartiteGraph p.1.pts p.2.pts 1).Connected}
        (randomGeomHypergraphLaw 4 2 ν) := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := unitCube 2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := densityMeasure D f
  have hDm : MeasurableSet D := measurableSet_unitCube 2
  have hDb : Bornology.IsBounded D := isBounded_unitCube 2
  have hf_int : IntegrableOn f D volume := by
    refine integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_lt_top.ne)
  have hf_one : ∫ x in D, f x = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    simp [D, Measure.real, volume_unitCube]
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_densityMeasure_of_integral hDm (fun _ _ ↦ zero_le_one) hf_int hf_one
  have hnull : NullSingletonClass ν := nullSingletonClass_densityMeasure (by decide : 0 < 2) D f
  have hcompl : ν Dᶜ = 0 := densityMeasure_compl_eq_zero hDm f
  exact ⟨ν, inferInstance, hnull, hprob, hcompl,
    isProbabilityMeasure_randomGeomHypergraphLaw 4 2 ν,
    nullMeasurableSet_connected_geomBipartiteGraph 4 2 ν hDb hDm hcompl 1⟩

end ModelWitness

end ProbabilityTheory

end Papers.arxiv_2309_09305
