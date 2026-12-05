module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Dense clusters in
   hypergraphs", arXiv:2304.02752, https://arxiv.org/abs/2304.02752. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Weighted Hypergraphs, Subhypergraphs, Quotients, and Support Matrices

This module formalizes Section 2 of Yuly Billig's *"Dense clusters in hypergraphs"*
(`arXiv:2304.02752`), building weighted finite multi-hypergraphs `WeightedHypergraph V E` on top
of `MultiHypergraph V E`, together with dual weighted hypergraphs, subhypergraphs, quotient
hypergraphs, hypergraph density, and support matrices.

## Main declarations

- `WeightedHypergraph`, `WeightedHypergraph.ofMultiHypergraph`, `WeightedHypergraph.dual`:
  weighted finite multi-hypergraphs with vertex weights `vWeight : V → ℝ` and hyperedge weights
  `eWeight : E → ℝ`, the unweighted specialization with unit weights, and transpose duality
  `H.dual`.
- `WeightedHypergraph.HasPosWeights`, `WeightedHypergraph.IsStanding`: positivity of vertex and
  hyperedge weights, and the standing non-degeneracy assumption that every vertex belongs to some
  hyperedge and every hyperedge has nonempty support.
- `WeightedHypergraph.wtV`, `WeightedHypergraph.wtE`: total vertex and hyperedge subset weights.
- `WeightedHypergraph.IsSubhypergraphPair`, `WeightedHypergraph.IsQuotientPair`,
  `WeightedHypergraph.restrict`, `isSubhypergraphPair_iff_isQuotientPair_sdiff`,
  `isSubhypergraphPair_iff_dual_isQuotientPair`: subhypergraphs, quotient hypergraphs, restricted
  hypergraphs/factors, and the complement and duality equivalences between subhypergraphs and
  quotients.
- `WeightedHypergraph.alpha`, `WeightedHypergraph.pairAlpha`, `alpha_dual`,
  `alpha_eq_weighted_avg`, `dual_pairAlpha_le_inv_of_forall_le`: hypergraph density, dual density
  inversion, weighted-average decomposition across a proper subhypergraph and its quotient, and
  duality preservation of density maximality.
- `WeightedHypergraph.IsSupportMatrix`, `WeightedHypergraph.colSum`, `WeightedHypergraph.sMax`,
  `pairAlpha_le_sMax_of_isSupportMatrix`, `exists_isSupportMatrix`: support matrices, column
  sums `s_j`, maximum column sum `s_{\max}(A)`, the upper bound `α(H') ≤ s_{\max}(A)` for every
  nonempty-vertex subhypergraph `H' ⊂ H`, and existence of an explicit support matrix under the
  standing assumptions.

## Source correspondence

- `main.tex`, Section 2:
  - Section 2 definitions (weighted hypergraphs, `wt`, `H^*`, subhypergraphs, quotients):
    `WeightedHypergraph`, `WeightedHypergraph.wtV`, `WeightedHypergraph.wtE`,
    `WeightedHypergraph.dual`, `WeightedHypergraph.IsSubhypergraphPair`,
    `WeightedHypergraph.IsQuotientPair`, `WeightedHypergraph.restrict`.
  - Section 2 elementary lemma on subhypergraphs and quotients:
    `isSubhypergraphPair_iff_isQuotientPair_sdiff` (part (a)),
    `isSubhypergraphPair_iff_dual_isQuotientPair` (part (b)).
  - Section 2 density definition and density lemma:
    `WeightedHypergraph.alpha`, `WeightedHypergraph.pairAlpha`,
    `WeightedHypergraph.alpha_dual` (part (a)),
    `WeightedHypergraph.alpha_eq_weighted_avg` (part (b)),
    `WeightedHypergraph.dual_pairAlpha_le_inv_of_forall_le` (part (c)).
  - Section 2 standing non-degeneracy assumption: `WeightedHypergraph.IsStanding`.
  - Section 2 support matrix definition, `s_j`, `s_{\max}`:
    `WeightedHypergraph.IsSupportMatrix`, `WeightedHypergraph.colSum`,
    `WeightedHypergraph.sMax`.
  - Section 2 upper bound proposition:
    `WeightedHypergraph.pairAlpha_le_sMax_of_isSupportMatrix`,
    `WeightedHypergraph.restrict_alpha_le_sMax_of_isSupportMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2304_02752

/-! ### Weighted hypergraphs, duality, positivity, and standing assumptions -/

/-- A *weighted finite multi-hypergraph* over ambient vertex type `V` and hyperedge-index type
`E`, pairing a finite multi-hypergraph `base : MultiHypergraph V E` with vertex weights
`vWeight : V → ℝ` and hyperedge weights `eWeight : E → ℝ`. -/
@[ext]
structure WeightedHypergraph (V E : Type*) where
  /-- The underlying finite edge-indexed multi-hypergraph `(V, E, \mathrm{supp})`. -/
  base : MultiHypergraph V E
  /-- The vertex weight function `w : V → ℝ`. -/
  vWeight : V → ℝ
  /-- The hyperedge weight function `u : E → ℝ`. -/
  eWeight : E → ℝ

namespace WeightedHypergraph

section Basic

variable {V E : Type*}

/-- The finite vertex set `V(H)` of a weighted hypergraph `H`. -/
def verts (H : WeightedHypergraph V E) : Finset V :=
  H.base.verts

/-- Definitional unfolding of `H.verts`. -/
lemma verts_def (H : WeightedHypergraph V E) : H.verts = H.base.verts := rfl

/-- The finite hyperedge-index set `E(H)` of a weighted hypergraph `H`. -/
def edges (H : WeightedHypergraph V E) : Finset E :=
  H.base.edges

/-- Definitional unfolding of `H.edges`. -/
lemma edges_def (H : WeightedHypergraph V E) : H.edges = H.base.edges := rfl

/-- The support map `\mathrm{supp}_H : E → Finset V` of a weighted hypergraph `H`. -/
def inc (H : WeightedHypergraph V E) : E → Finset V :=
  H.base.inc

/-- Definitional unfolding of `H.inc`. -/
lemma inc_def (H : WeightedHypergraph V E) : H.inc = H.base.inc := rfl

/-- The finite set of hyperedges of `H` incident to vertex `v`. -/
noncomputable def incEdges (H : WeightedHypergraph V E) (v : V) : Finset E :=
  H.base.incEdges v

/-- Definitional unfolding of `H.incEdges v`. -/
lemma incEdges_def (H : WeightedHypergraph V E) (v : V) :
    H.incEdges v = H.base.incEdges v := rfl

/-- The degree of vertex `v` in `H`, counting incident hyperedges with multiplicity. -/
noncomputable def degree (H : WeightedHypergraph V E) (v : V) : ℕ :=
  H.base.degree v

/-- Definitional unfolding of `H.degree v`. -/
lemma degree_def (H : WeightedHypergraph V E) (v : V) :
    H.degree v = H.base.degree v := rfl

/-- The finite set of incidence flags `{(v, e) ∈ H.verts × H.edges | v ∈ H.inc e}` of `H`. -/
noncomputable def flags (H : WeightedHypergraph V E) : Finset (V × E) :=
  H.base.flags

/-- Definitional unfolding of `H.flags`. -/
lemma flags_def (H : WeightedHypergraph V E) : H.flags = H.base.flags := rfl

/-- Every active hyperedge `e ∈ H.edges` has support contained in `H.verts`. -/
lemma inc_subset_verts (H : WeightedHypergraph V E) {e : E} (he : e ∈ H.edges) :
    H.inc e ⊆ H.verts :=
  H.base.inc_subset_verts he

/-- Every inactive index `e ∉ H.edges` has empty support in `H`. -/
lemma inc_eq_empty_of_notMem (H : WeightedHypergraph V E) {e : E} (he : e ∉ H.edges) :
    H.inc e = ∅ :=
  H.base.inc_eq_empty_of_notMem he

/-- If `v ∈ H.inc e`, then `e ∈ H.edges`. -/
lemma mem_edges_of_mem_inc {H : WeightedHypergraph V E} {e : E} {v : V} (hv : v ∈ H.inc e) :
    e ∈ H.edges :=
  H.base.mem_edges_of_mem_inc hv

/-- If `v ∈ H.inc e`, then `v ∈ H.verts`. -/
lemma mem_verts_of_mem_inc {H : WeightedHypergraph V E} {e : E} {v : V} (hv : v ∈ H.inc e) :
    v ∈ H.verts :=
  H.base.mem_verts_of_mem_inc hv

/-- Membership characterization of `H.incEdges v`. -/
@[simp, grind =] lemma mem_incEdges_iff {H : WeightedHypergraph V E} {v : V} {e : E} :
    e ∈ H.incEdges v ↔ e ∈ H.edges ∧ v ∈ H.inc e :=
  MultiHypergraph.mem_incEdges_iff

/-- Every hyperedge incident to `v` belongs to `H.edges`. -/
lemma incEdges_subset_edges (H : WeightedHypergraph V E) (v : V) :
    H.incEdges v ⊆ H.edges :=
  H.base.incEdges_subset_edges v

/-- Any `v ∉ H.verts` has empty incident hyperedge set `H.incEdges v`. -/
lemma incEdges_eq_empty_of_notMem {H : WeightedHypergraph V E} {v : V} (hv : v ∉ H.verts) :
    H.incEdges v = ∅ :=
  H.base.incEdges_eq_empty_of_notMem hv

/-- Full three-conjunct membership characterization for `H.flags`. -/
lemma mem_flags_iff_mem_verts_and_edges {H : WeightedHypergraph V E} {p : V × E} :
    p ∈ H.flags ↔ p.1 ∈ H.verts ∧ p.2 ∈ H.edges ∧ p.1 ∈ H.inc p.2 :=
  MultiHypergraph.mem_flags_iff_mem_verts_and_edges

/-- Simplified membership characterization of `H.flags`. -/
@[simp, grind =] lemma mem_flags_iff {H : WeightedHypergraph V E} {p : V × E} :
    p ∈ H.flags ↔ p.2 ∈ H.edges ∧ p.1 ∈ H.inc p.2 :=
  MultiHypergraph.mem_flags_iff

/-- Constructs an unweighted `WeightedHypergraph V E` from a `MultiHypergraph V E` by assigning
unit weights `1` to every vertex and hyperedge. -/
def ofMultiHypergraph (base : MultiHypergraph V E) : WeightedHypergraph V E where
  base := base
  vWeight := fun _ ↦ 1
  eWeight := fun _ ↦ 1

/-- Definitional unfolding of `ofMultiHypergraph base`. -/
lemma ofMultiHypergraph_def (base : MultiHypergraph V E) :
    ofMultiHypergraph base = ⟨base, fun _ ↦ 1, fun _ ↦ 1⟩ := rfl

/-- The underlying multi-hypergraph of `ofMultiHypergraph base` is `base`. -/
@[simp, grind =] lemma ofMultiHypergraph_base (base : MultiHypergraph V E) :
    (ofMultiHypergraph base).base = base := rfl

/-- The vertex set of `ofMultiHypergraph base` is `base.verts`. -/
@[simp, grind =] lemma ofMultiHypergraph_verts (base : MultiHypergraph V E) :
    (ofMultiHypergraph base).verts = base.verts := rfl

/-- The hyperedge set of `ofMultiHypergraph base` is `base.edges`. -/
@[simp, grind =] lemma ofMultiHypergraph_edges (base : MultiHypergraph V E) :
    (ofMultiHypergraph base).edges = base.edges := rfl

/-- The support map of `ofMultiHypergraph base` is `base.inc`. -/
@[simp, grind =] lemma ofMultiHypergraph_inc (base : MultiHypergraph V E) :
    (ofMultiHypergraph base).inc = base.inc := rfl

/-- The incident-edge set of `ofMultiHypergraph base` at `v` is `base.incEdges v`. -/
@[simp, grind =] lemma ofMultiHypergraph_incEdges (base : MultiHypergraph V E) (v : V) :
    (ofMultiHypergraph base).incEdges v = base.incEdges v := rfl

/-- Every vertex has weight `1` in `ofMultiHypergraph base`. -/
@[simp, grind =] lemma ofMultiHypergraph_vWeight (base : MultiHypergraph V E) (v : V) :
    (ofMultiHypergraph base).vWeight v = 1 := rfl

/-- Every hyperedge has weight `1` in `ofMultiHypergraph base`. -/
@[simp, grind =] lemma ofMultiHypergraph_eWeight (base : MultiHypergraph V E) (e : E) :
    (ofMultiHypergraph base).eWeight e = 1 := rfl

/-- The *dual weighted hypergraph* `H^*` (`H.dual`) swaps vertices and hyperedges
(`verts := H.edges`, `edges := H.verts`, `inc := H.incEdges`) and exchanges `vWeight` with
`eWeight`. -/
noncomputable def dual (H : WeightedHypergraph V E) : WeightedHypergraph E V where
  base := H.base.dual
  vWeight := H.eWeight
  eWeight := H.vWeight

/-- Definitional unfolding of `H.dual`. -/
lemma dual_def (H : WeightedHypergraph V E) :
    H.dual = ⟨H.base.dual, H.eWeight, H.vWeight⟩ := rfl

/-- The underlying multi-hypergraph of `H.dual` is `H.base.dual`. -/
@[simp, grind =] lemma dual_base (H : WeightedHypergraph V E) :
    H.dual.base = H.base.dual := rfl

/-- The vertex set of `H.dual` is `H.edges`. -/
@[simp, grind =] lemma dual_verts (H : WeightedHypergraph V E) : H.dual.verts = H.edges := rfl

/-- The hyperedge set of `H.dual` is `H.verts`. -/
@[simp, grind =] lemma dual_edges (H : WeightedHypergraph V E) : H.dual.edges = H.verts := rfl

/-- The support of dual hyperedge `v` in `H.dual` is `H.incEdges v`. -/
@[simp, grind =] lemma dual_inc (H : WeightedHypergraph V E) (v : V) :
    H.dual.inc v = H.incEdges v := rfl

/-- The incident-edge set of `e` in `H.dual` is `H.inc e`. -/
@[simp, grind =] lemma dual_incEdges (H : WeightedHypergraph V E) (e : E) :
    H.dual.incEdges e = H.inc e :=
  H.base.incEdges_dual e

/-- The vertex weight of `H.dual` is `H.eWeight`. -/
@[simp, grind =] lemma dual_vWeight (H : WeightedHypergraph V E) :
    H.dual.vWeight = H.eWeight := rfl

/-- The hyperedge weight of `H.dual` is `H.vWeight`. -/
@[simp, grind =] lemma dual_eWeight (H : WeightedHypergraph V E) :
    H.dual.eWeight = H.vWeight := rfl

/-- Dualizing twice recovers `H` identically. -/
@[simp, grind =] theorem dual_dual (H : WeightedHypergraph V E) : H.dual.dual = H :=
  WeightedHypergraph.ext H.base.dual_dual rfl rfl

/-- `H` has *positive weights* if `0 < H.vWeight v` for all `v ∈ H.verts` and `0 < H.eWeight e`
for all `e ∈ H.edges`. -/
def HasPosWeights (H : WeightedHypergraph V E) : Prop :=
  (∀ v ∈ H.verts, 0 < H.vWeight v) ∧ (∀ e ∈ H.edges, 0 < H.eWeight e)

/-- Characterization of `H.HasPosWeights`. -/
@[grind =] lemma hasPosWeights_iff {H : WeightedHypergraph V E} :
    H.HasPosWeights ↔
      (∀ v ∈ H.verts, 0 < H.vWeight v) ∧ (∀ e ∈ H.edges, 0 < H.eWeight e) :=
  Iff.rfl

/-- Positivity of vertex weights from `H.HasPosWeights`. -/
lemma HasPosWeights.vWeight_pos {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {v : V} (hv : v ∈ H.verts) : 0 < H.vWeight v :=
  hpos.1 v hv

/-- Positivity of hyperedge weights from `H.HasPosWeights`. -/
lemma HasPosWeights.eWeight_pos {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {e : E} (he : e ∈ H.edges) : 0 < H.eWeight e :=
  hpos.2 e he

/-- Nonnegativity of vertex weights from `H.HasPosWeights`. -/
lemma HasPosWeights.vWeight_nonneg {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {v : V} (hv : v ∈ H.verts) : 0 ≤ H.vWeight v :=
  (hpos.vWeight_pos hv).le

/-- Nonnegativity of hyperedge weights from `H.HasPosWeights`. -/
lemma HasPosWeights.eWeight_nonneg {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {e : E} (he : e ∈ H.edges) : 0 ≤ H.eWeight e :=
  (hpos.eWeight_pos he).le

/-- Nonvanishing of vertex weights from `H.HasPosWeights`. -/
lemma HasPosWeights.vWeight_ne_zero {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {v : V} (hv : v ∈ H.verts) : H.vWeight v ≠ 0 :=
  (hpos.vWeight_pos hv).ne'

/-- Nonvanishing of hyperedge weights from `H.HasPosWeights`. -/
lemma HasPosWeights.eWeight_ne_zero {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {e : E} (he : e ∈ H.edges) : H.eWeight e ≠ 0 :=
  (hpos.eWeight_pos he).ne'

/-- `H.dual` has positive weights if and only if `H` does. -/
@[simp, grind =] lemma hasPosWeights_dual_iff (H : WeightedHypergraph V E) :
    H.dual.HasPosWeights ↔ H.HasPosWeights := by
  simp only [HasPosWeights, dual_verts, dual_edges, dual_vWeight, dual_eWeight, and_comm]

/-- Every unweighted hypergraph `ofMultiHypergraph base` has positive weights. -/
@[simp] lemma ofMultiHypergraph_hasPosWeights (base : MultiHypergraph V E) :
    (ofMultiHypergraph base).HasPosWeights :=
  ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one⟩

/-- Standing non-degeneracy assumption for weighted hypergraphs: every vertex `v ∈ H.verts`
belongs to at least one hyperedge `e ∈ H.edges`, and every hyperedge `e ∈ H.edges` has nonempty
support `H.inc e`. -/
def IsStanding (H : WeightedHypergraph V E) : Prop :=
  (∀ v ∈ H.verts, ∃ e ∈ H.edges, v ∈ H.inc e) ∧ (∀ e ∈ H.edges, (H.inc e).Nonempty)

/-- Characterization of `H.IsStanding`. -/
@[grind =] lemma isStanding_iff {H : WeightedHypergraph V E} :
    H.IsStanding ↔
      (∀ v ∈ H.verts, ∃ e ∈ H.edges, v ∈ H.inc e) ∧ (∀ e ∈ H.edges, (H.inc e).Nonempty) :=
  Iff.rfl

/-- Characterization of `H.IsStanding` in terms of nonemptiness of `H.incEdges v` and `H.inc e`. -/
lemma isStanding_iff_nonempty {H : WeightedHypergraph V E} :
    H.IsStanding ↔
      (∀ v ∈ H.verts, (H.incEdges v).Nonempty) ∧ (∀ e ∈ H.edges, (H.inc e).Nonempty) := by
  simp only [isStanding_iff, Finset.Nonempty, mem_incEdges_iff]

/-- Every vertex in a standing hypergraph belongs to an active hyperedge. -/
lemma IsStanding.exists_edge_mem {H : WeightedHypergraph V E} (hs : H.IsStanding)
    {v : V} (hv : v ∈ H.verts) : ∃ e ∈ H.edges, v ∈ H.inc e :=
  hs.1 v hv

/-- Every active hyperedge in a standing hypergraph has nonempty support. -/
lemma IsStanding.inc_nonempty {H : WeightedHypergraph V E} (hs : H.IsStanding)
    {e : E} (he : e ∈ H.edges) : (H.inc e).Nonempty :=
  hs.2 e he

/-- Every vertex in a standing hypergraph has nonempty incident-edge set. -/
lemma IsStanding.incEdges_nonempty {H : WeightedHypergraph V E} (hs : H.IsStanding)
    {v : V} (hv : v ∈ H.verts) : (H.incEdges v).Nonempty :=
  (isStanding_iff_nonempty.mp hs).1 v hv

/-- The standing assumption is self-dual: `H.dual.IsStanding ↔ H.IsStanding`. -/
@[simp, grind =] lemma isStanding_dual_iff (H : WeightedHypergraph V E) :
    H.dual.IsStanding ↔ H.IsStanding := by
  simp only [isStanding_iff, dual_verts, dual_edges, dual_inc]
  constructor <;> rintro ⟨h₁, h₂⟩
  · refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨e, he⟩ := h₂ v hv
      rw [mem_incEdges_iff] at he
      exact ⟨e, he.1, he.2⟩
    · obtain ⟨v, _, hv⟩ := h₁ e he
      rw [mem_incEdges_iff] at hv
      exact ⟨v, hv.2⟩
  · refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨v, hv⟩ := h₂ e he
      exact ⟨v, H.inc_subset_verts he hv, mem_incEdges_iff.mpr ⟨he, hv⟩⟩
    · obtain ⟨e, he, hve⟩ := h₁ v hv
      exact ⟨e, mem_incEdges_iff.mpr ⟨he, hve⟩⟩

/-- In a standing hypergraph, nonempty vertex set implies nonempty hyperedge set. -/
lemma IsStanding.edges_nonempty_of_verts_nonempty {H : WeightedHypergraph V E}
    (hs : H.IsStanding) (hV : H.verts.Nonempty) : H.edges.Nonempty := by
  obtain ⟨v, hv⟩ := hV
  obtain ⟨e, he, _⟩ := hs.exists_edge_mem hv
  exact ⟨e, he⟩

/-- In a standing hypergraph, nonempty hyperedge set implies nonempty vertex set. -/
lemma IsStanding.verts_nonempty_of_edges_nonempty {H : WeightedHypergraph V E}
    (hs : H.IsStanding) (hE : H.edges.Nonempty) : H.verts.Nonempty := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨v, hv⟩ := hs.inc_nonempty he
  exact ⟨v, H.inc_subset_verts he hv⟩

/-- In a standing hypergraph, `H.verts.Nonempty ↔ H.edges.Nonempty`. -/
lemma IsStanding.verts_nonempty_iff_edges_nonempty {H : WeightedHypergraph V E}
    (hs : H.IsStanding) : H.verts.Nonempty ↔ H.edges.Nonempty :=
  ⟨hs.edges_nonempty_of_verts_nonempty, hs.verts_nonempty_of_edges_nonempty⟩

end Basic

/-! ### Subset weights `wtV` and `wtE` -/

section Weights

variable {V E : Type*}

/-- Total weight `\mathrm{wt}(V') = \sum_{v \in V'} w(v)` of a vertex subset `V' : Finset V`. -/
def wtV (H : WeightedHypergraph V E) (V' : Finset V) : ℝ :=
  ∑ v ∈ V', H.vWeight v

/-- Definitional unfolding of `H.wtV V'`. -/
lemma wtV_def (H : WeightedHypergraph V E) (V' : Finset V) :
    H.wtV V' = ∑ v ∈ V', H.vWeight v := rfl

/-- Total weight `\mathrm{wt}(E') = \sum_{e \in E'} u(e)` of a hyperedge subset `E' : Finset E`. -/
def wtE (H : WeightedHypergraph V E) (E' : Finset E) : ℝ :=
  ∑ e ∈ E', H.eWeight e

/-- Definitional unfolding of `H.wtE E'`. -/
lemma wtE_def (H : WeightedHypergraph V E) (E' : Finset E) :
    H.wtE E' = ∑ e ∈ E', H.eWeight e := rfl

/-- Empty vertex subset has weight `0`. -/
@[simp, grind =] lemma wtV_empty (H : WeightedHypergraph V E) : H.wtV ∅ = 0 := by
  rw [wtV_def, Finset.sum_empty]

/-- Empty hyperedge subset has weight `0`. -/
@[simp, grind =] lemma wtE_empty (H : WeightedHypergraph V E) : H.wtE ∅ = 0 := by
  rw [wtE_def, Finset.sum_empty]

/-- Vertex subset weights in `H.dual` equal hyperedge subset weights in `H`. -/
@[simp, grind =] lemma wtV_dual (H : WeightedHypergraph V E) (E' : Finset E) :
    H.dual.wtV E' = H.wtE E' := rfl

/-- Hyperedge subset weights in `H.dual` equal vertex subset weights in `H`. -/
@[simp, grind =] lemma wtE_dual (H : WeightedHypergraph V E) (V' : Finset V) :
    H.dual.wtE V' = H.wtV V' := rfl

/-- In `ofMultiHypergraph base`, `wtV V'` equals `#V'`. -/
@[simp, grind =] lemma ofMultiHypergraph_wtV (base : MultiHypergraph V E) (V' : Finset V) :
    (ofMultiHypergraph base).wtV V' = (#V' : ℝ) := by
  simp [wtV_def]

/-- In `ofMultiHypergraph base`, `wtE E'` equals `#E'`. -/
@[simp, grind =] lemma ofMultiHypergraph_wtE (base : MultiHypergraph V E) (E' : Finset E) :
    (ofMultiHypergraph base).wtE E' = (#E' : ℝ) := by
  simp [wtE_def]

/-- Nonnegativity of `H.wtV V'` when `V' ⊆ H.verts` and `H.HasPosWeights`. -/
lemma wtV_nonneg {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {V' : Finset V} (hV' : V' ⊆ H.verts) : 0 ≤ H.wtV V' :=
  Finset.sum_nonneg fun _ hv ↦ hpos.vWeight_nonneg (hV' hv)

/-- Nonnegativity of `H.wtE E'` when `E' ⊆ H.edges` and `H.HasPosWeights`. -/
lemma wtE_nonneg {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {E' : Finset E} (hE' : E' ⊆ H.edges) : 0 ≤ H.wtE E' :=
  Finset.sum_nonneg fun _ he ↦ hpos.eWeight_nonneg (hE' he)

/-- Positivity of `H.wtV V'` when `V' ⊆ H.verts`, `V'.Nonempty`, and `H.HasPosWeights`. -/
lemma wtV_pos {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {V' : Finset V} (hV' : V' ⊆ H.verts) (hne : V'.Nonempty) : 0 < H.wtV V' :=
  Finset.sum_pos (fun _ hv ↦ hpos.vWeight_pos (hV' hv)) hne

/-- Positivity of `H.wtE E'` when `E' ⊆ H.edges`, `E'.Nonempty`, and `H.HasPosWeights`. -/
lemma wtE_pos {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {E' : Finset E} (hE' : E' ⊆ H.edges) (hne : E'.Nonempty) : 0 < H.wtE E' :=
  Finset.sum_pos (fun _ he ↦ hpos.eWeight_pos (hE' he)) hne

/-- Positivity of `H.wtV V'` is equivalent to `V'.Nonempty` for `V' ⊆ H.verts`. -/
lemma wtV_pos_iff {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {V' : Finset V} (hV' : V' ⊆ H.verts) : 0 < H.wtV V' ↔ V'.Nonempty :=
  ⟨fun h ↦ by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, wtV_empty] at h
    exact lt_irrefl 0 h,
   wtV_pos hpos hV'⟩

/-- Positivity of `H.wtE E'` is equivalent to `E'.Nonempty` for `E' ⊆ H.edges`. -/
lemma wtE_pos_iff {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {E' : Finset E} (hE' : E' ⊆ H.edges) : 0 < H.wtE E' ↔ E'.Nonempty :=
  ⟨fun h ↦ by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, wtE_empty] at h
    exact lt_irrefl 0 h,
   wtE_pos hpos hE'⟩

/-- Monotonicity of `H.wtV` under inclusion inside `H.verts`. -/
lemma wtV_le_wtV_of_subset {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {V₁ V₂ : Finset V} (h₁₂ : V₁ ⊆ V₂) (h₂ : V₂ ⊆ H.verts) :
    H.wtV V₁ ≤ H.wtV V₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h₁₂ fun _ hv _ ↦ hpos.vWeight_nonneg (h₂ hv)

/-- Monotonicity of `H.wtE` under inclusion inside `H.edges`. -/
lemma wtE_le_wtE_of_subset {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {E₁ E₂ : Finset E} (h₁₂ : E₁ ⊆ E₂) (h₂ : E₂ ⊆ H.edges) :
    H.wtE E₁ ≤ H.wtE E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h₁₂ fun _ he _ ↦ hpos.eWeight_nonneg (h₂ he)

/-- Partition identity for vertex subset weights across `V'` and `H.verts \ V'`. -/
lemma wtV_add_wtV_sdiff [DecidableEq V] {H : WeightedHypergraph V E}
    {V' : Finset V} (hV' : V' ⊆ H.verts) :
    H.wtV V' + H.wtV (H.verts \ V') = H.wtV H.verts := by
  rw [wtV_def, wtV_def, wtV_def, add_comm]
  exact Finset.sum_sdiff hV'

/-- Partition identity for hyperedge subset weights across `E'` and `H.edges \ E'`. -/
lemma wtE_add_wtE_sdiff [DecidableEq E] {H : WeightedHypergraph V E}
    {E' : Finset E} (hE' : E' ⊆ H.edges) :
    H.wtE E' + H.wtE (H.edges \ E') = H.wtE H.edges := by
  rw [wtE_def, wtE_def, wtE_def, add_comm]
  exact Finset.sum_sdiff hE'

/-- Inclusion-exclusion identity for vertex subset weights. -/
lemma wtV_union_add_wtV_inter [DecidableEq V] (H : WeightedHypergraph V E)
    (V₁ V₂ : Finset V) :
    H.wtV (V₁ ∪ V₂) + H.wtV (V₁ ∩ V₂) = H.wtV V₁ + H.wtV V₂ :=
  Finset.sum_union_inter

/-- Inclusion-exclusion identity for hyperedge subset weights. -/
lemma wtE_union_add_wtE_inter [DecidableEq E] (H : WeightedHypergraph V E)
    (E₁ E₂ : Finset E) :
    H.wtE (E₁ ∪ E₂) + H.wtE (E₁ ∩ E₂) = H.wtE E₁ + H.wtE E₂ :=
  Finset.sum_union_inter

end Weights

/-! ### Subhypergraphs, quotient hypergraphs, and factors -/

section SubhypergraphAndQuotient

variable {V E : Type*}

/-- A pair `(V', E')` is a *subhypergraph* of `H` (`H' ⊂ H`) if `V' ⊆ H.verts`, `E' ⊆ H.edges`,
and `\mathrm{supp}_H(e) ⊆ V'` for every `e ∈ E'`. -/
def IsSubhypergraphPair (H : WeightedHypergraph V E) (V' : Finset V) (E' : Finset E) : Prop :=
  V' ⊆ H.verts ∧ E' ⊆ H.edges ∧ ∀ e ∈ E', H.inc e ⊆ V'

/-- Characterization of `H.IsSubhypergraphPair V' E'`. -/
@[grind =] lemma isSubhypergraphPair_iff {H : WeightedHypergraph V E}
    {V' : Finset V} {E' : Finset E} :
    H.IsSubhypergraphPair V' E' ↔
      V' ⊆ H.verts ∧ E' ⊆ H.edges ∧ ∀ e ∈ E', H.inc e ⊆ V' :=
  Iff.rfl

/-- A pair `(V'', E'')` is a *quotient hypergraph* of `H` if `V'' ⊆ H.verts`, `E'' ⊆ H.edges`,
and for every `v ∈ V''` and every `e ∈ H.edges` containing `v`, we have `e ∈ E''`. -/
def IsQuotientPair (H : WeightedHypergraph V E) (V'' : Finset V) (E'' : Finset E) : Prop :=
  V'' ⊆ H.verts ∧ E'' ⊆ H.edges ∧ ∀ v ∈ V'', ∀ e ∈ H.edges, v ∈ H.inc e → e ∈ E''

/-- Characterization of `H.IsQuotientPair V'' E''`. -/
@[grind =] lemma isQuotientPair_iff {H : WeightedHypergraph V E}
    {V'' : Finset V} {E'' : Finset E} :
    H.IsQuotientPair V'' E'' ↔
      V'' ⊆ H.verts ∧ E'' ⊆ H.edges ∧ ∀ v ∈ V'', ∀ e ∈ H.edges, v ∈ H.inc e → e ∈ E'' :=
  Iff.rfl

/-- The full pair `(H.verts, H.edges)` is a subhypergraph pair of `H`. -/
lemma isSubhypergraphPair_self (H : WeightedHypergraph V E) :
    H.IsSubhypergraphPair H.verts H.edges :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ he ↦ H.inc_subset_verts he⟩

/-- The empty pair `(∅, ∅)` is a subhypergraph pair of `H`. -/
lemma isSubhypergraphPair_empty (H : WeightedHypergraph V E) :
    H.IsSubhypergraphPair ∅ ∅ :=
  ⟨Finset.empty_subset _, Finset.empty_subset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

/-- Union of two subhypergraph pairs is a subhypergraph pair. -/
lemma IsSubhypergraphPair.union [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} {V₁ V₂ : Finset V} {E₁ E₂ : Finset E}
    (h₁ : H.IsSubhypergraphPair V₁ E₁) (h₂ : H.IsSubhypergraphPair V₂ E₂) :
    H.IsSubhypergraphPair (V₁ ∪ V₂) (E₁ ∪ E₂) := by
  refine ⟨Finset.union_subset h₁.1 h₂.1, Finset.union_subset h₁.2.1 h₂.2.1, fun e he ↦ ?_⟩
  rcases Finset.mem_union.mp he with he₁ | he₂
  · exact (h₁.2.2 e he₁).trans Finset.subset_union_left
  · exact (h₂.2.2 e he₂).trans Finset.subset_union_right

/-- Intersection of two subhypergraph pairs is a subhypergraph pair. -/
lemma IsSubhypergraphPair.inter [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} {V₁ V₂ : Finset V} {E₁ E₂ : Finset E}
    (h₁ : H.IsSubhypergraphPair V₁ E₁) (h₂ : H.IsSubhypergraphPair V₂ E₂) :
    H.IsSubhypergraphPair (V₁ ∩ V₂) (E₁ ∩ E₂) := by
  refine ⟨Finset.inter_subset_left.trans h₁.1, Finset.inter_subset_left.trans h₁.2.1,
    fun e he ↦ ?_⟩
  rcases Finset.mem_inter.mp he with ⟨he₁, he₂⟩
  exact Finset.subset_inter (h₁.2.2 e he₁) (h₂.2.2 e he₂)

/-- The full pair `(H.verts, H.edges)` is a quotient pair of `H`. -/
lemma isQuotientPair_self (H : WeightedHypergraph V E) :
    H.IsQuotientPair H.verts H.edges :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ _ he _ ↦ he⟩

/-- The empty pair `(∅, ∅)` is a quotient pair of `H`. -/
lemma isQuotientPair_empty (H : WeightedHypergraph V E) :
    H.IsQuotientPair ∅ ∅ :=
  ⟨Finset.empty_subset _, Finset.empty_subset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

/-- Restricts a weighted hypergraph `H` to `(V' ∩ H.verts, E' ∩ H.edges)` with restricted
incidence `H.inc e ∩ V'` and inherited weights `vWeight` and `eWeight`. On a subhypergraph pair
`(V', E')`, `H.inc e ∩ V' = H.inc e`; on a quotient pair `(V'', E'')`, this gives the quotient
hypergraph structure `\mathrm{supp}_{H''}(e) = \mathrm{supp}_H(e) \cap V''`. -/
noncomputable def restrict (H : WeightedHypergraph V E) (V' : Finset V) (E' : Finset E) :
    WeightedHypergraph V E where
  base :=
    { verts := @Finset.filter V (· ∈ V') (Classical.decPred _) H.verts
      edges := @Finset.filter E (· ∈ E') (Classical.decPred _) H.edges
      inc e := @ite _ (e ∈ H.edges ∧ e ∈ E') (Classical.dec _)
        (@Finset.filter V (· ∈ V') (Classical.decPred _) (H.inc e)) ∅
      inc_subset_verts e he := by
        classical
        have he' : e ∈ H.edges ∧ e ∈ E' :=
          (@Finset.mem_filter E (· ∈ E') (Classical.decPred _) H.edges e).mp he
        rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ e ∈ E')) inferInstance,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h he')]
        intro v hv
        have hv' := (@Finset.mem_filter V (· ∈ V') (Classical.decPred _) (H.inc e) v).mp hv
        exact (@Finset.mem_filter V (· ∈ V') (Classical.decPred _) H.verts v).mpr
          ⟨H.inc_subset_verts he'.1 hv'.1, hv'.2⟩
      inc_eq_empty_of_notMem e he := by
        classical
        have he' : ¬(e ∈ H.edges ∧ e ∈ E') := fun h ↦
          he ((@Finset.mem_filter E (· ∈ E') (Classical.decPred _) H.edges e).mpr h)
        rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ e ∈ E')) inferInstance]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (he' h) }
  vWeight := H.vWeight
  eWeight := H.eWeight

/-- Definitional unfolding of the fields of `H.restrict V' E'`. -/
lemma restrict_def (H : WeightedHypergraph V E) (V' : Finset V) (E' : Finset E) :
    (H.restrict V' E').verts = @Finset.filter V (· ∈ V') (Classical.decPred _) H.verts ∧
      (H.restrict V' E').edges = @Finset.filter E (· ∈ E') (Classical.decPred _) H.edges ∧
      (H.restrict V' E').vWeight = H.vWeight ∧
      (H.restrict V' E').eWeight = H.eWeight :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `H.restrict V' E'` inherits `vWeight` from `H`. -/
@[simp, grind =] lemma restrict_vWeight (H : WeightedHypergraph V E) (V' : Finset V)
    (E' : Finset E) : (H.restrict V' E').vWeight = H.vWeight := rfl

/-- `H.restrict V' E'` inherits `eWeight` from `H`. -/
@[simp, grind =] lemma restrict_eWeight (H : WeightedHypergraph V E) (V' : Finset V)
    (E' : Finset E) : (H.restrict V' E').eWeight = H.eWeight := rfl

/-- Membership characterization of `(H.restrict V' E').verts`. -/
@[simp, grind =] lemma mem_restrict_verts_iff {H : WeightedHypergraph V E}
    {V' : Finset V} {E' : Finset E} {v : V} :
    v ∈ (H.restrict V' E').verts ↔ v ∈ H.verts ∧ v ∈ V' :=
  @Finset.mem_filter V (· ∈ V') (Classical.decPred _) H.verts v

/-- Membership characterization of `(H.restrict V' E').edges`. -/
@[simp, grind =] lemma mem_restrict_edges_iff {H : WeightedHypergraph V E}
    {V' : Finset V} {E' : Finset E} {e : E} :
    e ∈ (H.restrict V' E').edges ↔ e ∈ H.edges ∧ e ∈ E' :=
  @Finset.mem_filter E (· ∈ E') (Classical.decPred _) H.edges e

/-- Membership characterization of `(H.restrict V' E').inc e`. -/
@[simp, grind =] lemma mem_restrict_inc_iff {H : WeightedHypergraph V E}
    {V' : Finset V} {E' : Finset E} {e : E} {v : V} :
    v ∈ (H.restrict V' E').inc e ↔ e ∈ H.edges ∧ e ∈ E' ∧ v ∈ H.inc e ∧ v ∈ V' := by
  classical
  change v ∈ @ite _ (e ∈ H.edges ∧ e ∈ E') (Classical.dec _)
    (@Finset.filter V (· ∈ V') (Classical.decPred _) (H.inc e)) ∅ ↔ _
  rw [Subsingleton.elim (Classical.dec (e ∈ H.edges ∧ e ∈ E')) inferInstance]
  split_ifs with h
  · simp [h.1, h.2, @Finset.mem_filter V (· ∈ V') (Classical.decPred _)]
  · simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun he he' _ _ ↦ h ⟨he, he'⟩

/-- If `V' ⊆ H.verts`, then `(H.restrict V' E').verts = V'`. -/
lemma restrict_verts_eq {H : WeightedHypergraph V E} {V' : Finset V} {E' : Finset E}
    (hV' : V' ⊆ H.verts) : (H.restrict V' E').verts = V' := by
  ext v
  simp only [mem_restrict_verts_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hV' h, h⟩⟩

/-- If `E' ⊆ H.edges`, then `(H.restrict V' E').edges = E'`. -/
lemma restrict_edges_eq {H : WeightedHypergraph V E} {V' : Finset V} {E' : Finset E}
    (hE' : E' ⊆ H.edges) : (H.restrict V' E').edges = E' := by
  ext e
  simp only [mem_restrict_edges_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE' h, h⟩⟩

/-- On a subhypergraph pair `(V', E')`, `(H.restrict V' E').inc e = H.inc e` for `e ∈ E'`. -/
lemma restrict_inc_of_isSubhypergraphPair {H : WeightedHypergraph V E}
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    {e : E} (he : e ∈ E') : (H.restrict V' E').inc e = H.inc e := by
  ext v
  simp only [mem_restrict_inc_iff]
  exact ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨hsub.2.1 he, he, h, hsub.2.2 e he h⟩⟩

/-- For any retained hyperedge `e ∈ H.edges ∩ E'`, `(H.restrict V' E').inc e = H.inc e ∩ V'`. -/
lemma restrict_inc_eq_inter [DecidableEq V] {H : WeightedHypergraph V E}
    {V' : Finset V} {E' : Finset E} {e : E} (he : e ∈ H.edges) (he' : e ∈ E') :
    (H.restrict V' E').inc e = H.inc e ∩ V' := by
  ext v
  simp only [mem_restrict_inc_iff, Finset.mem_inter]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨he, he', h⟩⟩

/-- On a subhypergraph pair `(V', E')`, the underlying multi-hypergraph `(H.restrict V' E').base`
is a subhypergraph of `H.base`. -/
lemma isSubhypergraph_base_restrict {H : WeightedHypergraph V E}
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E') :
    (H.restrict V' E').base.IsSubhypergraph H.base := by
  rw [MultiHypergraph.isSubhypergraph_iff]
  refine ⟨fun v hv ↦ (mem_restrict_verts_iff.mp hv).1,
    fun e he ↦ (mem_restrict_edges_iff.mp he).1, fun e he ↦ ?_⟩
  exact restrict_inc_of_isSubhypergraphPair hsub (mem_restrict_edges_iff.mp he).2

/-- Restriction preserves `HasPosWeights`. -/
lemma hasPosWeights_restrict {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (V' : Finset V) (E' : Finset E) : (H.restrict V' E').HasPosWeights :=
  ⟨fun _ hv ↦ hpos.vWeight_pos (mem_restrict_verts_iff.mp hv).1,
   fun _ he ↦ hpos.eWeight_pos (mem_restrict_edges_iff.mp he).1⟩

/-- Dualization commutes with restriction: `(H.restrict V' E').dual = H.dual.restrict E' V'`. -/
@[simp, grind =] theorem restrict_dual (H : WeightedHypergraph V E)
    (V' : Finset V) (E' : Finset E) :
    (H.restrict V' E').dual = H.dual.restrict E' V' := by
  refine WeightedHypergraph.ext (MultiHypergraph.ext ?_ ?_ ?_) rfl rfl
  · change (H.restrict V' E').dual.verts = (H.dual.restrict E' V').verts
    ext e
    simp only [dual_verts, mem_restrict_edges_iff, mem_restrict_verts_iff]
  · change (H.restrict V' E').dual.edges = (H.dual.restrict E' V').edges
    ext v
    simp only [dual_edges, mem_restrict_verts_iff, mem_restrict_edges_iff]
  · ext v e
    change e ∈ (H.restrict V' E').dual.inc v ↔ e ∈ (H.dual.restrict E' V').inc v
    simp only [dual_inc, mem_incEdges_iff, mem_restrict_edges_iff, mem_restrict_inc_iff,
      dual_edges]
    exact ⟨fun ⟨⟨he, he'⟩, _, _, hve, hv'⟩ ↦ ⟨H.inc_subset_verts he hve, hv', ⟨he, hve⟩, he'⟩,
      fun ⟨_, hv', ⟨he, hve⟩, he'⟩ ↦ ⟨⟨he, he'⟩, he, he', hve, hv'⟩⟩

/-- In a standing hypergraph, every vertex of a quotient pair `(V'', E'')` still belongs to some
hyperedge of the quotient `H.restrict V'' E''`. -/
lemma IsQuotientPair.exists_edge_mem_restrict {H : WeightedHypergraph V E} (hs : H.IsStanding)
    {V'' : Finset V} {E'' : Finset E} (hq : H.IsQuotientPair V'' E'')
    {v : V} (hv : v ∈ (H.restrict V'' E'').verts) :
    ∃ e ∈ (H.restrict V'' E'').edges, v ∈ (H.restrict V'' E'').inc e := by
  rcases mem_restrict_verts_iff.mp hv with ⟨hvH, hv''⟩
  obtain ⟨e, heH, hve⟩ := hs.exists_edge_mem hvH
  have he'' := hq.2.2 v hv'' e heH hve
  exact ⟨e, mem_restrict_edges_iff.mpr ⟨heH, he''⟩,
    mem_restrict_inc_iff.mpr ⟨heH, he'', hve, hv''⟩⟩

/-- **Subhypergraph-quotient complement equivalence.** A pair `(V', E')` with `V' ⊆ H.verts` and
`E' ⊆ H.edges` is a subhypergraph of `H` if and only if `(H.verts \ V', H.edges \ E')` is a
quotient hypergraph of `H`. -/
theorem isSubhypergraphPair_iff_isQuotientPair_sdiff [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} {V' : Finset V} {E' : Finset E}
    (hV' : V' ⊆ H.verts) (hE' : E' ⊆ H.edges) :
    H.IsSubhypergraphPair V' E' ↔ H.IsQuotientPair (H.verts \ V') (H.edges \ E') := by
  simp only [isSubhypergraphPair_iff, isQuotientPair_iff, hV', hE', true_and,
    Finset.sdiff_subset, Finset.mem_sdiff]
  constructor
  · intro hsub v ⟨_, hv'⟩ e heH hve
    exact ⟨heH, fun he' ↦ hv' (hsub e he' hve)⟩
  · intro hquot e he' v hve
    by_contra hv'
    exact (hquot v ⟨H.inc_subset_verts (hE' he') hve, hv'⟩ e (hE' he') hve).2 he'

/-- Symmetric complement equivalence: `(V'', E'')` with `V'' ⊆ H.verts` and `E'' ⊆ H.edges`
is a quotient pair of `H` if and only if `(H.verts \ V'', H.edges \ E'')` is a subhypergraph pair
of `H`. -/
theorem isQuotientPair_iff_isSubhypergraphPair_sdiff [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} {V'' : Finset V} {E'' : Finset E}
    (hV'' : V'' ⊆ H.verts) (hE'' : E'' ⊆ H.edges) :
    H.IsQuotientPair V'' E'' ↔ H.IsSubhypergraphPair (H.verts \ V'') (H.edges \ E'') := by
  have hiff := isSubhypergraphPair_iff_isQuotientPair_sdiff (H := H)
    (V' := H.verts \ V'') (E' := H.edges \ E'') Finset.sdiff_subset Finset.sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hV'', Finset.sdiff_sdiff_eq_self hE''] at hiff
  exact hiff.symm

/-- **Subhypergraph-quotient duality equivalence.** `(V', E')` is a subhypergraph pair of `H` if
and only if `(E', V')` is a quotient pair of `H.dual`. -/
theorem isSubhypergraphPair_iff_dual_isQuotientPair
    {H : WeightedHypergraph V E} {V' : Finset V} {E' : Finset E} :
    H.IsSubhypergraphPair V' E' ↔ H.dual.IsQuotientPair E' V' := by
  simp only [isSubhypergraphPair_iff, isQuotientPair_iff, dual_verts, dual_edges, dual_inc,
    mem_incEdges_iff, and_left_comm]
  constructor
  · intro ⟨hE', hV', hinc⟩
    refine ⟨hE', hV', fun e he' v hvH hve ↦ hinc e he' hve.2⟩
  · intro ⟨hE', hV', hquot⟩
    refine ⟨hE', hV', fun e he' v hve ↦ hquot e he' v (H.inc_subset_verts (hE' he') hve)
      ⟨hE' he', hve⟩⟩

/-- Dual form: `(V'', E'')` is a quotient pair of `H` if and only if `(E'', V'')` is a
subhypergraph pair of `H.dual`. -/
theorem isQuotientPair_iff_dual_isSubhypergraphPair
    {H : WeightedHypergraph V E} {V'' : Finset V} {E'' : Finset E} :
    H.IsQuotientPair V'' E'' ↔ H.dual.IsSubhypergraphPair E'' V'' := by
  have h := isSubhypergraphPair_iff_dual_isQuotientPair (H := H.dual) (V' := E'') (E' := V'')
  rw [dual_dual] at h
  exact h.symm

/-- `H.dual.IsQuotientPair E' V'` simplifies to `H.IsSubhypergraphPair V' E'`. -/
@[simp, grind =] theorem dual_isQuotientPair_iff
    {H : WeightedHypergraph V E} {E' : Finset E} {V' : Finset V} :
    H.dual.IsQuotientPair E' V' ↔ H.IsSubhypergraphPair V' E' :=
  isSubhypergraphPair_iff_dual_isQuotientPair.symm

/-- `H.dual.IsSubhypergraphPair E'' V''` simplifies to `H.IsQuotientPair V'' E''`. -/
@[simp, grind =] theorem dual_isSubhypergraphPair_iff
    {H : WeightedHypergraph V E} {E'' : Finset E} {V'' : Finset V} :
    H.dual.IsSubhypergraphPair E'' V'' ↔ H.IsQuotientPair V'' E'' :=
  isQuotientPair_iff_dual_isSubhypergraphPair.symm

end SubhypergraphAndQuotient

/-! ### Hypergraph density and Lemma `\label{density}` -/

section Density

variable {V E : Type*}

/-- The *density* `\alpha(H) = \mathrm{wt}(H.\mathrm{edges}) / \mathrm{wt}(H.\mathrm{verts})`
of a weighted hypergraph `H` (totalized to `0` when `\mathrm{wt}(H.\mathrm{verts}) = 0`). -/
noncomputable def alpha (H : WeightedHypergraph V E) : ℝ :=
  H.wtE H.edges / H.wtV H.verts

/-- Definitional unfolding of `H.alpha`. -/
lemma alpha_def (H : WeightedHypergraph V E) :
    H.alpha = H.wtE H.edges / H.wtV H.verts := rfl

/-- The density `\alpha(V', E') = \mathrm{wt}(E') / \mathrm{wt}(V')` of a subset pair
`(V', E')` in `H` (totalized to `0` when `\mathrm{wt}(V') = 0`). -/
noncomputable def pairAlpha (H : WeightedHypergraph V E) (V' : Finset V) (E' : Finset E) : ℝ :=
  H.wtE E' / H.wtV V'

/-- Definitional unfolding of `H.pairAlpha V' E'`. -/
lemma pairAlpha_def (H : WeightedHypergraph V E) (V' : Finset V) (E' : Finset E) :
    H.pairAlpha V' E' = H.wtE E' / H.wtV V' := rfl

/-- `H.pairAlpha H.verts H.edges` coincides with `H.alpha`. -/
@[simp, grind =] lemma pairAlpha_self (H : WeightedHypergraph V E) :
    H.pairAlpha H.verts H.edges = H.alpha := rfl

/-- Any subset pair with empty hyperedge set has density `0`. -/
@[simp, grind =] lemma pairAlpha_empty_edges (H : WeightedHypergraph V E) (V' : Finset V) :
    H.pairAlpha V' ∅ = 0 := by
  rw [pairAlpha_def, wtE_empty, zero_div]

/-- When `V' ⊆ H.verts` and `E' ⊆ H.edges`, `(H.restrict V' E').alpha = H.pairAlpha V' E'`. -/
lemma restrict_alpha_eq_pairAlpha {H : WeightedHypergraph V E} {V' : Finset V} {E' : Finset E}
    (hV' : V' ⊆ H.verts) (hE' : E' ⊆ H.edges) :
    (H.restrict V' E').alpha = H.pairAlpha V' E' := by
  rw [alpha_def, pairAlpha_def, wtE_def, wtV_def, wtE_def, wtV_def,
    restrict_edges_eq hE', restrict_verts_eq hV', restrict_eWeight, restrict_vWeight]

/-- Nonnegativity of `H.pairAlpha V' E'` for `V' ⊆ H.verts`, `E' ⊆ H.edges`. -/
lemma pairAlpha_nonneg {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {V' : Finset V} {E' : Finset E} (hV' : V' ⊆ H.verts) (hE' : E' ⊆ H.edges) :
    0 ≤ H.pairAlpha V' E' :=
  div_nonneg (wtE_nonneg hpos hE') (wtV_nonneg hpos hV')

/-- Nonnegativity of `H.alpha` when `H.HasPosWeights`. -/
lemma alpha_nonneg {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) : 0 ≤ H.alpha :=
  pairAlpha_nonneg hpos (Finset.Subset.refl _) (Finset.Subset.refl _)

/-- Positivity of `H.pairAlpha V' E'` when `V'` and `E'` are nonempty subsets. -/
lemma pairAlpha_pos {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {V' : Finset V} {E' : Finset E} (hV' : V' ⊆ H.verts) (hE' : E' ⊆ H.edges)
    (hneV : V'.Nonempty) (hneE : E'.Nonempty) : 0 < H.pairAlpha V' E' :=
  div_pos (wtE_pos hpos hE' hneE) (wtV_pos hpos hV' hneV)

/-- Positivity of `H.alpha` when `H` has positive weights and nonempty vertices and edges. -/
lemma alpha_pos {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hneV : H.verts.Nonempty) (hneE : H.edges.Nonempty) : 0 < H.alpha :=
  pairAlpha_pos hpos (Finset.Subset.refl _) (Finset.Subset.refl _) hneV hneE

/-- Density of an unweighted hypergraph `ofMultiHypergraph base` is `#base.edges / #base.verts`. -/
@[simp, grind =] lemma ofMultiHypergraph_alpha (base : MultiHypergraph V E) :
    (ofMultiHypergraph base).alpha = (#base.edges : ℝ) / (#base.verts : ℝ) := by
  rw [alpha_def, ofMultiHypergraph_edges, ofMultiHypergraph_verts,
    ofMultiHypergraph_wtE, ofMultiHypergraph_wtV]

/-- Pair density of an unweighted hypergraph `ofMultiHypergraph base` is `#E' / #V'`. -/
@[simp, grind =] lemma ofMultiHypergraph_pairAlpha (base : MultiHypergraph V E)
    (V' : Finset V) (E' : Finset E) :
    (ofMultiHypergraph base).pairAlpha V' E' = (#E' : ℝ) / (#V' : ℝ) := by
  rw [pairAlpha_def, ofMultiHypergraph_wtE, ofMultiHypergraph_wtV]

/-- Dual pair density equals the reciprocal of primal pair density. -/
@[simp, grind =] theorem pairAlpha_dual (H : WeightedHypergraph V E)
    (E' : Finset E) (V' : Finset V) :
    H.dual.pairAlpha E' V' = (H.pairAlpha V' E')⁻¹ := by
  rw [pairAlpha_def, pairAlpha_def, wtE_dual, wtV_dual, inv_div]

/-- **Dual density inversion.** The density of the dual weighted hypergraph satisfies
`\alpha(H^*) = \alpha(H)^{-1}`. -/
@[simp, grind =] theorem alpha_dual (H : WeightedHypergraph V E) :
    H.dual.alpha = (H.alpha)⁻¹ := by
  rw [alpha_def, alpha_def, dual_edges, dual_verts, wtE_dual, wtV_dual, inv_div]

/-- **Weighted average density across a proper subhypergraph and its quotient.** Let `(V', E')` be
a subhypergraph of `H` with `V'` and `V'' = H.verts \ V'` both nonempty. Then `\alpha(H)` is the
vertex-weight convex combination of `\alpha(V', E')` and
`\alpha(V \setminus V', E \setminus E')`. -/
theorem alpha_eq_weighted_avg [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    (hV' : V'.Nonempty) (hV'' : (H.verts \ V').Nonempty) :
    H.alpha =
      (H.wtV V' / (H.wtV V' + H.wtV (H.verts \ V'))) * H.pairAlpha V' E' +
        (H.wtV (H.verts \ V') / (H.wtV V' + H.wtV (H.verts \ V'))) *
          H.pairAlpha (H.verts \ V') (H.edges \ E') := by
  have hwV' : H.wtV V' ≠ 0 := (wtV_pos hpos hsub.1 hV').ne'
  have hwV'' : H.wtV (H.verts \ V') ≠ 0 := (wtV_pos hpos Finset.sdiff_subset hV'').ne'
  have hwsum : H.wtV V' + H.wtV (H.verts \ V') = H.wtV H.verts := wtV_add_wtV_sdiff hsub.1
  have hesum : H.wtE E' + H.wtE (H.edges \ E') = H.wtE H.edges := wtE_add_wtE_sdiff hsub.2.1
  have hwV_ne : H.wtV V' + H.wtV (H.verts \ V') ≠ 0 := by
    have h1 := wtV_pos hpos hsub.1 hV'
    have h2 := wtV_pos hpos Finset.sdiff_subset hV''
    linarith
  rw [alpha_def, pairAlpha_def, pairAlpha_def, ← hwsum, ← hesum]
  field_simp

/-- Restriction-carrier version of `alpha_eq_weighted_avg`. -/
theorem alpha_eq_weighted_avg_restrict [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    (hV' : V'.Nonempty) (hV'' : (H.verts \ V').Nonempty) :
    H.alpha =
      (H.wtV V' / (H.wtV V' + H.wtV (H.verts \ V'))) * (H.restrict V' E').alpha +
        (H.wtV (H.verts \ V') / (H.wtV V' + H.wtV (H.verts \ V'))) *
          (H.restrict (H.verts \ V') (H.edges \ E')).alpha := by
  rw [restrict_alpha_eq_pairAlpha hsub.1 hsub.2.1,
    restrict_alpha_eq_pairAlpha Finset.sdiff_subset Finset.sdiff_subset]
  exact alpha_eq_weighted_avg hpos hsub hV' hV''

/-- **Duality preservation of density maximality.** If `H` has positive weights, every active
hyperedge `e ∈ H.edges` has nonempty support, and no nonempty-vertex subhypergraph of `H` has
density exceeding `\alpha(H)`, then no nonempty-vertex subhypergraph `(E', V')` of `H.dual` has
density exceeding `\alpha(H)^{-1}`. -/
theorem dual_pairAlpha_le_inv_of_forall_le {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hmax : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ H.alpha)
    {E' : Finset E} {V' : Finset V} (hsub : H.dual.IsSubhypergraphPair E' V')
    (hE' : E'.Nonempty) :
    H.dual.pairAlpha E' V' ≤ (H.alpha)⁻¹ := by
  classical
  have hE'_sub : E' ⊆ H.edges := hsub.1
  have hV'_sub : V' ⊆ H.verts := hsub.2.1
  have hE_ne : H.edges.Nonempty := by
    obtain ⟨e, he⟩ := hE'
    exact ⟨e, hE'_sub he⟩
  have hV_ne : H.verts.Nonempty := by
    obtain ⟨e, he⟩ := hE_ne
    obtain ⟨v, hv⟩ := hinc e he
    exact ⟨v, H.inc_subset_verts he hv⟩
  have hwE' : 0 < H.wtE E' := wtE_pos hpos hE'_sub hE'
  have hwE : 0 < H.wtE H.edges := wtE_pos hpos (Finset.Subset.refl _) hE_ne
  have hwV : 0 < H.wtV H.verts := wtV_pos hpos (Finset.Subset.refl _) hV_ne
  by_cases hV'' : (H.verts \ V').Nonempty
  · have hquot : H.IsQuotientPair V' E' := isQuotientPair_iff_dual_isSubhypergraphPair.mpr hsub
    have hcomp : H.IsSubhypergraphPair (H.verts \ V') (H.edges \ E') :=
      (isQuotientPair_iff_isSubhypergraphPair_sdiff hV'_sub hE'_sub).mp hquot
    have hle := hmax (H.verts \ V') (H.edges \ E') hcomp hV''
    have hwV'' : 0 < H.wtV (H.verts \ V') := wtV_pos hpos Finset.sdiff_subset hV''
    rw [pairAlpha_def, alpha_def, div_le_div_iff₀ hwV'' hwV] at hle
    have hwV_eq : H.wtV V' + H.wtV (H.verts \ V') = H.wtV H.verts := wtV_add_wtV_sdiff hV'_sub
    have hwE_eq : H.wtE E' + H.wtE (H.edges \ E') = H.wtE H.edges := wtE_add_wtE_sdiff hE'_sub
    have hcross : H.wtV V' * H.wtE H.edges ≤ H.wtV H.verts * H.wtE E' := by
      nlinarith
    rw [pairAlpha_def, alpha_def, wtE_dual, wtV_dual, inv_div, div_le_div_iff₀ hwE' hwE]
    exact hcross
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hV''
    have hV'_eq : V' = H.verts := Finset.Subset.antisymm hV'_sub hV''
    have hE'_eq : E' = H.edges := by
      refine Finset.Subset.antisymm hE'_sub fun e he ↦ ?_
      obtain ⟨v, hv⟩ := hinc e he
      have hv_in : v ∈ V' := hV'_eq ▸ H.inc_subset_verts he hv
      exact hsub.2.2 v hv_in (mem_incEdges_iff.mpr ⟨he, hv⟩)
    rw [hV'_eq, hE'_eq, pairAlpha_def, alpha_def, wtE_dual, wtV_dual, inv_div]

/-- Restriction-carrier version of `dual_pairAlpha_le_inv_of_forall_le`. -/
theorem dual_restrict_alpha_le_inv_of_forall_le {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hmax : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ H.alpha)
    {E' : Finset E} {V' : Finset V} (hsub : H.dual.IsSubhypergraphPair E' V')
    (hE' : E'.Nonempty) :
    (H.dual.restrict E' V').alpha ≤ (H.alpha)⁻¹ := by
  rw [restrict_alpha_eq_pairAlpha hsub.1 hsub.2.1]
  exact dual_pairAlpha_le_inv_of_forall_le hpos hinc hmax hsub hE'

end Density

/-! ### Support matrices, column sums, and Proposition `\label{ineq}` -/

section SupportMatrices

variable {V E : Type*}

/-- `A : Matrix H.edges H.verts ℝ` is a *support matrix* for `H` (`A ∈ \mathcal{S}(H)`) if:
(1) all entries `A i j` are nonnegative;
(2) `A i j = 0` whenever vertex `(j : V)` does not belong to hyperedge `(i : E)`;
(3) every weighted row sum `\sum_{j} w_j a_{ij}` equals `u_i`. -/
def IsSupportMatrix (H : WeightedHypergraph V E) (A : Matrix H.edges H.verts ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧
  (∀ (i : H.edges) (j : H.verts), (j : V) ∉ H.inc (i : E) → A i j = 0) ∧
  (∀ i : H.edges, ∑ j : H.verts, H.vWeight j * A i j = H.eWeight i)

/-- Characterization of `H.IsSupportMatrix A`. -/
@[grind =] lemma isSupportMatrix_iff {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} :
    H.IsSupportMatrix A ↔
      (∀ i j, 0 ≤ A i j) ∧
      (∀ (i : H.edges) (j : H.verts), (j : V) ∉ H.inc (i : E) → A i j = 0) ∧
      (∀ i : H.edges, ∑ j : H.verts, H.vWeight j * A i j = H.eWeight i) :=
  Iff.rfl

/-- Entrywise nonnegativity of a support matrix. -/
lemma IsSupportMatrix.nonneg {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    (i : H.edges) (j : H.verts) : 0 ≤ A i j :=
  hA.1 i j

/-- Zero-support property of a support matrix outside incidence flags. -/
lemma IsSupportMatrix.eq_zero_of_notMem {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    (i : H.edges) (j : H.verts) (hj : (j : V) ∉ H.inc (i : E)) : A i j = 0 :=
  hA.2.1 i j hj

/-- Weighted row-sum constraint of a support matrix. -/
lemma IsSupportMatrix.weighted_row_sum {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A) (i : H.edges) :
    ∑ j : H.verts, H.vWeight j * A i j = H.eWeight i :=
  hA.2.2 i

/-- The `j`-th column sum `s_j(A) = \sum_{i \in H.\mathrm{edges}} a_{ij}`. -/
def colSum {H : WeightedHypergraph V E} (A : Matrix H.edges H.verts ℝ) (j : H.verts) : ℝ :=
  ∑ i : H.edges, A i j

/-- Definitional unfolding of `colSum A j`. -/
lemma colSum_def {H : WeightedHypergraph V E} (A : Matrix H.edges H.verts ℝ) (j : H.verts) :
    colSum A j = ∑ i : H.edges, A i j := rfl

/-- The maximum column sum `s_{\max}(A) = \max_{j \in H.\mathrm{verts}} s_j(A)` (totalized to `0`
when `H.verts` is empty). -/
noncomputable def sMax {H : WeightedHypergraph V E} (A : Matrix H.edges H.verts ℝ) : ℝ :=
  @dite ℝ (Nonempty H.verts) (Classical.dec _)
    (fun h ↦ @Finset.sup' ℝ H.verts _ (Finset.univ : Finset H.verts)
      (@Finset.univ_nonempty H.verts _ h) (colSum A))
    (fun _ ↦ 0)

/-- Definitional unfolding of `sMax A`. -/
lemma sMax_def {H : WeightedHypergraph V E} (A : Matrix H.edges H.verts ℝ) :
    sMax A = @dite ℝ (Nonempty H.verts) (Classical.dec _)
      (fun h ↦ @Finset.sup' ℝ H.verts _ (Finset.univ : Finset H.verts)
        (@Finset.univ_nonempty H.verts _ h) (colSum A))
      (fun _ ↦ 0) := rfl

/-- When `H.verts` is nonempty, `sMax A` equals
`Finset.univ.sup' Finset.univ_nonempty (colSum A)`. -/
lemma sMax_eq_sup' {H : WeightedHypergraph V E} (A : Matrix H.edges H.verts ℝ)
    [Nonempty H.verts] :
    sMax A = (Finset.univ : Finset H.verts).sup' Finset.univ_nonempty (colSum A) := by
  rw [sMax_def]
  split_ifs
  rfl

/-- When `H.verts` is empty, `sMax A = 0`. -/
lemma sMax_of_isEmpty {H : WeightedHypergraph V E} (A : Matrix H.edges H.verts ℝ)
    [IsEmpty H.verts] : sMax A = 0 := by
  rw [sMax_def]
  split_ifs with hne
  · exact False.elim (not_nonempty_iff.mpr inferInstance hne)
  · rfl

/-- Every column sum `colSum A j` is bounded above by `sMax A`. -/
lemma colSum_le_sMax {H : WeightedHypergraph V E} (A : Matrix H.edges H.verts ℝ)
    (j : H.verts) : colSum A j ≤ sMax A := by
  have hne : Nonempty H.verts := ⟨j⟩
  rw [sMax_eq_sup']
  exact Finset.le_sup' (colSum A) (Finset.mem_univ j)

/-- Upper-bound characterization of `sMax A` when `H.verts` is nonempty. -/
lemma sMax_le_iff {H : WeightedHypergraph V E} (A : Matrix H.edges H.verts ℝ)
    [Nonempty H.verts] {c : ℝ} : sMax A ≤ c ↔ ∀ j : H.verts, colSum A j ≤ c := by
  rw [sMax_eq_sup', Finset.sup'_le_iff]
  simp

/-- When `H.verts.Nonempty`, `sMax A` is attained at some vertex `j : H.verts`. -/
lemma exists_colSum_eq_sMax {H : WeightedHypergraph V E} (A : Matrix H.edges H.verts ℝ)
    (hV : H.verts.Nonempty) : ∃ j : H.verts, colSum A j = sMax A := by
  have hne : Nonempty H.verts := ⟨⟨hV.choose, hV.choose_spec⟩⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset H.verts)
    (colSum A) Finset.univ_nonempty
  refine ⟨j, le_antisymm (colSum_le_sMax A j) ?_⟩
  exact (sMax_le_iff A).mpr fun k ↦ hj k (Finset.mem_univ k)

/-- Nonnegativity of column sums for a support matrix. -/
lemma colSum_nonneg_of_isSupportMatrix {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A) (j : H.verts) :
    0 ≤ colSum A j :=
  Finset.sum_nonneg fun i _ ↦ hA.nonneg i j

/-- Nonnegativity of `sMax A` for a support matrix. -/
lemma sMax_nonneg_of_isSupportMatrix {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A) : 0 ≤ sMax A := by
  by_cases hne : Nonempty H.verts
  · obtain ⟨j⟩ := hne
    exact (colSum_nonneg_of_isSupportMatrix hA j).trans (colSum_le_sMax A j)
  · rw [sMax_def]
    split_ifs
    exact le_rfl

/-- Total weighted column-sum identity: `\sum_{j} w_j s_j(A) = \mathrm{wt}(E)`. -/
lemma sum_vWeight_mul_colSum_eq_wtE {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A) :
    ∑ j : H.verts, H.vWeight j * colSum A j = H.wtE H.edges := by
  simp only [colSum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ i : H.edges, ∑ j : H.verts, H.vWeight j * A i j
      = ∑ i : H.edges, H.eWeight i :=
        Finset.sum_congr rfl fun i _ ↦ hA.weighted_row_sum i
    _ = ∑ e ∈ H.edges.attach, H.eWeight e.1 :=
        Finset.sum_congr (Finset.univ_eq_attach (s := H.edges)) fun _ _ ↦ rfl
    _ = H.wtE H.edges := by
        rw [wtE_def, Finset.sum_attach (s := H.edges) (f := H.eWeight)]

private lemma sum_eWeight_attach_eq_wtE {H : WeightedHypergraph V E}
    (E' : Finset E) : ∑ e ∈ E'.attach, H.eWeight e.1 = H.wtE E' := by
  rw [wtE_def, Finset.sum_attach (s := E') (f := H.eWeight)]

private lemma sum_vWeight_attach_eq_wtV {H : WeightedHypergraph V E}
    (V' : Finset V) : ∑ v ∈ V'.attach, H.vWeight v.1 = H.wtV V' := by
  rw [wtV_def, Finset.sum_attach (s := V') (f := H.vWeight)]

private lemma sum_vWeight_mul_row_subhypergraph_eq {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    (e : E') :
    ∑ v ∈ V'.attach,
      H.vWeight v.1 * A ⟨e.1, hsub.2.1 e.2⟩ ⟨v.1, hsub.1 v.2⟩ = H.eWeight e.1 := by
  classical
  have hinc : H.inc e.1 ⊆ V' := hsub.2.2 e.1 e.2
  have hmap :
      ∑ v ∈ V'.attach, H.vWeight v.1 * A ⟨e.1, hsub.2.1 e.2⟩ ⟨v.1, hsub.1 v.2⟩ =
        ∑ j ∈ H.verts.attach.filter (fun j ↦ j.1 ∈ V'),
          H.vWeight j.1 * A ⟨e.1, hsub.2.1 e.2⟩ j := by
    refine Finset.sum_bij (fun v _ ↦ ⟨v.1, hsub.1 v.2⟩) ?_ ?_ ?_ ?_
    · intro v _
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, v.2⟩
    · intro v₁ _ v₂ _ h
      exact Subtype.ext (congrArg (Subtype.val : H.verts → V) h)
    · intro j hj
      have hjV' : j.1 ∈ V' := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, hjV'⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · intro v _
      rfl
  rw [hmap, Finset.sum_filter]
  have hzero :
      ∀ j ∈ H.verts.attach, j.1 ∉ V' →
        H.vWeight j.1 * A ⟨e.1, hsub.2.1 e.2⟩ j = 0 := by
    intro j _ hjV'
    have hnot : (j : V) ∉ H.inc e.1 := fun hjinc ↦ hjV' (hinc hjinc)
    rw [hA.eq_zero_of_notMem ⟨e.1, hsub.2.1 e.2⟩ j hnot, mul_zero]
  calc
    ∑ j ∈ H.verts.attach,
        (if j.1 ∈ V' then H.vWeight j.1 * A ⟨e.1, hsub.2.1 e.2⟩ j else 0)
      = ∑ j ∈ H.verts.attach, H.vWeight j.1 * A ⟨e.1, hsub.2.1 e.2⟩ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        split_ifs with hjV'
        · rfl
        · exact (hzero j hj hjV').symm
    _ = ∑ j : H.verts, H.vWeight j * A ⟨e.1, hsub.2.1 e.2⟩ j := by
        rw [← Finset.univ_eq_attach]
    _ = H.eWeight e.1 := hA.weighted_row_sum ⟨e.1, hsub.2.1 e.2⟩

/-- Exact block-excess identity for any subhypergraph pair `(V', E')`: the weighted sum of column
sums over `V'` equals `\mathrm{wt}(E')` plus the weighted off-block mass on `V' × (E \ E')`. -/
lemma sum_vWeight_mul_colSum_attach_eq [DecidableEq E] {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E') :
    ∑ v ∈ V'.attach, H.vWeight v.1 * colSum A ⟨v.1, hsub.1 v.2⟩ =
      H.wtE E' +
        ∑ v ∈ V'.attach, ∑ e ∈ (H.edges \ E').attach,
          H.vWeight v.1 * A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ ⟨v.1, hsub.1 v.2⟩ := by
  classical
  have hsplit_col : ∀ j : H.verts,
      ∑ i : H.edges, H.vWeight j * A i j =
        (∑ e ∈ E'.attach, H.vWeight j * A ⟨e.1, hsub.2.1 e.2⟩ j) +
          (∑ e ∈ (H.edges \ E').attach,
            H.vWeight j * A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ j) := by
    intro j
    rw [Finset.univ_eq_attach]
    have hsplit' :
        ∑ e ∈ H.edges.attach, H.vWeight j * A e j =
          (∑ e ∈ H.edges.attach.filter (fun e ↦ e.1 ∈ E'), H.vWeight j * A e j) +
            ∑ e ∈ H.edges.attach.filter (fun e ↦ e.1 ∉ E'), H.vWeight j * A e j :=
      (Finset.sum_filter_add_sum_filter_not H.edges.attach (fun e ↦ e.1 ∈ E')
        (fun e ↦ H.vWeight j * A e j)).symm
    rw [hsplit']
    congr 1
    · refine Finset.sum_bij (fun e he ↦ ⟨e.1, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : E' → E) h))
        (fun e _ ↦ ⟨⟨e.1, hsub.2.1 e.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, e.2⟩, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    · refine Finset.sum_bij
        (fun e he ↦ ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(H.edges \ E') → E) h))
        (fun e _ ↦ ⟨⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_sdiff.mp e.2).2⟩,
          Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
  simp only [colSum_def, Finset.mul_sum]
  calc
    ∑ v ∈ V'.attach, ∑ i : H.edges, H.vWeight v.1 * A i ⟨v.1, hsub.1 v.2⟩
      = ∑ v ∈ V'.attach,
          ((∑ e ∈ E'.attach, H.vWeight v.1 * A ⟨e.1, hsub.2.1 e.2⟩ ⟨v.1, hsub.1 v.2⟩) +
            ∑ e ∈ (H.edges \ E').attach,
              H.vWeight v.1 * A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ ⟨v.1, hsub.1 v.2⟩) :=
        Finset.sum_congr rfl fun v _ ↦ hsplit_col ⟨v.1, hsub.1 v.2⟩
    _ = (∑ v ∈ V'.attach, ∑ e ∈ E'.attach,
            H.vWeight v.1 * A ⟨e.1, hsub.2.1 e.2⟩ ⟨v.1, hsub.1 v.2⟩) +
          ∑ v ∈ V'.attach, ∑ e ∈ (H.edges \ E').attach,
            H.vWeight v.1 * A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ ⟨v.1, hsub.1 v.2⟩ :=
        Finset.sum_add_distrib
    _ = (∑ e ∈ E'.attach, ∑ v ∈ V'.attach,
            H.vWeight v.1 * A ⟨e.1, hsub.2.1 e.2⟩ ⟨v.1, hsub.1 v.2⟩) + _ := by
        rw [Finset.sum_comm]
    _ = H.wtE E' + _ := by
        congr 1
        rw [← sum_eWeight_attach_eq_wtE E']
        exact Finset.sum_congr rfl fun e _ ↦ sum_vWeight_mul_row_subhypergraph_eq hA hsub e

/-- Lower bound on the weighted column-sum total over any subhypergraph vertex set `V'`. -/
lemma wtE_le_sum_vWeight_mul_colSum_attach {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E') :
    H.wtE E' ≤ ∑ v ∈ V'.attach, H.vWeight v.1 * colSum A ⟨v.1, hsub.1 v.2⟩ := by
  classical
  rw [sum_vWeight_mul_colSum_attach_eq hA hsub]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ ?_)
  exact mul_nonneg (hpos.vWeight_nonneg (hsub.1 v.2)) (hA.nonneg _ _)

/-- **Upper bound on subhypergraph density via `sMax A`.** For any weighted hypergraph `H` with
positive weights, any support matrix `A` of `H`, and any subhypergraph `(V', E')` of `H` with
nonempty vertex set `V'`, `\alpha(V', E') \le s_{\max}(A)`. -/
theorem pairAlpha_le_sMax_of_isSupportMatrix {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    (hV' : V'.Nonempty) :
    H.pairAlpha V' E' ≤ sMax A := by
  have hwV' : 0 < H.wtV V' := wtV_pos hpos hsub.1 hV'
  have h1 := wtE_le_sum_vWeight_mul_colSum_attach hpos hA hsub
  have h2 :
      ∑ v ∈ V'.attach, H.vWeight v.1 * colSum A ⟨v.1, hsub.1 v.2⟩ ≤
        ∑ v ∈ V'.attach, H.vWeight v.1 * sMax A := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (colSum_le_sMax A _) (hpos.vWeight_nonneg (hsub.1 v.2))
  have h3 : ∑ v ∈ V'.attach, H.vWeight v.1 * sMax A = H.wtV V' * sMax A := by
    rw [← Finset.sum_mul, sum_vWeight_attach_eq_wtV V']
  rw [pairAlpha_def, div_le_iff₀ hwV']
  linarith

/-- Restriction-carrier version of `pairAlpha_le_sMax_of_isSupportMatrix`. -/
theorem restrict_alpha_le_sMax_of_isSupportMatrix {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    (hV' : V'.Nonempty) :
    (H.restrict V' E').alpha ≤ sMax A := by
  rw [restrict_alpha_eq_pairAlpha hsub.1 hsub.2.1]
  exact pairAlpha_le_sMax_of_isSupportMatrix hpos hA hsub hV'

/-- Global density upper bound `\alpha(H) \le s_{\max}(A)` for any support matrix `A` of `H`. -/
theorem alpha_le_sMax_of_isSupportMatrix {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hV : H.verts.Nonempty)
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A) :
    H.alpha ≤ sMax A :=
  pairAlpha_le_sMax_of_isSupportMatrix hpos hA (isSubhypergraphPair_self H) hV

/-- Canonical uniform-per-hyperedge support matrix assigning weight
`u_i / \mathrm{wt}(\mathrm{supp}(e_i))` to every vertex `v_j \in \mathrm{supp}(e_i)` and `0`
elsewhere. -/
noncomputable def uniformSupportMatrix (H : WeightedHypergraph V E) :
    Matrix H.edges H.verts ℝ :=
  Matrix.of fun i j ↦
    @ite ℝ ((j : V) ∈ H.inc (i : E)) (Classical.dec _)
      (H.eWeight (i : E) / H.wtV (H.inc (i : E))) 0

/-- Entry evaluation of `uniformSupportMatrix H`. -/
@[simp, grind =] lemma uniformSupportMatrix_apply (H : WeightedHypergraph V E)
    (i : H.edges) (j : H.verts) :
    uniformSupportMatrix H i j =
      @ite ℝ ((j : V) ∈ H.inc (i : E)) (Classical.dec _)
        (H.eWeight (i : E) / H.wtV (H.inc (i : E))) 0 := rfl

/-- When `H` has positive weights and every active hyperedge has nonempty support,
`uniformSupportMatrix H` is a valid support matrix for `H`. -/
theorem isSupportMatrix_uniformSupportMatrix {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    H.IsSupportMatrix (uniformSupportMatrix H) := by
  classical
  refine ⟨fun i j ↦ ?_, fun i j hj ↦ ?_, fun i ↦ ?_⟩
  · rw [uniformSupportMatrix_apply, Subsingleton.elim (Classical.dec _) inferInstance]
    split_ifs
    · exact div_nonneg (hpos.eWeight_nonneg i.2)
        (wtV_nonneg hpos (H.inc_subset_verts i.2))
    · exact le_rfl
  · rw [uniformSupportMatrix_apply, Subsingleton.elim (Classical.dec _) inferInstance,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]
  · have hpos_inc : 0 < H.wtV (H.inc (i : E)) :=
      wtV_pos hpos (H.inc_subset_verts i.2) (hinc i.1 i.2)
    have hrewrite : ∀ j : H.verts,
        H.vWeight j * uniformSupportMatrix H i j =
          if (j : V) ∈ H.inc (i : E) then
            H.vWeight j * (H.eWeight (i : E) / H.wtV (H.inc (i : E)))
          else 0 := fun j ↦ by
      rw [uniformSupportMatrix_apply, Subsingleton.elim (Classical.dec _) inferInstance]
      split_ifs <;> simp
    simp_rw [hrewrite]
    have hbij :
        ∑ j : H.verts, (if (j : V) ∈ H.inc (i : E) then
            H.vWeight j * (H.eWeight (i : E) / H.wtV (H.inc (i : E))) else 0) =
          ∑ v ∈ H.inc (i : E),
            H.vWeight v * (H.eWeight (i : E) / H.wtV (H.inc (i : E))) := by
      rw [Finset.univ_eq_attach, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ j.1)
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, H.inc_subset_verts i.2 hv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← Finset.sum_mul, ← wtV_def, mul_div_cancel₀ _ hpos_inc.ne']

/-- Every weighted hypergraph with positive weights and nonempty hyperedge supports admits at
least one support matrix. -/
theorem exists_isSupportMatrix {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A :=
  ⟨uniformSupportMatrix H, isSupportMatrix_uniformSupportMatrix hpos hinc⟩

end SupportMatrices

/-! ### Non-degenerate weighted hypergraph witness -/

section Witness

/-- Concrete non-uniform weighted hypergraph on `Fin 4` vertices (weights `1, 2, 1, 3`) and
`Fin 3` hyperedges `{0, 1}` (weight `4`), `{0, 1, 2}` (weight `3`), and `{3}` (weight `1`). -/
def nonuniformWeightedWitness : WeightedHypergraph (Fin 4) (Fin 3) where
  base := MultiHypergraph.nonuniformWitness
  vWeight | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 3
  eWeight | 0 => 4 | 1 => 3 | 2 => 1

/-- Definitional unfolding of `nonuniformWeightedWitness`. -/
lemma nonuniformWeightedWitness_def :
    nonuniformWeightedWitness.base = MultiHypergraph.nonuniformWitness ∧
      nonuniformWeightedWitness.vWeight 0 = 1 ∧ nonuniformWeightedWitness.vWeight 1 = 2 ∧
      nonuniformWeightedWitness.vWeight 2 = 1 ∧ nonuniformWeightedWitness.vWeight 3 = 3 ∧
      nonuniformWeightedWitness.eWeight 0 = 4 ∧ nonuniformWeightedWitness.eWeight 1 = 3 ∧
      nonuniformWeightedWitness.eWeight 2 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `nonuniformWeightedWitness` satisfies `HasPosWeights`, `IsStanding`, admits the subhypergraph
`({0, 1}, {0})` of density `4 / 3`, has total density `8 / 7`, and admits a support matrix
whose `sMax` bounds `pairAlpha {0, 1} {0}`. -/
theorem nonuniformWeightedWitness_spec :
    nonuniformWeightedWitness.HasPosWeights ∧
      nonuniformWeightedWitness.IsStanding ∧
      nonuniformWeightedWitness.alpha = 8 / 7 ∧
      nonuniformWeightedWitness.IsSubhypergraphPair
        ({0, 1} : Finset (Fin 4)) ({0} : Finset (Fin 3)) ∧
      nonuniformWeightedWitness.pairAlpha ({0, 1} : Finset (Fin 4)) ({0} : Finset (Fin 3)) =
        4 / 3 ∧
      ∃ A : Matrix nonuniformWeightedWitness.edges nonuniformWeightedWitness.verts ℝ,
        nonuniformWeightedWitness.IsSupportMatrix A ∧
          nonuniformWeightedWitness.pairAlpha ({0, 1} : Finset (Fin 4)) ({0} : Finset (Fin 3)) ≤
            sMax A := by
  have hpos : nonuniformWeightedWitness.HasPosWeights := by
    refine ⟨fun v _ ↦ ?_, fun e _ ↦ ?_⟩
    · fin_cases v <;> norm_num [nonuniformWeightedWitness]
    · fin_cases e <;> norm_num [nonuniformWeightedWitness]
  have hstand : nonuniformWeightedWitness.IsStanding := by
    refine ⟨fun v _ ↦ ?_, fun e _ ↦ ?_⟩
    · fin_cases v
      · exact ⟨0, Finset.mem_univ _, by decide⟩
      · exact ⟨0, Finset.mem_univ _, by decide⟩
      · exact ⟨1, Finset.mem_univ _, by decide⟩
      · exact ⟨2, Finset.mem_univ _, by decide⟩
    · fin_cases e
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨3, by decide⟩
  have hsub : nonuniformWeightedWitness.IsSubhypergraphPair
      ({0, 1} : Finset (Fin 4)) ({0} : Finset (Fin 3)) := by
    refine ⟨Finset.subset_univ _, Finset.subset_univ _, fun e he ↦ ?_⟩
    rw [Finset.mem_singleton.mp he]
    decide
  have halpha : nonuniformWeightedWitness.alpha = 8 / 7 := by
    rw [alpha_def, wtE_def, wtV_def]
    have hE : nonuniformWeightedWitness.edges = {0, 1, 2} := by decide
    have hV : nonuniformWeightedWitness.verts = {0, 1, 2, 3} := by decide
    rw [hE, hV, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [nonuniformWeightedWitness]
  have hpalpha : nonuniformWeightedWitness.pairAlpha
      ({0, 1} : Finset (Fin 4)) ({0} : Finset (Fin 3)) = 4 / 3 := by
    rw [pairAlpha_def, wtE_def, wtV_def, Finset.sum_singleton,
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
    norm_num [nonuniformWeightedWitness]
  obtain ⟨A, hA⟩ := exists_isSupportMatrix hpos fun e he ↦ hstand.inc_nonempty he
  refine ⟨hpos, hstand, halpha, hsub, hpalpha, A, hA,
    pairAlpha_le_sMax_of_isSupportMatrix hpos hA hsub ⟨0, by decide⟩⟩

end Witness

end WeightedHypergraph

end Papers.arxiv_2304_02752
