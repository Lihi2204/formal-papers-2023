module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.Defs

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Topology.FilledHull

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Complex.PlaneSeparation.Area

/-!
# Geometric Trees, Segment Partitions, Polygon Interiors, and Perfect Rainbow Polygons

This module defines the covering-tree and rainbow-polygon structures of `arXiv:2303.04350` on top
of `Papers.arxiv_2303_04350.Defs`:

* **Noncrossing covering trees**: `GeometricTree`, `GeometricTree.IsNoncrossing`,
  `GeometricTree.Covers`, and `coveringTreeNumber` ($\tau(n)$).
* **Segment partitions and forks**: `TreeSegment`, `IsSegmentPartition`,
  `IsMinimalSegmentPartition`, `IsFork`, `forkMultiplicity`, and `totalForkMultiplicity`.
* **Simple polygon interiors, areas, and perfect rainbow polygons**: `planeToComplex`,
  `polygonInterior`, `polygonClosure`, `polygonArea`, `polygonArea_pos`,
  `IsPerfectRainbowPolygon`, and `rainbowIndex` ($\rho(k)$).
-/

public section

namespace Papers.arxiv_2303_04350

open Set MeasureTheory
open scoped EuclideanSpace

/-! ### Noncrossing Covering Trees, Segment Partitions, and Forks -/

section CoveringTrees

/-- A straight-line embedded geometric graph on vertex type `V` in `ℝ²`. -/
@[ext]
structure GeometricTree (V : Type*) where
  /-- Underlying abstract simple graph on `V`. -/
  graph : SimpleGraph V
  /-- Planar coordinates of each vertex. -/
  pos : V → EuclideanSpace ℝ (Fin 2)

namespace GeometricTree

/-- Closed line segment of an undirected edge `e : Sym2 V` in `T`. -/
noncomputable def sym2Segment {V : Type*} (T : GeometricTree V) (e : Sym2 V) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Sym2.lift ⟨fun u v ↦ segment ℝ (T.pos u) (T.pos v), fun _ _ ↦ segment_symm ℝ _ _⟩ e

/-- Evaluation of `sym2Segment` on `s(u, v)`. -/
@[simp]
theorem sym2Segment_mk {V : Type*} (T : GeometricTree V) (u v : V) :
    T.sym2Segment s(u, v) = segment ℝ (T.pos u) (T.pos v) := by rfl

/-- Geometric point set of `T`: union of its vertices and all edge segments. -/
def pointSet {V : Type*} (T : GeometricTree V) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range T.pos ∪ ⋃ (u : V) (v : V) (_ : T.graph.Adj u v), segment ℝ (T.pos u) (T.pos v)

/-- Membership characterization for `GeometricTree.pointSet`. -/
theorem mem_pointSet_iff {V : Type*} (T : GeometricTree V) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ T.pointSet ↔
      (∃ v : V, T.pos v = x) ∨ ∃ u v : V, T.graph.Adj u v ∧ x ∈ segment ℝ (T.pos u) (T.pos v) := by
  simp [pointSet]

/-- Every vertex position lies in `T.pointSet`. -/
theorem pos_mem_pointSet {V : Type*} (T : GeometricTree V) (v : V) : T.pos v ∈ T.pointSet :=
  Or.inl ⟨v, rfl⟩

/-- Every edge segment lies in `T.pointSet`. -/
theorem segment_subset_pointSet {V : Type*} (T : GeometricTree V) {u v : V}
    (huv : T.graph.Adj u v) : segment ℝ (T.pos u) (T.pos v) ⊆ T.pointSet :=
  fun _ hx ↦ (T.mem_pointSet_iff _).mpr (Or.inr ⟨u, v, huv, hx⟩)

/-- `T` is a **noncrossing geometric tree** if its underlying graph is a tree, `T.pos` is
injective, and any two distinct edges are noncrossing segments (`main.tex:104`). -/
def IsNoncrossing {V : Type*} (T : GeometricTree V) : Prop :=
  T.graph.IsTree ∧ Function.Injective T.pos ∧
    ∀ u₁ v₁ u₂ v₂ : V, T.graph.Adj u₁ v₁ → T.graph.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) →
      SegmentsNoncrossing (T.pos u₁) (T.pos v₁) (T.pos u₂) (T.pos v₂)

/-- Characterization of `GeometricTree.IsNoncrossing`. -/
theorem isNoncrossing_iff {V : Type*} (T : GeometricTree V) :
    T.IsNoncrossing ↔
      T.graph.IsTree ∧ Function.Injective T.pos ∧
        ∀ u₁ v₁ u₂ v₂ : V, T.graph.Adj u₁ v₁ → T.graph.Adj u₂ v₂ →
          s(u₁, v₁) ≠ s(u₂, v₂) →
          SegmentsNoncrossing (T.pos u₁) (T.pos v₁) (T.pos u₂) (T.pos v₂) := by rfl

/-- `T` **covers** a finite point set `P` if every point of `P` lies at a vertex or on an edge
of `T` (`main.tex:104`). -/
def Covers {V : Type*} (T : GeometricTree V) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ T.pointSet

/-- Characterization of `GeometricTree.Covers`. -/
theorem covers_iff {V : Type*} (T : GeometricTree V) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    T.Covers P ↔ (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ T.pointSet := by rfl

/-- Map a geometric tree by a function `f : ℝ² → ℝ²`. -/
def map {V : Type*} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (T : GeometricTree V) : GeometricTree V :=
  ⟨T.graph, f ∘ T.pos⟩

/-- Graph of `T.map f`. -/
@[simp]
theorem map_graph {V : Type*} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (T : GeometricTree V) : (T.map f).graph = T.graph := by rfl

/-- Vertex positions of `T.map f`. -/
@[simp]
theorem map_pos {V : Type*} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (T : GeometricTree V) (v : V) : (T.map f).pos v = f (T.pos v) := by rfl

/-- Point set of an affine image of a geometric tree. -/
theorem pointSet_map_affine {V : Type*}
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (T : GeometricTree V) :
    (T.map f).pointSet = f '' T.pointSet := by
  ext x
  simp only [pointSet, map, Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_image,
    Function.comp_apply]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨u, v, huv, hx⟩)
    · exact ⟨T.pos v, Or.inl ⟨v, rfl⟩, rfl⟩
    · rw [← image_segment] at hx
      rcases hx with ⟨p, hp, rfl⟩
      exact ⟨p, Or.inr ⟨u, v, huv, hp⟩, rfl⟩
  · rintro ⟨p, (⟨v, rfl⟩ | ⟨u, v, huv, hp⟩), rfl⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨u, v, huv, by rw [← image_segment]; exact Set.mem_image_of_mem f hp⟩

/-- An injective affine map preserves `GeometricTree.IsNoncrossing`. -/
theorem IsNoncrossing.map_affine {V : Type*} {T : GeometricTree V}
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hf : Function.Injective f) (h : T.IsNoncrossing) : (T.map f).IsNoncrossing :=
  ⟨h.1, hf.comp h.2.1, fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ (h.2.2 u₁ v₁ u₂ v₂ h₁ h₂ hne).map_affine f hf⟩

/-- A single-vertex geometric tree has `0` edges and is noncrossing. -/
def singleton (p : EuclideanSpace ℝ (Fin 2)) : GeometricTree (Fin 1) where
  graph := ⊥
  pos _ := p

/-- `GeometricTree.singleton p` is noncrossing. -/
theorem isNoncrossing_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    (GeometricTree.singleton p).IsNoncrossing := by
  refine ⟨⟨⟨fun u v ↦ ?_⟩, fun u p' hp' ↦ ?_⟩, fun u v _ ↦ Subsingleton.elim u v,
    fun _ _ _ _ h ↦ h.elim⟩
  · rw [Subsingleton.elim u v]
  · cases p' with
    | nil => exact hp'.ne_nil rfl
    | cons h _ => exact h.elim

/-- Point set of `GeometricTree.singleton p` is `{p}`. -/
@[simp]
theorem pointSet_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    (GeometricTree.singleton p).pointSet = {p} := by
  ext x; simp [pointSet, singleton]

end GeometricTree

/-- The **covering tree number** $\tau(n)$: the minimum number `k` such that every planar set of
`n` points can be covered by a noncrossing geometric tree with at most `k` edges
(`main.tex:71-72, 111`). Note that a finite tree with `m` edges has `m + 1` vertices. -/
noncomputable def coveringTreeNumber (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
    ∃ m ≤ k, ∃ T : GeometricTree (Fin (m + 1)), T.IsNoncrossing ∧ T.Covers P}

/-- Upper-bound introduction rule for `coveringTreeNumber`. -/
theorem coveringTreeNumber_le_of_forall {n k : ℕ}
    (h : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
      ∃ m ≤ k, ∃ T : GeometricTree (Fin (m + 1)), T.IsNoncrossing ∧ T.Covers P) :
    coveringTreeNumber n ≤ k :=
  Nat.sInf_le h

/-- A **segment** of a geometric tree `T`: a nonempty set of collinear tree edges whose union is
the closed straight-line segment between two distinct vertices `startV` and `endV`
(`main.tex:437`). -/
@[ext]
structure TreeSegment (V : Type*) where
  /-- First endpoint vertex of the segment. -/
  startV : V
  /-- Second endpoint vertex of the segment. -/
  endV : V
  /-- Subset of undirected tree edges forming this segment. -/
  edges : Set (Sym2 V)

/-- A family `M : Fin s → TreeSegment V` is a **partition of the edges of `T` into `s` pairwise
noncrossing segments** (`main.tex:437-438, 448`). -/
def IsSegmentPartition {V : Type*} (T : GeometricTree V) {s : ℕ}
    (M : Fin s → TreeSegment V) : Prop :=
  (∀ i : Fin s, (M i).startV ≠ (M i).endV ∧ (M i).edges ⊆ T.graph.edgeSet ∧
    (M i).edges.Nonempty ∧
    (⋃ e ∈ (M i).edges, T.sym2Segment e) = segment ℝ (T.pos (M i).startV) (T.pos (M i).endV)) ∧
  (∀ e ∈ T.graph.edgeSet, ∃! i : Fin s, e ∈ (M i).edges) ∧
  (∀ i j : Fin s, i ≠ j →
    openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) ∩
      openSegment ℝ (T.pos (M j).startV) (T.pos (M j).endV) = ∅)

/-- Characterization of `IsSegmentPartition`. -/
theorem isSegmentPartition_iff {V : Type*} (T : GeometricTree V) {s : ℕ}
    (M : Fin s → TreeSegment V) :
    IsSegmentPartition T M ↔
      (∀ i : Fin s, (M i).startV ≠ (M i).endV ∧ (M i).edges ⊆ T.graph.edgeSet ∧
        (M i).edges.Nonempty ∧
        (⋃ e ∈ (M i).edges, T.sym2Segment e) = segment ℝ (T.pos (M i).startV) (T.pos (M i).endV)) ∧
      (∀ e ∈ T.graph.edgeSet, ∃! i : Fin s, e ∈ (M i).edges) ∧
      (∀ i j : Fin s, i ≠ j →
        openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) ∩
          openSegment ℝ (T.pos (M j).startV) (T.pos (M j).endV) = ∅) := by rfl

/-- `M` is a **minimal** partition of the edges of `T` into pairwise noncrossing segments if no
partition into strictly fewer pairwise noncrossing segments exists (`main.tex:438, 448`). -/
def IsMinimalSegmentPartition {V : Type*} (T : GeometricTree V) {s : ℕ}
    (M : Fin s → TreeSegment V) : Prop :=
  IsSegmentPartition T M ∧ ∀ s' < s, ∀ M' : Fin s' → TreeSegment V, ¬ IsSegmentPartition T M'

/-- Characterization of `IsMinimalSegmentPartition`. -/
theorem isMinimalSegmentPartition_iff {V : Type*} (T : GeometricTree V) {s : ℕ}
    (M : Fin s → TreeSegment V) :
    IsMinimalSegmentPartition T M ↔
      IsSegmentPartition T M ∧
        ∀ s' < s, ∀ M' : Fin s' → TreeSegment V, ¬ IsSegmentPartition T M' := by rfl

/-- A vertex `v` is a **fork** of `T` with respect to `M` if `T.pos v` lies in the open interior
of some segment `M i` and `v` is an endpoint of another segment `M j` (`main.tex:438`). -/
def IsFork {V : Type*} (T : GeometricTree V) {s : ℕ} (M : Fin s → TreeSegment V) (v : V) : Prop :=
  ∃ i : Fin s, T.pos v ∈ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) ∧
    ∃ j : Fin s, j ≠ i ∧ (v = (M j).startV ∨ v = (M j).endV)

/-- Characterization of `IsFork`. -/
theorem isFork_iff {V : Type*} (T : GeometricTree V) {s : ℕ} (M : Fin s → TreeSegment V) (v : V) :
    IsFork T M v ↔
      ∃ i : Fin s, T.pos v ∈ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) ∧
        ∃ j : Fin s, j ≠ i ∧ (v = (M j).startV ∨ v = (M j).endV) := by rfl

/-- Predicate asserting that some segment of `M` other than `i` ends at `v` on the positive side
of the directed line from `(M i).startV` to `(M i).endV`. -/
def HasForkBranchPos {V : Type*} (T : GeometricTree V) {s : ℕ} (M : Fin s → TreeSegment V)
    (i : Fin s) (v : V) : Prop :=
  ∃ j : Fin s, j ≠ i ∧
    ((v = (M j).startV ∧ 0 < orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos (M j).endV)) ∨
     (v = (M j).endV ∧ 0 < orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos (M j).startV)))

/-- Characterization of `HasForkBranchPos`. -/
theorem hasForkBranchPos_iff {V : Type*} (T : GeometricTree V) {s : ℕ}
    (M : Fin s → TreeSegment V) (i : Fin s) (v : V) :
    HasForkBranchPos T M i v ↔
      ∃ j : Fin s, j ≠ i ∧
        ((v = (M j).startV ∧
            0 < orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos (M j).endV)) ∨
         (v = (M j).endV ∧
            0 < orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos (M j).startV))) := by rfl

/-- Predicate asserting that some segment of `M` other than `i` ends at `v` on the negative side
of the directed line from `(M i).startV` to `(M i).endV`. -/
def HasForkBranchNeg {V : Type*} (T : GeometricTree V) {s : ℕ} (M : Fin s → TreeSegment V)
    (i : Fin s) (v : V) : Prop :=
  ∃ j : Fin s, j ≠ i ∧
    ((v = (M j).startV ∧ orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos (M j).endV) < 0) ∨
     (v = (M j).endV ∧ orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos (M j).startV) < 0))

/-- Characterization of `HasForkBranchNeg`. -/
theorem hasForkBranchNeg_iff {V : Type*} (T : GeometricTree V) {s : ℕ}
    (M : Fin s → TreeSegment V) (i : Fin s) (v : V) :
    HasForkBranchNeg T M i v ↔
      ∃ j : Fin s, j ≠ i ∧
        ((v = (M j).startV ∧
            orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos (M j).endV) < 0) ∨
         (v = (M j).endV ∧
            orient2 (T.pos (M i).startV) (T.pos (M i).endV) (T.pos (M j).startV) < 0)) := by rfl

/-- The **multiplicity** of a vertex `v` as a fork of `T` with respect to `M` (`main.tex:438`):
`0` if `v` is not a fork; `2` if the segments ending at `v` lie on both sides of the supporting
line of the segment containing `v` in its interior; and `1` otherwise. -/
noncomputable def forkMultiplicity {V : Type*} (T : GeometricTree V) {s : ℕ}
    (M : Fin s → TreeSegment V) (v : V) : ℕ := by
  classical
  exact if h : IsFork T M v then
    if HasForkBranchPos T M h.choose v ∧ HasForkBranchNeg T M h.choose v then 2 else 1
  else 0

/-- `forkMultiplicity` is `0` when `v` is not a fork. -/
theorem forkMultiplicity_eq_zero {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} {v : V} (hv : ¬ IsFork T M v) :
    forkMultiplicity T M v = 0 := by
  classical simp [forkMultiplicity, hv]

/-- `forkMultiplicity` is `2` when `v` is a fork with branches on both sides of its host segment
`M i` (unique under `IsSegmentPartition`). -/
theorem forkMultiplicity_eq_two {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hM : IsSegmentPartition T M) {v : V} {i : Fin s}
    (hv_in : T.pos v ∈ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV))
    (hpos : HasForkBranchPos T M i v) (hneg : HasForkBranchNeg T M i v) :
    forkMultiplicity T M v = 2 := by
  classical
  have hf : IsFork T M v := by
    rcases hpos with ⟨j, hji, hj⟩
    exact ⟨i, hv_in, j, hji, hj.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩
  have hch : hf.choose = i := by
    by_contra hne
    have hdisj := hM.2.2 hf.choose i hne
    have hmem : T.pos v ∈ openSegment ℝ (T.pos (M hf.choose).startV) (T.pos (M hf.choose).endV) ∩
        openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) := ⟨hf.choose_spec.1, hv_in⟩
    rw [hdisj] at hmem
    exact hmem
  simp [forkMultiplicity, hf, hch, hpos, hneg]

/-- `forkMultiplicity` is `1` when `v` is a fork on `M i` whose branches lie on at most one side
of `M i`. -/
theorem forkMultiplicity_eq_one {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hM : IsSegmentPartition T M) {v : V} {i : Fin s}
    (hv_in : T.pos v ∈ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV))
    (hbr : ∃ j : Fin s, j ≠ i ∧ (v = (M j).startV ∨ v = (M j).endV))
    (hone : ¬ (HasForkBranchPos T M i v ∧ HasForkBranchNeg T M i v)) :
    forkMultiplicity T M v = 1 := by
  classical
  have hf : IsFork T M v := ⟨i, hv_in, hbr⟩
  have hch : hf.choose = i := by
    by_contra hne
    have hdisj := hM.2.2 hf.choose i hne
    have hmem : T.pos v ∈ openSegment ℝ (T.pos (M hf.choose).startV) (T.pos (M hf.choose).endV) ∩
        openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) := ⟨hf.choose_spec.1, hv_in⟩
    rw [hdisj] at hmem
    exact hmem
  simp [forkMultiplicity, hf, hch, hone]

/-- Total multiplicity `t` of all forks of `T` with respect to `M` (`main.tex:438`). -/
noncomputable def totalForkMultiplicity {V : Type*} [Fintype V] (T : GeometricTree V) {s : ℕ}
    (M : Fin s → TreeSegment V) : ℕ :=
  ∑ v : V, forkMultiplicity T M v

/-- Sum formula for `totalForkMultiplicity`. -/
theorem totalForkMultiplicity_eq_sum {V : Type*} [Fintype V] (T : GeometricTree V) {s : ℕ}
    (M : Fin s → TreeSegment V) :
    totalForkMultiplicity T M = ∑ v : V, forkMultiplicity T M v := by rfl

end CoveringTrees

/-! ### Simple Polygon Interiors, Areas, and Perfect Rainbow Polygons -/

section RainbowPolygons

/-- Canonical linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`, sending
`p ↦ ⟨p 0, p 1⟩`. -/
noncomputable def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  invFun z := mkPt z.re z.im
  map_add' p q := Complex.ext rfl rfl
  map_smul' c p := Complex.ext (by simp) (by simp)
  left_inv p := pt_ext (mkPt_zero (p 0) (p 1)) (mkPt_one (p 0) (p 1))
  right_inv z := Complex.ext (mkPt_zero z.re z.im) (mkPt_one z.re z.im)
  norm_map' p := by
    change ‖(⟨p 0, p 1⟩ : ℂ)‖ = ‖p‖
    have hsq : ‖(⟨p 0, p 1⟩ : ℂ)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq]
    nlinarith [norm_nonneg p, norm_nonneg (⟨p 0, p 1⟩ : ℂ)]

/-- Real part of `planeToComplex p`. -/
@[simp]
theorem planeToComplex_re (p : EuclideanSpace ℝ (Fin 2)) : (planeToComplex p).re = p 0 := by rfl

/-- Imaginary part of `planeToComplex p`. -/
@[simp]
theorem planeToComplex_im (p : EuclideanSpace ℝ (Fin 2)) : (planeToComplex p).im = p 1 := by rfl

/-- First coordinate of `planeToComplex.symm z`. -/
@[simp]
theorem planeToComplex_symm_zero (z : ℂ) : planeToComplex.symm z 0 = z.re :=
  mkPt_zero z.re z.im

/-- Second coordinate of `planeToComplex.symm z`. -/
@[simp]
theorem planeToComplex_symm_one (z : ℂ) : planeToComplex.symm z 1 = z.im :=
  mkPt_one z.re z.im

/-- `planeToComplex` is measure-preserving between Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`
and Lebesgue measure on `ℂ`. -/
theorem volume_preserving_planeToComplex :
    MeasurePreserving planeToComplex volume volume := by
  have h1 : MeasurePreserving (WithLp.ofLp (p := 2) (V := Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have h2 : MeasurePreserving Complex.measurableEquivPi.symm volume volume :=
    Complex.volume_preserving_equiv_pi.symm
  have hcomp : (planeToComplex : EuclideanSpace ℝ (Fin 2) → ℂ) =
      Complex.measurableEquivPi.symm ∘ WithLp.ofLp (p := 2) (V := Fin 2 → ℝ) := by
    funext p
    apply Complex.ext
    · simp [Complex.measurableEquivPi]
    · simp [Complex.measurableEquivPi]
  rw [hcomp]
  exact h2.comp h1

/-- The open Jordan interior `TauCeti.filledHull (poly.boundary ℝ) \ poly.boundary ℝ` of a
planar polygon `poly`. -/
noncomputable def polygonInterior {m : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) : Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.filledHull (poly.boundary ℝ) \ poly.boundary ℝ

/-- The closed Jordan region `TauCeti.filledHull (poly.boundary ℝ)` (interior union boundary)
of a planar polygon `poly`. -/
noncomputable def polygonClosure {m : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) : Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.filledHull (poly.boundary ℝ)

/-- Lebesgue area of the interior of a planar polygon `poly`. -/
noncomputable def polygonArea {m : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) : ℝ :=
  MeasureTheory.volume.real (polygonInterior poly)

/-- Explicit formula for `polygonInterior`. -/
theorem polygonInterior_eq {m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    polygonInterior poly = TauCeti.filledHull (poly.boundary ℝ) \ poly.boundary ℝ := by rfl

/-- Explicit formula for `polygonClosure`. -/
theorem polygonClosure_eq {m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    polygonClosure poly = TauCeti.filledHull (poly.boundary ℝ) := by rfl

/-- Explicit formula for `polygonArea`. -/
theorem polygonArea_eq {m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    polygonArea poly = MeasureTheory.volume.real (polygonInterior poly) := by rfl

/-- `polygonClosure` is the union of `polygonInterior` and `poly.boundary ℝ`. -/
theorem polygonInterior_union_boundary {m : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    polygonInterior poly ∪ poly.boundary ℝ = polygonClosure poly :=
  Set.sdiff_union_of_subset TauCeti.subset_filledHull

private lemma homeomorph_connectedComponentIn_image {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (F : Set X) (x : X) :
    connectedComponentIn (h '' F) (h x) = h '' connectedComponentIn F x := by
  apply Subset.antisymm
  · intro y hy
    have hpre : IsPreconnected (h.symm '' connectedComponentIn (h '' F) (h x)) :=
      isPreconnected_connectedComponentIn.image _ h.symm.continuous.continuousOn
    have hsub : h.symm '' connectedComponentIn (h '' F) (h x) ⊆ F := by
      rintro _ ⟨z, hz, rfl⟩
      rcases connectedComponentIn_subset _ _ hz with ⟨w, hw, rfl⟩
      simpa using hw
    have hxmem : x ∈ h.symm '' connectedComponentIn (h '' F) (h x) :=
      ⟨h x, mem_connectedComponentIn (connectedComponentIn_subset _ _ hy |> fun _ ↦ by
        have hcomp := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
        exact hcomp), h.symm_apply_apply x⟩
    have hyF : h.symm y ∈ connectedComponentIn F x :=
      hpre.subset_connectedComponentIn hxmem hsub ⟨y, hy, rfl⟩
    exact ⟨h.symm y, hyF, h.apply_symm_apply y⟩
  · have himg : IsPreconnected (h '' connectedComponentIn F x) :=
      isPreconnected_connectedComponentIn.image _ h.continuous.continuousOn
    rintro _ ⟨u, hu, rfl⟩
    have hxF : x ∈ F := connectedComponentIn_nonempty_iff.mp ⟨u, hu⟩
    exact himg.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hxF, rfl⟩
      (Set.image_mono (connectedComponentIn_subset F x)) ⟨u, hu, rfl⟩

/-- Image of `TauCeti.filledHull` under `planeToComplex`. -/
theorem image_planeToComplex_filledHull (K : Set (EuclideanSpace ℝ (Fin 2))) :
    planeToComplex '' TauCeti.filledHull K = TauCeti.filledHull (planeToComplex '' K) := by
  let h := planeToComplex.toHomeomorph
  have hcompl : h '' Kᶜ = (planeToComplex '' K)ᶜ := by
    ext z
    simp only [Set.mem_image, Set.mem_compl_iff, h]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact hx (planeToComplex.injective hyx ▸ hy)
    · intro hz
      refine ⟨planeToComplex.symm z, fun hmem ↦ hz ⟨_, hmem, planeToComplex.apply_symm_apply z⟩,
        planeToComplex.apply_symm_apply z⟩
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [TauCeti.mem_filledHull_iff] at hx ⊢
    change Bornology.IsBounded (connectedComponentIn (planeToComplex '' K)ᶜ (h x))
    rw [← hcompl, homeomorph_connectedComponentIn_image h Kᶜ x]
    exact planeToComplex.isometry.lipschitzWith.isBounded_image hx
  · intro hz
    refine ⟨planeToComplex.symm z, ?_, planeToComplex.apply_symm_apply z⟩
    rw [TauCeti.mem_filledHull_iff] at hz ⊢
    have hcomp_eq : connectedComponentIn Kᶜ (planeToComplex.symm z) =
        planeToComplex.symm '' connectedComponentIn (planeToComplex '' K)ᶜ z := by
      have h1 := homeomorph_connectedComponentIn_image h Kᶜ (planeToComplex.symm z)
      rw [hcompl, show h (planeToComplex.symm z) = z from planeToComplex.apply_symm_apply z] at h1
      rw [h1, Set.image_image]
      simp [h]
    rw [hcomp_eq]
    exact planeToComplex.symm.isometry.lipschitzWith.isBounded_image hz

/-- Every nonempty simple planar polygon has strictly positive finite area. -/
theorem polygonArea_pos {m : ℕ} [NeZero m]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m} (hsimple : poly.IsSimple ℝ) :
    0 < polygonArea poly := by
  let polyC : Polygon ℂ m := poly.map planeToComplex.toAffineEquiv.toAffineMap
  have hsimpleC : polyC.IsSimple ℝ :=
    (Polygon.isSimple_map_iff planeToComplex.injective).mpr hsimple
  have hJ : TauCeti.IsJordanCurve (polyC.boundary ℝ) := hsimpleC.isJordanCurve_boundary
  have hbd : polyC.boundary ℝ = planeToComplex '' poly.boundary ℝ :=
    Polygon.boundary_map planeToComplex.toAffineEquiv.toAffineMap poly
  have himg : planeToComplex '' polygonInterior poly =
      TauCeti.filledHull (polyC.boundary ℝ) \ polyC.boundary ℝ := by
    rw [polygonInterior, Set.image_sdiff planeToComplex.injective, image_planeToComplex_filledHull,
      hbd]
  have hvol : volume (polygonInterior poly) =
      volume (TauCeti.filledHull (polyC.boundary ℝ) \ polyC.boundary ℝ) := by
    rw [← himg]
    have hpre := volume_preserving_planeToComplex.measure_preimage_emb
      planeToComplex.toHomeomorph.isClosedEmbedding.measurableEmbedding
      (planeToComplex '' polygonInterior poly)
    rw [planeToComplex.injective.preimage_image] at hpre
    exact hpre
  rw [polygonArea, Measure.real, hvol]
  exact hJ.measureReal_filledHull_sdiff_pos volume

/-- For a `k`-colored point set `(P, color)`, a simple polygon `poly` is a **perfect rainbow
polygon** if it contains exactly one point of each color in `P` in its interior or on its
boundary (`main.tex:79-80, 119-120`). -/
def IsPerfectRainbowPolygon {k m : ℕ} (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (color : EuclideanSpace ℝ (Fin 2) → Fin k)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) : Prop :=
  poly.IsSimple ℝ ∧ ∀ c : Fin k, ∃! p, p ∈ P ∧ color p = c ∧ p ∈ polygonClosure poly

/-- Characterization of `IsPerfectRainbowPolygon`. -/
theorem isPerfectRainbowPolygon_iff {k m : ℕ} (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (color : EuclideanSpace ℝ (Fin 2) → Fin k)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    IsPerfectRainbowPolygon P color poly ↔
      poly.IsSimple ℝ ∧ ∀ c : Fin k, ∃! p, p ∈ P ∧ color p = c ∧ p ∈ polygonClosure poly := by rfl

/-- The **rainbow index** $\rho(k)$: the minimum number `s` such that every `k`-colored planar
point set in general position admits a perfect rainbow polygon of size at most `s`
(`main.tex:81, 123`). -/
noncomputable def rainbowIndex (k : ℕ) : ℕ :=
  sInf {s : ℕ | ∀ (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (color : EuclideanSpace ℝ (Fin 2) → Fin k),
    InGeneralPosition P → (∀ c : Fin k, ∃ p ∈ P, color p = c) →
    ∃ m ≤ s, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m,
      IsPerfectRainbowPolygon P color poly}

/-- Upper-bound introduction rule for `rainbowIndex`. -/
theorem rainbowIndex_le_of_forall {k s : ℕ}
    (h : ∀ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (color : EuclideanSpace ℝ (Fin 2) → Fin k),
      InGeneralPosition P → (∀ c : Fin k, ∃ p ∈ P, color p = c) →
      ∃ m ≤ s, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m,
        IsPerfectRainbowPolygon P color poly) :
    rainbowIndex k ≤ s :=
  Nat.sInf_le h

end RainbowPolygons

end Papers.arxiv_2303_04350
