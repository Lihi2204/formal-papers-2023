module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Paluzo-Hidalgo, Miguel A.
   Gutiérrez-Naranjo, Rocio Gonzalez-Diaz, "Trainable and Explainable Simplicial Map Neural
   Networks", arXiv:2306.00010 (v1), https://arxiv.org/abs/2306.00010, DOI:
   https://doi.org/10.1016/j.ins.2024.120474. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.DelaunayEdges
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation

/-!
# Simplicial Complexes, Barycentric Coordinates, and Simplicial Map Neural Networks

Formalizes the foundational constructions of Section 2 of Paluzo-Hidalgo,
Gutiérrez-Naranjo, and Gonzalez-Diaz (`arXiv:2306.00010v1`):

- Geometric simplicial complexes `Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))` and pure
  `d`-simplicial complexes (`PreAbstractSimplicialComplex.IsPure`).
- Canonical barycentric coordinates `baryCoordFace` and `baryCoordComplex` on a geometric
  simplicial complex, intrinsic-interior positivity (`baryCoordFace_pos_iff_mem_intrinsicInterior`),
  uniqueness on any face (`baryCoordComplex_unique_on_face`), non-negativity, partition of unity,
  and vertex reconstruction.
- The Delaunay empty-ball property (`IsDelaunaySimplex`) and its equivalence on 1-simplices with
  `IsDelaunayEdge` (`isDelaunaySimplex_pair_iff_isDelaunayEdge`).
- Induced simplicial maps `simplicialMap` from vertex maps
  (`PreAbstractSimplicialComplex.SimplicialMap`), their vertex interpolation, simplexwise
  affinity, and continuity on `|K|`.
- One-hot label encodings (`oneHotVec`), the single-simplex classification target complex
  (`classificationTargetComplex`) and its identification with the probability simplex
  (`classificationTargetComplex_space_eq_probSimplex`), classification vertex/simplicial maps
  (`classificationVertexMap_isSimplicialMap`, `classificationSimplicialMap`), and the simplicial
  map neural network matrix evaluation identity `N_φ(x) = M · ξ(x)`
  (`smnnEval_eq_simplicialMap`).

## Main declarations

- `Papers.arxiv_2306_00010.IsPureComplex`
- `Papers.arxiv_2306_00010.baryCoordFace`,
  `Papers.arxiv_2306_00010.baryCoordFace_pos_iff_mem_intrinsicInterior`,
  `Papers.arxiv_2306_00010.baryCoordComplex`,
  `Papers.arxiv_2306_00010.baryCoordComplex_unique_on_face`,
  `Papers.arxiv_2306_00010.baryCoordComplex_nonneg`,
  `Papers.arxiv_2306_00010.sum_baryCoordComplex_eq_one`,
  `Papers.arxiv_2306_00010.sum_baryCoordComplex_smul_eq`
- `Papers.arxiv_2306_00010.IsDelaunaySimplex`,
  `Papers.arxiv_2306_00010.isDelaunaySimplex_pair_iff_isDelaunayEdge`
- `Papers.arxiv_2306_00010.simplicialMap`, `Papers.arxiv_2306_00010.simplicialMap_vertex`,
  `Papers.arxiv_2306_00010.continuousOn_simplicialMap`
- `Papers.arxiv_2306_00010.oneHotVec`,
  `Papers.arxiv_2306_00010.classificationTargetComplex`,
  `Papers.arxiv_2306_00010.classificationTargetComplex_space_eq_probSimplex`,
  `Papers.arxiv_2306_00010.classificationVertexMap`,
  `Papers.arxiv_2306_00010.classificationVertexMap_isSimplicialMap`,
  `Papers.arxiv_2306_00010.classificationSimplicialMap`,
  `Papers.arxiv_2306_00010.classificationSimplicialMap_mem_space`,
  `Papers.arxiv_2306_00010.smnnWeightMatrix`, `Papers.arxiv_2306_00010.smnnFeatureVec`,
  `Papers.arxiv_2306_00010.smnnEval_eq_simplicialMap`

## Source correspondence

- `main.tex` (`arXiv:2306.00010v1`), Section `\ref{sec:back}`:
  - Subsection `\ref{subsec:simplicial_complex}`: `IsPureComplex`, `baryCoordFace`,
    `baryCoordFace_pos_iff_mem_intrinsicInterior`, `baryCoordComplex`,
    `baryCoordComplex_unique_on_face`, `IsDelaunaySimplex`,
    `isDelaunaySimplex_pair_iff_isDelaunayEdge`.
  - Subsection `\ref{subsec:simp-map}`: `simplicialMap`, `simplicialMap_vertex`,
    `simplicialMap_mem_space`, `continuousOn_simplicialMap`.
  - Subsection `\ref{subsubsec:maps}`: `oneHotVec`, `classificationTargetComplex`,
    `mem_classificationTargetComplex_faces`, `classificationTargetComplex_vertices`,
    `classificationTargetComplex_space_eq_probSimplex`, `classificationVertexMap`,
    `classificationVertexMap_isSimplicialMap`, `classificationSimplicialMap`,
    `classificationSimplicialMap_mem_space`.
  - Subsection `\ref{sec:smnn}`: `smnnWeightMatrix`, `smnnFeatureVec`, `smnnEval`,
    `smnnEval_eq_simplicialMap`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00010

open Finset Set Geometry
open scoped BigOperators

section SimplicialComplexes

variable {n : ℕ}

/-- Abbreviated Euclidean space $\mathbb{R}^n$ equipped with the standard $\ell^2$ inner product
norm. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A geometric simplicial complex `K` in $\mathbb{R}^n$ is pure of dimension `d` when every
face extends to a face of cardinality `d + 1` (Section 2.1). -/
def IsPureComplex (K : SimplicialComplex ℝ (Euc n)) (d : ℕ) : Prop :=
  K.toPreAbstractSimplicialComplex.IsPure d

/-- Every face of a pure `d`-simplicial complex has at most `d + 1` vertices. -/
theorem IsPureComplex.card_le {K : SimplicialComplex ℝ (Euc n)} {d : ℕ}
    (hK : IsPureComplex K d) {s : Finset (Euc n)} (hs : s ∈ K.faces) :
    s.card ≤ d + 1 :=
  PreAbstractSimplicialComplex.IsPure.card_le hK hs

/-- Every maximal face (facet) of a pure `d`-simplicial complex has `d + 1` vertices. -/
theorem IsPureComplex.card_eq_of_mem_facets {K : SimplicialComplex ℝ (Euc n)} {d : ℕ}
    (hK : IsPureComplex K d) {s : Finset (Euc n)} (hs : s ∈ K.facets) :
    s.card = d + 1 := by
  refine PreAbstractSimplicialComplex.IsPure.card_eq_of_maximal hK ?_
  exact ⟨hs.1, fun t ht hst ↦ (hs.2 ht hst).ge⟩

/-- Existence of non-negative barycentric weights supported on `s` for any point in
`convexHull ℝ s`. -/
theorem baryWeights_exists {s : Finset (Euc n)} {x : Euc n}
    (hx : x ∈ convexHull ℝ (s : Set (Euc n))) :
    ∃ w : Euc n → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v, v ∉ s → w v = 0) ∧
      ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x := by
  classical
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  refine ⟨fun v ↦ if v ∈ s then w v else 0, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only
    split_ifs with hv
    · exact hw0 v hv
    · exact le_rfl
  · intro v hv
    simp [hv]
  · simpa using hw1
  · simpa using hwx

/-- Barycentric weights of a point `x ∈ convexHull ℝ s` with respect to an affinely independent
finite vertex set `s : Finset (Euc n)`, extended by `0` outside `s`. -/
noncomputable def baryCoordFace (s : Finset (Euc n))
    (_hind : AffineIndependent ℝ ((↑) : s → Euc n))
    {x : Euc n} (hx : x ∈ convexHull ℝ (s : Set (Euc n))) : Euc n → ℝ :=
  Classical.choose (baryWeights_exists hx)

/-- Non-negativity of `baryCoordFace`. -/
theorem baryCoordFace_nonneg {s : Finset (Euc n)}
    (hind : AffineIndependent ℝ ((↑) : s → Euc n))
    {x : Euc n} (hx : x ∈ convexHull ℝ (s : Set (Euc n))) (v : Euc n) :
    0 ≤ baryCoordFace s hind hx v :=
  (Classical.choose_spec (baryWeights_exists hx)).1 v

/-- `baryCoordFace` vanishes outside `s`. -/
theorem baryCoordFace_eq_zero_of_notMem {s : Finset (Euc n)}
    (hind : AffineIndependent ℝ ((↑) : s → Euc n))
    {x : Euc n} (hx : x ∈ convexHull ℝ (s : Set (Euc n))) {v : Euc n} (hv : v ∉ s) :
    baryCoordFace s hind hx v = 0 :=
  (Classical.choose_spec (baryWeights_exists hx)).2.1 v hv

/-- `baryCoordFace` sums to `1` over `s`. -/
theorem sum_baryCoordFace_eq_one {s : Finset (Euc n)}
    (hind : AffineIndependent ℝ ((↑) : s → Euc n))
    {x : Euc n} (hx : x ∈ convexHull ℝ (s : Set (Euc n))) :
    ∑ v ∈ s, baryCoordFace s hind hx v = 1 :=
  (Classical.choose_spec (baryWeights_exists hx)).2.2.1

/-- `baryCoordFace` reconstructs `x` as a convex combination of `s`. -/
theorem sum_baryCoordFace_smul_eq {s : Finset (Euc n)}
    (hind : AffineIndependent ℝ ((↑) : s → Euc n))
    {x : Euc n} (hx : x ∈ convexHull ℝ (s : Set (Euc n))) :
    ∑ v ∈ s, baryCoordFace s hind hx v • v = x :=
  (Classical.choose_spec (baryWeights_exists hx)).2.2.2

/-- Uniqueness of barycentric weights on an affinely independent finite set `s`. -/
theorem baryCoordFace_unique {s : Finset (Euc n)}
    (hind : AffineIndependent ℝ ((↑) : s → Euc n))
    {x : Euc n} (hx : x ∈ convexHull ℝ (s : Set (Euc n)))
    {c : Euc n → ℝ} (hc1 : ∑ v ∈ s, c v = 1) (hcx : ∑ v ∈ s, c v • v = x) :
    ∀ v ∈ s, c v = baryCoordFace s hind hx v := by
  have hc1' : ∑ v : s, c v.1 = 1 := by
    rw [Finset.sum_coe_sort s c]
    exact hc1
  have hb1' : ∑ v : s, baryCoordFace s hind hx v.1 = 1 := by
    rw [Finset.sum_coe_sort s (baryCoordFace s hind hx)]
    exact sum_baryCoordFace_eq_one hind hx
  have heq : Finset.univ.affineCombination ℝ ((↑) : s → Euc n) (fun v : s ↦ c v.1) =
      Finset.univ.affineCombination ℝ ((↑) : s → Euc n)
        (fun v : s ↦ baryCoordFace s hind hx v.1) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hc1',
      Finset.affineCombination_eq_linear_combination _ _ _ hb1',
      Finset.sum_coe_sort s (fun v ↦ c v • v),
      Finset.sum_coe_sort s (fun v ↦ baryCoordFace s hind hx v • v)]
    exact hcx.trans (sum_baryCoordFace_smul_eq hind hx).symm
  have hfun := (hind.affineCombination_eq_iff_eq hc1' hb1').mp heq
  intro v hv
  exact hfun ⟨v, hv⟩ (Finset.mem_univ _)

/-- A point `x ∈ convexHull ℝ s` lies in the open simplex `intrinsicInterior ℝ (convexHull ℝ s)`
if and only if all of its barycentric coordinates on `s` are strictly positive (Section 2.1). -/
theorem baryCoordFace_pos_iff_mem_intrinsicInterior {s : Finset (Euc n)}
    (hind : AffineIndependent ℝ ((↑) : s → Euc n))
    {x : Euc n} (hx : x ∈ convexHull ℝ (s : Set (Euc n))) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Euc n))) ↔
      ∀ v ∈ s, 0 < baryCoordFace s hind hx v := by
  classical
  have hrange : Set.range ((↑) : s → Euc n) = (s : Set (Euc n)) := Subtype.range_coe
  rw [← hrange, hind.mem_intrinsicInterior_convexHull_iff]
  constructor
  · rintro ⟨w, hwpos, hw1, hwx⟩ v hv
    let c : Euc n → ℝ := fun u ↦ if hu : u ∈ s then w ⟨u, hu⟩ else 0
    have hc1 : ∑ u ∈ s, c u = 1 := by
      rw [← Finset.sum_coe_sort s c]
      simpa [c] using hw1
    have hcx : ∑ u ∈ s, c u • u = x := by
      rw [← Finset.sum_coe_sort s (fun u ↦ c u • u)]
      have hsub : (∑ i : s, c i.1 • (i : Euc n)) = ∑ i : s, w i • (i : Euc n) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [c]
      rw [hsub, ← Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      exact hwx
    rw [← baryCoordFace_unique hind hx hc1 hcx v hv]
    simpa [c, hv] using hwpos ⟨v, hv⟩
  · intro hpos
    refine ⟨fun v ↦ baryCoordFace s hind hx v.1, fun v ↦ hpos v.1 v.2, ?_, ?_⟩
    · rw [Finset.sum_coe_sort s (baryCoordFace s hind hx)]
      exact sum_baryCoordFace_eq_one hind hx
    · have hb1 : ∑ v : s, baryCoordFace s hind hx v.1 = 1 := by
        rw [Finset.sum_coe_sort s (baryCoordFace s hind hx)]
        exact sum_baryCoordFace_eq_one hind hx
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hb1,
        Finset.sum_coe_sort s (fun v ↦ baryCoordFace s hind hx v • v)]
      exact sum_baryCoordFace_smul_eq hind hx

/-- Canonical global barycentric coordinates of `x ∈ |K|` with respect to a geometric simplicial
complex `K` in $\mathbb{R}^n$, supported on the unique carrier simplex of `x` (Section 2.1).
For `x ∉ |K|`, defaults to `0`. -/
noncomputable def baryCoordComplex (K : SimplicialComplex ℝ (Euc n)) (x : Euc n) : Euc n → ℝ := by
  classical
  exact if hx : x ∈ K.space then
    let s := Classical.choose (SimplicialComplex.mem_space_iff.mp hx)
    let hs := Classical.choose_spec (SimplicialComplex.mem_space_iff.mp hx)
    baryCoordFace s (K.indep hs.1) hs.2
  else 0

/-- For `x ∈ |K|`, `baryCoordComplex K x` agrees with `baryCoordFace s` on ANY face `s ∈ K.faces`
such that `x ∈ convexHull ℝ s`. -/
theorem baryCoordComplex_eq_baryCoordFace {K : SimplicialComplex ℝ (Euc n)}
    {s : Finset (Euc n)} (hs : s ∈ K.faces) {x : Euc n} (hx : x ∈ convexHull ℝ (s : Set (Euc n))) :
    baryCoordComplex K x = baryCoordFace s (K.indep hs) hx := by
  classical
  have hxK : x ∈ K.space := K.convexHull_subset_space hs hx
  simp only [baryCoordComplex, hxK, ↓reduceDIte]
  set t := Classical.choose (SimplicialComplex.mem_space_iff.mp hxK)
  have ht := Classical.choose_spec (SimplicialComplex.mem_space_iff.mp hxK)
  have hinter : x ∈ convexHull ℝ ((t ∩ s : Finset (Euc n)) : Set (Euc n)) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull ht.1 hs]
    exact ⟨ht.2, hx⟩
  have hts_ne : (t ∩ s).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hinter
  have hts_face : t ∩ s ∈ K.faces := K.down_closed ht.1 Finset.inter_subset_left hts_ne
  ext v
  by_cases hv : v ∈ t ∩ s
  · have hvt : v ∈ t := (Finset.mem_inter.mp hv).1
    have hvs : v ∈ s := (Finset.mem_inter.mp hv).2
    have h1 := baryCoordFace_unique (K.indep ht.1) ht.2
      (by
        rw [← Finset.sum_subset Finset.inter_subset_left
          (fun w _ hw ↦ baryCoordFace_eq_zero_of_notMem _ hinter hw)]
        exact sum_baryCoordFace_eq_one (K.indep hts_face) hinter)
      (by
        rw [← Finset.sum_subset Finset.inter_subset_left (fun w _ hw ↦ by
          simp [baryCoordFace_eq_zero_of_notMem _ hinter hw])]
        exact sum_baryCoordFace_smul_eq (K.indep hts_face) hinter) v hvt
    have h2 := baryCoordFace_unique (K.indep hs) hx
      (by
        rw [← Finset.sum_subset Finset.inter_subset_right
          (fun w _ hw ↦ baryCoordFace_eq_zero_of_notMem _ hinter hw)]
        exact sum_baryCoordFace_eq_one (K.indep hts_face) hinter)
      (by
        rw [← Finset.sum_subset Finset.inter_subset_right (fun w _ hw ↦ by
          simp [baryCoordFace_eq_zero_of_notMem _ hinter hw])]
        exact sum_baryCoordFace_smul_eq (K.indep hts_face) hinter) v hvs
    exact h1.symm.trans h2
  · have hv_or : v ∉ t ∨ v ∉ s := by
      rw [Finset.mem_inter, not_and_or] at hv
      exact hv
    rcases hv_or with hnt | hns
    · have h0 : baryCoordFace t (K.indep ht.1) ht.2 v = 0 :=
        baryCoordFace_eq_zero_of_notMem _ ht.2 hnt
      by_cases hvs : v ∈ s
      · have h2 := baryCoordFace_unique (K.indep hs) hx
          (by
            rw [← Finset.sum_subset Finset.inter_subset_right
              (fun w _ hw ↦ baryCoordFace_eq_zero_of_notMem _ hinter hw)]
            exact sum_baryCoordFace_eq_one (K.indep hts_face) hinter)
          (by
            rw [← Finset.sum_subset Finset.inter_subset_right (fun w _ hw ↦ by
              simp [baryCoordFace_eq_zero_of_notMem _ hinter hw])]
            exact sum_baryCoordFace_smul_eq (K.indep hts_face) hinter) v hvs
        rw [h0, ← h2, baryCoordFace_eq_zero_of_notMem _ hinter hv]
      · rw [h0, baryCoordFace_eq_zero_of_notMem _ hx hvs]
    · have h0 : baryCoordFace s (K.indep hs) hx v = 0 :=
        baryCoordFace_eq_zero_of_notMem _ hx hns
      by_cases hvt : v ∈ t
      · have h1 := baryCoordFace_unique (K.indep ht.1) ht.2
          (by
            rw [← Finset.sum_subset Finset.inter_subset_left
              (fun w _ hw ↦ baryCoordFace_eq_zero_of_notMem _ hinter hw)]
            exact sum_baryCoordFace_eq_one (K.indep hts_face) hinter)
          (by
            rw [← Finset.sum_subset Finset.inter_subset_left (fun w _ hw ↦ by
              simp [baryCoordFace_eq_zero_of_notMem _ hinter hw])]
            exact sum_baryCoordFace_smul_eq (K.indep hts_face) hinter) v hvt
        rw [← h1, baryCoordFace_eq_zero_of_notMem _ hinter hv, h0]
      · rw [baryCoordFace_eq_zero_of_notMem _ ht.2 hvt, h0]

/-- Uniqueness of global barycentric coordinates `baryCoordComplex K x` on any face `s ∈ K.faces`
containing `x` (Section 2.1). -/
theorem baryCoordComplex_unique_on_face {K : SimplicialComplex ℝ (Euc n)}
    {s : Finset (Euc n)} (hs : s ∈ K.faces) {x : Euc n} (hx : x ∈ convexHull ℝ (s : Set (Euc n)))
    {c : Euc n → ℝ} (hc1 : ∑ v ∈ s, c v = 1) (hcx : ∑ v ∈ s, c v • v = x)
    (hc0 : ∀ v ∉ s, c v = 0) :
    c = baryCoordComplex K x := by
  rw [baryCoordComplex_eq_baryCoordFace hs hx]
  ext v
  by_cases hv : v ∈ s
  · exact baryCoordFace_unique (K.indep hs) hx hc1 hcx v hv
  · rw [hc0 v hv, baryCoordFace_eq_zero_of_notMem (K.indep hs) hx hv]

/-- Non-negativity of `baryCoordComplex K x` for every `x` and `v`. -/
theorem baryCoordComplex_nonneg (K : SimplicialComplex ℝ (Euc n)) (x v : Euc n) :
    0 ≤ baryCoordComplex K x v := by
  classical
  by_cases hx : x ∈ K.space
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    rw [baryCoordComplex_eq_baryCoordFace hs hxs]
    exact baryCoordFace_nonneg _ hxs v
  · simp [baryCoordComplex, hx]

/-- `baryCoordComplex K x` vanishes at every point outside `K.vertices`. -/
theorem baryCoordComplex_eq_zero_of_notMem_vertices {K : SimplicialComplex ℝ (Euc n)}
    {x v : Euc n} (hv : v ∉ K.vertices) :
    baryCoordComplex K x v = 0 := by
  classical
  by_cases hx : x ∈ K.space
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    rw [baryCoordComplex_eq_baryCoordFace hs hxs]
    refine baryCoordFace_eq_zero_of_notMem _ hxs fun hvs ↦ hv ?_
    exact K.down_closed hs (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v)
  · simp [baryCoordComplex, hx]

/-- Partition of unity: for `x ∈ |K|` and any finite vertex superset `V` containing `K.vertices`,
`∑ v ∈ V, baryCoordComplex K x v = 1`. -/
theorem sum_baryCoordComplex_eq_one {K : SimplicialComplex ℝ (Euc n)}
    {V : Finset (Euc n)} (hV : K.vertices ⊆ (V : Set (Euc n)))
    {x : Euc n} (hx : x ∈ K.space) :
    ∑ v ∈ V, baryCoordComplex K x v = 1 := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  have hsV : s ⊆ V := fun v hv ↦ hV (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v))
  rw [← Finset.sum_subset hsV (fun v _ hvs ↦ by
    rw [baryCoordComplex_eq_baryCoordFace hs hxs]
    exact baryCoordFace_eq_zero_of_notMem _ hxs hvs)]
  simp_rw [baryCoordComplex_eq_baryCoordFace hs hxs]
  exact sum_baryCoordFace_eq_one (K.indep hs) hxs

/-- Convex reconstruction: for `x ∈ |K|` and any finite vertex superset `V` containing `K.vertices`,
`∑ v ∈ V, baryCoordComplex K x v • v = x`. -/
theorem sum_baryCoordComplex_smul_eq {K : SimplicialComplex ℝ (Euc n)}
    {V : Finset (Euc n)} (hV : K.vertices ⊆ (V : Set (Euc n)))
    {x : Euc n} (hx : x ∈ K.space) :
    ∑ v ∈ V, baryCoordComplex K x v • v = x := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  have hsV : s ⊆ V := fun v hv ↦ hV (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v))
  rw [← Finset.sum_subset hsV (fun v _ hvs ↦ by
    rw [baryCoordComplex_eq_baryCoordFace hs hxs,
      baryCoordFace_eq_zero_of_notMem _ hxs hvs, zero_smul])]
  simp_rw [baryCoordComplex_eq_baryCoordFace hs hxs]
  exact sum_baryCoordFace_smul_eq (K.indep hs) hxs

/-- At any vertex `v ∈ K.vertices`, `baryCoordComplex K v` is the Kronecker delta at `v`. -/
theorem baryCoordComplex_vertex {K : SimplicialComplex ℝ (Euc n)}
    {v : Euc n} (hv : v ∈ K.vertices) (w : Euc n) :
    baryCoordComplex K v w = if w = v then 1 else 0 := by
  have hvs : v ∈ convexHull ℝ (({v} : Finset (Euc n)) : Set (Euc n)) :=
    subset_convexHull ℝ _ (by simp)
  rw [baryCoordComplex_eq_baryCoordFace hv hvs]
  by_cases hwv : w = v
  · subst hwv
    have h1 := sum_baryCoordFace_eq_one (K.indep hv) hvs
    simpa using h1
  · simp [hwv, baryCoordFace_eq_zero_of_notMem _ hvs]

/-- The Delaunay empty-ball property (Section 2.1, Boissonnat–Chazal–Yvinec p. 48): a nonempty
affinely independent subset `s ⊆ V` is a Delaunay simplex of `V` iff `|s|` admits a circumscribing
open ball empty of points of `V` (with all vertices of `s` on the circumsphere of radius `r > 0`
and all other points of `V` strictly outside). -/
def IsDelaunaySimplex (V : Finset (Euc n)) (s : Finset (Euc n)) : Prop :=
  s ⊆ V ∧ s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → Euc n) ∧
    ∃ (c : Euc n) (r : ℝ), 0 < r ∧
      (∀ v ∈ s, dist v c = r) ∧
      (∀ w ∈ V, w ∉ s → r < dist w c)

/-- A 1-simplex `{u, v}` (`u ≠ v`) satisfies `IsDelaunaySimplex V {u, v}` if and only if
`u` and `v` form a strict empty-circle Delaunay edge `IsDelaunayEdge V u v` (Section 2.1). -/
theorem isDelaunaySimplex_pair_iff_isDelaunayEdge (V : Finset (Euc n))
    {u v : Euc n} (huv : u ≠ v) :
    IsDelaunaySimplex V {u, v} ↔ IsDelaunayEdge V u v := by
  have hind : AffineIndependent ℝ ((↑) : ↥(({u, v} : Finset (Euc n)) : Set (Euc n)) → Euc n) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw0 hsum j
    have hu_mem : u ∈ ({u, v} : Finset (Euc n)) := by simp
    have hv_mem : v ∈ ({u, v} : Finset (Euc n)) := by simp
    have huniv : (Finset.univ : Finset ↥(({u, v} : Finset (Euc n)) : Set (Euc n))) =
        {⟨u, hu_mem⟩, ⟨v, hv_mem⟩} := by
      ext ⟨z, hz⟩
      simp only [Finset.mem_univ, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        Subtype.mk.injEq, true_iff] at hz ⊢
      exact hz
    have hne_sub :
        (⟨u, hu_mem⟩ : ↥(({u, v} : Finset (Euc n)) : Set (Euc n))) ≠ ⟨v, hv_mem⟩ :=
      fun h ↦ huv (congr_arg Subtype.val h)
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 u,
      Finset.weightedVSubOfPoint_apply, huniv, Finset.sum_pair hne_sub] at hsum
    rw [huniv, Finset.sum_pair hne_sub] at hw0
    simp only [vsub_self, smul_zero, zero_add, vsub_eq_sub] at hsum
    have hwv : w ⟨v, hv_mem⟩ = 0 :=
      (smul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr huv.symm)
    have hwu : w ⟨u, hu_mem⟩ = 0 := by linarith
    rcases j with ⟨z, hz⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hwu
    · exact hwv
  rw [IsDelaunaySimplex, isDelaunayEdge_iff]
  constructor
  · rintro ⟨hsub, -, -, c, r, hr, hsurf, hout⟩
    refine ⟨hsub (by simp), hsub (by simp), huv, c, r, hr, ?_, ?_, ?_⟩
    · rw [dist_comm]
      exact hsurf u (by simp)
    · rw [dist_comm]
      exact hsurf v (by simp)
    · intro w hw hwu hwv
      rw [dist_comm]
      exact hout w hw (by simp [hwu, hwv])
  · rintro ⟨hu, hv, -, c, r, hr, hdu, hdv, hout⟩
    refine ⟨?_, Finset.insert_nonempty u {v}, hind, c, r, hr, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [dist_comm]; exact hdu
      · rw [dist_comm]; exact hdv
    · intro w hw hwnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
      rw [dist_comm]
      exact hout w hw hwnot.1 hwnot.2

end SimplicialComplexes

section SimplicialMaps

variable {n d : ℕ}

/-- Piecewise-affine simplicial map $\varphi : |K| \to |L|$ induced by a vertex map
$\varphi^{(0)} : K \to L$ between geometric simplicial complexes (Section 2.2).
Defined via `baryCoordComplex K x` as $\varphi(x) = \sum_{v \in V} b_v(x) \varphi^{(0)}(v)$. -/
noncomputable def simplicialMap (K : SimplicialComplex ℝ (Euc n))
    (V : Finset (Euc n)) (φ₀ : Euc n → Euc d) (x : Euc n) : Euc d :=
  ∑ v ∈ V, baryCoordComplex K x v • φ₀ v

/-- Unfolding equation for `simplicialMap`. -/
theorem simplicialMap_def (K : SimplicialComplex ℝ (Euc n))
    (V : Finset (Euc n)) (φ₀ : Euc n → Euc d) (x : Euc n) :
    simplicialMap K V φ₀ x = ∑ v ∈ V, baryCoordComplex K x v • φ₀ v := rfl

/-- On every face `s ∈ K.faces`, `simplicialMap K V φ₀` agrees with the affine interpolation
of `φ₀` on `s`. -/
theorem simplicialMap_eq_sum_face {K : SimplicialComplex ℝ (Euc n)}
    {V : Finset (Euc n)} (hV : K.vertices ⊆ (V : Set (Euc n)))
    (φ₀ : Euc n → Euc d) {s : Finset (Euc n)} (hs : s ∈ K.faces)
    {x : Euc n} (hx : x ∈ convexHull ℝ (s : Set (Euc n))) :
    simplicialMap K V φ₀ x = ∑ v ∈ s, baryCoordFace s (K.indep hs) hx v • φ₀ v := by
  have hsV : s ⊆ V := fun v hv ↦ hV (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v))
  rw [simplicialMap, ← Finset.sum_subset hsV (fun v _ hvs ↦ by
    rw [baryCoordComplex_eq_baryCoordFace hs hx,
      baryCoordFace_eq_zero_of_notMem _ hx hvs, zero_smul])]
  simp_rw [baryCoordComplex_eq_baryCoordFace hs hx]

/-- At any vertex `v ∈ K.vertices`, `simplicialMap K V φ₀ v = φ₀ v` (Section 2.2). -/
theorem simplicialMap_vertex {K : SimplicialComplex ℝ (Euc n)}
    {V : Finset (Euc n)} (hV : K.vertices ⊆ (V : Set (Euc n)))
    (φ₀ : Euc n → Euc d) {v : Euc n} (hv : v ∈ K.vertices) :
    simplicialMap K V φ₀ v = φ₀ v := by
  rw [simplicialMap]
  have hvV : v ∈ V := hV hv
  simp [baryCoordComplex_vertex hv, hvV]

/-- If `φ₀` maps every face of `K` into a face of `L` (`SimplicialMap`), then `simplicialMap K V φ₀`
maps `|K|` into `|L|` (Section 2.2). -/
theorem simplicialMap_mem_space {K : SimplicialComplex ℝ (Euc n)} {L : SimplicialComplex ℝ (Euc d)}
    {V : Finset (Euc n)} (hV : K.vertices ⊆ (V : Set (Euc n)))
    (φ₀ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {x : Euc n} (hx : x ∈ K.space) :
    simplicialMap K V φ₀ x ∈ L.space := by
  classical
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  have himg : s.image φ₀ ∈ L.faces := φ₀.map_face hs
  refine SimplicialComplex.mem_space_iff.mpr ⟨s.image φ₀, himg, ?_⟩
  rw [simplicialMap_eq_sum_face hV φ₀ hs hxs, Finset.mem_convexHull']
  have hunion : (s.image φ₀).biUnion (fun w ↦ s.filter (fun v ↦ φ₀ v = w)) = s := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, _, rfl⟩, hv, _⟩
      exact hv
    · intro hv
      exact ⟨φ₀ v, ⟨v, hv, rfl⟩, hv, rfl⟩
  have hdisj : Set.PairwiseDisjoint ↑(s.image φ₀) (fun w ↦ s.filter (fun v ↦ φ₀ v = w)) := by
    intro w₁ _ w₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    rintro v ⟨_, rfl⟩ ⟨_, h2⟩
    exact hne h2
  refine ⟨fun w ↦ ∑ v ∈ s.filter (fun v ↦ φ₀ v = w), baryCoordFace s (K.indep hs) hxs v,
    fun w _ ↦ Finset.sum_nonneg fun v _ ↦ baryCoordFace_nonneg _ hxs v, ?_, ?_⟩
  · rw [← Finset.sum_biUnion hdisj, hunion]
    exact sum_baryCoordFace_eq_one (K.indep hs) hxs
  · simp_rw [Finset.sum_smul]
    have hcongr : ∑ w ∈ s.image φ₀, ∑ v ∈ s.filter (fun v ↦ φ₀ v = w),
        baryCoordFace s (K.indep hs) hxs v • w =
        ∑ w ∈ s.image φ₀, ∑ v ∈ s.filter (fun v ↦ φ₀ v = w),
          baryCoordFace s (K.indep hs) hxs v • φ₀ v := by
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
      rw [(Finset.mem_filter.mp hv).2]
    rw [hcongr, ← Finset.sum_biUnion hdisj, hunion]

/-- `simplicialMap K V φ₀` is continuous on `|K|` for every finite geometric simplicial complex
`K` in $\mathbb{R}^n$ (Section 2.2). -/
theorem continuousOn_simplicialMap {K : SimplicialComplex ℝ (Euc n)}
    (hK : K.faces.Finite) {V : Finset (Euc n)} (hV : K.vertices ⊆ (V : Set (Euc n)))
    (φ₀ : Euc n → Euc d) :
    ContinuousOn (simplicialMap K V φ₀) K.space := by
  have hlf : LocallyFinite fun s : K.faces ↦ convexHull ℝ (s.1 : Set (Euc n)) := by
    let _ : Finite K.faces := hK.to_subtype
    exact fun x ↦ ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
  obtain ⟨g, hg_cont, _, hg_aff⟩ :=
    SimplicialComplex.exists_continuousOn_simplexwise_affine K hlf φ₀
  refine hg_cont.congr fun x hx ↦ ?_
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨A, hA_vert, hA_eq⟩ := hg_aff s hs
  rw [simplicialMap_eq_sum_face hV φ₀ hs hxs, hA_eq hxs]
  have hb1 : ∑ v ∈ s, baryCoordFace s (K.indep hs) hxs v = 1 :=
    sum_baryCoordFace_eq_one (K.indep hs) hxs
  have hcomb : x = s.affineCombination ℝ id (baryCoordFace s (K.indep hs) hxs) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hb1]
    exact (sum_baryCoordFace_smul_eq (K.indep hs) hxs).symm
  have hmap : A x = ∑ v ∈ s, baryCoordFace s (K.indep hs) hxs v • A v := by
    conv_lhs => rw [hcomb]
    change A.toAffineMap (s.affineCombination ℝ id (baryCoordFace s (K.indep hs) hxs)) = _
    rw [Finset.map_affineCombination s id _ hb1 A.toAffineMap,
      Finset.affineCombination_eq_linear_combination _ _ _ hb1]
    simp
  rw [hmap]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [hA_vert hv]

end SimplicialMaps

section ClassificationAndSMNN

variable {n k m d : ℕ}

/-- One-hot basis vector $\ell^j \in \mathbb{R}^k$ with `1` in coordinate `j` and `0` elsewhere
(Section 2.3). -/
noncomputable abbrev oneHotVec (j : Fin k) : Euc k :=
  EuclideanSpace.single j (1 : ℝ)

/-- Coordinate evaluation of `oneHotVec`. -/
theorem oneHotVec_apply (j h : Fin k) :
    oneHotVec j h = if h = j then 1 else 0 := by
  simp [oneHotVec, PiLp.single_apply]

/-- The one-hot basis map `oneHotVec : Fin k → Euc k` is injective. -/
theorem oneHotVec_injective : Function.Injective (oneHotVec : Fin k → Euc k) := by
  intro i j hij
  have hcoord := congr_arg (fun y : Euc k ↦ y i) hij
  simp only [oneHotVec_apply, ↓reduceIte] at hcoord
  by_contra hne
  simp [hne] at hcoord

/-- The `k` one-hot vectors `oneHotVec 0, ..., oneHotVec (k - 1)` are affinely independent in
$\mathbb{R}^k$. -/
theorem affineIndependent_oneHotVec :
    AffineIndependent ℝ (oneHotVec : Fin k → Euc k) :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin k)).linearIndependent.affineIndependent

/-- Target simplicial complex `L` with vertex set `W^k = {oneHotVec j | j : Fin k}` consisting
of a single maximal `(k - 1)`-simplex (Section 2.3). -/
noncomputable def classificationTargetComplex (k : ℕ) : SimplicialComplex ℝ (Euc k) :=
  SimplicialComplex.ofAffineIndependent
    { faces := {s : Finset (Euc k) |
        s.Nonempty ∧ s ⊆ Finset.univ.image (oneHotVec : Fin k → Euc k)}
      isRelLowerSet_faces := by
        rintro _ ⟨hsne, hsS⟩
        exact ⟨hsne, fun _ hts ht ↦ ⟨ht, hts.trans hsS⟩⟩ }
    (affineIndependent_oneHotVec.range.mono (by
      rintro x hx
      simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_coe] at hx
      obtain ⟨s, ⟨_, hsS⟩, hxs⟩ := hx
      have hx' := hsS hxs
      rw [Finset.mem_image] at hx'
      obtain ⟨j, _, rfl⟩ := hx'
      exact ⟨j, rfl⟩))

/-- A finite subset `s` of `Euc k` is a face of `classificationTargetComplex k` iff `s` is
nonempty and contained in `Finset.univ.image oneHotVec`. -/
theorem mem_classificationTargetComplex_faces {k : ℕ} {s : Finset (Euc k)} :
    s ∈ (classificationTargetComplex k).faces ↔
      s.Nonempty ∧ s ⊆ Finset.univ.image (oneHotVec : Fin k → Euc k) :=
  Iff.rfl

/-- The vertex set of `classificationTargetComplex k` is `Finset.univ.image oneHotVec`. -/
theorem classificationTargetComplex_vertices (k : ℕ) :
    (classificationTargetComplex k).vertices =
      (Finset.univ.image (oneHotVec : Fin k → Euc k) : Set (Euc k)) := by
  ext v
  simp [SimplicialComplex.vertices, mem_classificationTargetComplex_faces]

/-- The underlying space `|L|` of `classificationTargetComplex k` is the discrete probability
simplex $\Omega^k = \{y \in \mathbb{R}^k : (\forall j,\, 0 \le y_j) \land \sum_j y_j = 1\}$
(Remark in Section 2.3, `main.tex:232-234`). -/
theorem classificationTargetComplex_space_eq_probSimplex {k : ℕ} (y : Euc k) :
    y ∈ (classificationTargetComplex k).space ↔
      (∀ j : Fin k, 0 ≤ y j) ∧ ∑ j : Fin k, y j = 1 := by
  constructor
  · intro hy
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.mp hy
    have hy' : y ∈ convexHull ℝ ((Finset.univ.image (oneHotVec : Fin k → Euc k) :
        Finset (Euc k)) : Set (Euc k)) :=
      convexHull_mono (Finset.coe_subset.mpr (mem_classificationTargetComplex_faces.mp hs).2) hys
    obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.mp hy'
    have hyj : ∀ j : Fin k, y j = w (oneHotVec j) := by
      intro j
      rw [← hwy, WithLp.ofLp_sum, Finset.sum_apply,
        Finset.sum_image (fun a _ b _ hab ↦ oneHotVec_injective hab)]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, oneHotVec_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [hyj j]
      exact hw0 (oneHotVec j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · simp_rw [hyj]
      rwa [← Finset.sum_image (fun a _ b _ hab ↦ oneHotVec_injective hab)]
  · rintro ⟨hy0, hy1⟩
    have hk : (Finset.univ : Finset (Fin k)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hy1
      norm_num at hy1
    refine SimplicialComplex.mem_space_iff.mpr
      ⟨Finset.univ.image (oneHotVec : Fin k → Euc k),
        mem_classificationTargetComplex_faces.mpr
          ⟨Finset.image_nonempty.mpr hk, Finset.Subset.rfl⟩, ?_⟩
    rw [Finset.mem_convexHull']
    refine ⟨fun v ↦ inner ℝ v y, ?_, ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨j, _, rfl⟩ := hv
      dsimp only
      rw [EuclideanSpace.inner_single_left]
      simpa using hy0 j
    · rw [Finset.sum_image (fun a _ b _ hab ↦ oneHotVec_injective hab)]
      simp_rw [oneHotVec, EuclideanSpace.inner_single_left, map_one, one_mul]
      exact hy1
    · rw [Finset.sum_image (fun a _ b _ hab ↦ oneHotVec_injective hab)]
      ext i
      simp_rw [oneHotVec, EuclideanSpace.inner_single_left, map_one, one_mul]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]

/-- Classification vertex map $\varphi^{(0)} : V \cup P \to W^{k+1}$ sending dataset vertices
`v ∈ V` to `oneHotVec (label v).succ` and surrounding polytope vertices outside `V` to the
unknown label `oneHotVec 0` (Section 2.3). -/
noncomputable def classificationVertexMap (V : Finset (Euc n)) (label : Euc n → Fin k)
    (x : Euc n) : Euc (k + 1) := by
  classical
  exact if x ∈ V then oneHotVec (label x).succ else oneHotVec 0

/-- On dataset vertices `x ∈ V`, `classificationVertexMap V label x = oneHotVec (label x).succ`. -/
theorem classificationVertexMap_of_mem {V : Finset (Euc n)} (label : Euc n → Fin k)
    {x : Euc n} (hx : x ∈ V) :
    classificationVertexMap V label x = oneHotVec (label x).succ := by
  classical
  simp [classificationVertexMap, hx]

/-- Outside `V`, `classificationVertexMap V label x = oneHotVec 0`. -/
theorem classificationVertexMap_of_notMem {V : Finset (Euc n)} (label : Euc n → Fin k)
    {x : Euc n} (hx : x ∉ V) :
    classificationVertexMap V label x = oneHotVec 0 := by
  classical
  simp [classificationVertexMap, hx]

/-- `classificationVertexMap V label` is a simplicial vertex map from any geometric simplicial
complex `K` to `classificationTargetComplex (k + 1)` (Section 2.3, `main.tex:226`). -/
noncomputable def classificationVertexMap_isSimplicialMap
    (K : SimplicialComplex ℝ (Euc n)) (V : Finset (Euc n)) (label : Euc n → Fin k) :
    PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex
      (classificationTargetComplex (k + 1)).toPreAbstractSimplicialComplex where
  toFun := classificationVertexMap V label
  map_face' := by
    intro σ hσ
    change σ.image (classificationVertexMap V label) ∈
      (classificationTargetComplex (k + 1)).faces
    rw [mem_classificationTargetComplex_faces]
    refine ⟨Finset.image_nonempty.mpr (K.nonempty_of_mem_faces hσ), ?_⟩
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨v, _, rfl⟩ := hy
    rw [Finset.mem_image]
    by_cases hv : v ∈ V
    · exact ⟨(label v).succ, Finset.mem_univ _, (classificationVertexMap_of_mem label hv).symm⟩
    · exact ⟨0, Finset.mem_univ _, (classificationVertexMap_of_notMem label hv).symm⟩

/-- Coercion of `classificationVertexMap_isSimplicialMap` to its underlying vertex map. -/
@[simp]
theorem coe_classificationVertexMap_isSimplicialMap
    (K : SimplicialComplex ℝ (Euc n)) (V : Finset (Euc n)) (label : Euc n → Fin k) :
    ⇑(classificationVertexMap_isSimplicialMap K V label) =
      classificationVertexMap V label := rfl

/-- Induced classification simplicial map $\varphi : |K| \to |L|$ (Section 2.3). -/
noncomputable def classificationSimplicialMap (K : SimplicialComplex ℝ (Euc n))
    (V Poly : Finset (Euc n)) (label : Euc n → Fin k) (x : Euc n) : Euc (k + 1) :=
  simplicialMap K (V ∪ Poly) (classificationVertexMap V label) x

/-- Unfolding equation for `classificationSimplicialMap`. -/
theorem classificationSimplicialMap_def (K : SimplicialComplex ℝ (Euc n))
    (V Poly : Finset (Euc n)) (label : Euc n → Fin k) (x : Euc n) :
    classificationSimplicialMap K V Poly label x =
      simplicialMap K (V ∪ Poly) (classificationVertexMap V label) x := rfl

/-- Whenever `K.vertices ⊆ V ∪ Poly`, `classificationSimplicialMap K V Poly label` maps `|K|` into
`|(classificationTargetComplex (k + 1))|` (Section 2.3). -/
theorem classificationSimplicialMap_mem_space {K : SimplicialComplex ℝ (Euc n)}
    {V Poly : Finset (Euc n)} (hV : K.vertices ⊆ (V ∪ Poly : Set (Euc n)))
    (label : Euc n → Fin k) {x : Euc n} (hx : x ∈ K.space) :
    classificationSimplicialMap K V Poly label x ∈
      (classificationTargetComplex (k + 1)).space := by
  have hV' : K.vertices ⊆ ((V ∪ Poly : Finset (Euc n)) : Set (Euc n)) := by
    simpa [Finset.coe_union] using hV
  simpa [classificationSimplicialMap] using
    simplicialMap_mem_space hV' (classificationVertexMap_isSimplicialMap K V label) hx

/-- Precomputed SMNN weight matrix $\mathcal{M} \in \mathbb{R}^{d \times m}$ whose `t`-th column is
$\varphi^{(0)}(\omega^t)$ for an indexed vertex list $\omega : \text{Fin } m \to \mathbb{R}^n$
(Section 2.4). -/
noncomputable def smnnWeightMatrix (ω : Fin m → Euc n) (φ₀ : Euc n → Euc d) :
    Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun j t ↦ φ₀ (ω t) j

/-- Precomputed barycentric feature vector $\xi(x) \in \mathbb{R}^m$ whose `t`-th entry is
`baryCoordComplex K x (ω t)` (Section 2.4). -/
noncomputable def smnnFeatureVec (K : SimplicialComplex ℝ (Euc n))
    (ω : Fin m → Euc n) (x : Euc n) : Fin m → ℝ :=
  fun t ↦ baryCoordComplex K x (ω t)

/-- SMNN forward evaluation $\mathcal{N}_\varphi(x) = \mathcal{M} \cdot \xi(x)$ (Section 2.4). -/
noncomputable def smnnEval (M : Matrix (Fin d) (Fin m) ℝ) (ξ : Fin m → ℝ) : Euc d :=
  WithLp.toLp 2 (M.mulVec ξ)

/-- Coordinate evaluation of `smnnEval`. -/
theorem smnnEval_apply (M : Matrix (Fin d) (Fin m) ℝ) (ξ : Fin m → ℝ) (j : Fin d) :
    smnnEval M ξ j = M.mulVec ξ j := rfl

/-- Matrix-vector identity for SMNNs (Section 2.4): when `ω : Fin m → Euc n` enumerates the
vertices `V` injectively (`Function.Injective ω`), the matrix product $\mathcal{M} \cdot \xi(x)$
equals the simplicial map $\varphi(x) = \sum_{t} \xi_t(x) \varphi^{(0)}(\omega^t)$. -/
theorem smnnEval_eq_simplicialMap (K : SimplicialComplex ℝ (Euc n))
    (ω : Fin m → Euc n) (hinj : Function.Injective ω)
    (φ₀ : Euc n → Euc d) (x : Euc n) :
    smnnEval (smnnWeightMatrix ω φ₀) (smnnFeatureVec K ω x) =
      simplicialMap K (Finset.univ.image ω) φ₀ x := by
  ext j
  simp only [smnnEval, smnnWeightMatrix, smnnFeatureVec, simplicialMap,
    Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

end ClassificationAndSMNN

end Papers.arxiv_2306_00010
