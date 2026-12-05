module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jau-Uei Chen, Shinhoo Kang, Tan Bui-Thanh,
   John N. Shadid, "Unified $hp$-HDG Frameworks for Friedrichs' PDE systems", arXiv:2304.03690,
   https://arxiv.org/abs/2304.03690v1, DOI: https://doi.org/10.1016/j.camwa.2023.12.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03690.PolyhedralMesh

import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Split-Sided Mortar Meshes, Polynomial Trace Spaces, and Non-Vacuity Witnesses

This module develops the skeleton and mortar infrastructure on top of `PolyhedralCell` and
`PolyVec` from `Papers.arxiv_2304_03690.PolyhedralMesh`:

1. **Split-sided mortar meshes (`MortarMesh`)**: disjoint polyhedral cells (`cellDeg`), two-sided
   interior mortars with opposite normals, boundary mortars (`BdryKind`), relative-open-ball
   non-degeneracy, and `μHE[d - 1]`-a.e. facet coverage and pairwise disjointness.
2. **Facet partitions and regroupings**: `facetIntMortars`, `facetBdryMortars`,
   `facet_integral_eq_sum_mortars`, `sum_cell_facet_eq_int_add_bdry`, and
   `sum_cell_facet_integral_eq_int_add_bdry`.
3. **Mortar trace spaces and `L²` definiteness**: `mortarDeg`, `mortarGeom`, `TraceSpace`,
   `FiniteDimensional ℝ (TraceSpace M e m)`, `mortarL2Inner`, `mortarL2Inner_self_eq_zero_iff`,
   `restrictToMortarLM`, and `eq_restrictToMortarLM_of_mortarL2Inner_eq`.
4. **Boundary path-connectivity**: `ReachesBdry`, `IsConnectedToBdry`,
   `IsConnectedToBdry.propagate_const`, and `IsConnectedToBdry.propagate_const_fun`.
5. **Concrete 2D non-vacuity witnesses**: `unitTriangleCell` and `hpNonconMesh`.

## Main declarations

* `MortarMesh`, `MortarMesh.facetIntMortars`,
  `MortarMesh.facetBdryMortars`, `MortarMesh.mortarDeg`,
  `MortarMesh.facet_integral_eq_sum_mortars`,
  `MortarMesh.sum_cell_facet_eq_int_add_bdry`,
  `MortarMesh.sum_cell_facet_integral_eq_int_add_bdry`.
* `MortarMesh.TraceSpace`, `MortarMesh.mortarL2Inner`,
  `MortarMesh.mortarL2Inner_self_eq_zero_iff`,
  `MortarMesh.restrictToMortarLM`,
  `MortarMesh.eq_restrictToMortarLM_of_mortarL2Inner_eq`.
* `MortarMesh.ReachesBdry`, `MortarMesh.IsConnectedToBdry`,
  `MortarMesh.IsConnectedToBdry.propagate_const`,
  `MortarMesh.IsConnectedToBdry.propagate_const_fun`.
* `unitTriangleCell`, `hpNonconMesh`,
  `isConnectedToBdry_hpNonconMesh`, `mortarDeg_hpNonconMesh`.

## Source correspondence

Corresponds to `arXiv:2304.03690`, Sections 3.1--3.2 (`eq:polyMort`, `sec:hNoncon`, `sec:pNoncon`,
`sec:hpNoncon`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2304_03690

/-! ### 1. Split-Sided Mortar Mesh Structure -/

/-- A split-sided $hp$-nonconforming polyhedral mortar mesh on `Cell`, `IntMortar`, and
`BdryMortar`: disjoint polyhedral cells with degrees `cellDeg`, two-sided interior mortars with
opposite outward normals, boundary mortars with `BdryKind`, relative-open-ball non-degeneracy, and
`μHE[d - 1]`-a.e. facet coverage and pairwise disjointness. -/
structure MortarMesh (d : ℕ) (Cell IntMortar BdryMortar : Type*) where
  /-- Polyhedral cell geometry for each cell index. -/
  cell : Cell → PolyhedralCell d
  /-- Polynomial approximation degree `p_K` on each cell `K`. -/
  cellDeg : Cell → ℕ
  /-- Open cells are pairwise disjoint. -/
  cell_disjoint : Pairwise fun K₁ K₂ ↦ Disjoint (cell K₁).openSet (cell K₂).openSet
  /-- Left adjacent cell `K⁻` of an interior mortar. -/
  intLeftCell : IntMortar → Cell
  /-- Facet index of `intLeftCell e` containing the interior mortar `e`. -/
  intLeftFacet : ∀ e : IntMortar, Fin (cell (intLeftCell e)).numFacets
  /-- Right adjacent cell `K⁺` of an interior mortar. -/
  intRightCell : IntMortar → Cell
  /-- Facet index of `intRightCell e` containing the interior mortar `e`. -/
  intRightFacet : ∀ e : IntMortar, Fin (cell (intRightCell e)).numFacets
  /-- Left and right cells of every interior mortar are distinct. -/
  int_cells_ne : ∀ e : IntMortar, intLeftCell e ≠ intRightCell e
  /-- Geometric subset of `ℝ^d` occupied by an interior mortar. -/
  intGeom : IntMortar → Set (EuclideanSpace ℝ (Fin d))
  /-- Every interior mortar lies on its left cell's facet. -/
  intGeom_subset_left : ∀ e, intGeom e ⊆ (cell (intLeftCell e)).facet (intLeftFacet e)
  /-- Every interior mortar lies on its right cell's facet. -/
  intGeom_subset_right : ∀ e, intGeom e ⊆ (cell (intRightCell e)).facet (intRightFacet e)
  /-- Outward normals of the two adjacent facets on an interior mortar are opposite. -/
  intNormal_opp : ∀ e, (cell (intRightCell e)).normal (intRightFacet e) =
    -(cell (intLeftCell e)).normal (intLeftFacet e)
  /-- Every interior mortar geometry is Borel measurable. -/
  intGeom_measurable : ∀ e, MeasurableSet (intGeom e)
  /-- Relative open ball non-degeneracy inside the supporting hyperplane of an interior mortar. -/
  intGeom_nondeg : ∀ e, ∃ (p₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧
    ∀ y ∈ (ℝ ∙ (cell (intLeftCell e)).normal (intLeftFacet e))ᗮ, ‖y‖ < r → p₀ + y ∈ intGeom e
  /-- Adjacent cell of a boundary mortar. -/
  bdryCell : BdryMortar → Cell
  /-- Facet index of `bdryCell e` containing the boundary mortar `e`. -/
  bdryFacet : ∀ e : BdryMortar, Fin (cell (bdryCell e)).numFacets
  /-- Boundary condition kind (`dirichlet`, `neumann`, or `robin`) on a boundary mortar. -/
  bdryKind : BdryMortar → BdryKind
  /-- Geometric subset of `ℝ^d` occupied by a boundary mortar. -/
  bdryGeom : BdryMortar → Set (EuclideanSpace ℝ (Fin d))
  /-- Every boundary mortar lies on its cell's facet. -/
  bdryGeom_subset : ∀ e, bdryGeom e ⊆ (cell (bdryCell e)).facet (bdryFacet e)
  /-- Every boundary mortar geometry is Borel measurable. -/
  bdryGeom_measurable : ∀ e, MeasurableSet (bdryGeom e)
  /-- Relative open ball non-degeneracy inside the supporting hyperplane of a boundary mortar. -/
  bdryGeom_nondeg : ∀ e, ∃ (p₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧
    ∀ y ∈ (ℝ ∙ (cell (bdryCell e)).normal (bdryFacet e))ᗮ, ‖y‖ < r → p₀ + y ∈ bdryGeom e
  /-- Every cell facet `(K, f)` is `μHE[d - 1]`-a.e. covered by the mortars touching `(K, f)`. -/
  facet_ae_covered : ∀ (K : Cell) (f : Fin (cell K).numFacets),
    μHE[d - 1] ((cell K).facet f \
      ((⋃ (e : IntMortar) (_ : (⟨intLeftCell e, intLeftFacet e⟩ : Σ c, Fin (cell c).numFacets) =
          ⟨K, f⟩ ∨ (⟨intRightCell e, intRightFacet e⟩ : Σ c, Fin (cell c).numFacets) =
          ⟨K, f⟩), intGeom e) ∪
        (⋃ (e : BdryMortar) (_ : (⟨bdryCell e, bdryFacet e⟩ : Σ c, Fin (cell c).numFacets) =
          ⟨K, f⟩), bdryGeom e))) = 0
  /-- Distinct interior mortars touching the same `(K, f)` are `μHE[d - 1]`-a.e. disjoint. -/
  intGeom_ae_disjoint_on : ∀ (K : Cell) (f : Fin (cell K).numFacets) (e₁ e₂ : IntMortar),
    e₁ ≠ e₂ →
    ((⟨intLeftCell e₁, intLeftFacet e₁⟩ : Σ c, Fin (cell c).numFacets) = ⟨K, f⟩ ∨
      (⟨intRightCell e₁, intRightFacet e₁⟩ : Σ c, Fin (cell c).numFacets) = ⟨K, f⟩) →
    ((⟨intLeftCell e₂, intLeftFacet e₂⟩ : Σ c, Fin (cell c).numFacets) = ⟨K, f⟩ ∨
      (⟨intRightCell e₂, intRightFacet e₂⟩ : Σ c, Fin (cell c).numFacets) = ⟨K, f⟩) →
    μHE[d - 1] (intGeom e₁ ∩ intGeom e₂) = 0
  /-- Distinct boundary mortars touching the same `(K, f)` are `μHE[d - 1]`-a.e. disjoint. -/
  bdryGeom_ae_disjoint_on : ∀ (K : Cell) (f : Fin (cell K).numFacets) (e₁ e₂ : BdryMortar),
    e₁ ≠ e₂ →
    (⟨bdryCell e₁, bdryFacet e₁⟩ : Σ c, Fin (cell c).numFacets) = ⟨K, f⟩ →
    (⟨bdryCell e₂, bdryFacet e₂⟩ : Σ c, Fin (cell c).numFacets) = ⟨K, f⟩ →
    μHE[d - 1] (bdryGeom e₁ ∩ bdryGeom e₂) = 0
  /-- Interior and boundary mortars touching the same `(K, f)` are `μHE[d - 1]`-a.e. disjoint. -/
  int_bdry_ae_disjoint_on : ∀ (K : Cell) (f : Fin (cell K).numFacets)
    (e₁ : IntMortar) (e₂ : BdryMortar),
    ((⟨intLeftCell e₁, intLeftFacet e₁⟩ : Σ c, Fin (cell c).numFacets) = ⟨K, f⟩ ∨
      (⟨intRightCell e₁, intRightFacet e₁⟩ : Σ c, Fin (cell c).numFacets) = ⟨K, f⟩) →
    (⟨bdryCell e₂, bdryFacet e₂⟩ : Σ c, Fin (cell c).numFacets) = ⟨K, f⟩ →
    μHE[d - 1] (intGeom e₁ ∩ bdryGeom e₂) = 0

namespace MortarMesh

/-! ### 2. Split-Sided Facet Partitions and Regroupings -/

section FacetPartition

variable {d : ℕ} {Cell IntMortar BdryMortar : Type*}
  (M : MortarMesh d Cell IntMortar BdryMortar)

/-- The finite set of interior mortars lying on facet `(K, f)`. -/
def facetIntMortars [Fintype IntMortar] (K : Cell) (f : Fin (M.cell K).numFacets) :
    Finset IntMortar := by
  classical
  exact Finset.univ.filter fun e ↦
    (⟨M.intLeftCell e, M.intLeftFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩ ∨
      (⟨M.intRightCell e, M.intRightFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩

theorem facetIntMortars_def [Fintype IntMortar] (K : Cell) (f : Fin (M.cell K).numFacets) :
    M.facetIntMortars K f = by
      classical
      exact Finset.univ.filter fun e ↦
        (⟨M.intLeftCell e, M.intLeftFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩ ∨
          (⟨M.intRightCell e, M.intRightFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩ := rfl
@[simp, grind =] theorem mem_facetIntMortars_iff [Fintype IntMortar] {K : Cell}
    {f : Fin (M.cell K).numFacets} {e : IntMortar} :
    e ∈ M.facetIntMortars K f ↔
      (⟨M.intLeftCell e, M.intLeftFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩ ∨
        (⟨M.intRightCell e, M.intRightFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩ := by
  classical simp [facetIntMortars]
theorem mem_facetIntMortars_left [Fintype IntMortar] (e : IntMortar) :
    e ∈ M.facetIntMortars (M.intLeftCell e) (M.intLeftFacet e) :=
  (M.mem_facetIntMortars_iff).2 (Or.inl rfl)
theorem mem_facetIntMortars_right [Fintype IntMortar] (e : IntMortar) :
    e ∈ M.facetIntMortars (M.intRightCell e) (M.intRightFacet e) :=
  (M.mem_facetIntMortars_iff).2 (Or.inr rfl)

/-- The finite set of boundary mortars lying on facet `(K, f)`. -/
def facetBdryMortars [Fintype BdryMortar] (K : Cell) (f : Fin (M.cell K).numFacets) :
    Finset BdryMortar := by
  classical
  exact Finset.univ.filter fun e ↦
    (⟨M.bdryCell e, M.bdryFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩
theorem facetBdryMortars_def [Fintype BdryMortar] (K : Cell) (f : Fin (M.cell K).numFacets) :
    M.facetBdryMortars K f = by
      classical
      exact Finset.univ.filter fun e ↦
        (⟨M.bdryCell e, M.bdryFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩ := rfl

@[simp, grind =] theorem mem_facetBdryMortars_iff [Fintype BdryMortar] {K : Cell}
    {f : Fin (M.cell K).numFacets} {e : BdryMortar} :
    e ∈ M.facetBdryMortars K f ↔
      (⟨M.bdryCell e, M.bdryFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩ := by
  classical simp [facetBdryMortars]

theorem mem_facetBdryMortars_self [Fintype BdryMortar] (e : BdryMortar) :
    e ∈ M.facetBdryMortars (M.bdryCell e) (M.bdryFacet e) := (M.mem_facetBdryMortars_iff).2 rfl
theorem intGeom_subset_of_mem_facetIntMortars [Fintype IntMortar] {K : Cell}
    {f : Fin (M.cell K).numFacets} {e : IntMortar} (he : e ∈ M.facetIntMortars K f) :
    M.intGeom e ⊆ (M.cell K).facet f := by
  rcases (M.mem_facetIntMortars_iff).1 he with hL | hR
  · obtain ⟨hK, hf⟩ := Sigma.ext_iff.1 hL
    have heq : (M.cell (M.intLeftCell e)).facet (M.intLeftFacet e) = (M.cell K).facet f := by
      cases hK; cases hf; rfl
    exact heq ▸ M.intGeom_subset_left e
  · obtain ⟨hK, hf⟩ := Sigma.ext_iff.1 hR
    have heq : (M.cell (M.intRightCell e)).facet (M.intRightFacet e) = (M.cell K).facet f := by
      cases hK; cases hf; rfl
    exact heq ▸ M.intGeom_subset_right e
theorem bdryGeom_subset_of_mem_facetBdryMortars [Fintype BdryMortar] {K : Cell}
    {f : Fin (M.cell K).numFacets} {e : BdryMortar} (he : e ∈ M.facetBdryMortars K f) :
    M.bdryGeom e ⊆ (M.cell K).facet f := by
  obtain ⟨hK, hf⟩ := Sigma.ext_iff.1 ((M.mem_facetBdryMortars_iff).1 he)
  have heq : (M.cell (M.bdryCell e)).facet (M.bdryFacet e) = (M.cell K).facet f := by
    cases hK; cases hf; rfl
  exact heq ▸ M.bdryGeom_subset e

private lemma setIntegral_biUnion_finset_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (t : Finset ι) {s : ι → Set X}
    (hs : ∀ i ∈ t, MeasurableSet (s i)) (hd : Set.Pairwise (↑t) (Function.onFun (AEDisjoint μ) s))
    {φ : X → ℝ} (hφ : ∀ i ∈ t, IntegrableOn φ (s i) μ) :
    ∫ x in ⋃ i ∈ t, s i, φ x ∂μ = ∑ i ∈ t, ∫ x in s i, φ x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp only [Finset.coe_insert, Set.pairwise_insert, Finset.mem_coe, Finset.set_biUnion_insert,
      Finset.forall_mem_insert] at hs hd hφ ⊢
    have hae : AEDisjoint μ (s a) (⋃ i ∈ t, s i) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).2 fun i hi ↦
        (hd.2 i hi (ne_of_mem_of_not_mem hi hat).symm).1
    rw [setIntegral_union₀ hae (Finset.measurableSet_biUnion t hs.2).nullMeasurableSet hφ.1
      (integrableOn_finset_iUnion.2 hφ.2), Finset.sum_insert hat, ih hs.2 hd.1 hφ.2]

/-- **Facet integral decomposition into split-sided mortars**: on each facet `(K, f)`, the
`μHE[d - 1]` integral over `(M.cell K).facet f` equals the sum of integrals over the interior and
boundary mortars covering `(K, f)`. -/
theorem facet_integral_eq_sum_mortars [Fintype IntMortar] [Fintype BdryMortar]
    (K : Cell) (f : Fin (M.cell K).numFacets) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IntegrableOn φ ((M.cell K).facet f) μHE[d - 1]) :
    ∫ x in (M.cell K).facet f, φ x ∂μHE[d - 1] =
      ∑ e ∈ M.facetIntMortars K f, ∫ x in M.intGeom e, φ x ∂μHE[d - 1] +
        ∑ e ∈ M.facetBdryMortars K f, ∫ x in M.bdryGeom e, φ x ∂μHE[d - 1] := by
  let I := M.facetIntMortars K f; let B := M.facetBdryMortars K f
  let U_I : Set (EuclideanSpace ℝ (Fin d)) := ⋃ e ∈ I, M.intGeom e
  let U_B : Set (EuclideanSpace ℝ (Fin d)) := ⋃ e ∈ B, M.bdryGeom e
  have hsub_I : U_I ⊆ (M.cell K).facet f :=
    Set.iUnion₂_subset fun _ he ↦ M.intGeom_subset_of_mem_facetIntMortars he
  have hsub_B : U_B ⊆ (M.cell K).facet f :=
    Set.iUnion₂_subset fun _ he ↦ M.bdryGeom_subset_of_mem_facetBdryMortars he
  have hnull : μHE[d - 1] ((M.cell K).facet f \ (U_I ∪ U_B)) = 0 := by
    have heqI : (⋃ (e : IntMortar) (_ : (⟨M.intLeftCell e, M.intLeftFacet e⟩ :
        Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩ ∨
        (⟨M.intRightCell e, M.intRightFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩),
        M.intGeom e) = U_I := by ext x; simp [U_I, I]
    have heqB : (⋃ (e : BdryMortar) (_ : (⟨M.bdryCell e, M.bdryFacet e⟩ :
        Σ c, Fin (M.cell c).numFacets) = ⟨K, f⟩), M.bdryGeom e) = U_B := by ext x; simp [U_B, B]
    simpa only [heqI, heqB] using M.facet_ae_covered K f
  have hcover := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    ((M.cell K).measurableSet_facet f).nullMeasurableSet (Set.union_subset hsub_I hsub_B)
    ((measure_eq_zero_iff_ae_notMem.1 hnull).mono fun _ hx hxs ↦ absurd hxs hx) (f := φ)
  have hdisj : AEDisjoint μHE[d - 1] U_I U_B := by
    rw [AEDisjoint, Set.iUnion₂_inter]
    refine (measure_biUnion_null_iff I.countable_toSet).2 fun e₁ he₁ ↦ ?_
    rw [Set.inter_iUnion₂]
    exact (measure_biUnion_null_iff B.countable_toSet).2 fun e₂ he₂ ↦
      M.int_bdry_ae_disjoint_on K f e₁ e₂ ((M.mem_facetIntMortars_iff).1 he₁)
        ((M.mem_facetBdryMortars_iff).1 he₂)
  rw [hcover, setIntegral_union₀ hdisj
    (Finset.measurableSet_biUnion B fun e _ ↦ M.bdryGeom_measurable e).nullMeasurableSet
    (hφ.mono_set hsub_I) (hφ.mono_set hsub_B)]
  rw [setIntegral_biUnion_finset_ae I (fun e _ ↦ M.intGeom_measurable e)
      (fun e₁ he₁ e₂ he₂ hne ↦ M.intGeom_ae_disjoint_on K f e₁ e₂ hne
        ((M.mem_facetIntMortars_iff).1 he₁) ((M.mem_facetIntMortars_iff).1 he₂))
      (fun _ he ↦ hφ.mono_set (M.intGeom_subset_of_mem_facetIntMortars he)),
    setIntegral_biUnion_finset_ae B (fun e _ ↦ M.bdryGeom_measurable e)
      (fun e₁ he₁ e₂ he₂ hne ↦ M.bdryGeom_ae_disjoint_on K f e₁ e₂ hne
        ((M.mem_facetBdryMortars_iff).1 he₁) ((M.mem_facetBdryMortars_iff).1 he₂))
      (fun _ he ↦ hφ.mono_set (M.bdryGeom_subset_of_mem_facetBdryMortars he))]

/-- **Exact finite-sum regrouping from cell facets to interior and boundary mortars**. -/
theorem sum_cell_facet_eq_int_add_bdry [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (gInt : ∀ (K : Cell), Fin (M.cell K).numFacets → IntMortar → ℝ)
    (gBdry : ∀ (K : Cell), Fin (M.cell K).numFacets → BdryMortar → ℝ) :
    ∑ K : Cell, ∑ f : Fin (M.cell K).numFacets,
        (∑ e ∈ M.facetIntMortars K f, gInt K f e +
          ∑ e ∈ M.facetBdryMortars K f, gBdry K f e) =
      ∑ e : IntMortar,
          (gInt (M.intLeftCell e) (M.intLeftFacet e) e +
            gInt (M.intRightCell e) (M.intRightFacet e) e) +
        ∑ e : BdryMortar, gBdry (M.bdryCell e) (M.bdryFacet e) e := by
  classical
  simp only [Finset.sum_add_distrib]
  congr 1
  · let FInt : (Σ K : Cell, Fin (M.cell K).numFacets) → IntMortar → ℝ :=
      fun p e ↦ if ((⟨M.intLeftCell e, M.intLeftFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = p ∨
        (⟨M.intRightCell e, M.intRightFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = p)
        then gInt p.1 p.2 e else 0
    have hrew : ∀ K f, ∑ e ∈ M.facetIntMortars K f, gInt K f e =
        ∑ e : IntMortar, FInt ⟨K, f⟩ e := fun K f ↦ by
      simp [facetIntMortars, Finset.sum_filter, FInt]
    simp_rw [hrew]
    rw [← Fintype.sum_sigma' (fun K f ↦ ∑ e : IntMortar, FInt ⟨K, f⟩ e), Finset.sum_comm,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _
    let pL : Σ K : Cell, Fin (M.cell K).numFacets := ⟨M.intLeftCell e, M.intLeftFacet e⟩
    let pR : Σ K : Cell, Fin (M.cell K).numFacets := ⟨M.intRightCell e, M.intRightFacet e⟩
    have hsplit : ∑ p : (Σ K : Cell, Fin (M.cell K).numFacets), FInt p e =
        FInt pL e + FInt pR e :=
      Finset.sum_eq_add pL pR (fun h ↦ M.int_cells_ne e (congrArg Sigma.fst h))
        (fun p _ ⟨hpL, hpR⟩ ↦ ite_eq_right_iff.2 fun h ↦ absurd h (not_or.2 ⟨hpL.symm, hpR.symm⟩))
        (fun hp ↦ absurd (Finset.mem_univ _) hp) (fun hp ↦ absurd (Finset.mem_univ _) hp)
    rw [hsplit]; simp [FInt, pL, pR]
  · let FBdry : (Σ K : Cell, Fin (M.cell K).numFacets) → BdryMortar → ℝ :=
      fun p e ↦ if (⟨M.bdryCell e, M.bdryFacet e⟩ : Σ c, Fin (M.cell c).numFacets) = p
        then gBdry p.1 p.2 e else 0
    have hrew : ∀ K f, ∑ e ∈ M.facetBdryMortars K f, gBdry K f e =
        ∑ e : BdryMortar, FBdry ⟨K, f⟩ e := fun K f ↦ by
      simp [facetBdryMortars, Finset.sum_filter, FBdry]
    simp_rw [hrew]
    rw [← Fintype.sum_sigma' (fun K f ↦ ∑ e : BdryMortar, FBdry ⟨K, f⟩ e), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    let pB : Σ K : Cell, Fin (M.cell K).numFacets := ⟨M.bdryCell e, M.bdryFacet e⟩
    rw [Finset.sum_eq_single pB (fun p _ hpB ↦ by simp [FBdry, Ne.symm hpB, pB])
      (fun hp ↦ absurd (Finset.mem_univ _) hp)]
    simp [FBdry, pB]

/-- **Skeleton integral regrouping**: summing cell-facet boundary integrals over all cells and
facets regroups into two-sided interior mortar integrals plus boundary mortar integrals. -/
theorem sum_cell_facet_integral_eq_int_add_bdry [Fintype Cell] [Fintype IntMortar]
    [Fintype BdryMortar]
    (φ : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ K f, IntegrableOn (φ K f) ((M.cell K).facet f) μHE[d - 1]) :
    ∑ K : Cell, ∑ f : Fin (M.cell K).numFacets,
        ∫ x in (M.cell K).facet f, φ K f x ∂μHE[d - 1] =
      ∑ e : IntMortar,
          (∫ x in M.intGeom e, φ (M.intLeftCell e) (M.intLeftFacet e) x ∂μHE[d - 1] +
            ∫ x in M.intGeom e, φ (M.intRightCell e) (M.intRightFacet e) x ∂μHE[d - 1]) +
        ∑ e : BdryMortar,
          ∫ x in M.bdryGeom e, φ (M.bdryCell e) (M.bdryFacet e) x ∂μHE[d - 1] := by
  simp_rw [fun K f ↦ M.facet_integral_eq_sum_mortars K f (hφ K f)]
  exact M.sum_cell_facet_eq_int_add_bdry
    (fun K f e ↦ ∫ x in M.intGeom e, φ K f x ∂μHE[d - 1])
    (fun K f e ↦ ∫ x in M.bdryGeom e, φ K f x ∂μHE[d - 1])

end FacetPartition

/-! ### 3. Mortar Trace Spaces, `L²` Definiteness, and Exact Restriction -/

section TraceSpaces

variable {d : ℕ} {Cell IntMortar BdryMortar : Type*}
  (M : MortarMesh d Cell IntMortar BdryMortar)

/-- Trace polynomial degree `p_e` on a mortar `e`. -/
def mortarDeg : IntMortar ⊕ BdryMortar → ℕ
  | Sum.inl e => max (M.cellDeg (M.intLeftCell e)) (M.cellDeg (M.intRightCell e))
  | Sum.inr e => M.cellDeg (M.bdryCell e)
@[simp] theorem mortarDeg_inl (e : IntMortar) :
    M.mortarDeg (Sum.inl e) = max (M.cellDeg (M.intLeftCell e)) (M.cellDeg (M.intRightCell e)) :=
  rfl
@[simp] theorem mortarDeg_inr (e : BdryMortar) :
    M.mortarDeg (Sum.inr e) = M.cellDeg (M.bdryCell e) := rfl
theorem cellDeg_left_le_mortarDeg (e : IntMortar) :
    M.cellDeg (M.intLeftCell e) ≤ M.mortarDeg (Sum.inl e) := le_max_left _ _
theorem cellDeg_right_le_mortarDeg (e : IntMortar) :
    M.cellDeg (M.intRightCell e) ≤ M.mortarDeg (Sum.inl e) := le_max_right _ _
theorem cellDeg_bdry_le_mortarDeg (e : BdryMortar) :
    M.cellDeg (M.bdryCell e) ≤ M.mortarDeg (Sum.inr e) := le_rfl

/-- Geometric subset in `ℝ^d` of a mortar `e : IntMortar ⊕ BdryMortar`. -/
def mortarGeom : IntMortar ⊕ BdryMortar → Set (EuclideanSpace ℝ (Fin d))
  | Sum.inl e => M.intGeom e | Sum.inr e => M.bdryGeom e
@[simp] theorem mortarGeom_inl (e : IntMortar) : M.mortarGeom (Sum.inl e) = M.intGeom e := rfl
@[simp] theorem mortarGeom_inr (e : BdryMortar) : M.mortarGeom (Sum.inr e) = M.bdryGeom e := rfl

/-- Canonical adjacent cell of a mortar. -/
def mortarCell : IntMortar ⊕ BdryMortar → Cell
  | Sum.inl e => M.intLeftCell e | Sum.inr e => M.bdryCell e
/-- Canonical adjacent facet index of a mortar. -/
def mortarFacet : ∀ e : IntMortar ⊕ BdryMortar, Fin (M.cell (M.mortarCell e)).numFacets
  | Sum.inl e => M.intLeftFacet e | Sum.inr e => M.bdryFacet e
/-- Canonical unit outward normal of a mortar relative to `mortarCell`. -/
def mortarNormal (e : IntMortar ⊕ BdryMortar) : EuclideanSpace ℝ (Fin d) :=
  (M.cell (M.mortarCell e)).normal (M.mortarFacet e)
/-- Canonical half-space affine offset of a mortar relative to `mortarCell`. -/
def mortarOffset (e : IntMortar ⊕ BdryMortar) : ℝ :=
  (M.cell (M.mortarCell e)).offset (M.mortarFacet e)

theorem mortarGeom_subset : ∀ e : IntMortar ⊕ BdryMortar,
    M.mortarGeom e ⊆ (M.cell (M.mortarCell e)).facet (M.mortarFacet e)
  | Sum.inl e => M.intGeom_subset_left e | Sum.inr e => M.bdryGeom_subset e
theorem mortarGeom_measurable : ∀ e : IntMortar ⊕ BdryMortar, MeasurableSet (M.mortarGeom e)
  | Sum.inl e => M.intGeom_measurable e | Sum.inr e => M.bdryGeom_measurable e
theorem mortarGeom_nondeg : ∀ e : IntMortar ⊕ BdryMortar,
    ∃ (p₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧
      ∀ y ∈ (ℝ ∙ M.mortarNormal e)ᗮ, ‖y‖ < r → p₀ + y ∈ M.mortarGeom e
  | Sum.inl e => M.intGeom_nondeg e | Sum.inr e => M.bdryGeom_nondeg e
theorem mortarGeom_nonempty (e : IntMortar ⊕ BdryMortar) : (M.mortarGeom e).Nonempty := by
  obtain ⟨p₀, r, hr, hball⟩ := M.mortarGeom_nondeg e
  exact ⟨p₀, by simpa using hball 0 (Submodule.zero_mem _) (by simpa using hr)⟩
theorem mortarGeom_measure_lt_top (e : IntMortar ⊕ BdryMortar) :
    μHE[d - 1] (M.mortarGeom e) < ⊤ :=
  (measure_mono (M.mortarGeom_subset e)).trans_lt
    ((M.cell (M.mortarCell e)).facet_measure_lt_top (M.mortarFacet e))

private lemma mortar_hyperplane_data (e : IntMortar ⊕ BdryMortar) :
    ∃ (y₀ : (ℝ ∙ M.mortarNormal e)ᗮ) (r : ℝ), 0 < r ∧
      Metric.ball y₀ r ⊆
        (fun y : (ℝ ∙ M.mortarNormal e)ᗮ ↦
          M.mortarOffset e • M.mortarNormal e + (y : EuclideanSpace ℝ (Fin d))) ⁻¹'
          M.mortarGeom e := by
  obtain ⟨p₀, r, hr, hball⟩ := M.mortarGeom_nondeg e
  let ν := M.mortarNormal e; let c := M.mortarOffset e
  have hν : ‖ν‖ = 1 := (M.cell (M.mortarCell e)).unit_normal (M.mortarFacet e)
  have hp₀_mem : p₀ ∈ M.mortarGeom e := by
    simpa using hball 0 (Submodule.zero_mem _) (by simpa using hr)
  have hp₀_hyp : ⟪p₀, ν⟫ = c :=
    ((M.cell (M.mortarCell e)).facet_subset_hyperplane (M.mortarFacet e))
      (M.mortarGeom_subset e hp₀_mem)
  have hy₀_mem : p₀ - c • ν ∈ (ℝ ∙ ν)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν, hp₀_hyp]; ring
  let y₀ : (ℝ ∙ ν)ᗮ := ⟨p₀ - c • ν, hy₀_mem⟩
  refine ⟨y₀, r, hr, fun y hy ↦ ?_⟩
  have hadd : c • ν + (y : EuclideanSpace ℝ (Fin d)) =
      p₀ + ((y - y₀ : (ℝ ∙ ν)ᗮ) : EuclideanSpace ℝ (Fin d)) := by
    simp only [y₀, Submodule.coe_sub]; abel
  rw [Set.mem_preimage, hadd]
  exact hball _ (y - y₀).2 (by simpa [Metric.mem_ball, dist_eq_norm] using hy)

private lemma mortar_hausdorff_restrict_map (e : IntMortar ⊕ BdryMortar) :
    Measure.map (fun y : (ℝ ∙ M.mortarNormal e)ᗮ ↦
        M.mortarOffset e • M.mortarNormal e + (y : EuclideanSpace ℝ (Fin d)))
      (volume : Measure (ℝ ∙ M.mortarNormal e)ᗮ) =
      μHE[d - 1].restrict {x | ⟪x, M.mortarNormal e⟫ = M.mortarOffset e} := by
  have hm := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq
    ((M.cell (M.mortarCell e)).unit_normal (M.mortarFacet e)) (M.mortarOffset e)
  simp only [finrank_euclideanSpace_fin] at hm; exact hm.symm

/-- Every mortar geometry has strictly positive `(d - 1)`-dimensional Euclidean Hausdorff
measure. -/
theorem mortarGeom_measure_pos (e : IntMortar ⊕ BdryMortar) :
    0 < μHE[d - 1] (M.mortarGeom e) := by
  obtain ⟨y₀, r, hr, hB_sub⟩ := M.mortar_hyperplane_data e
  have hsub_hyp : M.mortarGeom e ⊆ {x | ⟪x, M.mortarNormal e⟫ = M.mortarOffset e} :=
    (M.mortarGeom_subset e).trans ((M.cell (M.mortarCell e)).facet_subset_hyperplane _)
  have hrestrict : μHE[d - 1] (M.mortarGeom e) =
      (μHE[d - 1].restrict {x | ⟪x, M.mortarNormal e⟫ = M.mortarOffset e}) (M.mortarGeom e) := by
    rw [Measure.restrict_apply (M.mortarGeom_measurable e), Set.inter_eq_left.mpr hsub_hyp]
  rw [hrestrict, ← M.mortar_hausdorff_restrict_map e, Measure.map_apply
    (TauCeti.isometry_smul_add_coe (M.mortarOffset e)).continuous.measurable
    (M.mortarGeom_measurable e)]
  exact lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨y₀, Metric.mem_ball_self hr⟩)
    (measure_mono hB_sub)

/-- Linear restriction of `PolyVec d deg m` onto any set `S ⊆ ℝ^d`. -/
def polyVecRestrictToSetLM {deg m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    PolyVec d deg m →ₗ[ℝ] (S → Fin m → ℝ) where
  toFun u x j := evalPolyVec u x.1 j
  map_add' u v := by ext x j; simp
  map_smul' c u := by ext x j; simp
@[simp] theorem polyVecRestrictToSetLM_apply {deg m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : PolyVec d deg m) (x : S) (j : Fin m) :
    polyVecRestrictToSetLM S u x j = evalPolyVec u x.1 j := rfl

/-- Polynomial trace space `TraceSpace M e m` on mortar `e`, defined as the image of
`PolyVec d (M.mortarDeg e) m` under restriction to `M.mortarGeom e`. -/
def TraceSpace (e : IntMortar ⊕ BdryMortar) (m : ℕ) :
    Submodule ℝ (M.mortarGeom e → Fin m → ℝ) :=
  LinearMap.range (polyVecRestrictToSetLM (d := d) (deg := M.mortarDeg e) (m := m) (M.mortarGeom e))
theorem traceSpace_def (e : IntMortar ⊕ BdryMortar) (m : ℕ) :
    M.TraceSpace e m = LinearMap.range
      (polyVecRestrictToSetLM (d := d) (deg := M.mortarDeg e) (m := m) (M.mortarGeom e)) := rfl
@[simp, grind =] theorem mem_traceSpace_iff {e : IntMortar ⊕ BdryMortar} {m : ℕ}
    {u : M.mortarGeom e → Fin m → ℝ} :
    u ∈ M.TraceSpace e m ↔
      ∃ p : PolyVec d (M.mortarDeg e) m, ∀ x : M.mortarGeom e, u x = evalPolyVec p x.1 := by
  rw [traceSpace_def, LinearMap.mem_range]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, fun x ↦ hp ▸ rfl⟩, ?_⟩
  exact fun ⟨p, hp⟩ ↦ ⟨p, by ext x j; exact (hp x).symm ▸ rfl⟩

/-- Every mortar trace space `M.TraceSpace e m` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalTraceSpace (e : IntMortar ⊕ BdryMortar) (m : ℕ) :
    FiniteDimensional ℝ (M.TraceSpace e m) := by
  have hfin : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ (M.mortarDeg e)) :=
    Module.finite_of_finrank_pos <| by
      rw [TauCeti.finrank_restrictTotalDegree]; exact Nat.choose_pos (Nat.le_add_left _ _)
  exact Module.Finite.range
    (polyVecRestrictToSetLM (d := d) (deg := M.mortarDeg e) (m := m) (M.mortarGeom e))

/-- Mortar `L²` inner product `⟨u, v⟩_e = ∫_{mortarGeom e} (u x) ⬝ᵥ (v x) dμHE[d - 1]`. -/
def mortarL2Inner {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    (u v : M.mortarGeom e → Fin m → ℝ) : ℝ :=
  ∫ x : M.mortarGeom e, (u x) ⬝ᵥ (v x) ∂(μHE[d - 1].comap Subtype.val)
theorem mortarL2Inner_def {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    (u v : M.mortarGeom e → Fin m → ℝ) :
    M.mortarL2Inner e u v =
      ∫ x : M.mortarGeom e, (u x) ⬝ᵥ (v x) ∂(μHE[d - 1].comap Subtype.val) := rfl

theorem mortarL2Inner_restrict {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    M.mortarL2Inner e (fun x ↦ f x.1) (fun x ↦ g x.1) =
      ∫ x in M.mortarGeom e, (f x) ⬝ᵥ (g x) ∂μHE[d - 1] :=
  integral_subtype_comap (M.mortarGeom_measurable e) fun x ↦ (f x) ⬝ᵥ (g x)
theorem mortarL2Inner_comm {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    (u v : M.mortarGeom e → Fin m → ℝ) : M.mortarL2Inner e u v = M.mortarL2Inner e v u := by
  simp only [mortarL2Inner_def]; congr 1; ext x; exact dotProduct_comm _ _
theorem mortarL2Inner_self_nonneg {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    (u : M.mortarGeom e → Fin m → ℝ) : 0 ≤ M.mortarL2Inner e u u :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
@[simp] theorem mortarL2Inner_zero_left {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    (v : M.mortarGeom e → Fin m → ℝ) : M.mortarL2Inner e 0 v = 0 := by simp [mortarL2Inner_def]
@[simp] theorem mortarL2Inner_zero_right {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    (u : M.mortarGeom e → Fin m → ℝ) : M.mortarL2Inner e u 0 = 0 := by simp [mortarL2Inner_def]
theorem mortarL2Inner_smul_left {m : ℕ} (e : IntMortar ⊕ BdryMortar) (c : ℝ)
    (u v : M.mortarGeom e → Fin m → ℝ) :
    M.mortarL2Inner e (c • u) v = c * M.mortarL2Inner e u v := by
  simp only [mortarL2Inner_def, Pi.smul_apply, smul_dotProduct, smul_eq_mul, integral_const_mul]

private lemma integrable_mortar_dotProduct {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    {u v : M.mortarGeom e → Fin m → ℝ}
    (hu : u ∈ M.TraceSpace e m) (hv : v ∈ M.TraceSpace e m) :
    Integrable (fun x : M.mortarGeom e ↦ (u x) ⬝ᵥ (v x)) (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pu, hpu⟩ := (M.mem_traceSpace_iff).1 hu
  obtain ⟨pv, hpv⟩ := (M.mem_traceSpace_iff).1 hv
  have heq : (fun x : M.mortarGeom e ↦ (u x) ⬝ᵥ (v x)) =
      (fun x ↦ (evalPolyVec pu x) ⬝ᵥ (evalPolyVec pv x)) ∘ Subtype.val := by
    ext x; simp [hpu x, hpv x]
  rw [heq, ← integrableOn_iff_comap_subtypeVal (M.mortarGeom_measurable e)]
  exact ((M.cell (M.mortarCell e)).integrableOn_facet_of_continuousOn
    (((contDiff_evalPolyVec (n := 0) pu).continuous.dotProduct
      (contDiff_evalPolyVec (n := 0) pv).continuous).continuousOn) (M.mortarFacet e)).mono_set
    (M.mortarGeom_subset e)

theorem mortarL2Inner_add_left {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    {u₁ u₂ v : M.mortarGeom e → Fin m → ℝ}
    (hu₁ : u₁ ∈ M.TraceSpace e m) (hu₂ : u₂ ∈ M.TraceSpace e m) (hv : v ∈ M.TraceSpace e m) :
    M.mortarL2Inner e (u₁ + u₂) v = M.mortarL2Inner e u₁ v + M.mortarL2Inner e u₂ v := by
  simp only [mortarL2Inner_def, Pi.add_apply, add_dotProduct]
  exact integral_add (M.integrable_mortar_dotProduct e hu₁ hv)
    (M.integrable_mortar_dotProduct e hu₂ hv)
theorem mortarL2Inner_sub_left {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    {u₁ u₂ v : M.mortarGeom e → Fin m → ℝ}
    (hu₁ : u₁ ∈ M.TraceSpace e m) (hu₂ : u₂ ∈ M.TraceSpace e m) (hv : v ∈ M.TraceSpace e m) :
    M.mortarL2Inner e (u₁ - u₂) v = M.mortarL2Inner e u₁ v - M.mortarL2Inner e u₂ v := by
  simp only [mortarL2Inner_def, Pi.sub_apply, sub_dotProduct]
  exact integral_sub (M.integrable_mortar_dotProduct e hu₁ hv)
    (M.integrable_mortar_dotProduct e hu₂ hv)

/-- **Definiteness of the mortar `L²` inner product on `TraceSpace`**:
for `u : M.TraceSpace e m`, `M.mortarL2Inner e u.1 u.1 = 0 ↔ u = 0`. -/
theorem mortarL2Inner_self_eq_zero_iff {m : ℕ} (e : IntMortar ⊕ BdryMortar)
    (u : M.TraceSpace e m) : M.mortarL2Inner e u.1 u.1 = 0 ↔ u = 0 := by
  constructor
  · intro hzero
    obtain ⟨p, hp⟩ := (M.mem_traceSpace_iff).1 u.2
    let ν := M.mortarNormal e; let c := M.mortarOffset e
    let ι : (ℝ ∙ ν)ᗮ → EuclideanSpace ℝ (Fin d) := fun y ↦ c • ν + (y : EuclideanSpace ℝ (Fin d))
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (evalPolyVec p x) ⬝ᵥ (evalPolyVec p x)
    have hφ_cont : Continuous φ := (contDiff_evalPolyVec (n := 0) p).continuous.dotProduct
      (contDiff_evalPolyVec (n := 0) p).continuous
    have hφ_nn : ∀ x, 0 ≤ φ x := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hν : ‖ν‖ = 1 := (M.cell (M.mortarCell e)).unit_normal (M.mortarFacet e)
    have hsub_hyp : M.mortarGeom e ⊆ {x | ⟪x, ν⟫ = c} :=
      (M.mortarGeom_subset e).trans ((M.cell (M.mortarCell e)).facet_subset_hyperplane _)
    have hrest : ∫ x in M.mortarGeom e, φ x ∂μHE[d - 1] = 0 := by
      have hfun : u.1 = fun x : M.mortarGeom e ↦ evalPolyVec p x.1 := funext fun x ↦ hp x
      rw [← M.mortarL2Inner_restrict e, ← hfun]; exact hzero
    have hind_int : ∫ y in ι ⁻¹' M.mortarGeom e, φ (ι y) = 0 := by
      have hset_eq : ∫ x in M.mortarGeom e, φ x ∂μHE[d - 1] =
          ∫ x in {x | ⟪x, ν⟫ = c}, (M.mortarGeom e).indicator φ x ∂μHE[d - 1] := by
        rw [setIntegral_indicator (M.mortarGeom_measurable e),
          Set.inter_eq_right.mpr hsub_hyp]
      have hset := TauCeti.setIntegral_setOf_inner_eq hν c ((M.mortarGeom e).indicator φ)
      simp only [finrank_euclideanSpace_fin] at hset
      have hind_eq : ∫ y : (ℝ ∙ ν)ᗮ, (M.mortarGeom e).indicator φ (ι y) =
          ∫ y in ι ⁻¹' M.mortarGeom e, φ (ι y) := by
        rw [← integral_indicator ((TauCeti.isometry_smul_add_coe c).continuous.measurable
          (M.mortarGeom_measurable e))]
        congr 1
      exact hind_eq.symm.trans (hset.symm.trans (hset_eq.symm.trans hrest))
    have hpre_int : IntegrableOn (fun y ↦ φ (ι y)) (ι ⁻¹' M.mortarGeom e) volume := by
      have hemb := (TauCeti.isometry_smul_add_coe (ν := ν) c).isClosedEmbedding.measurableEmbedding
      change IntegrableOn (φ ∘ ι) (ι ⁻¹' M.mortarGeom e) volume
      rw [← hemb.integrableOn_map_iff, IntegrableOn]
      dsimp only [ν, c]
      rw [M.mortar_hausdorff_restrict_map e, Measure.restrict_restrict (M.mortarGeom_measurable e),
        Set.inter_eq_left.mpr hsub_hyp]
      exact ((M.cell (M.mortarCell e)).integrableOn_facet_of_continuousOn hφ_cont.continuousOn
        (M.mortarFacet e)).mono_set (M.mortarGeom_subset e)
    obtain ⟨y₀, r, hr, hB_sub⟩ := M.mortar_hyperplane_data e
    have hB_zero : ∫ y in Metric.ball y₀ r, φ (ι y) = 0 := by
      have h1 : 0 ≤ ∫ y in Metric.ball y₀ r, φ (ι y) :=
        setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦ hφ_nn (ι y)
      have h2 := setIntegral_mono_set hpre_int (Filter.Eventually.of_forall fun y ↦ hφ_nn (ι y))
        hB_sub.eventuallySubset
      linarith
    have hvanish_B := eq_zero_on_isOpen_of_setIntegral_eq_zero Metric.isOpen_ball
      (hφ_cont.comp (TauCeti.isometry_smul_add_coe c).continuous) (fun y ↦ hφ_nn (ι y))
      (hpre_int.mono_set hB_sub) hB_zero
    apply Subtype.ext; ext x j
    have hy_mem : x.1 - c • ν ∈ (ℝ ∙ ν)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν, hsub_hyp x.2]; ring
    have hι_ana : AnalyticOnNhd ℝ (fun z : (ℝ ∙ ν)ᗮ ↦ polyEval (p j).1 (ι z)) Set.univ :=
      (analyticOnNhd_polyEval (p j).1).comp
        (analyticOnNhd_const.add ((Submodule.subtypeL (ℝ ∙ ν)ᗮ).analyticOnNhd Set.univ))
        fun _ _ ↦ trivial
    have hev : (fun z : (ℝ ∙ ν)ᗮ ↦ polyEval (p j).1 (ι z)) =ᶠ[𝓝 y₀] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
      exact congrFun (by simpa [φ] using hvanish_B z hz) j
    have hall := hι_ana.eq_of_eventuallyEq analyticOnNhd_const hev
    have hy_val : evalPolyVec p x.1 j = 0 := by
      change polyEval (p j).1 x.1 = 0
      rw [show x.1 = ι ⟨x.1 - c • ν, hy_mem⟩ by simp [ι]]
      exact congrFun hall ⟨x.1 - c • ν, hy_mem⟩
    rw [hp x, hy_val]; rfl
  · rintro rfl; simp

/-- Exact restriction linear map from a cell's polynomial space `PolyVec d (M.cellDeg K) m` into
the mortar trace space `M.TraceSpace e m` whenever `M.cellDeg K ≤ M.mortarDeg e`. -/
def restrictToMortarLM (K : Cell) (e : IntMortar ⊕ BdryMortar)
    (hdeg : M.cellDeg K ≤ M.mortarDeg e) (m : ℕ) :
    PolyVec d (M.cellDeg K) m →ₗ[ℝ] M.TraceSpace e m where
  toFun u := ⟨fun x ↦ evalPolyVec u x.1, (M.mem_traceSpace_iff).2
    ⟨fun j ↦ Submodule.inclusion (MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ hdeg) (u j),
      fun _ ↦ rfl⟩⟩
  map_add' u v := Subtype.ext <| by ext x j; simp
  map_smul' c u := Subtype.ext <| by ext x j; simp
@[simp] theorem restrictToMortarLM_apply (K : Cell) (e : IntMortar ⊕ BdryMortar)
    (hdeg : M.cellDeg K ≤ M.mortarDeg e) {m : ℕ} (u : PolyVec d (M.cellDeg K) m)
    (x : M.mortarGeom e) : (M.restrictToMortarLM K e hdeg m u).1 x = evalPolyVec u x.1 := rfl
/-- **Exact $L^2$-projection identity on split-sided mortars**: because `p_e ≥ p_K`, the
$L^2$-projection of a cell polynomial `u : PolyVec d (M.cellDeg K) m` onto `M.TraceSpace e m`
equals its exact restriction `M.restrictToMortarLM K e hdeg m u`. -/
theorem eq_restrictToMortarLM_of_mortarL2Inner_eq (K : Cell) (e : IntMortar ⊕ BdryMortar)
    (hdeg : M.cellDeg K ≤ M.mortarDeg e) {m : ℕ} {u : PolyVec d (M.cellDeg K) m}
    {w : M.TraceSpace e m}
    (hproj : ∀ μ : M.TraceSpace e m,
      M.mortarL2Inner e w.1 μ.1 = M.mortarL2Inner e (fun x ↦ evalPolyVec u x.1) μ.1) :
    w = M.restrictToMortarLM K e hdeg m u := by
  let r := M.restrictToMortarLM K e hdeg m u
  have hr_eq : r.1 = fun x ↦ evalPolyVec u x.1 := rfl
  have hdiff : M.mortarL2Inner e (w - r).1 (w - r).1 = 0 := by
    change M.mortarL2Inner e (w.1 - r.1) (w - r).1 = 0
    rw [M.mortarL2Inner_sub_left e w.2 r.2 (w - r).2, hproj (w - r), hr_eq, sub_self]
  exact sub_eq_zero.1 ((M.mortarL2Inner_self_eq_zero_iff e (w - r)).1 hdiff)
end TraceSpaces

/-! ### 4. Boundary Path-Connectivity and Constant Propagation -/

section Connectivity

variable {d : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- Reachability of a boundary mortar in `S : Set BdryMortar` from a cell `K` via a finite chain
of interior mortars. -/
inductive ReachesBdry (M : MortarMesh d Cell IntMortar BdryMortar) (S : Set BdryMortar) :
    Cell → Prop where
  /-- Direct reachability from a boundary mortar `e ∈ S` on `M.bdryCell e`. -/
  | bdry (e : BdryMortar) (he : e ∈ S) : ReachesBdry M S (M.bdryCell e)
  /-- Step from the right cell of an interior mortar to its left cell. -/
  | step_left (e : IntMortar) (h : ReachesBdry M S (M.intRightCell e)) :
      ReachesBdry M S (M.intLeftCell e)
  /-- Step from the left cell of an interior mortar to its right cell. -/
  | step_right (e : IntMortar) (h : ReachesBdry M S (M.intLeftCell e)) :
      ReachesBdry M S (M.intRightCell e)

/-- A mortar mesh is connected to a boundary set `S : Set BdryMortar` when every cell reaches
some boundary mortar in `S` via a finite path of interior mortars. -/
def IsConnectedToBdry (M : MortarMesh d Cell IntMortar BdryMortar) (S : Set BdryMortar) : Prop :=
  ∀ K : Cell, ReachesBdry M S K
theorem isConnectedToBdry_def (M : MortarMesh d Cell IntMortar BdryMortar) (S : Set BdryMortar) :
    M.IsConnectedToBdry S = ∀ K : Cell, ReachesBdry M S K := rfl
@[simp, grind =] theorem isConnectedToBdry_iff (M : MortarMesh d Cell IntMortar BdryMortar)
    (S : Set BdryMortar) : M.IsConnectedToBdry S ↔ ∀ K : Cell, ReachesBdry M S K := Iff.rfl

/-- **Boundary-to-interior constant propagation**: if a cell-indexed value agrees with `c₀` on
`S` and is continuous across every interior mortar, then it equals `c₀` on every cell. -/
theorem IsConnectedToBdry.propagate_const {M : MortarMesh d Cell IntMortar BdryMortar}
    {S : Set BdryMortar} (hconn : M.IsConnectedToBdry S) {α : Type*} (f : Cell → α) (c₀ : α)
    (hbdry : ∀ e ∈ S, f (M.bdryCell e) = c₀)
    (hint : ∀ e : IntMortar, f (M.intLeftCell e) = f (M.intRightCell e)) (K : Cell) :
    f K = c₀ := by
  induction hconn K with
  | bdry e he => exact hbdry e he
  | step_left e _ ih => exact (hint e).trans ih
  | step_right e _ ih => exact (hint e).symm.trans ih

/-- **Function-trace constant propagation**: if a cellwise-constant function `u : Cell → ℝ^d → α`
equals `c₀` on every `bdryGeom e` (`e ∈ S`) and matches across every `intGeom e`, then
`u K x = c₀` for all `K` and `x`. -/
theorem IsConnectedToBdry.propagate_const_fun {M : MortarMesh d Cell IntMortar BdryMortar}
    {S : Set BdryMortar} (hconn : M.IsConnectedToBdry S) {α : Type*}
    (u : Cell → EuclideanSpace ℝ (Fin d) → α) (c₀ : α) (hconst : ∀ K x y, u K x = u K y)
    (hbdry : ∀ e ∈ S, ∀ x ∈ M.bdryGeom e, u (M.bdryCell e) x = c₀)
    (hint : ∀ e : IntMortar, ∀ x ∈ M.intGeom e, u (M.intLeftCell e) x = u (M.intRightCell e) x)
    (K : Cell) (x : EuclideanSpace ℝ (Fin d)) : u K x = c₀ := by
  have hcell : u K 0 = c₀ := by
    refine hconn.propagate_const (fun c ↦ u c 0) c₀ (fun e he ↦ ?_) (fun e ↦ ?_) K
    · obtain ⟨p₀, hp₀⟩ := M.mortarGeom_nonempty (Sum.inr e)
      rw [hconst (M.bdryCell e) 0 p₀]; exact hbdry e he p₀ hp₀
    · obtain ⟨p₀, hp₀⟩ := M.mortarGeom_nonempty (Sum.inl e)
      rw [hconst (M.intLeftCell e) 0 p₀, hconst (M.intRightCell e) 0 p₀]; exact hint e p₀ hp₀
  exact (hconst K x 0).trans hcell
end Connectivity
end MortarMesh

/-! ### 5. Concrete 2D Non-Vacuity Witnesses -/

section Witnesses
/-- Unit right triangle `(0, 0), (1, 0), (0, 1)` realized as a genuine `PolyhedralCell 2`. -/
def unitTriangleCell : PolyhedralCell 2 :=
  PolyhedralCell.planarTriangle
    (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) (by
      simp only [PolyhedralCell.triangleDet2D_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; norm_num)

private lemma seg2d_nondeg (k : Fin 2) (val lo hi : ℝ) (h : lo < hi) :
    ∃ (p₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧
      ∀ y ∈ (ℝ ∙ (if k = 0 then EuclideanSpace.single (0 : Fin 2) 1
        else EuclideanSpace.single (1 : Fin 2) 1))ᗮ,
        ‖y‖ < r → p₀ + y ∈ {x : EuclideanSpace ℝ (Fin 2) |
          x k = val ∧ lo ≤ x (1 - k) ∧ x (1 - k) ≤ hi} := by
  fin_cases k
  · refine ⟨WithLp.toLp 2 ![val, (lo + hi) / 2], (hi - lo) / 2, by linarith, fun y hy hyn ↦ ?_⟩
    have hi0 : ⟪y, EuclideanSpace.single (0 : Fin 2) 1⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 (by simpa using hy)
    rw [EuclideanSpace.inner_single_right] at hi0
    have hy0 : y 0 = 0 := by simpa using hi0
    have hy1_b := abs_lt.1 ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (1 : Fin 2)
      : |y 1| ≤ ‖y‖).trans_lt hyn)
    exact ⟨by simp [hy0], by change lo ≤ (lo + hi) / 2 + y 1; linarith,
      by change (lo + hi) / 2 + y 1 ≤ hi; linarith⟩
  · refine ⟨WithLp.toLp 2 ![(lo + hi) / 2, val], (hi - lo) / 2, by linarith, fun y hy hyn ↦ ?_⟩
    have hi1 : ⟪y, EuclideanSpace.single (1 : Fin 2) 1⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 (by simpa using hy)
    rw [EuclideanSpace.inner_single_right] at hi1
    have hy1 : y 1 = 0 := by simpa using hi1
    have hy0_b := abs_lt.1 ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (0 : Fin 2)
      : |y 0| ≤ ‖y‖).trans_lt hyn)
    exact ⟨by simp [hy1], by change lo ≤ (lo + hi) / 2 + y 0; linarith,
      by change (lo + hi) / 2 + y 0 ≤ hi; linarith⟩

private lemma seg2d_nondeg_neg (k : Fin 2) (val lo hi : ℝ) (h : lo < hi) :
    ∃ (p₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧
      ∀ y ∈ (ℝ ∙ (-(if k = 0 then EuclideanSpace.single (0 : Fin 2) 1
        else EuclideanSpace.single (1 : Fin 2) 1)))ᗮ,
        ‖y‖ < r → p₀ + y ∈ {x : EuclideanSpace ℝ (Fin 2) |
          x k = val ∧ lo ≤ x (1 - k) ∧ x (1 - k) ≤ hi} := by
  have hspan : (ℝ ∙ (-(if k = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      else EuclideanSpace.single (1 : Fin 2) 1))) =
      (ℝ ∙ (if k = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        else EuclideanSpace.single (1 : Fin 2) 1)) := by
    rw [← Set.neg_singleton, Submodule.span_neg]
  simpa only [hspan] using seg2d_nondeg k val lo hi h

private lemma hausdorff_one_singleton_eq_zero (p : EuclideanSpace ℝ (Fin 2)) :
    μHE[2 - 1] ({p} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  have heq : ({p} : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | ⟪x, EuclideanSpace.single 0 1⟫ = p 0} ∩
        {x | ⟪x, EuclideanSpace.single 1 1⟫ = p 1} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, PiLp.ext_iff,
      Fin.forall_fin_two, Fin.isValue]
  have hne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ EuclideanSpace.single 1 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0
  have hneg : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ -EuclideanSpace.single 1 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0
  rw [heq]
  simpa only [finrank_euclideanSpace_fin] using
    TauCeti.euclideanHausdorffMeasure_inter_hyperplanes_eq_zero
      (by simp [PiLp.norm_single]) (by simp [PiLp.norm_single]) hne hneg (p 0) (p 1)

private lemma isClosed_seg2d (k : Fin 2) (val lo hi : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | x k = val ∧ lo ≤ x (1 - k) ∧ x (1 - k) ≤ hi} :=
  (isClosed_eq (PiLp.continuous_apply 2 _ k) continuous_const).inter
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ (1 - k))).inter
      (isClosed_le (PiLp.continuous_apply 2 _ (1 - k)) continuous_const))

/-- Cells of the 2D $hp$-nonconforming witness mesh. -/
def hpNonconCell : Fin 3 → PolyhedralCell 2
  | 0 => PolyhedralCell.box ![0, 0] ![1, 1] (by intro i; fin_cases i <;> norm_num)
  | 1 => PolyhedralCell.box ![1, 0] ![2, 1 / 2] (by intro i; fin_cases i <;> norm_num)
  | 2 => PolyhedralCell.box ![1, 1 / 2] ![2, 1] (by intro i; fin_cases i <;> norm_num)
/-- Left cell index of each interior mortar of `hpNonconMesh`. -/
def hpNonconIntLeftCell : Fin 3 → Fin 3 | 0 => 0 | 1 => 0 | 2 => 1
/-- Right cell index of each interior mortar of `hpNonconMesh`. -/
def hpNonconIntRightCell : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 2
/-- Left facet index of each interior mortar of `hpNonconMesh`. -/
def hpNonconIntLeftFacet : ∀ e : Fin 3, Fin (hpNonconCell (hpNonconIntLeftCell e)).numFacets
  | 0 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inl 0))
  | 1 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inl 0))
  | 2 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inl 1))
/-- Right facet index of each interior mortar of `hpNonconMesh`. -/
def hpNonconIntRightFacet : ∀ e : Fin 3, Fin (hpNonconCell (hpNonconIntRightCell e)).numFacets
  | 0 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inr 0))
  | 1 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inr 0))
  | 2 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inr 1))
/-- Geometric line-segment set of each interior mortar of `hpNonconMesh`. -/
def hpNonconIntGeom : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / 2}
  | 1 => {x | x 0 = 1 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ 1}
  | 2 => {x | x 1 = 1 / 2 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2}
/-- Adjacent cell index of each boundary mortar of `hpNonconMesh`. -/
def hpNonconBdryCell : Fin 7 → Fin 3 | 0 | 1 | 2 => 0 | 3 | 4 => 1 | 5 | 6 => 2
/-- Adjacent facet index of each boundary mortar of `hpNonconMesh`. -/
def hpNonconBdryFacet : ∀ e : Fin 7, Fin (hpNonconCell (hpNonconBdryCell e)).numFacets
  | 0 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inl 1))
  | 1 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inr 0))
  | 2 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inr 1))
  | 3 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inl 0))
  | 4 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inr 1))
  | 5 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inl 0))
  | 6 => Fin.cast rfl (PolyhedralCell.boxFacetIndex (d := 2) (Sum.inl 1))
/-- Geometric line-segment set of each boundary mortar of `hpNonconMesh`. -/
def hpNonconBdryGeom : Fin 7 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | x 1 = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1} | 1 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  | 2 => {x | x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1} | 3 => {x | x 0 = 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / 2}
  | 4 => {x | x 1 = 0 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2} | 5 => {x | x 0 = 2 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ 1}
  | 6 => {x | x 1 = 1 ∧ 1 ≤ x 0 ∧ x 0 ≤ 2}

private lemma hpNoncon_sigma_eq {c₁ c₂ : Fin 3}
    {f₁ : Fin (hpNonconCell c₁).numFacets} {f₂ : Fin (hpNonconCell c₂).numFacets}
    (h : (⟨c₁, f₁⟩ : Σ c, Fin (hpNonconCell c).numFacets) = ⟨c₂, f₂⟩) :
    c₁ = c₂ ∧ (f₁ : ℕ) = (f₂ : ℕ) := by
  have h1 : c₁ = c₂ := congrArg Sigma.fst h; subst h1
  exact ⟨rfl, congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 h).2)⟩

private def hpIntLeftVal : Fin 3 → Fin 4 | 0 => 0 | 1 => 0 | 2 => 1
private def hpIntRightVal : Fin 3 → Fin 4 | 0 => 2 | 1 => 2 | 2 => 3
private def hpBdryVal : Fin 7 → Fin 4 | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 3 | 5 => 0 | 6 => 1
private lemma hpIntLeft_val (e : Fin 3) : (hpNonconIntLeftFacet e : ℕ) = hpIntLeftVal e := by
  fin_cases e <;> rfl
private lemma hpIntRight_val (e : Fin 3) : (hpNonconIntRightFacet e : ℕ) = hpIntRightVal e := by
  fin_cases e <;> rfl
private lemma hpBdry_val (e : Fin 7) : (hpNonconBdryFacet e : ℕ) = hpBdryVal e := by
  fin_cases e <;> rfl

private lemma hpNoncon_int_pair : ∀ e₁ e₂ : Fin 3, e₁ ≠ e₂ →
    ∀ K : Fin 3, ∀ v : Fin 4,
    ((hpNonconIntLeftCell e₁ = K ∧ hpIntLeftVal e₁ = v) ∨
      (hpNonconIntRightCell e₁ = K ∧ hpIntRightVal e₁ = v)) →
    ((hpNonconIntLeftCell e₂ = K ∧ hpIntLeftVal e₂ = v) ∨
      (hpNonconIntRightCell e₂ = K ∧ hpIntRightVal e₂ = v)) →
    (e₁ = 0 ∧ e₂ = 1) ∨ (e₁ = 1 ∧ e₂ = 0) := by decide
private lemma hpNoncon_bdry_disj : ∀ e₁ e₂ : Fin 7, e₁ ≠ e₂ →
    hpNonconBdryCell e₁ = hpNonconBdryCell e₂ → hpBdryVal e₁ = hpBdryVal e₂ → False := by decide
private lemma hpNoncon_int_bdry_disj : ∀ e₁ : Fin 3, ∀ e₂ : Fin 7,
    (hpNonconIntLeftCell e₁ = hpNonconBdryCell e₂ ∧ hpIntLeftVal e₁ = hpBdryVal e₂) ∨
    (hpNonconIntRightCell e₁ = hpNonconBdryCell e₂ ∧ hpIntRightVal e₁ = hpBdryVal e₂) →
    False := by decide

/-- **2D $hp$-nonconforming split-sided mortar mesh witness**: three rectangular cells
`K₀ = (0, 1) × (0, 1)` (degree `2`), `K₁ = (1, 2) × (0, 1/2)` (degree `1`), and
`K₂ = (1, 2) × (1/2, 1)` (degree `3`) on `(0, 2) × (0, 1)`. -/
def hpNonconMesh : MortarMesh 2 (Fin 3) (Fin 3) (Fin 7) where
  cell := hpNonconCell
  cellDeg := ![2, 1, 3]
  cell_disjoint := fun i j hij ↦ Set.disjoint_left.2 fun x hxi hxj ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [hpNonconCell, PolyhedralCell.openSet_box, TauCeti.coe_polyhedronBox,
        Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hxi hxj
    all_goals first | exact absurd rfl hij | linarith
  intLeftCell := hpNonconIntLeftCell
  intLeftFacet := hpNonconIntLeftFacet
  intRightCell := hpNonconIntRightCell
  intRightFacet := hpNonconIntRightFacet
  int_cells_ne := fun e ↦ by fin_cases e <;> decide
  intGeom := hpNonconIntGeom
  intGeom_subset_left := fun e ↦ by
    fin_cases e
    · dsimp only [hpNonconIntGeom, hpNonconIntLeftCell, hpNonconIntLeftFacet, hpNonconCell]
      rw [PolyhedralCell.facet_box_two]
      exact fun x hx ↦ ⟨hx.1, hx.2.1, by
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith [hx.2.2]⟩
    · dsimp only [hpNonconIntGeom, hpNonconIntLeftCell, hpNonconIntLeftFacet, hpNonconCell]
      rw [PolyhedralCell.facet_box_two]
      exact fun x hx ↦ ⟨hx.1, by
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith [hx.2.1], hx.2.2⟩
    · dsimp only [hpNonconIntGeom, hpNonconIntLeftCell, hpNonconIntLeftFacet, hpNonconCell]
      rw [PolyhedralCell.facet_box_two]; exact fun x hx ↦ hx
  intGeom_subset_right := fun e ↦ by
    fin_cases e <;>
      (dsimp only [hpNonconIntGeom, hpNonconIntRightCell, hpNonconIntRightFacet, hpNonconCell];
       rw [PolyhedralCell.facet_box_two]; exact fun x hx ↦ hx)
  intNormal_opp := fun e ↦ by
    fin_cases e <;>
      (dsimp only [hpNonconCell, hpNonconIntLeftCell, hpNonconIntLeftFacet, hpNonconIntRightCell,
        hpNonconIntRightFacet];
       rw [PolyhedralCell.normal_box_facetIndex, PolyhedralCell.normal_box_facetIndex]; simp)
  intGeom_measurable := fun e ↦ by
    fin_cases e
    · exact (isClosed_seg2d 0 1 0 (1 / 2)).measurableSet
    · exact (isClosed_seg2d 0 1 (1 / 2) 1).measurableSet
    · exact (isClosed_seg2d 1 (1 / 2) 1 2).measurableSet
  intGeom_nondeg := fun e ↦ by
    fin_cases e <;> (dsimp only [hpNonconCell, hpNonconIntLeftCell, hpNonconIntLeftFacet,
      hpNonconIntGeom]; rw [PolyhedralCell.normal_box_facetIndex])
    · simpa using seg2d_nondeg 0 1 0 (1 / 2) (by norm_num)
    · simpa using seg2d_nondeg 0 1 (1 / 2) 1 (by norm_num)
    · simpa using seg2d_nondeg 1 (1 / 2) 1 2 (by norm_num)
  bdryCell := hpNonconBdryCell
  bdryFacet := hpNonconBdryFacet
  bdryKind := fun _ ↦ .dirichlet
  bdryGeom := hpNonconBdryGeom
  bdryGeom_subset := fun e ↦ by
    fin_cases e <;>
      (dsimp only [hpNonconBdryGeom, hpNonconBdryCell, hpNonconBdryFacet, hpNonconCell];
       rw [PolyhedralCell.facet_box_two]; exact fun x hx ↦ hx)
  bdryGeom_measurable := fun e ↦ by
    fin_cases e <;> first
      | exact (isClosed_seg2d 1 _ _ _).measurableSet | exact (isClosed_seg2d 0 _ _ _).measurableSet
  bdryGeom_nondeg := fun e ↦ by
    fin_cases e <;> (dsimp only [hpNonconCell, hpNonconBdryCell, hpNonconBdryFacet,
      hpNonconBdryGeom]; rw [PolyhedralCell.normal_box_facetIndex])
    · simpa using seg2d_nondeg 1 1 0 1 (by norm_num)
    · simpa using seg2d_nondeg_neg 0 0 0 1 (by norm_num)
    · simpa using seg2d_nondeg_neg 1 0 0 1 (by norm_num)
    · simpa using seg2d_nondeg 0 2 0 (1 / 2) (by norm_num)
    · simpa using seg2d_nondeg_neg 1 0 1 2 (by norm_num)
    · simpa using seg2d_nondeg 0 2 (1 / 2) 1 (by norm_num)
    · simpa using seg2d_nondeg 1 1 1 2 (by norm_num)
  facet_ae_covered := fun K f ↦ by
    suffices h : (hpNonconCell K).facet f ⊆
        ((⋃ (e : Fin 3) (_ : (⟨hpNonconIntLeftCell e, hpNonconIntLeftFacet e⟩ :
            Σ c, Fin (hpNonconCell c).numFacets) = ⟨K, f⟩ ∨
            (⟨hpNonconIntRightCell e, hpNonconIntRightFacet e⟩ :
            Σ c, Fin (hpNonconCell c).numFacets) = ⟨K, f⟩), hpNonconIntGeom e) ∪
          (⋃ (e : Fin 7) (_ : (⟨hpNonconBdryCell e, hpNonconBdryFacet e⟩ :
            Σ c, Fin (hpNonconCell c).numFacets) = ⟨K, f⟩), hpNonconBdryGeom e)) by
      rw [Set.sdiff_eq_empty.2 h, measure_empty]
    fin_cases K <;>
      (dsimp only [hpNonconCell] at f ⊢
       obtain ⟨s, rfl, hfac⟩ := PolyhedralCell.exists_boxFacetIndex_facet_two _ f
       rw [hfac]; rcases s with s | s <;> fin_cases s <;> intro x hx)
    · rcases le_total (x 1) (1 / 2) with hle | hge
      · exact Or.inl (Set.mem_iUnion₂.2 ⟨0, Or.inl rfl, ⟨hx.1, hx.2.1, hle⟩⟩)
      · exact Or.inl (Set.mem_iUnion₂.2 ⟨1, Or.inl rfl, ⟨hx.1, hge, hx.2.2⟩⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨0, rfl, hx⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨1, rfl, hx⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨2, rfl, hx⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨3, rfl, hx⟩)
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨2, Or.inl rfl, hx⟩)
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨0, Or.inr rfl, hx⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨4, rfl, hx⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨5, rfl, hx⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨6, rfl, hx⟩)
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨1, Or.inr rfl, hx⟩)
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨2, Or.inr rfl, hx⟩)
  intGeom_ae_disjoint_on := fun K f e₁ e₂ hne h1 h2 ↦ by
    have hf : (f : ℕ) < 4 := by fin_cases K <;> exact f.isLt
    let v : Fin 4 := ⟨f, hf⟩
    have htag : ∀ e : Fin 3,
        ((⟨hpNonconIntLeftCell e, hpNonconIntLeftFacet e⟩ :
            Σ c, Fin (hpNonconCell c).numFacets) = ⟨K, f⟩ ∨
          (⟨hpNonconIntRightCell e, hpNonconIntRightFacet e⟩ :
            Σ c, Fin (hpNonconCell c).numFacets) = ⟨K, f⟩) →
        (hpNonconIntLeftCell e = K ∧ hpIntLeftVal e = v) ∨
          (hpNonconIntRightCell e = K ∧ hpIntRightVal e = v) := fun e h ↦
      h.elim (fun hL ↦ Or.inl ⟨(hpNoncon_sigma_eq hL).1, Fin.ext (by
          simpa [v, hpIntLeft_val] using (hpNoncon_sigma_eq hL).2)⟩)
        (fun hR ↦ Or.inr ⟨(hpNoncon_sigma_eq hR).1, Fin.ext (by
          simpa [v, hpIntRight_val] using (hpNoncon_sigma_eq hR).2)⟩)
    have hpair := hpNoncon_int_pair e₁ e₂ hne K v (htag e₁ h1) (htag e₂ h2)
    have hinter01 : hpNonconIntGeom 0 ∩ hpNonconIntGeom 1 = {WithLp.toLp 2 ![1, 1 / 2]} := by
      ext x; simp only [hpNonconIntGeom, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, PiLp.ext_iff, Fin.forall_fin_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨⟨hx0, _, hle⟩, ⟨_, hge, _⟩⟩ ↦ ⟨hx0, le_antisymm hle hge⟩,
        fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, by linarith, hx1.le⟩, ⟨hx0, hx1.ge, by linarith⟩⟩⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hinter01]; exact hausdorff_one_singleton_eq_zero _
    · rw [Set.inter_comm, hinter01]; exact hausdorff_one_singleton_eq_zero _
  bdryGeom_ae_disjoint_on := fun K f e₁ e₂ hne h1 h2 ↦ by
    have h1' := hpNoncon_sigma_eq h1; have h2' := hpNoncon_sigma_eq h2
    exact (hpNoncon_bdry_disj e₁ e₂ hne (h1'.1.trans h2'.1.symm) (Fin.ext (by
      rw [← hpBdry_val, ← hpBdry_val]; exact h1'.2.trans h2'.2.symm))).elim
  int_bdry_ae_disjoint_on := fun K f e₁ e₂ h1 h2 ↦ by
    have h2' := hpNoncon_sigma_eq h2
    refine (hpNoncon_int_bdry_disj e₁ e₂ (h1.elim (fun hL ↦ Or.inl ⟨?_, Fin.ext ?_⟩)
      (fun hR ↦ Or.inr ⟨?_, Fin.ext ?_⟩))).elim
    · exact (hpNoncon_sigma_eq hL).1.trans h2'.1.symm
    · rw [← hpIntLeft_val, ← hpBdry_val]; exact (hpNoncon_sigma_eq hL).2.trans h2'.2.symm
    · exact (hpNoncon_sigma_eq hR).1.trans h2'.1.symm
    · rw [← hpIntRight_val, ← hpBdry_val]; exact (hpNoncon_sigma_eq hR).2.trans h2'.2.symm
/-- The split-sided $hp$-nonconforming mesh `hpNonconMesh` is connected to boundary mortar `0`. -/
theorem isConnectedToBdry_hpNonconMesh :
    hpNonconMesh.IsConnectedToBdry ({0} : Set (Fin 7)) := fun K ↦ by
  fin_cases K
  · exact MortarMesh.ReachesBdry.bdry (M := hpNonconMesh) 0 (Set.mem_singleton 0)
  · exact MortarMesh.ReachesBdry.step_right (M := hpNonconMesh) 0
      (MortarMesh.ReachesBdry.bdry (M := hpNonconMesh) 0 (Set.mem_singleton 0))
  · exact MortarMesh.ReachesBdry.step_right (M := hpNonconMesh) 1
      (MortarMesh.ReachesBdry.bdry (M := hpNonconMesh) 0 (Set.mem_singleton 0))
/-- Interior mortar `0` has degree `2`, while interior mortar `1` has degree `3`. -/
theorem mortarDeg_hpNonconMesh :
    hpNonconMesh.mortarDeg (Sum.inl 0) = 2 ∧ hpNonconMesh.mortarDeg (Sum.inl 1) = 3 := by
  simp [hpNonconMesh, hpNonconIntLeftCell, hpNonconIntRightCell]
end Witnesses
end Papers.arxiv_2304_03690
end
