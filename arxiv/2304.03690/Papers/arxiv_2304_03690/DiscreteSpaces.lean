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

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2304_03690.FriedrichsSystem
public import Papers.arxiv_2304_03690.MortarMesh
public import Papers.arxiv_2304_03690.ReducedGodunovFlux

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Discrete HDG Spaces, Mortar Inner Products, and Finite-Dimensional Well-Posedness Tools

This module provides the shared discrete approximation spaces, mesh and skeleton inner-product
APIs, coefficient regularity and integrability bridges, finite-dimensional primal/adjoint
existence-and-uniqueness criteria via `LinearMap.BilinForm.Nondegenerate`, and local vanishing
lemmas used across the one-field, two-field, adjoint, adaptation, and model-problem modules.

## Main declarations

* `VolumeSpace`, `TraceProductSpace`: discrete piecewise-polynomial volume and mortar-trace spaces
  on a `MortarMesh`, with `FiniteDimensional ℝ` lemmas and mortar restriction maps.
* `meshL2Inner`, `cellFacetSumMortars`: global cell-summed $L^2$ inner product and cell-facet
  mortar regrouping connecting Gauss--Green boundary integrals to mortar inner products.
* `IsCellwiseC1On`: cellwise $C^1$ coefficient regularity predicate on a `MortarMesh`, with
  `continuous_cfc_abs_matrix`, `continuousOn_hermitian_of_ae`, and
  `integrableOn_matMul_evalPolyVec`.
* `bilinForm_nondegenerate_of_separatingLeft` and
  `existsUnique_primal_and_adjoint_of_ker_eq_zero`: finite-dimensional primal and adjoint existence
  and uniqueness via `LinearMap.BilinForm.toDual`.
* `eq_zero_on_mortar_of_continuous_quadPos`, `eq_zero_on_cell_of_ae_lowerBound`, and
  `cell_constant_of_pderiv_eq_zero`: local trace/volume vanishing and constant propagation lemmas.

## Source correspondence

Corresponds to `arXiv:2304.03690`, Sections 3.1--3.3 (discrete spaces `W_h`, `W_hat_h`,
`L^2` inner products over `T_h`, `∂T_h`, and `E_h`, finite-dimensional primal/adjoint duality,
and local coercivity arguments).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti
open scoped MatrixOrder Topology

namespace Papers.arxiv_2304_03690

open Matrix

/-! ### 1. Discrete Volume and Trace Spaces -/

section Spaces

/-- Piecewise-polynomial volume approximation space `W_h = ∏ K, [P_{p_K}(K)]^m` on a mortar mesh.
-/
abbrev VolumeSpace {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (m : ℕ) : Type _ :=
  ∀ K : Cell, PolyVec d (M.cellDeg K) m

/-- Product mortar trace approximation space `W_hat_h = ∏ e, [P_{p_e}(e)]^m` over all interior
and boundary mortars. -/
abbrev TraceProductSpace {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (m : ℕ) : Type _ :=
  ∀ e : IntMortar ⊕ BdryMortar, M.TraceSpace e m

/-- Each component polynomial space `PolyVec d deg m` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_polyVec (d deg m : ℕ) : FiniteDimensional ℝ (PolyVec d deg m) := by
  have hfin : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ deg) :=
    Module.finite_of_finrank_pos <| by
      rw [TauCeti.finrank_restrictTotalDegree]; exact Nat.choose_pos (Nat.le_add_left _ _)
  exact Module.Finite.pi

/-- `VolumeSpace M m` is finite-dimensional over `ℝ` when `Cell` is finite. -/
theorem finiteDimensional_volumeSpace {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    [Finite Cell] (M : MortarMesh d Cell IntMortar BdryMortar) (m : ℕ) :
    FiniteDimensional ℝ (VolumeSpace M m) := by
  have : ∀ K : Cell, FiniteDimensional ℝ (PolyVec d (M.cellDeg K) m) := fun K ↦
    finiteDimensional_polyVec d (M.cellDeg K) m
  exact Module.Finite.pi

/-- `TraceProductSpace M m` is finite-dimensional over `ℝ` when `IntMortar` and `BdryMortar` are
finite. -/
theorem finiteDimensional_traceProductSpace {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    [Finite IntMortar] [Finite BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (m : ℕ) :
    FiniteDimensional ℝ (TraceProductSpace M m) :=
  Module.Finite.pi

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
  (M : MortarMesh d Cell IntMortar BdryMortar)

/-- Linear restriction of a volume element `z : VolumeSpace M m` to the left trace on interior
mortar `e`. -/
def restrictLeftLM (e : IntMortar) : VolumeSpace M m →ₗ[ℝ] M.TraceSpace (Sum.inl e) m :=
  (M.restrictToMortarLM (M.intLeftCell e) (Sum.inl e) (M.cellDeg_left_le_mortarDeg e) m).comp
    (LinearMap.proj (M.intLeftCell e))

/-- Linear restriction of a volume element `z : VolumeSpace M m` to the right trace on interior
mortar `e`. -/
def restrictRightLM (e : IntMortar) : VolumeSpace M m →ₗ[ℝ] M.TraceSpace (Sum.inl e) m :=
  (M.restrictToMortarLM (M.intRightCell e) (Sum.inl e) (M.cellDeg_right_le_mortarDeg e) m).comp
    (LinearMap.proj (M.intRightCell e))

/-- Linear restriction of a volume element `z : VolumeSpace M m` to the trace on boundary mortar
`e`. -/
def restrictBdryLM (e : BdryMortar) : VolumeSpace M m →ₗ[ℝ] M.TraceSpace (Sum.inr e) m :=
  (M.restrictToMortarLM (M.bdryCell e) (Sum.inr e) (M.cellDeg_bdry_le_mortarDeg e) m).comp
    (LinearMap.proj (M.bdryCell e))

/-- Pointwise evaluation of `restrictLeftLM M e z`. -/
theorem restrictLeftLM_apply (e : IntMortar) (z : VolumeSpace M m)
    (x : M.mortarGeom (Sum.inl e)) :
    (restrictLeftLM M e z).1 x = evalPolyVec (z (M.intLeftCell e)) x.1 := by
  rfl

/-- Pointwise evaluation of `restrictRightLM M e z`. -/
theorem restrictRightLM_apply (e : IntMortar) (z : VolumeSpace M m)
    (x : M.mortarGeom (Sum.inl e)) :
    (restrictRightLM M e z).1 x = evalPolyVec (z (M.intRightCell e)) x.1 := by
  rfl

/-- Pointwise evaluation of `restrictBdryLM M e z`. -/
theorem restrictBdryLM_apply (e : BdryMortar) (z : VolumeSpace M m)
    (x : M.mortarGeom (Sum.inr e)) :
    (restrictBdryLM M e z).1 x = evalPolyVec (z (M.bdryCell e)) x.1 := by
  rfl

end Spaces

/-! ### 2. Cell and Mortar Inner-Product APIs -/

section InnerProducts

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}

theorem cellL2Inner_smul_right (K : PolyhedralCell d) (c : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    cellL2Inner K f (c • g) = c * cellL2Inner K f g := by
  rw [cellL2Inner_comm, cellL2Inner_smul_left, cellL2Inner_comm]

theorem cellL2Inner_neg_left (K : PolyhedralCell d)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    cellL2Inner K (-f) g = -cellL2Inner K f g := by
  simpa using cellL2Inner_smul_left K (-1) f g

theorem cellL2Inner_neg_right (K : PolyhedralCell d)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    cellL2Inner K f (-g) = -cellL2Inner K f g := by
  simpa using cellL2Inner_smul_right K (-1) f g

theorem cellL2Inner_add_right (K : PolyhedralCell d)
    {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hf : ContinuousOn f K.closedSet) (hg₁ : ContinuousOn g₁ K.closedSet)
    (hg₂ : ContinuousOn g₂ K.closedSet) :
    cellL2Inner K f (g₁ + g₂) = cellL2Inner K f g₁ + cellL2Inner K f g₂ := by
  rw [cellL2Inner_comm, cellL2Inner_add_left K hg₁ hg₂ hf, cellL2Inner_comm K g₁ f,
    cellL2Inner_comm K g₂ f]

theorem cellL2Inner_sub_left (K : PolyhedralCell d)
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hf₁ : ContinuousOn f₁ K.closedSet) (hf₂ : ContinuousOn f₂ K.closedSet)
    (hg : ContinuousOn g K.closedSet) :
    cellL2Inner K (f₁ - f₂) g = cellL2Inner K f₁ g - cellL2Inner K f₂ g := by
  rw [sub_eq_add_neg, cellL2Inner_add_left K hf₁ hf₂.neg hg, cellL2Inner_neg_left,
    ← sub_eq_add_neg]

theorem cellL2Inner_sub_right (K : PolyhedralCell d)
    {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hf : ContinuousOn f K.closedSet) (hg₁ : ContinuousOn g₁ K.closedSet)
    (hg₂ : ContinuousOn g₂ K.closedSet) :
    cellL2Inner K f (g₁ - g₂) = cellL2Inner K f g₁ - cellL2Inner K f g₂ := by
  rw [sub_eq_add_neg, cellL2Inner_add_right K hf hg₁ hg₂.neg, cellL2Inner_neg_right,
    ← sub_eq_add_neg]

theorem mortarL2Inner_smul_right (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (c : ℝ) (u v : M.mortarGeom e → Fin m → ℝ) :
    M.mortarL2Inner e u (c • v) = c * M.mortarL2Inner e u v := by
  rw [M.mortarL2Inner_comm, M.mortarL2Inner_smul_left, M.mortarL2Inner_comm]

theorem mortarL2Inner_neg_left (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (u v : M.mortarGeom e → Fin m → ℝ) :
    M.mortarL2Inner e (-u) v = -M.mortarL2Inner e u v := by
  simpa using M.mortarL2Inner_smul_left e (-1) u v

theorem mortarL2Inner_neg_right (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (u v : M.mortarGeom e → Fin m → ℝ) :
    M.mortarL2Inner e u (-v) = -M.mortarL2Inner e u v := by
  simpa using mortarL2Inner_smul_right M e (-1) u v

theorem mortarL2Inner_add_right (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) {u v₁ v₂ : M.mortarGeom e → Fin m → ℝ}
    (hu : u ∈ M.TraceSpace e m) (hv₁ : v₁ ∈ M.TraceSpace e m) (hv₂ : v₂ ∈ M.TraceSpace e m) :
    M.mortarL2Inner e u (v₁ + v₂) = M.mortarL2Inner e u v₁ + M.mortarL2Inner e u v₂ := by
  rw [M.mortarL2Inner_comm, M.mortarL2Inner_add_left e hv₁ hv₂ hu, M.mortarL2Inner_comm e v₁ u,
    M.mortarL2Inner_comm e v₂ u]

theorem mortarL2Inner_sub_right (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) {u v₁ v₂ : M.mortarGeom e → Fin m → ℝ}
    (hu : u ∈ M.TraceSpace e m) (hv₁ : v₁ ∈ M.TraceSpace e m) (hv₂ : v₂ ∈ M.TraceSpace e m) :
    M.mortarL2Inner e u (v₁ - v₂) = M.mortarL2Inner e u v₁ - M.mortarL2Inner e u v₂ := by
  rw [sub_eq_add_neg, mortarL2Inner_add_right M e hu hv₁ (Submodule.neg_mem _ hv₂),
    mortarL2Inner_neg_right, ← sub_eq_add_neg]

/-- Global cell-summed `L²` inner product `(f, g)_{T_h} = ∑ K, (f K, g K)_K`. -/
def meshL2Inner [Fintype Cell] (M : MortarMesh d Cell IntMortar BdryMortar)
    (f g : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : ℝ :=
  ∑ K : Cell, cellL2Inner (M.cell K) (f K) (g K)

/-- Definitional equation for `meshL2Inner`. -/
theorem meshL2Inner_def [Fintype Cell] (M : MortarMesh d Cell IntMortar BdryMortar)
    (f g : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    meshL2Inner M f g = ∑ K : Cell, cellL2Inner (M.cell K) (f K) (g K) := by
  rfl

theorem meshL2Inner_comm [Fintype Cell] (M : MortarMesh d Cell IntMortar BdryMortar)
    (f g : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    meshL2Inner M f g = meshL2Inner M g f :=
  Finset.sum_congr rfl fun K _ ↦ cellL2Inner_comm (M.cell K) (f K) (g K)

theorem meshL2Inner_self_nonneg [Fintype Cell] (M : MortarMesh d Cell IntMortar BdryMortar)
    (f : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    0 ≤ meshL2Inner M f f :=
  Finset.sum_nonneg fun K _ ↦ cellL2Inner_self_nonneg (M.cell K) (f K)

@[simp]
theorem meshL2Inner_zero_left [Fintype Cell] (M : MortarMesh d Cell IntMortar BdryMortar)
    (g : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    meshL2Inner M 0 g = 0 := by
  simp [meshL2Inner_def]

@[simp]
theorem meshL2Inner_zero_right [Fintype Cell] (M : MortarMesh d Cell IntMortar BdryMortar)
    (f : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    meshL2Inner M f 0 = 0 := by
  simp [meshL2Inner_def]

theorem meshL2Inner_smul_left [Fintype Cell] (M : MortarMesh d Cell IntMortar BdryMortar)
    (c : ℝ) (f g : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    meshL2Inner M (c • f) g = c * meshL2Inner M f g := by
  simp [meshL2Inner_def, cellL2Inner_smul_left, Finset.mul_sum]

theorem meshL2Inner_smul_right [Fintype Cell] (M : MortarMesh d Cell IntMortar BdryMortar)
    (c : ℝ) (f g : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    meshL2Inner M f (c • g) = c * meshL2Inner M f g := by
  simp [meshL2Inner_def, cellL2Inner_smul_right, Finset.mul_sum]

/-- Definiteness of `meshL2Inner` on `VolumeSpace M m`. -/
theorem meshL2Inner_evalPolyVec_self_eq_zero_iff [Fintype Cell]
    (M : MortarMesh d Cell IntMortar BdryMortar) (u : VolumeSpace M m) :
    meshL2Inner M (fun K ↦ evalPolyVec (u K)) (fun K ↦ evalPolyVec (u K)) = 0 ↔ u = 0 := by
  rw [meshL2Inner_def, Finset.sum_eq_zero_iff_of_nonneg fun K _ ↦
    cellL2Inner_self_nonneg (M.cell K) (evalPolyVec (u K))]
  simp only [Finset.mem_univ, forall_const, cellL2Inner_self_eq_zero_iff]
  exact ⟨fun h ↦ funext h, fun h K ↦ congrFun h K⟩

/-- Sum of mortar-indexed contributions over all facets of cell `K`. -/
def cellFacetSumMortars [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell)
    (gInt : Fin (M.cell K).numFacets → IntMortar → ℝ)
    (gBdry : Fin (M.cell K).numFacets → BdryMortar → ℝ) : ℝ :=
  ∑ f : Fin (M.cell K).numFacets,
    (∑ e ∈ M.facetIntMortars K f, gInt f e + ∑ e ∈ M.facetBdryMortars K f, gBdry f e)

/-- Definitional equation for `cellFacetSumMortars`. -/
theorem cellFacetSumMortars_def [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell)
    (gInt : Fin (M.cell K).numFacets → IntMortar → ℝ)
    (gBdry : Fin (M.cell K).numFacets → BdryMortar → ℝ) :
    cellFacetSumMortars M K gInt gBdry =
      ∑ f : Fin (M.cell K).numFacets,
        (∑ e ∈ M.facetIntMortars K f, gInt f e + ∑ e ∈ M.facetBdryMortars K f, gBdry f e) := by
  rfl

/-- Regrouping a cell-facet sum of `cellFacetSumMortars` into interior and boundary mortar sums. -/
theorem sum_cellFacetSumMortars_eq [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar)
    (gInt : ∀ K : Cell, Fin (M.cell K).numFacets → IntMortar → ℝ)
    (gBdry : ∀ K : Cell, Fin (M.cell K).numFacets → BdryMortar → ℝ) :
    ∑ K : Cell, cellFacetSumMortars M K (gInt K) (gBdry K) =
      ∑ e : IntMortar,
          (gInt (M.intLeftCell e) (M.intLeftFacet e) e +
            gInt (M.intRightCell e) (M.intRightFacet e) e) +
        ∑ e : BdryMortar, gBdry (M.bdryCell e) (M.bdryFacet e) e :=
  M.sum_cell_facet_eq_int_add_bdry gInt gBdry

/-- Cell-boundary integral over all facets of `K` equals the mortar-split sum `cellFacetSumMortars`.
-/
theorem cell_facet_integral_eq_sum_mortars [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell)
    {φ : Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ f, IntegrableOn (φ f) ((M.cell K).facet f) μHE[d - 1]) :
    ∑ f : Fin (M.cell K).numFacets, ∫ x in (M.cell K).facet f, φ f x ∂μHE[d - 1] =
      cellFacetSumMortars M K
        (fun f e ↦ ∫ x in M.intGeom e, φ f x ∂μHE[d - 1])
        (fun f e ↦ ∫ x in M.bdryGeom e, φ f x ∂μHE[d - 1]) :=
  Finset.sum_congr rfl fun f _ ↦ M.facet_integral_eq_sum_mortars K f (hφ f)

/-- Cell-boundary `L²` pairing against `F f x *ᵥ evalPolyVec u x` written in mortar inner products.
-/
theorem cell_facet_l2Inner_eq_sum_mortars [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell)
    {F : Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hF : ∀ f, ContinuousOn (F f) (M.cell K).closedSet)
    (u w : PolyVec d (M.cellDeg K) m) :
    ∑ f : Fin (M.cell K).numFacets,
        ∫ x in (M.cell K).facet f, (F f x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x ∂μHE[d - 1] =
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ F f x.1 *ᵥ evalPolyVec u x.1) (fun x ↦ evalPolyVec w x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ F f x.1 *ᵥ evalPolyVec u x.1) (fun x ↦ evalPolyVec w x.1)) := by
  have hcont_dot : ∀ f, ContinuousOn
      (fun x ↦ (F f x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x) (M.cell K).closedSet := fun f ↦ by
    have hmul : ContinuousOn (fun x ↦ F f x *ᵥ evalPolyVec u x) (M.cell K).closedSet :=
      continuousOn_pi.2 fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
        ((continuousOn_pi.1 ((continuousOn_pi.1 (hF f)) i) j).mul
          (continuousOn_pi.1 (contDiff_evalPolyVec (n := 0) u).continuous.continuousOn j))
    exact continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuousOn_pi.1 hmul i).mul
        (continuousOn_pi.1 (contDiff_evalPolyVec (n := 0) w).continuous.continuousOn i))
  have hint : ∀ f, IntegrableOn (fun x ↦ (F f x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x)
      ((M.cell K).facet f) μHE[d - 1] := fun f ↦
    (M.cell K).integrableOn_facet_of_continuousOn (hcont_dot f) f
  rw [cell_facet_integral_eq_sum_mortars M K hint]
  simp only [cellFacetSumMortars_def]
  refine Finset.sum_congr rfl fun f _ ↦ congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun e _ ↦ (M.mortarL2Inner_restrict (Sum.inl e)
      (fun x ↦ F f x *ᵥ evalPolyVec u x) (fun x ↦ evalPolyVec w x)).symm)
    (Finset.sum_congr rfl fun e _ ↦ (M.mortarL2Inner_restrict (Sum.inr e)
      (fun x ↦ F f x *ᵥ evalPolyVec u x) (fun x ↦ evalPolyVec w x)).symm)

end InnerProducts

/-! ### 3. Coefficient Regularity, Continuity, and Integrability -/

section MatrixCFC

open scoped Matrix.Norms.L2Operator
attribute [local instance] Classical.decEq

/-- Matrix absolute value `CFC.abs : Matrix m m ℝ → Matrix m m ℝ` is continuous. -/
theorem continuous_cfc_abs_matrix {m : Type*} [Fintype m] :
    Continuous (CFC.abs : Matrix m m ℝ → Matrix m m ℝ) :=
  CFC.continuous_abs

end MatrixCFC

section RegularityAndIntegrability

open scoped Matrix.Norms.Elementwise

/-- A continuous matrix field on `K.closedSet` that is Hermitian a.e. on `Ω ⊇ K.openSet` is
symmetric (`(A x)ᵀ = A x`) everywhere on `K.closedSet`. -/
theorem continuousOn_hermitian_of_ae {d m : ℕ} (K : PolyhedralCell d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hK : K.openSet ⊆ Ω)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hcont : ContinuousOn A K.closedSet)
    (hae : ∀ᵐ x ∂volume.restrict Ω, (A x).IsHermitian) :
    ∀ x ∈ K.closedSet, (A x)ᵀ = A x := by
  have hae_K : ∀ᵐ x ∂volume.restrict K.openSet, (A x).IsHermitian :=
    hae.filter_mono (ae_mono (Measure.restrict_mono hK le_rfl))
  have hopen_zero : ∀ i j : Fin m, ∀ x ∈ K.openSet, A x j i - A x i j = 0 := by
    intro i j
    have hcont_ij : ContinuousOn (fun x ↦ A x j i - A x i j) K.closedSet :=
      (continuousOn_pi.1 ((continuousOn_pi.1 hcont) j) i).sub
        (continuousOn_pi.1 ((continuousOn_pi.1 hcont) i) j)
    have hae_ij : ∀ᵐ x ∂volume.restrict K.openSet, A x j i - A x i j = 0 := by
      filter_upwards [hae_K] with x hx
      have hji : A x j i = A x i j := by simpa [Matrix.IsHermitian] using hx.apply i j
      rw [hji, sub_self]
    have hsq_int : IntegrableOn (fun x ↦ (A x j i - A x i j) ^ 2) K.openSet :=
      K.integrableOn_openSet_of_continuousOn (hcont_ij.pow 2)
    have hsq_zero : ∫ x in K.openSet, (A x j i - A x i j) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_ij] with x hx
      simp [hx]
    have hopen_sq : ∀ x ∈ K.openSet, (A x j i - A x i j) ^ 2 = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < (A x j i - A x i j) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 K.isOpen_openSet x hx
      have hcont_at : ContinuousAt (fun y ↦ (A y j i - A y i j) ^ 2) x :=
        ((hcont_ij.pow 2).continuousWithinAt (K.openSet_subset_closedSet hx)).continuousAt
          (Filter.mem_of_superset (K.isOpen_openSet.mem_nhds hx) fun _ hy ↦
            K.openSet_subset_closedSet hy)
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.1 hcont_at
        ((A x j i - A x i j) ^ 2 / 2) (half_pos hpos)
      let r := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      have hB_sub : Metric.ball x r ⊆ K.openSet :=
        (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
      have hB_fin : volume (Metric.ball x r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
      have hB_pos : 0 < volume.real (Metric.ball x r) :=
        ENNReal.toReal_pos
          (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩).ne' hB_fin
      have hlow : ((A x j i - A x i j) ^ 2 / 2) * volume.real (Metric.ball x r) ≤
          ∫ y in Metric.ball x r, (A y j i - A y i j) ^ 2 := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        refine setIntegral_mono_on (integrableOn_const hB_fin) (hsq_int.mono_set hB_sub)
          Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
        have hdist : |(A y j i - A y i j) ^ 2 - (A x j i - A x i j) ^ 2| <
            (A x j i - A x i j) ^ 2 / 2 := by
          simpa [Real.dist_eq] using hball₂ ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _))
        linarith [(abs_lt.1 hdist).1]
      have hle := setIntegral_mono_set hsq_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hB_sub.eventuallySubset
      have hprod : 0 < ((A x j i - A x i j) ^ 2 / 2) * volume.real (Metric.ball x r) :=
        mul_pos (half_pos hpos) hB_pos
      linarith
    exact fun x hx ↦ sq_eq_zero_iff.mp (hopen_sq x hx)
  intro x hx
  ext i j
  rw [Matrix.transpose_apply]
  have hcont_ij : ContinuousOn (fun y ↦ A y j i - A y i j) K.closedSet :=
    (continuousOn_pi.1 ((continuousOn_pi.1 hcont) j) i).sub
      (continuousOn_pi.1 ((continuousOn_pi.1 hcont) i) j)
  have hzero_cl : A x j i - A x i j = 0 := by
    have hx_cl : x ∈ closure K.openSet := by rwa [K.closure_openSet]
    have : (𝓝[K.openSet] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx_cl
    have hlim : Filter.Tendsto (fun y ↦ A y j i - A y i j) (𝓝[K.openSet] x)
        (𝓝 (A x j i - A x i j)) :=
      (hcont_ij x hx).mono_left (nhdsWithin_mono _ K.openSet_subset_closedSet)
    have hlim0 : Filter.Tendsto (fun y ↦ A y j i - A y i j) (𝓝[K.openSet] x) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun y hy ↦ (hopen_zero i j y hy).symm)
    exact tendsto_nhds_unique hlim hlim0
  exact sub_eq_zero.mp hzero_cl

/-- Cellwise $C^1$ regularity of matrix fields `A : Fin d → ℝ^d → Matrix (Fin m) (Fin n) ℝ` on a
mortar mesh `M` inside domain `Ω`. -/
def IsCellwiseC1On {d m n : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ K : Cell, (M.cell K).openSet ⊆ Ω) ∧
    (∀ K : Cell, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ (M.cell K).closedSet ⊆ U ∧
        ∀ k : Fin d, ∀ r : Fin m, ∀ c : Fin n, ContDiffOn ℝ 1 (fun x ↦ A k x r c) U)

/-- Definitional characterization of `IsCellwiseC1On`. -/
theorem isCellwiseC1On_def {d m n : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ) :
    IsCellwiseC1On M Ω A ↔
      (∀ K : Cell, (M.cell K).openSet ⊆ Ω) ∧
        (∀ K : Cell, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
          IsOpen U ∧ (M.cell K).closedSet ⊆ U ∧
            ∀ k : Fin d, ∀ r : Fin m, ∀ c : Fin n, ContDiffOn ℝ 1 (fun x ↦ A k x r c) U) :=
  Iff.rfl

@[simp, grind =]
theorem isCellwiseC1On_iff {d m n : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ) :
    IsCellwiseC1On M Ω A ↔
      (∀ K : Cell, (M.cell K).openSet ⊆ Ω) ∧
        (∀ K : Cell, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
          IsOpen U ∧ (M.cell K).closedSet ⊆ U ∧
            ∀ k : Fin d, ∀ r : Fin m, ∀ c : Fin n, ContDiffOn ℝ 1 (fun x ↦ A k x r c) U) :=
  Iff.rfl

theorem IsCellwiseC1On.cell_subset {d m n : ℕ} {Cell IntMortar BdryMortar : Type*}
    {M : MortarMesh d Cell IntMortar BdryMortar} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ}
    (h : IsCellwiseC1On M Ω A) (K : Cell) : (M.cell K).openSet ⊆ Ω :=
  h.1 K

theorem IsCellwiseC1On.continuousOn_comp {d m n : ℕ} {Cell IntMortar BdryMortar : Type*}
    {M : MortarMesh d Cell IntMortar BdryMortar} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ}
    (h : IsCellwiseC1On M Ω A) (K : Cell) (k : Fin d) :
    ContinuousOn (A k) (M.cell K).closedSet := by
  obtain ⟨U, _, hKU, hcd⟩ := h.2 K
  exact continuousOn_pi.2 fun r ↦ continuousOn_pi.2 fun c ↦ (hcd k r c).continuousOn.mono hKU

theorem IsCellwiseC1On.continuousOn_normalFlux {d m n : ℕ} {Cell IntMortar BdryMortar : Type*}
    {M : MortarMesh d Cell IntMortar BdryMortar} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ}
    (h : IsCellwiseC1On M Ω A) (K : Cell) (f : Fin (M.cell K).numFacets) :
    ContinuousOn (fun x ↦ normalFluxOp (fun k ↦ A k x) ((M.cell K).normal f))
      (M.cell K).closedSet := by
  simp only [normalFluxOp_def]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦
    (h.continuousOn_comp K k).const_smul (((M.cell K).normal f) k)

theorem IsCellwiseC1On.continuousOn_absNormalFlux {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
    {M : MortarMesh d Cell IntMortar BdryMortar} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (h : IsCellwiseC1On M Ω A) (K : Cell) (f : Fin (M.cell K).numFacets) :
    ContinuousOn (fun x ↦ CFC.abs (normalFluxOp (fun k ↦ A k x) ((M.cell K).normal f)))
      (M.cell K).closedSet :=
  continuous_cfc_abs_matrix.comp_continuousOn (h.continuousOn_normalFlux K f)

/-- Integrability of `(M x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x` on `K.openSet` for bounded
measurable matrix field `M` on `Ω ⊇ K.openSet`. -/
theorem integrableOn_matMul_evalPolyVec {d deg m n : ℕ} (K : PolyhedralCell d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hK : K.openSet ⊆ Ω)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ}
    (hmeas : AEStronglyMeasurable M (volume.restrict Ω))
    (hbdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖M x‖ ≤ C)
    (u : PolyVec d deg n) (w : PolyVec d deg m) :
    IntegrableOn (fun x ↦ (M x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x) K.openSet := by
  obtain ⟨C, hC⟩ := hbdd
  have hM_K : AEStronglyMeasurable M (volume.restrict K.openSet) :=
    hmeas.mono_measure (Measure.restrict_mono hK le_rfl)
  have hu_cont : Continuous (evalPolyVec u) := (contDiff_evalPolyVec (n := 0) u).continuous
  have hw_cont : Continuous (evalPolyVec w) := (contDiff_evalPolyVec (n := 0) w).continuous
  have hmeas_dot : AEStronglyMeasurable
      (fun x ↦ (M x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x) (volume.restrict K.openSet) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin m)) fun i _ ↦ ?_
    refine (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun j _ ↦ ?_).mul
      ((continuous_apply i).comp hw_cont).aestronglyMeasurable
    have hMij : AEStronglyMeasurable (fun x ↦ M x i j) (volume.restrict K.openSet) :=
      (((continuous_apply j).comp (continuous_apply i) :
        Continuous (fun X : Matrix (Fin m) (Fin n) ℝ ↦ X i j))).comp_aestronglyMeasurable hM_K
    exact hMij.mul ((continuous_apply j).comp hu_cont).aestronglyMeasurable
  obtain ⟨Cu, hCu⟩ := K.isCompact_closedSet.exists_bound_of_continuousOn hu_cont.continuousOn
  obtain ⟨Cw, hCw⟩ := K.isCompact_closedSet.exists_bound_of_continuousOn hw_cont.continuousOn
  let B : ℝ := (Fintype.card (Fin m) : ℝ) * (Fintype.card (Fin n) : ℝ) * max C 0 * Cu * Cw
  have hbdd_K : ∀ᵐ x ∂volume.restrict K.openSet,
      ‖(M x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x‖ ≤ B := by
    have hC_K : ∀ᵐ x ∂volume.restrict K.openSet, ‖M x‖ ≤ C :=
      hC.filter_mono (ae_mono (Measure.restrict_mono hK le_rfl))
    filter_upwards [ae_restrict_mem K.isOpen_openSet.measurableSet, hC_K] with x hx hxC
    have hxcl := K.openSet_subset_closedSet hx
    have hux : ∀ j : Fin n, |evalPolyVec u x j| ≤ Cu := fun j ↦
      (norm_le_pi_norm (evalPolyVec u x) j).trans (hCu x hxcl)
    have hwx : ∀ i : Fin m, |evalPolyVec w x i| ≤ Cw := fun i ↦
      (norm_le_pi_norm (evalPolyVec w x) i).trans (hCw x hxcl)
    have hCu_nn : 0 ≤ Cu := (norm_nonneg (evalPolyVec u x)).trans (hCu x hxcl)
    have hCw_nn : 0 ≤ Cw := (norm_nonneg (evalPolyVec w x)).trans (hCw x hxcl)
    have hMx : ∀ i j, |M x i j| ≤ max C 0 := fun i j ↦
      ((Matrix.norm_apply_le_norm (M x)).trans hxC).trans (le_max_left C 0)
    rw [Real.norm_eq_abs]
    calc |∑ i : Fin m, (∑ j : Fin n, M x i j * evalPolyVec u x j) * evalPolyVec w x i|
        ≤ ∑ i : Fin m, |(∑ j : Fin n, M x i j * evalPolyVec u x j) * evalPolyVec w x i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |∑ j : Fin n, M x i j * evalPolyVec u x j| * |evalPolyVec w x i| := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin m, (∑ j : Fin n, |M x i j| * |evalPolyVec u x j|) * |evalPolyVec w x i| := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ (abs_mul _ _).le)) (abs_nonneg _)
      _ ≤ ∑ _i : Fin m, (∑ _j : Fin n, max C 0 * Cu) * Cw := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul (hMx i j) (hux j) (abs_nonneg _)
              (le_max_right C 0))
            (hwx i) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (le_max_right C 0) hCu_nn)
      _ = B := by simp [B, mul_assoc]
  have hfin : volume K.openSet < ⊤ :=
    (measure_mono K.openSet_subset_closedSet).trans_lt K.isCompact_closedSet.measure_lt_top
  exact IntegrableOn.of_bound hfin hmeas_dot B hbdd_K

/-- Integrated `(A.4)` coercivity inequality for `OneFieldFriedrichs` over `VolumeSpace`. -/
theorem oneField_coercivity_integral {d m : ℕ} {Cell IntMortar BdryMortar : Type*} [Fintype Cell]
    {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)} (hsub : ∀ K : Cell, (M.cell K).openSet ⊆ sys.Ω)
    {μ₀ : ℝ}
    (hcoerc : ∀ᵐ x ∂volume.restrict sys.Ω, ∀ v : Fin m → ℝ,
      2 * μ₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ v))
    (z : VolumeSpace M m) :
    2 * μ₀ * meshL2Inner M (fun K ↦ evalPolyVec (z K)) (fun K ↦ evalPolyVec (z K)) ≤
      meshL2Inner M
        (fun K x ↦ (sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ evalPolyVec (z K) x)
        (fun K ↦ evalPolyVec (z K)) := by
  rw [meshL2Inner_def, meshL2Inner_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun K _ ↦ ?_
  have hmeas_mat : AEStronglyMeasurable (fun x ↦ sys.G x + (sys.G x)ᵀ + matDiv sys.A x)
      (volume.restrict sys.Ω) := by
    have hGt : AEStronglyMeasurable (fun x ↦ (sys.G x)ᵀ) (volume.restrict sys.Ω) :=
      (continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply i).comp (continuous_apply j) :
        Continuous (Matrix.transpose : Matrix (Fin m) (Fin m) ℝ →
          Matrix (Fin m) (Fin m) ℝ)).comp_aestronglyMeasurable sys.G_meas
    exact (sys.G_meas.add hGt).add (aestronglyMeasurable_matDiv sys.A _)
  have hbdd_mat : ∃ C, ∀ᵐ x ∂volume.restrict sys.Ω,
      ‖sys.G x + (sys.G x)ᵀ + matDiv sys.A x‖ ≤ C := by
    obtain ⟨CG, hG⟩ := sys.G_bdd
    obtain ⟨CA, hA⟩ := sys.divA_bdd
    refine ⟨CG + CG + CA, ?_⟩
    filter_upwards [hG, hA] with x hxG hxA
    have hGt : ‖(sys.G x)ᵀ‖ ≤ CG := by simpa only [Matrix.norm_transpose] using hxG
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hxG hGt)) hxA)
  have hint_lhs : IntegrableOn (fun x ↦ 2 * μ₀ * (evalPolyVec (z K) x ⬝ᵥ evalPolyVec (z K) x))
      (M.cell K).openSet := by
    have hcont_z : ContinuousOn (fun x ↦ evalPolyVec (z K) x ⬝ᵥ evalPolyVec (z K) x)
        (M.cell K).closedSet :=
      ((contDiff_evalPolyVec (n := 0) (z K)).continuous.dotProduct
        (contDiff_evalPolyVec (n := 0) (z K)).continuous).continuousOn
    exact ((M.cell K).integrableOn_openSet_of_continuousOn hcont_z).const_mul _
  have hint_rhs : IntegrableOn
      (fun x ↦ evalPolyVec (z K) x ⬝ᵥ ((sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ
        evalPolyVec (z K) x)) (M.cell K).openSet := by
    simpa only [dotProduct_comm] using
      integrableOn_matMul_evalPolyVec (M.cell K) (hsub K) hmeas_mat hbdd_mat (z K) (z K)
  have hae_K : ∀ᵐ x ∂volume.restrict (M.cell K).openSet,
      2 * μ₀ * (evalPolyVec (z K) x ⬝ᵥ evalPolyVec (z K) x) ≤
        evalPolyVec (z K) x ⬝ᵥ
          ((sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ evalPolyVec (z K) x) := by
    filter_upwards [hcoerc.filter_mono (ae_mono (Measure.restrict_mono (hsub K) le_rfl))]
      with x hx
    exact hx (evalPolyVec (z K) x)
  rw [cellL2Inner_def, cellL2Inner_def, ← integral_const_mul]
  calc ∫ x in (M.cell K).openSet, 2 * μ₀ * (evalPolyVec (z K) x ⬝ᵥ evalPolyVec (z K) x)
      ≤ ∫ x in (M.cell K).openSet, evalPolyVec (z K) x ⬝ᵥ
          ((sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ evalPolyVec (z K) x) :=
        integral_mono_ae hint_lhs hint_rhs hae_K
    _ = ∫ x in (M.cell K).openSet, ((sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ
          evalPolyVec (z K) x) ⬝ᵥ evalPolyVec (z K) x :=
        setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet fun _ _ ↦ dotProduct_comm _ _

end RegularityAndIntegrability

/-! ### 4. Finite-Dimensional Bilinear Form Duality -/

section BilinearDuality

/-- On a finite-dimensional real vector space `V`, any left-separating bilinear form `B` is
nondegenerate (`B.Nondegenerate`). -/
theorem bilinForm_nondegenerate_of_separatingLeft {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V}
    (hsep : ∀ x : V, (∀ y : V, B x y = 0) → x = 0) : B.Nondegenerate := by
  have hker : LinearMap.ker B = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun x hx ↦ hsep x fun y ↦ congrFun (congrArg DFunLike.coe hx) y
  have hleft : B.SeparatingLeft := LinearMap.separatingLeft_iff_ker_eq_bot.mpr hker
  let e : V ≃ₗ[ℝ] Module.Dual ℝ V :=
    B.linearEquivOfInjective (LinearMap.ker_eq_bot.mp hker) Subspace.dual_finrank_eq.symm
  have hright : B.SeparatingRight := by
    intro y hy
    refine (Module.forall_dual_apply_eq_zero_iff ℝ y).mp fun φ ↦ ?_
    calc φ y = e (e.symm φ) y :=
          (congrFun (congrArg DFunLike.coe (e.apply_symm_apply φ)) y).symm
      _ = B (e.symm φ) y := rfl
      _ = 0 := hy (e.symm φ)
  exact ⟨hleft, hright⟩

/-- **Primal and adjoint finite-dimensional well-posedness**: if `B` is a bilinear form on a
finite-dimensional real space `V` such that `∀ z, (∀ w, B z w = 0) → z = 0`, then both the
primal equation `B z w = rhs w` and the adjoint equation `B δz ψ = rhs δz` admit unique
solutions for every linear functional `rhs : Module.Dual ℝ V`. -/
theorem existsUnique_primal_and_adjoint_of_ker_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V}
    (hker : ∀ z : V, (∀ w : V, B z w = 0) → z = 0) :
    (∀ rhs : Module.Dual ℝ V, ∃! z : V, ∀ w : V, B z w = rhs w) ∧
      (∀ rhs : Module.Dual ℝ V, ∃! ψ : V, ∀ δz : V, B δz ψ = rhs δz) := by
  have hB : B.Nondegenerate := bilinForm_nondegenerate_of_separatingLeft hker
  constructor
  · intro rhs
    refine ⟨(B.toDual hB).symm rhs, fun w ↦ B.apply_toDual_symm_apply rhs w, fun z hz ↦ ?_⟩
    exact sub_eq_zero.mp (hker (z - (B.toDual hB).symm rhs) fun w ↦ by
      rw [LinearMap.BilinForm.sub_left, hz w, B.apply_toDual_symm_apply rhs w, sub_self])
  · intro rhs
    refine ⟨(B.flip.toDual hB.flip).symm rhs,
      fun δz ↦ B.flip.apply_toDual_symm_apply rhs δz, fun ψ hψ ↦ ?_⟩
    exact sub_eq_zero.mp (hB.2 (ψ - (B.flip.toDual hB.flip).symm rhs) fun δz ↦ by
      rw [LinearMap.BilinForm.sub_right, hψ δz, ← LinearMap.BilinForm.flip_apply (A := B),
        B.flip.apply_toDual_symm_apply rhs δz, sub_self])

end BilinearDuality

/-! ### 5. Local Vanishing and Constant-Solution Lemmas -/

section VanishingLemmas

open scoped RealInnerProductSpace

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- If `P` is continuous and pointwise positive definite in quadratic form on `M.mortarGeom e`,
then vanishing of `M.mortarL2Inner e (fun x ↦ P x.1 *ᵥ u.1 x) u.1` forces `u = 0` in
`M.TraceSpace e m`. -/
theorem eq_zero_on_mortar_of_continuous_quadPos (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (P : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs_comp : IsCompact s) (hs_sub : M.mortarGeom e ⊆ s)
    (hP_cont : ContinuousOn P s)
    (hP_nn : ∀ x ∈ M.mortarGeom e, IsQuadNonneg (P x))
    (hP_pos : ∀ x ∈ M.mortarGeom e, ∀ v : Fin m → ℝ, v ⬝ᵥ (P x *ᵥ v) = 0 → v = 0)
    (u : M.TraceSpace e m)
    (hzero : M.mortarL2Inner e (fun x ↦ P x.1 *ᵥ u.1 x) u.1 = 0) : u = 0 := by
  obtain ⟨p, hp⟩ := (M.mem_traceSpace_iff).1 u.2
  let ν := M.mortarNormal e
  let c := M.mortarOffset e
  let ι : (ℝ ∙ ν)ᗮ → EuclideanSpace ℝ (Fin d) := fun y ↦ c • ν + (y : EuclideanSpace ℝ (Fin d))
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (P x *ᵥ evalPolyVec p x) ⬝ᵥ evalPolyVec p x
  have hsub_hyp : M.mortarGeom e ⊆ {x | ⟪x, ν⟫ = c} :=
    (M.mortarGeom_subset e).trans ((M.cell (M.mortarCell e)).facet_subset_hyperplane _)
  have hν : ‖ν‖ = 1 := (M.cell (M.mortarCell e)).unit_normal (M.mortarFacet e)
  have hφ_cont : ContinuousOn φ s := by
    have hmul : ContinuousOn (fun x ↦ P x *ᵥ evalPolyVec p x) s :=
      continuousOn_pi.2 fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
        ((continuousOn_pi.1 ((continuousOn_pi.1 hP_cont) i) j).mul
          (continuousOn_pi.1 (contDiff_evalPolyVec (n := 0) p).continuous.continuousOn j))
    exact continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuousOn_pi.1 hmul i).mul
        (continuousOn_pi.1 (contDiff_evalPolyVec (n := 0) p).continuous.continuousOn i))
  have hφ_nn : ∀ x ∈ M.mortarGeom e, 0 ≤ φ x := fun x hx ↦ by
    simpa only [φ, dotProduct_comm] using hP_nn x hx (evalPolyVec p x)
  have hrest : ∫ x in M.mortarGeom e, φ x ∂μHE[d - 1] = 0 := by
    have heq_in : M.mortarL2Inner e (fun x ↦ P x.1 *ᵥ u.1 x) u.1 =
        M.mortarL2Inner e (fun x ↦ (fun y ↦ P y *ᵥ evalPolyVec p y) x.1)
          (fun x ↦ evalPolyVec p x.1) := by
      simp only [MortarMesh.mortarL2Inner_def]
      congr 1
      ext x
      simp [hp x]
    rw [heq_in, M.mortarL2Inner_restrict e (fun y ↦ P y *ᵥ evalPolyVec p y)
      (evalPolyVec p)] at hzero
    exact hzero
  have hmmap : Measure.map ι (volume : Measure (ℝ ∙ ν)ᗮ) =
      μHE[d - 1].restrict {x | ⟪x, ν⟫ = c} := by
    have hm := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c
    simp only [finrank_euclideanSpace_fin] at hm
    exact hm.symm
  have hind_int : ∫ y in ι ⁻¹' M.mortarGeom e, φ (ι y) = 0 := by
    have hset_eq : ∫ x in M.mortarGeom e, φ x ∂μHE[d - 1] =
        ∫ x in {x | ⟪x, ν⟫ = c}, (M.mortarGeom e).indicator φ x ∂μHE[d - 1] := by
      rw [setIntegral_indicator (M.mortarGeom_measurable e), Set.inter_eq_right.mpr hsub_hyp]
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
    rw [← hemb.integrableOn_map_iff, IntegrableOn, hmmap,
      Measure.restrict_restrict (M.mortarGeom_measurable e), Set.inter_eq_left.mpr hsub_hyp]
    exact hφ_cont.integrableOn_of_subset_isCompact hs_comp (M.mortarGeom_measurable e) hs_sub
      (M.mortarGeom_measure_lt_top e).ne
  have hmdata := M.mortarGeom_nondeg e
  obtain ⟨p₀, r₀, hr₀, hball₀⟩ := hmdata
  have hp₀_mem : p₀ ∈ M.mortarGeom e := by
    simpa using hball₀ 0 (Submodule.zero_mem _) (by simpa using hr₀)
  have hp₀_hyp : ⟪p₀, ν⟫ = c :=
    ((M.cell (M.mortarCell e)).facet_subset_hyperplane (M.mortarFacet e))
      (M.mortarGeom_subset e hp₀_mem)
  have hy₀_mem : p₀ - c • ν ∈ (ℝ ∙ ν)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν, hp₀_hyp]
    ring
  let y₀ : (ℝ ∙ ν)ᗮ := ⟨p₀ - c • ν, hy₀_mem⟩
  have hB_sub : Metric.ball y₀ r₀ ⊆ ι ⁻¹' M.mortarGeom e := fun y hy ↦ by
    have hadd : ι y = p₀ + ((y - y₀ : (ℝ ∙ ν)ᗮ) : EuclideanSpace ℝ (Fin d)) := by
      simp only [ι, y₀, Submodule.coe_sub]; abel
    rw [Set.mem_preimage, hadd]
    exact hball₀ _ (y - y₀).2 (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hB_zero : ∫ y in Metric.ball y₀ r₀, φ (ι y) = 0 := by
    have h1 : 0 ≤ ∫ y in Metric.ball y₀ r₀, φ (ι y) :=
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y hy ↦ hφ_nn (ι y) (hB_sub hy)
    have h2 : ∫ y in Metric.ball y₀ r₀, φ (ι y) ≤ ∫ y in ι ⁻¹' M.mortarGeom e, φ (ι y) := by
      refine setIntegral_mono_set hpre_int ?_ hB_sub.eventuallySubset
      refine ae_restrict_of_forall_mem (measurableSet_preimage
        (TauCeti.isometry_smul_add_coe c).continuous.measurable (M.mortarGeom_measurable e))
        fun y hy ↦ hφ_nn (ι y) hy
    linarith
  have hvanish_B : ∀ y ∈ Metric.ball y₀ r₀, φ (ι y) = 0 := by
    intro y hy
    by_contra hne
    have hpos : 0 < φ (ι y) := lt_of_le_of_ne (hφ_nn (ι y) (hB_sub hy)) (Ne.symm hne)
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball y hy
    have hcont_ι : ContinuousOn (fun z ↦ φ (ι z)) (Metric.ball y₀ r₀) :=
      (hφ_cont.mono hs_sub).comp (TauCeti.isometry_smul_add_coe c).continuous.continuousOn hB_sub
    have hcont_at : ContinuousAt (fun z ↦ φ (ι z)) y :=
      (hcont_ι.continuousWithinAt hy).continuousAt (Metric.isOpen_ball.mem_nhds hy)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.1 hcont_at (φ (ι y) / 2) (half_pos hpos)
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hsub_y : Metric.ball y r ⊆ Metric.ball y₀ r₀ :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
    have hfin_y : volume (Metric.ball y r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    have hpos_y : 0 < volume.real (Metric.ball y r) :=
      ENNReal.toReal_pos
        (Metric.isOpen_ball.measure_pos volume ⟨y, Metric.mem_ball_self hr⟩).ne' hfin_y
    have hlow : (φ (ι y) / 2) * volume.real (Metric.ball y r) ≤
        ∫ z in Metric.ball y r, φ (ι z) := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const hfin_y)
        ((hpre_int.mono_set hB_sub).mono_set hsub_y) Metric.isOpen_ball.measurableSet fun z hz ↦ ?_
      have hdist : |φ (ι z) - φ (ι y)| < φ (ι y) / 2 := by
        simpa [Real.dist_eq] using hball₂ ((Metric.mem_ball.1 hz).trans_le (min_le_right _ _))
      linarith [(abs_lt.1 hdist).1]
    have hle : ∫ z in Metric.ball y r, φ (ι z) ≤ ∫ z in Metric.ball y₀ r₀, φ (ι z) := by
      refine setIntegral_mono_set (hpre_int.mono_set hB_sub) ?_ hsub_y.eventuallySubset
      exact ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet
        fun z hz ↦ hφ_nn (ι z) (hB_sub hz)
    have hprod : 0 < (φ (ι y) / 2) * volume.real (Metric.ball y r) :=
      mul_pos (half_pos hpos) hpos_y
    linarith
  apply Subtype.ext
  ext x j
  have hy_mem : x.1 - c • ν ∈ (ℝ ∙ ν)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν, hsub_hyp x.2]
    ring
  have hι_ana : AnalyticOnNhd ℝ (fun z : (ℝ ∙ ν)ᗮ ↦ polyEval (p j).1 (ι z)) Set.univ :=
    (analyticOnNhd_polyEval (p j).1).comp
      (analyticOnNhd_const.add ((Submodule.subtypeL (ℝ ∙ ν)ᗮ).analyticOnNhd Set.univ))
      fun _ _ ↦ trivial
  have hev : (fun z : (ℝ ∙ ν)ᗮ ↦ polyEval (p j).1 (ι z)) =ᶠ[𝓝 y₀] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with z hz
    have hpz := hP_pos (ι z) (hB_sub hz) (evalPolyVec p (ι z))
      (by simpa [φ, dotProduct_comm] using hvanish_B z hz)
    exact congrFun hpz j
  have hall := hι_ana.eq_of_eventuallyEq analyticOnNhd_const hev
  have hy_val : evalPolyVec p x.1 j = 0 := by
    change polyEval (p j).1 x.1 = 0
    rw [show x.1 = ι ⟨x.1 - c • ν, hy_mem⟩ by simp [ι]]
    exact congrFun hall ⟨x.1 - c • ν, hy_mem⟩
  rw [hp x, hy_val]
  rfl

/-- If `M` satisfies a uniform lower bound `0 < c₀` a.e. on `K.openSet`, then nonpositivity of
`cellL2Inner K (fun x ↦ M x *ᵥ evalPolyVec u x) (evalPolyVec u)` implies `u = 0`. -/
theorem eq_zero_on_cell_of_ae_lowerBound {d deg m : ℕ} (K : PolyhedralCell d)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ᵐ x ∂volume.restrict K.openSet, ∀ v : Fin m → ℝ,
      c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M x *ᵥ v))
    (u : PolyVec d deg m)
    (hint : IntegrableOn (fun x ↦ (M x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec u x) K.openSet)
    (hle : cellL2Inner K (fun x ↦ M x *ᵥ evalPolyVec u x) (evalPolyVec u) ≤ 0) : u = 0 := by
  have hint_u : IntegrableOn (fun x ↦ c₀ * (evalPolyVec u x ⬝ᵥ evalPolyVec u x)) K.openSet := by
    have hcont_u : ContinuousOn (fun x ↦ evalPolyVec u x ⬝ᵥ evalPolyVec u x) K.closedSet :=
      ((contDiff_evalPolyVec (n := 0) u).continuous.dotProduct
        (contDiff_evalPolyVec (n := 0) u).continuous).continuousOn
    exact (K.integrableOn_openSet_of_continuousOn hcont_u).const_mul c₀
  have hmono : c₀ * cellL2Inner K (evalPolyVec u) (evalPolyVec u) ≤
      cellL2Inner K (fun x ↦ M x *ᵥ evalPolyVec u x) (evalPolyVec u) := by
    rw [cellL2Inner_def, cellL2Inner_def, ← integral_const_mul]
    refine integral_mono_ae hint_u ?_ ?_
    · simpa only [IntegrableOn, dotProduct_comm] using hint
    · filter_upwards [hlow] with x hx
      simpa only [dotProduct_comm] using hx (evalPolyVec u x)
  have hnn := cellL2Inner_self_nonneg K (evalPolyVec u)
  have hzero : cellL2Inner K (evalPolyVec u) (evalPolyVec u) = 0 := by nlinarith
  exact (cellL2Inner_self_eq_zero_iff K u).mp hzero

/-- If all partial derivatives `pderivPolyVec k u` vanish for `u : PolyVec d deg m`, then
`u` is spatially constant (`u = constPolyVec d deg (evalPolyVec u 0)`). -/
theorem cell_constant_of_pderiv_eq_zero {d deg m : ℕ} (u : PolyVec d deg m)
    (hp : ∀ k : Fin d, pderivPolyVec k u = 0) :
    u = constPolyVec d deg (evalPolyVec u 0) := by
  have hfd : ∀ j : Fin m, ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y ↦ polyEval (u j).1 y) x = 0 := by
    intro j x
    ext v
    have hbasis : v = ∑ k : Fin d, v k • EuclideanSpace.single k (1 : ℝ) := by
      ext i
      simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
    rw [hbasis, map_sum]
    simp only [map_smul, smul_eq_mul, fderiv_polyEval_single]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : MvPolynomial.pderiv k (u j).1 = 0 := by
      have := congrArg (fun q : PolyVec d deg m ↦ (q j).1) (hp k)
      simpa [pderivPolyVec_def] using this
    rw [hk0, polyEval_zero, mul_zero]
  ext j : 1
  apply Subtype.ext
  apply MvPolynomial.funext
  intro y
  have hconst : polyEval (u j).1 (WithLp.toLp 2 y) = polyEval (u j).1 0 :=
    is_const_of_fderiv_eq_zero ((contDiff_polyEval (n := 1) (u j).1).differentiable one_ne_zero)
      (hfd j) (WithLp.toLp 2 y) 0
  simpa [constPolyVec_def, polyEval_def, evalPolyVec_apply] using hconst

/-- A constant function `fun _ ↦ c` whose mortar `L²` inner product vanishes on nonempty mortar
`M.mortarGeom e` must satisfy `c = 0`. -/
theorem constPolyVec_eq_zero_of_mortarL2Inner_eq_zero
    (M : MortarMesh d Cell IntMortar BdryMortar) (e : IntMortar ⊕ BdryMortar)
    {c : Fin m → ℝ}
    (hzero : M.mortarL2Inner e (fun _ ↦ c) (fun _ ↦ c) = 0) : c = 0 := by
  let pc : PolyVec d (M.mortarDeg e) m := constPolyVec d (M.mortarDeg e) c
  let u : M.TraceSpace e m := ⟨fun _ ↦ c, (M.mem_traceSpace_iff).2 ⟨pc, fun _ ↦ by
    simp [pc]⟩⟩
  have hu : u = 0 := (M.mortarL2Inner_self_eq_zero_iff e u).mp hzero
  obtain ⟨p₀, hp₀⟩ := M.mortarGeom_nonempty e
  ext j
  exact congrFun (congrArg (fun v : M.TraceSpace e m ↦ v.1 ⟨p₀, hp₀⟩) hu) j

end VanishingLemmas

end Papers.arxiv_2304_03690
