module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Xu, Shangyou Zhang, "A family of
   stabilizer-free virtual elements on triangular meshes", arXiv:2309.09660,
   https://arxiv.org/abs/2309.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09660.MacroElement
public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Boundary-Trace Bridge, Boundary Elimination, and Global Gluing for Stabilizer-Free VEM

This module formalizes the local-to-global Sobolev boundary-trace bridge, homogeneous Dirichlet
boundary elimination, and edge-wise gluing of the stabilizer-free Hsieh–Clough–Tocher (HCT)
gradient projection $\Pi_h^\nabla$ from Sections 1–2 of Xu–Zhang (`arXiv:2309.09660`).

## Main declarations

* **Simplicial frontier & facet traces**: `hctPolyOpen`, `hctFrontierTrace`, `hctFacetTrace`,
  `hctFrontierTrace_ae_eq_of_continuousOn`, `hctFrontierTrace_eq_zero_iff_mem_w1p0Submodule`,
  `hausdorffMeasure_edgeParam_Ioo_pos`, `eq_zero_of_continuousOn_simplexFace_ae_eq_zero`,
  `boundaryPolyToL2`, `boundaryPolyToL2_injective`, `boundaryPolyToL2_hctBoundaryTrace`.
* **Local VEM space $\tilde{V}_k(K)$**: `laplacianPolySubmodule`, `HasWeakLaplacian`,
  `localVemSpace`, `vemLocalTrace`, `vemLocalLaplacian`, `localVemSpaceEquiv`,
  `localHctGradInterp_injective_on_localVemSpace`.

## Source correspondence

`main.tex` (`arXiv:2309.09660`): `\label{t-V-h}`,
`\label{V-h}`, `\label{d-e}`, `\label{l-e}`, `\label{p-p}`, `\label{p-u-0}`, `\label{u-p-k}`,
`\label{l-e1}`, and `\label{p-k-2}`.
-/

public section

namespace Papers.arxiv_2309_09660

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace FiniteElement
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian
open scoped Polynomial RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2

/-! ### 1. Simplicial Frontier Trace and Edge-Measure Injectivity -/

section SimplicialFrontierTrace

/-- Open convex polyhedron `Opens Vec2` representing `interior K.closedInterior`. -/
@[expose] noncomputable def hctPolyOpen (K : Tri2) : Opens Vec2 :=
  TauCeti.openPolyhedronOpens (simplexOutwardNormal K) (simplexFacetThreshold K)

theorem coe_hctPolyOpen (K : Tri2) :
    (hctPolyOpen K : Set Vec2) = interior K.closedInterior :=
  (interior_closedInterior_eq_openPolyhedron K).symm

theorem hctPolyOpen_le_hctOpen (K : Tri2) : hctPolyOpen K ≤ hctOpen K :=
  (interior_closedInterior_eq_openPolyhedron K).symm.subset

theorem hctOpen_le_hctPolyOpen (K : Tri2) : hctOpen K ≤ hctPolyOpen K :=
  (interior_closedInterior_eq_openPolyhedron K).subset

/-- Transport `TauCeti.W1p volume (hctOpen K) 2 →L[ℝ] TauCeti.W1p volume (hctPolyOpen K) 2`. -/
@[expose] noncomputable def hctToPolyW1p (K : Tri2) :
    TauCeti.W1p volume (hctOpen K) 2 →L[ℝ] TauCeti.W1p volume (hctPolyOpen K) 2 :=
  TauCeti.W1p.restrictL (hctPolyOpen_le_hctOpen K)

/-- Transport `TauCeti.W1p volume (hctPolyOpen K) 2 →L[ℝ] TauCeti.W1p volume (hctOpen K) 2`. -/
@[expose] noncomputable def polyToHctW1p (K : Tri2) :
    TauCeti.W1p volume (hctPolyOpen K) 2 →L[ℝ] TauCeti.W1p volume (hctOpen K) 2 :=
  TauCeti.W1p.restrictL (hctOpen_le_hctPolyOpen K)

theorem hctToPolyW1p_def (K : Tri2) :
    hctToPolyW1p K = TauCeti.W1p.restrictL (hctPolyOpen_le_hctOpen K) := rfl

theorem polyToHctW1p_def (K : Tri2) :
    polyToHctW1p K = TauCeti.W1p.restrictL (hctOpen_le_hctPolyOpen K) := rfl

theorem polyToHctW1p_hctToPolyW1p (K : Tri2) (u : TauCeti.W1p volume (hctOpen K) 2) :
    polyToHctW1p K (hctToPolyW1p K u) = u := by
  rw [polyToHctW1p_def, hctToPolyW1p_def, TauCeti.W1p.restrictL_restrictL,
    TauCeti.W1p.restrictL_self]

theorem hctToPolyW1p_polyToHctW1p (K : Tri2) (w : TauCeti.W1p volume (hctPolyOpen K) 2) :
    hctToPolyW1p K (polyToHctW1p K w) = w := by
  rw [polyToHctW1p_def, hctToPolyW1p_def, TauCeti.W1p.restrictL_restrictL,
    TauCeti.W1p.restrictL_self]

private lemma hctToPolyW1p_mem_w1p0Submodule_iff (K : Tri2)
    (u : TauCeti.W1p volume (hctOpen K) 2) :
    hctToPolyW1p K u ∈ TauCeti.w1p0Submodule volume (hctPolyOpen K) 2 ↔
      u ∈ TauCeti.w1p0Submodule volume (hctOpen K) 2 := by
  constructor
  · intro hw
    have hclosed : IsClosed {v : TauCeti.W1p volume (hctPolyOpen K) 2 |
        polyToHctW1p K v ∈ TauCeti.w1p0Submodule volume (hctOpen K) 2} :=
      (TauCeti.w1p0Submodule volume (hctOpen K) 2).isClosed.preimage (polyToHctW1p K).continuous
    have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hw
    · rw [mem_ofPred_eq, polyToHctW1p_hctToPolyW1p] at hmem
      exact hmem
    · let φ' : 𝓓(hctOpen K, ℝ) :=
        ⟨φ.1, φ.contDiff, φ.hasCompactSupport,
          φ.tsupport_subset.trans (coe_hctPolyOpen K).le⟩
      have heq : polyToHctW1p K (TauCeti.W1p.ofTestFunctionₗ volume (hctPolyOpen K) 2 φ) =
          TauCeti.W1p.ofTestFunctionₗ volume (hctOpen K) 2 φ' := by
        rw [polyToHctW1p_def]
        exact TauCeti.W1p.ext_value <| Lp.ext <|
          (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (hctOpen_le_hctPolyOpen K) φ).trans
            (TauCeti.W1p.value_ofTestFunctionₗ_ae φ').symm
      rw [mem_ofPred_eq, heq]
      exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ'
  · intro hu
    have hclosed : IsClosed {v : TauCeti.W1p volume (hctOpen K) 2 |
        hctToPolyW1p K v ∈ TauCeti.w1p0Submodule volume (hctPolyOpen K) 2} :=
      (TauCeti.w1p0Submodule volume (hctPolyOpen K) 2).isClosed.preimage (hctToPolyW1p K).continuous
    refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hu
    let φ' : 𝓓(hctPolyOpen K, ℝ) :=
      ⟨φ.1, φ.contDiff, φ.hasCompactSupport,
        φ.tsupport_subset.trans (interior_closedInterior_eq_openPolyhedron K).le⟩
    have heq : hctToPolyW1p K (TauCeti.W1p.ofTestFunctionₗ volume (hctOpen K) 2 φ) =
        TauCeti.W1p.ofTestFunctionₗ volume (hctPolyOpen K) 2 φ' := by
      rw [hctToPolyW1p_def]
      exact TauCeti.W1p.ext_value <| Lp.ext <|
        (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (hctPolyOpen_le_hctOpen K) φ).trans
          (TauCeti.W1p.value_ofTestFunctionₗ_ae φ').symm
    rw [mem_ofPred_eq, heq]
    exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ'

theorem hctPolyOpen_isBounded (K : Tri2) :
    Bornology.IsBounded
      (TauCeti.openPolyhedron (simplexOutwardNormal K) (simplexFacetThreshold K)) :=
  interior_closedInterior_eq_openPolyhedron K ▸ isBounded_interior_closedInterior K

private lemma hctFrontier_measure_eq (K : Tri2) :
    ((μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)) =
      (μHE[Module.finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (frontier (TauCeti.openPolyhedron (simplexOutwardNormal K) (simplexFacetThreshold K))) := by
  rw [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl,
    ← interior_closedInterior_eq_openPolyhedron K, frontier_closedInterior_eq_frontier_interior K]

private lemma hctFacet_measure_eq (K : Tri2) (i : Fin 3) :
    ((μHE[1] : Measure Vec2).restrict (simplexFace K i)) =
      (μHE[Module.finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (TauCeti.polyhedronFacet (simplexOutwardNormal K) (simplexFacetThreshold K) i) := by
  rw [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl, simplexFace_eq_polyhedronFacet]

/-- Continuous linear frontier trace `W^{1,2}(interior K) →L[ℝ] L^2(∂K, μHE[1])`. -/
@[expose] noncomputable def hctFrontierTrace (K : Tri2) :
    TauCeti.W1p volume (hctOpen K) 2 →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by rw [one_smul, hctFrontier_measure_eq K])).comp <|
    (TauCeti.W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top
      (hctPolyOpen_isBounded K)).comp (hctToPolyW1p K)

theorem hctFrontierTrace_def (K : Tri2) (u : TauCeti.W1p volume (hctOpen K) 2) :
    hctFrontierTrace K u =
      Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
        (by rw [one_smul, hctFrontier_measure_eq K])
        (TauCeti.W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top
          (hctPolyOpen_isBounded K) (hctToPolyW1p K u)) := rfl

theorem hctFrontierTrace_ae_eq_polyhedronFrontierTrace (K : Tri2)
    (u : TauCeti.W1p volume (hctOpen K) 2) :
    (hctFrontierTrace K u : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)]
      TauCeti.W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top (hctPolyOpen_isBounded K)
        (hctToPolyW1p K u) := by
  rw [hctFrontierTrace_def]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ _

theorem hctFrontierTrace_eq_zero_iff_polyhedronFrontierTrace_eq_zero (K : Tri2)
    (u : TauCeti.W1p volume (hctOpen K) 2) :
    hctFrontierTrace K u = 0 ↔
      TauCeti.W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top (hctPolyOpen_isBounded K)
        (hctToPolyW1p K u) = 0 := by
  refine ⟨fun h0 ↦ Lp.ext ?_, fun h0 ↦ by rw [hctFrontierTrace_def, h0, map_zero]⟩
  have hae : (hctFrontierTrace K u : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)] 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mp h0
  have hae_poly : (TauCeti.W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top
        (hctPolyOpen_isBounded K) (hctToPolyW1p K u) : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)] 0 :=
    (hctFrontierTrace_ae_eq_polyhedronFrontierTrace K u).symm.trans hae
  rw [hctFrontier_measure_eq K] at hae_poly
  exact hae_poly.trans (Lp.coeFn_zero ℝ 2 _).symm

/-- Classical consistency of `hctFrontierTrace K`: if `u` agrees a.e. on `interior K.closedInterior`
with a function `f` continuous on `K.closedInterior`, then `hctFrontierTrace K u =ᵐ f` on `∂K`. -/
theorem hctFrontierTrace_ae_eq_of_continuousOn (K : Tri2)
    {u : TauCeti.W1p volume (hctOpen K) 2} {f : Vec2 → ℝ}
    (hf : ContinuousOn f K.closedInterior)
    (hu : (TauCeti.W1p.value u : Vec2 → ℝ) =ᵐ[volume.restrict (hctOpen K)] f) :
    (hctFrontierTrace K u : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)] f := by
  have hf_poly : ContinuousOn f
      (closure (TauCeti.openPolyhedron (simplexOutwardNormal K) (simplexFacetThreshold K))) := by
    rwa [← interior_closedInterior_eq_openPolyhedron K, closure_interior_closedInterior K]
  have hu_poly : (TauCeti.W1p.value (hctToPolyW1p K u) : Vec2 → ℝ) =ᵐ[
      volume.restrict (TauCeti.openPolyhedron (simplexOutwardNormal K)
        (simplexFacetThreshold K))] f := by
    rw [hctToPolyW1p_def]
    exact (TauCeti.W1p.value_restrictL_ae (hctPolyOpen_le_hctOpen K) u).trans
      (ae_restrict_of_ae_restrict_of_subset (hctPolyOpen_le_hctOpen K) hu)
  have htr : (TauCeti.W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top
        (hctPolyOpen_isBounded K) (hctToPolyW1p K u) : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)] f := by
    rw [hctFrontier_measure_eq K]
    exact TauCeti.W1p.polyhedronFrontierTrace_ae_eq_of_continuousOn
      ENNReal.ofNat_ne_top (hctPolyOpen_isBounded K) hf_poly hu_poly
  exact (hctFrontierTrace_ae_eq_polyhedronFrontierTrace K u).trans htr

/-- Characterization of `W^{1,2}_0(interior K)` via `hctFrontierTrace K u = 0`. -/
theorem hctFrontierTrace_eq_zero_iff_mem_w1p0Submodule (K : Tri2)
    (u : TauCeti.W1p volume (hctOpen K) 2) :
    hctFrontierTrace K u = 0 ↔ u ∈ TauCeti.w1p0Submodule volume (hctOpen K) 2 := by
  rw [hctFrontierTrace_eq_zero_iff_polyhedronFrontierTrace_eq_zero]
  have hpoly := TauCeti.W1p.mem_w1p0Submodule_openPolyhedron_iff_polyhedronFrontierTrace_eq_zero
    (p := 2) ENNReal.ofNat_ne_top (hctPolyOpen_isBounded K) (hctToPolyW1p K u)
  exact hpoly.symm.trans (hctToPolyW1p_mem_w1p0Submodule_iff K u)

/-- Continuous linear facet trace `W^{1,2}(interior K) →L[ℝ] L^2(simplexFace K i, μHE[1])`. -/
@[expose] noncomputable def hctFacetTrace (K : Tri2) (i : Fin 3) :
    TauCeti.W1p volume (hctOpen K) 2 →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (simplexFace K i)) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
      rw [one_smul]
      exact Measure.restrict_mono (frontier_closedInterior_eq_iUnion_simplexFace K ▸
        subset_iUnion (simplexFace K) i) le_rfl)).comp (hctFrontierTrace K)

theorem hctFacetTrace_def (K : Tri2) (i : Fin 3) (u : TauCeti.W1p volume (hctOpen K) 2) :
    hctFacetTrace K i u =
      Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
        rw [one_smul]
        exact Measure.restrict_mono (frontier_closedInterior_eq_iUnion_simplexFace K ▸
          subset_iUnion (simplexFace K) i) le_rfl) (hctFrontierTrace K u) := rfl

theorem hctFacetTrace_ae_eq_hctFrontierTrace (K : Tri2) (i : Fin 3)
    (u : TauCeti.W1p volume (hctOpen K) 2) :
    (hctFacetTrace K i u : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K i)]
      hctFrontierTrace K u := by
  rw [hctFacetTrace_def]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ (hctFrontierTrace K u)

theorem hctFacetTrace_ae_eq_polyhedronFacetTrace (K : Tri2) (i : Fin 3)
    (u : TauCeti.W1p volume (hctOpen K) 2) :
    (hctFacetTrace K i u : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K i)]
      TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top (hctPolyOpen_isBounded K) i
        (hctToPolyW1p K u) := by
  have h1 := hctFacetTrace_ae_eq_hctFrontierTrace K i u
  have h2 := ae_restrict_of_ae_restrict_of_subset
    (frontier_closedInterior_eq_iUnion_simplexFace K ▸ subset_iUnion (simplexFace K) i)
    (hctFrontierTrace_ae_eq_polyhedronFrontierTrace K u)
  have h3 : (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (hctPolyOpen_isBounded K) i (hctToPolyW1p K u) : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (simplexFace K i)]
      TauCeti.W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top (hctPolyOpen_isBounded K)
        (hctToPolyW1p K u) := by
    rw [hctFacet_measure_eq K i]
    exact TauCeti.W1p.polyhedronFacetTrace_ae_eq_polyhedronFrontierTrace
      (p := 2) ENNReal.ofNat_ne_top (hctPolyOpen_isBounded K) i (hctToPolyW1p K u)
  exact (h1.trans h2).trans h3.symm

theorem hctFacetTrace_ae_eq_of_continuousOn (K : Tri2) (i : Fin 3)
    {u : TauCeti.W1p volume (hctOpen K) 2} {f : Vec2 → ℝ}
    (hf : ContinuousOn f K.closedInterior)
    (hu : (TauCeti.W1p.value u : Vec2 → ℝ) =ᵐ[volume.restrict (hctOpen K)] f) :
    (hctFacetTrace K i u : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K i)] f :=
  (hctFacetTrace_ae_eq_hctFrontierTrace K i u).trans <|
    ae_restrict_of_ae_restrict_of_subset
      (frontier_closedInterior_eq_iUnion_simplexFace K ▸ subset_iUnion (simplexFace K) i)
      (hctFrontierTrace_ae_eq_of_continuousOn K hf hu)

theorem hctFacetTrace_eq_zero_iff_mem_w1p0Submodule (K : Tri2)
    (u : TauCeti.W1p volume (hctOpen K) 2) :
    u ∈ TauCeti.w1p0Submodule volume (hctOpen K) 2 ↔ ∀ i : Fin 3, hctFacetTrace K i u = 0 := by
  rw [← hctFrontierTrace_eq_zero_iff_mem_w1p0Submodule]
  refine ⟨fun h0 i ↦ by rw [hctFacetTrace_def, h0, map_zero], fun hall ↦ Lp.ext ?_⟩
  have hae : ∀ i : Fin 3, ∀ᵐ x ∂(μHE[1] : Measure Vec2),
      x ∈ simplexFace K i → hctFrontierTrace K u x = 0 := fun i ↦ by
    have h0 := (hctFacetTrace_ae_eq_hctFrontierTrace K i u).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp (hall i))
    exact (ae_restrict_iff' (measurableSet_simplexFace K i)).mp h0
  rw [EventuallyEq, ae_restrict_iff' isClosed_frontier.measurableSet]
  filter_upwards [ae_all_iff.mpr hae,
    (ae_restrict_iff' isClosed_frontier.measurableSet).mp
      (Lp.coeFn_zero ℝ 2 ((μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)))]
    with x hx h0 hxfr
  have hxfr' := hxfr
  rw [frontier_closedInterior_eq_iUnion_simplexFace] at hxfr'
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hxfr'
  exact (hx i hxi).trans (h0 hxfr).symm

/-- Every open subinterval `(a, b)` along edge `edgeParam K i` has positive `μHE[1]` measure. -/
theorem hausdorffMeasure_edgeParam_Ioo_pos (K : Tri2) (i : Fin 3) {a b : ℝ} (hab : a < b) :
    0 < μHE[1] (edgeParam K i '' Ioo a b) := by
  let v : Vec2 := K.points (i + 2) - K.points (i + 1)
  have hv_ne : v ≠ 0 := by
    refine sub_ne_zero.mpr (K.independent.injective.ne ?_)
    fin_cases i <;> decide
  set L : ℝ := ‖v‖
  have hL : 0 < L := norm_pos_iff.mpr hv_ne
  let ι : ℝ → Vec2 := fun s ↦ K.points (i + 1) + (s / L) • v
  have hiso : Isometry ι := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, Real.dist_eq]
    have hsub : ι s - ι t = ((s - t) / L) • v := by dsimp only [ι]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne']
  have himg : edgeParam K i '' Ioo a b = ι '' Ioo (L * a) (L * b) := by
    ext y; constructor
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
      refine ⟨L * t, ⟨mul_lt_mul_of_pos_left hta hL, mul_lt_mul_of_pos_left htb hL⟩, ?_⟩
      change K.points (i + 1) + ((L * t) / L) • (K.points (i + 2) - K.points (i + 1)) =
        (1 - t) • K.points (i + 1) + t • K.points (i + 2)
      rw [mul_div_cancel_left₀ t hL.ne']; module
    · rintro ⟨s, ⟨hsa, hsb⟩, rfl⟩
      refine ⟨s / L, ⟨(lt_div_iff₀ hL).mpr (mul_comm L a ▸ hsa),
        (div_lt_iff₀ hL).mpr (mul_comm L b ▸ hsb)⟩, ?_⟩
      change (1 - s / L) • K.points (i + 1) + (s / L) • K.points (i + 2) =
        K.points (i + 1) + (s / L) • (K.points (i + 2) - K.points (i + 1))
      module
  rw [himg, hiso.euclideanHausdorffMeasure_image]
  have hdim1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [← hdim1, InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (mul_lt_mul_of_pos_left hab hL))

/-- Every open ball around a point of `simplexFace K i` intersects `simplexFace K i` in positive
`μHE[1]` measure. -/
theorem hausdorffMeasure_ball_inter_simplexFace_pos (K : Tri2) (i : Fin 3) {x : Vec2}
    (hx : x ∈ simplexFace K i) {r : ℝ} (hr : 0 < r) :
    0 < μHE[1] (Metric.ball x r ∩ simplexFace K i) := by
  obtain ⟨t₀, ht₀, rfl⟩ := (mem_simplexFace_iff_exists_edgeParam K i x).mp hx
  have hcont : Continuous (edgeParam K i) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t₀)) r hr
  let a : ℝ := max 0 (t₀ - δ / 2)
  let b : ℝ := min 1 (t₀ + δ / 2)
  have hab : a < b := by
    dsimp only [a, b]
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hsub : edgeParam K i '' Ioo a b ⊆ Metric.ball (edgeParam K i t₀) r ∩ simplexFace K i := by
    rintro _ ⟨t, ht, rfl⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨(le_max_left 0 _).trans ht.1.le,
      ht.2.le.trans (min_le_left 1 _)⟩
    have htd : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right 0 _).trans ht.1.le, ht.2.le.trans (min_le_right 1 _)]
    exact ⟨Metric.mem_ball.mpr (hball htd), edgeParam_mem_simplexFace K i ht01⟩
  exact (hausdorffMeasure_edgeParam_Ioo_pos K i hab).trans_le (measure_mono hsub)

/-- A continuous function on `simplexFace K i` that vanishes `μHE[1]`-a.e. vanishes identically on
`simplexFace K i`. -/
theorem eq_zero_of_continuousOn_simplexFace_ae_eq_zero (K : Tri2) (i : Fin 3) {g : Vec2 → ℝ}
    (hg : ContinuousOn g (simplexFace K i))
    (hae : g =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K i)] 0) :
    ∀ x ∈ simplexFace K i, g x = 0 := by
  intro x hx; by_contra hgx
  have hcont_at : ContinuousWithinAt g (simplexFace K i) x := hg x hx
  obtain ⟨r, hr, hr_ne⟩ := Metric.continuousWithinAt_iff.mp hcont_at (|g x| / 2) (by positivity)
  have hsub : Metric.ball x r ∩ simplexFace K i ⊆ {y | g y ≠ 0} ∩ simplexFace K i := by
    rintro y ⟨hy_ball, hy_face⟩
    refine ⟨fun h0 ↦ ?_, hy_face⟩
    have hd := hr_ne hy_face (Metric.mem_ball.mp hy_ball)
    rw [h0, Real.dist_eq, zero_sub, abs_neg] at hd
    linarith [abs_pos.mpr hgx]
  have hnull : μHE[1] ({y | g y ≠ 0} ∩ simplexFace K i) = 0 := by
    rw [← Measure.restrict_apply' (measurableSet_simplexFace K i)]
    exact ae_iff.mp hae
  exact (hausdorffMeasure_ball_inter_simplexFace_pos K i hx hr).ne'
    (measure_mono_null hsub hnull)

/-- Extension of `g : C(frontier K.closedInterior, ℝ)` by `0` outside `frontier K.closedInterior`.
-/
@[expose] noncomputable def frontierExtFun (K : Tri2) (g : C(frontier K.closedInterior, ℝ)) :
    Vec2 → ℝ :=
  fun x ↦ @dite _ (x ∈ frontier K.closedInterior) (Classical.dec _) (fun hx ↦ g ⟨x, hx⟩)
    (fun _ ↦ 0)

@[simp, grind =]
theorem frontierExtFun_apply_of_mem (K : Tri2) (g : C(frontier K.closedInterior, ℝ)) {x : Vec2}
    (hx : x ∈ frontier K.closedInterior) : frontierExtFun K g x = g ⟨x, hx⟩ := by
  dsimp only [frontierExtFun]; split_ifs; rfl

@[simp, grind =]
theorem frontierExtFun_apply_of_notMem (K : Tri2) (g : C(frontier K.closedInterior, ℝ))
    {x : Vec2} (hx : x ∉ frontier K.closedInterior) : frontierExtFun K g x = 0 := by
  dsimp only [frontierExtFun]; split_ifs; rfl

theorem frontierExtFun_add (K : Tri2) (g₁ g₂ : C(frontier K.closedInterior, ℝ)) :
    frontierExtFun K (g₁ + g₂) = frontierExtFun K g₁ + frontierExtFun K g₂ := by
  ext x
  by_cases hx : x ∈ frontier K.closedInterior
  · simp [frontierExtFun_apply_of_mem K _ hx]
  · simp [frontierExtFun_apply_of_notMem K _ hx]

theorem frontierExtFun_smul (K : Tri2) (c : ℝ) (g : C(frontier K.closedInterior, ℝ)) :
    frontierExtFun K (c • g) = c • frontierExtFun K g := by
  ext x
  by_cases hx : x ∈ frontier K.closedInterior
  · simp [frontierExtFun_apply_of_mem K _ hx]
  · simp [frontierExtFun_apply_of_notMem K _ hx]

theorem euclideanHausdorffMeasure_frontier_lt_top (K : Tri2) :
    μHE[1] (frontier K.closedInterior) < (∞ : ℝ≥0∞) := by
  rw [frontier_closedInterior_eq_iUnion_simplexFace]
  exact lt_of_le_of_lt (measure_iUnion_fintype_le _ _)
    (ENNReal.sum_lt_top.mpr fun i _ ↦ euclideanHausdorffMeasure_simplexFace_lt_top K i)

theorem compactSpace_frontier_closedInterior (K : Tri2) :
    CompactSpace (frontier K.closedInterior) :=
  isCompact_iff_compactSpace.mp
    ((isCompact_closedInterior K).of_isClosed_subset isClosed_frontier
      ((isClosed_closedInterior K).frontier_eq ▸ sdiff_subset))

private lemma continuousOn_frontierExtFun (K : Tri2) (g : C(frontier K.closedInterior, ℝ)) :
    ContinuousOn (frontierExtFun K g) (frontier K.closedInterior) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert g.continuous using 1
  ext ⟨x, hx⟩
  simp [frontierExtFun_apply_of_mem K g hx]

theorem memLp_frontierExtFun (K : Tri2) (g : C(frontier K.closedInterior, ℝ)) :
    MemLp (frontierExtFun K g) 2
      ((μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)) := by
  let _ : CompactSpace (frontier K.closedInterior) := compactSpace_frontier_closedInterior K
  let _ : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)) :=
    ⟨by simp [euclideanHausdorffMeasure_frontier_lt_top K]⟩
  refine MemLp.of_bound
    ((continuousOn_frontierExtFun K g).aestronglyMeasurable isClosed_frontier.measurableSet) ‖g‖ ?_
  rw [ae_restrict_iff' isClosed_frontier.measurableSet]
  refine .of_forall fun x hx ↦ ?_
  rw [frontierExtFun_apply_of_mem K g hx]
  exact ContinuousMap.norm_coe_le_norm g ⟨x, hx⟩

/-- Continuous linear embedding `C(∂K, ℝ) →L[ℝ] L^2(∂K, μHE[1])`. -/
@[expose] noncomputable def frontierContToL2 (K : Tri2) :
    C(frontier K.closedInterior, ℝ) →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)) :=
  let _ : CompactSpace (frontier K.closedInterior) := compactSpace_frontier_closedInterior K
  let _ : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)) :=
    ⟨by simp [euclideanHausdorffMeasure_frontier_lt_top K]⟩
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_frontierExtFun K g).toLp (frontierExtFun K g)
      map_add' := fun g₁ g₂ ↦ by
        rw [← (memLp_frontierExtFun K g₁).toLp_add (memLp_frontierExtFun K g₂),
          MemLp.toLp_eq_toLp_iff]
        exact .of_eq (frontierExtFun_add K g₁ g₂)
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← (memLp_frontierExtFun K g).toLp_const_smul c,
          MemLp.toLp_eq_toLp_iff]
        exact .of_eq (frontierExtFun_smul K c g) }
    (Real.sqrt ((μHE[1] : Measure Vec2).real (frontier K.closedInterior)))
    fun g ↦ by
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, Real.sq_sqrt measureReal_nonneg]
      simp_rw [real_inner_self_eq_norm_sq]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hint : IntegrableOn
          (fun x ↦ ‖(memLp_frontierExtFun K g).toLp (frontierExtFun K g) x‖ ^ 2)
          (frontier K.closedInterior) (μHE[1] : Measure Vec2) :=
        (Lp.memLp _).norm.integrable_sq
      have hconst : ∫ _x in frontier K.closedInterior, (‖g‖ ^ 2 : ℝ) ∂(μHE[1] : Measure Vec2) =
          (μHE[1] : Measure Vec2).real (frontier K.closedInterior) * ‖g‖ ^ 2 := by
        simp [smul_eq_mul]
      rw [← hconst]
      refine setIntegral_mono_ae_restrict hint (integrable_const
        (μ := (μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)) (‖g‖ ^ 2)) ?_
      filter_upwards [(memLp_frontierExtFun K g).coeFn_toLp,
        ae_restrict_mem (μ := (μHE[1] : Measure Vec2)) isClosed_frontier.measurableSet]
        with x h1 h2
      rw [h1, frontierExtFun_apply_of_mem K g h2]
      exact sq_le_sq' (by linarith [norm_nonneg (g ⟨x, h2⟩), norm_nonneg g])
        (ContinuousMap.norm_coe_le_norm g ⟨x, h2⟩)

theorem frontierContToL2_def (K : Tri2) (g : C(frontier K.closedInterior, ℝ)) :
    frontierContToL2 K g = (memLp_frontierExtFun K g).toLp (frontierExtFun K g) := rfl

theorem coeFn_frontierContToL2_ae (K : Tri2) (g : C(frontier K.closedInterior, ℝ)) :
    (frontierContToL2 K g : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)] frontierExtFun K g := by
  rw [frontierContToL2_def]
  exact (memLp_frontierExtFun K g).coeFn_toLp

theorem frontierContToL2_injective (K : Tri2) : Function.Injective (frontierContToL2 K) := by
  rw [injective_iff_map_eq_zero]; intro g hg
  have hae : frontierExtFun K g =ᵐ[
      (μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)] 0 :=
    (coeFn_frontierContToL2_ae K g).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hg)
  ext ⟨x, hx⟩
  have hx' := hx; rw [frontier_closedInterior_eq_iUnion_simplexFace] at hx'
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx'
  have hsub : simplexFace K i ⊆ frontier K.closedInterior :=
    frontier_closedInterior_eq_iUnion_simplexFace K ▸ subset_iUnion (simplexFace K) i
  have hcont_i : ContinuousOn (frontierExtFun K g) (simplexFace K i) :=
    (continuousOn_frontierExtFun K g).mono hsub
  have hae_i := ae_restrict_of_ae_restrict_of_subset hsub hae
  have h0 := eq_zero_of_continuousOn_simplexFace_ae_eq_zero K i hcont_i hae_i x hxi
  rwa [frontierExtFun_apply_of_mem K g hx] at h0

/-- Continuous linear embedding `boundaryPolySpace K k →L[ℝ] L^2(∂K, μHE[1])`. -/
@[expose] noncomputable def boundaryPolyToL2 (K : Tri2) (k : ℕ) :
    boundaryPolySpace K k →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)) :=
  (frontierContToL2 K).comp (boundaryPolySpace K k).subtypeL

theorem boundaryPolyToL2_def (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k) :
    boundaryPolyToL2 K k g = frontierContToL2 K g.1 := rfl

theorem coeFn_boundaryPolyToL2_ae (K : Tri2) (k : ℕ) (g : boundaryPolySpace K k) :
    (boundaryPolyToL2 K k g : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)] frontierExtFun K g.1 :=
  coeFn_frontierContToL2_ae K g.1

theorem boundaryPolyToL2_injective (K : Tri2) (k : ℕ) :
    Function.Injective (boundaryPolyToL2 K k) :=
  (frontierContToL2_injective K).comp Subtype.coe_injective

theorem isClosed_range_boundaryPolyToL2 (K : Tri2) (k : ℕ) :
    IsClosed (LinearMap.range (boundaryPolyToL2 K k).toLinearMap :
      Set (Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)))) :=
  (LinearMap.range (boundaryPolyToL2 K k).toLinearMap).isClosed_of_finiteDimensional

/-- Consistency of `boundaryPolyToL2` with `hctBoundaryTrace` and `hctFrontierTrace`. -/
@[simp]
theorem boundaryPolyToL2_hctBoundaryTrace (K : Tri2) (k : ℕ) (v : hctLocalSpace K k) :
    boundaryPolyToL2 K k (hctBoundaryTrace K k v) = hctFrontierTrace K (hctLocalToW1p K k v) := by
  apply Lp.ext
  have hv_cl : ContinuousOn (v : Vec2 → ℝ) K.closedInterior := by
    simpa only [closure_interior_closedInterior K] using v.continuousOn_closure
  have htr := hctFrontierTrace_ae_eq_of_continuousOn K hv_cl (value_hctLocalToW1p_ae K k v)
  filter_upwards [coeFn_boundaryPolyToL2_ae K k (hctBoundaryTrace K k v), htr,
    ae_restrict_mem isClosed_frontier.measurableSet] with x hx1 hx2 hx_fr
  rw [hx1, frontierExtFun_apply_of_mem K _ hx_fr, hctBoundaryTrace_apply, hx2]

end SimplicialFrontierTrace

/-! ### 2. Weak Laplacian in `P_{k-2}(K)`, Local VEM Space $\tilde{V}_k(K)$, and Local Equivalence
-/

section LocalVemSpace

/-- Polynomial space `P_{k-2}(ℝ²)` for the Laplacian image in $\tilde{V}_k(K)$, with `P_{-1} = {0}`
for `k ≤ 1`. -/
@[expose] noncomputable def laplacianPolySubmodule (k : ℕ) : Submodule ℝ (Vec2 → ℝ) :=
  if 2 ≤ k then Module.polyFunSubmodule Vec2 (k - 2) else ⊥

@[simp]
theorem laplacianPolySubmodule_zero : laplacianPolySubmodule 0 = ⊥ := rfl

@[simp]
theorem laplacianPolySubmodule_one : laplacianPolySubmodule 1 = ⊥ := rfl

@[simp]
theorem laplacianPolySubmodule_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    laplacianPolySubmodule k = Module.polyFunSubmodule Vec2 (k - 2) := by
  dsimp only [laplacianPolySubmodule]; split_ifs; rfl

theorem mem_laplacianPolySubmodule_iff {k : ℕ} {p : Vec2 → ℝ} :
    p ∈ laplacianPolySubmodule k ↔
      (k ≤ 1 → p = 0) ∧ (2 ≤ k → p ∈ Module.polyFunSubmodule Vec2 (k - 2)) := by
  by_cases hk : 2 ≤ k
  · simp [hk, show ¬ k ≤ 1 by omega]
  · have hk1 : k ≤ 1 := by omega
    simp [laplacianPolySubmodule, hk, hk1]

instance instFiniteDimensionalLaplacianPolySubmodule (k : ℕ) :
    FiniteDimensional ℝ (laplacianPolySubmodule k) := by
  by_cases hk : 2 ≤ k
  · rw [laplacianPolySubmodule_of_two_le hk]; infer_instance
  · have hbot : laplacianPolySubmodule k = ⊥ := by
      dsimp only [laplacianPolySubmodule]; split_ifs; rfl
    rw [hbot]; infer_instance

private lemma fderiv_coord_pow_mul (a b : ℕ) (x v : Vec2) :
    fderiv ℝ (fun y : Vec2 ↦ y.ofLp 0 ^ a * y.ofLp 1 ^ b) x v =
      (a : ℝ) * x.ofLp 0 ^ (a - 1) * x.ofLp 1 ^ b * v.ofLp 0 +
        (b : ℝ) * x.ofLp 0 ^ a * x.ofLp 1 ^ (b - 1) * v.ofLp 1 := by
  let L0 : Vec2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let L1 : Vec2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun y : Vec2 ↦ y.ofLp 0 ^ a)
      (((a : ℝ) * x.ofLp 0 ^ (a - 1)) • L0) x := by
    have hp := (L0.hasFDerivAt (x := x)).pow a
    simpa [L0, PiLp.proj_apply] using hp
  have h1 : HasFDerivAt (fun y : Vec2 ↦ y.ofLp 1 ^ b)
      (((b : ℝ) * x.ofLp 1 ^ (b - 1)) • L1) x := by
    have hp := (L1.hasFDerivAt (x := x)).pow b
    simpa [L1, PiLp.proj_apply] using hp
  have hmul := h0.mul h1
  rw [show (fun y : Vec2 ↦ y.ofLp 0 ^ a * y.ofLp 1 ^ b) =
      (fun y : Vec2 ↦ y.ofLp 0 ^ a) * (fun y : Vec2 ↦ y.ofLp 1 ^ b) from rfl, hmul.fderiv]
  simp only [add_apply, smul_apply, L0, L1, PiLp.proj_apply, smul_eq_mul]
  ring

private lemma laplacian_coord_pow_mul (a b : ℕ) (x : Vec2) :
    Δ (fun y : Vec2 ↦ y.ofLp 0 ^ a * y.ofLp 1 ^ b) x =
      (a : ℝ) * ((a - 1 : ℕ) : ℝ) * x.ofLp 0 ^ (a - 2) * x.ofLp 1 ^ b +
        (b : ℝ) * ((b - 1 : ℕ) : ℝ) * x.ofLp 0 ^ a * x.ofLp 1 ^ (b - 2) := by
  let f : Vec2 → ℝ := fun y ↦ y.ofLp 0 ^ a * y.ofLp 1 ^ b
  let L0 : Vec2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let L1 : Vec2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hf_c2 : ContDiff ℝ 2 f := (L0.contDiff.pow a).mul (L1.contDiff.pow b)
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf_c2.fderiv_right (by norm_num)).differentiable one_ne_zero x
  let basis := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply basis hf_diff, Fin.sum_univ_two]
  have hfd0 : (fun y : Vec2 ↦ fderiv ℝ f y (basis 0)) =
      fun y ↦ (a : ℝ) * (y.ofLp 0 ^ (a - 1) * y.ofLp 1 ^ b) := by
    ext y; rw [fderiv_coord_pow_mul]; simp [basis]; ring
  have hfd1 : (fun y : Vec2 ↦ fderiv ℝ f y (basis 1)) =
      fun y ↦ (b : ℝ) * (y.ofLp 0 ^ a * y.ofLp 1 ^ (b - 1)) := by
    ext y; rw [fderiv_coord_pow_mul]; simp [basis]; ring
  have h0 : fderiv ℝ (fun y ↦ fderiv ℝ f y (basis 0)) x (basis 0) =
      (a : ℝ) * ((a - 1 : ℕ) : ℝ) * x.ofLp 0 ^ (a - 2) * x.ofLp 1 ^ b := by
    rw [hfd0]
    have hd : DifferentiableAt ℝ (fun y : Vec2 ↦ y.ofLp 0 ^ (a - 1) * y.ofLp 1 ^ b) x :=
      (L0.differentiableAt.pow _).mul (L1.differentiableAt.pow _)
    rw [fderiv_const_mul hd, smul_apply, smul_eq_mul, fderiv_coord_pow_mul]
    simp [basis, show a - 1 - 1 = a - 2 by omega]; ring
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ f y (basis 1)) x (basis 1) =
      (b : ℝ) * ((b - 1 : ℕ) : ℝ) * x.ofLp 0 ^ a * x.ofLp 1 ^ (b - 2) := by
    rw [hfd1]
    have hd : DifferentiableAt ℝ (fun y : Vec2 ↦ y.ofLp 0 ^ a * y.ofLp 1 ^ (b - 1)) x :=
      (L0.differentiableAt.pow _).mul (L1.differentiableAt.pow _)
    rw [fderiv_const_mul hd, smul_apply, smul_eq_mul, fderiv_coord_pow_mul]
    simp [basis, show b - 1 - 1 = b - 2 by omega]; ring
  rw [h0, h1]

private lemma monomial_eval_mem_polyFunSubmodule (a b m : ℕ) (hm : a + b ≤ m) (c : ℝ) :
    (fun x : Vec2 ↦ c * x.ofLp 0 ^ a * x.ofLp 1 ^ b) ∈ Module.polyFunSubmodule Vec2 m := by
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have hd0 : d 0 = a := by simp [d]
  have hd1 : d 1 = b := by simp [d]
  have hdeg : Finsupp.degree d ≤ m := by
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two, hd0, hd1]
  have hmem : c • MvPolynomial.monomial d (1 : ℝ) ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
    rw [MvPolynomial.restrictTotalDegree_eq_span]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨d, hdeg, rfl⟩)
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr
    ⟨c • MvPolynomial.monomial d 1, hmem, fun x ↦ ?_⟩
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial,
    one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, hd0, hd1, mul_assoc]

/-- For every `p ∈ Module.polyFunSubmodule Vec2 k`, its Laplacian `Δ p` belongs to
`laplacianPolySubmodule k`. -/
theorem laplacian_mem_laplacianPolySubmodule {k : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 k) : Δ p ∈ laplacianPolySubmodule k := by
  obtain ⟨r, hr, hpr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  have hpeq : p = fun x : Vec2 ↦ MvPolynomial.eval x.ofLp r := funext hpr
  rw [hpeq]
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hr
  refine Submodule.span_induction (p := fun q _ ↦
      Δ (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp q) ∈ laplacianPolySubmodule k)
    ?_ ?_ ?_ ?_ hr
  · rintro q ⟨s, hs, rfl⟩
    have hdeg : s 0 + s 1 ≤ k := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hs
    have hpow : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (MvPolynomial.monomial s (1 : ℝ))) =
        fun x ↦ x.ofLp 0 ^ s 0 * x.ofLp 1 ^ s 1 := by
      ext x
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
    rw [hpow, show Δ (fun x : Vec2 ↦ x.ofLp 0 ^ s 0 * x.ofLp 1 ^ s 1) =
        fun x ↦ (s 0 : ℝ) * ((s 0 - 1 : ℕ) : ℝ) * x.ofLp 0 ^ (s 0 - 2) * x.ofLp 1 ^ s 1 +
          (s 1 : ℝ) * ((s 1 - 1 : ℕ) : ℝ) * x.ofLp 0 ^ s 0 * x.ofLp 1 ^ (s 1 - 2) from
        funext (laplacian_coord_pow_mul (s 0) (s 1))]
    by_cases hk : 2 ≤ k
    · rw [laplacianPolySubmodule_of_two_le hk]
      have hterm0 : (fun x : Vec2 ↦ (s 0 : ℝ) * ((s 0 - 1 : ℕ) : ℝ) *
          x.ofLp 0 ^ (s 0 - 2) * x.ofLp 1 ^ s 1) ∈ Module.polyFunSubmodule Vec2 (k - 2) := by
        by_cases ha : 2 ≤ s 0
        · exact monomial_eval_mem_polyFunSubmodule (s 0 - 2) (s 1) (k - 2) (by omega) _
        · have ha0 : (s 0 : ℝ) * ((s 0 - 1 : ℕ) : ℝ) = 0 := by
            rcases (by omega : s 0 = 0 ∨ s 0 = 1) with h | h <;> simp [h]
          simp only [ha0, zero_mul]
          exact (Module.polyFunSubmodule Vec2 (k - 2)).zero_mem
      have hterm1 : (fun x : Vec2 ↦ (s 1 : ℝ) * ((s 1 - 1 : ℕ) : ℝ) *
          x.ofLp 0 ^ s 0 * x.ofLp 1 ^ (s 1 - 2)) ∈ Module.polyFunSubmodule Vec2 (k - 2) := by
        by_cases hb : 2 ≤ s 1
        · exact monomial_eval_mem_polyFunSubmodule (s 0) (s 1 - 2) (k - 2) (by omega) _
        · have hb0 : (s 1 : ℝ) * ((s 1 - 1 : ℕ) : ℝ) = 0 := by
            rcases (by omega : s 1 = 0 ∨ s 1 = 1) with h | h <;> simp [h]
          simp only [hb0, zero_mul]
          exact (Module.polyFunSubmodule Vec2 (k - 2)).zero_mem
      exact Submodule.add_mem _ hterm0 hterm1
    · have ha0 : (s 0 : ℝ) * ((s 0 - 1 : ℕ) : ℝ) = 0 := by
        rcases (by omega : s 0 = 0 ∨ s 0 = 1) with h | h <;> simp [h]
      have hb0 : (s 1 : ℝ) * ((s 1 - 1 : ℕ) : ℝ) = 0 := by
        rcases (by omega : s 1 = 0 ∨ s 1 = 1) with h | h <;> simp [h]
      simp [laplacianPolySubmodule, hk, ha0, hb0]
      rfl
  · simp
  · intro a b ha hb iha ihb
    have hmem_a : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp a) ∈ Module.polyFunSubmodule Vec2 k :=
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨a, MvPolynomial.restrictTotalDegree_eq_span
        (Fin 2) ℝ k ▸ ha, fun _ ↦ rfl⟩
    have hmem_b : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp b) ∈ Module.polyFunSubmodule Vec2 k :=
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨b, MvPolynomial.restrictTotalDegree_eq_span
        (Fin 2) ℝ k ▸ hb, fun _ ↦ rfl⟩
    have hca : ContDiff ℝ 2 (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp a) :=
      (analyticOnNhd_of_mem_polyFunSubmodule hmem_a).contDiff.of_le le_top
    have hcb : ContDiff ℝ 2 (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp b) :=
      (analyticOnNhd_of_mem_polyFunSubmodule hmem_b).contDiff.of_le le_top
    have heq : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (a + b)) =
        (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp a) +
          (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp b) := by ext x; simp
    rw [heq, show Δ ((fun x : Vec2 ↦ MvPolynomial.eval x.ofLp a) +
        (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp b)) =
        Δ (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp a) +
          Δ (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp b) from
        funext fun x ↦ (hca.contDiffAt.laplacian_add hcb.contDiffAt)]
    exact Submodule.add_mem _ iha ihb
  · intro c a ha iha
    have hmem_a : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp a) ∈ Module.polyFunSubmodule Vec2 k :=
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨a, MvPolynomial.restrictTotalDegree_eq_span
        (Fin 2) ℝ k ▸ ha, fun _ ↦ rfl⟩
    have hca : ContDiff ℝ 2 (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp a) :=
      (analyticOnNhd_of_mem_polyFunSubmodule hmem_a).contDiff.of_le le_top
    have heq : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (c • a)) =
        c • (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp a) := by ext x; simp [smul_eq_mul]
    rw [heq, show Δ (c • fun x : Vec2 ↦ MvPolynomial.eval x.ofLp a) =
        c • Δ (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp a) from
        funext fun x ↦ InnerProductSpace.laplacian_smul c hca.contDiffAt]
    exact Submodule.smul_mem _ c iha

/-- Weak distributional Laplacian predicate `Δ u = p` on `hctOpen K` for `u ∈ W^{1,2}(interior K)`.
-/
@[expose] def HasWeakLaplacian (K : Tri2) (u : TauCeti.W1p volume (hctOpen K) 2) (p : Vec2 → ℝ) :
    Prop :=
  ∀ φ : 𝓓(hctOpen K, ℝ),
    ∫ x in hctOpen K, ⟪TauCeti.W1p.gradient u x, ∇ (φ : Vec2 → ℝ) x⟫ =
      -∫ x in hctOpen K, p x * φ x

theorem hasWeakLaplacian_def (K : Tri2) (u : TauCeti.W1p volume (hctOpen K) 2) (p : Vec2 → ℝ) :
    HasWeakLaplacian K u p ↔ ∀ φ : 𝓓(hctOpen K, ℝ),
      ∫ x in hctOpen K, ⟪TauCeti.W1p.gradient u x, ∇ (φ : Vec2 → ℝ) x⟫ =
        -∫ x in hctOpen K, p x * φ x := Iff.rfl

private lemma continuousOn_laplacianPoly (K : Tri2) {k : ℕ} (p : laplacianPolySubmodule k) :
    ContinuousOn p.1 K.closedInterior := by
  by_cases hk : 2 ≤ k
  · have hp : p.1 ∈ Module.polyFunSubmodule Vec2 (k - 2) :=
      (mem_laplacianPolySubmodule_iff.mp p.2).2 hk
    exact (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hp).1.continuous.continuousOn
  · have hp0 : p.1 = 0 := (mem_laplacianPolySubmodule_iff.mp p.2).1 (by omega)
    rw [hp0]; exact continuousOn_const

private lemma memLp_continuousOn_closedInterior (K : Tri2) {p : Vec2 → ℝ}
    (hp : ContinuousOn p K.closedInterior) : MemLp p 2 (volume.restrict (hctOpen K)) := by
  let _ : IsFiniteMeasure (volume.restrict (hctOpen K : Set Vec2)) :=
    ⟨by simp [(isBounded_interior_closedInterior K).measure_lt_top]⟩
  exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := hctOpen K) volume
    (isBounded_interior_closedInterior K) (closure_hctOpen K ▸ hp)).mono_exponent le_top

private lemma memLp_laplacianPoly (K : Tri2) {k : ℕ} (p : laplacianPolySubmodule k) :
    MemLp p.1 2 (volume.restrict (hctOpen K)) :=
  memLp_continuousOn_closedInterior K (continuousOn_laplacianPoly K p)

private lemma energyFormH1_one_zero_zero_testFunction (K : Tri2)
    (u : TauCeti.W1p volume (hctOpen K) 2) (φ : 𝓓(hctOpen K, ℝ)) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u
        (TauCeti.W1p.ofTestFunctionₗ volume (hctOpen K) 2 φ) =
      ∫ x in hctOpen K, ⟪TauCeti.W1p.gradient u x, ∇ (φ : Vec2 → ℝ) x⟫ := by
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx]
  exact (EuclideanSpace.inner_eq_star_dotProduct _ _).symm

theorem hasWeakLaplacian_iff_forall_w1p0 (K : Tri2) (u : TauCeti.W1p volume (hctOpen K) 2)
    {p : Vec2 → ℝ} (hp : MemLp p 2 (volume.restrict (hctOpen K))) :
    HasWeakLaplacian K u p ↔ ∀ w : TauCeti.W1p0 volume (hctOpen K) 2,
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient (w : TauCeti.W1p volume (hctOpen K) 2)⟫ =
        -∫ x in hctOpen K, p x * TauCeti.W1p.value (w : TauCeti.W1p volume (hctOpen K) 2) x := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin 2) (hctOpen K : Set Vec2)
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) h1.upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _x hx eta xi ↦ h1.upper_bound hx eta xi)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have heq := TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff
    (hp.neg.toLp (-p)) u
  have hlhs : (∀ w : TauCeti.W1p0 volume (hctOpen K) 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u (w : TauCeti.W1p volume (hctOpen K) 2) =
        ∫ x in hctOpen K, (hp.neg.toLp (-p)) x *
          TauCeti.W1p.value (w : TauCeti.W1p volume (hctOpen K) 2) x) ↔
      ∀ w : TauCeti.W1p0 volume (hctOpen K) 2,
        ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient (w : TauCeti.W1p volume (hctOpen K) 2)⟫ =
          -∫ x in hctOpen K, p x * TauCeti.W1p.value (w : TauCeti.W1p volume (hctOpen K) 2) x := by
    refine forall_congr' fun w ↦ ?_
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]
    have hint : ∫ x in hctOpen K, (hp.neg.toLp (-p)) x *
        TauCeti.W1p.value (w : TauCeti.W1p volume (hctOpen K) 2) x =
        -∫ x in hctOpen K, p x * TauCeti.W1p.value (w : TauCeti.W1p volume (hctOpen K) 2) x := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hp.neg.coeFn_toLp] with x hx
      rw [hx, Pi.neg_apply, neg_mul]
    rw [hint]
  have hrhs : (∀ φ : 𝓓(hctOpen K, ℝ),
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u
          (TauCeti.W1p.ofTestFunctionₗ volume (hctOpen K) 2 φ) =
        ∫ x in hctOpen K, (hp.neg.toLp (-p)) x * φ x) ↔ HasWeakLaplacian K u p := by
    refine forall_congr' fun φ ↦ ?_
    rw [energyFormH1_one_zero_zero_testFunction]
    have hint : ∫ x in hctOpen K, (hp.neg.toLp (-p)) x * φ x =
        -∫ x in hctOpen K, p x * φ x := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hp.neg.coeFn_toLp] with x hx
      rw [hx, Pi.neg_apply, neg_mul]
    rw [hint]
  exact ((hlhs.symm.trans heq).trans hrhs).symm

theorem hasWeakLaplacian_zero (K : Tri2) : HasWeakLaplacian K 0 0 := fun φ ↦ by
  have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume (hctOpen K) 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  have hae : (TauCeti.W1p.gradient (0 : TauCeti.W1p volume (hctOpen K) 2) : Vec2 → Vec2) =ᵐ[
      volume.restrict (hctOpen K)] 0 := by
    rw [hg0]; exact Lp.coeFn_zero Vec2 2 _
  have hint : ∫ x in hctOpen K,
      ⟪TauCeti.W1p.gradient (0 : TauCeti.W1p volume (hctOpen K) 2) x, ∇ (φ : Vec2 → ℝ) x⟫ = 0 := by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (hae.mono fun x hx ↦ by rw [hx, Pi.zero_apply, inner_zero_left]), integral_zero]
  rw [hint]
  simp

theorem hasWeakLaplacian_add (K : Tri2) {u₁ u₂ : TauCeti.W1p volume (hctOpen K) 2}
    {p₁ p₂ : Vec2 → ℝ} (h₁ : HasWeakLaplacian K u₁ p₁) (h₂ : HasWeakLaplacian K u₂ p₂)
    (hp₁ : MemLp p₁ 2 (volume.restrict (hctOpen K)))
    (hp₂ : MemLp p₂ 2 (volume.restrict (hctOpen K))) :
    HasWeakLaplacian K (u₁ + u₂) (p₁ + p₂) := by
  rw [hasWeakLaplacian_iff_forall_w1p0 K (u₁ + u₂) (hp₁.add hp₂)]
  rw [hasWeakLaplacian_iff_forall_w1p0 K u₁ hp₁] at h₁
  rw [hasWeakLaplacian_iff_forall_w1p0 K u₂ hp₂] at h₂
  intro w
  rw [TauCeti.W1p.gradient_add, inner_add_left, h₁ w, h₂ w]
  have hi1 : Integrable (fun x ↦ p₁ x * TauCeti.W1p.value (w : TauCeti.W1p volume (hctOpen K) 2) x)
      (volume.restrict (hctOpen K)) := hp₁.integrable_mul (Lp.memLp _)
  have hi2 : Integrable (fun x ↦ p₂ x * TauCeti.W1p.value (w : TauCeti.W1p volume (hctOpen K) 2) x)
      (volume.restrict (hctOpen K)) := hp₂.integrable_mul (Lp.memLp _)
  simp_rw [Pi.add_apply, add_mul]
  rw [integral_add hi1 hi2]
  ring

theorem hasWeakLaplacian_smul (K : Tri2) (c : ℝ) {u : TauCeti.W1p volume (hctOpen K) 2}
    {p : Vec2 → ℝ} (h : HasWeakLaplacian K u p)
    (hp : MemLp p 2 (volume.restrict (hctOpen K))) :
    HasWeakLaplacian K (c • u) (c • p) := by
  rw [hasWeakLaplacian_iff_forall_w1p0 K (c • u) (hp.const_smul c)]
  rw [hasWeakLaplacian_iff_forall_w1p0 K u hp] at h
  intro w
  have hg : TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
    rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, map_smul]
  rw [hg, real_inner_smul_left, h w]
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul]
  ring

private lemma nonpos_of_continuousOn_of_setIntegral_mul_test_eq_zero (K : Tri2) {f : Vec2 → ℝ}
    (hf : ContinuousOn f K.closedInterior)
    (hint0 : ∀ φ : 𝓓(hctOpen K, ℝ), ∫ x in hctOpen K, f x * φ x = 0)
    {y : Vec2} (hy : y ∈ interior K.closedInterior) : f y ≤ 0 := by
  by_contra hlt
  have hfy : 0 < f y := lt_of_not_ge hlt
  have hfc : ContinuousAt f y :=
    (hf.mono interior_subset y hy).continuousAt (isOpen_interior.mem_nhds hy)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.eventually_and.mpr ⟨isOpen_interior.mem_nhds hy,
      hfc.eventually (Ioi_mem_nhds (half_lt_self hfy))⟩)
  let χ : ContDiffBump y := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hts : tsupport (χ : Vec2 → ℝ) ⊆ (hctOpen K : Set Vec2) := fun z hz ↦ by
    rw [χ.tsupport_eq] at hz
    exact (hball (lt_of_le_of_lt hz (half_lt_self hr))).1
  let φ : 𝓓(hctOpen K, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hts⟩
  have hint_eq0 : ∫ z in hctOpen K, f z * φ z = 0 := hint0 φ
  have hint_fφ : IntegrableOn (fun z ↦ f z * φ z) (hctOpen K) volume :=
    (memLp_continuousOn_closedInterior K hf).integrable_mul
      (TauCeti.memLp_testFunction (mu := volume) (Omega := hctOpen K) 2 φ)
  have hnonneg : ∀ z : Vec2, 0 ≤ f z * φ z := fun z ↦ by
    by_cases hdz : dist z y < r
    · exact mul_nonneg (by linarith [(hball hdz).2]) χ.nonneg
    · have hz0 : χ z = 0 := χ.zero_of_le_dist (by
        change r / 2 ≤ dist z y
        linarith [not_lt.mp hdz, hr])
      simp [φ, hz0]
  have hball_sub : Metric.ball y (r / 3) ⊆ (hctOpen K : Set Vec2) := fun z hz ↦
    (hball (lt_trans hz (by linarith))).1
  have hvol_pos : 0 < (volume : Measure Vec2).real (Metric.ball y (r / 3)) :=
    ENNReal.toReal_pos (measure_ball_pos volume y (by positivity)).ne'
      isBounded_ball.measure_lt_top.ne
  let _ : IsFiniteMeasure (volume.restrict (Metric.ball y (r / 3))) :=
    ⟨by simpa using isBounded_ball.measure_lt_top⟩
  have hlower : (f y / 2) * (volume : Measure Vec2).real (Metric.ball y (r / 3)) ≤
      ∫ z in hctOpen K, f z * φ z := by
    calc (f y / 2) * (volume : Measure Vec2).real (Metric.ball y (r / 3))
        = ∫ _z in Metric.ball y (r / 3), (f y / 2) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in Metric.ball y (r / 3), f z * φ z := by
          refine setIntegral_mono_on (integrable_const _)
            (hint_fφ.mono_set hball_sub) measurableSet_ball fun z hz ↦ ?_
          have h1 : φ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
          have h2 : f y / 2 < f z := (hball (lt_trans hz (by linarith))).2
          rw [h1, mul_one]
          exact h2.le
      _ ≤ ∫ z in hctOpen K, f z * φ z :=
          setIntegral_mono_set hint_fφ (.of_forall hnonneg) hball_sub.eventuallySubset
  have hpos : 0 < (f y / 2) * (volume : Measure Vec2).real (Metric.ball y (r / 3)) :=
    mul_pos (half_pos hfy) hvol_pos
  linarith [hint_eq0, hlower, hpos]

theorem hasWeakLaplacian_unique_of_continuousOn (K : Tri2)
    {u : TauCeti.W1p volume (hctOpen K) 2} {p₁ p₂ : Vec2 → ℝ}
    (hc₁ : ContinuousOn p₁ K.closedInterior) (hc₂ : ContinuousOn p₂ K.closedInterior)
    (h₁ : HasWeakLaplacian K u p₁) (h₂ : HasWeakLaplacian K u p₂) :
    EqOn p₁ p₂ K.closedInterior := by
  have hint0 : ∀ φ : 𝓓(hctOpen K, ℝ),
      ∫ x in hctOpen K, (p₁ x - p₂ x) * φ x = 0 := fun φ ↦ by
    have heq := (h₁ φ).symm.trans (h₂ φ)
    have hneg : ∫ x in hctOpen K, p₁ x * φ x = ∫ x in hctOpen K, p₂ x * φ x := by linarith
    have hp₁ : IntegrableOn (fun x ↦ p₁ x * φ x) (hctOpen K) volume :=
      (memLp_continuousOn_closedInterior K hc₁).integrable_mul
        (TauCeti.memLp_testFunction (mu := volume) (Omega := hctOpen K) 2 φ)
    have hp₂ : IntegrableOn (fun x ↦ p₂ x * φ x) (hctOpen K) volume :=
      (memLp_continuousOn_closedInterior K hc₂).integrable_mul
        (TauCeti.memLp_testFunction (mu := volume) (Omega := hctOpen K) 2 φ)
    simp_rw [sub_mul]
    rw [integral_sub hp₁ hp₂, hneg, sub_self]
  have hint0' : ∀ φ : 𝓓(hctOpen K, ℝ),
      ∫ x in hctOpen K, (p₂ x - p₁ x) * φ x = 0 := fun φ ↦ by
    have heq : (fun x ↦ (p₂ x - p₁ x) * φ x) = fun x ↦ -((p₁ x - p₂ x) * φ x) := by
      ext x; ring
    rw [heq, integral_neg, hint0 φ, neg_zero]
  have hopen : ∀ y ∈ interior K.closedInterior, p₁ y - p₂ y = 0 := fun y hy ↦ by
    have hle := nonpos_of_continuousOn_of_setIntegral_mul_test_eq_zero K (hc₁.sub hc₂) hint0 hy
    have hge := nonpos_of_continuousOn_of_setIntegral_mul_test_eq_zero K (hc₂.sub hc₁) hint0' hy
    simp only [Pi.sub_apply] at hle hge
    linarith
  intro x hx
  have hcl : x ∈ closure (interior K.closedInterior) :=
    (closure_interior_closedInterior K).symm ▸ hx
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hcl
  have htend : Tendsto (fun n ↦ p₁ (seq n) - p₂ (seq n)) atTop (𝓝 (p₁ x - p₂ x)) :=
    ((hc₁.sub hc₂) x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
        (.of_forall fun n ↦ interior_subset (hseq_mem n)))
  have hconst : (fun n ↦ p₁ (seq n) - p₂ (seq n)) = fun _ ↦ 0 :=
    funext fun n ↦ hopen (seq n) (hseq_mem n)
  rw [hconst, tendsto_const_nhds_iff] at htend
  exact sub_eq_zero.mp htend.symm

theorem hasWeakLaplacian_polyToHctLocal (K : Tri2) (k : ℕ)
    (p : Module.polyFunSubmodule Vec2 k) :
    HasWeakLaplacian K (hctLocalToW1p K k (polyToHctLocal K k p)) (Δ p.1) := by
  have hΔ_mem : Δ p.1 ∈ laplacianPolySubmodule k := laplacian_mem_laplacianPolySubmodule p.2
  have hΔ_lp : MemLp (Δ p.1) 2 (volume.restrict (hctOpen K)) :=
    memLp_laplacianPoly K ⟨Δ p.1, hΔ_mem⟩
  rw [hasWeakLaplacian_iff_forall_w1p0 K _ hΔ_lp]
  intro w
  rw [← TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]
  have hc2 : ContDiffOn ℝ 2 p.1 (hctOpen K : Set Vec2) :=
    (analyticOnNhd_of_mem_polyFunSubmodule p.2).contDiff.contDiffOn.of_le le_top
  have hval : (TauCeti.W1p.value (hctLocalToW1p K k (polyToHctLocal K k p)) : Vec2 → ℝ) =ᵐ[
      volume.restrict (hctOpen K)] p.1 := by
    filter_upwards [value_hctLocalToW1p_ae K k (polyToHctLocal K k p),
      ae_restrict_mem (hctOpen K).isOpen.measurableSet] with x hx1 hx2
    exact hx1.trans (polyToHctLocal_apply K k p (interior_subset hx2))
  have hgreen := TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
    hc2 hval hΔ_lp w
  rw [hgreen, ← integral_neg]
  refine setIntegral_congr_fun (hctOpen K).isOpen.measurableSet fun x _ ↦ ?_
  ring

/-- Local virtual element space $\tilde{V}_k(K) \subseteq W^{1,2}(\mathrm{int}\,K)$ of functions
whose boundary trace belongs to $\mathbb{B}_k(\partial K)$ and whose weak Laplacian belongs to
$P_{k-2}(K)$ (with $P_{-1} = \{0\}$ for $k \le 1$). -/
noncomputable def localVemSpace (K : Tri2) (k : ℕ) :
    Submodule ℝ (TauCeti.W1p volume (hctOpen K) 2) where
  carrier := {u |
    hctFrontierTrace K u ∈ LinearMap.range (boundaryPolyToL2 K k).toLinearMap ∧
    ∃ p ∈ laplacianPolySubmodule k, HasWeakLaplacian K u p}
  zero_mem' := ⟨by rw [map_zero]; exact Submodule.zero_mem _,
    0, Submodule.zero_mem _, hasWeakLaplacian_zero K⟩
  add_mem' {u₁ u₂} h₁ h₂ := by
    refine ⟨?_, ?_⟩
    · rw [map_add]
      exact Submodule.add_mem _ h₁.1 h₂.1
    · rcases h₁.2 with ⟨p₁, hp₁, hu₁⟩
      rcases h₂.2 with ⟨p₂, hp₂, hu₂⟩
      exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, hasWeakLaplacian_add K hu₁ hu₂
        (memLp_laplacianPoly K ⟨p₁, hp₁⟩) (memLp_laplacianPoly K ⟨p₂, hp₂⟩)⟩
  smul_mem' c {u} h := by
    refine ⟨?_, ?_⟩
    · rw [map_smul]
      exact Submodule.smul_mem _ c h.1
    · rcases h.2 with ⟨p, hp, hu⟩
      exact ⟨c • p, Submodule.smul_mem _ c hp,
        hasWeakLaplacian_smul K c hu (memLp_laplacianPoly K ⟨p, hp⟩)⟩

@[simp, grind =]
theorem mem_localVemSpace_iff {K : Tri2} {k : ℕ} {u : TauCeti.W1p volume (hctOpen K) 2} :
    u ∈ localVemSpace K k ↔
      hctFrontierTrace K u ∈ LinearMap.range (boundaryPolyToL2 K k).toLinearMap ∧
        ∃ p ∈ laplacianPolySubmodule k, HasWeakLaplacian K u p := Iff.rfl

theorem polyToHctLocal_mem_localVemSpace (K : Tri2) (k : ℕ)
    (p : Module.polyFunSubmodule Vec2 k) :
    hctLocalToW1p K k (polyToHctLocal K k p) ∈ localVemSpace K k := by
  rw [mem_localVemSpace_iff]
  refine ⟨⟨boundaryPolyOfPolyFun K k p, ?_⟩, Δ p.1, laplacian_mem_laplacianPolySubmodule p.2,
    hasWeakLaplacian_polyToHctLocal K k p⟩
  change boundaryPolyToL2 K k (boundaryPolyOfPolyFun K k p) = _
  rw [← hctBoundaryTrace_polyToHctLocal K k p, boundaryPolyToL2_hctBoundaryTrace]

private lemma existsUnique_boundaryPoly_of_mem_localVemSpace (K : Tri2) (k : ℕ)
    (u : TauCeti.W1p volume (hctOpen K) 2) (hu : u ∈ localVemSpace K k) :
    ∃! g : boundaryPolySpace K k, boundaryPolyToL2 K k g = hctFrontierTrace K u := by
  obtain ⟨g, hg⟩ := (mem_localVemSpace_iff.mp hu).1
  exact ⟨g, hg, fun g' hg' ↦ boundaryPolyToL2_injective K k (hg'.trans hg.symm)⟩

/-- Canonical boundary trace operator `localVemSpace K k →ₗ[ℝ] boundaryPolySpace K k`. -/
noncomputable def vemLocalTrace (K : Tri2) (k : ℕ) :
    localVemSpace K k →ₗ[ℝ] boundaryPolySpace K k where
  toFun u := (existsUnique_boundaryPoly_of_mem_localVemSpace K k u.1 u.2).choose
  map_add' u₁ u₂ := by
    let g₁ := (existsUnique_boundaryPoly_of_mem_localVemSpace K k u₁.1 u₁.2).choose
    let g₂ := (existsUnique_boundaryPoly_of_mem_localVemSpace K k u₂.1 u₂.2).choose
    have h₁ := (existsUnique_boundaryPoly_of_mem_localVemSpace K k u₁.1 u₁.2).choose_spec.1
    have h₂ := (existsUnique_boundaryPoly_of_mem_localVemSpace K k u₂.1 u₂.2).choose_spec.1
    refine ((existsUnique_boundaryPoly_of_mem_localVemSpace K k
      (u₁ + u₂).1 (u₁ + u₂).2).choose_spec.2 (g₁ + g₂) ?_).symm
    exact ((boundaryPolyToL2 K k).map_add g₁ g₂).trans <|
      (congrArg₂ (· + ·) h₁ h₂).trans ((hctFrontierTrace K).map_add u₁.1 u₂.1).symm
  map_smul' c u := by
    let g := (existsUnique_boundaryPoly_of_mem_localVemSpace K k u.1 u.2).choose
    have h := (existsUnique_boundaryPoly_of_mem_localVemSpace K k u.1 u.2).choose_spec.1
    refine ((existsUnique_boundaryPoly_of_mem_localVemSpace K k
      (c • u).1 (c • u).2).choose_spec.2 (c • g) ?_).symm
    exact ((boundaryPolyToL2 K k).map_smul c g).trans <|
      (congrArg (c • ·) h).trans ((hctFrontierTrace K).map_smul c u.1).symm

theorem boundaryPolyToL2_vemLocalTrace (K : Tri2) (k : ℕ) (u : localVemSpace K k) :
    boundaryPolyToL2 K k (vemLocalTrace K k u) = hctFrontierTrace K u.1 :=
  (existsUnique_boundaryPoly_of_mem_localVemSpace K k u.1 u.2).choose_spec.1

theorem vemLocalTrace_ae_eq_hctFrontierTrace (K : Tri2) (k : ℕ) (u : localVemSpace K k) :
    frontierExtFun K (vemLocalTrace K k u).1 =ᵐ[
      (μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)] hctFrontierTrace K u.1 :=
  (coeFn_boundaryPolyToL2_ae K k (vemLocalTrace K k u)).symm.trans <|
    Lp.ext_iff.mp (boundaryPolyToL2_vemLocalTrace K k u)

theorem vemLocalTrace_eq_zero_iff_mem_w1p0Submodule (K : Tri2) (k : ℕ) (u : localVemSpace K k) :
    vemLocalTrace K k u = 0 ↔ u.1 ∈ TauCeti.w1p0Submodule volume (hctOpen K) 2 := by
  rw [← hctFrontierTrace_eq_zero_iff_mem_w1p0Submodule, ← boundaryPolyToL2_vemLocalTrace K k u]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ boundaryPolyToL2_injective K k (h.trans (map_zero _).symm)⟩

theorem vemLocalTrace_polyToHctLocal (K : Tri2) (k : ℕ) (p : Module.polyFunSubmodule Vec2 k) :
    vemLocalTrace K k ⟨hctLocalToW1p K k (polyToHctLocal K k p),
      polyToHctLocal_mem_localVemSpace K k p⟩ = boundaryPolyOfPolyFun K k p := by
  apply boundaryPolyToL2_injective K k
  rw [boundaryPolyToL2_vemLocalTrace, ← hctBoundaryTrace_polyToHctLocal K k p,
    boundaryPolyToL2_hctBoundaryTrace]

private lemma eq_zero_of_mem_laplacianPolySubmodule_of_eqOn (K : Tri2) (k : ℕ)
    {p : Vec2 → ℝ} (hp : p ∈ laplacianPolySubmodule k)
    (heq : EqOn p 0 K.closedInterior) : p = 0 := by
  ext x
  by_cases hk : 2 ≤ k
  · have hp_mem : p ∈ Module.polyFunSubmodule Vec2 (k - 2) :=
      (mem_laplacianPolySubmodule_iff.mp hp).2 hk
    exact congrFun (polyFunSubmodule_eq_zero_of_eqOn_zero (nonempty_interior_closedInterior K)
      hp_mem heq) x
  · exact congrFun ((mem_laplacianPolySubmodule_iff.mp hp).1 (by omega)) x

private lemma existsUnique_laplacianPoly_of_mem_localVemSpace (K : Tri2) (k : ℕ)
    (u : TauCeti.W1p volume (hctOpen K) 2) (hu : u ∈ localVemSpace K k) :
    ∃! p : laplacianPolySubmodule k, HasWeakLaplacian K u p.1 := by
  obtain ⟨p, hp, hwp⟩ := (mem_localVemSpace_iff.mp hu).2
  refine ⟨⟨p, hp⟩, hwp, fun q hq ↦ Subtype.ext ?_⟩
  have heq := hasWeakLaplacian_unique_of_continuousOn K
    (continuousOn_laplacianPoly K q) (continuousOn_laplacianPoly K ⟨p, hp⟩) hq hwp
  have hsub : q.1 - p = 0 := eq_zero_of_mem_laplacianPolySubmodule_of_eqOn K k
    (Submodule.sub_mem _ q.2 hp) fun x hx ↦ sub_eq_zero.mpr (heq hx)
  exact sub_eq_zero.mp hsub

/-- Canonical weak Laplacian operator `localVemSpace K k →ₗ[ℝ] laplacianPolySubmodule k`. -/
noncomputable def vemLocalLaplacian (K : Tri2) (k : ℕ) :
    localVemSpace K k →ₗ[ℝ] laplacianPolySubmodule k where
  toFun u := (existsUnique_laplacianPoly_of_mem_localVemSpace K k u.1 u.2).choose
  map_add' u₁ u₂ := by
    let p₁ := (existsUnique_laplacianPoly_of_mem_localVemSpace K k u₁.1 u₁.2).choose
    let p₂ := (existsUnique_laplacianPoly_of_mem_localVemSpace K k u₂.1 u₂.2).choose
    have h₁ := (existsUnique_laplacianPoly_of_mem_localVemSpace K k u₁.1 u₁.2).choose_spec.1
    have h₂ := (existsUnique_laplacianPoly_of_mem_localVemSpace K k u₂.1 u₂.2).choose_spec.1
    refine ((existsUnique_laplacianPoly_of_mem_localVemSpace K k
      (u₁ + u₂).1 (u₁ + u₂).2).choose_spec.2 (p₁ + p₂) ?_).symm
    exact hasWeakLaplacian_add K h₁ h₂ (memLp_laplacianPoly K p₁) (memLp_laplacianPoly K p₂)
  map_smul' c u := by
    let p := (existsUnique_laplacianPoly_of_mem_localVemSpace K k u.1 u.2).choose
    have h := (existsUnique_laplacianPoly_of_mem_localVemSpace K k u.1 u.2).choose_spec.1
    refine ((existsUnique_laplacianPoly_of_mem_localVemSpace K k
      (c • u).1 (c • u).2).choose_spec.2 ((RingHom.id ℝ c) • p) ?_).symm
    exact hasWeakLaplacian_smul K c h (memLp_laplacianPoly K p)

theorem hasWeakLaplacian_vemLocalLaplacian (K : Tri2) (k : ℕ) (u : localVemSpace K k) :
    HasWeakLaplacian K u.1 (vemLocalLaplacian K k u).1 :=
  (existsUnique_laplacianPoly_of_mem_localVemSpace K k u.1 u.2).choose_spec.1

theorem vemLocalLaplacian_eq_of_hasWeakLaplacian (K : Tri2) (k : ℕ) (u : localVemSpace K k)
    {p : laplacianPolySubmodule k} (hp : HasWeakLaplacian K u.1 p.1) :
    vemLocalLaplacian K k u = p :=
  ((existsUnique_laplacianPoly_of_mem_localVemSpace K k u.1 u.2).choose_spec.2 p hp).symm

theorem vemLocalLaplacian_polyToHctLocal (K : Tri2) (k : ℕ)
    (p : Module.polyFunSubmodule Vec2 k) :
    (vemLocalLaplacian K k ⟨hctLocalToW1p K k (polyToHctLocal K k p),
      polyToHctLocal_mem_localVemSpace K k p⟩ : Vec2 → ℝ) = Δ p.1 :=
  congrArg Subtype.val <| vemLocalLaplacian_eq_of_hasWeakLaplacian K k
    ⟨hctLocalToW1p K k (polyToHctLocal K k p), polyToHctLocal_mem_localVemSpace K k p⟩
    (p := ⟨Δ p.1, laplacian_mem_laplacianPolySubmodule p.2⟩)
    (hasWeakLaplacian_polyToHctLocal K k p)

private lemma hctFrontierTrace_eq_boundaryPolyToL2_of_sub (K : Tri2) (k : ℕ)
    (g : boundaryPolySpace K k) {u : TauCeti.W1p volume (hctOpen K) 2}
    (hsub : u - hctLocalToW1p K k (liftBoundaryPoly K k g) ∈
      TauCeti.w1p0Submodule volume (hctOpen K) 2) :
    hctFrontierTrace K u = boundaryPolyToL2 K k g := by
  let u₀ := hctLocalToW1p K k (liftBoundaryPoly K k g)
  have hdiff0 : hctFrontierTrace K (u - u₀) = 0 :=
    (hctFrontierTrace_eq_zero_iff_mem_w1p0Submodule K (u - u₀)).mpr hsub
  have hsub_tr : hctFrontierTrace K u - hctFrontierTrace K u₀ = 0 :=
    ((hctFrontierTrace K).map_sub u u₀).symm.trans hdiff0
  have h1 : hctFrontierTrace K u = hctFrontierTrace K u₀ := sub_eq_zero.mp hsub_tr
  rw [h1, ← hctBoundaryTrace_liftBoundaryPoly K k g, boundaryPolyToL2_hctBoundaryTrace]

private lemma sub_mem_w1p0_of_hctFrontierTrace_eq (K : Tri2) (k : ℕ)
    (g : boundaryPolySpace K k) {v : TauCeti.W1p volume (hctOpen K) 2}
    (hv : hctFrontierTrace K v = boundaryPolyToL2 K k g) :
    v - hctLocalToW1p K k (liftBoundaryPoly K k g) ∈
      TauCeti.w1p0Submodule volume (hctOpen K) 2 := by
  let u₀ := hctLocalToW1p K k (liftBoundaryPoly K k g)
  rw [← hctFrontierTrace_eq_zero_iff_mem_w1p0Submodule]
  have h2 : hctFrontierTrace K u₀ = boundaryPolyToL2 K k g := by
    rw [← hctBoundaryTrace_liftBoundaryPoly K k g, boundaryPolyToL2_hctBoundaryTrace]
  exact ((hctFrontierTrace K).map_sub v u₀).trans (sub_eq_zero.mpr (hv.trans h2.symm))

section LocalVemSobolev

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma laplacianCoeff (K : Tri2) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
        ((0 : Vec2 → Vec2) x) ((0 : Vec2 → ℝ) x)) ⊤
      (volume.restrict (hctOpen K : Set Vec2)) :=
  let h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin 2) (hctOpen K : Set Vec2)
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := hctOpen K)
    (b := 0) (c := 0) (beta := 0) (gamma := 0)
    h1.upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _x hx eta xi ↦ h1.upper_bound hx eta xi)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma hctOpen_isCoercive (K : Tri2) :
    IsCoercive (TauCeti.PDE.energyFormH1L0 (laplacianCoeff K)) := by
  have hQ_fin : (volume : Measure Vec2) (hctOpen K) ≠ (∞ : ℝ≥0∞) :=
    (isBounded_interior_closedInterior K).measure_lt_top.ne
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin 2) (hctOpen K : Set Vec2)
  have hfin : Module.finrank ℝ Vec2 = Fintype.card (Fin 2) := finrank_euclideanSpace
  obtain ⟨P, hPfin, hP⟩ :
      ∃ P : ℝ≥0∞, P ≠ (∞ : ℝ≥0∞) ∧ ∀ v : TauCeti.W1p0 volume (hctOpen K) 2,
        eLpNorm (TauCeti.W1p.value (v : TauCeti.W1p volume (hctOpen K) 2)) 2
            (volume.restrict (hctOpen K : Set Vec2)) ≤
          P * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume (hctOpen K) 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hQ_fin), fun v ↦
      TauCeti.W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (mu := volume) (q := 2)
        ENNReal.ofNat_ne_top hQ_fin le_rfl (δ := 0) (by simp) (by rw [hfin]; positivity) v.2⟩
  have hPR : ∀ v : TauCeti.W1p0 volume (hctOpen K) 2,
      ‖TauCeti.W1p.value (v : TauCeti.W1p volume (hctOpen K) 2)‖ ≤
        P.toReal * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume (hctOpen K) 2)‖ := fun v ↦ by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP v)
    rwa [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def] at this
  have hC : (0 : ℝ) < 1 / (P.toReal ^ 2 + 1) := by positivity
  have hlower : ∀ w : TauCeti.W1p0 volume (hctOpen K) 2,
      1 / (P.toReal ^ 2 + 1) * ‖w‖ ^ 2 ≤
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
          (w : TauCeti.W1p volume (hctOpen K) 2) (w : TauCeti.W1p volume (hctOpen K) 2) :=
    fun w ↦ h1.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0)
      aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ ↦ rfl)
      (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (hPR w)
  exact TauCeti.PDE.isCoercive_energyFormH1L0 (laplacianCoeff K) hC hlower

private noncomputable def negDirichletForcingPoly (K : Tri2) {k : ℕ}
    (p : laplacianPolySubmodule k) : StrongDual ℝ (TauCeti.W1p0 volume (hctOpen K) 2) :=
  -TauCeti.PDE.dirichletForcing ((memLp_laplacianPoly K p).toLp p.1)

private lemma negDirichletForcingPoly_apply (K : Tri2) {k : ℕ}
    (p : laplacianPolySubmodule k) (w : TauCeti.W1p0 volume (hctOpen K) 2) :
    negDirichletForcingPoly K p w =
      -∫ x in hctOpen K, p.1 x *
        TauCeti.W1p.value (w : TauCeti.W1p volume (hctOpen K) 2) x := by
  change -(TauCeti.PDE.dirichletForcing ((memLp_laplacianPoly K p).toLp p.1) w) = _
  rw [TauCeti.PDE.dirichletForcing_apply_eq_setIntegral]
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [(memLp_laplacianPoly K p).coeFn_toLp] with x hx
  rw [hx]

private lemma energyFormH1_eq_negDirichletForcingPoly_iff (K : Tri2) {k : ℕ}
    (v : TauCeti.W1p volume (hctOpen K) 2) (p : laplacianPolySubmodule k) :
    (∀ w : TauCeti.W1p0 volume (hctOpen K) 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 v
        (w : TauCeti.W1p volume (hctOpen K) 2) = negDirichletForcingPoly K p w) ↔
      HasWeakLaplacian K v p.1 := by
  rw [hasWeakLaplacian_iff_forall_w1p0 K v (memLp_laplacianPoly K p)]
  refine forall_congr' fun w ↦ ?_
  have he :=
    TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner v (w : TauCeti.W1p volume (hctOpen K) 2)
  have hf := negDirichletForcingPoly_apply K p w
  exact ⟨fun h ↦ he.symm.trans (h.trans hf), fun h ↦ he.trans (h.trans hf.symm)⟩

private lemma existsUnique_localVemSpace_of_trace_laplacian (K : Tri2) (k : ℕ)
    (g : boundaryPolySpace K k) (p : laplacianPolySubmodule k) :
    ∃! u : localVemSpace K k,
      vemLocalTrace K k u = g ∧ vemLocalLaplacian K k u = p := by
  let u₀ : TauCeti.W1p volume (hctOpen K) 2 := hctLocalToW1p K k (liftBoundaryPoly K k g)
  obtain ⟨u, ⟨hu_sub, hu_eq⟩, hu_uniq⟩ :=
    TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq
      (laplacianCoeff K) (hctOpen_isCoercive K) u₀ (negDirichletForcingPoly K p)
  have htr_eq : hctFrontierTrace K u = boundaryPolyToL2 K k g :=
    hctFrontierTrace_eq_boundaryPolyToL2_of_sub K k g hu_sub
  have hlap_eq : HasWeakLaplacian K u p.1 :=
    (energyFormH1_eq_negDirichletForcingPoly_iff K u p).mp hu_eq
  have hu_mem : u ∈ localVemSpace K k := mem_localVemSpace_iff.mpr
    ⟨⟨g, htr_eq.symm⟩, p.1, p.2, hlap_eq⟩
  refine ⟨⟨u, hu_mem⟩, ⟨?_, ?_⟩, ?_⟩
  · apply boundaryPolyToL2_injective K k
    rw [boundaryPolyToL2_vemLocalTrace, htr_eq]
  · exact vemLocalLaplacian_eq_of_hasWeakLaplacian K k ⟨u, hu_mem⟩ hlap_eq
  · rintro ⟨v, hv⟩ ⟨hv_tr, hv_lap⟩
    have hv_tr_l2 : hctFrontierTrace K v = boundaryPolyToL2 K k g := by
      rw [← boundaryPolyToL2_vemLocalTrace K k ⟨v, hv⟩, hv_tr]
    have hv_sub := sub_mem_w1p0_of_hctFrontierTrace_eq K k g hv_tr_l2
    have hlap_v : HasWeakLaplacian K v p.1 := by
      rw [← hv_lap]
      exact hasWeakLaplacian_vemLocalLaplacian K k ⟨v, hv⟩
    have hv_eq := (energyFormH1_eq_negDirichletForcingPoly_iff K v p).mpr hlap_v
    exact Subtype.ext (hu_uniq v ⟨hv_sub, hv_eq⟩)

end LocalVemSobolev

/-- Canonical linear isomorphism $\tilde{V}_k(K) \simeq \mathbb{B}_k(\partial K) \times P_{k-2}(K)$
(with $P_{-1} = \{0\}$ for $k \le 1$). -/
noncomputable def localVemSpaceEquiv (K : Tri2) (k : ℕ) :
    localVemSpace K k ≃ₗ[ℝ] boundaryPolySpace K k × laplacianPolySubmodule k where
  toFun u := (vemLocalTrace K k u, vemLocalLaplacian K k u)
  map_add' u₁ u₂ := Prod.ext ((vemLocalTrace K k).map_add u₁ u₂)
    ((vemLocalLaplacian K k).map_add u₁ u₂)
  map_smul' c u := Prod.ext ((vemLocalTrace K k).map_smul c u)
    ((vemLocalLaplacian K k).map_smul c u)
  invFun gp := (existsUnique_localVemSpace_of_trace_laplacian K k gp.1 gp.2).choose
  left_inv u := by
    have hs := (existsUnique_localVemSpace_of_trace_laplacian K k (vemLocalTrace K k u)
      (vemLocalLaplacian K k u)).choose_spec.1
    exact ((existsUnique_localVemSpace_of_trace_laplacian K k (vemLocalTrace K k u)
      (vemLocalLaplacian K k u)).unique hs ⟨rfl, rfl⟩)
  right_inv gp := by
    have hs := (existsUnique_localVemSpace_of_trace_laplacian K k gp.1 gp.2).choose_spec.1
    exact Prod.ext hs.1 hs.2

instance instFiniteDimensionalLocalVemSpace (K : Tri2) (k : ℕ) :
    FiniteDimensional ℝ (localVemSpace K k) :=
  (localVemSpaceEquiv K k).symm.finiteDimensional

theorem isClosed_localVemSpace (K : Tri2) (k : ℕ) :
    IsClosed (localVemSpace K k : Set (TauCeti.W1p volume (hctOpen K) 2)) := by
  let _ := TauCeti.PDE.instSeminormedAddCommGroupW1p (mu := volume) (Omega := hctOpen K)
  let _ := TauCeti.PDE.instNormedSpaceW1p (mu := volume) (Omega := hctOpen K)
  exact (localVemSpace K k).isClosed_of_finiteDimensional

private lemma eq_zero_of_localHctGradInterp_eq_zero (K : Tri2) (k : ℕ) (u : localVemSpace K k)
    (hzero : localHctGradInterp K k (vemLocalTrace K k u, u.1) = 0) : u = 0 := by
  have htr0 : vemLocalTrace K k u = 0 := by
    have htr := localHctGradInterp_boundaryTrace K k (vemLocalTrace K k u) u.1
    rw [hzero, map_zero] at htr
    exact htr.symm
  have hlap0 : vemLocalLaplacian K k u = 0 := by
    by_cases hk : 2 ≤ k
    · let p₀ : Module.polyFunSubmodule Vec2 (k - 2) :=
        ⟨(vemLocalLaplacian K k u).1,
          (mem_laplacianPolySubmodule_iff.mp (vemLocalLaplacian K k u).2).2 hk⟩
      let w : hctLocalZeroSpace K k := hctBarycenterMul K k hk p₀
      have hweak := (hasWeakLaplacian_iff_forall_w1p0 K u.1
        (memLp_laplacianPoly K (vemLocalLaplacian K k u))).mp
        (hasWeakLaplacian_vemLocalLaplacian K k u) (hctLocalZeroToW1p0 K k w)
      have hgrad0 := localHctGradInterp_grad_eq K k (vemLocalTrace K k u) u.1 w
      have hgrad_zero :
          TauCeti.W1p.gradient
            (hctLocalToW1p K k (localHctGradInterp K k (vemLocalTrace K k u, u.1))) = 0 := by
        rw [hzero, map_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
      have hinner0 :
          ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫ = 0 := by
        calc ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫
            = ⟪TauCeti.W1p.gradient
                (hctLocalToW1p K k (localHctGradInterp K k (vemLocalTrace K k u, u.1))),
                TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫ := hgrad0.symm
          _ = ⟪(0 : Lp Vec2 2 (volume.restrict (hctOpen K : Set Vec2))),
                TauCeti.W1p.gradient (hctLocalToW1p K k w.1)⟫ := by rw [hgrad_zero]
          _ = 0 := inner_zero_left _
      have hint_w :
          -∫ x in hctOpen K, (vemLocalLaplacian K k u).1 x *
              TauCeti.W1p.value (hctLocalToW1p K k w.1) x = 0 :=
        hweak.symm.trans hinner0
      have hint0 : ∫ x in interior K.closedInterior, p₀.1 x * (w : hctLocalSpace K k) x = 0 := by
        have hp₀_eq : (vemLocalLaplacian K k u).1 = p₀.1 := rfl
        have hw_eq : (w.1 : Vec2 → ℝ) = (w : hctLocalSpace K k) := rfl
        have heq_int : ∫ x in hctOpen K, (vemLocalLaplacian K k u).1 x *
            TauCeti.W1p.value (hctLocalToW1p K k w.1) x =
            ∫ x in interior K.closedInterior, p₀.1 x * (w : hctLocalSpace K k) x := by
          refine integral_congr_ae ?_
          filter_upwards [value_hctLocalToW1p_ae K k w.1] with x hx
          exact congrArg₂ (· * ·) (congrFun hp₀_eq x) (hx.trans (congrFun hw_eq x))
        exact heq_int.symm.trans (neg_eq_zero.mp hint_w)
      have hp0_zero := eq_zero_of_setIntegral_mul_hctBarycenterMul_eq_zero K k hk p₀ hint0
      exact Subtype.ext (show (vemLocalLaplacian K k u).1 = 0 from congrArg Subtype.val hp0_zero)
    · exact Subtype.ext ((mem_laplacianPolySubmodule_iff.mp (vemLocalLaplacian K k u).2).1
        (by omega))
  exact (localVemSpaceEquiv K k).injective
    (Prod.ext (htr0.trans (map_zero (vemLocalTrace K k)).symm)
      (hlap0.trans (map_zero (vemLocalLaplacian K k)).symm))

/-- **Local Lemma 2.1**: on $\tilde{V}_k(K)$, the local HCT gradient projection
`u ↦ localHctGradInterp K k (vemLocalTrace K k u, u)` is injective. -/
theorem localHctGradInterp_injective_on_localVemSpace (K : Tri2) (k : ℕ) :
    Function.Injective (fun u : localVemSpace K k ↦
      localHctGradInterp K k (vemLocalTrace K k u, u.1)) := by
  let L : localVemSpace K k →ₗ[ℝ] hctLocalSpace K k :=
    (localHctGradInterp K k).comp
      ((vemLocalTrace K k).prod ((localVemSpace K k).subtype))
  intro u₁ u₂ hu
  refine sub_eq_zero.mp (eq_zero_of_localHctGradInterp_eq_zero K k (u₁ - u₂) ?_)
  change L (u₁ - u₂) = 0
  exact (L.map_sub u₁ u₂).trans (sub_eq_zero.mpr hu)

end LocalVemSpace

end Papers.arxiv_2309_09660

end
