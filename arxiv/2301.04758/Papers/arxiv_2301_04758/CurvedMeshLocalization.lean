module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04758.CurvedElementGreen

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Curved-Mesh Integration by Parts and Interior-Face Bump Localization

This module proves integrability of cellwise-`C¹` vector and tensor fields, their row-divergences,
and broken contractions on an arbitrary conforming curved quadrilateral mesh (`CurvedQuadMesh`),
sums the curved-element tensor Green's identity into the mesh-wide integration-by-parts identity
(`mesh_tensor_ibp`), and establishes the smooth-bump face-localization fundamental lemma
(`hasZeroTensorJump_of_interiorFaceJumpIntegral_eq_zero`) for Samuel Olivier and Terry S. Haut,
*High-Order Mixed Finite Element Variable Eddington Factor Methods* (`arXiv:2301.04758`, Sections
3.3 and 5.1).

## Main declarations

* `Papers.arxiv_2301_04758.CurvedQuadMesh.CellwiseC1Vec.memLp_two`
* `Papers.arxiv_2301_04758.CurvedQuadMesh.CellwiseC1Tensor.memLp_top`
* `Papers.arxiv_2301_04758.CurvedQuadMesh.CellwiseC1Tensor.memLp_two_tensorDiv`
* `Papers.arxiv_2301_04758.CurvedQuadMesh.memLp_two_brokenGradContract`
* `Papers.arxiv_2301_04758.CurvedQuadMesh.mesh_tensor_ibp`
* `Papers.arxiv_2301_04758.CurvedQuadMesh.hasZeroTensorJump_of_interiorFaceJumpIntegral_eq_zero`

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  * Section 3.3 (Proposition 1, , lines 347–397) and Section 5.1 (Proposition 2,
    , Eq. line 573, lines 549–586): $L^\infty$ and $L^2$ regularity of
    cellwise-$C^1$ fields on curved quadrilateral meshes, telescoping curved-element tensor Green's
    identities into two-sided interior-face jump integrals, and localizing vanishing face-jump
    integrals against compactly supported smooth test functions `𝓓(ℳ.domain, ℝ)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04758

namespace CurvedQuadMesh

open MeasureTheory Set TopologicalSpace Filter Topology Metric
open scoped ContDiff Distributions Gradient InnerProductSpace Matrix

private lemma continuousOn_sum_fin2 {α : Type*} [TopologicalSpace α] {s : Set α}
    (f : Fin 2 → α → ℝ) (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin 2, f i x) s := by
  simp_rw [Fin.sum_univ_two]; exact (hf 0).add (hf 1)

private lemma memLp_openCell_of_continuousOn {F : Type*} [NormedAddCommGroup F] {p : ENNReal}
    (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells) {f : Plane → F}
    (hc : ContinuousOn f (ℳ.closedCell k)) :
    MemLp f p (volume.restrict (ℳ.openCell k)) := by
  have hmeas : MeasurableSet (ℳ.openCell k) := (ℳ.isOpen_openCell k).measurableSet
  have hlt : volume (ℳ.openCell k) < ⊤ :=
    (measure_mono (ℳ.openCell_subset_closedCell k)).trans_lt
      (ℳ.isCompact_closedCell k).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (ℳ.openCell k)) := isFiniteMeasure_restrict.mpr hlt.ne
  obtain ⟨C, hC⟩ := (ℳ.isCompact_closedCell k).exists_bound_of_continuousOn hc
  refine MemLp.of_bound
    (hc.aestronglyMeasurable_of_subset_isCompact (ℳ.isCompact_closedCell k) hmeas
      (ℳ.openCell_subset_closedCell k)) C ?_
  filter_upwards [ae_restrict_mem hmeas] with x hx
  exact hC x (ℳ.openCell_subset_closedCell k hx)

/-- A cellwise-`C¹` vector field on a curved quadrilateral mesh is square-integrable on `Ω`. -/
theorem CellwiseC1Vec.memLp_two {ℳ : CurvedQuadMesh} {v : Plane → Plane}
    (hv : CellwiseC1Vec ℳ v) :
    MemLp v 2 (volume.restrict (ℳ.domain : Set Plane)) := by
  have hcell : ∀ k : Fin ℳ.numCells, MemLp v 2 (volume.restrict (ℳ.openCell k)) := fun k ↦ by
    refine (memLp_openCell_of_continuousOn ℳ k
      ((hv.contDiffOn k).continuousOn.mono (hv.closedCell_subset k))).ae_eq ?_
    exact (ae_restrict_mem (ℳ.isOpen_openCell k).measurableSet).mono fun x hx ↦
      hv.eqOn_openCell k hx
  have hae : (⋃ k : Fin ℳ.numCells, ℳ.openCell k) =ᵐ[volume] (ℳ.domain : Set Plane) := by
    simp_rw [openCell_def]; exact ℳ.iUnion_openCell_ae_eq_domain
  rw [← Measure.restrict_congr_set hae]
  exact MemLp.restrict_of_subset_iUnion Subset.rfl hcell

private lemma classicalTensorDiv_eq_cellVal_on_openCell {ℳ : CurvedQuadMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {k : Fin ℳ.numCells} {x : Plane} (hx : x ∈ ℳ.openCell k) :
    classicalTensorDiv (hS.cellVal k) x = classicalTensorDiv S x := by
  ext a; simp only [classicalTensorDiv_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have heq : (fun y ↦ hS.cellVal k y a b) =ᶠ[𝓝 x] (fun y ↦ S y a b) :=
    Filter.eventuallyEq_of_mem ((ℳ.isOpen_openCell k).mem_nhds hx) fun y hy ↦
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M a b) (hS.eqOn_openCell k hy)
  rw [heq.fderiv_eq]

private lemma continuousOn_tensorDiv_cell {ℳ : CurvedQuadMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S) (k : Fin ℳ.numCells) :
    ContinuousOn (classicalTensorDiv (hS.cellVal k)) (ℳ.closedCell k) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun a ↦ continuousOn_sum_fin2 _ fun b ↦
      (((hS.contDiffOn k a b).continuousOn_fderiv_of_isOpen (hS.isOpen_cellOpen k)
        le_rfl).clm_apply continuousOn_const).mono (hS.closedCell_subset k))

/-- Every entry of a cellwise-`C¹` tensor field on a curved mesh belongs to `L^∞(Ω)`. -/
theorem CellwiseC1Tensor.memLp_top {ℳ : CurvedQuadMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S) (a b : Fin 2) :
    MemLp (fun x ↦ S x a b) ⊤ (volume.restrict (ℳ.domain : Set Plane)) := by
  have hcell : ∀ k : Fin ℳ.numCells,
      MemLp (fun x ↦ S x a b) ⊤ (volume.restrict (ℳ.openCell k)) := fun k ↦ by
    refine (memLp_openCell_of_continuousOn ℳ k
      ((hS.contDiffOn k a b).continuousOn.mono (hS.closedCell_subset k))).ae_eq ?_
    exact (ae_restrict_mem (ℳ.isOpen_openCell k).measurableSet).mono fun x hx ↦
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M a b) (hS.eqOn_openCell k hx)
  have hae : (⋃ k : Fin ℳ.numCells, ℳ.openCell k) =ᵐ[volume] (ℳ.domain : Set Plane) := by
    simp_rw [openCell_def]; exact ℳ.iUnion_openCell_ae_eq_domain
  rw [← Measure.restrict_congr_set hae]
  exact MemLp.restrict_of_subset_iUnion Subset.rfl hcell

/-- The classical row-divergence of a cellwise-`C¹` tensor field is square-integrable on `Ω`. -/
theorem CellwiseC1Tensor.memLp_two_tensorDiv {ℳ : CurvedQuadMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S) :
    MemLp (classicalTensorDiv S) 2 (volume.restrict (ℳ.domain : Set Plane)) := by
  have hcell : ∀ k : Fin ℳ.numCells,
      MemLp (classicalTensorDiv S) 2 (volume.restrict (ℳ.openCell k)) := fun k ↦ by
    refine (memLp_openCell_of_continuousOn ℳ k (continuousOn_tensorDiv_cell hS k)).ae_eq ?_
    exact (ae_restrict_mem (ℳ.isOpen_openCell k).measurableSet).mono fun x hx ↦
      classicalTensorDiv_eq_cellVal_on_openCell hS hx
  have hae : (⋃ k : Fin ℳ.numCells, ℳ.openCell k) =ᵐ[volume] (ℳ.domain : Set Plane) := by
    simp_rw [openCell_def]; exact ℳ.iUnion_openCell_ae_eq_domain
  rw [← Measure.restrict_congr_set hae]
  exact MemLp.restrict_of_subset_iUnion Subset.rfl hcell

private lemma continuousOn_frobInner_cell (ℳ : CurvedQuadMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) (k : Fin ℳ.numCells) :
    ContinuousOn (fun x ↦ frobInner (vecJacobian (hv.cellVal k) x) (hS.cellVal k x))
      (ℳ.closedCell k) := by
  have hv_fd := (hv.contDiffOn k).continuousOn_fderiv_of_isOpen (hv.isOpen_cellOpen k) le_rfl
  simp_rw [frobInner_def]
  exact continuousOn_sum_fin2 _ fun a ↦ continuousOn_sum_fin2 _ fun b ↦
    (((EuclideanSpace.proj a).continuous.comp_continuousOn
      (hv_fd.clm_apply continuousOn_const)).mono (hv.closedCell_subset k)).mul
      ((hS.contDiffOn k a b).continuousOn.mono (hS.closedCell_subset k))

/-- The broken tensor-gradient contraction `∇_h v : S` is square-integrable on `ℳ.domain`. -/
theorem memLp_two_brokenGradContract {ℳ : CurvedQuadMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) :
    MemLp (ℳ.brokenGradContract S v) 2 (volume.restrict (ℳ.domain : Set Plane)) := by
  have hcell : ∀ k : Fin ℳ.numCells,
      MemLp (ℳ.brokenGradContract S v) 2 (volume.restrict (ℳ.openCell k)) := fun k ↦ by
    refine (memLp_openCell_of_continuousOn ℳ k (ℳ.continuousOn_frobInner_cell hS hv k)).ae_eq ?_
    refine (ae_restrict_mem (ℳ.isOpen_openCell k).measurableSet).mono fun x hx ↦ ?_
    have hfd_eq : fderiv ℝ (hv.cellVal k) x = fderiv ℝ v x :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem
        ((ℳ.isOpen_openCell k).mem_nhds hx) (hv.eqOn_openCell k))
    rw [brokenGradContract_def]
    simp only [frobInner_def, vecJacobian_apply, hfd_eq, hS.eqOn_openCell k hx]
  have hae : (⋃ k : Fin ℳ.numCells, ℳ.openCell k) =ᵐ[volume] (ℳ.domain : Set Plane) := by
    simp_rw [openCell_def]; exact ℳ.iUnion_openCell_ae_eq_domain
  rw [← Measure.restrict_congr_set hae]
  exact MemLp.restrict_of_subset_iUnion Subset.rfl hcell

/-! ### Mesh-wide curved tensor integration by parts -/

private lemma continuousOn_edgeFlux (ℳ : CurvedQuadMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) (u : 𝓓(ℳ.domain, ℝ))
    (k : Fin ℳ.numCells) (e : Fin 4) :
    ContinuousOn (fun t ↦
      ⟪hv.cellVal k (ofFin2 (ℳ.cellMap k (edgeParam e t))),
        matMulVec (hS.cellVal k (ofFin2 (ℳ.cellMap k (edgeParam e t))))
          (ofFin2 (physEdgeOutwardNormal (ℳ.cellMap k) e t))⟫_ℝ *
      u (ofFin2 (ℳ.cellMap k (edgeParam e t))) *
      physEdgeSpeed (ℳ.cellMap k) e t) (Icc (0 : ℝ) 1) := by
  have hep : Continuous (edgeParam e) := by
    fin_cases e <;> exact continuous_pi fun i ↦ by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, edgeParam_zero, edgeParam_one,
          edgeParam_two, edgeParam_three, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hmaps : MapsTo (fun t ↦ ofFin2 (ℳ.cellMap k (edgeParam e t))) (Icc (0 : ℝ) 1)
      (ℳ.closedCell k) := fun t ht ↦ by
    rw [closedCell_def]
    exact ⟨ℳ.cellMap k (edgeParam e t),
      ⟨edgeParam e t, edgeParam_mem_closedUnitSquare2D e ht, rfl⟩, rfl⟩
  have hpt : ContinuousOn (fun t ↦ ofFin2 (ℳ.cellMap k (edgeParam e t))) (Icc (0 : ℝ) 1) :=
    continuous_ofFin2.comp_continuousOn
      ((ℳ.contDiffOn_cellMap k).continuousOn.comp hep.continuousOn
        (fun t ht ↦ ℳ.closedUnitSquare_subset_refOpen k (edgeParam_mem_closedUnitSquare2D e ht)))
  have hfd_T := ((ℳ.contDiffOn_cellMap k).of_le (by norm_num)).continuousOn_fderiv_of_isOpen
    (ℳ.isOpen_refOpen k) le_rfl
  have hvel : ContinuousOn (fun t ↦ jacobianMatrix (ℳ.cellMap k) (edgeParam e t) *ᵥ
      refEdgeTangent e) (Icc (0 : ℝ) 1) :=
    continuousOn_pi.mpr fun i ↦ by
      simp_rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hF : ∀ j, ContinuousOn (fun t ↦ jacobianMatrix (ℳ.cellMap k) (edgeParam e t) i j)
          (Icc (0 : ℝ) 1) := fun j ↦ by
        have hF' : ContinuousOn (fun ξ ↦ jacobianMatrix (ℳ.cellMap k) ξ i j) (ℳ.refOpen k) := by
          simp_rw [jacobianMatrix_apply]
          exact (continuous_apply i).comp_continuousOn (hfd_T.clm_apply continuousOn_const)
        exact hF'.comp hep.continuousOn
          (fun t ht ↦ ℳ.closedUnitSquare_subset_refOpen k (edgeParam_mem_closedUnitSquare2D e ht))
      exact ((hF 0).mul continuousOn_const).add ((hF 1).mul continuousOn_const)
  have hspd : ContinuousOn (fun t ↦ physEdgeSpeed (ℳ.cellMap k) e t) (Icc (0 : ℝ) 1) := by
    simp_rw [physEdgeSpeed_def, dotProduct, Fin.sum_univ_two]
    exact Real.continuous_sqrt.comp_continuousOn
      ((((continuous_apply 0).comp_continuousOn hvel).mul
        ((continuous_apply 0).comp_continuousOn hvel)).add
        (((continuous_apply 1).comp_continuousOn hvel).mul
          ((continuous_apply 1).comp_continuousOn hvel)))
  have hnrm : ContinuousOn (fun t ↦ ofFin2 (physEdgeOutwardNormal (ℳ.cellMap k) e t))
      (Icc (0 : ℝ) 1) := by
    have hrot : ContinuousOn (fun t ↦ rotCW (jacobianMatrix (ℳ.cellMap k) (edgeParam e t) *ᵥ
        refEdgeTangent e)) (Icc (0 : ℝ) 1) :=
      continuousOn_pi.mpr fun i ↦ by
        fin_cases i
        · exact (continuous_apply 1).comp_continuousOn hvel
        · exact ((continuous_apply 0).comp_continuousOn hvel).neg
    simp_rw [physEdgeOutwardNormal_def]
    exact continuous_ofFin2.comp_continuousOn
      ((hspd.inv₀ fun t ht ↦ (physEdgeSpeed_pos e (ℳ.jacobianDet_pos k _
        (ℳ.closedUnitSquare_subset_refOpen k
          (edgeParam_mem_closedUnitSquare2D e ht))).ne').ne').smul hrot)
  have hv_c : ContinuousOn (fun t ↦ hv.cellVal k (ofFin2 (ℳ.cellMap k (edgeParam e t))))
      (Icc (0 : ℝ) 1) :=
    ((hv.contDiffOn k).continuousOn.mono (hv.closedCell_subset k)).comp hpt hmaps
  have hSn_c : ContinuousOn (fun t ↦ matMulVec (hS.cellVal k (ofFin2 (ℳ.cellMap k (edgeParam e t))))
      (ofFin2 (physEdgeOutwardNormal (ℳ.cellMap k) e t))) (Icc (0 : ℝ) 1) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun a ↦ continuousOn_sum_fin2 _ fun b ↦
        (((hS.contDiffOn k a b).continuousOn.mono (hS.closedCell_subset k)).comp hpt hmaps).mul
          ((EuclideanSpace.proj b).continuous.comp_continuousOn hnrm))
  exact ((hv_c.inner hSn_c).mul (u.continuous.comp_continuousOn hpt)).mul hspd

private theorem curved_cell_greens_identity (ℳ : CurvedQuadMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) (u : 𝓓(ℳ.domain, ℝ)) (k : Fin ℳ.numCells) :
    (∫ x in ℳ.openCell k,
        frobInner (vecJacobian (hv.cellVal k) x) (hS.cellVal k x) * (u : Plane → ℝ) x) +
      (∫ x in ℳ.openCell k,
        ⟪hv.cellVal k x, (u : Plane → ℝ) x • classicalTensorDiv (hS.cellVal k) x +
          matMulVec (hS.cellVal k x) (∇ (u : Plane → ℝ) x)⟫_ℝ) =
      ∑ e : Fin 4, ∫ t in (0 : ℝ)..1,
        ⟪hv.cellVal k (ofFin2 (ℳ.cellMap k (edgeParam e t))),
          matMulVec (hS.cellVal k (ofFin2 (ℳ.cellMap k (edgeParam e t))))
            (ofFin2 (physEdgeOutwardNormal (ℳ.cellMap k) e t))⟫_ℝ *
        u (ofFin2 (ℳ.cellMap k (edgeParam e t))) * physEdgeSpeed (ℳ.cellMap k) e t := by
  let Uphys' : Set (Fin 2 → ℝ) :=
    ℳ.physOpen k ∩ (ofFin2 ⁻¹' (hv.cellOpen k ∩ hS.cellOpen k))
  let Uhat' : Set (Fin 2 → ℝ) := ℳ.refOpen k ∩ (ℳ.cellMap k ⁻¹' Uphys')
  have hUphys' : IsOpen Uphys' :=
    (ℳ.isOpen_physOpen k).inter
      (((hv.isOpen_cellOpen k).inter (hS.isOpen_cellOpen k)).preimage continuous_ofFin2)
  have hKphys' : ℳ.cellMap k '' closedUnitSquare2D ⊆ Uphys' := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have hmem : ofFin2 (ℳ.cellMap k ξ) ∈ ℳ.closedCell k := by
      rw [closedCell_def]; exact ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    exact ⟨ℳ.image_closedUnitSquare_subset_physOpen k ⟨ξ, hξ, rfl⟩,
      hv.closedCell_subset k hmem, hS.closedCell_subset k hmem⟩
  have hUhat' : IsOpen Uhat' :=
    (ℳ.contDiffOn_cellMap k).continuousOn.isOpen_inter_preimage (ℳ.isOpen_refOpen k) hUphys'
  have hKhat' : closedUnitSquare2D ⊆ Uhat' := fun ξ hξ ↦
    ⟨ℳ.closedUnitSquare_subset_refOpen k hξ, hKphys' ⟨ξ, hξ, rfl⟩⟩
  have hsub_v : ofFin2 '' Uphys' ⊆ hv.cellOpen k := by
    rintro _ ⟨ξ, ⟨_, hξv, _⟩, rfl⟩; exact hξv
  have hsub_S : ofFin2 '' Uphys' ⊆ hS.cellOpen k := by
    rintro _ ⟨ξ, ⟨_, _, hξS⟩, rfl⟩; exact hξS
  rw [openCell_def]
  exact tensor_greens_identity_curvedQuad hUhat' hKhat' hUphys' hKphys'
    ((ℳ.contDiffOn_cellMap k).mono inter_subset_left)
    ((ℳ.contDiffOn_cellInv k).mono inter_subset_left)
    (fun ξ hξ ↦ ℳ.left_inv k ξ hξ.1) (fun x hx ↦ ℳ.right_inv k x hx.1)
    (fun ξ hξ ↦ ℳ.jacobianDet_pos k ξ hξ.1)
    ((hv.contDiffOn k).mono hsub_v) (fun a b ↦ (hS.contDiffOn k a b).mono hsub_S)
    (u.contDiff.of_le (by simp))

/-- Mesh-wide tensor integration by parts on any conforming curved quadrilateral mesh `ℳ`:
for any cellwise-`C¹` tensor `S`, cellwise-`C¹` vector field `v`, and compactly supported smooth
test function `u : 𝓓(ℳ.domain, ℝ)`,
`∫_Ω (∇_h v : S) u + ∫_Ω ⟨v, u (∇ · S) + S ∇u⟩ = ∫_{Γ₀} [[v · S n]] u ds`. -/
theorem mesh_tensor_ibp (ℳ : CurvedQuadMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) (u : 𝓓(ℳ.domain, ℝ)) :
    (∫ x in (ℳ.domain : Set Plane), ℳ.brokenGradContract S v x * (u : Plane → ℝ) x) +
      (∫ x in (ℳ.domain : Set Plane),
        ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
          matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ) =
      ℳ.interiorFaceJumpIntegral hS hv (u : Plane → ℝ) := by
  have hu_c1 : ContDiff ℝ 1 (u : Plane → ℝ) := u.contDiff.of_le (by simp)
  have hae1 : ∀ k, (fun x ↦ ℳ.brokenGradContract S v x * (u : Plane → ℝ) x) =ᵐ[
        volume.restrict (ℳ.openCell k)]
      (fun x ↦ frobInner (vecJacobian (hv.cellVal k) x) (hS.cellVal k x) * (u : Plane → ℝ) x) :=
    fun k ↦ (ae_restrict_mem (ℳ.isOpen_openCell k).measurableSet).mono fun x hx ↦ by
      have hfd_eq : fderiv ℝ (hv.cellVal k) x = fderiv ℝ v x :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem
          ((ℳ.isOpen_openCell k).mem_nhds hx) (hv.eqOn_openCell k))
      dsimp only
      rw [brokenGradContract_def]
      simp only [frobInner_def, vecJacobian_apply, hfd_eq, hS.eqOn_openCell k hx]
  have hae2 : ∀ k, (fun x ↦ ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
        matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ) =ᵐ[volume.restrict (ℳ.openCell k)]
      (fun x ↦ ⟪hv.cellVal k x, (u : Plane → ℝ) x • classicalTensorDiv (hS.cellVal k) x +
        matMulVec (hS.cellVal k x) (∇ (u : Plane → ℝ) x)⟫_ℝ) := fun k ↦
    (ae_restrict_mem (ℳ.isOpen_openCell k).measurableSet).mono fun x hx ↦ by
      dsimp only
      rw [hv.eqOn_openCell k hx, hS.eqOn_openCell k hx,
        classicalTensorDiv_eq_cellVal_on_openCell hS hx]
  have hint1 : ∀ k, IntegrableOn (fun x ↦ ℳ.brokenGradContract S v x * (u : Plane → ℝ) x)
      (ℳ.closedCell k) := fun k ↦ by
    rw [IntegrableOn, ← Measure.restrict_congr_set (ℳ.openCell_ae_eq_closedCell k)]
    exact (((ℳ.continuousOn_frobInner_cell hS hv k).mul
      u.continuous.continuousOn).integrableOn_compact
      (ℳ.isCompact_closedCell k)).mono_set (ℳ.openCell_subset_closedCell k) |>.congr (hae1 k).symm
  have hint2 : ∀ k, IntegrableOn (fun x ↦ ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
        matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ) (ℳ.closedCell k) := fun k ↦ by
    rw [IntegrableOn, ← Measure.restrict_congr_set (ℳ.openCell_ae_eq_closedCell k)]
    have hvc := (hv.contDiffOn k).continuousOn.mono (hv.closedCell_subset k)
    have hgradu_c := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (hu_c1.continuous_fderiv one_ne_zero)
    have hSgradu_c : ContinuousOn (fun x ↦ matMulVec (hS.cellVal k x) (∇ (u : Plane → ℝ) x))
        (ℳ.closedCell k) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun a ↦ continuousOn_sum_fin2 _ fun b ↦
          ((hS.contDiffOn k a b).continuousOn.mono (hS.closedCell_subset k)).mul
            ((EuclideanSpace.proj b).continuous.comp hgradu_c).continuousOn)
    exact ((hvc.inner ((u.continuous.continuousOn.smul (continuousOn_tensorDiv_cell hS k)).add
      hSgradu_c)).integrableOn_compact (ℳ.isCompact_closedCell k)).mono_set
      (ℳ.openCell_subset_closedCell k) |>.congr (hae2 k).symm
  have hsum1 : (∫ x in (ℳ.domain : Set Plane), ℳ.brokenGradContract S v x * (u : Plane → ℝ) x) =
      ∑ k : Fin ℳ.numCells, ∫ x in ℳ.openCell k,
        frobInner (vecJacobian (hv.cellVal k) x) (hS.cellVal k x) * (u : Plane → ℝ) x := by
    rw [ℳ.setIntegral_domain_eq_sum_closedCell hint1]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← setIntegral_congr_set (ℳ.openCell_ae_eq_closedCell k), integral_congr_ae (hae1 k)]
  have hsum2 : (∫ x in (ℳ.domain : Set Plane),
        ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
          matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ) =
      ∑ k : Fin ℳ.numCells, ∫ x in ℳ.openCell k,
        ⟪hv.cellVal k x, (u : Plane → ℝ) x • classicalTensorDiv (hS.cellVal k) x +
          matMulVec (hS.cellVal k x) (∇ (u : Plane → ℝ) x)⟫_ℝ := by
    rw [ℳ.setIntegral_domain_eq_sum_closedCell hint2]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← setIntegral_congr_set (ℳ.openCell_ae_eq_closedCell k), integral_congr_ae (hae2 k)]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  simp_rw [curved_cell_greens_identity ℳ hS hv u]
  let flux : Fin ℳ.numCells × Fin 4 → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1,
    ⟪hv.cellVal p.1 (ofFin2 (ℳ.cellMap p.1 (edgeParam p.2 t))),
      matMulVec (hS.cellVal p.1 (ofFin2 (ℳ.cellMap p.1 (edgeParam p.2 t))))
        (ofFin2 (physEdgeOutwardNormal (ℳ.cellMap p.1) p.2 t))⟫_ℝ *
    u (ofFin2 (ℳ.cellMap p.1 (edgeParam p.2 t))) * physEdgeSpeed (ℳ.cellMap p.1) p.2 t
  let leftSlots : Finset (Fin ℳ.numCells × Fin 4) :=
    Finset.univ.image fun f ↦ (ℳ.leftCell f, ℳ.leftEdge f)
  let rightSlots : Finset (Fin ℳ.numCells × Fin 4) :=
    Finset.univ.image fun f ↦ (ℳ.rightCell f, ℳ.rightEdge f)
  have hdisj : Disjoint leftSlots rightSlots := Finset.disjoint_left.mpr fun p hpL hpR ↦ by
    rcases Finset.mem_image.mp hpL with ⟨f₁, _, rfl⟩
    rcases Finset.mem_image.mp hpR with ⟨f₂, _, h2⟩
    exact ℳ.left_right_disjoint f₁ f₂ h2.symm
  have hunpaired : ∀ p ∈ (Finset.univ : Finset (Fin ℳ.numCells × Fin 4)),
      p ∉ leftSlots ∪ rightSlots → flux p = 0 := fun ⟨k, e⟩ _ hnot ↦ by
    have hL : ∀ f, (ℳ.leftCell f, ℳ.leftEdge f) ≠ (k, e) := fun f hf ↦
      hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, hf⟩))
    have hR : ∀ f, (ℳ.rightCell f, ℳ.rightEdge f) ≠ (k, e) := fun f hf ↦
      hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, hf⟩))
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    simp [u.zero_on_compl (ℳ.unpaired_on_boundary k e hL hR t (Ioc_subset_Icc_self ht))]
  change (∑ k : Fin ℳ.numCells, ∑ e : Fin 4, flux (k, e)) = _
  rw [← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ (leftSlots ∪ rightSlots))
      hunpaired, Finset.sum_union hdisj,
    Finset.sum_image (fun f₁ _ f₂ _ h ↦ ℳ.leftSlot_inj h),
    Finset.sum_image (fun f₁ _ f₂ _ h ↦ ℳ.rightSlot_inj h),
    ← Finset.sum_add_distrib, interiorFaceJumpIntegral_def]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  dsimp only [flux]
  let gR : ℝ → ℝ := fun t ↦
    ⟪hv.cellVal (ℳ.rightCell f) (ofFin2 (ℳ.cellMap (ℳ.rightCell f) (edgeParam (ℳ.rightEdge f) t))),
      matMulVec (hS.cellVal (ℳ.rightCell f)
        (ofFin2 (ℳ.cellMap (ℳ.rightCell f) (edgeParam (ℳ.rightEdge f) t))))
        (ofFin2 (physEdgeOutwardNormal (ℳ.cellMap (ℳ.rightCell f)) (ℳ.rightEdge f) t))⟫_ℝ *
    u (ofFin2 (ℳ.cellMap (ℳ.rightCell f) (edgeParam (ℳ.rightEdge f) t))) *
    physEdgeSpeed (ℳ.cellMap (ℳ.rightCell f)) (ℳ.rightEdge f) t
  have hsubR : (∫ t in (0 : ℝ)..1, gR t) = ∫ t in (0 : ℝ)..1, gR (1 - t) := by
    have h := intervalIntegral.integral_comp_sub_left gR (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    rw [sub_self, sub_zero] at h; exact h.symm
  have hIntL : IntervalIntegrable (fun t ↦
      ⟪hv.cellVal (ℳ.leftCell f) (ofFin2 (ℳ.cellMap (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t))),
        matMulVec (hS.cellVal (ℳ.leftCell f)
          (ofFin2 (ℳ.cellMap (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t))))
          (ofFin2 (physEdgeOutwardNormal (ℳ.cellMap (ℳ.leftCell f)) (ℳ.leftEdge f) t))⟫_ℝ *
      u (ofFin2 (ℳ.cellMap (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t))) *
      physEdgeSpeed (ℳ.cellMap (ℳ.leftCell f)) (ℳ.leftEdge f) t) volume 0 1 :=
    (ℳ.continuousOn_edgeFlux hS hv u (ℳ.leftCell f) (ℳ.leftEdge f)).intervalIntegrable_of_Icc
      zero_le_one
  have hIntR : IntervalIntegrable (fun t ↦ gR (1 - t)) volume 0 1 :=
    ((ℳ.continuousOn_edgeFlux hS hv u (ℳ.rightCell f) (ℳ.rightEdge f)).comp
      (continuousOn_const.sub continuousOn_id)
      (fun t ht ↦ ⟨by dsimp; linarith [ht.2], by dsimp; linarith [ht.1]⟩)).intervalIntegrable_of_Icc
        zero_le_one
  rw [show (∫ t in (0 : ℝ)..1,
      ⟪hv.cellVal (ℳ.rightCell f)
          (ofFin2 (ℳ.cellMap (ℳ.rightCell f) (edgeParam (ℳ.rightEdge f) t))),
        matMulVec (hS.cellVal (ℳ.rightCell f)
          (ofFin2 (ℳ.cellMap (ℳ.rightCell f) (edgeParam (ℳ.rightEdge f) t))))
          (ofFin2 (physEdgeOutwardNormal (ℳ.cellMap (ℳ.rightCell f)) (ℳ.rightEdge f) t))⟫_ℝ *
      u (ofFin2 (ℳ.cellMap (ℳ.rightCell f) (edgeParam (ℳ.rightEdge f) t))) *
      physEdgeSpeed (ℳ.cellMap (ℳ.rightCell f)) (ℳ.rightEdge f) t) =
      ∫ t in (0 : ℝ)..1, gR (1 - t) from hsubR,
    ← intervalIntegral.integral_add hIntL hIntR]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  dsimp only [gR]
  rw [ℳ.face_match f t ht, ℳ.face_normal_opp f ht, ℳ.face_speed_match f ht,
    ofFin2_neg, matMulVec_neg, inner_neg_right, faceTensorJump_def, facePoint_def, faceNormal_def,
    faceSpeed_def]
  ring

/-! ### Curved interior-face bump localization -/

private def bumpTestFunction (ℳ : CurvedQuadMesh) (c : Plane) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall c r ⊆ (ℳ.domain : Set Plane)) : 𝓓(ℳ.domain, ℝ) :=
  let φ : ContDiffBump c :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  ⟨φ, φ.contDiff, φ.hasCompactSupport, by rw [φ.tsupport_eq]; exact hsub⟩

private lemma edgeParam_injOn (e : Fin 4) : InjOn (edgeParam e) (Icc (0 : ℝ) 1) := by
  intro t₁ _ t₂ _ h
  fin_cases e
  · have := congrFun h 0; simpa using this
  · have := congrFun h 1; simpa using this
  · have := congrFun h 0; simp at this; linarith
  · have := congrFun h 1; simp at this; linarith

private lemma facePoint_injOn (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces) :
    InjOn (ℳ.facePoint f) (Icc (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ h ↦ by
  rw [facePoint_def, facePoint_def] at h
  have h1 : ℳ.cellMap (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t₁) =
      ℳ.cellMap (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t₂) := by
    simpa [toFin2_ofFin2] using congrArg toFin2 h
  have h2 : edgeParam (ℳ.leftEdge f) t₁ = edgeParam (ℳ.leftEdge f) t₂ := by
    have hL1 := ℳ.left_inv (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t₁)
      (ℳ.closedUnitSquare_subset_refOpen (ℳ.leftCell f)
        (edgeParam_mem_closedUnitSquare2D (ℳ.leftEdge f) ht₁))
    have hL2 := ℳ.left_inv (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t₂)
      (ℳ.closedUnitSquare_subset_refOpen (ℳ.leftCell f)
        (edgeParam_mem_closedUnitSquare2D (ℳ.leftEdge f) ht₂))
    rw [← hL1, h1, hL2]
  exact edgeParam_injOn (ℳ.leftEdge f) ht₁ ht₂ h2

private lemma continuousOn_faceTensorJump (ℳ : CurvedQuadMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) (f : Fin ℳ.numIntFaces) :
    ContinuousOn (ℳ.faceTensorJump hS hv f) (Icc (0 : ℝ) 1) := by
  have hpt := ℳ.continuousOn_facePoint f
  have hnrm := ℳ.continuousOn_faceNormal f
  have hvL := ((hv.contDiffOn (ℳ.leftCell f)).continuousOn.mono
    (hv.closedCell_subset _)).comp hpt (fun t ht ↦ ℳ.facePoint_mem_closedCell_left f ht)
  have hvR := ((hv.contDiffOn (ℳ.rightCell f)).continuousOn.mono
    (hv.closedCell_subset _)).comp hpt (fun t ht ↦ ℳ.facePoint_mem_closedCell_right f ht)
  have hSL : ContinuousOn (fun t ↦ matMulVec (hS.cellVal (ℳ.leftCell f) (ℳ.facePoint f t))
      (ℳ.faceNormal f t)) (Icc (0 : ℝ) 1) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun a ↦ continuousOn_sum_fin2 _ fun b ↦
        (((hS.contDiffOn (ℳ.leftCell f) a b).continuousOn.mono
          (hS.closedCell_subset _)).comp hpt (fun t ht ↦ ℳ.facePoint_mem_closedCell_left f ht)).mul
          ((EuclideanSpace.proj b).continuous.comp_continuousOn hnrm))
  have hSR : ContinuousOn (fun t ↦ matMulVec (hS.cellVal (ℳ.rightCell f) (ℳ.facePoint f t))
      (ℳ.faceNormal f t)) (Icc (0 : ℝ) 1) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun a ↦ continuousOn_sum_fin2 _ fun b ↦
        (((hS.contDiffOn (ℳ.rightCell f) a b).continuousOn.mono
          (hS.closedCell_subset _)).comp hpt
          (fun t ht ↦ ℳ.facePoint_mem_closedCell_right f ht)).mul
          ((EuclideanSpace.proj b).continuous.comp_continuousOn hnrm))
  have hfun : ℳ.faceTensorJump hS hv f = fun t ↦
      ⟪hv.cellVal (ℳ.leftCell f) (ℳ.facePoint f t),
        matMulVec (hS.cellVal (ℳ.leftCell f) (ℳ.facePoint f t)) (ℳ.faceNormal f t)⟫_ℝ -
      ⟪hv.cellVal (ℳ.rightCell f) (ℳ.facePoint f t),
        matMulVec (hS.cellVal (ℳ.rightCell f) (ℳ.facePoint f t)) (ℳ.faceNormal f t)⟫_ℝ :=
    funext fun t ↦ ℳ.faceTensorJump_def hS hv f t
  rw [hfun]
  exact (hvL.inner hSL).sub (hvR.inner hSR)

private theorem intervalIntegral_pos_of_pos_at_interior {y₀ δ : ℝ} (hy₀ : y₀ ∈ Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) {h ψ : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) (hψ : ContinuousOn ψ (Icc 0 1))
    (hψ_nn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ ψ y) (hψ_one : ∀ y ∈ Icc (0 : ℝ) 1, |y - y₀| ≤ δ → ψ y = 1)
    (hpos : 0 < h y₀) (hnn : ∀ y ∈ Icc (0 : ℝ) 1, ψ y = 0 ∨ 0 ≤ h y) :
    0 < ∫ y in (0 : ℝ)..1, h y * ψ y := by
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
    (hh.continuousAt (Icc_mem_nhds hy₀.1 hy₀.2)) (h y₀ / 2) (half_pos hpos)
  let r := min (min (δ / 2) (η / 2)) (min (y₀ / 2) ((1 - y₀) / 2))
  have hr_pos : 0 < r := by
    have h1 : 0 < y₀ := hy₀.1; have h2 : 0 < 1 - y₀ := sub_pos.mpr hy₀.2; positivity
  have hsub_Icc : Icc (y₀ - r) (y₀ + r) ⊆ Icc (0 : ℝ) 1 := fun y hy ↦ by
    have hra : r ≤ y₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hrb : r ≤ (1 - y₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hprod_lb : ∀ y ∈ Icc (y₀ - r) (y₀ + r), h y₀ / 2 ≤ h y * ψ y := fun y hy ↦ by
    have hrδ : r ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hrη : r ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hdist : |y - y₀| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hclose := hη (by rw [Real.dist_eq]; exact hdist.trans_lt (by linarith))
    rw [Real.dist_eq, abs_lt] at hclose
    rw [hψ_one y (hsub_Icc hy) (hdist.trans (by linarith)), mul_one]; linarith [hclose.1]
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume))]
  have hint_full : IntegrableOn (fun y ↦ h y * ψ y) (Icc (0 : ℝ) 1) :=
    (hh.mul hψ).integrableOn_Icc
  have hle1 := setIntegral_mono_on (integrableOn_const (by simp))
    (hint_full.mono_set hsub_Icc) measurableSet_Icc hprod_lb
  have hle2 := setIntegral_mono_set hint_full
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
      rcases hnn y hy with hz | hp <;> [simp [hz]; exact mul_nonneg hp (hψ_nn y hy)])
    (Eventually.of_forall hsub_Icc)
  have hconst : (∫ _ in Icc (y₀ - r) (y₀ + r), h y₀ / 2) = (2 * r) * (h y₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]; ring
  have hpos_const : 0 < (2 * r) * (h y₀ / 2) := by positivity
  linarith

/-- Fundamental lemma on curved interior faces: if `∫_{Γ₀} [[v · S n]] u ds = 0` for all
compactly supported smooth test functions `u : 𝓓(ℳ.domain, ℝ)`, then `[[v · S n]] = 0` everywhere
on every interior face of `ℳ`. -/
theorem hasZeroTensorJump_of_interiorFaceJumpIntegral_eq_zero (ℳ : CurvedQuadMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S)
    {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (hzero : ∀ u : 𝓓(ℳ.domain, ℝ), ℳ.interiorFaceJumpIntegral hS hv u = 0) :
    ℳ.HasZeroTensorJump hS hv := by
  rw [hasZeroTensorJump_iff]
  intro f₀ t₀ ht₀
  by_contra hne
  let p₀ := ℳ.facePoint f₀ t₀
  let h : ℝ → ℝ := fun t ↦ ℳ.faceTensorJump hS hv f₀ t * ℳ.faceSpeed f₀ t
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    (ℳ.continuousOn_faceTensorJump hS hv f₀).mul (ℳ.continuousOn_faceSpeed f₀)
  have hh_ne : h t₀ ≠ 0 := mul_ne_zero hne (ℳ.faceSpeed_pos f₀ (Ioo_subset_Icc_self ht₀)).ne'
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
    (hh_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)) (|h t₀| / 2) (half_pos (abs_pos.mpr hh_ne))
  let Kother : Set Plane := ⋃ f ∈ (Finset.univ.erase f₀), ℳ.facePoint f '' Icc 0 1
  let Kfar : Set Plane := ℳ.facePoint f₀ '' (Icc 0 1 \ Ioo (t₀ - η) (t₀ + η))
  let K : Set Plane := Kother ∪ Kfar
  have hK_compact : IsCompact K := by
    refine (Set.Finite.isCompact_biUnion (Finset.finite_toSet _) fun f _ ↦
      isCompact_Icc.image_of_continuousOn (ℳ.continuousOn_facePoint f)).union ?_
    have hfar_comp : IsCompact (Icc (0 : ℝ) 1 \ Ioo (t₀ - η) (t₀ + η)) :=
      isCompact_Icc.diff isOpen_Ioo
    exact hfar_comp.image_of_continuousOn ((ℳ.continuousOn_facePoint f₀).mono sdiff_subset)
  have hp₀_not_K : p₀ ∉ K := by
    rintro (hK1 | hK2)
    · simp only [Kother, mem_iUnion, Finset.mem_erase, mem_image] at hK1
      rcases hK1 with ⟨f, ⟨hf, _⟩, t, ht, hpt⟩
      have hpt' : ofFin2 (ℳ.cellMap (ℳ.leftCell f₀) (edgeParam (ℳ.leftEdge f₀) t₀)) =
          ofFin2 (ℳ.cellMap (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t)) := by
        simpa only [p₀, facePoint_def] using hpt.symm
      exact ℳ.intFace_disjoint hf.symm t₀ ht₀ t ht hpt'
    · rcases hK2 with ⟨t, ⟨htIcc, htnot⟩, hpt⟩
      have hteq : t = t₀ := ℳ.facePoint_injOn f₀ htIcc (Ioo_subset_Icc_self ht₀) hpt
      subst hteq
      exact htnot ⟨by linarith, by linarith⟩
  have hU_open : IsOpen ((ℳ.domain : Set Plane) ∩ Kᶜ) :=
    ℳ.domain.isOpen.inter hK_compact.isClosed.isOpen_compl
  have hp₀_U : p₀ ∈ (ℳ.domain : Set Plane) ∩ Kᶜ :=
    ⟨by simpa only [p₀, facePoint_def] using ℳ.intFace_mem_domain f₀ t₀ ht₀, hp₀_not_K⟩
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀_U
  let r := r' / 2
  have hr_pos : 0 < r := half_pos hr'_pos
  have hball_U : closedBall p₀ r ⊆ (ℳ.domain : Set Plane) ∩ Kᶜ :=
    (closedBall_subset_ball (half_lt_self hr'_pos)).trans hr'_sub
  let u := ℳ.bumpTestFunction p₀ hr_pos (hball_U.trans inter_subset_left)
  have hu_out : ∀ p : Plane, r ≤ dist p p₀ → u p = 0 := fun _ hp ↦
    ContDiffBump.zero_of_le_dist _ hp
  have hother_zero : ∀ f : Fin ℳ.numIntFaces, f ≠ f₀ →
      (∫ t in (0 : ℝ)..1,
        ℳ.faceTensorJump hS hv f t * u (ℳ.facePoint f t) * ℳ.faceSpeed f t) = 0 := fun f hf ↦ by
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmemK : ℳ.facePoint f t ∈ K :=
      Or.inl (mem_biUnion (Finset.mem_erase.mpr ⟨hf, Finset.mem_univ f⟩)
        ⟨t, Ioc_subset_Icc_self ht, rfl⟩)
    have hnotball : ℳ.facePoint f t ∉ closedBall p₀ r := fun hb ↦ (hball_U hb).2 hmemK
    have hge : r ≤ dist (ℳ.facePoint f t) p₀ :=
      le_of_not_ge (by simpa [mem_closedBall] using hnotball)
    simp [hu_out _ hge]
  have htotal : (∫ t in (0 : ℝ)..1, h t * u (ℳ.facePoint f₀ t)) = 0 := by
    have hz := hzero u
    rw [interiorFaceJumpIntegral_def,
      Finset.sum_eq_single f₀ (fun f _ hf ↦ hother_zero f hf) (by simp)] at hz
    simpa [h, mul_assoc, mul_comm, mul_left_comm] using hz
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((ℳ.continuousOn_facePoint f₀).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)) (r / 2)
    (half_pos hr_pos)
  let ψ : ℝ → ℝ := fun t ↦ u (ℳ.facePoint f₀ t)
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    u.continuous.comp_continuousOn (ℳ.continuousOn_facePoint f₀)
  have hψ_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ψ t := fun _ _ ↦ ContDiffBump.nonneg _
  have hψ_one : ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| ≤ δ / 2 → ψ t = 1 := fun t _ ht ↦
    ContDiffBump.one_of_mem_closedBall _ (by
      rw [mem_closedBall]
      have hlt := hδ (by rw [Real.dist_eq]; exact ht.trans_lt (half_lt_self hδ_pos))
      exact hlt.le)
  have hψ_close : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ≠ 0 → |h t - h t₀| < |h t₀| / 2 := fun t ht hneψ ↦ by
    have hball : ℳ.facePoint f₀ t ∈ closedBall p₀ r := by
      by_contra hnot
      exact hneψ (hu_out _ (le_of_not_ge (by simpa [mem_closedBall] using hnot)))
    have hnotK : ℳ.facePoint f₀ t ∉ K := (hball_U hball).2
    have ht_in : t ∈ Ioo (t₀ - η) (t₀ + η) := by
      by_contra hfar
      exact hnotK (Or.inr ⟨t, ⟨ht, hfar⟩, rfl⟩)
    have hdist : dist t t₀ < η := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩
    simpa [Real.dist_eq] using hη hdist
  rcases lt_or_gt_of_ne hh_ne with hneg | hpos
  · have hint_pos := intervalIntegral_pos_of_pos_at_interior ht₀ (half_pos hδ_pos)
      hh_cont.neg hψ_cont hψ_nn hψ_one (neg_pos.mpr hneg) fun t ht ↦ by
        by_cases hψ0 : ψ t = 0
        · exact Or.inl hψ0
        · right
          have hcl := hψ_close t ht hψ0
          rw [abs_lt, abs_of_neg hneg] at hcl; simp only [Pi.neg_apply]; linarith [hcl.2]
    have hneg_eq : (∫ t in (0 : ℝ)..1, (-h) t * ψ t) = -(∫ t in (0 : ℝ)..1, h t * ψ t) := by
      simp [← intervalIntegral.integral_neg]
    linarith
  · have hint_pos := intervalIntegral_pos_of_pos_at_interior ht₀ (half_pos hδ_pos)
      hh_cont hψ_cont hψ_nn hψ_one hpos fun t ht ↦ by
        by_cases hψ0 : ψ t = 0
        · exact Or.inl hψ0
        · right
          have hcl := hψ_close t ht hψ0
          rw [abs_lt, abs_of_pos hpos] at hcl; linarith [hcl.1]
    linarith

end CurvedQuadMesh

end Papers.arxiv_2301_04758

end
