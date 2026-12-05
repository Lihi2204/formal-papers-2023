module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Frachon, Erik Nilsson, Sara Zahedi,
   "Divergence-free cut finite element methods for Stokes flow", arXiv:2304.14230 (v1),
   https://arxiv.org/abs/2304.14230, DOI: https://doi.org/10.1007/s10543-024-01040-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14230.MacroAndStandardMethods

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Concrete Unfitted Cut-Mesh, Macroelement, and Nonzero Velocity Witnesses

This module constructs (under standard Lean axioms) a concrete, non-degenerate unfitted
two-triangle CutFEM testbed on `\Omega_0 = [0, 1]^2` with physical fluid domain
`\Omega_{\mathrm{cut}} = (0, 1) \times (0, 1/4)`, proves admissibility of its boundary and
macroelement partition, exhibits nonzero divergence-free and nonzero-flux discrete velocity fields,
and establishes joint non-vacuity of the Method NC, Method C1, Method C1 alternative-BC, and
Method C2 formulations of Frachon, Nilsson, and Zahedi (`arXiv:2304.14230v1`).

## Main declarations

* `unitLowerTri`, `unitSquareReflect`, `unitUpperTri`, `unitDiagEdge`, `unfittedCutDomain`,
  `unfittedCutMesh`: explicit two-triangle unfitted `CutMesh2D`.
* `unitLowerTri_mem_unfitted_large`, `unfittedMacroElem`, `unfittedMacroPartition`: concrete
  `MacroElementPartition2D unfittedCutMesh` with `\delta = 1 / 16`.
* `unfittedBdryNormal`, `closure_unfittedCutDomain`, `frontier_unfittedCutDomain_subset_segments`,
  `unfittedCutBoundary`: concrete `IsAdmissibleCutBoundary` witness.
* `unfittedStreamFn`, `unfittedNonzeroDivFreeVel`, `unfittedNonzeroDivFreeVel_ne_zero`,
  `unfittedNonzeroDivFreeVel_discreteDiv`, `unfittedNonzeroDivFreeVel_bdryFlux`,
  `unfittedNonzeroDivFreeVel_mem_zeroFlux`: nonzero velocity in `\mathbf{V}_{k,h}^0` with
  `\mathrm{div}\,\mathbf{u}_h = 0`.
* `unfittedNonzeroFluxVel`, `unfittedNonzeroFluxVel_flux_ne_zero`: Raviart–Thomas velocity field
  with nonzero boundary normal flux.
* `joint_nonvacuity_unfitted_cutfem`: concrete joint non-vacuity theorem instantiating all
  proposed schemes on `unfittedCutMesh`, `unfittedCutBoundary`, and `unfittedMacroPartition`.

## Source correspondence

* `Mesh.tex`, `NumericalMethods.tex` (`Sections 2–5, 6.1`): concrete non-vacuity and nontriviality
  witnesses for `CutMesh2D`, `IsAdmissibleCutBoundary`, `MacroElementPartition2D`,
  `ZeroFluxVelocitySpace`, and the proposed Stokes CutFEM formulations.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Explicit Two-Triangle Unfitted Mesh -/

/-- Lower unit right triangle
`T_1 = \mathrm{conv}\{(0,0), (1,0), (0,1)\} = \mathrm{refTriangle2D}`. -/
noncomputable def unitLowerTri : Affine.Triangle ℝ Vec2 :=
  FiniteElement.refTriangle2D

/-- Point reflection `(x, y) \mapsto (1 - x, 1 - y)` across `(1/2, 1/2)` as an affine isometry. -/
noncomputable def unitSquareReflect : Vec2 ≃ᵃⁱ[ℝ] Vec2 :=
  AffineIsometryEquiv.pointReflection ℝ (vec2 (1 / 2) (1 / 2))

/-- Upper unit right triangle `T_2 = \mathrm{conv}\{(1,1), (0,1), (1,0)\}`, obtained by
reflecting `unitLowerTri` across `(1/2, 1/2)`. -/
noncomputable def unitUpperTri : Affine.Triangle ℝ Vec2 :=
  unitLowerTri.map unitSquareReflect.toAffineEquiv.toAffineMap unitSquareReflect.injective

private lemma unitSquareReflect_apply (x : Vec2) :
    unitSquareReflect x = vec2 (1 - x 0) (1 - x 1) := by
  ext i
  fin_cases i <;> simp [unitSquareReflect, AffineIsometryEquiv.pointReflection_apply,
    vsub_eq_sub, vadd_eq_add] <;> ring

private lemma refSimplex2_point0 :
    (FiniteElement.refSimplex 2).points 0 = vec2 0 0 := by
  rw [FiniteElement.refSimplex_points_zero]
  ext i; fin_cases i <;> simp

private lemma refSimplex2_point1 :
    (FiniteElement.refSimplex 2).points 1 = vec2 1 0 := by
  change (FiniteElement.refSimplex 2).points (Fin.succ 0) = vec2 1 0
  rw [FiniteElement.refSimplex_points_succ]
  ext i; fin_cases i <;> simp

private lemma refSimplex2_point2 :
    (FiniteElement.refSimplex 2).points 2 = vec2 0 1 := by
  change (FiniteElement.refSimplex 2).points (Fin.succ 1) = vec2 0 1
  rw [FiniteElement.refSimplex_points_succ]
  ext i; fin_cases i <;> simp

/-- The lower and upper triangles of the unit square are distinct. -/
theorem unitLowerTri_ne_unitUpperTri : unitLowerTri ≠ unitUpperTri := by
  intro heq
  have hp0 := congrArg (fun T : Affine.Triangle ℝ Vec2 ↦ T.points 0 0) heq
  have h0L : unitLowerTri.points 0 0 = 0 := by
    rw [unitLowerTri, FiniteElement.refTriangle2D_points_zero]
    rfl
  have h0U : unitUpperTri.points 0 0 = 1 := by
    change unitSquareReflect (unitLowerTri.points 0) 0 = 1
    rw [unitSquareReflect_apply, vec2_zero, h0L, sub_zero]
  linarith

/-- Coordinate characterization of `unitLowerTri.closedInterior`. -/
theorem mem_unitLowerTri_closedInterior_iff (x : Vec2) :
    x ∈ unitLowerTri.closedInterior ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  rw [unitLowerTri, ← FiniteElement.refSimplex_two_eq_refTriangle2D]
  change (∃ w, ∑ i, w i = 1 ∧ (∀ i : Fin 3, w i ∈ Set.Icc (0 : ℝ) 1) ∧
    Finset.univ.affineCombination ℝ (FiniteElement.refSimplex 2).points w = x) ↔
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1
  constructor
  · rintro ⟨w, hw_sum, hw_icc, rfl⟩
    have hx0 :
        (Finset.univ.affineCombination ℝ (FiniteElement.refSimplex 2).points w) 0 = w 1 := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three,
        refSimplex2_point0, refSimplex2_point1, refSimplex2_point2]
      simp [vec2_zero]
    have hx1 :
        (Finset.univ.affineCombination ℝ (FiniteElement.refSimplex 2).points w) 1 = w 2 := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three,
        refSimplex2_point0, refSimplex2_point1, refSimplex2_point2]
      simp [vec2_one]
    rw [hx0, hx1]
    have hsum3 : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hw_sum
    exact ⟨(hw_icc 1).1, (hw_icc 2).1, by linarith [(hw_icc 0).1]⟩
  · rintro ⟨hx0, hx1, hx01⟩
    refine ⟨![1 - x 0 - x 1, x 0, x 1], ?_, fun i ↦ ?_, ?_⟩
    · simp [Fin.sum_univ_three]; ring
    · fin_cases i <;> exact ⟨by dsimp; linarith, by dsimp; linarith⟩
    · rw [Finset.affineCombination_eq_linear_combination _ _ _
          (by simp [Fin.sum_univ_three]; ring),
        Fin.sum_univ_three, refSimplex2_point0, refSimplex2_point1, refSimplex2_point2]
      ext i
      fin_cases i
      · change (1 - x 0 - x 1) * vec2 0 0 0 + x 0 * vec2 1 0 0 + x 1 * vec2 0 1 0 = x 0
        rw [vec2_zero, vec2_zero, vec2_zero]; ring
      · change (1 - x 0 - x 1) * vec2 0 0 1 + x 0 * vec2 1 0 1 + x 1 * vec2 0 1 1 = x 1
        rw [vec2_one, vec2_one, vec2_one]; ring

/-- Coordinate characterization of `unitUpperTri.closedInterior`. -/
theorem mem_unitUpperTri_closedInterior_iff (x : Vec2) :
    x ∈ unitUpperTri.closedInterior ↔ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0 + x 1 := by
  have hcl : unitUpperTri.closedInterior = unitSquareReflect '' unitLowerTri.closedInterior :=
    unitLowerTri.closedInterior_map
      (f := unitSquareReflect.toAffineEquiv.toAffineMap) unitSquareReflect.injective
  rw [hcl]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy0, hy1, hy01⟩ := (mem_unitLowerTri_closedInterior_iff y).mp hy
    rw [unitSquareReflect_apply, vec2_zero, vec2_one]
    constructor <;> [linarith; constructor <;> linarith]
  · rintro ⟨hx0, hx1, hx01⟩
    refine ⟨unitSquareReflect x, (mem_unitLowerTri_closedInterior_iff _).mpr ?_, ?_⟩
    · rw [unitSquareReflect_apply, vec2_zero, vec2_one]
      constructor <;> [linarith; constructor <;> linarith]
    · ext i; fin_cases i <;> simp [unitSquareReflect_apply]

/-- Shared diagonal interior edge `F = [(1, 0), (0, 1)]` separating `unitLowerTri` and
`unitUpperTri`. -/
noncomputable def unitDiagEdge : MeshEdge2D where
  p0 := vec2 1 0
  p1 := vec2 0 1
  endpoints_ne := by
    intro h
    have h0 := congrArg (fun v : Vec2 ↦ v 0) h
    simp at h0
  posElem := unitLowerTri
  negElem := unitUpperTri
  elems_ne := unitLowerTri_ne_unitUpperTri
  shared_segment := by
    ext x
    simp only [Set.mem_inter_iff, mem_unitLowerTri_closedInterior_iff,
      mem_unitUpperTri_closedInterior_iff, segment_eq_image, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx0, hx1, hle⟩, ⟨hx0', hx1', hge⟩⟩
      refine ⟨x 1, ⟨hx1, hx1'⟩, ?_⟩
      ext i
      fin_cases i
      · change (1 - x 1) * vec2 1 0 0 + x 1 * vec2 0 1 0 = x 0
        rw [vec2_zero, vec2_zero]; linarith
      · change (1 - x 1) * vec2 1 0 1 + x 1 * vec2 0 1 1 = x 1
        rw [vec2_one, vec2_one]; ring
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · change 0 ≤ (1 - t) * vec2 1 0 0 + t * vec2 0 1 0
        rw [vec2_zero, vec2_zero]; linarith
      · change 0 ≤ (1 - t) * vec2 1 0 1 + t * vec2 0 1 1
        rw [vec2_one, vec2_one]; linarith
      · change ((1 - t) * vec2 1 0 0 + t * vec2 0 1 0) +
          ((1 - t) * vec2 1 0 1 + t * vec2 0 1 1) ≤ 1
        rw [vec2_zero, vec2_zero, vec2_one, vec2_one]; linarith
      · change (1 - t) * vec2 1 0 0 + t * vec2 0 1 0 ≤ 1
        rw [vec2_zero, vec2_zero]; linarith
      · change (1 - t) * vec2 1 0 1 + t * vec2 0 1 1 ≤ 1
        rw [vec2_one, vec2_one]; linarith
      · change 1 ≤ ((1 - t) * vec2 1 0 0 + t * vec2 0 1 0) +
          ((1 - t) * vec2 1 0 1 + t * vec2 0 1 1)
        rw [vec2_zero, vec2_zero, vec2_one, vec2_one]; linarith

/-- Physical unfitted open rectangle `\Omega_{\mathrm{cut}} = (0, 1) \times (0, 1/4)` embedded in
`\Omega_0 = [0, 1]^2`. -/
def unfittedCutDomain : Set Vec2 :=
  {x : Vec2 | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 / 4}

lemma mem_unfittedCutDomain_iff (x : Vec2) :
    x ∈ unfittedCutDomain ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 / 4 := by
  rw [unfittedCutDomain]; rfl

private lemma isOpen_unfittedCutDomain : IsOpen unfittedCutDomain := by
  have heq : unfittedCutDomain =
      ((EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ) ⁻¹' Set.Ioo 0 1) ∩
      ((EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ) ⁻¹' Set.Ioo 0 (1 / 4)) := by
    ext x; simp [unfittedCutDomain, and_assoc]
  rw [heq]
  exact (isOpen_Ioo.preimage (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous)

private noncomputable def unfittedTriPair : Finset (Affine.Triangle ℝ Vec2) := by
  classical
  exact {unitLowerTri, unitUpperTri}

private lemma mem_unfittedTriPair_iff {T : Affine.Triangle ℝ Vec2} :
    T ∈ unfittedTriPair ↔ T = unitLowerTri ∨ T = unitUpperTri := by
  classical
  simp [unfittedTriPair]

private lemma unitLowerTri_mem_unfittedTriPair : unitLowerTri ∈ unfittedTriPair :=
  mem_unfittedTriPair_iff.mpr (Or.inl rfl)

private lemma unitUpperTri_mem_unfittedTriPair : unitUpperTri ∈ unfittedTriPair :=
  mem_unfittedTriPair_iff.mpr (Or.inr rfl)

private noncomputable def unfittedEdgeSingleton : Finset MeshEdge2D := by
  classical
  exact {unitDiagEdge}

private lemma mem_unfittedEdgeSingleton_iff {e : MeshEdge2D} :
    e ∈ unfittedEdgeSingleton ↔ e = unitDiagEdge := by
  classical
  simp [unfittedEdgeSingleton]

private lemma unfitted_elem_mem_active {T : Affine.Triangle ℝ Vec2}
    (hT : T ∈ unfittedTriPair)
    (x : Vec2) (hx : x ∈ interior T.closedInterior ∩ unfittedCutDomain) :
    T ∈ activeTriangulation unfittedTriPair unfittedCutDomain := by
  rw [mem_activeTriangulation_iff]
  refine ⟨hT, ?_⟩
  have hopen : IsOpen (interior T.closedInterior ∩ unfittedCutDomain) :=
    isOpen_interior.inter isOpen_unfittedCutDomain
  have hpos : 0 < volume (interior T.closedInterior ∩ unfittedCutDomain) :=
    hopen.measure_pos volume ⟨x, hx⟩
  have hlt : volume (T.closedInterior ∩ unfittedCutDomain) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      (FiniteElement.isCompact_closedInterior T).measure_lt_top
  exact ENNReal.toReal_pos
    ((lt_of_lt_of_le hpos (measure_mono (Set.inter_subset_inter_left _ interior_subset))).ne')
    hlt.ne

private lemma unitLowerTri_mem_unfitted_active :
    unitLowerTri ∈ activeTriangulation unfittedTriPair unfittedCutDomain := by
  refine unfitted_elem_mem_active unitLowerTri_mem_unfittedTriPair (vec2 (1 / 4) (1 / 8)) ?_
  refine ⟨?_, by simp [unfittedCutDomain]; constructor <;> norm_num⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 16, by norm_num, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hc0 : |y 0 - 1 / 4| < 1 / 16 := by
    calc |y 0 - 1 / 4| = ‖(y - vec2 (1 / 4) (1 / 8)) 0‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖y - vec2 (1 / 4) (1 / 8)‖ := PiLp.norm_apply_le _ 0
      _ < 1 / 16 := hy
  have hc1 : |y 1 - 1 / 8| < 1 / 16 := by
    calc |y 1 - 1 / 8| = ‖(y - vec2 (1 / 4) (1 / 8)) 1‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖y - vec2 (1 / 4) (1 / 8)‖ := PiLp.norm_apply_le _ 1
      _ < 1 / 16 := hy
  rw [abs_lt] at hc0 hc1
  exact (mem_unitLowerTri_closedInterior_iff y).mpr ⟨by linarith, by linarith, by linarith⟩

private lemma unitUpperTri_mem_unfitted_active :
    unitUpperTri ∈ activeTriangulation unfittedTriPair unfittedCutDomain := by
  refine unfitted_elem_mem_active unitUpperTri_mem_unfittedTriPair (vec2 (7 / 8) (3 / 16)) ?_
  refine ⟨?_, by simp [unfittedCutDomain]; constructor <;> norm_num⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 64, by norm_num, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hc0 : |y 0 - 7 / 8| < 1 / 64 := by
    calc |y 0 - 7 / 8| = ‖(y - vec2 (7 / 8) (3 / 16)) 0‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖y - vec2 (7 / 8) (3 / 16)‖ := PiLp.norm_apply_le _ 0
      _ < 1 / 64 := hy
  have hc1 : |y 1 - 3 / 16| < 1 / 64 := by
    calc |y 1 - 3 / 16| = ‖(y - vec2 (7 / 8) (3 / 16)) 1‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖y - vec2 (7 / 8) (3 / 16)‖ := PiLp.norm_apply_le _ 1
      _ < 1 / 64 := hy
  rw [abs_lt] at hc0 hc1
  exact (mem_unitUpperTri_closedInterior_iff y).mpr ⟨by linarith, by linarith, by linarith⟩

/-- Explicit two-triangle unfitted `CutMesh2D` on `[0,1]^2` with cut domain
`\Omega_{\mathrm{cut}} = (0,1) \times (0,1/4)`. -/
noncomputable def unfittedCutMesh : CutMesh2D where
  omega0 := {x : Vec2 | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  omega := unfittedCutDomain
  omega_open := isOpen_unfittedCutDomain
  omega_subset := fun _ ⟨hx0, hx0', hx1, hx1'⟩ ↦ ⟨hx0.le, hx0'.le, hx1.le, by linarith⟩
  bgMesh := unfittedTriPair
  bgMesh_covers := by
    intro x ⟨hx0, hx0', hx1, hx1'⟩
    rw [activeDomain_def]
    simp only [Set.mem_iUnion, exists_prop]
    by_cases hsum : x 0 + x 1 ≤ 1
    · exact ⟨unitLowerTri, unitLowerTri_mem_unfittedTriPair,
        (mem_unitLowerTri_closedInterior_iff x).mpr ⟨hx0, hx1, hsum⟩⟩
    · push Not at hsum
      exact ⟨unitUpperTri, unitUpperTri_mem_unfittedTriPair,
        (mem_unitUpperTri_closedInterior_iff x).mpr ⟨hx0', hx1', hsum.le⟩⟩
  bgMesh_pairwiseDisjoint := by
    have hdisj : Disjoint (interior unitLowerTri.closedInterior)
        (interior unitUpperTri.closedInterior) := by
      refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hcl1 : x ∈ unitLowerTri.closedInterior := interior_subset hx1
      have hcl2 : x ∈ unitUpperTri.closedInterior := interior_subset hx2
      have hsum1 : x 0 + x 1 = 1 := by
        have h1 := (mem_unitLowerTri_closedInterior_iff x).mp hcl1
        have h2 := (mem_unitUpperTri_closedInterior_iff x).mp hcl2
        linarith
      have hnot_int : x ∉ interior unitLowerTri.closedInterior := by
        intro hint
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
        obtain ⟨r, hr_pos, hr_sub⟩ := hint
        let y : Vec2 := x + (r / 2) • vec2 1 0
        have hy_ball : y ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : y - x = (r / 2) • vec2 1 0 := by dsimp only [y]; abel
          have hvec1 : ‖vec2 1 0‖ = 1 := by
            rw [EuclideanSpace.norm_eq]
            simp [Fin.sum_univ_two]
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos), hvec1, mul_one]
          linarith
        have hy_cl := (mem_unitLowerTri_closedInterior_iff y).mp (hr_sub hy_ball)
        simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
          mul_one, mul_zero, add_zero] at hy_cl
        linarith
      exact hnot_int hx1
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Finset.mem_coe, mem_unfittedTriPair_iff] at hT₁ hT₂
    rcases hT₁ with rfl | rfl <;> rcases hT₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hne
  intEdges := unfittedEdgeSingleton
  intEdges_mem_active := by
    intro e he
    rw [mem_unfittedEdgeSingleton_iff] at he
    subst he
    exact ⟨unitLowerTri_mem_unfitted_active, unitUpperTri_mem_unfitted_active⟩
  cutElems := unfittedTriPair
  cutElems_subset_active := by
    intro T hT
    rw [mem_unfittedTriPair_iff] at hT
    rcases hT with rfl | rfl
    · exact unitLowerTri_mem_unfitted_active
    · exact unitUpperTri_mem_unfitted_active

@[simp] lemma unfittedCutMesh_omega : unfittedCutMesh.omega = unfittedCutDomain := by
  rfl

@[simp] lemma unfittedCutMesh_omega0 :
    unfittedCutMesh.omega0 = {x : Vec2 | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  rfl

@[simp] lemma mem_unfittedCutMesh_intEdges_iff (e : MeshEdge2D) :
    e ∈ unfittedCutMesh.intEdges ↔ e = unitDiagEdge := by
  change e ∈ unfittedEdgeSingleton ↔ _
  exact mem_unfittedEdgeSingleton_iff

@[simp] lemma mem_unfittedCutMesh_cutElems_iff (T : Affine.Triangle ℝ Vec2) :
    T ∈ unfittedCutMesh.cutElems ↔ T = unitLowerTri ∨ T = unitUpperTri := by
  change T ∈ unfittedTriPair ↔ _
  exact mem_unfittedTriPair_iff

@[simp] lemma mem_unfittedCutMesh_activeElems_iff (T : Affine.Triangle ℝ Vec2) :
    T ∈ unfittedCutMesh.activeElems ↔ T = unitLowerTri ∨ T = unitUpperTri := by
  rw [CutMesh2D.activeElems_def, mem_activeTriangulation_iff]
  change (T ∈ unfittedTriPair ∧ _) ↔ _
  rw [mem_unfittedTriPair_iff]
  constructor
  · exact fun ⟨hT, _⟩ ↦ hT
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl,
        ((mem_activeTriangulation_iff _ _ _).mp unitLowerTri_mem_unfitted_active).2⟩
    · exact ⟨Or.inr rfl,
        ((mem_activeTriangulation_iff _ _ _).mp unitUpperTri_mem_unfitted_active).2⟩

/-! ### 2. Concrete Macroelement Partition on `unfittedCutMesh` -/

lemma unitLowerTri_mem_unfitted_large :
    unitLowerTri ∈ unfittedCutMesh.largeElems (1 / 16) := by
  rw [CutMesh2D.mem_largeElems_iff]
  refine ⟨by simp, ?_⟩
  have hvol_L : volume.real unitLowerTri.closedInterior = 1 / 2 := by
    have h1 := FiniteElement.setIntegral_closedInterior_thinTriangle2D_const_one zero_lt_one
    rw [FiniteElement.thinTriangle2D_one_eq_refTriangle2D] at h1
    simpa [unitLowerTri, one_pow, smul_eq_mul] using h1
  let rect : Set Vec2 := {x : Vec2 | x 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧
    x 1 ∈ Set.Icc (1 / 16 : ℝ) (3 / 16)}
  have hrect_sub : rect ⊆ unitLowerTri.closedInterior ∩ unfittedCutMesh.omega := by
    intro x ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
    refine ⟨(mem_unitLowerTri_closedInterior_iff x).mpr
        ⟨by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have hrect_vol : volume rect = ENNReal.ofReal (1 / 16 : ℝ) := by
    let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
    have hmp : MeasurePreserving e volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    let box : Set (Fin 2 → ℝ) :=
      Set.pi Set.univ ![Set.Icc (1 / 4 : ℝ) (3 / 4), Set.Icc (1 / 16 : ℝ) (3 / 16)]
    have heq : rect = e ⁻¹' box := by
      ext x
      simp only [rect, box, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
        forall_true_left, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, e]
      rfl
    rw [heq, hmp.measure_preimage_equiv, MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hlt : volume (unitLowerTri.closedInterior ∩ unfittedCutMesh.omega) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      (FiniteElement.isCompact_closedInterior unitLowerTri).measure_lt_top
  have hmono := measureReal_mono hrect_sub hlt.ne
  have hrect_real : volume.real rect = 1 / 16 := by
    rw [Measure.real, hrect_vol, ENNReal.toReal_ofReal (by norm_num)]
  rw [hvol_L]
  linarith

/-- Concrete single macroelement covering `{unitLowerTri, unitUpperTri}` with root
`unitLowerTri` and threshold `\delta = 1 / 16`. -/
noncomputable def unfittedMacroElem : MacroElement2D unfittedCutMesh (1 / 16) where
  rootElem := unitLowerTri
  rootElem_mem_large := unitLowerTri_mem_unfitted_large
  elems := unfittedTriPair
  elems_subset_active := fun T hT ↦
    (mem_unfittedCutMesh_activeElems_iff T).mpr (mem_unfittedTriPair_iff.mp hT)
  rootElem_mem := unitLowerTri_mem_unfittedTriPair
  nonroot_mem_cut := fun T hT _ ↦
    (mem_unfittedCutMesh_cutElems_iff T).mpr (mem_unfittedTriPair_iff.mp hT)

private noncomputable def unfittedMacroSingleton :
    Finset (MacroElement2D unfittedCutMesh (1 / 16)) := by
  classical
  exact {unfittedMacroElem}

private lemma mem_unfittedMacroSingleton_iff {m : MacroElement2D unfittedCutMesh (1 / 16)} :
    m ∈ unfittedMacroSingleton ↔ m = unfittedMacroElem := by
  classical
  simp [unfittedMacroSingleton]

/-- Concrete `MacroElementPartition2D` on `unfittedCutMesh` with `\delta = 1 / 16`. -/
noncomputable def unfittedMacroPartition : MacroElementPartition2D unfittedCutMesh where
  delta := 1 / 16
  delta_pos := by norm_num
  delta_le_one := by norm_num
  macros := unfittedMacroSingleton
  pairwiseDisjoint := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [mem_unfittedMacroSingleton_iff] at hm₁ hm₂
    exact absurd (hm₁.trans hm₂.symm) hne
  cover_active := by
    intro T hT
    rw [mem_unfittedCutMesh_activeElems_iff] at hT
    exact ⟨unfittedMacroElem, mem_unfittedMacroSingleton_iff.mpr rfl,
      mem_unfittedTriPair_iff.mpr hT⟩
  reachable_from_root := by
    intro m hm P hroot hstep T hT
    rw [mem_unfittedMacroSingleton_iff] at hm
    subst hm
    have he_mem : unitDiagEdge ∈ unfittedMacroElem.intEdges := by
      rw [MacroElement2D.mem_intEdges_iff]
      refine ⟨by simp, ?_, ?_⟩
      · exact unitLowerTri_mem_unfittedTriPair
      · exact unitUpperTri_mem_unfittedTriPair
    have hT' : T = unitLowerTri ∨ T = unitUpperTri := mem_unfittedTriPair_iff.mp hT
    rcases hT' with rfl | rfl
    · exact hroot
    · exact (hstep unitDiagEdge he_mem).1 hroot

/-! ### 3. Concrete Admissible Cut Boundary on `frontier unfittedCutDomain` -/

/-- Outward unit normal field on `frontier unfittedCutDomain`. -/
noncomputable def unfittedBdryNormal (x : Vec2) : Vec2 :=
  if x 1 = 0 then vec2 0 (-1)
  else if x 1 = 1 / 4 then vec2 0 1
  else if x 0 = 0 then vec2 (-1) 0
  else vec2 1 0

private lemma norm_unfittedBdryNormal (x : Vec2) : ‖unfittedBdryNormal x‖ = 1 := by
  unfold unfittedBdryNormal
  split_ifs <;>
    · rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]

private lemma measurable_unfittedBdryNormal : Measurable unfittedBdryNormal := by
  unfold unfittedBdryNormal
  have hp0 : Continuous (fun x : Vec2 ↦ x 0) := (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous
  have hp1 : Continuous (fun x : Vec2 ↦ x 1) := (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous
  have hm1 : MeasurableSet {x : Vec2 | x 1 = 0} := isClosed_eq hp1 continuous_const |>.measurableSet
  have hm2 : MeasurableSet {x : Vec2 | x 1 = (1 / 4 : ℝ)} :=
    isClosed_eq hp1 continuous_const |>.measurableSet
  have hm3 : MeasurableSet {x : Vec2 | x 0 = 0} := isClosed_eq hp0 continuous_const |>.measurableSet
  exact Measurable.ite hm1 measurable_const <|
    Measurable.ite hm2 measurable_const <|
    Measurable.ite hm3 measurable_const measurable_const

/-- Closure of `unfittedCutDomain = (0, 1) \times (0, 1/4)`. -/
theorem closure_unfittedCutDomain :
    closure unfittedCutDomain =
      {x : Vec2 | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / 4} := by
  let S : Set Vec2 := {x : Vec2 | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / 4}
  have hS_eq : S =
      ((EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ) ⁻¹' Set.Icc 0 1) ∩
      ((EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ) ⁻¹' Set.Icc 0 (1 / 4)) := by
    ext x; simp [S, Set.mem_Icc, and_assoc]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous)
  have hsub : unfittedCutDomain ⊆ S := fun _ ⟨h0, h1, h2, h3⟩ ↦ ⟨h0.le, h1.le, h2.le, h3.le⟩
  refine Subset.antisymm (hS_closed.closure_subset_iff.mpr hsub) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro eps heps
  let d : ℝ := min (eps / 4) (1 / 16)
  have hd_pos : 0 < d := lt_min (by linarith) (by norm_num)
  have hd_le_eps : d ≤ eps / 4 := min_le_left _ _
  have hd_le_16 : d ≤ 1 / 16 := min_le_right _ _
  let y0 : ℝ := if x 0 ≤ 1 / 2 then x 0 + d else x 0 - d
  let y1 : ℝ := if x 1 ≤ 1 / 8 then x 1 + d else x 1 - d
  let y : Vec2 := vec2 y0 y1
  have hy_in : y ∈ unfittedCutDomain := by
    rw [mem_unfittedCutDomain_iff, vec2_zero, vec2_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [y0]; split_ifs <;> linarith [hx.1]
    · dsimp only [y0]; split_ifs <;> linarith [hx.2.1]
    · dsimp only [y1]; split_ifs <;> linarith [hx.2.2.1]
    · dsimp only [y1]; split_ifs <;> linarith [hx.2.2.2]
  have hdy0 : |x 0 - y 0| = d := by
    rw [vec2_zero]; dsimp only [y0]; split_ifs <;> [rw [show x 0 - (x 0 + d) = -d by ring,
      abs_neg, abs_of_pos hd_pos]; rw [show x 0 - (x 0 - d) = d by ring, abs_of_pos hd_pos]]
  have hdy1 : |x 1 - y 1| = d := by
    rw [vec2_one]; dsimp only [y1]; split_ifs <;> [rw [show x 1 - (x 1 + d) = -d by ring,
      abs_neg, abs_of_pos hd_pos]; rw [show x 1 - (x 1 - d) = d by ring, abs_of_pos hd_pos]]
  have hdist : dist x y < eps := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' heps]
    calc (∑ i : Fin 2, ‖(x - y) i‖ ^ (2 : ℕ))
        = ‖(x - y) 0‖ ^ 2 + ‖(x - y) 1‖ ^ 2 := Fin.sum_univ_two _
      _ = |x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2 := by simp [Real.norm_eq_abs]
      _ = d ^ 2 + d ^ 2 := by rw [hdy0, hdy1]
      _ ≤ (eps / 4) ^ 2 + (eps / 4) ^ 2 := by nlinarith
      _ < eps ^ (2 : ℕ) := by nlinarith
  exact ⟨y, hy_in, hdist⟩

/-- The frontier of `unfittedCutDomain` is covered by the four boundary segments of
`[0,1]\times[0,1/4]`. -/
theorem frontier_unfittedCutDomain_subset_segments :
    frontier unfittedCutDomain ⊆
      segment ℝ (vec2 0 0) (vec2 1 0) ∪
      segment ℝ (vec2 0 (1 / 4)) (vec2 1 (1 / 4)) ∪
      segment ℝ (vec2 0 0) (vec2 0 (1 / 4)) ∪
      segment ℝ (vec2 1 0) (vec2 1 (1 / 4)) := by
  intro x hx
  rw [frontier, isOpen_unfittedCutDomain.interior_eq, closure_unfittedCutDomain,
    Set.mem_sdiff, Set.mem_ofPred_eq, mem_unfittedCutDomain_iff] at hx
  rcases hx with ⟨⟨hx0_ge, hx0_le, hx1_ge, hx1_le⟩, hnot⟩
  have hcases : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 / 4 := by
    by_contra hne
    push Not at hne
    exact hnot ⟨lt_of_le_of_ne hx0_ge (Ne.symm hne.1), lt_of_le_of_ne hx0_le hne.2.1,
      lt_of_le_of_ne hx1_ge (Ne.symm hne.2.2.1), lt_of_le_of_ne hx1_le hne.2.2.2⟩
  rcases hcases with hx0 | hx0 | hx1 | hx1
  · left; right
    rw [segment_eq_image]
    refine ⟨x 1 * 4, ⟨by linarith, by linarith⟩, ?_⟩
    ext i; fin_cases i
    · simp [hx0]
    · simp
  · right
    rw [segment_eq_image]
    refine ⟨x 1 * 4, ⟨by linarith, by linarith⟩, ?_⟩
    ext i; fin_cases i
    · simp [hx0]
    · simp
  · left; left; left
    rw [segment_eq_image]
    refine ⟨x 0, ⟨hx0_ge, hx0_le⟩, ?_⟩
    ext i; fin_cases i
    · simp
    · simp [hx1]
  · left; left; right
    rw [segment_eq_image]
    refine ⟨x 0, ⟨hx0_ge, hx0_le⟩, ?_⟩
    ext i; fin_cases i
    · simp
    · simp [hx1]; ring

/-- Concrete `IsAdmissibleCutBoundary` witness on `frontier unfittedCutDomain`. -/
theorem unfittedCutBoundary :
    IsAdmissibleCutBoundary unfittedCutMesh (frontier unfittedCutDomain) unfittedBdryNormal where
  bdry_measurable := isClosed_frontier.measurableSet
  cell_lt_top := fun _ _ ↦ by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_one]
    refine lt_of_le_of_lt (measure_mono (Set.inter_subset_right.trans
      frontier_unfittedCutDomain_subset_segments)) ?_
    have hseg : ∀ a b : Vec2, μH[1] (segment ℝ a b) < ⊤ := fun a b ↦ by
      rw [MeasureTheory.hausdorffMeasure_segment]
      exact edist_lt_top a b
    refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨?_, hseg _ _⟩)
    refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨?_, hseg _ _⟩)
    exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨hseg _ _, hseg _ _⟩)
  cell_pairwise_aeDisjoint := fun T₁ hT₁ T₂ hT₂ hne ↦ by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_one]
    have hsub : (T₁.closedInterior ∩ frontier unfittedCutDomain) ∩
        (T₂.closedInterior ∩ frontier unfittedCutDomain) ⊆
        ({vec2 1 0, vec2 (3 / 4) (1 / 4)} : Set Vec2) := by
      intro x ⟨⟨hx1, hxf⟩, ⟨hx2, _⟩⟩
      have hx_both : x ∈ unitLowerTri.closedInterior ∩ unitUpperTri.closedInterior := by
        rw [mem_unfittedCutMesh_cutElems_iff] at hT₁ hT₂
        rcases hT₁ with rfl | rfl <;> rcases hT₂ with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨hx1, hx2⟩
        · exact ⟨hx2, hx1⟩
        · exact absurd rfl hne
      have hdiag : x 0 + x 1 = 1 := by
        have h1 := (mem_unitLowerTri_closedInterior_iff x).mp hx_both.1
        have h2 := (mem_unitUpperTri_closedInterior_iff x).mp hx_both.2
        linarith
      rw [frontier, isOpen_unfittedCutDomain.interior_eq, closure_unfittedCutDomain,
        Set.mem_sdiff, Set.mem_ofPred_eq, mem_unfittedCutDomain_iff] at hxf
      rcases hxf with ⟨⟨hx0_ge, hx0_le, hx1_ge, hx1_le⟩, hnot⟩
      have hcases : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 / 4 := by
        by_contra hne'
        push Not at hne'
        exact hnot ⟨lt_of_le_of_ne hx0_ge (Ne.symm hne'.1), lt_of_le_of_ne hx0_le hne'.2.1,
          lt_of_le_of_ne hx1_ge (Ne.symm hne'.2.2.1), lt_of_le_of_ne hx1_le hne'.2.2.2⟩
      rcases hcases with hx0 | hx0 | hx1 | hx1
      · linarith
      · left; ext i; fin_cases i <;> simp [hx0, show x 1 = 0 by linarith]
      · left; ext i; fin_cases i <;> simp [hx1, show x 0 = 1 by linarith]
      · right; ext i; fin_cases i <;> simp [hx1, show x 0 = 3 / 4 by linarith]
    have : NullSingletonClass (μH[1] : Measure Vec2) :=
      MeasureTheory.Measure.nullSingletonClass_hausdorff (X := Vec2) zero_lt_one
    have hfin : ({vec2 1 0, vec2 (3 / 4) (1 / 4)} : Set Vec2).Finite := by simp
    exact measure_mono_null hsub (hfin.measure_zero (μH[1] : Measure Vec2))
  cover_ae := by
    have hsub : frontier unfittedCutDomain ⊆
        ⋃ T ∈ unfittedCutMesh.cutElems, (T.closedInterior ∩ frontier unfittedCutDomain) := by
      intro x hx
      have hcl : x ∈ {y : Vec2 | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 / 4} := by
        rw [← closure_unfittedCutDomain]
        exact frontier_subset_closure hx
      by_cases hsum : x 0 + x 1 ≤ 1
      · exact Set.mem_biUnion ((mem_unfittedCutMesh_cutElems_iff _).mpr (Or.inl rfl))
          ⟨(mem_unitLowerTri_closedInterior_iff x).mpr ⟨hcl.1, hcl.2.2.1, hsum⟩, hx⟩
      · push Not at hsum
        exact Set.mem_biUnion ((mem_unfittedCutMesh_cutElems_iff _).mpr (Or.inr rfl))
          ⟨(mem_unitUpperTri_closedInterior_iff x).mpr ⟨hcl.2.1, by linarith [hcl.2.2.2], hsum.le⟩,
            hx⟩
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  normal_unit := fun x _ ↦ norm_unfittedBdryNormal x
  normal_aestronglyMeasurable := measurable_unfittedBdryNormal.aestronglyMeasurable

/-! ### 4. Nonzero Divergence-Free Velocity in `\mathbf{V}_{k,h}^0` and Nonzero-Flux Field -/

/-- Stream function `w_h(x, y) = x` in `W_{k+1,h}` (`VorticitySpace unfittedCutMesh k`). -/
noncomputable def unfittedStreamFn (k : ℕ) : VorticitySpace unfittedCutMesh k :=
  ⟨fun _ ↦ MvPolynomial.X 0,
   mem_vorticitySpace_iff.mpr
     ⟨fun _ _ ↦ (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp),
      fun _ _ _ _ ↦ rfl⟩⟩

/-- Nonzero discrete divergence-free velocity field `\mathbf{u}_h = \mathrm{curl}\,w_h = (0, 1)^T`
in `\mathbf{V}_{k,h}` (`unfittedCutMesh`). -/
noncomputable def unfittedNonzeroDivFreeVel (k : ℕ) (fam : HDivFamily) :
    VelocitySpace unfittedCutMesh k fam :=
  discreteCurl (unfittedStreamFn k)

private lemma unfittedNonzeroDivFreeVel_eval (k : ℕ) (fam : HDivFamily)
    (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    evalVecPoly2 ((unfittedNonzeroDivFreeVel k fam).1 T) x = vec2 0 1 := by
  rw [unfittedNonzeroDivFreeVel, discreteCurl_apply, evalVecPoly2_polyCurlScalar2D]
  have hval : evalPoly2 ((unfittedStreamFn k).1 T) = fun y : Vec2 ↦ y 0 := by
    ext y; simp [unfittedStreamFn, evalPoly2_def]
  rw [hval]
  have hp0 : partialDeriv2 0 (fun y : Vec2 ↦ y 0) x = 1 := by
    have heq : (fun y : Vec2 ↦ y 0) = (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ) := rfl
    rw [partialDeriv2_def, heq, ContinuousLinearMap.fderiv]
    simp
  have hp1 : partialDeriv2 1 (fun y : Vec2 ↦ y 0) x = 0 := by
    have heq : (fun y : Vec2 ↦ y 0) = (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ) := rfl
    rw [partialDeriv2_def, heq, ContinuousLinearMap.fderiv]
    simp
  ext i
  fin_cases i
  · change curlScalar2D (fun y ↦ y 0) x 0 = vec2 0 1 0
    rw [curlScalar2D_zero, hp1, neg_zero, vec2_zero]
  · change curlScalar2D (fun y ↦ y 0) x 1 = vec2 0 1 1
    rw [curlScalar2D_one, hp0, vec2_one]

theorem unfittedNonzeroDivFreeVel_ne_zero (k : ℕ) (fam : HDivFamily) :
    unfittedNonzeroDivFreeVel k fam ≠ 0 := by
  intro hz
  have h0 := congrArg (fun v : VelocitySpace unfittedCutMesh k fam ↦
    evalVecPoly2 (v.1 unitLowerTri) 0 1) hz
  rw [unfittedNonzeroDivFreeVel_eval] at h0
  simp at h0

theorem unfittedNonzeroDivFreeVel_discreteDiv (k : ℕ) (fam : HDivFamily) :
    discreteDiv (unfittedNonzeroDivFreeVel k fam) = 0 :=
  discreteDiv_discreteCurl (unfittedStreamFn k)

theorem unfittedNonzeroDivFreeVel_bdryFlux (k : ℕ) (fam : HDivFamily) :
    bdryVelocityNormalFlux unfittedCutBoundary (unfittedNonzeroDivFreeVel k fam) = 0 := by
  rw [bdryVelocityNormalFlux_eq_setIntegral unfittedCutBoundary _ continuous_const
    (fun T _ x _ ↦ unfittedNonzeroDivFreeVel_eval k fam T x)]
  let sigma : Vec2 ≃ᵢ Vec2 :=
    { toFun := fun x ↦ vec2 (x 0) (1 / 4 - x 1)
      invFun := fun x ↦ vec2 (x 0) (1 / 4 - x 1)
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      isometry_toFun := by
        intro x y
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
        congr 1
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        congr 1
        simp only [PiLp.sub_apply, vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs]
        ring }
  have hmp : MeasurePreserving sigma μHE[1] μHE[1] := by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_one]
    exact sigma.measurePreserving_hausdorffMeasure 1
  have himg : sigma '' frontier unfittedCutDomain = frontier unfittedCutDomain := by
    have hdom : sigma '' unfittedCutDomain = unfittedCutDomain := by
      ext x
      simp only [Set.mem_image, mem_unfittedCutDomain_iff]
      constructor
      · rintro ⟨y, ⟨hy0, hy0', hy1, hy1'⟩, rfl⟩
        exact ⟨by simpa [sigma] using hy0, by simpa [sigma] using hy0',
          by simp [sigma]; linarith, by simp [sigma]; linarith⟩
      · intro ⟨hx0, hx0', hx1, hx1'⟩
        refine ⟨sigma x, ⟨by simpa [sigma] using hx0, by simpa [sigma] using hx0',
          by simp [sigma]; linarith, by simp [sigma]; linarith⟩, ?_⟩
        exact sigma.right_inv x
    have hfr := sigma.toHomeomorph.image_frontier unfittedCutDomain
    change sigma '' frontier unfittedCutDomain = frontier (sigma '' unfittedCutDomain) at hfr
    rw [hfr, hdom]
  have hpre : sigma ⁻¹' frontier unfittedCutDomain = frontier unfittedCutDomain := by
    ext x
    rw [Set.mem_preimage]
    conv_lhs => rw [← himg]
    exact sigma.injective.mem_set_image
  have hI_eq :
      (∫ x in frontier unfittedCutDomain,
        ⟪vec2 0 1, unfittedBdryNormal x⟫_ℝ ∂μHE[1]) =
      ∫ x in frontier unfittedCutDomain,
        ⟪vec2 0 1, unfittedBdryNormal (sigma x)⟫_ℝ ∂μHE[1] := by
    symm
    have hemb := hmp.setIntegral_preimage_emb sigma.toHomeomorph.measurableEmbedding
      (fun x ↦ ⟪vec2 0 1, unfittedBdryNormal x⟫_ℝ) (frontier unfittedCutDomain)
    rw [hpre] at hemb
    exact hemb
  have : NullSingletonClass (μH[1] : Measure Vec2) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff (X := Vec2) zero_lt_one
  have hcorners_null : μHE[1] ({vec2 0 0, vec2 1 0, vec2 0 (1 / 4), vec2 1 (1 / 4)} : Set Vec2) =
      0 := by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_one]
    have hfin : ({vec2 0 0, vec2 1 0, vec2 0 (1 / 4), vec2 1 (1 / 4)} : Set Vec2).Finite := by
      simp
    exact hfin.measure_zero (μH[1] : Measure Vec2)
  have hae : (fun x ↦ ⟪vec2 0 1, unfittedBdryNormal (sigma x)⟫_ℝ) =ᵐ[
      μHE[1].restrict (frontier unfittedCutDomain)]
      fun x ↦ -⟪vec2 0 1, unfittedBdryNormal x⟫_ℝ := by
    have hnot_c : ∀ᵐ x ∂μHE[1],
        x ∉ ({vec2 0 0, vec2 1 0, vec2 0 (1 / 4), vec2 1 (1 / 4)} : Set Vec2) :=
      compl_mem_ae_iff.mpr (by simpa using hcorners_null)
    refine (ae_restrict_iff' isClosed_frontier.measurableSet).mpr ?_
    filter_upwards [hnot_c] with x hnc hxf
    have hx_cl := frontier_subset_closure hxf
    rw [closure_unfittedCutDomain] at hx_cl
    have hxs0 : sigma x 0 = x 0 := by simp [sigma]
    have hxs1 : sigma x 1 = 1 / 4 - x 1 := by simp [sigma]
    have hqne0 : (1 / 4 : ℝ) ≠ 0 := by norm_num
    by_cases hy0 : x 1 = 0
    · have h14 : sigma x 1 = 1 / 4 := by rw [hxs1, hy0]; ring
      simp only [unfittedBdryNormal, hy0, h14, hqne0, ite_true, ite_false,
        inner_vec2_eq, vec2_zero, vec2_one]
      ring
    · by_cases hy14 : x 1 = 1 / 4
      · have hs0 : sigma x 1 = 0 := by rw [hxs1, hy14]; ring
        simp only [unfittedBdryNormal, hy14, hs0, hqne0, ite_true, ite_false,
          inner_vec2_eq, vec2_zero, vec2_one]
        ring
      · have hs0 : sigma x 1 ≠ 0 := by rw [hxs1]; exact sub_ne_zero.mpr (Ne.symm hy14)
        have hs14 : sigma x 1 ≠ 1 / 4 := by
          rw [hxs1]; intro heq; apply hy0; linarith
        by_cases hx0 : x 0 = 0
        · simp only [unfittedBdryNormal, hy0, hy14, hs0, hs14, hx0, hxs0, ite_true, ite_false,
            inner_vec2_eq, vec2_zero, vec2_one]
          ring
        · simp only [unfittedBdryNormal, hy0, hy14, hs0, hs14, hx0, hxs0, ite_false,
            inner_vec2_eq, vec2_zero, vec2_one]
          ring
  have hneg :
      (∫ x in frontier unfittedCutDomain, ⟪vec2 0 1, unfittedBdryNormal (sigma x)⟫_ℝ ∂μHE[1]) =
      -(∫ x in frontier unfittedCutDomain, ⟪vec2 0 1, unfittedBdryNormal x⟫_ℝ ∂μHE[1]) := by
    rw [integral_congr_ae hae, integral_neg]
  linarith

theorem unfittedNonzeroDivFreeVel_mem_zeroFlux (k : ℕ) (fam : HDivFamily) :
    unfittedNonzeroDivFreeVel k fam ∈ ZeroFluxVelocitySpace unfittedCutBoundary k fam := by
  rw [mem_zeroFluxVelocitySpace_iff]
  exact unfittedNonzeroDivFreeVel_bdryFlux k fam

/-- Raviart–Thomas velocity field `\mathbf{u}_h(x, y) = (x, y)^T \in \mathbf{V}_{k,h}` with
strictly positive boundary normal flux on `unfittedCutBoundary`. -/
noncomputable def unfittedNonzeroFluxVel (k : ℕ) : VelocitySpace unfittedCutMesh k .RT :=
  ⟨fun _ i ↦ MvPolynomial.X i,
   mem_velocitySpace_iff.mpr
     ⟨fun _ _ ↦ by
        rw [localVelocitySubmodule_rt]
        refine FiniteElement.localRTSpace_mono (Nat.zero_le k) ?_
        rw [FiniteElement.localRTSpace_def]
        refine Submodule.mem_sup_right ?_
        refine ⟨1, MvPolynomial.isHomogeneous_one (Fin 2) ℝ, ?_⟩
        ext i; rw [FiniteElement.polyMulX_apply, one_mul],
      fun _ _ _ _ ↦ rfl⟩⟩

theorem unfittedNonzeroFluxVel_flux_ne_zero (k : ℕ) :
    bdryVelocityNormalFlux unfittedCutBoundary (unfittedNonzeroFluxVel k) ≠ 0 := by
  have heval : ∀ T ∈ unfittedCutMesh.cutElems, ∀ x ∈ T.closedInterior ∩ frontier unfittedCutDomain,
      evalVecPoly2 ((unfittedNonzeroFluxVel k).1 T) x = x := fun _ _ x _ ↦ by
    ext i; simp [unfittedNonzeroFluxVel, evalPoly2_def]
  rw [bdryVelocityNormalFlux_eq_setIntegral unfittedCutBoundary _ continuous_id heval]
  dsimp only [id_eq]
  let topOpen : Set Vec2 := (fun t : ℝ ↦ vec2 t (1 / 4)) '' Set.Ioo 0 1
  have htop_sub : topOpen ⊆ frontier unfittedCutDomain := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [frontier, isOpen_unfittedCutDomain.interior_eq, closure_unfittedCutDomain,
      Set.mem_sdiff, Set.mem_ofPred_eq, mem_unfittedCutDomain_iff]
    refine ⟨⟨by simpa using ht0.le, by simpa using ht1.le,
        by simp, by simp⟩, ?_⟩
    rintro ⟨_, _, _, hlt⟩
    simp at hlt
  have htop_meas : MeasurableSet topOpen := by
    have heq : topOpen = {x : Vec2 | 0 < x 0 ∧ x 0 < 1 ∧ x 1 = 1 / 4} := by
      ext x
      simp only [topOpen, Set.mem_image, Set.mem_Ioo, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨by simpa using ht0, by simpa using ht1, by simp⟩
      · rintro ⟨hx0, hx0', hx1⟩
        exact ⟨x 0, ⟨hx0, hx0'⟩, by ext i; fin_cases i <;> simp [hx1]⟩
    rw [heq]
    have hp0 : Continuous (fun x : Vec2 ↦ x 0) := (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous
    have hp1 : Continuous (fun x : Vec2 ↦ x 1) := (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous
    exact ((isOpen_lt continuous_const hp0).measurableSet).inter
      (((isOpen_lt hp0 continuous_const).measurableSet).inter
        ((isClosed_eq hp1 continuous_const).measurableSet))
  have hiso : Isometry (fun t : ℝ ↦ vec2 t (1 / 4)) := by
    intro t₁ t₂
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp [vec2_zero, vec2_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have htop_pos : 0 < (μHE[1] : Measure Vec2) topOpen := by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_one]
    rw [hiso.hausdorffMeasure_image (Or.inl zero_le_one), MeasureTheory.hausdorffMeasure_real,
      Real.volume_Ioo]
    simp
  have htop_lt_top : (μHE[1] : Measure Vec2) topOpen < ⊤ := by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_one]
    rw [hiso.hausdorffMeasure_image (Or.inl zero_le_one), MeasureTheory.hausdorffMeasure_real,
      Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun x : Vec2 ↦ ⟪x, unfittedBdryNormal x⟫_ℝ)
      (frontier unfittedCutDomain) μHE[1] := by
    have hfr_lt : (μHE[1] : Measure Vec2) (frontier unfittedCutDomain) < ⊤ := by
      rw [MeasureTheory.Measure.euclideanHausdorffMeasure_one]
      refine lt_of_le_of_lt (measure_mono frontier_unfittedCutDomain_subset_segments) ?_
      have hseg : ∀ a b : Vec2, μH[1] (segment ℝ a b) < ⊤ := fun a b ↦ by
        rw [MeasureTheory.hausdorffMeasure_segment]; exact edist_lt_top a b
      refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨?_, hseg _ _⟩)
      refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨?_, hseg _ _⟩)
      exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨hseg _ _, hseg _ _⟩)
    have hn0 : Measurable (fun x : Vec2 ↦ unfittedBdryNormal x 0) :=
      (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous.measurable.comp
        measurable_unfittedBdryNormal
    have hn1 : Measurable (fun x : Vec2 ↦ unfittedBdryNormal x 1) :=
      (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous.measurable.comp
        measurable_unfittedBdryNormal
    have hx0 : Measurable (fun x : Vec2 ↦ x 0) :=
      (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous.measurable
    have hx1 : Measurable (fun x : Vec2 ↦ x 1) :=
      (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous.measurable
    have hmeas : AEStronglyMeasurable (fun x : Vec2 ↦ ⟪x, unfittedBdryNormal x⟫_ℝ)
        (μHE[1].restrict (frontier unfittedCutDomain)) := by
      have heq : (fun x : Vec2 ↦ ⟪x, unfittedBdryNormal x⟫_ℝ) =
          fun x ↦ x 0 * unfittedBdryNormal x 0 + x 1 * unfittedBdryNormal x 1 := by
        ext x; exact inner_vec2_eq _ _
      rw [heq]
      exact ((hx0.mul hn0).add (hx1.mul hn1)).aestronglyMeasurable
    refine (integrableOn_const (C := (2 : ℝ)) hfr_lt.ne).mono' hmeas ?_
    refine (ae_restrict_iff' isClosed_frontier.measurableSet).mpr
      (Eventually.of_forall fun x hx ↦ ?_)
    have hx_cl := frontier_subset_closure hx
    rw [closure_unfittedCutDomain] at hx_cl
    have hnx : ‖x‖ ≤ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hx_cl.1, hx_cl.2.1, hx_cl.2.2.1, hx_cl.2.2.2]
    calc ‖⟪x, unfittedBdryNormal x⟫_ℝ‖
        ≤ ‖x‖ * ‖unfittedBdryNormal x‖ := norm_inner_le_norm _ _
      _ ≤ 2 * 1 := mul_le_mul hnx (by rw [norm_unfittedBdryNormal]) (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  have hnonneg : ∀ x ∈ frontier unfittedCutDomain, 0 ≤ ⟪x, unfittedBdryNormal x⟫_ℝ := by
    intro x hx
    have hx_cl := frontier_subset_closure hx
    rw [closure_unfittedCutDomain] at hx_cl
    unfold unfittedBdryNormal
    split_ifs with h1 h2 h3 <;> simp only [inner_vec2_eq, vec2_zero, vec2_one]
    · rw [h1]; norm_num
    · rw [h2]; norm_num
    · rw [h3]; norm_num
    · linarith [hx_cl.1]
  have htop_ge : ∀ x ∈ topOpen, (1 / 4 : ℝ) ≤ ⟪x, unfittedBdryNormal x⟫_ℝ := by
    rintro _ ⟨t, _, rfl⟩
    simp [unfittedBdryNormal, inner_vec2_eq]
  have hmono_int : (∫ x in topOpen, ⟪x, unfittedBdryNormal x⟫_ℝ ∂μHE[1]) ≤
      ∫ x in frontier unfittedCutDomain, ⟪x, unfittedBdryNormal x⟫_ℝ ∂μHE[1] :=
    setIntegral_mono_set hint
      ((ae_restrict_iff' isClosed_frontier.measurableSet).mpr (Eventually.of_forall hnonneg))
      (Eventually.of_forall fun _ hx ↦ htop_sub hx)
  have hconst_int : (∫ _ in topOpen, (1 / 4 : ℝ) ∂μHE[1]) ≤
      ∫ x in topOpen, ⟪x, unfittedBdryNormal x⟫_ℝ ∂μHE[1] :=
    setIntegral_mono_on (integrableOn_const htop_lt_top.ne) (hint.mono_set htop_sub) htop_meas
      htop_ge
  have hpos_val : 0 < ∫ _ in topOpen, (1 / 4 : ℝ) ∂μHE[1] := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos htop_pos.ne' htop_lt_top.ne) (by norm_num)
  linarith

/-! ### 5. Unconditional Joint Non-Vacuity Theorem on `unfittedCutMesh` -/

/-- Unconditional joint non-vacuity witness on `unfittedCutMesh`, `unfittedCutBoundary`, and
`unfittedMacroPartition`: for every polynomial degree `k`, boundary multiplier degree `tildeK`,
`H(\mathrm{div})` family (`RT` or `BDM`), and positive parameters `h, \tau_b > 0`, there exists a
**nonzero** divergence-free velocity field in `\mathbf{V}_{k,h}^0`, a boundary-flux-violating field
in `\mathbf{V}_{k,h}`, and compatible discrete solutions satisfying Method NC, Method C1 (literal
and repaired), Method C1 alternative-BC (literal and repaired), and Method C2 (literal and
repaired), all enjoying Theorem 1 (`\mathrm{div}\,\mathbf{u}_h = 0` on every active element). -/
theorem joint_nonvacuity_unfitted_cutfem
    {h mu lambdaU lambdaUn lambdaT tauA tauB tauM tauC tauXi : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) (k tildeK : ℕ) (fam : HDivFamily) :
    ∃ (uNZ : ZeroFluxVelocitySpace unfittedCutBoundary k fam)
      (uFlux : VelocitySpace unfittedCutMesh k .RT)
      (uNC : VelocitySpace unfittedCutMesh k fam)
      (pNC : ZeroMeanPressureSpace unfittedCutMesh (pressureDegree fam k))
      (wC : VorticitySpace unfittedCutMesh k)
      (uC : VelocitySpace unfittedCutMesh k .RT)
      (pC : ZeroMeanPressureSpace unfittedCutMesh k)
      (xiC : BoundaryLagrangeSpace unfittedCutMesh tildeK),
      uNZ ≠ 0 ∧
      discreteDiv uNZ.1 = 0 ∧
      bdryVelocityNormalFlux unfittedCutBoundary uFlux ≠ 0 ∧
      IsMethodNCSolution unfittedCutMesh unfittedCutBoundary h mu lambdaU lambdaT tauA tauB
        0 0 uNC pNC ∧
      IsMethodC1Solution unfittedCutMesh unfittedCutBoundary h mu lambdaUn tauM tauC tauA tauB
        0 0 wC uC pC ∧
      IsMethodC1Solution_repaired unfittedCutMesh unfittedCutBoundary
        h mu lambdaUn tauM tauC tauA tauB 0 0 wC uC pC ∧
      IsMethodC1AltBCSolution unfittedCutMesh unfittedCutBoundary h mu tauM tauC tauB
        0 0 0 wC uC pC.1 ∧
      IsMethodC1AltBCSolution_repaired unfittedCutMesh unfittedCutBoundary h mu tauM tauC tauB
        0 0 0 wC uC pC.1 ∧
      IsMethodC2Solution unfittedCutMesh unfittedCutBoundary h mu tauM tauC tauB tauXi
        0 0 wC uC pC xiC ∧
      IsMethodC2Solution_repaired unfittedCutMesh unfittedCutBoundary h mu tauM tauC tauB tauXi
        0 0 wC uC pC xiC ∧
      (∀ T ∈ unfittedCutMesh.activeElems, (discreteDiv uNC).1 T = 0) ∧
      (∀ T ∈ unfittedCutMesh.activeElems, (discreteDiv uC).1 T = 0) := by
  let uNZ : ZeroFluxVelocitySpace unfittedCutBoundary k fam :=
    ⟨unfittedNonzeroDivFreeVel k fam, unfittedNonzeroDivFreeVel_mem_zeroFlux k fam⟩
  have huNZ_ne : uNZ ≠ 0 := fun h0 ↦
    unfittedNonzeroDivFreeVel_ne_zero k fam (congrArg Subtype.val h0)
  have hNC : IsMethodNCSolution unfittedCutMesh unfittedCutBoundary
      h mu lambdaU lambdaT tauA tauB 0 0
      (0 : VelocitySpace unfittedCutMesh k fam)
      (0 : ZeroMeanPressureSpace unfittedCutMesh (pressureDegree fam k)) := by
    rw [isMethodNCSolution_iff]
    refine ⟨fun v ↦ ?_, fun q ↦ ?_⟩
    · have hp0 : ((0 : ZeroMeanPressureSpace unfittedCutMesh (pressureDegree fam k))).1 = 0 := rfl
      rw [hp0, calA_zero_left, calB_zero_right, sub_zero, rhsF_zero]
    · simp only [calB0_zero_left]
  have hC1 : IsMethodC1Solution unfittedCutMesh unfittedCutBoundary
      h mu lambdaUn tauM tauC tauA tauB 0 0
      (0 : VorticitySpace unfittedCutMesh k)
      (0 : VelocitySpace unfittedCutMesh k .RT)
      (0 : ZeroMeanPressureSpace unfittedCutMesh k) := by
    rw [isMethodC1Solution_iff]
    refine ⟨fun phi ↦ ?_, fun v ↦ ?_, fun q ↦ ?_⟩
    · simp [formM_zero_left, formC_zero_right, bdryCellInner_def]
    · have hp0 : ((0 : ZeroMeanPressureSpace unfittedCutMesh k)).1 = 0 := rfl
      rw [hp0]
      simp [formACheck_zero_left, formC_zero_left, calB_zero_right, bdryCellInner_def]
    · simp [calB0_zero_left]
  have hC1_rep : IsMethodC1Solution_repaired unfittedCutMesh unfittedCutBoundary
      h mu lambdaUn tauM tauC tauA tauB 0 0
      (0 : VorticitySpace unfittedCutMesh k)
      (0 : VelocitySpace unfittedCutMesh k .RT)
      (0 : ZeroMeanPressureSpace unfittedCutMesh k) := by
    rw [isMethodC1Solution_repaired_iff]
    refine ⟨fun phi ↦ ?_, fun v ↦ ?_, fun q ↦ ?_⟩
    · simp [formM_zero_left, formC_zero_right, bdryCellInner_def]
    · have hp0 : ((0 : ZeroMeanPressureSpace unfittedCutMesh k)).1 = 0 := rfl
      rw [hp0]
      simp [formACheck_zero_left, formC_zero_left, calB_zero_right, bdryCellInner_def]
    · simp [calB0_zero_left]
  refine ⟨uNZ, unfittedNonzeroFluxVel k, 0, 0, 0, 0, 0, 0,
    huNZ_ne, unfittedNonzeroDivFreeVel_discreteDiv k fam, unfittedNonzeroFluxVel_flux_ne_zero k,
    hNC, hC1, hC1_rep, ?_, ?_, ?_, ?_,
    methodNC_discreteDiv_eq_zero unfittedMacroPartition hh htau hNC,
    methodC1_discreteDiv_eq_zero unfittedMacroPartition hh htau hC1⟩
  · rw [isMethodC1AltBCSolution_iff]
    refine ⟨fun phi ↦ ?_, fun v ↦ ?_, fun q ↦ ?_⟩
    · simp [formM_zero_left, formC_zero_right, bdryCellInner_def]
    · have hp0 : ((0 : ZeroMeanPressureSpace unfittedCutMesh k)).1 = 0 := rfl
      rw [hp0]
      simp [formC_zero_left, calB0_zero_right, bdryCellInner_def]
    · simp [calB0_zero_left]
  · rw [isMethodC1AltBCSolution_repaired_iff]
    refine ⟨fun phi ↦ ?_, fun v ↦ ?_, fun q ↦ ?_⟩
    · simp [formM_zero_left, formC_zero_right, bdryCellInner_def]
    · have hp0 : ((0 : ZeroMeanPressureSpace unfittedCutMesh k)).1 = 0 := rfl
      rw [hp0]
      simp [formC_zero_left, calB0_zero_right, bdryCellInner_def]
    · simp [calB0_zero_left]
  · rw [isMethodC2Solution_iff]
    refine ⟨fun phi ↦ ?_, fun v ↦ ?_, fun q ↦ ?_, fun chi ↦ ?_⟩
    · simp [formM_zero_left, formC_zero_right, bdryCellInner_def]
    · have hp0 : ((0 : ZeroMeanPressureSpace unfittedCutMesh k)).1 = 0 := rfl
      rw [hp0]
      simp [formC_zero_left, calB0_zero_right, bdryCellInner_def]
    · simp [calB0_zero_left]
    · simp [stabLagrange_zero_left, bdryCellInner_def]
  · rw [isMethodC2Solution_repaired_iff]
    refine ⟨fun phi ↦ ?_, fun v ↦ ?_, fun q ↦ ?_, fun chi ↦ ?_⟩
    · simp [formM_zero_left, formC_zero_right, bdryCellInner_def]
    · have hp0 : ((0 : ZeroMeanPressureSpace unfittedCutMesh k)).1 = 0 := rfl
      rw [hp0]
      simp [formC_zero_left, calB0_zero_right, bdryCellInner_def]
    · simp [calB0_zero_left]
    · simp [stabLagrange_zero_left, bdryCellInner_def]

end Papers.arxiv_2304_14230
