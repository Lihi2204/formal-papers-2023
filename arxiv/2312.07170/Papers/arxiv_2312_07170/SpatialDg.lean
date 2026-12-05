module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirco Ciallella, Stephane Clain, Elena Gaburro, Mario Ricchiuto, "Very high order treatment of
embedded curved boundaries in compressible flows: ADER discontinuous Galerkin with a space-time
Reconstruction for Off-site data", arXiv:2312.07170, https://arxiv.org/abs/2312.07170. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2312_07170.SlipWallCalculus
public import TauCeti.Geometry.Convex.FullSimplex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.FullSimplex
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Spatial Discontinuous Galerkin Discretization, Gauss–Green Identity, and Consistency

Formalizes Sections 3.1–3.2 of Ciallella, Clain, Gaburro, and Ricchiuto (arXiv:2312.07170):
simplicial cells and triangulations, geometric boundary discrepancy against curved domains, modal
DG space representation (`\eqref{eq:basis psi}`), positive definiteness of the elemental spatial
mass matrix, an exact Gauss–Green divergence identity on arbitrary planar triangles, and exact
consistency of the semi-discrete DG weak formulation (`\eqref{eq:DGweak semidiscrete 2}`) with
classical steady and unsteady 2D compressible Euler solutions as well as its $M = 0$ Finite Volume
reduction.

## Main declarations

* Tessellation & modal representation (`Section 1`): `simplexChart`, `triDet`,
  `triDet_ne_zero`, `det_simplexChart`, `simplexChart_image_fullSimplex`,
  `nonempty_interior_simplex_closedInterior`, `unitDiamondVertex`, `unitDiamondTriangulation`,
  `pairwise_disjoint_interior_unitDiamond`, `unitDiamondDomain_ne_closedBall`, `modalDgEval`,
  `eq_const_of_mem_polyFunSubmodule_zero`, `modalDgEval_degZero_eq_const`, `spatialMassMatrix`,
  `isSymm_spatialMassMatrix`, `posDef_spatialMassMatrix`.
* Semi-discrete DG & Gauss–Green (`Section 2`): `triEdgePoint`, `triOutwardNormalRaw`,
  `triEdgeLength`, `triOutwardNormal`, `triEdgeLength_pos`, `norm_triOutwardNormal`,
  `triangle_divergence_eq_boundary`, `dgBoundaryFluxIntegral`, `dgVolumeFluxIntegral`,
  `dgSemiDiscreteResidual`, `dgSemiDiscreteResidual_add_timeDeriv_eq_zero_of_satisfiesEuler2DAt`,
  `dgSemiDiscreteResidual_eq_zero_of_satisfiesSteadyEuler2DAt`,
  `dgVolumeFluxIntegral_eq_zero_of_mem_polyFunSubmodule_zero`,
  `dgSemiDiscreteResidual_constTest_fv`.

## Source correspondence

Paper: `ms.tex` (Ciallella–Clain–Gaburro–Ricchiuto, 2023).
* Section 3.1, `\eqref{eq:basis psi}` (lines 332–348): Section 1.
* Section 3.2, `\eqref{eq:DGweak semidiscrete 2}`, `\eqref{eq:constistencyDG}` (lines 349–371):
  Section 2.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2312_07170

open Matrix MeasureTheory
open scoped InnerProductSpace

/-! ### Auxiliary Euclidean and Calculus Helpers -/

private lemma inner_eq_sum_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_eq_sum_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_two]; ring

private lemma vec2_eq_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private lemma vec2_poly_continuous_of_mem {M : ℕ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) M) : Continuous f :=
  (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hf).1.continuous

/-! ### 1. Simplicial Cells, Triangulations, and Spatial Modal Representation -/

section SimplicialDomain

/-- Reference-to-physical affine chart `EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)`
of a nondegenerate planar triangle `S`. -/
def simplexChart (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toAffineEquiv.trans
    (S.refAffineEquiv finrank_euclideanSpace_fin)

theorem simplexChart_def (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :
    simplexChart S =
      (EuclideanSpace.equiv (Fin 2) ℝ).toAffineEquiv.trans
        (S.refAffineEquiv finrank_euclideanSpace_fin) := rfl

@[simp, grind =]
theorem simplexChart_apply (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    simplexChart S x =
      S.points 2 + (x 0 • (S.points 0 - S.points 2) + x 1 • (S.points 1 - S.points 2)) := by
  rw [simplexChart_def, AffineEquiv.trans_apply]
  change S.refAffineEquiv finrank_euclideanSpace_fin x.ofLp = _
  rw [S.refAffineEquiv_apply, Fin.sum_univ_two]
  rfl

/-- Oriented edge determinant of a nondegenerate Euclidean triangle `S` with edge vectors
`p₀ - p₂` and `p₁ - p₂`. -/
def triDet (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) : ℝ :=
  (S.points 0 0 - S.points 2 0) * (S.points 1 1 - S.points 2 1) -
    (S.points 0 1 - S.points 2 1) * (S.points 1 0 - S.points 2 0)

theorem triDet_def (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :
    triDet S =
      (S.points 0 0 - S.points 2 0) * (S.points 1 1 - S.points 2 1) -
        (S.points 0 1 - S.points 2 1) * (S.points 1 0 - S.points 2 0) := rfl

/-- Nondegeneracy of `S` guarantees `triDet S ≠ 0`. -/
theorem triDet_ne_zero (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) : triDet S ≠ 0 := by
  intro hdet
  let v₁ : EuclideanSpace ℝ (Fin 2) := S.points 0 - S.points 2
  let v₂ : EuclideanSpace ℝ (Fin 2) := S.points 1 - S.points 2
  have hli := S.linearIndependent_edgeVectors
  have hpair : ∀ c₀ c₁ : ℝ, c₀ • v₁ + c₁ • v₂ = 0 → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ hc
    have hcoeff : ∀ j : Fin 2, ![c₀, c₁] j = 0 :=
      Fintype.linearIndependent_iff.mp hli ![c₀, c₁] (by
        simpa [Fin.sum_univ_two, v₁, v₂] using hc)
    exact ⟨hcoeff 0, hcoeff 1⟩
  have h1 : v₂ 1 • v₁ + (-v₁ 1) • v₂ = 0 := by
    rw [vec2_eq_iff]
    refine ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, v₁, v₂,
        PiLp.sub_apply]
      rw [triDet_def] at hdet; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      ring
  have h2 : (-v₂ 0) • v₁ + v₁ 0 • v₂ = 0 := by
    rw [vec2_eq_iff]
    refine ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, v₁, v₂,
        PiLp.sub_apply]
      rw [triDet_def] at hdet; linarith
  have hc1 := hpair (v₂ 1) (-v₁ 1) h1
  have hc2 := hpair (-v₂ 0) (v₁ 0) h2
  have hv1_zero : v₁ = 0 := by
    rw [vec2_eq_iff]
    exact ⟨hc2.2, neg_eq_zero.mp hc1.2⟩
  have h01 := hpair 1 0 (by simp [hv1_zero])
  exact one_ne_zero h01.1

/-- The linear part of `simplexChart S` has determinant `triDet S`. -/
theorem det_simplexChart (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :
    LinearMap.det ((simplexChart S).linear :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = triDet S := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b ((simplexChart S).linear :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Matrix.of ![![S.points 0 0 - S.points 2 0, S.points 1 0 - S.points 2 0],
        ![S.points 0 1 - S.points 2 1, S.points 1 1 - S.points 2 1]] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hl : (simplexChart S).linear (b j) = simplexChart S (b j) - simplexChart S 0 := by
      have hmap := (simplexChart S).map_vadd (0 : EuclideanSpace ℝ (Fin 2)) (b j)
      simp only [vadd_eq_add, add_zero] at hmap
      change (simplexChart S).linear (b j) = simplexChart S (b j) - simplexChart S 0
      rw [hmap]; abel
    change (EuclideanSpace.basisFun (Fin 2) ℝ).repr ((simplexChart S).linear (b j)) i = _
    rw [hl, EuclideanSpace.basisFun_repr, PiLp.sub_apply, simplexChart_apply, simplexChart_apply]
    fin_cases i <;> fin_cases j <;>
      simp [b, EuclideanSpace.basisFun_apply]
  rw [hmat, Matrix.det_fin_two, triDet_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `simplexChart S` maps `TauCeti.fullSimplex 2` onto `S.closedInterior`. -/
theorem simplexChart_image_fullSimplex (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :
    simplexChart S '' TauCeti.fullSimplex 2 = S.closedInterior := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two] at hx
    let w : Fin 3 → ℝ := ![x 0, x 1, 1 - (x 0 + x 1)]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [Fin.sum_univ_three, w]
    have hw_mem : ∀ i : Fin 3, w i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i; fin_cases i
      · exact ⟨hx.1 0, le_trans (le_add_of_nonneg_right (hx.1 1)) hx.2⟩
      · exact ⟨hx.1 1, le_trans (le_add_of_nonneg_left (hx.1 0)) hx.2⟩
      · change 1 - (x 0 + x 1) ∈ Set.Icc (0 : ℝ) 1
        exact ⟨by linarith [hx.2], by linarith [hx.1 0, hx.1 1]⟩
    have hcomb : Finset.univ.affineCombination ℝ S.points w = simplexChart S x := by
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum
          (S.points 2),
        Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, vsub_self, smul_zero,
        add_zero, vsub_eq_sub, vadd_eq_add, simplexChart_apply]
      abel
    rw [← hcomb]
    exact (S.affineCombination_mem_closedInterior_iff hw_sum).mpr hw_mem
  · intro hy
    rw [← S.convexHull_eq_closedInterior, convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hy
    let w' : Fin 3 → ℝ := fun i ↦ if i ∈ s then w i else 0
    have hw'_nn : ∀ i : Fin 3, 0 ≤ w' i := fun i ↦ by
      by_cases hi : i ∈ s
      · simp only [w', hi, ↓reduceIte]; exact hw_nn i hi
      · simp only [w', hi, ↓reduceIte, le_rfl]
    have hw'_sum : ∑ i : Fin 3, w' i = 1 := by
      rw [← hw_sum]; simp [w', Finset.sum_ite_mem]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w' 0, w' 1]
    have hx_mem : x ∈ TauCeti.fullSimplex 2 := by
      rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact hw'_nn 0
        · exact hw'_nn 1
      · have hsum3 : w' 0 + w' 1 + w' 2 = 1 := by
          simpa [Fin.sum_univ_three] using hw'_sum
        change w' 0 + w' 1 ≤ 1
        linarith [hw'_nn 2]
    refine ⟨x, hx_mem, ?_⟩
    rw [← hcomb,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
        _ _ _ hw_sum (S.points 2),
      Finset.weightedVSubOfPoint_apply, simplexChart_apply]
    have hsum_eq : ∑ i ∈ s, w i • (S.points i -ᵥ S.points 2) =
        ∑ i : Fin 3, w' i • (S.points i -ᵥ S.points 2) := by
      simp only [w', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum_eq, Fin.sum_univ_three]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, vsub_self, smul_zero,
      add_zero, vsub_eq_sub, vadd_eq_add]
    abel

/-- Every nondegenerate planar affine triangle `S` has nonempty topological interior. -/
theorem nonempty_interior_simplex_closedInterior
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :
    (interior S.closedInterior).Nonempty := by
  let H : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (simplexChart S).toContinuousAffineEquiv.toHomeomorph
  rw [← simplexChart_image_fullSimplex S]
  change (interior (H '' TauCeti.fullSimplex 2)).Nonempty
  rw [← H.image_interior]
  exact (TauCeti.nonempty_interior_fullSimplex 2).image H

private lemma affineIndependent_diamond (v₀ v₁ : EuclideanSpace ℝ (Fin 2))
    (hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0) :
    AffineIndependent ℝ ![(0 : EuclideanSpace ℝ (Fin 2)), v₀, v₁] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ
      ![(0 : EuclideanSpace ℝ (Fin 2)), v₀, v₁] 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have h0 : g 0 * v₀ 0 + g 1 * v₁ 0 = 0 := by
    have ha := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hg
    simp only [Fin.sum_univ_two, finSuccAboveEquiv_apply, Fin.succAbove_zero, Function.comp_apply,
      vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, sub_zero,
      smul_eq_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at ha
    exact ha
  have h1 : g 0 * v₀ 1 + g 1 * v₁ 1 = 0 := by
    have hb := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hg
    simp only [Fin.sum_univ_two, finSuccAboveEquiv_apply, Fin.succAbove_zero, Function.comp_apply,
      vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, sub_zero,
      smul_eq_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hb
    exact hb
  have hg0 : g 0 = 0 := by
    have hm : (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0) * g 0 = 0 := by
      linear_combination v₁ 1 * h0 - v₁ 0 * h1
    exact (mul_eq_zero.mp hm).resolve_left hdet
  have hg1 : g 1 = 0 := by
    have hm : (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0) * g 1 = 0 := by
      linear_combination v₀ 0 * h1 - v₀ 1 * h0
    exact (mul_eq_zero.mp hm).resolve_left hdet
  fin_cases j <;> assumption

/-- Axis-aligned vertices of the unit diamond `{x | |x₀| + |x₁| ≤ 1}` in counterclockwise order. -/
def unitDiamondVertex : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![-1, 0]
  | 3 => WithLp.toLp 2 ![0, -1]

/-- Explicit 4-triangle triangulation of the unit diamond `{x | |x₀| + |x₁| ≤ 1}` inscribed in
the closed unit disk `Metric.closedBall 0 1` (Section 3.1, lines 334–337). -/
def unitDiamondTriangulation (j : Fin 4) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 where
  points := ![0, unitDiamondVertex j, unitDiamondVertex (j + 1)]
  independent := by
    fin_cases j <;>
      exact affineIndependent_diamond _ _ (by dsimp [unitDiamondVertex]; norm_num)

private lemma mem_closedInterior_diamond_quad (j : Fin 4) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (unitDiamondTriangulation j).closedInterior) :
    match j with
    | 0 => 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1
    | 1 => x 0 ≤ 0 ∧ 0 ≤ x 1 ∧ -x 0 + x 1 ≤ 1
    | 2 => x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ -x 0 - x 1 ≤ 1
    | 3 => 0 ≤ x 0 ∧ x 1 ≤ 0 ∧ x 0 - x 1 ≤ 1 := by
  rw [← simplexChart_image_fullSimplex] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two] at hu
  rcases hu with ⟨hu_nn, hu_sum⟩
  have hu0 := hu_nn 0
  have hu1 := hu_nn 1
  have hp0 : ∀ k : Fin 4, (unitDiamondTriangulation k).points 0 = 0 := fun _ ↦ rfl
  have hp1 : ∀ k : Fin 4, (unitDiamondTriangulation k).points 1 = unitDiamondVertex k := fun _ ↦ rfl
  have hp2 : ∀ k : Fin 4, (unitDiamondTriangulation k).points 2 = unitDiamondVertex (k + 1) :=
    fun _ ↦ rfl
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (dsimp only
     rw [simplexChart_apply, hp0, hp1, hp2]
     simp only [Fin.reduceAdd, Fin.isValue, unitDiamondVertex,
       Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
       PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
     refine ⟨?_, ?_, ?_⟩ <;> linarith)

private lemma mem_interior_diamond_quad (j : Fin 4) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (unitDiamondTriangulation j).closedInterior) :
    match j with
    | 0 => 0 < x 0 ∧ 0 < x 1
    | 1 => x 0 < 0 ∧ 0 < x 1
    | 2 => x 0 < 0 ∧ x 1 < 0
    | 3 => 0 < x 0 ∧ x 1 < 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hshift : ∀ (d : EuclideanSpace ℝ (Fin 2)), ‖d‖ = 1 →
      x + (r / 2) • d ∈ (unitDiamondTriangulation j).closedInterior := fun d hd ↦
    interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith), hd, mul_one]
      linarith))
  have e0p : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have e1p : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have e0m := mem_closedInterior_diamond_quad j (hshift (-(EuclideanSpace.single 0 1)) (by simp))
  have e0p' := mem_closedInterior_diamond_quad j (hshift (EuclideanSpace.single 0 1) e0p)
  have e1m := mem_closedInterior_diamond_quad j (hshift (-(EuclideanSpace.single 1 1)) (by simp))
  have e1p' := mem_closedInterior_diamond_quad j (hshift (EuclideanSpace.single 1 1) e1p)
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.single_apply, smul_eq_mul,
    Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_neg,
    mul_one, mul_zero, neg_zero, add_zero] at e0m e0p' e1m e1p'
  fin_cases j
  · exact ⟨by linarith [e0m.1], by linarith [e1m.2.1]⟩
  · exact ⟨by linarith [e0p'.1], by linarith [e1m.2.1]⟩
  · exact ⟨by linarith [e0p'.1], by linarith [e1p'.2.1]⟩
  · exact ⟨by linarith [e0m.1], by linarith [e1p'.2.1]⟩

/-- The 4 triangles of `unitDiamondTriangulation` have pairwise disjoint interiors
(`Section 3.1`, line 334). -/
theorem pairwise_disjoint_interior_unitDiamond :
    Pairwise fun i j : Fin 4 ↦
      Disjoint (interior (unitDiamondTriangulation i).closedInterior)
        (interior (unitDiamondTriangulation j).closedInterior) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi := mem_interior_diamond_quad i hxi
  have hj := mem_interior_diamond_quad j hxj
  fin_cases i <;> fin_cases j <;> (dsimp only at hi hj; first | exact hij rfl | linarith)

/-- Geometric discrepancy between polygonal triangulation $\Omega_h = \bigcup_j K_j$ and curved
domain $\Omega = \overline{B}(0, 1)$ (`Section 3.1`, lines 335–337):
$\Omega_h \ne \Omega$ and $\partial \Omega_h \ne \partial \Omega$. -/
theorem unitDiamondDomain_ne_closedBall :
    let Ωh : Set (EuclideanSpace ℝ (Fin 2)) :=
      ⋃ j : Fin 4, (unitDiamondTriangulation j).closedInterior
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    Ωh ≠ Ω ∧ frontier Ωh ≠ frontier Ω := by
  intro Ωh Ω
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have hnorm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_two]
      dsimp only [x₀]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg x₀]
  have hx₀_ball : x₀ ∈ Ω := by simp [Ω, Metric.mem_closedBall, dist_zero_right, hnorm]
  have hx₀_sphere : x₀ ∈ frontier Ω := by
    have hcl : closure Ω = Ω := Metric.isClosed_closedBall.closure_eq
    have hint : interior Ω = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [Ω] using interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
    rw [frontier, hcl, hint]
    refine ⟨hx₀_ball, ?_⟩
    simp [Metric.mem_ball, dist_zero_right, hnorm]
  have hx₀_not_Ωh : x₀ ∉ Ωh := by
    rw [Set.mem_iUnion]
    rintro ⟨j, hj⟩
    have hq := mem_closedInterior_diamond_quad j hj
    have hbound : 1 < 1 / Real.sqrt 2 + 1 / Real.sqrt 2 := by
      have hp : 0 < Real.sqrt 2 := by positivity
      have hsq : 1 < (2 : ℝ) / Real.sqrt 2 := by
        rw [lt_div_iff₀ hp, one_mul, Real.sqrt_lt' (by norm_num)]
        norm_num
      rwa [← add_div, one_add_one_eq_two]
    have hpos : 0 < 1 / Real.sqrt 2 := by positivity
    fin_cases j <;>
      (dsimp only [x₀] at hq
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq
       linarith)
  have hx₀_not_fr : x₀ ∉ frontier Ωh := fun hfr ↦ by
    have hcomp : IsClosed Ωh := isClosed_iUnion_of_finite fun j ↦
      (unitDiamondTriangulation j).isCompact_closedInterior.isClosed
    exact hx₀_not_Ωh (hcomp.closure_eq ▸ hfr.1)
  refine ⟨fun h ↦ hx₀_not_Ωh (h.symm ▸ hx₀_ball), fun h ↦ hx₀_not_fr (h.symm ▸ hx₀_sphere)⟩

/-- Modal discontinuous Galerkin space representation
$\mathcal{U}_h(\mathbf{x}, t)|_{K_j} = \sum_k \psi_k(\mathbf{x}) \hat{\mathcal{U}}_k(t)$
(`\eqref{eq:basis psi}`, line 342). -/
def modalDgEval {ι : Type*} [Fintype ι] (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uHat : ℝ → ι → Fin 4 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  ∑ k : ι, ψ k x • uHat t k

theorem modalDgEval_def {ι : Type*} [Fintype ι] (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uHat : ℝ → ι → Fin 4 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    modalDgEval ψ uHat t x = ∑ k : ι, ψ k x • uHat t k := rfl

@[simp, grind =]
theorem modalDgEval_apply {ι : Type*} [Fintype ι] (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uHat : ℝ → ι → Fin 4 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (c : Fin 4) :
    modalDgEval ψ uHat t x c = ∑ k : ι, ψ k x * uHat t k c := by
  simp [modalDgEval_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Every degree-zero planar polynomial function in `Module.polyFunSubmodule _ 0` is
spatially constant. -/
theorem eq_const_of_mem_polyFunSubmodule_zero
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 0)
    (x y : EuclideanSpace ℝ (Fin 2)) : f x = f y := by
  obtain ⟨p, hp, hfp⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hf
  have hdeg : p.totalDegree = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp)
  have hC : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  rw [hfp x, hfp y, hC]
  simp

/-- Finite Volume reduction at $M = 0$ (line 347): when all basis polynomials lie in
`Module.polyFunSubmodule _ 0`, `modalDgEval` is spatially constant on each element. -/
theorem modalDgEval_degZero_eq_const {ι : Type*} [Fintype ι]
    {ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ∀ k : ι, ψ k ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 0)
    (uHat : ℝ → ι → Fin 4 → ℝ) (t : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    modalDgEval ψ uHat t x = modalDgEval ψ uHat t x₀ := by
  ext c
  simp only [modalDgEval_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eq_const_of_mem_polyFunSubmodule_zero (hψ k) x x₀]

/-- Elemental spatial DG mass matrix $M_{k,\ell} = \int_{K_j} \psi_k(\mathbf{x})
\psi_\ell(\mathbf{x})\,\mathrm{d}\mathbf{x}$ (lines 381 and 384). -/
def spatialMassMatrix {ι : Type*} (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) : Matrix ι ι ℝ :=
  Matrix.of fun k l ↦ ∫ x in K, ψ k x * ψ l x

theorem spatialMassMatrix_def {ι : Type*} (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) :
    spatialMassMatrix ψ K = Matrix.of fun k l ↦ ∫ x in K, ψ k x * ψ l x := rfl

@[simp, grind =]
theorem spatialMassMatrix_apply {ι : Type*} (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (k l : ι) :
    spatialMassMatrix ψ K k l = ∫ x in K, ψ k x * ψ l x := rfl

/-- Symmetry of the elemental spatial mass matrix `spatialMassMatrix ψ K`. -/
theorem isSymm_spatialMassMatrix {ι : Type*} (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) :
    (spatialMassMatrix ψ K).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, spatialMassMatrix_apply]
  congr 1; ext x; ring

/-- Positive definiteness (and hence invertibility of `M` in `\eqref{eq:corrector2}`) of
`spatialMassMatrix ψ K` for any linearly independent polynomial family `ψ` on a compact cell `K`
with nonempty interior. -/
theorem posDef_spatialMassMatrix {ι : Type*} [Finite ι] {M : ℕ}
    {ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ_mem : ∀ k : ι, ψ k ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) M)
    (hψ_li : LinearIndependent ℝ ψ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) :
    (spatialMassMatrix ψ K).PosDef := by
  cases nonempty_fintype ι
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_spatialMassMatrix ψ K)) fun c hc ↦ ?_
  have hcont : ∀ k : ι, Continuous (ψ k) := fun k ↦ vec2_poly_continuous_of_mem (hψ_mem k)
  have hint : ∀ k l : ι, IntegrableOn (fun x ↦ c k * ψ k x * (c l * ψ l x)) K volume :=
    fun k l ↦ (((continuous_const.mul (hcont k)).mul
      (continuous_const.mul (hcont l))).continuousOn).integrableOn_compact hK_comp
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∑ k : ι, c k * ψ k x
  have hquad : star c ⬝ᵥ spatialMassMatrix ψ K *ᵥ c = ∫ x in K, (f x) ^ 2 := by
    have hexp : (fun x ↦ (f x) ^ 2) =
        fun x ↦ ∑ k : ι, ∑ l : ι, c k * ψ k x * (c l * ψ l x) := by
      ext x; simp only [f, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    have hint_k : ∀ k : ι,
        IntegrableOn (fun x ↦ ∑ l : ι, c k * ψ k x * (c l * ψ l x)) K volume :=
      fun k ↦ by change Integrable _ _; exact integrable_finsetSum Finset.univ fun l _ ↦ hint k l
    rw [hexp, integral_finsetSum _ fun k _ ↦ hint_k k]
    simp only [star_trivial, dotProduct, mulVec, spatialMassMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint k l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : (fun x ↦ c k * ψ k x * (c l * ψ l x)) =
        fun x ↦ (c k * c l) * (ψ k x * ψ l x) := by
      ext x; ring
    rw [hmul, integral_const_mul]; ring
  rw [hquad]
  have hf_mem : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) M := by
    have hsum : f = ∑ k : ι, c k • ψ k := by
      ext x; simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (c k) (hψ_mem k)
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hc
    ext k
    exact Fintype.linearIndependent_iff.mp hψ_li c
      (by ext x; simpa [f] using congrFun hf0 x) k
  obtain ⟨x₀, hx₀_int, hx₀_ne⟩ := show ∃ x₀ ∈ interior K, f x₀ ≠ 0 by
    by_contra hall
    push Not at hall
    exact hf_ne (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rwa [interior_interior]) hf_mem hall)
  have hf_cont : Continuous f := vec2_poly_continuous_of_mem hf_mem
  let U : Set (EuclideanSpace ℝ (Fin 2)) := interior K ∩ {x | (f x₀) ^ 2 / 2 < (f x) ^ 2}
  have hU_open : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const (hf_cont.pow 2))
  have hU_sub : U ⊆ K := Set.inter_subset_left.trans interior_subset
  have hK_fin : (volume : Measure (EuclideanSpace ℝ (Fin 2))) K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hU_fin : (volume : Measure (EuclideanSpace ℝ (Fin 2))) U ≠ ⊤ :=
    ne_top_of_le_ne_top hK_fin (measure_mono hU_sub)
  have hU_real_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real U :=
    ENNReal.toReal_pos (hU_open.measure_pos volume
      ⟨x₀, hx₀_int, half_lt_self (sq_pos_of_ne_zero hx₀_ne)⟩).ne' hU_fin
  have hint_sq : IntegrableOn (fun x ↦ (f x) ^ 2) K volume :=
    (hf_cont.pow 2).continuousOn.integrableOn_compact hK_comp
  have h1 : ((f x₀) ^ 2 / 2) * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real U ≤
      ∫ x in U, (f x) ^ 2 := by
    rw [show ((f x₀) ^ 2 / 2) * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real U =
        ∫ _ in U, (f x₀) ^ 2 / 2 by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const hU_fin) (hint_sq.mono_set hU_sub)
      hU_open.measurableSet fun x hx ↦ le_of_lt hx.2
  have h2 : ∫ x in U, (f x) ^ 2 ≤ ∫ x in K, (f x) ^ 2 :=
    setIntegral_mono_set hint_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hU_sub.eventuallySubset
  exact lt_of_lt_of_le (mul_pos (half_pos (sq_pos_of_ne_zero hx₀_ne)) hU_real_pos) (h1.trans h2)

end SimplicialDomain

/-! ### 2. Semi-Discrete DG Weak Formulation (`\eqref{eq:DGweak semidiscrete 2}`) -/

section SemiDiscreteDG

/-- Affine edge point $\gamma_e(s)$ for $s \in [0, 1]$ on edge `e : Fin 3` of triangle `S`
(`0`: $p_2 \to p_0$, `1`: $p_0 \to p_1$, `2`: $p_2 \to p_1$). -/
def triEdgePoint (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (e : Fin 3) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  match e with
  | 0 => (1 - s) • S.points 2 + s • S.points 0
  | 1 => (1 - s) • S.points 0 + s • S.points 1
  | 2 => (1 - s) • S.points 2 + s • S.points 1

/-- Raw (unnormalized) outward normal vector on edge `e : Fin 3` of triangle `S`. -/
def triOutwardNormalRaw (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (e : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  let v₁ := S.points 0 - S.points 2
  let v₂ := S.points 1 - S.points 2
  let sgn : ℝ := if 0 < triDet S then 1 else -1
  match e with
  | 0 => sgn • rot90CW v₁
  | 1 => sgn • rot90CW (v₂ - v₁)
  | 2 => sgn • (-rot90CW v₂)

/-- Euclidean length of edge `e : Fin 3` of triangle `S`. -/
def triEdgeLength (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (e : Fin 3) : ℝ :=
  match e with
  | 0 => ‖S.points 0 - S.points 2‖
  | 1 => ‖S.points 1 - S.points 0‖
  | 2 => ‖S.points 1 - S.points 2‖

/-- Outward unit normal vector on edge `e : Fin 3` of a nondegenerate triangle `S`. -/
def triOutwardNormal (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (e : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  (triEdgeLength S e)⁻¹ • triOutwardNormalRaw S e

/-- Every edge of a nondegenerate triangle has strictly positive Euclidean length. -/
theorem triEdgeLength_pos (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (e : Fin 3) :
    0 < triEdgeLength S e := by
  have hinj := S.independent.injective
  fin_cases e
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne (by decide : (0 : Fin 3) ≠ 2)))
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne (by decide : (1 : Fin 3) ≠ 0)))
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne (by decide : (1 : Fin 3) ≠ 2)))

private lemma norm_triOutwardNormalRaw
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (e : Fin 3) :
    ‖triOutwardNormalRaw S e‖ = triEdgeLength S e := by
  have hsgn : |if 0 < triDet S then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
  have hrot : ∀ w : EuclideanSpace ℝ (Fin 2), ‖rot90CW w‖ = ‖w‖ := norm_rot90CW
  fin_cases e
  · simp only [triOutwardNormalRaw, norm_smul, Real.norm_eq_abs, hsgn, one_mul, hrot, triEdgeLength]
  · simp only [triOutwardNormalRaw, norm_smul, Real.norm_eq_abs, hsgn, one_mul, hrot, triEdgeLength]
    have hsub :
        (S.points 1 - S.points 2) - (S.points 0 - S.points 2) = S.points 1 - S.points 0 := by
      abel
    rw [hsub]
  · simp only [triOutwardNormalRaw, norm_smul, Real.norm_eq_abs, hsgn, one_mul, norm_neg, hrot,
      triEdgeLength]

/-- Every edge normal `triOutwardNormal S e` has unit norm. -/
theorem norm_triOutwardNormal (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (e : Fin 3) :
    ‖triOutwardNormal S e‖ = 1 := by
  rw [triOutwardNormal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (triEdgeLength_pos S e).le),
    norm_triOutwardNormalRaw, inv_mul_cancel₀ (triEdgeLength_pos S e).ne']

private lemma triEdgePoint_continuous (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (e : Fin 3) : Continuous (triEdgePoint S e) := by
  match e with
  | ⟨0, _⟩ => change Continuous fun s ↦ (1 - s) • S.points 2 + s • S.points 0; fun_prop
  | ⟨1, _⟩ => change Continuous fun s ↦ (1 - s) • S.points 0 + s • S.points 1; fun_prop
  | ⟨2, _⟩ => change Continuous fun s ↦ (1 - s) • S.points 2 + s • S.points 1; fun_prop

private lemma triEdgePoint_mem_closedInterior (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (e : Fin 3) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    triEdgePoint S e s ∈ S.closedInterior := by
  rw [← S.convexHull_eq_closedInterior]
  have hp0 := subset_convexHull ℝ (Set.range S.points) (Set.mem_range_self 0)
  have hp1 := subset_convexHull ℝ (Set.range S.points) (Set.mem_range_self 1)
  have hp2 := subset_convexHull ℝ (Set.range S.points) (Set.mem_range_self 2)
  have hconv := convex_convexHull ℝ (Set.range S.points)
  fin_cases e
  · exact hconv.segment_subset hp2 hp0
      ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, rfl⟩
  · exact hconv.segment_subset hp0 hp1
      ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, rfl⟩
  · exact hconv.segment_subset hp2 hp1
      ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, rfl⟩

private lemma setIntegral_fullSimplex_one_eq_intervalIntegral (g : ℝ → ℝ) :
    ∫ y in TauCeti.fullSimplex 1, g (y 0) = ∫ s in (0 : ℝ)..1, g s := by
  have hpre : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (0 : ℝ) 1 =
      TauCeti.fullSimplex 1 := by
    ext y
    simp only [Set.mem_preimage, PiLp.proj_apply, Set.mem_Icc, TauCeti.mem_fullSimplex_iff,
      Fin.forall_fin_one, Fin.sum_univ_one]
  rw [← hpre, TauCeti.setIntegral_comp_euclideanSpace_proj_preimage,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Exact Gauss–Green divergence theorem on an arbitrary nondegenerate triangle `S`: for any $C^1$
vector field `(F₀, F₁)` on an open neighborhood `Ω` of `S.closedInterior`,
$\int_S (\partial_x F_0 + \partial_y F_1) = \sum_{e=0}^2 |e| \int_0^1 (n_{e,0} F_0 + n_{e,1} F_1)$.
-/
theorem triangle_divergence_eq_boundary (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hS : S.closedInterior ⊆ Ω)
    {F₀ F₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF₀ : ContDiffOn ℝ 1 F₀ Ω) (hF₁ : ContDiffOn ℝ 1 F₁ Ω) :
    ∫ x in S.closedInterior,
        fderiv ℝ F₀ x (EuclideanSpace.single 0 1) +
          fderiv ℝ F₁ x (EuclideanSpace.single 1 1) =
      ∑ e : Fin 3, triEdgeLength S e *
        ∫ s in (0 : ℝ)..1,
          triOutwardNormal S e 0 * F₀ (triEdgePoint S e s) +
            triOutwardNormal S e 1 * F₁ (triEdgePoint S e s) := by
  let A := simplexChart S
  let Ac : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    A.toContinuousAffineEquiv.toContinuousAffineMap
  have hAc : ∀ x, Ac x = A x := fun _ ↦ rfl
  let v₁ : EuclideanSpace ℝ (Fin 2) := S.points 0 - S.points 2
  let v₂ : EuclideanSpace ℝ (Fin 2) := S.points 1 - S.points 2
  let D : ℝ := triDet S
  have hD_ne : D ≠ 0 := triDet_ne_zero S
  let sgn : ℝ := if 0 < D then 1 else -1
  have hsgn_mul : sgn * D = |D| := by
    dsimp only [sgn]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_nonpos (not_lt.mp h)]
  have hmap : Set.MapsTo Ac (TauCeti.fullSimplex 2) Ω := fun x hx ↦
    hS (simplexChart_image_fullSimplex S ▸ Set.mem_image_of_mem A hx)
  have hA_diff : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt Ac Ac.contLinear x := fun x ↦
    Ac.hasFDerivAt
  have hAc_e0 : Ac.contLinear (EuclideanSpace.single 0 1) = v₁ := by
    have h0 := A.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ))
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h0
    change A.linear (EuclideanSpace.single 0 1) = v₁
    have hsub : A.linear (EuclideanSpace.single 0 1) =
        A (EuclideanSpace.single 0 1) - A 0 := by rw [h0]; abel
    rw [hsub, simplexChart_apply, simplexChart_apply]
    simp [v₁]
  have hAc_e1 : Ac.contLinear (EuclideanSpace.single 1 1) = v₂ := by
    have h1 := A.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 (1 : ℝ))
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h1
    change A.linear (EuclideanSpace.single 1 1) = v₂
    have hsub : A.linear (EuclideanSpace.single 1 1) =
        A (EuclideanSpace.single 1 1) - A 0 := by rw [h1]; abel
    rw [hsub, simplexChart_apply, simplexChart_apply]
    simp [v₂]
  let G₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ v₂ 1 * F₀ (Ac u) - v₂ 0 * F₁ (Ac u)
  let G₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ -v₁ 1 * F₀ (Ac u) + v₁ 0 * F₁ (Ac u)
  have hA_cd : ContDiffOn ℝ 1 (Ac : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (TauCeti.fullSimplex 2) := Ac.contDiff.contDiffOn
  have hF₀A : ContDiffOn ℝ 1 (F₀ ∘ Ac) (TauCeti.fullSimplex 2) := hF₀.comp hA_cd hmap
  have hF₁A : ContDiffOn ℝ 1 (F₁ ∘ Ac) (TauCeti.fullSimplex 2) := hF₁.comp hA_cd hmap
  have hG₀ : ContDiffOn ℝ 1 G₀ (TauCeti.fullSimplex 2) :=
    (contDiffOn_const.mul hF₀A).sub (contDiffOn_const.mul hF₁A)
  have hG₁ : ContDiffOn ℝ 1 G₁ (TauCeti.fullSimplex 2) :=
    (contDiffOn_const.mul hF₀A).add (contDiffOn_const.mul hF₁A)
  have hG₀_deriv : ∀ u ∈ TauCeti.fullSimplex 2,
      fderivWithin ℝ G₀ (TauCeti.fullSimplex 2) u (EuclideanSpace.single 0 1) =
        v₂ 1 * fderiv ℝ F₀ (Ac u) v₁ - v₂ 0 * fderiv ℝ F₁ (Ac u) v₁ := fun u hu ↦ by
    have huΩ : Ac u ∈ Ω := hmap hu
    have d0 : HasFDerivAt (fun z ↦ F₀ (Ac z)) ((fderiv ℝ F₀ (Ac u)).comp Ac.contLinear) u :=
      ((hF₀ (Ac u) huΩ).contDiffAt (hΩ.mem_nhds huΩ)).differentiableAt one_ne_zero
        |>.hasFDerivAt.comp u (hA_diff u)
    have d1 : HasFDerivAt (fun z ↦ F₁ (Ac z)) ((fderiv ℝ F₁ (Ac u)).comp Ac.contLinear) u :=
      ((hF₁ (Ac u) huΩ).contDiffAt (hΩ.mem_nhds huΩ)).differentiableAt one_ne_zero
        |>.hasFDerivAt.comp u (hA_diff u)
    have dG : HasFDerivAt G₀
        (v₂ 1 • ((fderiv ℝ F₀ (Ac u)).comp Ac.contLinear) -
          v₂ 0 • ((fderiv ℝ F₁ (Ac u)).comp Ac.contLinear)) u :=
      (d0.const_mul (v₂ 1)).sub (d1.const_mul (v₂ 0))
    rw [dG.differentiableAt.fderivWithin (TauCeti.uniqueDiffOn_fullSimplex 2 u hu), dG.fderiv]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hAc_e0]
  have hG₁_deriv : ∀ u ∈ TauCeti.fullSimplex 2,
      fderivWithin ℝ G₁ (TauCeti.fullSimplex 2) u (EuclideanSpace.single 1 1) =
        -v₁ 1 * fderiv ℝ F₀ (Ac u) v₂ + v₁ 0 * fderiv ℝ F₁ (Ac u) v₂ := fun u hu ↦ by
    have huΩ : Ac u ∈ Ω := hmap hu
    have d0 : HasFDerivAt (fun z ↦ F₀ (Ac z)) ((fderiv ℝ F₀ (Ac u)).comp Ac.contLinear) u :=
      ((hF₀ (Ac u) huΩ).contDiffAt (hΩ.mem_nhds huΩ)).differentiableAt one_ne_zero
        |>.hasFDerivAt.comp u (hA_diff u)
    have d1 : HasFDerivAt (fun z ↦ F₁ (Ac z)) ((fderiv ℝ F₁ (Ac u)).comp Ac.contLinear) u :=
      ((hF₁ (Ac u) huΩ).contDiffAt (hΩ.mem_nhds huΩ)).differentiableAt one_ne_zero
        |>.hasFDerivAt.comp u (hA_diff u)
    have dG : HasFDerivAt G₁
        ((-v₁ 1) • ((fderiv ℝ F₀ (Ac u)).comp Ac.contLinear) +
          v₁ 0 • ((fderiv ℝ F₁ (Ac u)).comp Ac.contLinear)) u :=
      (d0.const_mul (-v₁ 1)).add (d1.const_mul (v₁ 0))
    rw [dG.differentiableAt.fderivWithin (TauCeti.uniqueDiffOn_fullSimplex 2 u hu), dG.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hAc_e1]
  have hpiola : ∀ u ∈ TauCeti.fullSimplex 2,
      D * (fderiv ℝ F₀ (Ac u) (EuclideanSpace.single 0 1) +
        fderiv ℝ F₁ (Ac u) (EuclideanSpace.single 1 1)) =
      fderivWithin ℝ G₀ (TauCeti.fullSimplex 2) u (EuclideanSpace.single 0 1) +
        fderivWithin ℝ G₁ (TauCeti.fullSimplex 2) u (EuclideanSpace.single 1 1) := by
    intro u hu
    rw [hG₀_deriv u hu, hG₁_deriv u hu]
    have hdec : ∀ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin 2)),
        L w = w 0 * L (EuclideanSpace.single 0 1) + w 1 * L (EuclideanSpace.single 1 1) := by
      intro L w
      have hw : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) +
          w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hdec _ v₁, hdec _ v₂, hdec _ v₁, hdec _ v₂]
    simp only [D, triDet, v₁, v₂, PiLp.sub_apply]
    ring
  have harea : ∫ x in S.closedInterior,
        fderiv ℝ F₀ x (EuclideanSpace.single 0 1) +
          fderiv ℝ F₁ x (EuclideanSpace.single 1 1) =
      |D| * ∫ u in TauCeti.fullSimplex 2,
        fderiv ℝ F₀ (Ac u) (EuclideanSpace.single 0 1) +
          fderiv ℝ F₁ (Ac u) (EuclideanSpace.single 1 1) := by
    rw [← simplexChart_image_fullSimplex S]
    have hdet : Ac.contLinear.det = D := det_simplexChart S
    change ∫ x in Ac '' TauCeti.fullSimplex 2, _ = _
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (TauCeti.isClosed_fullSimplex 2).measurableSet
      (fun u _ ↦ (hA_diff u).hasFDerivWithinAt) A.injective.injOn]
    simp_rw [hdet, smul_eq_mul, integral_const_mul]
  have hint_g0 : IntegrableOn
      (fun u ↦ fderivWithin ℝ G₀ (TauCeti.fullSimplex 2) u (EuclideanSpace.single 0 1))
      (TauCeti.fullSimplex 2) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).continuous.comp_continuousOn
      (hG₀.continuousOn_fderivWithin (TauCeti.uniqueDiffOn_fullSimplex 2) le_rfl))
      |>.integrableOn_compact (TauCeti.isCompact_fullSimplex 2)
  have hint_g1 : IntegrableOn
      (fun u ↦ fderivWithin ℝ G₁ (TauCeti.fullSimplex 2) u (EuclideanSpace.single 1 1))
      (TauCeti.fullSimplex 2) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).continuous.comp_continuousOn
      (hG₁.continuousOn_fderivWithin (TauCeti.uniqueDiffOn_fullSimplex 2) le_rfl))
      |>.integrableOn_compact (TauCeti.isCompact_fullSimplex 2)
  have hsum_ref : D * ∫ u in TauCeti.fullSimplex 2,
        fderiv ℝ F₀ (Ac u) (EuclideanSpace.single 0 1) +
          fderiv ℝ F₁ (Ac u) (EuclideanSpace.single 1 1) =
      (∫ u in TauCeti.fullSimplex 2,
          fderivWithin ℝ G₀ (TauCeti.fullSimplex 2) u (EuclideanSpace.single 0 1)) +
        ∫ u in TauCeti.fullSimplex 2,
          fderivWithin ℝ G₁ (TauCeti.fullSimplex 2) u (EuclideanSpace.single 1 1) := by
    rw [← integral_const_mul, ← integral_add hint_g0 hint_g1]
    exact setIntegral_congr_fun (TauCeti.isClosed_fullSimplex 2).measurableSet hpiola
  have hibp0 := hG₀.integral_fderivWithin_fullSimplex 0
  have hibp1 := hG₁.integral_fderivWithin_fullSimplex 1
  have hsub0 : ∀ y : EuclideanSpace ℝ (Fin 1),
      (G₀ (WithLp.toLp 2 (Fin.insertNth 0 (1 - ∑ k, y k) y.ofLp)) -
        G₀ (WithLp.toLp 2 (Fin.insertNth 0 0 y.ofLp))) =
      (G₀ (WithLp.toLp 2 (Fin.insertNth 0 (1 - y 0) ![y 0])) -
        G₀ (WithLp.toLp 2 (Fin.insertNth 0 0 ![y 0]))) := fun y ↦ by
    have hy : y.ofLp = ![y 0] := by ext k; fin_cases k; rfl
    have hsum : ∑ k : Fin 1, y k = y 0 := Fin.sum_univ_one _
    conv_lhs => rw [hsum, hy]
    simp only [Matrix.cons_val_zero]
  have hsub1 : ∀ y : EuclideanSpace ℝ (Fin 1),
      (G₁ (WithLp.toLp 2 (Fin.insertNth 1 (1 - ∑ k, y k) y.ofLp)) -
        G₁ (WithLp.toLp 2 (Fin.insertNth 1 0 y.ofLp))) =
      (G₁ (WithLp.toLp 2 (Fin.insertNth 1 (1 - y 0) ![y 0])) -
        G₁ (WithLp.toLp 2 (Fin.insertNth 1 0 ![y 0]))) := fun y ↦ by
    have hy : y.ofLp = ![y 0] := by ext k; fin_cases k; rfl
    have hsum : ∑ k : Fin 1, y k = y 0 := Fin.sum_univ_one _
    conv_lhs => rw [hsum, hy]
    simp only [Matrix.cons_val_zero]
  simp_rw [hsub0] at hibp0
  simp_rw [hsub1] at hibp1
  rw [setIntegral_fullSimplex_one_eq_intervalIntegral (fun s ↦
      G₀ (WithLp.toLp 2 (Fin.insertNth 0 (1 - s) ![s])) -
        G₀ (WithLp.toLp 2 (Fin.insertNth 0 0 ![s])))] at hibp0
  rw [setIntegral_fullSimplex_one_eq_intervalIntegral (fun s ↦
      G₁ (WithLp.toLp 2 (Fin.insertNth 1 (1 - s) ![s])) -
        G₁ (WithLp.toLp 2 (Fin.insertNth 1 0 ![s])))] at hibp1
  have hG0_top : ∀ s, Ac (WithLp.toLp 2 (Fin.insertNth 0 (1 - s) ![s])) = triEdgePoint S 1 s := by
    intro s
    have hi : Fin.insertNth (0 : Fin 2) (1 - s) ![s] = ![1 - s, s] := by
      ext i; fin_cases i <;> rfl
    rw [hi, hAc, simplexChart_apply, triEdgePoint, vec2_eq_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    constructor <;> ring
  have hG0_bot : ∀ s, Ac (WithLp.toLp 2 (Fin.insertNth 0 0 ![s])) = triEdgePoint S 2 s := by
    intro s
    have hi : Fin.insertNth (0 : Fin 2) (0 : ℝ) ![s] = ![0, s] := by
      ext i; fin_cases i <;> rfl
    rw [hi, hAc, simplexChart_apply, triEdgePoint, vec2_eq_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    constructor <;> ring
  have hG1_bot : ∀ s, Ac (WithLp.toLp 2 (Fin.insertNth 1 0 ![s])) = triEdgePoint S 0 s := by
    intro s
    have hi : Fin.insertNth (1 : Fin 2) (0 : ℝ) ![s] = ![s, 0] := by
      ext i; fin_cases i <;> rfl
    rw [hi, hAc, simplexChart_apply, triEdgePoint, vec2_eq_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    constructor <;> ring
  have hG1_top : ∀ s, Ac (WithLp.toLp 2 (Fin.insertNth 1 (1 - s) ![s])) =
      triEdgePoint S 1 (1 - s) := by
    intro s
    have hi : Fin.insertNth (1 : Fin 2) (1 - s) ![s] = ![s, 1 - s] := by
      ext i; fin_cases i <;> rfl
    rw [hi, hAc, simplexChart_apply, triEdgePoint, vec2_eq_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    constructor <;> ring
  have hint_edge : ∀ (e : Fin 3) (c₀ c₁ : ℝ),
      IntervalIntegrable
        (fun s : ℝ ↦ c₀ * F₀ (triEdgePoint S e s) + c₁ * F₁ (triEdgePoint S e s))
        volume 0 1 := fun e c₀ c₁ ↦ by
    have hmap_e : Set.MapsTo (triEdgePoint S e) (Set.Icc (0 : ℝ) 1) Ω := fun s hs ↦
      hS (triEdgePoint_mem_closedInterior S e hs)
    have hcont : ContinuousOn
        (fun s : ℝ ↦ c₀ * F₀ (triEdgePoint S e s) + c₁ * F₁ (triEdgePoint S e s))
        (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_const.mul (hF₀.continuousOn.comp
        (triEdgePoint_continuous S e).continuousOn hmap_e)).add
        (continuousOn_const.mul (hF₁.continuousOn.comp
          (triEdgePoint_continuous S e).continuousOn hmap_e))
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have h0_top : (fun s ↦ G₀ (WithLp.toLp 2 (Fin.insertNth 0 (1 - s) ![s]))) =
      fun s ↦ v₂ 1 * F₀ (triEdgePoint S 1 s) - v₂ 0 * F₁ (triEdgePoint S 1 s) := funext fun s ↦ by
    simp only [G₀, hG0_top s]
  have h0_bot : (fun s ↦ G₀ (WithLp.toLp 2 (Fin.insertNth 0 0 ![s]))) =
      fun s ↦ v₂ 1 * F₀ (triEdgePoint S 2 s) - v₂ 0 * F₁ (triEdgePoint S 2 s) := funext fun s ↦ by
    simp only [G₀, hG0_bot s]
  have h1_top : (fun s ↦ G₁ (WithLp.toLp 2 (Fin.insertNth 1 (1 - s) ![s]))) =
      fun s ↦ (-v₁ 1) * F₀ (triEdgePoint S 1 (1 - s)) + v₁ 0 * F₁ (triEdgePoint S 1 (1 - s)) :=
    funext fun s ↦ by simp only [G₁, hG1_top s]
  have h1_bot : (fun s ↦ G₁ (WithLp.toLp 2 (Fin.insertNth 1 0 ![s]))) =
      fun s ↦ (-v₁ 1) * F₀ (triEdgePoint S 0 s) + v₁ 0 * F₁ (triEdgePoint S 0 s) :=
    funext fun s ↦ by simp only [G₁, hG1_bot s]
  have hi0_top : IntervalIntegrable
      (fun s ↦ G₀ (WithLp.toLp 2 (Fin.insertNth 0 (1 - s) ![s]))) volume 0 1 := by
    rw [h0_top]; simpa only [sub_eq_add_neg, neg_mul] using hint_edge 1 (v₂ 1) (-v₂ 0)
  have hi0_bot : IntervalIntegrable
      (fun s ↦ G₀ (WithLp.toLp 2 (Fin.insertNth 0 0 ![s]))) volume 0 1 := by
    rw [h0_bot]; simpa only [sub_eq_add_neg, neg_mul] using hint_edge 2 (v₂ 1) (-v₂ 0)
  have hi1_top : IntervalIntegrable
      (fun s ↦ G₁ (WithLp.toLp 2 (Fin.insertNth 1 (1 - s) ![s]))) volume 0 1 := by
    rw [h1_top]
    have hmap_e : Set.MapsTo (fun s : ℝ ↦ triEdgePoint S 1 (1 - s)) (Set.Icc (0 : ℝ) 1) Ω :=
      fun s hs ↦ hS (triEdgePoint_mem_closedInterior S 1 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have hcont : ContinuousOn
        (fun s : ℝ ↦ (-v₁ 1) * F₀ (triEdgePoint S 1 (1 - s)) +
          v₁ 0 * F₁ (triEdgePoint S 1 (1 - s)))
        (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_const.mul (hF₀.continuousOn.comp
        ((triEdgePoint_continuous S 1).comp (continuous_const.sub continuous_id)).continuousOn
        hmap_e)).add
        (continuousOn_const.mul (hF₁.continuousOn.comp
          ((triEdgePoint_continuous S 1).comp (continuous_const.sub continuous_id)).continuousOn
          hmap_e))
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hi1_bot : IntervalIntegrable
      (fun s ↦ G₁ (WithLp.toLp 2 (Fin.insertNth 1 0 ![s]))) volume 0 1 := by
    rw [h1_bot]; exact hint_edge 0 (-v₁ 1) (v₁ 0)
  rw [intervalIntegral.integral_sub hi0_top hi0_bot, h0_top, h0_bot] at hibp0
  rw [intervalIntegral.integral_sub hi1_top hi1_bot, h1_top, h1_bot] at hibp1
  have hflip := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ (-v₁ 1) * F₀ (triEdgePoint S 1 t) + v₁ 0 * F₁ (triEdgePoint S 1 t))
    (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  norm_num at hflip
  simp_rw [neg_mul] at hflip hibp1
  rw [hflip] at hibp1
  simp_rw [← neg_mul] at hibp1
  have hibp_sum :
      D * ∫ u in TauCeti.fullSimplex 2,
          fderiv ℝ F₀ (Ac u) (EuclideanSpace.single 0 1) +
            fderiv ℝ F₁ (Ac u) (EuclideanSpace.single 1 1) =
        (∫ s in (0 : ℝ)..1,
            v₁ 1 * F₀ (triEdgePoint S 0 s) + (-v₁ 0) * F₁ (triEdgePoint S 0 s)) +
          (∫ s in (0 : ℝ)..1,
            (v₂ 1 - v₁ 1) * F₀ (triEdgePoint S 1 s) +
              (-(v₂ 0 - v₁ 0)) * F₁ (triEdgePoint S 1 s)) +
          (∫ s in (0 : ℝ)..1,
            (-v₂ 1) * F₀ (triEdgePoint S 2 s) + v₂ 0 * F₁ (triEdgePoint S 2 s)) := by
    rw [hsum_ref, hibp0, hibp1]
    have he0 : -(∫ s in (0 : ℝ)..1, (-v₁ 1) * F₀ (triEdgePoint S 0 s) +
        v₁ 0 * F₁ (triEdgePoint S 0 s)) =
        ∫ s in (0 : ℝ)..1,
          v₁ 1 * F₀ (triEdgePoint S 0 s) + (-v₁ 0) * F₁ (triEdgePoint S 0 s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have he2 : -(∫ s in (0 : ℝ)..1, v₂ 1 * F₀ (triEdgePoint S 2 s) -
        v₂ 0 * F₁ (triEdgePoint S 2 s)) =
        ∫ s in (0 : ℝ)..1,
          (-v₂ 1) * F₀ (triEdgePoint S 2 s) + v₂ 0 * F₁ (triEdgePoint S 2 s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have he1 : (∫ s in (0 : ℝ)..1, v₂ 1 * F₀ (triEdgePoint S 1 s) -
        v₂ 0 * F₁ (triEdgePoint S 1 s)) +
        (∫ s in (0 : ℝ)..1, (-v₁ 1) * F₀ (triEdgePoint S 1 s) +
          v₁ 0 * F₁ (triEdgePoint S 1 s)) =
        ∫ s in (0 : ℝ)..1,
          (v₂ 1 - v₁ 1) * F₀ (triEdgePoint S 1 s) +
            (-(v₂ 0 - v₁ 0)) * F₁ (triEdgePoint S 1 s) := by
      have ha : IntervalIntegrable
          (fun s ↦ v₂ 1 * F₀ (triEdgePoint S 1 s) - v₂ 0 * F₁ (triEdgePoint S 1 s)) volume 0 1 := by
        simpa only [sub_eq_add_neg, neg_mul] using hint_edge 1 (v₂ 1) (-v₂ 0)
      have hb : IntervalIntegrable
          (fun s ↦ (-v₁ 1) * F₀ (triEdgePoint S 1 s) + v₁ 0 * F₁ (triEdgePoint S 1 s))
          volume 0 1 := hint_edge 1 (-v₁ 1) (v₁ 0)
      rw [← intervalIntegral.integral_add ha hb]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    linarith
  have hmul_sgn := congrArg (sgn * ·) hibp_sum
  rw [← mul_assoc, hsgn_mul, ← harea] at hmul_sgn
  rw [hmul_sgn, Fin.sum_univ_three, mul_add, mul_add]
  have hedge_eq : ∀ e : Fin 3,
      triEdgeLength S e * ∫ s in (0 : ℝ)..1,
          triOutwardNormal S e 0 * F₀ (triEdgePoint S e s) +
            triOutwardNormal S e 1 * F₁ (triEdgePoint S e s) =
        ∫ s in (0 : ℝ)..1,
          triOutwardNormalRaw S e 0 * F₀ (triEdgePoint S e s) +
            triOutwardNormalRaw S e 1 * F₁ (triEdgePoint S e s) := fun e ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hlen : triEdgeLength S e ≠ 0 := (triEdgeLength_pos S e).ne'
    simp only [triOutwardNormal, PiLp.smul_apply, smul_eq_mul]
    field_simp [hlen]
  rw [hedge_eq 0, hedge_eq 1, hedge_eq 2]
  have hraw0 : sgn * ∫ s in (0 : ℝ)..1,
        v₁ 1 * F₀ (triEdgePoint S 0 s) + (-v₁ 0) * F₁ (triEdgePoint S 0 s) =
      ∫ s in (0 : ℝ)..1,
        triOutwardNormalRaw S 0 0 * F₀ (triEdgePoint S 0 s) +
          triOutwardNormalRaw S 0 1 * F₁ (triEdgePoint S 0 s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [triOutwardNormalRaw, v₁, sgn, D]
      split_ifs
      · simp
      · simp; ring
  have hraw1 : sgn * ∫ s in (0 : ℝ)..1,
        (v₂ 1 - v₁ 1) * F₀ (triEdgePoint S 1 s) +
          (-(v₂ 0 - v₁ 0)) * F₁ (triEdgePoint S 1 s) =
      ∫ s in (0 : ℝ)..1,
        triOutwardNormalRaw S 1 0 * F₀ (triEdgePoint S 1 s) +
          triOutwardNormalRaw S 1 1 * F₁ (triEdgePoint S 1 s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [triOutwardNormalRaw, v₁, v₂, sgn, D]
      split_ifs
      · simp
      · simp; ring
  have hraw2 : sgn * ∫ s in (0 : ℝ)..1,
        (-v₂ 1) * F₀ (triEdgePoint S 2 s) + v₂ 0 * F₁ (triEdgePoint S 2 s) =
      ∫ s in (0 : ℝ)..1,
        triOutwardNormalRaw S 2 0 * F₀ (triEdgePoint S 2 s) +
          triOutwardNormalRaw S 2 1 * F₁ (triEdgePoint S 2 s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [triOutwardNormalRaw, v₂, sgn, D]
      split_ifs
      · simp
      · simp; ring
  rw [hraw0, hraw1, hraw2]

/-- Boundary Rusanov flux integral $\int_{\partial K_j} \psi \, \hat{\mathcal{F}}(U^-, U^+) \cdot
\mathbf{n}\,\mathrm{d}S$ summed over the three edges of triangle `S` (`\eqref{eq:DGweak
semidiscrete 2}`). -/
def dgBoundaryFluxIntegral (γ : ℝ) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (uMinus uPlus : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  fun c ↦ ∑ e : Fin 3, triEdgeLength S e * ∫ s in (0 : ℝ)..1,
    ψ (triEdgePoint S e s) *
      eulerRusanovFlux γ (uMinus (triEdgePoint S e s)) (uPlus (triEdgePoint S e s))
        (triOutwardNormal S e) c

/-- Elemental volume flux pairing
$\int_{K_j} \nabla \psi \cdot \mathcal{F}(U)\,\mathrm{d}\mathbf{x}$
(`\eqref{eq:DGweak semidiscrete 2}`). -/
def dgVolumeFluxIntegral (γ : ℝ) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun c ↦ ∫ x in S.closedInterior,
    fderiv ℝ ψ x (EuclideanSpace.single 0 1) * eulerFluxX γ (U x) c +
      fderiv ℝ ψ x (EuclideanSpace.single 1 1) * eulerFluxY γ (U x) c

/-- Semi-discrete DG spatial+source residual
$R_{\mathrm{DG}}(\psi; U^-, U^+, \mathcal{S}) = \int_{\partial K_j} \psi \hat{\mathcal{F}} \cdot
\mathbf{n} - \int_{K_j} \nabla\psi \cdot \mathcal{F}(U^-) - \int_{K_j} \psi \mathcal{S}$
(`\eqref{eq:DGweak semidiscrete 2}` and `\eqref{eq:corrector2}`). -/
def dgSemiDiscreteResidual (γ : ℝ) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (uMinus uPlus src : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun c ↦ dgBoundaryFluxIntegral γ S ψ uMinus uPlus c - dgVolumeFluxIntegral γ S ψ uMinus c -
    ∫ x in S.closedInterior, ψ x * src x c

theorem dgBoundaryFluxIntegral_def (γ : ℝ) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (uMinus uPlus : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) :
    dgBoundaryFluxIntegral γ S ψ uMinus uPlus =
      fun c ↦ ∑ e : Fin 3, triEdgeLength S e * ∫ s in (0 : ℝ)..1,
        ψ (triEdgePoint S e s) *
          eulerRusanovFlux γ (uMinus (triEdgePoint S e s)) (uPlus (triEdgePoint S e s))
            (triOutwardNormal S e) c := rfl

theorem dgVolumeFluxIntegral_def (γ : ℝ) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) :
    dgVolumeFluxIntegral γ S ψ U =
      fun c ↦ ∫ x in S.closedInterior,
        fderiv ℝ ψ x (EuclideanSpace.single 0 1) * eulerFluxX γ (U x) c +
          fderiv ℝ ψ x (EuclideanSpace.single 1 1) * eulerFluxY γ (U x) c := rfl

theorem dgSemiDiscreteResidual_def (γ : ℝ) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (uMinus uPlus src : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) :
    dgSemiDiscreteResidual γ S ψ uMinus uPlus src =
      fun c ↦ dgBoundaryFluxIntegral γ S ψ uMinus uPlus c -
        dgVolumeFluxIntegral γ S ψ uMinus c -
        ∫ x in S.closedInterior, ψ x * src x c := rfl

private lemma contDiffOn_eulerFlux_comp {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    (hU : ContDiffOn ℝ 1 U Ω) (hρ : ∀ x ∈ Ω, U x 0 ≠ 0) :
    (∀ c : Fin 4, ContDiffOn ℝ 1 (fun x ↦ eulerFluxX γ (U x) c) Ω) ∧
    (∀ c : Fin 4, ContDiffOn ℝ 1 (fun x ↦ eulerFluxY γ (U x) c) Ω) := by
  have hcomp : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun x ↦ U x i) Ω := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.comp_contDiffOn hU
  have h0 := hcomp 0
  have h1 := hcomp 1
  have h2 := hcomp 2
  have h3 := hcomp 3
  have hdiv : ∀ (f g : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiffOn ℝ 1 f Ω → ContDiffOn ℝ 1 g Ω → (∀ x ∈ Ω, g x ≠ 0) →
      ContDiffOn ℝ 1 (fun x ↦ f x / g x) Ω := fun f g hf hg hg0 ↦ by
    rw [show (fun x ↦ f x / g x) = fun x ↦ f x * (g x)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
    exact hf.mul (hg.fun_inv hg0)
  have hp : ContDiffOn ℝ 1 (fun x ↦ pressure γ (U x)) Ω := by
    have hke : ContDiffOn ℝ 1 (fun x ↦ kineticEnergy (U x)) Ω := by
      have hfun : (fun x ↦ kineticEnergy (U x)) =
          fun x ↦ ((U x 1) ^ 2 + (U x 2) ^ 2) / (2 * U x 0) :=
        funext fun x ↦ kineticEnergy_def (U x)
      rw [hfun]
      exact hdiv _ _ ((h1.pow 2).add (h2.pow 2)) (contDiffOn_const.mul h0)
        (fun x hx ↦ mul_ne_zero two_ne_zero (hρ x hx))
    have hpfun : (fun x ↦ pressure γ (U x)) =
        fun x ↦ (γ - 1) * (U x 3 - kineticEnergy (U x)) :=
      funext fun x ↦ pressure_def γ (U x)
    rw [hpfun]
    exact contDiffOn_const.mul (h3.sub hke)
  constructor <;> intro c <;> fin_cases c
  · simpa [eulerFluxX_zero] using h1
  · simpa [eulerFluxX_one] using (hdiv _ _ (h1.mul h1) h0 hρ).add hp
  · simpa [eulerFluxX_two] using hdiv _ _ (h1.mul h2) h0 hρ
  · simpa [eulerFluxX_three] using hdiv _ _ ((h3.add hp).mul h1) h0 hρ
  · simpa [eulerFluxY_zero] using h2
  · simpa [eulerFluxY_one] using hdiv _ _ (h2.mul h1) h0 hρ
  · simpa [eulerFluxY_two] using (hdiv _ _ (h2.mul h2) h0 hρ).add hp
  · simpa [eulerFluxY_three] using hdiv _ _ ((h3.add hp).mul h2) h0 hρ

/-- **Exact consistency of `\eqref{eq:DGweak semidiscrete 2}` with smooth classical 2D Euler
solutions**: when `(U, src)` satisfies `SatisfiesEuler2DAt γ U src t x` on a triangle `S` inside
an open set `Ω` where `U t` is $C^1$ with nonzero density, the semi-discrete DG residual with
continuous matching trace (`uPlus = U t`) cancels $\int_{K_j} \psi\,\partial_t U\,\mathrm{d}x$. -/
theorem dgSemiDiscreteResidual_add_timeDeriv_eq_zero_of_satisfiesEuler2DAt {γ : ℝ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hS : S.closedInterior ⊆ Ω)
    {U src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ} {t : ℝ}
    (hU_cd : ContDiffOn ℝ 1 (U t) Ω) (hρ : ∀ x ∈ Ω, U t x 0 ≠ 0)
    (hpde : ∀ x ∈ S.closedInterior, SatisfiesEuler2DAt γ U src t x)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 1 ψ Ω) (c : Fin 4)
    (hsrc_int : IntegrableOn (fun x ↦ ψ x * src t x c) S.closedInterior) :
    (∫ x in S.closedInterior, ψ x * deriv (fun s ↦ U s x) t c) +
        dgSemiDiscreteResidual γ S ψ (U t) (U t) (src t) c = 0 := by
  have hflux_cd := contDiffOn_eulerFlux_comp (γ := γ) hU_cd hρ
  have hF₀ : ContDiffOn ℝ 1 (fun x ↦ ψ x * eulerFluxX γ (U t x) c) Ω :=
    hψ.mul (hflux_cd.1 c)
  have hF₁ : ContDiffOn ℝ 1 (fun x ↦ ψ x * eulerFluxY γ (U t x) c) Ω :=
    hψ.mul (hflux_cd.2 c)
  have hdiv := triangle_divergence_eq_boundary S hΩ hS hF₀ hF₁
  have hbd_eq : dgBoundaryFluxIntegral γ S ψ (U t) (U t) c =
      ∑ e : Fin 3, triEdgeLength S e * ∫ s in (0 : ℝ)..1,
        triOutwardNormal S e 0 *
            (ψ (triEdgePoint S e s) * eulerFluxX γ (U t (triEdgePoint S e s)) c) +
          triOutwardNormal S e 1 *
            (ψ (triEdgePoint S e s) * eulerFluxY γ (U t (triEdgePoint S e s)) c) := by
    rw [dgBoundaryFluxIntegral_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [eulerRusanovFlux_consistent, normalFlux_def]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hprod_rule : ∀ x ∈ S.closedInterior,
      fderiv ℝ (fun y ↦ ψ y * eulerFluxX γ (U t y) c) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ ψ y * eulerFluxY γ (U t y) c) x (EuclideanSpace.single 1 1) =
      (fderiv ℝ ψ x (EuclideanSpace.single 0 1) * eulerFluxX γ (U t x) c +
          fderiv ℝ ψ x (EuclideanSpace.single 1 1) * eulerFluxY γ (U t x) c) +
        ψ x * (fderiv ℝ (fun y ↦ eulerFluxX γ (U t y)) x (EuclideanSpace.single 0 1) c +
          fderiv ℝ (fun y ↦ eulerFluxY γ (U t y)) x (EuclideanSpace.single 1 1) c) := by
    intro x hx
    have hxΩ : x ∈ Ω := hS hx
    have hψd : DifferentiableAt ℝ ψ x :=
      ((hψ x hxΩ).contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt one_ne_zero
    have hfx : DifferentiableAt ℝ (fun y ↦ eulerFluxX γ (U t y) c) x :=
      (((hflux_cd.1 c) x hxΩ).contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt one_ne_zero
    have hfy : DifferentiableAt ℝ (fun y ↦ eulerFluxY γ (U t y) c) x :=
      (((hflux_cd.2 c) x hxΩ).contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt one_ne_zero
    have hx_comp : DifferentiableAt ℝ (fun y ↦ eulerFluxX γ (U t y)) x := (hpde x hx).2.1
    have hy_comp : DifferentiableAt ℝ (fun y ↦ eulerFluxY γ (U t y)) x := (hpde x hx).2.2.1
    have hpc : ∀ (G : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) (v : EuclideanSpace ℝ (Fin 2)),
        DifferentiableAt ℝ G x →
        fderiv ℝ (fun y ↦ G y c) x v = fderiv ℝ G x v c := fun G v hG ↦ by
      let p : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c
      have hp := p.hasFDerivAt.comp x hG.hasFDerivAt
      rw [show (fun y ↦ G y c) = ⇑p ∘ G from rfl, hp.fderiv]; rfl
    rw [(hψd.hasFDerivAt.fun_mul hfx.hasFDerivAt).fderiv,
      (hψd.hasFDerivAt.fun_mul hfy.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hpc _ _ hx_comp, hpc _ _ hy_comp]
    ring
  have hpde_pt : ∀ x ∈ S.closedInterior,
      ψ x * deriv (fun s ↦ U s x) t c +
        (fderiv ℝ (fun y ↦ ψ y * eulerFluxX γ (U t y) c) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun y ↦ ψ y * eulerFluxY γ (U t y) c) x (EuclideanSpace.single 1 1)) -
        (fderiv ℝ ψ x (EuclideanSpace.single 0 1) * eulerFluxX γ (U t x) c +
          fderiv ℝ ψ x (EuclideanSpace.single 1 1) * eulerFluxY γ (U t x) c) -
        ψ x * src t x c = 0 := fun x hx ↦ by
    have hp := congrFun (hpde x hx).2.2.2 c
    simp only [Pi.add_apply] at hp
    rw [hprod_rule x hx]
    linear_combination ψ x * hp
  have hint1 : IntegrableOn
      (fun x ↦ fderiv ℝ (fun y ↦ ψ y * eulerFluxX γ (U t y) c) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ ψ y * eulerFluxY γ (U t y) c) x (EuclideanSpace.single 1 1))
      S.closedInterior := by
    have hi0 : IntegrableOn
        (fun x ↦ fderiv ℝ (fun y ↦ ψ y * eulerFluxX γ (U t y) c) x (EuclideanSpace.single 0 1))
        S.closedInterior := by
      have hsub : IntegrableOn (fun x ↦ fderivWithin ℝ (fun y ↦ ψ y * eulerFluxX γ (U t y) c) Ω x
          (EuclideanSpace.single 0 1)) S.closedInterior :=
        (((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).continuous.comp_continuousOn
          (hF₀.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl)).mono hS)
          |>.integrableOn_compact S.isCompact_closedInterior
      exact hsub.congr_fun (fun x hx ↦ by dsimp only; rw [fderivWithin_of_isOpen hΩ (hS hx)])
        S.isCompact_closedInterior.measurableSet
    have hi1 : IntegrableOn
        (fun x ↦ fderiv ℝ (fun y ↦ ψ y * eulerFluxY γ (U t y) c) x (EuclideanSpace.single 1 1))
        S.closedInterior := by
      have hsub : IntegrableOn (fun x ↦ fderivWithin ℝ (fun y ↦ ψ y * eulerFluxY γ (U t y) c) Ω x
          (EuclideanSpace.single 1 1)) S.closedInterior :=
        (((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).continuous.comp_continuousOn
          (hF₁.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl)).mono hS)
          |>.integrableOn_compact S.isCompact_closedInterior
      exact hsub.congr_fun (fun x hx ↦ by dsimp only; rw [fderivWithin_of_isOpen hΩ (hS hx)])
        S.isCompact_closedInterior.measurableSet
    exact hi0.add hi1
  have hint2 : IntegrableOn
      (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single 0 1) * eulerFluxX γ (U t x) c +
        fderiv ℝ ψ x (EuclideanSpace.single 1 1) * eulerFluxY γ (U t x) c)
      S.closedInterior := by
    have hfx_cont : ContinuousOn (fun x ↦ eulerFluxX γ (U t x) c) S.closedInterior :=
      (hflux_cd.1 c).continuousOn.mono hS
    have hfy_cont : ContinuousOn (fun x ↦ eulerFluxY γ (U t x) c) S.closedInterior :=
      (hflux_cd.2 c).continuousOn.mono hS
    have hψ0_cont : ContinuousOn (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single 0 1))
        S.closedInterior :=
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).continuous.comp_continuousOn
        (hψ.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl)).mono hS
        |>.congr (fun x hx ↦ by
          simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
            fderivWithin_of_isOpen hΩ (hS hx)])
    have hψ1_cont : ContinuousOn (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single 1 1))
        S.closedInterior :=
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).continuous.comp_continuousOn
        (hψ.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl)).mono hS
        |>.congr (fun x hx ↦ by
          simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
            fderivWithin_of_isOpen hΩ (hS hx)])
    exact ((hψ0_cont.mul hfx_cont).add (hψ1_cont.mul hfy_cont)).integrableOn_compact
      S.isCompact_closedInterior
  have hint_diff : IntegrableOn
      (fun x ↦ ψ x * deriv (fun s ↦ U s x) t c - ψ x * src t x c) S.closedInterior := by
    have hcongr : Set.EqOn
        (fun x ↦ ψ x * deriv (fun s ↦ U s x) t c - ψ x * src t x c)
        (fun x ↦ -(fderiv ℝ (fun y ↦ ψ y * eulerFluxX γ (U t y) c) x
            (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun y ↦ ψ y * eulerFluxY γ (U t y) c) x (EuclideanSpace.single 1 1) -
          (fderiv ℝ ψ x (EuclideanSpace.single 0 1) * eulerFluxX γ (U t x) c +
            fderiv ℝ ψ x (EuclideanSpace.single 1 1) * eulerFluxY γ (U t x) c)))
        S.closedInterior := fun x hx ↦ by
      have hp := hpde_pt x hx; linarith
    exact (hint1.sub hint2).neg.congr_fun (fun x hx ↦ (hcongr hx).symm)
      S.isCompact_closedInterior.measurableSet
  have hdt_int : IntegrableOn (fun x ↦ ψ x * deriv (fun s ↦ U s x) t c) S.closedInterior :=
    (hint_diff.add hsrc_int).congr_fun (fun x _ ↦ by dsimp; ring)
      S.isCompact_closedInterior.measurableSet
  have hint12 : IntegrableOn
      (fun x ↦ (fderiv ℝ (fun y ↦ ψ y * eulerFluxX γ (U t y) c) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun y ↦ ψ y * eulerFluxY γ (U t y) c) x (EuclideanSpace.single 1 1)) -
        (fderiv ℝ ψ x (EuclideanSpace.single 0 1) * eulerFluxX γ (U t x) c +
          fderiv ℝ ψ x (EuclideanSpace.single 1 1) * eulerFluxY γ (U t x) c))
      S.closedInterior := hint1.sub hint2
  have hzero_int : ∫ x in S.closedInterior,
        (ψ x * deriv (fun s ↦ U s x) t c - ψ x * src t x c) +
          ((fderiv ℝ (fun y ↦ ψ y * eulerFluxX γ (U t y) c) x (EuclideanSpace.single 0 1) +
              fderiv ℝ (fun y ↦ ψ y * eulerFluxY γ (U t y) c) x (EuclideanSpace.single 1 1)) -
            (fderiv ℝ ψ x (EuclideanSpace.single 0 1) * eulerFluxX γ (U t x) c +
              fderiv ℝ ψ x (EuclideanSpace.single 1 1) * eulerFluxY γ (U t x) c)) = 0 := by
    have hzero_on : ∀ x ∈ S.closedInterior,
        (ψ x * deriv (fun s ↦ U s x) t c - ψ x * src t x c) +
          ((fderiv ℝ (fun y ↦ ψ y * eulerFluxX γ (U t y) c) x (EuclideanSpace.single 0 1) +
              fderiv ℝ (fun y ↦ ψ y * eulerFluxY γ (U t y) c) x (EuclideanSpace.single 1 1)) -
            (fderiv ℝ ψ x (EuclideanSpace.single 0 1) * eulerFluxX γ (U t x) c +
              fderiv ℝ ψ x (EuclideanSpace.single 1 1) * eulerFluxY γ (U t x) c)) = 0 :=
      fun x hx ↦ by have hp := hpde_pt x hx; linarith
    rw [setIntegral_congr_fun S.isCompact_closedInterior.isClosed.measurableSet hzero_on]
    simp
  rw [integral_add hint_diff hint12, integral_sub hdt_int hsrc_int] at hzero_int
  have h12_eq : ∫ x in S.closedInterior,
      (fderiv ℝ (fun y ↦ ψ y * eulerFluxX γ (U t y) c) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun y ↦ ψ y * eulerFluxY γ (U t y) c) x (EuclideanSpace.single 1 1)) -
        (fderiv ℝ ψ x (EuclideanSpace.single 0 1) * eulerFluxX γ (U t x) c +
          fderiv ℝ ψ x (EuclideanSpace.single 1 1) * eulerFluxY γ (U t x) c) =
      (∫ x in S.closedInterior,
          fderiv ℝ (fun y ↦ ψ y * eulerFluxX γ (U t y) c) x (EuclideanSpace.single 0 1) +
            fderiv ℝ (fun y ↦ ψ y * eulerFluxY γ (U t y) c) x (EuclideanSpace.single 1 1)) -
        ∫ x in S.closedInterior,
          fderiv ℝ ψ x (EuclideanSpace.single 0 1) * eulerFluxX γ (U t x) c +
            fderiv ℝ ψ x (EuclideanSpace.single 1 1) * eulerFluxY γ (U t x) c :=
    integral_sub hint1 hint2
  rw [h12_eq] at hzero_int
  rw [dgSemiDiscreteResidual_def]; dsimp only
  rw [hbd_eq, ← hdiv, dgVolumeFluxIntegral_def]; dsimp only
  linarith

/-- **Steady-state consistency of `\eqref{eq:DGweak semidiscrete 2}`**: when `(U, src)` satisfies
`SatisfiesSteadyEuler2DAt γ U src x` on `S.closedInterior` inside an open set `Ω` where `U` is
$C^1$ with nonzero density, `dgSemiDiscreteResidual γ S ψ U U src c = 0` holds unconditionally. -/
theorem dgSemiDiscreteResidual_eq_zero_of_satisfiesSteadyEuler2DAt {γ : ℝ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hS : S.closedInterior ⊆ Ω)
    {U src : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    (hU_cd : ContDiffOn ℝ 1 U Ω) (hρ : ∀ x ∈ Ω, U x 0 ≠ 0)
    (hpde : ∀ x ∈ S.closedInterior, SatisfiesSteadyEuler2DAt γ U src x)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 1 ψ Ω) (c : Fin 4) :
    dgSemiDiscreteResidual γ S ψ U U src c = 0 := by
  have hflux_cd := contDiffOn_eulerFlux_comp (γ := γ) hU_cd hρ
  have hψ_cont : ContinuousOn ψ S.closedInterior := hψ.continuousOn.mono hS
  have hfx_cont : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ eulerFluxX γ (U y) c) x
      (EuclideanSpace.single 0 1)) S.closedInterior :=
    ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).continuous.comp_continuousOn
      ((hflux_cd.1 c).continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl)).mono hS
      |>.congr (fun x hx ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
          fderivWithin_of_isOpen hΩ (hS hx)])
  have hfy_cont : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ eulerFluxY γ (U y) c) x
      (EuclideanSpace.single 1 1)) S.closedInterior :=
    ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).continuous.comp_continuousOn
      ((hflux_cd.2 c).continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl)).mono hS
      |>.congr (fun x hx ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
          fderivWithin_of_isOpen hΩ (hS hx)])
  have hdiv_int : IntegrableOn (fun x ↦ ψ x * (fderiv ℝ (fun y ↦ eulerFluxX γ (U y) c) x
      (EuclideanSpace.single 0 1) + fderiv ℝ (fun y ↦ eulerFluxY γ (U y) c) x
      (EuclideanSpace.single 1 1))) S.closedInterior :=
    (hψ_cont.mul (hfx_cont.add hfy_cont)).integrableOn_compact S.isCompact_closedInterior
  have hsrc_eq : Set.EqOn (fun x ↦ ψ x * src x c)
      (fun x ↦ ψ x * (fderiv ℝ (fun y ↦ eulerFluxX γ (U y) c) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ eulerFluxY γ (U y) c) x (EuclideanSpace.single 1 1)))
      S.closedInterior := by
    intro x hx
    have hpc : ∀ (G : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) (v : EuclideanSpace ℝ (Fin 2)),
        DifferentiableAt ℝ G x → fderiv ℝ (fun y ↦ G y c) x v = fderiv ℝ G x v c := by
      intro G v hG
      let p : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c
      have hp := p.hasFDerivAt.comp x hG.hasFDerivAt
      rw [show (fun y ↦ G y c) = ⇑p ∘ G from rfl, hp.fderiv]; rfl
    have h0 := congrFun (hpde x hx).2.2 c
    simp only [Pi.add_apply] at h0
    dsimp only
    rw [hpc (fun y ↦ eulerFluxX γ (U y)) _ (hpde x hx).1,
      hpc (fun y ↦ eulerFluxY γ (U y)) _ (hpde x hx).2.1, h0]
  have hsrc_int : IntegrableOn (fun x ↦ ψ x * src x c) S.closedInterior :=
    hdiv_int.congr_fun (fun x hx ↦ (hsrc_eq hx).symm) S.isCompact_closedInterior.measurableSet
  have hsteady := dgSemiDiscreteResidual_add_timeDeriv_eq_zero_of_satisfiesEuler2DAt S hΩ hS
    (U := fun _ ↦ U) (src := fun _ ↦ src) (t := 0) hU_cd hρ
    (fun x hx ↦ satisfiesSteadyEuler2DAt_iff_forall_time.mp (hpde x hx) 0) hψ c hsrc_int
  simpa using hsteady

/-- When the test function `ψ` has degree `0` (`ψ ∈ Module.polyFunSubmodule _ 0`), its gradient
vanishes and the volume flux integral `dgVolumeFluxIntegral γ S ψ U` is identically zero. -/
theorem dgVolumeFluxIntegral_eq_zero_of_mem_polyFunSubmodule_zero (γ : ℝ)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ψ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 0)
    (U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) :
    dgVolumeFluxIntegral γ S ψ U = 0 := by
  ext c
  let c₀ : ℝ := ψ 0
  have hconst : ψ = fun _ ↦ c₀ := funext fun x ↦ eq_const_of_mem_polyFunSubmodule_zero hψ x 0
  rw [dgVolumeFluxIntegral_def, hconst]
  simp only [fderiv_const_apply, zero_apply, zero_mul, add_zero, integral_zero, Pi.zero_apply]

/-- **Finite Volume reduction at $M = 0$** (`Section 3.1`, line 347 and `\eqref{eq:DGweak
semidiscrete 2}`): for the constant test function `ψ ≡ 1`, `dgSemiDiscreteResidual` reduces to the
Finite Volume boundary-flux balance minus the elemental source integral. -/
theorem dgSemiDiscreteResidual_constTest_fv (γ : ℝ)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (uMinus uPlus src : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) :
    dgSemiDiscreteResidual γ S (fun _ ↦ 1) uMinus uPlus src =
      fun c ↦ (∑ e : Fin 3, triEdgeLength S e * ∫ s in (0 : ℝ)..1,
        eulerRusanovFlux γ (uMinus (triEdgePoint S e s)) (uPlus (triEdgePoint S e s))
          (triOutwardNormal S e) c) - ∫ x in S.closedInterior, src x c := by
  have hmem0 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 0 := by
    rw [Module.mem_polyFunSubmodule_euclidean_iff]
    exact ⟨MvPolynomial.C 1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp),
      fun _ ↦ by simp⟩
  have hvol := congrFun (dgVolumeFluxIntegral_eq_zero_of_mem_polyFunSubmodule_zero γ S hmem0 uMinus)
  ext c
  rw [dgSemiDiscreteResidual_def]; dsimp only
  rw [hvol c, Pi.zero_apply, sub_zero, dgBoundaryFluxIntegral_def]
  simp only [one_mul]

end SemiDiscreteDG

end Papers.arxiv_2312_07170
