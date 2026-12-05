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

public import Papers.arxiv_2304_03690.DiscreteSpaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete Model PDE Systems, Battery Geometry, and Advection Integrating Factors

This module formalizes all concrete model PDE constructions, physical domain geometries,
coefficient fields, boundary data, exact/eigenmode solutions, and coercion transformations from
Section 5 (`5_Numerical_Results.tex`) of `arXiv:2304.03690v1` under standard Lean axioms.

## Main declarations

* `rotMat2D`, `anisoDiffTensor`, and `anisotropyRatio`: planar rotation matrix, rotated symmetric
  diffusivity tensor `R(θ)ᵀ diag(κξ, κη) R(θ)`, and anisotropy ratio `κξ / κη`, with
  `isHermitian_anisoDiffTensor`, `anisoDiffTensor_quad_bounds`, `posDef_anisoDiffTensor`,
  `unitSquareCell`, `e1ExactSol`, `e2DiffTensor`, and `e2DirichletData`.
* `batteryDomain`, `batteryClosedDomain`, `batteryBoxCell`, `batteryRegionLiteral`,
  `batteryClosedRegion`, `batteryMaterial`, `batteryKappaXi`, `batteryKappaEta`,
  `batteryForcingVal`, `batteryDiffusivity`, `batteryForcing`, `batteryEllipticSystem`,
  `BatterySide`, `batteryRobinCoeff`, and `batteryBdryVal`: five-material battery geometry,
  partition theorems, uniform `[10⁻⁵, 25]` SPD bounds, and `TwoFieldFriedrichs 2 2 1` system.
* `advectionExpWeightLiteral`, `saddleVelocity`,
  `not_coercive_advectionExpWeightLiteral_saddleVelocity`, `hp1Velocity`,
  `vecDiv_advectionExpWeightLiteral_hp1Velocity`, and `not_literal_div_formula_hp1Velocity`:
  literal variable-velocity weight `exp(-γ (x - x₀) · β(x))` and counterexamples refuting `(A.4)`
  coercivity and the literal divergence formula.
* `advectionDirTransformedVel`, `vecDiv_advectionDirTransformedVel`,
  `advectionVarTransformedOneFieldSystem`, `hp1TransformedSystem`, and `hp1InflowData`:
  directional integrating-factor repair `exp(-γ (x - x₀) · η)` and `IsFullyCoercive` proofs.
* `hb1Diffusivity`, `hb1VelocityLiteral`, `hb1VelocityAligned`, `hb1InflowProfile`, `hb1Sigma`,
  `hb1Lambda1`, `hb1Lambda2`, `hb1RawMode`, `hb1BasisMode`, and `hb1ConvDiffSystem`:
  Eriksson--Johnson convection-diffusion model, eigenmode PDE verification, and
  `TwoFieldFriedrichs 2 2 1` instantiation.

## Source correspondence

Corresponds to `arXiv:2304.03690v1`, Section 5 (`5_Numerical_Results.tex`):
* Subsection 5.1 (`eq:AniDiff`, `fig:skewedDomain`, `eq:AniDiffMixed`, `eq:Fds_block_mat_elliptic`,
  `eq:FdsMBnd_elliptic`), `(E.1)` (`eq:e1_sol`), `(E.2)` (`eq:e2_bc`), and `(E.3)`
  (`eq:e3_robin`, `tab:e3_geometry`, `tab:e3_coeff`, `tab:e3_bc`).
* Subsection 5.2 (`eq:LinAdv`--`eq:Fds_block_mat_Tran_hyper`) and `(HP.1)` (`eq:hp1_bc`).
* Subsection 5.3 (`eq:ConvDiff`--`eq:ConvDiff_flux_assumption`) and `(HB.1)`
  (`eq:hb1_bc`, `eq:hb1_sol`).

## Formalization Notes

* In `5_Numerical_Results.tex`, `eq:LinAd_TranMap` (line 161) and line 181, the integrating
  factor `χ(x) = exp(-γ (x - x₀) · β(x))` is differentiated as if `β` were spatially constant,
  claiming `∇ · (χ β) = χ ∇ · β - ‖β‖₂² γ χ > 0` under `ess inf (1/2) ∇ · β ≥ 0` and `β · n ≠ 0`
  on mesh faces. Differentiating `(x - x₀) · β(x)` adds a Jacobian term
  (`not_literal_div_formula_hp1Velocity`), and the divergence-free saddle field
  `β(x, y) = (x - 1/2, -(y - 1/2))` on `(0, 1)²` has `β · n = ±1/2 ≠ 0` on all four facets yet
  fails `(A.4)` for all `γ, x₀` due to its interior stagnation point `(1/2, 1/2)`
  (`not_coercive_advectionExpWeightLiteral_saddleVelocity`). Using a fixed direction `η` with
  `β(x) · η ≥ c₀ > 0` a.e. restores coercivity
  (`advectionVarTransformedOneFieldSystem_isFullyCoercive`).
* In `5_Numerical_Results.tex`, Subsection `(HB.1)` (lines 468--473, 494--500), line 468 prints
  `β := (0, 1)` whereas inflow `{x = 0}`, outflow `{x = 1}`, and `eq:hb1_sol` correspond to
  `β = (1, 0)` (`hb1VelocityAligned`); under `β = (0, 1)` (`hb1VelocityLiteral`), `β · n = 0` on
  `{x = 0, 1}` and mode `i = 1` fails `∂_y u - ε Δu = 0` (`not_hb1_literal_pde_mode_one`).
-/

public section
noncomputable section

open Bornology MeasureTheory Metric Set TauCeti
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2304_03690

open Matrix

private abbrev coordCLM (d : ℕ) (k : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj k

/-! ### 1. Rotated Anisotropic Diffusivity Tensor and Examples `(E.1)`--`(E.2)` -/

section AnisotropicDiffusivity

/-- Planar counterclockwise rotation matrix `R(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]`. -/
def rotMat2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

theorem rotMat2D_def (θ : ℝ) :
    rotMat2D θ = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by rfl

@[simp, grind =] theorem rotMat2D_apply_zero_zero (θ : ℝ) : rotMat2D θ 0 0 = Real.cos θ := by rfl
@[simp, grind =] theorem rotMat2D_apply_zero_one (θ : ℝ) : rotMat2D θ 0 1 = Real.sin θ := by rfl
@[simp, grind =] theorem rotMat2D_apply_one_zero (θ : ℝ) : rotMat2D θ 1 0 = -Real.sin θ := by rfl
@[simp, grind =] theorem rotMat2D_apply_one_one (θ : ℝ) : rotMat2D θ 1 1 = Real.cos θ := by rfl

/-- Orthogonality `(rotMat2D θ)ᵀ * rotMat2D θ = 1`. -/
theorem rotMat2D_transpose_mul_self (θ : ℝ) : (rotMat2D θ)ᵀ * rotMat2D θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat2D_def, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

/-- Euclidean norm preservation `(rotMat2D θ *ᵥ v) ⬝ᵥ (rotMat2D θ *ᵥ v) = v ⬝ᵥ v`. -/
theorem rotMat2D_mulVec_dotProduct (θ : ℝ) (v : Fin 2 → ℝ) :
    (rotMat2D θ *ᵥ v) ⬝ᵥ (rotMat2D θ *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec (rotMat2D θ *ᵥ v) (rotMat2D θ) v, ← Matrix.mulVec_transpose,
    dotProduct_comm, Matrix.mulVec_mulVec, rotMat2D_transpose_mul_self, Matrix.one_mulVec]

/-- Planar rotated anisotropic diffusivity tensor `R(θ)ᵀ diag(κξ, κη) R(θ)`. -/
def anisoDiffTensor (κξ κη θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (rotMat2D θ)ᵀ * Matrix.diagonal ![κξ, κη] * rotMat2D θ

theorem anisoDiffTensor_def (κξ κη θ : ℝ) :
    anisoDiffTensor κξ κη θ = (rotMat2D θ)ᵀ * Matrix.diagonal ![κξ, κη] * rotMat2D θ := by rfl

@[simp, grind =] theorem anisoDiffTensor_apply_zero_zero (κξ κη θ : ℝ) :
    anisoDiffTensor κξ κη θ 0 0 = κξ * Real.cos θ ^ 2 + κη * Real.sin θ ^ 2 := by
  simp [anisoDiffTensor_def, rotMat2D_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

@[simp, grind =] theorem anisoDiffTensor_apply_zero_one (κξ κη θ : ℝ) :
    anisoDiffTensor κξ κη θ 0 1 = (κξ - κη) * Real.sin θ * Real.cos θ := by
  simp [anisoDiffTensor_def, rotMat2D_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

@[simp, grind =] theorem anisoDiffTensor_apply_one_zero (κξ κη θ : ℝ) :
    anisoDiffTensor κξ κη θ 1 0 = (κξ - κη) * Real.sin θ * Real.cos θ := by
  simp [anisoDiffTensor_def, rotMat2D_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

@[simp, grind =] theorem anisoDiffTensor_apply_one_one (κξ κη θ : ℝ) :
    anisoDiffTensor κξ κη θ 1 1 = κξ * Real.sin θ ^ 2 + κη * Real.cos θ ^ 2 := by
  simp [anisoDiffTensor_def, rotMat2D_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

@[simp] theorem anisoDiffTensor_zero_angle (κξ κη : ℝ) :
    anisoDiffTensor κξ κη 0 = Matrix.diagonal ![κξ, κη] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem anisoDiffTensor_isotropic (κ θ : ℝ) :
    anisoDiffTensor κ κ θ = κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
  · linear_combination κ * Real.cos_sq_add_sin_sq θ
  · linear_combination κ * Real.sin_sq_add_cos_sq θ

theorem anisoDiffTensor_one_one_zero :
    anisoDiffTensor 1 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simpa using anisoDiffTensor_isotropic 1 0

/-- Anisotropy ratio `κξ / κη` measuring the strength of directional diffusion. -/
def anisotropyRatio (κξ κη : ℝ) : ℝ := κξ / κη

theorem anisotropyRatio_def (κξ κη : ℝ) : anisotropyRatio κξ κη = κξ / κη := by rfl

@[simp] theorem anisotropyRatio_self {κξ : ℝ} (hκ : κξ ≠ 0) : anisotropyRatio κξ κξ = 1 := by
  rw [anisotropyRatio_def]; exact div_self hκ

theorem one_le_anisotropyRatio {κξ κη : ℝ} (hκη : 0 < κη) (hκ : κη ≤ κξ) :
    1 ≤ anisotropyRatio κξ κη := by
  rw [anisotropyRatio_def]; exact (one_le_div hκη).mpr hκ

/-- Symmetry (`IsHermitian`) of `anisoDiffTensor κξ κη θ`. -/
theorem isHermitian_anisoDiffTensor (κξ κη θ : ℝ) :
    (anisoDiffTensor κξ κη θ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Uniform Rayleigh-quotient bounds `κη (v ⬝ᵥ v) ≤ v ⬝ᵥ (κ *ᵥ v) ≤ κξ (v ⬝ᵥ v)` when `κη ≤ κξ`. -/
theorem anisoDiffTensor_quad_bounds {κξ κη : ℝ} (hκ : κη ≤ κξ) (θ : ℝ) (v : Fin 2 → ℝ) :
    κη * (v ⬝ᵥ v) ≤ v ⬝ᵥ (anisoDiffTensor κξ κη θ *ᵥ v) ∧
      v ⬝ᵥ (anisoDiffTensor κξ κη θ *ᵥ v) ≤ κξ * (v ⬝ᵥ v) := by
  let w : Fin 2 → ℝ := rotMat2D θ *ᵥ v
  have hquad : v ⬝ᵥ (anisoDiffTensor κξ κη θ *ᵥ v) = κξ * w 0 ^ 2 + κη * w 1 ^ 2 := by
    calc v ⬝ᵥ (anisoDiffTensor κξ κη θ *ᵥ v)
        = v ⬝ᵥ ((rotMat2D θ)ᵀ *ᵥ (Matrix.diagonal ![κξ, κη] *ᵥ w)) := by
          simp only [anisoDiffTensor_def, w, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = w ⬝ᵥ (Matrix.diagonal ![κξ, κη] *ᵥ w) := by
          rw [Matrix.dotProduct_mulVec v (rotMat2D θ)ᵀ _, Matrix.vecMul_transpose]
      _ = κξ * w 0 ^ 2 + κη * w 1 ^ 2 := by
          simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, sq]; ring
  have hnorm : v ⬝ᵥ v = w 0 ^ 2 + w 1 ^ 2 := by
    rw [← rotMat2D_mulVec_dotProduct θ v]; simp [w, dotProduct, Fin.sum_univ_two, sq]
  rw [hquad, hnorm]
  exact ⟨by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)],
    by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]⟩

/-- Positive definiteness of `anisoDiffTensor κξ κη θ` whenever `0 < κη` and `κη ≤ κξ`. -/
theorem posDef_anisoDiffTensor {κξ κη : ℝ} (hκη : 0 < κη) (hκ : κη ≤ κξ) (θ : ℝ) :
    (anisoDiffTensor κξ κη θ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_anisoDiffTensor κξ κη θ, fun v hv ↦ ?_⟩
  rw [star_trivial]
  have hv_pos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (by simpa only [star_trivial] using dotProduct_self_star_nonneg v)
      (fun h0 ↦ hv (dotProduct_self_eq_zero.mp h0.symm))
  exact lt_of_lt_of_le (mul_pos hκη hv_pos) (anisoDiffTensor_quad_bounds hκ θ v).1

/-- Invertibility of `anisoDiffTensor κξ κη θ` whenever `0 < κη` and `κη ≤ κξ`. -/
theorem isUnit_anisoDiffTensor {κξ κη : ℝ} (hκη : 0 < κη) (hκ : κη ≤ κξ) (θ : ℝ) :
    IsUnit (anisoDiffTensor κξ κη θ) :=
  (posDef_anisoDiffTensor hκη hκ θ).isUnit

private lemma unitSquare_hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![1, 1] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> norm_num

/-- Canonical unit-square polyhedral cell `(0, 1)² ⊂ ℝ²`. -/
def unitSquareCell : PolyhedralCell 2 := PolyhedralCell.box ![0, 0] ![1, 1] unitSquare_hab

/-- Facet index on `unitSquareCell` corresponding to `s : Fin 2 ⊕ Fin 2`. -/
def unitSquareFacet (s : Fin 2 ⊕ Fin 2) : Fin unitSquareCell.numFacets :=
  Fin.cast (by rfl) (PolyhedralCell.boxFacetIndex s)

theorem normal_unitSquareCell (s : Fin 2 ⊕ Fin 2) :
    unitSquareCell.normal (unitSquareFacet s) = TauCeti.polyhedronBoxNormal s :=
  PolyhedralCell.normal_box_facetIndex ![0, 0] ![1, 1] unitSquare_hab s

theorem exists_unitSquareFacet (f : Fin unitSquareCell.numFacets) :
    ∃ s : Fin 2 ⊕ Fin 2, f = unitSquareFacet s ∧
      unitSquareCell.facet f =
        match s with
        | Sum.inl 0 => {x | x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
        | Sum.inl 1 => {x | x 1 = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1}
        | Sum.inr 0 => {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
        | Sum.inr 1 => {x | x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1} := by
  obtain ⟨s, hs, hfac⟩ := PolyhedralCell.exists_boxFacetIndex_facet_two unitSquare_hab f
  refine ⟨s, hs, ?_⟩
  change (PolyhedralCell.box ![0, 0] ![1, 1] unitSquare_hab).facet f = _
  rw [hfac]; rcases s with k | k <;> fin_cases k <;> rfl

theorem openSet_unitSquareCell :
    unitSquareCell.openSet =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} := by
  dsimp [unitSquareCell]; rw [PolyhedralCell.openSet_box, TauCeti.coe_polyhedronBox]
  ext x; simp [Fin.forall_fin_two]; tauto

theorem closedSet_unitSquareCell :
    unitSquareCell.closedSet =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  dsimp [unitSquareCell]; rw [PolyhedralCell.closedSet_box]
  ext x; simp [Fin.forall_fin_two]; tauto

/-- Corner-singular exact test function `2 (x² + y²)^{-3/4} x y (1 - x) (1 - y)`. -/
def e1ExactSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * (x 0 ^ 2 + x 1 ^ 2) ^ (-(3 / 4 : ℝ)) * x 0 * x 1 * (1 - x 0) * (1 - x 1)

theorem e1ExactSol_def :
    e1ExactSol = fun x : EuclideanSpace ℝ (Fin 2) ↦
      2 * (x 0 ^ 2 + x 1 ^ 2) ^ (-(3 / 4 : ℝ)) * x 0 * x 1 * (1 - x 0) * (1 - x 1) := by rfl

@[simp, grind =] theorem e1ExactSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    e1ExactSol x =
      2 * (x 0 ^ 2 + x 1 ^ 2) ^ (-(3 / 4 : ℝ)) * x 0 * x 1 * (1 - x 0) * (1 - x 1) := by rfl

theorem e1ExactSol_eq_zero_of_bdry {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) : e1ExactSol x = 0 := by
  rw [e1ExactSol_apply]; rcases hx with h | h | h | h <;> simp [h]

/-- `e1ExactSol` is `C^∞` at every nonzero point `x ≠ 0` away from the origin singularity. -/
theorem contDiffAt_e1ExactSol {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) e1ExactSol x := by
  have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle; push Not at hle
    have hx0 : x 0 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (x 1)]) (sq_nonneg _))
    have hx1 : x 1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (x 0)]) (sq_nonneg _))
    apply hx; ext i; fin_cases i <;> assumption
  have hc0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
    (coordCLM 2 0).contDiff.contDiffAt
  have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
    (coordCLM 2 1).contDiff.contDiffAt
  have hsum : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) x :=
    (hc0.pow 2).add (hc1.pow 2)
  have hrpow : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 ^ 2 + y 1 ^ 2) ^ (-(3 / 4 : ℝ))) x := by
    change ContDiffAt ℝ (⊤ : ℕ∞)
      ((fun t : ℝ ↦ t ^ (-(3 / 4 : ℝ))) ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦
        y 0 ^ 2 + y 1 ^ 2) x
    exact (Real.contDiffAt_rpow_const_of_ne (p := -(3 / 4 : ℝ)) hsq_pos.ne').comp x hsum
  rw [e1ExactSol_def]
  exact (((((contDiffAt_const.mul hrpow).mul hc0).mul hc1).mul
    (contDiffAt_const.sub hc0)).mul (contDiffAt_const.sub hc1))

/-- Strongly anisotropic `π / 4`-rotated diffusivity tensor (`κξ = 1000`, `κη = 1`). -/
def e2DiffTensor : Matrix (Fin 2) (Fin 2) ℝ := anisoDiffTensor 1000 1 (Real.pi / 4)

theorem e2DiffTensor_def : e2DiffTensor = anisoDiffTensor 1000 1 (Real.pi / 4) := by rfl

@[simp] theorem anisotropyRatio_e2 : anisotropyRatio 1000 1 = 1000 := by
  norm_num [anisotropyRatio_def]

theorem posDef_e2DiffTensor : e2DiffTensor.PosDef := by
  rw [e2DiffTensor_def]; exact posDef_anisoDiffTensor (by norm_num) (by norm_num) (Real.pi / 4)

theorem e2DiffTensor_eq : e2DiffTensor = !![1001 / 2, 999 / 2; 999 / 2, 1001 / 2] := by
  have hcos : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsin : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hprod : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four, div_mul_div_comm,
      Real.mul_self_sqrt (by norm_num)]; norm_num
  ext i j; fin_cases i <;> fin_cases j
  · change anisoDiffTensor 1000 1 (Real.pi / 4) 0 0 = _
    rw [anisoDiffTensor_apply_zero_zero, hcos, hsin]; norm_num
  · change anisoDiffTensor 1000 1 (Real.pi / 4) 0 1 = _
    rw [anisoDiffTensor_apply_zero_one, mul_assoc, hprod]; norm_num
  · change anisoDiffTensor 1000 1 (Real.pi / 4) 1 0 = _
    rw [anisoDiffTensor_apply_one_zero, mul_assoc, hprod]; norm_num
  · change anisoDiffTensor 1000 1 (Real.pi / 4) 1 1 = _
    rw [anisoDiffTensor_apply_one_one, hcos, hsin]; norm_num

/-- Piecewise-constant Dirichlet boundary data equal to `1` on `{x = 1} ∪ {y = 0}` and `0`
elsewhere. -/
def e2DirichletData (x : EuclideanSpace ℝ (Fin 2)) : ℝ := if x 0 = 1 ∨ x 1 = 0 then 1 else 0

theorem e2DirichletData_def :
    e2DirichletData = fun x : EuclideanSpace ℝ (Fin 2) ↦
      if x 0 = 1 ∨ x 1 = 0 then 1 else 0 := by rfl

@[simp, grind =] theorem e2DirichletData_apply (x : EuclideanSpace ℝ (Fin 2)) :
    e2DirichletData x = if x 0 = 1 ∨ x 1 = 0 then 1 else 0 := by rfl

theorem e2DirichletData_eq_one {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 1 ∨ x 1 = 0) :
    e2DirichletData x = 1 := by simp [hx]

theorem e2DirichletData_eq_zero_of_open_left_or_top {x : EuclideanSpace ℝ (Fin 2)}
    (hx : (x 0 = 0 ∧ 0 < x 1 ∧ x 1 < 1) ∨ (x 1 = 1 ∧ 0 < x 0 ∧ x 0 < 1)) :
    e2DirichletData x = 0 := by
  rw [e2DirichletData_apply, ite_eq_right_iff]
  rintro (h0 | h1) <;> rcases hx with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith

end AnisotropicDiffusivity

/-! ### 2. Heterogeneous Five-Material Battery Problem `(E.3)` -/

section BatteryModel

/-- Open rectangular domain `(0, 8.4) × (0, 24) ⊂ ℝ²` for the five-material battery problem. -/
def batteryDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ x 0 < 84 / 10 ∧ 0 < x 1 ∧ x 1 < 24}

theorem batteryDomain_def :
    batteryDomain = {x | 0 < x 0 ∧ x 0 < 84 / 10 ∧ 0 < x 1 ∧ x 1 < 24} := by rfl

@[simp, grind =] theorem mem_batteryDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ batteryDomain ↔ 0 < x 0 ∧ x 0 < 84 / 10 ∧ 0 < x 1 ∧ x 1 < 24 := by rfl

/-- Closed rectangular battery domain `[0, 8.4] × [0, 24] ⊂ ℝ²`. -/
def batteryClosedDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 84 / 10 ∧ 0 ≤ x 1 ∧ x 1 ≤ 24}

theorem batteryClosedDomain_def :
    batteryClosedDomain = {x | 0 ≤ x 0 ∧ x 0 ≤ 84 / 10 ∧ 0 ≤ x 1 ∧ x 1 ≤ 24} := by rfl

private lemma batteryBox_hab :
    ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![84 / 10, 24] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> norm_num

/-- Polyhedral box cell representing the full battery rectangle `(0, 8.4) × (0, 24)`. -/
def batteryBoxCell : PolyhedralCell 2 := PolyhedralCell.box ![0, 0] ![84 / 10, 24] batteryBox_hab

theorem openSet_batteryBoxCell : batteryBoxCell.openSet = batteryDomain := by
  dsimp [batteryBoxCell]
  rw [PolyhedralCell.openSet_box, TauCeti.coe_polyhedronBox, batteryDomain_def]
  ext x; simp [Fin.forall_fin_two]; tauto

/-- Literal interval-product material subregions of `[0, 8.4] × [0, 24]` indexed by `Fin 5`. -/
def batteryRegionLiteral : Fin 5 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | (0 ≤ x 0 ∧ x 0 ≤ 84 / 10 ∧ 0 ≤ x 1 ∧ x 1 < 8 / 10) ∨
      (8 < x 0 ∧ x 0 ≤ 84 / 10 ∧ 8 / 10 ≤ x 1 ∧ x 1 ≤ 232 / 10) ∨
      (0 ≤ x 0 ∧ x 0 ≤ 84 / 10 ∧ 232 / 10 < x 1 ∧ x 1 ≤ 24)}
  | 1 => {x | (0 ≤ x 0 ∧ x 0 < 61 / 10 ∧ 16 / 10 ≤ x 1 ∧ x 1 < 36 / 10) ∨
      (0 ≤ x 0 ∧ x 0 < 61 / 10 ∧ 188 / 10 ≤ x 1 ∧ x 1 < 212 / 10)}
  | 2 => {x | 0 ≤ x 0 ∧ x 0 < 61 / 10 ∧ 36 / 10 ≤ x 1 ∧ x 1 < 188 / 10}
  | 3 => {x | 61 / 10 ≤ x 0 ∧ x 0 < 65 / 10 ∧ 8 / 10 ≤ x 1 ∧ x 1 < 212 / 10}
  | 4 => {x | (0 ≤ x 0 ∧ x 0 < 61 / 10 ∧ 8 / 10 ≤ x 1 ∧ x 1 < 16 / 10) ∨
      (65 / 10 < x 0 ∧ x 0 < 8 ∧ 8 / 10 ≤ x 1 ∧ x 1 < 212 / 10) ∨
      (0 ≤ x 0 ∧ x 0 < 8 ∧ 212 / 10 ≤ x 1 ∧ x 1 < 232 / 10)}

/-- Closed-rectangle material subregions covering `[0, 8.4] × [0, 24]`. -/
def batteryClosedRegion : Fin 5 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | (0 ≤ x 0 ∧ x 0 ≤ 84 / 10 ∧ 0 ≤ x 1 ∧ x 1 ≤ 8 / 10) ∨
      (8 ≤ x 0 ∧ x 0 ≤ 84 / 10 ∧ 8 / 10 ≤ x 1 ∧ x 1 ≤ 232 / 10) ∨
      (0 ≤ x 0 ∧ x 0 ≤ 84 / 10 ∧ 232 / 10 ≤ x 1 ∧ x 1 ≤ 24)}
  | 1 => {x | (0 ≤ x 0 ∧ x 0 ≤ 61 / 10 ∧ 16 / 10 ≤ x 1 ∧ x 1 ≤ 36 / 10) ∨
      (0 ≤ x 0 ∧ x 0 ≤ 61 / 10 ∧ 188 / 10 ≤ x 1 ∧ x 1 ≤ 212 / 10)}
  | 2 => {x | 0 ≤ x 0 ∧ x 0 ≤ 61 / 10 ∧ 36 / 10 ≤ x 1 ∧ x 1 ≤ 188 / 10}
  | 3 => {x | 61 / 10 ≤ x 0 ∧ x 0 ≤ 65 / 10 ∧ 8 / 10 ≤ x 1 ∧ x 1 ≤ 212 / 10}
  | 4 => {x | (0 ≤ x 0 ∧ x 0 ≤ 61 / 10 ∧ 8 / 10 ≤ x 1 ∧ x 1 ≤ 16 / 10) ∨
      (65 / 10 ≤ x 0 ∧ x 0 ≤ 8 ∧ 8 / 10 ≤ x 1 ∧ x 1 ≤ 212 / 10) ∨
      (0 ≤ x 0 ∧ x 0 ≤ 8 ∧ 212 / 10 ≤ x 1 ∧ x 1 ≤ 232 / 10)}

/-- Pairwise disjointness of the five literal material subregions `batteryRegionLiteral i`. -/
theorem pairwise_disjoint_batteryRegionLiteral :
    Pairwise fun i j : Fin 5 ↦ Disjoint (batteryRegionLiteral i) (batteryRegionLiteral j) := by
  intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
  fin_cases i <;> fin_cases j <;> try exact hij rfl
  all_goals simp only [batteryRegionLiteral, Set.mem_ofPred_eq] at hxi hxj; grind

/-- The five closed material regions cover the entire battery rectangle `[0, 8.4] × [0, 24]`. -/
theorem iUnion_batteryClosedRegion_eq :
    (⋃ i : Fin 5, batteryClosedRegion i) = batteryClosedDomain := by
  ext x; simp only [Set.mem_iUnion, batteryClosedDomain_def, Set.mem_ofPred_eq]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨hx0, hx84, hy0, hy24⟩ ↦ ?_⟩
  · fin_cases i <;> simp only [batteryClosedRegion, Set.mem_ofPred_eq] at hi <;> grind
  · by_cases hy08 : x 1 ≤ 8 / 10; · exact ⟨0, Or.inl ⟨hx0, hx84, hy0, hy08⟩⟩
    by_cases hy232 : 232 / 10 ≤ x 1; · exact ⟨0, Or.inr (Or.inr ⟨hx0, hx84, hy232, hy24⟩)⟩
    by_cases hx8 : 8 ≤ x 0; · exact ⟨0, Or.inr (Or.inl ⟨hx8, hx84, by linarith, by linarith⟩)⟩
    by_cases hy212 : 212 / 10 ≤ x 1
    · exact ⟨4, Or.inr (Or.inr ⟨hx0, by linarith, hy212, by linarith⟩)⟩
    by_cases hx65 : 65 / 10 ≤ x 0
    · exact ⟨4, Or.inr (Or.inl ⟨hx65, by linarith, by linarith, by linarith⟩)⟩
    by_cases hx61 : 61 / 10 ≤ x 0; · exact ⟨3, ⟨hx61, by linarith, by linarith, by linarith⟩⟩
    by_cases hy16 : x 1 ≤ 16 / 10; · exact ⟨4, Or.inl ⟨hx0, by linarith, by linarith, hy16⟩⟩
    by_cases hy36 : x 1 ≤ 36 / 10; · exact ⟨1, Or.inl ⟨hx0, by linarith, by linarith, hy36⟩⟩
    by_cases hy188 : x 1 ≤ 188 / 10; · exact ⟨2, ⟨hx0, by linarith, by linarith, hy188⟩⟩
    exact ⟨1, Or.inr ⟨hx0, by linarith, by linarith, by linarith⟩⟩

/-- Borel-measurable five-material classifier extending `batteryRegionLiteral` across the
measure-zero interface segments `{x = 6.5}`, `{x = 8}`, and `{y = 23.2}`. -/
def batteryMaterial (x : EuclideanSpace ℝ (Fin 2)) : Fin 5 :=
  if x 1 < 8 / 10 ∨ 232 / 10 < x 1 ∨ 8 < x 0 then 0
  else if x 0 < 61 / 10 ∧ ((16 / 10 ≤ x 1 ∧ x 1 < 36 / 10) ∨
      (188 / 10 ≤ x 1 ∧ x 1 < 212 / 10)) then 1
  else if x 0 < 61 / 10 ∧ 36 / 10 ≤ x 1 ∧ x 1 < 188 / 10 then 2
  else if 61 / 10 ≤ x 0 ∧ x 0 < 65 / 10 ∧ x 1 < 212 / 10 then 3
  else 4

theorem batteryMaterial_def :
    batteryMaterial = fun x : EuclideanSpace ℝ (Fin 2) ↦
      if x 1 < 8 / 10 ∨ 232 / 10 < x 1 ∨ 8 < x 0 then 0
      else if x 0 < 61 / 10 ∧ ((16 / 10 ≤ x 1 ∧ x 1 < 36 / 10) ∨
          (188 / 10 ≤ x 1 ∧ x 1 < 212 / 10)) then 1
      else if x 0 < 61 / 10 ∧ 36 / 10 ≤ x 1 ∧ x 1 < 188 / 10 then 2
      else if 61 / 10 ≤ x 0 ∧ x 0 < 65 / 10 ∧ x 1 < 212 / 10 then 3
      else 4 := by rfl

theorem batteryMaterial_apply (x : EuclideanSpace ℝ (Fin 2)) :
    batteryMaterial x =
      if x 1 < 8 / 10 ∨ 232 / 10 < x 1 ∨ 8 < x 0 then 0
      else if x 0 < 61 / 10 ∧ ((16 / 10 ≤ x 1 ∧ x 1 < 36 / 10) ∨
          (188 / 10 ≤ x 1 ∧ x 1 < 212 / 10)) then 1
      else if x 0 < 61 / 10 ∧ 36 / 10 ≤ x 1 ∧ x 1 < 188 / 10 then 2
      else if 61 / 10 ≤ x 0 ∧ x 0 < 65 / 10 ∧ x 1 < 212 / 10 then 3
      else 4 := by rfl

/-- `batteryMaterial` agrees with every literal subregion `batteryRegionLiteral i`. -/
theorem batteryMaterial_eq_of_mem_regionLiteral {i : Fin 5} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ batteryRegionLiteral i) : batteryMaterial x = i := by
  rw [batteryMaterial_apply]
  fin_cases i <;> simp only [batteryRegionLiteral, Set.mem_ofPred_eq] at hx <;>
    split_ifs <;> first | rfl | grind

theorem iUnion_batteryMaterial_fiber_eq :
    (⋃ i : Fin 5, {x ∈ batteryClosedDomain | batteryMaterial x = i}) = batteryClosedDomain := by
  ext x; simp

theorem measurableSet_batteryMaterial_eq (i : Fin 5) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | batteryMaterial x = i} := by
  have hm0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (coordCLM 2 0).continuous.measurable
  have hm1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (coordCLM 2 1).continuous.measurable
  have hIco (a b : ℝ) : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 1 ∧ x 1 < b} :=
    (measurableSet_le measurable_const hm1).inter (measurableSet_lt hm1 measurable_const)
  have hs0 := (measurableSet_lt hm1 (measurable_const (a := (8 / 10 : ℝ)))).union
    ((measurableSet_lt (measurable_const (a := (232 / 10 : ℝ))) hm1).union
      (measurableSet_lt (measurable_const (a := (8 : ℝ))) hm0))
  have hs1 := (measurableSet_lt hm0 (measurable_const (a := (61 / 10 : ℝ)))).inter
    ((hIco (16 / 10) (36 / 10)).union (hIco (188 / 10) (212 / 10)))
  have hs2 := (measurableSet_lt hm0 (measurable_const (a := (61 / 10 : ℝ)))).inter
    (hIco (36 / 10) (188 / 10))
  have hs3 := (measurableSet_le (measurable_const (a := (61 / 10 : ℝ))) hm0).inter
    ((measurableSet_lt hm0 (measurable_const (a := (65 / 10 : ℝ)))).inter
      (measurableSet_lt hm1 (measurable_const (a := (212 / 10 : ℝ)))))
  have hmeas : Measurable batteryMaterial := by
    rw [batteryMaterial_def]
    exact Measurable.ite hs0 measurable_const (Measurable.ite hs1 measurable_const
      (Measurable.ite hs2 measurable_const (Measurable.ite hs3 measurable_const measurable_const)))
  exact hmeas (measurableSet_singleton i)

/-- Principal horizontal diffusivity values `κξ` for the five battery materials. -/
def batteryKappaXi : Fin 5 → ℝ := ![25, 7, 5, 1 / 5, 1 / 20]
/-- Transverse vertical diffusivity values `κη` for the five battery materials. -/
def batteryKappaEta : Fin 5 → ℝ := ![25, 4 / 5, 1 / 100000, 1 / 5, 1 / 20]
/-- Volumetric heat-source forcing values `f` for the five battery materials. -/
def batteryForcingVal : Fin 5 → ℝ := ![0, 0, 1, 1, 0]

theorem batteryKappaXi_def : batteryKappaXi = ![25, 7, 5, 1 / 5, 1 / 20] := by rfl
theorem batteryKappaEta_def : batteryKappaEta = ![25, 4 / 5, 1 / 100000, 1 / 5, 1 / 20] := by rfl
theorem batteryForcingVal_def : batteryForcingVal = ![0, 0, 1, 1, 0] := by rfl

theorem batteryAnisotropyRatio_eq (i : Fin 5) :
    anisotropyRatio (batteryKappaXi i) (batteryKappaEta i) =
      (![1, 35 / 4, 500000, 1, 1] : Fin 5 → ℝ) i := by
  fin_cases i <;> norm_num [anisotropyRatio_def, batteryKappaXi_def, batteryKappaEta_def]

/-- Spatially varying piecewise-constant diffusivity tensor field `κ(x)` for the battery model. -/
def batteryDiffusivity (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  anisoDiffTensor (batteryKappaXi (batteryMaterial x)) (batteryKappaEta (batteryMaterial x)) 0

theorem batteryDiffusivity_def :
    batteryDiffusivity = fun x : EuclideanSpace ℝ (Fin 2) ↦
      anisoDiffTensor (batteryKappaXi (batteryMaterial x))
        (batteryKappaEta (batteryMaterial x)) 0 := by rfl

@[simp, grind =] theorem batteryDiffusivity_apply (x : EuclideanSpace ℝ (Fin 2)) :
    batteryDiffusivity x =
      Matrix.diagonal ![batteryKappaXi (batteryMaterial x),
        batteryKappaEta (batteryMaterial x)] := by
  change anisoDiffTensor _ _ 0 = _; rw [anisoDiffTensor_zero_angle]

/-- Spatially varying piecewise-constant source field `f(x)` for the battery model. -/
def batteryForcing (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ :=
  fun _ ↦ batteryForcingVal (batteryMaterial x)

theorem batteryForcing_def :
    batteryForcing = fun (x : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦
      batteryForcingVal (batteryMaterial x) := by rfl

@[simp, grind =] theorem batteryForcing_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    batteryForcing x j = batteryForcingVal (batteryMaterial x) := by rfl

private lemma stronglyMeasurable_comp_batteryMaterial {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (g : Fin 5 → E) :
    StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ g (batteryMaterial x)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ g (batteryMaterial x)) =
      fun x ↦ ∑ i : Fin 5, Set.indicator {y | batteryMaterial y = i} (fun _ ↦ g i) x := by
    ext x; rw [Finset.sum_eq_single (batteryMaterial x)]
    · simp
    · intro i _ hi; exact Set.indicator_of_notMem (by simpa using Ne.symm hi) _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    stronglyMeasurable_const.indicator (measurableSet_batteryMaterial_eq i)

theorem aestronglyMeasurable_batteryDiffusivity :
    AEStronglyMeasurable batteryDiffusivity (volume.restrict batteryDomain) := by
  rw [batteryDiffusivity_def]
  exact (stronglyMeasurable_comp_batteryMaterial fun i ↦
    anisoDiffTensor (batteryKappaXi i) (batteryKappaEta i) 0).aestronglyMeasurable

theorem aestronglyMeasurable_batteryForcing :
    AEStronglyMeasurable batteryForcing (volume.restrict batteryDomain) := by
  rw [batteryForcing_def]
  exact (stronglyMeasurable_comp_batteryMaterial fun i ↦
    (fun _ : Fin 1 ↦ batteryForcingVal i)).aestronglyMeasurable

theorem isHermitian_batteryDiffusivity (x : EuclideanSpace ℝ (Fin 2)) :
    (batteryDiffusivity x).IsHermitian := by
  change (anisoDiffTensor _ _ 0).IsHermitian; exact isHermitian_anisoDiffTensor _ _ _

private lemma batteryKappa_bounds (i : Fin 5) :
    (1 / 100000 : ℝ) ≤ batteryKappaEta i ∧
      batteryKappaEta i ≤ batteryKappaXi i ∧ batteryKappaXi i ≤ 25 := by
  fin_cases i <;> norm_num [batteryKappaXi_def, batteryKappaEta_def]

/-- Uniform spectral bounds `(1 / 100000) ‖v‖² ≤ v ⬝ᵥ (batteryDiffusivity x *ᵥ v) ≤ 25 ‖v‖²`. -/
theorem batteryDiffusivity_quad_bounds (x : EuclideanSpace ℝ (Fin 2)) (v : Fin 2 → ℝ) :
    (1 / 100000 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (batteryDiffusivity x *ᵥ v) ∧
      v ⬝ᵥ (batteryDiffusivity x *ᵥ v) ≤ 25 * (v ⬝ᵥ v) := by
  obtain ⟨hlow_i, hmid_i, hup_i⟩ := batteryKappa_bounds (batteryMaterial x)
  have hv_nn : 0 ≤ v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_self_star_nonneg v
  have hq := anisoDiffTensor_quad_bounds hmid_i 0 v
  change _ ≤ v ⬝ᵥ (anisoDiffTensor _ _ 0 *ᵥ v) ∧ v ⬝ᵥ (anisoDiffTensor _ _ 0 *ᵥ v) ≤ _
  exact ⟨(mul_le_mul_of_nonneg_right hlow_i hv_nn).trans hq.1,
    hq.2.trans (mul_le_mul_of_nonneg_right hup_i hv_nn)⟩

/-- Mixed two-field Friedrichs' system for the five-material battery problem on `batteryDomain`. -/
def batteryEllipticSystem : TwoFieldFriedrichs 2 2 1 :=
  ellipticTwoFieldSystem batteryDomain batteryDiffusivity
    aestronglyMeasurable_batteryDiffusivity (ae_of_all _ isHermitian_batteryDiffusivity)
    ⟨1 / 100000, by norm_num, 25, by norm_num, ae_of_all _ batteryDiffusivity_quad_bounds⟩

@[simp] theorem batteryEllipticSystem_Ω : batteryEllipticSystem.Ω = batteryDomain := by rfl
@[simp] theorem batteryEllipticSystem_Gss (x : EuclideanSpace ℝ (Fin 2)) :
    batteryEllipticSystem.Gss x = (batteryDiffusivity x)⁻¹ := by rfl
@[simp] theorem batteryEllipticSystem_Gsu : batteryEllipticSystem.Gsu = 0 := by rfl
@[simp] theorem batteryEllipticSystem_Gus : batteryEllipticSystem.Gus = 0 := by rfl
@[simp] theorem batteryEllipticSystem_Guu : batteryEllipticSystem.Guu = 0 := by rfl
@[simp] theorem batteryEllipticSystem_B (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    batteryEllipticSystem.B k x = canonicalBasisColVec 2 k := by rfl
@[simp] theorem batteryEllipticSystem_C : batteryEllipticSystem.C = 0 := by rfl

theorem batteryEllipticSystem_isPartiallyCoercive :
    IsPartiallyCoercive batteryEllipticSystem :=
  ellipticTwoFieldSystem_isPartiallyCoercive _ _ _ _ _

theorem batteryEllipticSystem_hasConstantBAndZeroOffDiagG :
    HasConstantBAndZeroOffDiagG batteryEllipticSystem :=
  ellipticTwoFieldSystem_hasConstantBAndZeroOffDiagG _ _ _ _ _

/-- Enumeration of the four outer boundary sides of the rectangular battery domain. -/
inductive BatterySide where
  /-- Left vertical boundary `{x = 0}` (homogeneous Neumann). -/ | left
  /-- Top horizontal boundary `{y = 24}` (Robin). -/ | up
  /-- Right vertical boundary `{x = 8.4}` (Robin). -/ | right
  /-- Bottom horizontal boundary `{y = 0}` (Robin). -/ | bottom
  deriving DecidableEq, Repr

instance instNontrivialBatterySide : Nontrivial BatterySide :=
  ⟨⟨.left, .up, BatterySide.noConfusion⟩⟩

/-- Robin transfer coefficient `c_R` on each side of the battery boundary. -/
def batteryRobinCoeff : BatterySide → ℝ | .left => 0 | .up => 1 | .right => 2 | .bottom => 3
/-- Prescribed Neumann/Robin right-hand-side data `g` on each side of the battery boundary. -/
def batteryBdryVal : BatterySide → ℝ | .left => 0 | .up => 3 | .right => 2 | .bottom => 1
/-- Boundary condition kind on each side of the battery boundary. -/
def batteryBdryKind : BatterySide → BdryKind
  | .left => .neumann | .up => .robin | .right => .robin | .bottom => .robin

@[simp] theorem batteryRobinCoeff_left : batteryRobinCoeff .left = 0 := by rfl
@[simp] theorem batteryRobinCoeff_up : batteryRobinCoeff .up = 1 := by rfl
@[simp] theorem batteryRobinCoeff_right : batteryRobinCoeff .right = 2 := by rfl
@[simp] theorem batteryRobinCoeff_bottom : batteryRobinCoeff .bottom = 3 := by rfl
@[simp] theorem batteryBdryVal_left : batteryBdryVal .left = 0 := by rfl
@[simp] theorem batteryBdryVal_up : batteryBdryVal .up = 3 := by rfl
@[simp] theorem batteryBdryVal_right : batteryBdryVal .right = 2 := by rfl
@[simp] theorem batteryBdryVal_bottom : batteryBdryVal .bottom = 1 := by rfl
@[simp] theorem batteryBdryKind_left : batteryBdryKind .left = .neumann := by rfl
@[simp] theorem batteryBdryKind_up : batteryBdryKind .up = .robin := by rfl
@[simp] theorem batteryBdryKind_right : batteryBdryKind .right = .robin := by rfl
@[simp] theorem batteryBdryKind_bottom : batteryBdryKind .bottom = .robin := by rfl

theorem batteryRobinCoeff_nonneg (s : BatterySide) : 0 ≤ batteryRobinCoeff s := by
  cases s <;> norm_num

theorem batteryBdryOp_isAdmissible (s : BatterySide) {n : Fin 2 → ℝ} (hn : n ≠ 0) :
    IsAdmissibleBdryOp (ellipticBoundaryOp n)
      (twoFieldBdryOp (-1) (Matrix.replicateCol (Fin 1) n)
        ((2 * batteryRobinCoeff s) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) :=
  ellipticTwoFieldSystem_isAdmissibleBdryOp (Or.inr rfl) (batteryRobinCoeff_nonneg s) hn

end BatteryModel

/-! ### 3. Steady Linear Advection Integrating Factors and `(HP.1)` -/

section LinearAdvectionIntegratingFactor

/-- Product rule for spatial divergence of a scalar-multiplied vector field `χ • β`. -/
theorem vecDiv_smul {d : ℕ} {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    {β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hχ : DifferentiableAt ℝ χ x) (hβ : ∀ k, DifferentiableAt ℝ (fun y ↦ β y k) x) :
    vecDiv (fun y ↦ χ y • β y) x =
      χ x * vecDiv β x + ∑ k : Fin d, fderiv ℝ χ x (EuclideanSpace.single k 1) * β x k := by
  rw [vecDiv_def, vecDiv_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : HasFDerivAt (fun y ↦ χ y * β y k)
      (χ x • fderiv ℝ (fun y ↦ β y k) x + β x k • fderiv ℝ χ x) x :=
    hχ.hasFDerivAt.mul (hβ k).hasFDerivAt
  change fderiv ℝ (fun y ↦ χ y * β y k) x (EuclideanSpace.single k 1) = _
  rw [hprod.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Continuity of `vecDiv β` when every component of `β` is `C¹`. -/
theorem continuous_vecDiv_of_contDiff {d : ℕ} {β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hβ : ∀ k, ContDiff ℝ 1 (fun y ↦ β y k)) : Continuous (vecDiv β) := by
  rw [funext (vecDiv_def β), ← continuousOn_univ]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦
    (((hβ k).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn

/-- Literal variable-velocity exponential integrating factor `χ(x) = exp(-γ (x - x₀) · β(x))`. -/
def advectionExpWeightLiteral {d : ℕ} (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (γ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-γ * ∑ j : Fin d, (x j - x₀ j) * β x j)

theorem advectionExpWeightLiteral_def {d : ℕ} (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    advectionExpWeightLiteral β γ x₀ =
      fun x ↦ Real.exp (-γ * ∑ j : Fin d, (x j - x₀ j) * β x j) := by rfl

@[simp, grind =] theorem advectionExpWeightLiteral_apply {d : ℕ}
    (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (γ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    advectionExpWeightLiteral β γ x₀ x =
      Real.exp (-γ * ∑ j : Fin d, (x j - x₀ j) * β x j) := by rfl

theorem advectionExpWeightLiteral_pos {d : ℕ} (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (γ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    0 < advectionExpWeightLiteral β γ x₀ x := by
  rw [advectionExpWeightLiteral_apply]; exact Real.exp_pos _

theorem advectionExpWeightLiteral_const {d : ℕ} (β₀ : Fin d → ℝ)
    (γ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    advectionExpWeightLiteral (fun _ ↦ β₀) γ x₀ x = advectionExpWeight β₀ γ x₀ x := by
  rw [advectionExpWeightLiteral_apply, advectionExpWeight_def]

/-- Smooth divergence-free hyperbolic saddle velocity `β(x, y) = (x - 1/2, -(y - 1/2))` on `ℝ²`. -/
def saddleVelocity (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ := ![x 0 - 1 / 2, -(x 1 - 1 / 2)]

theorem saddleVelocity_def (x : EuclideanSpace ℝ (Fin 2)) :
    saddleVelocity x = ![x 0 - 1 / 2, -(x 1 - 1 / 2)] := by rfl

@[simp, grind =] theorem saddleVelocity_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    saddleVelocity x 0 = x 0 - 1 / 2 := by rfl
@[simp, grind =] theorem saddleVelocity_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    saddleVelocity x 1 = -(x 1 - 1 / 2) := by rfl

/-- `saddleVelocity` is divergence-free everywhere on `ℝ²`. -/
theorem vecDiv_saddleVelocity (x : EuclideanSpace ℝ (Fin 2)) : vecDiv saddleVelocity x = 0 := by
  rw [vecDiv_def, Fin.sum_univ_two]
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ saddleVelocity y 0)
      (coordCLM 2 0) x := (coordCLM 2 0).hasFDerivAt.sub_const (1 / 2 : ℝ)
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ saddleVelocity y 1)
      (-(coordCLM 2 1)) x := ((coordCLM 2 1).hasFDerivAt.sub_const (1 / 2 : ℝ)).neg
  rw [hd0.fderiv, hd1.fderiv, neg_apply]; simp [coordCLM]

/-- On every facet `f` of `unitSquareCell` and `x ∈ unitSquareCell.facet f`,
`saddleVelocity x ⬝ᵥ unitSquareCell.normal f ≠ 0`. -/
theorem saddleVelocity_dot_normal_ne_zero (f : Fin unitSquareCell.numFacets)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareCell.facet f) :
    saddleVelocity x ⬝ᵥ unitSquareCell.normal f ≠ 0 := by
  obtain ⟨s, rfl, hfacet⟩ := exists_unitSquareFacet f
  rw [hfacet] at hx; rw [normal_unitSquareCell]
  rcases s with k | k <;> fin_cases k <;> simp only [Set.mem_ofPred_eq] at hx
  · rw [TauCeti.polyhedronBoxNormal_inl]; simp [dotProduct, PiLp.single_apply, hx.1]; norm_num
  · rw [TauCeti.polyhedronBoxNormal_inl]; simp [dotProduct, PiLp.single_apply, hx.1]; norm_num
  · rw [TauCeti.polyhedronBoxNormal_inr]; simp [dotProduct, PiLp.single_apply, hx.1]
  · rw [TauCeti.polyhedronBoxNormal_inr]; simp [dotProduct, PiLp.single_apply, hx.1]

/-- **Counterexample to literal variable-velocity integrating-factor coercivity**: for every
`γ : ℝ` and `x₀ : EuclideanSpace ℝ (Fin 2)`, `advectionExpWeightLiteral saddleVelocity γ x₀ •
saddleVelocity` fails uniform divergence coercivity on `unitSquareCell.openSet`. -/
theorem not_coercive_advectionExpWeightLiteral_saddleVelocity (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ μ₀ > 0, ∀ᵐ x ∂volume.restrict unitSquareCell.openSet,
      2 * μ₀ ≤ vecDiv (fun y ↦ advectionExpWeightLiteral saddleVelocity γ x₀ y •
        saddleVelocity y) x := by
  rintro ⟨μ₀, hμ₀, hae⟩
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ := advectionExpWeightLiteral saddleVelocity γ x₀
  let βt : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun y ↦ χ y • saddleVelocity y
  have hc0 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := (coordCLM 2 0).contDiff
  have hc1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) := (coordCLM 2 1).contDiff
  have hχ_cd : ContDiff ℝ 1 χ := by
    have heq : χ = fun y ↦ Real.exp (-γ * ((y 0 - x₀ 0) * (y 0 - 1 / 2) +
        (y 1 - x₀ 1) * -(y 1 - 1 / 2))) := by ext y; simp [χ, Fin.sum_univ_two]
    rw [heq]
    exact (contDiff_const.mul (((hc0.sub contDiff_const).mul (hc0.sub contDiff_const)).add
      ((hc1.sub contDiff_const).mul (hc1.sub contDiff_const).neg))).exp
  have hβ_cd : ∀ k : Fin 2, ContDiff ℝ 1 (fun y ↦ saddleVelocity y k) := fun k ↦ by
    fin_cases k
    · exact hc0.sub contDiff_const
    · exact (hc1.sub contDiff_const).neg
  have hcont : Continuous (vecDiv βt) :=
    continuous_vecDiv_of_contDiff fun k ↦ hχ_cd.mul (hβ_cd k)
  let xc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hxc_mem : xc ∈ unitSquareCell.openSet := by
    rw [openSet_unitSquareCell]; simp [xc]; norm_num
  have hdiv_xc : vecDiv βt xc = 0 := by
    rw [vecDiv_smul (hχ_cd.differentiable one_ne_zero xc)
      (fun k ↦ (hβ_cd k).differentiable one_ne_zero xc), vecDiv_saddleVelocity, mul_zero, zero_add]
    simp [Fin.sum_univ_two, xc]
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    unitSquareCell.openSet ∩ {x | vecDiv βt x < 2 * μ₀}
  have hV_open : IsOpen V :=
    unitSquareCell.isOpen_openSet.inter (isOpen_lt hcont continuous_const)
  have hxc_lt : vecDiv βt xc < 2 * μ₀ := by rw [hdiv_xc]; positivity
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨xc, hxc_mem, hxc_lt⟩
  have hae_V : ∀ᵐ x ∂volume.restrict V, 2 * μ₀ ≤ vecDiv βt x :=
    hae.filter_mono (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl))
  have hneBot : (ae (volume.restrict V)).NeBot :=
    MeasureTheory.ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hV_pos.ne')
  obtain ⟨x, hge, hmem⟩ := (hae_V.and (ae_restrict_mem hV_open.measurableSet)).exists
  have hlt : vecDiv βt x < 2 * μ₀ := hmem.2
  linarith

/-- Variable-speed advection velocity `β(x, y) = (1 + sin(π y), 2)` for the hyperbolic benchmark. -/
def hp1Velocity (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ := ![1 + Real.sin (Real.pi * x 1), 2]

theorem hp1Velocity_def (x : EuclideanSpace ℝ (Fin 2)) :
    hp1Velocity x = ![1 + Real.sin (Real.pi * x 1), 2] := by rfl

@[simp, grind =] theorem hp1Velocity_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    hp1Velocity x 0 = 1 + Real.sin (Real.pi * x 1) := by rfl
@[simp, grind =] theorem hp1Velocity_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    hp1Velocity x 1 = 2 := by rfl

private lemma hasFDerivAt_hp1Velocity_zero (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ hp1Velocity y 0)
      (Real.cos (Real.pi * x 1) • (Real.pi • coordCLM 2 1)) x := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * y 1)
      (Real.pi • coordCLM 2 1) x := by
    simpa [smul_eq_mul] using (coordCLM 2 1).hasFDerivAt.const_mul Real.pi
  exact hlin.sin.const_add (1 : ℝ)

theorem vecDiv_hp1Velocity (x : EuclideanSpace ℝ (Fin 2)) : vecDiv hp1Velocity x = 0 := by
  rw [vecDiv_def, Fin.sum_univ_two, (hasFDerivAt_hp1Velocity_zero x).fderiv]
  have hc2 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ hp1Velocity y 1) = fun _ ↦ (2 : ℝ) := by ext; rfl
  rw [hc2, fderiv_const_apply]; simp [smul_apply]

/-- Exact divergence of `advectionExpWeightLiteral hp1Velocity γ 0 • hp1Velocity`. -/
theorem vecDiv_advectionExpWeightLiteral_hp1Velocity (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vecDiv (fun y ↦ advectionExpWeightLiteral hp1Velocity γ 0 y • hp1Velocity y) x =
      -(hp1Velocity x ⬝ᵥ hp1Velocity x) * γ * advectionExpWeightLiteral hp1Velocity γ 0 x -
        2 * Real.pi * γ * x 0 * Real.cos (Real.pi * x 1) *
          advectionExpWeightLiteral hp1Velocity γ 0 x := by
  let χ := advectionExpWeightLiteral hp1Velocity γ 0
  have hp0' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * hp1Velocity y 0)
      (x 0 • (Real.cos (Real.pi * x 1) • (Real.pi • coordCLM 2 1)) +
        hp1Velocity x 0 • coordCLM 2 0) x :=
    (coordCLM 2 0).hasFDerivAt.mul (hasFDerivAt_hp1Velocity_zero x)
  have hp1' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 * 2)
      ((2 : ℝ) • coordCLM 2 1) x := by
    convert (coordCLM 2 1).hasFDerivAt.mul_const (2 : ℝ) using 1; ext v; simp [mul_comm]
  have harg : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ -γ * (y 0 * hp1Velocity y 0 + y 1 * 2))
      ((-γ) • ((x 0 • (Real.cos (Real.pi * x 1) • (Real.pi • coordCLM 2 1)) +
        hp1Velocity x 0 • coordCLM 2 0) + (2 : ℝ) • coordCLM 2 1)) x := by
    simpa [smul_eq_mul] using (hp0'.add hp1').const_mul (-γ)
  have hχ_eq : χ = fun y ↦ Real.exp (-γ * (y 0 * hp1Velocity y 0 + y 1 * 2)) := by
    ext y; simp [χ, Fin.sum_univ_two]
  have hχ_fd : HasFDerivAt χ
      (χ x • ((-γ) • ((x 0 • (Real.cos (Real.pi * x 1) • (Real.pi • coordCLM 2 1)) +
        hp1Velocity x 0 • coordCLM 2 0) + (2 : ℝ) • coordCLM 2 1))) x := by
    have hexp := harg.exp; rw [← hχ_eq, ← congrFun hχ_eq x] at hexp; exact hexp
  have hβ_diff : ∀ k : Fin 2, DifferentiableAt ℝ (fun y ↦ hp1Velocity y k) x := fun k ↦ by
    fin_cases k
    · exact (hasFDerivAt_hp1Velocity_zero x).differentiableAt
    · exact differentiableAt_const (2 : ℝ)
  rw [vecDiv_smul hχ_fd.differentiableAt hβ_diff, vecDiv_hp1Velocity, mul_zero, zero_add,
    Fin.sum_univ_two, hχ_fd.fderiv]
  simp only [χ, smul_apply, add_apply, smul_eq_mul, dotProduct, Fin.sum_univ_two,
    hp1Velocity_apply_zero, hp1Velocity_apply_one, advectionExpWeightLiteral_apply,
    neg_mul, Fin.isValue]
  rw [show coordCLM 2 0 (EuclideanSpace.single 0 1) = 1 by simp [coordCLM],
    show coordCLM 2 0 (EuclideanSpace.single 1 1) = 0 by simp [coordCLM],
    show coordCLM 2 1 (EuclideanSpace.single 0 1) = 0 by simp [coordCLM],
    show coordCLM 2 1 (EuclideanSpace.single 1 1) = 1 by simp [coordCLM]]; ring

/-- **Refutation of the literal variable-velocity divergence formula on `hp1Velocity`**. -/
theorem not_literal_div_formula_hp1Velocity :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let γ : ℝ := -1
    vecDiv (fun y ↦ advectionExpWeightLiteral hp1Velocity γ 0 y • hp1Velocity y) x ≠
      advectionExpWeightLiteral hp1Velocity γ 0 x * vecDiv hp1Velocity x -
        (hp1Velocity x ⬝ᵥ hp1Velocity x) * γ * advectionExpWeightLiteral hp1Velocity γ 0 x := by
  intro x γ hEq
  rw [vecDiv_advectionExpWeightLiteral_hp1Velocity, vecDiv_hp1Velocity, mul_zero, zero_sub] at hEq
  have hextra : 2 * Real.pi * γ * x 0 * Real.cos (Real.pi * x 1) *
      advectionExpWeightLiteral hp1Velocity γ 0 x = 0 := by linarith
  have hval : 2 * Real.pi * γ * x 0 * Real.cos (Real.pi * x 1) *
      advectionExpWeightLiteral hp1Velocity γ 0 x =
        -2 * Real.pi * advectionExpWeightLiteral hp1Velocity γ 0 x := by simp [x, γ]
  rw [hval] at hextra
  nlinarith [Real.pi_pos, advectionExpWeightLiteral_pos hp1Velocity γ 0 x]

/-- Directional integrating-factor transformed velocity `β̃_η(x) = exp(-γ (x - x₀) · η) β(x)`. -/
def advectionDirTransformedVel {d : ℕ} (η : Fin d → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun k ↦ advectionExpWeight η γ x₀ x * β x k

theorem advectionDirTransformedVel_def {d : ℕ} (η : Fin d → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :
    advectionDirTransformedVel η γ x₀ β =
      fun x k ↦ advectionExpWeight η γ x₀ x * β x k := by rfl

@[simp, grind =] theorem advectionDirTransformedVel_apply {d : ℕ} (η : Fin d → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    advectionDirTransformedVel η γ x₀ β x k = advectionExpWeight η γ x₀ x * β x k := by rfl

private lemma hasFDerivAt_advectionExpWeight {d : ℕ} (η : Fin d → ℝ) (γ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (advectionExpWeight η γ x₀)
      (advectionExpWeight η γ x₀ x • ((-γ) • innerSL ℝ (WithLp.toLp 2 η))) x := by
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 η
  have hinner_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      (∑ j : Fin d, (y j - x₀ j) * η j) = @inner ℝ _ _ b y - @inner ℝ _ _ b x₀ := fun y ↦ by
    simp only [b, PiLp.inner_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
  have hlin : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ -γ * (@inner ℝ _ _ b y - @inner ℝ _ _ b x₀))
      ((-γ) • innerSL ℝ b) x := by
    convert ((innerSL ℝ b).hasFDerivAt.sub_const (@inner ℝ _ _ b x₀)).const_mul (-γ) using 1
    ext y; simp
  have hfun : advectionExpWeight η γ x₀ =
      fun y ↦ Real.exp (-γ * (@inner ℝ _ _ b y - @inner ℝ _ _ b x₀)) := by
    ext y; rw [advectionExpWeight_def, hinner_eq y]
  rw [hfun]; simpa only [advectionExpWeight_def, hinner_eq x] using hlin.exp

/-- **Exact product-rule divergence for the directional integrating factor**:
`∇ · (χ_η β)(x) = χ_η(x) (∇ · β(x) - γ (β(x) · η))`. -/
theorem vecDiv_advectionDirTransformedVel {d : ℕ} (η : Fin d → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hβ : ∀ k, DifferentiableAt ℝ (fun y ↦ β y k) x) :
    vecDiv (advectionDirTransformedVel η γ x₀ β) x =
      advectionExpWeight η γ x₀ x * (vecDiv β x - γ * (β x ⬝ᵥ η)) := by
  have hfd := hasFDerivAt_advectionExpWeight η γ x₀ x
  have hsmul : advectionDirTransformedVel η γ x₀ β =
      fun y ↦ advectionExpWeight η γ x₀ y • β y := by ext y k; simp
  rw [hsmul, vecDiv_smul hfd.differentiableAt hβ, hfd.fderiv]
  have hterm : ∀ k : Fin d,
      (advectionExpWeight η γ x₀ x • (-γ) • innerSL ℝ (WithLp.toLp 2 η))
        (EuclideanSpace.single k 1) = advectionExpWeight η γ x₀ x * (-γ * η k) := fun k ↦ by
    simp [smul_apply, EuclideanSpace.inner_single_right]
  simp_rw [hterm]; simp only [dotProduct]
  have hpull : (∑ k : Fin d, advectionExpWeight η γ x₀ x * (-γ * η k) * β x k) =
      advectionExpWeight η γ x₀ x * (-γ * ∑ k : Fin d, β x k * η k) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpull]; ring

private lemma advectionExpWeight_ae_bounds {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) (η : Fin d → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (cmin cmax : ℝ), 0 < cmin ∧ 0 < cmax ∧ ∀ᵐ x ∂volume.restrict Ω,
      cmin ≤ advectionExpWeight η γ x₀ x ∧ advectionExpWeight η γ x₀ x ≤ cmax := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΩ.closure
  let S : ℝ := ∑ j : Fin d, |η j|
  let M : ℝ := |γ| * ((R + ‖x₀‖) * S)
  refine ⟨Real.exp (-M), Real.exp M, Real.exp_pos (-M), Real.exp_pos M, ?_⟩
  refine (ae_restrict_of_forall_mem isClosed_closure.measurableSet fun x hx ↦ ?_).filter_mono
    (ae_mono (Measure.restrict_mono subset_closure le_rfl))
  have hsum : |∑ j : Fin d, (x j - x₀ j) * η j| ≤ (R + ‖x₀‖) * S := by
    calc |∑ j : Fin d, (x j - x₀ j) * η j|
        ≤ ∑ j : Fin d, |(x j - x₀ j) * η j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, (R + ‖x₀‖) * |η j| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          have h1 : |x j - x₀ j| ≤ ‖x - x₀‖ := by
            simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) j
          exact mul_le_mul_of_nonneg_right
            (h1.trans ((norm_sub_le x x₀).trans (add_le_add (hR x hx) le_rfl))) (abs_nonneg _)
      _ = (R + ‖x₀‖) * S := by rw [← Finset.mul_sum]
  have hle := abs_le.mp (show |-γ * ∑ j : Fin d, (x j - x₀ j) * η j| ≤ M by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hsum (abs_nonneg γ))
  rw [advectionExpWeight_def]
  exact ⟨Real.exp_le_exp.mpr hle.1, Real.exp_le_exp.mpr hle.2⟩

section VarAdvectionSystem

variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : Bornology.IsBounded Ω)
  (η : Fin d → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
  (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
  (hβ_meas : AEStronglyMeasurable β (volume.restrict Ω))
  (hβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖β x‖ ≤ C)
  (hdivβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, |vecDiv β x| ≤ C)
  (hβ_diff : ∀ᵐ x ∂volume.restrict Ω, ∀ k, DifferentiableAt ℝ (fun y ↦ β y k) x)

/-- Exponentially transformed one-field Friedrichs' system `u = χ_η ũ` for variable-speed steady
linear advection on a bounded domain `Ω`. -/
def advectionVarTransformedOneFieldSystem : OneFieldFriedrichs d (Fin 1) :=
  advectionOneFieldSystem Ω (advectionDirTransformedVel η γ x₀ β)
    (by
      have hχ_cont : Continuous (advectionExpWeight η γ x₀) :=
        Differentiable.continuous fun x ↦ (hasFDerivAt_advectionExpWeight η γ x₀ x).differentiableAt
      have hsmul : advectionDirTransformedVel η γ x₀ β =
          fun x ↦ advectionExpWeight η γ x₀ x • β x := by ext x k; simp
      rw [hsmul]; exact hχ_cont.aestronglyMeasurable.smul hβ_meas)
    (by
      obtain ⟨cmin, cmax, hcmin_pos, hcmax_pos, hbounds⟩ := advectionExpWeight_ae_bounds hΩ η γ x₀
      obtain ⟨C, hC⟩ := hβ_bdd
      refine ⟨cmax * max C 0, ?_⟩
      filter_upwards [hbounds, hC] with x hx hxC
      have hsmul : advectionDirTransformedVel η γ x₀ β x =
          advectionExpWeight η γ x₀ x • β x := by ext k; simp
      rw [hsmul, norm_smul, Real.norm_of_nonneg (hcmin_pos.le.trans hx.1)]
      exact mul_le_mul hx.2 (hxC.trans (le_max_left _ _)) (norm_nonneg _) hcmax_pos.le)
    (by
      obtain ⟨cmin, cmax, hcmin_pos, hcmax_pos, hbounds⟩ := advectionExpWeight_ae_bounds hΩ η γ x₀
      obtain ⟨Cβ, hCβ⟩ := hβ_bdd; obtain ⟨Cd, hCd⟩ := hdivβ_bdd
      let S : ℝ := ∑ k : Fin d, |η k|
      refine ⟨cmax * (max Cd 0 + |γ| * (max Cβ 0 * S)), ?_⟩
      filter_upwards [hbounds, hCβ, hCd, hβ_diff] with x hx hxβ hxd hxdiff
      rw [vecDiv_advectionDirTransformedVel η γ x₀ hxdiff, abs_mul,
        abs_of_nonneg (hcmin_pos.le.trans hx.1)]
      have hdot : |β x ⬝ᵥ η| ≤ max Cβ 0 * S := by
        calc |β x ⬝ᵥ η| ≤ ∑ k : Fin d, |β x k * η k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin d, max Cβ 0 * |η k| := Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (((norm_le_pi_norm (β x) k).trans hxβ).trans (le_max_left _ _)) (abs_nonneg _)
          _ = max Cβ 0 * S := by rw [← Finset.mul_sum]
      have hsub : |vecDiv β x - γ * (β x ⬝ᵥ η)| ≤ max Cd 0 + |γ| * (max Cβ 0 * S) :=
        (abs_sub _ _).trans (by
          rw [abs_mul]
          exact add_le_add (hxd.trans (le_max_left _ _))
            (mul_le_mul_of_nonneg_left hdot (abs_nonneg _)))
      exact mul_le_mul hx.2 hsub (abs_nonneg _) hcmax_pos.le)

@[simp] theorem advectionVarTransformedOneFieldSystem_Ω :
    (advectionVarTransformedOneFieldSystem Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd hβ_diff).Ω =
      Ω := by rfl
@[simp] theorem advectionVarTransformedOneFieldSystem_G (x : EuclideanSpace ℝ (Fin d)) :
    (advectionVarTransformedOneFieldSystem Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd hβ_diff).G x =
      0 := by rfl
@[simp] theorem advectionVarTransformedOneFieldSystem_A (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (advectionVarTransformedOneFieldSystem Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd hβ_diff).A k x =
      (advectionExpWeight η γ x₀ x * β x k) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- **Sharp directional integrating-factor coercivity**: when `γ < 0`, `0 ≤ vecDiv β` a.e., and
`β x ⬝ᵥ η ≥ c₀ > 0` a.e. on `Ω`, `advectionVarTransformedOneFieldSystem` is `IsFullyCoercive`. -/
theorem advectionVarTransformedOneFieldSystem_isFullyCoercive (hγ : γ < 0)
    (hdivβ_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ vecDiv β x)
    (hβ_dir : ∃ c₀ > 0, ∀ᵐ x ∂volume.restrict Ω, c₀ ≤ β x ⬝ᵥ η) :
    IsFullyCoercive
      (advectionVarTransformedOneFieldSystem Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd hβ_diff) := by
  obtain ⟨cmin, _, hcmin_pos, _, hbounds⟩ := advectionExpWeight_ae_bounds hΩ η γ x₀
  obtain ⟨c₀, hc₀, hdir⟩ := hβ_dir
  refine advectionOneFieldSystem_isFullyCoercive Ω (advectionDirTransformedVel η γ x₀ β)
    _ _ _ ⟨((-γ) * c₀ * cmin) / 2, by have := neg_pos.mpr hγ; positivity, ?_⟩
  filter_upwards [hbounds, hβ_diff, hdivβ_nn, hdir] with x hx hxdiff hdiv hdot
  rw [vecDiv_advectionDirTransformedVel η γ x₀ hxdiff]
  have hnegγ : 0 < -γ := neg_pos.mpr hγ
  have h2 : cmin * ((-γ) * c₀) ≤ advectionExpWeight η γ x₀ x * (vecDiv β x - γ * (β x ⬝ᵥ η)) :=
    mul_le_mul hx.1 (by nlinarith) (by positivity) (hcmin_pos.le.trans hx.1)
  linarith

end VarAdvectionSystem

theorem hp1Velocity_dot_e2 (x : EuclideanSpace ℝ (Fin 2)) : hp1Velocity x ⬝ᵥ ![0, 1] = 2 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- On every facet `f` of `unitSquareCell` and `x ∈ unitSquareCell.facet f`,
`hp1Velocity x ⬝ᵥ unitSquareCell.normal f ≠ 0`. -/
theorem hp1Velocity_dot_normal_ne_zero (f : Fin unitSquareCell.numFacets)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareCell.facet f) :
    hp1Velocity x ⬝ᵥ unitSquareCell.normal f ≠ 0 := by
  obtain ⟨s, rfl, hfacet⟩ := exists_unitSquareFacet f
  rw [hfacet] at hx; rw [normal_unitSquareCell]
  rcases s with k | k <;> fin_cases k
  · simp only [Set.mem_ofPred_eq] at hx; rw [TauCeti.polyhedronBoxNormal_inl]
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.2.1)
      (by nlinarith [Real.pi_pos, hx.2.2])
    simp only [dotProduct, Fin.sum_univ_two, PiLp.single_apply, hp1Velocity_apply_zero,
      hp1Velocity_apply_one]; norm_num; linarith
  · rw [TauCeti.polyhedronBoxNormal_inl]; simp [dotProduct, PiLp.single_apply]
  · simp only [Set.mem_ofPred_eq] at hx; rw [TauCeti.polyhedronBoxNormal_inr]
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.2.1)
      (by nlinarith [Real.pi_pos, hx.2.2])
    simp only [dotProduct, Fin.sum_univ_two, PiLp.single_apply, PiLp.neg_apply,
      hp1Velocity_apply_zero, hp1Velocity_apply_one]; norm_num; linarith
  · rw [TauCeti.polyhedronBoxNormal_inr]; simp [dotProduct, PiLp.single_apply]

/-- Directionally transformed one-field Friedrichs' system for `hp1Velocity` on `(0, 1)²` along
`η = (0, 1)`. -/
def hp1TransformedSystem (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    OneFieldFriedrichs 2 (Fin 1) :=
  advectionVarTransformedOneFieldSystem unitSquareCell.openSet unitSquareCell.bounded
    ![0, 1] γ x₀ hp1Velocity
    (Continuous.aestronglyMeasurable <| continuous_pi fun k ↦ by
      fin_cases k
      · exact continuous_const.add
          (Real.continuous_sin.comp (continuous_const.mul (coordCLM 2 1).continuous))
      · exact continuous_const)
    ⟨2, ae_of_all _ fun x ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k ↦ by
      fin_cases k
      · change |hp1Velocity x 0| ≤ 2; rw [hp1Velocity_apply_zero]
        have hs := abs_le.mp (Real.abs_sin_le_one (Real.pi * x 1))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |hp1Velocity x 1| ≤ 2; rw [hp1Velocity_apply_one]; norm_num⟩
    ⟨0, ae_of_all _ fun x ↦ by rw [vecDiv_hp1Velocity]; simp⟩
    (ae_of_all _ fun x k ↦ by
      fin_cases k
      · exact (hasFDerivAt_hp1Velocity_zero x).differentiableAt
      · exact differentiableAt_const (2 : ℝ))

@[simp] theorem hp1TransformedSystem_Ω (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (hp1TransformedSystem γ x₀).Ω = unitSquareCell.openSet := by rfl
@[simp] theorem hp1TransformedSystem_G (γ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    (hp1TransformedSystem γ x₀).G x = 0 := by rfl
@[simp] theorem hp1TransformedSystem_A (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    (hp1TransformedSystem γ x₀).A k x =
      (advectionExpWeight ![0, 1] γ x₀ x * hp1Velocity x k) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rfl

/-- For every `γ < 0` and `x₀`, `hp1TransformedSystem γ x₀` is `IsFullyCoercive`. -/
theorem hp1TransformedSystem_isFullyCoercive {γ : ℝ} (hγ : γ < 0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : IsFullyCoercive (hp1TransformedSystem γ x₀) :=
  advectionVarTransformedOneFieldSystem_isFullyCoercive unitSquareCell.openSet
    unitSquareCell.bounded ![0, 1] γ x₀ hp1Velocity _ _ _ _ hγ
    (ae_of_all _ fun x ↦ by rw [vecDiv_hp1Velocity])
    ⟨2, by norm_num, ae_of_all _ fun x ↦ by rw [hp1Velocity_dot_e2]⟩

/-- Discontinuous inflow Dirichlet boundary data on `{x = 0} ∪ {y = 0}` for `hp1Velocity`. -/
def hp1InflowData (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 = 0 then 1 else if x 0 ≤ 1 / 2 then Real.sin (2 * Real.pi * x 0) ^ 6 else 0

theorem hp1InflowData_def :
    hp1InflowData = fun x : EuclideanSpace ℝ (Fin 2) ↦
      if x 0 = 0 then 1 else if x 0 ≤ 1 / 2 then Real.sin (2 * Real.pi * x 0) ^ 6 else 0 := by rfl

@[simp, grind =] theorem hp1InflowData_apply (x : EuclideanSpace ℝ (Fin 2)) :
    hp1InflowData x =
      if x 0 = 0 then 1 else if x 0 ≤ 1 / 2 then Real.sin (2 * Real.pi * x 0) ^ 6 else 0 := by rfl

theorem hp1InflowData_left {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0) :
    hp1InflowData x = 1 := by simp [hx]

theorem hp1InflowData_bottom_left {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hx1 : x 0 ≤ 1 / 2) :
    hp1InflowData x = Real.sin (2 * Real.pi * x 0) ^ 6 := by
  rw [hp1InflowData_apply]; split_ifs <;> linarith

theorem hp1InflowData_bottom_right {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 / 2 ≤ x 0) :
    hp1InflowData x = 0 := by
  rw [hp1InflowData_apply]; split_ifs with h0 h1
  · linarith
  · rw [le_antisymm h1 hx, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]; norm_num
  · rfl

end LinearAdvectionIntegratingFactor

/-! ### 4. Steady Convection-Diffusion and `(HB.1)` Eriksson--Johnson Model -/

section ErikssonJohnsonModel

/-- Isotropic diffusivity field `ε • 1` for the Eriksson--Johnson convection-diffusion problem. -/
def hb1Diffusivity (ε : ℝ) : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem hb1Diffusivity_def (ε : ℝ) :
    hb1Diffusivity ε = fun _ ↦ ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

@[simp, grind =] theorem hb1Diffusivity_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hb1Diffusivity ε x = ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Vertical constant advection velocity `(0, 1)` on `ℝ²`. -/
def hb1VelocityLiteral : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun _ ↦ ![0, 1]
/-- Horizontal advection velocity `(1, 0)` aligned with `{x = 0}` inflow and `{x = 1}` outflow. -/
def hb1VelocityAligned : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun _ ↦ ![1, 0]

theorem hb1VelocityLiteral_def : hb1VelocityLiteral = fun _ ↦ ![0, 1] := by rfl
theorem hb1VelocityAligned_def : hb1VelocityAligned = fun _ ↦ ![1, 0] := by rfl

@[simp, grind =] theorem hb1VelocityLiteral_apply (x : EuclideanSpace ℝ (Fin 2)) :
    hb1VelocityLiteral x = ![0, 1] := by rfl
@[simp, grind =] theorem hb1VelocityAligned_apply (x : EuclideanSpace ℝ (Fin 2)) :
    hb1VelocityAligned x = ![1, 0] := by rfl

/-- Under `hb1VelocityLiteral = (0, 1)`, normal flux vanishes on `{x = 0}` and `{x = 1}`. -/
theorem hb1VelocityLiteral_dot_normal_left_right (x : EuclideanSpace ℝ (Fin 2)) :
    hb1VelocityLiteral x ⬝ᵥ unitSquareCell.normal (unitSquareFacet (Sum.inr 0)) = 0 ∧
      hb1VelocityLiteral x ⬝ᵥ unitSquareCell.normal (unitSquareFacet (Sum.inl 0)) = 0 := by
  rw [normal_unitSquareCell, normal_unitSquareCell,
    TauCeti.polyhedronBoxNormal_inr, TauCeti.polyhedronBoxNormal_inl]
  simp [dotProduct, PiLp.single_apply]

/-- Under `hb1VelocityAligned = (1, 0)`, `{x = 0}` is inflow (`-1`), `{x = 1}` is outflow (`1`),
and `{y = 0, 1}` are zero-flow (`0`). -/
theorem hb1VelocityAligned_dot_normal (x : EuclideanSpace ℝ (Fin 2)) :
    hb1VelocityAligned x ⬝ᵥ unitSquareCell.normal (unitSquareFacet (Sum.inr 0)) = -1 ∧
      hb1VelocityAligned x ⬝ᵥ unitSquareCell.normal (unitSquareFacet (Sum.inl 0)) = 1 ∧
      hb1VelocityAligned x ⬝ᵥ unitSquareCell.normal (unitSquareFacet (Sum.inr 1)) = 0 ∧
      hb1VelocityAligned x ⬝ᵥ unitSquareCell.normal (unitSquareFacet (Sum.inl 1)) = 0 := by
  repeat rw [normal_unitSquareCell]
  rw [TauCeti.polyhedronBoxNormal_inr, TauCeti.polyhedronBoxNormal_inl,
    TauCeti.polyhedronBoxNormal_inr, TauCeti.polyhedronBoxNormal_inl]
  simp [dotProduct, PiLp.single_apply]

/-- Discontinuous inflow profile `u₀(y) = (y - 1)²` for `y > 1 / 2` and `-y²` for `y ≤ 1 / 2`. -/
def hb1InflowProfile (y : ℝ) : ℝ := if y > 1 / 2 then (y - 1) ^ 2 else -(y ^ 2)

theorem hb1InflowProfile_def :
    hb1InflowProfile = fun y : ℝ ↦ if y > 1 / 2 then (y - 1) ^ 2 else -(y ^ 2) := by rfl

@[simp, grind =] theorem hb1InflowProfile_apply (y : ℝ) :
    hb1InflowProfile y = if y > 1 / 2 then (y - 1) ^ 2 else -(y ^ 2) := by rfl

/-- Transverse separation parameter `σ_i = ε i² π²` for mode `i : ℕ`. -/
def hb1Sigma (ε : ℝ) (i : ℕ) : ℝ := ε * (i : ℝ) ^ 2 * Real.pi ^ 2
/-- Positive spatial decay rate `s₁ = (1 + √(1 + 4 ε σ_i)) / (2 ε)`. -/
def hb1Lambda1 (ε : ℝ) (i : ℕ) : ℝ := (1 + Real.sqrt (1 + 4 * ε * hb1Sigma ε i)) / (2 * ε)
/-- Nonpositive spatial decay rate `s₂ = (1 - √(1 + 4 ε σ_i)) / (2 ε)`. -/
def hb1Lambda2 (ε : ℝ) (i : ℕ) : ℝ := (1 - Real.sqrt (1 + 4 * ε * hb1Sigma ε i)) / (2 * ε)

theorem hb1Sigma_def (ε : ℝ) (i : ℕ) : hb1Sigma ε i = ε * (i : ℝ) ^ 2 * Real.pi ^ 2 := by rfl
theorem hb1Lambda1_def (ε : ℝ) (i : ℕ) :
    hb1Lambda1 ε i = (1 + Real.sqrt (1 + 4 * ε * hb1Sigma ε i)) / (2 * ε) := by rfl
theorem hb1Lambda2_def (ε : ℝ) (i : ℕ) :
    hb1Lambda2 ε i = (1 - Real.sqrt (1 + 4 * ε * hb1Sigma ε i)) / (2 * ε) := by rfl

private lemma hb1_sqrt_sq (ε : ℝ) (i : ℕ) :
    Real.sqrt (1 + 4 * ε * hb1Sigma ε i) ^ 2 = 1 + 4 * ε ^ 2 * (i : ℝ) ^ 2 * Real.pi ^ 2 := by
  rw [hb1Sigma_def, Real.sq_sqrt (by
    have : 0 ≤ (2 * ε * (i : ℝ) * Real.pi) ^ 2 := sq_nonneg _; linarith)]; ring

/-- Characteristic quadratic equation `ε s₁² - s₁ - ε i² π² = 0` when `ε ≠ 0`. -/
theorem hb1Lambda1_char_eq {ε : ℝ} (hε : ε ≠ 0) (i : ℕ) :
    ε * hb1Lambda1 ε i ^ 2 - hb1Lambda1 ε i - ε * (i : ℝ) ^ 2 * Real.pi ^ 2 = 0 := by
  let r : ℝ := Real.sqrt (1 + 4 * ε * hb1Sigma ε i)
  change ε * ((1 + r) / (2 * ε)) ^ 2 - (1 + r) / (2 * ε) - ε * (i : ℝ) ^ 2 * Real.pi ^ 2 = 0
  field_simp [hε]; linear_combination hb1_sqrt_sq ε i

/-- Characteristic quadratic equation `ε s₂² - s₂ - ε i² π² = 0` when `ε ≠ 0`. -/
theorem hb1Lambda2_char_eq {ε : ℝ} (hε : ε ≠ 0) (i : ℕ) :
    ε * hb1Lambda2 ε i ^ 2 - hb1Lambda2 ε i - ε * (i : ℝ) ^ 2 * Real.pi ^ 2 = 0 := by
  let r : ℝ := Real.sqrt (1 + 4 * ε * hb1Sigma ε i)
  change ε * ((1 - r) / (2 * ε)) ^ 2 - (1 - r) / (2 * ε) - ε * (i : ℝ) ^ 2 * Real.pi ^ 2 = 0
  field_simp [hε]; linear_combination hb1_sqrt_sq ε i

theorem hb1Lambda2_lt_hb1Lambda1 {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    hb1Lambda2 ε i < hb1Lambda1 ε i := by
  rw [hb1Lambda1_def, hb1Lambda2_def]
  have hrad_pos : 0 < Real.sqrt (1 + 4 * ε * hb1Sigma ε i) := by
    rw [hb1Sigma_def]; refine Real.sqrt_pos.mpr ?_
    have : 0 ≤ (2 * ε * (i : ℝ) * Real.pi) ^ 2 := sq_nonneg _; linarith
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem hb1_exp_denom_ne_zero {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    Real.exp (-hb1Lambda2 ε i) - Real.exp (-hb1Lambda1 ε i) ≠ 0 :=
  sub_ne_zero.mpr (Real.exp_injective.ne (neg_lt_neg (hb1Lambda2_lt_hb1Lambda1 hε i)).ne')

/-- Unnormalized exponential-cosine separation mode `exp(s (x - 1)) cos(i π y)`. -/
def hb1RawMode (s : ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (s * (x 0 - 1)) * Real.cos ((i : ℝ) * Real.pi * x 1)

theorem hb1RawMode_def (s : ℝ) (i : ℕ) :
    hb1RawMode s i = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (s * (x 0 - 1)) * Real.cos ((i : ℝ) * Real.pi * x 1) := by rfl

@[simp, grind =] theorem hb1RawMode_apply (s : ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    hb1RawMode s i x = Real.exp (s * (x 0 - 1)) * Real.cos ((i : ℝ) * Real.pi * x 1) := by rfl

private lemma partialDeriv_sep2 {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1)) =
        (fun y ↦ deriv f (y 0) * g (y 1)) ∧
      partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1)) =
        (fun y ↦ f (y 0) * deriv g (y 1)) := by
  have hfd (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1))
        (f (x 0) • (deriv g (x 1) • coordCLM 2 1) +
          g (x 1) • (deriv f (x 0) • coordCLM 2 0)) x :=
    ((hf (x 0)).hasDerivAt.comp_hasFDerivAt x (coordCLM 2 0).hasFDerivAt).mul
      ((hg (x 1)).hasDerivAt.comp_hasFDerivAt x (coordCLM 2 1).hasFDerivAt)
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
    { rw [partialDeriv_def, (hfd x).fderiv]; simp [add_apply, smul_apply, mul_comm] }

private lemma deriv_exp_shift (s : ℝ) :
    deriv (fun t : ℝ ↦ Real.exp (s * (t - 1))) = fun t ↦ s * Real.exp (s * (t - 1)) := by
  ext t
  exact (((hasDerivAt_id' t).sub_const (1 : ℝ)).const_mul s).exp.deriv.trans (by ring)

private lemma deriv_cos_freq (a : ℝ) :
    deriv (fun t : ℝ ↦ Real.cos (a * t)) = fun t ↦ -a * Real.sin (a * t) := by
  ext t; simpa [mul_comm, neg_mul] using ((hasDerivAt_id' t).const_mul a).cos.deriv

private lemma deriv_sin_freq (a : ℝ) :
    deriv (fun t : ℝ ↦ Real.sin (a * t)) = fun t ↦ a * Real.cos (a * t) := by
  ext t; simpa [mul_comm] using ((hasDerivAt_id' t).const_mul a).sin.deriv

private lemma partialDeriv_zero_hb1RawMode (s : ℝ) (i : ℕ) :
    partialDeriv 0 (hb1RawMode s i) = fun x ↦ s * hb1RawMode s i x := by
  have h := (partialDeriv_sep2 (f := fun t ↦ Real.exp (s * (t - 1)))
    (g := fun t ↦ Real.cos (((i : ℝ) * Real.pi) * t)) (by fun_prop) (by fun_prop)).1
  rw [hb1RawMode_def]; convert h using 1; ext x; rw [deriv_exp_shift]; simp; ring

private lemma partialDeriv_zero_zero_hb1RawMode (s : ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 (partialDeriv 0 (hb1RawMode s i)) x = s ^ 2 * hb1RawMode s i x := by
  have h := (partialDeriv_sep2 (f := fun t ↦ s * Real.exp (s * (t - 1)))
    (g := fun t ↦ Real.cos (((i : ℝ) * Real.pi) * t)) (by fun_prop) (by fun_prop)).1
  rw [partialDeriv_zero_hb1RawMode]
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ s * hb1RawMode s i y) =
      fun y ↦ (s * Real.exp (s * (y 0 - 1))) * Real.cos (((i : ℝ) * Real.pi) * y 1) := by
    ext y; simp [hb1RawMode_apply]; ring
  rw [heq, congrFun h x, deriv_const_mul _ (by fun_prop), deriv_exp_shift]
  simp [hb1RawMode_apply]; ring

private lemma partialDeriv_one_hb1RawMode (s : ℝ) (i : ℕ) :
    partialDeriv 1 (hb1RawMode s i) = fun x ↦
      -((i : ℝ) * Real.pi) * Real.exp (s * (x 0 - 1)) * Real.sin ((i : ℝ) * Real.pi * x 1) := by
  have h := (partialDeriv_sep2 (f := fun t ↦ Real.exp (s * (t - 1)))
    (g := fun t ↦ Real.cos (((i : ℝ) * Real.pi) * t)) (by fun_prop) (by fun_prop)).2
  rw [hb1RawMode_def]; convert h using 1; ext x; rw [deriv_cos_freq]; ring

private lemma partialDeriv_one_one_hb1RawMode (s : ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 1 (partialDeriv 1 (hb1RawMode s i)) x =
      -((i : ℝ) * Real.pi) ^ 2 * hb1RawMode s i x := by
  let a : ℝ := (i : ℝ) * Real.pi
  have h := (partialDeriv_sep2 (f := fun t ↦ Real.exp (s * (t - 1)))
    (g := fun t ↦ -a * Real.sin (a * t)) (by fun_prop) (by fun_prop)).2
  rw [partialDeriv_one_hb1RawMode]
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -a * Real.exp (s * (y 0 - 1)) * Real.sin (a * y 1))
      = fun y ↦ Real.exp (s * (y 0 - 1)) * (-a * Real.sin (a * y 1)) := by ext y; ring
  rw [heq, congrFun h x, deriv_const_mul _ (by fun_prop), deriv_sin_freq]
  simp [a, hb1RawMode_apply]; ring

/-- Convection-diffusion operator action on `hb1RawMode s i`:
`∂_x u - ε (∂_xx u + ∂_yy u) = -(ε s² - s - ε i² π²) u`. -/
theorem hb1RawMode_convDiff_residual (ε s : ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 (hb1RawMode s i) x -
        ε * (partialDeriv 0 (partialDeriv 0 (hb1RawMode s i)) x +
          partialDeriv 1 (partialDeriv 1 (hb1RawMode s i)) x) =
      -(ε * s ^ 2 - s - ε * (i : ℝ) ^ 2 * Real.pi ^ 2) * hb1RawMode s i x := by
  rw [partialDeriv_zero_zero_hb1RawMode, partialDeriv_one_one_hb1RawMode,
    partialDeriv_zero_hb1RawMode]; ring

/-- Each mode `hb1RawMode (hb1Lambda1 ε i) i` satisfies `∂_x u - ε (∂_xx u + ∂_yy u) = 0`
for `0 < ε`. -/
theorem hb1RawMode_pde_lambda1 {ε : ℝ} (hε : 0 < ε) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 (hb1RawMode (hb1Lambda1 ε i) i) x -
      ε * (partialDeriv 0 (partialDeriv 0 (hb1RawMode (hb1Lambda1 ε i) i)) x +
        partialDeriv 1 (partialDeriv 1 (hb1RawMode (hb1Lambda1 ε i) i)) x) = 0 := by
  rw [hb1RawMode_convDiff_residual, hb1Lambda1_char_eq hε.ne']; simp

/-- Each mode `hb1RawMode (hb1Lambda2 ε i) i` satisfies `∂_x u - ε (∂_xx u + ∂_yy u) = 0`
for `0 < ε`. -/
theorem hb1RawMode_pde_lambda2 {ε : ℝ} (hε : 0 < ε) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 (hb1RawMode (hb1Lambda2 ε i) i) x -
      ε * (partialDeriv 0 (partialDeriv 0 (hb1RawMode (hb1Lambda2 ε i) i)) x +
        partialDeriv 1 (partialDeriv 1 (hb1RawMode (hb1Lambda2 ε i) i)) x) = 0 := by
  rw [hb1RawMode_convDiff_residual, hb1Lambda2_char_eq hε.ne']; simp

/-- Under the vertical velocity `(0, 1)`, mode `i = 1` does NOT satisfy `∂_y u - ε Δu = 0` at
`(1, 1 / 2)`. -/
theorem not_hb1_literal_pde_mode_one (ε : ℝ) :
    let u := hb1RawMode (hb1Lambda1 ε 1) 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    partialDeriv 1 u x -
      ε * (partialDeriv 0 (partialDeriv 0 u) x + partialDeriv 1 (partialDeriv 1 u) x) ≠ 0 := by
  intro u x h0
  have harg : Real.pi * x 1 = Real.pi / 2 := by simp [x]; ring
  have hu0 : hb1RawMode (hb1Lambda1 ε 1) 1 x = 0 := by simp [hb1RawMode_apply, harg]
  dsimp only [u] at h0
  rw [partialDeriv_zero_zero_hb1RawMode, partialDeriv_one_one_hb1RawMode, hu0, mul_zero,
    mul_zero, add_zero, mul_zero, sub_zero, partialDeriv_one_hb1RawMode] at h0
  simp only [Nat.cast_one, one_mul, harg, Real.sin_pi_div_two, mul_one,
    show x 0 = 1 from rfl, sub_self, mul_zero, Real.exp_zero, neg_eq_zero] at h0
  exact Real.pi_ne_zero h0

/-- Normalized Eriksson--Johnson separation-of-variables basis mode. -/
def hb1BasisMode (ε : ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (hb1RawMode (hb1Lambda2 ε i) i x - hb1RawMode (hb1Lambda1 ε i) i x) /
    (Real.exp (-hb1Lambda2 ε i) - Real.exp (-hb1Lambda1 ε i))

theorem hb1BasisMode_def (ε : ℝ) (i : ℕ) :
    hb1BasisMode ε i = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (hb1RawMode (hb1Lambda2 ε i) i x - hb1RawMode (hb1Lambda1 ε i) i x) /
        (Real.exp (-hb1Lambda2 ε i) - Real.exp (-hb1Lambda1 ε i)) := by rfl

@[simp, grind =] theorem hb1BasisMode_apply (ε : ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    hb1BasisMode ε i x =
      (hb1RawMode (hb1Lambda2 ε i) i x - hb1RawMode (hb1Lambda1 ε i) i x) /
        (Real.exp (-hb1Lambda2 ε i) - Real.exp (-hb1Lambda1 ε i)) := by rfl

private lemma differentiable_hb1RawMode (s : ℝ) (i : ℕ) : Differentiable ℝ (hb1RawMode s i) := by
  rw [hb1RawMode_def]
  exact ((differentiable_const s).mul ((coordCLM 2 0).differentiable.sub
    (differentiable_const 1))).exp.mul
    ((differentiable_const _).mul (coordCLM 2 1).differentiable).cos

private lemma partialDeriv_sub_div_const {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (c : ℝ) (k : Fin 2) :
    partialDeriv k (fun x ↦ (f x - g x) / c) =
      fun x ↦ (partialDeriv k f x - partialDeriv k g x) / c := by
  ext x; rw [partialDeriv_def, partialDeriv_def, partialDeriv_def]
  have hfn : (fun y ↦ (f y - g y) / c) = fun y ↦ c⁻¹ * (f y - g y) :=
    funext fun y ↦ div_eq_inv_mul _ _
  have hd : HasFDerivAt (fun y ↦ c⁻¹ * (f y - g y))
      (c⁻¹ • (fderiv ℝ f x - fderiv ℝ g x)) x :=
    ((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).const_mul c⁻¹
  rw [hfn, hd.fderiv, smul_apply, sub_apply, smul_eq_mul, div_eq_inv_mul]

/-- Every normalized Eriksson--Johnson mode `hb1BasisMode ε i` satisfies
`∂_x u - ε (∂_xx u + ∂_yy u) = 0` for `0 < ε`. -/
theorem hb1BasisMode_pde {ε : ℝ} (hε : 0 < ε) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 (hb1BasisMode ε i) x -
      ε * (partialDeriv 0 (partialDeriv 0 (hb1BasisMode ε i)) x +
        partialDeriv 1 (partialDeriv 1 (hb1BasisMode ε i)) x) = 0 := by
  let f := hb1RawMode (hb1Lambda2 ε i) i; let g := hb1RawMode (hb1Lambda1 ε i) i
  let c := Real.exp (-hb1Lambda2 ε i) - Real.exp (-hb1Lambda1 ε i)
  have hdf1 (s : ℝ) : Differentiable ℝ (partialDeriv 1 (hb1RawMode s i)) := by
    rw [partialDeriv_one_hb1RawMode]
    exact ((differentiable_const _).mul ((differentiable_const s).mul
      ((coordCLM 2 0).differentiable.sub (differentiable_const 1))).exp).mul
      ((differentiable_const _).mul (coordCLM 2 1).differentiable).sin
  have hdf0 (s : ℝ) : Differentiable ℝ (partialDeriv 0 (hb1RawMode s i)) := by
    rw [partialDeriv_zero_hb1RawMode]
    exact (differentiable_const s).mul (differentiable_hb1RawMode s i)
  rw [hb1BasisMode_def,
    partialDeriv_sub_div_const (differentiable_hb1RawMode _ _) (differentiable_hb1RawMode _ _) c 0,
    partialDeriv_sub_div_const (differentiable_hb1RawMode _ _) (differentiable_hb1RawMode _ _) c 1,
    partialDeriv_sub_div_const (hdf0 _) (hdf0 _) c 0,
    partialDeriv_sub_div_const (hdf1 _) (hdf1 _) c 1]
  have hp2 := hb1RawMode_pde_lambda2 hε i x; have hp1 := hb1RawMode_pde_lambda1 hε i x
  change (partialDeriv 0 f x - partialDeriv 0 g x) / c -
    ε * ((partialDeriv 0 (partialDeriv 0 f) x - partialDeriv 0 (partialDeriv 0 g) x) / c +
      (partialDeriv 1 (partialDeriv 1 f) x - partialDeriv 1 (partialDeriv 1 g) x) / c) = 0
  linear_combination (hp2 - hp1) / c

theorem hb1BasisMode_outflow_eq_zero (ε : ℝ) (i : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = 1) : hb1BasisMode ε i x = 0 := by
  simp [hb1BasisMode_apply, hb1RawMode_apply, hx]

theorem hb1BasisMode_inflow_eq_cos {ε : ℝ} (hε : 0 < ε) (i : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = 0) : hb1BasisMode ε i x = Real.cos ((i : ℝ) * Real.pi * x 1) := by
  rw [hb1BasisMode_apply, hb1RawMode_apply, hb1RawMode_apply, hx]
  simp only [zero_sub, mul_neg, mul_one, ← sub_mul]
  exact mul_div_cancel_left₀ _ (hb1_exp_denom_ne_zero hε i)

theorem hb1BasisMode_zeroFlow_neumann (ε : ℝ) (i : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 = 0 ∨ x 1 = 1) : partialDeriv 1 (hb1BasisMode ε i) x = 0 := by
  rw [hb1BasisMode_def, partialDeriv_sub_div_const (differentiable_hb1RawMode _ _)
    (differentiable_hb1RawMode _ _) _ 1, partialDeriv_one_hb1RawMode, partialDeriv_one_hb1RawMode]
  rcases hx with h0 | h1
  · simp [h0]
  · simp [h1, Real.sin_nat_mul_pi]

/-- Mixed two-field Friedrichs' system for the Eriksson--Johnson convection-diffusion benchmark on
`(0, 1)²` with `ε > 0` and aligned advection velocity `(1, 0)`. -/
def hb1ConvDiffSystem (ε : ℝ) (hε : 0 < ε) : TwoFieldFriedrichs 2 2 1 :=
  convDiffTwoFieldSystem unitSquareCell.openSet (hb1Diffusivity ε)
    (by rw [hb1Diffusivity_def]; exact aestronglyMeasurable_const)
    (ae_of_all _ fun x ↦ by
      rw [hb1Diffusivity_apply]; exact IsSelfAdjoint.smul (IsSelfAdjoint.all ε) isHermitian_one)
    ⟨ε, hε, ε, hε, ae_of_all _ fun x v ↦ by
      rw [hb1Diffusivity_apply, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      exact ⟨le_rfl, le_rfl⟩⟩
    hb1VelocityAligned
    (by rw [hb1VelocityAligned_def]; exact aestronglyMeasurable_const)
    ⟨1, ae_of_all _ fun x ↦ by
      rw [hb1VelocityAligned_apply]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ by fin_cases k <;> simp⟩
    ⟨0, ae_of_all _ fun x ↦ by rw [vecDiv_def, hb1VelocityAligned_def]; simp⟩

@[simp] theorem hb1ConvDiffSystem_Ω (ε : ℝ) (hε : 0 < ε) :
    (hb1ConvDiffSystem ε hε).Ω = unitSquareCell.openSet := by rfl
@[simp] theorem hb1ConvDiffSystem_Gss (ε : ℝ) (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 2)) :
    (hb1ConvDiffSystem ε hε).Gss x = (hb1Diffusivity ε x)⁻¹ := by rfl
@[simp] theorem hb1ConvDiffSystem_Gsu (ε : ℝ) (hε : 0 < ε) :
    (hb1ConvDiffSystem ε hε).Gsu = 0 := by rfl
@[simp] theorem hb1ConvDiffSystem_Gus (ε : ℝ) (hε : 0 < ε) :
    (hb1ConvDiffSystem ε hε).Gus = 0 := by rfl
@[simp] theorem hb1ConvDiffSystem_Guu (ε : ℝ) (hε : 0 < ε) :
    (hb1ConvDiffSystem ε hε).Guu = 0 := by rfl
@[simp] theorem hb1ConvDiffSystem_B (ε : ℝ) (hε : 0 < ε) (k : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (hb1ConvDiffSystem ε hε).B k x = canonicalBasisColVec 2 k := by rfl
@[simp] theorem hb1ConvDiffSystem_C (ε : ℝ) (hε : 0 < ε) (k : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (hb1ConvDiffSystem ε hε).C k x =
      (hb1VelocityAligned x k) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

theorem hb1ConvDiffSystem_isPartiallyCoercive (ε : ℝ) (hε : 0 < ε) :
    IsPartiallyCoercive (hb1ConvDiffSystem ε hε) :=
  convDiffTwoFieldSystem_isPartiallyCoercive _ _ _ _ _ _ _ _ _
    (ae_of_all _ fun x ↦ by rw [vecDiv_def, hb1VelocityAligned_def]; simp)

theorem hb1ConvDiffSystem_hasConstantBAndZeroOffDiagG (ε : ℝ) (hε : 0 < ε) :
    HasConstantBAndZeroOffDiagG (hb1ConvDiffSystem ε hε) :=
  convDiffTwoFieldSystem_hasConstantBAndZeroOffDiagG _ _ _ _ _ _ _ _ _

end ErikssonJohnsonModel

end Papers.arxiv_2304_03690
