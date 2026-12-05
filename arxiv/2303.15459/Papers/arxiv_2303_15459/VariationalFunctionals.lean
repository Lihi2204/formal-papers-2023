module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15459.HyperbolicJacobian
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Least-Squares Functionals for Hyperbolic Monge–Ampère and Potential Reconstruction

Core least-squares functionals for Section 2.1 (`sec:LSS_approach`) and Section 2.4
(`sec:crossing_grid_lines`) of `arXiv:2303.15459`:

* `functionalJI`, `functionalJB`, `weightedFunctionalJ`, `functionalJ`, and `reconFunctional`,
  together with unfolding APIs, constant-weight reduction, and nonnegativity.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open MeasureTheory Set
open scoped Gradient Matrix Matrix.Norms.Frobenius

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

/-! ### Least-squares functionals -/

section Functionals

/-- Interior least-squares functional `J_I(m, P) = (1/2) ∫_Ω ‖Dm(x) - P(x)‖_F² dx`. -/
def functionalJI (Ω : Set E2) (m : E2 → E2) (P : E2 → M2) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, ‖jacobianMatrix2 m x - P x‖ ^ 2

/-- Function-level unfolding equality for `functionalJI`. -/
theorem functionalJI_def :
    functionalJI = fun Ω m P ↦ (1 / 2 : ℝ) * ∫ x in Ω, ‖jacobianMatrix2 m x - P x‖ ^ 2 := by
  funext Ω m P
  rw [functionalJI]

/-- Pointwise evaluation formula for `functionalJI`. -/
@[simp, grind =]
theorem functionalJI_apply (Ω : Set E2) (m : E2 → E2) (P : E2 → M2) :
    functionalJI Ω m P = (1 / 2 : ℝ) * ∫ x in Ω, ‖jacobianMatrix2 m x - P x‖ ^ 2 := by
  rw [functionalJI]

/-- Nonnegativity of `functionalJI`. -/
theorem functionalJI_nonneg (Ω : Set E2) (m : E2 → E2) (P : E2 → M2) :
    0 ≤ functionalJI Ω m P := by
  rw [functionalJI_apply]
  exact mul_nonneg one_half_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Boundary least-squares functional `J_B(m, b) = (1/2) ∫_{∂Ω} ‖m(x) - b(x)‖² ds`. -/
def functionalJB (D : GaussGreenBundle 2) (m b : E2 → E2) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in D.boundarySet, ‖m x - b x‖ ^ 2 ∂D.boundaryMeasure

/-- Function-level unfolding equality for `functionalJB`. -/
theorem functionalJB_def :
    functionalJB = fun D m b ↦
      (1 / 2 : ℝ) * ∫ x in D.boundarySet, ‖m x - b x‖ ^ 2 ∂D.boundaryMeasure := by
  funext D m b
  rw [functionalJB]

/-- Pointwise evaluation formula for `functionalJB`. -/
@[simp, grind =]
theorem functionalJB_apply (D : GaussGreenBundle 2) (m b : E2 → E2) :
    functionalJB D m b =
      (1 / 2 : ℝ) * ∫ x in D.boundarySet, ‖m x - b x‖ ^ 2 ∂D.boundaryMeasure := by
  rw [functionalJB]

/-- Nonnegativity of `functionalJB`. -/
theorem functionalJB_nonneg (D : GaussGreenBundle 2) (m b : E2 → E2) :
    0 ≤ functionalJB D m b := by
  rw [functionalJB_apply]
  exact mul_nonneg one_half_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Spatially weighted combined least-squares functional
`J(m, P, b, α) = (1/2) ∫_Ω α ‖Dm - P‖_F² dx + (1/2) ∫_{∂Ω} (1 - α) ‖m - b‖² ds`. -/
def weightedFunctionalJ (D : GaussGreenBundle 2) (α : E2 → ℝ) (m : E2 → E2) (P : E2 → M2)
    (b : E2 → E2) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in D.interiorSet, α x * ‖jacobianMatrix2 m x - P x‖ ^ 2) +
    (1 / 2 : ℝ) * ∫ x in D.boundarySet, (1 - α x) * ‖m x - b x‖ ^ 2 ∂D.boundaryMeasure

/-- Function-level unfolding equality for `weightedFunctionalJ`. -/
theorem weightedFunctionalJ_def :
    weightedFunctionalJ = fun D α m P b ↦
      (1 / 2 : ℝ) * (∫ x in D.interiorSet, α x * ‖jacobianMatrix2 m x - P x‖ ^ 2) +
        (1 / 2 : ℝ) * ∫ x in D.boundarySet, (1 - α x) * ‖m x - b x‖ ^ 2 ∂D.boundaryMeasure := by
  funext D α m P b
  rw [weightedFunctionalJ]

/-- Pointwise evaluation formula for `weightedFunctionalJ`. -/
@[simp, grind =]
theorem weightedFunctionalJ_apply (D : GaussGreenBundle 2) (α : E2 → ℝ) (m : E2 → E2)
    (P : E2 → M2) (b : E2 → E2) :
    weightedFunctionalJ D α m P b =
      (1 / 2 : ℝ) * (∫ x in D.interiorSet, α x * ‖jacobianMatrix2 m x - P x‖ ^ 2) +
        (1 / 2 : ℝ) * ∫ x in D.boundarySet, (1 - α x) * ‖m x - b x‖ ^ 2 ∂D.boundaryMeasure := by
  rw [weightedFunctionalJ]

/-- Nonnegativity of `weightedFunctionalJ` when `0 ≤ α ≤ 1` on measurable interior/boundary. -/
theorem weightedFunctionalJ_nonneg {D : GaussGreenBundle 2} {α : E2 → ℝ}
    (hΩ : MeasurableSet D.interiorSet) (hB : MeasurableSet D.boundarySet)
    (hα_nn : ∀ x ∈ D.interiorSet, 0 ≤ α x) (hα_le : ∀ x ∈ D.boundarySet, α x ≤ 1)
    (m : E2 → E2) (P : E2 → M2) (b : E2 → E2) :
    0 ≤ weightedFunctionalJ D α m P b := by
  rw [weightedFunctionalJ_apply]
  have hi : 0 ≤ ∫ x in D.interiorSet, α x * ‖jacobianMatrix2 m x - P x‖ ^ 2 :=
    setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (hα_nn x hx) (sq_nonneg _)
  have hb : 0 ≤ ∫ x in D.boundarySet, (1 - α x) * ‖m x - b x‖ ^ 2 ∂D.boundaryMeasure :=
    setIntegral_nonneg hB fun x hx ↦ mul_nonneg (sub_nonneg.mpr (hα_le x hx)) (sq_nonneg _)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := one_half_pos.le
  exact add_nonneg (mul_nonneg hhalf hi) (mul_nonneg hhalf hb)

/-- Constant-weight combined functional `J(m, P, b) = α₀ J_I(m, P) + (1 - α₀) J_B(m, b)`. -/
def functionalJ (D : GaussGreenBundle 2) (α₀ : ℝ) (m : E2 → E2) (P : E2 → M2)
    (b : E2 → E2) : ℝ :=
  α₀ * functionalJI D.interiorSet m P + (1 - α₀) * functionalJB D m b

/-- Function-level unfolding equality for `functionalJ`. -/
theorem functionalJ_def :
    functionalJ = fun D α₀ m P b ↦
      α₀ * functionalJI D.interiorSet m P + (1 - α₀) * functionalJB D m b := by
  funext D α₀ m P b
  rw [functionalJ]

/-- Pointwise evaluation formula for `functionalJ`. -/
@[simp, grind =]
theorem functionalJ_apply (D : GaussGreenBundle 2) (α₀ : ℝ) (m : E2 → E2) (P : E2 → M2)
    (b : E2 → E2) :
    functionalJ D α₀ m P b =
      α₀ * functionalJI D.interiorSet m P + (1 - α₀) * functionalJB D m b := by
  rw [functionalJ]

/-- For constant weight `α = fun _ ↦ α₀`, `weightedFunctionalJ` coincides with `functionalJ`. -/
theorem weightedFunctionalJ_const_eq_functionalJ (D : GaussGreenBundle 2) (α₀ : ℝ) (m : E2 → E2)
    (P : E2 → M2) (b : E2 → E2) :
    weightedFunctionalJ D (fun _ ↦ α₀) m P b = functionalJ D α₀ m P b := by
  rw [weightedFunctionalJ_apply, functionalJ_apply, functionalJI_apply, functionalJB_apply]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [mul_left_comm (1 / 2 : ℝ) α₀, mul_left_comm (1 / 2 : ℝ) (1 - α₀)]

/-- Potential-reconstruction least-squares functional `(1/2) ∫_Ω ‖∇ ψ(x) - m(x)‖² dx`. -/
def reconFunctional (Ω : Set E2) (m : E2 → E2) (ψ : E2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, ‖gradient ψ x - m x‖ ^ 2

/-- Function-level unfolding equality for `reconFunctional`. -/
theorem reconFunctional_def :
    reconFunctional = fun Ω m ψ ↦ (1 / 2 : ℝ) * ∫ x in Ω, ‖gradient ψ x - m x‖ ^ 2 := by
  funext Ω m ψ
  rw [reconFunctional]

/-- Pointwise evaluation formula for `reconFunctional`. -/
@[simp, grind =]
theorem reconFunctional_apply (Ω : Set E2) (m : E2 → E2) (ψ : E2 → ℝ) :
    reconFunctional Ω m ψ = (1 / 2 : ℝ) * ∫ x in Ω, ‖gradient ψ x - m x‖ ^ 2 := by
  rw [reconFunctional]

/-- Nonnegativity of `reconFunctional`. -/
theorem reconFunctional_nonneg (Ω : Set E2) (m : E2 → E2) (ψ : E2 → ℝ) :
    0 ≤ reconFunctional Ω m ψ := by
  rw [reconFunctional_apply]
  exact mul_nonneg one_half_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)

end Functionals

end Papers.arxiv_2303_15459

end
