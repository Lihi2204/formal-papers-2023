module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington de Oliveira, Valentina Sessa,
   David Sossa, "Computing critical angles between two convex cones", arXiv:2310.00081,
   https://arxiv.org/abs/2310.00081v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00081.ConeFamilies
public import Papers.arxiv_2310_00081.FractionalProgram
public import Papers.arxiv_2310_00081.JordanSpin
public import Papers.arxiv_2310_00081.JordanSymm
public import Papers.arxiv_2310_00081.LiscCones
public import Papers.arxiv_2310_00081.PolyhedralCones
public import Papers.arxiv_2310_00081.Stationarity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regularized Partial Linearization Subproblems and Spectraplex Projections

Formalizes the regularized partial linearization subproblems, spectraplex projection equivalences,
descent direction, stopping criterion, and stationarity characterization from Sections 5 and 6 of
Welington de Oliveira, Valentina Sessa, and David Sossa, *"Computing critical angles between two
convex cones"* (`arXiv:2310.00081v1`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_00081.linGradX`, `Papers.arxiv_2310_00081.linGradY`,
  `Papers.arxiv_2310_00081.linModelX`, `Papers.arxiv_2310_00081.linModelY`,
  `Papers.arxiv_2310_00081.subprobObjX`, `Papers.arxiv_2310_00081.subprobObjY`,
  `Papers.arxiv_2310_00081.convexOn_subprobObjX`,
  `Papers.arxiv_2310_00081.convexOn_subprobObjY`,
  `Papers.arxiv_2310_00081.IsSubprobXSolution`, `Papers.arxiv_2310_00081.IsSubprobYSolution`,
  `Papers.arxiv_2310_00081.exists_isSubprobXSolution`,
  `Papers.arxiv_2310_00081.exists_isSubprobYSolution`.
- `Papers.arxiv_2310_00081.isSubprobXSolution_iff_isMinOn_proj`,
  `Papers.arxiv_2310_00081.isSubprobYSolution_iff_isMinOn_proj`,
  `Papers.arxiv_2310_00081.unique_isSubprobXSolution`,
  `Papers.arxiv_2310_00081.unique_isSubprobYSolution`,
  `Papers.arxiv_2310_00081.isSubprobXSolution_diagJordan_iff`,
  `Papers.arxiv_2310_00081.isSubprobYSolution_diagJordan_iff`,
  `Papers.arxiv_2310_00081.isSubprobXSolution_jordanSpin_iff`,
  `Papers.arxiv_2310_00081.isSubprobYSolution_jordanSpin_iff`,
  `Papers.arxiv_2310_00081.exists_eigenvector_isSubprobXSolution_jordanSymm`,
  `Papers.arxiv_2310_00081.nonnegSymmMap_adjoint_eq`,
  `Papers.arxiv_2310_00081.isSubprobYSolution_nonnegSymm_iff`.
- `Papers.arxiv_2310_00081.linModelX_sub_le`, `Papers.arxiv_2310_00081.linModelX_sub_lt`,
  `Papers.arxiv_2310_00081.linModelY_sub_le`, `Papers.arxiv_2310_00081.linModelY_sub_lt`,
  `Papers.arxiv_2310_00081.linModelX_add_linModelY_lt_zero`,
  `Papers.arxiv_2310_00081.inner_gradient_fracObj_left_eq`,
  `Papers.arxiv_2310_00081.inner_gradient_fracObj_right_eq`,
  `Papers.arxiv_2310_00081.inner_gradient_fracObj_prodLp_eq`,
  `Papers.arxiv_2310_00081.inner_gradient_fracObj_prodLp_lt_zero`,
  `Papers.arxiv_2310_00081.isSubprobXSolution_of_linModelX_eq_zero`,
  `Papers.arxiv_2310_00081.isSubprobYSolution_of_linModelY_eq_zero`,
  `Papers.arxiv_2310_00081.isMaxfracStationary_iff_isSubprobSolution`.

## Source correspondence

`main.tex`:
- Section 5, lines 853–986 (Step 2 `\eqref{lin1}`–`\eqref{lin2}`, Comments (i) and (iv), Lemma 5
  , Proposition 4 , Proposition 5 ,
  Proposition 6 ).
- Section 6, lines 1031–1044 (`\eqref{eq:proy}`), 1069–1077 (polyhedral), 1183–1186
  (ellipsoidal), and 1290–1315 (SDP & nonnegative symmetric matrices).

## Formalization Notes

None.
-/

public section

open Set
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2310_00081

/-! ### 1. Linearized Subproblem Models and Step-2 Programs (`\eqref{lin1}`, `\eqref{lin2}`) -/

section LinearModels
variable {X Y V : Type*}

section LinGradX
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommMonoid Y] [Module ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
/-- Linearized `x`-gradient `c_k = Gᵀ (H y^k - δ_k ‖G x^k‖⁻¹ ‖H y^k‖ G x^k)` (`\eqref{eq:proy}`).
-/
noncomputable def linGradX (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) : X :=
  G.adjoint (H yk - (fracObj G H xk yk * ‖G xk‖⁻¹ * ‖H yk‖) • G xk)
/-- Definitional unfolding of `linGradX`. -/
theorem linGradX_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) :
    linGradX G H xk yk = G.adjoint (H yk - (fracObj G H xk yk * ‖G xk‖⁻¹ * ‖H yk‖) • G xk) := by
  rfl
/-- Expansion `linGradX = Gᵀ H y^k - (δ_k ‖G x^k‖⁻¹ ‖H y^k‖) Gᵀ G x^k` (`\eqref{gradx}`). -/
theorem linGradX_eq_sub (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) :
    linGradX G H xk yk =
      G.adjoint (H yk) - (fracObj G H xk yk * ‖G xk‖⁻¹ * ‖H yk‖) • G.adjoint (G xk) := by
  rw [linGradX_def, map_sub, map_smul]
end LinGradX

section LinGradY
variable [AddCommMonoid X] [Module ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Linearized `y`-gradient `Hᵀ (G x^k - δ_k ‖G x^k‖ ‖H y^k‖⁻¹ H y^k)` (`\eqref{lin2}`). -/
noncomputable def linGradY (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) : Y :=
  H.adjoint (G xk - (fracObj G H xk yk * ‖G xk‖ * ‖H yk‖⁻¹) • H yk)
/-- Definitional unfolding of `linGradY`. -/
theorem linGradY_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) :
    linGradY G H xk yk = H.adjoint (G xk - (fracObj G H xk yk * ‖G xk‖ * ‖H yk‖⁻¹) • H yk) := by
  rfl
/-- Expansion `linGradY = Hᵀ G x^k - (δ_k ‖G x^k‖ ‖H y^k‖⁻¹) Hᵀ H y^k` (`\eqref{grady}`). -/
theorem linGradY_eq_sub (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) :
    linGradY G H xk yk =
      H.adjoint (G xk) - (fracObj G H xk yk * ‖G xk‖ * ‖H yk‖⁻¹) • H.adjoint (H yk) := by
  rw [linGradY_def, map_sub, map_smul]
end LinGradY

section LinModels
variable [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Linearized `x`-model `L_1^k(x) = ⟪G x, H y^k - δ_k ‖G x^k‖⁻¹ ‖H y^k‖ G x^k⟫_ℝ` (`\eqref{lin1}`).
-/
noncomputable def linModelX (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) (x : X) : ℝ :=
  ⟪G x, H yk - (fracObj G H xk yk * ‖G xk‖⁻¹ * ‖H yk‖) • G xk⟫_ℝ
/-- Definitional unfolding of `linModelX`. -/
theorem linModelX_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) (x : X) :
    linModelX G H xk yk x = ⟪G x, H yk - (fracObj G H xk yk * ‖G xk‖⁻¹ * ‖H yk‖) • G xk⟫_ℝ := by
  rfl
/-- Evaluation formula for `linModelX`. -/
@[simp, grind =] theorem linModelX_apply (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) (x : X) :
    linModelX G H xk yk x = ⟪G x, H yk - (fracObj G H xk yk * ‖G xk‖⁻¹ * ‖H yk‖) • G xk⟫_ℝ := by
  rfl
/-- Self-orthogonality `L_1^k(x^k) = 0` whenever `G xk ≠ 0` and `H yk ≠ 0`. -/
theorem linModelX_self_eq_zero {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {xk : X} {yk : Y}
    (hGx : G xk ≠ 0) (hHy : H yk ≠ 0) : linModelX G H xk yk xk = 0 := by
  have hn1 : ‖G xk‖ ≠ 0 := norm_ne_zero_iff.mpr hGx
  have hn2 : ‖H yk‖ ≠ 0 := norm_ne_zero_iff.mpr hHy
  rw [linModelX_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, fracObj_apply]
  field_simp [hn1, hn2]; ring
/-- Linearized `y`-model `L_2^k(y) = ⟪H y, G x^k - δ_k ‖G x^k‖ ‖H y^k‖⁻¹ H y^k⟫_ℝ` (`\eqref{lin2}`).
-/
noncomputable def linModelY (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) (y : Y) : ℝ :=
  ⟪H y, G xk - (fracObj G H xk yk * ‖G xk‖ * ‖H yk‖⁻¹) • H yk⟫_ℝ
/-- Definitional unfolding of `linModelY`. -/
theorem linModelY_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) (y : Y) :
    linModelY G H xk yk y = ⟪H y, G xk - (fracObj G H xk yk * ‖G xk‖ * ‖H yk‖⁻¹) • H yk⟫_ℝ := by
  rfl
/-- Evaluation formula for `linModelY`. -/
@[simp, grind =] theorem linModelY_apply (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) (y : Y) :
    linModelY G H xk yk y = ⟪H y, G xk - (fracObj G H xk yk * ‖G xk‖ * ‖H yk‖⁻¹) • H yk⟫_ℝ := by
  rfl
/-- Self-orthogonality `L_2^k(y^k) = 0` whenever `G xk ≠ 0` and `H yk ≠ 0`. -/
theorem linModelY_self_eq_zero {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {xk : X} {yk : Y}
    (hGx : G xk ≠ 0) (hHy : H yk ≠ 0) : linModelY G H xk yk yk = 0 := by
  have hn1 : ‖G xk‖ ≠ 0 := norm_ne_zero_iff.mpr hGx
  have hn2 : ‖H yk‖ ≠ 0 := norm_ne_zero_iff.mpr hHy
  rw [linModelY_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (G xk) (H yk), fracObj_apply]
  field_simp [hn1, hn2]; ring
end LinModels

/-- Adjoint representation `linModelX G H xk yk x = ⟪x, linGradX G H xk yk⟫_ℝ`. -/
theorem linModelX_eq_inner_linGradX [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [AddCommMonoid Y] [Module ℝ Y] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) (x : X) :
    linModelX G H xk yk x = ⟪x, linGradX G H xk yk⟫_ℝ := by
  rw [linModelX_def, linGradX_def, LinearMap.adjoint_inner_right]

/-- Linearity of `linModelX` under subtraction. -/
theorem linModelX_sub [AddCommGroup X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) (x₁ x₂ : X) :
    linModelX G H xk yk (x₁ - x₂) = linModelX G H xk yk x₁ - linModelX G H xk yk x₂ := by
  rw [linModelX_def, linModelX_def, linModelX_def, map_sub, inner_sub_left]

/-- Adjoint representation `linModelY G H xk yk y = ⟪y, linGradY G H xk yk⟫_ℝ`. -/
theorem linModelY_eq_inner_linGradY [AddCommMonoid X] [Module ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) (y : Y) :
    linModelY G H xk yk y = ⟪y, linGradY G H xk yk⟫_ℝ := by
  rw [linModelY_def, linGradY_def, LinearMap.adjoint_inner_right]

/-- Linearity of `linModelY` under subtraction. -/
theorem linModelY_sub [AddCommMonoid X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (xk : X) (yk : Y) (y₁ y₂ : Y) :
    linModelY G H xk yk (y₁ - y₂) = linModelY G H xk yk y₁ - linModelY G H xk yk y₂ := by
  rw [linModelY_def, linModelY_def, linModelY_def, map_sub, inner_sub_left]

section SubprobObjs
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Proximal `x`-subproblem objective `L_1^k(x) + (μ₁ / 2) ‖x - x^k‖²` (`\eqref{lin1}`). -/
noncomputable def subprobObjX [NormedAddCommGroup X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₁ : ℝ) (xk : X) (yk : Y) (x : X) : ℝ :=
  linModelX G H xk yk x + (μ₁ / 2) * ‖x - xk‖ ^ 2
/-- Definitional unfolding of `subprobObjX`. -/
theorem subprobObjX_def [NormedAddCommGroup X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₁ : ℝ) (xk : X) (yk : Y) (x : X) :
    subprobObjX G H μ₁ xk yk x = linModelX G H xk yk x + (μ₁ / 2) * ‖x - xk‖ ^ 2 := by rfl
/-- Evaluation formula for `subprobObjX`. -/
@[simp, grind =] theorem subprobObjX_apply [NormedAddCommGroup X] [Module ℝ X] [AddCommMonoid Y]
    [Module ℝ Y] (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₁ : ℝ) (xk : X) (yk : Y) (x : X) :
    subprobObjX G H μ₁ xk yk x = linModelX G H xk yk x + (μ₁ / 2) * ‖x - xk‖ ^ 2 := by rfl
/-- Proximal `y`-subproblem objective `L_2^k(y) + (μ₂ / 2) ‖y - y^k‖²` (`\eqref{lin2}`). -/
noncomputable def subprobObjY [AddCommMonoid X] [Module ℝ X] [NormedAddCommGroup Y] [Module ℝ Y]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₂ : ℝ) (xk : X) (yk : Y) (y : Y) : ℝ :=
  linModelY G H xk yk y + (μ₂ / 2) * ‖y - yk‖ ^ 2
/-- Definitional unfolding of `subprobObjY`. -/
theorem subprobObjY_def [AddCommMonoid X] [Module ℝ X] [NormedAddCommGroup Y] [Module ℝ Y]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₂ : ℝ) (xk : X) (yk : Y) (y : Y) :
    subprobObjY G H μ₂ xk yk y = linModelY G H xk yk y + (μ₂ / 2) * ‖y - yk‖ ^ 2 := by rfl
/-- Evaluation formula for `subprobObjY`. -/
@[simp, grind =] theorem subprobObjY_apply [AddCommMonoid X] [Module ℝ X] [NormedAddCommGroup Y]
    [Module ℝ Y] (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₂ : ℝ) (xk : X) (yk : Y) (y : Y) :
    subprobObjY G H μ₂ xk yk y = linModelY G H xk yk y + (μ₂ / 2) * ‖y - yk‖ ^ 2 := by rfl
end SubprobObjs

private lemma convexOn_linear_add_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set E} (hS : Convex ℝ S) (L : E →ₗ[ℝ] V) (w : V) {μ : ℝ} (hμ : 0 ≤ μ) (e₀ : E) :
    ConvexOn ℝ S (fun e ↦ ⟪L e, w⟫_ℝ + (μ / 2) * ‖e - e₀‖ ^ 2) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : (a • x + b • y) - e₀ = a • (x - e₀) + b • (y - e₀) := by
    calc (a • x + b • y) - e₀ = (a • x + b • y) - (a + b) • e₀ := by rw [hab, one_smul]
      _ = a • (x - e₀) + b • (y - e₀) := by module
  have hsq : ‖(a • x + b • y) - e₀‖ ^ 2 ≤ a * ‖x - e₀‖ ^ 2 + b * ‖y - e₀‖ ^ 2 := by
    rw [hcomb, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    have hnn : 0 ≤ a * b * ‖(x - e₀) - (y - e₀)‖ ^ 2 := by positivity
    rw [norm_sub_sq_real] at hnn
    have hident : a * ‖x - e₀‖ ^ 2 + b * ‖y - e₀‖ ^ 2 -
        ((a * ‖x - e₀‖) ^ 2 + 2 * (a * (b * ⟪x - e₀, y - e₀⟫_ℝ)) + (b * ‖y - e₀‖) ^ 2) =
        a * b * (‖x - e₀‖ ^ 2 - 2 * ⟪x - e₀, y - e₀⟫_ℝ + ‖y - e₀‖ ^ 2) := by
      conv_lhs =>
        rw [show a * ‖x - e₀‖ ^ 2 = a * (a + b) * ‖x - e₀‖ ^ 2 by rw [hab, mul_one],
          show b * ‖y - e₀‖ ^ 2 = b * (a + b) * ‖y - e₀‖ ^ 2 by rw [hab, mul_one]]
      ring
    linarith
  simp only [smul_eq_mul, map_add, map_smul, inner_add_left, real_inner_smul_left]; nlinarith
end LinearModels

section SubproblemXDefs
variable {X Y V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [AddCommMonoid Y] [Module ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Convexity of `subprobObjX G H μ₁ xk yk` on `spectraplex X` for `0 ≤ μ₁`. -/
theorem convexOn_subprobObjX (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁)
    (xk : X) (yk : Y) : ConvexOn ℝ (spectraplex X) (subprobObjX G H μ₁ xk yk) :=
  convexOn_linear_add_norm_sq convex_spectraplex G _ hμ₁ xk
/-- Optimality predicate for the Step-2 `x`-subproblem `\eqref{lin1}` over `spectraplex X`. -/
def IsSubprobXSolution (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₁ : ℝ)
    (xk : X) (yk : Y) (xTilde : X) : Prop :=
  xTilde ∈ spectraplex X ∧ IsMinOn (subprobObjX G H μ₁ xk yk) (spectraplex X) xTilde
/-- Definitional unfolding of `IsSubprobXSolution`. -/
theorem isSubprobXSolution_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₁ : ℝ)
    (xk : X) (yk : Y) (xTilde : X) :
    IsSubprobXSolution G H μ₁ xk yk xTilde =
      (xTilde ∈ spectraplex X ∧ IsMinOn (subprobObjX G H μ₁ xk yk) (spectraplex X) xTilde) := by
  rfl
/-- Characterization of `IsSubprobXSolution`. -/
@[simp, grind =] theorem isSubprobXSolution_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₁ : ℝ}
    {xk : X} {yk : Y} {xTilde : X} :
    IsSubprobXSolution G H μ₁ xk yk xTilde ↔
      xTilde ∈ spectraplex X ∧ IsMinOn (subprobObjX G H μ₁ xk yk) (spectraplex X) xTilde := by
  rfl
/-- Solution existence for `\eqref{lin1}` for arbitrary `μ₁ : ℝ` (Comment (i)). -/
theorem exists_isSubprobXSolution [Nontrivial X] (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    (μ₁ : ℝ) (xk : X) (yk : Y) : ∃ xTilde : X, IsSubprobXSolution G H μ₁ xk yk xTilde := by
  have hcont : Continuous (subprobObjX G H μ₁ xk yk) :=
    (G.continuous_of_finiteDimensional.inner continuous_const).add <|
      continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  obtain ⟨xTilde, hx_mem, hx_min⟩ :=
    isCompact_spectraplex.exists_isMinOn spectraplex_nonempty hcont.continuousOn
  exact ⟨xTilde, isSubprobXSolution_iff.mpr ⟨hx_mem, hx_min⟩⟩
/-- First inequality of `Lemma 5` (, `\eqref{ineqL}`). -/
theorem linModelX_sub_le {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₁ : ℝ} {xk xTilde : X} {yk : Y}
    (hxk : xk ∈ spectraplex X) (hsol : IsSubprobXSolution G H μ₁ xk yk xTilde) :
    linModelX G H xk yk (xTilde - xk) ≤ -(μ₁ / 2) * ‖xTilde - xk‖ ^ 2 := by
  have hle : subprobObjX G H μ₁ xk yk xTilde ≤ subprobObjX G H μ₁ xk yk xk := hsol.2 hxk
  rw [subprobObjX_def, subprobObjX_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    add_zero] at hle
  rw [linModelX_sub]; linarith
/-- Strict form of `Lemma 5` (`\eqref{ineqL}`) when `xk` does not solve `\eqref{lin1}`. -/
theorem linModelX_sub_lt {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₁ : ℝ} {xk xTilde : X} {yk : Y}
    (hxk : xk ∈ spectraplex X) (hsol : IsSubprobXSolution G H μ₁ xk yk xTilde)
    (hnot : ¬IsSubprobXSolution G H μ₁ xk yk xk) :
    linModelX G H xk yk (xTilde - xk) < -(μ₁ / 2) * ‖xTilde - xk‖ ^ 2 := by
  have hlt : subprobObjX G H μ₁ xk yk xTilde < subprobObjX G H μ₁ xk yk xk :=
    lt_of_le_of_ne (hsol.2 hxk) fun heq ↦ hnot ⟨hxk, fun _ hx ↦ heq.symm.le.trans (hsol.2 hx)⟩
  rw [subprobObjX_def, subprobObjX_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    add_zero] at hlt
  rw [linModelX_sub]; linarith
/-- First part of `Proposition 5`: for `0 ≤ μ₁`, `L_1^k(d_1^k) = 0` implies
`xk` solves `\eqref{lin1}`, and if `0 < μ₁` then `xTilde = xk`. -/
theorem isSubprobXSolution_of_linModelX_eq_zero {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₁ : ℝ}
    (hμ₁ : 0 ≤ μ₁) {xk xTilde : X} {yk : Y} (hxk : xk ∈ spectraplex X)
    (hxT : IsSubprobXSolution G H μ₁ xk yk xTilde) (h0 : linModelX G H xk yk (xTilde - xk) = 0) :
    IsSubprobXSolution G H μ₁ xk yk xk ∧ (0 < μ₁ → xTilde = xk) := by
  refine ⟨?_, fun hpos ↦ ?_⟩
  · by_contra hnot
    have hlt := linModelX_sub_lt hxk hxT hnot
    have hnp : -(μ₁ / 2) * ‖xTilde - xk‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖xTilde - xk‖]
    linarith
  · have hle := linModelX_sub_le hxk hxT; rw [h0] at hle
    have hsq : ‖xTilde - xk‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (xTilde - xk)]))
end SubproblemXDefs

section SubproblemYDefs
variable {X Y V : Type*} [AddCommMonoid X] [Module ℝ X] [CommJordan.EuclideanJordanAlgebra Y]
  [FiniteDimensional ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Convexity of `subprobObjY G H μ₂ xk yk` on `spectraplex Y` for `0 ≤ μ₂`. -/
theorem convexOn_subprobObjY (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) {μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂)
    (xk : X) (yk : Y) : ConvexOn ℝ (spectraplex Y) (subprobObjY G H μ₂ xk yk) :=
  convexOn_linear_add_norm_sq convex_spectraplex H _ hμ₂ yk
/-- Optimality predicate for the Step-2 `y`-subproblem `\eqref{lin2}` over `spectraplex Y`. -/
def IsSubprobYSolution (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₂ : ℝ)
    (xk : X) (yk : Y) (yTilde : Y) : Prop :=
  yTilde ∈ spectraplex Y ∧ IsMinOn (subprobObjY G H μ₂ xk yk) (spectraplex Y) yTilde
/-- Definitional unfolding of `IsSubprobYSolution`. -/
theorem isSubprobYSolution_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (μ₂ : ℝ)
    (xk : X) (yk : Y) (yTilde : Y) :
    IsSubprobYSolution G H μ₂ xk yk yTilde =
      (yTilde ∈ spectraplex Y ∧ IsMinOn (subprobObjY G H μ₂ xk yk) (spectraplex Y) yTilde) := by
  rfl
/-- Characterization of `IsSubprobYSolution`. -/
@[simp, grind =] theorem isSubprobYSolution_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₂ : ℝ}
    {xk : X} {yk : Y} {yTilde : Y} :
    IsSubprobYSolution G H μ₂ xk yk yTilde ↔
      yTilde ∈ spectraplex Y ∧ IsMinOn (subprobObjY G H μ₂ xk yk) (spectraplex Y) yTilde := by
  rfl
/-- Solution existence for `\eqref{lin2}` for arbitrary `μ₂ : ℝ` (Comment (i)). -/
theorem exists_isSubprobYSolution [Nontrivial Y] (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    (μ₂ : ℝ) (xk : X) (yk : Y) : ∃ yTilde : Y, IsSubprobYSolution G H μ₂ xk yk yTilde := by
  have hcont : Continuous (subprobObjY G H μ₂ xk yk) :=
    (H.continuous_of_finiteDimensional.inner continuous_const).add <|
      continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  obtain ⟨yTilde, hy_mem, hy_min⟩ :=
    isCompact_spectraplex.exists_isMinOn spectraplex_nonempty hcont.continuousOn
  exact ⟨yTilde, isSubprobYSolution_iff.mpr ⟨hy_mem, hy_min⟩⟩
/-- Second inequality of `Lemma 5` (, `\eqref{ineqL}`). -/
theorem linModelY_sub_le {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₂ : ℝ} {xk : X} {yk yTilde : Y}
    (hyk : yk ∈ spectraplex Y) (hsol : IsSubprobYSolution G H μ₂ xk yk yTilde) :
    linModelY G H xk yk (yTilde - yk) ≤ -(μ₂ / 2) * ‖yTilde - yk‖ ^ 2 := by
  have hle : subprobObjY G H μ₂ xk yk yTilde ≤ subprobObjY G H μ₂ xk yk yk := hsol.2 hyk
  rw [subprobObjY_def, subprobObjY_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    add_zero] at hle
  rw [linModelY_sub]; linarith
/-- Strict form of `Lemma 5` (`\eqref{ineqL}`) when `yk` does not solve `\eqref{lin2}`. -/
theorem linModelY_sub_lt {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₂ : ℝ} {xk : X} {yk yTilde : Y}
    (hyk : yk ∈ spectraplex Y) (hsol : IsSubprobYSolution G H μ₂ xk yk yTilde)
    (hnot : ¬IsSubprobYSolution G H μ₂ xk yk yk) :
    linModelY G H xk yk (yTilde - yk) < -(μ₂ / 2) * ‖yTilde - yk‖ ^ 2 := by
  have hlt : subprobObjY G H μ₂ xk yk yTilde < subprobObjY G H μ₂ xk yk yk :=
    lt_of_le_of_ne (hsol.2 hyk) fun heq ↦ hnot ⟨hyk, fun _ hy ↦ heq.symm.le.trans (hsol.2 hy)⟩
  rw [subprobObjY_def, subprobObjY_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    add_zero] at hlt
  rw [linModelY_sub]; linarith
/-- Second part of `Proposition 5`: for `0 ≤ μ₂`, `L_2^k(d_2^k) = 0` implies
`yk` solves `\eqref{lin2}`, and if `0 < μ₂` then `yTilde = yk`. -/
theorem isSubprobYSolution_of_linModelY_eq_zero {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₂ : ℝ}
    (hμ₂ : 0 ≤ μ₂) {xk : X} {yk yTilde : Y} (hyk : yk ∈ spectraplex Y)
    (hyT : IsSubprobYSolution G H μ₂ xk yk yTilde) (h0 : linModelY G H xk yk (yTilde - yk) = 0) :
    IsSubprobYSolution G H μ₂ xk yk yk ∧ (0 < μ₂ → yTilde = yk) := by
  refine ⟨?_, fun hpos ↦ ?_⟩
  · by_contra hnot
    have hlt := linModelY_sub_lt hyk hyT hnot
    have hnp : -(μ₂ / 2) * ‖yTilde - yk‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖yTilde - yk‖]
    linarith
  · have hle := linModelY_sub_le hyk hyT; rw [h0] at hle
    have hsq : ‖yTilde - yk‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (yTilde - yk)]))
end SubproblemYDefs

/-! ### 2. Projection Equivalence (`\eqref{eq:proy}`) and Section 6 Specializations (`μ > 0`) -/

section ProjectionEquivalence
private lemma isMinOn_inner_add_quad_iff_proj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} {μ : ℝ} (hμ : 0 < μ) (e₀ c eTilde : E) :
    IsMinOn (fun e ↦ ⟪e, c⟫_ℝ + (μ / 2) * ‖e - e₀‖ ^ 2) S eTilde ↔
      IsMinOn (fun e ↦ (1 / 2 : ℝ) * ‖e - (e₀ - μ⁻¹ • c)‖ ^ 2) S eTilde := by
  have hident : ∀ e : E, ⟪e, c⟫_ℝ + (μ / 2) * ‖e - e₀‖ ^ 2 =
      μ * ((1 / 2 : ℝ) * ‖e - (e₀ - μ⁻¹ • c)‖ ^ 2) +
        (⟪e₀, c⟫_ℝ - (μ / 2) * ‖μ⁻¹ • c‖ ^ 2) := fun e ↦ by
    have hsub : e - (e₀ - μ⁻¹ • c) = (e - e₀) + μ⁻¹ • c := by abel
    rw [hsub, norm_add_sq_real, inner_smul_right, inner_sub_left]; field_simp [hμ.ne']; ring
  refine ⟨fun hmin e he ↦ ?_, fun hmin e he ↦ ?_⟩
  · have hle : ⟪eTilde, c⟫_ℝ + (μ / 2) * ‖eTilde - e₀‖ ^ 2 ≤
        ⟪e, c⟫_ℝ + (μ / 2) * ‖e - e₀‖ ^ 2 := hmin he
    rw [hident eTilde, hident e] at hle; exact le_of_mul_le_mul_left (by linarith) hμ
  · have hle : (1 / 2 : ℝ) * ‖eTilde - (e₀ - μ⁻¹ • c)‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖e - (e₀ - μ⁻¹ • c)‖ ^ 2 := hmin he
    change ⟪eTilde, c⟫_ℝ + (μ / 2) * ‖eTilde - e₀‖ ^ 2 ≤ ⟪e, c⟫_ℝ + (μ / 2) * ‖e - e₀‖ ^ 2
    rw [hident eTilde, hident e]; nlinarith [mul_le_mul_of_nonneg_left hle hμ.le]

section ProjX
variable {X Y V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [AddCommMonoid Y] [Module ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
/-- Projection equivalence `\eqref{eq:proy}` for `\eqref{lin1}` when `0 < μ₁` (Section 6). -/
theorem isSubprobXSolution_iff_isMinOn_proj {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₁ : ℝ}
    (hμ₁ : 0 < μ₁) {xk xTilde : X} {yk : Y} :
    IsSubprobXSolution G H μ₁ xk yk xTilde ↔ xTilde ∈ spectraplex X ∧
      IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - (xk - μ₁⁻¹ • linGradX G H xk yk)‖ ^ 2)
        (spectraplex X) xTilde := by
  rw [isSubprobXSolution_iff]
  change (xTilde ∈ spectraplex X ∧
      IsMinOn (fun x ↦ linModelX G H xk yk x + (μ₁ / 2) * ‖x - xk‖ ^ 2) (spectraplex X) xTilde) ↔ _
  simp_rw [linModelX_eq_inner_linGradX]
  exact and_congr_right fun _ ↦ isMinOn_inner_add_quad_iff_proj hμ₁ xk (linGradX G H xk yk) xTilde
/-- Uniqueness of the solution to `\eqref{lin1}` when `0 < μ₁`. -/
theorem unique_isSubprobXSolution {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₁ : ℝ} (hμ₁ : 0 < μ₁)
    {xk x₁ x₂ : X} {yk : Y} (hx₁ : IsSubprobXSolution G H μ₁ xk yk x₁)
    (hx₂ : IsSubprobXSolution G H μ₁ xk yk x₂) : x₁ = x₂ := by
  have hp₁ := (isSubprobXSolution_iff_isMinOn_proj hμ₁).mp hx₁
  have hp₂ := (isSubprobXSolution_iff_isMinOn_proj hμ₁).mp hx₂
  exact unique_isMinOn_hilbert convex_spectraplex hp₁.1 hp₂.1 hp₁.2 hp₂.2
end ProjX

section ProjY
variable {X Y V : Type*} [AddCommMonoid X] [Module ℝ X] [CommJordan.EuclideanJordanAlgebra Y]
  [FiniteDimensional ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Projection equivalence `\eqref{eq:proy}` for `\eqref{lin2}` when `0 < μ₂` (Section 6). -/
theorem isSubprobYSolution_iff_isMinOn_proj {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₂ : ℝ}
    (hμ₂ : 0 < μ₂) {xk : X} {yk yTilde : Y} :
    IsSubprobYSolution G H μ₂ xk yk yTilde ↔ yTilde ∈ spectraplex Y ∧
      IsMinOn (fun y ↦ (1 / 2 : ℝ) * ‖y - (yk - μ₂⁻¹ • linGradY G H xk yk)‖ ^ 2)
        (spectraplex Y) yTilde := by
  rw [isSubprobYSolution_iff]
  change (yTilde ∈ spectraplex Y ∧
      IsMinOn (fun y ↦ linModelY G H xk yk y + (μ₂ / 2) * ‖y - yk‖ ^ 2) (spectraplex Y) yTilde) ↔ _
  simp_rw [linModelY_eq_inner_linGradY]
  exact and_congr_right fun _ ↦ isMinOn_inner_add_quad_iff_proj hμ₂ yk (linGradY G H xk yk) yTilde
/-- Uniqueness of the solution to `\eqref{lin2}` when `0 < μ₂`. -/
theorem unique_isSubprobYSolution {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₂ : ℝ} (hμ₂ : 0 < μ₂)
    {xk : X} {yk y₁ y₂ : Y} (hy₁ : IsSubprobYSolution G H μ₂ xk yk y₁)
    (hy₂ : IsSubprobYSolution G H μ₂ xk yk y₂) : y₁ = y₂ := by
  have hp₁ := (isSubprobYSolution_iff_isMinOn_proj hμ₂).mp hy₁
  have hp₂ := (isSubprobYSolution_iff_isMinOn_proj hμ₂).mp hy₂
  exact unique_isMinOn_hilbert convex_spectraplex hp₁.1 hp₂.1 hp₁.2 hp₂.2
end ProjY

/-- Polyhedral `x`-subproblem projection formula (Section 6.1, lines 1069–1077). -/
theorem isSubprobXSolution_diagJordan_iff {p : ℕ} [NeZero p] {Y V : Type*} [AddCommMonoid Y]
    [Module ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : CommJordan.DiagJordan p →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₁ : ℝ} (hμ₁ : 0 < μ₁)
    {xk xTilde : CommJordan.DiagJordan p} {yk : Y} :
    IsSubprobXSolution G H μ₁ xk yk xTilde ↔
      xTilde = projSpectraplexDiag (xk - μ₁⁻¹ • linGradX G H xk yk) :=
  (isSubprobXSolution_iff_isMinOn_proj hμ₁).trans eq_projSpectraplexDiag_iff
/-- Polyhedral `y`-subproblem projection formula (Section 6.1, lines 1069–1077). -/
theorem isSubprobYSolution_diagJordan_iff {q : ℕ} [NeZero q] {X V : Type*} [AddCommMonoid X]
    [Module ℝ X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : X →ₗ[ℝ] V} {H : CommJordan.DiagJordan q →ₗ[ℝ] V} {μ₂ : ℝ} (hμ₂ : 0 < μ₂)
    {xk : X} {yk yTilde : CommJordan.DiagJordan q} :
    IsSubprobYSolution G H μ₂ xk yk yTilde ↔
      yTilde = projSpectraplexDiag (yk - μ₂⁻¹ • linGradY G H xk yk) :=
  (isSubprobYSolution_iff_isMinOn_proj hμ₂).trans eq_projSpectraplexDiag_iff
/-- Ellipsoidal/Lorentz `x`-subproblem projection formula (Section 6.2, lines 1183–1186). -/
theorem isSubprobXSolution_jordanSpin_iff {m : ℕ} {Y V : Type*} [AddCommMonoid Y] [Module ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : JordanSpin m →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₁ : ℝ} (hμ₁ : 0 < μ₁)
    {xk xTilde : JordanSpin m} {yk : Y} :
    IsSubprobXSolution G H μ₁ xk yk xTilde ↔
      xTilde = projSpectraplexSpin (xk - μ₁⁻¹ • linGradX G H xk yk) :=
  (isSubprobXSolution_iff_isMinOn_proj hμ₁).trans eq_projSpectraplexSpin_iff
/-- Ellipsoidal/Lorentz `y`-subproblem projection formula (Section 6.2, lines 1183–1186). -/
theorem isSubprobYSolution_jordanSpin_iff {m : ℕ} {X V : Type*} [AddCommMonoid X] [Module ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : X →ₗ[ℝ] V} {H : JordanSpin m →ₗ[ℝ] V} {μ₂ : ℝ} (hμ₂ : 0 < μ₂)
    {xk : X} {yk yTilde : JordanSpin m} :
    IsSubprobYSolution G H μ₂ xk yk yTilde ↔
      yTilde = projSpectraplexSpin (yk - μ₂⁻¹ • linGradY G H xk yk) :=
  (isSubprobYSolution_iff_isMinOn_proj hμ₂).trans eq_projSpectraplexSpin_iff
/-- SDP `x`-subproblem spectral projection formula (Section 6.3, lines 1290–1305). -/
theorem exists_eigenvector_isSubprobXSolution_jordanSymm {n : ℕ} [NeZero n] {Y V : Type*}
    [AddCommMonoid Y] [Module ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (G : JordanSymm (Fin n) →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {μ₁ : ℝ} (hμ₁ : 0 < μ₁) (xk : JordanSymm (Fin n)) (yk : Y) :
    ∃ (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ),
      Antitone lam ∧
      (xk - μ₁⁻¹ • linGradX G H xk yk).val =
        ∑ i : Fin n, lam i • Matrix.SymmFrobenius.outerSelf (u i) ∧
      let xTilde : JordanSymm (Fin n) :=
        ⟨∑ i : Fin n, (Optimization.projSimplex (WithLp.toLp 2 lam) i) •
          Matrix.SymmFrobenius.outerSelf (u i)⟩
      IsSubprobXSolution G H μ₁ xk yk xTilde ∧
        ∀ x : JordanSymm (Fin n), IsSubprobXSolution G H μ₁ xk yk x ↔ x = xTilde := by
  obtain ⟨u, lam, hanti, hB, hmem, hmin⟩ :=
    exists_eigenvector_proj_sdpSpectraplex (xk - μ₁⁻¹ • linGradX G H xk yk).val
  let xTilde : JordanSymm (Fin n) :=
    ⟨∑ i : Fin n, (Optimization.projSimplex (WithLp.toLp 2 lam) i) •
      Matrix.SymmFrobenius.outerSelf (u i)⟩
  have hxT_sol : IsSubprobXSolution G H μ₁ xk yk xTilde :=
    (isSubprobXSolution_iff_isMinOn_proj hμ₁).mpr
      ⟨mem_spectraplex_jordanSymm_iff.mpr hmem,
        fun _ hz ↦ hmin (mem_spectraplex_jordanSymm_iff.mp hz)⟩
  exact ⟨u, lam, hanti, hB, hxT_sol, fun _ ↦
    ⟨fun hx ↦ unique_isSubprobXSolution hμ₁ hx hxT_sol, fun h ↦ h ▸ hxT_sol⟩⟩
/-- Identification `(nonnegSymmMap n).adjoint = nonnegSymmMapAdjoint n` (Section 6.3, line 1277). -/
theorem nonnegSymmMap_adjoint_eq (n : ℕ) :
    (nonnegSymmMap n).adjoint = nonnegSymmMapAdjoint n := by
  ext X k
  refine congrArg (fun z : CommJordan.DiagJordan (n * (n + 1) / 2) ↦ z.toLp k) ?_
  exact ext_inner_left ℝ fun y ↦ by rw [LinearMap.adjoint_inner_right, inner_nonnegSymmMap_eq]
/-- Nonnegative symmetric matrix `y`-subproblem projection formula (Section 6.3, lines 1306–1315).
-/
theorem isSubprobYSolution_nonnegSymm_iff {n : ℕ} [NeZero n] {X : Type*} [AddCommMonoid X]
    [Module ℝ X] {G : X →ₗ[ℝ] Matrix.SymmFrobenius (Fin n)} {μ₂ : ℝ} (hμ₂ : 0 < μ₂)
    {xk : X} {yk yTilde : CommJordan.DiagJordan (n * (n + 1) / 2)} :
    IsSubprobYSolution G (nonnegSymmMap n) μ₂ xk yk yTilde ↔
      yTilde = projSpectraplexDiag (yk - μ₂⁻¹ • nonnegSymmMapAdjoint n
        (G xk - (fracObj G (nonnegSymmMap n) xk yk * ‖G xk‖ *
          ‖nonnegSymmMap n yk‖⁻¹) • nonnegSymmMap n yk)) := by
  have hn : 0 < n := NeZero.pos n
  have hN : NeZero (n * (n + 1) / 2) := ⟨by
    have hmul : 2 ≤ n * (n + 1) := by nlinarith
    omega⟩
  rw [isSubprobYSolution_iff_isMinOn_proj hμ₂, eq_projSpectraplexDiag_iff, linGradY_def,
    nonnegSymmMap_adjoint_eq]
end ProjectionEquivalence

/-! ### 3. Comment (iv), Lemma 5 (`\eqref{ineqL12}`), Proposition 4, and Proposition 6 -/

section DescentAndProp6
/-- Strict negativity `L_1^k(d_1^k) + L_2^k(d_2^k) < 0` (`Lemma 5`, `\eqref{ineqL12}`). -/
theorem linModelX_add_linModelY_lt_zero {X Y V : Type*}
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {xk xTilde : X} {yk yTilde : Y} (hxk : xk ∈ spectraplex X) (hyk : yk ∈ spectraplex Y)
    (hxT : IsSubprobXSolution G H μ₁ xk yk xTilde) (hyT : IsSubprobYSolution G H μ₂ xk yk yTilde)
    (hnot : ¬IsSubprobXSolution G H μ₁ xk yk xk ∨ ¬IsSubprobYSolution G H μ₂ xk yk yk) :
    linModelX G H xk yk (xTilde - xk) + linModelY G H xk yk (yTilde - yk) < 0 := by
  rcases hnot with hnx | hny
  · have hx := linModelX_sub_lt hxk hxT hnx; have hy := linModelY_sub_le hyk hyT
    nlinarith [sq_nonneg ‖xTilde - xk‖, sq_nonneg ‖yTilde - yk‖]
  · have hx := linModelX_sub_le hxk hxT; have hy := linModelY_sub_lt hyk hyT hny
    nlinarith [sq_nonneg ‖xTilde - xk‖, sq_nonneg ‖yTilde - yk‖]

section DirectionalDerivs
variable {X Y V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Partial directional derivative `⟪∇_x Φ(x^k, y^k), d₁⟫ = (‖G x^k‖ ‖H y^k‖)⁻¹ L_1^k(d₁)`. -/
theorem inner_gradient_fracObj_left_eq {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {xk : X} {yk : Y}
    (hGx : G xk ≠ 0) (hHy : H yk ≠ 0) (d₁ : X) :
    ⟪gradient (fun x' ↦ fracObj G H x' yk) xk, d₁⟫_ℝ =
      (‖G xk‖ * ‖H yk‖)⁻¹ * linModelX G H xk yk d₁ := by
  have hn1 : ‖G xk‖ ≠ 0 := norm_ne_zero_iff.mpr hGx
  have hn2 : ‖H yk‖ ≠ 0 := norm_ne_zero_iff.mpr hHy
  rw [gradient_fracObj_left G H hGx hHy, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left,
    real_inner_comm (G d₁) (H yk), real_inner_comm (G d₁) (G xk), linModelX_def, inner_sub_right,
    inner_smul_right]
  field_simp [hn1, hn2]
/-- Partial directional derivative `⟪∇_y Φ(x^k, y^k), d₂⟫ = (‖G x^k‖ ‖H y^k‖)⁻¹ L_2^k(d₂)`. -/
theorem inner_gradient_fracObj_right_eq {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {xk : X} {yk : Y}
    (hGx : G xk ≠ 0) (hHy : H yk ≠ 0) (d₂ : Y) :
    ⟪gradient (fun y' ↦ fracObj G H xk y') yk, d₂⟫_ℝ =
      (‖G xk‖ * ‖H yk‖)⁻¹ * linModelY G H xk yk d₂ := by
  have hn1 : ‖G xk‖ ≠ 0 := norm_ne_zero_iff.mpr hGx
  have hn2 : ‖H yk‖ ≠ 0 := norm_ne_zero_iff.mpr hHy
  rw [gradient_fracObj_right G H hGx hHy, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left,
    real_inner_comm (H d₂) (G xk), real_inner_comm (H d₂) (H yk), linModelY_def, inner_sub_right,
    inner_smul_right]
  field_simp [hn1, hn2]
/-- Joint Armijo directional derivative identity (`Comment (iv)`, line 894). -/
theorem inner_gradient_fracObj_prodLp_eq {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {xk : X} {yk : Y}
    (hGx : G xk ≠ 0) (hHy : H yk ≠ 0) (d₁ : X) (d₂ : Y) :
    ⟪gradient (fun w : WithLp 2 (X × Y) ↦ fracObj G H w.fst w.snd) (WithLp.toLp 2 (xk, yk)),
        WithLp.toLp 2 (d₁, d₂)⟫_ℝ =
      (linModelX G H xk yk d₁ + linModelY G H xk yk d₂) / (‖G xk‖ * ‖H yk‖) := by
  rw [(hasGradientAt_fracObj_prodLp G H (z := WithLp.toLp 2 (xk, yk)) hGx hHy).gradient,
    WithLp.prod_inner_apply]
  change ⟪(‖G xk‖ * ‖H yk‖)⁻¹ • G.adjoint (H yk) -
        (fracObj G H xk yk / ‖G xk‖ ^ 2) • G.adjoint (G xk), d₁⟫_ℝ +
      ⟪(‖G xk‖ * ‖H yk‖)⁻¹ • H.adjoint (G xk) -
        (fracObj G H xk yk / ‖H yk‖ ^ 2) • H.adjoint (H yk), d₂⟫_ℝ = _
  rw [← gradient_fracObj_left G H hGx hHy, ← gradient_fracObj_right G H hGx hHy,
    inner_gradient_fracObj_left_eq hGx hHy, inner_gradient_fracObj_right_eq hGx hHy,
    ← mul_add, inv_mul_eq_div]
end DirectionalDerivs

/-- **Descent direction (`Proposition 4`, , lines 923–944)**: `(d_1^k, d_2^k)`
is a strict descent direction for `fracObj` at `(x^k, y^k)` when `x^k` or `y^k` is non-optimal. -/
theorem inner_gradient_fracObj_prodLp_lt_zero {X Y V : Type*}
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) {xk xTilde : X} {yk yTilde : Y}
    (hxy : (xk, yk) ∈ spectraplexProd X Y) (hxT : IsSubprobXSolution G H μ₁ xk yk xTilde)
    (hyT : IsSubprobYSolution G H μ₂ xk yk yTilde)
    (hnot : ¬IsSubprobXSolution G H μ₁ xk yk xk ∨ ¬IsSubprobYSolution G H μ₂ xk yk yk) :
    ⟪gradient (fun w : WithLp 2 (X × Y) ↦ fracObj G H w.fst w.snd) (WithLp.toLp 2 (xk, yk)),
        WithLp.toLp 2 (xTilde - xk, yTilde - yk)⟫_ℝ < 0 := by
  have hGx := map_ne_zero_of_mem_spectraplex hG hxy.1
  have hHy := map_ne_zero_of_mem_spectraplex hH hxy.2
  rw [inner_gradient_fracObj_prodLp_eq hGx hHy]
  exact div_neg_of_neg_of_pos (linModelX_add_linModelY_lt_zero hμ₁ hμ₂ hxy.1 hxy.2 hxT hyT hnot)
    (mul_pos (norm_pos_iff.mpr hGx) (norm_pos_iff.mpr hHy))

private lemma isMinOn_inner_add_quad_self_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {eBar : E} (heBar : eBar ∈ S) (g : E)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    IsMinOn (fun e ↦ ⟪e, g⟫_ℝ + (μ / 2) * ‖e - eBar‖ ^ 2) S eBar ↔
      ∀ e ∈ S, 0 ≤ ⟪e - eBar, g⟫_ℝ := by
  refine ⟨fun hmin e he ↦ ?_, fun hall e he ↦ ?_⟩
  · by_contra hneg; push Not at hneg
    set A : ℝ := -⟪e - eBar, g⟫_ℝ; set B : ℝ := (μ / 2) * ‖e - eBar‖ ^ 2
    have hA : 0 < A := neg_pos.mpr hneg; have hB : 0 ≤ B := by positivity
    let t₀ : ℝ := min 1 (A / (2 * B + 1))
    have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos hA (by positivity))
    have hz_mem : (1 - t₀) • eBar + t₀ • e ∈ S :=
      hS heBar he (sub_nonneg.mpr (min_le_left _ _)) ht₀_pos.le (sub_add_cancel 1 t₀)
    have hle : ⟪eBar, g⟫_ℝ + (μ / 2) * ‖eBar - eBar‖ ^ 2 ≤
        ⟪(1 - t₀) • eBar + t₀ • e, g⟫_ℝ + (μ / 2) * ‖((1 - t₀) • eBar + t₀ • e) - eBar‖ ^ 2 :=
      hmin hz_mem
    have hdiff : ((1 - t₀) • eBar + t₀ • e) - eBar = t₀ • (e - eBar) := by module
    have hadd : (1 - t₀) • eBar + t₀ • e = eBar + t₀ • (e - eBar) := by module
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, hdiff, hadd, inner_add_left,
      real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht₀_pos.le] at hle
    have hge : 0 ≤ -A + t₀ * B :=
      nonneg_of_mul_nonneg_right (by dsimp [A, B]; nlinarith : 0 ≤ t₀ * (-A + t₀ * B)) ht₀_pos
    have htB : t₀ * B < A := (mul_le_mul_of_nonneg_right (min_le_right _ _) hB).trans_lt <|
      (mul_lt_mul_of_pos_left (by linarith) (div_pos hA (by positivity))).trans_eq
        (div_mul_cancel₀ A (by positivity))
    linarith
  · change ⟪eBar, g⟫_ℝ + (μ / 2) * ‖eBar - eBar‖ ^ 2 ≤ ⟪e, g⟫_ℝ + (μ / 2) * ‖e - eBar‖ ^ 2
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    have hge := hall e he; rw [inner_sub_left] at hge; nlinarith [sq_nonneg ‖e - eBar‖]

private lemma forall_spectraplex_inner_sub_nonneg_iff {E : Type*}
    [CommJordan.EuclideanJordanAlgebra E] [FiniteDimensional ℝ E] {eBar g : E}
    (horth : ⟪eBar, g⟫_ℝ = 0) :
    (∀ e ∈ spectraplex E, 0 ≤ ⟪e - eBar, g⟫_ℝ) ↔ g ∈ symmetricCone E := by
  rw [← innerDual_symmetricCone, ProperCone.mem_innerDual]
  refine ⟨fun hall u hu ↦ ?_, fun hg e he ↦ by rw [inner_sub_left, horth, sub_zero]; exact hg he.1⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hge := hall _ (inv_inner_one_smul_mem_spectraplex hu hu0)
    rw [inner_sub_left, horth, sub_zero, real_inner_smul_left] at hge
    exact nonneg_of_mul_nonneg_right hge
      (inv_pos.mpr (inner_one_pos_of_mem_symmetricCone_ne_zero hu hu0))

private lemma isSubprobXSolution_self_iff_mem {X Y V : Type*}
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁)
    {xBar : X} {yBar : Y} (hxBar : xBar ∈ spectraplex X) (hGx : G xBar ≠ 0) (hHy : H yBar ≠ 0) :
    IsSubprobXSolution G H μ₁ xBar yBar xBar ↔ linGradX G H xBar yBar ∈ symmetricCone X := by
  rw [isSubprobXSolution_iff, and_iff_right hxBar]
  change IsMinOn (fun x ↦ linModelX G H xBar yBar x + (μ₁ / 2) * ‖x - xBar‖ ^ 2)
    (spectraplex X) xBar ↔ _
  simp_rw [linModelX_eq_inner_linGradX]
  exact (isMinOn_inner_add_quad_self_iff convex_spectraplex hxBar _ hμ₁).trans
    (forall_spectraplex_inner_sub_nonneg_iff
      (by rw [← linModelX_eq_inner_linGradX, linModelX_self_eq_zero hGx hHy]))

private lemma isSubprobYSolution_self_iff_mem {X Y V : Type*}
    [AddCommMonoid X] [Module ℝ X] [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂)
    {xBar : X} {yBar : Y} (hyBar : yBar ∈ spectraplex Y) (hGx : G xBar ≠ 0) (hHy : H yBar ≠ 0) :
    IsSubprobYSolution G H μ₂ xBar yBar yBar ↔ linGradY G H xBar yBar ∈ symmetricCone Y := by
  rw [isSubprobYSolution_iff, and_iff_right hyBar]
  change IsMinOn (fun y ↦ linModelY G H xBar yBar y + (μ₂ / 2) * ‖y - yBar‖ ^ 2)
    (spectraplex Y) yBar ↔ _
  simp_rw [linModelY_eq_inner_linGradY]
  exact (isMinOn_inner_add_quad_self_iff convex_spectraplex hyBar _ hμ₂).trans
    (forall_spectraplex_inner_sub_nonneg_iff
      (by rw [← linModelY_eq_inner_linGradY, linModelY_self_eq_zero hGx hHy]))

/-- **Stationarity characterization via Step-2 subproblems (`Proposition 6`, ,
lines 958–986)**: for `0 ≤ μ₁, μ₂` and `(xBar, yBar) ∈ spectraplexProd X Y`, `(xBar, yBar)` is
stationary for `\eqref{maxfrac}` iff `xBar` solves `\eqref{linbar1}` and `yBar` solves
`\eqref{linbar2}`. -/
theorem isMaxfracStationary_iff_isSubprobSolution {X Y V : Type*}
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {xBar : X} {yBar : Y} (hxy : (xBar, yBar) ∈ spectraplexProd X Y) :
    IsMaxfracStationary G H xBar yBar ↔
      IsSubprobXSolution G H μ₁ xBar yBar xBar ∧ IsSubprobYSolution G H μ₂ xBar yBar yBar := by
  have hGx := map_ne_zero_of_mem_spectraplex hG hxy.1
  have hHy := map_ne_zero_of_mem_spectraplex hH hxy.2
  have hn1 : 0 < ‖G xBar‖ := norm_pos_iff.mpr hGx
  have hn2 : 0 < ‖H yBar‖ := norm_pos_iff.mpr hHy
  rw [isSubprobXSolution_self_iff_mem hμ₁ hxy.1 hGx hHy,
    isSubprobYSolution_self_iff_mem hμ₂ hxy.2 hGx hHy, isMaxfracStationary_iff hG hH]
  set vX : X := ‖H yBar‖⁻¹ • G.adjoint (H yBar) -
    (fracObj G H xBar yBar * ‖G xBar‖⁻¹) • G.adjoint (G xBar)
  set vY : Y := ‖G xBar‖⁻¹ • H.adjoint (G xBar) -
    (fracObj G H xBar yBar * ‖H yBar‖⁻¹) • H.adjoint (H yBar)
  have hX_scale : linGradX G H xBar yBar = ‖H yBar‖ • vX := by
    rw [linGradX_eq_sub]
    change G.adjoint (H yBar) - (fracObj G H xBar yBar * ‖G xBar‖⁻¹ * ‖H yBar‖) •
        G.adjoint (G xBar) =
      ‖H yBar‖ • (‖H yBar‖⁻¹ • G.adjoint (H yBar) -
        (fracObj G H xBar yBar * ‖G xBar‖⁻¹) • G.adjoint (G xBar))
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hn2.ne', one_smul, smul_smul,
      show ‖H yBar‖ * (fracObj G H xBar yBar * ‖G xBar‖⁻¹) =
        fracObj G H xBar yBar * ‖G xBar‖⁻¹ * ‖H yBar‖ by ring]
  have hY_scale : linGradY G H xBar yBar = ‖G xBar‖ • vY := by
    rw [linGradY_eq_sub]
    change H.adjoint (G xBar) - (fracObj G H xBar yBar * ‖G xBar‖ * ‖H yBar‖⁻¹) •
        H.adjoint (H yBar) =
      ‖G xBar‖ • (‖G xBar‖⁻¹ • H.adjoint (G xBar) -
        (fracObj G H xBar yBar * ‖H yBar‖⁻¹) • H.adjoint (H yBar))
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hn1.ne', one_smul, smul_smul,
      show ‖G xBar‖ * (fracObj G H xBar yBar * ‖H yBar‖⁻¹) =
        fracObj G H xBar yBar * ‖G xBar‖ * ‖H yBar‖⁻¹ by ring]
  have horthX : ⟪xBar, vX⟫_ℝ = 0 := by
    have h0 : ⟪xBar, linGradX G H xBar yBar⟫_ℝ = 0 := by
      rw [← linModelX_eq_inner_linGradX, linModelX_self_eq_zero hGx hHy]
    rw [hX_scale, real_inner_smul_right] at h0; exact (mul_eq_zero.mp h0).resolve_left hn2.ne'
  have horthY : ⟪yBar, vY⟫_ℝ = 0 := by
    have h0 : ⟪yBar, linGradY G H xBar yBar⟫_ℝ = 0 := by
      rw [← linModelY_eq_inner_linGradY, linModelY_self_eq_zero hGx hHy]
    rw [hY_scale, real_inner_smul_right] at h0; exact (mul_eq_zero.mp h0).resolve_left hn1.ne'
  refine ⟨fun ⟨_, hdX, _, _, hdY, _, _, _⟩ ↦
      ⟨hX_scale ▸ (symmetricCone X).smul_mem hdX hn2.le,
        hY_scale ▸ (symmetricCone Y).smul_mem hdY hn1.le⟩,
    fun ⟨hgX, hgY⟩ ↦ ⟨hxy.1.1, ?_, horthX, hxy.2.1, ?_, horthY, hxy.1.2, hxy.2.2⟩⟩
  · have hs := (symmetricCone X).smul_mem hgX (inv_nonneg.mpr hn2.le)
    rwa [hX_scale, smul_smul, inv_mul_cancel₀ hn2.ne', one_smul] at hs
  · have hs := (symmetricCone Y).smul_mem hgY (inv_nonneg.mpr hn1.le)
    rwa [hY_scale, smul_smul, inv_mul_cancel₀ hn1.ne', one_smul] at hs
end DescentAndProp6

/-! ### 4. Joint Non-Vacuity Witness on `CommJordan.DiagJordan 2` -/

/-- Concrete intended-domain witness on `ProperCone.nonnegOrthant (Fin 2)` (`DiagJordan 2`):
strict descent at `((1, 0), (3/7, 4/7))` (`Proposition 4`) and joint stationarity/subproblem
fixed-point optimality at `((1, 0), (0, 1))` (`Proposition 6`). -/
theorem diagJordanTwo_partialLinearization_witness :
    let G := (CommJordan.DiagJordan.toLpLinearIsometryEquiv 2).toLinearMap
    let xk : CommJordan.DiagJordan 2 := ⟨!₂[(1 : ℝ), 0]⟩
    let yk : CommJordan.DiagJordan 2 := ⟨!₂[(3 / 7 : ℝ), 4 / 7]⟩
    let xTilde := projSpectraplexDiag (xk - (1 : ℝ)⁻¹ • linGradX G G xk yk)
    let yTilde := projSpectraplexDiag (yk - (1 : ℝ)⁻¹ • linGradY G G xk yk)
    let yBar : CommJordan.DiagJordan 2 := ⟨!₂[(0 : ℝ), 1]⟩
    (xk, yk) ∈ spectraplexProd (CommJordan.DiagJordan 2) (CommJordan.DiagJordan 2) ∧
      ¬IsSubprobYSolution G G 1 xk yk yk ∧
      IsSubprobXSolution G G 1 xk yk xTilde ∧ IsSubprobYSolution G G 1 xk yk yTilde ∧
      ⟪gradient (fun w : WithLp 2 (CommJordan.DiagJordan 2 × CommJordan.DiagJordan 2) ↦
          fracObj G G w.fst w.snd) (WithLp.toLp 2 (xk, yk)),
        WithLp.toLp 2 (xTilde - xk, yTilde - yk)⟫_ℝ < 0 ∧
      IsMaxfracStationary G G xk yBar ∧
      IsSubprobXSolution G G 1 xk yBar xk ∧ IsSubprobYSolution G G 1 xk yBar yBar := by
  intro G xk yk xTilde yTilde yBar
  have hG : ∀ z : CommJordan.DiagJordan 2, G z = z.toLp := fun _ ↦ rfl
  have hLisc := isLiscRep_nonnegOrthant 2
  have hxk : xk ∈ spectraplex (CommJordan.DiagJordan 2) :=
    mem_spectraplex_diagJordan_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [xk], by
      simp [Fin.sum_univ_two, xk]⟩
  have hyk : yk ∈ spectraplex (CommJordan.DiagJordan 2) :=
    mem_spectraplex_diagJordan_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [yk], by
      norm_num [Fin.sum_univ_two, yk]⟩
  have hyBar : yBar ∈ spectraplex (CommJordan.DiagJordan 2) :=
    mem_spectraplex_diagJordan_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [yBar], by
      simp [Fin.sum_univ_two, yBar]⟩
  have hGxk_norm : ‖G xk‖ = 1 := by
    rw [hG, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_two, xk]
  have hGyk_norm : ‖G yk‖ = 5 / 7 := by
    rw [hG, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_two, yk]
  have hcoord : ∀ (z : CommJordan.DiagJordan 2) (i : Fin 2),
      z.toLp i = ⟪CommJordan.DiagJordan.basisIdem i, z⟫_ℝ := fun z i ↦ by
    change z.toLp i = ⟪(CommJordan.DiagJordan.basisIdem i).toLp, z.toLp⟫_ℝ
    fin_cases i <;> simp [PiLp.inner_apply, CommJordan.DiagJordan.basisIdem_apply]
  have hnotY : ¬IsSubprobYSolution G G 1 xk yk yk := by
    rw [isSubprobYSolution_self_iff_mem zero_le_one hyk (map_ne_zero_of_mem_spectraplex hLisc hxk)
      (map_ne_zero_of_mem_spectraplex hLisc hyk), mem_symmetricCone_diagJordan_iff]
    intro hmem
    have hval : (linGradY G G xk yk).toLp 1 = -12 / 25 := by
      rw [hcoord _ 1, ← linModelY_eq_inner_linGradY, linModelY_def, fracObj_apply, hGxk_norm,
        hGyk_norm, hG, hG, hG]
      simp [PiLp.inner_apply, xk, yk, CommJordan.DiagJordan.basisIdem_apply]; norm_num
    linarith [hmem 1]
  have hxT : IsSubprobXSolution G G 1 xk yk xTilde :=
    (isSubprobXSolution_diagJordan_iff zero_lt_one).mpr rfl
  have hyT : IsSubprobYSolution G G 1 xk yk yTilde :=
    (isSubprobYSolution_diagJordan_iff zero_lt_one).mpr rfl
  have hstat : IsMaxfracStationary G G xk yBar := by
    refine (isMaxfracStationary_iff_isSubprobSolution hLisc hLisc zero_le_one zero_le_one
      ⟨hxk, hyBar⟩).mpr ⟨(isSubprobXSolution_self_iff_mem zero_le_one hxk
        (map_ne_zero_of_mem_spectraplex hLisc hxk) (map_ne_zero_of_mem_spectraplex hLisc hyBar)).mpr
        (mem_symmetricCone_diagJordan_iff.mpr fun i ↦ by
          rw [hcoord _ i, ← linModelX_eq_inner_linGradX, linModelX_def, fracObj_apply, hG, hG, hG]
          fin_cases i <;> simp [PiLp.inner_apply, xk, yBar, CommJordan.DiagJordan.basisIdem_apply]),
      (isSubprobYSolution_self_iff_mem zero_le_one hyBar
        (map_ne_zero_of_mem_spectraplex hLisc hxk) (map_ne_zero_of_mem_spectraplex hLisc hyBar)).mpr
        (mem_symmetricCone_diagJordan_iff.mpr fun i ↦ by
          rw [hcoord _ i, ← linModelY_eq_inner_linGradY, linModelY_def, fracObj_apply, hG, hG, hG]
          fin_cases i <;> simp [PiLp.inner_apply, xk, yBar, CommJordan.DiagJordan.basisIdem_apply])⟩
  have hsub := (isMaxfracStationary_iff_isSubprobSolution hLisc hLisc zero_le_one zero_le_one
    ⟨hxk, hyBar⟩).mp hstat
  exact ⟨⟨hxk, hyk⟩, hnotY, hxT, hyT,
    inner_gradient_fracObj_prodLp_lt_zero hLisc hLisc zero_le_one zero_le_one ⟨hxk, hyk⟩ hxT hyT
      (Or.inr hnotY), hstat, hsub.1, hsub.2⟩

end Papers.arxiv_2310_00081
