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

public import Papers.arxiv_2310_00081.FractionalProgram
public import Papers.arxiv_2310_00081.LiscCones
public import Papers.arxiv_2310_00081.Stationarity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2310_00081.PolyhedralCones

/-!
# Dinkelbach Parametric Biconvex Program for Critical Angles

This module formalizes the first half of Section 5 (, lines 765–838) of
Welington de Oliveira, Valentina Sessa, and David Sossa, *"Computing critical angles between two
convex cones"* (`arXiv:2310.00081v1`), in Lean with standard Lean axioms:
1. **Dinkelbach program `BCP_δ` (`\eqref{bcp}`, Eq. `(23)`)**: `normProdObj`, `bcpObj`,
   `bcpObj_comm`, `bcpObj_self_eq_zero`, `IsBcpSolution`, `HasBcpMultipliers`,
   `IsBcpStationary`.
2. **Biconvexity (`Remark 1`, lines 776–778)**: componentwise convexity on `Set.univ` of
   `maxpolObj`, `normProdObj`, and `bcpObj` when `δ ≤ 0`.
3. **Gradients (`\eqref{gradx}`, `\eqref{grady}`, Eqs. `(24a)`–`(24b)`)**:
   `hasGradientAt_bcpObj_left`, `gradient_bcpObj_left`, `hasGradientAt_bcpObj_right`,
   `gradient_bcpObj_right`, and `hasGradientAt_bcpObj_prodLp` on `WithLp 2 (X × Y)`.
4. **Equivalence with `\eqref{maxfrac}` (`Theorem 3`, , lines 793–830)**:
   `stationaryMultipliers_bcp_eq_zero`, `isBcpStationary_iff`, componentwise and joint variational
   inequality characterizations, `isBcpStationary_iff_isMaxfracStationary`, and
   `isBcpSolution_iff_isMaxfracSolution`.
5. **Critical and antipodal pairs (`Corollary 3`, , lines 832–837)**:
   `IsBcpStationary.isCriticalPair`, `IsBcpSolution.isAntipodalPair`,
   `exists_isBcpStationary_of_isCriticalPair`, `exists_isBcpSolution_of_isAntipodalPair`,
   `IsBcpSolution.isBcpStationary`, and a concrete rank-`2` witness on `CommJordan.DiagJordan 2`.

## Main declarations

- `Papers.arxiv_2310_00081.normProdObj`, `Papers.arxiv_2310_00081.bcpObj`,
  `Papers.arxiv_2310_00081.bcpObj_comm`, `Papers.arxiv_2310_00081.bcpObj_self_eq_zero`,
  `Papers.arxiv_2310_00081.IsBcpSolution`, `Papers.arxiv_2310_00081.HasBcpMultipliers`,
  `Papers.arxiv_2310_00081.IsBcpStationary`.
- `Papers.arxiv_2310_00081.convexOn_maxpolObj_left`,
  `Papers.arxiv_2310_00081.convexOn_maxpolObj_right`,
  `Papers.arxiv_2310_00081.convexOn_normProdObj_left`,
  `Papers.arxiv_2310_00081.convexOn_normProdObj_right`,
  `Papers.arxiv_2310_00081.convexOn_bcpObj_left_of_nonpos`,
  `Papers.arxiv_2310_00081.convexOn_bcpObj_right_of_nonpos`.
- `Papers.arxiv_2310_00081.hasGradientAt_bcpObj_left`,
  `Papers.arxiv_2310_00081.gradient_bcpObj_left`,
  `Papers.arxiv_2310_00081.hasGradientAt_bcpObj_right`,
  `Papers.arxiv_2310_00081.gradient_bcpObj_right`,
  `Papers.arxiv_2310_00081.hasGradientAt_bcpObj_prodLp`.
- `Papers.arxiv_2310_00081.stationaryMultipliers_bcp_eq_zero`,
  `Papers.arxiv_2310_00081.isBcpStationary_iff`,
  `Papers.arxiv_2310_00081.isMaxfracStationary_iff_componentwise_inner_gradient_bcpObj_nonneg`,
  `Papers.arxiv_2310_00081.isMaxfracStationary_iff_forall_inner_gradient_bcpObj_nonneg`,
  `Papers.arxiv_2310_00081.isBcpStationary_iff_isMaxfracStationary`,
  `Papers.arxiv_2310_00081.bcpObj_nonneg_iff_le_fracObj`,
  `Papers.arxiv_2310_00081.isBcpSolution_iff_isMaxfracSolution`.
- `Papers.arxiv_2310_00081.IsBcpStationary.isCriticalPair`,
  `Papers.arxiv_2310_00081.IsBcpSolution.isAntipodalPair`,
  `Papers.arxiv_2310_00081.exists_isBcpStationary_of_isCriticalPair`,
  `Papers.arxiv_2310_00081.exists_isBcpSolution_of_isAntipodalPair`,
  `Papers.arxiv_2310_00081.IsBcpSolution.isBcpStationary`,
  `Papers.arxiv_2310_00081.diagJordanTwo_bcp_solution_and_stationary_witness`.

## Source correspondence

`main.tex`, Section 5 (, lines 765–838):
`\eqref{bcp}` (Eq. `(23)`), Remark 1, `\eqref{gradx}`–`\eqref{grady}` (Eqs. `(24a)`–`(24b)`),
Theorem 3 (, Eq. `(25)` `\eqref{ineqth}`), and Corollary 3.

## Formalization Notes

None.
-/

public section
open Set
open scoped InnerProductSpace
namespace Papers.arxiv_2310_00081

/-! ### 1. Dinkelbach Parametric Program `\eqref{bcp}` (Eq. `(23)`) and Remark 1 Biconvexity -/

section BcpNormProd
variable {X Y V : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Norm-product map `(x, y) ↦ ‖G x‖ * ‖H y‖` denoted `\mathcal{D}(x, y)` in Remark 1. -/
noncomputable def normProdObj (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) : ℝ := ‖G x‖ * ‖H y‖
/-- Definitional unfolding of `normProdObj`. -/
theorem normProdObj_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    normProdObj G H x y = ‖G x‖ * ‖H y‖ := by rfl
/-- Characterization of `normProdObj`. -/
@[simp, grind =] theorem normProdObj_apply (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    normProdObj G H x y = ‖G x‖ * ‖H y‖ := by rfl
/-- Convexity of `x ↦ normProdObj G H x y` on `Set.univ` (`Remark 1`). -/
theorem convexOn_normProdObj_left (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (y : Y) :
    ConvexOn ℝ Set.univ (fun x : X ↦ normProdObj G H x y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb _ ↦ ?_⟩
  simp only [normProdObj_apply, smul_eq_mul, map_add, map_smul]
  calc ‖a • G x₁ + b • G x₂‖ * ‖H y‖ ≤ (‖a • G x₁‖ + ‖b • G x₂‖) * ‖H y‖ :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    _ = a * (‖G x₁‖ * ‖H y‖) + b * (‖G x₂‖ * ‖H y‖) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
/-- Convexity of `y ↦ normProdObj G H x y` on `Set.univ` (`Remark 1`). -/
theorem convexOn_normProdObj_right (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) :
    ConvexOn ℝ Set.univ (fun y : Y ↦ normProdObj G H x y) := by
  simpa only [normProdObj_apply, mul_comm ‖G x‖] using convexOn_normProdObj_left H G x
end BcpNormProd

section BcpObjectiveAndConvexity
variable {X Y V : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Dinkelbach parametric objective `f_δ(x, y) := ⟪G x, H y⟫_ℝ - δ * (‖G x‖ * ‖H y‖)` (Eq. `(23)`).
-/
noncomputable def bcpObj (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) (y : Y) : ℝ :=
  ⟪G x, H y⟫_ℝ - δ * (‖G x‖ * ‖H y‖)
/-- Definitional unfolding of `bcpObj`. -/
theorem bcpObj_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) (y : Y) :
    bcpObj G H δ x y = ⟪G x, H y⟫_ℝ - δ * (‖G x‖ * ‖H y‖) := by rfl
/-- Characterization of `bcpObj`. -/
@[simp, grind =] theorem bcpObj_apply (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) (y : Y) :
    bcpObj G H δ x y = ⟪G x, H y⟫_ℝ - δ * (‖G x‖ * ‖H y‖) := by rfl
/-- Argument swap symmetry `bcpObj G H δ x y = bcpObj H G δ y x`. -/
theorem bcpObj_comm (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) (y : Y) :
    bcpObj G H δ x y = bcpObj H G δ y x := by
  rw [bcpObj_apply, bcpObj_apply, real_inner_comm (H y) (G x), mul_comm ‖G x‖ ‖H y‖]
/-- Exact vanishing `f_δ(x, y) = 0` at `δ = fracObj G H x y` for every `x : X` and `y : Y`. -/
theorem bcpObj_self_eq_zero (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    bcpObj G H (fracObj G H x y) x y = 0 := by
  rcases eq_or_ne (‖G x‖ * ‖H y‖) 0 with h0 | hne
  · rcases mul_eq_zero.mp h0 with hx0 | hy0 <;> simp [norm_eq_zero.mp ‹_›]
  · rw [bcpObj_apply, fracObj_apply, div_mul_cancel₀ _ hne, sub_self]
/-- Convexity of `x ↦ maxpolObj G H x y` on `Set.univ` (`Remark 1`, bilinearity in `x`). -/
theorem convexOn_maxpolObj_left (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (y : Y) :
    ConvexOn ℝ Set.univ (fun x : X ↦ maxpolObj G H x y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩
  simp only [maxpolObj_apply, smul_eq_mul, map_add, map_smul, inner_add_left, real_inner_smul_left]
  exact le_rfl
/-- Convexity of `y ↦ maxpolObj G H x y` on `Set.univ` (`Remark 1`, bilinearity in `y`). -/
theorem convexOn_maxpolObj_right (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) :
    ConvexOn ℝ Set.univ (fun y : Y ↦ maxpolObj G H x y) := by
  simpa only [maxpolObj_apply, real_inner_comm (H _) (G x)] using convexOn_maxpolObj_left H G x
/-- When `δ ≤ 0`, `x ↦ bcpObj G H δ x y` is convex on `Set.univ` (`Remark 1`). -/
theorem convexOn_bcpObj_left_of_nonpos (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) {δ : ℝ} (hδ : δ ≤ 0)
    (y : Y) : ConvexOn ℝ Set.univ (fun x : X ↦ bcpObj G H δ x y) := by
  convert (convexOn_maxpolObj_left G H y).add
    ((convexOn_normProdObj_left G H y).smul (neg_nonneg.mpr hδ)) using 1
  ext x; simp only [Pi.add_apply, smul_eq_mul, bcpObj_apply, maxpolObj_apply, normProdObj_apply]
  ring
/-- When `δ ≤ 0`, `y ↦ bcpObj G H δ x y` is convex on `Set.univ` (`Remark 1`). -/
theorem convexOn_bcpObj_right_of_nonpos (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) {δ : ℝ} (hδ : δ ≤ 0)
    (x : X) : ConvexOn ℝ Set.univ (fun y : Y ↦ bcpObj G H δ x y) := by
  simpa only [bcpObj_comm G H δ x] using convexOn_bcpObj_left_of_nonpos H G hδ x
end BcpObjectiveAndConvexity

section BcpModel
variable {X Y V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Global optimality predicate for `BCP_δ` (`\eqref{bcp}`), instantiated from `IsModelSolution`. -/
def IsBcpSolution (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) (y : Y) : Prop :=
  IsModelSolution (symmetricCone X) (symmetricCone Y)
    (bcpObj G H δ) innerOneSubOne innerOneSubOne x y
/-- Definitional unfolding of `IsBcpSolution` in terms of `IsModelSolution`. -/
theorem isBcpSolution_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) (y : Y) :
    IsBcpSolution G H δ x y = IsModelSolution (symmetricCone X) (symmetricCone Y)
      (bcpObj G H δ) innerOneSubOne innerOneSubOne x y := by rfl
/-- Characterization of `IsBcpSolution G H δ x y` over `spectraplexProd X Y`. -/
@[simp, grind =] theorem isBcpSolution_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {δ : ℝ} {x : X} {y : Y} :
    IsBcpSolution G H δ x y ↔ (x ∈ spectraplex X ∧ y ∈ spectraplex Y) ∧
      IsMinOn (fun p : X × Y ↦ bcpObj G H δ p.1 p.2) (spectraplexProd X Y) (x, y) := by
  rw [isBcpSolution_def, isModelSolution_iff]
  change IsMaxfracFeasible X Y x y ∧
      IsMinOn (fun p : X × Y ↦ bcpObj G H δ p.1 p.2) (maxfracFeasibleSet X Y) (x, y) ↔ _
  rw [isMaxfracFeasible_iff_mem, maxfracFeasibleSet_eq_spectraplexProd]
/-- Stationary multiplier predicate for `BCP_δ` (`\eqref{bcp}`). -/
def HasBcpMultipliers (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) (y : Y) (γ₁ γ₂ : ℝ) : Prop :=
  HasStationaryMultipliers (symmetricCone X) (symmetricCone Y)
    (bcpObj G H δ) innerOneSubOne innerOneSubOne x y γ₁ γ₂
/-- Definitional unfolding of `HasBcpMultipliers`. -/
theorem hasBcpMultipliers_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) (y : Y) (γ₁ γ₂ : ℝ) :
    HasBcpMultipliers G H δ x y γ₁ γ₂ = HasStationaryMultipliers (symmetricCone X) (symmetricCone Y)
      (bcpObj G H δ) innerOneSubOne innerOneSubOne x y γ₁ γ₂ := by rfl
/-- Complementarity stationarity predicate for `BCP_δ` (`\eqref{bcp}`). -/
def IsBcpStationary (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) (y : Y) : Prop :=
  IsStationaryPoint (symmetricCone X) (symmetricCone Y)
    (bcpObj G H δ) innerOneSubOne innerOneSubOne x y
/-- Definitional unfolding of `IsBcpStationary`. -/
theorem isBcpStationary_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) (y : Y) :
    IsBcpStationary G H δ x y = IsStationaryPoint (symmetricCone X) (symmetricCone Y)
      (bcpObj G H δ) innerOneSubOne innerOneSubOne x y := by rfl
/-- Characterization of `IsBcpStationary G H δ x y` via existence of stationary multipliers. -/
theorem isBcpStationary_iff_exists {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {δ : ℝ} {x : X} {y : Y} :
    IsBcpStationary G H δ x y ↔ ∃ γ₁ γ₂ : ℝ, HasBcpMultipliers G H δ x y γ₁ γ₂ := by
  rw [isBcpStationary_def, isStationaryPoint_iff]; simp_rw [hasBcpMultipliers_def]
end BcpModel

/-! ### 2. Partial and Joint Gradients `(24a)`–`(24b)` (`\eqref{gradx}`, `\eqref{grady}`) -/

section BcpLeftGrad
variable {X Y V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommMonoid Y] [Module ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Partial Fréchet gradient `\eqref{gradx}` (Eq. `(24a)`) of `x' ↦ bcpObj G H δ x' y` when
`G x ≠ 0`. -/
theorem hasGradientAt_bcpObj_left (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (y : Y) {x : X}
    (hGx : G x ≠ 0) : HasGradientAt (fun x' : X ↦ bcpObj G H δ x' y)
      (G.adjoint (H y) - (δ * ‖G x‖⁻¹ * ‖H y‖) • G.adjoint (G x)) x := by
  have := FiniteDimensional.completeSpace ℝ X; have := FiniteDimensional.completeSpace ℝ V
  have h1 := (hasGradientAt_maxpolObj_left G H y x).hasFDerivAt
  have hnorm := (hasGradientAt_norm hGx).hasFDerivAt.comp x G.toContinuousLinearMap.hasFDerivAt
  have hderiv : InnerProductSpace.toDual ℝ X
      (G.adjoint (H y) - (δ * ‖G x‖⁻¹ * ‖H y‖) • G.adjoint (G x)) =
      InnerProductSpace.toDual ℝ X (G.adjoint (H y)) - (δ * ‖H y‖) •
        ((InnerProductSpace.toDual ℝ V (‖G x‖⁻¹ • G x)).comp G.toContinuousLinearMap) := by
    ext w; simp only [InnerProductSpace.toDual_apply_apply, inner_sub_left, real_inner_smul_left,
      LinearMap.adjoint_inner_left, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', smul_eq_mul]; ring
  rw [hasGradientAt_iff_hasFDerivAt, hderiv]
  refine (h1.sub (hnorm.const_mul (δ * ‖H y‖))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x' ↦ ?_)
  change bcpObj G H δ x' y = ⟪G x', H y⟫_ℝ - (δ * ‖H y‖) * ‖G x'‖; rw [bcpObj_apply]; ring
/-- Partial gradient formula `\eqref{gradx}` (Eq. `(24a)`) for `x' ↦ bcpObj G H δ x' y`. -/
theorem gradient_bcpObj_left (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (y : Y) {x : X}
    (hGx : G x ≠ 0) : gradient (fun x' : X ↦ bcpObj G H δ x' y) x =
      G.adjoint (H y) - (δ * ‖G x‖⁻¹ * ‖H y‖) • G.adjoint (G x) := by
  exact (hasGradientAt_bcpObj_left G H δ y hGx).gradient
end BcpLeftGrad

section BcpRightGrad
variable {X Y V : Type*} [AddCommMonoid X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Partial Fréchet gradient `\eqref{grady}` (Eq. `(24b)`) of `y' ↦ bcpObj G H δ x y'` when
`H y ≠ 0`. -/
theorem hasGradientAt_bcpObj_right (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) {y : Y}
    (hHy : H y ≠ 0) : HasGradientAt (fun y' : Y ↦ bcpObj G H δ x y')
      (H.adjoint (G x) - (δ * ‖H y‖⁻¹ * ‖G x‖) • H.adjoint (H y)) y := by
  simpa only [bcpObj_comm G H δ x] using hasGradientAt_bcpObj_left H G δ x hHy
/-- Partial gradient formula `\eqref{grady}` (Eq. `(24b)`) for `y' ↦ bcpObj G H δ x y'`. -/
theorem gradient_bcpObj_right (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) (x : X) {y : Y}
    (hHy : H y ≠ 0) : gradient (fun y' : Y ↦ bcpObj G H δ x y') y =
      H.adjoint (G x) - (δ * ‖H y‖⁻¹ * ‖G x‖) • H.adjoint (H y) := by
  exact (hasGradientAt_bcpObj_right G H δ x hHy).gradient
end BcpRightGrad

/-- Joint Fréchet gradient of `w ↦ bcpObj G H δ w.fst w.snd` on `WithLp 2 (X × Y)` whenever
`G z.fst ≠ 0` and `H z.snd ≠ 0` (lines 780–786). -/
theorem hasGradientAt_bcpObj_prodLp {X Y V : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (δ : ℝ) {z : WithLp 2 (X × Y)}
    (hGx : G z.fst ≠ 0) (hHy : H z.snd ≠ 0) :
    HasGradientAt (fun w : WithLp 2 (X × Y) ↦ bcpObj G H δ w.fst w.snd)
      (WithLp.toLp 2
        (G.adjoint (H z.snd) - (δ * ‖G z.fst‖⁻¹ * ‖H z.snd‖) • G.adjoint (G z.fst),
          H.adjoint (G z.fst) - (δ * ‖H z.snd‖⁻¹ * ‖G z.fst‖) • H.adjoint (H z.snd))) z := by
  have := FiniteDimensional.completeSpace ℝ X; have := FiniteDimensional.completeSpace ℝ Y
  have := FiniteDimensional.completeSpace ℝ V
  let Gf : WithLp 2 (X × Y) →L[ℝ] V := G.toContinuousLinearMap.comp (WithLp.fstL 2 ℝ X Y)
  let Hf : WithLp 2 (X × Y) →L[ℝ] V := H.toContinuousLinearMap.comp (WithLp.sndL 2 ℝ X Y)
  have hnum := Gf.hasFDerivAt.inner ℝ Hf.hasFDerivAt (x := z)
  have hnorm1 := (hasGradientAt_norm hGx).hasFDerivAt.comp z Gf.hasFDerivAt
  have hnorm2 := (hasGradientAt_norm hHy).hasFDerivAt.comp z Hf.hasFDerivAt
  have hderiv : InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))
      (WithLp.toLp 2
        (G.adjoint (H z.snd) - (δ * ‖G z.fst‖⁻¹ * ‖H z.snd‖) • G.adjoint (G z.fst),
          H.adjoint (G z.fst) - (δ * ‖H z.snd‖⁻¹ * ‖G z.fst‖) • H.adjoint (H z.snd))) =
      (fderivInnerCLM ℝ (Gf z, Hf z)).comp (Gf.prod Hf) -
        δ • (‖G z.fst‖ • ((InnerProductSpace.toDual ℝ V (‖H z.snd‖⁻¹ • H z.snd)).comp Hf) +
          ‖H z.snd‖ • ((InnerProductSpace.toDual ℝ V (‖G z.fst‖⁻¹ • G z.fst)).comp Gf)) := by
    ext w; simp only [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, inner_sub_left,
      real_inner_smul_left, LinearMap.adjoint_inner_left, sub_apply, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul,
      Gf, Hf]
    change (⟪H z.snd, G w.fst⟫_ℝ - δ * ‖G z.fst‖⁻¹ * ‖H z.snd‖ * ⟪G z.fst, G w.fst⟫_ℝ) +
        (⟪G z.fst, H w.snd⟫_ℝ - δ * ‖H z.snd‖⁻¹ * ‖G z.fst‖ * ⟪H z.snd, H w.snd⟫_ℝ) = _
    rw [real_inner_comm (H z.snd) (G w.fst)]; ring
  rw [hasGradientAt_iff_hasFDerivAt, hderiv]
  refine (hnum.sub ((hnorm1.mul hnorm2).const_mul δ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [bcpObj_apply, Gf, Hf]

/-! ### 3. Theorem 3 and Variational Inequality Characterization -/

section BcpTheorem3Stationarity
variable {X Y V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
omit [FiniteDimensional ℝ Y] in
private lemma inner_self_gradient_bcpObj_left (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    (δ : ℝ) (y : Y) {x : X} (hGx : G x ≠ 0) :
    ⟪x, gradient (fun x' : X ↦ bcpObj G H δ x' y) x⟫_ℝ = bcpObj G H δ x y := by
  rw [gradient_bcpObj_left G H δ y hGx, inner_sub_right, inner_smul_right,
    LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    bcpObj_apply]; field_simp [norm_ne_zero_iff.mpr hGx]
omit [FiniteDimensional ℝ X] in
private lemma inner_self_gradient_bcpObj_right (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    (δ : ℝ) (x : X) {y : Y} (hHy : H y ≠ 0) :
    ⟪y, gradient (fun y' : Y ↦ bcpObj G H δ x y') y⟫_ℝ = bcpObj G H δ x y := by
  simpa only [bcpObj_comm G H δ x] using inner_self_gradient_bcpObj_left H G δ x hHy
/-- Vanishing of the Lagrange multipliers for `BCP_δ` at `δ = fracObj G H xBar yBar` (`Theorem 3`):
under `hG : IsLiscRep G P` and `hH : IsLiscRep H Q`, `γ₁ = 0 ∧ γ₂ = 0`. -/
theorem stationaryMultipliers_bcp_eq_zero {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V}
    (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {xBar : X} {yBar : Y} {γ₁ γ₂ : ℝ}
    (h : HasBcpMultipliers G H (fracObj G H xBar yBar) xBar yBar γ₁ γ₂) : γ₁ = 0 ∧ γ₂ = 0 := by
  rcases h with ⟨hx, _, horth_x, hy, _, horth_y, hφ₁, hφ₂⟩
  have h1x := sub_eq_zero.mp hφ₁; have h1y := sub_eq_zero.mp hφ₂
  have hGx := map_ne_zero_of_mem_spectraplex hG ⟨hx, h1x⟩
  have hHy := map_ne_zero_of_mem_spectraplex hH ⟨hy, h1y⟩
  rw [inner_add_right, inner_smul_right, gradient_innerOneSubOne,
    inner_self_gradient_bcpObj_left G H _ yBar hGx, bcpObj_self_eq_zero, zero_add,
    real_inner_comm 1 xBar, h1x, mul_one] at horth_x
  rw [inner_add_right, inner_smul_right, gradient_innerOneSubOne,
    inner_self_gradient_bcpObj_right G H _ xBar hHy, bcpObj_self_eq_zero, zero_add,
    real_inner_comm 1 yBar, h1y, mul_one] at horth_y
  exact ⟨horth_x, horth_y⟩
/-- Complementarity characterization of stationarity for `BCP_δ` at `δ = fracObj G H xBar yBar`
(lines 811–818 in `Theorem 3`). -/
theorem isBcpStationary_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V}
    (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {xBar : X} {yBar : Y} :
    IsBcpStationary G H (fracObj G H xBar yBar) xBar yBar ↔
      xBar ∈ symmetricCone X ∧
        G.adjoint (H yBar) - (fracObj G H xBar yBar * ‖G xBar‖⁻¹ * ‖H yBar‖) •
          G.adjoint (G xBar) ∈ symmetricCone X ∧
        ⟪xBar, G.adjoint (H yBar) - (fracObj G H xBar yBar * ‖G xBar‖⁻¹ * ‖H yBar‖) •
          G.adjoint (G xBar)⟫_ℝ = 0 ∧
        yBar ∈ symmetricCone Y ∧
        H.adjoint (G xBar) - (fracObj G H xBar yBar * ‖H yBar‖⁻¹ * ‖G xBar‖) •
          H.adjoint (H yBar) ∈ symmetricCone Y ∧
        ⟪yBar, H.adjoint (G xBar) - (fracObj G H xBar yBar * ‖H yBar‖⁻¹ * ‖G xBar‖) •
          H.adjoint (H yBar)⟫_ℝ = 0 ∧
        ⟪(1 : X), xBar⟫_ℝ = 1 ∧ ⟪(1 : Y), yBar⟫_ℝ = 1 := by
  constructor
  · rintro ⟨γ₁, γ₂, hmult⟩
    obtain ⟨rfl, rfl⟩ := stationaryMultipliers_bcp_eq_zero hG hH hmult
    rcases hmult with ⟨hx, hdX, horth_x, hy, hdY, horth_y, hφ₁, hφ₂⟩
    have h1x := sub_eq_zero.mp hφ₁; have h1y := sub_eq_zero.mp hφ₂
    have hGx := map_ne_zero_of_mem_spectraplex hG ⟨hx, h1x⟩
    have hHy := map_ne_zero_of_mem_spectraplex hH ⟨hy, h1y⟩
    simp only [zero_smul, add_zero, innerDual_symmetricCone, gradient_bcpObj_left G H _ yBar hGx,
      gradient_bcpObj_right G H _ xBar hHy] at hdX horth_x hdY horth_y
    exact ⟨hx, hdX, horth_x, hy, hdY, horth_y, h1x, h1y⟩
  · rintro ⟨hx, hdX, horth_x, hy, hdY, horth_y, h1x, h1y⟩
    have hGx := map_ne_zero_of_mem_spectraplex hG ⟨hx, h1x⟩
    have hHy := map_ne_zero_of_mem_spectraplex hH ⟨hy, h1y⟩
    refine ⟨0, 0, hx, ?_, ?_, hy, ?_, ?_, sub_eq_zero.mpr h1x, sub_eq_zero.mpr h1y⟩ <;>
      simpa only [zero_smul, add_zero, innerDual_symmetricCone,
        gradient_bcpObj_left G H _ yBar hGx, gradient_bcpObj_right G H _ xBar hHy]
private lemma pos_smul_complementarity_iff {E : Type*} [CommJordan.EuclideanJordanAlgebra E]
    [FiniteDimensional ℝ E] {x u v : E} {a c b : ℝ} (hb : 0 < b) :
    (u - (a * c * b) • v ∈ symmetricCone E ∧ ⟪x, u - (a * c * b) • v⟫_ℝ = 0) ↔
      (b⁻¹ • u - (a * c) • v ∈ symmetricCone E ∧ ⟪x, b⁻¹ • u - (a * c) • v⟫_ℝ = 0) := by
  have h1 : b⁻¹ • (u - (a * c * b) • v) = b⁻¹ • u - (a * c) • v := by
    rw [smul_sub, smul_smul]; congr 2; field_simp [hb.ne']
  have h2 : b • (b⁻¹ • u - (a * c) • v) = u - (a * c * b) • v := by
    rw [← h1, smul_inv_smul₀ hb.ne']
  refine ⟨fun ⟨hm, ho⟩ ↦ ⟨h1 ▸ (symmetricCone E).smul_mem hm (inv_nonneg.mpr hb.le), ?_⟩,
    fun ⟨hm, ho⟩ ↦ ⟨h2 ▸ (symmetricCone E).smul_mem hm hb.le, ?_⟩⟩
  · rw [← h1, real_inner_smul_right, ho, mul_zero]
  · rw [← h2, real_inner_smul_right, ho, mul_zero]
/-- Stationarity equivalence of `Theorem 3` (, lines 793–823): `(xBar, yBar)` is
stationary for `BCP_δ` at `δ = fracObj G H xBar yBar` iff it is stationary for `\eqref{maxfrac}`. -/
theorem isBcpStationary_iff_isMaxfracStationary {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {xBar : X} {yBar : Y} :
    IsBcpStationary G H (fracObj G H xBar yBar) xBar yBar ↔ IsMaxfracStationary G H xBar yBar := by
  rw [isBcpStationary_iff hG hH, isMaxfracStationary_iff hG hH]
  refine ⟨fun ⟨hx, hdX, hoX, hy, hdY, hoY, h1x, h1y⟩ ↦ ?_,
    fun ⟨hx, hdX, hoX, hy, hdY, hoY, h1x, h1y⟩ ↦ ?_⟩
  · obtain ⟨hdX', hoX'⟩ := (pos_smul_complementarity_iff
      (norm_pos_iff.mpr (map_ne_zero_of_mem_spectraplex hH ⟨hy, h1y⟩))).mp ⟨hdX, hoX⟩
    obtain ⟨hdY', hoY'⟩ := (pos_smul_complementarity_iff
      (norm_pos_iff.mpr (map_ne_zero_of_mem_spectraplex hG ⟨hx, h1x⟩))).mp ⟨hdY, hoY⟩
    exact ⟨hx, hdX', hoX', hy, hdY', hoY', h1x, h1y⟩
  · obtain ⟨hdX', hoX'⟩ := (pos_smul_complementarity_iff
      (norm_pos_iff.mpr (map_ne_zero_of_mem_spectraplex hH ⟨hy, h1y⟩))).mpr ⟨hdX, hoX⟩
    obtain ⟨hdY', hoY'⟩ := (pos_smul_complementarity_iff
      (norm_pos_iff.mpr (map_ne_zero_of_mem_spectraplex hG ⟨hx, h1x⟩))).mpr ⟨hdY, hoY⟩
    exact ⟨hx, hdX', hoX', hy, hdY', hoY', h1x, h1y⟩
private lemma mem_symmetricCone_iff_forall_spectraplex_inner_sub_nonneg {E : Type*}
    [CommJordan.EuclideanJordanAlgebra E] [FiniteDimensional ℝ E] {xBar g : E}
    (horth : ⟪xBar, g⟫_ℝ = 0) : g ∈ symmetricCone E ↔ ∀ x ∈ spectraplex E, 0 ≤ ⟪g, x - xBar⟫_ℝ := by
  rw [← innerDual_symmetricCone, mem_innerDual_properCone_iff]
  refine ⟨fun hg x hx ↦ ?_, fun hall u hu ↦ ?_⟩
  · rw [inner_sub_right, real_inner_comm xBar g, horth, sub_zero]; exact hg x hx.1
  · rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have h1u : 0 < ⟪(1 : E), u⟫_ℝ := inner_one_pos_of_mem_symmetricCone_ne_zero hu hu0
      have hineq := hall _ (inv_inner_one_smul_mem_spectraplex hu hu0)
      rw [inner_sub_right, real_inner_comm xBar g, horth, sub_zero, inner_smul_right] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq h1u.le
      rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ h1u.ne', one_mul] at hmul
/-- Componentwise variational inequality characterization of `IsMaxfracStationary` via the partial
gradients of `bcpObj` at `δ = fracObj G H xBar yBar` over `spectraplex X` and `spectraplex Y`. -/
theorem isMaxfracStationary_iff_componentwise_inner_gradient_bcpObj_nonneg
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V} (hG : IsLiscRep G P)
    (hH : IsLiscRep H Q) {xBar : X} {yBar : Y} (hmem : (xBar, yBar) ∈ spectraplexProd X Y) :
    IsMaxfracStationary G H xBar yBar ↔
      (∀ x ∈ spectraplex X,
        0 ≤ ⟪gradient (fun x' ↦ bcpObj G H (fracObj G H xBar yBar) x' yBar) xBar, x - xBar⟫_ℝ) ∧
      (∀ y ∈ spectraplex Y,
        0 ≤ ⟪gradient (fun y' ↦ bcpObj G H (fracObj G H xBar yBar) xBar y') yBar, y - yBar⟫_ℝ) := by
  rcases mem_spectraplexProd_iff.mp hmem with ⟨hxBar, hyBar⟩
  have hGx := map_ne_zero_of_mem_spectraplex hG hxBar
  have hHy := map_ne_zero_of_mem_spectraplex hH hyBar
  have horthX :
      ⟪xBar, gradient (fun x' ↦ bcpObj G H (fracObj G H xBar yBar) x' yBar) xBar⟫_ℝ = 0 := by
    rw [inner_self_gradient_bcpObj_left G H _ yBar hGx, bcpObj_self_eq_zero]
  have horthY :
      ⟪yBar, gradient (fun y' ↦ bcpObj G H (fracObj G H xBar yBar) xBar y') yBar⟫_ℝ = 0 := by
    rw [inner_self_gradient_bcpObj_right G H _ xBar hHy, bcpObj_self_eq_zero]
  rw [← isBcpStationary_iff_isMaxfracStationary hG hH, isBcpStationary_iff hG hH,
    ← gradient_bcpObj_left G H (fracObj G H xBar yBar) yBar hGx,
    ← gradient_bcpObj_right G H (fracObj G H xBar yBar) xBar hHy,
    mem_symmetricCone_iff_forall_spectraplex_inner_sub_nonneg horthX,
    mem_symmetricCone_iff_forall_spectraplex_inner_sub_nonneg horthY]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2.2.2.1⟩,
    fun ⟨hvx, hvy⟩ ↦ ⟨hxBar.1, hvx, horthX, hyBar.1, hvy, horthY, hxBar.2, hyBar.2⟩⟩
/-- Joint variational inequality characterization of `IsMaxfracStationary` on
`spectraplexProd X Y` via the partial gradients of `bcpObj` at `δ = fracObj G H xBar yBar`. -/
theorem isMaxfracStationary_iff_forall_inner_gradient_bcpObj_nonneg
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V} (hG : IsLiscRep G P)
    (hH : IsLiscRep H Q) {xBar : X} {yBar : Y} (hmem : (xBar, yBar) ∈ spectraplexProd X Y) :
    IsMaxfracStationary G H xBar yBar ↔ ∀ x ∈ spectraplex X, ∀ y ∈ spectraplex Y,
      0 ≤ ⟪gradient (fun x' ↦ bcpObj G H (fracObj G H xBar yBar) x' yBar) xBar, x - xBar⟫_ℝ +
          ⟪gradient (fun y' ↦ bcpObj G H (fracObj G H xBar yBar) xBar y') yBar, y - yBar⟫_ℝ := by
  rw [isMaxfracStationary_iff_componentwise_inner_gradient_bcpObj_nonneg hG hH hmem]
  rcases mem_spectraplexProd_iff.mp hmem with ⟨hxBar, hyBar⟩
  refine ⟨fun ⟨hx, hy⟩ x hx' y hy' ↦ add_nonneg (hx x hx') (hy y hy'), fun h ↦
    ⟨fun x hx' ↦ by simpa only [sub_self, inner_zero_right, add_zero] using h x hx' yBar hyBar,
     fun y hy' ↦ by simpa only [sub_self, inner_zero_right, zero_add] using h xBar hxBar y hy'⟩⟩
end BcpTheorem3Stationarity

section BcpTheorem3Solutions
variable {X Y V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Equivalence `\eqref{ineqth}` (line 825): for `(x, y) ∈ spectraplexProd X Y`,
`0 ≤ bcpObj G H δ x y` holds if and only if `δ ≤ fracObj G H x y`. -/
theorem bcpObj_nonneg_iff_le_fracObj {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V}
    (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {δ : ℝ} {x : X} {y : Y}
    (hx : x ∈ spectraplex X) (hy : y ∈ spectraplex Y) :
    0 ≤ bcpObj G H δ x y ↔ δ ≤ fracObj G H x y := by
  have hpos : 0 < ‖G x‖ * ‖H y‖ :=
    mul_pos (norm_pos_iff.mpr (map_ne_zero_of_mem_spectraplex hG hx))
      (norm_pos_iff.mpr (map_ne_zero_of_mem_spectraplex hH hy))
  rw [bcpObj_apply, fracObj_apply, sub_nonneg, le_div_iff₀ hpos]
/-- Global optimality equivalence of `Theorem 3` (, lines 823–828): `(xBar, yBar)`
solves `BCP_δ` at `δ = fracObj G H xBar yBar` iff it solves `\eqref{maxfrac}`. -/
theorem isBcpSolution_iff_isMaxfracSolution {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {xBar : X} {yBar : Y} :
    IsBcpSolution G H (fracObj G H xBar yBar) xBar yBar ↔ IsMaxfracSolution G H xBar yBar := by
  rw [isBcpSolution_iff, isMaxfracSolution_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin p hp ↦ ?_, fun hmin p hp ↦ ?_⟩
  · rcases mem_spectraplexProd_iff.mp hp with ⟨hpx, hpy⟩
    have hle : bcpObj G H (fracObj G H xBar yBar) xBar yBar ≤
        bcpObj G H (fracObj G H xBar yBar) p.1 p.2 := hmin hp
    rw [bcpObj_self_eq_zero] at hle; exact (bcpObj_nonneg_iff_le_fracObj hG hH hpx hpy).mp hle
  · rcases mem_spectraplexProd_iff.mp hp with ⟨hpx, hpy⟩
    have hle : fracObj G H xBar yBar ≤ fracObj G H p.1 p.2 := hmin hp
    change bcpObj G H (fracObj G H xBar yBar) xBar yBar ≤
      bcpObj G H (fracObj G H xBar yBar) p.1 p.2
    rwa [bcpObj_self_eq_zero, bcpObj_nonneg_iff_le_fracObj hG hH hpx hpy]

/-! ### 4. Corollary 3 (, lines 832–837) and Non-Degenerate Witness -/

/-- Forward optimality part of `Corollary 3`. -/
theorem IsBcpSolution.isAntipodalPair {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V}
    (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {xBar : X} {yBar : Y}
    (hsol : IsBcpSolution G H (fracObj G H xBar yBar) xBar yBar) :
    IsAntipodalPair P Q (‖G xBar‖⁻¹ • G xBar) (‖H yBar‖⁻¹ • H yBar) := by
  exact ((isBcpSolution_iff_isMaxfracSolution hG hH).mp hsol).isAntipodalPair hG hH
/-- Converse optimality part of `Corollary 3`. -/
theorem exists_isBcpSolution_of_isAntipodalPair {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {u v : V}
    (hant : IsAntipodalPair P Q u v) :
    ∃ xBar : X, ∃ yBar : Y, IsBcpSolution G H (fracObj G H xBar yBar) xBar yBar ∧
      u = ‖G xBar‖⁻¹ • G xBar ∧ v = ‖H yBar‖⁻¹ • H yBar := by
  obtain ⟨xBar, yBar, hsol, hu, hv⟩ := exists_isMaxfracSolution_of_isAntipodalPair hG hH hant
  exact ⟨xBar, yBar, (isBcpSolution_iff_isMaxfracSolution hG hH).mpr hsol, hu, hv⟩
end BcpTheorem3Solutions

section BcpCorollary3Stationarity
variable {X Y V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Forward stationarity part of `Corollary 3`. -/
theorem IsBcpStationary.isCriticalPair {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V}
    (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {xBar : X} {yBar : Y}
    (hstat : IsBcpStationary G H (fracObj G H xBar yBar) xBar yBar) :
    IsCriticalPair P Q (‖G xBar‖⁻¹ • G xBar) (‖H yBar‖⁻¹ • H yBar) := by
  exact ((isBcpStationary_iff_isMaxfracStationary hG hH).mp hstat).isCriticalPair hG hH
/-- Converse stationarity part of `Corollary 3`. -/
theorem exists_isBcpStationary_of_isCriticalPair {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {u v : V}
    (hcrit : IsCriticalPair P Q u v) :
    ∃ xBar : X, ∃ yBar : Y, IsBcpStationary G H (fracObj G H xBar yBar) xBar yBar ∧
      u = ‖G xBar‖⁻¹ • G xBar ∧ v = ‖H yBar‖⁻¹ • H yBar := by
  obtain ⟨xBar, yBar, hstat, hu, hv⟩ := exists_isMaxfracStationary_of_isCriticalPair hG hH hcrit
  exact ⟨xBar, yBar, (isBcpStationary_iff_isMaxfracStationary hG hH).mpr hstat, hu, hv⟩
private lemma adjoint_mem_symmetricCone {E : Type*} [CommJordan.EuclideanJordanAlgebra E]
    [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] V} {C : ProperCone ℝ V} (hA : IsLiscRep A C)
    {w : V} (hw : w ∈ ProperCone.innerDual (C : Set V)) : A.adjoint w ∈ symmetricCone E := by
  rw [← innerDual_symmetricCone, mem_innerDual_properCone_iff]; intro x hx
  rw [LinearMap.adjoint_inner_left]; exact mem_innerDual_properCone_iff.mp hw (A x) (hA.map_mem hx)
/-- Every global solution of `BCP_δ` at `δ = fracObj G H xBar yBar` is stationary. -/
theorem IsBcpSolution.isBcpStationary {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V}
    (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {xBar : X} {yBar : Y}
    (hsol : IsBcpSolution G H (fracObj G H xBar yBar) xBar yBar) :
    IsBcpStationary G H (fracObj G H xBar yBar) xBar yBar := by
  obtain ⟨⟨hxBar, hyBar⟩, _⟩ := isBcpSolution_iff.mp hsol
  have hn1 : 0 < ‖G xBar‖ := norm_pos_iff.mpr (map_ne_zero_of_mem_spectraplex hG hxBar)
  have hn2 : 0 < ‖H yBar‖ := norm_pos_iff.mpr (map_ne_zero_of_mem_spectraplex hH ⟨hyBar.1, hyBar.2⟩)
  have hcrit := (hsol.isAntipodalPair hG hH).isCriticalPair
  have hinner : ⟪‖G xBar‖⁻¹ • G xBar, ‖H yBar‖⁻¹ • H yBar⟫_ℝ = fracObj G H xBar yBar := by
    rw [real_inner_smul_left, real_inner_smul_right, fracObj_apply]; field_simp [hn1.ne', hn2.ne']
  have hdX := adjoint_mem_symmetricCone hG hcrit.2.2.2.2.1
  have hdY := adjoint_mem_symmetricCone hH hcrit.2.2.2.2.2
  rw [hinner, map_sub, map_smul, map_smul, map_smul, smul_smul] at hdX hdY
  have horthX := hcrit.inner_sub_smul_left; have horthY := hcrit.inner_sub_smul_right
  rw [hinner, real_inner_smul_left, ← LinearMap.adjoint_inner_right G, map_sub, map_smul, map_smul,
    map_smul, smul_smul] at horthX
  rw [hinner, real_inner_smul_left, ← LinearMap.adjoint_inner_right H, map_sub, map_smul, map_smul,
    map_smul, smul_smul] at horthY
  exact (isBcpStationary_iff_isMaxfracStationary hG hH).mpr <| (isMaxfracStationary_iff hG hH).mpr
    ⟨hxBar.1, hdX, (mul_eq_zero.mp horthX).resolve_left (inv_ne_zero hn1.ne'), hyBar.1, hdY,
      (mul_eq_zero.mp horthY).resolve_left (inv_ne_zero hn2.ne'), hxBar.2, hyBar.2⟩
end BcpCorollary3Stationarity

section ConcreteBcpWitness
/-- Non-degenerate rank-`2` witness on `CommJordan.DiagJordan 2` representing
`ProperCone.nonnegOrthant (Fin 2)`: `(⟨!₂[1, 0]⟩, ⟨!₂[0, 1]⟩)` solves and is stationary for `BCP_0`.
-/
theorem diagJordanTwo_bcp_solution_and_stationary_witness :
    let G := (CommJordan.DiagJordan.toLpLinearIsometryEquiv 2).toLinearMap
    let xBar : CommJordan.DiagJordan 2 := ⟨!₂[(1 : ℝ), 0]⟩
    let yBar : CommJordan.DiagJordan 2 := ⟨!₂[(0 : ℝ), 1]⟩
    fracObj G G xBar yBar = 0 ∧ IsBcpSolution G G 0 xBar yBar ∧ IsBcpStationary G G 0 xBar yBar :=
  by
  let G := (CommJordan.DiagJordan.toLpLinearIsometryEquiv 2).toLinearMap
  let xBar : CommJordan.DiagJordan 2 := ⟨!₂[(1 : ℝ), 0]⟩
  let yBar : CommJordan.DiagJordan 2 := ⟨!₂[(0 : ℝ), 1]⟩
  have hxBar : xBar ∈ spectraplex (CommJordan.DiagJordan 2) :=
    mem_spectraplex_diagJordan_iff.mpr (Optimization.mem_stdSimplex_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [xBar], by simp [xBar, Fin.sum_univ_two]⟩)
  have hyBar : yBar ∈ spectraplex (CommJordan.DiagJordan 2) :=
    mem_spectraplex_diagJordan_iff.mpr (Optimization.mem_stdSimplex_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [yBar], by simp [yBar, Fin.sum_univ_two]⟩)
  have horth : ⟪G xBar, G yBar⟫_ℝ = 0 := by
    change ⟪(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), !₂[(0 : ℝ), 1]⟫_ℝ = 0
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hfrac : fracObj G G xBar yBar = 0 := by rw [fracObj_apply, horth, zero_div]
  have hsol : IsBcpSolution G G 0 xBar yBar := by
    rw [isBcpSolution_iff]; refine ⟨⟨hxBar, hyBar⟩, fun p hp ↦ ?_⟩
    rcases mem_spectraplexProd_iff.mp hp with ⟨hpx, hpy⟩
    change bcpObj G G 0 xBar yBar ≤ bcpObj G G 0 p.1 p.2
    simp only [bcpObj_apply, zero_mul, sub_zero, horth]
    exact ((ProperCone.isSelfDual_nonnegOrthant (Fin 2)).mem_iff_forall_inner_nonneg.mp
      ((isLiscRep_nonnegOrthant 2).map_mem hpx.1)) (G p.2)
      ((isLiscRep_nonnegOrthant 2).map_mem hpy.1)
  have hsol' : IsBcpSolution G G (fracObj G G xBar yBar) xBar yBar := by rwa [hfrac]
  have hstat := hsol'.isBcpStationary (isLiscRep_nonnegOrthant 2) (isLiscRep_nonnegOrthant 2)
  rw [hfrac] at hstat; exact ⟨hfrac, hsol, hstat⟩
end ConcreteBcpWitness

end Papers.arxiv_2310_00081
