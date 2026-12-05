module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofan Pan, Manuel Pinto, Yonghui Xia,
   "Exponential trichotomy and global linearization of non-autonomous differential equations",
   arXiv:2303.00151 (v1), https://arxiv.org/abs/2303.00151. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator

/-!
# Global ODE Flows, Topological Conjugacy, and Bidirectional Growth Bounds

This module formalizes classical linear and nonlinear whole-line solutions, invertible
operator-valued fundamental solutions, global two-parameter flows with cocycle and Grönwall
properties, topological conjugacy via bounded-drift equivalent function pairs, and continuous
bidirectional growth kernels (`HasConditionI`) on Banach spaces.

## Main declarations

* `Papers.arxiv_2303_00151.IsLinearSol`, `Papers.arxiv_2303_00151.IsNonlinearSol`,
  `Papers.arxiv_2303_00151.IsFundamentalOperator`,
  `Papers.arxiv_2303_00151.dysonFundamentalOperator`: classical whole-line solutions and
  invertible operator-valued fundamental solutions.
* `Papers.arxiv_2303_00151.linearFlow`, `Papers.arxiv_2303_00151.nonlinearFlow`,
  `Papers.arxiv_2303_00151.existsUnique_isNonlinearSol`,
  `Papers.arxiv_2303_00151.norm_nonlinearFlow_sub_le`,
  `Papers.arxiv_2303_00151.continuous_linearFlow`,
  `Papers.arxiv_2303_00151.continuous_nonlinearFlow`: global two-parameter flows, cocycle
  identities, Grönwall stability, and joint continuity on `ℝ × ℝ × X`.
* `Papers.arxiv_2303_00151.IsEquivalentFunctionPair`,
  `Papers.arxiv_2303_00151.IsEquivalentFunction`,
  `Papers.arxiv_2303_00151.AreTopologicallyConjugated`: topological conjugacy and bounded-drift
  equivalent function pairs.
* `Papers.arxiv_2303_00151.HasConditionI`, `Papers.arxiv_2303_00151.exists_hasConditionI`:
  continuous positive bidirectional growth bounds on linear and nonlinear trajectories.

## Source correspondence

Corresponds to Chaofan Pan, Manuel Pinto, and Yonghui Xia, *Exponential trichotomy and global
linearization of non-autonomous differential equations*, `arXiv:2303.00151v1`:
* `\label{sys2.1}`, `\label{for3.6}`: `IsNonlinearSol`, `IsLinearSol`,
  `IsFundamentalOperator`, `dysonFundamentalOperator`, `linearFlow`, `nonlinearFlow`,
  `existsUnique_isNonlinearSol`, `linearFlow_trans`, `nonlinearFlow_trans`,
  `continuous_linearFlow`, `continuous_nonlinearFlow`.
* `\label{def2.1}`: `IsEquivalentFunctionPair`, `IsEquivalentFunction`,
  `AreTopologicallyConjugated`, `IsEquivalentFunctionPair.homeomorph`,
  `IsEquivalentFunctionPair.inv_unique`.
* Condition (I) and accompanying remark: `HasConditionI`, `exists_hasConditionI`.

## Formalization Notes

None in the ODE flow, topological conjugacy, and bidirectional growth definitions formalized here.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2303_00151

/-! ### 1. Linear and Nonlinear Systems, Fundamental Operators, and Global Flows -/

section ODEBasic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Classical whole-line solution of `y'(t) = A(t) y(t)`. -/
def IsLinearSol (A : ℝ → X →L[ℝ] X) (y : ℝ → X) : Prop :=
  ∀ t : ℝ, HasDerivAt y (A t (y t)) t

lemma isLinearSol_def (A : ℝ → X →L[ℝ] X) (y : ℝ → X) :
    IsLinearSol A y = ∀ t : ℝ, HasDerivAt y (A t (y t)) t := rfl

@[simp, grind =]
lemma isLinearSol_iff {A : ℝ → X →L[ℝ] X} {y : ℝ → X} :
    IsLinearSol A y ↔ ∀ t : ℝ, HasDerivAt y (A t (y t)) t := Iff.rfl

/-- Every classical solution of `y'(t) = A(t) y(t)` is continuous on `ℝ`. -/
theorem IsLinearSol.continuous {A : ℝ → X →L[ℝ] X} {y : ℝ → X} (hy : IsLinearSol A y) :
    Continuous y :=
  continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt

/-- Classical whole-line solution of `x'(t) = A(t) x(t) + f(t, x(t))`. -/
def IsNonlinearSol (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (x : ℝ → X) : Prop :=
  ∀ t : ℝ, HasDerivAt x (A t (x t) + f t (x t)) t

lemma isNonlinearSol_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (x : ℝ → X) :
    IsNonlinearSol A f x = ∀ t : ℝ, HasDerivAt x (A t (x t) + f t (x t)) t := rfl

@[simp, grind =]
lemma isNonlinearSol_iff {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {x : ℝ → X} :
    IsNonlinearSol A f x ↔ ∀ t : ℝ, HasDerivAt x (A t (x t) + f t (x t)) t := Iff.rfl

/-- Every classical solution of `x'(t) = A(t) x(t) + f(t, x(t))` is continuous on `ℝ`. -/
theorem IsNonlinearSol.continuous {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {x : ℝ → X}
    (hx : IsNonlinearSol A f x) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt

/-- Invertible operator-valued fundamental solution `U : ℝ → X ≃L[ℝ] X` satisfying
`U'(t) = A(t) ∘ U(t)` in operator norm for all `t ∈ ℝ`. -/
def IsFundamentalOperator (A : ℝ → X →L[ℝ] X) (U : ℝ → X ≃L[ℝ] X) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun τ ↦ (U τ : X →L[ℝ] X)) ((A t).comp (U t : X →L[ℝ] X)) t

lemma isFundamentalOperator_def (A : ℝ → X →L[ℝ] X) (U : ℝ → X ≃L[ℝ] X) :
    IsFundamentalOperator A U =
      ∀ t : ℝ, HasDerivAt (fun τ ↦ (U τ : X →L[ℝ] X)) ((A t).comp (U t : X →L[ℝ] X)) t := rfl

@[simp, grind =]
lemma isFundamentalOperator_iff {A : ℝ → X →L[ℝ] X} {U : ℝ → X ≃L[ℝ] X} :
    IsFundamentalOperator A U ↔
      ∀ t : ℝ, HasDerivAt (fun τ ↦ (U τ : X →L[ℝ] X)) ((A t).comp (U t : X →L[ℝ] X)) t := Iff.rfl

/-- Operator-norm continuity of `t ↦ (U t : X →L[ℝ] X)` for any fundamental operator `U`. -/
theorem IsFundamentalOperator.continuous_coe {A : ℝ → X →L[ℝ] X} {U : ℝ → X ≃L[ℝ] X}
    (hU : IsFundamentalOperator A U) : Continuous (fun t ↦ (U t : X →L[ℝ] X)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hU t).continuousAt

/-- Every fundamental operator `U` induces a linear ODE propagator `T(t, s) = U(t) ∘ U(s)⁻¹`. -/
theorem IsFundamentalOperator.isLinearODEEvol {A : ℝ → X →L[ℝ] X} {U : ℝ → X ≃L[ℝ] X}
    (hU : IsFundamentalOperator A U) :
    Dynamics.IsLinearODEEvol A (fun t s ↦ (U t : X →L[ℝ] X).comp ((U s).symm : X →L[ℝ] X)) :=
  ⟨fun _ ↦ by ext; simp, fun t s ↦ by
    simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using
      (hU t).mul_const ((U s).symm : X →L[ℝ] X)⟩

/-- Two-parameter linear flow `y(t, t₀, y₀)` of `y' = A(t) y`. -/
noncomputable def linearFlow (A : ℝ → X →L[ℝ] X) (t t₀ : ℝ) (y₀ : X) : X :=
  Dynamics.linearODEEvol A t t₀ y₀

lemma linearFlow_def (A : ℝ → X →L[ℝ] X) (t t₀ : ℝ) (y₀ : X) :
    linearFlow A t t₀ y₀ = Dynamics.linearODEEvol A t t₀ y₀ := rfl

/-- Two-parameter nonlinear flow `x(t, t₀, x₀)` of `x' = A(t) x + f(t, x)`. -/
noncomputable def nonlinearFlow (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t t₀ : ℝ) (x₀ : X) : X :=
  @dite _ (∃ x : ℝ → X, IsNonlinearSol A f x ∧ x t₀ = x₀) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h t) (fun _ ↦ x₀)

lemma nonlinearFlow_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t t₀ : ℝ) (x₀ : X) :
    nonlinearFlow A f t t₀ x₀ =
      @dite _ (∃ x : ℝ → X, IsNonlinearSol A f x ∧ x t₀ = x₀) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h t) (fun _ ↦ x₀) := rfl

/-- Initial condition `nonlinearFlow A f t₀ t₀ x₀ = x₀`. -/
@[simp, grind =]
theorem nonlinearFlow_self (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t₀ : ℝ) (x₀ : X) :
    nonlinearFlow A f t₀ t₀ x₀ = x₀ := by
  classical
  rw [nonlinearFlow_def]
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · rfl

end ODEBasic

section FundamentalAndLinearFlow

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Canonical fundamental operator `U(t) : X ≃L[ℝ] X` of `y' = A(t) y` for continuous `A`. -/
noncomputable def dysonFundamentalOperator (A : ℝ → X →L[ℝ] X) (hA : Continuous A)
    (t : ℝ) : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.equivOfInverse (TauCeti.dysonSeriesLeft A t) (TauCeti.dysonSeries (-A) t)
    (fun x ↦ DFunLike.congr_fun (TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hA t) x)
    (fun x ↦ DFunLike.congr_fun (TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t) x)

lemma dysonFundamentalOperator_def (A : ℝ → X →L[ℝ] X) (hA : Continuous A) (t : ℝ) :
    dysonFundamentalOperator A hA t =
      ContinuousLinearEquiv.equivOfInverse (TauCeti.dysonSeriesLeft A t)
        (TauCeti.dysonSeries (-A) t)
        (fun x ↦ DFunLike.congr_fun (TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hA t) x)
        (fun x ↦ DFunLike.congr_fun (TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t) x) := rfl

@[simp, grind =]
lemma dysonFundamentalOperator_apply (A : ℝ → X →L[ℝ] X) (hA : Continuous A) (t : ℝ) (x : X) :
    dysonFundamentalOperator A hA t x = TauCeti.dysonSeriesLeft A t x := rfl

@[simp, grind =]
lemma dysonFundamentalOperator_symm_apply (A : ℝ → X →L[ℝ] X) (hA : Continuous A)
    (t : ℝ) (x : X) :
    (dysonFundamentalOperator A hA t).symm x = TauCeti.dysonSeries (-A) t x := rfl

/-- At `t = 0`, `dysonFundamentalOperator A hA 0` is the identity equivalence on `X`. -/
@[simp, grind =]
theorem dysonFundamentalOperator_zero (A : ℝ → X →L[ℝ] X) (hA : Continuous A) :
    dysonFundamentalOperator A hA 0 = ContinuousLinearEquiv.refl ℝ X := by
  ext x; simp

/-- `dysonFundamentalOperator A hA` is a fundamental operator for `y' = A(t) y`. -/
theorem isFundamentalOperator_dysonFundamentalOperator {A : ℝ → X →L[ℝ] X} (hA : Continuous A) :
    IsFundamentalOperator A (dysonFundamentalOperator A hA) := fun t ↦
  (TauCeti.hasDerivAt_dysonSeriesLeft hA t).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- For any fundamental operator `U` of continuous `A`, `U(t) ∘ U(s)⁻¹` equals
`Dynamics.linearODEEvol A t s`. -/
theorem IsFundamentalOperator.comp_symm_eq_linearODEEvol {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} (hU : IsFundamentalOperator A U) (t s : ℝ) :
    (U t : X →L[ℝ] X).comp ((U s).symm : X →L[ℝ] X) = Dynamics.linearODEEvol A t s :=
  congrFun (congrFun (hU.isLinearODEEvol.eq_linearODEEvol hA) t) s

/-- Multiplicative form `(U t) * (U s).symm = Dynamics.linearODEEvol A t s`. -/
theorem IsFundamentalOperator.mul_symm_eq_linearODEEvol {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} (hU : IsFundamentalOperator A U) (t s : ℝ) :
    (U t : X →L[ℝ] X) * ((U s).symm : X →L[ℝ] X) = Dynamics.linearODEEvol A t s :=
  hU.comp_symm_eq_linearODEEvol hA t s

/-- Derivative of the inverse fundamental operator: `(U(s)⁻¹)' = -(U(s)⁻¹ ∘ A(s))`. -/
theorem IsFundamentalOperator.hasDerivAt_symm {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} (hU : IsFundamentalOperator A U) (s : ℝ) :
    HasDerivAt (fun σ ↦ ((U σ).symm : X →L[ℝ] X))
      (-(((U s).symm : X →L[ℝ] X).comp (A s))) s := by
  have hfac : ∀ σ : ℝ, ((U 0).symm : X →L[ℝ] X) * Dynamics.linearODEEvol A 0 σ =
      ((U σ).symm : X →L[ℝ] X) := fun σ ↦ by
    rw [← hU.mul_symm_eq_linearODEEvol hA 0 σ, ← mul_assoc]; ext; simp
  have hd := ((Dynamics.isLinearODEEvol_linearODEEvol hA).hasDerivAt_snd hA 0 s).const_mul
    ((U 0).symm : X →L[ℝ] X)
  simp_rw [hfac] at hd
  exact hd.congr_deriv (by
    rw [mul_neg, ← ContinuousLinearMap.mul_def (Dynamics.linearODEEvol A 0 s),
      ← mul_assoc, hfac s, ContinuousLinearMap.mul_def])

/-- Operator-norm continuity of `s ↦ ((U s).symm : X →L[ℝ] X)` for continuous `A`. -/
theorem IsFundamentalOperator.continuous_symm_coe {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} (hU : IsFundamentalOperator A U) :
    Continuous (fun s ↦ ((U s).symm : X →L[ℝ] X)) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hU.hasDerivAt_symm hA s).continuousAt

/-- Initial condition `linearFlow A t₀ t₀ y₀ = y₀`. -/
@[simp, grind =]
theorem linearFlow_self {A : ℝ → X →L[ℝ] X} (hA : Continuous A) (t₀ : ℝ) (y₀ : X) :
    linearFlow A t₀ t₀ y₀ = y₀ := by
  simp [linearFlow_def, (Dynamics.isLinearODEEvol_linearODEEvol hA).diag t₀]

/-- Time derivative of `t ↦ linearFlow A t t₀ y₀`. -/
theorem hasDerivAt_linearFlow {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    (t t₀ : ℝ) (y₀ : X) :
    HasDerivAt (fun τ ↦ linearFlow A τ t₀ y₀) (A t (linearFlow A t t₀ y₀)) t := by
  simpa only [linearFlow_def, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
    ((Dynamics.isLinearODEEvol_linearODEEvol hA).hasDerivAt_fst t t₀).clm_apply
      (hasDerivAt_const t y₀)

/-- For fixed `(t₀, y₀)`, `t ↦ linearFlow A t t₀ y₀` solves `y'(t) = A(t) y(t)`. -/
theorem isLinearSol_linearFlow {A : ℝ → X →L[ℝ] X} (hA : Continuous A) (t₀ : ℝ) (y₀ : X) :
    IsLinearSol A (fun t ↦ linearFlow A t t₀ y₀) :=
  fun t ↦ hasDerivAt_linearFlow hA t t₀ y₀

/-- Every solution `y` of `y' = A(t) y` satisfies `y t = linearFlow A t t₀ (y t₀)`. -/
theorem eq_linearFlow_of_isLinearSol {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {y : ℝ → X} (hy : IsLinearSol A y) (t t₀ : ℝ) :
    y t = linearFlow A t t₀ (y t₀) :=
  congrFun (hA.eq_of_hasDerivAt_clm_apply hy (isLinearSol_linearFlow hA t₀ (y t₀))
    (linearFlow_self hA t₀ (y t₀)).symm) t

/-- Two-parameter cocycle identity `y(t, s, y(s, τ, η)) = y(t, τ, η)` for `linearFlow`. -/
@[simp, grind =]
theorem linearFlow_trans {A : ℝ → X →L[ℝ] X} (hA : Continuous A) (t s τ : ℝ) (η : X) :
    linearFlow A t s (linearFlow A s τ η) = linearFlow A t τ η :=
  (Dynamics.isLinearODEEvol_linearODEEvol hA).comp_apply hA t s τ η

/-- Representation `linearFlow A t t₀ y₀ = U(t) (U(t₀)⁻¹ y₀)` for any fundamental operator `U`. -/
theorem linearFlow_eq_fundamental {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} (hU : IsFundamentalOperator A U) (t t₀ : ℝ) (y₀ : X) :
    linearFlow A t t₀ y₀ = U t ((U t₀).symm y₀) := by
  rw [linearFlow_def, ← hU.comp_symm_eq_linearODEEvol hA t t₀]; rfl

/-- Grönwall stability bound for `linearFlow` when `‖A t‖ ≤ M`. -/
theorem norm_linearFlow_sub_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {M : ℝ} (hM : ∀ t : ℝ, ‖A t‖ ≤ M) (t t₀ : ℝ) (y₁ y₂ : X) :
    ‖linearFlow A t t₀ y₁ - linearFlow A t t₀ y₂‖ ≤ Real.exp (M * |t - t₀|) * ‖y₁ - y₂‖ := by
  rw [linearFlow_def, linearFlow_def, ← map_sub]
  exact ((Dynamics.linearODEEvol A t t₀).le_opNorm (y₁ - y₂)).trans
    (mul_le_mul_of_nonneg_right
      ((Dynamics.isLinearODEEvol_linearODEEvol hA).norm_le_exp hM t t₀) (norm_nonneg _))

/-- Joint continuity of `(t, t₀, y₀) ↦ linearFlow A t t₀ y₀` on `ℝ × ℝ × X`. -/
theorem continuous_linearFlow {A : ℝ → X →L[ℝ] X} (hA : Continuous A) :
    Continuous (fun p : ℝ × ℝ × X ↦ linearFlow A p.1 p.2.1 p.2.2) :=
  ((TauCeti.continuous_dysonSeriesLeft hA).comp continuous_fst).clm_apply
    (((TauCeti.continuous_dysonSeries hA.neg).comp (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_snd.comp continuous_snd))

end FundamentalAndLinearFlow

section NonlinearFlow

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isCaratheodoryLipschitzOn_perturbed {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {a b : ℝ} (hab : a ≤ b) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ A t x + f t x) a b (fun t ↦ ‖A t‖ + ψ t) := by
  have hfx_cont : ∀ x : X, Continuous (fun t ↦ A t x + f t x) := fun x ↦
    (hA.clm_apply continuous_const).add (hf.comp (continuous_id.prodMk continuous_const))
  refine ⟨hab, hA.norm.continuousOn.integrableOn_Icc.add
      (hψ_loc.integrableOn_isCompact isCompact_Icc),
    Eventually.of_forall fun t ↦ add_nonneg (norm_nonneg _) (hψ_nn t),
    fun x ↦ (hfx_cont x).continuousOn.aestronglyMeasurable measurableSet_Icc,
    (hfx_cont 0).continuousOn.integrableOn_Icc,
    Eventually.of_forall fun t x₁ x₂ ↦ ?_⟩
  have hsub : (A t x₁ + f t x₁) - (A t x₂ + f t x₂) = A t (x₁ - x₂) + (f t x₁ - f t x₂) := by
    rw [map_sub]; abel
  calc ‖(A t x₁ + f t x₁) - (A t x₂ + f t x₂)‖
    _ = ‖A t (x₁ - x₂) + (f t x₁ - f t x₂)‖ := congrArg norm hsub
    _ ≤ ‖A t (x₁ - x₂)‖ + ‖f t x₁ - f t x₂‖ := norm_add_le _ _
    _ ≤ ‖A t‖ * ‖x₁ - x₂‖ + ψ t * ‖x₁ - x₂‖ := add_le_add ((A t).le_opNorm _) (hf_lip t x₁ x₂)
    _ = (‖A t‖ + ψ t) * ‖x₁ - x₂‖ := by ring

variable [CompleteSpace X]

private lemma eq_add_intervalIntegral_of_isNonlinearSol {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {x : ℝ → X} (hx : IsNonlinearSol A f x) (a b : ℝ) :
    x b = x a + ∫ s in a..b, (A s (x s) + f s (x s)) := by
  have hg : Continuous (fun s ↦ A s (x s) + f s (x s)) :=
    (hA.clm_apply hx.continuous).add (hf.comp (continuous_id.prodMk hx.continuous))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx s) (hg.intervalIntegrable a b)]
  abel

/-- Quantitative two-sided $L^1$-Grönwall stability bound for classical solutions of
`x' = A(t) x + f(t, x)`. -/
theorem norm_isNonlinearSol_sub_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {x₁ x₂ : ℝ → X} (hx₁ : IsNonlinearSol A f x₁) (hx₂ : IsNonlinearSol A f x₂) (t s : ℝ) :
    ‖x₁ t - x₂ t‖ ≤ Real.exp (|∫ τ in s..t, (‖A τ‖ + ψ τ)|) * ‖x₁ s - x₂ s‖ := by
  have hnn : ∀ τ : ℝ, 0 ≤ ‖A τ‖ + ψ τ := fun τ ↦ add_nonneg (norm_nonneg _) (hψ_nn τ)
  let F : ℝ → X → X := fun τ z ↦ A τ z + f τ z
  rcases le_total s t with hst | hts
  · have hc := isCaratheodoryLipschitzOn_perturbed hA hf hψ_loc hψ_nn hf_lip hst
    have hb := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₁ := F) (f₂ := F) hc
      hx₁.continuous.continuousOn hx₂.continuous.continuousOn
      (hc.integrableOn_comp hx₂.continuous.continuousOn)
      (fun r _ ↦ eq_add_intervalIntegral_of_isNonlinearSol hA hf hx₁ s r)
      (fun r _ ↦ eq_add_intervalIntegral_of_isNonlinearSol hA hf hx₂ s r) t ⟨hst, le_rfl⟩
    have hint_nn : 0 ≤ ∫ τ in s..t, (‖A τ‖ + ψ τ) :=
      intervalIntegral.integral_nonneg hst fun τ _ ↦ hnn τ
    simpa only [F, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
      abs_of_nonneg hint_nn, mul_comm] using hb
  · have hc := isCaratheodoryLipschitzOn_perturbed hA hf hψ_loc hψ_nn hf_lip hts
    have hb := ODE.norm_sub_le_of_eq_sub_intervalIntegral (f₁ := F) (f₂ := F) hc
      hx₁.continuous.continuousOn hx₂.continuous.continuousOn
      (hc.integrableOn_comp hx₂.continuous.continuousOn)
      (fun r _ ↦ eq_sub_of_add_eq (eq_add_intervalIntegral_of_isNonlinearSol hA hf hx₁ r s).symm)
      (fun r _ ↦ eq_sub_of_add_eq (eq_add_intervalIntegral_of_isNonlinearSol hA hf hx₂ r s).symm)
      t ⟨le_rfl, hts⟩
    have habs : |∫ τ in s..t, (‖A τ‖ + ψ τ)| = ∫ τ in t..s, (‖A τ‖ + ψ τ) := by
      rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hts fun τ _ ↦ hnn τ)]
    simpa only [F, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
      habs, mul_comm] using hb

/-- Global existence and uniqueness of classical whole-line solutions to `x' = A(t) x + f(t, x)`
with `x(t₀) = x₀` under continuous `A`, jointly continuous `f`, and locally $L^1$ Lipschitz
bound `ψ`. -/
theorem existsUnique_isNonlinearSol {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (t₀ : ℝ) (x₀ : X) :
    ∃! x : ℝ → X, IsNonlinearSol A f x ∧ x t₀ = x₀ := by
  let hc : ∀ {a b : ℝ} (hab : a ≤ b),
      ODE.IsCaratheodoryLipschitzOn (fun t x ↦ A t x + f t x) a b (fun t ↦ ‖A t‖ + ψ t) :=
    fun hab ↦ isCaratheodoryLipschitzOn_perturbed hA hf hψ_loc hψ_nn hf_lip hab
  let x : ℝ → X := fun t ↦
    if h : t₀ ≤ t then (hc (by linarith : t₀ ≤ t + 1)).forwardSol x₀ t
    else (hc (by linarith : t - 1 ≤ t₀)).backwardSol x₀ t
  have hx_init : x t₀ = x₀ := by simp [x]
  have hx_sol : IsNonlinearSol A f x := by
    intro t
    set a := min t₀ t - 2; set b := max t₀ t + 2
    have ha_le_t₀ : a ≤ t₀ := by grind
    have ht₀_le_b : t₀ ≤ b := by grind
    have hab : a ≤ b := ha_le_t₀.trans ht₀_le_b
    let hcL := hc ha_le_t₀; let uL : ℝ → X := hcL.backwardSol x₀
    let hcAB := hc hab; let u : ℝ → X := hcAB.forwardSol (uL a)
    have huL_cont : ContinuousOn uL (Icc a t₀) := hcL.continuousOn_backwardSol x₀
    have huL_int : IntervalIntegrable (fun s ↦ A s (uL s) + f s (uL s)) volume a t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha_le_t₀).mpr (hcL.integrableOn_comp huL_cont)
    have huL_fwd : ∀ r ∈ Icc a t₀, uL r = uL a + ∫ s in a..r, (A s (uL s) + f s (uL s)) := by
      intro r hr
      have hr_u : r ∈ uIcc a t₀ := by rwa [uIcc_of_le ha_le_t₀]
      have h1 := hcL.backwardSol_eq_sub_intervalIntegral x₀ a ⟨le_rfl, ha_le_t₀⟩
      have h2 := hcL.backwardSol_eq_sub_intervalIntegral x₀ r hr
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (huL_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hr_u))
        (huL_int.mono_set (uIcc_subset_uIcc hr_u right_mem_uIcc))
      change uL r = _; change uL a = _ at h1; change uL r = _ at h2
      rw [h1, h2, ← hadj]; abel
    have hu_eq_uL : EqOn uL u (Icc a t₀) := fun r hr ↦
      (hcL.eqOn_forwardSol_of_eq_add_intervalIntegral huL_cont huL_fwd hr).trans
        (hcL.eqOn_forwardSol_of_eq_add_intervalIntegral
          ((hcAB.continuousOn_forwardSol (uL a)).mono (Icc_subset_Icc_right ht₀_le_b))
          (fun s hs ↦ hcAB.forwardSol_eq_add_intervalIntegral (uL a) s ⟨hs.1, hs.2.trans ht₀_le_b⟩)
          hr).symm
    have hu_t₀ : u t₀ = x₀ := (hu_eq_uL ⟨ha_le_t₀, le_rfl⟩).symm.trans (hcL.backwardSol_terminal x₀)
    have hu_cont_ab : ContinuousOn u (Icc a b) := hcAB.continuousOn_forwardSol (uL a)
    have hu_int : IntervalIntegrable (fun s ↦ A s (u s) + f s (u s)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hcAB.integrableOn_comp hu_cont_ab)
    have ht₀_u : t₀ ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ha_le_t₀, ht₀_le_b⟩
    have hu_fwd_t₀ : ∀ r ∈ Icc t₀ b, u r = x₀ + ∫ s in t₀..r, (A s (u s) + f s (u s)) := by
      intro r hr
      have hr_u : r ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ha_le_t₀.trans hr.1, hr.2⟩
      have h1 := hcAB.forwardSol_eq_add_intervalIntegral (uL a) t₀ ⟨ha_le_t₀, ht₀_le_b⟩
      have h2 := hcAB.forwardSol_eq_add_intervalIntegral (uL a) r ⟨ha_le_t₀.trans hr.1, hr.2⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hu_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ht₀_u))
        (hu_int.mono_set (uIcc_subset_uIcc ht₀_u hr_u))
      change u t₀ = _ at h1; change u r = _ at h2
      rw [hu_t₀] at h1; rw [h2, ← hadj, ← add_assoc, ← h1]
    set J := Ioo (min t₀ t - 1) (max t₀ t + 1)
    have hx_eq_u : ∀ r ∈ J, x r = u r := by
      intro r hr; dsimp only [x]; split_ifs with htr
      · have hsub : Icc t₀ (r + 1) ⊆ Icc t₀ b := Icc_subset_Icc_right (by grind)
        exact ((hc (by linarith : t₀ ≤ r + 1)).eqOn_forwardSol_of_eq_add_intervalIntegral
          (hu_cont_ab.mono (hsub.trans (Icc_subset_Icc_left ha_le_t₀)))
          (fun s hs ↦ hu_fwd_t₀ s (hsub hs)) ⟨htr, by linarith⟩).symm
      · push Not at htr
        have har : a ≤ r - 1 := by grind
        have hsub : Icc (r - 1) t₀ ⊆ Icc a t₀ := Icc_subset_Icc_left har
        exact ((hc (by linarith : r - 1 ≤ t₀)).eqOn_backwardSol_of_eq_sub_intervalIntegral
          (huL_cont.mono hsub)
          (fun s hs ↦ hcL.backwardSol_eq_sub_intervalIntegral x₀ s (hsub hs))
          ⟨by linarith, htr.le⟩).symm.trans (hu_eq_uL ⟨har.trans (by linarith), htr.le⟩)
    let g : ℝ → X := fun s ↦ A s (u s) + f s (u s)
    have hg_contOn : ContinuousOn g (Icc a b) :=
      (hA.continuousOn.clm_apply hu_cont_ab).add
        (hf.comp_continuousOn (continuousOn_id.prodMk hu_cont_ab) :
          ContinuousOn (fun s ↦ f s (u s)) (Icc a b))
    have hIcc_nhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds (by grind) (by grind)
    have ht_u : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨by grind, by grind⟩
    have hd_prim : HasDerivAt (fun r ↦ uL a + ∫ s in a..r, g s) (A t (x t) + f t (x t)) t := by
      rw [hx_eq_u t ⟨by grind, by grind⟩]
      exact (intervalIntegral.integral_hasDerivAt_right
        (hu_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_u))
        ⟨Icc a b, hIcc_nhds, hg_contOn.aestronglyMeasurable measurableSet_Icc⟩
        (hg_contOn.continuousAt hIcc_nhds)).const_add _
    refine hd_prim.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by grind : min t₀ t - 1 < t) (by grind : t < max t₀ t + 1)]
      with r hr
    rw [hx_eq_u r hr]
    exact hcAB.forwardSol_eq_add_intervalIntegral (uL a) r ⟨by grind, by grind⟩
  refine ⟨x, ⟨hx_sol, hx_init⟩, fun y ⟨hy_sol, hy_init⟩ ↦ funext fun t ↦ ?_⟩
  have hb := norm_isNonlinearSol_sub_le hA hf hψ_loc hψ_nn hf_lip hy_sol hx_sol t t₀
  rw [hy_init, hx_init, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hb
  exact hb

/-- For fixed `(t₀, x₀)`, `t ↦ nonlinearFlow A f t t₀ x₀` solves `x' = A(t) x + f(t, x)`. -/
theorem isNonlinearSol_nonlinearFlow {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (t₀ : ℝ) (x₀ : X) :
    IsNonlinearSol A f (fun t ↦ nonlinearFlow A f t t₀ x₀) := by
  classical
  have hex : ∃ x : ℝ → X, IsNonlinearSol A f x ∧ x t₀ = x₀ :=
    (existsUnique_isNonlinearSol hA hf hψ_loc hψ_nn hf_lip t₀ x₀).exists
  have heq : (fun t ↦ nonlinearFlow A f t t₀ x₀) = Classical.choose hex :=
    funext fun t ↦ by rw [nonlinearFlow_def]; split_ifs; rfl
  rw [heq]; exact (Classical.choose_spec hex).1

/-- Time derivative of `t ↦ nonlinearFlow A f t t₀ x₀`. -/
theorem hasDerivAt_nonlinearFlow {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (t t₀ : ℝ) (x₀ : X) :
    HasDerivAt (fun τ ↦ nonlinearFlow A f τ t₀ x₀)
      (A t (nonlinearFlow A f t t₀ x₀) + f t (nonlinearFlow A f t t₀ x₀)) t :=
  isNonlinearSol_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip t₀ x₀ t

/-- Every classical solution `x` of `x' = A(t) x + f(t, x)` satisfies
`x t = nonlinearFlow A f t t₀ (x t₀)`. -/
theorem eq_nonlinearFlow_of_isNonlinearSol {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {x : ℝ → X} (hx : IsNonlinearSol A f x) (t t₀ : ℝ) :
    x t = nonlinearFlow A f t t₀ (x t₀) :=
  congrFun ((existsUnique_isNonlinearSol hA hf hψ_loc hψ_nn hf_lip t₀ (x t₀)).unique ⟨hx, rfl⟩
    ⟨isNonlinearSol_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip t₀ (x t₀),
      nonlinearFlow_self A f t₀ (x t₀)⟩) t

/-- Two-parameter cocycle identity `x(t, s, x(s, τ, ξ)) = x(t, τ, ξ)` for `nonlinearFlow`. -/
theorem nonlinearFlow_trans {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (t s τ : ℝ) (ξ : X) :
    nonlinearFlow A f t s (nonlinearFlow A f s τ ξ) = nonlinearFlow A f t τ ξ :=
  (eq_nonlinearFlow_of_isNonlinearSol hA hf hψ_loc hψ_nn hf_lip
    (isNonlinearSol_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip τ ξ) t s).symm

/-- Grönwall stability bound for `nonlinearFlow`. -/
theorem norm_nonlinearFlow_sub_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (t s : ℝ) (ξ₁ ξ₂ : X) :
    ‖nonlinearFlow A f t s ξ₁ - nonlinearFlow A f t s ξ₂‖ ≤
      Real.exp (|∫ τ in s..t, (‖A τ‖ + ψ τ)|) * ‖ξ₁ - ξ₂‖ := by
  simpa only [nonlinearFlow_self] using
    norm_isNonlinearSol_sub_le hA hf hψ_loc hψ_nn hf_lip
      (isNonlinearSol_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip s ξ₁)
      (isNonlinearSol_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip s ξ₂) t s

/-- Joint continuity of `(t, s, ξ) ↦ nonlinearFlow A f t s ξ` on `ℝ × ℝ × X`. -/
theorem continuous_nonlinearFlow {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖) :
    Continuous (fun p : ℝ × ℝ × X ↦ nonlinearFlow A f p.1 p.2.1 p.2.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨t₁, s₁, ξ₁⟩ ↦ ?_
  let x₁ : ℝ → X := fun τ ↦ nonlinearFlow A f τ s₁ ξ₁
  have hx₁_cont : Continuous x₁ :=
    (isNonlinearSol_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip s₁ ξ₁).continuous
  set a := min t₁ s₁ - 1; set b := max t₁ s₁ + 1
  have hab : a ≤ b := by grind
  let k : ℝ → ℝ := fun τ ↦ ‖A τ‖ + ψ τ
  have hk_nn : ∀ τ : ℝ, 0 ≤ k τ := fun τ ↦ add_nonneg (norm_nonneg _) (hψ_nn τ)
  have hk_int : IntervalIntegrable k volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hA.norm.continuousOn.integrableOn_Icc.add (hψ_loc.integrableOn_isCompact isCompact_Icc))
  let K : ℝ := ∫ τ in a..b, k τ
  have hS : Ioo (t₁ - 1) (t₁ + 1) ×ˢ (Ioo (s₁ - 1) (s₁ + 1) ×ˢ univ) ∈ 𝓝 (t₁, s₁, ξ₁) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      (prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem)
  have hbound : ∀ᶠ p : ℝ × ℝ × X in 𝓝 (t₁, s₁, ξ₁),
      ‖nonlinearFlow A f p.1 p.2.1 p.2.2 - nonlinearFlow A f t₁ s₁ ξ₁‖ ≤
        Real.exp K * ‖p.2.2 - x₁ p.2.1‖ + ‖x₁ p.1 - x₁ t₁‖ := by
    filter_upwards [hS] with ⟨t, s, ξ⟩ hp
    have ht_ab : t ∈ Icc a b := ⟨by grind [hp.1.1], by grind [hp.1.2]⟩
    have hs_ab : s ∈ Icc a b := ⟨by grind [hp.2.1.1], by grind [hp.2.1.2]⟩
    have hint_le : |∫ τ in s..t, k τ| ≤ K := by
      rcases le_total s t with hst | hts
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hst fun τ _ ↦ hk_nn τ)]
        exact intervalIntegral.integral_mono_interval hs_ab.1 hst ht_ab.2
          (Eventually.of_forall hk_nn) hk_int
      · rw [intervalIntegral.integral_symm, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hts fun τ _ ↦ hk_nn τ)]
        exact intervalIntegral.integral_mono_interval ht_ab.1 hts hs_ab.2
          (Eventually.of_forall hk_nn) hk_int
    have htrans : nonlinearFlow A f t s (x₁ s) = x₁ t :=
      nonlinearFlow_trans hA hf hψ_loc hψ_nn hf_lip t s s₁ ξ₁
    calc ‖nonlinearFlow A f t s ξ - x₁ t₁‖
      _ = ‖(nonlinearFlow A f t s ξ - nonlinearFlow A f t s (x₁ s)) + (x₁ t - x₁ t₁)‖ := by
          rw [htrans]; abel_nf
      _ ≤ ‖nonlinearFlow A f t s ξ - nonlinearFlow A f t s (x₁ s)‖ + ‖x₁ t - x₁ t₁‖ :=
          norm_add_le _ _
      _ ≤ Real.exp (|∫ τ in s..t, k τ|) * ‖ξ - x₁ s‖ + ‖x₁ t - x₁ t₁‖ :=
          add_le_add (norm_nonlinearFlow_sub_le hA hf hψ_loc hψ_nn hf_lip t s ξ (x₁ s)) le_rfl
      _ ≤ Real.exp K * ‖ξ - x₁ s‖ + ‖x₁ t - x₁ t₁‖ := by gcongr
  let upp : ℝ × ℝ × X → ℝ := fun p ↦ Real.exp K * ‖p.2.2 - x₁ p.2.1‖ + ‖x₁ p.1 - x₁ t₁‖
  have hupp_cont : Continuous upp :=
    (continuous_const.mul ((continuous_snd.comp continuous_snd).sub
      (hx₁_cont.comp (continuous_fst.comp continuous_snd))).norm).add
      ((hx₁_cont.comp continuous_fst).sub continuous_const).norm
  have hupp_val : upp (t₁, s₁, ξ₁) = 0 := by simp [upp, x₁]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hupp_val ▸ hupp_cont.continuousAt.tendsto) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hbound)

end NonlinearFlow

/-! ### 2. Equivalent Functions and Topological Conjugacy -/

section TopologicalConjugacy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `IsEquivalentFunctionPair A f H L` states that `(H, L)` is a mutually inverse pair of
time-dependent homeomorphisms of `X` with uniformly bounded displacements carrying solutions of
`x' = A(t) x + f(t, x)` to solutions of `y' = A(t) y` and vice versa. -/
def IsEquivalentFunctionPair (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (H L : ℝ → X → X) : Prop :=
  (∀ t : ℝ, Continuous (H t) ∧ Continuous (L t) ∧
    (∀ x : X, L t (H t x) = x) ∧ (∀ y : X, H t (L t y) = y)) ∧
  (∃ C : ℝ, ∀ t : ℝ, ∀ x : X, ‖H t x - x‖ ≤ C) ∧
  (∃ C : ℝ, ∀ t : ℝ, ∀ y : X, ‖L t y - y‖ ≤ C) ∧
  (∀ x : ℝ → X, IsNonlinearSol A f x → IsLinearSol A (fun t ↦ H t (x t))) ∧
  (∀ y : ℝ → X, IsLinearSol A y → IsNonlinearSol A f (fun t ↦ L t (y t)))

lemma isEquivalentFunctionPair_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (H L : ℝ → X → X) :
    IsEquivalentFunctionPair A f H L =
      ((∀ t : ℝ, Continuous (H t) ∧ Continuous (L t) ∧
        (∀ x : X, L t (H t x) = x) ∧ (∀ y : X, H t (L t y) = y)) ∧
      (∃ C : ℝ, ∀ t : ℝ, ∀ x : X, ‖H t x - x‖ ≤ C) ∧
      (∃ C : ℝ, ∀ t : ℝ, ∀ y : X, ‖L t y - y‖ ≤ C) ∧
      (∀ x : ℝ → X, IsNonlinearSol A f x → IsLinearSol A (fun t ↦ H t (x t))) ∧
      (∀ y : ℝ → X, IsLinearSol A y → IsNonlinearSol A f (fun t ↦ L t (y t)))) := rfl

@[simp, grind =]
lemma isEquivalentFunctionPair_iff {A : ℝ → X →L[ℝ] X} {f H L : ℝ → X → X} :
    IsEquivalentFunctionPair A f H L ↔
      (∀ t : ℝ, Continuous (H t) ∧ Continuous (L t) ∧
        (∀ x : X, L t (H t x) = x) ∧ (∀ y : X, H t (L t y) = y)) ∧
      (∃ C : ℝ, ∀ t : ℝ, ∀ x : X, ‖H t x - x‖ ≤ C) ∧
      (∃ C : ℝ, ∀ t : ℝ, ∀ y : X, ‖L t y - y‖ ≤ C) ∧
      (∀ x : ℝ → X, IsNonlinearSol A f x → IsLinearSol A (fun t ↦ H t (x t))) ∧
      (∀ y : ℝ → X, IsLinearSol A y → IsNonlinearSol A f (fun t ↦ L t (y t))) := Iff.rfl

/-- `IsEquivalentFunction A f H` states that `H : ℝ → X → X` admits a pointwise inverse family `L`
forming an equivalent function pair between `x' = A(t) x + f(t, x)` and `y' = A(t) y`. -/
def IsEquivalentFunction (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (H : ℝ → X → X) : Prop :=
  ∃ L : ℝ → X → X, IsEquivalentFunctionPair A f H L

lemma isEquivalentFunction_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (H : ℝ → X → X) :
    IsEquivalentFunction A f H = ∃ L : ℝ → X → X, IsEquivalentFunctionPair A f H L := rfl

@[simp, grind =]
lemma isEquivalentFunction_iff {A : ℝ → X →L[ℝ] X} {f H : ℝ → X → X} :
    IsEquivalentFunction A f H ↔ ∃ L : ℝ → X → X, IsEquivalentFunctionPair A f H L := Iff.rfl

/-- `AreTopologicallyConjugated A f` states that `x' = A(t) x + f(t, x)` and `y' = A(t) y` are
topologically conjugated via an equivalent function `H`. -/
def AreTopologicallyConjugated (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) : Prop :=
  ∃ H : ℝ → X → X, IsEquivalentFunction A f H

lemma areTopologicallyConjugated_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) :
    AreTopologicallyConjugated A f = ∃ H : ℝ → X → X, IsEquivalentFunction A f H := rfl

@[simp, grind =]
lemma areTopologicallyConjugated_iff {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} :
    AreTopologicallyConjugated A f ↔ ∃ H : ℝ → X → X, IsEquivalentFunction A f H := Iff.rfl

/-- Homeomorphism `X ≃ₜ X` at time `t` induced by an equivalent function pair `(H, L)`. -/
def IsEquivalentFunctionPair.homeomorph {A : ℝ → X →L[ℝ] X} {f H L : ℝ → X → X}
    (h : IsEquivalentFunctionPair A f H L) (t : ℝ) : X ≃ₜ X where
  toFun := H t
  invFun := L t
  left_inv := by exact (h.1 t).2.2.1
  right_inv := by exact (h.1 t).2.2.2
  continuous_toFun := by exact (h.1 t).1
  continuous_invFun := by exact (h.1 t).2.1

@[simp, grind =]
lemma IsEquivalentFunctionPair.homeomorph_apply {A : ℝ → X →L[ℝ] X} {f H L : ℝ → X → X}
    (h : IsEquivalentFunctionPair A f H L) (t : ℝ) (x : X) :
    h.homeomorph t x = H t x := rfl

@[simp, grind =]
lemma IsEquivalentFunctionPair.homeomorph_symm_apply {A : ℝ → X →L[ℝ] X} {f H L : ℝ → X → X}
    (h : IsEquivalentFunctionPair A f H L) (t : ℝ) (y : X) :
    (h.homeomorph t).symm y = L t y := rfl

/-- Uniqueness of the inverse family `L` in `IsEquivalentFunctionPair A f H L`. -/
theorem IsEquivalentFunctionPair.inv_unique {A : ℝ → X →L[ℝ] X} {f H L₁ L₂ : ℝ → X → X}
    (h₁ : IsEquivalentFunctionPair A f H L₁) (h₂ : IsEquivalentFunctionPair A f H L₂) :
    L₁ = L₂ := funext fun t ↦ funext fun y ↦ by
  calc L₁ t y = L₁ t (H t (L₂ t y)) := congrArg (L₁ t) ((h₂.1 t).2.2.2 y).symm
    _ = L₂ t y := (h₁.1 t).2.2.1 (L₂ t y)

end TopologicalConjugacy

/-! ### 3. Bidirectional Growth Condition (`HasConditionI`) -/

section ConditionI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `HasConditionI A f Δ₁ Δ₂` states that `Δ₁, Δ₂ : ℝ → ℝ → ℝ` are jointly continuous strictly
positive kernels bounding the separation of any two solutions of `y' = A(t) y` and any two
solutions of `x' = A(t) x + f(t, x)` across arbitrary times `t, s ∈ ℝ`. -/
def HasConditionI (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (Δ₁ Δ₂ : ℝ → ℝ → ℝ) : Prop :=
  Continuous (Function.uncurry Δ₁) ∧ Continuous (Function.uncurry Δ₂) ∧
  (∀ t s : ℝ, 0 < Δ₁ t s) ∧ (∀ t s : ℝ, 0 < Δ₂ t s) ∧
  (∀ z₁ z₂ : ℝ → X, IsLinearSol A z₁ → IsLinearSol A z₂ →
    ∀ t s : ℝ, ‖z₁ t - z₂ t‖ ≤ Δ₁ t s * ‖z₁ s - z₂ s‖) ∧
  (∀ z₃ z₄ : ℝ → X, IsNonlinearSol A f z₃ → IsNonlinearSol A f z₄ →
    ∀ t s : ℝ, ‖z₃ t - z₄ t‖ ≤ Δ₂ t s * ‖z₃ s - z₄ s‖)

lemma hasConditionI_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (Δ₁ Δ₂ : ℝ → ℝ → ℝ) :
    HasConditionI A f Δ₁ Δ₂ =
      (Continuous (Function.uncurry Δ₁) ∧ Continuous (Function.uncurry Δ₂) ∧
      (∀ t s : ℝ, 0 < Δ₁ t s) ∧ (∀ t s : ℝ, 0 < Δ₂ t s) ∧
      (∀ z₁ z₂ : ℝ → X, IsLinearSol A z₁ → IsLinearSol A z₂ →
        ∀ t s : ℝ, ‖z₁ t - z₂ t‖ ≤ Δ₁ t s * ‖z₁ s - z₂ s‖) ∧
      (∀ z₃ z₄ : ℝ → X, IsNonlinearSol A f z₃ → IsNonlinearSol A f z₄ →
        ∀ t s : ℝ, ‖z₃ t - z₄ t‖ ≤ Δ₂ t s * ‖z₃ s - z₄ s‖)) := rfl

@[simp, grind =]
lemma hasConditionI_iff {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {Δ₁ Δ₂ : ℝ → ℝ → ℝ} :
    HasConditionI A f Δ₁ Δ₂ ↔
      Continuous (Function.uncurry Δ₁) ∧ Continuous (Function.uncurry Δ₂) ∧
      (∀ t s : ℝ, 0 < Δ₁ t s) ∧ (∀ t s : ℝ, 0 < Δ₂ t s) ∧
      (∀ z₁ z₂ : ℝ → X, IsLinearSol A z₁ → IsLinearSol A z₂ →
        ∀ t s : ℝ, ‖z₁ t - z₂ t‖ ≤ Δ₁ t s * ‖z₁ s - z₂ s‖) ∧
      (∀ z₃ z₄ : ℝ → X, IsNonlinearSol A f z₃ → IsNonlinearSol A f z₄ →
        ∀ t s : ℝ, ‖z₃ t - z₄ t‖ ≤ Δ₂ t s * ‖z₃ s - z₄ s‖) := Iff.rfl

/-- Realization of `HasConditionI A f Δ₁ Δ₂` on any Banach space when `A` is continuous and
uniformly bounded (`‖A t‖ ≤ M`), `f` is jointly continuous, and `f` satisfies a locally $L^1$
Lipschitz bound `‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖`. -/
theorem exists_hasConditionI [CompleteSpace X] {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {M : ℝ} (hM : ∀ t : ℝ, ‖A t‖ ≤ M) {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖) :
    ∃ Δ₁ Δ₂ : ℝ → ℝ → ℝ, HasConditionI A f Δ₁ Δ₂ := by
  let k : ℝ → ℝ := fun τ ↦ ‖A τ‖ + ψ τ
  have hk_int : ∀ a b : ℝ, IntervalIntegrable k volume a b := fun a b ↦
    intervalIntegrable_iff.mpr
      ((hA.norm.locallyIntegrable.add hψ_loc).integrableOn_isCompact isCompact_uIcc |>.mono_set
        uIoc_subset_uIcc)
  let K₀ : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, k τ
  have hK₀_cont : Continuous K₀ := intervalIntegral.continuous_primitive hk_int 0
  let Δ₁ : ℝ → ℝ → ℝ := fun t s ↦ Real.exp (M * |t - s|)
  let Δ₂ : ℝ → ℝ → ℝ := fun t s ↦ Real.exp (|∫ τ in s..t, k τ|)
  have hΔ₂_eq : Function.uncurry Δ₂ = fun p : ℝ × ℝ ↦ Real.exp (|K₀ p.1 - K₀ p.2|) := by
    ext ⟨t, s⟩; dsimp only [Function.uncurry, Δ₂, K₀]; congr 2
    linarith [intervalIntegral.integral_add_adjacent_intervals (hk_int 0 s) (hk_int s t)]
  refine ⟨Δ₁, Δ₂, ?_, ?_, fun _ _ ↦ Real.exp_pos _, fun _ _ ↦ Real.exp_pos _, ?_, ?_⟩
  · exact Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_snd).abs)
  · rw [hΔ₂_eq]
    exact Real.continuous_exp.comp
      (((hK₀_cont.comp continuous_fst).sub (hK₀_cont.comp continuous_snd)).abs)
  · intro z₁ z₂ hz₁ hz₂ t s
    rw [eq_linearFlow_of_isLinearSol hA hz₁ t s, eq_linearFlow_of_isLinearSol hA hz₂ t s]
    exact norm_linearFlow_sub_le hA hM t s (z₁ s) (z₂ s)
  · intro z₃ z₄ hz₃ hz₄ t s
    exact norm_isNonlinearSol_sub_le hA hf hψ_loc hψ_nn hf_lip hz₃ hz₄ t s

end ConditionI

end Papers.arxiv_2303_00151
