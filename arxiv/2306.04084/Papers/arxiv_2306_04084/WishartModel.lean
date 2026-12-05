module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naoki Marumo, Takeru Matsuda, and Yuto Miyatake, "Modelling the discretization error of initial
value problems using the Wishart distribution", arXiv:2306.04084 (v1),
https://arxiv.org/abs/2306.04084v1. Original paper copyright (c) 2023 Naoki Marumo, Takeru Matsuda,
and Yuto Miyatake, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Wishart.Agreement

/-!
# Wishart Discretization Error Model for Initial Value Problems (`arXiv:2306.04084v1`)

Formalization of Section 2 (lines 228–328) of Naoki Marumo, Takeru Matsuda, and Yuto Miyatake,
*Modelling the discretization error of initial value problems using the Wishart distribution*
(`arXiv:2306.04084v1`, <https://arxiv.org/abs/2306.04084v1>).

Section 2 formulates parameter estimation for initial value problems (IVPs) under numerical
discretization error by modelling the combined observation and discretization residual covariance
with a Loewner-monotone piecewise-constant sequence of positive semidefinite matrices, and shows
that block residual Gram sums follow Wishart laws while the error-aware QML objective reduces to a
block sample-second-moment trace sum.

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_04084`.

* **IVP, observation times, linear observation maps, and likelihood objectives**:
  `IsIvpSolution`, `IsIvpSolutionOn`, `IsObsTimeGrid`, `solutionMap`, `obsMapAt`,
  `mlObjective`, `qmlObjective`, `errorAwareQmlObjective`, `IsMlEstimate`, `IsQmlEstimate`,
  `IsErrorAwareQmlEstimate`, `mlObjective_eq_sum_mahalanobisSq`,
  `qmlObjective_eq_sum_mahalanobisSq`, `errorAwareQmlObjective_eq_sum_mahalanobisSq`,
  `hasLaw_exactObservation`, `hasLaw_errorAwareObservation`.
* **Piecewise-constant partition and Loewner monotonicity**:
  `IsPiecewiseConstantCov`, `IsLoewnerMonotoneCov`, `IsBlockLoewnerMonotone`,
  `isLoewnerMonotoneCov_comp_finSigmaFinEquiv_iff`.
* **Wishart distribution of block residual sums**: `blockGramSum`, `blockSampleSecondMoment`,
  `posSemidef_blockSampleSecondMoment`, `coe_blockGramSum_eq_nsmul_blockSampleSecondMoment`,
  `hasLaw_blockGramSum_wishartGramMeasure`, `hasLaw_blockGramSum_nonsingularWishartMeasure`,
  `errorAwareQmlObjective_eq_sum_trace_blockSampleSecondMoment`.

## Source correspondence

`arxiv_v2.tex` (`arXiv:2306.04084v1`, Section 2, lines 228–328):

* Section 2.1 (lines 233–285): `IsIvpSolution`, `IsIvpSolutionOn`, `IsObsTimeGrid`,
  `solutionMap`, `obsMapAt`, `mlObjective`, `qmlObjective`, `errorAwareQmlObjective`,
  `IsMlEstimate`, `IsQmlEstimate`, `IsErrorAwareQmlEstimate`, `hasLaw_exactObservation`,
  `hasLaw_errorAwareObservation`. (Line 251 writes `\bbR^d` as a minor notation slip for `\bbR^p`;
  `obsMapAt` maps into `EuclideanSpace ℝ (Fin p)` consistently with `\calO : V \to \bbR^p`.)
* Section 2.2 (, lines 302–323): `IsPiecewiseConstantCov`,
  `IsLoewnerMonotoneCov`, `IsBlockLoewnerMonotone`,
  `isLoewnerMonotoneCov_comp_finSigmaFinEquiv_iff`.
* Section 2.2 (Wishart residual law, lines 324–337): `blockGramSum`, `blockSampleSecondMoment`,
  `posSemidef_blockSampleSecondMoment`, `coe_blockGramSum_eq_nsmul_blockSampleSecondMoment`,
  `hasLaw_blockGramSum_wishartGramMeasure`, `hasLaw_blockGramSum_nonsingularWishartMeasure`,
  `errorAwareQmlObjective_eq_sum_trace_blockSampleSecondMoment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_04084

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace

/-! ### Section 2.1: Initial Value Problem, Observation Model, and Likelihoods -/

section ObservationModel

/-- A family of curves `x : ℝ → Θ → V` solves the initial value problem
`dx(t; θ)/dt = f(x(t; θ), θ)`, `x(0; θ) = x₀` across all parameters `θ : Θ` and all `t : ℝ`. -/
def IsIvpSolution {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → Θ → V) (x₀ : V) (x : ℝ → Θ → V) : Prop :=
  (∀ θ t, HasDerivAt (fun s ↦ x s θ) (f (x t θ) θ) t) ∧ ∀ θ, x 0 θ = x₀

/-- Definitional unfolding of `IsIvpSolution`. -/
theorem isIvpSolution_def {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → Θ → V) (x₀ : V) (x : ℝ → Θ → V) :
    IsIvpSolution f x₀ x =
      ((∀ θ t, HasDerivAt (fun s ↦ x s θ) (f (x t θ) θ) t) ∧ ∀ θ, x 0 θ = x₀) :=
  (rfl)

/-- Characterization of `IsIvpSolution` by pointwise differentiability and initial condition. -/
@[simp, grind =]
theorem isIvpSolution_iff {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → Θ → V) (x₀ : V) (x : ℝ → Θ → V) :
    IsIvpSolution f x₀ x ↔
      (∀ θ t, HasDerivAt (fun s ↦ x s θ) (f (x t θ) θ) t) ∧ ∀ θ, x 0 θ = x₀ :=
  Iff.rfl

/-- Derivative identity along a global solution of the initial value problem. -/
theorem IsIvpSolution.hasDerivAt {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → Θ → V} {x₀ : V} {x : ℝ → Θ → V} (hx : IsIvpSolution f x₀ x) (θ : Θ) (t : ℝ) :
    HasDerivAt (fun s ↦ x s θ) (f (x t θ) θ) t :=
  hx.1 θ t

/-- Initial condition at `t = 0` along a global solution of the initial value problem. -/
theorem IsIvpSolution.initial {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → Θ → V} {x₀ : V} {x : ℝ → Θ → V} (hx : IsIvpSolution f x₀ x) (θ : Θ) :
    x 0 θ = x₀ :=
  hx.2 θ

/-- A family of curves `x : ℝ → Θ → V` solves the initial value problem on the compact time
interval `[0, T]` (`Set.Icc 0 T`) across all parameters `θ : Θ`. -/
def IsIvpSolutionOn {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ℝ) (f : V → Θ → V) (x₀ : V) (x : ℝ → Θ → V) : Prop :=
  (∀ θ, ∀ t ∈ Set.Icc (0 : ℝ) T,
    HasDerivWithinAt (fun s ↦ x s θ) (f (x t θ) θ) (Set.Icc (0 : ℝ) T) t) ∧
    ∀ θ, x 0 θ = x₀

/-- Definitional unfolding of `IsIvpSolutionOn`. -/
theorem isIvpSolutionOn_def {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ℝ) (f : V → Θ → V) (x₀ : V) (x : ℝ → Θ → V) :
    IsIvpSolutionOn T f x₀ x =
      ((∀ θ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (fun s ↦ x s θ) (f (x t θ) θ) (Set.Icc (0 : ℝ) T) t) ∧
        ∀ θ, x 0 θ = x₀) :=
  (rfl)

/-- Characterization of `IsIvpSolutionOn`. -/
@[simp, grind =]
theorem isIvpSolutionOn_iff {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ℝ) (f : V → Θ → V) (x₀ : V) (x : ℝ → Θ → V) :
    IsIvpSolutionOn T f x₀ x ↔
      (∀ θ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (fun s ↦ x s θ) (f (x t θ) θ) (Set.Icc (0 : ℝ) T) t) ∧
        ∀ θ, x 0 θ = x₀ :=
  Iff.rfl

/-- Restricted derivative identity on `[0, T]` along a solution of the finite-horizon IVP. -/
theorem IsIvpSolutionOn.hasDerivWithinAt {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} {f : V → Θ → V} {x₀ : V} {x : ℝ → Θ → V} (hx : IsIvpSolutionOn T f x₀ x)
    (θ : Θ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ x s θ) (f (x t θ) θ) (Set.Icc (0 : ℝ) T) t :=
  hx.1 θ t ht

/-- Initial condition at `t = 0` along a solution of the finite-horizon IVP. -/
theorem IsIvpSolutionOn.initial {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} {f : V → Θ → V} {x₀ : V} {x : ℝ → Θ → V} (hx : IsIvpSolutionOn T f x₀ x)
    (θ : Θ) : x 0 θ = x₀ :=
  hx.2 θ

/-- At any interior time `t ∈ (0, T)`, a solution on `[0, T]` has a full `HasDerivAt`. -/
theorem IsIvpSolutionOn.hasDerivAt_of_mem_Ioo {V Θ : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T : ℝ} {f : V → Θ → V} {x₀ : V} {x : ℝ → Θ → V}
    (hx : IsIvpSolutionOn T f x₀ x) (θ : Θ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s ↦ x s θ) (f (x t θ) θ) t :=
  (hx.hasDerivWithinAt θ (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Every global solution of an IVP restricts to a solution on `[0, T]` for any `T : ℝ`. -/
theorem IsIvpSolution.isIvpSolutionOn {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → Θ → V} {x₀ : V} {x : ℝ → Θ → V} (hx : IsIvpSolution f x₀ x) (T : ℝ) :
    IsIvpSolutionOn T f x₀ x :=
  ⟨fun θ t _ ↦ (hx.hasDerivAt θ t).hasDerivWithinAt, hx.initial⟩

/-- Predicate expressing a valid observation time grid `0 ≤ t₀ < t₁ < ⋯ < t_{N-1}`. -/
def IsObsTimeGrid {N : ℕ} (t : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 0 ≤ t i) ∧ StrictMono t

/-- Definitional unfolding of `IsObsTimeGrid`. -/
theorem isObsTimeGrid_def {N : ℕ} (t : Fin N → ℝ) :
    IsObsTimeGrid t = ((∀ i : Fin N, 0 ≤ t i) ∧ StrictMono t) :=
  (rfl)

/-- Characterization of `IsObsTimeGrid`. -/
@[simp, grind =]
theorem isObsTimeGrid_iff {N : ℕ} (t : Fin N → ℝ) :
    IsObsTimeGrid t ↔ (∀ i : Fin N, 0 ≤ t i) ∧ StrictMono t :=
  Iff.rfl

/-- Nonnegativity of observation times in a valid observation grid. -/
theorem IsObsTimeGrid.nonneg {N : ℕ} {t : Fin N → ℝ} (ht : IsObsTimeGrid t) (i : Fin N) :
    0 ≤ t i :=
  ht.1 i

/-- Strict monotonicity of observation times in a valid observation grid. -/
theorem IsObsTimeGrid.strictMono {N : ℕ} {t : Fin N → ℝ} (ht : IsObsTimeGrid t) :
    StrictMono t :=
  ht.2

/-- When `0 < N`, `IsObsTimeGrid t` is equivalent to `0 ≤ t ⟨0, hN⟩ ∧ StrictMono t`. -/
theorem isObsTimeGrid_iff_zero_le_strictMono {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) :
    IsObsTimeGrid t ↔ 0 ≤ t ⟨0, hN⟩ ∧ StrictMono t := by
  refine ⟨fun ht ↦ ⟨ht.nonneg ⟨0, hN⟩, ht.strictMono⟩, fun ⟨h0, hmono⟩ ↦ ⟨fun i ↦ ?_, hmono⟩⟩
  exact h0.trans (hmono.monotone (Nat.zero_le i.1))

/-- The exact solution operator `S_N : Θ → V^N` evaluating `x(·; θ)` at observation times
`t₀, ..., t_{N-1}`. -/
def solutionMap {V Θ : Type*} {N : ℕ} (x : ℝ → Θ → V) (t : Fin N → ℝ) (θ : Θ) : Fin N → V :=
  fun i ↦ x (t i) θ

/-- Definitional unfolding of `solutionMap`. -/
theorem solutionMap_def {V Θ : Type*} {N : ℕ} (x : ℝ → Θ → V) (t : Fin N → ℝ) (θ : Θ) :
    solutionMap x t θ = fun i ↦ x (t i) θ :=
  (rfl)

/-- Coordinate evaluation of `solutionMap`. -/
@[simp, grind =]
theorem solutionMap_apply {V Θ : Type*} {N : ℕ} (x : ℝ → Θ → V) (t : Fin N → ℝ) (θ : Θ)
    (i : Fin N) :
    solutionMap x t θ i = x (t i) θ :=
  (rfl)

/-- The time-indexed linear observation map `Oᵢ : V^N →ₗ[ℝ] ℝ^p` satisfying
`obsMapAt O i (solutionMap x t θ) = O (x (t i) θ)`. -/
def obsMapAt {V : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    (Fin N → V) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
  O.comp (LinearMap.proj i)

/-- Definitional unfolding of `obsMapAt`. -/
theorem obsMapAt_def {V : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    obsMapAt O i = O.comp (LinearMap.proj i) :=
  (rfl)

/-- Evaluation of `obsMapAt O i` at a trajectory vector `z : Fin N → V`. -/
@[simp, grind =]
theorem obsMapAt_apply {V : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (i : Fin N) (z : Fin N → V) :
    obsMapAt O i z = O (z i) :=
  (rfl)

/-- Composition of `obsMapAt O i` with `solutionMap x t θ` yields `O (x (t i) θ)`. -/
theorem obsMapAt_solutionMap {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (x : ℝ → Θ → V) (t : Fin N → ℝ) (θ : Θ)
    (i : Fin N) :
    obsMapAt O i (solutionMap x t θ) = O (x (t i) θ) :=
  (rfl)

/-- The maximum likelihood (ML) objective
`∑ i, (y i - O (x (t i) θ))ᵀ Γ⁻¹ (y i - O (x (t i) θ))` using the exact solution map. -/
def mlObjective {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (x : ℝ → Θ → V) (t : Fin N → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (θ : Θ) : ℝ :=
  ∑ i : Fin N,
    (y i - O (solutionMap x t θ i)).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (y i - O (solutionMap x t θ i)).ofLp

/-- Definitional unfolding of `mlObjective`. -/
theorem mlObjective_def {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (x : ℝ → Θ → V) (t : Fin N → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (θ : Θ) :
    mlObjective y O x t Γ θ =
      ∑ i : Fin N,
        (y i - O (solutionMap x t θ i)).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (y i - O (solutionMap x t θ i)).ofLp :=
  (rfl)

/-- The quasi-maximum likelihood (QML) objective
`∑ i, (y i - O (approxS θ i))ᵀ Γ⁻¹ (y i - O (approxS θ i))` using a numerical approximation
operator `approxS : Θ → Fin N → V`. -/
def qmlObjective {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ) (θ : Θ) : ℝ :=
  ∑ i : Fin N, (y i - O (approxS θ i)).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (y i - O (approxS θ i)).ofLp

/-- Definitional unfolding of `qmlObjective`. -/
theorem qmlObjective_def {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ) (θ : Θ) :
    qmlObjective y O approxS Γ θ =
      ∑ i : Fin N, (y i - O (approxS θ i)).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (y i - O (approxS θ i)).ofLp :=
  (rfl)

/-- The discretization-error-aware QML objective
`∑ i, (y i - O (approxS θ i))ᵀ (Γ + Sigma i)⁻¹ (y i - O (approxS θ i))`. -/
def errorAwareQmlObjective {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Sigma : Fin N → Matrix (Fin p) (Fin p) ℝ) (θ : Θ) : ℝ :=
  ∑ i : Fin N,
    (y i - O (approxS θ i)).ofLp ⬝ᵥ (Γ + Sigma i)⁻¹ *ᵥ (y i - O (approxS θ i)).ofLp

/-- Definitional unfolding of `errorAwareQmlObjective`. -/
theorem errorAwareQmlObjective_def {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Sigma : Fin N → Matrix (Fin p) (Fin p) ℝ) (θ : Θ) :
    errorAwareQmlObjective y O approxS Γ Sigma θ =
      ∑ i : Fin N,
        (y i - O (approxS θ i)).ofLp ⬝ᵥ (Γ + Sigma i)⁻¹ *ᵥ (y i - O (approxS θ i)).ofLp :=
  (rfl)

/-- Predicate expressing that `θHat` is a maximum likelihood estimate minimizing `mlObjective`
over `Θ`. -/
def IsMlEstimate {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (x : ℝ → Θ → V) (t : Fin N → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (θHat : Θ) : Prop :=
  IsMinOn (mlObjective y O x t Γ) Set.univ θHat

/-- Definitional unfolding of `IsMlEstimate`. -/
theorem isMlEstimate_def {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (x : ℝ → Θ → V) (t : Fin N → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (θHat : Θ) :
    IsMlEstimate y O x t Γ θHat = IsMinOn (mlObjective y O x t Γ) Set.univ θHat :=
  (rfl)

/-- Characterization of `IsMlEstimate`. -/
@[simp, grind =]
theorem isMlEstimate_iff {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (x : ℝ → Θ → V) (t : Fin N → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (θHat : Θ) :
    IsMlEstimate y O x t Γ θHat ↔ ∀ θ : Θ, mlObjective y O x t Γ θHat ≤ mlObjective y O x t Γ θ :=
  isMinOn_univ_iff

/-- Predicate expressing that `θHat` is a quasi-maximum likelihood estimate minimizing
`qmlObjective` over `Θ`. -/
def IsQmlEstimate {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ) (θHat : Θ) : Prop :=
  IsMinOn (qmlObjective y O approxS Γ) Set.univ θHat

/-- Definitional unfolding of `IsQmlEstimate`. -/
theorem isQmlEstimate_def {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ) (θHat : Θ) :
    IsQmlEstimate y O approxS Γ θHat = IsMinOn (qmlObjective y O approxS Γ) Set.univ θHat :=
  (rfl)

/-- Characterization of `IsQmlEstimate`. -/
@[simp, grind =]
theorem isQmlEstimate_iff {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ) (θHat : Θ) :
    IsQmlEstimate y O approxS Γ θHat ↔
      ∀ θ : Θ, qmlObjective y O approxS Γ θHat ≤ qmlObjective y O approxS Γ θ :=
  isMinOn_univ_iff

/-- Predicate expressing that `θHat` minimizes `errorAwareQmlObjective` over `Θ`. -/
def IsErrorAwareQmlEstimate {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Sigma : Fin N → Matrix (Fin p) (Fin p) ℝ) (θHat : Θ) : Prop :=
  IsMinOn (errorAwareQmlObjective y O approxS Γ Sigma) Set.univ θHat

/-- Definitional unfolding of `IsErrorAwareQmlEstimate`. -/
theorem isErrorAwareQmlEstimate_def {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Sigma : Fin N → Matrix (Fin p) (Fin p) ℝ) (θHat : Θ) :
    IsErrorAwareQmlEstimate y O approxS Γ Sigma θHat =
      IsMinOn (errorAwareQmlObjective y O approxS Γ Sigma) Set.univ θHat :=
  (rfl)

/-- Characterization of `IsErrorAwareQmlEstimate`. -/
@[simp, grind =]
theorem isErrorAwareQmlEstimate_iff {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Sigma : Fin N → Matrix (Fin p) (Fin p) ℝ) (θHat : Θ) :
    IsErrorAwareQmlEstimate y O approxS Γ Sigma θHat ↔
      ∀ θ : Θ,
        errorAwareQmlObjective y O approxS Γ Sigma θHat ≤
          errorAwareQmlObjective y O approxS Γ Sigma θ :=
  isMinOn_univ_iff

/-- When the approximate solution map coincides with `solutionMap x t`, `qmlObjective` agrees
with `mlObjective`. -/
theorem mlObjective_eq_qmlObjective {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (x : ℝ → Θ → V) (t : Fin N → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (θ : Θ) :
    mlObjective y O x t Γ θ = qmlObjective y O (solutionMap x t) Γ θ :=
  (rfl)

/-- With zero discretization error covariance `Sigma = 0`, `errorAwareQmlObjective` reduces to
`qmlObjective`. -/
@[simp, grind =]
theorem errorAwareQmlObjective_zero {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ) (θ : Θ) :
    errorAwareQmlObjective y O approxS Γ 0 θ = qmlObjective y O approxS Γ θ := by
  simp [errorAwareQmlObjective_def, qmlObjective_def]

private lemma dotProduct_mulVec_eq_mahalanobisSq {p : ℕ}
    (μ x : EuclideanSpace ℝ (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    (x - μ).ofLp ⬝ᵥ M⁻¹ *ᵥ (x - μ).ofLp = ProbabilityTheory.mahalanobisSq μ M x := by
  rw [ProbabilityTheory.mahalanobisSq_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- `mlObjective` expressed as a sum of squared Mahalanobis distances. -/
theorem mlObjective_eq_sum_mahalanobisSq {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (x : ℝ → Θ → V) (t : Fin N → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (θ : Θ) :
    mlObjective y O x t Γ θ =
      ∑ i : Fin N, ProbabilityTheory.mahalanobisSq (obsMapAt O i (solutionMap x t θ)) Γ (y i) := by
  rw [mlObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [obsMapAt_apply, dotProduct_mulVec_eq_mahalanobisSq]

/-- `qmlObjective` expressed as a sum of squared Mahalanobis distances. -/
theorem qmlObjective_eq_sum_mahalanobisSq {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ) (θ : Θ) :
    qmlObjective y O approxS Γ θ =
      ∑ i : Fin N, ProbabilityTheory.mahalanobisSq (obsMapAt O i (approxS θ)) Γ (y i) := by
  rw [qmlObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [obsMapAt_apply, dotProduct_mulVec_eq_mahalanobisSq]

/-- `errorAwareQmlObjective` expressed as a sum of squared Mahalanobis distances with
covariance `Γ + Sigma i`. -/
theorem errorAwareQmlObjective_eq_sum_mahalanobisSq {V Θ : Type*} {N p : ℕ}
    [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Sigma : Fin N → Matrix (Fin p) (Fin p) ℝ) (θ : Θ) :
    errorAwareQmlObjective y O approxS Γ Sigma θ =
      ∑ i : Fin N,
        ProbabilityTheory.mahalanobisSq (obsMapAt O i (approxS θ)) (Γ + Sigma i) (y i) := by
  rw [errorAwareQmlObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [obsMapAt_apply, dotProduct_mulVec_eq_mahalanobisSq]

/-- When `Γ` is positive definite, `mlObjective` is nonnegative. -/
theorem mlObjective_nonneg {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (x : ℝ → Θ → V) (t : Fin N → ℝ) {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (θ : Θ) :
    0 ≤ mlObjective y O x t Γ θ := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa only [star_trivial] using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg _

/-- When `Γ` is positive definite, `qmlObjective` is nonnegative. -/
theorem qmlObjective_nonneg {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (θ : Θ) :
    0 ≤ qmlObjective y O approxS Γ θ := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa only [star_trivial] using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg _

/-- When `Γ` is positive definite and each `Sigma i` is positive semidefinite,
`errorAwareQmlObjective` is nonnegative. -/
theorem errorAwareQmlObjective_nonneg {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (y : Fin N → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin N → V) {Γ : Matrix (Fin p) (Fin p) ℝ}
    {Sigma : Fin N → Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (hSigma : ∀ i, (Sigma i).PosSemidef) (θ : Θ) :
    0 ≤ errorAwareQmlObjective y O approxS Γ Sigma θ := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hQ : (Γ + Sigma i).PosDef := hΓ.add_posSemidef (hSigma i)
  simpa only [star_trivial] using hQ.inv.posSemidef.dotProduct_mulVec_nonneg _

private lemma hasLaw_const_add_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosSemidef)
    (m : EuclideanSpace ℝ (Fin p)) {e : Ω → EuclideanSpace ℝ (Fin p)}
    (he : HasLaw e (multivariateGaussian 0 Q) μ) :
    HasLaw (fun ω ↦ m + e ω) (multivariateGaussian m Q) μ := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin p) ↦ m + z) := by fun_prop
  have hmap : (multivariateGaussian 0 Q).map (fun z : EuclideanSpace ℝ (Fin p) ↦ m + z) =
      multivariateGaussian m Q := by
    simpa only [one_smul, add_zero, one_pow] using
      TauCeti.Probability.map_add_smul_multivariateGaussian 0 hQ m 1
  rw [← hmap]
  exact (hasLaw_map hmeas.aemeasurable).comp he

/-- Under the exact observation model `yᵢ = O(x(tᵢ; θ*)) + eᵢ` with indexed noise vectors
`eᵢ ~ N_p(0, Γ)` and `Γ.PosDef`, the observation `yᵢ` has law `N_p(O(x(tᵢ; θ*)), Γ)`. -/
theorem hasLaw_exactObservation {Ω V Θ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (x : ℝ → Θ → V) (t : Fin N → ℝ) (θStar : Θ)
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {e : Fin N → Ω → EuclideanSpace ℝ (Fin p)}
    (he : ∀ i, HasLaw (e i) (multivariateGaussian 0 Γ) μ) (i : Fin N) :
    HasLaw (fun ω ↦ O (solutionMap x t θStar i) + e i ω)
      (multivariateGaussian (O (solutionMap x t θStar i)) Γ) μ :=
  hasLaw_const_add_gaussian hΓ.posSemidef (O (solutionMap x t θStar i)) (he i)

/-- Under the discretization-error-aware observation model `yᵢ = Oᵢ(approxS(θ*)) + ξᵢ` with
indexed residual vectors `ξᵢ ~ N_p(0, Γ + Sigma i)`, `Γ.PosDef`, and `(Sigma i).PosSemidef`,
the observation `yᵢ` has law `N_p(Oᵢ(approxS(θ*)), Γ + Sigma i)`. -/
theorem hasLaw_errorAwareObservation {Ω V Θ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (approxS : Θ → Fin N → V) (θStar : Θ)
    {Γ : Matrix (Fin p) (Fin p) ℝ} {Sigma : Fin N → Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (hSigma : ∀ i, (Sigma i).PosSemidef)
    {ξ : Fin N → Ω → EuclideanSpace ℝ (Fin p)}
    (hξ : ∀ i, HasLaw (ξ i) (multivariateGaussian 0 (Γ + Sigma i)) μ) (i : Fin N) :
    HasLaw (fun ω ↦ obsMapAt O i (approxS θStar) + ξ i ω)
      (multivariateGaussian (obsMapAt O i (approxS θStar)) (Γ + Sigma i)) μ :=
  hasLaw_const_add_gaussian (hΓ.add_posSemidef (hSigma i)).posSemidef
    (obsMapAt O i (approxS θStar)) (hξ i)

end ObservationModel

/-! ### Section 2.2: Piecewise-Constant Partition and Loewner Monotonicity -/

section Partition

/-- A covariance sequence `SigmaSeq` on `Fin (∑ i, k i)` is piecewise constant along block sizes
`k : Fin n → ℕ` if there exist block covariances `SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ`
such that `SigmaSeq r = SigmaBlock (finSigmaFinEquiv.symm r).1` for every `r`. -/
def IsPiecewiseConstantCov {p n : ℕ} (k : Fin n → ℕ)
    (SigmaSeq : Fin (∑ i, k i) → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∃ SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ,
    ∀ r : Fin (∑ i, k i), SigmaSeq r = SigmaBlock (finSigmaFinEquiv.symm r).1

/-- Definitional unfolding of `IsPiecewiseConstantCov`. -/
theorem isPiecewiseConstantCov_def {p n : ℕ} (k : Fin n → ℕ)
    (SigmaSeq : Fin (∑ i, k i) → Matrix (Fin p) (Fin p) ℝ) :
    IsPiecewiseConstantCov k SigmaSeq =
      (∃ SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ,
        ∀ r : Fin (∑ i, k i), SigmaSeq r = SigmaBlock (finSigmaFinEquiv.symm r).1) :=
  (rfl)

/-- Characterization of `IsPiecewiseConstantCov`. -/
@[simp, grind =]
theorem isPiecewiseConstantCov_iff {p n : ℕ} (k : Fin n → ℕ)
    (SigmaSeq : Fin (∑ i, k i) → Matrix (Fin p) (Fin p) ℝ) :
    IsPiecewiseConstantCov k SigmaSeq ↔
      ∃ SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ,
        ∀ r : Fin (∑ i, k i), SigmaSeq r = SigmaBlock (finSigmaFinEquiv.symm r).1 :=
  Iff.rfl

/-- A covariance sequence is piecewise constant along block sizes `k` if and only if all entries
within each block `i` are equal. -/
theorem isPiecewiseConstantCov_iff_forall_eq {p n : ℕ} (k : Fin n → ℕ)
    (SigmaSeq : Fin (∑ i, k i) → Matrix (Fin p) (Fin p) ℝ) :
    IsPiecewiseConstantCov k SigmaSeq ↔
      ∀ (i : Fin n) (j₁ j₂ : Fin (k i)),
        SigmaSeq (finSigmaFinEquiv ⟨i, j₁⟩) = SigmaSeq (finSigmaFinEquiv ⟨i, j₂⟩) := by
  constructor
  · rintro ⟨SigmaBlock, hblock⟩ i j₁ j₂
    rw [hblock, hblock, finSigmaFinEquiv.symm_apply_apply, finSigmaFinEquiv.symm_apply_apply]
  · intro hconst
    refine ⟨fun i ↦ if h : 0 < k i then SigmaSeq (finSigmaFinEquiv ⟨i, ⟨0, h⟩⟩) else 0, fun r ↦ ?_⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective r
    have hi : 0 < k i := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hsymm : (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1 = i := by
      simp
    dsimp only
    rw [hsymm, dite_eq_left hi]
    exact (hconst i ⟨0, hi⟩ j).symm

/-- Every sequence pulled back along `(finSigmaFinEquiv.symm r).1` is piecewise constant. -/
theorem isPiecewiseConstantCov_comp_finSigmaFinEquiv {p n : ℕ} (k : Fin n → ℕ)
    (SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    IsPiecewiseConstantCov k (fun r : Fin (∑ i, k i) ↦ SigmaBlock (finSigmaFinEquiv.symm r).1) :=
  ⟨SigmaBlock, fun _ ↦ rfl⟩

/-- A sequence of `p × p` real matrices `SigmaSeq` is Loewner monotone positive semidefinite
(`0 ⪯ Sigma₀ ⪯ ⋯ ⪯ Sigma_{N-1}`). -/
def IsLoewnerMonotoneCov {p N : ℕ} (SigmaSeq : Fin N → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (∀ i, (SigmaSeq i).PosSemidef) ∧ ∀ i j : Fin N, i ≤ j → SigmaSeq i ≤ SigmaSeq j

/-- Definitional unfolding of `IsLoewnerMonotoneCov`. -/
theorem isLoewnerMonotoneCov_def {p N : ℕ} (SigmaSeq : Fin N → Matrix (Fin p) (Fin p) ℝ) :
    IsLoewnerMonotoneCov SigmaSeq =
      ((∀ i, (SigmaSeq i).PosSemidef) ∧ ∀ i j : Fin N, i ≤ j → SigmaSeq i ≤ SigmaSeq j) :=
  (rfl)

/-- Characterization of `IsLoewnerMonotoneCov`. -/
@[simp, grind =]
theorem isLoewnerMonotoneCov_iff {p N : ℕ} (SigmaSeq : Fin N → Matrix (Fin p) (Fin p) ℝ) :
    IsLoewnerMonotoneCov SigmaSeq ↔
      (∀ i, (SigmaSeq i).PosSemidef) ∧ ∀ i j : Fin N, i ≤ j → SigmaSeq i ≤ SigmaSeq j :=
  Iff.rfl

/-- A family of `n` block covariance matrices `SigmaBlock` is Loewner monotone positive
semidefinite (`0 ⪯ SigmaBlock₀ ⪯ ⋯ ⪯ SigmaBlock_{n-1}`). -/
def IsBlockLoewnerMonotone {p n : ℕ} (SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  (∀ i, (SigmaBlock i).PosSemidef) ∧ ∀ i j : Fin n, i ≤ j → SigmaBlock i ≤ SigmaBlock j

/-- Definitional unfolding of `IsBlockLoewnerMonotone`. -/
theorem isBlockLoewnerMonotone_def {p n : ℕ} (SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    IsBlockLoewnerMonotone SigmaBlock =
      ((∀ i, (SigmaBlock i).PosSemidef) ∧ ∀ i j : Fin n, i ≤ j → SigmaBlock i ≤ SigmaBlock j) :=
  (rfl)

/-- Characterization of `IsBlockLoewnerMonotone`. -/
@[simp, grind =]
theorem isBlockLoewnerMonotone_iff {p n : ℕ} (SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    IsBlockLoewnerMonotone SigmaBlock ↔
      (∀ i, (SigmaBlock i).PosSemidef) ∧ ∀ i j : Fin n, i ≤ j → SigmaBlock i ≤ SigmaBlock j :=
  Iff.rfl

private lemma finSigmaFinEquiv_lt_of_fst_lt {n : ℕ} {k : Fin n → ℕ}
    {s₁ s₂ : (i : Fin n) × Fin (k i)} (hlt : s₁.1 < s₂.1) :
    finSigmaFinEquiv s₁ < finSigmaFinEquiv s₂ := by
  rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  have h1 : (∑ m : Fin s₁.1.1, k (Fin.castLE s₁.1.2.le m)) + s₁.2.1 + 1 ≤
      (∑ m : Fin s₁.1.1, k (Fin.castLE s₁.1.2.le m)) + k s₁.1 := by
    omega
  have hstep : (∑ m : Fin s₁.1.1, k (Fin.castLE s₁.1.2.le m)) + k s₁.1 =
      ∑ m : Fin (s₁.1.1 + 1), k (Fin.castLE (by omega : s₁.1.1 + 1 ≤ n) m) := by
    rw [Fin.sum_univ_castSucc]
    (rfl)
  let d : ℕ := s₂.1.1 - (s₁.1.1 + 1)
  have hd : s₁.1.1 + 1 + d = s₂.1.1 := by omega
  have hsplit : ∑ m : Fin s₂.1.1, k (Fin.castLE s₂.1.2.le m) =
      (∑ m : Fin (s₁.1.1 + 1), k (Fin.castLE (by omega : s₁.1.1 + 1 ≤ n) m)) +
        ∑ m : Fin d,
          k (Fin.castLE (by omega : s₁.1.1 + 1 + d ≤ n) (Fin.natAdd (s₁.1.1 + 1) m)) := by
    have hcast := Fin.sum_congr' (fun m : Fin s₂.1.1 ↦ k (Fin.castLE s₂.1.2.le m)) hd
    rw [← hcast, Fin.sum_univ_add]
    (rfl)
  omega

/-- When all block sizes `k i` are strictly positive, a block-constant covariance sequence
`SigmaBlock (finSigmaFinEquiv.symm r).1` is globally Loewner monotone on `Fin (∑ i, k i)` if and
only if `SigmaBlock` is block Loewner monotone on `Fin n`. -/
theorem isLoewnerMonotoneCov_comp_finSigmaFinEquiv_iff {p n : ℕ} (k : Fin n → ℕ)
    (hk : ∀ i, 0 < k i) (SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    IsLoewnerMonotoneCov (fun r : Fin (∑ i, k i) ↦ SigmaBlock (finSigmaFinEquiv.symm r).1) ↔
      IsBlockLoewnerMonotone SigmaBlock := by
  constructor
  · rintro ⟨hpsd, hmono⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa using hpsd (finSigmaFinEquiv ⟨i, ⟨0, hk i⟩⟩)
    · rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hr : finSigmaFinEquiv ⟨i, ⟨0, hk i⟩⟩ < finSigmaFinEquiv ⟨j, ⟨0, hk j⟩⟩ :=
          finSigmaFinEquiv_lt_of_fst_lt hlt
        simpa using hmono _ _ hr.le
  · rintro ⟨hpsd, hmono⟩
    refine ⟨fun r ↦ hpsd _, fun r₁ r₂ hr ↦ ?_⟩
    apply hmono
    by_contra! hlt
    have hr' : r₂ < r₁ := by
      simpa using finSigmaFinEquiv_lt_of_fst_lt (k := k) hlt
    exact hr.not_gt hr'

/-- For any piecewise-constant covariance sequence `SigmaSeq` with strictly positive block sizes
`k i`, global Loewner monotonicity of `SigmaSeq` is equivalent to block Loewner monotonicity of its
block representatives. -/
theorem isLoewnerMonotoneCov_iff_block_of_isPiecewiseConstantCov {p n : ℕ} (k : Fin n → ℕ)
    (hk : ∀ i, 0 < k i) {SigmaSeq : Fin (∑ i, k i) → Matrix (Fin p) (Fin p) ℝ}
    (hconst : IsPiecewiseConstantCov k SigmaSeq) :
    IsLoewnerMonotoneCov SigmaSeq ↔
      IsBlockLoewnerMonotone (fun i ↦ SigmaSeq (finSigmaFinEquiv ⟨i, ⟨0, hk i⟩⟩)) := by
  obtain ⟨SigmaBlock, hblock⟩ := hconst
  have hseq : SigmaSeq = fun r ↦ SigmaBlock (finSigmaFinEquiv.symm r).1 := funext hblock
  have hrep : (fun i ↦ SigmaSeq (finSigmaFinEquiv ⟨i, ⟨0, hk i⟩⟩)) = SigmaBlock := by
    ext i
    simp [hblock]
  rw [hrep, hseq]
  exact isLoewnerMonotoneCov_comp_finSigmaFinEquiv_iff k hk SigmaBlock

end Partition

/-! ### Section 2.2 (continued): Wishart Distribution of Block Residual Sums -/

section WishartResiduals

/-- The block residual Gram sum `∑ j, ξ j * (ξ j)ᵀ` bundled in the symmetric matrix subspace. -/
def blockGramSum {p m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin p)) :
    selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  TauCeti.Probability.wishartGram ξ

/-- Definitional unfolding of `blockGramSum`. -/
theorem blockGramSum_def {p m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin p)) :
    blockGramSum ξ = TauCeti.Probability.wishartGram ξ :=
  (rfl)

/-- Coercion of `blockGramSum ξ` to a `p × p` real matrix as a sum of rank-one outer products. -/
@[simp, grind =]
theorem coe_blockGramSum {p m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin p)) :
    (blockGramSum ξ : Matrix (Fin p) (Fin p) ℝ) =
      ∑ j : Fin m, Matrix.vecMulVec (ξ j).ofLp (ξ j).ofLp :=
  TauCeti.Probability.coe_wishartGram ξ

/-- The underlying matrix of `blockGramSum ξ` is positive semidefinite. -/
theorem posSemidef_coe_blockGramSum {p m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin p)) :
    (blockGramSum ξ : Matrix (Fin p) (Fin p) ℝ).PosSemidef :=
  TauCeti.Probability.posSemidef_coe_wishartGram ξ

/-- Measurability of `blockGramSum`. -/
@[fun_prop]
theorem measurable_blockGramSum {p m : ℕ} : Measurable (blockGramSum (p := p) (m := m)) :=
  TauCeti.Probability.measurable_wishartGram

/-- The empirical sample second-moment matrix `S = m⁻¹ ∑ j, ξ j * (ξ j)ᵀ` of a block of `m`
residual vectors. -/
def blockSampleSecondMoment {p m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  TauCeti.sampleSecondMoment (fun j ↦ (ξ j).ofLp)

/-- Definitional unfolding of `blockSampleSecondMoment`. -/
theorem blockSampleSecondMoment_def {p m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin p)) :
    blockSampleSecondMoment ξ = TauCeti.sampleSecondMoment (fun j ↦ (ξ j).ofLp) :=
  (rfl)

/-- Entrywise evaluation of `blockSampleSecondMoment`. -/
@[simp, grind =]
theorem blockSampleSecondMoment_apply {p m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin p))
    (a b : Fin p) :
    blockSampleSecondMoment ξ a b = TauCeti.finiteMean ℝ fun j ↦ (ξ j).ofLp a * (ξ j).ofLp b := by
  simp [blockSampleSecondMoment_def]

/-- The block sample second-moment matrix `blockSampleSecondMoment ξ` is positive semidefinite. -/
theorem posSemidef_blockSampleSecondMoment {p m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin p)) :
    (blockSampleSecondMoment ξ).PosSemidef :=
  TauCeti.posSemidef_sampleSecondMoment (fun j ↦ (ξ j).ofLp)

/-- For a nonempty block (`0 < m`), the block Gram sum equals `m` times the block sample second
moment: `∑ j, ξ j * (ξ j)ᵀ = m • S`. -/
theorem coe_blockGramSum_eq_nsmul_blockSampleSecondMoment {p m : ℕ}
    (ξ : Fin m → EuclideanSpace ℝ (Fin p)) (hm : 0 < m) :
    (blockGramSum ξ : Matrix (Fin p) (Fin p) ℝ) = m • blockSampleSecondMoment ξ := by
  have hm_ne : m ≠ 0 := hm.ne'
  rw [coe_blockGramSum, blockSampleSecondMoment_def, TauCeti.sampleSecondMoment_def]
  have hsum := TauCeti.sum_eq_card_smul_finiteMean (R := ℝ)
    (fun j : Fin m ↦ Matrix.vecMulVec (ξ j).ofLp (star (ξ j).ofLp))
  simpa [hm_ne, Nat.cast_smul_eq_nsmul] using hsum

/-- For a nonempty block (`0 < m`), `blockSampleSecondMoment ξ` equals `m⁻¹ • blockGramSum ξ`. -/
theorem blockSampleSecondMoment_eq_inv_smul_coe_blockGramSum {p m : ℕ}
    (ξ : Fin m → EuclideanSpace ℝ (Fin p)) (hm : 0 < m) :
    blockSampleSecondMoment ξ = (m : ℝ)⁻¹ • (blockGramSum ξ : Matrix (Fin p) (Fin p) ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [coe_blockGramSum_eq_nsmul_blockSampleSecondMoment ξ hm, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]

/-- **Wishart law of block residual sums**: if `ξ ω 0, ..., ξ ω (k_i - 1)` are `k_i` independent
centred multivariate Gaussian vectors with covariance `Γ + SigmaI` (in particular when
`Γ.PosDef` and `SigmaI.PosSemidef`), then their Gram sum `blockGramSum (ξ ω)` has the
Gaussian-Gram Wishart law `W_p(k_i, Γ + SigmaI)`. -/
theorem hasLaw_blockGramSum_wishartGramMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p k_i : ℕ} {Γ SigmaI : Matrix (Fin p) (Fin p) ℝ}
    {ξ : Ω → Fin k_i → EuclideanSpace ℝ (Fin p)}
    (hξ : ∀ j, HasLaw (fun ω ↦ ξ ω j) (multivariateGaussian 0 (Γ + SigmaI)) μ)
    (hindep : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    HasLaw (fun ω ↦ blockGramSum (ξ ω))
      (TauCeti.Probability.wishartGramMeasure k_i (Γ + SigmaI)) μ :=
  TauCeti.Probability.hasLaw_wishartGram_gaussian hξ hindep

/-- **Nonsingular Wishart density law of block residual sums**: when `(p : ℝ) - 1 < k_i` in
addition to `Γ.PosDef` and `SigmaI.PosSemidef`, the block Gram sum `blockGramSum (ξ ω)` has the
nonsingular Wishart law `TauCeti.Probability.nonsingularWishartMeasure k_i (Γ + SigmaI)`. -/
theorem hasLaw_blockGramSum_nonsingularWishartMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p k_i : ℕ} {Γ SigmaI : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (hSigma : SigmaI.PosSemidef) (hk : (p : ℝ) - 1 < k_i)
    {ξ : Ω → Fin k_i → EuclideanSpace ℝ (Fin p)}
    (hξ : ∀ j, HasLaw (fun ω ↦ ξ ω j) (multivariateGaussian 0 (Γ + SigmaI)) μ)
    (hindep : iIndepFun (fun j ω ↦ ξ ω j) μ) :
    HasLaw (fun ω ↦ blockGramSum (ξ ω))
      (TauCeti.Probability.nonsingularWishartMeasure k_i (Γ + SigmaI)) μ := by
  have hQ : (Γ + SigmaI).PosDef := hΓ.add_posSemidef hSigma
  have hk_int : (p : ℤ) - 1 < (k_i : ℤ) := by exact_mod_cast hk
  have hp : p ≤ k_i := by omega
  rw [← TauCeti.Probability.wishartGramMeasure_eq_nonsingularWishartMeasure hQ hp]
  exact hasLaw_blockGramSum_wishartGramMeasure hξ hindep

/-- Within a nonempty block of size `m`, the sum of quadratic forms `∑ j, ξⱼᵀ Q⁻¹ ξⱼ` equals
`m * trace (S * Q⁻¹)` where `S = blockSampleSecondMoment ξ`. -/
theorem sum_dotProduct_mulVec_eq_nsmul_trace_blockSampleSecondMoment {p m : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ)
    (ξ : Fin m → EuclideanSpace ℝ (Fin p)) (hm : 0 < m) :
    ∑ j : Fin m, (ξ j).ofLp ⬝ᵥ Q⁻¹ *ᵥ (ξ j).ofLp =
      (m : ℝ) * (blockSampleSecondMoment ξ * Q⁻¹).trace := by
  have htr := TauCeti.Probability.trace_mul_coe_wishartGram Q⁻¹ ξ
  have hquad : ∀ j : Fin m,
      ⟪ξ j, Q⁻¹.toEuclideanLin (ξ j)⟫ = (ξ j).ofLp ⬝ᵥ Q⁻¹ *ᵥ (ξ j).ofLp := fun j ↦ by
    simp [PiLp.inner_apply, Matrix.toLin'_apply, dotProduct, mul_comm]
  simp_rw [hquad] at htr
  rw [← htr, ← blockGramSum_def, coe_blockGramSum_eq_nsmul_blockSampleSecondMoment ξ hm,
    Matrix.trace_mul_comm, Matrix.smul_mul, Matrix.trace_smul]
  simp only [nsmul_eq_mul]

/-- Under a piecewise-constant covariance sequence
`SigmaSeq r = SigmaBlock (finSigmaFinEquiv.symm r).1` with positive block sizes `k i`, the
error-aware QML quadratic form decomposes across blocks as
`∑ i, k i * trace (S i * (Γ + SigmaBlock i)⁻¹)`. -/
theorem errorAwareQmlObjective_eq_sum_trace_blockSampleSecondMoment {V Θ : Type*} {n p : ℕ}
    [AddCommGroup V] [Module ℝ V] (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (y : Fin (∑ i, k i) → EuclideanSpace ℝ (Fin p)) (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (approxS : Θ → Fin (∑ i, k i) → V) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (SigmaBlock : Fin n → Matrix (Fin p) (Fin p) ℝ) (θ : Θ) :
    errorAwareQmlObjective y O approxS Γ
        (fun r ↦ SigmaBlock (finSigmaFinEquiv.symm r).1) θ =
      ∑ i : Fin n,
        (k i : ℝ) *
          (blockSampleSecondMoment
            (fun j : Fin (k i) ↦
              y (finSigmaFinEquiv ⟨i, j⟩) - O (approxS θ (finSigmaFinEquiv ⟨i, j⟩))) *
            (Γ + SigmaBlock i)⁻¹).trace := by
  rw [errorAwareQmlObjective_def]
  rw [← Equiv.sum_comp finSigmaFinEquiv
    (fun r : Fin (∑ i, k i) ↦
      (y r - O (approxS θ r)).ofLp ⬝ᵥ
        (Γ + SigmaBlock (finSigmaFinEquiv.symm r).1)⁻¹ *ᵥ (y r - O (approxS θ r)).ofLp)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [finSigmaFinEquiv.symm_apply_apply]
  exact sum_dotProduct_mulVec_eq_nsmul_trace_blockSampleSecondMoment (Γ + SigmaBlock i) _ (hk i)

end WishartResiduals

/-! ### Intended-Domain Witnesses -/

section Witnesses

/-- Non-degenerate IVP witness: `x(t; θ) = Real.exp (-θ * t) • x₀` solves the linear decay ODE
`dx/dt = -θ • x`, `x(0; θ) = x₀` in any real normed space `V`, restricts to `IsIvpSolutionOn T`,
and admits an observation grid and ML minimizer when observations match a true parameter `θ₀`. -/
theorem ivp_exponentialDecay_witness {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x₀ : V) (T : ℝ) :
    IsIvpSolution (fun (x : V) (θ : ℝ) ↦ (-θ) • x) x₀
      (fun (t : ℝ) (θ : ℝ) ↦ Real.exp (-θ * t) • x₀) ∧
    IsIvpSolutionOn T (fun (x : V) (θ : ℝ) ↦ (-θ) • x) x₀
      (fun (t : ℝ) (θ : ℝ) ↦ Real.exp (-θ * t) • x₀) ∧
    IsObsTimeGrid (fun i : Fin 2 ↦ (i : ℝ) + 1) := by
  have hsol : IsIvpSolution (fun (x : V) (θ : ℝ) ↦ (-θ) • x) x₀
      (fun (t : ℝ) (θ : ℝ) ↦ Real.exp (-θ * t) • x₀) := by
    rw [isIvpSolution_iff]
    refine ⟨fun θ t ↦ ?_, fun θ ↦ by simp⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ -θ * s) (-θ) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-θ)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-θ * s)) (Real.exp (-θ * t) * (-θ)) t :=
      hlin.exp
    have hsmul := hexp.smul_const x₀
    rwa [mul_comm, mul_smul] at hsmul
  refine ⟨hsol, hsol.isIvpSolutionOn T, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · positivity
  · exact add_lt_add_left (Nat.cast_lt.mpr hij) 1

/-- Non-degenerate ML/QML minimizer witness when noiseless observations match
`O (solutionMap x t θ₀ i)`. -/
theorem isMlEstimate_noiseless_witness {V Θ : Type*} {N p : ℕ} [AddCommGroup V] [Module ℝ V]
    (O : V →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (x : ℝ → Θ → V) (t : Fin N → ℝ)
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) (θ₀ : Θ) :
    IsMlEstimate (fun i ↦ O (solutionMap x t θ₀ i)) O x t Γ θ₀ := by
  rw [isMlEstimate_iff]
  intro θ
  have hzero : mlObjective (fun i ↦ O (solutionMap x t θ₀ i)) O x t Γ θ₀ = 0 := by
    simp [mlObjective_def]
  rw [hzero]
  exact mlObjective_nonneg _ O x t hΓ θ

end Witnesses

end

end Papers.arxiv_2306_04084
