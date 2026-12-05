module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import PaperLib.Optimization.Performative.Sensitivity
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2310_05792.ProbTVBounds

import PaperLib.Optimization.NonsmoothOptimization.SetSmoothness

/-!
# Problem Setup and Standing Assumptions for Two-Timescale Performative DFO

This module formalizes the performative risk objective, stationarity predicate, one-point
zeroth-order gradient estimator, and standing regularity and Markovian mixing assumptions from
Haitong Liu, Qiang Li, and Hoi-To Wai, *Two-timescale Derivative Free Optimization for
Performative Prediction with Markovian Data* (`arXiv:2310.05792v1`).

Parameters lie in the canonical Euclidean space `EuclideanSpace ℝ (Fin d)`, observations take
values in a measurable sample space `(Z : Type*) [MeasurableSpace Z]`, and total variation
distances use the canonical `[0, 1]`-normalized `ProbabilityTheory.probTvDist`.

## Main declarations

* **Performative risk, stationarity & zeroth-order estimator**:
  `Papers.arxiv_2310_05792.decoupledPerfRisk`,
  `Papers.arxiv_2310_05792.perfRisk`,
  `Papers.arxiv_2310_05792.smoothedPerfRisk`,
  `Papers.arxiv_2310_05792.IsEpsStationary`,
  `Papers.arxiv_2310_05792.onePointGradEst`,
  `Papers.arxiv_2310_05792.norm_onePointGradEst_le`.
* **Standing assumptions & controlled Markov kernel**:
  `Papers.arxiv_2310_05792.IsSmoothPerfRisk` (with quadratic descent
  `IsSmoothPerfRisk.perfRisk_sub_le`),
  `Papers.arxiv_2310_05792.HasBoundedLoss` (with Carathéodory constructor
  `HasBoundedLoss.of_continuous`),
  `Papers.arxiv_2310_05792.HasLipschitzDistMap`,
  `Papers.arxiv_2310_05792.HasGeometricMixing`,
  `Papers.arxiv_2310_05792.HasSmoothKernel` (with joint kernel
  `HasSmoothKernel.controlledKernel`),
  `Papers.arxiv_2310_05792.HasLipschitzLoss`,
  `Papers.arxiv_2310_05792.HasWassersteinSensitivity`.

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `introduction.tex`, `\eqref{perf}`: `perfRisk`, `decoupledPerfRisk`.
* `problem_setup.tex`, `\eqref{eq:stationary}`, `\eqref{eq:grd}`, and line 63 (`{\cal L}_\delta`):
  `IsEpsStationary`, `onePointGradEst`, `smoothedPerfRisk`.
* `main_results.tex`, `\label{assu:Lip}` (Assumption 3.1): `IsSmoothPerfRisk`,
  `IsSmoothPerfRisk.perfRisk_sub_le`, `IsSmoothPerfRisk.abs_perfRisk_sub_perfRisk_sub_inner_le`.
* `main_results.tex`, `\label{assu:BoundLoss}` (Assumption 3.2): `HasBoundedLoss`,
  `HasBoundedLoss.of_continuous`, `HasBoundedLoss.integrable`, `HasBoundedLoss.abs_perfRisk_le`.
* `main_results.tex`, `\label{assu:smooth_dist}` (Assumption 3.3): `HasLipschitzDistMap`.
* `main_results.tex`, `\label{assu:FastMixing}` (Assumption 3.4): `HasGeometricMixing`.
* `main_results.tex`, `\label{assu:smooth_kernel}` (Assumption 3.5): `HasSmoothKernel`,
  `HasSmoothKernel.controlledKernel`.
* `appendix.tex`, `\label{assu:lip_ell}` (Assumption E.1): `HasLipschitzLoss`.
* `appendix.tex`, `\label{assu:alternative}` (Assumption F.6): `HasWassersteinSensitivity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization Performative
  ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 1. Performative Risk, Stationarity, and One-Point Gradient Estimator -/

section RiskAndEstimator

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Decoupled performative risk `𝓛(θ₁, θ₂) = ∫ z, ℓ θ₁ z ∂(D θ₂)`, evaluating model `θ₁` against
the data distribution induced by `θ₂`. -/
def decoupledPerfRisk (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, ℓ θ₁ z ∂(D θ₂)

/-- Definitional unfolding of `decoupledPerfRisk`. -/
theorem decoupledPerfRisk_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    decoupledPerfRisk ℓ D θ₁ θ₂ = ∫ z, ℓ θ₁ z ∂(D θ₂) := by rfl

/-- Performative risk `𝓛(θ) = ∫ z, ℓ θ z ∂(D θ)` with decision-dependent data distribution `D θ`.
-/
def perfRisk (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, ℓ θ z ∂(D θ)

/-- Definitional unfolding of `perfRisk`. -/
theorem perfRisk_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (θ : EuclideanSpace ℝ (Fin d)) :
    perfRisk ℓ D θ = ∫ z, ℓ θ z ∂(D θ) := by rfl

/-- Along the diagonal `θ₁ = θ₂ = θ`, `decoupledPerfRisk` coincides with `perfRisk`. -/
@[simp, grind =]
theorem decoupledPerfRisk_self (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (θ : EuclideanSpace ℝ (Fin d)) :
    decoupledPerfRisk ℓ D θ θ = perfRisk ℓ D θ := by rfl

/-- Randomized unit-ball smoothed performative risk
`𝓛_δ(θ) = 𝔼_{w ~ Unif(𝔹^d)} [𝓛(θ + δ • w)]`. -/
def smoothedPerfRisk (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ballSmoothedFun δ (perfRisk ℓ D) θ

/-- Definitional unfolding of `smoothedPerfRisk`. -/
theorem smoothedPerfRisk_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    smoothedPerfRisk ℓ D δ θ = ballSmoothedFun δ (perfRisk ℓ D) θ := by rfl

/-- Point-free unfolding of `smoothedPerfRisk ℓ D δ` as `ballSmoothedFun δ (perfRisk ℓ D)`. -/
theorem smoothedPerfRisk_eq (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ : ℝ) :
    smoothedPerfRisk ℓ D δ = ballSmoothedFun δ (perfRisk ℓ D) :=
  funext (smoothedPerfRisk_def ℓ D δ)

/-- At query radius `δ = 0`, `smoothedPerfRisk` recovers `perfRisk`. -/
@[simp, grind =]
theorem smoothedPerfRisk_zero (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (θ : EuclideanSpace ℝ (Fin d)) :
    smoothedPerfRisk ℓ D 0 θ = perfRisk ℓ D θ := by
  rw [smoothedPerfRisk_def, ballSmoothedFun_zero_radius]

omit [MeasurableSpace Z] in
/-- Approximate `ε`-stationarity predicate `‖∇ f(θ)‖ ^ 2 ≤ ε` on `EuclideanSpace ℝ (Fin d)`. -/
def IsEpsStationary (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖gradient f θ‖ ^ 2 ≤ ε

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `IsEpsStationary`. -/
theorem isEpsStationary_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    IsEpsStationary f ε θ = (‖gradient f θ‖ ^ 2 ≤ ε) := by rfl

omit [MeasurableSpace Z] in
/-- Equivalence characterization of `IsEpsStationary`. -/
@[simp, grind =]
theorem isEpsStationary_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} :
    IsEpsStationary f ε θ ↔ ‖gradient f θ‖ ^ 2 ≤ ε := by rfl

omit [MeasurableSpace Z] in
/-- One-point zeroth-order performative gradient estimator
`g_δ(θ; u, z) = (d / δ) • (ℓ(θ + δ • u; z) • u)`. -/
def onePointGradEst (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : Z) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / δ) • (ℓ (θ + δ • u) z • u)

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `onePointGradEst`. -/
theorem onePointGradEst_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : Z) :
    onePointGradEst ℓ δ θ u z = ((d : ℝ) / δ) • (ℓ (θ + δ • u) z • u) := by rfl

omit [MeasurableSpace Z] in
/-- At radius `δ = 0`, `onePointGradEst` evaluates to `0`. -/
@[simp, grind =]
theorem onePointGradEst_zero_radius (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : Z) :
    onePointGradEst ℓ 0 θ u z = 0 := by simp [onePointGradEst_def]

omit [MeasurableSpace Z] in
/-- Exact Euclidean norm formula for `onePointGradEst`. -/
theorem norm_onePointGradEst_eq (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : Z) :
    ‖onePointGradEst ℓ δ θ u z‖ = |(d : ℝ) / δ| * |ℓ (θ + δ • u) z| * ‖u‖ := by
  rw [onePointGradEst_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]

omit [MeasurableSpace Z] in
/-- Norm bound `‖onePointGradEst ℓ δ θ u z‖ ≤ d * G / δ` for `0 < δ`, unit direction `‖u‖ = 1`,
and bounded loss `|ℓ (θ + δ • u) z| ≤ G`. -/
theorem norm_onePointGradEst_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {δ G : ℝ}
    {θ u : EuclideanSpace ℝ (Fin d)} {z : Z}
    (hδ : 0 < δ) (hu : ‖u‖ = 1) (hℓ : |ℓ (θ + δ • u) z| ≤ G) :
    ‖onePointGradEst ℓ δ θ u z‖ ≤ (d : ℝ) * G / δ := by
  rw [norm_onePointGradEst_eq, hu, mul_one, abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) hδ.le)]
  calc
    (d : ℝ) / δ * |ℓ (θ + δ • u) z| ≤ (d : ℝ) / δ * G :=
      mul_le_mul_of_nonneg_left hℓ (div_nonneg (Nat.cast_nonneg d) hδ.le)
    _ = (d : ℝ) * G / δ := div_mul_eq_mul_div (d : ℝ) δ G

omit [MeasurableSpace Z] in
/-- Specialization of `norm_onePointGradEst_le` to a direction `u` on the unit sphere. -/
theorem norm_onePointGradEst_sphere_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {δ G : ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {z : Z}
    (hδ : 0 < δ) (hℓ : |ℓ (θ + δ • (u : EuclideanSpace ℝ (Fin d))) z| ≤ G) :
    ‖onePointGradEst ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z‖ ≤ (d : ℝ) * G / δ :=
  norm_onePointGradEst_le hδ (norm_eq_of_mem_sphere u) hℓ

/-- Bochner integrability of `z ↦ onePointGradEst ℓ δ θ u z` from integrability of
`ℓ (θ + δ • u)`. -/
theorem integrable_onePointGradEst {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ : Measure Z}
    (δ : ℝ) (θ u : EuclideanSpace ℝ (Fin d)) (hint : Integrable (ℓ (θ + δ • u)) μ) :
    Integrable (fun z ↦ onePointGradEst ℓ δ θ u z) μ := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (((d : ℝ) / δ) • u)
  have hfun : (fun z ↦ onePointGradEst ℓ δ θ u z) = fun z ↦ L (ℓ (θ + δ • u) z) := by
    ext z; simp [L, onePointGradEst_def, smul_comm ((d : ℝ) / δ)]
  rw [hfun]; exact L.integrable_comp hint

end RiskAndEstimator

/-! ### 2. Standing Regularity and Markovian Mixing Assumptions -/

section SmoothPerfRisk

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]
  {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L : ℝ}

/-- Smoothness of the performative risk `perfRisk ℓ D`: `0 < L`, `perfRisk ℓ D` is everywhere
Fréchet differentiable, and its gradient is `L`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
def IsSmoothPerfRisk (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (L : ℝ) : Prop :=
  0 < L ∧ Differentiable ℝ (perfRisk ℓ D) ∧
    ∀ θ θ', ‖gradient (perfRisk ℓ D) θ - gradient (perfRisk ℓ D) θ'‖ ≤ L * ‖θ - θ'‖

/-- Definitional unfolding of `IsSmoothPerfRisk`. -/
theorem isSmoothPerfRisk_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (L : ℝ) :
    IsSmoothPerfRisk ℓ D L =
      (0 < L ∧ Differentiable ℝ (perfRisk ℓ D) ∧
        ∀ θ θ', ‖gradient (perfRisk ℓ D) θ - gradient (perfRisk ℓ D) θ'‖ ≤ L * ‖θ - θ'‖) := by rfl

/-- Equivalence characterization of `IsSmoothPerfRisk`. -/
@[simp, grind =]
theorem isSmoothPerfRisk_iff :
    IsSmoothPerfRisk ℓ D L ↔
      0 < L ∧ Differentiable ℝ (perfRisk ℓ D) ∧
        ∀ θ θ', ‖gradient (perfRisk ℓ D) θ - gradient (perfRisk ℓ D) θ'‖ ≤ L * ‖θ - θ'‖ := by rfl

/-- Positivity of the smoothness modulus `L` under `IsSmoothPerfRisk`. -/
theorem IsSmoothPerfRisk.pos (h : IsSmoothPerfRisk ℓ D L) : 0 < L := h.1
/-- Nonnegativity of `L` under `IsSmoothPerfRisk`. -/
theorem IsSmoothPerfRisk.nonneg (h : IsSmoothPerfRisk ℓ D L) : 0 ≤ L := h.1.le
/-- Differentiability of `perfRisk ℓ D` under `IsSmoothPerfRisk`. -/
theorem IsSmoothPerfRisk.differentiable (h : IsSmoothPerfRisk ℓ D L) :
    Differentiable ℝ (perfRisk ℓ D) := h.2.1
/-- Continuity of `perfRisk ℓ D` under `IsSmoothPerfRisk`. -/
theorem IsSmoothPerfRisk.continuous (h : IsSmoothPerfRisk ℓ D L) :
    Continuous (perfRisk ℓ D) := h.differentiable.continuous

/-- Pointwise gradient Lipschitz bound under `IsSmoothPerfRisk`. -/
theorem IsSmoothPerfRisk.norm_gradient_sub_le (h : IsSmoothPerfRisk ℓ D L)
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (perfRisk ℓ D) θ - gradient (perfRisk ℓ D) θ'‖ ≤ L * ‖θ - θ'‖ := h.2.2 θ θ'

/-- Bundled `LipschitzWith` witness for `gradient (perfRisk ℓ D)` under `IsSmoothPerfRisk`. -/
theorem IsSmoothPerfRisk.lipschitzWith_gradient (h : IsSmoothPerfRisk ℓ D L) :
    LipschitzWith ⟨L, h.nonneg⟩ (gradient (perfRisk ℓ D)) :=
  LipschitzWith.of_dist_le_mul fun θ θ' ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact h.norm_gradient_sub_le θ θ'

/-- Two-sided quadratic Taylor remainder bound for `L`-smooth performative risk:
`|𝓛(θ') - 𝓛(θ) - ⟪∇𝓛(θ), θ' - θ⟫| ≤ (L / 2) * ‖θ' - θ‖ ^ 2`. -/
theorem IsSmoothPerfRisk.abs_perfRisk_sub_perfRisk_sub_inner_le
    (h : IsSmoothPerfRisk ℓ D L) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    |perfRisk ℓ D θ' - perfRisk ℓ D θ - ⟪gradient (perfRisk ℓ D) θ, θ' - θ⟫| ≤
      (L / 2) * ‖θ' - θ‖ ^ 2 := by
  have hrem := norm_sub_fderiv_apply_le_half_mul_sq
    (S := univ) convex_univ (Φ := perfRisk ℓ D) (DΦ := fderiv ℝ (perfRisk ℓ D)) (H := L)
    (fun w _ ↦ hasFDerivWithinAt_univ.mpr (h.differentiable w).hasFDerivAt)
    (fun w₁ _ w₂ _ ↦ by
      rw [← toDual_gradient (𝕜 := ℝ) (f := perfRisk ℓ D) (x := w₁),
        ← toDual_gradient (𝕜 := ℝ) (f := perfRisk ℓ D) (x := w₂), ← map_sub,
        LinearIsometryEquiv.norm_map]
      exact h.norm_gradient_sub_le w₁ w₂)
    (mem_univ θ) (mem_univ θ')
  rwa [← inner_gradient_left, Real.norm_eq_abs] at hrem

/-- Standard quadratic descent inequality for `L`-smooth performative risk:
`𝓛(θ') - 𝓛(θ) - ⟪∇𝓛(θ), θ' - θ⟫ ≤ (L / 2) * ‖θ' - θ‖ ^ 2`. -/
theorem IsSmoothPerfRisk.perfRisk_sub_le
    (h : IsSmoothPerfRisk ℓ D L) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    perfRisk ℓ D θ' - perfRisk ℓ D θ - ⟪gradient (perfRisk ℓ D) θ, θ' - θ⟫ ≤
      (L / 2) * ‖θ' - θ‖ ^ 2 :=
  (le_abs_self _).trans (h.abs_perfRisk_sub_perfRisk_sub_inner_le θ θ')

end SmoothPerfRisk

section BoundedLoss

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]
  {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G : ℝ}

/-- Uniformly bounded jointly measurable loss assumption: `0 < G`, `Function.uncurry ℓ` is
measurable on `EuclideanSpace ℝ (Fin d) × Z`, and `|ℓ θ z| ≤ G` everywhere. -/
def HasBoundedLoss (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (G : ℝ) : Prop :=
  0 < G ∧ Measurable (Function.uncurry ℓ) ∧ ∀ θ z, |ℓ θ z| ≤ G

/-- Definitional unfolding of `HasBoundedLoss`. -/
theorem hasBoundedLoss_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (G : ℝ) :
    HasBoundedLoss ℓ G = (0 < G ∧ Measurable (Function.uncurry ℓ) ∧ ∀ θ z, |ℓ θ z| ≤ G) := by rfl

/-- Equivalence characterization of `HasBoundedLoss`. -/
@[simp, grind =]
theorem hasBoundedLoss_iff :
    HasBoundedLoss ℓ G ↔ 0 < G ∧ Measurable (Function.uncurry ℓ) ∧ ∀ θ z, |ℓ θ z| ≤ G := by rfl

/-- Positivity of `G` under `HasBoundedLoss`. -/
theorem HasBoundedLoss.pos (h : HasBoundedLoss ℓ G) : 0 < G := h.1
/-- Nonnegativity of `G` under `HasBoundedLoss`. -/
theorem HasBoundedLoss.nonneg (h : HasBoundedLoss ℓ G) : 0 ≤ G := h.1.le
/-- Joint measurability of `Function.uncurry ℓ` under `HasBoundedLoss`. -/
theorem HasBoundedLoss.measurable_uncurry (h : HasBoundedLoss ℓ G) :
    Measurable (Function.uncurry ℓ) := h.2.1
/-- Pointwise loss magnitude bound `|ℓ θ z| ≤ G` under `HasBoundedLoss`. -/
theorem HasBoundedLoss.abs_le (h : HasBoundedLoss ℓ G)
    (θ : EuclideanSpace ℝ (Fin d)) (z : Z) : |ℓ θ z| ≤ G := h.2.2 θ z

/-- Carathéodory constructor for `HasBoundedLoss`: continuity in `θ` for each `z` and measurability
in `z` for each `θ` imply joint measurability on `EuclideanSpace ℝ (Fin d) × Z`. -/
theorem HasBoundedLoss.of_continuous (hG : 0 < G) (hcont : ∀ z, Continuous (fun θ ↦ ℓ θ z))
    (hmeas : ∀ θ, Measurable (ℓ θ)) (hbdd : ∀ θ z, |ℓ θ z| ≤ G) : HasBoundedLoss ℓ G :=
  ⟨hG, measurable_uncurry_of_continuous_of_measurable hcont hmeas, hbdd⟩

/-- Measurability of `z ↦ ℓ θ z` for fixed `θ` under `HasBoundedLoss`. -/
theorem HasBoundedLoss.measurable_right (h : HasBoundedLoss ℓ G)
    (θ : EuclideanSpace ℝ (Fin d)) : Measurable (ℓ θ) :=
  h.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Measurability of `θ ↦ ℓ θ z` for fixed `z` under `HasBoundedLoss`. -/
theorem HasBoundedLoss.measurable_left (h : HasBoundedLoss ℓ G) (z : Z) :
    Measurable (fun θ ↦ ℓ θ z) :=
  h.measurable_uncurry.comp (measurable_id.prodMk measurable_const)

/-- Integrability of `ℓ θ` against any finite measure `μ` under `HasBoundedLoss`. -/
theorem HasBoundedLoss.integrable (h : HasBoundedLoss ℓ G) (θ : EuclideanSpace ℝ (Fin d))
    (μ : Measure Z) [IsFiniteMeasure μ] : Integrable (ℓ θ) μ :=
  Integrable.of_bound (h.measurable_right θ).aestronglyMeasurable G
    (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using h.abs_le θ z)

/-- Magnitude bound `|decoupledPerfRisk ℓ D θ₁ θ₂| ≤ G` when `D θ₂` is a probability measure. -/
theorem HasBoundedLoss.abs_decoupledPerfRisk_le (h : HasBoundedLoss ℓ G)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d))
    [IsProbabilityMeasure (D θ₂)] : |decoupledPerfRisk ℓ D θ₁ θ₂| ≤ G := by
  rw [decoupledPerfRisk_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const G)
    (Eventually.of_forall fun z ↦ ?_)).trans_eq (by simp)
  simpa [Real.norm_eq_abs] using h.abs_le θ₁ z

/-- Magnitude bound `|perfRisk ℓ D θ| ≤ G` when `D θ` is a probability measure. -/
theorem HasBoundedLoss.abs_perfRisk_le (h : HasBoundedLoss ℓ G)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (θ : EuclideanSpace ℝ (Fin d))
    [IsProbabilityMeasure (D θ)] : |perfRisk ℓ D θ| ≤ G :=
  h.abs_decoupledPerfRisk_le D θ θ

/-- Magnitude bound `|smoothedPerfRisk ℓ D δ θ| ≤ G` when every `D θ'` is a probability measure. -/
theorem HasBoundedLoss.abs_smoothedPerfRisk_le (h : HasBoundedLoss ℓ G)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) [∀ θ', IsProbabilityMeasure (D θ')]
    (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : |smoothedPerfRisk ℓ D δ θ| ≤ G := by
  have := isProbabilityMeasure_uniformBallMeasure
    (c := (0 : EuclideanSpace ℝ (Fin d))) (r := 1) zero_le_one
  rw [smoothedPerfRisk_def, ballSmoothedFun_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const G)
    (Eventually.of_forall fun u ↦ ?_)).trans_eq (by simp)
  simpa [Real.norm_eq_abs] using h.abs_perfRisk_le D (θ + δ • u)

/-- Total-variation expectation difference bound for `ℓ θ` under `HasBoundedLoss`. -/
theorem HasBoundedLoss.abs_integral_sub_integral_le (h : HasBoundedLoss ℓ G)
    (θ : EuclideanSpace ℝ (Fin d)) (μ ν : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    |∫ z, ℓ θ z ∂μ - ∫ z, ℓ θ z ∂ν| ≤ 2 * G * probTvDist μ ν :=
  abs_integral_sub_integral_le_two_mul_probTvDist_of_forall μ ν (h.measurable_right θ) (h.abs_le θ)

end BoundedLoss

section DistAndMarkovAssumptions

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- `L₁`-Lipschitz continuity of the stationary distribution map `D` in `probTvDist`. -/
def HasLipschitzDistMap (D : EuclideanSpace ℝ (Fin d) → Measure Z) (L₁ : ℝ) : Prop :=
  0 < L₁ ∧ ∀ θ₁ θ₂, probTvDist (D θ₁) (D θ₂) ≤ L₁ * ‖θ₁ - θ₂‖

/-- Definitional unfolding of `HasLipschitzDistMap`. -/
theorem hasLipschitzDistMap_def (D : EuclideanSpace ℝ (Fin d) → Measure Z) (L₁ : ℝ) :
    HasLipschitzDistMap D L₁ =
      (0 < L₁ ∧ ∀ θ₁ θ₂, probTvDist (D θ₁) (D θ₂) ≤ L₁ * ‖θ₁ - θ₂‖) := by rfl

/-- Equivalence characterization of `HasLipschitzDistMap`. -/
@[simp, grind =]
theorem hasLipschitzDistMap_iff {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₁ : ℝ} :
    HasLipschitzDistMap D L₁ ↔
      0 < L₁ ∧ ∀ θ₁ θ₂, probTvDist (D θ₁) (D θ₂) ≤ L₁ * ‖θ₁ - θ₂‖ := by rfl

/-- Positivity of `L₁` under `HasLipschitzDistMap`. -/
theorem HasLipschitzDistMap.pos {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₁ : ℝ}
    (h : HasLipschitzDistMap D L₁) : 0 < L₁ := h.1

/-- Nonnegativity of `L₁` under `HasLipschitzDistMap`. -/
theorem HasLipschitzDistMap.nonneg {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₁ : ℝ}
    (h : HasLipschitzDistMap D L₁) : 0 ≤ L₁ := h.1.le

/-- Pairwise `probTvDist` sensitivity bound under `HasLipschitzDistMap`. -/
theorem HasLipschitzDistMap.probTvDist_le {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₁ : ℝ}
    (h : HasLipschitzDistMap D L₁) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    probTvDist (D θ₁) (D θ₂) ≤ L₁ * ‖θ₁ - θ₂‖ := h.2 θ₁ θ₂

/-- Uniform geometric mixing of the state-dependent Markov kernel family `T` towards its stationary
measures `D`: `0 ≤ ρ < 1`, `0 ≤ M`, `D θ` is `(T θ)`-invariant, and
`probTvDist ((T θ ^ k) z) (D θ) ≤ M * ρ ^ k` for all `θ, k, z`. -/
def HasGeometricMixing (T : EuclideanSpace ℝ (Fin d) → Kernel Z Z)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (ρ M : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ M ∧ (∀ θ, (T θ).Invariant (D θ)) ∧
    ∀ θ (k : ℕ) z, probTvDist ((T θ ^ k) z) (D θ) ≤ M * ρ ^ k

/-- Definitional unfolding of `HasGeometricMixing`. -/
theorem hasGeometricMixing_def (T : EuclideanSpace ℝ (Fin d) → Kernel Z Z)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (ρ M : ℝ) :
    HasGeometricMixing T D ρ M =
      (0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ M ∧ (∀ θ, (T θ).Invariant (D θ)) ∧
        ∀ θ (k : ℕ) z, probTvDist ((T θ ^ k) z) (D θ) ≤ M * ρ ^ k) := by rfl

/-- Equivalence characterization of `HasGeometricMixing`. -/
@[simp, grind =]
theorem hasGeometricMixing_iff {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {ρ M : ℝ} :
    HasGeometricMixing T D ρ M ↔
      0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ M ∧ (∀ θ, (T θ).Invariant (D θ)) ∧
        ∀ θ (k : ℕ) z, probTvDist ((T θ ^ k) z) (D θ) ≤ M * ρ ^ k := by rfl

/-- Nonnegativity of `ρ` under `HasGeometricMixing`. -/
theorem HasGeometricMixing.rho_nonneg {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {ρ M : ℝ} (h : HasGeometricMixing T D ρ M) :
    0 ≤ ρ := h.1

/-- Strict contraction `ρ < 1` under `HasGeometricMixing`. -/
theorem HasGeometricMixing.rho_lt_one {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {ρ M : ℝ} (h : HasGeometricMixing T D ρ M) :
    ρ < 1 := h.2.1

/-- Nonnegativity of `M` under `HasGeometricMixing`. -/
theorem HasGeometricMixing.const_nonneg {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {ρ M : ℝ} (h : HasGeometricMixing T D ρ M) :
    0 ≤ M := h.2.2.1

/-- Stationarity `(T θ).Invariant (D θ)` under `HasGeometricMixing`. -/
theorem HasGeometricMixing.invariant {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {ρ M : ℝ} (h : HasGeometricMixing T D ρ M)
    (θ : EuclideanSpace ℝ (Fin d)) : (T θ).Invariant (D θ) := h.2.2.2.1 θ

/-- `k`-step total-variation mixing bound under `HasGeometricMixing`. -/
theorem HasGeometricMixing.probTvDist_pow_le {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {ρ M : ℝ} (h : HasGeometricMixing T D ρ M)
    (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (z : Z) :
    probTvDist ((T θ ^ k) z) (D θ) ≤ M * ρ ^ k := h.2.2.2.2 θ k z

/-- Smoothness (Lipschitz continuity in `probTvDist`) of the controlled Markov kernel `T θ` with
respect to the model parameter `θ`, uniformly in the state `z : Z`. -/
def HasSmoothKernel (T : EuclideanSpace ℝ (Fin d) → Kernel Z Z) (L₂ : ℝ) : Prop :=
  0 ≤ L₂ ∧ ∀ θ₁ θ₂ z, probTvDist (T θ₁ z) (T θ₂ z) ≤ L₂ * ‖θ₁ - θ₂‖

/-- Definitional unfolding of `HasSmoothKernel`. -/
theorem hasSmoothKernel_def (T : EuclideanSpace ℝ (Fin d) → Kernel Z Z) (L₂ : ℝ) :
    HasSmoothKernel T L₂ =
      (0 ≤ L₂ ∧ ∀ θ₁ θ₂ z, probTvDist (T θ₁ z) (T θ₂ z) ≤ L₂ * ‖θ₁ - θ₂‖) := by rfl

/-- Equivalence characterization of `HasSmoothKernel`. -/
@[simp, grind =]
theorem hasSmoothKernel_iff {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} :
    HasSmoothKernel T L₂ ↔
      0 ≤ L₂ ∧ ∀ θ₁ θ₂ z, probTvDist (T θ₁ z) (T θ₂ z) ≤ L₂ * ‖θ₁ - θ₂‖ := by rfl

/-- Nonnegativity of `L₂` under `HasSmoothKernel`. -/
theorem HasSmoothKernel.nonneg {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (h : HasSmoothKernel T L₂) : 0 ≤ L₂ := h.1

/-- Statewise transition `probTvDist` bound under `HasSmoothKernel`. -/
theorem HasSmoothKernel.probTvDist_le {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (h : HasSmoothKernel T L₂) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (z : Z) :
    probTvDist (T θ₁ z) (T θ₂ z) ≤ L₂ * ‖θ₁ - θ₂‖ := h.2 θ₁ θ₂ z

/-- Jointly measurable controlled Markov kernel `Kernel (EuclideanSpace ℝ (Fin d) × Z) Z` built
from a smooth family of Markov kernels `T` via Carathéodory joint measurability. -/
def HasSmoothKernel.controlledKernel {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ}
    (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)] :
    Kernel (EuclideanSpace ℝ (Fin d) × Z) Z where
  toFun p := T p.1 p.2
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    let K : ℝ≥0 := ⟨L₂, hT.nonneg⟩
    have hcont (z : Z) : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ (T θ z).real A) := by
      refine (LipschitzWith.of_dist_le_mul (K := K) fun θ₁ θ₂ ↦ ?_).continuous
      rw [Real.dist_eq, dist_eq_norm]
      exact (abs_measureReal_sub_le_probTvDist (T θ₁ z) (T θ₂ z) hA).trans
        (hT.probTvDist_le θ₁ θ₂ z)
    have hmeas_real :
        Measurable (Function.uncurry fun (θ : EuclideanSpace ℝ (Fin d)) (z : Z) ↦
          (T θ z).real A) :=
      measurable_uncurry_of_continuous_of_measurable hcont
        fun θ ↦ ((T θ).measurable_coe hA).ennreal_toReal
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ T p.1 p.2 A) =
        fun p ↦ ENNReal.ofReal ((T p.1 p.2).real A) := by
      ext ⟨θ, z⟩
      exact (ofReal_measureReal (μ := T θ z) (s := A)).symm
    rw [heq]
    exact ENNReal.measurable_ofReal.comp hmeas_real

/-- Evaluation of `HasSmoothKernel.controlledKernel` on `(θ, z)`. -/
@[simp, grind =]
theorem HasSmoothKernel.controlledKernel_apply {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z}
    {L₂ : ℝ} (hT : HasSmoothKernel T L₂) [∀ θ, IsMarkovKernel (T θ)]
    (θ : EuclideanSpace ℝ (Fin d)) (z : Z) :
    hT.controlledKernel (θ, z) = T θ z := by rfl

/-- `HasSmoothKernel.controlledKernel` is a Markov kernel when each `T θ` is a Markov kernel. -/
instance HasSmoothKernel.instIsMarkovKernelControlledKernel
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] : IsMarkovKernel hT.controlledKernel :=
  ⟨fun ⟨θ, z⟩ ↦ by rw [controlledKernel_apply]; infer_instance⟩

end DistAndMarkovAssumptions

section NonsmoothAndWassersteinAssumptions

variable {d : ℕ} {Z : Type*}

/-- Parameterwise `L₀`-Lipschitz continuity of the loss `ℓ(·; z)` uniformly over `z : Z`. -/
def HasLipschitzLoss (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (L₀ : ℝ) : Prop :=
  0 < L₀ ∧ ∀ θ₁ θ₂ z, |ℓ θ₁ z - ℓ θ₂ z| ≤ L₀ * ‖θ₁ - θ₂‖

/-- Definitional unfolding of `HasLipschitzLoss`. -/
theorem hasLipschitzLoss_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (L₀ : ℝ) :
    HasLipschitzLoss ℓ L₀ = (0 < L₀ ∧ ∀ θ₁ θ₂ z, |ℓ θ₁ z - ℓ θ₂ z| ≤ L₀ * ‖θ₁ - θ₂‖) := by rfl

/-- Equivalence characterization of `HasLipschitzLoss`. -/
@[simp, grind =]
theorem hasLipschitzLoss_iff {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L₀ : ℝ} :
    HasLipschitzLoss ℓ L₀ ↔ 0 < L₀ ∧ ∀ θ₁ θ₂ z, |ℓ θ₁ z - ℓ θ₂ z| ≤ L₀ * ‖θ₁ - θ₂‖ := by rfl

/-- Positivity of `L₀` under `HasLipschitzLoss`. -/
theorem HasLipschitzLoss.pos {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L₀ : ℝ}
    (h : HasLipschitzLoss ℓ L₀) : 0 < L₀ := h.1

/-- Nonnegativity of `L₀` under `HasLipschitzLoss`. -/
theorem HasLipschitzLoss.nonneg {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L₀ : ℝ}
    (h : HasLipschitzLoss ℓ L₀) : 0 ≤ L₀ := h.1.le

/-- Pointwise loss Lipschitz inequality under `HasLipschitzLoss`. -/
theorem HasLipschitzLoss.abs_sub_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L₀ : ℝ}
    (h : HasLipschitzLoss ℓ L₀) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (z : Z) :
    |ℓ θ₁ z - ℓ θ₂ z| ≤ L₀ * ‖θ₁ - θ₂‖ := h.2 θ₁ θ₂ z

/-- Bundled `LipschitzWith` witness for `θ ↦ ℓ θ z` under `HasLipschitzLoss`. -/
theorem HasLipschitzLoss.lipschitzWith {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L₀ : ℝ}
    (h : HasLipschitzLoss ℓ L₀) (z : Z) :
    LipschitzWith ⟨L₀, h.nonneg⟩ (fun θ ↦ ℓ θ z) := by
  let K : ℝ≥0 := ⟨L₀, h.nonneg⟩
  refine LipschitzWith.of_dist_le_mul (K := K) fun θ₁ θ₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact h.abs_sub_le θ₁ θ₂ z

/-- Continuity of `θ ↦ ℓ θ z` under `HasLipschitzLoss`. -/
theorem HasLipschitzLoss.continuous {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L₀ : ℝ}
    (h : HasLipschitzLoss ℓ L₀) (z : Z) : Continuous (fun θ ↦ ℓ θ z) :=
  (h.lipschitzWith z).continuous

variable [MeasurableSpace Z] [PseudoMetricSpace Z]

/-- Alternative `1`-Wasserstein sensitivity condition: `ℓ θ` is `L₀`-Lipschitz in the sample `z`
uniformly in `θ`, and `D` is `L₁`-sensitive in `TauCeti.wassersteinEDist 1`. -/
def HasWassersteinSensitivity (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (L₀ L₁ : ℝ) : Prop :=
  (0 ≤ L₀ ∧ ∀ θ z z', |ℓ θ z - ℓ θ z'| ≤ L₀ * dist z z') ∧ IsEpsilonSensitive D L₁

/-- Definitional unfolding of `HasWassersteinSensitivity`. -/
theorem hasWassersteinSensitivity_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (L₀ L₁ : ℝ) :
    HasWassersteinSensitivity ℓ D L₀ L₁ =
      ((0 ≤ L₀ ∧ ∀ θ z z', |ℓ θ z - ℓ θ z'| ≤ L₀ * dist z z') ∧ IsEpsilonSensitive D L₁) := by rfl

/-- Equivalence characterization of `HasWassersteinSensitivity`. -/
@[simp, grind =]
theorem hasWassersteinSensitivity_iff {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ L₁ : ℝ} :
    HasWassersteinSensitivity ℓ D L₀ L₁ ↔
      (0 ≤ L₀ ∧ ∀ θ z z', |ℓ θ z - ℓ θ z'| ≤ L₀ * dist z z') ∧ IsEpsilonSensitive D L₁ := by rfl

/-- Nonnegativity of sample Lipschitz constant `L₀` under `HasWassersteinSensitivity`. -/
theorem HasWassersteinSensitivity.loss_lip_nonneg {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ L₁ : ℝ}
    (h : HasWassersteinSensitivity ℓ D L₀ L₁) : 0 ≤ L₀ := h.1.1

/-- Nonnegativity of distribution sensitivity `L₁` under `HasWassersteinSensitivity`. -/
theorem HasWassersteinSensitivity.dist_lip_nonneg {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ L₁ : ℝ}
    (h : HasWassersteinSensitivity ℓ D L₀ L₁) : 0 ≤ L₁ := h.2.nonneg

/-- Samplewise Lipschitz bound under `HasWassersteinSensitivity`. -/
theorem HasWassersteinSensitivity.abs_loss_sub_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ L₁ : ℝ}
    (h : HasWassersteinSensitivity ℓ D L₀ L₁) (θ : EuclideanSpace ℝ (Fin d)) (z z' : Z) :
    |ℓ θ z - ℓ θ z'| ≤ L₀ * dist z z' := h.1.2 θ z z'

/-- Underlying `IsEpsilonSensitive D L₁` witness from `HasWassersteinSensitivity`. -/
theorem HasWassersteinSensitivity.isEpsilonSensitive {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ L₁ : ℝ}
    (h : HasWassersteinSensitivity ℓ D L₀ L₁) : IsEpsilonSensitive D L₁ := h.2

end NonsmoothAndWassersteinAssumptions

end Papers.arxiv_2310_05792
