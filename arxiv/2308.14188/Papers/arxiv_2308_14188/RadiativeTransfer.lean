module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Zhang, Christian Moya, Wing Tat
   Leung, Guang Lin, Hayden Schaeffer, "Bayesian deep operator learning for homogenized to
   fine-scale maps for multiscale PDE", arXiv:2308.14188 (v1), https://arxiv.org/abs/2308.14188.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Steady-State Multiscale Radiative Transfer Equation and Elliptic Diffusion Limit

This module formalizes the steady-state multiscale Radiative Transfer Equation (RTE), its inflow
Dirichlet boundary formulation, the 2D unit-square benchmark geometry, and the Hilbert asymptotic
diffusion limit as `\varepsilon \to 0` under standard Lean axioms.

Under diffusive scaling with parametric high-contrast scattering `\sigma(x, \omega)` and Knudsen
parameter `\varepsilon > 0`, the angular intensity `I(x, s)` on `D \times \mathcal{S}^{n-1}` obeys
`s \cdot \nabla_x I(x, s) = \frac{\sigma(x, \omega)}{\varepsilon}
(\int_{\mathcal{S}^{n-1}} I(x, s')\,ds' - I(x, s))` with Dirichlet data `I = I_{\mathrm{in}}` on
`\Gamma^- = \{(x, s) \in \partial D \times \mathcal{S}^{n-1} : s \cdot \mathbf{n}(x) < 0\}`.
Following Newton, Li, and Stuart (2020) and Li and Newton (2019), `ds'` denotes the normalized
uniform probability measure on `\mathcal{S}^{n-1}`; we also establish the contrast with
unnormalized Hausdorff measure `|\mathcal{S}^1| = 2\pi \neq 1`.

Expanding `I_\varepsilon = I_0 + \varepsilon I_1 + \varepsilon^2 I_2`, we prove the exact Laurent
residual identity, converse uniqueness of the `\varepsilon^{-1}, \varepsilon^0, \varepsilon^1`
cascade, `O(\varepsilon^{-1})` isotropy `I_0(x, s) = u_0(x)`, the `O(\varepsilon^0)` corrector
`I_1 = \bar{I}_1 - \sigma^{-1} s \cdot \nabla_x u_0`, and the `O(\varepsilon^1)` Fredholm
equivalence with the elliptic diffusion PDE
`-\nabla_x \cdot (\frac{1}{n\,\sigma(x, \omega)} \nabla_x u_0(x)) = 0` (`\frac{1}{2\sigma}` for
`n = 2`), together with a closed-form 2D high-contrast channel witness on `D = [0, 1]^2` at
`\varepsilon = 1/1000`.

## Main declarations

* Spherical probability measure & collision operator (`Papers.arxiv_2308_14188`):
  `RTESpace`, `RTESphere`, `RTEField`, `rteSphereProbMeasure`,
  `rteSphereProbMeasure_eq_smul_sphereMeasure`, `isProbabilityMeasure_rteSphereProbMeasure`,
  `integral_rteSphereProbMeasure_inner`, `integral_rteSphereProbMeasure_inner_mul_inner`,
  `rteAngularMean`, `rteCollisionOp`, `integral_rteCollisionOp_eq_zero`, `IsRTEIsotropicAt`,
  `rteCollisionOp_eq_zero_iff`, `integral_rteCollisionOp_mul_self`,
  `integral_rteCollisionOp_mul_self_eq_zero_iff_of_continuous`,
  `unnormalized_sphere_collision_const_ne_zero`, `unnormalized_circle_collision_const_pos`.
* Steady-state multiscale RTE & inflow boundary (`Papers.arxiv_2308_14188`):
  `rteAdvection`, `rteAdvection_eq_inner_gradient`, `rteAdvection_eq_deriv_ray`,
  `rteAdvection_eq_sum_coord`, `rteResidual`, `IsMultiscaleRTESolution`, `rteInflowBoundary`,
  `rteOutflowBoundary`, `HasRTEInflowDirichletBC`, `sphereReflectionMap_mem_rteOutflowBoundary_iff`.
* 2D unit-square benchmark (`Papers.arxiv_2308_14188`):
  `rteBenchmarkEpsilon`, `rteUnitSquare`, `interior_rteUnitSquare`, `frontier_rteUnitSquare`,
  `frontier_rteUnitSquare_eq_union_faces`, `rteSquareOutwardNormal`,
  `mem_rteInflowBoundary_left_iff`, `IsSquareLeftInjectedInflow`, `rteSquareBenchmarkInflow`,
  `isSquareLeftInjectedInflow_benchmark`.
* Hilbert expansion, diffusion limit & 2D witness (`Papers.arxiv_2308_14188`):
  `rteSpatialDiv`, `rteDiffusiveFlux`, `rteDiffusionOp`, `rteDiffusionOp_dim_two_eq`,
  `IsRTEDiffusionSolution`, `rteHilbertAnsatz`, `rteResidual_hilbertAnsatz`,
  `hilbert_cascade_of_residual_bigO_sq`, `hilbert_order_neg_one_iff`, `rteFirstCorrector`,
  `hilbert_order_zero_iff`, `integral_rteAdvection_firstCorrector_eq_diffusionOp`,
  `rteSecondCorrector`, `exists_secondCorrector_iff_diffusionOp_eq_zero`,
  `rteCanonicalHilbertApprox`, `rteResidual_hilbert_of_diffusion_eq_zero`,
  `tendsto_hilbert_diffusion_limit`, `rteFirstOrderDownscale`, `rteEllipticDiscrepancy`,
  `rteChannelScattering`, `rteChannelDiffusionSol`, `rteChannelIntensity`,
  `rte_channel_benchmark_witness`.

## Source correspondence

* `main.tex` (`arXiv:2308.14188v1`), Section 6.4 (lines 448–479):
  * Lines 450–453 (steady-state multiscale RTE & scattering operator): `rteSphereProbMeasure`,
    `rteAngularMean`, `rteCollisionOp`, `rteAdvection`, `IsMultiscaleRTESolution`,
    `unnormalized_circle_collision_const_pos`.
  * Lines 453–457 (`n = 2`, `\mathcal{S}^1`, `\varepsilon = 0.001`, `D = [0, 1]^2`, `\Gamma^-`,
    left-injected inflow): `rteInflowBoundary`, `HasRTEInflowDirichletBC`, `rteBenchmarkEpsilon`,
    `rteUnitSquare`, `rteSquareBenchmarkInflow`, `isSquareLeftInjectedInflow_benchmark`.
  * Line 465 (elliptic diffusion limit as `\varepsilon \to 0` & RTE downscaling correction):
    `rteDiffusionOp`, `IsRTEDiffusionSolution`, `rteResidual_hilbertAnsatz`,
    `hilbert_cascade_of_residual_bigO_sq`, `exists_secondCorrector_iff_diffusionOp_eq_zero`,
    `tendsto_hilbert_diffusion_limit`, `rteFirstOrderDownscale`, `rte_channel_benchmark_witness`.

## Formalization Notes

None. (`ds'` in line 451 denotes the normalized uniform probability measure on `\mathcal{S}^{n-1}`
following Newton, Li, and Stuart 2020 and Li and Newton 2019;
`unnormalized_circle_collision_const_pos` records the unnormalized `2\pi - 1 > 0` contrast.)
-/

public section
noncomputable section

namespace Papers.arxiv_2308_14188

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

/-- Spatial Euclidean coordinate space `\mathbb{R}^n` for the radiative transfer domain. -/
abbrev RTESpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Angular velocity sphere `\mathcal{S}^{n-1} \subseteq \mathbb{R}^n`. -/
abbrev RTESphere (n : ℕ) := KineticTransport.UnitSphere n

/-- Angular phase-space intensity field `I : \mathbb{R}^n \to \mathcal{S}^{n-1} \to \mathbb{R}`. -/
abbrev RTEField (n : ℕ) := RTESpace n → RTESphere n → ℝ

/-! ### 1. Normalized Spherical Probability Measure, Moments, and Isotropic Collision Operator -/

/-- Normalized uniform probability measure on `\mathcal{S}^{n-1}`, matching `ds'`. -/
def rteSphereProbMeasure (n : ℕ) : Measure (RTESphere n) :=
  TauCeti.Probability.uniformSphereMeasure (RTESpace n)

theorem rteSphereProbMeasure_def (n : ℕ) :
    rteSphereProbMeasure n = TauCeti.Probability.uniformSphereMeasure (RTESpace n) := by
  rw [rteSphereProbMeasure]

private theorem isEmpty_unitSphere_zero : IsEmpty (RTESphere 0) :=
  ⟨fun v ↦ by
    have hv := mem_sphere_zero_iff_norm.mp v.2
    rw [Subsingleton.elim v.1 0, norm_zero] at hv; exact zero_ne_one hv⟩

/-- Bridge between `rteSphereProbMeasure` and `KineticTransport.sphereMeasure` scaled by
`|\mathcal{S}^{n-1}|^{-1}`. -/
theorem rteSphereProbMeasure_eq_smul_sphereMeasure (n : ℕ) :
    rteSphereProbMeasure n =
      ENNReal.ofReal (KineticTransport.sphereArea n)⁻¹ • KineticTransport.sphereMeasure n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (RTESphere 0) := isEmpty_unitSphere_zero
    ext s _; rw [Set.eq_empty_of_isEmpty s, measure_empty, measure_empty]
  · rw [rteSphereProbMeasure_def, TauCeti.Probability.uniformSphereMeasure_def,
      ← KineticTransport.sphereMeasure_def,
      ENNReal.ofReal_inv_of_pos (KineticTransport.sphereArea_pos hn),
      KineticTransport.sphereArea_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- For every spatial dimension `1 \le n`, `rteSphereProbMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_rteSphereProbMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (rteSphereProbMeasure n) := by
  have : Nontrivial (RTESpace n) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
      have := congrArg (fun v : RTESpace n ↦ v.ofLp ⟨0, hn⟩) h; norm_num at this⟩⟩
  rw [rteSphereProbMeasure_def]; infer_instance

instance instIsProbabilityMeasureRteSphereProbMeasure {n : ℕ} [NeZero n] :
    IsProbabilityMeasure (rteSphereProbMeasure n) :=
  isProbabilityMeasure_rteSphereProbMeasure (Nat.pos_of_ne_zero (NeZero.ne n))

instance instIsFiniteMeasureRteSphereProbMeasure (n : ℕ) :
    IsFiniteMeasure (rteSphereProbMeasure n) := by rw [rteSphereProbMeasure_def]; infer_instance

private theorem integrable_rteSphere_of_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : RTESphere n → E} (hf : Continuous f) : Integrable f (rteSphereProbMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integration against `rteSphereProbMeasure n` equals integration against `sphereMeasure n`
divided by `sphereArea n`. -/
theorem integral_rteSphereProbMeasure {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : RTESphere n → E) :
    ∫ s, f s ∂rteSphereProbMeasure n =
      (KineticTransport.sphereArea n)⁻¹ • ∫ s, f s ∂KineticTransport.sphereMeasure n := by
  have hnn : 0 ≤ KineticTransport.sphereArea n := by
    rw [KineticTransport.sphereArea_def]; exact ENNReal.toReal_nonneg
  rw [rteSphereProbMeasure_eq_smul_sphereMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hnn)]

theorem integral_rteSphereProbMeasure_const {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    ∫ _, c ∂rteSphereProbMeasure n = c := by
  have := isProbabilityMeasure_rteSphereProbMeasure hn; simp

/-- First isotropic spherical moment: `\int_{\mathcal{S}^{n-1}} \langle s, w\rangle\,ds = 0`. -/
@[simp] theorem integral_rteSphereProbMeasure_inner {n : ℕ} (w : RTESpace n) :
    ∫ s, ⟪(s : RTESpace n), w⟫_ℝ ∂rteSphereProbMeasure n = 0 := by
  rw [integral_rteSphereProbMeasure, KineticTransport.integral_sphere_inner_eq_zero, smul_zero]

/-- Coordinate first moment: `\int_{\mathcal{S}^{n-1}} s_j\,ds = 0`. -/
@[simp] theorem integral_rteSphereProbMeasure_coord {n : ℕ} (j : Fin n) :
    ∫ s : RTESphere n, s.1.ofLp j ∂rteSphereProbMeasure n = 0 := by
  rw [integral_rteSphereProbMeasure, KineticTransport.integral_sphere_coord_eq_zero, smul_zero]

/-- Mixed second isotropic spherical moment:
`\int_{\mathcal{S}^{n-1}} \langle s, u\rangle \langle s, w\rangle\,ds = \langle u, w\rangle / n`. -/
theorem integral_rteSphereProbMeasure_inner_mul_inner {n : ℕ} (u w : RTESpace n) :
    ∫ s, ⟪(s : RTESpace n), u⟫_ℝ * ⟪(s : RTESpace n), w⟫_ℝ ∂rteSphereProbMeasure n =
      ⟪u, w⟫_ℝ / (n : ℝ) := by
  have h := TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure u w
  rw [← rteSphereProbMeasure_def, finrank_euclideanSpace_fin] at h
  exact (integral_congr_ae (ae_of_all _ fun s ↦ by
    rw [real_inner_comm u, real_inner_comm w])).trans h

/-- Coordinate second isotropic moment: `\int_{\mathcal{S}^{n-1}} s_i s_j\,ds = \delta_{ij} / n`. -/
theorem integral_rteSphereProbMeasure_coord_mul_coord {n : ℕ} (i j : Fin n) :
    ∫ s : RTESphere n, s.1.ofLp i * s.1.ofLp j ∂rteSphereProbMeasure n =
      if i = j then (n : ℝ)⁻¹ else 0 := by
  have hinner : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 := by simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  simpa [EuclideanSpace.inner_single_right, hinner, ite_div, one_div] using
    integral_rteSphereProbMeasure_inner_mul_inner
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

/-- Quadratic moment: `\int_{\mathcal{S}^{n-1}} \langle s, w\rangle^2\,ds = \|w\|^2 / n`. -/
theorem integral_rteSphereProbMeasure_inner_sq {n : ℕ} (w : RTESpace n) :
    ∫ s, ⟪(s : RTESpace n), w⟫_ℝ ^ 2 ∂rteSphereProbMeasure n = ‖w‖ ^ 2 / (n : ℝ) := by
  simpa only [sq, real_inner_self_eq_norm_sq] using
    integral_rteSphereProbMeasure_inner_mul_inner w w

/-- Normalized spherical angular average `\bar{I}(x) = \int_{\mathcal{S}^{n-1}} I(x, s')\,ds'`. -/
def rteAngularMean {n : ℕ} (I : RTEField n) (x : RTESpace n) : ℝ :=
  ∫ s', I x s' ∂rteSphereProbMeasure n

theorem rteAngularMean_def {n : ℕ} (I : RTEField n) :
    rteAngularMean I = fun x ↦ ∫ s', I x s' ∂rteSphereProbMeasure n := by ext x; rw [rteAngularMean]

@[simp, grind =] theorem rteAngularMean_apply {n : ℕ} (I : RTEField n) (x : RTESpace n) :
    rteAngularMean I x = ∫ s', I x s' ∂rteSphereProbMeasure n := by rw [rteAngularMean]

theorem rteAngularMean_const {n : ℕ} (hn : 1 ≤ n) (u : RTESpace n → ℝ) (x : RTESpace n) :
    rteAngularMean (fun z _ ↦ u z) x = u x := integral_rteSphereProbMeasure_const hn (u x)

theorem rteAngularMean_zero {n : ℕ} (x : RTESpace n) :
    rteAngularMean (fun _ _ ↦ (0 : ℝ)) x = 0 := by simp [rteAngularMean]

theorem rteAngularMean_const_mul {n : ℕ} (c : ℝ) (I : RTEField n) (x : RTESpace n) :
    rteAngularMean (fun z s ↦ c * I z s) x = c * rteAngularMean I x := by
  simp_rw [rteAngularMean_apply]; exact integral_const_mul c (I x)

theorem rteAngularMean_add {n : ℕ} {I J : RTEField n} {x : RTESpace n}
    (hI : Integrable (I x) (rteSphereProbMeasure n))
    (hJ : Integrable (J x) (rteSphereProbMeasure n)) :
    rteAngularMean (fun z s ↦ I z s + J z s) x = rteAngularMean I x + rteAngularMean J x := by
  simp_rw [rteAngularMean_apply]; exact integral_add hI hJ

/-- Isotropic radiative transfer scattering (collision) operator
`(\mathcal{L} I)(x, s) = \int_{\mathcal{S}^{n-1}} I(x, s')\,ds' - I(x, s)`. -/
def rteCollisionOp {n : ℕ} (I : RTEField n) (x : RTESpace n) (s : RTESphere n) : ℝ :=
  rteAngularMean I x - I x s

theorem rteCollisionOp_def {n : ℕ} (I : RTEField n) :
    rteCollisionOp I = fun x s ↦ rteAngularMean I x - I x s := by ext x s; rw [rteCollisionOp]

@[simp, grind =] theorem rteCollisionOp_apply {n : ℕ} (I : RTEField n) (x : RTESpace n)
    (s : RTESphere n) : rteCollisionOp I x s = rteAngularMean I x - I x s := by rw [rteCollisionOp]

/-- Bridge connecting `rteCollisionOp` to `KineticTransport.turnAngleFun` with uniform kernel
`|\mathcal{S}^{n-1}|^{-1}`. -/
theorem rteCollisionOp_eq_turnAngleFun_sub {n : ℕ} (I : RTEField n) (x : RTESpace n)
    (s : RTESphere n) :
    rteCollisionOp I x s =
      KineticTransport.turnAngleFun (fun _ ↦ (KineticTransport.sphereArea n)⁻¹) (I x) s -
        I x s := by
  rw [rteCollisionOp_apply, rteAngularMean_apply, integral_rteSphereProbMeasure, smul_eq_mul,
    KineticTransport.turnAngleFun_apply, integral_const_mul]

theorem rteCollisionOp_isotropic {n : ℕ} (hn : 1 ≤ n) (u : RTESpace n → ℝ)
    (x : RTESpace n) (s : RTESphere n) : rteCollisionOp (fun z _ ↦ u z) x s = 0 := by
  rw [rteCollisionOp_apply, rteAngularMean_const hn, sub_self]

theorem rteCollisionOp_const_mul {n : ℕ} (c : ℝ) (I : RTEField n) (x : RTESpace n)
    (s : RTESphere n) : rteCollisionOp (fun z v ↦ c * I z v) x s = c * rteCollisionOp I x s := by
  rw [rteCollisionOp_apply, rteAngularMean_const_mul, rteCollisionOp_apply]; ring

theorem rteCollisionOp_add {n : ℕ} {I J : RTEField n} {x : RTESpace n}
    (hI : Integrable (I x) (rteSphereProbMeasure n))
    (hJ : Integrable (J x) (rteSphereProbMeasure n)) (s : RTESphere n) :
    rteCollisionOp (fun z v ↦ I z v + J z v) x s =
      rteCollisionOp I x s + rteCollisionOp J x s := by
  rw [rteCollisionOp_apply, rteAngularMean_add hI hJ, rteCollisionOp_apply, rteCollisionOp_apply]
  ring

/-- Conservation of angular mass (`1 \le n`): `\int_{\mathcal{S}^{n-1}} \mathcal{L} I\,ds = 0`. -/
theorem integral_rteCollisionOp_eq_zero {n : ℕ} (hn : 1 ≤ n) {I : RTEField n} {x : RTESpace n}
    (hI : Integrable (I x) (rteSphereProbMeasure n)) :
    ∫ s, rteCollisionOp I x s ∂rteSphereProbMeasure n = 0 := by
  simp_rw [rteCollisionOp_apply]
  rw [integral_sub (integrable_const _) hI, integral_rteSphereProbMeasure_const hn,
    rteAngularMean_apply, sub_self]

/-- Pointwise angular isotropy of `I` at `x`: `I(x, s)` is independent of direction `s`. -/
def IsRTEIsotropicAt {n : ℕ} (I : RTEField n) (x : RTESpace n) : Prop :=
  ∃ ρ : ℝ, ∀ s : RTESphere n, I x s = ρ

theorem isRTEIsotropicAt_def {n : ℕ} (I : RTEField n) (x : RTESpace n) :
    IsRTEIsotropicAt I x = ∃ ρ : ℝ, ∀ s : RTESphere n, I x s = ρ := by rw [IsRTEIsotropicAt]

@[simp, grind =] theorem isRTEIsotropicAt_iff {n : ℕ} {I : RTEField n} {x : RTESpace n} :
    IsRTEIsotropicAt I x ↔ ∃ ρ : ℝ, ∀ s : RTESphere n, I x s = ρ := by rw [IsRTEIsotropicAt]

/-- Kernel characterization of `rteCollisionOp` (`1 \le n`): `(\mathcal{L} I)(x, \cdot) = 0`
everywhere on `\mathcal{S}^{n-1}` if and only if `I(x, \cdot)` is isotropic. -/
theorem rteCollisionOp_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {I : RTEField n} {x : RTESpace n} :
    (∀ s : RTESphere n, rteCollisionOp I x s = 0) ↔ IsRTEIsotropicAt I x := by
  rw [isRTEIsotropicAt_iff]
  refine ⟨fun h ↦ ⟨rteAngularMean I x, fun s ↦ (sub_eq_zero.mp (h s)).symm⟩, ?_⟩
  rintro ⟨ρ, hρ⟩ s
  have hmean : rteAngularMean I x = ρ := by
    rw [rteAngularMean_apply, integral_congr_ae (ae_of_all _ hρ),
      integral_rteSphereProbMeasure_const hn]
  rw [rteCollisionOp_apply, hmean, hρ s, sub_self]

/-- Exact `L^2(\mathcal{S}^{n-1})` dissipativity identity (`1 \le n`):
`\int_{\mathcal{S}^{n-1}} (\mathcal{L} I)(x, s)\,I(x, s)\,ds =
-\int_{\mathcal{S}^{n-1}} (I(x, s) - \bar{I}(x))^2\,ds`. -/
theorem integral_rteCollisionOp_mul_self {n : ℕ} (hn : 1 ≤ n) {I : RTEField n} {x : RTESpace n}
    (hI : MemLp (I x) 2 (rteSphereProbMeasure n)) :
    ∫ s, rteCollisionOp I x s * I x s ∂rteSphereProbMeasure n =
      -∫ s, (I x s - rteAngularMean I x) ^ 2 ∂rteSphereProbMeasure n := by
  have := isProbabilityMeasure_rteSphereProbMeasure hn
  have hI1 : Integrable (I x) (rteSphereProbMeasure n) := hI.integrable one_le_two
  set m := rteAngularMean I x
  have hsq : Integrable (fun s ↦ (I x s - m) ^ 2) (rteSphereProbMeasure n) :=
    (hI.sub (memLp_const m)).integrable_sq
  have hlin : Integrable (fun s ↦ m * (I x s - m)) (rteSphereProbMeasure n) :=
    (hI1.sub (integrable_const m)).const_mul m
  have hrew : (fun s ↦ rteCollisionOp I x s * I x s) =
      fun s ↦ -((I x s - m) ^ 2 + m * (I x s - m)) := funext fun s ↦ by
    rw [rteCollisionOp_apply]; ring
  have hzero : ∫ s, (I x s - m) ∂rteSphereProbMeasure n = 0 := by
    rw [integral_sub hI1 (integrable_const m), integral_rteSphereProbMeasure_const hn]
    exact sub_self m
  rw [hrew, integral_neg, integral_add hsq hlin, integral_const_mul, hzero, mul_zero, add_zero]

/-- `L^2(\mathcal{S}^{n-1})` nonpositivity (entropy dissipation) of `rteCollisionOp`. -/
theorem integral_rteCollisionOp_mul_self_nonpos {n : ℕ} (hn : 1 ≤ n) {I : RTEField n}
    {x : RTESpace n} (hI : MemLp (I x) 2 (rteSphereProbMeasure n)) :
    ∫ s, rteCollisionOp I x s * I x s ∂rteSphereProbMeasure n ≤ 0 := by
  rw [integral_rteCollisionOp_mul_self hn hI, Left.neg_nonpos_iff]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For continuous angular profiles `I(x, \cdot)` (`1 \le n`), the `L^2` collision dissipation
vanishes if and only if `I(x, \cdot)` is isotropic. -/
theorem integral_rteCollisionOp_mul_self_eq_zero_iff_of_continuous {n : ℕ} (hn : 1 ≤ n)
    {I : RTEField n} {x : RTESpace n} (hcont : Continuous (I x)) :
    ∫ s, rteCollisionOp I x s * I x s ∂rteSphereProbMeasure n = 0 ↔ IsRTEIsotropicAt I x := by
  have hLp : MemLp (I x) 2 (rteSphereProbMeasure n) :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_rteCollisionOp_mul_self hn hLp, neg_eq_zero, isRTEIsotropicAt_iff]
  constructor
  · intro hzero
    have hpos_area : 0 < KineticTransport.sphereArea n := KineticTransport.sphereArea_pos hn
    rw [integral_rteSphereProbMeasure, smul_eq_mul] at hzero
    have hzero_sphere := (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hpos_area.ne')
    have hcont_sq : Continuous fun s ↦ (I x s - rteAngularMean I x) ^ 2 :=
      (hcont.sub continuous_const).pow 2
    refine ⟨rteAngularMean I x, fun s ↦ ?_⟩
    by_contra hne
    have hpos := integral_pos_of_integrable_nonneg_ne_zero (μ := KineticTransport.sphereMeasure n)
      hcont_sq (hcont_sq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.mpr hne))
    linarith
  · rintro ⟨ρ, hρ⟩
    have hmean : rteAngularMean I x = ρ := by
      rw [rteAngularMean_apply, integral_congr_ae (ae_of_all _ hρ),
        integral_rteSphereProbMeasure_const hn]
    have hfun : (fun s ↦ (I x s - rteAngularMean I x) ^ 2) = fun _ ↦ 0 := funext fun s ↦ by
      rw [hmean, hρ s, sub_self, zero_pow two_ne_zero]
    rw [hfun, integral_zero]

/-- Contrast with unnormalized Hausdorff surface measure (`1 \le n`): because
`|\mathcal{S}^{n-1}| \neq 1`, unnormalized `sphereMeasure n` does not annihilate unit constants. -/
theorem unnormalized_sphere_collision_const_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (∫ _ : RTESphere n, (1 : ℝ) ∂KineticTransport.sphereMeasure n) - 1 ≠ 0 := by
  rw [integral_const, smul_eq_mul, mul_one, ← KineticTransport.sphereArea_def]
  exact sub_ne_zero.mpr (KineticTransport.sphereArea_ne_one hn)

/-- Explicit 2D contrast (`n = 2`, `\mathcal{S}^1`):
`\int_{\mathcal{S}^1} 1\,d\mathcal{H}^1 - 1 = 2\pi - 1`. -/
theorem unnormalized_circle_collision_const_eq :
    (∫ _ : RTESphere 2, (1 : ℝ) ∂KineticTransport.sphereMeasure 2) - 1 = 2 * Real.pi - 1 := by
  rw [integral_const, smul_eq_mul, mul_one, ← KineticTransport.sphereArea_def,
    KineticTransport.sphereArea_two]

/-- Strict positivity `2\pi - 1 > 0` of the unnormalized constant residual on `\mathcal{S}^1`. -/
theorem unnormalized_circle_collision_const_pos :
    0 < (∫ _ : RTESphere 2, (1 : ℝ) ∂KineticTransport.sphereMeasure 2) - 1 := by
  rw [unnormalized_circle_collision_const_eq]; linarith [Real.pi_gt_three]

/-! ### 2. Steady-State Multiscale RTE and Inflow Boundary `\Gamma^-` -/

/-- Directional spatial advection operator `(s \cdot \nabla_x I)(x, s) = D_x I(x, s)(s)`. -/
def rteAdvection {n : ℕ} (I : RTEField n) (x : RTESpace n) (s : RTESphere n) : ℝ :=
  fderiv ℝ (fun z ↦ I z s) x s.1

theorem rteAdvection_def {n : ℕ} (I : RTEField n) :
    rteAdvection I = fun x s ↦ fderiv ℝ (fun z ↦ I z s) x s.1 := by ext x s; rw [rteAdvection]

@[simp, grind =] theorem rteAdvection_apply {n : ℕ} (I : RTEField n) (x : RTESpace n)
    (s : RTESphere n) : rteAdvection I x s = fderiv ℝ (fun z ↦ I z s) x s.1 := by rw [rteAdvection]

/-- Riesz representation of `rteAdvection` as `\langle s, \nabla_x I(x, s)\rangle`. -/
theorem rteAdvection_eq_inner_gradient {n : ℕ} (I : RTEField n) (x : RTESpace n) (s : RTESphere n) :
    rteAdvection I x s = ⟪(s : RTESpace n), gradient (fun z ↦ I z s) x⟫_ℝ := by
  simp [rteAdvection_apply]

/-- Characteristic-ray derivative along `t \mapsto x + t s` at `t = 0`. -/
theorem rteAdvection_eq_deriv_ray {n : ℕ} {I : RTEField n} {x : RTESpace n} {s : RTESphere n}
    (hd : DifferentiableAt ℝ (fun z ↦ I z s) x) :
    deriv (fun t : ℝ ↦ I (x + t • s.1) s) 0 = rteAdvection I x s := by
  have hray : HasDerivAt (fun t : ℝ ↦ x + t • s.1) s.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s.1).const_add x
  have hf : HasFDerivAt (fun z ↦ I z s) (fderiv ℝ (fun z ↦ I z s) x) (x + (0 : ℝ) • s.1) := by
    simpa using hd.hasFDerivAt
  exact (hf.comp_hasDerivAt 0 hray).deriv

/-- Coordinate expansion `s \cdot \nabla_x I(x, s) = \sum_i s_i \partial_{x_i} I(x, s)`. -/
theorem rteAdvection_eq_sum_coord {n : ℕ} (I : RTEField n) (x : RTESpace n) (s : RTESphere n) :
    rteAdvection I x s =
      ∑ i : Fin n, s.1.ofLp i * fderiv ℝ (fun z ↦ I z s) x (EuclideanSpace.single i 1) := by
  have hs : ∑ i : Fin n, s.1.ofLp i • EuclideanSpace.single i (1 : ℝ) = s.1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [rteAdvection_apply]; conv_lhs => rw [← hs]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

theorem rteAdvection_const {n : ℕ} (c : RTESphere n → ℝ) (x : RTESpace n)
    (s : RTESphere n) : rteAdvection (fun _ v ↦ c v) x s = 0 := by simp [rteAdvection]

theorem rteAdvection_isotropic {n : ℕ} (u : RTESpace n → ℝ) (x : RTESpace n)
    (s : RTESphere n) : rteAdvection (fun z _ ↦ u z) x s = ⟪(s : RTESpace n), gradient u x⟫_ℝ := by
  simp [rteAdvection_apply]

theorem rteAdvection_const_mul {n : ℕ} (c : ℝ) (I : RTEField n) (x : RTESpace n)
    (s : RTESphere n) : rteAdvection (fun z v ↦ c * I z v) x s = c * rteAdvection I x s := by
  change fderiv ℝ (c • fun z ↦ I z s) x s.1 = c * rteAdvection I x s
  rw [fderiv_const_smul_field]; simp [rteAdvection]

theorem rteAdvection_add {n : ℕ} {I J : RTEField n} {x : RTESpace n} {s : RTESphere n}
    (hI : DifferentiableAt ℝ (fun z ↦ I z s) x) (hJ : DifferentiableAt ℝ (fun z ↦ J z s) x) :
    rteAdvection (fun z v ↦ I z v + J z v) x s = rteAdvection I x s + rteAdvection J x s := by
  change fderiv ℝ ((fun z ↦ I z s) + (fun z ↦ J z s)) x s.1 = _
  rw [fderiv_add hI hJ]; simp [rteAdvection]

/-- Pointwise residual of the steady-state multiscale Radiative Transfer Equation:
`s \cdot \nabla_x I(x, s) - \frac{\sigma(x, \omega)}{\varepsilon} (\mathcal{L} I)(x, s)`. -/
def rteResidual {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω) (ε : ℝ) (I : RTEField n)
    (x : RTESpace n) (s : RTESphere n) : ℝ :=
  rteAdvection I x s - (σ x ω / ε) * rteCollisionOp I x s

theorem rteResidual_def {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω) (ε : ℝ)
    (I : RTEField n) :
    rteResidual σ ω ε I = fun x s ↦ rteAdvection I x s - (σ x ω / ε) * rteCollisionOp I x s := by
  ext x s; rw [rteResidual]

@[simp, grind =] theorem rteResidual_apply {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (ε : ℝ) (I : RTEField n) (x : RTESpace n) (s : RTESphere n) :
    rteResidual σ ω ε I x s = rteAdvection I x s - (σ x ω / ε) * rteCollisionOp I x s := by
  rw [rteResidual]

/-- Classical solution predicate for the steady-state multiscale Radiative Transfer Equation on
`D \subseteq \mathbb{R}^n` with parametric scattering `\sigma(x, \omega)` and scale `\varepsilon`:
angular integrability, spatial differentiability, and exact satisfaction of
`s \cdot \nabla_x I(x, s) = \frac{\sigma(x, \omega)}{\varepsilon}
(\int_{\mathcal{S}^{n-1}} I(x, s')\,ds' - I(x, s))` on `D \times \mathcal{S}^{n-1}`. -/
def IsMultiscaleRTESolution {n : ℕ} {Ω : Type*} (D : Set (RTESpace n))
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (ε : ℝ) (I : RTEField n) : Prop :=
  (∀ x ∈ D, Integrable (I x) (rteSphereProbMeasure n)) ∧
    (∀ x ∈ D, ∀ s : RTESphere n, DifferentiableAt ℝ (fun z ↦ I z s) x) ∧
    (∀ x ∈ D, ∀ s : RTESphere n, rteAdvection I x s = (σ x ω / ε) * rteCollisionOp I x s)

theorem isMultiscaleRTESolution_iff_residual_eq_zero {n : ℕ} {Ω : Type*}
    {D : Set (RTESpace n)} {σ : RTESpace n → Ω → ℝ} {ω : Ω} {ε : ℝ} {I : RTEField n} :
    IsMultiscaleRTESolution D σ ω ε I ↔
      (∀ x ∈ D, Integrable (I x) (rteSphereProbMeasure n)) ∧
        (∀ x ∈ D, ∀ s : RTESphere n, DifferentiableAt ℝ (fun z ↦ I z s) x) ∧
        (∀ x ∈ D, ∀ s : RTESphere n, rteResidual σ ω ε I x s = 0) := by
  simp [IsMultiscaleRTESolution, sub_eq_zero]

/-- Every constant intensity `I(x, s) = c` solves the homogeneous multiscale RTE (`1 \le n`). -/
theorem isMultiscaleRTESolution_const {n : ℕ} {Ω : Type*} (hn : 1 ≤ n)
    (D : Set (RTESpace n)) (σ : RTESpace n → Ω → ℝ) (ω : Ω) (ε c : ℝ) :
    IsMultiscaleRTESolution D σ ω ε (fun _ _ ↦ c) :=
  ⟨fun _ _ ↦ integrable_const c, fun _ _ _ ↦ differentiableAt_const c, fun x _ s ↦ by
    rw [rteAdvection_const, rteCollisionOp_isotropic hn (fun _ ↦ c) x s, mul_zero]⟩

/-- Entrant boundary `\Gamma^- = \{(x, s) \in \partial D \times \mathcal{S}^{n-1} :
s \cdot \mathbf{n}(x) < 0\}`. -/
def rteInflowBoundary {n : ℕ} (D : Set (RTESpace n)) (nOut : RTESpace n → RTESpace n) :
    Set (RTESpace n × RTESphere n) :=
  {p | p.1 ∈ frontier D ∧ ⟪(p.2 : RTESpace n), nOut p.1⟫_ℝ < 0}

theorem rteInflowBoundary_def {n : ℕ} (D : Set (RTESpace n)) (nOut : RTESpace n → RTESpace n) :
    rteInflowBoundary D nOut = {p | p.1 ∈ frontier D ∧ ⟪(p.2 : RTESpace n), nOut p.1⟫_ℝ < 0} := by
  rw [rteInflowBoundary]

@[simp, grind =] theorem mem_rteInflowBoundary_iff {n : ℕ} {D : Set (RTESpace n)}
    {nOut : RTESpace n → RTESpace n} {p : RTESpace n × RTESphere n} :
    p ∈ rteInflowBoundary D nOut ↔ p.1 ∈ frontier D ∧ ⟪(p.2 : RTESpace n), nOut p.1⟫_ℝ < 0 := by
  rw [rteInflowBoundary]; rfl

/-- Emergent boundary `\Gamma^+ = \{(x, s) \in \partial D \times \mathcal{S}^{n-1} :
s \cdot \mathbf{n}(x) > 0\}`. -/
def rteOutflowBoundary {n : ℕ} (D : Set (RTESpace n)) (nOut : RTESpace n → RTESpace n) :
    Set (RTESpace n × RTESphere n) :=
  {p | p.1 ∈ frontier D ∧ 0 < ⟪(p.2 : RTESpace n), nOut p.1⟫_ℝ}

@[simp, grind =] theorem mem_rteOutflowBoundary_iff {n : ℕ} {D : Set (RTESpace n)}
    {nOut : RTESpace n → RTESpace n} {p : RTESpace n × RTESphere n} :
    p ∈ rteOutflowBoundary D nOut ↔ p.1 ∈ frontier D ∧ 0 < ⟪(p.2 : RTESpace n), nOut p.1⟫_ℝ := by
  rw [rteOutflowBoundary]; rfl

/-- Entrant and emergent boundary sets are disjoint. -/
theorem disjoint_rteInflow_rteOutflow {n : ℕ} (D : Set (RTESpace n))
    (nOut : RTESpace n → RTESpace n) :
    Disjoint (rteInflowBoundary D nOut) (rteOutflowBoundary D nOut) :=
  Set.disjoint_left.mpr fun _ hin hout ↦
    lt_asymm (mem_rteInflowBoundary_iff.mp hin).2 (mem_rteOutflowBoundary_iff.mp hout).2

/-- At `x \in \partial D` with `\|nOut x\| = 1`, hyperplane reflection swaps `\Gamma^-` and
`\Gamma^+`. -/
theorem sphereReflectionMap_mem_rteOutflowBoundary_iff {n : ℕ} {D : Set (RTESpace n)}
    {nOut : RTESpace n → RTESpace n} {x : RTESpace n} (hn : ‖nOut x‖ = 1) (s : RTESphere n) :
    (x, KineticTransport.sphereReflectionMap hn s) ∈ rteOutflowBoundary D nOut ↔
      (x, s) ∈ rteInflowBoundary D nOut := by
  simp only [mem_rteOutflowBoundary_iff, mem_rteInflowBoundary_iff,
    KineticTransport.coe_sphereReflectionMap_apply,
    KineticTransport.inner_sphereReflection_self hn s, Left.neg_pos_iff]

/-- Incoming Dirichlet boundary condition `I(x, s) = I_{\mathrm{in}}(x, s)` on `\Gamma^-`. -/
def HasRTEInflowDirichletBC {n : ℕ} (D : Set (RTESpace n)) (nOut : RTESpace n → RTESpace n)
    (I_in I : RTEField n) : Prop :=
  ∀ p ∈ rteInflowBoundary D nOut, I p.1 p.2 = I_in p.1 p.2

theorem hasRTEInflowDirichletBC_def {n : ℕ} (D : Set (RTESpace n)) (nOut : RTESpace n → RTESpace n)
    (I_in I : RTEField n) : HasRTEInflowDirichletBC D nOut I_in I =
      ∀ p ∈ rteInflowBoundary D nOut, I p.1 p.2 = I_in p.1 p.2 := by
  rw [HasRTEInflowDirichletBC]

@[simp, grind =] theorem hasRTEInflowDirichletBC_iff {n : ℕ} {D : Set (RTESpace n)}
    {nOut : RTESpace n → RTESpace n} {I_in I : RTEField n} :
    HasRTEInflowDirichletBC D nOut I_in I ↔
      ∀ x ∈ frontier D, ∀ s : RTESphere n, ⟪(s : RTESpace n), nOut x⟫_ℝ < 0 → I x s = I_in x s := by
  rw [HasRTEInflowDirichletBC]
  exact ⟨fun h x hx s hs ↦ h (x, s) (mem_rteInflowBoundary_iff.mpr ⟨hx, hs⟩),
    fun h p hp ↦ h p.1 (mem_rteInflowBoundary_iff.mp hp).1 p.2 (mem_rteInflowBoundary_iff.mp hp).2⟩

/-! ### 3. 2D Unit-Square Benchmark (`n = 2`, `D = [0, 1]^2`, `\varepsilon = 0.001`) -/

/-- Diffusive-regime benchmark scale parameter `\varepsilon = 0.001 = 1/1000`. -/
def rteBenchmarkEpsilon : ℝ := 1 / 1000

@[simp] theorem rteBenchmarkEpsilon_pos : 0 < rteBenchmarkEpsilon := by
  norm_num [rteBenchmarkEpsilon]

theorem rteBenchmarkEpsilon_ne_zero : rteBenchmarkEpsilon ≠ 0 := rteBenchmarkEpsilon_pos.ne'

/-- 2D benchmark spatial domain `D = [0, 1]^2 \subseteq \mathbb{R}^2`. -/
def rteUnitSquare : Set (RTESpace 2) := {x | x.ofLp 0 ∈ Set.Icc 0 1 ∧ x.ofLp 1 ∈ Set.Icc 0 1}

@[simp, grind =] theorem mem_rteUnitSquare_iff {x : RTESpace 2} :
    x ∈ rteUnitSquare ↔ x.ofLp 0 ∈ Set.Icc 0 1 ∧ x.ofLp 1 ∈ Set.Icc 0 1 := by
  rw [rteUnitSquare]; rfl

private def rtePlaneHomeomorph : RTESpace 2 ≃ₜ ℝ × ℝ where
  toFun x := (x.ofLp 0, x.ofLp 1)
  invFun p := p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  continuous_invFun := (continuous_fst.smul continuous_const).add
    (continuous_snd.smul continuous_const)

private theorem rteUnitSquare_eq_preimage :
    rteUnitSquare = rtePlaneHomeomorph ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := rfl

theorem isClosed_rteUnitSquare : IsClosed rteUnitSquare :=
  (isClosed_Icc.prod isClosed_Icc).preimage rtePlaneHomeomorph.continuous

theorem isCompact_rteUnitSquare : IsCompact rteUnitSquare := by
  have himg : rteUnitSquare =
      rtePlaneHomeomorph.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext x; refine ⟨fun hx ↦ ⟨rtePlaneHomeomorph x, hx, rtePlaneHomeomorph.symm_apply_apply x⟩, ?_⟩
    rintro ⟨p, hp, rfl⟩; simpa [rteUnitSquare_eq_preimage] using hp
  rw [himg]; exact (isCompact_Icc.prod isCompact_Icc).image rtePlaneHomeomorph.symm.continuous

/-- Exact interior `(0, 1)^2` of `rteUnitSquare`. -/
theorem interior_rteUnitSquare :
    interior rteUnitSquare = {x | x.ofLp 0 ∈ Set.Ioo 0 1 ∧ x.ofLp 1 ∈ Set.Ioo 0 1} := by
  rw [rteUnitSquare_eq_preimage, ← rtePlaneHomeomorph.preimage_interior, interior_prod_eq,
    interior_Icc]; rfl

/-- Exact topological boundary `\partial([0, 1]^2)` of `rteUnitSquare`. -/
theorem frontier_rteUnitSquare :
    frontier rteUnitSquare =
      {x ∈ rteUnitSquare | x.ofLp 0 = 0 ∨ x.ofLp 0 = 1 ∨ x.ofLp 1 = 0 ∨ x.ofLp 1 = 1} := by
  rw [frontier, isClosed_rteUnitSquare.closure_eq, interior_rteUnitSquare]; ext x
  simp only [Set.mem_sdiff, mem_rteUnitSquare_iff, Set.mem_Icc, Set.mem_Ioo, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, ?_⟩
  · by_contra hnone; push Not at hnone
    exact h.2 ⟨⟨lt_of_le_of_ne h.1.1.1 hnone.1.symm, lt_of_le_of_ne h.1.1.2 hnone.2.1⟩,
      ⟨lt_of_le_of_ne h.1.2.1 hnone.2.2.1.symm, lt_of_le_of_ne h.1.2.2 hnone.2.2.2⟩⟩
  · rintro ⟨hx, hbd⟩; refine ⟨hx, fun ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩ ↦ ?_⟩
    rcases hbd with h | h | h | h <;> linarith

/-- Left boundary face `\{x \in [0, 1]^2 : x_0 = 0\}`. -/
def rteSquareLeftFace : Set (RTESpace 2) := {x ∈ rteUnitSquare | x.ofLp 0 = 0}
/-- Right boundary face `\{x \in [0, 1]^2 : x_0 = 1\}`. -/
def rteSquareRightFace : Set (RTESpace 2) := {x ∈ rteUnitSquare | x.ofLp 0 = 1}
/-- Bottom boundary face `\{x \in [0, 1]^2 : x_1 = 0\}`. -/
def rteSquareBottomFace : Set (RTESpace 2) := {x ∈ rteUnitSquare | x.ofLp 1 = 0}
/-- Top boundary face `\{x \in [0, 1]^2 : x_1 = 1\}`. -/
def rteSquareTopFace : Set (RTESpace 2) := {x ∈ rteUnitSquare | x.ofLp 1 = 1}

/-- Decomposition of `\partial([0, 1]^2)` into its left, right, bottom, and top faces. -/
theorem frontier_rteUnitSquare_eq_union_faces :
    frontier rteUnitSquare =
      rteSquareLeftFace ∪ rteSquareRightFace ∪ rteSquareBottomFace ∪ rteSquareTopFace := by
  rw [frontier_rteUnitSquare]; ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, rteSquareLeftFace, rteSquareRightFace,
    rteSquareBottomFace, rteSquareTopFace]; tauto

/-- Unit outward normal `(-1, 0)` on the left face `x_0 = 0`. -/
def rteLeftNormal : RTESpace 2 := -EuclideanSpace.single 0 1
/-- Unit outward normal `(1, 0)` on the right face `x_0 = 1`. -/
def rteRightNormal : RTESpace 2 := EuclideanSpace.single 0 1
/-- Unit outward normal `(0, -1)` on the bottom face `x_1 = 0`. -/
def rteBottomNormal : RTESpace 2 := -EuclideanSpace.single 1 1
/-- Unit outward normal `(0, 1)` on the top face `x_1 = 1`. -/
def rteTopNormal : RTESpace 2 := EuclideanSpace.single 1 1

@[simp] theorem norm_rteLeftNormal : ‖rteLeftNormal‖ = 1 := by simp [rteLeftNormal]
@[simp] theorem norm_rteRightNormal : ‖rteRightNormal‖ = 1 := by simp [rteRightNormal]
@[simp] theorem norm_rteBottomNormal : ‖rteBottomNormal‖ = 1 := by simp [rteBottomNormal]
@[simp] theorem norm_rteTopNormal : ‖rteTopNormal‖ = 1 := by simp [rteTopNormal]

/-- Outward normal vector field on `\partial([0, 1]^2)`. -/
def rteSquareOutwardNormal (x : RTESpace 2) : RTESpace 2 :=
  if x.ofLp 0 = 0 then rteLeftNormal else if x.ofLp 0 = 1 then rteRightNormal
  else if x.ofLp 1 = 0 then rteBottomNormal else rteTopNormal

@[simp] theorem rteSquareOutwardNormal_of_left {x : RTESpace 2} (hx : x.ofLp 0 = 0) :
    rteSquareOutwardNormal x = rteLeftNormal := by simp [rteSquareOutwardNormal, hx]

@[simp] theorem rteSquareOutwardNormal_of_right {x : RTESpace 2} (hx : x.ofLp 0 = 1) :
    rteSquareOutwardNormal x = rteRightNormal := by simp [rteSquareOutwardNormal, hx]

theorem rteSquareOutwardNormal_of_bottom {x : RTESpace 2} (hx0 : x.ofLp 0 ∈ Set.Ioo 0 1)
    (hx1 : x.ofLp 1 = 0) : rteSquareOutwardNormal x = rteBottomNormal := by
  simp [rteSquareOutwardNormal, hx0.1.ne', hx0.2.ne, hx1]

theorem rteSquareOutwardNormal_of_top {x : RTESpace 2} (hx0 : x.ofLp 0 ∈ Set.Ioo 0 1)
    (hx1 : x.ofLp 1 = 1) : rteSquareOutwardNormal x = rteTopNormal := by
  simp [rteSquareOutwardNormal, hx0.1.ne', hx0.2.ne, hx1]

@[simp] theorem inner_rteLeftNormal_lt_zero_iff (s : RTESphere 2) :
    ⟪(s : RTESpace 2), rteLeftNormal⟫_ℝ < 0 ↔ 0 < s.1.ofLp 0 := by
  simp [rteLeftNormal, EuclideanSpace.inner_single_right]

@[simp] theorem inner_rteRightNormal_lt_zero_iff (s : RTESphere 2) :
    ⟪(s : RTESpace 2), rteRightNormal⟫_ℝ < 0 ↔ s.1.ofLp 0 < 0 := by
  simp [rteRightNormal, EuclideanSpace.inner_single_right]

@[simp] theorem inner_rteBottomNormal_lt_zero_iff (s : RTESphere 2) :
    ⟪(s : RTESpace 2), rteBottomNormal⟫_ℝ < 0 ↔ 0 < s.1.ofLp 1 := by
  simp [rteBottomNormal, EuclideanSpace.inner_single_right]

@[simp] theorem inner_rteTopNormal_lt_zero_iff (s : RTESphere 2) :
    ⟪(s : RTESpace 2), rteTopNormal⟫_ℝ < 0 ↔ s.1.ofLp 1 < 0 := by
  simp [rteTopNormal, EuclideanSpace.inner_single_right]

/-- Exact characterization of `\Gamma^-` along the left face `x \in \mathrm{rteSquareLeftFace}`. -/
theorem mem_rteInflowBoundary_left_iff {x : RTESpace 2} (hx : x ∈ rteSquareLeftFace)
    (s : RTESphere 2) :
    (x, s) ∈ rteInflowBoundary rteUnitSquare rteSquareOutwardNormal ↔ 0 < s.1.ofLp 0 := by
  have hfr : x ∈ frontier rteUnitSquare := by
    rw [frontier_rteUnitSquare_eq_union_faces]; exact Or.inl (Or.inl (Or.inl hx))
  rw [mem_rteInflowBoundary_iff, rteSquareOutwardNormal_of_left hx.2,
    inner_rteLeftNormal_lt_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfr, h⟩⟩

/-- Specification of the 2D square inflow configuration with zero incoming radiation on the top,
bottom, and right faces and non-zero nonnegative flow injected across the left face. -/
def IsSquareLeftInjectedInflow (I_in : RTEField 2) : Prop :=
  (∀ x ∈ rteSquareTopFace, ∀ s : RTESphere 2, s.1.ofLp 1 < 0 → I_in x s = 0) ∧
    (∀ x ∈ rteSquareBottomFace, ∀ s : RTESphere 2, 0 < s.1.ofLp 1 → I_in x s = 0) ∧
    (∀ x ∈ rteSquareRightFace, ∀ s : RTESphere 2, s.1.ofLp 0 < 0 → I_in x s = 0) ∧
    (∀ x ∈ rteSquareLeftFace, ∀ s : RTESphere 2, 0 < s.1.ofLp 0 → 0 ≤ I_in x s) ∧
    (∃ x ∈ rteSquareLeftFace, ∃ s : RTESphere 2, 0 < s.1.ofLp 0 ∧ 0 < I_in x s)

/-- Canonical benchmark incoming boundary profile on `[0, 1]^2`:
`I_{\mathrm{in}}(x, s) = \sin(\pi x_1)\, s_0` on the entrant left face (`x_0 = 0`, `s_0 > 0`) and
`0` elsewhere, vanishing continuously at `(0, 0)` and `(0, 1)`. -/
def rteSquareBenchmarkInflow (x : RTESpace 2) (s : RTESphere 2) : ℝ :=
  if x.ofLp 0 = 0 ∧ 0 < s.1.ofLp 0 then Real.sin (Real.pi * x.ofLp 1) * s.1.ofLp 0 else 0

/-- `rteSquareBenchmarkInflow` satisfies `IsSquareLeftInjectedInflow`. -/
theorem isSquareLeftInjectedInflow_benchmark :
    IsSquareLeftInjectedInflow rteSquareBenchmarkInflow := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx s _; simp [rteSquareBenchmarkInflow, hx.2]
  · intro x hx s _; simp [rteSquareBenchmarkInflow, hx.2]
  · intro x hx s _; simp [rteSquareBenchmarkInflow, show x.ofLp 0 ≠ 0 by linarith [hx.2]]
  · intro x hx s hs
    simp only [rteSquareBenchmarkInflow, hx.2, hs, and_self, ↓reduceIte]
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hx.1.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le hx.1.2.2)) hs.le
  · let x₀ : RTESpace 2 := (1 / 2 : ℝ) • EuclideanSpace.single 1 1
    let s₀ : RTESphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨x₀, ⟨⟨by simp [x₀], by simp [x₀]; norm_num⟩, by simp [x₀]⟩, s₀, by simp [s₀], ?_⟩
    have hx0 : x₀.ofLp 0 = 0 := by simp [x₀]
    have hx1 : x₀.ofLp 1 = 1 / 2 := by simp [x₀]
    have hs0 : s₀.1.ofLp 0 = 1 := by simp [s₀]
    rw [rteSquareBenchmarkInflow]; split_ifs with h
    · rw [hx1, hs0, mul_one, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      exact zero_lt_one
    · exfalso; exact h ⟨hx0, by linarith⟩

/-! ### 4. Hilbert Asymptotic Expansion and Elliptic Diffusion Limit (`\varepsilon \to 0`) -/

private theorem fderiv_fun_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (x v : E) : fderiv ℝ (fun z ↦ -g z) x v = -fderiv ℝ g x v := by
  have h : (fun z ↦ -g z) = (-1 : ℝ) • g := funext fun _ ↦ by simp
  rw [h, fderiv_const_smul_field]; simp

private theorem gradient_ofLp_eq_fderiv {n : ℕ} (u : RTESpace n → ℝ) (x : RTESpace n)
    (i : Fin n) : (gradient u x).ofLp i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

/-- Spatial divergence `\nabla_x \cdot F(x) = \sum_{i=0}^{n-1} \partial_{x_i} F_i(x)`. -/
def rteSpatialDiv {n : ℕ} (F : RTESpace n → RTESpace n) (x : RTESpace n) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun z ↦ (F z).ofLp i) x (EuclideanSpace.single i 1)

theorem rteSpatialDiv_def {n : ℕ} (F : RTESpace n → RTESpace n) :
    rteSpatialDiv F =
      fun x ↦ ∑ i : Fin n, fderiv ℝ (fun z ↦ (F z).ofLp i) x (EuclideanSpace.single i 1) := by
  ext x; rw [rteSpatialDiv]

@[simp, grind =] theorem rteSpatialDiv_apply {n : ℕ} (F : RTESpace n → RTESpace n)
    (x : RTESpace n) : rteSpatialDiv F x =
      ∑ i : Fin n, fderiv ℝ (fun z ↦ (F z).ofLp i) x (EuclideanSpace.single i 1) := by
  rw [rteSpatialDiv]

theorem rteSpatialDiv_const {n : ℕ} (v : RTESpace n) (x : RTESpace n) :
    rteSpatialDiv (fun _ ↦ v) x = 0 := by simp [rteSpatialDiv]

/-- Macroscopic diffusive flux `-\frac{1}{n\,\sigma(x, \omega)} \nabla_x u_0(x)`. -/
def rteDiffusiveFlux {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) (x : RTESpace n) : RTESpace n :=
  -((n : ℝ) * σ x ω)⁻¹ • gradient u₀ x

theorem rteDiffusiveFlux_def {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) :
    rteDiffusiveFlux σ ω u₀ = fun x ↦ -((n : ℝ) * σ x ω)⁻¹ • gradient u₀ x := by
  ext x; rw [rteDiffusiveFlux]

@[simp, grind =] theorem rteDiffusiveFlux_apply {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ)
    (ω : Ω) (u₀ : RTESpace n → ℝ) (x : RTESpace n) :
    rteDiffusiveFlux σ ω u₀ x = -((n : ℝ) * σ x ω)⁻¹ • gradient u₀ x := by rw [rteDiffusiveFlux]

/-- Elliptic diffusion limit operator
`\mathcal{A}_{\mathrm{diff}} u_0(x) = -\nabla_x \cdot (\frac{1}{n\,\sigma(x, \omega)}
\nabla_x u_0(x))`. -/
def rteDiffusionOp {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) (x : RTESpace n) : ℝ :=
  rteSpatialDiv (rteDiffusiveFlux σ ω u₀) x

theorem rteDiffusionOp_def {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) :
    rteDiffusionOp σ ω u₀ = fun x ↦ rteSpatialDiv (rteDiffusiveFlux σ ω u₀) x := by
  ext x; rw [rteDiffusionOp]

@[simp, grind =] theorem rteDiffusionOp_apply {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ)
    (ω : Ω) (u₀ : RTESpace n → ℝ) (x : RTESpace n) :
    rteDiffusionOp σ ω u₀ x = rteSpatialDiv (rteDiffusiveFlux σ ω u₀) x := by rw [rteDiffusionOp]

/-- Explicit coordinate divergence form of `rteDiffusionOp`. -/
theorem rteDiffusionOp_eq_coord_sum {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) (x : RTESpace n) :
    rteDiffusionOp σ ω u₀ x =
      -∑ i : Fin n,
        fderiv ℝ (fun z ↦ ((n : ℝ) * σ z ω)⁻¹ * fderiv ℝ u₀ z (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := by
  rw [rteDiffusionOp_apply, rteSpatialDiv_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun z ↦ (rteDiffusiveFlux σ ω u₀ z).ofLp i) =
      fun z ↦ -(((n : ℝ) * σ z ω)⁻¹ * fderiv ℝ u₀ z (EuclideanSpace.single i 1)) :=
    funext fun z ↦ by
      rw [rteDiffusiveFlux_apply, PiLp.smul_apply, smul_eq_mul, gradient_ofLp_eq_fderiv, neg_mul]
  rw [hfun, fderiv_fun_neg]

/-- 2D specialization (`n = 2`): `-\nabla_x \cdot (\frac{1}{2\,\sigma(x, \omega)} \nabla_x u_0)`. -/
theorem rteDiffusionOp_dim_two_eq {Ω : Type*} (σ : RTESpace 2 → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace 2 → ℝ) (x : RTESpace 2) :
    rteDiffusionOp σ ω u₀ x =
      -∑ i : Fin 2,
        fderiv ℝ (fun z ↦ (2 * σ z ω)⁻¹ * fderiv ℝ u₀ z (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := by simpa using rteDiffusionOp_eq_coord_sum σ ω u₀ x

/-- Classical solution predicate for `-\nabla_x \cdot (\frac{1}{n\,\sigma} \nabla_x u_0) = 0`. -/
def IsRTEDiffusionSolution {n : ℕ} {Ω : Type*} (D : Set (RTESpace n))
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (u₀ : RTESpace n → ℝ) : Prop :=
  (∀ x ∈ D, DifferentiableAt ℝ u₀ x) ∧
    (∀ x ∈ D, ∀ i : Fin n, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp i) x) ∧
    (∀ x ∈ D, rteDiffusionOp σ ω u₀ x = 0)

/-- Second-order Hilbert ansatz `I_0(x, s) + \varepsilon I_1(x, s) + \varepsilon^2 I_2(x, s)`. -/
def rteHilbertAnsatz {n : ℕ} (I₀ I₁ I₂ : RTEField n) (ε : ℝ) (x : RTESpace n)
    (s : RTESphere n) : ℝ := I₀ x s + ε * I₁ x s + ε ^ 2 * I₂ x s

@[simp, grind =] theorem rteHilbertAnsatz_apply {n : ℕ} (I₀ I₁ I₂ : RTEField n) (ε : ℝ)
    (x : RTESpace n) (s : RTESphere n) :
    rteHilbertAnsatz I₀ I₁ I₂ ε x s = I₀ x s + ε * I₁ x s + ε ^ 2 * I₂ x s := by
  rw [rteHilbertAnsatz]

/-- Exact 4-power Laurent expansion in `\varepsilon` (`\varepsilon^{-1}`, `\varepsilon^0`,
`\varepsilon^1`, `\varepsilon^2`) of the multiscale RTE residual applied to the Hilbert ansatz
`I_0 + \varepsilon I_1 + \varepsilon^2 I_2` for `\varepsilon \neq 0`. -/
theorem rteResidual_hilbertAnsatz {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    {ε : ℝ} (hε : ε ≠ 0) {I₀ I₁ I₂ : RTEField n} {x : RTESpace n} {s : RTESphere n}
    (hI₀_int : Integrable (I₀ x) (rteSphereProbMeasure n))
    (hI₁_int : Integrable (I₁ x) (rteSphereProbMeasure n))
    (hI₂_int : Integrable (I₂ x) (rteSphereProbMeasure n))
    (hI₀_diff : DifferentiableAt ℝ (fun z ↦ I₀ z s) x)
    (hI₁_diff : DifferentiableAt ℝ (fun z ↦ I₁ z s) x)
    (hI₂_diff : DifferentiableAt ℝ (fun z ↦ I₂ z s) x) :
    rteResidual σ ω ε (rteHilbertAnsatz I₀ I₁ I₂ ε) x s =
      ε⁻¹ * (-σ x ω * rteCollisionOp I₀ x s) +
        (rteAdvection I₀ x s - σ x ω * rteCollisionOp I₁ x s) +
        ε * (rteAdvection I₁ x s - σ x ω * rteCollisionOp I₂ x s) +
        ε ^ 2 * rteAdvection I₂ x s := by
  have hadv : rteAdvection (rteHilbertAnsatz I₀ I₁ I₂ ε) x s =
      rteAdvection I₀ x s + ε * rteAdvection I₁ x s + ε ^ 2 * rteAdvection I₂ x s := by
    have h01 := rteAdvection_add (I := I₀) (J := fun z v ↦ ε * I₁ z v)
      hI₀_diff (hI₁_diff.const_mul ε)
    have h012 := rteAdvection_add (I := fun z v ↦ I₀ z v + ε * I₁ z v)
      (J := fun z v ↦ ε ^ 2 * I₂ z v) (hI₀_diff.add (hI₁_diff.const_mul ε))
      (hI₂_diff.const_mul (ε ^ 2))
    change rteAdvection (fun z v ↦ (I₀ z v + ε * I₁ z v) + ε ^ 2 * I₂ z v) x s = _
    rw [h012, h01, rteAdvection_const_mul, rteAdvection_const_mul]
  have hcol : rteCollisionOp (rteHilbertAnsatz I₀ I₁ I₂ ε) x s =
      rteCollisionOp I₀ x s + ε * rteCollisionOp I₁ x s + ε ^ 2 * rteCollisionOp I₂ x s := by
    have h01 := rteCollisionOp_add (I := I₀) (J := fun z v ↦ ε * I₁ z v)
      hI₀_int (hI₁_int.const_mul ε) s
    have h012 := rteCollisionOp_add (I := fun z v ↦ I₀ z v + ε * I₁ z v)
      (J := fun z v ↦ ε ^ 2 * I₂ z v) (hI₀_int.add (hI₁_int.const_mul ε))
      (hI₂_int.const_mul (ε ^ 2)) s
    change rteCollisionOp (fun z v ↦ (I₀ z v + ε * I₁ z v) + ε ^ 2 * I₂ z v) x s = _
    rw [h012, h01, rteCollisionOp_const_mul, rteCollisionOp_const_mul]
  rw [rteResidual_apply, hadv, hcol]; field_simp [hε]; ring

private theorem eq_zero_of_abs_le_mul {a B δ : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (h : ∀ ε ∈ Set.Ioo 0 δ, |a| ≤ ε * B) : a = 0 := by
  by_contra hne
  have habs : 0 < |a| := abs_pos.mpr hne
  let ε : ℝ := min (δ / 2) (|a| / (2 * (B + 1)))
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hε_lt : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hε_bd : ε * (B + 1) ≤ |a| / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  linarith [h ε ⟨hε_pos, hε_lt⟩]

private theorem eq_zero_of_abs_add_mul_le {a B δ : ℝ} {g : ℝ → ℝ} (hδ : 0 < δ)
    (hg : ∀ ε ∈ Set.Ioo 0 (min δ 1), |a + ε * g ε| + ε * |g ε| ≤ ε * B) : a = 0 :=
  eq_zero_of_abs_le_mul (lt_min hδ zero_lt_one) (B := max B 0) (le_max_right _ _) fun ε hε ↦ by
    have htri : |a| ≤ |a + ε * g ε| + ε * |g ε| := by
      have := abs_sub_le a (-(ε * g ε)) 0
      simpa [sub_neg_eq_add, abs_mul, abs_of_pos hε.1] using this
    exact (htri.trans (hg ε hε)).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hε.1.le)

private theorem laurent_coeffs_eq_zero_of_bigO_sq {c_neg c₀ c₁ c₂ C δ : ℝ} (hδ : 0 < δ)
    (hbd : ∀ ε ∈ Set.Ioo 0 δ, |ε⁻¹ * c_neg + c₀ + ε * c₁ + ε ^ 2 * c₂| ≤ C * ε ^ 2) :
    c_neg = 0 ∧ c₀ = 0 ∧ c₁ = 0 := by
  have hsub : ∀ ε ∈ Set.Ioo 0 (min δ 1),
      ε ∈ Set.Ioo 0 δ ∧ ε ≤ 1 ∧ ε ^ 2 ≤ ε ∧ ε ^ 2 ≤ 1 := fun ε hε ↦ by
    have h1 : ε ≤ 1 := hε.2.le.trans (min_le_right _ _)
    have hsq : ε ^ 2 ≤ ε := by simpa [sq] using mul_le_of_le_one_right hε.1.le h1
    exact ⟨⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩, h1, hsq, hsq.trans h1⟩
  have hc_neg : c_neg = 0 := eq_zero_of_abs_add_mul_le hδ
    (g := fun ε ↦ c₀ + ε * c₁ + ε ^ 2 * c₂) (B := |C| + |c₀| + |c₁| + |c₂|) fun ε hε ↦ by
      obtain ⟨hεδ, hε1, _, hsq1⟩ := hsub ε hε
      have hid : c_neg + ε * (c₀ + ε * c₁ + ε ^ 2 * c₂) =
          ε * (ε⁻¹ * c_neg + c₀ + ε * c₁ + ε ^ 2 * c₂) := by field_simp [hε.1.ne']; ring
      have h1 : |c_neg + ε * (c₀ + ε * c₁ + ε ^ 2 * c₂)| ≤ ε * |C| := by
        rw [hid, abs_mul, abs_of_pos hε.1]
        exact (mul_le_mul_of_nonneg_left (hbd ε hεδ) hε.1.le).trans
          (mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)).trans
              (mul_le_of_le_one_right (abs_nonneg C) hsq1)) hε.1.le)
      have h2 : |c₀ + ε * c₁ + ε ^ 2 * c₂| ≤ |c₀| + |c₁| + |c₂| := by
        have ha1 := abs_add_le (c₀ + ε * c₁) (ε ^ 2 * c₂)
        have ha2 := abs_add_le c₀ (ε * c₁)
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hε.1)] at ha1
        rw [abs_mul, abs_of_pos hε.1] at ha2
        linarith [mul_le_of_le_one_left (abs_nonneg c₁) hε1,
          mul_le_of_le_one_left (abs_nonneg c₂) hsq1]
      linarith [mul_le_mul_of_nonneg_left h2 hε.1.le]
  have hc₀ : c₀ = 0 := eq_zero_of_abs_add_mul_le hδ
    (g := fun ε ↦ c₁ + ε * c₂) (B := |C| + |c₁| + |c₂|) fun ε hε ↦ by
      obtain ⟨hεδ, hε1, hsqε, _⟩ := hsub ε hε
      have h0 := hbd ε hεδ
      rw [hc_neg, mul_zero, zero_add,
        show c₀ + ε * c₁ + ε ^ 2 * c₂ = c₀ + ε * (c₁ + ε * c₂) by ring] at h0
      have h1 : |c₀ + ε * (c₁ + ε * c₂)| ≤ ε * |C| :=
        h0.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)).trans
          ((mul_le_mul_of_nonneg_left hsqε (abs_nonneg C)).trans_eq (mul_comm _ _)))
      have h2 : |c₁ + ε * c₂| ≤ |c₁| + |c₂| := by
        have ha := abs_add_le c₁ (ε * c₂)
        rw [abs_mul, abs_of_pos hε.1] at ha
        linarith [mul_le_of_le_one_left (abs_nonneg c₂) hε1]
      linarith [mul_le_mul_of_nonneg_left h2 hε.1.le]
  refine ⟨hc_neg, hc₀, eq_zero_of_abs_add_mul_le hδ
    (g := fun _ ↦ c₂) (B := |C| + |c₂|) fun ε hε ↦ ?_⟩
  obtain ⟨hεδ, _, _, _⟩ := hsub ε hε
  have h0 := hbd ε hεδ
  rw [hc_neg, hc₀, mul_zero, zero_add, zero_add,
    show ε * c₁ + ε ^ 2 * c₂ = ε * (c₁ + ε * c₂) by ring, abs_mul, abs_of_pos hε.1] at h0
  have hle : ε * |c₁ + ε * c₂| ≤ ε * (ε * |C|) :=
    h0.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)).trans_eq (by ring))
  linarith [le_of_mul_le_mul_left hle hε.1]

/-- **Asymptotic uniqueness of the Hilbert cascade**: if the RTE residual of
`I_0 + \varepsilon I_1 + \varepsilon^2 I_2` is `O(\varepsilon^2)` on `(0, \delta)`, then the
`O(\varepsilon^{-1})`, `O(\varepsilon^0)`, and `O(\varepsilon^1)` matching equations all hold. -/
theorem hilbert_cascade_of_residual_bigO_sq {n : ℕ} {Ω : Type*}
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) {I₀ I₁ I₂ : RTEField n} {x : RTESpace n} {s : RTESphere n}
    (hI₀_int : Integrable (I₀ x) (rteSphereProbMeasure n))
    (hI₁_int : Integrable (I₁ x) (rteSphereProbMeasure n))
    (hI₂_int : Integrable (I₂ x) (rteSphereProbMeasure n))
    (hI₀_diff : DifferentiableAt ℝ (fun z ↦ I₀ z s) x)
    (hI₁_diff : DifferentiableAt ℝ (fun z ↦ I₁ z s) x)
    (hI₂_diff : DifferentiableAt ℝ (fun z ↦ I₂ z s) x) {C δ : ℝ} (hδ : 0 < δ)
    (hbd : ∀ ε ∈ Set.Ioo 0 δ,
      |rteResidual σ ω ε (rteHilbertAnsatz I₀ I₁ I₂ ε) x s| ≤ C * ε ^ 2) :
    σ x ω * rteCollisionOp I₀ x s = 0 ∧
      rteAdvection I₀ x s = σ x ω * rteCollisionOp I₁ x s ∧
      rteAdvection I₁ x s = σ x ω * rteCollisionOp I₂ x s := by
  obtain ⟨h_neg, h0, h1⟩ := laurent_coeffs_eq_zero_of_bigO_sq hδ fun ε hε ↦ by
    rw [← rteResidual_hilbertAnsatz σ ω hε.1.ne' hI₀_int hI₁_int hI₂_int
      hI₀_diff hI₁_diff hI₂_diff]
    exact hbd ε hε
  exact ⟨by linarith, sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩

/-- **Order `O(\varepsilon^{-1})` characterization**: when `\sigma(x, \omega) \neq 0` (`1 \le n`),
`\sigma(x, \omega) (\mathcal{L} I_0)(x, s) = 0` for all `s` iff `I_0(x, \cdot)` is isotropic. -/
theorem hilbert_order_neg_one_iff {n : ℕ} {Ω : Type*} (hn : 1 ≤ n)
    {σ : RTESpace n → Ω → ℝ} {ω : Ω} {I₀ : RTEField n} {x : RTESpace n} (hσ : σ x ω ≠ 0) :
    (∀ s : RTESphere n, σ x ω * rteCollisionOp I₀ x s = 0) ↔ IsRTEIsotropicAt I₀ x := by
  simp_rw [mul_eq_zero, hσ, false_or]; exact rteCollisionOp_eq_zero_iff hn

/-- Solvability of the `O(\varepsilon^0)` equation:
`\int_{\mathcal{S}^{n-1}} s \cdot \nabla_x u_0(x)\,ds = 0`. -/
theorem integral_rteAdvection_isotropic_eq_zero {n : ℕ} (u₀ : RTESpace n → ℝ)
    (x : RTESpace n) : ∫ s, rteAdvection (fun z _ ↦ u₀ z) x s ∂rteSphereProbMeasure n = 0 := by
  simp_rw [rteAdvection_isotropic]; exact integral_rteSphereProbMeasure_inner (gradient u₀ x)

/-- Canonical zero-mean first-order Hilbert corrector
`I_1^{(0)}(x, s) = -\sigma(x, \omega)^{-1} \langle s, \nabla_x u_0(x)\rangle`. -/
def rteFirstCorrector {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) (x : RTESpace n) (s : RTESphere n) : ℝ :=
  -(σ x ω)⁻¹ * ⟪(s : RTESpace n), gradient u₀ x⟫_ℝ

theorem rteFirstCorrector_def {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) : rteFirstCorrector σ ω u₀ =
      fun x (s : RTESphere n) ↦ -(σ x ω)⁻¹ * ⟪(s : RTESpace n), gradient u₀ x⟫_ℝ := by
  ext x s; rw [rteFirstCorrector]

@[simp, grind =] theorem rteFirstCorrector_apply {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ)
    (ω : Ω) (u₀ : RTESpace n → ℝ) (x : RTESpace n) (s : RTESphere n) :
    rteFirstCorrector σ ω u₀ x s = -(σ x ω)⁻¹ * ⟪(s : RTESpace n), gradient u₀ x⟫_ℝ := by
  rw [rteFirstCorrector]

private theorem rteFirstCorrector_eq_neg_sum {n : ℕ} {Ω : Type*}
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (u₀ : RTESpace n → ℝ) (z : RTESpace n) (s : RTESphere n) :
    rteFirstCorrector σ ω u₀ z s =
      -∑ j : Fin n, s.1.ofLp j * ((σ z ω)⁻¹ * (gradient u₀ z).ofLp j) := by
  have hs : ∑ j : Fin n, s.1.ofLp j • EuclideanSpace.single j (1 : ℝ) = s.1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hinner : ⟪(s : RTESpace n), gradient u₀ z⟫_ℝ =
      ∑ j : Fin n, s.1.ofLp j * (gradient u₀ z).ofLp j := by
    conv_lhs => rw [← hs]
    rw [sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, inner_gradient_right, RCLike.conj_to_real,
        gradient_ofLp_eq_fderiv]
  rw [rteFirstCorrector_apply, hinner, neg_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem differentiableAt_rteFirstCorrector {n : ℕ} {Ω : Type*}
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (u₀ : RTESpace n → ℝ) {x : RTESpace n}
    (hflux : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x)
    (s : RTESphere n) : DifferentiableAt ℝ (fun z ↦ rteFirstCorrector σ ω u₀ z s) x := by
  rw [funext fun z ↦ rteFirstCorrector_eq_neg_sum σ ω u₀ z s]
  exact (DifferentiableAt.fun_sum fun j _ ↦ (hflux j).const_mul (s.1.ofLp j)).neg

private theorem rteAdvection_rteFirstCorrector_eq {n : ℕ} {Ω : Type*}
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (u₀ : RTESpace n → ℝ) {x : RTESpace n}
    (hflux : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x)
    (s : RTESphere n) :
    rteAdvection (rteFirstCorrector σ ω u₀) x s =
      -∑ i : Fin n, ∑ j : Fin n, (s.1.ofLp i * s.1.ofLp j) *
        fderiv ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x (EuclideanSpace.single i 1) := by
  let W : Fin n → RTESpace n → ℝ := fun j z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j
  rw [rteAdvection_eq_sum_coord, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun z ↦ rteFirstCorrector σ ω u₀ z s) = fun z ↦ -∑ j : Fin n, s.1.ofLp j * W j z :=
    funext fun z ↦ rteFirstCorrector_eq_neg_sum σ ω u₀ z s
  have hfsum : fderiv ℝ (fun z ↦ ∑ j : Fin n, s.1.ofLp j * W j z) x =
      ∑ j : Fin n, fderiv ℝ (fun z ↦ s.1.ofLp j * W j z) x :=
    fderiv_fun_sum fun j _ ↦ (hflux j).const_mul (s.1.ofLp j)
  rw [hfun, fderiv_fun_neg, hfsum, FunLike.coe_sum, Finset.sum_apply, mul_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change s.1.ofLp i * fderiv ℝ (s.1.ofLp j • W j) x (EuclideanSpace.single i 1) = _
  simp only [fderiv_const_smul_field, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]; ring

theorem continuous_rteFirstCorrector {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) (x : RTESpace n) : Continuous (rteFirstCorrector σ ω u₀ x) := by
  rw [rteFirstCorrector_def]
  exact continuous_const.mul (continuous_subtype_val.inner continuous_const)

theorem integrable_rteFirstCorrector {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) (x : RTESpace n) :
    Integrable (rteFirstCorrector σ ω u₀ x) (rteSphereProbMeasure n) :=
  integrable_rteSphere_of_continuous (continuous_rteFirstCorrector σ ω u₀ x)

theorem rteAngularMean_rteFirstCorrector {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ)
    (ω : Ω) (u₀ : RTESpace n → ℝ) (x : RTESpace n) :
    rteAngularMean (rteFirstCorrector σ ω u₀) x = 0 := by
  rw [rteAngularMean_apply]; simp_rw [rteFirstCorrector_apply]
  rw [integral_const_mul, integral_rteSphereProbMeasure_inner, mul_zero]

theorem rteCollisionOp_rteFirstCorrector {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ)
    (ω : Ω) (u₀ : RTESpace n → ℝ) (x : RTESpace n) (s : RTESphere n) :
    rteCollisionOp (rteFirstCorrector σ ω u₀) x s =
      (σ x ω)⁻¹ * ⟪(s : RTESpace n), gradient u₀ x⟫_ℝ := by
  rw [rteCollisionOp_apply, rteAngularMean_rteFirstCorrector, zero_sub, rteFirstCorrector_apply,
    neg_mul, neg_neg]

/-- **Order `O(\varepsilon^0)` characterization**: when `\sigma(x, \omega) \neq 0`,
`s \cdot \nabla_x u_0(x) = \sigma(x, \omega) (\mathcal{L} I_1)(x, s)` holds for all `s` iff
`I_1(x, s) = \bar{I}_1(x) - \sigma(x, \omega)^{-1} \langle s, \nabla_x u_0(x)\rangle`. -/
theorem hilbert_order_zero_iff {n : ℕ} {Ω : Type*} {σ : RTESpace n → Ω → ℝ} {ω : Ω}
    {u₀ : RTESpace n → ℝ} {I₁ : RTEField n} {x : RTESpace n} (hσ : σ x ω ≠ 0) :
    (∀ s : RTESphere n, rteAdvection (fun z _ ↦ u₀ z) x s = σ x ω * rteCollisionOp I₁ x s) ↔
      (∀ s : RTESphere n, I₁ x s = rteAngularMean I₁ x + rteFirstCorrector σ ω u₀ x s) := by
  constructor
  · intro h s; have hs := h s
    rw [rteAdvection_isotropic, rteCollisionOp_apply] at hs
    rw [rteFirstCorrector_apply]; field_simp [hσ] at hs ⊢; linarith
  · intro h s
    rw [rteAdvection_isotropic, rteCollisionOp_apply, h s, rteFirstCorrector_apply]
    field_simp [hσ]; ring

/-- **Key spherical second-moment divergence theorem (`O(\varepsilon^1)` solvability)**:
for differentiable `u_1` and `u_0` with differentiable weighted gradient coordinates,
integrating `s \cdot \nabla_x (u_1 - \sigma^{-1} s \cdot \nabla_x u_0)` over `\mathcal{S}^{n-1}`
recovers `-\nabla_x \cdot (\frac{1}{n\,\sigma(x, \omega)} \nabla_x u_0(x))`. -/
theorem integral_rteAdvection_firstCorrector_eq_diffusionOp {n : ℕ} {Ω : Type*}
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (u₀ u₁ : RTESpace n → ℝ) {x : RTESpace n}
    (hu₁ : DifferentiableAt ℝ u₁ x)
    (hflux : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x) :
    ∫ s, rteAdvection (fun z v ↦ u₁ z + rteFirstCorrector σ ω u₀ z v) x s
        ∂rteSphereProbMeasure n = rteDiffusionOp σ ω u₀ x := by
  let W : Fin n → RTESpace n → ℝ := fun j z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j
  have hadv_pt : ∀ s : RTESphere n,
      rteAdvection (fun z v ↦ u₁ z + rteFirstCorrector σ ω u₀ z v) x s =
        ⟪(s : RTESpace n), gradient u₁ x⟫_ℝ - ∑ i : Fin n, ∑ j : Fin n,
          (s.1.ofLp i * s.1.ofLp j) * fderiv ℝ (W j) x (EuclideanSpace.single i 1) := fun s ↦ by
    rw [rteAdvection_add hu₁ (differentiableAt_rteFirstCorrector σ ω u₀ hflux s),
      rteAdvection_isotropic, rteAdvection_rteFirstCorrector_eq σ ω u₀ hflux s, sub_eq_add_neg]
  have hint_inner : Integrable (fun s : RTESphere n ↦ ⟪(s : RTESpace n), gradient u₁ x⟫_ℝ)
      (rteSphereProbMeasure n) :=
    integrable_rteSphere_of_continuous (continuous_subtype_val.inner continuous_const)
  have hint_ij : ∀ i j : Fin n, Integrable (fun s : RTESphere n ↦
      (s.1.ofLp i * s.1.ofLp j) * fderiv ℝ (W j) x (EuclideanSpace.single i 1))
      (rteSphereProbMeasure n) := fun _ _ ↦ integrable_rteSphere_of_continuous (by fun_prop)
  have hint_sum : Integrable (fun s : RTESphere n ↦ ∑ i : Fin n, ∑ j : Fin n,
      (s.1.ofLp i * s.1.ofLp j) * fderiv ℝ (W j) x (EuclideanSpace.single i 1))
      (rteSphereProbMeasure n) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j
  rw [integral_congr_ae (ae_of_all _ hadv_pt), integral_sub hint_inner hint_sum,
    integral_rteSphereProbMeasure_inner, zero_sub,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  have hrow : ∀ i : Fin n,
      (∫ s : RTESphere n, (∑ j : Fin n, (s.1.ofLp i * s.1.ofLp j) *
        fderiv ℝ (W j) x (EuclideanSpace.single i 1)) ∂rteSphereProbMeasure n) =
        fderiv ℝ (fun z ↦ ((n : ℝ) * σ z ω)⁻¹ *
          fderiv ℝ u₀ z (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
    intro i; rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    have hterm : ∀ j : Fin n,
        (∫ s : RTESphere n, (s.1.ofLp i * s.1.ofLp j) *
          fderiv ℝ (W j) x (EuclideanSpace.single i 1) ∂rteSphereProbMeasure n) =
          if i = j then (n : ℝ)⁻¹ * fderiv ℝ (W j) x (EuclideanSpace.single i 1) else 0 :=
      fun j ↦ by
        rw [integral_mul_const, integral_rteSphereProbMeasure_coord_mul_coord, ite_mul, zero_mul]
    simp_rw [hterm]; rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
    have hW_scale : (fun z ↦ ((n : ℝ) * σ z ω)⁻¹ * fderiv ℝ u₀ z (EuclideanSpace.single i 1)) =
        (n : ℝ)⁻¹ • W i := funext fun z ↦ by
      dsimp only [Pi.smul_apply, W]; rw [smul_eq_mul, gradient_ofLp_eq_fderiv, mul_inv]; ring
    rw [hW_scale]; simp only [fderiv_const_smul_field, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
  simp_rw [hrow]; rw [rteDiffusionOp_eq_coord_sum]

/-- Zero-shift corollary: `\int_{\mathcal{S}^{n-1}} s \cdot \nabla_x I_1^{(0)}\,ds =
\mathcal{A}_{\mathrm{diff}} u_0`. -/
theorem integral_rteAdvection_rteFirstCorrector_eq_diffusionOp {n : ℕ} {Ω : Type*}
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (u₀ : RTESpace n → ℝ) {x : RTESpace n}
    (hflux : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x) :
    ∫ s, rteAdvection (rteFirstCorrector σ ω u₀) x s ∂rteSphereProbMeasure n =
      rteDiffusionOp σ ω u₀ x := by
  simpa [zero_add] using integral_rteAdvection_firstCorrector_eq_diffusionOp σ ω u₀
    (fun _ ↦ 0) (differentiableAt_const 0) hflux

/-- 2D specialization (`n = 2`) on `\mathcal{S}^1`. -/
theorem integral_rteAdvection_firstCorrector_dim_two {Ω : Type*} (σ : RTESpace 2 → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace 2 → ℝ) {x : RTESpace 2}
    (hflux : ∀ j : Fin 2, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x) :
    ∫ s, rteAdvection (rteFirstCorrector σ ω u₀) x s ∂rteSphereProbMeasure 2 =
      -∑ i : Fin 2, fderiv ℝ (fun z ↦ (2 * σ z ω)⁻¹ * fderiv ℝ u₀ z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) := by
  rw [integral_rteAdvection_rteFirstCorrector_eq_diffusionOp σ ω u₀ hflux,
    rteDiffusionOp_dim_two_eq]

/-- Canonical zero-mean second-order corrector `-\sigma^{-1} (s \cdot \nabla_x I_1^{(0)})`. -/
def rteSecondCorrector {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) (x : RTESpace n) (s : RTESphere n) : ℝ :=
  -(σ x ω)⁻¹ * rteAdvection (rteFirstCorrector σ ω u₀) x s

@[simp, grind =] theorem rteSecondCorrector_apply {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ)
    (ω : Ω) (u₀ : RTESpace n → ℝ) (x : RTESpace n) (s : RTESphere n) :
    rteSecondCorrector σ ω u₀ x s = -(σ x ω)⁻¹ * rteAdvection (rteFirstCorrector σ ω u₀) x s := by
  rw [rteSecondCorrector]

private theorem continuous_advection_rteFirstCorrector {n : ℕ} {Ω : Type*}
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (u₀ : RTESpace n → ℝ) {x : RTESpace n}
    (hflux : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x) :
    Continuous (fun s : RTESphere n ↦ rteAdvection (rteFirstCorrector σ ω u₀) x s) := by
  rw [funext (rteAdvection_rteFirstCorrector_eq σ ω u₀ hflux)]; fun_prop

theorem integrable_rteSecondCorrector {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) {x : RTESpace n}
    (hflux : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x) :
    Integrable (rteSecondCorrector σ ω u₀ x) (rteSphereProbMeasure n) := by
  rw [funext fun s ↦ rteSecondCorrector_apply σ ω u₀ x s]
  exact integrable_rteSphere_of_continuous
    (continuous_const.mul (continuous_advection_rteFirstCorrector σ ω u₀ hflux))

/-- Angular mean of `rteSecondCorrector`: `-\sigma^{-1} \mathcal{A}_{\mathrm{diff}} u_0`. -/
theorem rteAngularMean_rteSecondCorrector {n : ℕ} {Ω : Type*}
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (u₀ : RTESpace n → ℝ) {x : RTESpace n}
    (hflux : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x) :
    rteAngularMean (rteSecondCorrector σ ω u₀) x = -(σ x ω)⁻¹ * rteDiffusionOp σ ω u₀ x := by
  rw [rteAngularMean_apply]; simp_rw [rteSecondCorrector_apply]
  rw [integral_const_mul, integral_rteAdvection_rteFirstCorrector_eq_diffusionOp σ ω u₀ hflux]

/-- **Fredholm solvability equivalence at `O(\varepsilon^1)`**: for `1 \le n` and `\sigma \neq 0`,
`s \cdot \nabla_x (u_1 + I_1^{(0)}) = \sigma \mathcal{L} I_2` is solvable iff
`\mathcal{A}_{\mathrm{diff}} u_0(x) = 0`. -/
theorem exists_secondCorrector_iff_diffusionOp_eq_zero {n : ℕ} {Ω : Type*} (hn : 1 ≤ n)
    {σ : RTESpace n → Ω → ℝ} {ω : Ω} {u₀ u₁ : RTESpace n → ℝ} {x : RTESpace n}
    (hσ : σ x ω ≠ 0) (hu₁ : DifferentiableAt ℝ u₁ x)
    (hflux : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x) :
    (∃ I₂x : RTESphere n → ℝ, Integrable I₂x (rteSphereProbMeasure n) ∧
      ∀ s : RTESphere n, rteAdvection (fun z v ↦ u₁ z + rteFirstCorrector σ ω u₀ z v) x s =
        σ x ω * ((∫ s', I₂x s' ∂rteSphereProbMeasure n) - I₂x s)) ↔
      rteDiffusionOp σ ω u₀ x = 0 := by
  constructor
  · rintro ⟨I₂x, hI₂_int, hI₂_eq⟩
    rw [← integral_rteAdvection_firstCorrector_eq_diffusionOp σ ω u₀ u₁ hu₁ hflux,
      integral_congr_ae (ae_of_all _ hI₂_eq), integral_const_mul]
    have hcol0 := integral_rteCollisionOp_eq_zero (I := fun _ s ↦ I₂x s) (x := x) hn hI₂_int
    simp only [rteCollisionOp_apply, rteAngularMean_apply] at hcol0; rw [hcol0, mul_zero]
  · intro hdiff0
    let I₂x : RTESphere n → ℝ := fun s ↦
      -(σ x ω)⁻¹ * rteAdvection (fun z v ↦ u₁ z + rteFirstCorrector σ ω u₀ z v) x s
    have hcont_sum : Continuous (fun s : RTESphere n ↦
        rteAdvection (fun z v ↦ u₁ z + rteFirstCorrector σ ω u₀ z v) x s) := by
      have hrew : (fun s : RTESphere n ↦
          rteAdvection (fun z v ↦ u₁ z + rteFirstCorrector σ ω u₀ z v) x s) =
          fun (s : RTESphere n) ↦ ⟪(s : RTESpace n), gradient u₁ x⟫_ℝ +
            rteAdvection (rteFirstCorrector σ ω u₀) x s := funext fun s ↦ by
        rw [rteAdvection_add hu₁ (differentiableAt_rteFirstCorrector σ ω u₀ hflux s),
          rteAdvection_isotropic]
      rw [hrew]; exact (continuous_subtype_val.inner continuous_const).add
        (continuous_advection_rteFirstCorrector σ ω u₀ hflux)
    refine ⟨I₂x, integrable_rteSphere_of_continuous (continuous_const.mul hcont_sum), fun s ↦ ?_⟩
    have hmean0 : ∫ s', I₂x s' ∂rteSphereProbMeasure n = 0 := by
      dsimp only [I₂x]
      rw [integral_const_mul, integral_rteAdvection_firstCorrector_eq_diffusionOp σ ω u₀ u₁
        hu₁ hflux, hdiff0, mul_zero]
    rw [hmean0, zero_sub]; dsimp only [I₂x]; field_simp [hσ]

/-- Canonical second-order Hilbert approximation `u_0 + \varepsilon I_1^{(0)} +
\varepsilon^2 I_2^{(0)}`. -/
def rteCanonicalHilbertApprox {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) (ε : ℝ) (x : RTESpace n) (s : RTESphere n) : ℝ :=
  rteHilbertAnsatz (fun z _ ↦ u₀ z) (rteFirstCorrector σ ω u₀) (rteSecondCorrector σ ω u₀) ε x s

theorem rteCanonicalHilbertApprox_def {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) (ε : ℝ) : rteCanonicalHilbertApprox σ ω u₀ ε =
      rteHilbertAnsatz (fun z _ ↦ u₀ z) (rteFirstCorrector σ ω u₀)
        (rteSecondCorrector σ ω u₀) ε := by ext x s; rw [rteCanonicalHilbertApprox]

/-- **Quantitative `O(\varepsilon^2)` truncation**: when `I_2` solves the `O(\varepsilon^1)`
corrector equation, `u_0 + \varepsilon I_1^{(0)} + \varepsilon^2 I_2` has exact RTE residual
`\varepsilon^2 (s \cdot \nabla_x I_2)`. -/
theorem rteResidual_hilbert_of_diffusion_eq_zero {n : ℕ} {Ω : Type*} (hn : 1 ≤ n)
    {σ : RTESpace n → Ω → ℝ} {ω : Ω} {ε : ℝ} (hε : ε ≠ 0)
    {u₀ : RTESpace n → ℝ} {I₂ : RTEField n} {x : RTESpace n} (hσ : σ x ω ≠ 0)
    (hu₀_diff : DifferentiableAt ℝ u₀ x)
    (hflux : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x)
    (hI₂_int : Integrable (I₂ x) (rteSphereProbMeasure n))
    (hI₂_eq : ∀ s : RTESphere n,
      rteAdvection (rteFirstCorrector σ ω u₀) x s = σ x ω * rteCollisionOp I₂ x s)
    {s : RTESphere n} (hI₂_diff : DifferentiableAt ℝ (fun z ↦ I₂ z s) x) :
    rteResidual σ ω ε (rteHilbertAnsatz (fun z _ ↦ u₀ z) (rteFirstCorrector σ ω u₀) I₂ ε) x s =
      ε ^ 2 * rteAdvection I₂ x s := by
  rw [rteResidual_hilbertAnsatz σ ω hε (integrable_const (u₀ x))
    (integrable_rteFirstCorrector σ ω u₀ x) hI₂_int hu₀_diff
    (differentiableAt_rteFirstCorrector σ ω u₀ hflux s) hI₂_diff]
  have h1 : rteAdvection (fun z _ ↦ u₀ z) x s -
      σ x ω * rteCollisionOp (rteFirstCorrector σ ω u₀) x s = 0 := by
    rw [rteAdvection_isotropic, rteCollisionOp_rteFirstCorrector]; field_simp [hσ]; ring
  rw [rteCollisionOp_isotropic hn u₀ x s, h1, sub_eq_zero.mpr (hI₂_eq s)]; ring

/-- Angular mean of `u_0 + \varepsilon I_1^{(0)} + \varepsilon^2 I_2` (`1 \le n`). -/
theorem rteAngularMean_hilbert_of_secondCorrector {n : ℕ} {Ω : Type*} (hn : 1 ≤ n)
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (u₀ : RTESpace n → ℝ) {I₂ : RTEField n} (ε : ℝ)
    {x : RTESpace n} (hI₂ : Integrable (I₂ x) (rteSphereProbMeasure n)) :
    rteAngularMean (rteHilbertAnsatz (fun z _ ↦ u₀ z) (rteFirstCorrector σ ω u₀) I₂ ε) x =
      u₀ x + ε ^ 2 * rteAngularMean I₂ x := by
  have h01 := rteAngularMean_add (I := fun z _ ↦ u₀ z)
    (J := fun z s ↦ ε * rteFirstCorrector σ ω u₀ z s)
    (integrable_const (u₀ x)) ((integrable_rteFirstCorrector σ ω u₀ x).const_mul ε)
  have h012 := rteAngularMean_add (I := fun z s ↦ u₀ z + ε * rteFirstCorrector σ ω u₀ z s)
    (J := fun z s ↦ ε ^ 2 * I₂ z s)
    ((integrable_const (u₀ x)).add ((integrable_rteFirstCorrector σ ω u₀ x).const_mul ε))
    (hI₂.const_mul (ε ^ 2))
  change rteAngularMean (fun z s ↦ (u₀ z + ε * rteFirstCorrector σ ω u₀ z s) + ε ^ 2 * I₂ z s) x = _
  rw [h012, h01, rteAngularMean_const hn, rteAngularMean_const_mul,
    rteAngularMean_rteFirstCorrector, rteAngularMean_const_mul, mul_zero, add_zero]

theorem rteAngularMean_canonicalHilbertApprox_of_diffusion_eq_zero {n : ℕ} {Ω : Type*}
    (hn : 1 ≤ n) (σ : RTESpace n → Ω → ℝ) (ω : Ω) (u₀ : RTESpace n → ℝ) (ε : ℝ) {x : RTESpace n}
    (hflux : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ (σ z ω)⁻¹ * (gradient u₀ z).ofLp j) x)
    (hdiff0 : rteDiffusionOp σ ω u₀ x = 0) :
    rteAngularMean (rteCanonicalHilbertApprox σ ω u₀ ε) x = u₀ x := by
  rw [rteCanonicalHilbertApprox_def,
    rteAngularMean_hilbert_of_secondCorrector hn σ ω u₀ ε
      (integrable_rteSecondCorrector σ ω u₀ hflux),
    rteAngularMean_rteSecondCorrector σ ω u₀ hflux, hdiff0, mul_zero, mul_zero, add_zero]

/-- Quantitative `O(\varepsilon)` uniform proximity to `u_0`. -/
theorem abs_hilbert_sub_diffusion_le {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) (I₂ : RTEField n) (ε : ℝ) (x : RTESpace n) (s : RTESphere n) :
    |rteHilbertAnsatz (fun z _ ↦ u₀ z) (rteFirstCorrector σ ω u₀) I₂ ε x s - u₀ x| ≤
      |ε| * (|σ x ω|⁻¹ * ‖gradient u₀ x‖) + ε ^ 2 * |I₂ x s| := by
  rw [rteHilbertAnsatz_apply, add_sub_right_comm, add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]; gcongr
  rw [rteFirstCorrector_apply, abs_mul, abs_neg, abs_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [mem_sphere_zero_iff_norm.mp s.2, one_mul])

/-- Pointwise convergence as `\varepsilon \to 0` of the Hilbert expansion to `u_0(x)`. -/
theorem tendsto_hilbert_diffusion_limit {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω)
    (u₀ : RTESpace n → ℝ) (I₂ : RTEField n) (x : RTESpace n) (s : RTESphere n) :
    Tendsto (fun ε : ℝ ↦ rteHilbertAnsatz (fun z _ ↦ u₀ z) (rteFirstCorrector σ ω u₀) I₂ ε x s)
      (𝓝 0) (𝓝 (u₀ x)) := by
  have hcont : Continuous fun ε : ℝ ↦
      u₀ x + ε * rteFirstCorrector σ ω u₀ x s + ε ^ 2 * I₂ x s := by fun_prop
  simpa only [rteHilbertAnsatz_apply] using hcont.tendsto' 0 (u₀ x) (by simp)

/-! ### 5. Downscaling Correction and Non-Degenerate 2D High-Contrast Channel Witness -/

/-- First-order kinetic downscaling operator mapping `u_0` to
`u_0(x) - \frac{\varepsilon}{\sigma(x, \omega)} \langle s, \nabla_x u_0(x)\rangle`. -/
def rteFirstOrderDownscale {n : ℕ} {Ω : Type*} (σ : RTESpace n → Ω → ℝ) (ω : Ω) (ε : ℝ)
    (u₀ : RTESpace n → ℝ) (x : RTESpace n) (s : RTESphere n) : ℝ :=
  u₀ x + ε * rteFirstCorrector σ ω u₀ x s

@[simp, grind =] theorem rteFirstOrderDownscale_apply {n : ℕ} {Ω : Type*}
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (ε : ℝ) (u₀ : RTESpace n → ℝ) (x : RTESpace n)
    (s : RTESphere n) : rteFirstOrderDownscale σ ω ε u₀ x s =
      u₀ x - (ε / σ x ω) * ⟪(s : RTESpace n), gradient u₀ x⟫_ℝ := by
  rw [rteFirstOrderDownscale, rteFirstCorrector_apply]; ring

theorem rteAngularMean_firstOrderDownscale {n : ℕ} {Ω : Type*} (hn : 1 ≤ n)
    (σ : RTESpace n → Ω → ℝ) (ω : Ω) (ε : ℝ) (u₀ : RTESpace n → ℝ) (x : RTESpace n) :
    rteAngularMean (rteFirstOrderDownscale σ ω ε u₀) x = u₀ x := by
  have hfun : rteFirstOrderDownscale σ ω ε u₀ =
      rteHilbertAnsatz (fun z _ ↦ u₀ z) (rteFirstCorrector σ ω u₀) (fun _ _ ↦ 0) ε :=
    funext₂ fun z s ↦ by rw [rteFirstOrderDownscale, rteHilbertAnsatz_apply, mul_zero, add_zero]
  rw [hfun, rteAngularMean_hilbert_of_secondCorrector hn σ ω u₀ ε (integrable_zero _ _ _),
    rteAngularMean_zero, mul_zero, add_zero]

/-- Additive RTE-minus-elliptic discrepancy `I_\varepsilon(x, s) - u_0(x)`. -/
def rteEllipticDiscrepancy {n : ℕ} (I_ε : RTEField n) (u₀ : RTESpace n → ℝ) (x : RTESpace n)
    (s : RTESphere n) : ℝ := I_ε x s - u₀ x

@[simp] theorem add_rteEllipticDiscrepancy {n : ℕ} (I_ε : RTEField n) (u₀ : RTESpace n → ℝ)
    (x : RTESpace n) (s : RTESphere n) : u₀ x + rteEllipticDiscrepancy I_ε u₀ x s = I_ε x s := by
  rw [rteEllipticDiscrepancy, add_sub_cancel]

/-- Smooth 2D high-contrast channel scattering coefficient
`\sigma_{\mathrm{chan}}(x, \omega) = 1 + 50 (1 + \omega^2) (1 + \cos(2\pi x_0))`. -/
def rteChannelScattering (x : RTESpace 2) (ω : ℝ) : ℝ :=
  1 + 50 * (1 + ω ^ 2) * (1 + Real.cos (2 * Real.pi * x.ofLp 0))

theorem rteChannelScattering_ge_one (x : RTESpace 2) (ω : ℝ) : 1 ≤ rteChannelScattering x ω := by
  rw [rteChannelScattering]
  have hcos : 0 ≤ 1 + Real.cos (2 * Real.pi * x.ofLp 0) := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * x.ofLp 0)]
  linarith [mul_nonneg (show 0 ≤ 50 * (1 + ω ^ 2) by positivity) hcos]

theorem rteChannelScattering_pos (x : RTESpace 2) (ω : ℝ) : 0 < rteChannelScattering x ω :=
  zero_lt_one.trans_le (rteChannelScattering_ge_one x ω)

theorem rteChannelScattering_contrast_ratio (ω : ℝ) :
    rteChannelScattering 0 ω / rteChannelScattering ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) ω =
      1 + 100 * (1 + ω ^ 2) := by
  have hpeak : rteChannelScattering 0 ω = 1 + 100 * (1 + ω ^ 2) := by
    simp [rteChannelScattering]; ring
  let x_mid : RTESpace 2 := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hx : x_mid.ofLp 0 = 1 / 2 := by simp [x_mid]
  have htrough : rteChannelScattering x_mid ω = 1 := by
    rw [rteChannelScattering, hx, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    ring
  rw [hpeak, htrough, div_one]

/-- Exact smooth coarse elliptic diffusion solution associated to `rteChannelScattering`. -/
def rteChannelDiffusionSol (x : RTESpace 2) (ω : ℝ) : ℝ :=
  200 * (1 + ω ^ 2) - x.ofLp 0 -
    50 * (1 + ω ^ 2) * (x.ofLp 0 + Real.sin (2 * Real.pi * x.ofLp 0) / (2 * Real.pi))

private theorem hasGradientAt_rteChannelDiffusionSol (x : RTESpace 2) (ω : ℝ) :
    HasGradientAt (fun z ↦ rteChannelDiffusionSol z ω)
      ((-rteChannelScattering x ω) • EuclideanSpace.single 0 1) x := by
  let g : ℝ → ℝ := fun t ↦
    200 * (1 + ω ^ 2) - t - 50 * (1 + ω ^ 2) * (t + Real.sin (2 * Real.pi * t) / (2 * Real.pi))
  have hg : HasDerivAt g (-rteChannelScattering x ω) (x.ofLp 0) := by
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) / (2 * Real.pi))
        (Real.cos (2 * Real.pi * x.ofLp 0)) (x.ofLp 0) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) (x.ofLp 0) := by
        simpa using (hasDerivAt_id (x.ofLp 0)).const_mul (2 * Real.pi)
      refine ((h1.sin).div_const (2 * Real.pi)).congr_deriv ?_
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
    refine (((hasDerivAt_const (x.ofLp 0) (200 * (1 + ω ^ 2))).sub (hasDerivAt_id (x.ofLp 0)))
      |>.sub (((hasDerivAt_id (x.ofLp 0)).add hsin).const_mul (50 * (1 + ω ^ 2)))).congr_deriv ?_
    rw [rteChannelScattering]; ring
  let P₀ : RTESpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcomp := HasDerivAt.comp_hasFDerivAt x hg P₀.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v; simp [P₀, EuclideanSpace.inner_single_left]

theorem gradient_rteChannelDiffusionSol (x : RTESpace 2) (ω : ℝ) :
    gradient (fun z ↦ rteChannelDiffusionSol z ω) x =
      (-rteChannelScattering x ω) • EuclideanSpace.single 0 1 :=
  (hasGradientAt_rteChannelDiffusionSol x ω).gradient

/-- `rteChannelDiffusionSol` solves the 2D elliptic diffusion PDE on `D \subseteq \mathbb{R}^2`. -/
theorem isRTEDiffusionSolution_channel (D : Set (RTESpace 2)) (ω : ℝ) :
    IsRTEDiffusionSolution D rteChannelScattering ω (fun x ↦ rteChannelDiffusionSol x ω) := by
  have hflux_const : ∀ i : Fin 2,
      (fun z : RTESpace 2 ↦ (rteChannelScattering z ω)⁻¹ *
        (gradient (fun y ↦ rteChannelDiffusionSol y ω) z).ofLp i) =
        fun _ ↦ if i = 0 then -1 else 0 := fun i ↦ funext fun z ↦ by
    rw [gradient_rteChannelDiffusionSol]
    have hpos : rteChannelScattering z ω ≠ 0 := (rteChannelScattering_pos z ω).ne'
    fin_cases i <;> simp [hpos]
  refine ⟨fun x _ ↦ (hasGradientAt_rteChannelDiffusionSol x ω).differentiableAt,
    fun x _ i ↦ by rw [hflux_const i]; exact differentiableAt_const _, fun x _ ↦ ?_⟩
  have hdf_const : rteDiffusiveFlux rteChannelScattering ω
      (fun y ↦ rteChannelDiffusionSol y ω) = fun _ ↦ (1 / 2 : ℝ) • EuclideanSpace.single 0 1 := by
    ext z i; rw [rteDiffusiveFlux_apply, gradient_rteChannelDiffusionSol]
    have hpos : rteChannelScattering z ω ≠ 0 := (rteChannelScattering_pos z ω).ne'
    fin_cases i
    · simp; field_simp [hpos]
    · simp
  rw [rteDiffusionOp_apply, hdf_const, rteSpatialDiv_const]

/-- Exact fine-scale RTE solution `I_{\mathrm{chan}}(\varepsilon, \omega)(x, s) =
u_{\mathrm{chan}}(x, \omega) + \varepsilon s_0`. -/
def rteChannelIntensity (ε ω : ℝ) (x : RTESpace 2) (s : RTESphere 2) : ℝ :=
  rteChannelDiffusionSol x ω + ε * s.1.ofLp 0

theorem rteChannelIntensity_def (ε ω : ℝ) :
    rteChannelIntensity ε ω = fun x s ↦ rteChannelDiffusionSol x ω + ε * s.1.ofLp 0 := by
  ext x s; rw [rteChannelIntensity]

@[simp, grind =] theorem rteChannelIntensity_apply (ε ω : ℝ) (x : RTESpace 2) (s : RTESphere 2) :
    rteChannelIntensity ε ω x s = rteChannelDiffusionSol x ω + ε * s.1.ofLp 0 := by
  rw [rteChannelIntensity]

theorem rteChannelIntensity_eq_firstOrderDownscale (ε ω : ℝ) (x : RTESpace 2) (s : RTESphere 2) :
    rteChannelIntensity ε ω x s =
      rteFirstOrderDownscale rteChannelScattering ω ε (fun z ↦ rteChannelDiffusionSol z ω) x s := by
  have hpos : rteChannelScattering x ω ≠ 0 := (rteChannelScattering_pos x ω).ne'
  rw [rteFirstOrderDownscale_apply, gradient_rteChannelDiffusionSol, inner_smul_right,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, rteChannelIntensity_apply]
  field_simp [hpos]; ring

/-- `rteChannelIntensity` solves the exact steady-state multiscale RTE on any `D \subseteq
\mathbb{R}^2` for every `\varepsilon \neq 0` (including `\varepsilon = 1/1000`). -/
theorem isMultiscaleRTESolution_channel (D : Set (RTESpace 2)) {ε : ℝ} (hε : ε ≠ 0) (ω : ℝ) :
    IsMultiscaleRTESolution D rteChannelScattering ω ε (rteChannelIntensity ε ω) := by
  refine ⟨fun x _ ↦ ?_, fun x _ s ↦ ?_, fun x _ s ↦ ?_⟩
  · rw [rteChannelIntensity_def]; exact integrable_rteSphere_of_continuous (by fun_prop)
  · rw [rteChannelIntensity_def]
    exact (hasGradientAt_rteChannelDiffusionSol x ω).differentiableAt.add
      (differentiableAt_const (ε * s.1.ofLp 0))
  · have hadv : rteAdvection (rteChannelIntensity ε ω) x s =
        -rteChannelScattering x ω * s.1.ofLp 0 := by
      have hu_diff := (hasGradientAt_rteChannelDiffusionSol x ω).differentiableAt
      rw [rteChannelIntensity_def,
        rteAdvection_add (I := fun z _ ↦ rteChannelDiffusionSol z ω)
          (J := fun _ v ↦ ε * v.1.ofLp 0) hu_diff (differentiableAt_const _),
        rteAdvection_isotropic, rteAdvection_const, add_zero, gradient_rteChannelDiffusionSol,
        inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
      ring
    have hmean : rteAngularMean (rteChannelIntensity ε ω) x = rteChannelDiffusionSol x ω := by
      rw [rteChannelIntensity_def,
        rteAngularMean_add (I := fun z _ ↦ rteChannelDiffusionSol z ω)
          (J := fun _ v ↦ ε * v.1.ofLp 0) (integrable_const _)
          (integrable_rteSphere_of_continuous (by fun_prop)),
        rteAngularMean_const (by omega), rteAngularMean_const_mul, rteAngularMean_apply,
        integral_rteSphereProbMeasure_coord, mul_zero, add_zero]
    rw [hadv, rteCollisionOp_apply, hmean, rteChannelIntensity_apply]; field_simp [hε]; ring

/-- Joint non-vacuity and benchmark consistency theorem on `D = [0, 1]^2` at
`\varepsilon = 1/1000`: simultaneously verifies high-contrast positivity (`\sigma \ge 1`, peak-to-
trough ratio `\ge 101`), exact satisfaction of the multiscale RTE, exact satisfaction of the 2D
elliptic diffusion limit PDE, genuine angular anisotropy, genuine spatial variation, strictly
positive left-face inflow intensity, and uniform `O(\varepsilon)` convergence to the elliptic
diffusion solution as `\varepsilon \to 0`. -/
theorem rte_channel_benchmark_witness (ω : ℝ) :
    (∀ x ∈ rteUnitSquare, 1 ≤ rteChannelScattering x ω) ∧
      101 ≤ rteChannelScattering 0 ω /
        rteChannelScattering ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) ω ∧
      IsMultiscaleRTESolution rteUnitSquare rteChannelScattering ω rteBenchmarkEpsilon
        (rteChannelIntensity rteBenchmarkEpsilon ω) ∧
      IsRTEDiffusionSolution rteUnitSquare rteChannelScattering ω
        (fun x ↦ rteChannelDiffusionSol x ω) ∧
      (∀ x ∈ rteUnitSquare, ¬ IsRTEIsotropicAt (rteChannelIntensity rteBenchmarkEpsilon ω) x) ∧
      rteChannelDiffusionSol 0 ω ≠ rteChannelDiffusionSol (EuclideanSpace.single 0 1) ω ∧
      (∀ x ∈ rteSquareLeftFace, ∀ s : RTESphere 2,
        0 < s.1.ofLp 0 → 0 < rteChannelIntensity rteBenchmarkEpsilon ω x s) ∧
      (∀ ε : ℝ, ∀ x ∈ rteUnitSquare, ∀ s : RTESphere 2,
        |rteChannelIntensity ε ω x s - rteChannelDiffusionSol x ω| ≤ |ε|) := by
  refine ⟨fun x _ ↦ rteChannelScattering_ge_one x ω, ?_,
    isMultiscaleRTESolution_channel rteUnitSquare rteBenchmarkEpsilon_ne_zero ω,
    isRTEDiffusionSolution_channel rteUnitSquare ω, ?_, ?_, ?_, ?_⟩
  · rw [rteChannelScattering_contrast_ratio]; nlinarith [sq_nonneg ω]
  · intro x _ h_iso
    obtain ⟨ρ, hρ⟩ := isRTEIsotropicAt_iff.mp h_iso
    let s_pos : RTESphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let s_neg : RTESphere 2 := ⟨-EuclideanSpace.single 0 1, by simp⟩
    have h1 := hρ s_pos; have h2 := hρ s_neg
    simp only [rteChannelIntensity_apply, rteBenchmarkEpsilon, s_pos, s_neg, PiLp.neg_apply,
      PiLp.single_apply, ↓reduceIte, mul_one, mul_neg] at h1 h2
    linarith
  · intro heq
    have h0 : rteChannelDiffusionSol 0 ω = 200 * (1 + ω ^ 2) := by simp [rteChannelDiffusionSol]
    have h1 : rteChannelDiffusionSol (EuclideanSpace.single 0 1) ω =
        200 * (1 + ω ^ 2) - 1 - 50 * (1 + ω ^ 2) := by
      simp [rteChannelDiffusionSol, Real.sin_two_pi]
    rw [h0, h1] at heq; nlinarith [sq_nonneg ω]
  · intro x hx s hs
    have hx0 : rteChannelDiffusionSol x ω = 200 * (1 + ω ^ 2) := by
      simp [rteChannelDiffusionSol, hx.2]
    rw [rteChannelIntensity_apply, hx0]
    linarith [show 0 < 200 * (1 + ω ^ 2) by positivity, mul_pos rteBenchmarkEpsilon_pos hs]
  · intro ε x _ s
    rw [rteChannelIntensity_apply, add_sub_cancel_left, abs_mul]
    have hs_le : |s.1.ofLp 0| ≤ 1 := by
      have hnorm : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
      have hinner : s.1.ofLp 0 = ⟪s.1, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
        simp [EuclideanSpace.inner_single_right]
      rw [hinner, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (by simp [hnorm])
    exact mul_le_of_le_one_right (abs_nonneg ε) hs_le

end Papers.arxiv_2308_14188
