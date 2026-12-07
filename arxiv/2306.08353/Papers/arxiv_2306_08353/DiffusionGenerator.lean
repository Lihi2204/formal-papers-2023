module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v3), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import Papers.arxiv_2306_08353.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Infinitesimal Generator and Semigroup of Itô Diffusion (`arXiv:2306.08353v3`, Section III-A)

This module formalizes Section III-A (`section3.tex`, lines 55–185) of Lee, Lo, Wu, and Hsieh
(`arXiv:2306.08353v3`) under standard Lean axioms:

- General matrix-volatility Itô differential operator `itoDiffusionOp` and its gradient-plus-Hessian
  trace representation `itoDiffusionOp_eq_inner_gradient_add_trace_hessian`,
- Constant-drift scalar isotropic elliptic diffusion generator `isotropicDiffusionOp` and
  spatially-varying scalar reduction `itoDiffusionOp_scalar_eq`,
- Constant-drift isotropic Brownian trajectories `driftedIsotropicBrownian`, Markov transition
  semigroup `diffusionSemigroup` (`T_0 = id`, `T_{s+t} = T_s ∘ T_t`), deterministic-time Dynkin
  expectation identity, and `t → 0⁺` infinitesimal generator limit,
- Classical elliptic Dirichlet BVP predicate `SolvesEllipticDirichletBVP` and outward-normal Green
  derivative `greenNormalDeriv`.

## Main declarations

- `Papers.arxiv_2306_08353.itoDiffusionOp`,
  `Papers.arxiv_2306_08353.itoDiffusionOp_eq_inner_gradient_add_trace_hessian`,
  `Papers.arxiv_2306_08353.isotropicDiffusionOp`,
  `Papers.arxiv_2306_08353.itoDiffusionOp_scalar_eq`,
  `Papers.arxiv_2306_08353.itoDiffusionOp_isotropic_eq`
- `Papers.arxiv_2306_08353.driftedIsotropicBrownian`,
  `Papers.arxiv_2306_08353.diffusionSemigroup`,
  `Papers.arxiv_2306_08353.diffusionSemigroup_zero`,
  `Papers.arxiv_2306_08353.diffusionSemigroup_add`,
  `Papers.arxiv_2306_08353.integral_driftedIsotropicBrownian_sub_eq`,
  `Papers.arxiv_2306_08353.integral_driftedIsotropicBrownian_eq_add_integral`,
  `Papers.arxiv_2306_08353.tendsto_driftedIsotropicBrownian_generator`,
  `Papers.arxiv_2306_08353.tendsto_diffusionSemigroup_generator`
- `Papers.arxiv_2306_08353.SolvesEllipticDirichletBVP`,
  `Papers.arxiv_2306_08353.greenNormalDeriv`, `Papers.arxiv_2306_08353.halfSpaceOutwardNormal`

## Source correspondence

- `section3.tex`, lines 55–185 (infinitesimal generator, Itô formula, elliptic Dirichlet BVP, and
  deterministic-time Dynkin identity) and lines 256–264 (outward normal derivative).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Bornology Filter InformationTheory InnerProductSpace Laplacian Matrix MeasureTheory Metric
  ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Gradient Matrix NNReal RealInnerProductSpace Topology

/-! ### Section III-A: Infinitesimal Generator, Semigroup, and Deterministic Dynkin Identity -/

section GeneratorFramework

/-- General time-homogeneous matrix-volatility Itô differential operator
`∑_{i,j} D_{ij}(x) ∂_i ∂_j f(x) + ∑_i b_i(x) ∂_i f(x)` where `D(x) = (1/2) σ(x) σ(x)ᵀ`. -/
def itoDiffusionOp {D : ℕ} (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin D, ∑ j : Fin D, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x +
    ∑ i : Fin D, b x i * coordPartial i f x

/-- Definitional unfolding of `itoDiffusionOp`. -/
theorem itoDiffusionOp_def {D : ℕ} (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : itoDiffusionOp b σ f = fun x ↦
      ∑ i : Fin D, ∑ j : Fin D, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x +
        ∑ i : Fin D, b x i * coordPartial i f x := rfl

@[simp, grind =]
theorem itoDiffusionOp_apply {D : ℕ} (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    itoDiffusionOp b σ f x =
      ∑ i : Fin D, ∑ j : Fin D, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x +
        ∑ i : Fin D, b x i * coordPartial i f x := rfl

/-- Constant-drift scalar-volatility elliptic diffusion generator
`A f(x) = (σ₀² / 2) Δ f(x) + ⟪v, ∇ f(x)⟫`. -/
def isotropicDiffusionOp {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (σ₀ ^ 2 / 2) * Δ f x + ⟪v, ∇ f x⟫_ℝ

/-- Definitional unfolding of `isotropicDiffusionOp`. -/
theorem isotropicDiffusionOp_def {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    isotropicDiffusionOp v σ₀ f = fun x ↦ (σ₀ ^ 2 / 2) * Δ f x + ⟪v, ∇ f x⟫_ℝ := rfl

@[simp, grind =]
theorem isotropicDiffusionOp_apply {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    isotropicDiffusionOp v σ₀ f x = (σ₀ ^ 2 / 2) * Δ f x + ⟪v, ∇ f x⟫_ℝ := rfl

private lemma inner_gradient_eq_sum_coordPartial {D : ℕ} (w : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    ⟪w, ∇ f x⟫_ℝ = ∑ i : Fin D, w i * coordPartial i f x := by
  let b := EuclideanSpace.basisFun (Fin D) ℝ
  rw [← b.sum_inner_mul_inner w (∇ f x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : (b i : EuclideanSpace ℝ (Fin D)) = EuclideanSpace.single i 1 := by
    ext k; simp [b, PiLp.single_apply]
  have h1 : ⟪w, b i⟫_ℝ = w i := by rw [hb]; simp [PiLp.inner_apply, PiLp.single_apply]
  have h2 : ⟪b i, ∇ f x⟫_ℝ = coordPartial i f x := by
    rw [real_inner_comm, inner_gradient_left, hb, coordPartial_def]
  rw [h1, h2]

private lemma laplacian_eq_sum_coordPartial_at {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ i : Fin D, coordPartial i (coordPartial i f) x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin D) ℝ) hdiff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : (EuclideanSpace.basisFun (Fin D) ℝ i : EuclideanSpace ℝ (Fin D)) =
      EuclideanSpace.single i 1 := by ext k; simp [PiLp.single_apply]
  rw [hb]; rfl

private lemma contDiff_coordPartial {D : ℕ} (i : Fin D) {m n : WithTop ℕ∞}
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : ContDiff ℝ n g) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (coordPartial i g) := by
  change ContDiff ℝ m (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1) ∘ fderiv ℝ g)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
    (hg.fderiv_right hmn)

private lemma hasCompactSupport_coordPartial {D : ℕ} (i : Fin D)
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (coordPartial i g) := by
  refine hg.mono' ((subset_tsupport _).trans (closure_minimal (fun y hy ↦ ?_)
    (isClosed_tsupport g)))
  by_contra hyg
  have hev : g =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyg
  exact hy (by simp [coordPartial_def, hev.fderiv_eq])

/-- Gradient-and-Hessian-trace representation of `itoDiffusionOp` on `C²` functions:
`itoDiffusionOp b σ f x = ⟪∇ f x, b x⟫_ℝ + tr(Hess(f)(x) D(x))`. -/
theorem itoDiffusionOp_eq_inner_gradient_add_trace_hessian {D : ℕ}
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin D)) :
    itoDiffusionOp b σ f x =
      ⟪∇ f x, b x⟫_ℝ + Matrix.trace (euclideanHessianMatrix f x * diffusionMatrix σ x) := by
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)) x
  have hhess (i j : Fin D) :
      euclideanHessianMatrix f x i j = coordPartial i (coordPartial j f) x := by
    rw [euclideanHessianMatrix_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, coordPartial_def]
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
      hdiff_fd.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun hcomp (EuclideanSpace.single i 1)).symm
  rw [itoDiffusionOp_apply, real_inner_comm (b x) (∇ f x),
    inner_gradient_eq_sum_coordPartial (b x) f x, add_comm]
  congr 1; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hhess i j, mul_comm]; congr 1; simp [diffusionMatrix_apply, mul_comm]

/-- Under spatially varying scalar isotropic volatility `σ(x) = s(x) • 1`, `itoDiffusionOp`
reduces on `C²` functions to `(s(x)² / 2) Δ f(x) + ⟪b(x), ∇ f(x)⟫`. -/
theorem itoDiffusionOp_scalar_eq {D : ℕ} (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin D) → ℝ) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin D)) :
    itoDiffusionOp b (fun y ↦ s y • (1 : Matrix (Fin D) (Fin D) ℝ)) f x =
      (s x ^ 2 / 2) * Δ f x + ⟪b x, ∇ f x⟫_ℝ := by
  rw [itoDiffusionOp_apply, laplacian_eq_sum_coordPartial_at hf.contDiffAt,
    inner_gradient_eq_sum_coordPartial (b x) f x, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [diffusionMatrix_apply, Finset.sum_eq_single i]
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
    · intro m _ hmi; simp [Matrix.one_apply_ne hmi.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro j _ hji
    rw [diffusionMatrix_apply]
    have h0 : (∑ m : Fin D, (s x • (1 : Matrix (Fin D) (Fin D) ℝ)) i m *
        (s x • (1 : Matrix (Fin D) (Fin D) ℝ)) j m) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases him : i = m
      · subst him; simp [Matrix.one_apply_ne hji]
      · simp [Matrix.one_apply_ne him]
    rw [h0]; simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Under constant drift `v` and constant scalar volatility `σ₀ • 1`, `itoDiffusionOp` coincides
with `isotropicDiffusionOp v σ₀` on `C²` functions. -/
theorem itoDiffusionOp_isotropic_eq {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin D)) :
    itoDiffusionOp (fun _ ↦ v) (fun _ ↦ σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) f x =
      isotropicDiffusionOp v σ₀ f x :=
  itoDiffusionOp_scalar_eq (fun _ ↦ v) (fun _ ↦ σ₀) hf x

/-- Markov transition semigroup `(T_t f)(x)` of constant-drift isotropic Euclidean Brownian motion
on `EuclideanSpace ℝ (Fin D)`. -/
def diffusionSemigroup {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) (t : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ z : Fin D → ℝ, f (x + (t : ℝ) • v + (σ₀ * √(t : ℝ)) • WithLp.toLp 2 z)
    ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)

theorem diffusionSemigroup_def {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) (t : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : diffusionSemigroup v σ₀ t f = fun x ↦
      ∫ z : Fin D → ℝ, f (x + (t : ℝ) • v + (σ₀ * √(t : ℝ)) • WithLp.toLp 2 z)
        ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) := rfl

@[simp, grind =]
theorem diffusionSemigroup_zero {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    diffusionSemigroup v σ₀ 0 f x = f x := by simp [diffusionSemigroup]

/-- Gaussian product-measure representation of fixed-time expectations of
`driftedIsotropicBrownian`. -/
theorem integral_driftedIsotropicBrownian_eq_pi_gaussian {D : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ}
    (hB : IsIndepPreBrownian B P) (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) (s : ℝ≥0)
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : Continuous g) :
    ∫ ω, g (driftedIsotropicBrownian x v σ₀ B s ω) ∂P =
      ∫ z : Fin D → ℝ, g (x + (s : ℝ) • v + (σ₀ * √(s : ℝ)) • WithLp.toLp 2 z)
        ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) := by
  have := hB.isProbabilityMeasure
  let μ1 : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  let μs : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 s
  have hmap_B : P.map (fun ω i ↦ B i s ω) = μs := by
    have hind := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hB.coord i).aemeasurable s)).mp
      (hB.iIndepFun_eval s)
    rw [hind]; congr 1; funext i; exact ((hB.coord i).hasLaw_eval s).map_eq
  have hscale_1d : (gaussianReal 0 1).map (fun u : ℝ ↦ √(s : ℝ) * u) = gaussianReal 0 s := by
    rw [gaussianReal_map_const_mul]; congr 1; · ring
    · apply Subtype.ext; change (√(s : ℝ)) ^ 2 * (1 : ℝ) = (s : ℝ)
      rw [mul_one, sq_sqrt s.coe_nonneg]
  have hmap_pi : μ1.map (fun z (i : Fin D) ↦ √(s : ℝ) * z i) = μs := by
    simpa [μ1, μs, hscale_1d] using (Measure.pi_map_pi (μ := fun _ : Fin D ↦ gaussianReal 0 1)
      (f := fun _ (u : ℝ) ↦ √(s : ℝ) * u) fun _ ↦ (measurable_const_mul _).aemeasurable)
  let Φ : (Fin D → ℝ) → ℝ := fun w ↦ g (x + (s : ℝ) • v + σ₀ • WithLp.toLp 2 w)
  have hΦ_cont : Continuous Φ := hg.comp (by fun_prop)
  have h1 : ∫ ω, g (driftedIsotropicBrownian x v σ₀ B s ω) ∂P = ∫ w, Φ w ∂μs := by
    rw [← hmap_B, integral_map
      (AEMeasurable.of_eval fun i ↦ (hB.coord i).aemeasurable s) hΦ_cont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Φ]; congr 1; ext i; simp [driftedIsotropicBrownian_apply]
  have hm_scale : Measurable (fun (z : Fin D → ℝ) (i : Fin D) ↦ √(s : ℝ) * z i) := by fun_prop
  rw [h1, ← hmap_pi, integral_map hm_scale.aemeasurable hΦ_cont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp [Φ]; congr 2; ext i; simp [mul_assoc]

/-- Identification of `(T_t f)(x)` with the trajectory expectation `E^x[f(X_t)]`. -/
theorem diffusionSemigroup_eq_expectation {D : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ} (hB : IsIndepPreBrownian B P)
    (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) (t : ℝ≥0) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : Continuous f) (x : EuclideanSpace ℝ (Fin D)) :
    diffusionSemigroup v σ₀ t f x = ∫ ω, f (driftedIsotropicBrownian x v σ₀ B t ω) ∂P :=
  (integral_driftedIsotropicBrownian_eq_pi_gaussian hB x v σ₀ t hf).symm

/-- Chapman–Kolmogorov semigroup property `T_{s + t} f = T_s (T_t f)` for continuous bounded
observables `f` on `EuclideanSpace ℝ (Fin D)`. -/
theorem diffusionSemigroup_add {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) (s t : ℝ≥0)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f) (hbdd : ∃ C, ∀ y, ‖f y‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin D)) :
    diffusionSemigroup v σ₀ (s + t) f x =
      diffusionSemigroup v σ₀ s (diffusionSemigroup v σ₀ t f) x := by
  obtain ⟨C, hC⟩ := hbdd
  let μ1 : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  let ν : ℝ≥0 → Measure (EuclideanSpace ℝ (Fin D)) := fun r ↦
    (Measure.pi fun _ : Fin D ↦ gaussianReal 0 r).map (WithLp.toLp 2)
  have hm_lp : Measurable (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hν_prob (r : ℝ≥0) : IsProbabilityMeasure (ν r) :=
    (Measure.isProbabilityMeasure_map_iff hm_lp.aemeasurable).mpr inferInstance
  have hsem (r : ℝ≥0) (g : EuclideanSpace ℝ (Fin D) → ℝ) (hg : Continuous g)
      (y : EuclideanSpace ℝ (Fin D)) :
      diffusionSemigroup v σ₀ r g y = ∫ w, g (y + (r : ℝ) • v + σ₀ • w) ∂(ν r) := by
    have hscale_1d : (gaussianReal 0 1).map (fun u : ℝ ↦ √(r : ℝ) * u) = gaussianReal 0 r := by
      rw [gaussianReal_map_const_mul]; congr 1; · ring
      · apply Subtype.ext; change (√(r : ℝ)) ^ 2 * (1 : ℝ) = (r : ℝ)
        rw [mul_one, sq_sqrt r.coe_nonneg]
    have hmap_pi : μ1.map (fun z (i : Fin D) ↦ √(r : ℝ) * z i) =
        Measure.pi fun _ : Fin D ↦ gaussianReal 0 r := by
      simpa [μ1, hscale_1d] using (Measure.pi_map_pi (μ := fun _ : Fin D ↦ gaussianReal 0 1)
        (f := fun _ (u : ℝ) ↦ √(r : ℝ) * u) fun _ ↦ (measurable_const_mul _).aemeasurable)
    have hm_sc : Measurable (fun (z : Fin D → ℝ) (i : Fin D) ↦ √(r : ℝ) * z i) := by fun_prop
    rw [diffusionSemigroup_def]; dsimp only
    rw [show ν r = _ from rfl,
      integral_map (f := fun w ↦ g (y + (r : ℝ) • v + σ₀ • w)) hm_lp.aemeasurable
        (hg.comp (by fun_prop)).aestronglyMeasurable, ← hmap_pi,
      integral_map (f := fun x ↦ g (y + (r : ℝ) • v + σ₀ • WithLp.toLp 2 x)) hm_sc.aemeasurable
        (hg.comp (by fun_prop)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; congr 1; ext i; simp [mul_assoc]
  have hcf (r : ℝ≥0) (ξ : EuclideanSpace ℝ (Fin D)) :
      charFun (ν r) ξ = ∏ i : Fin D, charFun (gaussianReal 0 r) (ξ i) := by
    have := hν_prob r; rw [charFun_apply, integral_map hm_lp.aemeasurable (by fun_prop)]
    let gi : Fin D → ℝ → ℂ := fun i u ↦ Complex.exp ((ξ i : ℂ) * (u : ℂ) * Complex.I)
    have hprod : (fun z : Fin D → ℝ ↦ Complex.exp ((⟪WithLp.toLp 2 z, ξ⟫_ℝ : ℂ) * Complex.I)) =
        fun z ↦ ∏ i : Fin D, gi i (z i) := by
      ext z; dsimp only [gi]; rw [← Complex.exp_sum, PiLp.inner_apply]; congr 1
      simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.sum_mul]
    rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod (f := gi)]
    exact Finset.prod_congr rfl fun i _ ↦ (charFun_apply_real (ξ i)).symm
  have hconv : (ν s).conv (ν t) = ν (s + t) := by
    have := hν_prob s; have := hν_prob t; have := hν_prob (s + t)
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    rw [charFun_conv, hcf s ξ, hcf t ξ, hcf (s + t) ξ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← charFun_conv, gaussianReal_conv_gaussianReal, zero_add]
  have hTt_cont : Continuous (diffusionSemigroup v σ₀ t f) :=
    MeasureTheory.continuous_of_dominated
      (fun _ ↦ (hf.comp (by fun_prop)).aestronglyMeasurable)
      (bound := fun _ ↦ C) (fun _ ↦ ae_of_all _ fun _ ↦ hC _)
      (integrable_const C) (ae_of_all _ fun _ ↦ hf.comp (by fun_prop))
  have := hν_prob s; have := hν_prob t
  have hm_add : Measurable
      (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦ p.1 + p.2) := by fun_prop
  rw [hsem (s + t) f hf x, ← hconv, Measure.conv,
    integral_map (f := fun w ↦ f (x + ((s + t : ℝ≥0) : ℝ) • v + σ₀ • w))
      hm_add.aemeasurable (hf.comp (by fun_prop)).aestronglyMeasurable,
    integral_prod (fun p ↦ f (x + ((s + t : ℝ≥0) : ℝ) • v + σ₀ • (p.1 + p.2)))
      (Integrable.of_bound (by fun_prop) C (ae_of_all _ fun _ ↦ hC _)),
    hsem s (diffusionSemigroup v σ₀ t f) hTt_cont x]
  refine integral_congr_ae (ae_of_all _ fun w₁ ↦ ?_)
  dsimp only; rw [hsem t f hf (x + (s : ℝ) • v + σ₀ • w₁)]
  refine integral_congr_ae (ae_of_all _ fun w₂ ↦ ?_)
  dsimp only; congr 1; ext i; simp; ring

private lemma stein_coord_pi_gaussian {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) (a : EuclideanSpace ℝ (Fin D))
    (c : ℝ) (i : Fin D) :
    ∫ z : Fin D → ℝ, z i * coordPartial i f (a + c • WithLp.toLp 2 z)
      ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) =
    c * ∫ z : Fin D → ℝ, coordPartial i (coordPartial i f) (a + c • WithLp.toLp 2 z)
      ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) := by
  cases D with
  | zero => exact Fin.elim0 i
  | succ d =>
    let μ1 : Measure ℝ := gaussianReal 0 1
    let μrest : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ μ1
    have : IsProbabilityMeasure μ1 := inferInstance
    have : IsProbabilityMeasure μrest := inferInstance
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ1) i).symm
    have hcd1 : ContDiff ℝ 1 (coordPartial i f) := contDiff_coordPartial i hf (by norm_num)
    have hcd2 : ContDiff ℝ 0 (coordPartial i (coordPartial i f)) :=
      contDiff_coordPartial i hcd1 (by norm_num)
    have hcs1 : HasCompactSupport (coordPartial i f) := hasCompactSupport_coordPartial i hcs
    have hcs2 : HasCompactSupport (coordPartial i (coordPartial i f)) :=
      hasCompactSupport_coordPartial i hcs1
    obtain ⟨B₁, hB₁⟩ := hcd1.continuous.bounded_above_of_compact_support hcs1
    obtain ⟨B₂, hB₂⟩ := hcd2.continuous.bounded_above_of_compact_support hcs2
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i).symm
    have he_app (p : ℝ × (Fin d → ℝ)) : e p = i.insertNth p.1 p.2 := rfl
    have he_i (u : ℝ) (w : Fin d → ℝ) : e (u, w) i = u := by simp [he_app]
    have hvec (u : ℝ) (w : Fin d → ℝ) :
        a + c • WithLp.toLp 2 (e (u, w)) =
          (a + c • WithLp.toLp 2 (i.insertNth 0 w)) +
            (c * u) • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      by_cases hik : k = i
      · subst hik; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simp [e, Fin.succAbove_ne]
    let LHS_fn : (Fin (d + 1) → ℝ) → ℝ :=
      fun z ↦ z i * coordPartial i f (a + c • WithLp.toLp 2 z)
    let RHS_fn : (Fin (d + 1) → ℝ) → ℝ :=
      fun z ↦ coordPartial i (coordPartial i f) (a + c • WithLp.toLp 2 z)
    have hL_cont : Continuous LHS_fn := by have hc := hcd1.continuous; dsimp [LHS_fn]; fun_prop
    have hR_cont : Continuous RHS_fn := by have hc := hcd2.continuous; dsimp [RHS_fn]; fun_prop
    have hL_int : Integrable (fun p ↦ LHS_fn (e p)) (μ1.prod μrest) := by
      have h1 : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ |p.1| * B₁) (μ1.prod μrest) :=
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).mul_const B₁).comp_fst μrest
      refine h1.mono' (hL_cont.measurable.comp e.measurable).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      dsimp only [LHS_fn]; rw [he_app, Fin.insertNth_apply_same, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hB₁ _) (abs_nonneg _)
    have hR_int : Integrable (fun p ↦ RHS_fn (e p)) (μ1.prod μrest) :=
      Integrable.of_bound (hR_cont.measurable.comp e.measurable).aestronglyMeasurable B₂
        (ae_of_all _ fun p ↦ hB₂ _)
    rw [← hmp.integral_comp' LHS_fn, ← hmp.integral_comp' RHS_fn]
    change ∫ p, LHS_fn (e p) ∂(μ1.prod μrest) = c * ∫ p, RHS_fn (e p) ∂(μ1.prod μrest)
    rw [integral_prod_symm (fun p ↦ LHS_fn (e p)) hL_int,
      integral_prod_symm (fun p ↦ RHS_fn (e p)) hR_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    let aw : EuclideanSpace ℝ (Fin (d + 1)) := a + c • WithLp.toLp 2 (i.insertNth 0 w)
    let gw : ℝ → ℝ := fun r ↦ coordPartial i f (aw + r • EuclideanSpace.single i (1 : ℝ))
    have hgw_cd : ContDiff ℝ 1 gw :=
      hcd1.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hgw_der : ∀ r, deriv gw r =
        coordPartial i (coordPartial i f) (aw + r • EuclideanSpace.single i (1 : ℝ)) := fun r ↦ by
      have hc : HasDerivAt (fun s : ℝ ↦ aw + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) r := by
        simpa using ((hasDerivAt_id r).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add aw
      exact ((hcd1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r hc).deriv
    have hstein := TauCeti.Probability.integral_mul_comp_affine_gaussianReal hgw_cd
      (fun r ↦ by simpa [Real.norm_eq_abs] using hB₁ _)
      (fun r ↦ by rw [hgw_der]; simpa [Real.norm_eq_abs] using hB₂ _) 0 c
    simpa only [LHS_fn, RHS_fn, he_i, hvec, aw, gw, zero_add, hgw_der, μ1] using hstein

private lemma hasDerivAt_gaussian_expectation {D : ℕ} (x v : EuclideanSpace ℝ (Fin D))
    (σ₀ : ℝ) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt
      (fun r ↦ ∫ z : Fin D → ℝ, f (x + r • v + (σ₀ * √r) • WithLp.toLp 2 z)
        ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1))
      (∫ z : Fin D → ℝ, isotropicDiffusionOp v σ₀ f (x + τ • v + (σ₀ * √τ) • WithLp.toLp 2 z)
        ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)) τ := by
  let μG : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  obtain ⟨C₀, hC₀⟩ := hf.continuous.bounded_above_of_compact_support hcs
  obtain ⟨CL, hCL⟩ := hf.continuous_laplacian.bounded_above_of_compact_support hcs.laplacian
  obtain ⟨C₁, hC₁⟩ := (hf.fderiv_right (m := 1) (by norm_num)).continuous
    |>.bounded_above_of_compact_support (hcs.fderiv ℝ)
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hzi_int (i : Fin D) : Integrable (fun z : Fin D → ℝ ↦ |z i|) μG :=
    ((measurePreserving_eval (fun _ : Fin D ↦ gaussianReal 0 1) i).integrable_comp
      (by fun_prop)).mpr (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  have hball : ∀ r ∈ Metric.ball τ (τ / 2), τ / 2 ≤ r := fun r hr ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; linarith
  let γ : ℝ → (Fin D → ℝ) → EuclideanSpace ℝ (Fin D) :=
    fun r z ↦ x + r • v + (σ₀ * √r) • WithLp.toLp 2 z
  let F' : ℝ → (Fin D → ℝ) → ℝ := fun r z ↦
    fderiv ℝ f (γ r z) (v + (σ₀ / (2 * √r)) • WithLp.toLp 2 z)
  have hd_pt : ∀ z r, 0 < r → HasDerivAt (fun u ↦ f (γ u z)) (F' r z) r := fun z r hr ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ x + u • v) v r := by
      simpa using ((hasDerivAt_id r).smul_const v).const_add x
    have h2 : HasDerivAt (fun u : ℝ ↦ (σ₀ * √u) • WithLp.toLp 2 z)
        ((σ₀ / (2 * √r)) • WithLp.toLp 2 z) r := by
      simpa [div_eq_mul_inv, mul_assoc] using
        (((hasDerivAt_sqrt hr.ne').const_mul σ₀).smul_const (WithLp.toLp 2 z))
    exact (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r (h1.add h2)
  let bnd : (Fin D → ℝ) → ℝ := fun z ↦
    C₁ * (‖v‖ + (|σ₀| / (2 * √(τ / 2))) * ∑ i : Fin D, |z i|)
  have hbnd_int : Integrable bnd μG :=
    ((integrable_const ‖v‖).add
      ((integrable_finsetSum Finset.univ fun i _ ↦ hzi_int i).const_mul _)).const_mul C₁
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r z ↦ f (γ r z)) (F' := F') (x₀ := τ) (bound := bnd)
    (s := Metric.ball τ (τ / 2)) (Metric.ball_mem_nhds τ (half_pos hτ))
    (Eventually.of_forall fun _ ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (Integrable.of_bound (hf.continuous.comp (by fun_prop)).aestronglyMeasurable C₀
      (ae_of_all _ fun _ ↦ hC₀ _))
    (by dsimp [F', γ]; exact (((hf.fderiv_right (m := 1) (by norm_num)).continuous.comp
      (by fun_prop)).clm_apply (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun z r hr ↦ by
      have hr_half : τ / 2 ≤ r := hball r hr
      have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hτ) hr_half
      have hnorm_z : ‖WithLp.toLp 2 z‖ ≤ ∑ i : Fin D, |z i| := by
        let b := EuclideanSpace.basisFun (Fin D) ℝ
        conv_lhs => rw [← b.sum_repr (WithLp.toLp 2 z)]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, b.norm_eq_one i, mul_one]; simp [b]
      have hstep : ‖F' r z‖ ≤ C₁ * ‖v + (σ₀ / (2 * √r)) • WithLp.toLp 2 z‖ :=
        ((fderiv ℝ f (γ r z)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hC₁ _) (norm_nonneg _))
      have hv_add : ‖v + (σ₀ / (2 * √r)) • WithLp.toLp 2 z‖ ≤
          ‖v‖ + (|σ₀| / (2 * √(τ / 2))) * ∑ i : Fin D, |z i| := by
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * √r)]
        exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hr_half) zero_le_two))
          hnorm_z (norm_nonneg _) (by positivity)
      exact hstep.trans (mul_le_mul_of_nonneg_left hv_add hC₁_nn))
    hbnd_int
    (ae_of_all _ fun z r hr ↦ hd_pt z r (lt_of_lt_of_le (half_pos hτ) (hball r hr)))).2
  refine hdom.congr_deriv ?_
  have hsplit (z : Fin D → ℝ) : F' τ z = ⟪v, ∇ f (γ τ z)⟫_ℝ +
      ∑ i : Fin D, (σ₀ / (2 * √τ)) * (z i * coordPartial i f (γ τ z)) := by
    dsimp [F']; rw [map_add, map_smul, smul_eq_mul, ← inner_gradient_left, real_inner_comm]
    congr 1
    have hw : WithLp.toLp 2 z = ∑ i : Fin D, z i • EuclideanSpace.single i (1 : ℝ) := by
      let b := EuclideanSpace.basisFun (Fin D) ℝ
      conv_lhs => rw [← b.sum_repr (WithLp.toLp 2 z)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb : (b i : EuclideanSpace ℝ (Fin D)) = EuclideanSpace.single i 1 := by
        ext k; simp [b, PiLp.single_apply]
      rw [hb]; simp [b]
    rw [hw, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, coordPartial_def]
  have hi_drift : Integrable (fun z ↦ ⟪v, ∇ f (γ τ z)⟫_ℝ) μG :=
    Integrable.of_bound (continuous_const.inner
      ((hf.continuous_gradient (by norm_num)).comp (by fun_prop))).aestronglyMeasurable
      (‖v‖ * C₁) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; refine (abs_real_inner_le_norm _ _).trans ?_
        rw [TauCeti.norm_gradient_eq_norm_fderiv]
        exact mul_le_mul_of_nonneg_left (hC₁ _) (norm_nonneg _))
  have hi_coord (i : Fin D) : Integrable
      (fun z : Fin D → ℝ ↦ (σ₀ / (2 * √τ)) * (z i * coordPartial i f (γ τ z))) μG := by
    have hcd1 := (contDiff_coordPartial i hf (m := 1) (by norm_num)).continuous
    refine (((hzi_int i).mul_const C₁).const_mul |σ₀ / (2 * √τ)|).mono'
      (continuous_const.mul ((continuous_apply i).mul
        (hcd1.comp (by fun_prop)))).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
    simpa [coordPartial_def, Real.norm_eq_abs] using
      ((fderiv ℝ f (γ τ z)).le_opNorm (EuclideanSpace.single i 1)).trans
        (by simpa using mul_le_mul_of_nonneg_right (hC₁ (γ τ z)) zero_le_one)
  simp_rw [hsplit]
  rw [integral_add hi_drift (integrable_finsetSum Finset.univ fun i _ ↦ hi_coord i),
    integral_finsetSum Finset.univ fun i _ ↦ hi_coord i]
  have hsq_ne : √τ ≠ 0 := (sqrt_pos.mpr hτ).ne'
  have hsum_eq : (∑ i : Fin D, ∫ z, (σ₀ / (2 * √τ)) * (z i * coordPartial i f (γ τ z)) ∂μG) =
      ∫ z, (σ₀ ^ 2 / 2) * Δ f (γ τ z) ∂μG := by
    have h2_int (i : Fin D) : Integrable
        (fun z : Fin D → ℝ ↦ coordPartial i (coordPartial i f) (γ τ z)) μG := by
      have hcd1 : ContDiff ℝ 1 (coordPartial i f) := contDiff_coordPartial i hf (by norm_num)
      have hcd2 := (contDiff_coordPartial i hcd1 (m := 0) (by norm_num)).continuous
      obtain ⟨Bi, hBi⟩ := hcd2.bounded_above_of_compact_support
        (hasCompactSupport_coordPartial i (hasCompactSupport_coordPartial i hcs))
      exact Integrable.of_bound (hcd2.comp (by fun_prop)).aestronglyMeasurable Bi
        (ae_of_all _ fun z ↦ hBi _)
    have hterm (i : Fin D) :
        ∫ z, (σ₀ / (2 * √τ)) * (z i * coordPartial i f (γ τ z)) ∂μG =
          ∫ z, (σ₀ ^ 2 / 2) * coordPartial i (coordPartial i f) (γ τ z) ∂μG := by
      rw [integral_const_mul, stein_coord_pi_gaussian hf hcs (x + τ • v) (σ₀ * √τ) i,
        ← mul_assoc, show (σ₀ / (2 * √τ)) * (σ₀ * √τ) = σ₀ ^ 2 / 2 by field_simp [hsq_ne],
        ← integral_const_mul]
    simp_rw [hterm]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ (h2_int i).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    rw [← Finset.mul_sum, laplacian_eq_sum_coordPartial_at hf.contDiffAt]
  have hi_lap : Integrable (fun z ↦ (σ₀ ^ 2 / 2) * Δ f (γ τ z)) μG :=
    Integrable.of_bound (continuous_const.mul (hf.continuous_laplacian.comp
      (by fun_prop))).aestronglyMeasurable (|σ₀ ^ 2 / 2| * CL) (ae_of_all _ fun z ↦ by
        rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hCL _) (abs_nonneg _))
  rw [hsum_eq, ← integral_add hi_drift hi_lap]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp [isotropicDiffusionOp]; ring

private lemma cont_and_cs_isotropicDiffusionOp' {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    Continuous (isotropicDiffusionOp v σ₀ f) ∧ HasCompactSupport (isotropicDiffusionOp v σ₀ f) :=
  ⟨(continuous_const.mul hf.continuous_laplacian).add
    (continuous_const.inner (hf.continuous_gradient (by norm_num))),
   HasCompactSupport.add hcs.laplacian.mul_left
    (hcs.mono_of_forall_gradient fun _ _ hg0 ↦ by simp [hg0])⟩

/-- Deterministic-time Dynkin expectation formula for constant-drift isotropic Brownian motion on
`C²` compactly supported observables: `E^x[f(X_t)] - f(x) = ∫_0^t E^x[A f(X_s)] ds`. -/
theorem integral_driftedIsotropicBrownian_sub_eq {D : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ} (hB : IsIndepBrownian B P)
    (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) (t : ℝ≥0) :
    ∫ ω, f (driftedIsotropicBrownian x v σ₀ B t ω) ∂P - f x =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (∫ ω, isotropicDiffusionOp v σ₀ f (driftedIsotropicBrownian x v σ₀ B s.toNNReal ω) ∂P) := by
  have hBp := hB.toIsIndepPreBrownian
  have := hBp.isProbabilityMeasure
  let μG : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  let Af : EuclideanSpace ℝ (Fin D) → ℝ := isotropicDiffusionOp v σ₀ f
  obtain ⟨hAf_cont, hAf_cs⟩ := cont_and_cs_isotropicDiffusionOp' v σ₀ hf hcs
  obtain ⟨C₀, hC₀⟩ := hf.continuous.bounded_above_of_compact_support hcs
  obtain ⟨CA, hCA⟩ := hAf_cont.bounded_above_of_compact_support hAf_cs
  let Q : ℝ → ℝ := fun τ ↦ ∫ z : Fin D → ℝ, f (x + τ • v + (σ₀ * √τ) • WithLp.toLp 2 z) ∂μG
  let R : ℝ → ℝ := fun τ ↦ ∫ z : Fin D → ℝ, Af (x + τ • v + (σ₀ * √τ) • WithLp.toLp 2 z) ∂μG
  have hQ_cont : Continuous Q := MeasureTheory.continuous_of_dominated
    (fun _ ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable) (bound := fun _ ↦ C₀)
    (fun _ ↦ ae_of_all _ fun _ ↦ hC₀ _) (integrable_const C₀)
    (ae_of_all _ fun _ ↦ hf.continuous.comp (by fun_prop))
  have hR_cont : Continuous R := MeasureTheory.continuous_of_dominated
    (fun _ ↦ (hAf_cont.comp (by fun_prop)).aestronglyMeasurable) (bound := fun _ ↦ CA)
    (fun _ ↦ ae_of_all _ fun _ ↦ hCA _) (integrable_const CA)
    (ae_of_all _ fun _ ↦ hAf_cont.comp (by fun_prop))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
    hQ_cont.continuousOn (fun s hs ↦ hasDerivAt_gaussian_expectation x v σ₀ hf hcs hs.1)
    (hR_cont.intervalIntegrable 0 (t : ℝ))
  have hQ_t : Q (t : ℝ) = ∫ ω, f (driftedIsotropicBrownian x v σ₀ B t ω) ∂P :=
    (integral_driftedIsotropicBrownian_eq_pi_gaussian hBp x v σ₀ t hf.continuous).symm
  have hQ_0 : Q 0 = f x := by dsimp [Q]; simp
  rw [← hQ_t, ← hQ_0, ← hftc]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  have hs_nn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
  have hR_s := integral_driftedIsotropicBrownian_eq_pi_gaussian hBp x v σ₀ s.toNNReal hAf_cont
  dsimp only [R, Af, isotropicDiffusionOp] at hR_s ⊢; rw [hR_s, hs_nn]

/-- Set-integral (`Icc 0 t`) form of the deterministic-time Dynkin expectation identity. -/
theorem integral_driftedIsotropicBrownian_sub_eq_Icc {D : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ} (hB : IsIndepBrownian B P)
    (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) (t : ℝ≥0) :
    ∫ ω, f (driftedIsotropicBrownian x v σ₀ B t ω) ∂P - f x =
      ∫ s in Icc (0 : ℝ) (t : ℝ),
        (∫ ω, isotropicDiffusionOp v σ₀ f (driftedIsotropicBrownian x v σ₀ B s.toNNReal ω) ∂P) := by
  rw [integral_driftedIsotropicBrownian_sub_eq hB x v σ₀ hf hcs t,
    intervalIntegral.integral_of_le t.coe_nonneg, setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Sample-path integral form of the deterministic-time Dynkin identity:
`E^x[f(X_t)] = f(x) + E^x[∫_0^t A f(X_s) ds]` for `B` with continuous paths and `f ∈ C²_c(ℝ^D)`. -/
theorem integral_driftedIsotropicBrownian_eq_add_integral {D : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ} (hB : IsIndepBrownian B P)
    (hcont : ∀ i ω, Continuous (B i · ω)) (hmeas : ∀ i t, Measurable (B i t))
    (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) (t : ℝ≥0) :
    ∫ ω, f (driftedIsotropicBrownian x v σ₀ B t ω) ∂P =
      f x + ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ),
        isotropicDiffusionOp v σ₀ f (driftedIsotropicBrownian x v σ₀ B s.toNNReal ω)) ∂P := by
  have := hB.toIsIndepPreBrownian.isProbabilityMeasure
  let Af : EuclideanSpace ℝ (Fin D) → ℝ := isotropicDiffusionOp v σ₀ f
  obtain ⟨hAf_cont, hAf_cs⟩ := cont_and_cs_isotropicDiffusionOp' v σ₀ hf hcs
  obtain ⟨CA, hCA⟩ := hAf_cont.bounded_above_of_compact_support hAf_cs
  let Γ : Ω → Fin D → C(ℝ≥0, ℝ) := fun ω i ↦ ⟨fun r ↦ B i r ω, hcont i ω⟩
  have hΓ_meas : Measurable Γ :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun r ↦ hmeas i r
  have hm_joint : Measurable (fun p : ℝ × Ω ↦
      Af (driftedIsotropicBrownian x v σ₀ B p.1.toNNReal p.2)) := by
    have hev : Measurable (fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2) := continuous_eval.measurable
    have heq : (fun p : ℝ × Ω ↦ driftedIsotropicBrownian x v σ₀ B p.1.toNNReal p.2) =
        fun p : ℝ × Ω ↦ x + (p.1.toNNReal : ℝ) • v +
          σ₀ • WithLp.toLp 2 (fun i ↦ Γ p.2 i p.1.toNNReal) := by
      ext ⟨s, ω⟩ i; simp [driftedIsotropicBrownian_apply, Γ]
    rw [show (fun p : ℝ × Ω ↦ Af (driftedIsotropicBrownian x v σ₀ B p.1.toNNReal p.2)) =
        Af ∘ (fun p : ℝ × Ω ↦ driftedIsotropicBrownian x v σ₀ B p.1.toNNReal p.2) from rfl, heq]
    refine hAf_cont.measurable.comp
      ((measurable_const.add ((measurable_real_toNNReal.comp measurable_fst).coe_nnreal_real.smul
        measurable_const)).add (((PiLp.continuous_toLp 2 _).measurable.comp
          (Measurable.of_eval fun i ↦ hev.comp
            (((measurable_pi_apply i).comp (hΓ_meas.comp measurable_snd)).prodMk
              (measurable_real_toNNReal.comp measurable_fst)))).const_smul σ₀))
  have hint_prod : Integrable (Function.uncurry fun s ω ↦
      Af (driftedIsotropicBrownian x v σ₀ B s.toNNReal ω))
      ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod P) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact Integrable.of_bound hm_joint.aestronglyMeasurable CA (ae_of_all _ fun _ ↦ hCA _)
  have hswap := integral_integral_swap hint_prod
  simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
  rw [← hswap, ← intervalIntegral.integral_of_le t.coe_nonneg,
    ← integral_driftedIsotropicBrownian_sub_eq hB x v σ₀ hf hcs t]
  ring

/-- Semigroup rate-of-increment generator limit:
`lim_{t → 0⁺} ((T_t f)(x) - f(x)) / t = isotropicDiffusionOp v σ₀ f x` for `f ∈ C²_c(ℝ^D)`. -/
theorem tendsto_diffusionSemigroup_generator {D : ℕ} (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    Tendsto (fun t : ℝ ↦ (diffusionSemigroup v σ₀ t.toNNReal f x - f x) / t)
      (𝓝[>] 0) (𝓝 (isotropicDiffusionOp v σ₀ f x)) := by
  let μG : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  let Af : EuclideanSpace ℝ (Fin D) → ℝ := isotropicDiffusionOp v σ₀ f
  obtain ⟨hAf_cont, hAf_cs⟩ := cont_and_cs_isotropicDiffusionOp' v σ₀ hf hcs
  obtain ⟨C₀, hC₀⟩ := hf.continuous.bounded_above_of_compact_support hcs
  obtain ⟨CA, hCA⟩ := hAf_cont.bounded_above_of_compact_support hAf_cs
  let Q : ℝ → ℝ := fun s ↦ ∫ z : Fin D → ℝ, f (x + s • v + (σ₀ * √s) • WithLp.toLp 2 z) ∂μG
  let R : ℝ → ℝ := fun s ↦ ∫ z : Fin D → ℝ, Af (x + s • v + (σ₀ * √s) • WithLp.toLp 2 z) ∂μG
  have hQ_cont : Continuous Q := MeasureTheory.continuous_of_dominated
    (fun _ ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable) (bound := fun _ ↦ C₀)
    (fun _ ↦ ae_of_all _ fun _ ↦ hC₀ _) (integrable_const C₀)
    (ae_of_all _ fun _ ↦ hf.continuous.comp (by fun_prop))
  have hR_cont : Continuous R := MeasureTheory.continuous_of_dominated
    (fun _ ↦ (hAf_cont.comp (by fun_prop)).aestronglyMeasurable) (bound := fun _ ↦ CA)
    (fun _ ↦ ae_of_all _ fun _ ↦ hCA _) (integrable_const CA)
    (ae_of_all _ fun _ ↦ hAf_cont.comp (by fun_prop))
  have hQ0 : Q 0 = f x := by dsimp [Q]; simp
  have hR0 : R 0 = Af x := by dsimp [R]; simp
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hR_close⟩ :=
    Metric.continuousAt_iff.mp (hR_cont.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_nn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht_pos.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
    hQ_cont.continuousOn (fun s hs ↦ hasDerivAt_gaussian_expectation x v σ₀ hf hcs hs.1)
    (hR_cont.intervalIntegrable 0 t)
  have hsem_eq : diffusionSemigroup v σ₀ t.toNNReal f x = Q t := by
    simp [diffusionSemigroup, Q, ht_nn, μG]
  rw [hsem_eq, ← hQ0, ← hftc, Real.dist_eq]
  have hsub : (∫ s in (0 : ℝ)..t, R s) / t - Af x = t⁻¹ * ∫ s in (0 : ℝ)..t, (R s - R 0) := by
    rw [intervalIntegral.integral_sub (hR_cont.intervalIntegrable 0 t) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hR0]; field_simp [ht_pos.ne']
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
  have hbnd : |∫ s in (0 : ℝ)..t, (R s - R 0)| ≤ (ε / 2) * t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (f := fun s ↦ R s - R 0) (C := ε / 2) fun s hs ↦ by
        rw [uIoc_of_le ht_pos.le] at hs
        have hdist : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans_lt ht.2
        rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hR_close hdist).le
    rwa [Real.norm_eq_abs, sub_zero, abs_of_pos ht_pos] at h
  calc t⁻¹ * |∫ s in (0 : ℝ)..t, (R s - R 0)|
      ≤ t⁻¹ * ((ε / 2) * t) := mul_le_mul_of_nonneg_left hbnd (inv_pos.mpr ht_pos).le
    _ = ε / 2 := by field_simp [ht_pos.ne']
    _ < ε := half_lt_self hε

/-- Infinitesimal generator limit:
`lim_{t → 0⁺} (E^x[f(X_t)] - f(x)) / t = isotropicDiffusionOp v σ₀ f x` for `C²` compactly
supported `f`. -/
theorem tendsto_driftedIsotropicBrownian_generator {D : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ} (hB : IsIndepBrownian B P)
    (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    Tendsto (fun t : ℝ ↦
        (∫ ω, f (x + t • v + σ₀ • euclideanDisplacedProcess 0 B t.toNNReal ω) ∂P - f x) / t)
      (𝓝[>] 0) (𝓝 (isotropicDiffusionOp v σ₀ f x)) := by
  refine (tendsto_diffusionSemigroup_generator x v σ₀ hf hcs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht_nn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  rw [diffusionSemigroup_eq_expectation hB.toIsIndepPreBrownian v σ₀ t.toNNReal hf.continuous x]
  congr 2; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; congr 1; ext i; simp [ht_nn]

end GeneratorFramework

section EllipticDirichletBVP

/-- Classical solution predicate for the elliptic Dirichlet BVP: `ϕ` is continuous on `closure U`,
satisfies `isotropicDiffusionOp v σ₀ ϕ x = 0` for `x ∈ U`, and matches the prescribed boundary data
`ϕ y = g y` for `y ∈ frontier U`. -/
def SolvesEllipticDirichletBVP {D : ℕ} (U : Set (EuclideanSpace ℝ (Fin D)))
    (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) (g ϕ : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  ContinuousOn ϕ (closure U) ∧ (∀ x ∈ U, isotropicDiffusionOp v σ₀ ϕ x = 0) ∧
    (∀ y ∈ frontier U, ϕ y = g y)

@[simp, grind =]
theorem solvesEllipticDirichletBVP_iff {D : ℕ} (U : Set (EuclideanSpace ℝ (Fin D)))
    (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) (g ϕ : EuclideanSpace ℝ (Fin D) → ℝ) :
    SolvesEllipticDirichletBVP U v σ₀ g ϕ ↔ ContinuousOn ϕ (closure U) ∧
      (∀ x ∈ U, isotropicDiffusionOp v σ₀ ϕ x = 0) ∧ (∀ y ∈ frontier U, ϕ y = g y) := Iff.rfl

/-- Outward-normal directional derivative `∂G(x, y) / ∂n_y = fderiv ℝ (G x) y (normalVec y)` of a
two-point Green kernel `G` with respect to its boundary argument `y`. -/
def greenNormalDeriv {D : ℕ} (G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (normalVec : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x y : EuclideanSpace ℝ (Fin D)) : ℝ := fderiv ℝ (G x) y (normalVec y)

theorem greenNormalDeriv_def {D : ℕ}
    (G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (normalVec : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) :
    greenNormalDeriv G normalVec = fun x y ↦ fderiv ℝ (G x) y (normalVec y) := rfl

@[simp, grind =]
theorem greenNormalDeriv_apply {D : ℕ}
    (G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (normalVec : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x y : EuclideanSpace ℝ (Fin D)) :
    greenNormalDeriv G normalVec x y = fderiv ℝ (G x) y (normalVec y) := rfl

/-- Unit outward normal `[0, …, 0, -1]ᵀ ∈ ℝ^{d+1}` of the upper half-space `channelHalfSpace d`
along the absorbing hyperplane `rxHyperplane d`. -/
def halfSpaceOutwardNormal (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) := joinAmbient 0 (-1)

theorem halfSpaceOutwardNormal_def (d : ℕ) : halfSpaceOutwardNormal d = joinAmbient 0 (-1) := rfl

@[simp, grind =]
theorem parallelPart_halfSpaceOutwardNormal (d : ℕ) :
    parallelPart (halfSpaceOutwardNormal d) = 0 := parallelPart_joinAmbient 0 (-1)

@[simp, grind =]
theorem verticalPart_halfSpaceOutwardNormal (d : ℕ) :
    verticalPart (halfSpaceOutwardNormal d) = -1 := verticalPart_joinAmbient 0 (-1)

end EllipticDirichletBVP

end Papers.arxiv_2306_08353
end

