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

public import Papers.arxiv_2310_05792.Setup
public import Papers.arxiv_2310_05792.AuxiliaryLemmas
public import Mathlib.Probability.Moments.Variance

import Papers.arxiv_2310_05792.ModelAndExamples
import Papers.arxiv_2310_05792.ProbTVBounds
import PaperLib.Probability.Coupling.DoeblinMinorization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Two-Point Zeroth-Order Gradient Estimators, Bias, and Variance Lower Bounds

This module formalizes Section 4.1 of Haitong Liu, Qiang Li, and Hoi-To
Wai, *Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data*
(`arXiv:2310.05792v4`), analyzing the single-sample two-point estimator `twoPointEstI` and the
decoupled two-sample two-point estimator `twoPointEstII` under standard Lean axioms.

## Main declarations

* **Two-point gradient estimators, unbiasedness, and performative bias**:
  `Papers.arxiv_2310_05792.twoPointEstI`,
  `Papers.arxiv_2310_05792.twoPointEstII`,
  `Papers.arxiv_2310_05792.expected_twoPointEstI_eq_gradient_smoothedPerfRisk_of_const`,
  `Papers.arxiv_2310_05792.expected_twoPointEstI_eq_gradient_smoothedPerfRisk_sub`,
  `Papers.arxiv_2310_05792.exists_biased_twoPointEstI`,
  `Papers.arxiv_2310_05792.expected_twoPointEstII_eq_gradient_smoothedPerfRisk`.
* **Second-moment lower bounds and unguarded `(3 / 2)` counterexample**:
  `Papers.arxiv_2310_05792.add_sq_ge_three_fourths_sub_three`,
  `Papers.arxiv_2310_05792.integral_sub_sq_eq_variance_add_variance`,
  `Papers.arxiv_2310_05792.variance_add_variance_le_integral_sub_sq`,
  `Papers.arxiv_2310_05792.variance_le_integral_sub_sq`,
  `Papers.arxiv_2310_05792.expected_norm_sq_twoPointEstII_ge`,
  `Papers.arxiv_2310_05792.expected_norm_sq_twoPointEstII_ge_three_halves`,
  `Papers.arxiv_2310_05792.expected_norm_sq_twoPointEstII_ge_of_lipschitz`,
  `Papers.arxiv_2310_05792.expected_norm_sq_twoPointEstII_ge_three_halves_of_lipschitz`,
  `Papers.arxiv_2310_05792.counterexample_twoPointEstII_three_halves`.

## Source correspondence

Read against `arXiv:2310.05792v4`:

* `proof_outline.tex`, Section 4.1, lines 156–168:
  `twoPointEstI`, `twoPointEstII`,
  `expected_twoPointEstI_eq_gradient_smoothedPerfRisk_of_const`,
  `expected_twoPointEstI_eq_gradient_smoothedPerfRisk_of_forall_eq`.
* `proof_outline.tex`, lines 169–171:
  `expected_twoPointEstI_eq_gradient_smoothedPerfRisk_sub`,
  `exists_biased_twoPointEstI`,
  `expected_twoPointEstII_eq_gradient_smoothedPerfRisk`.
* `proof_outline.tex`, lines 173–180:
  `add_sq_ge_three_fourths_sub_three`,
  `integral_sub_sq_eq_variance_add_variance`,
  `expected_norm_sq_twoPointEstII_ge`,
  `expected_norm_sq_twoPointEstII_ge_three_halves`,
  `expected_norm_sq_twoPointEstII_ge_of_lipschitz`,
  `expected_norm_sq_twoPointEstII_ge_three_halves_of_lipschitz`,
  `counterexample_twoPointEstII_three_halves`.

## Formalization Notes

* In `proof_outline.tex` lines 173–178, the second-moment bound for `g_{2pt-II}` evaluates
  `𝔼[(ℓ(θ; Z₁) - ℓ(θ; Z₂))²]` with `Z₁ ~ Π_{θ + δu}` and `Z₂ ~ Π_θ` as `2 Var[ℓ(θ; Z)]`,
  implicitly equating `Var[ℓ(θ; Z₁) | Z₁ ~ Π_{θ + δu}]` with `Var[ℓ(θ; Z₂) | Z₂ ~ Π_θ]`.
  For `δ > 0`, the exact identity is `Var[ℓ θ; D (θ + δ • u)] + Var[ℓ θ; D θ] + (𝔼₁ - 𝔼₂)²`,
  so assuming only `σ² ≤ Var[ℓ θ; D θ]` unconditionally yields `(3 / 4) * σ² * d² / δ² - 3 μ² d²`
  (`expected_norm_sq_twoPointEstII_ge`), whereas without a uniform variance lower bound on the
  `δ`-sphere the `(3 / 2)` inequality fails even under all standing smoothness, boundedness,
  Lipschitz, and geometric-mixing assumptions (`counterexample_twoPointEstII_three_halves`).
  Additionally assuming `σ² ≤ Var[ℓ θ; D (θ + δ • u)]` on the unit sphere recovers
  `(3 / 2) * σ² * d² / δ² - 3 μ² d²` (`expected_norm_sq_twoPointEstII_ge_three_halves`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization Performative
  ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 1. Section 4.1 Two-Point Estimators, Unbiasedness, and Performative Bias -/

section TwoPointEstimators

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

omit [MeasurableSpace Z] in
/-- Single-sample two-point zeroth-order gradient estimator
`g_{2pt-I}(θ; u, z) = (d / δ) • ((ℓ(θ + δ • u; z) - ℓ(θ; z)) • u)`. -/
def twoPointEstI (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : Z) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / δ) • ((ℓ (θ + δ • u) z - ℓ θ z) • u)

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `twoPointEstI`. -/
theorem twoPointEstI_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : Z) :
    twoPointEstI ℓ δ θ u z = ((d : ℝ) / δ) • ((ℓ (θ + δ • u) z - ℓ θ z) • u) := by rfl

omit [MeasurableSpace Z] in
/-- At query radius `δ = 0`, `twoPointEstI` evaluates to `0`. -/
@[simp, grind =]
theorem twoPointEstI_zero_radius (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : Z) :
    twoPointEstI ℓ 0 θ u z = 0 := by simp [twoPointEstI_def]

omit [MeasurableSpace Z] in
/-- Decomposition of `twoPointEstI` in terms of `onePointGradEst`. -/
theorem twoPointEstI_eq_onePointGradEst_sub (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z : Z) :
    twoPointEstI ℓ δ θ u z =
      onePointGradEst ℓ δ θ u z - ((d : ℝ) / δ) • (ℓ θ z • u) := by
  rw [twoPointEstI_def, onePointGradEst_def, sub_smul, smul_sub]

omit [MeasurableSpace Z] in
/-- Two-sample two-point zeroth-order gradient estimator
`g_{2pt-II}(θ; u, z₁, z₂) = (d / δ) • ((ℓ(θ + δ • u; z₁) - ℓ(θ; z₂)) • u)`. -/
def twoPointEstII (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z₁ z₂ : Z) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / δ) • ((ℓ (θ + δ • u) z₁ - ℓ θ z₂) • u)

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `twoPointEstII`. -/
theorem twoPointEstII_def (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z₁ z₂ : Z) :
    twoPointEstII ℓ δ θ u z₁ z₂ = ((d : ℝ) / δ) • ((ℓ (θ + δ • u) z₁ - ℓ θ z₂) • u) := by rfl

omit [MeasurableSpace Z] in
/-- At query radius `δ = 0`, `twoPointEstII` evaluates to `0`. -/
@[simp, grind =]
theorem twoPointEstII_zero_radius (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z₁ z₂ : Z) :
    twoPointEstII ℓ 0 θ u z₁ z₂ = 0 := by simp [twoPointEstII_def]

omit [MeasurableSpace Z] in
/-- Decomposition of `twoPointEstII` in terms of `onePointGradEst`. -/
theorem twoPointEstII_eq_onePointGradEst_sub (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z₁ z₂ : Z) :
    twoPointEstII ℓ δ θ u z₁ z₂ =
      onePointGradEst ℓ δ θ u z₁ - ((d : ℝ) / δ) • (ℓ θ z₂ • u) := by
  rw [twoPointEstII_def, onePointGradEst_def, sub_smul, smul_sub]

omit [MeasurableSpace Z] in
/-- Exact squared Euclidean norm of `twoPointEstII` for unit directions `‖u‖ = 1`. -/
theorem norm_twoPointEstII_sq_eq (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z₁ z₂ : Z) (hu : ‖u‖ = 1) :
    ‖twoPointEstII ℓ δ θ u z₁ z₂‖ ^ 2 =
      ((d : ℝ) / δ) ^ 2 * (ℓ (θ + δ • u) z₁ - ℓ θ z₂) ^ 2 := by
  rw [twoPointEstII_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    hu, mul_one, mul_pow, sq_abs, sq_abs]

private lemma nontrivial_euclideanSpace_fin (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single 0 (1 : ℝ), 0, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp 0) h
    simp at h0⟩⟩

private lemma integrable_sphere_of_continuous {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → F} (hf : Continuous f) :
    Integrable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).exists_bound_of_continuousOn
      hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun u ↦ hC u trivial)

private lemma inner_twoPointEstI_eq {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {μ : Measure Z} {G : ℝ} (hG : HasBoundedLoss ℓ G) [IsProbabilityMeasure μ]
    (δ : ℝ) (θ u : EuclideanSpace ℝ (Fin d)) :
    ∫ z, twoPointEstI ℓ δ θ u z ∂μ =
      (∫ z, onePointGradEst ℓ δ θ u z ∂μ) - (((d : ℝ) / δ) * ∫ z, ℓ θ z ∂μ) • u := by
  have h1 : Integrable (fun z ↦ onePointGradEst ℓ δ θ u z) μ :=
    integrable_onePointGradEst δ θ u (hG.integrable (θ + δ • u) μ)
  let cL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (((d : ℝ) / δ) • u)
  have h2_eq : (fun z ↦ ((d : ℝ) / δ) • (ℓ θ z • u)) = fun z ↦ cL (ℓ θ z) := by
    ext z; simp [cL, smul_comm ((d : ℝ) / δ)]
  have h2 : Integrable (fun z ↦ ((d : ℝ) / δ) • (ℓ θ z • u)) μ := by
    rw [h2_eq]; exact cL.integrable_comp (hG.integrable θ μ)
  have hfun : (fun z ↦ twoPointEstI ℓ δ θ u z) =
      fun z ↦ onePointGradEst ℓ δ θ u z - ((d : ℝ) / δ) • (ℓ θ z • u) :=
    funext fun z ↦ twoPointEstI_eq_onePointGradEst_sub ℓ δ θ u z
  rw [hfun, integral_sub h1 h2, h2_eq, cL.integral_comp_comm (hG.integrable θ μ)]
  simp only [cL, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul]
  rw [mul_comm]

/-- **Exact performative bias decomposition of `twoPointEstI`**: under `HasBoundedLoss ℓ G`,
`HasLipschitzDistMap D L₁`, continuous `perfRisk ℓ D`, and `0 < δ`, the expectation of
`twoPointEstI` equals `gradient (smoothedPerfRisk ℓ D δ) θ` minus the performative shift bias
`∫ u, ((d / δ) * decoupledPerfRisk ℓ D θ (θ + δ • u)) • u ∂uniformSphereMeasure`. -/
theorem expected_twoPointEstI_eq_gradient_smoothedPerfRisk_sub
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    [∀ θ', IsProbabilityMeasure (D θ')] [NeZero d] {δ G L₁ : ℝ}
    (hδ : 0 < δ) (hcont : Continuous (perfRisk ℓ D))
    (hG : HasBoundedLoss ℓ G) (hDist : HasLipschitzDistMap D L₁)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z, twoPointEstI ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      gradient (smoothedPerfRisk ℓ D δ) θ -
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (((d : ℝ) / δ) *
            decoupledPerfRisk ℓ D θ (θ + δ • (u : EuclideanSpace ℝ (Fin d)))) •
            (u : EuclideanSpace ℝ (Fin d))
          ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have := nontrivial_euclideanSpace_fin d
  have := isProbabilityMeasure_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin d))
  have hinner (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ∫ z, twoPointEstI ℓ δ θ u.1 z ∂(D (θ + δ • u.1)) =
        (∫ z, onePointGradEst ℓ δ θ u.1 z ∂(D (θ + δ • u.1))) -
          (((d : ℝ) / δ) * decoupledPerfRisk ℓ D θ (θ + δ • u.1)) • u.1 := by
    rw [inner_twoPointEstI_eq hG δ θ u.1, ← decoupledPerfRisk_def]
  have hf1_eq : (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫ z, onePointGradEst ℓ δ θ u.1 z ∂(D (θ + δ • u.1))) =
      fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ((d : ℝ) / δ) • (perfRisk ℓ D (θ + δ • u.1) • u.1) :=
    funext fun u ↦ integral_onePointGradEst_eq δ θ u.1 (hG.integrable (θ + δ • u.1) _)
  have hf1_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫ z, onePointGradEst ℓ δ θ u.1 z ∂(D (θ + δ • u.1))) := by
    rw [hf1_eq]; fun_prop
  have hdec_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ decoupledPerfRisk ℓ D θ v) := by
    let K : ℝ≥0 := ⟨2 * G * L₁, by have := hG.pos; have := hDist.pos; positivity⟩
    refine (LipschitzWith.of_dist_le_mul (K := K) fun v₁ v₂ ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, decoupledPerfRisk_def, decoupledPerfRisk_def]
    calc
      |∫ z, ℓ θ z ∂(D v₁) - ∫ z, ℓ θ z ∂(D v₂)|
          ≤ 2 * G * probTvDist (D v₁) (D v₂) := hG.abs_integral_sub_integral_le θ (D v₁) (D v₂)
      _ ≤ 2 * G * (L₁ * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left (hDist.probTvDist_le v₁ v₂) (mul_nonneg zero_le_two hG.nonneg)
      _ = (K : ℝ) * ‖v₁ - v₂‖ := by
          change 2 * G * (L₁ * ‖v₁ - v₂‖) = (2 * G * L₁) * ‖v₁ - v₂‖; ring
  have hf2_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (((d : ℝ) / δ) * decoupledPerfRisk ℓ D θ (θ + δ • u.1)) • u.1) := by fun_prop
  simp_rw [hinner]
  rw [integral_sub (integrable_sphere_of_continuous hf1_cont)
      (integrable_sphere_of_continuous hf2_cont),
    expected_onePointGradEst_eq_gradient_smoothedPerfRisk_of_hasBoundedLoss hδ hcont hG θ]

/-- **Unbiasedness of `twoPointEstI` for decision-independent distributions**: when `D₀` is a
constant probability measure, `0 < δ`, `perfRisk ℓ (fun _ ↦ D₀)` is continuous, and
`HasBoundedLoss ℓ G`, the expectation of `twoPointEstI` over `u ~ Unif(S^{d-1})` and `z ~ D₀`
equals `gradient (smoothedPerfRisk ℓ (fun _ ↦ D₀) δ) θ`. -/
theorem expected_twoPointEstI_eq_gradient_smoothedPerfRisk_of_const
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D₀ : Measure Z} [IsProbabilityMeasure D₀]
    [NeZero d] {δ G : ℝ} (hδ : 0 < δ)
    (hcont : Continuous (perfRisk ℓ (fun _ ↦ D₀))) (hG : HasBoundedLoss ℓ G)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z, twoPointEstI ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z ∂D₀)
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      gradient (smoothedPerfRisk ℓ (fun _ ↦ D₀) δ) θ := by
  have hDist0 : HasLipschitzDistMap (fun _ : EuclideanSpace ℝ (Fin d) ↦ D₀) 1 := by
    rw [hasLipschitzDistMap_iff]
    exact ⟨one_pos, fun v₁ v₂ ↦ (probTvDist_le_iff D₀ D₀).mpr fun A _ ↦ by
      rw [sub_self, abs_zero, one_mul]; exact norm_nonneg _⟩
  have hsub := expected_twoPointEstI_eq_gradient_smoothedPerfRisk_sub
    (D := fun _ ↦ D₀) hδ hcont hG hDist0 θ
  simpa [decoupledPerfRisk_def, integral_smul, integral_coe_uniformSphereMeasure] using hsub

/-- Constant-map corollary of `expected_twoPointEstI_eq_gradient_smoothedPerfRisk_of_const` stated
with an explicit map `D` satisfying `∀ θ', D θ' = D₀`. -/
theorem expected_twoPointEstI_eq_gradient_smoothedPerfRisk_of_forall_eq
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {D₀ : Measure Z} [IsProbabilityMeasure D₀] [NeZero d] {δ G : ℝ}
    (hD : ∀ θ', D θ' = D₀) (hδ : 0 < δ) (hcont : Continuous (perfRisk ℓ D))
    (hG : HasBoundedLoss ℓ G) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z, twoPointEstI ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      gradient (smoothedPerfRisk ℓ D δ) θ := by
  have hDeq : D = fun _ ↦ D₀ := funext hD
  subst hDeq
  exact expected_twoPointEstI_eq_gradient_smoothedPerfRisk_of_const hδ hcont hG θ

private lemma two_div_pi_mul_sq_le_sin_mul {t : ℝ} (ht : |t| ≤ 1) :
    (2 / Real.pi) * t ^ 2 ≤ Real.sin t * t := by
  have habs := abs_le.mp ht
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  rcases le_or_gt 0 t with h0 | h0
  · have hs : (2 / Real.pi) * t ≤ Real.sin t := Real.mul_le_sin h0 (by linarith)
    calc
      (2 / Real.pi) * t ^ 2 = ((2 / Real.pi) * t) * t := by ring
      _ ≤ Real.sin t * t := mul_le_mul_of_nonneg_right hs h0
  · have hs : Real.sin t ≤ (2 / Real.pi) * t := Real.sin_le_mul (by linarith) h0.le
    calc
      (2 / Real.pi) * t ^ 2 = ((2 / Real.pi) * t) * t := by ring
      _ ≤ Real.sin t * t := mul_le_mul_of_nonpos_right hs h0.le

/-- **Biasedness of `twoPointEstI` under decision-dependent distributions**: for every dimension
`d ≥ 1`, there exist a smooth bounded Lipschitz loss `ℓ`, a Lipschitz decision-dependent
distribution map `D`, and a geometrically mixing smooth Markov kernel `T` satisfying all standing
Assumptions 3.1–3.5 and E.1 together with `δ > 0` and `θ` such that the expectation of
`twoPointEstI` over `u ~ Unif(S^{d-1})` and `z ~ D(θ + δ • u)` is strictly biased away from
`gradient (smoothedPerfRisk ℓ D δ) θ`. -/
theorem exists_biased_twoPointEstI (d : ℕ) [NeZero d] :
    ∃ (ℓ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (D : EuclideanSpace ℝ (Fin d) → Measure ℝ)
      (T : EuclideanSpace ℝ (Fin d) → Kernel ℝ ℝ)
      (L G L₁ ρ M L₂ L₀ δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)),
      (∀ θ', IsProbabilityMeasure (D θ')) ∧
      0 < L ∧ IsSmoothPerfRisk ℓ D L ∧
      0 < G ∧ HasBoundedLoss ℓ G ∧
      0 < L₁ ∧ HasLipschitzDistMap D L₁ ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < M ∧ HasGeometricMixing T D ρ M ∧
      0 < L₂ ∧ HasSmoothKernel T L₂ ∧
      0 < L₀ ∧ HasLipschitzLoss ℓ L₀ ∧
      0 < δ ∧
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ z, twoPointEstI ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z
            ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
          ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ≠
        gradient (smoothedPerfRisk ℓ D δ) θ := by
  have := nontrivial_euclideanSpace_fin d
  have := isProbabilityMeasure_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin d))
  refine ⟨intendedLoss d, intendedDistMap d, intendedKernel d,
    5 / 4, 2, 1 / 4, 1 / 2, 1, 1 / 8, 1, 1, 0,
    isProbabilityMeasure_intendedDistMap d,
    by norm_num, isSmoothPerfRisk_intended d,
    by norm_num, hasBoundedLoss_intended d,
    by norm_num, hasLipschitzDistMap_intended d,
    by norm_num, by norm_num, by norm_num, hasGeometricMixing_intended d,
    by norm_num, hasSmoothKernel_intended d,
    by norm_num, hasLipschitzLoss_intended d,
    one_pos, ?_⟩
  rw [expected_twoPointEstI_eq_gradient_smoothedPerfRisk_sub one_pos
    (isSmoothPerfRisk_intended d).continuous (hasBoundedLoss_intended d)
    (hasLipschitzDistMap_intended d) 0]
  intro heq
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let Bfn : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) := fun u ↦
    (((d : ℝ) / 1) *
      decoupledPerfRisk (intendedLoss d) (intendedDistMap d) 0 (0 + (1 : ℝ) • u.1)) • u.1
  have hB : ∫ u, Bfn u ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) = 0 :=
    sub_eq_self.mp heq
  have hc0 : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ u.1.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin d)).continuous.comp continuous_subtype_val
  have hB_cont : Continuous Bfn := by
    have heq_fn : Bfn = fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ((d : ℝ) * (1 + (1 / 2 + (1 / 4) * Real.sin (u.1.ofLp 0)) * Real.sin 1)) • u.1 := by
      ext u i; simp [Bfn, decoupledPerfRisk_intended_apply]
    rw [heq_fn]; fun_prop
  have hproj := congrArg (innerSL ℝ e0) hB
  rw [map_zero, ← (innerSL ℝ e0).integral_comp_comm (integrable_sphere_of_continuous hB_cont)]
    at hproj
  have hfun_eq : (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ (innerSL ℝ e0) (Bfn u)) =
      fun u ↦ ((d : ℝ) * (1 + (1 / 2) * Real.sin 1)) * ⟪e0, u.1⟫ +
        ((d : ℝ) * (1 / 4) * Real.sin 1) * (Real.sin (u.1.ofLp 0) * (u.1.ofLp 0)) := by
    ext u
    have hu0 : ⟪e0, u.1⟫ = u.1.ofLp 0 := by simp [e0, EuclideanSpace.inner_single_left]
    simp only [Bfn, innerSL_apply_apply, zero_add, one_smul, div_one, real_inner_smul_right,
      decoupledPerfRisk_intended_apply, PiLp.zero_apply, Real.cos_zero, hu0]
    ring
  rw [hfun_eq] at hproj
  have hg1 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ((d : ℝ) * (1 + (1 / 2) * Real.sin 1)) * ⟪e0, u.1⟫)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    integrable_sphere_of_continuous (by fun_prop)
  have hg2 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ((d : ℝ) * (1 / 4) * Real.sin 1) * (Real.sin (u.1.ofLp 0) * (u.1.ofLp 0)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    integrable_sphere_of_continuous (by fun_prop)
  rw [integral_add hg1 hg2, integral_const_mul, integral_const_mul] at hproj
  have hg1_zero : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪e0, u.1⟫
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) = 0 := by
    have := (innerSL ℝ e0).integral_comp_comm
      (integrable_sphere_of_continuous (f := fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        u.1) continuous_subtype_val)
    simpa [integral_coe_uniformSphereMeasure] using this
  rw [hg1_zero, mul_zero, zero_add] at hproj
  have hlow_fn : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (2 / Real.pi) * (⟪e0, u.1⟫ * ⟪e0, u.1⟫))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    integrable_sphere_of_continuous (by fun_prop)
  have hsin_int : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      Real.sin (u.1.ofLp 0) * (u.1.ofLp 0))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    integrable_sphere_of_continuous (by fun_prop)
  have hmono := integral_mono hlow_fn hsin_int fun u ↦ by
    dsimp only
    have hu0 : ⟪e0, u.1⟫ = u.1.ofLp 0 := by simp [e0, EuclideanSpace.inner_single_left]
    rw [hu0, ← sq]
    refine two_div_pi_mul_sq_le_sin_mul ?_
    calc
      |u.1.ofLp 0| ≤ ‖u.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u.1 0
      _ = 1 := norm_eq_of_mem_sphere u
  rw [integral_const_mul, integral_inner_mul_inner_uniformSphereMeasure e0 e0,
    finrank_euclideanSpace_fin, real_inner_self_eq_norm_sq,
    show ‖e0‖ = 1 by simp [e0], one_pow] at hmono
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hint_pos : 0 < ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Real.sin (u.1.ofLp 0) * (u.1.ofLp 0)
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    lt_of_lt_of_le (by positivity) hmono
  have hprod_pos : 0 < ((d : ℝ) * (1 / 4) * Real.sin 1) *
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Real.sin (u.1.ofLp 0) * (u.1.ofLp 0)
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by positivity
  linarith

/-- **Unbiasedness of `twoPointEstII` under decision-dependent distributions**: for general `D`
with probability-measure values, `0 < δ`, continuous `perfRisk ℓ D`, and `HasBoundedLoss ℓ G`,
drawing independent samples `z₁ ~ D (θ + δ • u)` and `z₂ ~ D θ` makes `twoPointEstII` an
unbiased estimator of `gradient (smoothedPerfRisk ℓ D δ) θ`. -/
theorem expected_twoPointEstII_eq_gradient_smoothedPerfRisk
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {δ G : ℝ} [∀ θ', IsProbabilityMeasure (D θ')] [NeZero d]
    (hδ : 0 < δ) (hcont : Continuous (perfRisk ℓ D)) (hG : HasBoundedLoss ℓ G)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z₁, (∫ z₂, twoPointEstII ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z₁ z₂ ∂(D θ))
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      gradient (smoothedPerfRisk ℓ D δ) θ := by
  have := nontrivial_euclideanSpace_fin d
  have := isProbabilityMeasure_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin d))
  let L0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦
    (((d : ℝ) / δ) * perfRisk ℓ D θ) • u
  have hz2 (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (z₁ : Z) :
      ∫ z₂, twoPointEstII ℓ δ θ u.1 z₁ z₂ ∂(D θ) =
        onePointGradEst ℓ δ θ u.1 z₁ - L0 u.1 := by
    let cL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (((d : ℝ) / δ) • u.1)
    have h2_eq : (fun z₂ ↦ ((d : ℝ) / δ) • (ℓ θ z₂ • u.1)) = fun z₂ ↦ cL (ℓ θ z₂) := by
      ext z₂; simp [cL, smul_comm ((d : ℝ) / δ)]
    have h2 : Integrable (fun z₂ ↦ ((d : ℝ) / δ) • (ℓ θ z₂ • u.1)) (D θ) := by
      rw [h2_eq]; exact cL.integrable_comp (hG.integrable θ (D θ))
    have hfun : (fun z₂ ↦ twoPointEstII ℓ δ θ u.1 z₁ z₂) =
        fun z₂ ↦ onePointGradEst ℓ δ θ u.1 z₁ - ((d : ℝ) / δ) • (ℓ θ z₂ • u.1) :=
      funext fun z₂ ↦ twoPointEstII_eq_onePointGradEst_sub ℓ δ θ u.1 z₁ z₂
    rw [hfun, integral_sub (integrable_const _) h2, integral_const, probReal_univ, one_smul,
      h2_eq, cL.integral_comp_comm (hG.integrable θ (D θ))]
    simp only [cL, L0, perfRisk_def, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_smul]
    rw [mul_comm]
  have hz1 (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ∫ z₁, (∫ z₂, twoPointEstII ℓ δ θ u.1 z₁ z₂ ∂(D θ)) ∂(D (θ + δ • u.1)) =
        (∫ z₁, onePointGradEst ℓ δ θ u.1 z₁ ∂(D (θ + δ • u.1))) - L0 u.1 := by
    simp_rw [hz2 u]
    have h1 : Integrable (fun z₁ ↦ onePointGradEst ℓ δ θ u.1 z₁) (D (θ + δ • u.1)) :=
      integrable_onePointGradEst δ θ u.1 (hG.integrable (θ + δ • u.1) _)
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul]
  have hf1_eq : (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫ z₁, onePointGradEst ℓ δ θ u.1 z₁ ∂(D (θ + δ • u.1))) =
      fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ((d : ℝ) / δ) • (perfRisk ℓ D (θ + δ • u.1) • u.1) :=
    funext fun u ↦ integral_onePointGradEst_eq δ θ u.1 (hG.integrable (θ + δ • u.1) _)
  have hf1_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫ z₁, onePointGradEst ℓ δ θ u.1 z₁ ∂(D (θ + δ • u.1))) := by rw [hf1_eq]; fun_prop
  have hf2_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ L0 u.1) := by
    dsimp [L0]; fun_prop
  have hf2_int : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, L0 u.1
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) = 0 := by
    change ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (((d : ℝ) / δ) * perfRisk ℓ D θ) • u.1
      ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) = 0
    rw [integral_smul, integral_coe_uniformSphereMeasure, smul_zero]
  simp_rw [hz1]
  rw [integral_sub (integrable_sphere_of_continuous hf1_cont)
      (integrable_sphere_of_continuous hf2_cont), hf2_int, sub_zero]
  exact expected_onePointGradEst_eq_gradient_smoothedPerfRisk_of_hasBoundedLoss hδ hcont hG θ

end TwoPointEstimators

/-! ### 2. Second-Moment and Variance Lower Bounds for `twoPointEstII` -/

section SecondMomentLowerBound

/-- Elementary quadratic inequality `(3 / 4) * x ^ 2 - 3 * y ^ 2 ≤ (x + y) ^ 2`. -/
theorem add_sq_ge_three_fourths_sub_three (x y : ℝ) :
    (3 / 4 : ℝ) * x ^ 2 - 3 * y ^ 2 ≤ (x + y) ^ 2 := by
  nlinarith [sq_nonneg (x / 2 + 2 * y)]

section CrossVariance

variable {Z : Type*} [MeasurableSpace Z]

private lemma integral_sub_const_sq_eq_variance_add {μ : Measure Z} [IsProbabilityMeasure μ]
    {f : Z → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    ∫ z, (f z - c) ^ 2 ∂μ = Var[f; μ] + (μ[f] - c) ^ 2 := by
  have h1 : Integrable (fun z ↦ (f z - μ[f]) ^ 2) μ :=
    (hf.sub (memLp_const μ[f])).integrable_sq
  have h2 : Integrable (fun z ↦ 2 * (μ[f] - c) * (f z - μ[f])) μ :=
    ((hf.integrable one_le_two).sub (integrable_const μ[f])).const_mul (2 * (μ[f] - c))
  have h12 : Integrable (fun z ↦ (f z - μ[f]) ^ 2 + 2 * (μ[f] - c) * (f z - μ[f])) μ :=
    h1.add h2
  have h2_int : ∫ z, 2 * (μ[f] - c) * (f z - μ[f]) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub (hf.integrable one_le_two) (integrable_const μ[f]),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hfun : (fun z ↦ (f z - c) ^ 2) = fun z ↦
      ((f z - μ[f]) ^ 2 + 2 * (μ[f] - c) * (f z - μ[f])) + (μ[f] - c) ^ 2 := by
    ext z; ring
  rw [hfun, integral_add h12 (integrable_const _), integral_add h1 h2, h2_int, add_zero,
    integral_const, probReal_univ, one_smul, ← variance_eq_integral hf.aemeasurable]

/-- **Exact cross-variance identity for independent samples**: for probability measures `μ₁, μ₂`
and `L²` function `f`, `∫ z₁, ∫ z₂, (f z₁ - f z₂) ^ 2 ∂μ₂ ∂μ₁ =
Var[f; μ₁] + Var[f; μ₂] + (μ₁[f] - μ₂[f]) ^ 2`. -/
theorem integral_sub_sq_eq_variance_add_variance {μ₁ μ₂ : Measure Z}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Z → ℝ} (hf₁ : MemLp f 2 μ₁) (hf₂ : MemLp f 2 μ₂) :
    ∫ z₁, ∫ z₂, (f z₁ - f z₂) ^ 2 ∂μ₂ ∂μ₁ =
      Var[f; μ₁] + Var[f; μ₂] + (μ₁[f] - μ₂[f]) ^ 2 := by
  have hinner (z₁ : Z) :
      ∫ z₂, (f z₁ - f z₂) ^ 2 ∂μ₂ = (f z₁ - μ₂[f]) ^ 2 + Var[f; μ₂] := by
    have hcomm : (fun z₂ ↦ (f z₁ - f z₂) ^ 2) = fun z₂ ↦ (f z₂ - f z₁) ^ 2 := by
      ext z₂; ring
    rw [hcomm, integral_sub_const_sq_eq_variance_add hf₂ (f z₁)]; ring
  simp_rw [hinner]
  have hsq : Integrable (fun z₁ ↦ (f z₁ - μ₂[f]) ^ 2) μ₁ :=
    (hf₁.sub (memLp_const μ₂[f])).integrable_sq
  rw [integral_add hsq (integrable_const _),
    integral_sub_const_sq_eq_variance_add hf₁ μ₂[f], integral_const, probReal_univ, one_smul]
  ring

/-- Sum-of-variances lower bound `Var[f; μ₁] + Var[f; μ₂] ≤ ∫ z₁, ∫ z₂, (f z₁ - f z₂) ^ 2 ∂μ₂ ∂μ₁`
for `L²` observables on probability measures. -/
theorem variance_add_variance_le_integral_sub_sq {μ₁ μ₂ : Measure Z}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Z → ℝ} (hf₁ : MemLp f 2 μ₁) (hf₂ : MemLp f 2 μ₂) :
    Var[f; μ₁] + Var[f; μ₂] ≤ ∫ z₁, ∫ z₂, (f z₁ - f z₂) ^ 2 ∂μ₂ ∂μ₁ := by
  rw [integral_sub_sq_eq_variance_add_variance hf₁ hf₂]
  linarith [sq_nonneg (μ₁[f] - μ₂[f])]

/-- Single-variance lower bound `Var[f; μ₂] ≤ ∫ z₁, ∫ z₂, (f z₁ - f z₂) ^ 2 ∂μ₂ ∂μ₁` for `L²`
observables on probability measures. -/
theorem variance_le_integral_sub_sq {μ₁ μ₂ : Measure Z}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Z → ℝ} (hf₁ : MemLp f 2 μ₁) (hf₂ : MemLp f 2 μ₂) :
    Var[f; μ₂] ≤ ∫ z₁, ∫ z₂, (f z₁ - f z₂) ^ 2 ∂μ₂ ∂μ₁ :=
  (le_add_of_nonneg_left (variance_nonneg f μ₁)).trans
    (variance_add_variance_le_integral_sub_sq hf₁ hf₂)

/-- Bounded-measurable version of `variance_add_variance_le_integral_sub_sq`. -/
theorem variance_add_variance_le_integral_sub_sq_of_bounded {μ₁ μ₂ : Measure Z}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Z → ℝ} (hf_meas : Measurable f) {G : ℝ} (hf_bdd : ∀ z, |f z| ≤ G) :
    Var[f; μ₁] + Var[f; μ₂] ≤ ∫ z₁, ∫ z₂, (f z₁ - f z₂) ^ 2 ∂μ₂ ∂μ₁ :=
  variance_add_variance_le_integral_sub_sq
    (MemLp.of_bound hf_meas.aestronglyMeasurable G
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z))
    (MemLp.of_bound hf_meas.aestronglyMeasurable G
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z))

/-- Bounded-measurable version of `variance_le_integral_sub_sq`. -/
theorem variance_le_integral_sub_sq_of_bounded {μ₁ μ₂ : Measure Z}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Z → ℝ} (hf_meas : Measurable f) {G : ℝ} (hf_bdd : ∀ z, |f z| ≤ G) :
    Var[f; μ₂] ≤ ∫ z₁, ∫ z₂, (f z₁ - f z₂) ^ 2 ∂μ₂ ∂μ₁ :=
  variance_le_integral_sub_sq
    (MemLp.of_bound hf_meas.aestronglyMeasurable G
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z))
    (MemLp.of_bound hf_meas.aestronglyMeasurable G
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z))

end CrossVariance

section VarianceLowerBounds

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private lemma integrable_sub_sq_inner_of_bounded {μ : Measure Z} [IsProbabilityMeasure μ]
    {f : Z → ℝ} (hf_meas : Measurable f) {G : ℝ} (hf_bdd : ∀ z, |f z| ≤ G) (a : ℝ) :
    Integrable (fun z ↦ (a - f z) ^ 2) μ := by
  have hf_lp : MemLp f 2 μ :=
    MemLp.of_bound hf_meas.aestronglyMeasurable G
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z)
  have hfun : (fun z ↦ (a - f z) ^ 2) = fun z ↦ (f z - a) ^ 2 := by ext z; ring
  rw [hfun]
  exact (hf_lp.sub (memLp_const a)).integrable_sq

private lemma integral_sub_sq_expand_left {μ : Measure Z} [IsProbabilityMeasure μ]
    {f : Z → ℝ} (hf_meas : Measurable f) {G : ℝ} (hf_bdd : ∀ z, |f z| ≤ G) (a : ℝ) :
    ∫ z, (a - f z) ^ 2 ∂μ = a ^ 2 - 2 * a * μ[f] + ∫ z, f z ^ 2 ∂μ := by
  have hf_lp : MemLp f 2 μ :=
    MemLp.of_bound hf_meas.aestronglyMeasurable G
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z)
  have hf_int : Integrable f μ := hf_lp.integrable one_le_two
  have hf_sq : Integrable (fun z ↦ f z ^ 2) μ := hf_lp.integrable_sq
  have h2a : Integrable (fun z ↦ 2 * a * f z) μ := hf_int.const_mul (2 * a)
  have h12 : Integrable (fun z ↦ a ^ 2 - 2 * a * f z) μ := (integrable_const _).sub h2a
  have hfun : (fun z ↦ (a - f z) ^ 2) = fun z ↦ (a ^ 2 - 2 * a * f z) + f z ^ 2 := by
    ext z; ring
  rw [hfun, integral_add h12 hf_sq,
    integral_sub (integrable_const _) h2a, integral_const, probReal_univ, one_smul,
    integral_const_mul]

private def twoPointInnerSq (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z₁ : Z) : ℝ :=
  ∫ z₂, ‖twoPointEstII ℓ δ θ u z₁ z₂‖ ^ 2 ∂(D θ)

private lemma twoPointInnerSq_apply (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ : ℝ)
    (θ u : EuclideanSpace ℝ (Fin d)) (z₁ : Z) :
    twoPointInnerSq ℓ D δ θ u z₁ = ∫ z₂, ‖twoPointEstII ℓ δ θ u z₁ z₂‖ ^ 2 ∂(D θ) := rfl

private lemma integrable_twoPointInnerSq
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    {δ G : ℝ} [∀ θ', IsProbabilityMeasure (D θ')] (hG : HasBoundedLoss ℓ G)
    (θ : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ν : Measure Z) [IsProbabilityMeasure ν] :
    Integrable (fun z₁ ↦ twoPointInnerSq ℓ D δ θ u.1 z₁) ν := by
  have h_eq (z₁ : Z) :
      twoPointInnerSq ℓ D δ θ u.1 z₁ =
        ((d : ℝ) / δ) ^ 2 *
          (ℓ (θ + δ • u.1) z₁ ^ 2 - 2 * ℓ (θ + δ • u.1) z₁ * (D θ)[ℓ θ] +
            ∫ z₂, ℓ θ z₂ ^ 2 ∂(D θ)) := by
    rw [twoPointInnerSq_apply]
    simp_rw [norm_twoPointEstII_sq_eq ℓ δ θ u.1 z₁ _ (norm_eq_of_mem_sphere u)]
    rw [integral_const_mul, integral_sub_sq_expand_left (hG.measurable_right θ) (hG.abs_le θ)]
  simp_rw [h_eq]
  have hlp : MemLp (ℓ (θ + δ • u.1)) 2 ν :=
    MemLp.of_bound (hG.measurable_right (θ + δ • u.1)).aestronglyMeasurable G
      (Eventually.of_forall fun z ↦ by
        simpa [Real.norm_eq_abs] using hG.abs_le (θ + δ • u.1) z)
  have h2 : Integrable (fun z₁ ↦ 2 * ℓ (θ + δ • u.1) z₁ * (D θ)[ℓ θ]) ν :=
    ((hlp.integrable one_le_two).const_mul (2 * (D θ)[ℓ θ])).congr
      (Eventually.of_forall fun z₁ ↦ by ring)
  exact ((hlp.integrable_sq.sub h2).add (integrable_const _)).const_mul (((d : ℝ) / δ) ^ 2)

private lemma abs_sub_le_two_mul_of_abs_le {a b G : ℝ} (ha : |a| ≤ G) (hb : |b| ≤ G) :
    |a - b| ≤ 2 * G :=
  (abs_sub_le a 0 b).trans (by rw [sub_zero, zero_sub, abs_neg]; linarith)

private lemma integrable_sphere_twoPointInnerSq
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    {δ G : ℝ} [∀ θ', IsProbabilityMeasure (D θ')] (hG : HasBoundedLoss ℓ G)
    (θ : EuclideanSpace ℝ (Fin d))
    (hmeas : AEStronglyMeasurable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ u.1 z₁ z₂‖ ^ 2 ∂(D θ)) ∂(D (θ + δ • u.1)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    Integrable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ u.1 z₁ z₂‖ ^ 2 ∂(D θ)) ∂(D (θ + δ • u.1)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  let C : ℝ := ((d : ℝ) / δ) ^ 2 * (2 * G) ^ 2
  refine Integrable.of_bound hmeas C (Eventually.of_forall fun u ↦ ?_)
  have hpt (z₁ z₂ : Z) : ‖‖twoPointEstII ℓ δ θ u.1 z₁ z₂‖ ^ 2‖ ≤ C := by
    rw [Real.norm_of_nonneg (sq_nonneg _),
      norm_twoPointEstII_sq_eq ℓ δ θ u.1 z₁ z₂ (norm_eq_of_mem_sphere u)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_abs (ℓ (θ + δ • u.1) z₁ - ℓ θ z₂)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_sub_le_two_mul_of_abs_le (hG.abs_le (θ + δ • u.1) z₁) (hG.abs_le θ z₂)) 2
  have hz1_norm (z₁ : Z) : ‖∫ z₂, ‖twoPointEstII ℓ δ θ u.1 z₁ z₂‖ ^ 2 ∂(D θ)‖ ≤ C :=
    (norm_integral_le_of_norm_le (integrable_const C)
      (Eventually.of_forall (hpt z₁))).trans_eq (by simp)
  exact (norm_integral_le_of_norm_le (integrable_const C)
    (Eventually.of_forall hz1_norm)).trans_eq (by simp)

private lemma inner_integral_norm_sq_twoPointEstII_ge
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    {δ G μ : ℝ} [∀ θ', IsProbabilityMeasure (D θ')]
    (hδ : 0 < δ) (hG : HasBoundedLoss ℓ G)
    {θ : EuclideanSpace ℝ (Fin d)} (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hLip : ∀ z, |ℓ (θ + δ • u.1) z - ℓ θ z| ≤ μ * δ) :
    (3 / 4 : ℝ) * ((Var[ℓ θ; D (θ + δ • u.1)] + Var[ℓ θ; D θ]) *
        (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 ≤
      ∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ u.1 z₁ z₂‖ ^ 2 ∂(D θ)) ∂(D (θ + δ • u.1)) := by
  have hpt (z₁ z₂ : Z) :
      ((d : ℝ) / δ) ^ 2 * ((3 / 4 : ℝ) * (ℓ θ z₁ - ℓ θ z₂) ^ 2 - 3 * (μ * δ) ^ 2) ≤
        ‖twoPointEstII ℓ δ θ u.1 z₁ z₂‖ ^ 2 := by
    rw [norm_twoPointEstII_sq_eq ℓ δ θ u.1 z₁ z₂ (norm_eq_of_mem_sphere u)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 := add_sq_ge_three_fourths_sub_three (ℓ θ z₁ - ℓ θ z₂) (ℓ (θ + δ • u.1) z₁ - ℓ θ z₁)
    have hsplit : (ℓ θ z₁ - ℓ θ z₂) + (ℓ (θ + δ • u.1) z₁ - ℓ θ z₁) =
        ℓ (θ + δ • u.1) z₁ - ℓ θ z₂ := by ring
    rw [hsplit] at h1
    have hsq : (ℓ (θ + δ • u.1) z₁ - ℓ θ z₁) ^ 2 ≤ (μ * δ) ^ 2 := by
      rw [← sq_abs (ℓ (θ + δ • u.1) z₁ - ℓ θ z₁)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hLip z₁) 2
    linarith
  have hz2_int (z₁ : Z) :
      ((d : ℝ) / δ) ^ 2 *
          ((3 / 4 : ℝ) * (∫ z₂, (ℓ θ z₁ - ℓ θ z₂) ^ 2 ∂(D θ)) - 3 * (μ * δ) ^ 2) ≤
        twoPointInnerSq ℓ D δ θ u.1 z₁ := by
    rw [twoPointInnerSq_apply]
    have hL_int : Integrable (fun z₂ ↦ ((d : ℝ) / δ) ^ 2 *
        ((3 / 4 : ℝ) * (ℓ θ z₁ - ℓ θ z₂) ^ 2 - 3 * (μ * δ) ^ 2)) (D θ) :=
      (((integrable_sub_sq_inner_of_bounded (hG.measurable_right θ) (hG.abs_le θ)
        (ℓ θ z₁)).const_mul (3 / 4 : ℝ)).sub (integrable_const _)).const_mul _
    have hR_int : Integrable (fun z₂ ↦ ‖twoPointEstII ℓ δ θ u.1 z₁ z₂‖ ^ 2) (D θ) := by
      simp_rw [norm_twoPointEstII_sq_eq ℓ δ θ u.1 z₁ _ (norm_eq_of_mem_sphere u)]
      exact (integrable_sub_sq_inner_of_bounded (hG.measurable_right θ) (hG.abs_le θ)
        (ℓ (θ + δ • u.1) z₁)).const_mul _
    have hm := integral_mono hL_int hR_int (hpt z₁)
    rw [integral_const_mul, integral_sub
      ((integrable_sub_sq_inner_of_bounded (hG.measurable_right θ) (hG.abs_le θ)
        (ℓ θ z₁)).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hm
    exact hm
  have hz1_int : Integrable (fun z₁ ↦ ∫ z₂, (ℓ θ z₁ - ℓ θ z₂) ^ 2 ∂(D θ)) (D (θ + δ • u.1)) := by
    simp_rw [integral_sub_sq_expand_left (hG.measurable_right θ) (hG.abs_le θ)]
    have hlp : MemLp (ℓ θ) 2 (D (θ + δ • u.1)) :=
      MemLp.of_bound (hG.measurable_right θ).aestronglyMeasurable G
        (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hG.abs_le θ z)
    have h2 : Integrable (fun z₁ ↦ 2 * ℓ θ z₁ * (D θ)[ℓ θ]) (D (θ + δ • u.1)) :=
      ((hlp.integrable one_le_two).const_mul (2 * (D θ)[ℓ θ])).congr
        (Eventually.of_forall fun z₁ ↦ by ring)
    exact (hlp.integrable_sq.sub h2).add (integrable_const _)
  have houter_L : Integrable (fun z₁ ↦ ((d : ℝ) / δ) ^ 2 *
      ((3 / 4 : ℝ) * (∫ z₂, (ℓ θ z₁ - ℓ θ z₂) ^ 2 ∂(D θ)) - 3 * (μ * δ) ^ 2))
      (D (θ + δ • u.1)) :=
    ((hz1_int.const_mul (3 / 4 : ℝ)).sub (integrable_const _)).const_mul _
  have houter_R := integrable_twoPointInnerSq (δ := δ) D hG θ u (D (θ + δ • u.1))
  have hz1_mono := integral_mono houter_L houter_R hz2_int
  rw [integral_const_mul, integral_sub (hz1_int.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hz1_mono
  have hvar := variance_add_variance_le_integral_sub_sq_of_bounded
    (μ₁ := D (θ + δ • u.1)) (μ₂ := D θ) (hG.measurable_right θ) (hG.abs_le θ)
  have hstep : ((d : ℝ) / δ) ^ 2 *
      ((3 / 4 : ℝ) * (Var[ℓ θ; D (θ + δ • u.1)] + Var[ℓ θ; D θ]) - 3 * (μ * δ) ^ 2) ≤
      ((d : ℝ) / δ) ^ 2 *
        ((3 / 4 : ℝ) * (∫ z₁, ∫ z₂, (ℓ θ z₁ - ℓ θ z₂) ^ 2 ∂(D θ) ∂(D (θ + δ • u.1))) -
          3 * (μ * δ) ^ 2) := by gcongr
  have halg : (3 / 4 : ℝ) * ((Var[ℓ θ; D (θ + δ • u.1)] + Var[ℓ θ; D θ]) *
      (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 =
      ((d : ℝ) / δ) ^ 2 *
        ((3 / 4 : ℝ) * (Var[ℓ θ; D (θ + δ • u.1)] + Var[ℓ θ; D θ]) - 3 * (μ * δ) ^ 2) := by
    field_simp [hδ.ne']
  rw [halg]
  exact hstep.trans hz1_mono

/-- **Repaired second-moment lower bound for `twoPointEstII`**: under `HasBoundedLoss ℓ G`,
`μ`-Lipschitz variation on the `δ`-sphere around `θ`, `σ ^ 2 ≤ Var[ℓ θ; D θ]`, and measurability
of the outer spherical integrand,
`(3 / 4) * (σ ^ 2 * d ^ 2 / δ ^ 2) - 3 * μ ^ 2 * d ^ 2 ≤ 𝔼 ‖twoPointEstII‖ ^ 2`. -/
theorem expected_norm_sq_twoPointEstII_ge
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {δ G μ σ : ℝ} [NeZero d] [∀ θ', IsProbabilityMeasure (D θ')]
    (hδ : 0 < δ) (hG : HasBoundedLoss ℓ G) (hμ : 0 ≤ μ)
    {θ : EuclideanSpace ℝ (Fin d)}
    (hLip : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ z,
      |ℓ (θ + δ • (u : EuclideanSpace ℝ (Fin d))) z - ℓ θ z| ≤ μ * δ)
    (hvar : σ ^ 2 ≤ Var[ℓ θ; D θ])
    (hmeas : AEStronglyMeasurable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z₁ z₂‖ ^ 2 ∂(D θ))
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    (3 / 4 : ℝ) * (σ ^ 2 * (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z₁ z₂‖ ^ 2 ∂(D θ))
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have := nontrivial_euclideanSpace_fin d
  have := isProbabilityMeasure_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin d))
  have _ := hμ
  have hint := integrable_sphere_twoPointInnerSq D hG θ hmeas
  have hpt_u (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (3 / 4 : ℝ) * (σ ^ 2 * (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 ≤
        ∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ u.1 z₁ z₂‖ ^ 2 ∂(D θ)) ∂(D (θ + δ • u.1)) := by
    have h1 := inner_integral_norm_sq_twoPointEstII_ge D hδ hG u (hLip u)
    have hsum : σ ^ 2 ≤ Var[ℓ θ; D (θ + δ • u.1)] + Var[ℓ θ; D θ] :=
      hvar.trans (le_add_of_nonneg_left (variance_nonneg _ _))
    have h2 : (3 / 4 : ℝ) * (σ ^ 2 * (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 ≤
        (3 / 4 : ℝ) * ((Var[ℓ θ; D (θ + δ • u.1)] + Var[ℓ θ; D θ]) *
          (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 := by gcongr
    exact h2.trans h1
  simpa using integral_mono (integrable_const _) hint hpt_u

/-- **Uniform-variance `(3 / 2)` second-moment lower bound for `twoPointEstII`**: when
additionally `σ ^ 2 ≤ Var[ℓ θ; D (θ + δ • (u : E))]` uniformly on the unit sphere, the lower
bound improves to `(3 / 2) * (σ ^ 2 * d ^ 2 / δ ^ 2) - 3 * μ ^ 2 * d ^ 2`. -/
theorem expected_norm_sq_twoPointEstII_ge_three_halves
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {δ G μ σ : ℝ} [NeZero d] [∀ θ', IsProbabilityMeasure (D θ')]
    (hδ : 0 < δ) (hG : HasBoundedLoss ℓ G) (hμ : 0 ≤ μ)
    {θ : EuclideanSpace ℝ (Fin d)}
    (hLip : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ z,
      |ℓ (θ + δ • (u : EuclideanSpace ℝ (Fin d))) z - ℓ θ z| ≤ μ * δ)
    (hvar : σ ^ 2 ≤ Var[ℓ θ; D θ])
    (hvar_unif : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      σ ^ 2 ≤ Var[ℓ θ; D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))])
    (hmeas : AEStronglyMeasurable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z₁ z₂‖ ^ 2 ∂(D θ))
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    (3 / 2 : ℝ) * (σ ^ 2 * (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z₁ z₂‖ ^ 2 ∂(D θ))
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have := nontrivial_euclideanSpace_fin d
  have := isProbabilityMeasure_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin d))
  have _ := hμ
  have hint := integrable_sphere_twoPointInnerSq D hG θ hmeas
  have hpt_u (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (3 / 2 : ℝ) * (σ ^ 2 * (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 ≤
        ∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ u.1 z₁ z₂‖ ^ 2 ∂(D θ)) ∂(D (θ + δ • u.1)) := by
    have h1 := inner_integral_norm_sq_twoPointEstII_ge D hδ hG u (hLip u)
    have hsum : 2 * σ ^ 2 ≤ Var[ℓ θ; D (θ + δ • u.1)] + Var[ℓ θ; D θ] := by
      linarith [hvar_unif u]
    have h2 : (3 / 2 : ℝ) * (σ ^ 2 * (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 ≤
        (3 / 4 : ℝ) * ((Var[ℓ θ; D (θ + δ • u.1)] + Var[ℓ θ; D θ]) *
          (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 := by
      have hmul : (3 / 2 : ℝ) * (σ ^ 2 * (d : ℝ) ^ 2 / δ ^ 2) =
          (3 / 4 : ℝ) * ((2 * σ ^ 2) * (d : ℝ) ^ 2 / δ ^ 2) := by ring
      rw [hmul]; gcongr
    exact h2.trans h1
  simpa using integral_mono (integrable_const _) hint hpt_u

/-- Under `HasBoundedLoss`, `HasLipschitzLoss`, and `HasLipschitzDistMap`, the outer spherical
integrand in the second moment of `twoPointEstII` is continuous and hence
`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_expected_norm_sq_twoPointEstII
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {δ G μ L₁ : ℝ} [∀ θ', IsProbabilityMeasure (D θ')]
    (hG : HasBoundedLoss ℓ G) (hL₀ : HasLipschitzLoss ℓ μ) (hDist : HasLipschitzDistMap D L₁)
    (θ : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z₁ z₂‖ ^ 2 ∂(D θ))
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  let K : ℝ := ((d : ℝ) / δ) ^ 2 * (4 * G * μ * |δ| + 2 * (2 * G) ^ 2 * L₁ * |δ|)
  have hK : 0 ≤ K := by
    have := hG.pos; have := hL₀.pos; have := hDist.pos; positivity
  have hcont : Continuous
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ z₁, twoPointInnerSq ℓ D δ θ u.1 z₁ ∂(D (θ + δ • u.1))) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) fun u v ↦ ?_).continuous
    rw [Real.dist_eq]
    have hF_diff (z₁ : Z) :
        |twoPointInnerSq ℓ D δ θ u.1 z₁ - twoPointInnerSq ℓ D δ θ v.1 z₁| ≤
          ((d : ℝ) / δ) ^ 2 * (4 * G * μ * |δ|) * dist u v := by
      have hpt (z₂ : Z) :
          ‖‖twoPointEstII ℓ δ θ u.1 z₁ z₂‖ ^ 2 - ‖twoPointEstII ℓ δ θ v.1 z₁ z₂‖ ^ 2‖ ≤
            ((d : ℝ) / δ) ^ 2 * (4 * G * μ * |δ|) * dist u v := by
        rw [Real.norm_eq_abs,
          norm_twoPointEstII_sq_eq ℓ δ θ u.1 z₁ z₂ (norm_eq_of_mem_sphere u),
          norm_twoPointEstII_sq_eq ℓ δ θ v.1 z₁ z₂ (norm_eq_of_mem_sphere v),
          ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _),
          show (ℓ (θ + δ • u.1) z₁ - ℓ θ z₂) ^ 2 - (ℓ (θ + δ • v.1) z₁ - ℓ θ z₂) ^ 2 =
            (ℓ (θ + δ • u.1) z₁ - ℓ (θ + δ • v.1) z₁) *
              (ℓ (θ + δ • u.1) z₁ + ℓ (θ + δ • v.1) z₁ - 2 * ℓ θ z₂) by ring,
          abs_mul]
        have hdiff : |ℓ (θ + δ • u.1) z₁ - ℓ (θ + δ • v.1) z₁| ≤ μ * |δ| * dist u v := by
          calc
            |ℓ (θ + δ • u.1) z₁ - ℓ (θ + δ • v.1) z₁|
                ≤ μ * ‖(θ + δ • u.1) - (θ + δ • v.1)‖ := hL₀.abs_sub_le _ _ z₁
            _ = μ * (|δ| * dist u v) := by
                rw [show (θ + δ • u.1) - (θ + δ • v.1) = δ • (u.1 - v.1) by module,
                  norm_smul, Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm]
            _ = μ * |δ| * dist u v := by ring
        have hsum : |ℓ (θ + δ • u.1) z₁ + ℓ (θ + δ • v.1) z₁ - 2 * ℓ θ z₂| ≤ 4 * G := by
          have ha := hG.abs_le (θ + δ • u.1) z₁
          have hb := hG.abs_le (θ + δ • v.1) z₁
          have hc := hG.abs_le θ z₂
          have h1 := abs_add_le (ℓ (θ + δ • u.1) z₁ + ℓ (θ + δ • v.1) z₁) (-(2 * ℓ θ z₂))
          have h2 := abs_add_le (ℓ (θ + δ • u.1) z₁) (ℓ (θ + δ • v.1) z₁)
          have h3 : |-(2 * ℓ θ z₂)| = 2 * |ℓ θ z₂| := by
            rw [abs_neg, abs_mul, abs_of_nonneg zero_le_two]
          rw [← sub_eq_add_neg] at h1
          linarith
        have hμ_pos := hL₀.nonneg
        calc
          ((d : ℝ) / δ) ^ 2 *
              (|ℓ (θ + δ • u.1) z₁ - ℓ (θ + δ • v.1) z₁| *
                |ℓ (θ + δ • u.1) z₁ + ℓ (θ + δ • v.1) z₁ - 2 * ℓ θ z₂|)
              ≤ ((d : ℝ) / δ) ^ 2 * ((μ * |δ| * dist u v) * (4 * G)) := by gcongr
          _ = ((d : ℝ) / δ) ^ 2 * (4 * G * μ * |δ|) * dist u v := by ring
      have hint_u : Integrable (fun z₂ ↦ ‖twoPointEstII ℓ δ θ u.1 z₁ z₂‖ ^ 2) (D θ) := by
        simp_rw [norm_twoPointEstII_sq_eq ℓ δ θ u.1 z₁ _ (norm_eq_of_mem_sphere u)]
        exact (integrable_sub_sq_inner_of_bounded (hG.measurable_right θ) (hG.abs_le θ)
          (ℓ (θ + δ • u.1) z₁)).const_mul _
      have hint_v : Integrable (fun z₂ ↦ ‖twoPointEstII ℓ δ θ v.1 z₁ z₂‖ ^ 2) (D θ) := by
        simp_rw [norm_twoPointEstII_sq_eq ℓ δ θ v.1 z₁ _ (norm_eq_of_mem_sphere v)]
        exact (integrable_sub_sq_inner_of_bounded (hG.measurable_right θ) (hG.abs_le θ)
          (ℓ (θ + δ • v.1) z₁)).const_mul _
      rw [twoPointInnerSq_apply, twoPointInnerSq_apply, ← Real.norm_eq_abs,
        ← integral_sub hint_u hint_v]
      exact (norm_integral_le_of_norm_le (integrable_const _)
        (Eventually.of_forall hpt)).trans_eq (by simp)
    have hF_meas : Measurable (twoPointInnerSq ℓ D δ θ v.1) := by
      have h_eq : twoPointInnerSq ℓ D δ θ v.1 =
          fun z₁ ↦ ((d : ℝ) / δ) ^ 2 *
            (ℓ (θ + δ • v.1) z₁ ^ 2 - 2 * ℓ (θ + δ • v.1) z₁ * (D θ)[ℓ θ] +
              ∫ z₂, ℓ θ z₂ ^ 2 ∂(D θ)) := by
        ext z₁
        rw [twoPointInnerSq_apply]
        simp_rw [norm_twoPointEstII_sq_eq ℓ δ θ v.1 z₁ _ (norm_eq_of_mem_sphere v)]
        rw [integral_const_mul, integral_sub_sq_expand_left (hG.measurable_right θ) (hG.abs_le θ)]
      rw [h_eq]
      have hm := hG.measurable_right (θ + δ • v.1)
      exact measurable_const.mul (((hm.pow_const 2).sub ((measurable_const.mul hm).mul
        measurable_const)).add measurable_const)
    have hF_bdd (z₁ : Z) : |twoPointInnerSq ℓ D δ θ v.1 z₁| ≤ ((d : ℝ) / δ) ^ 2 * (2 * G) ^ 2 := by
      have hpt (z₂ : Z) :
          ‖‖twoPointEstII ℓ δ θ v.1 z₁ z₂‖ ^ 2‖ ≤ ((d : ℝ) / δ) ^ 2 * (2 * G) ^ 2 := by
        rw [Real.norm_of_nonneg (sq_nonneg _),
          norm_twoPointEstII_sq_eq ℓ δ θ v.1 z₁ z₂ (norm_eq_of_mem_sphere v)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sq_abs (ℓ (θ + δ • v.1) z₁ - ℓ θ z₂)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_sub_le_two_mul_of_abs_le (hG.abs_le (θ + δ • v.1) z₁) (hG.abs_le θ z₂)) 2
      rw [twoPointInnerSq_apply, ← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le (integrable_const _)
        (Eventually.of_forall hpt)).trans_eq (by simp)
    have hpart1 :
        |∫ z₁, twoPointInnerSq ℓ D δ θ u.1 z₁ ∂(D (θ + δ • u.1)) -
          ∫ z₁, twoPointInnerSq ℓ D δ θ v.1 z₁ ∂(D (θ + δ • u.1))| ≤
          ((d : ℝ) / δ) ^ 2 * (4 * G * μ * |δ|) * dist u v := by
      rw [← Real.norm_eq_abs, ← integral_sub
        (integrable_twoPointInnerSq D hG θ u (D (θ + δ • u.1)))
        (integrable_twoPointInnerSq D hG θ v (D (θ + δ • u.1)))]
      exact (norm_integral_le_of_norm_le (integrable_const _)
        (Eventually.of_forall fun z₁ ↦ by simpa [Real.norm_eq_abs] using hF_diff z₁)).trans_eq
          (by simp)
    have hpart2 :
        |∫ z₁, twoPointInnerSq ℓ D δ θ v.1 z₁ ∂(D (θ + δ • u.1)) -
          ∫ z₁, twoPointInnerSq ℓ D δ θ v.1 z₁ ∂(D (θ + δ • v.1))| ≤
          ((d : ℝ) / δ) ^ 2 * (2 * (2 * G) ^ 2 * L₁ * |δ|) * dist u v := by
      calc
        |∫ z₁, twoPointInnerSq ℓ D δ θ v.1 z₁ ∂(D (θ + δ • u.1)) -
            ∫ z₁, twoPointInnerSq ℓ D δ θ v.1 z₁ ∂(D (θ + δ • v.1))|
            ≤ 2 * (((d : ℝ) / δ) ^ 2 * (2 * G) ^ 2) *
                probTvDist (D (θ + δ • u.1)) (D (θ + δ • v.1)) :=
              abs_integral_sub_integral_le_two_mul_probTvDist_of_forall _ _ hF_meas hF_bdd
        _ ≤ 2 * (((d : ℝ) / δ) ^ 2 * (2 * G) ^ 2) *
              (L₁ * ‖(θ + δ • u.1) - (θ + δ • v.1)‖) := by
            gcongr; exact hDist.probTvDist_le _ _
        _ = ((d : ℝ) / δ) ^ 2 * (2 * (2 * G) ^ 2 * L₁ * |δ|) * dist u v := by
            rw [show (θ + δ • u.1) - (θ + δ • v.1) = δ • (u.1 - v.1) by module,
              norm_smul, Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm]
            ring
    exact (abs_sub_le _ _ _).trans
      ((add_le_add hpart1 hpart2).trans_eq (by change _ = K * dist u v; dsimp only [K]; ring))
  exact hcont.aestronglyMeasurable

/-- Lipschitz-assumption specialization of `expected_norm_sq_twoPointEstII_ge`, discharging the
outer measurability hypothesis automatically from `HasLipschitzLoss` and `HasLipschitzDistMap`.
-/
theorem expected_norm_sq_twoPointEstII_ge_of_lipschitz
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {δ G μ L₁ σ : ℝ} [NeZero d] [∀ θ', IsProbabilityMeasure (D θ')]
    (hδ : 0 < δ) (hG : HasBoundedLoss ℓ G) (hL₀ : HasLipschitzLoss ℓ μ)
    (hDist : HasLipschitzDistMap D L₁) {θ : EuclideanSpace ℝ (Fin d)}
    (hvar : σ ^ 2 ≤ Var[ℓ θ; D θ]) :
    (3 / 4 : ℝ) * (σ ^ 2 * (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z₁ z₂‖ ^ 2 ∂(D θ))
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  expected_norm_sq_twoPointEstII_ge hδ hG hL₀.nonneg
    (fun u z ↦ by
      have := hL₀.abs_sub_le (θ + δ • u.1) θ z
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
        norm_eq_of_mem_sphere u, mul_one] at this)
    hvar (aestronglyMeasurable_expected_norm_sq_twoPointEstII hG hL₀ hDist θ)

/-- Lipschitz-assumption specialization of `expected_norm_sq_twoPointEstII_ge_three_halves`. -/
theorem expected_norm_sq_twoPointEstII_ge_three_halves_of_lipschitz
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {δ G μ L₁ σ : ℝ} [NeZero d] [∀ θ', IsProbabilityMeasure (D θ')]
    (hδ : 0 < δ) (hG : HasBoundedLoss ℓ G) (hL₀ : HasLipschitzLoss ℓ μ)
    (hDist : HasLipschitzDistMap D L₁) {θ : EuclideanSpace ℝ (Fin d)}
    (hvar : σ ^ 2 ≤ Var[ℓ θ; D θ])
    (hvar_unif : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      σ ^ 2 ≤ Var[ℓ θ; D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))]) :
    (3 / 2 : ℝ) * (σ ^ 2 * (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z₁ z₂‖ ^ 2 ∂(D θ))
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  expected_norm_sq_twoPointEstII_ge_three_halves hδ hG hL₀.nonneg
    (fun u z ↦ by
      have := hL₀.abs_sub_le (θ + δ • u.1) θ z
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
        norm_eq_of_mem_sphere u, mul_one] at this)
    hvar hvar_unif (aestronglyMeasurable_expected_norm_sq_twoPointEstII hG hL₀ hDist θ)

end VarianceLowerBounds

/-! ### 3. Counterexample to the Unguarded `(3 / 2)` Second-Moment Bound -/

section ThreeHalvesCounterexample

private def ceLoss (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) (z : ℝ) : ℝ :=
  (1 / 8) * Real.cos (θ.ofLp 0) + max (-1) (min 1 z)

private def ceWeight {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1 ‖v‖

private lemma ceWeight_bounds {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ceWeight v ∧ ceWeight v ≤ 1 :=
  ⟨le_min zero_le_one (norm_nonneg v), min_le_left 1 ‖v‖⟩

private lemma abs_min_one_sub_le (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
  rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith)]
    exact (by linarith : 1 - b ≤ a - b).trans (le_abs_self _)
  · rw [min_eq_right ha, min_eq_left hb]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩ : |a - 1| ≤ b - a).trans
      ((neg_sub a b).symm ▸ neg_le_abs (a - b))
  · rw [min_eq_right ha, min_eq_right hb]

private lemma abs_ceWeight_sub_le {d : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    |ceWeight v₁ - ceWeight v₂| ≤ ‖v₁ - v₂‖ :=
  (abs_min_one_sub_le ‖v₁‖ ‖v₂‖).trans (abs_norm_sub_norm_le v₁ v₂)

private def ceDist (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  ENNReal.ofReal ((1 - ceWeight v) / 2) • Measure.dirac 1 +
    ENNReal.ofReal ((1 - ceWeight v) / 2) • Measure.dirac (-1) +
    ENNReal.ofReal (ceWeight v) • Measure.dirac 0

private lemma isProbabilityMeasure_ceDist (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (ceDist d v) := by
  have hb := ceWeight_bounds v
  refine ⟨?_⟩
  simp only [ceDist, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) hb.1,
    show (1 - ceWeight v) / 2 + (1 - ceWeight v) / 2 + ceWeight v = 1 by ring,
    ENNReal.ofReal_one]

private lemma integral_ceDist (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) :
    ∫ z, f z ∂(ceDist d v) =
      ((1 - ceWeight v) / 2) * f 1 + ((1 - ceWeight v) / 2) * f (-1) +
        ceWeight v * f 0 := by
  have hb := ceWeight_bounds v
  have hi1 : Integrable f (ENNReal.ofReal ((1 - ceWeight v) / 2) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal ((1 - ceWeight v) / 2) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (a := (-1 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi3 : Integrable f (ENNReal.ofReal (ceWeight v) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (a := (0 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [ceDist, integral_add_measure (hi1.add_measure hi2) hi3,
    integral_add_measure hi1 hi2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hb.1]

private lemma measureReal_ceDist (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) (A : Set ℝ) :
    (ceDist d v).real A =
      ((1 - ceWeight v) / 2) * (Measure.dirac (1 : ℝ)).real A +
        ((1 - ceWeight v) / 2) * (Measure.dirac (-1 : ℝ)).real A +
        ceWeight v * (Measure.dirac (0 : ℝ)).real A := by
  have hb := ceWeight_bounds v
  have ht1 : ENNReal.ofReal ((1 - ceWeight v) / 2) * (Measure.dirac (1 : ℝ)) A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
  have ht2 : ENNReal.ofReal ((1 - ceWeight v) / 2) * (Measure.dirac (-1 : ℝ)) A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
  have ht3 : ENNReal.ofReal (ceWeight v) * (Measure.dirac (0 : ℝ)) A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
  rw [ceDist, measureReal_def, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ht1, ht2⟩) ht3,
    ENNReal.toReal_add ht1 ht2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hb.1,
    ← measureReal_def, ← measureReal_def, ← measureReal_def]

private lemma hasLipschitzDistMap_ceDist (d : ℕ) : HasLipschitzDistMap (ceDist d) 1 := by
  have (v : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (ceDist d v) :=
    isProbabilityMeasure_ceDist d v
  rw [hasLipschitzDistMap_iff]
  refine ⟨one_pos, fun v₁ v₂ ↦ ?_⟩
  refine (probTvDist_le_iff (ceDist d v₁) (ceDist d v₂)).mpr fun A _ ↦ ?_
  rw [measureReal_ceDist, measureReal_ceDist,
    show (((1 - ceWeight v₁) / 2) * (Measure.dirac (1 : ℝ)).real A +
        ((1 - ceWeight v₁) / 2) * (Measure.dirac (-1 : ℝ)).real A +
        ceWeight v₁ * (Measure.dirac (0 : ℝ)).real A) -
      (((1 - ceWeight v₂) / 2) * (Measure.dirac (1 : ℝ)).real A +
        ((1 - ceWeight v₂) / 2) * (Measure.dirac (-1 : ℝ)).real A +
        ceWeight v₂ * (Measure.dirac (0 : ℝ)).real A) =
      (ceWeight v₁ - ceWeight v₂) *
        ((Measure.dirac (0 : ℝ)).real A -
          ((Measure.dirac (1 : ℝ)).real A + (Measure.dirac (-1 : ℝ)).real A) / 2) by ring,
    abs_mul, one_mul]
  have hp_le (c : ℝ) : (Measure.dirac c).real A ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hind :
      |(Measure.dirac (0 : ℝ)).real A -
        ((Measure.dirac (1 : ℝ)).real A + (Measure.dirac (-1 : ℝ)).real A) / 2| ≤ 1 := by
    have := @measureReal_nonneg ℝ _ (Measure.dirac 0) A
    have := @measureReal_nonneg ℝ _ (Measure.dirac 1) A
    have := @measureReal_nonneg ℝ _ (Measure.dirac (-1)) A
    have := hp_le 0; have := hp_le 1; have := hp_le (-1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (mul_le_mul_of_nonneg_left hind (abs_nonneg _)).trans
    (by simpa using abs_ceWeight_sub_le v₁ v₂)

/-- **Genuine-carrier counterexample to the unguarded `(3 / 2)` second-moment bound**: for every
dimension `d ≥ 1`, there exist a bounded Lipschitz loss `ℓ`, a Lipschitz stationary distribution
map `D`, and a geometrically mixing smooth Markov kernel `T` on `ℝ` satisfying all standing
Assumptions 3.1–3.5 and E.1 together with `δ > 0`, `σ > 0`, and `θ` such that
`σ ^ 2 ≤ Var[ℓ θ; D θ]` while `Var[ℓ θ; D (θ + δ • u)] = 0` on the entire unit sphere and
`𝔼 ‖twoPointEstII ℓ δ θ u Z₁ Z₂‖ ^ 2 < (3 / 2) * (σ ^ 2 * d ^ 2 / δ ^ 2) - 3 * μ ^ 2 * d ^ 2`. -/
theorem counterexample_twoPointEstII_three_halves (d : ℕ) [NeZero d] :
    ∃ (ℓ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (D : EuclideanSpace ℝ (Fin d) → Measure ℝ)
      (T : EuclideanSpace ℝ (Fin d) → Kernel ℝ ℝ)
      (L G L₁ ρ M L₂ μ δ σ : ℝ) (θ : EuclideanSpace ℝ (Fin d)),
      (∀ θ', IsProbabilityMeasure (D θ')) ∧
      0 < L ∧ IsSmoothPerfRisk ℓ D L ∧
      0 < G ∧ HasBoundedLoss ℓ G ∧
      0 < L₁ ∧ HasLipschitzDistMap D L₁ ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < M ∧ HasGeometricMixing T D ρ M ∧
      0 < L₂ ∧ HasSmoothKernel T L₂ ∧
      0 < μ ∧ HasLipschitzLoss ℓ μ ∧
      0 < δ ∧ 0 < σ ∧ σ ^ 2 ≤ Var[ℓ θ; D θ] ∧
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Var[ℓ θ; D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))] = 0) ∧
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ z₁, (∫ z₂, ‖twoPointEstII ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z₁ z₂‖ ^ 2 ∂(D θ))
            ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
          ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) <
        (3 / 2 : ℝ) * (σ ^ 2 * (d : ℝ) ^ 2 / δ ^ 2) - 3 * μ ^ 2 * (d : ℝ) ^ 2 := by
  have := nontrivial_euclideanSpace_fin d
  have := isProbabilityMeasure_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin d))
  have hprob : ∀ v, IsProbabilityMeasure (ceDist d v) := isProbabilityMeasure_ceDist d
  let T : EuclideanSpace ℝ (Fin d) → Kernel ℝ ℝ :=
    fun v ↦ resetMixtureKernel (1 / 2) (ceDist d v)
  have hMk (v : EuclideanSpace ℝ (Fin d)) : IsMarkovKernel (T v) :=
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _
  have hperf (v : EuclideanSpace ℝ (Fin d)) :
      perfRisk (ceLoss d) (ceDist d) v = (1 / 8) * Real.cos (v.ofLp 0) := by
    rw [perfRisk_def, integral_ceDist]
    have hclip1 : max (-1 : ℝ) (min 1 1) = 1 := by norm_num
    have hclip2 : max (-1 : ℝ) (min 1 (-1)) = -1 := by norm_num
    have hclip0 : max (-1 : ℝ) (min 1 0) = 0 := by norm_num
    simp only [ceLoss, hclip1, hclip2, hclip0, add_zero]
    ring
  have hgrad (v : EuclideanSpace ℝ (Fin d)) :
      HasGradientAt (perfRisk (ceLoss d) (ceDist d))
        ((-(1 / 8) * Real.sin (v.ofLp 0)) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) v := by
    let L0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 8 : ℝ) * Real.cos t)
        (-(1 / 8) * Real.sin (v.ofLp 0)) (L0 v) := by
      refine ((Real.hasDerivAt_cos (L0 v)).const_mul (1 / 8 : ℝ)).congr_deriv ?_
      dsimp [L0]; ring
    have hf : HasFDerivAt (perfRisk (ceLoss d) (ceDist d))
        ((-(1 / 8) * Real.sin (v.ofLp 0)) • L0) v :=
      (hd1.comp_hasFDerivAt v L0.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ hperf x)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hf.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [L0, toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hSmooth : IsSmoothPerfRisk (ceLoss d) (ceDist d) (1 / 8) := by
    rw [isSmoothPerfRisk_iff]
    refine ⟨by norm_num, fun v ↦ (hgrad v).differentiableAt, fun v₁ v₂ ↦ ?_⟩
    rw [(hgrad v₁).gradient, (hgrad v₂).gradient, ← sub_smul, norm_smul, Real.norm_eq_abs,
      show ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 by simp, mul_one,
      show (-(1 / 8) * Real.sin (v₁.ofLp 0)) - (-(1 / 8) * Real.sin (v₂.ofLp 0)) =
        -(1 / 8) * (Real.sin (v₁.ofLp 0) - Real.sin (v₂.ofLp 0)) by ring,
      abs_mul, abs_of_neg (by norm_num : -(1 / 8 : ℝ) < 0), neg_neg]
    refine mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans ?_) (by norm_num)
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v₁ - v₂) 0
  have hBdd : HasBoundedLoss (ceLoss d) (9 / 8) := by
    refine HasBoundedLoss.of_continuous (by norm_num) ?_ ?_ ?_
    · intro z
      change Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦
        (1 / 8) * Real.cos ((EuclideanSpace.proj (0 : Fin d)) θ) + max (-1) (min 1 z))
      exact (continuous_const.mul (Real.continuous_cos.comp
        (EuclideanSpace.proj (0 : Fin d)).continuous)).add continuous_const
    · intro θ
      change Measurable (fun z : ℝ ↦
        (1 / 8) * Real.cos (θ.ofLp 0) + max (-1) (min 1 z))
      exact (continuous_const.add (continuous_const.max (continuous_const.min continuous_id)))
        |>.measurable
    · intro θ z
      have hclip : |max (-1 : ℝ) (min 1 z)| ≤ 1 :=
        abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left 1 z)⟩
      calc
        |ceLoss d θ z| ≤ |(1 / 8) * Real.cos (θ.ofLp 0)| + |max (-1) (min 1 z)| :=
          abs_add_le _ _
        _ ≤ (1 / 8) * 1 + 1 := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
            gcongr; exact Real.abs_cos_le_one _
        _ = 9 / 8 := by norm_num
  have hLipLoss : HasLipschitzLoss (ceLoss d) (1 / 8) := by
    rw [hasLipschitzLoss_iff]
    refine ⟨by norm_num, fun v₁ v₂ z ↦ ?_⟩
    rw [ceLoss, ceLoss, show ((1 / 8) * Real.cos (v₁.ofLp 0) + max (-1) (min 1 z)) -
      ((1 / 8) * Real.cos (v₂.ofLp 0) + max (-1) (min 1 z)) =
      (1 / 8) * (Real.cos (v₁.ofLp 0) - Real.cos (v₂.ofLp 0)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans ?_) (by norm_num)
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v₁ - v₂) 0
  have hDist := hasLipschitzDistMap_ceDist d
  have hMix : HasGeometricMixing T (ceDist d) (1 / 2) 1 := by
    rw [hasGeometricMixing_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun v ↦ ?_, fun v k z ↦ ?_⟩
    · exact invariant_resetMixtureKernel (ε := 1 / 2) (by norm_num) (by norm_num) _
    · have hinv : (T v).Invariant (ceDist d v) :=
        invariant_resetMixtureKernel (ε := 1 / 2) (by norm_num) (by norm_num) _
      have hdoeb : IsDoeblinMinorized (T v) (1 / 2) (ceDist d v) :=
        isDoeblinMinorized_resetMixtureKernel (ε := 1 / 2) (by norm_num) _
      have htv := hdoeb.tvDist_pow_comp_invariant_le (μ := Measure.dirac z) hinv k
      rw [Measure.dirac_bind (T v ^ k).measurable z] at htv
      rw [probTvDist_eq_div_two]
      have htv_le : tvDist (Measure.dirac z) (ceDist d v) ≤ 2 := by
        have h1 : probTvDist (Measure.dirac z) (ceDist d v) ≤ 1 := probTvDist_le_one _ _
        rw [probTvDist_eq_div_two] at h1; linarith
      calc
        tvDist ((T v ^ k) z) (ceDist d v) / 2
            ≤ ((1 - 1 / 2) ^ k * tvDist (Measure.dirac z) (ceDist d v)) / 2 := by gcongr
        _ ≤ ((1 - 1 / 2) ^ k * 2) / 2 := by gcongr
        _ = 1 * (1 / 2) ^ k := by norm_num
  have hSmoothK : HasSmoothKernel T (1 / 2) := by
    rw [hasSmoothKernel_iff]
    refine ⟨by norm_num, fun v₁ v₂ z ↦ ?_⟩
    have (v : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (T v z) :=
      (hMk v).isProbabilityMeasure z
    refine (probTvDist_le_iff (T v₁ z) (T v₂ z)).mpr fun A hA ↦ ?_
    have hreal (v : EuclideanSpace ℝ (Fin d)) :
        (T v z).real A =
          (1 / 2 : ℝ) * (Measure.dirac z).real A + (1 / 2 : ℝ) * (ceDist d v).real A := by
      have ht1 : ENNReal.ofReal (1 - 1 / 2 : ℝ) * (Measure.dirac z) A ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
      have ht2 : ENNReal.ofReal (1 / 2 : ℝ) * (ceDist d v) A ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
      rw [show T v z = _ from resetMixtureKernel_apply (1 / 2) (ceDist d v) z,
        measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_add ht1 ht2, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
        ← measureReal_def, ← measureReal_def]
      ring
    rw [hreal v₁, hreal v₂,
      show ((1 / 2 : ℝ) * (Measure.dirac z).real A + (1 / 2 : ℝ) * (ceDist d v₁).real A) -
        ((1 / 2 : ℝ) * (Measure.dirac z).real A + (1 / 2 : ℝ) * (ceDist d v₂).real A) =
        (1 / 2 : ℝ) * ((ceDist d v₁).real A - (ceDist d v₂).real A) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      (1 / 2 : ℝ) * |(ceDist d v₁).real A - (ceDist d v₂).real A|
          ≤ (1 / 2 : ℝ) * probTvDist (ceDist d v₁) (ceDist d v₂) := by
            gcongr; exact abs_measureReal_sub_le_probTvDist _ _ hA
      _ ≤ (1 / 2 : ℝ) * (1 * ‖v₁ - v₂‖) := by gcongr; exact hDist.probTvDist_le v₁ v₂
      _ = (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by ring
  refine ⟨ceLoss d, ceDist d, T, 1 / 8, 9 / 8, 1, 1 / 2, 1, 1 / 2, 1 / 8, 1, 1, 0,
    hprob, by norm_num, hSmooth, by norm_num, hBdd, by norm_num, hDist,
    by norm_num, by norm_num, by norm_num, hMix, by norm_num, hSmoothK,
    by norm_num, hLipLoss, one_pos, one_pos, ?_, ?_, ?_⟩
  · rw [variance_eq_integral (hBdd.measurable_right 0).aemeasurable]
    have hmean : (ceDist d 0)[ceLoss d 0] = 1 / 8 := by
      change (∫ z, ceLoss d 0 z ∂(ceDist d 0)) = 1 / 8
      rw [← perfRisk_def, hperf 0]; simp
    rw [hmean, integral_ceDist]
    have hw0 : ceWeight (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [ceWeight]
    rw [hw0]
    norm_num [ceLoss]
  · intro u
    have hDu : ceDist d (0 + (1 : ℝ) • u.1) = Measure.dirac 0 := by
      have hwu : ceWeight (0 + (1 : ℝ) • u.1) = 1 := by simp [ceWeight, norm_eq_of_mem_sphere u]
      rw [ceDist, hwu]; simp
    rw [hDu, variance_eq_integral (hBdd.measurable_right 0).aemeasurable]
    change ∫ z, (ceLoss d 0 z - ∫ x, ceLoss d 0 x ∂(Measure.dirac 0)) ^ 2 ∂(Measure.dirac 0) = 0
    simp
  · have hDu (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        ceDist d (0 + (1 : ℝ) • u.1) = Measure.dirac 0 := by
      have hwu : ceWeight (0 + (1 : ℝ) • u.1) = 1 := by simp [ceWeight, norm_eq_of_mem_sphere u]
      rw [ceDist, hwu]; simp
    have hpt_ub (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        ∫ z₁, (∫ z₂, ‖twoPointEstII (ceLoss d) 1 0 u.1 z₁ z₂‖ ^ 2 ∂(ceDist d 0))
          ∂(ceDist d (0 + (1 : ℝ) • u.1)) ≤
        (17 / 16 : ℝ) * (d : ℝ) ^ 2 := by
      rw [hDu u, integral_dirac]
      simp_rw [norm_twoPointEstII_sq_eq (ceLoss d) 1 0 u.1 0 _ (norm_eq_of_mem_sphere u)]
      rw [integral_const_mul, integral_ceDist]
      have hw0 : ceWeight (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [ceWeight]
      rw [hw0]
      have hcos := Real.cos_mem_Icc (u.1.ofLp 0)
      have hclip1 : max (-1 : ℝ) (min 1 1) = 1 := by norm_num
      have hclip2 : max (-1 : ℝ) (min 1 (-1)) = -1 := by norm_num
      have hclip0 : max (-1 : ℝ) (min 1 0) = 0 := by norm_num
      simp only [ceLoss, zero_add, one_smul, PiLp.zero_apply, Real.cos_zero, mul_one,
        hclip1, hclip2, hclip0, add_zero, div_one]
      have hcsq : ((1 / 8) * Real.cos (u.1.ofLp 0) - 1 / 8) ^ 2 ≤ 1 / 16 := by
        nlinarith [hcos.1, hcos.2]
      have hid : ((1 - 0) / 2 * ((1 / 8) * Real.cos (u.1.ofLp 0) - (1 / 8 + 1)) ^ 2 +
          (1 - 0) / 2 * ((1 / 8) * Real.cos (u.1.ofLp 0) - (1 / 8 + -1)) ^ 2 +
          0 * ((1 / 8) * Real.cos (u.1.ofLp 0) - 1 / 8) ^ 2) =
          1 + ((1 / 8) * Real.cos (u.1.ofLp 0) - 1 / 8) ^ 2 := by ring
      rw [hid]
      nlinarith [sq_nonneg (d : ℝ)]
    have hmeas := aestronglyMeasurable_expected_norm_sq_twoPointEstII
      (δ := 1) hBdd hLipLoss hDist 0
    have hint := integrable_sphere_twoPointInnerSq (ceDist d) hBdd 0 hmeas
    have hle : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z₁, (∫ z₂, ‖twoPointEstII (ceLoss d) 1 0 u.1 z₁ z₂‖ ^ 2 ∂(ceDist d 0))
          ∂(ceDist d (0 + (1 : ℝ) • u.1)))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ≤
        (17 / 16 : ℝ) * (d : ℝ) ^ 2 :=
      (integral_mono hint (integrable_const _) hpt_ub).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    have hd_pos : 0 < (d : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos d))
    have hlt : (17 / 16 : ℝ) * (d : ℝ) ^ 2 <
        (3 / 2 : ℝ) * (1 ^ 2 * (d : ℝ) ^ 2 / 1 ^ 2) - 3 * (1 / 8 : ℝ) ^ 2 * (d : ℝ) ^ 2 := by
      nlinarith
    exact hle.trans_lt hlt

end ThreeHalvesCounterexample

end SecondMomentLowerBound

end Papers.arxiv_2310_05792
