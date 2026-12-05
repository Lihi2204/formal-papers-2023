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

import PaperLib.Optimization.NonsmoothOptimization.SetSmoothness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Composite Lipschitzness, Ball Smoothing, and Decoupled Risk Lemmas

This module proves the structural auxiliary lemmas (Appendix E Lemma E.1 and Appendix F Lemmas
F.1–F.4 and F.7) from `arXiv:2310.05792v1`: composite Lipschitz continuity of the performative
risk, unbiasedness and smoothness of randomized ball smoothing, bias bounds for the one-point
gradient estimator, uniform gradient norm bounds, and decoupled risk perturbation bounds under both
total variation and `1`-Wasserstein sensitivity.

## Main declarations

* `Papers.arxiv_2310_05792.abs_perfRisk_sub_perfRisk_le`
* `Papers.arxiv_2310_05792.lipschitzWith_perfRisk`
* `Papers.arxiv_2310_05792.differentiable_smoothedPerfRisk`
* `Papers.arxiv_2310_05792.contDiff_smoothedPerfRisk`
* `Papers.arxiv_2310_05792.expected_onePointGradEst_eq_gradient_smoothedPerfRisk`
* `Papers.arxiv_2310_05792.norm_gradient_smoothedPerfRisk_sub_le`
* `Papers.arxiv_2310_05792.norm_gradient_smoothedPerfRisk_le`
* `Papers.arxiv_2310_05792.abs_smoothedPerfRisk_sub_perfRisk_le`
* `Papers.arxiv_2310_05792.abs_smoothedPerfRisk_sub_smoothedPerfRisk_radius_le`
* `Papers.arxiv_2310_05792.smoothedPerfRisk_sub_le`
* `Papers.arxiv_2310_05792.norm_gradient_smoothedPerfRisk_sub_gradient_le`
* `Papers.arxiv_2310_05792.norm_expected_onePointGradEst_sub_gradient_le`
* `Papers.arxiv_2310_05792.norm_gradient_perfRisk_le`
* `Papers.arxiv_2310_05792.abs_decoupledPerfRisk_sub_perfRisk_le`
* `Papers.arxiv_2310_05792.abs_decoupledPerfRisk_sub_perfRisk_le_of_wasserstein`

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `appendix.tex`, `\label{lem:composite_lip}` (Lemma E.1): `abs_perfRisk_sub_perfRisk_le`,
  `lipschitzWith_perfRisk`.
* `appendix.tex`, `\label{lem:UnbiasedGrad}` (Lemma F.1): `differentiable_smoothedPerfRisk`,
  `contDiff_smoothedPerfRisk`, `expected_onePointGradEst_eq_gradient_smoothedPerfRisk`,
  `expected_onePointGradEst_eq_gradient_smoothedPerfRisk_of_hasBoundedLoss`,
  `norm_gradient_smoothedPerfRisk_sub_le`, `norm_gradient_smoothedPerfRisk_le`,
  `abs_smoothedPerfRisk_sub_perfRisk_le`, `abs_smoothedPerfRisk_sub_smoothedPerfRisk_radius_le`,
  `smoothedPerfRisk_sub_le`.
* `appendix.tex`, `\label{lem:BoundedBias}` (Lemma F.2):
  `norm_gradient_smoothedPerfRisk_sub_gradient_le`,
  `norm_expected_onePointGradEst_sub_gradient_le`,
  `norm_expected_onePointGradEst_sub_gradient_le_of_hasBoundedLoss`.
* `appendix.tex`, `\label{cor:bdd_grad}` (Corollary F.3): `norm_gradient_perfRisk_le`.
* `appendix.tex`, `\label{lem:lip_decoupled_risk}` (Lemma F.4):
  `abs_decoupledPerfRisk_sub_perfRisk_le`, `abs_integral_loss_sub_le`.
* `appendix.tex`, `\label{lem:lip_decoupled_risk_wasserstein}` (Lemma F.7):
  `abs_decoupledPerfRisk_sub_perfRisk_le_of_wasserstein`,
  `abs_integral_loss_sub_le_of_wasserstein`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization Performative
  ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

section AuxiliaryLemmas

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- **Composite Lipschitz continuity of performative risk**: if `ℓ` is `L₀`-Lipschitz in `θ` and
bounded by `G`, and `D` is `L₁`-Lipschitz in `probTvDist` with probability-measure values, then
`|perfRisk ℓ D θ₁ - perfRisk ℓ D θ₂| ≤ (L₀ + 2 * L₁ * G) * ‖θ₁ - θ₂‖`. -/
theorem abs_perfRisk_sub_perfRisk_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ G L₁ : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hL₀ : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hL₁ : HasLipschitzDistMap D L₁)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |perfRisk ℓ D θ₁ - perfRisk ℓ D θ₂| ≤ (L₀ + 2 * L₁ * G) * ‖θ₁ - θ₂‖ := by
  have h1 : |∫ z, ℓ θ₁ z ∂(D θ₁) - ∫ z, ℓ θ₂ z ∂(D θ₁)| ≤ L₀ * ‖θ₁ - θ₂‖ := by
    rw [← integral_sub (hG.integrable θ₁ (D θ₁)) (hG.integrable θ₂ (D θ₁)), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (L₀ * ‖θ₁ - θ₂‖))
      (Eventually.of_forall fun z ↦ ?_)).trans_eq (by simp)
    simpa [Real.norm_eq_abs] using hL₀.abs_sub_le θ₁ θ₂ z
  have h2 : |∫ z, ℓ θ₂ z ∂(D θ₁) - ∫ z, ℓ θ₂ z ∂(D θ₂)| ≤ 2 * L₁ * G * ‖θ₁ - θ₂‖ := by
    calc
      |∫ z, ℓ θ₂ z ∂(D θ₁) - ∫ z, ℓ θ₂ z ∂(D θ₂)|
          ≤ 2 * G * probTvDist (D θ₁) (D θ₂) := hG.abs_integral_sub_integral_le θ₂ (D θ₁) (D θ₂)
      _ ≤ 2 * G * (L₁ * ‖θ₁ - θ₂‖) :=
          mul_le_mul_of_nonneg_left (hL₁.probTvDist_le θ₁ θ₂) (mul_nonneg zero_le_two hG.nonneg)
      _ = 2 * L₁ * G * ‖θ₁ - θ₂‖ := by ring
  rw [perfRisk_def, perfRisk_def,
    show (∫ z, ℓ θ₁ z ∂(D θ₁)) - ∫ z, ℓ θ₂ z ∂(D θ₂) =
      ((∫ z, ℓ θ₁ z ∂(D θ₁)) - ∫ z, ℓ θ₂ z ∂(D θ₁)) +
        ((∫ z, ℓ θ₂ z ∂(D θ₁)) - ∫ z, ℓ θ₂ z ∂(D θ₂)) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Bundled `(L₀ + 2 * L₁ * G)`-Lipschitz continuity of `perfRisk ℓ D`. -/
theorem lipschitzWith_perfRisk {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ G L₁ : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hL₀ : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hL₁ : HasLipschitzDistMap D L₁) :
    LipschitzWith ⟨L₀ + 2 * L₁ * G, by linarith [hL₀.pos, mul_pos hL₁.pos hG.pos]⟩
      (perfRisk ℓ D) := by
  let K : ℝ≥0 := ⟨L₀ + 2 * L₁ * G, by linarith [hL₀.pos, mul_pos hL₁.pos hG.pos]⟩
  refine LipschitzWith.of_dist_le_mul (K := K) fun θ₁ θ₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_perfRisk_sub_perfRisk_le hL₀ hG hL₁ θ₁ θ₂

/-- For continuous `perfRisk ℓ D` and `0 < δ`, `smoothedPerfRisk ℓ D δ` is differentiable. -/
theorem differentiable_smoothedPerfRisk {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {δ : ℝ}
    (hcont : Continuous (perfRisk ℓ D)) (hδ : 0 < δ) :
    Differentiable ℝ (smoothedPerfRisk ℓ D δ) := by
  rw [smoothedPerfRisk_eq]
  exact differentiable_ballSmoothedFun_of_continuous hcont hδ

/-- For continuous `perfRisk ℓ D` and `0 < δ`, `smoothedPerfRisk ℓ D δ` is continuously
differentiable (`C^1`). -/
theorem contDiff_smoothedPerfRisk {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {δ : ℝ}
    (hcont : Continuous (perfRisk ℓ D)) (hδ : 0 < δ) :
    ContDiff ℝ 1 (smoothedPerfRisk ℓ D δ) := by
  rw [smoothedPerfRisk_eq]
  exact contDiff_ballSmoothedFun_of_continuous hcont hδ

/-- Conditional expectation of `onePointGradEst` under `Z ~ D(θ + δ • u)` equals
`((d : ℝ) / δ) • (perfRisk ℓ D (θ + δ • u) • u)` when `ℓ (θ + δ • u)` is integrable. -/
theorem integral_onePointGradEst_eq {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} (δ : ℝ) (θ u : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (ℓ (θ + δ • u)) (D (θ + δ • u))) :
    ∫ z, onePointGradEst ℓ δ θ u z ∂(D (θ + δ • u)) =
      ((d : ℝ) / δ) • (perfRisk ℓ D (θ + δ • u) • u) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (((d : ℝ) / δ) • u)
  have hcomm := L.integral_comp_comm hint
  simpa [L, onePointGradEst_def, perfRisk_def, smul_comm ((d : ℝ) / δ)] using hcomm

/-- **Unbiasedness of the one-point gradient estimator for `smoothedPerfRisk`**: for `0 < δ`,
continuous `perfRisk ℓ D`, and `D θ'`-integrable `ℓ θ'`, the spherical-and-sample expectation of
`onePointGradEst` equals `gradient (smoothedPerfRisk ℓ D δ) θ`. -/
theorem expected_onePointGradEst_eq_gradient_smoothedPerfRisk
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z} {δ : ℝ}
    (hδ : 0 < δ) (hcont : Continuous (perfRisk ℓ D))
    (hint : ∀ θ', Integrable (ℓ θ') (D θ')) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z, onePointGradEst ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      gradient (smoothedPerfRisk ℓ D δ) θ := by
  rw [smoothedPerfRisk_eq,
    gradient_ballSmoothedFun_onePoint_of_continuous hcont hδ θ,
    finrank_euclideanSpace_fin, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  exact integral_onePointGradEst_eq δ θ (u : EuclideanSpace ℝ (Fin d))
    (hint (θ + δ • (u : EuclideanSpace ℝ (Fin d))))

/-- Specialization of `expected_onePointGradEst_eq_gradient_smoothedPerfRisk` under
`HasBoundedLoss` and probability-measure values of `D`. -/
theorem expected_onePointGradEst_eq_gradient_smoothedPerfRisk_of_hasBoundedLoss
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {δ G : ℝ} [∀ θ', IsProbabilityMeasure (D θ')]
    (hδ : 0 < δ) (hcont : Continuous (perfRisk ℓ D)) (hG : HasBoundedLoss ℓ G)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z, onePointGradEst ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      gradient (smoothedPerfRisk ℓ D δ) θ :=
  expected_onePointGradEst_eq_gradient_smoothedPerfRisk hδ hcont
    (fun θ' ↦ hG.integrable θ' (D θ')) θ

private lemma sqrt_natCast_le_self (n : ℕ) : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    calc
      Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr h1)
      _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)

omit [MeasurableSpace Z] in
private lemma integrable_uniformBall_shift {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : Continuous f) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w ↦ f (θ + δ • w))
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ f (θ + δ • w)) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    ).exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C <| by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure
      (0 : EuclideanSpace ℝ (Fin d)) 1] with w hw
    exact hC w hw

/-- **Gradient Lipschitz bound for `smoothedPerfRisk`**: if `perfRisk ℓ D` is `M`-Lipschitz and
`0 < δ`, then `gradient (smoothedPerfRisk ℓ D δ)` is `((d / δ) * M)`-Lipschitz. -/
theorem norm_gradient_smoothedPerfRisk_sub_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {M : ℝ≥0} {δ : ℝ}
    (hLip : LipschitzWith M (perfRisk ℓ D)) (hδ : 0 < δ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (smoothedPerfRisk ℓ D δ) θ₁ - gradient (smoothedPerfRisk ℓ D δ) θ₂‖ ≤
      ((d : ℝ) / δ * (M : ℝ)) * ‖θ₁ - θ₂‖ := by
  have hf : smoothedPerfRisk ℓ D δ = vecBallSmooth δ (perfRisk ℓ D) :=
    funext fun x ↦ by
      rw [smoothedPerfRisk_def, vecBallSmooth_eq_ballSmoothedFun δ (perfRisk ℓ D) x]
  have hsharp := norm_fderiv_vecBallSmooth_sub_le hLip hδ θ₁ θ₂
  rw [← hf, ← toDual_gradient (𝕜 := ℝ) (f := smoothedPerfRisk ℓ D δ) (x := θ₁),
    ← toDual_gradient (𝕜 := ℝ) (f := smoothedPerfRisk ℓ D δ) (x := θ₂), ← map_sub,
    LinearIsometryEquiv.norm_map, finrank_euclideanSpace_fin] at hsharp
  refine hsharp.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    Real.sqrt (d : ℝ) * (M : ℝ) / δ ≤ (d : ℝ) * (M : ℝ) / δ := by
      gcongr; exact sqrt_natCast_le_self d
    _ = (d : ℝ) / δ * (M : ℝ) := (div_mul_eq_mul_div (d : ℝ) δ (M : ℝ)).symm

/-- Gradient norm bound `‖gradient (smoothedPerfRisk ℓ D δ) θ‖ ≤ M` for `M`-Lipschitz
`perfRisk ℓ D`. -/
theorem norm_gradient_smoothedPerfRisk_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {M : ℝ≥0}
    (hLip : LipschitzWith M (perfRisk ℓ D)) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (smoothedPerfRisk ℓ D δ) θ‖ ≤ (M : ℝ) := by
  have hf : smoothedPerfRisk ℓ D δ = vecBallSmooth δ (perfRisk ℓ D) :=
    funext fun x ↦ by
      rw [smoothedPerfRisk_def, vecBallSmooth_eq_ballSmoothedFun δ (perfRisk ℓ D) x]
  rw [← LinearIsometryEquiv.norm_map (toDual ℝ (EuclideanSpace ℝ (Fin d))), toDual_gradient, hf]
  exact norm_fderiv_vecBallSmooth_le hLip δ θ

/-- Uniform proximity bound `|smoothedPerfRisk ℓ D δ θ - perfRisk ℓ D θ| ≤ δ * M` for `0 ≤ δ` and
`M`-Lipschitz `perfRisk ℓ D`. -/
theorem abs_smoothedPerfRisk_sub_perfRisk_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {M : ℝ≥0} {δ : ℝ}
    (hLip : LipschitzWith M (perfRisk ℓ D)) (hδ : 0 ≤ δ) (θ : EuclideanSpace ℝ (Fin d)) :
    |smoothedPerfRisk ℓ D δ θ - perfRisk ℓ D θ| ≤ δ * (M : ℝ) := by
  rw [smoothedPerfRisk_def]
  exact abs_ballSmoothedFun_sub_le hLip hδ θ

/-- Radius-sensitivity bound
`|smoothedPerfRisk ℓ D δ₁ θ - smoothedPerfRisk ℓ D δ₂ θ| ≤ M * |δ₁ - δ₂|` for `M`-Lipschitz
`perfRisk ℓ D`. -/
theorem abs_smoothedPerfRisk_sub_smoothedPerfRisk_radius_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {M : ℝ≥0}
    (hLip : LipschitzWith M (perfRisk ℓ D)) (δ₁ δ₂ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    |smoothedPerfRisk ℓ D δ₁ θ - smoothedPerfRisk ℓ D δ₂ θ| ≤ (M : ℝ) * |δ₁ - δ₂| := by
  have := isProbabilityMeasure_uniformBallMeasure
    (c := (0 : EuclideanSpace ℝ (Fin d))) (r := 1) zero_le_one
  rw [smoothedPerfRisk_def, smoothedPerfRisk_def, ballSmoothedFun_def,
    ballSmoothedFun_def,
    ← integral_sub (integrable_uniformBall_shift hLip.continuous δ₁ θ)
      (integrable_uniformBall_shift hLip.continuous δ₂ θ),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const ((M : ℝ) * |δ₁ - δ₂|)) ?_).trans_eq
    (by simp)
  filter_upwards [ae_mem_closedBall_uniformBallMeasure
    (0 : EuclideanSpace ℝ (Fin d)) 1] with u hu
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  calc
    ‖perfRisk ℓ D (θ + δ₁ • u) - perfRisk ℓ D (θ + δ₂ • u)‖
        ≤ (M : ℝ) * ‖(θ + δ₁ • u) - (θ + δ₂ • u)‖ := by
          simpa [dist_eq_norm] using hLip.dist_le_mul (θ + δ₁ • u) (θ + δ₂ • u)
    _ = (M : ℝ) * (|δ₁ - δ₂| * ‖u‖) := by
          rw [show (θ + δ₁ • u) - (θ + δ₂ • u) = (δ₁ - δ₂) • u by module,
            norm_smul, Real.norm_eq_abs]
    _ ≤ (M : ℝ) * (|δ₁ - δ₂| * 1) := by gcongr
    _ = (M : ℝ) * |δ₁ - δ₂| := by ring

/-- Two-sided quadratic Taylor remainder bound for `smoothedPerfRisk` when `perfRisk ℓ D` is
`M`-Lipschitz and `0 < δ`. -/
theorem abs_smoothedPerfRisk_sub_smoothedPerfRisk_sub_inner_le
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {M : ℝ≥0} {δ : ℝ} (hLip : LipschitzWith M (perfRisk ℓ D)) (hδ : 0 < δ)
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    |smoothedPerfRisk ℓ D δ θ' - smoothedPerfRisk ℓ D δ θ -
        ⟪gradient (smoothedPerfRisk ℓ D δ) θ, θ' - θ⟫| ≤
      ((d : ℝ) * (M : ℝ) / (2 * δ)) * ‖θ' - θ‖ ^ 2 := by
  have hdiff := differentiable_smoothedPerfRisk hLip.continuous hδ
  have hrem := norm_sub_fderiv_apply_le_half_mul_sq
    (S := univ) convex_univ (Φ := smoothedPerfRisk ℓ D δ)
    (DΦ := fderiv ℝ (smoothedPerfRisk ℓ D δ)) (H := (d : ℝ) / δ * (M : ℝ))
    (fun w _ ↦ hasFDerivWithinAt_univ.mpr (hdiff w).hasFDerivAt)
    (fun w₁ _ w₂ _ ↦ by
      rw [← toDual_gradient (𝕜 := ℝ) (f := smoothedPerfRisk ℓ D δ) (x := w₁),
        ← toDual_gradient (𝕜 := ℝ) (f := smoothedPerfRisk ℓ D δ) (x := w₂), ← map_sub,
        LinearIsometryEquiv.norm_map]
      exact norm_gradient_smoothedPerfRisk_sub_le hLip hδ w₁ w₂)
    (mem_univ θ) (mem_univ θ')
  rw [← inner_gradient_left, Real.norm_eq_abs] at hrem
  exact hrem.trans_eq (by ring)

/-- **Quadratic descent inequality for `smoothedPerfRisk`**: when `perfRisk ℓ D` is `M`-Lipschitz
and `0 < δ`,
`𝓛_δ(θ') - 𝓛_δ(θ) - ⟪∇𝓛_δ(θ), θ' - θ⟫ ≤ ((d * M) / (2 * δ)) * ‖θ' - θ‖ ^ 2`. -/
theorem smoothedPerfRisk_sub_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {M : ℝ≥0} {δ : ℝ}
    (hLip : LipschitzWith M (perfRisk ℓ D)) (hδ : 0 < δ)
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    smoothedPerfRisk ℓ D δ θ' - smoothedPerfRisk ℓ D δ θ -
        ⟪gradient (smoothedPerfRisk ℓ D δ) θ, θ' - θ⟫ ≤
      ((d : ℝ) * (M : ℝ) / (2 * δ)) * ‖θ' - θ‖ ^ 2 :=
  (le_abs_self _).trans (abs_smoothedPerfRisk_sub_smoothedPerfRisk_sub_inner_le hLip hδ θ θ')

/-- Under `IsSmoothPerfRisk`, the gradient of `smoothedPerfRisk ℓ D δ` equals the uniform-ball
average `∫ w, gradient (perfRisk ℓ D) (θ + δ • w) ∂(uniformBallMeasure 0 1)`. -/
theorem gradient_smoothedPerfRisk_eq_integral_gradient
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L : ℝ} (hLip : IsSmoothPerfRisk ℓ D L) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    gradient (smoothedPerfRisk ℓ D δ) θ =
      ∫ w, gradient (perfRisk ℓ D) (θ + δ • w)
        ∂(uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have := isProbabilityMeasure_uniformBallMeasure
    (c := (0 : EuclideanSpace ℝ (Fin d))) (r := 1) zero_le_one
  have hcont_fderiv : Continuous (fderiv ℝ (perfRisk ℓ D)) := by
    rw [← toDual_comp_gradient (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin d)) (f := perfRisk ℓ D)]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp
      hLip.lipschitzWith_gradient.continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall θ (|δ| + 1)).exists_bound_of_continuousOn
    hcont_fderiv.continuousOn
  have hshift_cont (z : EuclideanSpace ℝ (Fin d)) :
      Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ z + δ • w) := by fun_prop
  have hint_fderiv := integrable_uniformBall_shift hcont_fderiv δ θ
  have hF : HasFDerivAt (smoothedPerfRisk ℓ D δ)
      (∫ w, fderiv ℝ (perfRisk ℓ D) (θ + δ • w)
        ∂(uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1)) θ := by
    rw [show smoothedPerfRisk ℓ D δ =
        fun z ↦ ∫ w, perfRisk ℓ D (z + δ • w)
          ∂(uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1) from
      funext fun z ↦ (smoothedPerfRisk_def ℓ D δ z).trans
        (ballSmoothedFun_def δ (perfRisk ℓ D) z)]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1)
      (F := fun z w ↦ perfRisk ℓ D (z + δ • w))
      (F' := fun z w ↦ fderiv ℝ (perfRisk ℓ D) (z + δ • w))
      (x₀ := θ) (s := ball θ 1) (bound := fun _ ↦ max B 0)
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      (Eventually.of_forall fun z ↦ (hLip.continuous.comp (hshift_cont z)).aestronglyMeasurable)
      (integrable_uniformBall_shift hLip.continuous δ θ)
      (hcont_fderiv.comp (hshift_cont θ)).aestronglyMeasurable
      (by
        filter_upwards [ae_mem_closedBall_uniformBallMeasure
          (0 : EuclideanSpace ℝ (Fin d)) 1] with w hw z hz
        have hmem : z + δ • w ∈ closedBall θ (|δ| + 1) := by
          rw [mem_closedBall, dist_eq_norm, show z + δ • w - θ = (z - θ) + δ • w by abel]
          have hz1 : ‖z - θ‖ < 1 := by simpa [dist_eq_norm] using hz
          have hw1 : ‖w‖ ≤ 1 := by simpa using hw
          have hle : ‖(z - θ) + δ • w‖ ≤ ‖z - θ‖ + |δ| * ‖w‖ := by
            simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (z - θ) (δ • w)
          linarith [mul_le_mul_of_nonneg_left hw1 (abs_nonneg δ)]
        exact (hB (z + δ • w) hmem).trans (le_max_left B 0))
      (integrable_const _) (Eventually.of_forall fun w z _ ↦ by
        simpa [Function.comp_def] using (hLip.differentiable (z + δ • w)).hasFDerivAt.comp
          z ((hasFDerivAt_id z).add_const (δ • w)))
  rw [gradient, hF.fderiv]
  exact ((toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.integral_comp_comm hint_fderiv).symm

/-- **`O(δ)`-bias bound for `smoothedPerfRisk`**: under `IsSmoothPerfRisk ℓ D L` and `0 < δ`,
`‖gradient (smoothedPerfRisk ℓ D δ) θ - gradient (perfRisk ℓ D) θ‖ ≤ δ * L`. -/
theorem norm_gradient_smoothedPerfRisk_sub_gradient_le
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L δ : ℝ} (hLip : IsSmoothPerfRisk ℓ D L) (hδ : 0 < δ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (smoothedPerfRisk ℓ D δ) θ - gradient (perfRisk ℓ D) θ‖ ≤ δ * L := by
  have := isProbabilityMeasure_uniformBallMeasure
    (c := (0 : EuclideanSpace ℝ (Fin d))) (r := 1) zero_le_one
  have hint := integrable_uniformBall_shift hLip.lipschitzWith_gradient.continuous δ θ
  rw [gradient_smoothedPerfRisk_eq_integral_gradient hLip δ θ,
    show gradient (perfRisk ℓ D) θ =
      ∫ _ : EuclideanSpace ℝ (Fin d), gradient (perfRisk ℓ D) θ
        ∂(uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1) by simp,
    ← integral_sub hint (integrable_const _)]
  refine (norm_integral_le_of_norm_le (integrable_const (δ * L)) ?_).trans_eq (by simp)
  filter_upwards [ae_mem_closedBall_uniformBallMeasure
    (0 : EuclideanSpace ℝ (Fin d)) 1] with w hw
  have hw1 : ‖w‖ ≤ 1 := by simpa using hw
  calc
    ‖gradient (perfRisk ℓ D) (θ + δ • w) - gradient (perfRisk ℓ D) θ‖
        ≤ L * ‖(θ + δ • w) - θ‖ := hLip.norm_gradient_sub_le (θ + δ • w) θ
    _ = L * (δ * ‖w‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    _ ≤ L * (δ * 1) := by gcongr; exact hLip.nonneg
    _ = δ * L := by ring

/-- **`O(δ)`-bias bound for the expected one-point gradient estimator**: under
`IsSmoothPerfRisk ℓ D L`, `0 < δ`, and `∀ θ', Integrable (ℓ θ') (D θ')`, the bias against
`gradient (perfRisk ℓ D) θ` is at most `δ * L`. -/
theorem norm_expected_onePointGradEst_sub_gradient_le
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L δ : ℝ} (hLip : IsSmoothPerfRisk ℓ D L) (hδ : 0 < δ)
    (hint : ∀ θ', Integrable (ℓ θ') (D θ')) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖(∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z, onePointGradEst ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) -
      gradient (perfRisk ℓ D) θ‖ ≤ δ * L := by
  rw [expected_onePointGradEst_eq_gradient_smoothedPerfRisk hδ hLip.continuous hint θ]
  exact norm_gradient_smoothedPerfRisk_sub_gradient_le hLip hδ θ

/-- Specialization of `norm_expected_onePointGradEst_sub_gradient_le` under `HasBoundedLoss`. -/
theorem norm_expected_onePointGradEst_sub_gradient_le_of_hasBoundedLoss
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L G δ : ℝ} [∀ θ', IsProbabilityMeasure (D θ')]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G) (hδ : 0 < δ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖(∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ z, onePointGradEst ℓ δ θ (u : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ • (u : EuclideanSpace ℝ (Fin d)))))
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) -
      gradient (perfRisk ℓ D) θ‖ ≤ δ * L :=
  norm_expected_onePointGradEst_sub_gradient_le hLip hδ
    (fun θ' ↦ hG.integrable θ' (D θ')) θ

/-- **Uniform gradient norm bound for smooth bounded performative risk**: under
`IsSmoothPerfRisk ℓ D L`, `HasBoundedLoss ℓ G`, and probability-measure values of `D`,
`‖gradient (perfRisk ℓ D) θ‖ ≤ 2 * Real.sqrt (L * G)` for every `θ`. -/
theorem norm_gradient_perfRisk_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G : ℝ}
    [∀ θ', IsProbabilityMeasure (D θ')]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (perfRisk ℓ D) θ‖ ≤ 2 * Real.sqrt (L * G) := by
  set g := gradient (perfRisk ℓ D) θ
  have hL : 0 < L := hLip.pos
  have hLG : 0 ≤ L * G := mul_nonneg hLip.nonneg hG.nonneg
  have hdesc := hLip.perfRisk_sub_le θ (θ - L⁻¹ • g)
  have hstep : (θ - L⁻¹ • g) - θ = -(L⁻¹ • g) := by abel
  have hinner : ⟪g, -(L⁻¹ • g)⟫ = -L⁻¹ * ‖g‖ ^ 2 := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm_sq : ‖-(L⁻¹ • g)‖ ^ 2 = (L⁻¹) ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow]
  rw [hstep, hinner, hnorm_sq] at hdesc
  have hθ_ub : perfRisk ℓ D θ ≤ G := (le_abs_self _).trans (hG.abs_perfRisk_le D θ)
  have hθ'_lb : -G ≤ perfRisk ℓ D (θ - L⁻¹ • g) :=
    (abs_le.mp (hG.abs_perfRisk_le D (θ - L⁻¹ • g))).1
  have hdiv : L⁻¹ * ‖g‖ ^ 2 - (L / 2) * ((L⁻¹) ^ 2 * ‖g‖ ^ 2) = ‖g‖ ^ 2 / (2 * L) := by
    field_simp [hL.ne']; ring
  have hhalf : ‖g‖ ^ 2 / (2 * L) ≤ 2 * G := by linarith
  have hsq : ‖g‖ ^ 2 ≤ (2 * Real.sqrt (L * G)) ^ 2 := by
    have hmul : ‖g‖ ^ 2 ≤ 4 * (L * G) := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * L)).mp hhalf
      linarith
    rwa [mul_pow, Real.sq_sqrt hLG, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact (Real.sqrt_sq (norm_nonneg g)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))

/-- **Decoupled performative risk perturbation bound under total-variation sensitivity**: under
`IsSmoothPerfRisk ℓ D L`, `HasBoundedLoss ℓ G`, and `HasLipschitzDistMap D L₁`,
`|decoupledPerfRisk ℓ D θ₁ θ₂ - perfRisk ℓ D θ₂| ≤ 2 * (G * L₁ + √(L * G)) * ‖θ₁ - θ₂‖ +
(L / 2) * ‖θ₁ - θ₂‖ ^ 2`. -/
theorem abs_decoupledPerfRisk_sub_perfRisk_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G L₁ : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hDist : HasLipschitzDistMap D L₁) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |decoupledPerfRisk ℓ D θ₁ θ₂ - perfRisk ℓ D θ₂| ≤
      2 * (G * L₁ + Real.sqrt (L * G)) * ‖θ₁ - θ₂‖ + (L / 2) * ‖θ₁ - θ₂‖ ^ 2 := by
  have hsplit : decoupledPerfRisk ℓ D θ₁ θ₂ - perfRisk ℓ D θ₂ =
      (decoupledPerfRisk ℓ D θ₁ θ₂ - perfRisk ℓ D θ₁) +
        (perfRisk ℓ D θ₁ - perfRisk ℓ D θ₂ - ⟪gradient (perfRisk ℓ D) θ₂, θ₁ - θ₂⟫) +
        ⟪gradient (perfRisk ℓ D) θ₂, θ₁ - θ₂⟫ := by ring
  have htv : |decoupledPerfRisk ℓ D θ₁ θ₂ - perfRisk ℓ D θ₁| ≤ 2 * G * L₁ * ‖θ₁ - θ₂‖ := by
    rw [decoupledPerfRisk_def, perfRisk_def, abs_sub_comm]
    calc
      |∫ z, ℓ θ₁ z ∂(D θ₁) - ∫ z, ℓ θ₁ z ∂(D θ₂)|
          ≤ 2 * G * probTvDist (D θ₁) (D θ₂) := hG.abs_integral_sub_integral_le θ₁ (D θ₁) (D θ₂)
      _ ≤ 2 * G * (L₁ * ‖θ₁ - θ₂‖) :=
          mul_le_mul_of_nonneg_left (hDist.probTvDist_le θ₁ θ₂) (mul_nonneg zero_le_two hG.nonneg)
      _ = 2 * G * L₁ * ‖θ₁ - θ₂‖ := by ring
  have hquad := hLip.abs_perfRisk_sub_perfRisk_sub_inner_le θ₂ θ₁
  have hgrad : |⟪gradient (perfRisk ℓ D) θ₂, θ₁ - θ₂⟫| ≤
      2 * Real.sqrt (L * G) * ‖θ₁ - θ₂‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_gradient_perfRisk_le hLip hG θ₂) (norm_nonneg _))
  rw [hsplit]
  exact ((abs_add_three _ _ _).trans (add_le_add (add_le_add htv hquad) hgrad)).trans_eq (by ring)

/-- Integral form of `abs_decoupledPerfRisk_sub_perfRisk_le`:
`|∫ z, (ℓ θ₁ z - ℓ θ₂ z) ∂(D θ₂)| ≤ 2 * (G * L₁ + √(L * G)) * ‖θ₁ - θ₂‖ + (L / 2) * ‖θ₁ - θ₂‖ ^ 2`.
-/
theorem abs_integral_loss_sub_le {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G L₁ : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hDist : HasLipschitzDistMap D L₁) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |∫ z, (ℓ θ₁ z - ℓ θ₂ z) ∂(D θ₂)| ≤
      2 * (G * L₁ + Real.sqrt (L * G)) * ‖θ₁ - θ₂‖ + (L / 2) * ‖θ₁ - θ₂‖ ^ 2 := by
  rw [integral_sub (hG.integrable θ₁ (D θ₂)) (hG.integrable θ₂ (D θ₂)),
    ← decoupledPerfRisk_def, ← perfRisk_def]
  exact abs_decoupledPerfRisk_sub_perfRisk_le hLip hG hDist θ₁ θ₂

private lemma abs_integral_sub_le_of_hasWassersteinSensitivity [PseudoMetricSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {G L₀ L₁ : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hG : HasBoundedLoss ℓ G) (hW : HasWassersteinSensitivity ℓ D L₀ L₁)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |∫ z, ℓ θ₁ z ∂(D θ₁) - ∫ z, ℓ θ₁ z ∂(D θ₂)| ≤ L₀ * L₁ * ‖θ₁ - θ₂‖ := by
  rcases hW.loss_lip_nonneg.eq_or_lt with rfl | hL₀_pos
  · have ⟨z₀⟩ : Nonempty Z := (D θ₁).nonempty_of_neZero
    have hconst (z : Z) : ℓ θ₁ z = ℓ θ₁ z₀ := by
      have h0 : |ℓ θ₁ z - ℓ θ₁ z₀| ≤ 0 := by simpa using hW.abs_loss_sub_le θ₁ z z₀
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    simp [hconst]
  · have h1Lip : LipschitzWith 1 (fun z ↦ L₀⁻¹ * ℓ θ₁ z) :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        rw [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hL₀_pos)]
        calc
          L₀⁻¹ * |ℓ θ₁ z₁ - ℓ θ₁ z₂| ≤ L₀⁻¹ * (L₀ * dist z₁ z₂) :=
            mul_le_mul_of_nonneg_left (hW.abs_loss_sub_le θ₁ z₁ z₂) (inv_nonneg.mpr hL₀_pos.le)
          _ = dist z₁ z₂ := by field_simp [hL₀_pos.ne']
    have hint₁ : Integrable (fun z ↦ L₀⁻¹ * ℓ θ₁ z) (D θ₁) :=
      (hG.integrable θ₁ (D θ₁)).const_mul L₀⁻¹
    have hint₂ : Integrable (fun z ↦ L₀⁻¹ * ℓ θ₁ z) (D θ₂) :=
      (hG.integrable θ₁ (D θ₂)).const_mul L₀⁻¹
    have hr : 0 ≤ L₁ * ‖θ₁ - θ₂‖ := mul_nonneg hW.dist_lip_nonneg (norm_nonneg _)
    have hfwd : ∫ z, L₀⁻¹ * ℓ θ₁ z ∂(D θ₁) - ∫ z, L₀⁻¹ * ℓ θ₁ z ∂(D θ₂) ≤ L₁ * ‖θ₁ - θ₂‖ := by
      have hkr := (ofReal_integral_sub_integral_le_wassersteinEDist_one
        h1Lip hint₁ hint₂).trans (hW.isEpsilonSensitive.wassersteinEDist_le θ₁ θ₂)
      rw [dist_eq_norm] at hkr
      exact (ENNReal.ofReal_le_ofReal_iff hr).mp hkr
    have hbwd : ∫ z, L₀⁻¹ * ℓ θ₁ z ∂(D θ₂) - ∫ z, L₀⁻¹ * ℓ θ₁ z ∂(D θ₁) ≤ L₁ * ‖θ₁ - θ₂‖ := by
      have hkr := (ofReal_integral_sub_integral_le_wassersteinEDist_one
        h1Lip hint₂ hint₁).trans (hW.isEpsilonSensitive.wassersteinEDist_le θ₂ θ₁)
      rw [dist_eq_norm, norm_sub_rev] at hkr
      exact (ENNReal.ofReal_le_ofReal_iff hr).mp hkr
    rw [integral_const_mul, integral_const_mul, ← mul_sub] at hfwd hbwd
    have hpos_le : ∫ z, ℓ θ₁ z ∂(D θ₁) - ∫ z, ℓ θ₁ z ∂(D θ₂) ≤ L₀ * L₁ * ‖θ₁ - θ₂‖ := by
      have hmul := mul_le_mul_of_nonneg_left hfwd hL₀_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hL₀_pos.ne', one_mul, ← mul_assoc] at hmul
    have hneg_le : -(L₀ * L₁ * ‖θ₁ - θ₂‖) ≤ ∫ z, ℓ θ₁ z ∂(D θ₁) - ∫ z, ℓ θ₁ z ∂(D θ₂) := by
      have hmul := mul_le_mul_of_nonneg_left hbwd hL₀_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hL₀_pos.ne', one_mul] at hmul
      linarith
    exact abs_le.mpr ⟨hneg_le, hpos_le⟩

/-- **Decoupled performative risk perturbation bound under `1`-Wasserstein sensitivity**: under
`IsSmoothPerfRisk ℓ D L`, `HasBoundedLoss ℓ G`, and `HasWassersteinSensitivity ℓ D L₀ L₁`,
`|decoupledPerfRisk ℓ D θ₁ θ₂ - perfRisk ℓ D θ₂| ≤ (L₀ * L₁ + 2 * √(L * G)) * ‖θ₁ - θ₂‖ +
(L / 2) * ‖θ₁ - θ₂‖ ^ 2`. -/
theorem abs_decoupledPerfRisk_sub_perfRisk_le_of_wasserstein [PseudoMetricSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L G L₀ L₁ : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hW : HasWassersteinSensitivity ℓ D L₀ L₁) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |decoupledPerfRisk ℓ D θ₁ θ₂ - perfRisk ℓ D θ₂| ≤
      (L₀ * L₁ + 2 * Real.sqrt (L * G)) * ‖θ₁ - θ₂‖ + (L / 2) * ‖θ₁ - θ₂‖ ^ 2 := by
  have hsplit : decoupledPerfRisk ℓ D θ₁ θ₂ - perfRisk ℓ D θ₂ =
      (decoupledPerfRisk ℓ D θ₁ θ₂ - perfRisk ℓ D θ₁) +
        (perfRisk ℓ D θ₁ - perfRisk ℓ D θ₂ - ⟪gradient (perfRisk ℓ D) θ₂, θ₁ - θ₂⟫) +
        ⟪gradient (perfRisk ℓ D) θ₂, θ₁ - θ₂⟫ := by ring
  have hwass : |decoupledPerfRisk ℓ D θ₁ θ₂ - perfRisk ℓ D θ₁| ≤ L₀ * L₁ * ‖θ₁ - θ₂‖ := by
    rw [decoupledPerfRisk_def, perfRisk_def, abs_sub_comm]
    exact abs_integral_sub_le_of_hasWassersteinSensitivity hG hW θ₁ θ₂
  have hquad := hLip.abs_perfRisk_sub_perfRisk_sub_inner_le θ₂ θ₁
  have hgrad : |⟪gradient (perfRisk ℓ D) θ₂, θ₁ - θ₂⟫| ≤
      2 * Real.sqrt (L * G) * ‖θ₁ - θ₂‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_gradient_perfRisk_le hLip hG θ₂) (norm_nonneg _))
  rw [hsplit]
  exact ((abs_add_three _ _ _).trans (add_le_add (add_le_add hwass hquad) hgrad)).trans_eq (by ring)

/-- Integral form of `abs_decoupledPerfRisk_sub_perfRisk_le_of_wasserstein`:
`|∫ z, (ℓ θ₁ z - ℓ θ₂ z) ∂(D θ₂)| ≤ (L₀ * L₁ + 2 * √(L * G)) * ‖θ₁ - θ₂‖ + (L / 2) * ‖θ₁ - θ₂‖ ^ 2`.
-/
theorem abs_integral_loss_sub_le_of_wasserstein [PseudoMetricSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L G L₀ L₁ : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hW : HasWassersteinSensitivity ℓ D L₀ L₁) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |∫ z, (ℓ θ₁ z - ℓ θ₂ z) ∂(D θ₂)| ≤
      (L₀ * L₁ + 2 * Real.sqrt (L * G)) * ‖θ₁ - θ₂‖ + (L / 2) * ‖θ₁ - θ₂‖ ^ 2 := by
  rw [integral_sub (hG.integrable θ₁ (D θ₂)) (hG.integrable θ₂ (D θ₂)),
    ← decoupledPerfRisk_def, ← perfRisk_def]
  exact abs_decoupledPerfRisk_sub_perfRisk_le_of_wasserstein hLip hG hW θ₁ θ₂

end AuxiliaryLemmas

end Papers.arxiv_2310_05792
