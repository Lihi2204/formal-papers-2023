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
public import Papers.arxiv_2310_05792.InnerEpoch
public import Papers.arxiv_2310_05792.Algorithm

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2310_05792.ProbTVBounds
import Papers.arxiv_2310_05792.RateBounds

/-!
# Non-Smooth Performative Risk Optimization Decomposition and Term Bounds

This module formalizes the smoothed gradient-norm and proximity-gap metrics, the four-term
non-smooth decomposition (`I₅`–`I₈`), and individual upper bounds `termI5_le`–`termI8_le` for
Appendix E (*Non-smooth Analysis*) of Haitong Liu, Qiang Li, and Hoi-To Wai, *Two-timescale
Derivative Free Optimization for Performative Prediction with Markovian Data* (`arXiv:2310.05792v4`)
under standard Lean axioms. Theorem E.1 and Corollary E.1 are derived from these bounds in
`Papers.arxiv_2310_05792.NonsmoothResults`.

## Main declarations

* **Smoothed stationarity metrics & four-term decomposition**:
  `Papers.arxiv_2310_05792.smoothedGradNormSqSum`,
  `Papers.arxiv_2310_05792.avgSmoothedGradNormSq`,
  `Papers.arxiv_2310_05792.avgProximityGap`,
  `Papers.arxiv_2310_05792.termI5`,
  `Papers.arxiv_2310_05792.termI6`,
  `Papers.arxiv_2310_05792.termI7`,
  `Papers.arxiv_2310_05792.termI8`,
  `Papers.arxiv_2310_05792.smoothedGradNormSqSum_le_sum_four_terms`,
  `Papers.arxiv_2310_05792.nonsmooth_gradNormSqSum_decomposition`.
* **Bounds on `I₅`, `I₆`, `I₇`, `I₈`**:
  `Papers.arxiv_2310_05792.termI5_le`,
  `Papers.arxiv_2310_05792.norm_epochBiasDelta_nonsmooth_le`,
  `Papers.arxiv_2310_05792.termI6_le`,
  `Papers.arxiv_2310_05792.termI7_le_log`,
  `Papers.arxiv_2310_05792.termI7_le`,
  `Papers.arxiv_2310_05792.termI8_le`.

## Source correspondence

Read against `arXiv:2310.05792v4`:

* `appendix.tex`, Proof of Theorem E.1 (lines 436–577): `smoothedGradNormSqSum`,
  `avgSmoothedGradNormSq`, `avgProximityGap`, `termI5`, `termI6`, `termI7`, `termI8`,
  `smoothedGradNormSqSum_le_sum_four_terms`, `nonsmooth_gradNormSqSum_decomposition`,
  `termI5_le`, `norm_epochBiasDelta_nonsmooth_le`, `termI6_le`, `termI7_le_log`,
  `termI7_le`, `termI8_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization
  Preorder ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 1. Smoothed Stationarity Metrics and Four-Term Non-Smooth Decomposition -/

section Decomposition

private lemma nontrivial_euclideanSpace_of_neZero' (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp 0) h; simp at this⟩⟩

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Cumulative expected squared smoothed-gradient norm
`∑ k ∈ range (t + 1), ∫ ω, ‖∇𝓛_{δ_k}(θ_k(ω))‖ ^ 2 ∂P` over outer epochs `0 ≤ k ≤ t`. -/
def smoothedGradNormSqSum (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1),
    ∫ ω, ‖gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P

/-- Definitional unfolding of `smoothedGradNormSqSum`. -/
theorem smoothedGradNormSqSum_def (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    smoothedGradNormSqSum P ℓ D δ η lam τ t =
      ∑ k ∈ Finset.range (t + 1),
        ∫ ω, ‖gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P := by rfl

/-- Time-averaged expected squared smoothed-gradient norm
`𝓑(t) = (1 / (1 + t)) * smoothedGradNormSqSum P ℓ D δ η lam τ t`. -/
def avgSmoothedGradNormSq (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  (1 / (1 + (t : ℝ))) * smoothedGradNormSqSum P ℓ D δ η lam τ t

/-- Definitional unfolding of `avgSmoothedGradNormSq`. -/
theorem avgSmoothedGradNormSq_def (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    avgSmoothedGradNormSq P ℓ D δ η lam τ t =
      (1 / (1 + (t : ℝ))) * smoothedGradNormSqSum P ℓ D δ η lam τ t := by rfl

/-- Uniform random stopping identity for the smoothed gradient norm over `Fin (T + 1)`. -/
theorem dfo_uniform_stop_smoothed_expectation (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (T : ℕ) :
    ∫ s : Fin (T + 1),
        (∫ ω, ‖gradient (smoothedPerfRisk ℓ D (δ s)) (dfoTheta ℓ δ η lam τ s ω)‖ ^ 2 ∂P)
        ∂(Measure.uniformOfFinset (Finset.univ : Finset (Fin (T + 1)))) =
      avgSmoothedGradNormSq P ℓ D δ η lam τ T := by
  rw [avgSmoothedGradNormSq_def, smoothedGradNormSqSum_def]
  exact integral_uniformOfFinset_univ_fin T fun k ↦
    ∫ ω, ‖gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P

/-- Time-averaged expected smoothing proximity gap
`(1 / (1 + t)) * ∑ k ∈ range (t + 1), ∫ ω, |𝓛_{δ_k}(θ_k(ω)) - 𝓛(θ_k(ω))| ∂P`. -/
def avgProximityGap (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  (1 / (1 + (t : ℝ))) * ∑ k ∈ Finset.range (t + 1),
    ∫ ω, |smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
      perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω)| ∂P

/-- Definitional unfolding of `avgProximityGap`. -/
theorem avgProximityGap_def (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    avgProximityGap P ℓ D δ η lam τ t =
      (1 / (1 + (t : ℝ))) * ∑ k ∈ Finset.range (t + 1),
        ∫ ω, |smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
          perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω)| ∂P := by rfl

/-- Fifth decomposition term `I₅(t)`: smoothed-objective progress across outer epochs scaled by
`(1 - lam) / η k`. -/
def termI5 (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), ((1 - lam) / η k) *
    ∫ ω, (smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
      smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) ∂P

/-- Definitional unfolding of `termI5`. -/
theorem termI5_def (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    termI5 P ℓ D δ η lam τ t =
      ∑ k ∈ Finset.range (t + 1), ((1 - lam) / η k) *
        ∫ ω, (smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
          smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) ∂P := by rfl

/-- Sixth decomposition term `I₆(t)`: smoothed-gradient inner product against Markovian and
within-epoch drift deviations. -/
def termI6 (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  (1 - lam) * ∑ k ∈ Finset.range (t + 1),
    ∫ ω, ⟪gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω),
      ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) •
        ((∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
            (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
            ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))) -
          dfoGradEst ℓ δ η lam τ k m ω)⟫ ∂P

/-- Definitional unfolding of `termI6`. -/
theorem termI6_def (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    termI6 P ℓ D δ η lam τ t =
      (1 - lam) * ∑ k ∈ Finset.range (t + 1),
        ∫ ω, ⟪gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω),
          ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) •
            ((∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
                (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
                ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))) -
              dfoGradEst ℓ δ η lam τ k m ω)⟫ ∂P := by rfl

/-- Seventh decomposition term `I₇(t)`: finite-epoch geometric-weight truncation residual
`∑ k ∈ range (t + 1), lam ^ (τ k) * ∫ ω, ‖∇𝓛_{δ_k}(θ_k(ω))‖ ^ 2 ∂P`. -/
def termI7 (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1),
    lam ^ (τ k) * ∫ ω, ‖gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P

/-- Definitional unfolding of `termI7`. -/
theorem termI7_def (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    termI7 P ℓ D δ η lam τ t =
      ∑ k ∈ Finset.range (t + 1),
        lam ^ (τ k) *
          ∫ ω, ‖gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P := by rfl

/-- Eighth decomposition term `I₈(t)`: quadratic ball-smoothing curvature penalty from accumulated
epoch updates with composite Lipschitz modulus `Lbar`. -/
def termI8 (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (Lbar : ℝ)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) : ℝ :=
  ((d : ℝ) * Lbar * (1 - lam) / 2) *
    ∑ k ∈ Finset.range (t + 1), (η k / δ k) * ∫ ω, ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2 ∂P

/-- Definitional unfolding of `termI8`. -/
theorem termI8_def (P : Measure (Π n, OuterX d Z n)) (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (Lbar : ℝ) (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    termI8 P ℓ Lbar δ η lam τ t =
      ((d : ℝ) * Lbar * (1 - lam) / 2) *
        ∑ k ∈ Finset.range (t + 1), (η k / δ k) * ∫ ω, ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2 ∂P := by
  rfl

private lemma continuous_gradient_smoothedPerfRisk'
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z} {δ : ℝ}
    (hcont : Continuous (perfRisk ℓ D)) (hδ : 0 < δ) :
    Continuous (gradient (smoothedPerfRisk ℓ D δ)) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    ((contDiff_smoothedPerfRisk hcont hδ).continuous_fderiv one_ne_zero)

private lemma continuous_stationaryGradEst'
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z} (δ : ℝ)
    (hcont : Continuous (perfRisk ℓ D)) (h_loss_int : ∀ θ', Integrable (ℓ θ') (D θ')) :
    Continuous fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∫ z, onePointGradEst ℓ δ q.1 q.2 z ∂(D (q.1 + δ • q.2)) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∫ z, onePointGradEst ℓ δ q.1 q.2 z ∂(D (q.1 + δ • q.2))) =
      fun q ↦ ((d : ℝ) / δ) • (perfRisk ℓ D (q.1 + δ • q.2) • q.2) :=
    funext fun ⟨θ, u⟩ ↦ integral_onePointGradEst_eq δ θ u (h_loss_int (θ + δ • u))
  rw [heq]; fun_prop

private lemma integral_inner_smoothedGrad_stationary_sub_eq_zero
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {M : ℝ≥0} {G : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : LipschitzWith M (perfRisk ℓ D)) (hG : HasBoundedLoss ℓ G)
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {k : ℕ} (hδ : 0 < δ k) :
    ∫ ω, ⟪gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω),
        gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω) -
          ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
            (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
            ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))⟫
      ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ = 0 := by
  have := nontrivial_euclideanSpace_of_neZero' d
  have h_loss_int : ∀ θ', Integrable (ℓ θ') (D θ') := fun θ' ↦ hG.integrable θ' (D θ')
  let f : (EuclideanSpace ℝ (Fin d) × Z) → OuterX d Z (k + 1) → ℝ := fun st p ↦
    ⟪gradient (smoothedPerfRisk ℓ D (δ k)) st.1,
      gradient (smoothedPerfRisk ℓ D (δ k)) st.1 -
        ∫ z, onePointGradEst ℓ (δ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) z
          ∂(D (st.1 + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))⟫
  have hf_meas : Measurable (Function.uncurry f) := by
    let Q := (EuclideanSpace ℝ (Fin d) × Z) × OuterX d Z (k + 1)
    have hsm_meas : Measurable fun q : Q ↦ gradient (smoothedPerfRisk ℓ D (δ k)) q.1.1 :=
      (continuous_gradient_smoothedPerfRisk' hLip.continuous hδ).measurable.comp
        (measurable_fst.comp measurable_fst)
    have hstat_meas : Measurable fun q : Q ↦
        ∫ z, onePointGradEst ℓ (δ k) q.1.1 (q.2.1 : EuclideanSpace ℝ (Fin d)) z
          ∂(D (q.1.1 + δ k • (q.2.1 : EuclideanSpace ℝ (Fin d)))) :=
      (continuous_stationaryGradEst' (δ k) hLip.continuous h_loss_int).measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)))
    exact (continuous_inner (𝕜 := ℝ)).measurable.comp
      (hsm_meas.prodMk (hsm_meas.sub hstat_meas))
  have hf_bdd : ∃ C : ℝ, ∀ st p, |f st p| ≤ C := by
    refine ⟨(M : ℝ) * ((M : ℝ) + (d : ℝ) * G / δ k), fun st p ↦ ?_⟩
    have hg_le : ‖gradient (smoothedPerfRisk ℓ D (δ k)) st.1‖ ≤ (M : ℝ) :=
      norm_gradient_smoothedPerfRisk_le hLip (δ k) st.1
    have hstat_le :
        ‖∫ z, onePointGradEst ℓ (δ k) st.1 (p.1 : EuclideanSpace ℝ (Fin d)) z
            ∂(D (st.1 + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))‖ ≤ (d : ℝ) * G / δ k :=
      (norm_integral_le_of_norm_le (integrable_const ((d : ℝ) * G / δ k))
        (Filter.Eventually.of_forall fun _ ↦ norm_onePointGradEst_sphere_le hδ
          (hG.abs_le _ _))).trans_eq (by simp)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hg_le ((norm_sub_le _ _).trans (add_le_add hg_le hstat_le))
        (norm_nonneg _) (NNReal.coe_nonneg M))
  simp_rw [dfoDir_def]
  change ∫ ω, f (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) (ω (k + 1))
    ∂dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ = 0
  rw [disintegrate_outerEpoch μ₀ hT ℓ hG.measurable_uncurry δ η lam τ k hf_meas hf_bdd]
  have hinner_zero (θ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
      ∫ p, f (θ, z₀) p ∂outerEpochKernel hT ℓ hG.measurable_uncurry δ η lam τ k (θ, z₀) = 0 := by
    let ψ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) := fun u ↦
      gradient (smoothedPerfRisk ℓ D (δ k)) θ -
        ∫ z, onePointGradEst ℓ (δ k) θ (u : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ k • (u : EuclideanSpace ℝ (Fin d))))
    have hψ_cont : Continuous ψ :=
      continuous_const.sub ((continuous_stationaryGradEst' (δ k) hLip.continuous h_loss_int).comp
        (continuous_const.prodMk continuous_subtype_val))
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_cont.continuousOn
    have hψ_int : Integrable ψ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      Integrable.of_bound hψ_cont.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun u ↦ hB u (Set.mem_univ u))
    let Lθ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (smoothedPerfRisk ℓ D (δ k)) θ)
    obtain ⟨Cf, hCf⟩ := hf_bdd
    have hf_int_epoch : Integrable (fun p : OuterX d Z (k + 1) ↦ f (θ, z₀) p)
        (outerEpochKernel hT ℓ hG.measurable_uncurry δ η lam τ k (θ, z₀)) :=
      Integrable.of_bound
        (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        Cf (Filter.Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hCf (θ, z₀) p)
    rw [integral_outerEpochKernel hT ℓ hG.measurable_uncurry δ η lam τ k θ z₀ hf_int_epoch]
    have hconst_z (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        ∫ _zSeq, f (θ, z₀) (u, _zSeq)
          ∂innerTrajKernel hT ℓ hG.measurable_uncurry (δ k) (η k) lam (τ k) (θ, u, z₀) =
          Lθ (ψ u) := by
      change ∫ _zSeq, Lθ (ψ u)
        ∂innerTrajKernel hT ℓ hG.measurable_uncurry (δ k) (η k) lam (τ k) (θ, u, z₀) = Lθ (ψ u)
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hconst_z]; rw [Lθ.integral_comp_comm hψ_int]
    have hstat_u_int : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ z, onePointGradEst ℓ (δ k) θ (u : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ k • (u : EuclideanSpace ℝ (Fin d)))))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
      refine Integrable.of_bound
        (((continuous_stationaryGradEst' (δ k) hLip.continuous h_loss_int).comp
          (continuous_const.prodMk continuous_subtype_val)).aestronglyMeasurable)
        ((d : ℝ) * G / δ k) (Filter.Eventually.of_forall fun u ↦ ?_)
      exact (norm_integral_le_of_norm_le (integrable_const ((d : ℝ) * G / δ k))
        (Filter.Eventually.of_forall fun _ ↦ norm_onePointGradEst_sphere_le hδ
          (hG.abs_le _ _))).trans_eq (by simp)
    have hψ_zero : ∫ u, ψ u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
      dsimp only [ψ]
      rw [integral_sub (integrable_const _) hstat_u_int,
        expected_onePointGradEst_eq_gradient_smoothedPerfRisk hδ hLip.continuous h_loss_int θ,
        integral_const, probReal_univ, one_smul, sub_self]
    rw [hψ_zero, map_zero]
  simp_rw [hinner_zero, integral_zero]

/-- **Sharp four-term smoothed-gradient decomposition**: under `HasLipschitzLoss ℓ L₀`,
`HasBoundedLoss ℓ G`, `HasLipschitzDistMap D L₁`, `HasSmoothKernel T L₂`, `0 < η k`, `0 < δ k`
(`k ≤ t`), and `lam < 1`,
`smoothedGradNormSqSum P ℓ D δ η lam τ t ≤ termI5 + termI6 + termI7 + termI8` for
`P = dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ`. -/
theorem smoothedGradNormSqSum_le_sum_four_terms
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ G L₁ : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {t : ℕ}
    (hη : ∀ k ≤ t, 0 < η k) (hδ : ∀ k ≤ t, 0 < δ k) (hlam : lam < 1) :
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    smoothedGradNormSqSum P ℓ D δ η lam τ t ≤
      termI5 P ℓ D δ η lam τ t + termI6 P ℓ D δ η lam τ t +
        termI7 P ℓ D δ η lam τ t + termI8 P ℓ (L₀ + 2 * L₁ * G) δ η lam τ t := by
  intro P
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam
  let Lbar : ℝ := L₀ + 2 * L₁ * G
  have hLbar_pos : 0 < Lbar := by dsimp [Lbar]; linarith [hLipLoss.pos, mul_pos hD.pos hG.pos]
  have hLip := lipschitzWith_perfRisk hLipLoss hG hD
  have h_loss_int : ∀ θ', Integrable (ℓ θ') (D θ') := fun θ' ↦ hG.integrable θ' (D θ')
  rw [smoothedGradNormSqSum_def, termI5_def, termI6_def, termI7_def, termI8_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hηk : 0 < η k := hη k hkt
  have hδk : 0 < δ k := hδ k hkt
  let gtk := fun ω : Π n, OuterX d Z n ↦
    gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)
  let Sk := fun ω : Π n, OuterX d Z n ↦ dfoEpochSum ℓ δ η lam τ k ω
  let μk := fun ω : Π n, OuterX d Z n ↦ ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
    (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
    ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))
  let Wk : ℝ := ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m)
  have hWk_eq : (1 - lam) * Wk = 1 - lam ^ (τ k) := by
    dsimp [Wk]; rw [sum_Icc_lam_pow_eq hlam.ne, mul_div_cancel₀ _ h1m.ne']
  have hgtk_meas : Measurable gtk :=
    (continuous_gradient_smoothedPerfRisk' hLip.continuous hδk).measurable.comp
      (dfoTheta_measurable hG.measurable_uncurry δ η lam τ k)
  have hSk_meas : Measurable Sk := dfoEpochSum_measurable hG.measurable_uncurry δ η lam τ k
  have hμk_meas : Measurable μk :=
    (continuous_stationaryGradEst' (δ k) hLip.continuous h_loss_int).measurable.comp
      ((dfoTheta_measurable hG.measurable_uncurry δ η lam τ k).prodMk
        (measurable_subtype_coe.comp (dfoDir_measurable k)))
  have hgtk_le (ω : Π n, OuterX d Z n) : ‖gtk ω‖ ≤ Lbar :=
    norm_gradient_smoothedPerfRisk_le hLip (δ k) (dfoTheta ℓ δ η lam τ k ω)
  have hμk_le (ω : Π n, OuterX d Z n) : ‖μk ω‖ ≤ (d : ℝ) * G / δ k :=
    (norm_integral_le_of_norm_le (integrable_const ((d : ℝ) * G / δ k))
      (Filter.Eventually.of_forall fun _ ↦ norm_onePointGradEst_sphere_le hδk
        (hG.abs_le _ _))).trans_eq (by simp)
  let CSk : ℝ := ∑ m ∈ Finset.Icc 1 (τ k), |lam| ^ (τ k - m) * ((d : ℝ) * G / δ k)
  have hSk_le (ω : Π n, OuterX d Z n) : ‖Sk ω‖ ≤ CSk := by
    rw [show Sk ω = dfoEpochSum ℓ δ η lam τ k ω from rfl, dfoEpochSum_eq_sum_dfoGradEst]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (norm_dfoGradEst_le hG hδk m ω) (pow_nonneg (abs_nonneg lam) _)
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gtk ω‖ ^ 2) P := by
    refine Integrable.of_bound (hgtk_meas.norm.pow_const 2).aestronglyMeasurable (Lbar ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgtk_le ω) 2
  have hsum_sq_int : Integrable (fun ω ↦ ‖Sk ω‖ ^ 2) P := by
    refine Integrable.of_bound (hSk_meas.norm.pow_const 2).aestronglyMeasurable (CSk ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hSk_le ω) 2
  have hsm_cont : Continuous (smoothedPerfRisk ℓ D (δ k)) :=
    (differentiable_smoothedPerfRisk hLip.continuous hδk).continuous
  have hrk_int (j : ℕ) :
      Integrable (fun ω ↦ smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ j ω)) P :=
    Integrable.of_bound
      (hsm_cont.measurable.comp (dfoTheta_measurable hG.measurable_uncurry δ η lam τ j)
        |>.aestronglyMeasurable) G
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hG.abs_smoothedPerfRisk_le D (δ k) _)
  have hI6_fun_eq : (fun ω ↦ ⟪gtk ω, ∑ m ∈ Finset.Icc 1 (τ k),
        lam ^ (τ k - m) • (μk ω - dfoGradEst ℓ δ η lam τ k m ω)⟫) =
      fun ω ↦ Wk * ⟪gtk ω, μk ω⟫ - ⟪gtk ω, Sk ω⟫ := by
    funext ω
    have hsum_sub : (∑ m ∈ Finset.Icc 1 (τ k),
        lam ^ (τ k - m) • (μk ω - dfoGradEst ℓ δ η lam τ k m ω)) = Wk • μk ω - Sk ω := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [← dfoEpochSum_eq_sum_dfoGradEst]
    rw [hsum_sub, inner_sub_right, real_inner_smul_right]
  have hinner_gμ_int : Integrable (fun ω ↦ ⟪gtk ω, μk ω⟫) P :=
    Integrable.of_bound (Continuous.measurable2 continuous_inner hgtk_meas hμk_meas
      |>.aestronglyMeasurable) (Lbar * ((d : ℝ) * G / δ k))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hgtk_le ω) (hμk_le ω) (norm_nonneg _) hLbar_pos.le))
  have hinner_gS_int : Integrable (fun ω ↦ ⟪gtk ω, Sk ω⟫) P := by
    refine Integrable.of_bound (Continuous.measurable2 continuous_inner hgtk_meas hSk_meas
      |>.aestronglyMeasurable) (Lbar * CSk)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hgtk_le ω) (hSk_le ω) (norm_nonneg _) hLbar_pos.le)
  have hI6_int : Integrable (fun ω ↦ ⟪gtk ω, ∑ m ∈ Finset.Icc 1 (τ k),
      lam ^ (τ k - m) • (μk ω - dfoGradEst ℓ δ η lam τ k m ω)⟫) P := by
    rw [hI6_fun_eq]; exact (hinner_gμ_int.const_mul Wk).sub hinner_gS_int
  have hmid_int : Integrable (fun ω ↦ ⟪gtk ω, gtk ω - μk ω⟫) P := by
    have heq : (fun ω ↦ ⟪gtk ω, gtk ω - μk ω⟫) = fun ω ↦ ‖gtk ω‖ ^ 2 - ⟪gtk ω, μk ω⟫ :=
      funext fun ω ↦ by rw [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [heq]; exact hgrad_sq_int.sub hinner_gμ_int
  have hmid_zero : ∫ ω, ⟪gtk ω, gtk ω - μk ω⟫ ∂P = 0 :=
    integral_inner_smoothedGrad_stationary_sub_eq_zero μ₀ hT hLip hG hδk
  let rhsFun : (Π n, OuterX d Z n) → ℝ := fun ω ↦
    ((1 - lam) / η k) * (smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
        smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) +
      (1 - lam) * ⟪gtk ω, ∑ m ∈ Finset.Icc 1 (τ k),
        lam ^ (τ k - m) • (μk ω - dfoGradEst ℓ δ η lam τ k m ω)⟫ +
      ((1 - lam) * Wk) * ⟪gtk ω, gtk ω - μk ω⟫ +
      lam ^ (τ k) * ‖gtk ω‖ ^ 2 +
      (((d : ℝ) * Lbar * (1 - lam) / 2) * (η k / δ k)) * ‖Sk ω‖ ^ 2
  have hpw (ω : Π n, OuterX d Z n) : ‖gtk ω‖ ^ 2 ≤ rhsFun ω := by
    have hdesc := smoothedPerfRisk_sub_le hLip hδk
      (dfoTheta ℓ δ η lam τ k ω) (dfoTheta ℓ δ η lam τ (k + 1) ω)
    have hdiff : dfoTheta ℓ δ η lam τ (k + 1) ω - dfoTheta ℓ δ η lam τ k ω = -(η k • Sk ω) := by
      rw [dfoTheta_succ]; abel
    have hinner_step : ⟪gtk ω, -(η k • Sk ω)⟫ = -η k * ⟪gtk ω, Sk ω⟫ := by
      rw [inner_neg_right, real_inner_smul_right]; ring
    have hnorm_step : ‖-(η k • Sk ω)‖ ^ 2 = (η k) ^ 2 * ‖Sk ω‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hηk.le, mul_pow]
    rw [hdiff, hinner_step, hnorm_step] at hdesc
    have hmul := mul_le_mul_of_nonneg_left hdesc (div_pos h1m hηk).le
    have hmul_lhs : ((1 - lam) / η k) *
        (smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω) -
          smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) - -η k * ⟪gtk ω, Sk ω⟫) =
        -((1 - lam) / η k) * (smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
          smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) +
          (1 - lam) * ⟪gtk ω, Sk ω⟫ := by
      field_simp [hηk.ne']; ring
    have hmul_rhs : ((1 - lam) / η k) * (((d : ℝ) * Lbar / (2 * δ k)) *
        ((η k) ^ 2 * ‖Sk ω‖ ^ 2)) =
        (((d : ℝ) * Lbar * (1 - lam) / 2) * (η k / δ k)) * ‖Sk ω‖ ^ 2 := by
      field_simp [hηk.ne', hδk.ne']
    change ((1 - lam) / η k) *
        (smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω) -
          smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) - -η k * ⟪gtk ω, Sk ω⟫) ≤
        ((1 - lam) / η k) * (((d : ℝ) * Lbar / (2 * δ k)) *
          ((η k) ^ 2 * ‖Sk ω‖ ^ 2)) at hmul
    rw [hmul_lhs, hmul_rhs] at hmul
    have hrhs_alg : rhsFun ω =
        ((1 - lam) / η k) * (smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
          smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) +
        (‖gtk ω‖ ^ 2 - (1 - lam) * ⟪gtk ω, Sk ω⟫) +
        (((d : ℝ) * Lbar * (1 - lam) / 2) * (η k / δ k)) * ‖Sk ω‖ ^ 2 := by
      dsimp only [rhsFun]
      rw [congrFun hI6_fun_eq ω, inner_sub_right, real_inner_self_eq_norm_sq]
      calc
        _ = ((1 - lam) / η k) * (smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
              smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) +
            (((1 - lam) * Wk + lam ^ (τ k)) * ‖gtk ω‖ ^ 2 - (1 - lam) * ⟪gtk ω, Sk ω⟫) +
            (((d : ℝ) * Lbar * (1 - lam) / 2) * (η k / δ k)) * ‖Sk ω‖ ^ 2 := by ring
        _ = _ := by rw [hWk_eq]; ring
    linarith
  have ht1 : Integrable (fun ω ↦ ((1 - lam) / η k) *
      (smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
        smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω))) P :=
    ((hrk_int k).sub (hrk_int (k + 1))).const_mul ((1 - lam) / η k)
  have ht2 : Integrable (fun ω ↦ (1 - lam) * ⟪gtk ω, ∑ m ∈ Finset.Icc 1 (τ k),
      lam ^ (τ k - m) • (μk ω - dfoGradEst ℓ δ η lam τ k m ω)⟫) P :=
    hI6_int.const_mul (1 - lam)
  have ht3 : Integrable (fun ω ↦ ((1 - lam) * Wk) * ⟪gtk ω, gtk ω - μk ω⟫) P :=
    hmid_int.const_mul ((1 - lam) * Wk)
  have ht4 : Integrable (fun ω ↦ lam ^ (τ k) * ‖gtk ω‖ ^ 2) P :=
    hgrad_sq_int.const_mul (lam ^ (τ k))
  have ht5 : Integrable (fun ω ↦
      (((d : ℝ) * Lbar * (1 - lam) / 2) * (η k / δ k)) * ‖Sk ω‖ ^ 2) P :=
    hsum_sq_int.const_mul (((d : ℝ) * Lbar * (1 - lam) / 2) * (η k / δ k))
  have hrhs_int : Integrable rhsFun P :=
    (((ht1.fun_add ht2).fun_add ht3).fun_add ht4).fun_add ht5
  refine (integral_mono hgrad_sq_int hrhs_int hpw).trans_eq ?_
  dsimp only [rhsFun]
  rw [integral_add (((ht1.fun_add ht2).fun_add ht3).fun_add ht4) ht5,
    integral_add ((ht1.fun_add ht2).fun_add ht3) ht4,
    integral_add (ht1.fun_add ht2) ht3,
    integral_add ht1 ht2,
    integral_const_mul, integral_const_mul, integral_const_mul, hmid_zero, mul_zero, add_zero,
    integral_const_mul, integral_const_mul, mul_assoc]

/-- **Four-term non-smooth gradient-norm decomposition** (`appendix.tex`, lines 457–468): under
`HasLipschitzLoss ℓ L₀`, `HasBoundedLoss ℓ G`, `HasLipschitzDistMap D L₁`, `HasSmoothKernel T L₂`,
`0 < η k`, `0 < δ k` (`k ≤ t`), and `0 ≤ lam < 1`,
`(1 - lam) * smoothedGradNormSqSum P ℓ D δ η lam τ t ≤ termI5 + termI6 + termI7 + termI8`. -/
theorem nonsmooth_gradNormSqSum_decomposition
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ G L₁ : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {t : ℕ}
    (hη : ∀ k ≤ t, 0 < η k) (hδ : ∀ k ≤ t, 0 < δ k) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) :
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    (1 - lam) * smoothedGradNormSqSum P ℓ D δ η lam τ t ≤
      termI5 P ℓ D δ η lam τ t + termI6 P ℓ D δ η lam τ t +
        termI7 P ℓ D δ η lam τ t + termI8 P ℓ (L₀ + 2 * L₁ * G) δ η lam τ t := by
  intro P
  have hsum_nonneg : 0 ≤ smoothedGradNormSqSum P ℓ D δ η lam τ t :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  exact (mul_le_of_le_one_left hsum_nonneg (sub_le_self 1 hlam₀)).trans
    (smoothedGradNormSqSum_le_sum_four_terms μ₀ hT hLipLoss hG hD hη hδ hlam₁)

end Decomposition

/-! ### 2. Quantitative Bounds on `I₅`, `I₆`, `I₇`, and `I₈` -/

section TermBounds

private lemma sum_weighted_sub_le_sub {w a : ℕ → ℝ} {G : ℝ} (hw₀ : 0 ≤ w 0)
    (hw_mono : ∀ k, w k ≤ w (k + 1)) (ha : ∀ k, a k ≤ G) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), w k * (a k - a (k + 1)) ≤ G * w t - w t * a (t + 1) := by
  induction t with
  | zero => simp; nlinarith [ha 0]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hmono : 0 ≤ w (t + 1) - w t := sub_nonneg.mpr (hw_mono t)
    have hat1 : a (t + 1) ≤ G := ha (t + 1)
    nlinarith

private lemma sum_weighted_sub_le {w a : ℕ → ℝ} {G : ℝ} (hw₀ : 0 ≤ w 0)
    (hw_mono : ∀ k, w k ≤ w (k + 1)) (ha : ∀ k, |a k| ≤ G) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), w k * (a k - a (k + 1)) ≤ 2 * G * w t := by
  have hwt : 0 ≤ w t := by
    induction t with
    | zero => exact hw₀
    | succ t ih => exact ih.trans (hw_mono t)
  have h1 := sum_weighted_sub_le_sub hw₀ hw_mono (fun k ↦ (le_abs_self _).trans (ha k)) t
  have h2 : -G ≤ a (t + 1) := (abs_le.mp (ha (t + 1))).1
  nlinarith

private lemma rpow_neg_sub_succ_le {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (1 + (k : ℝ)) ^ (-β) - (1 + ((k + 1 : ℕ) : ℝ)) ^ (-β) ≤
      β * (1 + (k : ℝ)) ^ (-β - 1) := by
  have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hp_ne : -β - 1 ≠ -1 := by linarith
  have h0_notin : (0 : ℝ) ∉ Set.uIcc (1 + (k : ℝ)) (1 + ((k + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le (by push_cast; linarith)]
    intro hm; linarith [hm.1]
  have hint_eq : ∫ x in (k : ℝ)..((k : ℝ) + 1), (1 + x) ^ (-β - 1) =
      ((1 + (k : ℝ)) ^ (-β) - (1 + ((k + 1 : ℕ) : ℝ)) ^ (-β)) / β := by
    have hcomp : ∫ x in (k : ℝ)..((k : ℝ) + 1), (1 + x) ^ (-β - 1) =
        ∫ x in (1 + (k : ℝ))..(1 + ((k + 1 : ℕ) : ℝ)), x ^ (-β - 1) := by
      push_cast
      simpa [add_comm] using intervalIntegral.integral_comp_add_left
        (fun x : ℝ ↦ x ^ (-β - 1)) (1 : ℝ) (a := (k : ℝ)) (b := (k : ℝ) + 1)
    rw [hcomp, integral_rpow (Or.inr ⟨hp_ne, h0_notin⟩)]
    have hexp : -β - 1 + 1 = -β := by ring
    rw [hexp, ← neg_div_neg_eq, neg_sub, neg_neg]
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ (-β - 1))
      (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
    intro x hx; left; linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
  have hle_int : ∫ x in (k : ℝ)..((k : ℝ) + 1), (1 + x) ^ (-β - 1) ≤
      (1 + (k : ℝ)) ^ (-β - 1) := by
    have hconst : (1 + (k : ℝ)) ^ (-β - 1) =
        ∫ _x in (k : ℝ)..((k : ℝ) + 1), (1 + (k : ℝ)) ^ (-β - 1) := by
      simp [intervalIntegral.integral_const]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right zero_le_one)
      (hcont.intervalIntegrable_of_Icc (le_add_of_nonneg_right zero_le_one))
      intervalIntegrable_const fun x hx ↦ ?_
    exact Real.rpow_le_rpow_of_nonpos hk_pos (by linarith [hx.1]) (by linarith)
  rw [hint_eq] at hle_int
  have := (div_le_iff₀ hβ).mp hle_int
  linarith

private lemma max_pow_tau_le_inv_of_imp {ρ lam : ℝ} {k τ : ℕ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hlam₁ : lam < 1) (hτ₁ : 1 ≤ τ)
    (hτ : 0 < max ρ lam → Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (τ : ℝ)) :
    (max ρ lam) ^ τ ≤ 1 / (1 + (k : ℝ)) := by
  rcases eq_or_lt_of_le (le_trans hρ₀ (le_max_left ρ lam)) with hzero | hpos
  · rw [← hzero, zero_pow (by omega)]; positivity
  · exact max_pow_tau_le_inv hρ₀ hρ₁ hlam₁ hτ₁ (hτ hpos)

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- **Bound on `I₅(t)`** (`appendix.tex`, lines 472–481): under `HasLipschitzLoss ℓ L₀`,
`HasBoundedLoss ℓ G`, `HasLipschitzDistMap D L₁`, `HasSmoothKernel T L₂`,
`η k = η₀ * (1 + k) ^ (-α)`, `δ k = δ₀ * (1 + k) ^ (-β)`, `0 < β < α < 1`, and `lam < 1`,
`termI5 P ℓ D δ η lam τ t ≤ (1 - lam) * (2 * G / η₀ + (L₀ + 2 * L₁ * G) * β * δ₀ /
(η₀ * (α - β))) * (1 + t) ^ α`. -/
theorem termI5_le
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ G L₁ η₀ δ₀ α β lam : ℝ} {τ : ℕ → ℕ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀) (hβ : 0 < β) (hβα : β < α) (hα₁ : α < 1) (hlam₁ : lam < 1)
    (t : ℕ) :
    let δ : ℕ → ℝ := fun k ↦ δ₀ * (1 + (k : ℝ)) ^ (-β)
    let η : ℕ → ℝ := fun k ↦ η₀ * (1 + (k : ℝ)) ^ (-α)
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    termI5 P ℓ D δ η lam τ t ≤
      (1 - lam) * (2 * G / η₀ + (L₀ + 2 * L₁ * G) * β * δ₀ / (η₀ * (α - β))) *
        (1 + (t : ℝ)) ^ α := by
  intro δ η P
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hα_pos : 0 < α := hβ.trans hβα
  have hLip := lipschitzWith_perfRisk hLipLoss hG hD
  let Lbar : ℝ := L₀ + 2 * L₁ * G
  have hLbar_pos : 0 < Lbar := by dsimp [Lbar]; linarith [hLipLoss.pos, mul_pos hD.pos hG.pos]
  have hδ_pos (k : ℕ) : 0 < δ k := mul_pos hδ₀ (Real.rpow_pos_of_pos (by positivity) _)
  have hsm_int (j m : ℕ) :
      Integrable (fun ω ↦ smoothedPerfRisk ℓ D (δ j) (dfoTheta ℓ δ η lam τ m ω)) P :=
    Integrable.of_bound
      (((differentiable_smoothedPerfRisk hLip.continuous (hδ_pos j)).continuous.measurable.comp
        (dfoTheta_measurable hG.measurable_uncurry δ η lam τ m)).aestronglyMeasurable) G
      (Filter.Eventually.of_forall fun _ ↦ by
        simpa [Real.norm_eq_abs] using hG.abs_smoothedPerfRisk_le D (δ j) _)
  let a : ℕ → ℝ := fun k ↦ ∫ ω, smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) ∂P
  let w : ℕ → ℝ := fun k ↦ 1 / η k
  have hsplit : termI5 P ℓ D δ η lam τ t =
      (1 - lam) * (∑ k ∈ Finset.range (t + 1), w k * (a k - a (k + 1)) +
        ∑ k ∈ Finset.range (t + 1), w k * ∫ ω,
          (smoothedPerfRisk ℓ D (δ (k + 1)) (dfoTheta ℓ δ η lam τ (k + 1) ω) -
            smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) ∂P) := by
    rw [termI5_def, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq_int : ∫ ω, (smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
          smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) ∂P =
        (a k - a (k + 1)) + ∫ ω,
          (smoothedPerfRisk ℓ D (δ (k + 1)) (dfoTheta ℓ δ η lam τ (k + 1) ω) -
            smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) ∂P := by
      dsimp [a]
      rw [integral_sub (hsm_int k k) (hsm_int k (k + 1)),
        integral_sub (hsm_int (k + 1) (k + 1)) (hsm_int k (k + 1))]
      ring
    rw [heq_int]; dsimp [w]; ring
  have hw_eq (k : ℕ) : w k = (1 / η₀) * (1 + (k : ℝ)) ^ α := by
    dsimp [w, η]; rw [one_div, mul_inv_rev, Real.rpow_neg (by positivity), inv_inv]
    ring
  have hw₀ : 0 ≤ w 0 := by rw [hw_eq]; positivity
  have hw_mono (k : ℕ) : w k ≤ w (k + 1) := by
    rw [hw_eq, hw_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hα_pos.le) (by positivity)
  have ha_bdd (k : ℕ) : |a k| ≤ G := by
    dsimp [a]; rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le (integrable_const G)
      (Filter.Eventually.of_forall fun _ ↦ by
        simpa [Real.norm_eq_abs] using hG.abs_smoothedPerfRisk_le D (δ k) _)).trans_eq (by simp)
  have hsum1 : ∑ k ∈ Finset.range (t + 1), w k * (a k - a (k + 1)) ≤
      (2 * G / η₀) * (1 + (t : ℝ)) ^ α :=
    (sum_weighted_sub_le hw₀ hw_mono ha_bdd t).trans_eq (by rw [hw_eq]; ring)
  have hsum2 : ∑ k ∈ Finset.range (t + 1), w k * ∫ ω,
        (smoothedPerfRisk ℓ D (δ (k + 1)) (dfoTheta ℓ δ η lam τ (k + 1) ω) -
          smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) ∂P ≤
      (Lbar * β * δ₀ / (η₀ * (α - β))) * (1 + (t : ℝ)) ^ α := by
    have hstep (k : ℕ) : w k * ∫ ω,
          (smoothedPerfRisk ℓ D (δ (k + 1)) (dfoTheta ℓ δ η lam τ (k + 1) ω) -
            smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) ∂P ≤
        (Lbar * β * δ₀ / η₀) * (1 + (k : ℝ)) ^ (α - β - 1) := by
      have hδ_diff_nonneg : 0 ≤ δ k - δ (k + 1) := by
        dsimp [δ]; rw [← mul_sub]; refine mul_nonneg hδ₀.le (sub_nonneg.mpr ?_)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
      have hint_le : ∫ ω,
            (smoothedPerfRisk ℓ D (δ (k + 1)) (dfoTheta ℓ δ η lam τ (k + 1) ω) -
              smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) ∂P ≤
          Lbar * (δ k - δ (k + 1)) := by
        have hdiff_int : Integrable (fun ω ↦
            smoothedPerfRisk ℓ D (δ (k + 1)) (dfoTheta ℓ δ η lam τ (k + 1) ω) -
              smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ (k + 1) ω)) P :=
          (hsm_int (k + 1) (k + 1)).sub (hsm_int k (k + 1))
        refine (integral_mono hdiff_int
          (integrable_const (Lbar * (δ k - δ (k + 1)))) fun ω ↦ ?_).trans_eq (by simp)
        exact (le_abs_self _).trans
          ((abs_smoothedPerfRisk_sub_smoothedPerfRisk_radius_le hLip (δ (k + 1)) (δ k) _).trans_eq
            (by rw [abs_sub_comm, abs_of_nonneg hδ_diff_nonneg]; rfl))
      have hδ_step : δ k - δ (k + 1) ≤ β * δ₀ * (1 + (k : ℝ)) ^ (-β - 1) := by
        dsimp [δ]; rw [← mul_sub]
        exact (mul_le_mul_of_nonneg_left (rpow_neg_sub_succ_le hβ k) hδ₀.le).trans_eq (by ring)
      have hwk_nonneg : 0 ≤ w k := by rw [hw_eq]; positivity
      calc
        w k * ∫ ω, _ ∂P ≤ w k * (Lbar * (δ k - δ (k + 1))) :=
          mul_le_mul_of_nonneg_left hint_le hwk_nonneg
        _ ≤ w k * (Lbar * (β * δ₀ * (1 + (k : ℝ)) ^ (-β - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_step hLbar_pos.le) hwk_nonneg
        _ = (Lbar * β * δ₀ / η₀) * ((1 + (k : ℝ)) ^ α * (1 + (k : ℝ)) ^ (-β - 1)) := by
          rw [hw_eq]; ring
        _ = (Lbar * β * δ₀ / η₀) * (1 + (k : ℝ)) ^ (α - β - 1) := by
          rw [← Real.rpow_add (by positivity)]; ring_nf
    have hαβ : 0 < α - β := sub_pos.mpr hβα
    calc
      ∑ k ∈ Finset.range (t + 1), w k * ∫ ω, _ ∂P
          ≤ ∑ k ∈ Finset.range (t + 1), (Lbar * β * δ₀ / η₀) * (1 + (k : ℝ)) ^ (α - β - 1) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (Lbar * β * δ₀ / η₀) * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (α - β - 1) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (Lbar * β * δ₀ / η₀) * ((1 + (t : ℝ)) ^ (α - β) / (α - β)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hr := sum_nat_add_one_rpow_le_of_neg (p := α - β - 1) (by linarith) (by linarith) t
            simpa [show α - β - 1 + 1 = α - β by ring] using hr
      _ ≤ (Lbar * β * δ₀ / η₀) * ((1 + (t : ℝ)) ^ α / (α - β)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hαβ.le) (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le
              (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by linarith)
      _ = (Lbar * β * δ₀ / (η₀ * (α - β))) * (1 + (t : ℝ)) ^ α := by
            field_simp [hη₀.ne', hαβ.ne']
  rw [hsplit]
  calc
    (1 - lam) * _ ≤ (1 - lam) * ((2 * G / η₀) * (1 + (t : ℝ)) ^ α +
        (Lbar * β * δ₀ / (η₀ * (α - β))) * (1 + (t : ℝ)) ^ α) :=
      mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) h1m.le
    _ = _ := by dsimp [Lbar]; ring

/-- **Conditional epoch bias bound in the non-smooth setting** (`appendix.tex`, lines 494–518):
for `1 ≤ m ≤ τ k`, `0 < δ k`, `0 ≤ η k`, and `0 ≤ lam < 1`, `‖epochBiasDelta ... k m (θ, z₀)‖`
is bounded by the sum of within-epoch loss-drift, transition-kernel TV-drift, and geometric
Markovian mixing terms. -/
theorem norm_epochBiasDelta_nonsmooth_le [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ G L₁ ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    (hMix : HasGeometricMixing T D ρ M) {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {k m : ℕ}
    (hδ : 0 < δ k) (hη : 0 ≤ η k) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hm₁ : 1 ≤ m) (hmτ : m ≤ τ k) (θ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    ‖epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m (θ, z₀)‖ ≤
      (d : ℝ) ^ 2 * L₀ * G * (η k / (δ k) ^ 2) * (lam ^ (τ k - m + 1) / (1 - lam)) +
        2 * (d : ℝ) ^ 2 * L₂ * G ^ 2 * (η k / (δ k) ^ 2) *
          (lam ^ (τ k - m + 1) / (1 - lam) ^ 2) +
        (2 * (d : ℝ) * G * M / δ k) * ρ ^ m := by
  have := nontrivial_euclideanSpace_of_neZero' d
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hLip := lipschitzWith_perfRisk hLipLoss hG hD
  have h_loss_int : ∀ θ', Integrable (ℓ θ') (D θ') := fun θ' ↦ hG.integrable θ' (D θ')
  let g : OuterX d Z (k + 1) → EuclideanSpace ℝ (Fin d) := fun p ↦
    onePointGradEst ℓ (δ k)
        (epochIterate ℓ (δ k) (η k) lam (τ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1))
        (p.1 : EuclideanSpace ℝ (Fin d)) (p.2 m) -
      ∫ z, onePointGradEst ℓ (δ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) z
        ∂(D (θ + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))
  have hg_meas : Measurable g := by
    have hu : Measurable fun p : OuterX d Z (k + 1) ↦ (p.1 : EuclideanSpace ℝ (Fin d)) :=
      measurable_subtype_coe.comp measurable_fst
    have hit : Measurable fun p : OuterX d Z (k + 1) ↦
        epochIterate ℓ (δ k) (η k) lam (τ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1) :=
      (measurable_epochIterate hG.measurable_uncurry (δ k) (η k) lam (τ k) (m - 1)).comp
        (measurable_const.prodMk (hu.prodMk measurable_snd))
    have h1 : Measurable fun p : OuterX d Z (k + 1) ↦
        onePointGradEst ℓ (δ k)
          (epochIterate ℓ (δ k) (η k) lam (τ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1))
          (p.1 : EuclideanSpace ℝ (Fin d)) (p.2 m) :=
      (measurable_onePointGradEst hG.measurable_uncurry (δ k)).comp
        (hit.prodMk (hu.prodMk ((measurable_pi_apply m).comp measurable_snd)))
    have h2 : Measurable fun p : OuterX d Z (k + 1) ↦
        ∫ z, onePointGradEst ℓ (δ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ k • (p.1 : EuclideanSpace ℝ (Fin d)))) :=
      (continuous_stationaryGradEst' (δ k) hLip.continuous h_loss_int).measurable.comp
        (measurable_const.prodMk hu)
    exact h1.sub h2
  have hg_bdd (p : OuterX d Z (k + 1)) : ‖g p‖ ≤ 2 * ((d : ℝ) * G / δ k) := by
    have h1 := norm_onePointGradEst_sphere_le (ℓ := ℓ)
      (θ := epochIterate ℓ (δ k) (η k) lam (τ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1))
      (u := p.1) (z := p.2 m) hδ (hG.abs_le _ _)
    have h2 : ‖∫ z, onePointGradEst ℓ (δ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) z
        ∂(D (θ + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))‖ ≤ (d : ℝ) * G / δ k :=
      (norm_integral_le_of_norm_le (integrable_const ((d : ℝ) * G / δ k))
        (Filter.Eventually.of_forall fun _ ↦ norm_onePointGradEst_sphere_le hδ
          (hG.abs_le _ _))).trans_eq (by simp)
    exact (norm_sub_le _ _).trans (by linarith)
  have hg_int : Integrable g (outerEpochKernel hT ℓ hG.measurable_uncurry δ η lam τ k (θ, z₀)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (2 * ((d : ℝ) * G / δ k))
      (Filter.Eventually.of_forall hg_bdd)
  let B_target : ℝ :=
    (d : ℝ) ^ 2 * L₀ * G * (η k / (δ k) ^ 2) * (lam ^ (τ k - m + 1) / (1 - lam)) +
      2 * (d : ℝ) ^ 2 * L₂ * G ^ 2 * (η k / (δ k) ^ 2) *
        (lam ^ (τ k - m + 1) / (1 - lam) ^ 2) +
      (2 * (d : ℝ) * G * M / δ k) * ρ ^ m
  rw [epochBiasDelta_mk]
  change ‖∫ p, g p ∂outerEpochKernel hT ℓ hG.measurable_uncurry δ η lam τ k (θ, z₀)‖ ≤ B_target
  rw [integral_outerEpochKernel hT ℓ hG.measurable_uncurry δ η lam τ k θ z₀ hg_int]
  refine (norm_integral_le_of_norm_le (integrable_const B_target)
    (Filter.Eventually.of_forall fun u ↦ ?_)).trans_eq (by simp)
  let uv : EuclideanSpace ℝ (Fin d) := (u : EuclideanSpace ℝ (Fin d))
  have huv : ‖uv‖ = 1 := norm_eq_of_mem_sphere u
  let Pin := innerTrajKernel hT ℓ hG.measurable_uncurry (δ k) (η k) lam (τ k) (θ, u, z₀)
  let Lu : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (((d : ℝ) / δ k) • uv)
  let ψ : (ℕ → Z) → ℝ := fun zSeq ↦
    ℓ (epochIterate ℓ (δ k) (η k) lam (τ k) θ uv zSeq (m - 1) + δ k • uv) (zSeq m)
  let c_stat : ℝ := ∫ z, ℓ (θ + δ k • uv) z ∂(D (θ + δ k • uv))
  have hψ_meas : Measurable ψ := by
    have hit : Measurable fun zSeq : ℕ → Z ↦
        epochIterate ℓ (δ k) (η k) lam (τ k) θ uv zSeq (m - 1) :=
      (measurable_epochIterate hG.measurable_uncurry (δ k) (η k) lam (τ k) (m - 1)).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact hG.measurable_uncurry.comp ((hit.add measurable_const).prodMk (measurable_pi_apply m))
  have hψ_int : Integrable ψ Pin :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable G
      (Filter.Eventually.of_forall fun zSeq ↦ by simpa [Real.norm_eq_abs] using hG.abs_le _ _)
  have hg_eq (zSeq : ℕ → Z) : g (u, zSeq) = Lu (ψ zSeq - c_stat) := by
    have hstat_Lu : ∫ z, onePointGradEst ℓ (δ k) θ uv z ∂(D (θ + δ k • uv)) = Lu c_stat := by
      have hcomm := Lu.integral_comp_comm (h_loss_int (θ + δ k • uv))
      simpa [Lu, c_stat, onePointGradEst_def, smul_comm ((d : ℝ) / δ k)] using hcomm
    have h1_Lu : onePointGradEst ℓ (δ k)
        (epochIterate ℓ (δ k) (η k) lam (τ k) θ uv zSeq (m - 1)) uv (zSeq m) =
        Lu (ψ zSeq) := by
      simp [Lu, ψ, onePointGradEst_def, smul_comm ((d : ℝ) / δ k)]
    dsimp [g, uv]
    rw [h1_Lu, hstat_Lu, ← map_sub]
  have hint_Lu : ∫ zSeq, g (u, zSeq) ∂Pin = Lu ((∫ zSeq, ψ zSeq ∂Pin) - c_stat) := by
    have hg_eq' : (fun zSeq ↦ g (u, zSeq)) = fun zSeq ↦ Lu (ψ zSeq - c_stat) := funext hg_eq
    have hsub_int : Integrable (fun zSeq ↦ ψ zSeq - c_stat) Pin :=
      hψ_int.sub (integrable_const c_stat)
    rw [hg_eq', Lu.integral_comp_comm hsub_int, integral_sub hψ_int (integrable_const c_stat),
      integral_const, probReal_univ, one_smul]
  have hnorm_Lu (r : ℝ) : ‖Lu r‖ = ((d : ℝ) / δ k) * |r| := by
    change ‖r • (((d : ℝ) / δ k) • uv)‖ = ((d : ℝ) / δ k) * |r|
    rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg d) hδ.le), huv, mul_one, mul_comm]
  rw [show (∫ zSeq, g (u, zSeq)
      ∂innerTrajKernel hT ℓ hG.measurable_uncurry (δ k) (η k) lam (τ k) (θ, u, z₀)) =
    ∫ zSeq, g (u, zSeq) ∂Pin from rfl, hint_Lu, hnorm_Lu]
  let ψ₀ : (ℕ → Z) → ℝ := fun zSeq ↦ ℓ (θ + δ k • uv) (zSeq m)
  have hψ₀_int : Integrable ψ₀ Pin :=
    Integrable.of_bound ((hG.measurable_right (θ + δ k • uv)).comp (measurable_pi_apply m)
      |>.aestronglyMeasurable) G
      (Filter.Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hG.abs_le _ _)
  let Bd1 : ℝ := L₀ * (η k * ((d : ℝ) * G / δ k) * (lam ^ (τ k - m + 1) / (1 - lam)))
  have hd1 : |(∫ zSeq, ψ zSeq ∂Pin) - ∫ zSeq, ψ₀ zSeq ∂Pin| ≤ Bd1 := by
    rw [← integral_sub hψ_int hψ₀_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const Bd1)
      (Filter.Eventually.of_forall fun zSeq ↦ ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    have hexp : τ k - (m - 1) = τ k - m + 1 := by omega
    have hdiff_eq : (epochIterate ℓ (δ k) (η k) lam (τ k) θ uv zSeq (m - 1) + δ k • uv) -
        (θ + δ k • uv) = epochIterate ℓ (δ k) (η k) lam (τ k) θ uv zSeq (m - 1) - θ := by abel
    exact (hLipLoss.abs_sub_le _ _ _).trans
      ((hdiff_eq ▸ mul_le_mul_of_nonneg_left
        (norm_epochIterate_sub_le hG hδ hη hlam₀ hlam₁ huv (by omega)) hLipLoss.nonneg).trans_eq
        (by dsimp [Bd1]; rw [hexp]))
  have hd2 : |(∫ zSeq, ψ₀ zSeq ∂Pin) - c_stat| ≤
      2 * G * (L₂ * η k * ((d : ℝ) * G / δ k) * (lam ^ (τ k - m + 1) / (1 - lam) ^ 2) +
        M * ρ ^ m) := by
    let μm := Pin.map (fun zSeq ↦ zSeq m)
    have : IsProbabilityMeasure μm :=
      ⟨by rw [Measure.map_apply (measurable_pi_apply m) .univ]; simp⟩
    have hnu_eq : (markovChainLaw (Measure.dirac z₀) (T (θ + δ k • uv))).map (fun z ↦ z m) =
        (T (θ + δ k • uv) ^ m) z₀ := by
      rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    have : IsProbabilityMeasure ((T (θ + δ k • uv) ^ m) z₀) :=
      hnu_eq ▸ ⟨by rw [Measure.map_apply (measurable_pi_apply m) .univ]; simp⟩
    have heval : ∫ zSeq, ψ₀ zSeq ∂Pin = ∫ z, ℓ (θ + δ k • uv) z ∂μm :=
      integral_innerTrajKernel_eval hT ℓ hG.measurable_uncurry (δ k) (η k) lam (τ k) m θ u z₀
        (hG.measurable_right (θ + δ k • uv)).aestronglyMeasurable
    rw [heval]
    exact (hG.abs_integral_sub_integral_le (θ + δ k • uv) μm (D (θ + δ k • uv))).trans
      (mul_le_mul_of_nonneg_left
        ((probTvDist_triangle μm ((T (θ + δ k • uv) ^ m) z₀) (D (θ + δ k • uv))).trans
          (add_le_add (probTvDist_innerMarginal_le hT hG hδ hη hlam₀ hlam₁ hmτ θ u z₀)
            (hMix.probTvDist_pow_le (θ + δ k • uv) m z₀)))
        (mul_nonneg zero_le_two hG.nonneg))
  have htri : |(∫ zSeq, ψ zSeq ∂Pin) - c_stat| ≤
      |(∫ zSeq, ψ zSeq ∂Pin) - ∫ zSeq, ψ₀ zSeq ∂Pin| + |(∫ zSeq, ψ₀ zSeq ∂Pin) - c_stat| := by
    rw [show (∫ zSeq, ψ zSeq ∂Pin) - c_stat =
      ((∫ zSeq, ψ zSeq ∂Pin) - ∫ zSeq, ψ₀ zSeq ∂Pin) + ((∫ zSeq, ψ₀ zSeq ∂Pin) - c_stat) by ring]
    exact abs_add_le _ _
  calc
    ((d : ℝ) / δ k) * |(∫ zSeq, ψ zSeq ∂Pin) - c_stat|
        ≤ ((d : ℝ) / δ k) * (Bd1 +
            2 * G * (L₂ * η k * ((d : ℝ) * G / δ k) * (lam ^ (τ k - m + 1) / (1 - lam) ^ 2) +
              M * ρ ^ m)) :=
          mul_le_mul_of_nonneg_left (htri.trans (add_le_add hd1 hd2))
            (div_nonneg (Nat.cast_nonneg d) hδ.le)
    _ = B_target := by dsimp [B_target, Bd1]; field_simp [hδ.ne', h1m.ne']; ring

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  let μ := ∫ ω, f ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω - μ) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - μ) ^ 2) = fun ω ↦ (f ω) ^ 2 - 2 * μ * f ω + μ ^ 2 :=
    funext fun _ ↦ by ring
  have hint1 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * μ * f ω) P := hf2.sub (hf.const_mul (2 * μ))
  rw [hexp, integral_add hint1 (integrable_const (μ ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * μ)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnonneg
  change 0 ≤ (∫ ω, (f ω) ^ 2 ∂P) - 2 * μ * μ + μ ^ 2 at hnonneg
  linarith

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (_ha : ∀ i ∈ s, 0 ≤ a i) (_hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  let A := ∑ i ∈ s, (a i) ^ 2
  let B := ∑ i ∈ s, (b i) ^ 2
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hA0.eq_or_lt with hAz | hApos
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) hi).trans hAz.symm.le
      have hai : a i = 0 := by nlinarith [sq_nonneg (a i)]
      rw [hai, zero_mul]]
    positivity
  · rcases hB0.eq_or_lt with hBz | hBpos
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        have := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) hi).trans hBz.symm.le
        have hbi : b i = 0 := by nlinarith [sq_nonneg (b i)]
        rw [hbi, mul_zero]]
      positivity
    · let sa := Real.sqrt A; let sb := Real.sqrt B
      have hsa : 0 < sa := Real.sqrt_pos.mpr hApos
      have hsb : 0 < sb := Real.sqrt_pos.mpr hBpos
      have hpw (i : ι) (_hi : i ∈ s) :
          2 * (a i * b i) / (sa * sb) ≤ (a i) ^ 2 / A + (b i) ^ 2 / B := by
        have hAsq : sa ^ 2 = A := Real.sq_sqrt hA0
        have hBsq : sb ^ 2 = B := Real.sq_sqrt hB0
        have h1 : 2 * (a i / sa) * (b i / sb) ≤ (a i / sa) ^ 2 + (b i / sb) ^ 2 := by
          nlinarith [sq_nonneg (a i / sa - b i / sb)]
        rw [div_pow, div_pow, hAsq, hBsq] at h1
        exact h1.trans_eq' (by ring)
      have hsum := Finset.sum_le_sum hpw
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.sum_div] at hsum
      change 2 * (∑ i ∈ s, a i * b i) / (sa * sb) ≤ A / A + B / B at hsum
      rw [div_self hApos.ne', div_self hBpos.ne'] at hsum
      linarith [(div_le_iff₀ (mul_pos hsa hsb)).mp hsum]

/-- **Bound on `I₆(t)`** (`appendix.tex`, lines 520–550): under the assumptions of Theorem E.1
with polynomial schedules `η k = η₀ * (1 + k) ^ (-α)` and `δ k = δ₀ * (1 + k) ^ (-β)`,
`0 < 3 * β < α < 1`, and mixing-time epoch-length lower bound `τ k`,
`termI6 P ℓ D δ η lam τ t ≤ C₆ * √(smoothedGradNormSqSum ...) * (1 + t) ^ ((1 + p) / 2)` where
`p = max (4 * β - 2 * α) (-(1 - β)) < -(α - 3 * β) < 0`. -/
theorem termI6_le
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ G L₁ ρ M η₀ δ₀ α β lam : ℝ} {τ : ℕ → ℕ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    (hMix : HasGeometricMixing T D ρ M) (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀)
    (hβ : 0 < β) (h3β : 3 * β < α) (hα₁ : α < 1) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hτ : ∀ k, 1 ≤ τ k ∧
      (0 < max ρ lam → Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (τ k : ℝ))) :
    let δ : ℕ → ℝ := fun k ↦ δ₀ * (1 + (k : ℝ)) ^ (-β)
    let η : ℕ → ℝ := fun k ↦ η₀ * (1 + (k : ℝ)) ^ (-α)
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    ∃ C₆ > 0, ∀ t : ℕ,
      termI6 P ℓ D δ η lam τ t ≤
        C₆ * Real.sqrt (smoothedGradNormSqSum P ℓ D δ η lam τ t) *
          (1 + (t : ℝ)) ^ ((1 + max (4 * β - 2 * α) (-(1 - β))) / 2) := by
  intro δ η P
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hL₀ : 0 < L₀ := hLipLoss.pos
  have hG_pos : 0 < G := hG.pos
  have hL₂_nn : 0 ≤ L₂ := hT.nonneg
  have hM_nn : 0 ≤ M := hMix.const_nonneg
  have hLip := lipschitzWith_perfRisk hLipLoss hG hD
  let Lbar : ℝ := L₀ + 2 * L₁ * G
  have hLbar_pos : 0 < Lbar := by dsimp [Lbar]; linarith [hL₀, mul_pos hD.pos hG_pos]
  have hδ_pos (k : ℕ) : 0 < δ k := mul_pos hδ₀ (Real.rpow_pos_of_pos (by positivity) _)
  have hη_nonneg (k : ℕ) : 0 ≤ η k := mul_nonneg hη₀.le (Real.rpow_nonneg (by positivity) _)
  let p : ℝ := max (4 * β - 2 * α) (-(1 - β))
  have hp_gt : -1 < p := lt_of_lt_of_le (by linarith : -1 < -(1 - β)) (le_max_right _ _)
  have hp_lt : p < 0 := max_lt (by linarith) (by linarith)
  have h1p_pos : 0 < 1 + p := by linarith
  obtain ⟨C_log, hC_log_pos, hC_log⟩ :=
    exists_const_sum_log_sq_mul_rpow_le (q := 2 * (β - 1)) (by linarith)
  let C_τ : ℝ := if 0 < max ρ lam then 1 / Real.log (1 / max ρ lam) else 0
  let C₀ : ℝ := if 0 < max ρ lam then 4 / (Real.log (1 / max ρ lam) * Real.exp 1) else 0
  have hC_τ : 0 ≤ C_τ := by
    dsimp [C_τ]; split_ifs with hpos
    · have hlog := Real.log_pos (one_lt_one_div hpos (max_lt hMix.rho_lt_one hlam₁))
      positivity
    · exact le_rfl
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]; split_ifs with hpos
    · have hlog := Real.log_pos (one_lt_one_div hpos (max_lt hMix.rho_lt_one hlam₁))
      positivity
    · exact le_rfl
  let τ_eff : ℕ → ℝ := fun k ↦ C_τ * Real.log (1 + (k : ℝ)) + C₀
  have hτ_eff_nn (k : ℕ) : 0 ≤ τ_eff k :=
    add_nonneg (mul_nonneg hC_τ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))) hC₀
  let c_dr : ℝ :=
    (d : ℝ) ^ 2 * L₀ * G * lam / (1 - lam) + 2 * (d : ℝ) ^ 2 * L₂ * G ^ 2 * lam / (1 - lam) ^ 2
  let c_mx : ℝ := 2 * (d : ℝ) * G * M * (1 - lam)
  have hc_dr_nonneg : 0 ≤ c_dr := by dsimp [c_dr]; positivity
  have hc_mx_nonneg : 0 ≤ c_mx := by dsimp [c_mx]; positivity
  let A_dr : ℝ := (c_dr * η₀ / δ₀ ^ 2) ^ 2 / (1 + p)
  let A_mx : ℝ := (c_mx / δ₀) ^ 2 * (2 * C_τ ^ 2 * C_log + 2 * C₀ ^ 2 * (2 * (1 - β) / (1 - 2 * β)))
  refine ⟨Real.sqrt A_dr + Real.sqrt A_mx + 1, by positivity, fun t ↦ ?_⟩
  let wk : ℕ → ℝ := fun k ↦
    (c_dr * η₀ / δ₀ ^ 2) * (1 + (k : ℝ)) ^ (2 * β - α) +
      (c_mx / δ₀) * τ_eff k * (1 + (k : ℝ)) ^ (β - 1)
  have hstep_k (k : ℕ) :
      (1 - lam) * ∫ ω, ⟪gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω),
          ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) •
            ((∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
                (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
                ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))) -
              dfoGradEst ℓ δ η lam τ k m ω)⟫ ∂P ≤
        (∫ ω, ‖gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)‖ ∂P) * wk k := by
    let Vk := gradient (smoothedPerfRisk ℓ D (δ k))
    have hVk_meas : Measurable Vk :=
      (continuous_gradient_smoothedPerfRisk' hLip.continuous (hδ_pos k)).measurable
    have hVk_bdd : ∀ θ', ‖Vk θ'‖ ≤ Lbar := norm_gradient_smoothedPerfRisk_le hLip (δ k)
    have hneg_sum (ω : Π n, OuterX d Z n) :
        (∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) •
            ((∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
                (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
                ∂(D (dfoTheta ℓ δ η lam τ k ω + δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d))))) -
              dfoGradEst ℓ δ η lam τ k m ω)) =
          -∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) •
            (dfoGradEst ℓ δ η lam τ k m ω -
              ∫ z, onePointGradEst ℓ (δ k) (dfoTheta ℓ δ η lam τ k ω)
                (dfoDir k ω : EuclideanSpace ℝ (Fin d)) z
                ∂D (dfoTheta ℓ δ η lam τ k ω +
                  δ k • (dfoDir k ω : EuclideanSpace ℝ (Fin d)))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [← smul_neg, neg_sub]
    simp_rw [hneg_sum, inner_neg_right, integral_neg]
    rw [integral_inner_sum_dfoGradEst_sub_eq_epochBiasDelta μ₀ hT hG hLip.continuous δ η lam τ
      (hδ_pos k) hVk_meas ⟨Lbar, hVk_bdd⟩, ← integral_neg]
    let Bk := fun ω : Π n, OuterX d Z n ↦ ∑ m ∈ Finset.Icc 1 (τ k),
      lam ^ (τ k - m) • epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m
        (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω)
    have hBk_meas : Measurable Bk := by
      refine Finset.measurable_fun_sum _ fun m _ ↦ ?_
      have hm := (measurable_epochBiasDelta hT ℓ hG.measurable_uncurry D hLip.continuous
        (fun θ' ↦ hG.integrable θ' (D θ')) δ η lam τ k m).comp
        ((dfoTheta_measurable hG.measurable_uncurry δ η lam τ k).prodMk
          (dfoState_measurable hG.measurable_uncurry δ η lam τ k))
      fun_prop
    have hBk_bound (ω : Π n, OuterX d Z n) : (1 - lam) * ‖Bk ω‖ ≤ wk k := by
      have hbase : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      have hηk0 := hη_nonneg k; have hδk_pos := hδ_pos k
      have hηδ2 : η k / (δ k) ^ 2 = (η₀ / δ₀ ^ 2) * (1 + (k : ℝ)) ^ (2 * β - α) := by
        dsimp [η, δ]
        have h2 : ((1 + (k : ℝ)) ^ (-β)) ^ 2 = (1 + (k : ℝ)) ^ (-2 * β) := by
          rw [← Real.rpow_natCast ((1 + (k : ℝ)) ^ (-β)) 2, ← Real.rpow_mul hbase.le]
          push_cast; ring_nf
        rw [mul_pow, h2, ← div_mul_div_comm, div_eq_mul_inv ((1 + (k : ℝ)) ^ (-α)),
          ← Real.rpow_neg hbase.le, ← Real.rpow_add hbase]; ring_nf
      have hδ_inv : 1 / ((1 + (k : ℝ)) * δ k) = (1 / δ₀) * (1 + (k : ℝ)) ^ (β - 1) := by
        dsimp [δ]
        have h1 : (1 + (k : ℝ)) * ((1 + (k : ℝ)) ^ (-β)) = (1 + (k : ℝ)) ^ (1 - β) := by
          nth_rw 1 [← Real.rpow_one (1 + (k : ℝ))]; rw [← Real.rpow_add hbase]; ring_nf
        rw [← mul_assoc, mul_comm (1 + (k : ℝ)) δ₀, mul_assoc, h1, one_div, mul_inv_rev,
          ← Real.rpow_neg hbase.le]; ring_nf
      have hsum_Bk : ‖Bk ω‖ ≤
          (c_dr / (1 - lam)) * (η k / (δ k) ^ 2) +
            (2 * (d : ℝ) * G * M / δ k) * (τ_eff k * (1 / (1 + (k : ℝ)))) := by
        calc
          ‖Bk ω‖ ≤ ∑ m ∈ Finset.Icc 1 (τ k),
              (lam ^ (τ k - m) * (c_dr * (η k / (δ k) ^ 2)) +
                (2 * (d : ℝ) * G * M / δ k) * (lam ^ (τ k - m) * ρ ^ m)) := by
            dsimp [Bk]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
            rw [Finset.mem_Icc] at hm
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam₀ _)]
            have hbd := norm_epochBiasDelta_nonsmooth_le hT hLipLoss hG hD hMix hδk_pos hηk0
              hlam₀ hlam₁ hm.1 hm.2 (dfoTheta ℓ δ η lam τ k ω) (dfoState ℓ δ η lam τ k ω)
            have hlam_m : lam ^ (τ k - m + 1) ≤ lam := by
              simpa using pow_le_pow_of_le_one hlam₀ hlam₁.le (by omega : 1 ≤ τ k - m + 1)
            have hbd' : ‖epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m
                (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω)‖ ≤
                c_dr * (η k / (δ k) ^ 2) + (2 * (d : ℝ) * G * M / δ k) * ρ ^ m := by
              refine hbd.trans ?_
              dsimp [c_dr]
              have h1 : (d : ℝ) ^ 2 * L₀ * G * (η k / (δ k) ^ 2) *
                  (lam ^ (τ k - m + 1) / (1 - lam)) ≤
                  ((d : ℝ) ^ 2 * L₀ * G * lam / (1 - lam)) * (η k / (δ k) ^ 2) := by
                rw [show (d : ℝ) ^ 2 * L₀ * G * (η k / (δ k) ^ 2) *
                    (lam ^ (τ k - m + 1) / (1 - lam)) =
                  ((d : ℝ) ^ 2 * L₀ * G * (η k / (δ k) ^ 2) / (1 - lam)) * lam ^ (τ k - m + 1)
                  by ring,
                  show ((d : ℝ) ^ 2 * L₀ * G * lam / (1 - lam)) * (η k / (δ k) ^ 2) =
                  ((d : ℝ) ^ 2 * L₀ * G * (η k / (δ k) ^ 2) / (1 - lam)) * lam by ring]
                exact mul_le_mul_of_nonneg_left hlam_m (by positivity)
              have h2 : 2 * (d : ℝ) ^ 2 * L₂ * G ^ 2 * (η k / (δ k) ^ 2) *
                  (lam ^ (τ k - m + 1) / (1 - lam) ^ 2) ≤
                  (2 * (d : ℝ) ^ 2 * L₂ * G ^ 2 * lam / (1 - lam) ^ 2) * (η k / (δ k) ^ 2) := by
                rw [show 2 * (d : ℝ) ^ 2 * L₂ * G ^ 2 * (η k / (δ k) ^ 2) *
                    (lam ^ (τ k - m + 1) / (1 - lam) ^ 2) =
                  (2 * (d : ℝ) ^ 2 * L₂ * G ^ 2 * (η k / (δ k) ^ 2) / (1 - lam) ^ 2) *
                    lam ^ (τ k - m + 1) by ring,
                  show (2 * (d : ℝ) ^ 2 * L₂ * G ^ 2 * lam / (1 - lam) ^ 2) * (η k / (δ k) ^ 2) =
                  (2 * (d : ℝ) ^ 2 * L₂ * G ^ 2 * (η k / (δ k) ^ 2) / (1 - lam) ^ 2) * lam by ring]
                exact mul_le_mul_of_nonneg_left hlam_m (by positivity)
              linarith
            exact (mul_le_mul_of_nonneg_left hbd' (pow_nonneg hlam₀ _)).trans_eq (by ring)
          _ ≤ (c_dr / (1 - lam)) * (η k / (δ k) ^ 2) +
                (2 * (d : ℝ) * G * M / δ k) * (τ_eff k * (1 / (1 + (k : ℝ)))) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            have hgeom := sum_Icc_lam_pow_le hlam₀ hlam₁ (τ k)
            have hconv : ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) * ρ ^ m ≤
                τ_eff k * (1 / (1 + (k : ℝ))) :=
              (sum_Icc_lam_mul_rho_le hMix.rho_nonneg hlam₀ (τ k)).trans
                (tau_mul_max_pow_tau_le_of_imp hMix.rho_nonneg hMix.rho_lt_one hlam₁
                  (hτ k).1 (hτ k).2)
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hconv (by positivity))
            exact (mul_le_mul_of_nonneg_right hgeom (by positivity)).trans_eq (by ring)
      calc
        (1 - lam) * ‖Bk ω‖ ≤ (1 - lam) * ((c_dr / (1 - lam)) * (η k / (δ k) ^ 2) +
            (2 * (d : ℝ) * G * M / δ k) * (τ_eff k * (1 / (1 + (k : ℝ))))) :=
          mul_le_mul_of_nonneg_left hsum_Bk h1m.le
        _ = c_dr * (η k / (δ k) ^ 2) + c_mx * τ_eff k * (1 / ((1 + (k : ℝ)) * δ k)) := by
          dsimp [c_mx]; field_simp [h1m.ne', hδk_pos.ne', hbase.ne']
        _ = wk k := by rw [hηδ2, hδ_inv]; dsimp [wk]; ring
    have hV_comp_meas : Measurable fun ω ↦ Vk (dfoTheta ℓ δ η lam τ k ω) :=
      hVk_meas.comp (dfoTheta_measurable hG.measurable_uncurry δ η lam τ k)
    have hV_norm_int : Integrable (fun ω ↦ ‖Vk (dfoTheta ℓ δ η lam τ k ω)‖) P :=
      Integrable.of_bound hV_comp_meas.norm.aestronglyMeasurable Lbar
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hVk_bdd _)
    let CB : ℝ := ∑ m ∈ Finset.Icc 1 (τ k), |lam| ^ (τ k - m) * (2 * ((d : ℝ) * G / δ k))
    have hBk_cb (ω : Π n, OuterX d Z n) : ‖Bk ω‖ ≤ CB := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact mul_le_mul_of_nonneg_left (norm_epochBiasDelta_le hT hG D (hδ_pos k) m _)
        (pow_nonneg (abs_nonneg lam) _)
    have h_inner_int : Integrable (fun ω ↦ -⟪Vk (dfoTheta ℓ δ η lam τ k ω), Bk ω⟫) P :=
      Integrable.of_bound ((Continuous.measurable2 continuous_inner hV_comp_meas hBk_meas).neg
        |>.aestronglyMeasurable) (Lbar * CB)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_neg]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hVk_bdd _) (hBk_cb ω) (norm_nonneg _) hLbar_pos.le))
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_mono (h_inner_int.const_mul (1 - lam)) (hV_norm_int.mul_const (wk k))
      fun ω ↦ ?_
    have hcs : -⟪Vk (dfoTheta ℓ δ η lam τ k ω), Bk ω⟫ ≤
        ‖Vk (dfoTheta ℓ δ η lam τ k ω)‖ * ‖Bk ω‖ :=
      (le_abs_self _).trans ((abs_neg _).trans_le (abs_real_inner_le_norm _ _))
    calc
      (1 - lam) * -⟪Vk (dfoTheta ℓ δ η lam τ k ω), Bk ω⟫
          ≤ (1 - lam) * (‖Vk (dfoTheta ℓ δ η lam τ k ω)‖ * ‖Bk ω‖) :=
            mul_le_mul_of_nonneg_left hcs h1m.le
      _ = ‖Vk (dfoTheta ℓ δ η lam τ k ω)‖ * ((1 - lam) * ‖Bk ω‖) := by ring
      _ ≤ ‖Vk (dfoTheta ℓ δ η lam τ k ω)‖ * wk k :=
            mul_le_mul_of_nonneg_left (hBk_bound ω) (norm_nonneg _)
  let gn : ℕ → ℝ := fun k ↦
    ∫ ω, ‖gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)‖ ∂P
  have hgn_nonneg (k : ℕ) : 0 ≤ gn k := integral_nonneg fun _ ↦ norm_nonneg _
  have hgn_sq_le : ∑ k ∈ Finset.range (t + 1), (gn k) ^ 2 ≤
      smoothedGradNormSqSum P ℓ D δ η lam τ t := by
    rw [smoothedGradNormSqSum_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hm := (continuous_gradient_smoothedPerfRisk' hLip.continuous (hδ_pos k)).measurable.comp
      (dfoTheta_measurable hG.measurable_uncurry δ η lam τ k)
    exact sq_integral_le_integral_sq
      (Integrable.of_bound hm.norm.aestronglyMeasurable Lbar
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact norm_gradient_smoothedPerfRisk_le hLip (δ k) _))
      (Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable (Lbar ^ 2)
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_gradient_smoothedPerfRisk_le hLip (δ k) _) 2))
  let w_dr : ℕ → ℝ := fun k ↦ (c_dr * η₀ / δ₀ ^ 2) * (1 + (k : ℝ)) ^ (2 * β - α)
  let w_mx : ℕ → ℝ := fun k ↦ (c_mx / δ₀) * τ_eff k * (1 + (k : ℝ)) ^ (β - 1)
  have hw_dr_sq : ∑ k ∈ Finset.range (t + 1), (w_dr k) ^ 2 ≤ A_dr * (1 + (t : ℝ)) ^ (1 + p) := by
    have hle_k (k : ℕ) : (w_dr k) ^ 2 ≤ (c_dr * η₀ / δ₀ ^ 2) ^ 2 * (1 + (k : ℝ)) ^ p := by
      have hbase : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      dsimp [w_dr]; rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ)) ^ (2 * β - α)) 2,
        ← Real.rpow_mul hbase.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) ?_) (sq_nonneg _)
      push_cast; exact (by linarith : (2 * β - α) * 2 ≤ 4 * β - 2 * α).trans (le_max_left _ _)
    calc
      ∑ k ∈ Finset.range (t + 1), (w_dr k) ^ 2
          ≤ ∑ k ∈ Finset.range (t + 1), (c_dr * η₀ / δ₀ ^ 2) ^ 2 * (1 + (k : ℝ)) ^ p :=
            Finset.sum_le_sum fun k _ ↦ hle_k k
      _ = (c_dr * η₀ / δ₀ ^ 2) ^ 2 * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (c_dr * η₀ / δ₀ ^ 2) ^ 2 * ((1 + (t : ℝ)) ^ (p + 1) / (p + 1)) :=
            mul_le_mul_of_nonneg_left (sum_nat_add_one_rpow_le_of_neg hp_gt hp_lt.le t)
              (sq_nonneg _)
      _ = A_dr * (1 + (t : ℝ)) ^ (1 + p) := by dsimp [A_dr]; rw [add_comm p 1]; ring
  have hw_mx_sq : ∑ k ∈ Finset.range (t + 1), (w_mx k) ^ 2 ≤ A_mx := by
    have hle_k (k : ℕ) : (w_mx k) ^ 2 ≤
        (c_mx / δ₀) ^ 2 * ((2 * C_τ ^ 2) * ((Real.log (1 + (k : ℝ))) ^ 2 *
            (1 + (k : ℝ)) ^ (2 * (β - 1))) +
          (2 * C₀ ^ 2) * (1 + (k : ℝ)) ^ (2 * (β - 1))) := by
      have hbase : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      have hτ_sq : (τ_eff k) ^ 2 ≤ 2 * C_τ ^ 2 * (Real.log (1 + (k : ℝ))) ^ 2 + 2 * C₀ ^ 2 := by
        dsimp [τ_eff]
        nlinarith [sq_nonneg (C_τ * Real.log (1 + (k : ℝ)) - C₀)]
      dsimp [w_mx]
      have hr2 : ((1 + (k : ℝ)) ^ (β - 1)) ^ 2 = (1 + (k : ℝ)) ^ (2 * (β - 1)) := by
        rw [← Real.rpow_natCast ((1 + (k : ℝ)) ^ (β - 1)) 2, ← Real.rpow_mul hbase.le]
        push_cast; ring_nf
      rw [mul_pow, mul_pow, hr2]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hτ_sq (sq_nonneg _)) (by positivity)).trans_eq (by ring)
    calc
      ∑ k ∈ Finset.range (t + 1), (w_mx k) ^ 2
          ≤ ∑ k ∈ Finset.range (t + 1), (c_mx / δ₀) ^ 2 *
              ((2 * C_τ ^ 2) * ((Real.log (1 + (k : ℝ))) ^ 2 * (1 + (k : ℝ)) ^ (2 * (β - 1))) +
                (2 * C₀ ^ 2) * (1 + (k : ℝ)) ^ (2 * (β - 1))) :=
            Finset.sum_le_sum fun k _ ↦ hle_k k
      _ = (c_mx / δ₀) ^ 2 *
            ((2 * C_τ ^ 2) * (∑ k ∈ Finset.range (t + 1),
                (Real.log (1 + (k : ℝ))) ^ 2 * (1 + (k : ℝ)) ^ (2 * (β - 1))) +
              (2 * C₀ ^ 2) * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * (β - 1))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ A_mx := by
            dsimp [A_mx]
            exact mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (hC_log t) (by positivity))
              (mul_le_mul_of_nonneg_left (sum_nat_add_one_rpow_tail_le (by linarith) t)
                (by positivity))) (sq_nonneg _)
  have htermI6_sum : termI6 P ℓ D δ η lam τ t ≤
      (∑ k ∈ Finset.range (t + 1), gn k * w_dr k) + ∑ k ∈ Finset.range (t + 1), gn k * w_mx k := by
    rw [termI6_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ (hstep_k k).trans_eq ?_
    dsimp [wk, w_dr, w_mx]; ring
  have hw_dr_nn (k : ℕ) : 0 ≤ w_dr k :=
    mul_nonneg (div_nonneg (mul_nonneg hc_dr_nonneg hη₀.le) (sq_nonneg _)) (by positivity)
  have hw_mx_nn (k : ℕ) : 0 ≤ w_mx k :=
    mul_nonneg (mul_nonneg (div_nonneg hc_mx_nonneg hδ₀.le) (hτ_eff_nn k)) (by positivity)
  have hcs_dr := sum_mul_le_sqrt_mul_sqrt (Finset.range (t + 1))
    (fun k _ ↦ hgn_nonneg k) (fun k _ ↦ hw_dr_nn k)
  have hcs_mx := sum_mul_le_sqrt_mul_sqrt (Finset.range (t + 1))
    (fun k _ ↦ hgn_nonneg k) (fun k _ ↦ hw_mx_nn k)
  have hsqrt_gn : Real.sqrt (∑ k ∈ Finset.range (t + 1), (gn k) ^ 2) ≤
      Real.sqrt (smoothedGradNormSqSum P ℓ D δ η lam τ t) := Real.sqrt_le_sqrt hgn_sq_le
  have hsqrt_dr : Real.sqrt (∑ k ∈ Finset.range (t + 1), (w_dr k) ^ 2) ≤
      Real.sqrt A_dr * (1 + (t : ℝ)) ^ ((1 + p) / 2) := by
    have hA_dr0 : 0 ≤ A_dr := by dsimp [A_dr]; positivity
    have hbase : (0 : ℝ) < 1 + (t : ℝ) := by positivity
    refine (Real.sqrt_le_sqrt hw_dr_sq).trans_eq ?_
    rw [Real.sqrt_mul hA_dr0, Real.sqrt_eq_rpow ((1 + (t : ℝ)) ^ (1 + p)),
      ← Real.rpow_mul hbase.le]
    ring_nf
  have hsqrt_mx : Real.sqrt (∑ k ∈ Finset.range (t + 1), (w_mx k) ^ 2) ≤
      Real.sqrt A_mx * (1 + (t : ℝ)) ^ ((1 + p) / 2) := by
    have h1_le : (1 : ℝ) ≤ (1 + (t : ℝ)) ^ ((1 + p) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (by linarith [Nat.cast_nonneg (α := ℝ) t] : (1 : ℝ) ≤ 1 + (t : ℝ))
        (by linarith : (0 : ℝ) ≤ (1 + p) / 2)
    exact (Real.sqrt_le_sqrt hw_mx_sq).trans
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) h1_le)
  have h1 : ∑ k ∈ Finset.range (t + 1), gn k * w_dr k ≤
      Real.sqrt (smoothedGradNormSqSum P ℓ D δ η lam τ t) *
        (Real.sqrt A_dr * (1 + (t : ℝ)) ^ ((1 + p) / 2)) :=
    hcs_dr.trans (mul_le_mul hsqrt_gn hsqrt_dr (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h2 : ∑ k ∈ Finset.range (t + 1), gn k * w_mx k ≤
      Real.sqrt (smoothedGradNormSqSum P ℓ D δ η lam τ t) *
        (Real.sqrt A_mx * (1 + (t : ℝ)) ^ ((1 + p) / 2)) :=
    hcs_mx.trans (mul_le_mul hsqrt_gn hsqrt_mx (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hextra : 0 ≤ Real.sqrt (smoothedGradNormSqSum P ℓ D δ η lam τ t) *
      (1 + (t : ℝ)) ^ ((1 + p) / 2) := by positivity
  calc
    termI6 P ℓ D δ η lam τ t
        ≤ Real.sqrt (smoothedGradNormSqSum P ℓ D δ η lam τ t) *
            (Real.sqrt A_dr * (1 + (t : ℝ)) ^ ((1 + p) / 2)) +
          Real.sqrt (smoothedGradNormSqSum P ℓ D δ η lam τ t) *
            (Real.sqrt A_mx * (1 + (t : ℝ)) ^ ((1 + p) / 2)) +
          Real.sqrt (smoothedGradNormSqSum P ℓ D δ η lam τ t) *
            (1 + (t : ℝ)) ^ ((1 + p) / 2) := by linarith [htermI6_sum, h1, h2]
    _ = (Real.sqrt A_dr + Real.sqrt A_mx + 1) *
          Real.sqrt (smoothedGradNormSqSum P ℓ D δ η lam τ t) *
          (1 + (t : ℝ)) ^ ((1 + p) / 2) := by ring

private lemma integral_norm_gradient_smoothedPerfRisk_sq_le
    {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L₀ G L₁ : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {k : ℕ} (hδk : 0 < δ k) :
    ∫ ω, ‖gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P ≤
      (L₀ + 2 * L₁ * G) ^ 2 := by
  have hLip := lipschitzWith_perfRisk hLipLoss hG hD
  have hm := (continuous_gradient_smoothedPerfRisk' hLip.continuous hδk).measurable.comp
    (dfoTheta_measurable hG.measurable_uncurry δ η lam τ k)
  have hint : Integrable (fun ω ↦ ‖gradient (smoothedPerfRisk ℓ D (δ k))
      (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2) P :=
    Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable ((L₀ + 2 * L₁ * G) ^ 2)
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_smoothedPerfRisk_le hLip (δ k) _) 2)
  exact (integral_mono hint (integrable_const ((L₀ + 2 * L₁ * G) ^ 2)) fun _ ↦
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradient_smoothedPerfRisk_le hLip (δ k) _) 2).trans_eq (by simp)

/-- **Logarithmic bound on `I₇(t)`** (`appendix.tex`, lines 552–555): under the mixing-time epoch
schedule `τ k`, `termI7 P ℓ D δ η lam τ t ≤ (L₀ + 2 * L₁ * G) ^ 2 * (1 + log (1 + t))`. -/
theorem termI7_le_log
    {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L₀ G L₁ ρ M lam : ℝ} {δ η : ℕ → ℝ} {τ : ℕ → ℕ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    (hMix : HasGeometricMixing T D ρ M) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hτ : ∀ k, 1 ≤ τ k ∧
      (0 < max ρ lam → Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (τ k : ℝ)))
    (t : ℕ) (hδ : ∀ k ≤ t, 0 < δ k) :
    termI7 P ℓ D δ η lam τ t ≤ (L₀ + 2 * L₁ * G) ^ 2 * (1 + Real.log (1 + (t : ℝ))) := by
  let Lbar : ℝ := L₀ + 2 * L₁ * G
  have hsum_inv : ∑ k ∈ Finset.range (t + 1), 1 / (1 + (k : ℝ)) ≤ 1 + Real.log (1 + (t : ℝ)) := by
    clear hδ
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
      have hlog_step : 1 / (1 + ((t + 1 : ℕ) : ℝ)) ≤
          Real.log (1 + ((t + 1 : ℕ) : ℝ)) - Real.log (1 + (t : ℝ)) := by
        have h1 : 1 - (1 + (t : ℝ)) / (1 + ((t + 1 : ℕ) : ℝ)) =
            1 / (1 + ((t + 1 : ℕ) : ℝ)) := by
          have hne : (1 : ℝ) + ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]; push_cast; ring
        have hlog := Real.one_sub_inv_le_log_of_pos
          (div_pos (by positivity : (0 : ℝ) < 1 + ((t + 1 : ℕ) : ℝ)) ht_pos)
        rw [inv_div, h1] at hlog
        rwa [Real.log_div (by positivity) ht_pos.ne'] at hlog
      linarith
  calc
    termI7 P ℓ D δ η lam τ t
        ≤ ∑ k ∈ Finset.range (t + 1), (1 / (1 + (k : ℝ))) * Lbar ^ 2 := by
          rw [termI7_def]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hlam_pow : lam ^ (τ k) ≤ 1 / (1 + (k : ℝ)) :=
            (pow_le_pow_left₀ hlam₀ (le_max_right ρ lam) (τ k)).trans
              (max_pow_tau_le_inv_of_imp hMix.rho_nonneg hMix.rho_lt_one hlam₁ (hτ k).1 (hτ k).2)
          have hint_le :=
            integral_norm_gradient_smoothedPerfRisk_sq_le (P := P) (η := η) (lam := lam) (τ := τ)
              hLipLoss hG hD (hδ k hkt)
          exact mul_le_mul hlam_pow hint_le
            (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    _ = Lbar ^ 2 * ∑ k ∈ Finset.range (t + 1), 1 / (1 + (k : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Lbar ^ 2 * (1 + Real.log (1 + (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_inv (sq_nonneg Lbar)

/-- **Polynomial majorant for `I₇(t)`**: for `0 < α < 1`, `termI7 P ℓ D δ η lam τ t ≤
(L₀ + 2 * L₁ * G) ^ 2 * (2 / α) * (1 + t) ^ (α / 2)` for all `t : ℕ`. -/
theorem termI7_le
    {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L₀ G L₁ ρ M lam α : ℝ} {δ η : ℕ → ℝ} {τ : ℕ → ℕ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    (hMix : HasGeometricMixing T D ρ M) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hτ : ∀ k, 1 ≤ τ k ∧
      (0 < max ρ lam → Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (τ k : ℝ)))
    (t : ℕ) (hδ : ∀ k ≤ t, 0 < δ k) :
    termI7 P ℓ D δ η lam τ t ≤
      (L₀ + 2 * L₁ * G) ^ 2 * (2 / α) * (1 + (t : ℝ)) ^ (α / 2) := by
  let Lbar : ℝ := L₀ + 2 * L₁ * G
  calc
    termI7 P ℓ D δ η lam τ t
        ≤ ∑ k ∈ Finset.range (t + 1), Lbar ^ 2 * (1 + (k : ℝ)) ^ (-(1 - α / 2)) := by
          rw [termI7_def]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hlam_pow : lam ^ (τ k) ≤ (1 + (k : ℝ)) ^ (-(1 - α / 2)) := by
            refine ((pow_le_pow_left₀ hlam₀ (le_max_right ρ lam) (τ k)).trans
              (max_pow_tau_le_inv_of_imp hMix.rho_nonneg hMix.rho_lt_one hlam₁
                (hτ k).1 (hτ k).2)).trans ?_
            rw [one_div, ← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le
              (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
          have hint_le :=
            integral_norm_gradient_smoothedPerfRisk_sq_le (P := P) (η := η) (lam := lam) (τ := τ)
              hLipLoss hG hD (hδ k hkt)
          exact (mul_le_mul hlam_pow hint_le
            (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    _ = Lbar ^ 2 * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (-(1 - α / 2)) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ Lbar ^ 2 * ((1 + (t : ℝ)) ^ (α / 2) / (α / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Lbar)
          have hr := sum_nat_add_one_rpow_le_of_neg (p := -(1 - α / 2))
            (by linarith) (by linarith) t
          simpa [show -(1 - α / 2) + 1 = α / 2 by ring] using hr
    _ = Lbar ^ 2 * (2 / α) * (1 + (t : ℝ)) ^ (α / 2) := by
          field_simp [hα₀.ne']

/-- **Bound on `I₈(t)`** (`appendix.tex`, lines 557–570): under `HasBoundedLoss ℓ G`,
`η k = η₀ * (1 + k) ^ (-α)`, `δ k = δ₀ * (1 + k) ^ (-β)`, `0 < 3 * β < α < 1`, and `0 ≤ lam < 1`,
`termI8 P ℓ Lbar δ η lam τ t ≤ (d ^ 3 * Lbar * G ^ 2 * η₀ / (2 * (1 - lam) * δ₀ ^ 3 *
(1 - (α - 3 * β)))) * (1 + t) ^ (1 - (α - 3 * β))` for `0 ≤ Lbar`. -/
theorem termI8_le
    {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G Lbar η₀ δ₀ α β lam : ℝ} {τ : ℕ → ℕ}
    (hG : HasBoundedLoss ℓ G) (hLbar : 0 ≤ Lbar) (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀)
    (hβ : 0 < β) (h3β : 3 * β < α) (hα₁ : α < 1) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (t : ℕ) :
    let δ : ℕ → ℝ := fun k ↦ δ₀ * (1 + (k : ℝ)) ^ (-β)
    let η : ℕ → ℝ := fun k ↦ η₀ * (1 + (k : ℝ)) ^ (-α)
    termI8 P ℓ Lbar δ η lam τ t ≤
      ((d : ℝ) ^ 3 * Lbar * G ^ 2 * η₀ /
          (2 * (1 - lam) * δ₀ ^ 3 * (1 - (α - 3 * β)))) *
        (1 + (t : ℝ)) ^ (1 - (α - 3 * β)) := by
  intro δ η
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hexp_pos : 0 < 1 - (α - 3 * β) := by linarith
  have hδ_pos (k : ℕ) : 0 < δ k := mul_pos hδ₀ (Real.rpow_pos_of_pos (by positivity) _)
  have hη_pos (k : ℕ) : 0 < η k := mul_pos hη₀ (Real.rpow_pos_of_pos (by positivity) _)
  have hsum_epoch (k : ℕ) :
      ∫ ω, ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2 ∂P ≤
        (((d : ℝ) * G / δ k) / (1 - lam)) ^ 2 := by
    have hm := (dfoEpochSum_measurable (Z := Z) hG.measurable_uncurry δ η lam τ k).norm.pow_const 2
    have hpw (ω : Π n, OuterX d Z n) :
        ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2 ≤ (((d : ℝ) * G / δ k) / (1 - lam)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_dfoEpochSum_le hG (hδ_pos k) hlam₀ hlam₁ ω) 2
    refine (integral_mono (Integrable.of_bound hm.aestronglyMeasurable
      ((((d : ℝ) * G / δ k) / (1 - lam)) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ω))
      (integrable_const _) hpw).trans_eq (by simp)
  have hratio (k : ℕ) : η k / (δ k) ^ 3 = (η₀ / δ₀ ^ 3) * (1 + (k : ℝ)) ^ (3 * β - α) := by
    have hbase : (0 : ℝ) < 1 + (k : ℝ) := by positivity
    dsimp [η, δ]
    have h3 : ((1 + (k : ℝ)) ^ (-β)) ^ 3 = (1 + (k : ℝ)) ^ (-3 * β) := by
      rw [← Real.rpow_natCast ((1 + (k : ℝ)) ^ (-β)) 3, ← Real.rpow_mul hbase.le]
      push_cast; ring_nf
    rw [mul_pow, h3]
    have hdiv_rpow : (1 + (k : ℝ)) ^ (-α) / (1 + (k : ℝ)) ^ (-3 * β) =
        (1 + (k : ℝ)) ^ (3 * β - α) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hbase.le, ← Real.rpow_add hbase]; ring_nf
    calc
      (η₀ * (1 + (k : ℝ)) ^ (-α)) / (δ₀ ^ 3 * (1 + (k : ℝ)) ^ (-3 * β))
          = (η₀ / δ₀ ^ 3) * ((1 + (k : ℝ)) ^ (-α) / (1 + (k : ℝ)) ^ (-3 * β)) :=
            (div_mul_div_comm _ _ _ _).symm
      _ = (η₀ / δ₀ ^ 3) * (1 + (k : ℝ)) ^ (3 * β - α) := by rw [hdiv_rpow]
  rw [termI8_def]
  calc
    ((d : ℝ) * Lbar * (1 - lam) / 2) *
        ∑ k ∈ Finset.range (t + 1), (η k / δ k) * ∫ ω, ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2 ∂P
        ≤ ((d : ℝ) * Lbar * (1 - lam) / 2) *
            ∑ k ∈ Finset.range (t + 1),
              (η k / δ k) * (((d : ℝ) * G / δ k) / (1 - lam)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hsum_epoch k) (div_pos (hη_pos k) (hδ_pos k)).le
    _ = ((d : ℝ) ^ 3 * Lbar * G ^ 2 * η₀ / (2 * (1 - lam) * δ₀ ^ 3)) *
          ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (3 * β - α) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hδk : δ k ≠ 0 := (hδ_pos k).ne'
          have h1m' : 1 - lam ≠ 0 := h1m.ne'
          have hterm : ((d : ℝ) * Lbar * (1 - lam) / 2) *
              ((η k / δ k) * (((d : ℝ) * G / δ k) / (1 - lam)) ^ 2) =
              ((d : ℝ) ^ 3 * Lbar * G ^ 2 / (2 * (1 - lam))) * (η k / (δ k) ^ 3) := by
            field_simp [hδk, h1m']
          rw [hterm, hratio k]; field_simp [h1m', hδ₀.ne']
    _ ≤ ((d : ℝ) ^ 3 * Lbar * G ^ 2 * η₀ / (2 * (1 - lam) * δ₀ ^ 3)) *
          ((1 + (t : ℝ)) ^ (1 - (α - 3 * β)) / (1 - (α - 3 * β))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hr := sum_nat_add_one_rpow_le_of_neg (p := 3 * β - α) (by linarith) (by linarith) t
          simpa [show 3 * β - α + 1 = 1 - (α - 3 * β) by ring] using hr
    _ = ((d : ℝ) ^ 3 * Lbar * G ^ 2 * η₀ /
          (2 * (1 - lam) * δ₀ ^ 3 * (1 - (α - 3 * β)))) *
          (1 + (t : ℝ)) ^ (1 - (α - 3 * β)) := by
          field_simp [h1m.ne', hδ₀.ne', hexp_pos.ne']

end TermBounds

end Papers.arxiv_2310_05792
