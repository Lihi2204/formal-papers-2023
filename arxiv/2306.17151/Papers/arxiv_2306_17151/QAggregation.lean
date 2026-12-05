module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Moments.Tilted
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Convex

/-!
# Exponential Weights and Unconditional $Q$-Aggregation Theory

This module develops exponential weights and unconditional $\alpha$-parameterized $Q$-aggregation
for *"Local Risk Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`) in Lean with standard
axioms, without boundedness or prior-moment assumptions on the base dictionary $f$.

## Main declarations

- `Papers.arxiv_2306_17151.expWeightsPosterior`, `Papers.arxiv_2306_17151.expWeightsEstimator`.
- `Papers.arxiv_2306_17151.qAggObjectiveAlpha`, `Papers.arxiv_2306_17151.qAggObjective`.
- `Papers.arxiv_2306_17151.qDualPotential`, `Papers.arxiv_2306_17151.qAggPosteriorAlpha`,
  `Papers.arxiv_2306_17151.qAggPosterior`, `Papers.arxiv_2306_17151.qAggEstimatorAlpha`,
  `Papers.arxiv_2306_17151.qAggEstimator`.
- `Papers.arxiv_2306_17151.qAggPosteriorAlpha_eq_tilted`,
  `Papers.arxiv_2306_17151.memLp_two_qAggPosteriorAlpha`,
  `Papers.arxiv_2306_17151.klDiv_qAggPosteriorAlpha_ne_top`.
- `Papers.arxiv_2306_17151.qAggFunctionalAlpha_sub_qAggPosteriorAlpha`,
  `Papers.arxiv_2306_17151.qAggObjectiveAlpha_qAggPosteriorAlpha_le`,
  `Papers.arxiv_2306_17151.isLeast_qAggObjective`,
  `Papers.arxiv_2306_17151.eq_qAggPosterior_iff_qAggObjective_le`.
- `Papers.arxiv_2306_17151.empiricalRisk_qAggPosterior_sub_le` (negative-curvature empirical
  inequality).
- `Papers.arxiv_2306_17151.exists_rnDeriv_qAggPosterior_eq_exp_quad` (exponential-family
  representer theorem).
- `Papers.arxiv_2306_17151.uniformBoolPrior`,
  `Papers.arxiv_2306_17151.qAggPosterior_bool_symmetric_eq_uniform` (two-expert benchmark).

## Source correspondence

- Section 2 — `\label{eq:exp-weights-estimator-definition}`,
  `\label{eq:q-aggregation-estimator-definition}`: `expWeightsPosterior`, `expWeightsEstimator`,
  `qAggPosteriorAlpha`, `qAggPosterior`, `qAggEstimatorAlpha`, `qAggEstimator`.
- Appendix A.1 — Lemma 2:
  `empiricalRisk_qAggPosterior_sub_le`.
- Appendix A.2 — Proposition 3:
  `exists_rnDeriv_qAggPosteriorAlpha_eq_exp_quad`, `exists_rnDeriv_qAggPosterior_eq_exp_quad`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

section QAggregation

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ]

/-- The **exponential-weights (Gibbs) posterior**
$\hat{\rho}_{\mathrm{EW}}(d\theta) \propto \exp(-\beta R_n(f_\theta))\,\pi(d\theta)$. -/
noncomputable def expWeightsPosterior {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) : Measure Θ :=
  π.tilted (fun θ ↦ -β * empiricalRisk X Y (f θ))

/-- Defining formula for `expWeightsPosterior`. -/
theorem expWeightsPosterior_def {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) :
    expWeightsPosterior β π X Y f = π.tilted (fun θ ↦ -β * empiricalRisk X Y (f θ)) := rfl

/-- The **exponential-weights estimator** $\hat{f}_{\mathrm{EW}} = f_{\hat{\rho}_{\mathrm{EW}}}$. -/
noncomputable def expWeightsEstimator {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  mixturePredictor f (expWeightsPosterior β π X Y f) x

/-- Defining formula for `expWeightsEstimator`. -/
theorem expWeightsEstimator_def {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) :
    expWeightsEstimator β π X Y f = mixturePredictor f (expWeightsPosterior β π X Y f) := rfl

@[simp, grind =]
theorem expWeightsEstimator_apply {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    expWeightsEstimator β π X Y f x = ∫ θ, f θ x ∂(expWeightsPosterior β π X Y f) := rfl

/-- `expWeightsPosterior` is a probability measure when $\beta \ge 0$ and evaluations are
measurable. -/
theorem isProbabilityMeasure_expWeightsPosterior {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) {π : Measure Θ}
    [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    IsProbabilityMeasure (expWeightsPosterior β π X Y f) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_mul_of_nonneg hβ
    (measurable_empiricalRisk Y hf).aemeasurable fun _ ↦ empiricalRisk_nonneg X Y _)

/-- **$\alpha$-parameterized $Q$-aggregation objective**
$\mathcal{J}_\alpha(\rho) = (1 - \alpha) R_n(f_\rho) + \alpha \int_\Theta R_n(f_\theta)\,d\rho +
\frac{1}{\beta} D_{\mathrm{KL}}(\rho \Vert \pi)$. -/
noncomputable def qAggObjectiveAlpha {n : ℕ} (α β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) : ℝ :=
  (1 - α) * empiricalRisk X Y (mixturePredictor f ρ) +
    α * (∫ θ, empiricalRisk X Y (f θ) ∂ρ) + (1 / β) * (klDiv ρ π).toReal

/-- Defining formula for `qAggObjectiveAlpha`. -/
theorem qAggObjectiveAlpha_def {n : ℕ} (α β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) :
    qAggObjectiveAlpha α β π X Y f ρ =
      (1 - α) * empiricalRisk X Y (mixturePredictor f ρ) +
        α * (∫ θ, empiricalRisk X Y (f θ) ∂ρ) + (1 / β) * (klDiv ρ π).toReal := rfl

/-- Variance form of `qAggObjectiveAlpha`:
$\mathcal{J}_\alpha(\rho) = \int R_n(f_\theta)\,d\rho - (1 - \alpha) V_n(\rho) +
\frac{1}{\beta} D_{\mathrm{KL}}(\rho \Vert \pi)$. -/
theorem qAggObjectiveAlpha_eq_sub_empiricalVariance {n : ℕ} (α β : ℝ) (π : Measure Θ)
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hf : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 ρ) :
    qAggObjectiveAlpha α β π X Y f ρ =
      (∫ θ, empiricalRisk X Y (f θ) ∂ρ) - (1 - α) * empiricalVariance X f ρ +
        (1 / β) * (klDiv ρ π).toReal := by
  rw [qAggObjectiveAlpha_def, ← empiricalVariance_eq_sub X Y f ρ hf]; ring

/-- Standard **$Q$-aggregation objective** ($\alpha = 1/2$). -/
noncomputable def qAggObjective {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) : ℝ :=
  qAggObjectiveAlpha (1 / 2) β π X Y f ρ

/-- Defining formula for `qAggObjective`. -/
theorem qAggObjective_def {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) :
    qAggObjective β π X Y f ρ = qAggObjectiveAlpha (1 / 2) β π X Y f ρ := rfl

/-- Fenchel–Gibbs dual tilt potential on $\mathbb{R}^n$ for $\alpha$-parameterized
$Q$-aggregation. -/
noncomputable def qDualPotential {n : ℕ} (α β : ℝ) (X : Fin n → 𝒳) (Y : Fin n → ℝ)
    (f : Θ → 𝒳 → ℝ) (v : Fin n → ℝ) (θ : Θ) : ℝ :=
  -β * (empiricalRisk X Y (f θ) - (1 - α) * ((∑ i : Fin n, (f θ (X i) - v i) ^ 2) / (n : ℝ)))

/-- Defining formula for `qDualPotential`. -/
theorem qDualPotential_def {n : ℕ} {α β : ℝ} {X : Fin n → 𝒳} {Y : Fin n → ℝ}
    {f : Θ → 𝒳 → ℝ} {v : Fin n → ℝ} {θ : Θ} (_h_inst : MeasurableSpace Θ := ‹_›) :
    qDualPotential α β X Y f v θ =
      -β * (empiricalRisk X Y (f θ) -
        (1 - α) * ((∑ i : Fin n, (f θ (X i) - v i) ^ 2) / (n : ℝ))) := rfl

private noncomputable def qDualObjective {n : ℕ} (α β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (v : Fin n → ℝ) : ℝ :=
  -(1 / β) * Real.log (∫ θ, Real.exp (qDualPotential α β X Y f v θ) ∂π)

private lemma qDualPotential_le_neg_alpha {n : ℕ} {α β : ℝ} (hα0 : 0 < α)
    (hβ : 0 ≤ β) (X : Fin n → 𝒳) (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (v : Fin n → ℝ) (θ : Θ)
    (_h_inst : MeasurableSpace Θ := ‹_›) :
    qDualPotential α β X Y f v θ ≤
      -β * ((α / 2) * empiricalRisk X Y (f θ) -
        ((1 - α) * (2 - α) / α) * ((∑ i : Fin n, (v i - Y i) ^ 2) / (n : ℝ))) := by
  rw [qDualPotential_def, empiricalRisk_def]
  refine mul_le_mul_of_nonpos_left ?_ (by linarith)
  set c := (1 - α) * (2 - α) / α
  have hsum : ∑ i : Fin n,
      ((α / 2) * (f θ (X i) - Y i) ^ 2 - c * (v i - Y i) ^ 2) ≤
      ∑ i : Fin n, ((f θ (X i) - Y i) ^ 2 - (1 - α) * (f θ (X i) - v i) ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ by
      have hid : α * (((f θ (X i) - Y i) ^ 2 - (1 - α) * (f θ (X i) - v i) ^ 2) -
          ((α / 2) * (f θ (X i) - Y i) ^ 2 - c * (v i - Y i) ^ 2)) =
          (α ^ 2 / 2) * ((f θ (X i) - Y i) + (2 * (1 - α) / α) * (v i - Y i)) ^ 2 := by
        dsimp only [c]; field_simp; ring
      have hpos : 0 ≤ α * (((f θ (X i) - Y i) ^ 2 - (1 - α) * (f θ (X i) - v i) ^ 2) -
          ((α / 2) * (f θ (X i) - Y i) ^ 2 - c * (v i - Y i) ^ 2)) := by
        rw [hid]; positivity
      linarith [nonneg_of_mul_nonneg_right hpos hα0]
  calc (α / 2) * ((∑ i, (f θ (X i) - Y i) ^ 2) / (n : ℝ)) -
        c * ((∑ i, (v i - Y i) ^ 2) / (n : ℝ))
      = (∑ i, ((α / 2) * (f θ (X i) - Y i) ^ 2 - c * (v i - Y i) ^ 2)) / (n : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ (∑ i, ((f θ (X i) - Y i) ^ 2 - (1 - α) * (f θ (X i) - v i) ^ 2)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hsum (Nat.cast_nonneg n)
    _ = (∑ i, (f θ (X i) - Y i) ^ 2) / (n : ℝ) -
          (1 - α) * ((∑ i, (f θ (X i) - v i) ^ 2) / (n : ℝ)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma measurable_qDualPotential {n : ℕ} (α β : ℝ) {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) (v : Fin n → ℝ) :
    Measurable (qDualPotential α β X Y f v) :=
  (((measurable_empiricalRisk Y hf).sub
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      ((hf i).sub measurable_const).pow_const 2).div measurable_const).const_mul
      (1 - α))).const_mul (-β))

private lemma integrable_exp_qDualPotential {n : ℕ} {α β : ℝ} (hα0 : 0 < α)
    (hβ : 0 ≤ β) {π : Measure Θ} [IsFiniteMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) (v : Fin n → ℝ) :
    Integrable (fun θ ↦ Real.exp (qDualPotential α β X Y f v θ)) π := by
  refine Integrable.of_bound (measurable_qDualPotential α β Y hf v).exp.aestronglyMeasurable
    (Real.exp (β * ((1 - α) * (2 - α) / α) * ((∑ i : Fin n, (v i - Y i) ^ 2) / (n : ℝ))))
    (.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ((qDualPotential_le_neg_alpha hα0 hβ X Y f v θ).trans ?_)
  have : 0 ≤ β * ((α / 2) * empiricalRisk X Y (f θ)) :=
    mul_nonneg hβ (mul_nonneg (by positivity) (empiricalRisk_nonneg X Y (f θ)))
  linarith

private lemma memLp_two_tilted_qDualPotential {n : ℕ} {α β : ℝ} (hα0 : 0 < α)
    (hβ : 0 < β) (π : Measure Θ) [IsFiniteMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) (v : Fin n → ℝ) (i : Fin n) :
    MemLp (fun θ ↦ f θ (X i)) 2 (π.tilted (qDualPotential α β X Y f v)) := by
  set ρ := π.tilted (qDualPotential α β X Y f v)
  have hZ : Integrable (fun θ ↦ Real.exp (qDualPotential α β X Y f v θ)) π :=
    integrable_exp_qDualPotential hα0 hβ.le Y hf v
  have hR_int : Integrable (fun θ ↦ empiricalRisk X Y (f θ)) ρ := by
    rw [integrable_tilted_iff hZ]
    set C := Real.exp (β * ((1 - α) * (2 - α) / α) * ((∑ j : Fin n, (v j - Y j) ^ 2) / (n : ℝ)))
    refine ((integrable_mul_exp_neg_of_nonneg (π := π) (show 0 < β * (α / 2) by positivity)
      (measurable_empiricalRisk Y hf).aemeasurable
      fun _ ↦ empiricalRisk_nonneg X Y _).const_mul C).mono'
      (((measurable_qDualPotential α β Y hf v).exp).smul
        (measurable_empiricalRisk Y hf)).aestronglyMeasurable (.of_forall fun θ ↦ ?_)
    have hR0 := empiricalRisk_nonneg X Y (f θ)
    have hle := qDualPotential_le_neg_alpha hα0 hβ.le X Y f v θ
    have hexp : Real.exp (qDualPotential α β X Y f v θ) ≤
        C * Real.exp (-(β * (α / 2)) * empiricalRisk X Y (f θ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hR0)]
    exact (mul_le_mul_of_nonneg_right hexp hR0).trans_eq (by ring)
  have : IsFiniteMeasure ρ := by
    rcases eq_zero_or_neZero π with rfl | _
    · rw [show ρ = 0 by simp [ρ]]; infer_instance
    · have : IsProbabilityMeasure ρ := isProbabilityMeasure_tilted hZ; infer_instance
  exact memLp_two_of_integrable_empiricalRisk hR_int (fun j ↦ (hf j).aestronglyMeasurable) i

private lemma qDualObjective_gap {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hβ : 0 < β)
    (π γ : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure γ] {X : Fin n → 𝒳}
    (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hfγ : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 γ) (hkl : klDiv γ π ≠ ⊤) (v : Fin n → ℝ) :
    (qAggObjectiveAlpha α β π X Y f γ -
        (1 - α) * ((∑ i : Fin n, (mixturePredictor f γ (X i) - v i) ^ 2) / (n : ℝ))) -
      qDualObjective α β π X Y f v =
        (1 / β) * (klDiv γ (π.tilted (qDualPotential α β X Y f v))).toReal := by
  let E : Θ → ℝ := fun θ ↦
    empiricalRisk X Y (f θ) - (1 - α) * ((∑ i : Fin n, (f θ (X i) - v i) ^ 2) / (n : ℝ))
  have hpot : qDualPotential α β X Y f v = fun θ ↦ -β * E θ := rfl
  have hZ : Integrable (fun θ ↦ Real.exp (-β * E θ)) π :=
    integrable_exp_qDualPotential hα0 hβ.le Y hf v
  have h_sub_int : Integrable (fun θ ↦ (∑ i : Fin n, (f θ (X i) - v i) ^ 2) / (n : ℝ)) γ :=
    (integrable_finsetSum Finset.univ (f := fun i θ ↦ (f θ (X i) - v i) ^ 2) fun i _ ↦
      ((hfγ i).sub (memLp_const (v i))).integrable_sq).div_const (n : ℝ)
  have hEγ : Integrable E γ :=
    (integrable_empiricalRisk_of_memLp_two Y hfγ).sub (h_sub_int.const_mul (1 - α))
  have hgap := globalEntropicComplexity_gap_klDiv hβ hZ hEγ hkl
  set D := (∑ i : Fin n, (mixturePredictor f γ (X i) - v i) ^ 2) / (n : ℝ)
  have h_bias : ∫ θ, (∑ i : Fin n, (f θ (X i) - v i) ^ 2) / (n : ℝ) ∂γ =
      empiricalVariance X f γ + D := by
    simp_rw [empiricalVariance_def, empiricalNormSq_def, integral_div]
    rw [integral_finsetSum Finset.univ
        (f := fun i θ ↦ (f θ (X i) - mixturePredictor f γ (X i)) ^ 2) (fun i _ ↦
          ((hfγ i).sub (memLp_const (mixturePredictor f γ (X i)))).integrable_sq),
      integral_finsetSum Finset.univ (f := fun i θ ↦ (f θ (X i) - v i) ^ 2) (fun i _ ↦
        ((hfγ i).sub (memLp_const (v i))).integrable_sq),
      ← add_div, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_sub_sq_eq_add_sq (hfγ i) (v i)
  have h_int_E : ∫ θ, E θ ∂γ =
      (∫ θ, empiricalRisk X Y (f θ) ∂γ) - (1 - α) * (empiricalVariance X f γ + D) := by
    change ∫ θ, empiricalRisk X Y (f θ) -
        (1 - α) * ((∑ i : Fin n, (f θ (X i) - v i) ^ 2) / (n : ℝ)) ∂γ = _
    rw [integral_sub (integrable_empiricalRisk_of_memLp_two Y hfγ) (h_sub_int.const_mul (1 - α)),
      integral_const_mul, h_bias]
  rw [qDualObjective, hpot, ← globalEntropicComplexity_def,
    qAggObjectiveAlpha_eq_sub_empiricalVariance α β π X Y f hfγ, ← hgap, h_int_E]
  ring

private lemma exists_maximizer_qDualObjective {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (π : Measure Θ) [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    ∃ v : Fin n → ℝ, (∀ w : Fin n → ℝ, qDualObjective α β π X Y f w ≤
      qDualObjective α β π X Y f v) ∧
      ∀ i : Fin n, v i = mixturePredictor f (π.tilted (qDualPotential α β X Y f v)) (X i) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨Fin.elim0, fun w ↦ by rw [Subsingleton.elim Fin.elim0 w], fun i ↦ i.elim0⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set cα := (1 - α) * (2 - α) / α
  have hcα_pos : 0 < cα := div_pos (mul_pos h1α (by linarith)) hα0
  have h_cont_Z : Continuous (fun v : Fin n → ℝ ↦
      ∫ θ, Real.exp (qDualPotential α β X Y f v θ) ∂π) := by
    rw [continuous_iff_continuousAt]; intro v₀
    let B : ℝ := Real.exp (β * cα * ((∑ i : Fin n, ((|v₀ i| + 1) + |Y i|) ^ 2) / (n : ℝ)))
    have h_dom : ∀ v ∈ Metric.ball v₀ 1, ∀ θ, ‖Real.exp (qDualPotential α β X Y f v θ)‖ ≤ B := by
      intro v hv θ
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ((qDualPotential_le_neg_alpha hα0 hβ.le X Y f v θ).trans ?_)
      have h_sum_le : ∑ i : Fin n, (v i - Y i) ^ 2 ≤
          ∑ i : Fin n, ((|v₀ i| + 1) + |Y i|) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          have hvi : |v i - v₀ i| < 1 := by
            simpa [Real.dist_eq] using (dist_pi_lt_iff zero_lt_one).mp (Metric.mem_ball.mp hv) i
          have h1 : |v i - Y i| ≤ (|v₀ i| + 1) + |Y i| := by
            have := abs_sub_le (v i) (v₀ i) (Y i)
            have := abs_sub_le (v₀ i) 0 (Y i)
            simp only [sub_zero, zero_sub, abs_neg] at *; linarith
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hdiv := div_le_div_of_nonneg_right h_sum_le (Nat.cast_nonneg n)
      have h_er : 0 ≤ β * ((α / 2) * empiricalRisk X Y (f θ)) :=
        mul_nonneg hβ.le (mul_nonneg (by positivity) (empiricalRisk_nonneg X Y (f θ)))
      nlinarith [mul_le_mul_of_nonneg_left hdiv (mul_nonneg hβ.le hcα_pos.le)]
    exact (continuousOn_of_dominated (bound := fun _ ↦ B)
      (fun v _ ↦ (integrable_exp_qDualPotential hα0 hβ.le Y hf v).1)
      (fun v hv ↦ .of_forall (h_dom v hv)) (integrable_const B)
      (.of_forall fun _ ↦ Continuous.continuousOn
        (by unfold qDualPotential; fun_prop))).continuousAt (Metric.ball_mem_nhds v₀ zero_lt_one)
  have hZ_pos : ∀ v : Fin n → ℝ, ∫ θ, Real.exp (qDualPotential α β X Y f v θ) ∂π ≠ 0 :=
    fun v ↦ (integral_exp_pos (integrable_exp_qDualPotential hα0 hβ.le Y hf v)).ne'
  have h_cont : Continuous (qDualObjective α β π X Y f) :=
    continuous_const.mul (h_cont_Z.log hZ_pos)
  have h_tendsto : Filter.Tendsto (fun m : ℕ ↦
      π ({θ : Θ | ∀ i : Fin n, |f θ (X i)| ≤ (m : ℝ)})) Filter.atTop (𝓝 (π Set.univ)) := by
    rw [show (Set.univ : Set Θ) = ⋃ m : ℕ, {θ : Θ | ∀ i : Fin n, |f θ (X i)| ≤ (m : ℝ)} by
      ext θ; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      obtain ⟨m, hm⟩ := exists_nat_ge (∑ i : Fin n, |f θ (X i)|)
      exact ⟨m, fun i ↦ (Finset.single_le_sum (f := fun j ↦ |f θ (X j)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hm⟩]
    exact tendsto_measure_iUnion_atTop fun a b hab θ hθ i ↦ (hθ i).trans (Nat.cast_le.mpr hab)
  rw [measure_univ] at h_tendsto
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (1 / 2 : ℝ≥0∞) < π {θ : Θ | ∀ i : Fin n, |f θ (X i)| ≤ (M : ℝ)} :=
    ((tendsto_order.mp h_tendsto).1 (1 / 2) (by norm_num)).exists
  set S : Set Θ := {θ : Θ | ∀ i : Fin n, |f θ (X i)| ≤ (M : ℝ)}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin n, {θ : Θ | |f θ (X i)| ≤ (M : ℝ)} from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (continuous_abs.measurable.comp (hf i)) measurable_const
  have hπS_pos : 0 < π.real S :=
    ENNReal.toReal_pos (((by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans hM).ne') (measure_ne_top π S)
  let Rmax : ℝ := ((n : ℝ) * ((M : ℝ) + ∑ i : Fin n, |Y i|) ^ 2) / (n : ℝ)
  have hR_le : ∀ θ ∈ S, empiricalRisk X Y (f θ) ≤ Rmax := fun θ hθ ↦ by
    rw [empiricalRisk_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    calc ∑ i : Fin n, (f θ (X i) - Y i) ^ 2
        ≤ ∑ _i : Fin n, ((M : ℝ) + ∑ j : Fin n, |Y j|) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have hy : |Y i| ≤ ∑ j : Fin n, |Y j| :=
              Finset.single_le_sum (f := fun j ↦ |Y j|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ i)
            have h1 : |f θ (X i) - Y i| ≤ (M : ℝ) + ∑ j : Fin n, |Y j| := by
              have := abs_sub_le (f θ (X i)) 0 (Y i)
              simp only [sub_zero, zero_sub, abs_neg] at this; linarith [hθ i]
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (n : ℝ) * ((M : ℝ) + ∑ j : Fin n, |Y j|) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_anticoercive : ∀ᶠ v in Filter.cocompact (Fin n → ℝ),
      qDualObjective α β π X Y f v ≤ qDualObjective α β π X Y f 0 := by
    let Φ0 := qDualObjective α β π X Y f 0
    let K : ℝ := (M : ℝ) + Real.sqrt (max 0
      ((n : ℝ) * ((Rmax - (1 / β) * Real.log (π.real S) - Φ0) / (1 - α)) + 1))
    rw [← Metric.cobounded_eq_cocompact]
    change {v : Fin n → ℝ | qDualObjective α β π X Y f v ≤ Φ0} ∈ Bornology.cobounded (Fin n → ℝ)
    rw [← Bornology.isCobounded_def, ← Bornology.isBounded_compl_iff,
      isBounded_iff_forall_norm_le]
    refine ⟨K, fun v hv ↦ ?_⟩
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hv
    by_contra! hnorm_gt
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, K < |v i₀| := by
      by_contra! hall
      exact hnorm_gt.not_ge ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hall)
    have h_dist_S : ∀ θ ∈ S, (K - (M : ℝ)) ^ 2 ≤ ∑ i : Fin n, (f θ (X i) - v i) ^ 2 :=
      fun θ hθ ↦ by
        refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ (f θ (X j) - v j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
        have h1 : K - (M : ℝ) ≤ |f θ (X i₀) - v i₀| := by
          linarith [abs_sub_abs_le_abs_sub (v i₀) (f θ (X i₀)),
            abs_sub_comm (f θ (X i₀)) (v i₀), hθ i₀]
        have hKM : 0 ≤ K - (M : ℝ) := by
          dsimp only [K]; linarith [Real.sqrt_nonneg (max 0
            ((n : ℝ) * ((Rmax - (1 / β) * Real.log (π.real S) - Φ0) / (1 - α)) + 1))]
        simpa only [sq_abs] using pow_le_pow_left₀ hKM h1 2
    let cS := -β * (Rmax - (1 - α) * ((K - (M : ℝ)) ^ 2 / (n : ℝ)))
    have hZ_lower : π.real S * Real.exp cS ≤
        ∫ θ, Real.exp (qDualPotential α β X Y f v θ) ∂π := by
      have h_ind_le : ∀ θ, S.indicator (fun _ ↦ Real.exp cS) θ ≤
          Real.exp (qDualPotential α β X Y f v θ) := fun θ ↦ by
        by_cases hθ : θ ∈ S
        · rw [Set.indicator_of_mem hθ]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith))
          linarith [hR_le θ hθ, mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (h_dist_S θ hθ) (Nat.cast_nonneg n)) h1α.le]
        · rw [Set.indicator_of_notMem hθ]; exact (Real.exp_pos _).le
      calc π.real S * Real.exp cS
          = ∫ θ, S.indicator (fun _ ↦ Real.exp cS) θ ∂π := by
              rw [integral_indicator_const _ hS_meas, smul_eq_mul]
        _ ≤ ∫ θ, Real.exp (qDualPotential α β X Y f v θ) ∂π :=
              integral_mono ((integrable_indicator_iff hS_meas).mpr
                (integrableOn_const (measure_ne_top π S) (by simp)))
                (integrable_exp_qDualPotential hα0 hβ.le Y hf v) h_ind_le
    have hlog_le := Real.log_le_log (mul_pos hπS_pos (Real.exp_pos _)) hZ_lower
    rw [Real.log_mul hπS_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    have hK_sq : (n : ℝ) * ((Rmax - (1 / β) * Real.log (π.real S) - Φ0) / (1 - α)) + 1 ≤
        (K - (M : ℝ)) ^ 2 := by
      have : K - (M : ℝ) = Real.sqrt (max 0
        ((n : ℝ) * ((Rmax - (1 / β) * Real.log (π.real S) - Φ0) / (1 - α)) + 1)) := by ring
      rw [this, Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
    have h_div_ge : (Rmax - (1 / β) * Real.log (π.real S) - Φ0) / (1 - α) ≤
        (K - (M : ℝ)) ^ 2 / (n : ℝ) := by rw [le_div_iff₀' hn_pos]; linarith
    have h_lin := mul_le_mul_of_nonneg_left h_div_ge h1α.le
    rw [mul_div_cancel₀ _ h1α.ne'] at h_lin
    have h_alg : -(1 / β) * (Real.log (π.real S) + cS) =
        Rmax - (1 - α) * ((K - (M : ℝ)) ^ 2 / (n : ℝ)) - (1 / β) * Real.log (π.real S) := by
      dsimp only [cS]; field_simp; ring
    have h_le_Phi0 : -(1 / β) * (Real.log (π.real S) + cS) ≤ Φ0 := by linarith
    have h_mono : qDualObjective α β π X Y f v ≤ -(1 / β) * (Real.log (π.real S) + cS) := by
      rw [qDualObjective]
      exact mul_le_mul_of_nonpos_left hlog_le (by linarith [show 0 < 1 / β by positivity])
    exact hv.not_ge (h_mono.trans h_le_Phi0)
  obtain ⟨vStar, hvStar⟩ := h_cont.exists_forall_ge' 0 h_anticoercive
  refine ⟨vStar, hvStar, fun i ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦
    ∫ θ, Real.exp (qDualPotential α β X Y f (Function.update vStar i t) θ) ∂π
  have hg_pos : ∀ t, 0 < g t := fun t ↦
    integral_exp_pos (integrable_exp_qDualPotential hα0 hβ.le Y hf _)
  let F : ℝ → Θ → ℝ := fun t θ ↦
    Real.exp (qDualPotential α β X Y f (Function.update vStar i t) θ)
  let F' : ℝ → Θ → ℝ := fun t θ ↦
    (2 * β * (1 - α) / (n : ℝ)) * (t - f θ (X i)) * F t θ
  have hF_deriv : ∀ θ, ∀ t ∈ Metric.ball (vStar i) 1, HasDerivAt (fun s ↦ F s θ) (F' t θ) t := by
    intro θ t _
    have h_pot : HasDerivAt
        (fun s ↦ qDualPotential α β X Y f (Function.update vStar i s) θ)
        ((2 * β * (1 - α) / (n : ℝ)) * (t - f θ (X i))) t := by
      have h_eq : (fun s ↦ qDualPotential α β X Y f (Function.update vStar i s) θ) =
          fun s ↦ -β * (empiricalRisk X Y (f θ) - (1 - α) *
            (((∑ j ∈ Finset.univ.erase i, (f θ (X j) - vStar j) ^ 2) +
              (f θ (X i) - s) ^ 2) / (n : ℝ))) := by
        ext s; unfold qDualPotential; congr 4
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, add_comm]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [h_eq]
      have hd : HasDerivAt (fun s ↦ (f θ (X i) - s) ^ 2) (2 * (f θ (X i) - t) * (-1)) t := by
        have hlin : HasDerivAt (fun s ↦ f θ (X i) - s) (-1) t :=
          ((hasDerivAt_const t (f θ (X i))).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
        have hsq : HasDerivAt (fun s ↦ (f θ (X i) - s) * (f θ (X i) - s))
            ((-1) * (f θ (X i) - t) + (f θ (X i) - t) * (-1)) t := hlin.mul hlin
        refine (hsq.congr_of_eventuallyEq (.of_forall fun s ↦ by ring)).congr_deriv (by ring)
      have hd1 := ((hasDerivAt_const t
        (∑ j ∈ Finset.univ.erase i, (f θ (X j) - vStar j) ^ 2)).add hd).div_const (n : ℝ)
      have hd2 := ((hasDerivAt_const t (empiricalRisk X Y (f θ))).sub
        (hd1.const_mul (1 - α))).const_mul (-β)
      refine hd2.congr_deriv ?_
      ring
    simpa [F, F', mul_comm] using h_pot.exp
  let C_dom : ℝ := Real.exp (β * cα *
    ((∑ j : Fin n, ((|vStar j| + 1) + |Y j|) ^ 2) / (n : ℝ)))
  let bound : Θ → ℝ := fun θ ↦
    (2 * β * (1 - α) / (n : ℝ)) * ((|vStar i| + 1) + |f θ (X i)|) *
      (C_dom * Real.exp (-(β * (α / 2)) * empiricalRisk X Y (f θ)))
  have h_bound_int : Integrable bound π := by
    have hR_meas : AEMeasurable (fun θ ↦ empiricalRisk X Y (f θ)) π :=
      (measurable_empiricalRisk Y hf).aemeasurable
    have h0 := integrable_exp_neg_mul_of_nonneg (π := π) (show 0 ≤ β * (α / 2) by positivity)
      hR_meas fun _ ↦ empiricalRisk_nonneg X Y _
    have h1 := integrable_mul_exp_neg_of_nonneg (π := π) (show 0 < β * (α / 2) by positivity)
      hR_meas fun _ ↦ empiricalRisk_nonneg X Y _
    have hm_b : Measurable bound :=
      ((measurable_const.mul (measurable_const.add (continuous_abs.measurable.comp (hf i)))).mul
        (measurable_const.mul (((measurable_empiricalRisk Y hf).const_mul
          (-(β * (α / 2)))).exp)))
    refine (((h0.const_mul ((|vStar i| + 1) + |Y i| + 1)).add (h1.const_mul (n : ℝ))).const_mul
      ((2 * β * (1 - α) / (n : ℝ)) * C_dom)).mono' hm_b.aestronglyMeasurable
      (.of_forall fun θ ↦ ?_)
    have hf_le : |f θ (X i)| ≤ |Y i| + 1 + (n : ℝ) * empiricalRisk X Y (f θ) := by
      have hsq : (f θ (X i) - Y i) ^ 2 ≤ (n : ℝ) * empiricalRisk X Y (f θ) := by
        rw [empiricalRisk_def, mul_div_cancel₀ _ hn_pos.ne']
        exact Finset.single_le_sum (f := fun j ↦ (f θ (X j) - Y j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have habs : |f θ (X i) - Y i| ≤ 1 + (f θ (X i) - Y i) ^ 2 := by
        nlinarith [sq_nonneg (|f θ (X i) - Y i| - 1), sq_abs (f θ (X i) - Y i)]
      have htri := abs_sub_le (f θ (X i)) (Y i) 0
      simp only [sub_zero] at htri; linarith
    dsimp only [bound, Pi.add_apply]
    have h_pos_f : 0 ≤ (2 * β * (1 - α) / (n : ℝ)) * C_dom := by positivity
    have hexp_pos : 0 ≤ Real.exp (-(β * (α / 2)) * empiricalRisk X Y (f θ)) := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hf_le (mul_nonneg h_pos_f hexp_pos)]
  have h_deriv_le : ∀ θ, ∀ t ∈ Metric.ball (vStar i) 1, ‖F' t θ‖ ≤ bound θ := by
    intro θ t ht
    have ht_lt : |t - vStar i| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have h_sum_le : ∑ j : Fin n, (Function.update vStar i t j - Y j) ^ 2 ≤
        ∑ j : Fin n, ((|vStar j| + 1) + |Y j|) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]
          have h1 : |t - Y j| ≤ (|vStar j| + 1) + |Y j| := by
            have := abs_sub_le t (vStar j) (Y j)
            have := abs_sub_le (vStar j) 0 (Y j)
            simp only [sub_zero, zero_sub, abs_neg] at *; linarith
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        · rw [Function.update_of_ne hji]
          have h1 : |vStar j - Y j| ≤ (|vStar j| + 1) + |Y j| := by
            have := abs_sub_le (vStar j) 0 (Y j)
            simp only [sub_zero, zero_sub, abs_neg] at this; linarith
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hF_le : F t θ ≤ C_dom * Real.exp (-(β * (α / 2)) * empiricalRisk X Y (f θ)) := by
      dsimp only [F, C_dom]; rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ((qDualPotential_le_neg_alpha hα0 hβ.le X Y f _ θ).trans ?_)
      have hdiv := div_le_div_of_nonneg_right h_sum_le (Nat.cast_nonneg n)
      nlinarith [mul_le_mul_of_nonneg_left hdiv (mul_nonneg hβ.le hcα_pos.le)]
    have h_tf : |t - f θ (X i)| ≤ (|vStar i| + 1) + |f θ (X i)| := by
      have := abs_sub_le t (vStar i) (f θ (X i))
      have := abs_sub_le (vStar i) 0 (f θ (X i))
      simp only [sub_zero, zero_sub, abs_neg] at *; linarith
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (by positivity) hn_pos.le),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h_tf (by positivity)) hF_le
      (Real.exp_pos _).le (by positivity)
  have hF_meas : ∀ t, AEStronglyMeasurable (F t) π :=
    fun t ↦ (integrable_exp_qDualPotential hα0 hβ.le Y hf _).1
  have hF'_meas : AEStronglyMeasurable (F' (vStar i)) π :=
    (((measurable_const.sub (hf i)).const_mul _).aestronglyMeasurable).mul (hF_meas _)
  obtain ⟨hF'_int, hg_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (vStar i) zero_lt_one) (.of_forall hF_meas)
    (integrable_exp_qDualPotential hα0 hβ.le Y hf _) hF'_meas
    (.of_forall h_deriv_le) h_bound_int (.of_forall hF_deriv)
  have h_phi_deriv : HasDerivAt (fun t ↦ qDualObjective α β π X Y f (Function.update vStar i t))
      (-(1 / β) * ((∫ θ, F' (vStar i) θ ∂π) / g (vStar i))) (vStar i) :=
    (hg_deriv.log (hg_pos (vStar i)).ne').const_mul (-(1 / β))
  have h_max : IsLocalMax (fun t ↦ qDualObjective α β π X Y f (Function.update vStar i t))
      (vStar i) := Filter.Eventually.of_forall fun t ↦ by
    simpa [Function.update_eq_self] using hvStar (Function.update vStar i t)
  have h_zero := h_max.hasDerivAt_eq_zero h_phi_deriv
  have h_coef_ne : 2 * β * (1 - α) / (n : ℝ) ≠ 0 := div_ne_zero (by nlinarith) hn_pos.ne'
  have h_int_zero : ∫ θ, F' (vStar i) θ ∂π = 0 :=
    (div_eq_zero_iff.mp ((mul_eq_zero.mp h_zero).resolve_left
      (by linarith [show 0 < 1 / β by positivity]))).resolve_right (hg_pos (vStar i)).ne'
  have h_sub_zero : ∫ θ, (vStar i - f θ (X i)) * F (vStar i) θ ∂π = 0 := by
    have hp : ∫ θ, F' (vStar i) θ ∂π =
        (2 * β * (1 - α) / (n : ℝ)) * ∫ θ, (vStar i - f θ (X i)) * F (vStar i) θ ∂π := by
      simp_rw [F', mul_assoc, integral_const_mul]
    exact (mul_eq_zero.mp (hp ▸ h_int_zero)).resolve_left h_coef_ne
  have h_upd : Function.update vStar i (vStar i) = vStar := Function.update_eq_self i vStar
  set Z := ∫ θ, Real.exp (qDualPotential α β X Y f vStar θ) ∂π
  have hZ_eq : g (vStar i) = Z := by simp [g, Z]
  have h_tilt_f : mixturePredictor f (π.tilted (qDualPotential α β X Y f vStar)) (X i) =
      (∫ θ, f θ (X i) * F (vStar i) θ ∂π) / Z := by
    rw [mixturePredictor_apply, integral_tilted]
    simp_rw [F, h_upd, smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _) (f _ _),
      integral_div, Z]
  have hF_int : Integrable (F (vStar i)) π := by
    simpa [F, h_upd] using integrable_exp_qDualPotential hα0 hβ.le Y hf vStar
  have hfF_int : Integrable (fun θ ↦ f θ (X i) * F (vStar i) θ) π := by
    have h_term : Integrable (fun θ ↦ (vStar i - f θ (X i)) * F (vStar i) θ) π := by
      have hi := hF'_int.const_mul ((2 * β * (1 - α) / (n : ℝ))⁻¹)
      refine hi.congr (.of_forall fun θ ↦ ?_)
      dsimp only [F']; field_simp [hn_pos.ne', hβ.ne', h1α.ne']
    exact ((hF_int.const_mul (vStar i)).sub h_term).congr (.of_forall fun θ ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have h_expand : ∫ θ, (vStar i - f θ (X i)) * F (vStar i) θ ∂π =
      vStar i * Z - ∫ θ, f θ (X i) * F (vStar i) θ ∂π := by
    rw [show (fun θ ↦ (vStar i - f θ (X i)) * F (vStar i) θ) =
        fun θ ↦ vStar i * F (vStar i) θ - f θ (X i) * F (vStar i) θ by ext θ; ring,
      integral_sub (hF_int.const_mul (vStar i)) hfF_int, integral_const_mul]
    simp [F, Z]
  rw [h_expand] at h_sub_zero
  rw [h_tilt_f, eq_div_iff (by simpa [hZ_eq] using (hg_pos (vStar i)).ne')]; linarith

/-- Internal Fenchel–Gibbs dual optimal prediction vector on $X_1, \dots, X_n$ defining
`qAggPosteriorAlpha` when $0 < \alpha < 1$. -/
@[no_expose] noncomputable def qAggDualVecBody {n : ℕ} (α β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) : Fin n → ℝ := by
  classical
  exact if h : 0 < α ∧ α < 1 ∧ 0 < β ∧ IsProbabilityMeasure π ∧
      (∀ i, Measurable (fun θ ↦ f θ (X i))) then
    @Exists.choose _ _ (@exists_maximizer_qDualObjective Θ 𝒳 _ n α β h.1 h.2.1 h.2.2.1 π
      h.2.2.2.1 X Y f h.2.2.2.2)
  else 0

/-- The **$\alpha$-parameterized $Q$-aggregation posterior** minimizing `qAggObjectiveAlpha` over
all probability measures on $\Theta$ for $0 < \alpha \le 1$ and $\beta > 0$ (reducing to
`expWeightsPosterior` at $\alpha = 1$). -/
noncomputable def qAggPosteriorAlpha {n : ℕ} (α β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) : Measure Θ := by
  classical
  exact if α = 1 then expWeightsPosterior β π X Y f
  else π.tilted (qDualPotential α β X Y f (qAggDualVecBody α β π X Y f))

@[simp, grind =]
theorem qAggPosteriorAlpha_one {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) :
    qAggPosteriorAlpha 1 β π X Y f = expWeightsPosterior β π X Y f := by
  simp [qAggPosteriorAlpha]

/-- The **$\alpha$-parameterized $Q$-aggregation estimator**
$\hat{f}_{Q,\alpha} = f_{\hat{\rho}_{Q,\alpha}}$. -/
noncomputable def qAggEstimatorAlpha {n : ℕ} (α β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  mixturePredictor f (qAggPosteriorAlpha α β π X Y f) x

/-- Defining formula for `qAggEstimatorAlpha`. -/
theorem qAggEstimatorAlpha_def {n : ℕ} (α β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) :
    qAggEstimatorAlpha α β π X Y f = mixturePredictor f (qAggPosteriorAlpha α β π X Y f) := rfl

@[simp, grind =]
theorem qAggEstimatorAlpha_apply {n : ℕ} (α β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    qAggEstimatorAlpha α β π X Y f x = ∫ θ, f θ x ∂(qAggPosteriorAlpha α β π X Y f) := rfl

/-- The standard **$Q$-aggregation posterior** ($\alpha = 1/2$). -/
noncomputable def qAggPosterior {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) : Measure Θ :=
  qAggPosteriorAlpha (1 / 2) β π X Y f

/-- Defining formula for `qAggPosterior`. -/
theorem qAggPosterior_def {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) :
    qAggPosterior β π X Y f = qAggPosteriorAlpha (1 / 2) β π X Y f := rfl

/-- The standard **$Q$-aggregation estimator** $\hat{f}_Q = f_{\hat{\rho}_Q}$ ($\alpha = 1/2$). -/
noncomputable def qAggEstimator {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  mixturePredictor f (qAggPosterior β π X Y f) x

/-- Defining formula for `qAggEstimator`. -/
theorem qAggEstimator_def {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) :
    qAggEstimator β π X Y f = mixturePredictor f (qAggPosterior β π X Y f) := rfl

@[simp, grind =]
theorem qAggEstimator_apply {n : ℕ} (β : ℝ) (π : Measure Θ) (X : Fin n → 𝒳)
    (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    qAggEstimator β π X Y f x = ∫ θ, f θ x ∂(qAggPosterior β π X Y f) := rfl

private lemma qAggDualVec_spec {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (π : Measure Θ) [hπ : IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    (∀ w : Fin n → ℝ, qDualObjective α β π X Y f w ≤
      qDualObjective α β π X Y f (qAggDualVecBody α β π X Y f)) ∧
      ∀ i : Fin n, qAggDualVecBody α β π X Y f i =
        mixturePredictor f (qAggPosteriorAlpha α β π X Y f) (X i) := by
  classical
  have hcond : 0 < α ∧ α < 1 ∧ 0 < β ∧ IsProbabilityMeasure π ∧
      (∀ i, Measurable (fun θ ↦ f θ (X i))) := ⟨hα0, hα1, hβ, hπ, hf⟩
  have hv_eq : qAggDualVecBody α β π X Y f =
      (exists_maximizer_qDualObjective hα0 hα1 hβ π Y hf).choose := by
    rw [qAggDualVecBody]; exact dite_eq_left hcond
  have hpost_eq : qAggPosteriorAlpha α β π X Y f =
      π.tilted (qDualPotential α β X Y f (qAggDualVecBody α β π X Y f)) := by
    simp [qAggPosteriorAlpha, hα1.ne]
  rw [hpost_eq, hv_eq]
  exact (exists_maximizer_qDualObjective hα0 hα1 hβ π Y hf).choose_spec

/-- Self-consistent exponential-family identity for `qAggPosteriorAlpha`. -/
theorem qAggPosteriorAlpha_eq_tilted {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (π : Measure Θ) [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    qAggPosteriorAlpha α β π X Y f =
      π.tilted (fun θ ↦ -β * (empiricalRisk X Y (f θ) - (1 - α) *
        empiricalNormSq X (fun x ↦ f θ x - qAggEstimatorAlpha α β π X Y f x))) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · simp [expWeightsPosterior_def]
  · have hfp := (qAggDualVec_spec hα0 hlt hβ π Y hf).2
    have hpost : qAggPosteriorAlpha α β π X Y f =
        π.tilted (qDualPotential α β X Y f (qAggDualVecBody α β π X Y f)) := by
      classical simp [qAggPosteriorAlpha, hlt.ne]
    rw [hpost]; congr 1; ext θ
    simp_rw [qDualPotential_def, empiricalNormSq_def, qAggEstimatorAlpha, hfp]

/-- `qAggPosteriorAlpha` is a probability measure for $0 < \alpha \le 1$ and $\beta > 0$. -/
theorem isProbabilityMeasure_qAggPosteriorAlpha {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (π : Measure Θ) [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    IsProbabilityMeasure (qAggPosteriorAlpha α β π X Y f) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · simp only [qAggPosteriorAlpha_one]
    exact isProbabilityMeasure_expWeightsPosterior hβ.le Y hf
  · have hpost : qAggPosteriorAlpha α β π X Y f =
        π.tilted (qDualPotential α β X Y f (qAggDualVecBody α β π X Y f)) := by
      classical simp [qAggPosteriorAlpha, hlt.ne]
    rw [hpost]
    exact isProbabilityMeasure_tilted (integrable_exp_qDualPotential hα0 hβ.le Y hf _)

/-- `qAggPosterior` is a probability measure for $\beta > 0$. -/
theorem isProbabilityMeasure_qAggPosterior {n : ℕ} {β : ℝ} (hβ : 0 < β) (π : Measure Θ)
    [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    IsProbabilityMeasure (qAggPosterior β π X Y f) :=
  isProbabilityMeasure_qAggPosteriorAlpha (by norm_num) (by norm_num) hβ π Y hf

/-- Coordinatewise $L^2$ integrability of predictions under `qAggPosteriorAlpha`. -/
theorem memLp_two_qAggPosteriorAlpha {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (π : Measure Θ) [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) (i : Fin n) :
    MemLp (fun θ ↦ f θ (X i)) 2 (qAggPosteriorAlpha α β π X Y f) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · simp only [qAggPosteriorAlpha_one, expWeightsPosterior_def]
    have : IsProbabilityMeasure (π.tilted (fun θ ↦ -β * empiricalRisk X Y (f θ))) :=
      isProbabilityMeasure_tilted (integrable_exp_neg_mul_of_nonneg hβ.le
        (measurable_empiricalRisk Y hf).aemeasurable fun _ ↦ empiricalRisk_nonneg X Y _)
    exact memLp_two_of_integrable_empiricalRisk
      (integrable_tilted_neg_mul_of_nonneg hβ (measurable_empiricalRisk Y hf).aemeasurable
        fun _ ↦ empiricalRisk_nonneg X Y _)
      (fun j ↦ (hf j).aestronglyMeasurable) i
  · have hpost : qAggPosteriorAlpha α β π X Y f =
        π.tilted (qDualPotential α β X Y f (qAggDualVecBody α β π X Y f)) := by
      classical simp [qAggPosteriorAlpha, hlt.ne]
    rw [hpost]
    exact memLp_two_tilted_qDualPotential hα0 hβ π Y hf _ i

/-- Coordinatewise $L^2$ integrability under `qAggPosterior`. -/
theorem memLp_two_qAggPosterior {n : ℕ} {β : ℝ} (hβ : 0 < β) (π : Measure Θ)
    [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) (i : Fin n) :
    MemLp (fun θ ↦ f θ (X i)) 2 (qAggPosterior β π X Y f) :=
  memLp_two_qAggPosteriorAlpha (by norm_num) (by norm_num) hβ π Y hf i

/-- Finiteness of $D_{\mathrm{KL}}(\hat{\rho}_{Q,\alpha} \Vert \pi)$ for $0 < \alpha \le 1$ and
$\beta > 0$. -/
theorem klDiv_qAggPosteriorAlpha_ne_top {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (π : Measure Θ) [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    klDiv (qAggPosteriorAlpha α β π X Y f) π ≠ ⊤ := by
  let E : Θ → ℝ := fun θ ↦ empiricalRisk X Y (f θ) - (1 - α) *
    empiricalNormSq X (fun x ↦ f θ x - qAggEstimatorAlpha α β π X Y f x)
  have h_eq := qAggPosteriorAlpha_eq_tilted hα0 hα1 hβ π Y hf
  have hZ : Integrable (fun θ ↦ Real.exp (-(β * E θ))) π := by
    simpa [E, neg_mul, empiricalNormSq_def, qDualPotential_def] using
      integrable_exp_qDualPotential hα0 hβ.le Y hf (fun i ↦ qAggEstimatorAlpha α β π X Y f (X i))
  have hf_hat := memLp_two_qAggPosteriorAlpha hα0 hα1 hβ π Y hf
  have : IsProbabilityMeasure (qAggPosteriorAlpha α β π X Y f) :=
    isProbabilityMeasure_qAggPosteriorAlpha hα0 hα1 hβ π Y hf
  have hE_int : Integrable E (qAggPosteriorAlpha α β π X Y f) :=
    (integrable_empiricalRisk_of_memLp_two Y hf_hat).sub
      (((integrable_finsetSum Finset.univ fun i _ ↦
        ((hf_hat i).sub (memLp_const _)).integrable_sq).div_const (n : ℝ)).const_mul (1 - α))
  rw [h_eq, tilted_neg_mul_eq_gibbsMeasure]
  exact klDiv_gibbsMeasure_self_ne_top hZ (by rwa [← tilted_neg_mul_eq_gibbsMeasure, ← h_eq])

/-- Finiteness of $D_{\mathrm{KL}}(\hat{\rho}_Q \Vert \pi)$ for $\beta > 0$. -/
theorem klDiv_qAggPosterior_ne_top {n : ℕ} {β : ℝ} (hβ : 0 < β) (π : Measure Θ)
    [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    klDiv (qAggPosterior β π X Y f) π ≠ ⊤ :=
  klDiv_qAggPosteriorAlpha_ne_top (by norm_num) (by norm_num) hβ π Y hf

/-- **Exact Bregman–KL gap identity for $\alpha$-parameterized $Q$-aggregation**:
$\mathcal{J}_\alpha(\gamma) - \mathcal{J}_\alpha(\hat{\rho}_{Q,\alpha}) =
\frac{1}{\beta} D_{\mathrm{KL}}(\gamma \Vert \hat{\rho}_{Q,\alpha}) +
(1 - \alpha)\lVert f_\gamma - f_{\hat{\rho}_{Q,\alpha}} \rVert_n^2$. -/
theorem qAggFunctionalAlpha_sub_qAggPosteriorAlpha {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {X : Fin n → 𝒳} (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hfγ : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 γ) (hkl : klDiv γ π ≠ ⊤) :
    qAggObjectiveAlpha α β π X Y f γ -
        qAggObjectiveAlpha α β π X Y f (qAggPosteriorAlpha α β π X Y f) =
      (1 / β) * (klDiv γ (qAggPosteriorAlpha α β π X Y f)).toReal +
        (1 - α) * empiricalNormSq X
          (fun x ↦ mixturePredictor f γ x - qAggEstimatorAlpha α β π X Y f x) := by
  let vHat : Fin n → ℝ := fun i ↦ qAggEstimatorAlpha α β π X Y f (X i)
  have h_tilt : qAggPosteriorAlpha α β π X Y f =
      π.tilted (qDualPotential α β X Y f vHat) := by
    rw [qAggPosteriorAlpha_eq_tilted hα0 hα1 hβ π Y hf]
    rfl
  have : IsProbabilityMeasure (qAggPosteriorAlpha α β π X Y f) :=
    isProbabilityMeasure_qAggPosteriorAlpha hα0 hα1 hβ π Y hf
  have h_gap_γ := qDualObjective_gap hα0 hβ π γ Y hf hfγ hkl vHat
  have h_gap_hat := qDualObjective_gap hα0 hβ π (qAggPosteriorAlpha α β π X Y f) Y hf
    (memLp_two_qAggPosteriorAlpha hα0 hα1 hβ π Y hf)
    (klDiv_qAggPosteriorAlpha_ne_top hα0 hα1 hβ π Y hf) vHat
  rw [← h_tilt] at h_gap_γ h_gap_hat
  have h_zero_sq : (∑ i : Fin n,
      (mixturePredictor f (qAggPosteriorAlpha α β π X Y f) (X i) - vHat i) ^ 2) / (n : ℝ) = 0 := by
    simp [vHat, qAggEstimatorAlpha]
  rw [h_zero_sq, mul_zero, sub_zero, klDiv_self, ENNReal.toReal_zero, mul_zero] at h_gap_hat
  simp only [empiricalNormSq_def, qAggEstimatorAlpha]
  have h_d_eq : (∑ i : Fin n,
      (mixturePredictor f γ (X i) - vHat i) ^ 2) / (n : ℝ) =
      (∑ i : Fin n,
        (mixturePredictor f γ (X i) -
          mixturePredictor f (qAggPosteriorAlpha α β π X Y f) (X i)) ^ 2) / (n : ℝ) := rfl
  rw [h_d_eq] at h_gap_γ
  linarith

/-- **Global optimality of `qAggPosteriorAlpha`**:
$\mathcal{J}_\alpha(\hat{\rho}_{Q,\alpha}) \le \mathcal{J}_\alpha(\gamma)$ with the exact KL
and quadratic gap from `qAggFunctionalAlpha_sub_qAggPosteriorAlpha` (and upper-bounded against the
tilted prior at $v_\gamma = f_\gamma(X)$). -/
theorem qAggObjectiveAlpha_qAggPosteriorAlpha_le {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {X : Fin n → 𝒳} (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hfγ : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 γ) (hkl : klDiv γ π ≠ ⊤) :
    qAggObjectiveAlpha α β π X Y f (qAggPosteriorAlpha α β π X Y f) ≤
        qAggObjectiveAlpha α β π X Y f γ ∧
      qAggObjectiveAlpha α β π X Y f γ -
          qAggObjectiveAlpha α β π X Y f (qAggPosteriorAlpha α β π X Y f) ≤
        (1 / β) * (klDiv γ
          (π.tilted (qDualPotential α β X Y f (fun i ↦ mixturePredictor f γ (X i))))).toReal := by
  have hgap := qAggFunctionalAlpha_sub_qAggPosteriorAlpha hα0 hα1 hβ Y hf hfγ hkl
  have hkl_hat : 0 ≤ (1 / β) * (klDiv γ (qAggPosteriorAlpha α β π X Y f)).toReal := by positivity
  have hD : 0 ≤ (1 - α) * empiricalNormSq X
      (fun x ↦ mixturePredictor f γ x - qAggEstimatorAlpha α β π X Y f x) :=
    mul_nonneg (sub_nonneg.mpr hα1) (empiricalNormSq_nonneg _ _)
  refine ⟨by linarith, ?_⟩
  rcases hα1.eq_or_lt with rfl | hlt
  · have h_eq : qDualPotential 1 β X Y f (fun i ↦ mixturePredictor f γ (X i)) =
        fun θ ↦ -β * empiricalRisk X Y (f θ) := by ext θ; simp [qDualPotential_def]
    rw [sub_self, zero_mul, add_zero] at hgap
    rw [h_eq, ← expWeightsPosterior_def, ← qAggPosteriorAlpha_one]
    exact hgap.le
  · have h_spec := qAggDualVec_spec hα0 hlt hβ π Y hf
    have h_max := h_spec.1 (fun i ↦ mixturePredictor f γ (X i))
    have h_gap_γ := qDualObjective_gap hα0 hβ π γ Y hf hfγ hkl
      (fun i ↦ mixturePredictor f γ (X i))
    simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, zero_div, mul_zero,
      sub_zero] at h_gap_γ
    have : IsProbabilityMeasure (qAggPosteriorAlpha α β π X Y f) :=
      isProbabilityMeasure_qAggPosteriorAlpha hα0 hα1 hβ π Y hf
    have h_post_eq : qAggPosteriorAlpha α β π X Y f =
        π.tilted (qDualPotential α β X Y f (qAggDualVecBody α β π X Y f)) := by
      classical simp [qAggPosteriorAlpha, hlt.ne]
    have h_gap_hat := qDualObjective_gap hα0 hβ π (qAggPosteriorAlpha α β π X Y f) Y hf
      (memLp_two_qAggPosteriorAlpha hα0 hα1 hβ π Y hf)
      (klDiv_qAggPosteriorAlpha_ne_top hα0 hα1 hβ π Y hf) (qAggDualVecBody α β π X Y f)
    have h_zero : (∑ i : Fin n,
        (mixturePredictor f (qAggPosteriorAlpha α β π X Y f) (X i) -
          qAggDualVecBody α β π X Y f i) ^ 2) / (n : ℝ) = 0 := by
      simp [h_spec.2]
    rw [h_zero, mul_zero, sub_zero, ← h_post_eq, klDiv_self, ENNReal.toReal_zero, mul_zero]
      at h_gap_hat
    linarith

/-- **`IsLeast` variational characterization of `qAggPosteriorAlpha`**. -/
theorem isLeast_qAggObjectiveAlpha {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    {π : Measure Θ} [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    IsLeast (qAggObjectiveAlpha α β π X Y f ''
      {γ : Measure Θ | IsProbabilityMeasure γ ∧
        Integrable (fun θ ↦ empiricalRisk X Y (f θ)) γ ∧ klDiv γ π ≠ ⊤})
      (qAggObjectiveAlpha α β π X Y f (qAggPosteriorAlpha α β π X Y f)) := by
  have hprob := isProbabilityMeasure_qAggPosteriorAlpha hα0 hα1 hβ π Y hf
  have hint : Integrable (fun θ ↦ empiricalRisk X Y (f θ)) (qAggPosteriorAlpha α β π X Y f) :=
    integrable_empiricalRisk_of_memLp_two Y (memLp_two_qAggPosteriorAlpha hα0 hα1 hβ π Y hf)
  refine ⟨⟨qAggPosteriorAlpha α β π X Y f,
    ⟨hprob, hint, klDiv_qAggPosteriorAlpha_ne_top hα0 hα1 hβ π Y hf⟩, rfl⟩, ?_⟩
  rintro _ ⟨γ, ⟨hγ, hRγ, hkl⟩, rfl⟩
  have : IsProbabilityMeasure γ := hγ
  have hfγ : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 γ :=
    fun i ↦ memLp_two_of_integrable_empiricalRisk hRγ (fun j ↦ (hf j).aestronglyMeasurable) i
  exact (qAggObjectiveAlpha_qAggPosteriorAlpha_le hα0 hα1 hβ Y hf hfγ hkl).1

/-- **`IsLeast` variational characterization of the standard $Q$-aggregation posterior**. -/
theorem isLeast_qAggObjective {n : ℕ} {β : ℝ} (hβ : 0 < β) {π : Measure Θ}
    [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    IsLeast (qAggObjective β π X Y f ''
      {γ : Measure Θ | IsProbabilityMeasure γ ∧
        Integrable (fun θ ↦ empiricalRisk X Y (f θ)) γ ∧ klDiv γ π ≠ ⊤})
      (qAggObjective β π X Y f (qAggPosterior β π X Y f)) :=
  isLeast_qAggObjectiveAlpha (by norm_num) (by norm_num) hβ Y hf

/-- **Strict uniqueness of `qAggPosteriorAlpha`**. -/
theorem eq_qAggPosteriorAlpha_iff_qAggObjectiveAlpha_le {n : ℕ} {α β : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ : 0 < β) {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {X : Fin n → 𝒳} (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hRγ : Integrable (fun θ ↦ empiricalRisk X Y (f θ)) γ) (hkl : klDiv γ π ≠ ⊤) :
    γ = qAggPosteriorAlpha α β π X Y f ↔
      qAggObjectiveAlpha α β π X Y f γ ≤
        qAggObjectiveAlpha α β π X Y f (qAggPosteriorAlpha α β π X Y f) := by
  refine ⟨fun h ↦ h ▸ le_rfl, fun hle ↦ ?_⟩
  by_contra hne
  set ρHat := qAggPosteriorAlpha α β π X Y f
  have hprob_hat : IsProbabilityMeasure ρHat :=
    isProbabilityMeasure_qAggPosteriorAlpha hα0 hα1 hβ π Y hf
  have hkl_hat : klDiv ρHat π ≠ ⊤ := klDiv_qAggPosteriorAlpha_ne_top hα0 hα1 hβ π Y hf
  have hf_hat := memLp_two_qAggPosteriorAlpha hα0 hα1 hβ π Y hf
  have hR_hat : Integrable (fun θ ↦ empiricalRisk X Y (f θ)) ρHat :=
    integrable_empiricalRisk_of_memLp_two Y hf_hat
  let c : ℝ≥0 := 1 / 2
  have hc_pos : 0 < c := by norm_num [c]
  have hcc : c + c = 1 := by ext; norm_num [c]
  let m : Measure Θ := c • γ + c • ρHat
  have hm_prob : IsProbabilityMeasure m := ⟨by
    simp only [m, add_apply, smul_apply, measure_univ]
    change (c : ℝ≥0∞) * 1 + (c : ℝ≥0∞) * 1 = 1
    rw [mul_one, ← ENNReal.coe_add, hcc, ENNReal.coe_one]⟩
  have hR_m : Integrable (fun θ ↦ empiricalRisk X Y (f θ)) m :=
    (hRγ.smul_measure ENNReal.coe_ne_top).add_measure (hR_hat.smul_measure ENNReal.coe_ne_top)
  have h_kl_strict : (klDiv m π).toReal <
      (1 / 2 : ℝ) * (klDiv γ π).toReal + (1 / 2 : ℝ) * (klDiv ρHat π).toReal := by
    simpa [m, c, NNReal.smul_def, smul_eq_mul] using
      (TauCeti.strictConvexOn_toReal_klDiv (α := Θ) (ρ := π)).2
        ⟨inferInstance, hkl⟩ ⟨inferInstance, hkl_hat⟩ hne hc_pos hc_pos hcc
  have hkl_m : klDiv m π ≠ ⊤ :=
    (TauCeti.convex_setOf_isFiniteMeasure_klDiv_ne_top (α := Θ) (ρ := π)
      ⟨inferInstance, hkl⟩ ⟨inferInstance, hkl_hat⟩ hc_pos.le hc_pos.le hcc).2
  have h_int_m : ∫ θ, empiricalRisk X Y (f θ) ∂m =
      (1 / 2 : ℝ) * (∫ θ, empiricalRisk X Y (f θ) ∂γ) +
        (1 / 2 : ℝ) * (∫ θ, empiricalRisk X Y (f θ) ∂ρHat) := by
    have h_add := integral_add_measure
      (hRγ.smul_measure (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top)
      (hR_hat.smul_measure (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top)
    rw [integral_smul_measure, integral_smul_measure] at h_add
    change ∫ θ, empiricalRisk X Y (f θ) ∂((c : ℝ≥0∞) • γ + (c : ℝ≥0∞) • ρHat) = _
    rw [h_add]
    simp [c, smul_eq_mul]
  have hfγ : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 γ :=
    fun i ↦ memLp_two_of_integrable_empiricalRisk hRγ (fun j ↦ (hf j).aestronglyMeasurable) i
  have h_mix_m (i : Fin n) : mixturePredictor f m (X i) =
      (1 / 2 : ℝ) * mixturePredictor f γ (X i) +
        (1 / 2 : ℝ) * mixturePredictor f ρHat (X i) := by
    simp only [mixturePredictor_apply]
    have h_add := integral_add_measure
      (((hfγ i).integrable one_le_two).smul_measure (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top)
      (((hf_hat i).integrable one_le_two).smul_measure (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top)
    rw [integral_smul_measure, integral_smul_measure] at h_add
    change ∫ θ, f θ (X i) ∂((c : ℝ≥0∞) • γ + (c : ℝ≥0∞) • ρHat) = _
    rw [h_add]
    simp only [ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, smul_eq_mul,
      c]
    rfl
  have h_risk_mix : empiricalRisk X Y (mixturePredictor f m) ≤
      (1 / 2 : ℝ) * empiricalRisk X Y (mixturePredictor f γ) +
        (1 / 2 : ℝ) * empiricalRisk X Y (mixturePredictor f ρHat) := by
    simp_rw [empiricalRisk_def, h_mix_m]
    have hsum : ∑ i : Fin n,
        ((1 / 2 : ℝ) * mixturePredictor f γ (X i) +
          (1 / 2 : ℝ) * mixturePredictor f ρHat (X i) - Y i) ^ 2 ≤
        ∑ i : Fin n, ((1 / 2 : ℝ) * (mixturePredictor f γ (X i) - Y i) ^ 2 +
          (1 / 2 : ℝ) * (mixturePredictor f ρHat (X i) - Y i) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        nlinarith [sq_nonneg (mixturePredictor f γ (X i) - mixturePredictor f ρHat (X i))]
    exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg n)).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring)
  have h_obj_lt : qAggObjectiveAlpha α β π X Y f m < qAggObjectiveAlpha α β π X Y f ρHat := by
    have h1 := mul_le_mul_of_nonneg_left h_risk_mix (sub_nonneg.mpr hα1)
    have h2 : (1 / β) * (klDiv m π).toReal <
        (1 / β) * ((1 / 2 : ℝ) * (klDiv γ π).toReal + (1 / 2 : ℝ) * (klDiv ρHat π).toReal) :=
      mul_lt_mul_of_pos_left h_kl_strict (by positivity)
    rw [qAggObjectiveAlpha_def, h_int_m]
    simp only [qAggObjectiveAlpha_def] at hle ⊢; linarith
  exact h_obj_lt.not_ge
    ((isLeast_qAggObjectiveAlpha hα0 hα1 hβ Y hf).2 ⟨m, ⟨hm_prob, hR_m, hkl_m⟩, rfl⟩)

/-- **Strict uniqueness of `qAggPosterior`** ($\alpha = 1/2$). -/
theorem eq_qAggPosterior_iff_qAggObjective_le {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {X : Fin n → 𝒳} (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hRγ : Integrable (fun θ ↦ empiricalRisk X Y (f θ)) γ) (hkl : klDiv γ π ≠ ⊤) :
    γ = qAggPosterior β π X Y f ↔
      qAggObjective β π X Y f γ ≤ qAggObjective β π X Y f (qAggPosterior β π X Y f) :=
  eq_qAggPosteriorAlpha_iff_qAggObjectiveAlpha_le (by norm_num) (by norm_num) hβ Y hf hRγ hkl

/-- **Negative-curvature empirical-risk inequality for $\alpha$-parameterized $Q$-aggregation**:
$R_n(\hat{f}_{Q,\alpha}) - R_n(f_\gamma) \le -(1 - \alpha) \lVert \hat{f}_{Q,\alpha} - f_\gamma
\rVert_n^2 + \alpha (V_n(\gamma) - V_n(\hat{\rho}_{Q,\alpha})) +
\frac{1}{\beta}(D_{\mathrm{KL}}(\gamma \Vert \pi) - D_{\mathrm{KL}}(\hat{\rho}_{Q,\alpha} \Vert
\pi))$. -/
theorem empiricalRisk_qAggPosteriorAlpha_sub_le {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {X : Fin n → 𝒳} (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hfγ : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 γ) (hkl : klDiv γ π ≠ ⊤) :
    empiricalRisk X Y (qAggEstimatorAlpha α β π X Y f) -
        empiricalRisk X Y (mixturePredictor f γ) ≤
      -(1 - α) * empiricalNormSq X (fun x ↦ qAggEstimatorAlpha α β π X Y f x -
          mixturePredictor f γ x) +
        α * (empiricalVariance X f γ - empiricalVariance X f (qAggPosteriorAlpha α β π X Y f)) +
        (1 / β) * ((klDiv γ π).toReal -
          (klDiv (qAggPosteriorAlpha α β π X Y f) π).toReal) := by
  set ρHat := qAggPosteriorAlpha α β π X Y f
  have : IsProbabilityMeasure ρHat := isProbabilityMeasure_qAggPosteriorAlpha hα0 hα1 hβ π Y hf
  have h_gap := qAggFunctionalAlpha_sub_qAggPosteriorAlpha hα0 hα1 hβ Y hf hfγ hkl
  have h_var_hat := empiricalVariance_eq_sub X Y f ρHat
    (memLp_two_qAggPosteriorAlpha hα0 hα1 hβ π Y hf)
  have h_var_γ := empiricalVariance_eq_sub X Y f γ hfγ
  have h_symm := empiricalNormSq_sub_comm X (mixturePredictor f γ)
    (qAggEstimatorAlpha α β π X Y f)
  have h_kl_nonneg : 0 ≤ (1 / β) * (klDiv γ ρHat).toReal := by positivity
  set R_hat := empiricalRisk X Y (qAggEstimatorAlpha α β π X Y f)
  set R_γ := empiricalRisk X Y (mixturePredictor f γ)
  set IR_hat := ∫ θ, empiricalRisk X Y (f θ) ∂ρHat
  set IR_γ := ∫ θ, empiricalRisk X Y (f θ) ∂γ
  set V_hat := empiricalVariance X f ρHat
  set V_γ := empiricalVariance X f γ
  set D := empiricalNormSq X (fun x ↦ qAggEstimatorAlpha α β π X Y f x - mixturePredictor f γ x)
  set K_γ := (klDiv γ π).toReal
  set K_hat := (klDiv ρHat π).toReal
  set K_rel := (klDiv γ ρHat).toReal
  change (1 - α) * R_γ + α * IR_γ + (1 / β) * K_γ -
      ((1 - α) * R_hat + α * IR_hat + (1 / β) * K_hat) =
    (1 / β) * K_rel + (1 - α) * empiricalNormSq X
      (fun x ↦ mixturePredictor f γ x - qAggEstimatorAlpha α β π X Y f x) at h_gap
  change IR_hat - R_hat = V_hat at h_var_hat
  change IR_γ - R_γ = V_γ at h_var_γ
  change empiricalNormSq X
    (fun x ↦ mixturePredictor f γ x - qAggEstimatorAlpha α β π X Y f x) = D at h_symm
  rw [h_symm] at h_gap
  have hIR_γ : IR_γ = V_γ + R_γ := by linarith
  have hIR_hat : IR_hat = V_hat + R_hat := by linarith
  rw [hIR_γ, hIR_hat] at h_gap
  have h_rearr : R_hat - R_γ =
      -(1 - α) * D + α * (V_γ - V_hat) +
        (1 / β) * (K_γ - K_hat) - (1 / β) * K_rel := by linarith
  linarith

/-- **Negative-curvature empirical-risk inequality for $Q$-aggregation** ($\alpha = 1/2$):
$R_n(\hat{f}_Q) - R_n(f_\gamma) - \frac{1}{\beta}D_{\mathrm{KL}}(\gamma \Vert \pi) +
\frac{1}{\beta}D_{\mathrm{KL}}(\hat{\rho}_Q \Vert \pi) \le -\frac{1}{2}\int_\Theta
\lVert f_\theta - f_\gamma \rVert_n^2\,d\hat{\rho}_Q + \frac{1}{2} V_n(\gamma)$. -/
theorem empiricalRisk_qAggPosterior_sub_le {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {π γ : Measure Θ} [IsProbabilityMeasure π] [IsProbabilityMeasure γ]
    {X : Fin n → 𝒳} (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hfγ : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 γ) (hkl : klDiv γ π ≠ ⊤) :
    empiricalRisk X Y (qAggEstimator β π X Y f) - empiricalRisk X Y (mixturePredictor f γ) -
        (1 / β) * (klDiv γ π).toReal + (1 / β) * (klDiv (qAggPosterior β π X Y f) π).toReal ≤
      -(1 / 2) * ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x)
          ∂(qAggPosterior β π X Y f) +
        (1 / 2) * empiricalVariance X f γ := by
  have h := empiricalRisk_qAggPosteriorAlpha_sub_le (α := 1 / 2) (by norm_num) (by norm_num)
    hβ Y hf hfγ hkl
  have : IsProbabilityMeasure (qAggPosterior β π X Y f) :=
    isProbabilityMeasure_qAggPosterior hβ π Y hf
  have h_bv := empiricalVariance_add_empiricalNormSq_mixturePredictor_eq X f
    (qAggPosterior β π X Y f) (memLp_two_qAggPosterior hβ π Y hf) γ
  change empiricalVariance X f (qAggPosterior β π X Y f) +
      empiricalNormSq X (fun x ↦ qAggEstimator β π X Y f x - mixturePredictor f γ x) =
    ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x)
      ∂(qAggPosterior β π X Y f) at h_bv
  have h_eq :
      (-(1 - (1 / 2 : ℝ)) * empiricalNormSq X
          (fun x ↦ qAggEstimatorAlpha (1 / 2) β π X Y f x - mixturePredictor f γ x) +
        (1 / 2 : ℝ) * (empiricalVariance X f γ -
          empiricalVariance X f (qAggPosteriorAlpha (1 / 2) β π X Y f)) +
        (1 / β) * ((klDiv γ π).toReal -
          (klDiv (qAggPosteriorAlpha (1 / 2) β π X Y f) π).toReal)) =
      -(1 / 2 : ℝ) * (empiricalVariance X f (qAggPosterior β π X Y f) +
          empiricalNormSq X (fun x ↦ qAggEstimator β π X Y f x - mixturePredictor f γ x)) +
        (1 / 2 : ℝ) * empiricalVariance X f γ +
        (1 / β) * ((klDiv γ π).toReal - (klDiv (qAggPosterior β π X Y f) π).toReal) := by
    rw [← qAggPosterior_def, qAggEstimatorAlpha_def, ← qAggPosterior_def, ← qAggEstimator_def]
    ring
  have h2 : empiricalRisk X Y (qAggEstimator β π X Y f) - empiricalRisk X Y (mixturePredictor f γ) ≤
      -(1 / 2 : ℝ) * (empiricalVariance X f (qAggPosterior β π X Y f) +
          empiricalNormSq X (fun x ↦ qAggEstimator β π X Y f x - mixturePredictor f γ x)) +
        (1 / 2 : ℝ) * empiricalVariance X f γ +
        (1 / β) * ((klDiv γ π).toReal - (klDiv (qAggPosterior β π X Y f) π).toReal) := by
    change empiricalRisk X Y (qAggEstimatorAlpha (1 / 2) β π X Y f) -
        empiricalRisk X Y (mixturePredictor f γ) ≤ _
    exact h.trans_eq h_eq
  rw [h_bv] at h2
  linarith

/-- **Representer theorem for $\alpha$-parameterized $Q$-aggregation**:
$\frac{d\hat{\rho}_{Q,\alpha}}{d\pi}(\theta) = \exp\!\big(c - \alpha \beta \lVert f_\theta
\rVert_n^2 + \langle w, f_\theta(X) \rangle_n\big)$ $\pi$-almost everywhere, with
$w_i = 2\beta(Y_i - (1 - \alpha)\hat{f}_{Q,\alpha}(X_i))$. -/
theorem exists_rnDeriv_qAggPosteriorAlpha_eq_exp_quad {n : ℕ} {α β : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ : 0 < β) (π : Measure Θ) [IsProbabilityMeasure π] {X : Fin n → 𝒳}
    (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    ∃ (c : ℝ) (w : Fin n → ℝ),
      (∀ i, w i = 2 * β * (Y i - (1 - α) * qAggEstimatorAlpha α β π X Y f (X i))) ∧
      (fun θ ↦ ((qAggPosteriorAlpha α β π X Y f).rnDeriv π θ).toReal) =ᵐ[π]
        fun θ ↦ Real.exp (c - α * β * empiricalNormSq X (f θ) +
          (∑ i : Fin n, w i * f θ (X i)) / (n : ℝ)) := by
  let ghat := qAggEstimatorAlpha α β π X Y f
  let pot : Θ → ℝ := fun θ ↦ -β * (empiricalRisk X Y (f θ) -
    (1 - α) * empiricalNormSq X (fun x ↦ f θ x - ghat x))
  have hpot_meas : Measurable pot :=
    ((measurable_empiricalRisk Y hf).sub
      ((measurable_empiricalNormSq_sub hf ghat).const_mul (1 - α))).const_mul (-β)
  have hZ_int : Integrable (fun θ ↦ Real.exp (pot θ)) π := by
    simpa [pot, qDualPotential_def, empiricalNormSq_def] using
      integrable_exp_qDualPotential hα0 hβ.le Y hf (fun i ↦ ghat (X i))
  set Z := ∫ θ, Real.exp (pot θ) ∂π
  have hZ_pos : 0 < Z := integral_exp_pos hZ_int
  let c : ℝ := -Real.log Z - β * ((∑ i : Fin n, (Y i) ^ 2) / (n : ℝ) -
    (1 - α) * ((∑ i : Fin n, (ghat (X i)) ^ 2) / (n : ℝ)))
  let w : Fin n → ℝ := fun i ↦ 2 * β * (Y i - (1 - α) * ghat (X i))
  refine ⟨c, w, fun _ ↦ rfl, ?_⟩
  rw [qAggPosteriorAlpha_eq_tilted hα0 hα1 hβ π Y hf]
  filter_upwards [rnDeriv_tilted_left_self hpot_meas.aemeasurable] with θ hθ
  change (((π.tilted pot).rnDeriv π θ).toReal) = _
  rw [hθ, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le),
    ← Real.exp_log hZ_pos, ← Real.exp_sub]
  congr 1
  simp only [pot, c, w, empiricalRisk_def, empiricalNormSq_def]
  set SY := ∑ i : Fin n, (Y i) ^ 2
  set SG := ∑ i : Fin n, (ghat (X i)) ^ 2
  set SF := ∑ i : Fin n, (f θ (X i)) ^ 2
  set SL := ∑ i : Fin n, 2 * β * (Y i - (1 - α) * ghat (X i)) * f θ (X i)
  have h_num1 : ∑ i : Fin n,
      (-β * ((f θ (X i) - Y i) ^ 2 - (1 - α) * (f θ (X i) - ghat (X i)) ^ 2)) =
      -β * SY + β * (1 - α) * SG - α * β * SF + SL := by
    have h_pt (i : Fin n) :
        -β * ((f θ (X i) - Y i) ^ 2 - (1 - α) * (f θ (X i) - ghat (X i)) ^ 2) =
          (-β * (Y i) ^ 2 + β * (1 - α) * (ghat (X i)) ^ 2 - α * β * (f θ (X i)) ^ 2) +
            2 * β * (Y i - (1 - α) * ghat (X i)) * f θ (X i) := by ring
    simp_rw [h_pt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h_sl : ∑ i : Fin n, 2 * β * (Y i - (1 - α) * ghat (X i)) * f θ (X i) = SL := rfl
    have h_sy : ∑ i : Fin n, Y i ^ 2 = SY := rfl
    have h_sg : ∑ i : Fin n, ghat (X i) ^ 2 = SG := rfl
    have h_sf : ∑ i : Fin n, f θ (X i) ^ 2 = SF := rfl
    have h_sy2 : ∑ i : Fin n, (-β * (Y i) ^ 2 + β * (1 - α) * (ghat (X i)) ^ 2) =
        -β * SY + β * (1 - α) * SG := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h_sy, h_sg]
    rw [h_sy2, h_sf, h_sl]
  have h_num2 : ∑ i : Fin n,
      (-β * ((f θ (X i) - Y i) ^ 2 - (1 - α) * (f θ (X i) - ghat (X i)) ^ 2)) =
      -β * (∑ i : Fin n, (f θ (X i) - Y i) ^ 2) +
        β * (1 - α) * (∑ i : Fin n, (f θ (X i) - ghat (X i)) ^ 2) := by
    have h_pt (i : Fin n) :
        -β * ((f θ (X i) - Y i) ^ 2 - (1 - α) * (f θ (X i) - ghat (X i)) ^ 2) =
          -β * (f θ (X i) - Y i) ^ 2 + β * (1 - α) * (f θ (X i) - ghat (X i)) ^ 2 := by ring
    simp_rw [h_pt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_lhs : -β * ((∑ i : Fin n, (f θ (X i) - Y i) ^ 2) / (n : ℝ) -
      (1 - α) * ((∑ i : Fin n, (f θ (X i) - ghat (X i)) ^ 2) / (n : ℝ))) =
      (-β * SY + β * (1 - α) * SG - α * β * SF + SL) / (n : ℝ) := by
    rw [← h_num1, h_num2]; ring
  rw [h_lhs]
  change (-β * SY + β * (1 - α) * SG - α * β * SF + SL) / (n : ℝ) - Real.log Z =
    (-Real.log Z - β * (SY / (n : ℝ) - (1 - α) * (SG / (n : ℝ)))) -
      α * β * (SF / (n : ℝ)) + SL / (n : ℝ)
  ring

/-- **Representer theorem for $Q$-aggregation** ($\alpha = 1/2$):
$\frac{d\hat{\rho}_Q}{d\pi}(\theta) = \exp\!\big(c - \frac{\beta}{2} \lVert f_\theta \rVert_n^2 +
\langle w, f_\theta(X) \rangle_n\big)$ $\pi$-almost everywhere, with
$w_i = \beta(2 Y_i - \hat{f}_Q(X_i))$. -/
theorem exists_rnDeriv_qAggPosterior_eq_exp_quad {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {π : Measure Θ} [IsProbabilityMeasure π] {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    ∃ (c : ℝ) (w : Fin n → ℝ),
      (∀ i, w i = β * (2 * Y i - qAggEstimator β π X Y f (X i))) ∧
      (fun θ ↦ ((qAggPosterior β π X Y f).rnDeriv π θ).toReal) =ᵐ[π]
        fun θ ↦ Real.exp (c - (β / 2) * empiricalNormSq X (f θ) +
          (∑ i : Fin n, w i * f θ (X i)) / (n : ℝ)) := by
  obtain ⟨c, w, hw, hae⟩ := exists_rnDeriv_qAggPosteriorAlpha_eq_exp_quad
    (α := 1 / 2) (by norm_num) (by norm_num) hβ π Y hf
  refine ⟨c, w, fun i ↦ ?_, ?_⟩
  · rw [hw i, qAggEstimator_def, qAggPosterior_def, qAggEstimatorAlpha_def]; ring
  · filter_upwards [hae] with θ hθ
    rw [qAggPosterior_def, hθ]; ring_nf

section BoolBenchmark

/-- Uniform two-expert prior $\frac{1}{2}\delta_{\mathrm{false}} +
\frac{1}{2}\delta_{\mathrm{true}}$ on `Bool`. -/
noncomputable def uniformBoolPrior : Measure Bool :=
  (1 / 2 : ℝ≥0) • Measure.dirac false + (1 / 2 : ℝ≥0) • Measure.dirac true

/-- Defining formula for `uniformBoolPrior`. -/
theorem uniformBoolPrior_def :
    uniformBoolPrior =
      (1 / 2 : ℝ≥0) • Measure.dirac false + (1 / 2 : ℝ≥0) • Measure.dirac true := rfl

instance isProbabilityMeasure_uniformBoolPrior : IsProbabilityMeasure uniformBoolPrior := ⟨by
  simp only [uniformBoolPrior, add_apply, smul_apply, measure_univ]
  change ((1 / 2 : ℝ≥0) : ℝ≥0∞) * 1 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) * 1 = 1
  rw [mul_one, ← ENNReal.coe_add]
  exact congrArg ENNReal.ofNNReal (by ext; norm_num)⟩

/-- Symmetric two-expert benchmark on `Bool`: experts $f_{\mathrm{false}} \equiv -1$,
$f_{\mathrm{true}} \equiv 1$ with target $Y_0 = 0$ on $n = 1$ sample point. At every $\beta > 0$,
`qAggPosterior` equals `uniformBoolPrior` and achieves zero prediction (`qAggEstimator = 0`),
strictly outperforming each individual expert's unit empirical risk ($1$). -/
theorem qAggPosterior_bool_symmetric_eq_uniform {β : ℝ} (hβ : 0 < β) :
    qAggPosterior β uniformBoolPrior (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ 0)
        (fun b _ ↦ if b then (1 : ℝ) else -1) = uniformBoolPrior ∧
      qAggEstimator β uniformBoolPrior (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ 0)
        (fun b _ ↦ if b then (1 : ℝ) else -1) () = 0 := by
  let X : Fin 1 → Unit := fun _ ↦ ()
  let Y : Fin 1 → ℝ := fun _ ↦ 0
  let f : Bool → Unit → ℝ := fun b _ ↦ if b then 1 else -1
  have hf : ∀ i, Measurable (fun b ↦ f b (X i)) := fun _ ↦ measurable_of_finite _
  have h_mix : ∀ x, mixturePredictor f uniformBoolPrior x = 0 := fun _ ↦ by
    rw [mixturePredictor_apply, uniformBoolPrior,
      integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    norm_num [f]
  have h_risk_const : ∀ b, empiricalRisk X Y (f b) = 1 := by
    rintro (_ | _) <;> simp [empiricalRisk_def, X, Y, f]
  have h_tilt_self : uniformBoolPrior.tilted
      (qDualPotential (1 / 2) β X Y f (fun i ↦ mixturePredictor f uniformBoolPrior (X i))) =
      uniformBoolPrior := by
    have h_pot_const : qDualPotential (1 / 2) β X Y f
        (fun i ↦ mixturePredictor f uniformBoolPrior (X i)) = fun _ ↦ -(β / 2) := by
      ext b; simp only [qDualPotential_def, h_mix, h_risk_const]
      rcases b <;> norm_num [f] <;> ring
    rw [h_pot_const, tilted_const]
  have h_eq : uniformBoolPrior = qAggPosterior β uniformBoolPrior X Y f := by
    have : IsProbabilityMeasure (qAggPosterior β uniformBoolPrior X Y f) :=
      isProbabilityMeasure_qAggPosterior hβ uniformBoolPrior Y hf
    have h_opt := qAggObjectiveAlpha_qAggPosteriorAlpha_le (α := 1 / 2) (by norm_num)
      (by norm_num) hβ (π := uniformBoolPrior) (γ := uniformBoolPrior) Y hf
      (fun _ ↦ MemLp.of_discrete) (by simp)
    rw [h_tilt_self, klDiv_self, ENNReal.toReal_zero, mul_zero] at h_opt
    have h_le : qAggObjective β uniformBoolPrior X Y f uniformBoolPrior ≤
        qAggObjective β uniformBoolPrior X Y f (qAggPosterior β uniformBoolPrior X Y f) := by
      rw [qAggObjective_def, qAggObjective_def, qAggPosterior_def]; linarith [h_opt.2]
    exact (eq_qAggPosterior_iff_qAggObjective_le hβ Y hf Integrable.of_finite (by simp)).mpr h_le
  exact ⟨h_eq.symm, by rw [qAggEstimator_def, ← h_eq, h_mix]⟩

end BoolBenchmark

end QAggregation

end Papers.arxiv_2306_17151
