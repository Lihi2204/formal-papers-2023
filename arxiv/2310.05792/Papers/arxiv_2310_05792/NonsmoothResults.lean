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
public import Papers.arxiv_2310_05792.NonsmoothAnalysis

import Papers.arxiv_2310_05792.RateBounds

/-!
# Non-Smooth Performative Risk Convergence Theorems (Theorem E.1 and Corollary E.1)

This module proves Theorem E.1 (`nonsmooth_dfo_convergence_of_radius`, `nonsmooth_dfo_convergence`)
and Corollary E.1 (`nonsmooth_dfo_eps_mu_complexity`) from Appendix E (*Non-smooth Analysis*) of
Haitong Liu, Qiang Li, and Hoi-To Wai, *Two-timescale Derivative Free Optimization for Performative
Prediction with Markovian Data* (`arXiv:2310.05792v1`), combining the four-term decomposition and
bounds `termI5_le`–`termI8_le` from `NonsmoothAnalysis.lean` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_05792.nonsmooth_dfo_convergence_of_radius`: full Theorem E.1 convergence
  for arbitrary initial radius `δ₀ > 0` (`avgSmoothedGradNormSq ≤ C_g * (1 + T) ^ (-min (1 - α)
  (α - 3 * β))` for `T ≥ t₄`, and both iterate and fixed-`θ` proximity gaps `≤ C_p * (1 + T) ^
  (-β)` for all `T`).
* `Papers.arxiv_2310_05792.nonsmooth_dfo_convergence`: Theorem E.1 specialization to `δ₀ = d`
  matching `appendix.tex`, lines 417–425.
* `Papers.arxiv_2310_05792.nonsmooth_dfo_eps_mu_complexity`: Corollary E.1 (`appendix.tex`,
  lines 427–433), showing that with `α = 3 / 4`, `β = 1 / 6`, `avgSmoothedGradNormSq ≤ ε` and
  `avgProximityGap ≤ μ` hold simultaneously whenever `T ≥ max (max t₄ (C_ε / ε ^ 4)) (C_μ / μ ^ 6)`.

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `appendix.tex`, Theorem E.1 (lines 412–426):
  `nonsmooth_dfo_convergence_of_radius`, `nonsmooth_dfo_convergence`.
* `appendix.tex`, Corollary E.1 (lines 427–433):
  `nonsmooth_dfo_eps_mu_complexity`.
* `appendix.tex`, Proof of Theorem E.1 (lines 570–585): quadratic inequality reduction for
  `avgSmoothedGradNormSq` and proximity-gap integral estimate.
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization
  Performative Preorder ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

section NonsmoothResults

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private lemma avgSmoothedGradNormSq_nonneg (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    0 ≤ avgSmoothedGradNormSq P ℓ D δ η lam τ t := by
  rw [avgSmoothedGradNormSq_def, smoothedGradNormSqSum_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

private lemma avgProximityGap_le_of_radius
    {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L₀ G L₁ δ₀ β : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    (hδ₀ : 0 < δ₀) (hβ₀ : 0 < β) (hβ₁ : β < 1) {η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} (t : ℕ) :
    let δ : ℕ → ℝ := fun k ↦ δ₀ * (1 + (k : ℝ)) ^ (-β)
    avgProximityGap P ℓ D δ η lam τ t ≤
      ((L₀ + 2 * L₁ * G) * δ₀ / (1 - β)) * (1 + (t : ℝ)) ^ (-β) := by
  intro δ
  have hLip := lipschitzWith_perfRisk hLipLoss hG hD
  let Lbar : ℝ := L₀ + 2 * L₁ * G
  have hLbar_nn : 0 ≤ Lbar := by
    have := hLipLoss.nonneg; have := hD.nonneg; have := hG.nonneg; dsimp [Lbar]; positivity
  have hterm (k : ℕ) :
      ∫ ω, |smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
          perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω)| ∂P ≤
        Lbar * δ₀ * (1 + (k : ℝ)) ^ (-β) := by
    have hδk : 0 < δ k := mul_pos hδ₀ (Real.rpow_pos_of_pos (by positivity) _)
    have hm : Measurable fun ω ↦
        |smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
          perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω)| :=
      (((differentiable_smoothedPerfRisk hLip.continuous hδk).continuous.sub
        hLip.continuous).abs).measurable.comp
        (dfoTheta_measurable hG.measurable_uncurry δ η lam τ k)
    have hpt (ω : Π n, OuterX d Z n) :
        |smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
          perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω)| ≤ Lbar * δ k :=
      (abs_smoothedPerfRisk_sub_perfRisk_le hLip hδk.le _).trans_eq (by
        change δ k * (L₀ + 2 * L₁ * G) = Lbar * δ k
        dsimp [Lbar]; ring)
    have hint : Integrable (fun ω ↦
        |smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
          perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω)|) P :=
      Integrable.of_bound hm.aestronglyMeasurable (Lbar * δ k)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact hpt ω)
    exact (integral_mono hint (integrable_const (Lbar * δ k)) hpt).trans_eq
      (by simp [δ, Lbar, mul_assoc])
  have hsum : ∑ k ∈ Finset.range (t + 1),
      ∫ ω, |smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
          perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω)| ∂P ≤
      (Lbar * δ₀ / (1 - β)) * (1 + (t : ℝ)) ^ (1 - β) := by
    calc
      ∑ k ∈ Finset.range (t + 1),
          ∫ ω, |smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
              perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω)| ∂P
          ≤ ∑ k ∈ Finset.range (t + 1), Lbar * δ₀ * (1 + (k : ℝ)) ^ (-β) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
      _ = Lbar * δ₀ * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (-β) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ Lbar * δ₀ * ((1 + (t : ℝ)) ^ (1 - β) / (1 - β)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hLbar_nn hδ₀.le)
            have hr := sum_nat_add_one_rpow_le_of_neg (p := -β) (by linarith) (by linarith) t
            simpa [show -β + 1 = 1 - β by ring] using hr
      _ = (Lbar * δ₀ / (1 - β)) * (1 + (t : ℝ)) ^ (1 - β) := by ring
  have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  rw [avgProximityGap_def]
  calc
    (1 / (1 + (t : ℝ))) * ∑ k ∈ Finset.range (t + 1),
        ∫ ω, |smoothedPerfRisk ℓ D (δ k) (dfoTheta ℓ δ η lam τ k ω) -
            perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω)| ∂P
        ≤ (1 / (1 + (t : ℝ))) * ((Lbar * δ₀ / (1 - β)) * (1 + (t : ℝ)) ^ (1 - β)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (Lbar * δ₀ / (1 - β)) * (1 + (t : ℝ)) ^ (-β) := by
          have hrpow : (1 / (1 + (t : ℝ))) * (1 + (t : ℝ)) ^ (1 - β) = (1 + (t : ℝ)) ^ (-β) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
            congr 1; ring
          rw [← mul_assoc, mul_comm (1 / (1 + (t : ℝ))) _, mul_assoc, hrpow]

private lemma fixedThetaProximityGap_le_of_radius
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L₀ G L₁ δ₀ β : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    (hδ₀ : 0 < δ₀) (hβ₀ : 0 < β) (hβ₁ : β < 1) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    let δ : ℕ → ℝ := fun k ↦ δ₀ * (1 + (k : ℝ)) ^ (-β)
    (1 / (1 + (t : ℝ))) * ∑ k ∈ Finset.range (t + 1),
        |smoothedPerfRisk ℓ D (δ k) θ - perfRisk ℓ D θ| ≤
      ((L₀ + 2 * L₁ * G) * δ₀ / (1 - β)) * (1 + (t : ℝ)) ^ (-β) := by
  intro δ
  have hLip := lipschitzWith_perfRisk hLipLoss hG hD
  let Lbar : ℝ := L₀ + 2 * L₁ * G
  have hLbar_nn : 0 ≤ Lbar := by
    have := hLipLoss.nonneg; have := hD.nonneg; have := hG.nonneg; dsimp [Lbar]; positivity
  have hterm (k : ℕ) :
      |smoothedPerfRisk ℓ D (δ k) θ - perfRisk ℓ D θ| ≤ Lbar * δ₀ * (1 + (k : ℝ)) ^ (-β) := by
    have hδk : 0 < δ k := mul_pos hδ₀ (Real.rpow_pos_of_pos (by positivity) _)
    exact (abs_smoothedPerfRisk_sub_perfRisk_le hLip hδk.le θ).trans_eq (by
      change δ k * (L₀ + 2 * L₁ * G) = Lbar * δ₀ * (1 + (k : ℝ)) ^ (-β)
      dsimp [δ, Lbar]; ring)
  have hsum : ∑ k ∈ Finset.range (t + 1), |smoothedPerfRisk ℓ D (δ k) θ - perfRisk ℓ D θ| ≤
      (Lbar * δ₀ / (1 - β)) * (1 + (t : ℝ)) ^ (1 - β) := by
    calc
      ∑ k ∈ Finset.range (t + 1), |smoothedPerfRisk ℓ D (δ k) θ - perfRisk ℓ D θ|
          ≤ ∑ k ∈ Finset.range (t + 1), Lbar * δ₀ * (1 + (k : ℝ)) ^ (-β) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
      _ = Lbar * δ₀ * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (-β) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ Lbar * δ₀ * ((1 + (t : ℝ)) ^ (1 - β) / (1 - β)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hLbar_nn hδ₀.le)
            have hr := sum_nat_add_one_rpow_le_of_neg (p := -β) (by linarith) (by linarith) t
            simpa [show -β + 1 = 1 - β by ring] using hr
      _ = (Lbar * δ₀ / (1 - β)) * (1 + (t : ℝ)) ^ (1 - β) := by ring
  have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  calc
    (1 / (1 + (t : ℝ))) *
        ∑ k ∈ Finset.range (t + 1), |smoothedPerfRisk ℓ D (δ k) θ - perfRisk ℓ D θ|
        ≤ (1 / (1 + (t : ℝ))) * ((Lbar * δ₀ / (1 - β)) * (1 + (t : ℝ)) ^ (1 - β)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (Lbar * δ₀ / (1 - β)) * (1 + (t : ℝ)) ^ (-β) := by
          have hrpow : (1 / (1 + (t : ℝ))) * (1 + (t : ℝ)) ^ (1 - β) = (1 + (t : ℝ)) ^ (-β) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
            congr 1; ring
          rw [← mul_assoc, mul_comm (1 / (1 + (t : ℝ))) _, mul_assoc, hrpow]

/-- **Theorem E.1 (Non-smooth convergence, general initial query radius `δ₀ > 0`)**: under
`HasLipschitzLoss`, `HasBoundedLoss`, `HasLipschitzDistMap`, `HasGeometricMixing`, and
`HasSmoothKernel`, with `η k = η₀ * (1 + k) ^ (-α)`, `δ k = δ₀ * (1 + k) ^ (-β)`, `0 < 3 * β <
α < 1`, `0 ≤ lam < 1`, and mixing epoch-length lower bound `τ k`, there exist positive constants
`C_g, C_p` and a threshold `t₄ : ℕ` such that for all `T ≥ t₄`, `avgSmoothedGradNormSq ... T ≤
C_g * (1 + T) ^ (-min (1 - α) (α - 3 * β))`, and for every `T : ℕ` and `θ`, both the iterate
proximity gap `avgProximityGap ... T` and the fixed-point proximity gap
`(1 / (1 + T)) * ∑ k ≤ T, |L_{δ_k}(θ) - L(θ)|` are at most `C_p * (1 + T) ^ (-β)`. -/
theorem nonsmooth_dfo_convergence_of_radius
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
    ∃ (C_g C_p : ℝ) (t₄ : ℕ), 0 < C_g ∧ 0 < C_p ∧
      (∀ t ≥ t₄,
        avgSmoothedGradNormSq P ℓ D δ η lam τ t ≤
          C_g * (1 + (t : ℝ)) ^ (-min (1 - α) (α - 3 * β))) ∧
      (∀ t : ℕ, avgProximityGap P ℓ D δ η lam τ t ≤ C_p * (1 + (t : ℝ)) ^ (-β)) ∧
      (∀ (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)),
        (1 / (1 + (t : ℝ))) * ∑ k ∈ Finset.range (t + 1),
          |smoothedPerfRisk ℓ D (δ k) θ - perfRisk ℓ D θ| ≤
            C_p * (1 + (t : ℝ)) ^ (-β)) := by
  intro δ η P
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hα₀ : 0 < α := by linarith
  have hβα : β < α := by linarith
  let Lbar : ℝ := L₀ + 2 * L₁ * G
  have hLbar_pos : 0 < Lbar := by
    have := hLipLoss.pos; have := hD.nonneg; have := hG.nonneg; dsimp [Lbar]; positivity
  obtain ⟨C₆, hC₆_pos, hI6⟩ := termI6_le μ₀ hT hLipLoss hG hD hMix hη₀ hδ₀ hβ h3β hα₁ hlam₀ hlam₁
    hτ
  let p : ℝ := max (4 * β - 2 * α) (-(1 - β))
  let q : ℝ := min (1 - α) (α - 3 * β)
  have hq_pos : 0 < q := lt_min (by linarith) (by linarith)
  have hp_neg : p < -q := by
    rcases le_total (4 * β - 2 * α) (-(1 - β)) with h | h
    · rw [show p = -(1 - β) from max_eq_right h]
      have hmin : q ≤ 1 - α := min_le_left _ _
      linarith
    · rw [show p = 4 * β - 2 * α from max_eq_left h]
      have hmin : q ≤ α - 3 * β := min_le_right _ _
      linarith
  let C₅ : ℝ := (1 - lam) * (2 * G / η₀ + Lbar * β * δ₀ / (η₀ * (α - β)))
  let C₇ : ℝ := Lbar ^ 2 * (2 / α)
  let C₈ : ℝ :=
    (d : ℝ) ^ 3 * Lbar * G ^ 2 * η₀ / (2 * (1 - lam) * δ₀ ^ 3 * (1 - (α - 3 * β)))
  have hC₅_pos : 0 < C₅ := by dsimp [C₅]; have := hG.pos; positivity
  have hC₇_nn : 0 ≤ C₇ := by dsimp [C₇]; positivity
  have hC₈_nn : 0 ≤ C₈ := by
    have hexp : 0 < 1 - (α - 3 * β) := by linarith
    have := hG.nonneg
    dsimp [C₈]; positivity
  let K_b : ℝ := C₅ + C₇ + C₈
  have hK_b_pos : 0 < K_b := by dsimp [K_b]; linarith
  obtain ⟨t₄, ht₄⟩ := exists_threshold_rpow_le_rpow (p₁ := q / 2) (p₂ := -(p / 2))
    (by linarith) (C₆ / Real.sqrt K_b)
  let C_g : ℝ := 4 * K_b
  let C_p : ℝ := Lbar * δ₀ / (1 - β)
  have h1β : 0 < 1 - β := by linarith
  have hC_p_pos : 0 < C_p := by dsimp [C_p]; positivity
  refine ⟨C_g, C_p, t₄, by positivity, hC_p_pos, fun t ht ↦ ?_, ?_, ?_⟩
  · have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
    have ht_ge_one : (1 : ℝ) ≤ 1 + (t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hη_pos (k : ℕ) (_ : k ≤ t) : 0 < η k :=
      mul_pos hη₀ (Real.rpow_pos_of_pos (by positivity) _)
    have hδ_pos (k : ℕ) (_ : k ≤ t) : 0 < δ k :=
      mul_pos hδ₀ (Real.rpow_pos_of_pos (by positivity) _)
    have hdecomp :=
      smoothedGradNormSqSum_le_sum_four_terms μ₀ hT hLipLoss hG hD (τ := τ) hη_pos hδ_pos hlam₁
    have h5 := termI5_le μ₀ hT hLipLoss hG hD (τ := τ) hη₀ hδ₀ hβ hβα hα₁ hlam₁ t
    have h6 := hI6 t
    have h7 := termI7_le (P := P) (T := T) (δ := δ) (η := η) (τ := τ)
      hLipLoss hG hD hMix hlam₀ hlam₁ hα₀ hα₁ hτ t hδ_pos
    have h8 := termI8_le (P := P) (τ := τ) hG hLbar_pos.le hη₀ hδ₀ hβ h3β hα₁ hlam₀ hlam₁ t
    have h5' : termI5 P ℓ D δ η lam τ t / (1 + (t : ℝ)) ≤ C₅ * (1 + (t : ℝ)) ^ (-q) := by
      have hexp1 : α - 1 = -(1 - α) := by ring
      have hr : (1 + (t : ℝ)) ^ α / (1 + (t : ℝ)) = (1 + (t : ℝ)) ^ (-(1 - α)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos, ← hexp1]
        congr 1
      have hpow_le : (1 + (t : ℝ)) ^ (-(1 - α)) ≤ (1 + (t : ℝ)) ^ (-q) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge_one
          (by have := min_le_left (1 - α) (α - 3 * β); linarith)
      calc
        termI5 P ℓ D δ η lam τ t / (1 + (t : ℝ))
            ≤ (C₅ * (1 + (t : ℝ)) ^ α) / (1 + (t : ℝ)) :=
              div_le_div_of_nonneg_right h5 ht_pos.le
        _ = C₅ * ((1 + (t : ℝ)) ^ α / (1 + (t : ℝ))) := by ring
        _ = C₅ * (1 + (t : ℝ)) ^ (-(1 - α)) := by rw [hr]
        _ ≤ C₅ * (1 + (t : ℝ)) ^ (-q) := mul_le_mul_of_nonneg_left hpow_le hC₅_pos.le
    have h7' : termI7 P ℓ D δ η lam τ t / (1 + (t : ℝ)) ≤ C₇ * (1 + (t : ℝ)) ^ (-q) := by
      have hr : (1 + (t : ℝ)) ^ (α / 2) / (1 + (t : ℝ)) = (1 + (t : ℝ)) ^ (-(1 - α / 2)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
        congr 1; ring
      have hpow_le : (1 + (t : ℝ)) ^ (-(1 - α / 2)) ≤ (1 + (t : ℝ)) ^ (-q) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge_one
          (by have := min_le_left (1 - α) (α - 3 * β); linarith)
      calc
        termI7 P ℓ D δ η lam τ t / (1 + (t : ℝ))
            ≤ (C₇ * (1 + (t : ℝ)) ^ (α / 2)) / (1 + (t : ℝ)) :=
              div_le_div_of_nonneg_right h7 ht_pos.le
        _ = C₇ * ((1 + (t : ℝ)) ^ (α / 2) / (1 + (t : ℝ))) := by ring
        _ = C₇ * (1 + (t : ℝ)) ^ (-(1 - α / 2)) := by rw [hr]
        _ ≤ C₇ * (1 + (t : ℝ)) ^ (-q) := mul_le_mul_of_nonneg_left hpow_le hC₇_nn
    have h8' : termI8 P ℓ Lbar δ η lam τ t / (1 + (t : ℝ)) ≤ C₈ * (1 + (t : ℝ)) ^ (-q) := by
      have hr : (1 + (t : ℝ)) ^ (1 - (α - 3 * β)) / (1 + (t : ℝ)) =
          (1 + (t : ℝ)) ^ (-(α - 3 * β)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
        congr 1; ring
      have hpow_le : (1 + (t : ℝ)) ^ (-(α - 3 * β)) ≤ (1 + (t : ℝ)) ^ (-q) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge_one
          (by have := min_le_right (1 - α) (α - 3 * β); linarith)
      calc
        termI8 P ℓ Lbar δ η lam τ t / (1 + (t : ℝ))
            ≤ (C₈ * (1 + (t : ℝ)) ^ (1 - (α - 3 * β))) / (1 + (t : ℝ)) :=
              div_le_div_of_nonneg_right h8 ht_pos.le
        _ = C₈ * ((1 + (t : ℝ)) ^ (1 - (α - 3 * β)) / (1 + (t : ℝ))) := by ring
        _ = C₈ * (1 + (t : ℝ)) ^ (-(α - 3 * β)) := by rw [hr]
        _ ≤ C₈ * (1 + (t : ℝ)) ^ (-q) := mul_le_mul_of_nonneg_left hpow_le hC₈_nn
    have havg_nn := avgSmoothedGradNormSq_nonneg P ℓ D δ η lam τ t
    set At : ℝ := avgSmoothedGradNormSq P ℓ D δ η lam τ t
    have hsum_eq : smoothedGradNormSqSum P ℓ D δ η lam τ t = (1 + (t : ℝ)) * At := by
      dsimp [At]
      rw [avgSmoothedGradNormSq_def]
      field_simp [ht_pos.ne']
    have hsqrt_sum : Real.sqrt (smoothedGradNormSqSum P ℓ D δ η lam τ t) =
        (1 + (t : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt At := by
      rw [hsum_eq, Real.sqrt_mul ht_pos.le, Real.sqrt_eq_rpow]
    have h6' : termI6 P ℓ D δ η lam τ t / (1 + (t : ℝ)) ≤
        Real.sqrt K_b * (1 + (t : ℝ)) ^ (-q / 2) * Real.sqrt At := by
      have hr6 : ((1 + (t : ℝ)) ^ (1 / 2 : ℝ) * (1 + (t : ℝ)) ^ ((1 + p) / 2)) / (1 + (t : ℝ)) =
          (1 + (t : ℝ)) ^ (p / 2) := by
        rw [← Real.rpow_add ht_pos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
        congr 1; ring
      have hthr := ht₄ t ht
      have hmul_thr := mul_le_mul_of_nonneg_left hthr (Real.sqrt_nonneg K_b)
      rw [← mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hK_b_pos).ne'] at hmul_thr
      have hthr_le : C₆ * (1 + (t : ℝ)) ^ (p / 2) ≤ Real.sqrt K_b * (1 + (t : ℝ)) ^ (-q / 2) := by
        simpa [neg_neg, neg_div] using hmul_thr
      calc
        termI6 P ℓ D δ η lam τ t / (1 + (t : ℝ))
            ≤ (C₆ * ((1 + (t : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt At) *
                (1 + (t : ℝ)) ^ ((1 + p) / 2)) / (1 + (t : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ ht_pos.le
              have h6p : termI6 P ℓ D δ η lam τ t ≤
                  C₆ * Real.sqrt (smoothedGradNormSqSum P ℓ D δ η lam τ t) *
                    (1 + (t : ℝ)) ^ ((1 + p) / 2) := h6
              simpa [hsqrt_sum] using h6p
        _ = (C₆ * (1 + (t : ℝ)) ^ (p / 2)) * Real.sqrt At := by
              rw [show (C₆ * ((1 + (t : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt At) *
                  (1 + (t : ℝ)) ^ ((1 + p) / 2)) / (1 + (t : ℝ)) =
                C₆ * (((1 + (t : ℝ)) ^ (1 / 2 : ℝ) * (1 + (t : ℝ)) ^ ((1 + p) / 2)) /
                  (1 + (t : ℝ))) * Real.sqrt At by ring, hr6]
        _ ≤ (Real.sqrt K_b * (1 + (t : ℝ)) ^ (-q / 2)) * Real.sqrt At :=
              mul_le_mul_of_nonneg_right hthr_le (Real.sqrt_nonneg At)
        _ = Real.sqrt K_b * (1 + (t : ℝ)) ^ (-q / 2) * Real.sqrt At := by ring
    let a : ℝ := Real.sqrt K_b * (1 + (t : ℝ)) ^ (-q / 2)
    let b : ℝ := K_b * (1 + (t : ℝ)) ^ (-q)
    have hquad : (Real.sqrt At) ^ 2 ≤ a * Real.sqrt At + b := by
      have hdiv : At ≤ (termI5 P ℓ D δ η lam τ t + termI6 P ℓ D δ η lam τ t +
          termI7 P ℓ D δ η lam τ t + termI8 P ℓ Lbar δ η lam τ t) / (1 + (t : ℝ)) := by
        dsimp [At]
        rw [avgSmoothedGradNormSq_def, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hdecomp ht_pos.le
      rw [Real.sq_sqrt havg_nn]
      calc
        At ≤ termI5 P ℓ D δ η lam τ t / (1 + (t : ℝ)) +
              termI6 P ℓ D δ η lam τ t / (1 + (t : ℝ)) +
              termI7 P ℓ D δ η lam τ t / (1 + (t : ℝ)) +
              termI8 P ℓ Lbar δ η lam τ t / (1 + (t : ℝ)) := by
            simpa [add_div] using hdiv
        _ ≤ C₅ * (1 + (t : ℝ)) ^ (-q) +
              (Real.sqrt K_b * (1 + (t : ℝ)) ^ (-q / 2) * Real.sqrt At) +
              C₇ * (1 + (t : ℝ)) ^ (-q) +
              C₈ * (1 + (t : ℝ)) ^ (-q) :=
            add_le_add (add_le_add (add_le_add h5' h6') h7') h8'
        _ = a * Real.sqrt At + b := by dsimp [a, b, K_b]; ring
    have hroot : Real.sqrt At ≤ a + Real.sqrt b :=
      le_add_sqrt_of_sq_le (by dsimp [a]; positivity) (by dsimp [b]; positivity) hquad
    have hsqrt_b : Real.sqrt b = Real.sqrt K_b * (1 + (t : ℝ)) ^ (-q / 2) := by
      dsimp [b]
      rw [Real.sqrt_mul hK_b_pos.le, Real.sqrt_eq_rpow ((1 + (t : ℝ)) ^ (-q)),
        ← Real.rpow_mul ht_pos.le]
      congr 2; ring
    have htwo : Real.sqrt At ≤ 2 * Real.sqrt K_b * (1 + (t : ℝ)) ^ (-q / 2) := by
      linarith [hroot, hsqrt_b]
    calc
      At = (Real.sqrt At) ^ 2 := (Real.sq_sqrt havg_nn).symm
      _ ≤ (2 * Real.sqrt K_b * (1 + (t : ℝ)) ^ (-q / 2)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) htwo 2
      _ = 4 * (Real.sqrt K_b) ^ 2 * ((1 + (t : ℝ)) ^ (-q / 2)) ^ 2 := by ring
      _ = C_g * (1 + (t : ℝ)) ^ (-q) := by
            rw [Real.sq_sqrt hK_b_pos.le, ← Real.rpow_natCast ((1 + (t : ℝ)) ^ (-q / 2)) 2,
              ← Real.rpow_mul ht_pos.le]
            push_cast
            dsimp [C_g]
            congr 1
            congr 1
            ring
  · exact avgProximityGap_le_of_radius hLipLoss hG hD hδ₀ hβ (by linarith)
  · exact fixedThetaProximityGap_le_of_radius hLipLoss hG hD hδ₀ hβ (by linarith)

/-- **Theorem E.1 (Non-smooth convergence with radius `δ_k = d * (1 + k) ^ (-β)`)**
(`appendix.tex`, lines 412–426). -/
theorem nonsmooth_dfo_convergence
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ G L₁ ρ M η₀ α β lam : ℝ} {τ : ℕ → ℕ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    (hMix : HasGeometricMixing T D ρ M) (hη₀ : 0 < η₀)
    (hβ : 0 < β) (h3β : 3 * β < α) (hα₁ : α < 1) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hτ : ∀ k, 1 ≤ τ k ∧
      (0 < max ρ lam → Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (τ k : ℝ))) :
    let δ : ℕ → ℝ := fun k ↦ (d : ℝ) * (1 + (k : ℝ)) ^ (-β)
    let η : ℕ → ℝ := fun k ↦ η₀ * (1 + (k : ℝ)) ^ (-α)
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    ∃ (C_g C_p : ℝ) (t₄ : ℕ), 0 < C_g ∧ 0 < C_p ∧
      (∀ t ≥ t₄,
        avgSmoothedGradNormSq P ℓ D δ η lam τ t ≤
          C_g * (1 + (t : ℝ)) ^ (-min (1 - α) (α - 3 * β))) ∧
      (∀ t : ℕ, avgProximityGap P ℓ D δ η lam τ t ≤ C_p * (1 + (t : ℝ)) ^ (-β)) ∧
      (∀ (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)),
        (1 / (1 + (t : ℝ))) * ∑ k ∈ Finset.range (t + 1),
          |smoothedPerfRisk ℓ D (δ k) θ - perfRisk ℓ D θ| ≤
            C_p * (1 + (t : ℝ)) ^ (-β)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  exact nonsmooth_dfo_convergence_of_radius μ₀ hT hLipLoss hG hD hMix hη₀ hd_pos hβ h3β hα₁ hlam₀
    hlam₁ hτ

/-- **Corollary E.1 (`ε`-stationarity and `μ`-proximity sample complexity)**
(`appendix.tex`, lines 427–433): specializing to `α = 3 / 4` and
`β = 1 / 6` (so `1 - α = α - 3 * β = 1 / 4` and `β = 1 / 6`), for any `ε, μ > 0`, both
`avgSmoothedGradNormSq ... T ≤ ε` and `avgProximityGap ... T ≤ μ` hold simultaneously whenever
`T ≥ max (max t₄ (C_ε / ε ^ 4)) (C_μ / μ ^ 6)`. -/
theorem nonsmooth_dfo_eps_mu_complexity
    [NeZero d] (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ G L₁ ρ M η₀ δ₀ lam : ℝ} {τ : ℕ → ℕ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLipLoss : HasLipschitzLoss ℓ L₀) (hG : HasBoundedLoss ℓ G) (hD : HasLipschitzDistMap D L₁)
    (hMix : HasGeometricMixing T D ρ M) (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hτ : ∀ k, 1 ≤ τ k ∧
      (0 < max ρ lam → Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (τ k : ℝ))) :
    let δ : ℕ → ℝ := fun k ↦ δ₀ * (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ))
    let η : ℕ → ℝ := fun k ↦ η₀ * (1 + (k : ℝ)) ^ (-(3 / 4 : ℝ))
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    ∃ (C_eps C_mu : ℝ) (t₄ : ℕ), 0 < C_eps ∧ 0 < C_mu ∧
      ∀ {ε μ : ℝ}, 0 < ε → 0 < μ → ∀ T_hor : ℕ,
        t₄ ≤ T_hor → C_eps / ε ^ 4 ≤ (T_hor : ℝ) → C_mu / μ ^ 6 ≤ (T_hor : ℝ) →
          avgSmoothedGradNormSq P ℓ D δ η lam τ T_hor ≤ ε ∧
            avgProximityGap P ℓ D δ η lam τ T_hor ≤ μ := by
  intro δ η P
  obtain ⟨C_g, C_p, t₄, hC_g_pos, hC_p_pos, hconv_g, hconv_p, _⟩ :=
    nonsmooth_dfo_convergence_of_radius μ₀ hT hLipLoss hG hD hMix hη₀ hδ₀
      (α := 3 / 4) (β := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
      hlam₀ hlam₁ hτ
  refine ⟨C_g ^ 4, C_p ^ 6, t₄, by positivity, by positivity, ?_⟩
  intro ε μ hε hμ T_hor hT₄ hT_eps hT_mu
  have h1T_pos : (0 : ℝ) < 1 + (T_hor : ℝ) := by positivity
  have hmin_eq : -min (1 - (3 / 4 : ℝ)) ((3 / 4 : ℝ) - 3 * (1 / 6 : ℝ)) = -(1 / 4 : ℝ) := by
    norm_num
  constructor
  · have hg := hconv_g T_hor hT₄
    rw [hmin_eq] at hg
    have hC4_le : C_g ^ 4 / ε ^ 4 ≤ 1 + (T_hor : ℝ) := by linarith
    have hpow4 : (C_g / ε) ^ 4 ≤ 1 + (T_hor : ℝ) := by simpa [div_pow] using hC4_le
    have hC_div_le : C_g / ε ≤ (1 + (T_hor : ℝ)) ^ (1 / 4 : ℝ) := by
      have h0 : (0 : ℝ) ≤ (C_g / ε) ^ 4 := by positivity
      calc
        C_g / ε = ((C_g / ε) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
        _ = ((C_g / ε) ^ 4) ^ (1 / 4 : ℝ) := by norm_cast
        _ ≤ (1 + (T_hor : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow h0 hpow4 (by norm_num)
    have hmul : C_g * (1 + (T_hor : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ ε := by
      rw [Real.rpow_neg h1T_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos h1T_pos _), mul_comm]
      exact (div_le_iff₀ hε).mp hC_div_le
    exact hg.trans hmul
  · have hp := hconv_p T_hor
    have hC6_le : C_p ^ 6 / μ ^ 6 ≤ 1 + (T_hor : ℝ) := by linarith
    have hpow6 : (C_p / μ) ^ 6 ≤ 1 + (T_hor : ℝ) := by simpa [div_pow] using hC6_le
    have hC_div_le : C_p / μ ≤ (1 + (T_hor : ℝ)) ^ (1 / 6 : ℝ) := by
      have h0 : (0 : ℝ) ≤ (C_p / μ) ^ 6 := by positivity
      calc
        C_p / μ = ((C_p / μ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
        _ = ((C_p / μ) ^ 6) ^ (1 / 6 : ℝ) := by norm_cast
        _ ≤ (1 + (T_hor : ℝ)) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow h0 hpow6 (by norm_num)
    have hmul : C_p * (1 + (T_hor : ℝ)) ^ (-(1 / 6 : ℝ)) ≤ μ := by
      rw [Real.rpow_neg h1T_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos h1T_pos _), mul_comm]
      exact (div_le_iff₀ hμ).mp hC_div_le
    exact hp.trans hmul

end NonsmoothResults

end Papers.arxiv_2310_05792
