module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Miao Yu, Shiyi Zheng, "On the
   calculation of upper variance under multiple probabilities", arXiv:2311.12413,
   https://arxiv.org/abs/2311.12413. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_12413.Defs

/-!
# Variance Envelope Theorem and Gaussian Mixture Witness

This module formalizes Theorem 2.3 (the Variance Envelope Theorem) and Example 2.5 (the
two-Gaussian mixture separation example) from Section 2 of Li, Yu, and Zheng (`arXiv:2311.12413`).

## Main declarations

* `Papers.«arxiv-2311.12413».upperVariance_eq_sSup_measureConvexHull`: Theorem 2.3 (i),
  `V̄(X) = sup_{P ∈ co(𝒫)} V_P(X)`.
* `Papers.«arxiv-2311.12413».lowerVariance_eq_sInf_measureConvexHull` and
  `Papers.«arxiv-2311.12413».lowerVariance_eq_sInf`: Theorem 2.3 (ii),
  `V̲(X) = inf_{P ∈ co(𝒫)} V_P(X) = inf_{P ∈ 𝒫} V_P(X)`.
* `Papers.«arxiv-2311.12413».bullGaussian`, `Papers.«arxiv-2311.12413».bearGaussian`,
  `Papers.«arxiv-2311.12413».midpointGaussianMixture`,
  `Papers.«arxiv-2311.12413».variance_id_midpointGaussianMixture`,
  `Papers.«arxiv-2311.12413».gaussianExample_upper_and_lower_variance`: Example 2.5 (`\label{em1}`),
  showing `V̄(X) = V_{P*}(X) = 0.41 > 0.4 = max {V_{P₁}(X), V_{P₂}(X)}` and `V̲(X) = 0.4` for
  `X ~ N(0.1, 0.4)` under `P₁` and `X ~ N(-0.1, 0.4)` under `P₂` with `P* = (P₁ + P₂)/2`.

## Source correspondence

Reference: `variance.tex` (`arXiv:2311.12413`, Section 2).

* Theorem (`\label{vpt}`, `variance.tex:202-226`):
  `upperVariance_eq_sSup_measureConvexHull`, `lowerVariance_eq_sInf_measureConvexHull`,
  `lowerVariance_eq_sInf`.
* Example (`\label{em1}`, `variance.tex:235-240`): `bullGaussian`, `bearGaussian`,
  `midpointGaussianMixture`, `variance_id_midpointGaussianMixture`,
  `gaussianExample_upper_and_lower_variance`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12413

section VarianceEnvelopeTheorem

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem bddAbove_variance_measureConvexHull {Pset : Set (Measure Ω)}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    BddAbove ((fun Q ↦ Var[X; Q]) '' measureConvexHull Pset) := by
  have hXco := hasFiniteUpperSecondMoment_measureConvexHull hX
  obtain ⟨M, hM⟩ := hXco.bddAbove_sq
  refine ⟨M, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have := isProbabilityMeasure_of_mem_measureConvexHull hprob hQ
  calc
    Var[X; Q] ≤ ∫ ω, X ω ^ 2 ∂Q := by
      have h0 := integral_sub_sq_eq_variance_add (hXco.memLp hQ) 0
      simp only [sub_zero] at h0
      linarith [sq_nonneg (∫ ω, X ω ∂Q)]
    _ ≤ M := hM ⟨Q, hQ, rfl⟩

private theorem bddBelow_variance_set {Pset : Set (Measure Ω)} {X : Ω → ℝ} :
    BddBelow ((fun Q ↦ Var[X; Q]) '' Pset) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  exact variance_nonneg X Q

/-- Two convex-hull measures on opposite sides of `μ*` cannot both have second moment around
`μ*` strictly exceeding `S = sup_{Q ∈ co(𝒫)} Var[X; Q]`. -/
private theorem not_both_sides_gt_sSup_variance {Pset : Set (Measure Ω)}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) (μStar S : ℝ)
    (hS : ∀ Q ∈ measureConvexHull Pset, Var[X; Q] ≤ S) :
    ¬ ((∃ Q₁ ∈ measureConvexHull Pset,
          ∫ ω, X ω ∂Q₁ ≤ μStar ∧ S < ∫ ω, (X ω - μStar) ^ 2 ∂Q₁) ∧
       (∃ Q₂ ∈ measureConvexHull Pset,
          μStar ≤ ∫ ω, X ω ∂Q₂ ∧ S < ∫ ω, (X ω - μStar) ^ 2 ∂Q₂)) := by
  rintro ⟨⟨Q₁, hQ₁, hm₁, hv₁⟩, ⟨Q₂, hQ₂, hm₂, hv₂⟩⟩
  have hXco := hasFiniteUpperSecondMoment_measureConvexHull hX
  have hP₁ := isProbabilityMeasure_of_mem_measureConvexHull hprob hQ₁
  have hP₂ := isProbabilityMeasure_of_mem_measureConvexHull hprob hQ₂
  set m₁ := ∫ ω, X ω ∂Q₁
  set m₂ := ∫ ω, X ω ∂Q₂
  rcases eq_or_lt_of_le hm₁ with heq₁ | hlt₁
  · have hvar₁ := integral_sub_sq_eq_variance_add (hXco.memLp hQ₁) μStar
    change ∫ ω, (X ω - μStar) ^ 2 ∂Q₁ = Var[X; Q₁] + (m₁ - μStar) ^ 2 at hvar₁
    rw [heq₁] at hvar₁
    have := hS Q₁ hQ₁
    linarith
  rcases eq_or_lt_of_le hm₂ with heq₂ | hlt₂
  · have hvar₂ := integral_sub_sq_eq_variance_add (hXco.memLp hQ₂) μStar
    change ∫ ω, (X ω - μStar) ^ 2 ∂Q₂ = Var[X; Q₂] + (m₂ - μStar) ^ 2 at hvar₂
    rw [← heq₂] at hvar₂
    have := hS Q₂ hQ₂
    linarith
  have hdenom : 0 < m₂ - m₁ := by linarith
  let t : ℝ := (μStar - m₁) / (m₂ - m₁)
  have ht0 : 0 < t := div_pos (by linarith) hdenom
  have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
  have h1t : 1 - t = (m₂ - μStar) / (m₂ - m₁) := by
    dsimp only [t]
    field_simp [hdenom.ne']
    ring
  let Qt := Real.toNNReal (1 - t) • Q₁ + Real.toNNReal t • Q₂
  have hQt : Qt ∈ measureConvexHull Pset :=
    convexComb_mem_measureConvexHull hQ₁ hQ₂ ⟨ht0.le, ht1.le⟩
  have hPQt := isProbabilityMeasure_of_mem_measureConvexHull hprob hQt
  have hint_mix : ∀ f : Ω → ℝ, Integrable f Q₁ → Integrable f Q₂ →
      ∫ ω, f ω ∂Qt = (1 - t) * ∫ ω, f ω ∂Q₁ + t * ∫ ω, f ω ∂Q₂ := by
    intro f hf₁ hf₂
    dsimp only [Qt]
    rw [integral_add_measure (μ := Real.toNNReal (1 - t) • Q₁) (ν := Real.toNNReal t • Q₂)
      (hf₁.smul_measure (by simp)) (hf₂.smul_measure (by simp)),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
      Real.coe_toNNReal _ (sub_nonneg.mpr ht1.le), Real.coe_toNNReal _ ht0.le]
  have hm_Qt : ∫ ω, X ω ∂Qt = μStar := by
    rw [hint_mix X (hXco.integrable hQ₁) (hXco.integrable hQ₂), h1t]
    change ((m₂ - μStar) / (m₂ - m₁)) * m₁ + t * m₂ = μStar
    dsimp only [t]
    calc
      (m₂ - μStar) / (m₂ - m₁) * m₁ + (μStar - m₁) / (m₂ - m₁) * m₂
        = ((m₂ - μStar) * m₁ + (μStar - m₁) * m₂) / (m₂ - m₁) := by ring
      _ = (μStar * (m₂ - m₁)) / (m₂ - m₁) := by ring
      _ = μStar := mul_div_cancel_right₀ μStar hdenom.ne'
  have hv_Qt : ∫ ω, (X ω - μStar) ^ 2 ∂Qt =
      (1 - t) * ∫ ω, (X ω - μStar) ^ 2 ∂Q₁ + t * ∫ ω, (X ω - μStar) ^ 2 ∂Q₂ :=
    hint_mix _ ((hXco.memLp hQ₁).sub (memLp_const μStar)).integrable_sq
      ((hXco.memLp hQ₂).sub (memLp_const μStar)).integrable_sq
  have hvar_Qt := integral_sub_sq_eq_variance_add (hXco.memLp hQt) μStar
  rw [hm_Qt, sub_self, sq, zero_mul, add_zero] at hvar_Qt
  have hSQt := hS Qt hQt
  nlinarith

/-- Right-shift perturbation contradiction when all `Q ∈ co(𝒫)` with `E_Q[X] ≤ μ*` satisfy
`E_Q[(X - μ*)^2] ≤ S`. -/
private theorem not_gt_sSup_variance_of_left_le {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) {μStar S : ℝ}
    (hμStar : μStar ∈ meanInterval Pset X)
    (heq : upperVariance Pset X = upperExpectation Pset (fun ω ↦ (X ω - μStar) ^ 2))
    (hS : ∀ Q ∈ measureConvexHull Pset, Var[X; Q] ≤ S)
    (hleft : ∀ Q ∈ measureConvexHull Pset,
      ∫ ω, X ω ∂Q ≤ μStar → ∫ ω, (X ω - μStar) ^ 2 ∂Q ≤ S) :
    upperVariance Pset X ≤ S := by
  by_contra hgt
  push Not at hgt
  have hlt_up : μStar < upperMean Pset X := by
    by_contra hge
    push Not at hge
    have hup_le : upperExpectation Pset (fun ω ↦ (X ω - μStar) ^ 2) ≤ S :=
      upperExpectation_le hPset fun P hP ↦
        hleft P (subset_measureConvexHull Pset hP)
          ((integral_mem_meanInterval hprob hX hP).2.trans hge)
    linarith
  let ε : ℝ := (upperVariance Pset X - S) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let r : ℝ := Real.sqrt ε
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hε
  have hr_sq : r ^ 2 = ε := Real.sq_sqrt hε.le
  let W : ℝ := upperMean Pset X - lowerMean Pset X
  have hW : 0 ≤ W := sub_nonneg.mpr (lowerMean_le_upperMean hPset hprob hX)
  let δ : ℝ := min (upperMean Pset X - μStar) (min (r / 2) (ε / (4 * (W + 1))))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    refine lt_min (by linarith) (lt_min (by linarith) ?_)
    exact div_pos hε (by linarith)
  have hδ_up : δ ≤ upperMean Pset X - μStar := min_le_left _ _
  have hδ_r : δ ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_W : δ ≤ ε / (4 * (W + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_sq : δ ^ 2 ≤ ε / 4 := by
    nlinarith [sq_nonneg (r / 2 - δ)]
  have hδW_bound : 2 * δ * W ≤ ε / 2 := by
    have h1 : δ * (4 * (W + 1)) ≤ ε := (le_div_iff₀ (by linarith)).mp hδ_W
    nlinarith
  have hδr_bound : δ * r ≤ ε / 2 := by nlinarith
  have hμ_new : μStar + δ ∈ meanInterval Pset X :=
    ⟨by linarith [hμStar.1], by linarith⟩
  have hdrop : upperExpectation Pset (fun ω ↦ (X ω - (μStar + δ)) ^ 2) ≤
      upperVariance Pset X - δ * r / 2 := by
    refine upperExpectation_le hPset fun P hP ↦ ?_
    have := hprob P hP
    have hmem := integral_mem_meanInterval hprob hX hP
    have hexp : ∫ ω, (X ω - (μStar + δ)) ^ 2 ∂P =
        ∫ ω, (X ω - μStar) ^ 2 ∂P - 2 * δ * (∫ ω, X ω ∂P - μStar) + δ ^ 2 := by
      rw [integral_sub_sq_eq_quadratic (hX.memLp hP) (μStar + δ),
        integral_sub_sq_eq_quadratic (hX.memLp hP) μStar]
      ring
    rw [hexp]
    by_cases hm_le : ∫ ω, X ω ∂P ≤ μStar
    · have h1 := hleft P (subset_measureConvexHull Pset hP) hm_le
      have h2 : μStar - ∫ ω, X ω ∂P ≤ W := by
        dsimp only [W]
        linarith [hmem.1, hμStar.2]
      have h3 : 2 * δ * (μStar - ∫ ω, X ω ∂P) ≤ 2 * δ * W := by nlinarith
      dsimp only [ε] at hδ_sq hδW_bound hδr_bound
      linarith
    · push Not at hm_le
      have hsub := hX.sub_const hprob μStar
      have hup_bound : ∫ ω, (X ω - μStar) ^ 2 ∂P ≤ upperVariance Pset X := by
        rw [heq]
        exact integral_le_upperExpectation hsub.bddAbove_sq hP
      by_cases hv_small : ∫ ω, (X ω - μStar) ^ 2 ∂P ≤ S + ε
      · dsimp only [ε] at hv_small hδ_sq hδr_bound
        nlinarith
      · push Not at hv_small
        have hvar_eq := integral_sub_sq_eq_variance_add (hX.memLp hP) μStar
        have hSP := hS P (subset_measureConvexHull Pset hP)
        have hdiff_sq : r ^ 2 < (∫ ω, X ω ∂P - μStar) ^ 2 := by linarith
        have hdiff_gt : r < ∫ ω, X ω ∂P - μStar := by
          nlinarith [sq_nonneg ((∫ ω, X ω ∂P - μStar) - r)]
        nlinarith
  have hlow_bdd : BddBelow ((fun v ↦ upperExpectation Pset (fun ω ↦ (X ω - v) ^ 2)) ''
      meanInterval Pset X) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact upperExpectation_sub_sq_nonneg hPset hprob hX v
  have hle_new : upperVariance Pset X ≤
      upperExpectation Pset (fun ω ↦ (X ω - (μStar + δ)) ^ 2) :=
    csInf_le hlow_bdd ⟨μStar + δ, hμ_new, rfl⟩
  have hδr_pos : 0 < δ * r / 2 := by positivity
  linarith

/-- Left-shift perturbation contradiction when all `Q ∈ co(𝒫)` with `μ* ≤ E_Q[X]` satisfy
`E_Q[(X - μ*)^2] ≤ S`. -/
private theorem not_gt_sSup_variance_of_right_le {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) {μStar S : ℝ}
    (hμStar : μStar ∈ meanInterval Pset X)
    (heq : upperVariance Pset X = upperExpectation Pset (fun ω ↦ (X ω - μStar) ^ 2))
    (hS : ∀ Q ∈ measureConvexHull Pset, Var[X; Q] ≤ S)
    (hright : ∀ Q ∈ measureConvexHull Pset,
      μStar ≤ ∫ ω, X ω ∂Q → ∫ ω, (X ω - μStar) ^ 2 ∂Q ≤ S) :
    upperVariance Pset X ≤ S := by
  by_contra hgt
  push Not at hgt
  have hgt_low : lowerMean Pset X < μStar := by
    by_contra hle
    push Not at hle
    have hup_le : upperExpectation Pset (fun ω ↦ (X ω - μStar) ^ 2) ≤ S :=
      upperExpectation_le hPset fun P hP ↦
        hright P (subset_measureConvexHull Pset hP)
          (hle.trans (integral_mem_meanInterval hprob hX hP).1)
    linarith
  let ε : ℝ := (upperVariance Pset X - S) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let r : ℝ := Real.sqrt ε
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hε
  have hr_sq : r ^ 2 = ε := Real.sq_sqrt hε.le
  let W : ℝ := upperMean Pset X - lowerMean Pset X
  have hW : 0 ≤ W := sub_nonneg.mpr (lowerMean_le_upperMean hPset hprob hX)
  let δ : ℝ := min (μStar - lowerMean Pset X) (min (r / 2) (ε / (4 * (W + 1))))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    refine lt_min (by linarith) (lt_min (by linarith) ?_)
    exact div_pos hε (by linarith)
  have hδ_low : δ ≤ μStar - lowerMean Pset X := min_le_left _ _
  have hδ_r : δ ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_W : δ ≤ ε / (4 * (W + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_sq : δ ^ 2 ≤ ε / 4 := by
    nlinarith [sq_nonneg (r / 2 - δ)]
  have hδW_bound : 2 * δ * W ≤ ε / 2 := by
    have h1 : δ * (4 * (W + 1)) ≤ ε := (le_div_iff₀ (by linarith)).mp hδ_W
    nlinarith
  have hδr_bound : δ * r ≤ ε / 2 := by nlinarith
  have hμ_new : μStar - δ ∈ meanInterval Pset X :=
    ⟨by linarith, by linarith [hμStar.2]⟩
  have hdrop : upperExpectation Pset (fun ω ↦ (X ω - (μStar - δ)) ^ 2) ≤
      upperVariance Pset X - δ * r / 2 := by
    refine upperExpectation_le hPset fun P hP ↦ ?_
    have := hprob P hP
    have hmem := integral_mem_meanInterval hprob hX hP
    have hexp : ∫ ω, (X ω - (μStar - δ)) ^ 2 ∂P =
        ∫ ω, (X ω - μStar) ^ 2 ∂P + 2 * δ * (∫ ω, X ω ∂P - μStar) + δ ^ 2 := by
      rw [integral_sub_sq_eq_quadratic (hX.memLp hP) (μStar - δ),
        integral_sub_sq_eq_quadratic (hX.memLp hP) μStar]
      ring
    rw [hexp]
    by_cases hm_ge : μStar ≤ ∫ ω, X ω ∂P
    · have h1 := hright P (subset_measureConvexHull Pset hP) hm_ge
      have h2 : ∫ ω, X ω ∂P - μStar ≤ W := by
        dsimp only [W]
        linarith [hmem.2, hμStar.1]
      have h3 : 2 * δ * (∫ ω, X ω ∂P - μStar) ≤ 2 * δ * W := by nlinarith
      dsimp only [ε] at hδ_sq hδW_bound hδr_bound
      linarith
    · push Not at hm_ge
      have hsub := hX.sub_const hprob μStar
      have hup_bound : ∫ ω, (X ω - μStar) ^ 2 ∂P ≤ upperVariance Pset X := by
        rw [heq]
        exact integral_le_upperExpectation hsub.bddAbove_sq hP
      by_cases hv_small : ∫ ω, (X ω - μStar) ^ 2 ∂P ≤ S + ε
      · dsimp only [ε] at hv_small hδ_sq hδr_bound
        nlinarith
      · push Not at hv_small
        have hvar_eq := integral_sub_sq_eq_variance_add (hX.memLp hP) μStar
        have hSP := hS P (subset_measureConvexHull Pset hP)
        have hdiff_sq : r ^ 2 < (μStar - ∫ ω, X ω ∂P) ^ 2 := by
          have : (∫ ω, X ω ∂P - μStar) ^ 2 = (μStar - ∫ ω, X ω ∂P) ^ 2 := by ring
          linarith
        have hdiff_gt : r < μStar - ∫ ω, X ω ∂P := by
          nlinarith [sq_nonneg ((μStar - ∫ ω, X ω ∂P) - r)]
        nlinarith
  have hlow_bdd : BddBelow ((fun v ↦ upperExpectation Pset (fun ω ↦ (X ω - v) ^ 2)) ''
      meanInterval Pset X) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact upperExpectation_sub_sq_nonneg hPset hprob hX v
  have hle_new : upperVariance Pset X ≤
      upperExpectation Pset (fun ω ↦ (X ω - (μStar - δ)) ^ 2) :=
    csInf_le hlow_bdd ⟨μStar - δ, hμ_new, rfl⟩
  have hδr_pos : 0 < δ * r / 2 := by positivity
  linarith

/-- **Theorem 2.3 (i) (Variance Envelope Theorem — Upper Variance)** (`\label{vpt}`,
`variance.tex:206`): for a random variable `X` on `(Ω, ℱ, 𝔼^𝒫)` with `𝔼^𝒫[X^2] < ∞`,
`V̄(X) = sup_{P ∈ co(𝒫)} V_P(X)`. -/
theorem upperVariance_eq_sSup_measureConvexHull {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    upperVariance Pset X = sSup ((fun Q ↦ Var[X; Q]) '' measureConvexHull Pset) := by
  let S : ℝ := sSup ((fun Q ↦ Var[X; Q]) '' measureConvexHull Pset)
  have hbddS : BddAbove ((fun Q ↦ Var[X; Q]) '' measureConvexHull Pset) :=
    bddAbove_variance_measureConvexHull hprob hX
  have hS : ∀ Q ∈ measureConvexHull Pset, Var[X; Q] ≤ S := fun Q hQ ↦
    le_csSup hbddS ⟨Q, hQ, rfl⟩
  have hXco := hasFiniteUpperSecondMoment_measureConvexHull hX
  have hprobco : ∀ Q ∈ measureConvexHull Pset, IsProbabilityMeasure Q := fun Q hQ ↦
    isProbabilityMeasure_of_mem_measureConvexHull hprob hQ
  refine le_antisymm ?_ ?_
  · obtain ⟨μStar, ⟨hμStar, heq⟩, _⟩ := existsUnique_upperVariance_minimizer hPset hprob hX
    have hno := not_both_sides_gt_sSup_variance hprob hX μStar S hS
    by_cases hex_left : ∃ Q₁ ∈ measureConvexHull Pset,
        ∫ ω, X ω ∂Q₁ ≤ μStar ∧ S < ∫ ω, (X ω - μStar) ^ 2 ∂Q₁
    · have hright : ∀ Q ∈ measureConvexHull Pset,
          μStar ≤ ∫ ω, X ω ∂Q → ∫ ω, (X ω - μStar) ^ 2 ∂Q ≤ S := by
        intro Q hQ hm
        by_contra hgt
        push Not at hgt
        exact hno ⟨hex_left, ⟨Q, hQ, hm, hgt⟩⟩
      exact not_gt_sSup_variance_of_right_le hPset hprob hX hμStar heq hS hright
    · push Not at hex_left
      exact not_gt_sSup_variance_of_left_le hPset hprob hX hμStar heq hS hex_left
  · refine le_csInf ((nonempty_meanInterval hPset hprob hX).image _) ?_
    rintro _ ⟨μ, _, rfl⟩
    refine csSup_le ((measureConvexHull_nonempty_iff.mpr hPset).image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have := hprobco Q hQ
    have hsub := hX.sub_const hprob μ
    have hint_sub : ∀ P ∈ Pset, Integrable (fun ω ↦ (X ω - μ) ^ 2) P := fun P hP ↦ by
      have := hprob P hP
      exact hsub.integrable_sq hP
    calc
      Var[X; Q] ≤ ∫ ω, (X ω - μ) ^ 2 ∂Q := variance_le_integral_sub_sq (hXco.memLp hQ) μ
      _ ≤ upperExpectation (measureConvexHull Pset) (fun ω ↦ (X ω - μ) ^ 2) :=
          integral_le_upperExpectation (hXco.sub_const hprobco μ).bddAbove_sq hQ
      _ = upperExpectation Pset (fun ω ↦ (X ω - μ) ^ 2) :=
          upperExpectation_measureConvexHull hPset hint_sub hsub.bddAbove_sq

/-- **Theorem 2.3 (ii), Part 1 (Variance Envelope Theorem — Lower Variance over `co(𝒫)`)**
(`\label{vpt}`, `variance.tex:207`): `V̲(X) = inf_{P ∈ co(𝒫)} V_P(X)`. -/
theorem lowerVariance_eq_sInf_measureConvexHull {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    lowerVariance Pset X = sInf ((fun Q ↦ Var[X; Q]) '' measureConvexHull Pset) := by
  have hXco := hasFiniteUpperSecondMoment_measureConvexHull hX
  have hprobco : ∀ Q ∈ measureConvexHull Pset, IsProbabilityMeasure Q := fun Q hQ ↦
    isProbabilityMeasure_of_mem_measureConvexHull hprob hQ
  refine le_antisymm ?_ ?_
  · refine le_csInf ((measureConvexHull_nonempty_iff.mpr hPset).image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have := hprobco Q hQ
    let μQ := ∫ ω, X ω ∂Q
    have hμQ : μQ ∈ meanInterval Pset X :=
      integral_mem_meanInterval_of_mem_measureConvexHull hPset hprob hX hQ
    have hlow_bdd : BddBelow ((fun v ↦ lowerExpectation Pset (fun ω ↦ (X ω - v) ^ 2)) ''
        meanInterval Pset X) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      dsimp only
      rw [lowerExpectation_eq_sInf]
      refine le_csInf (hPset.image _) ?_
      rintro _ ⟨P, _, rfl⟩
      exact integral_nonneg fun _ ↦ sq_nonneg _
    have hle1 : lowerVariance Pset X ≤ lowerExpectation Pset (fun ω ↦ (X ω - μQ) ^ 2) :=
      csInf_le hlow_bdd ⟨μQ, hμQ, rfl⟩
    have hle2 : lowerExpectation Pset (fun ω ↦ (X ω - μQ) ^ 2) ≤ ∫ ω, (X ω - μQ) ^ 2 ∂Q := by
      have hsub := hX.sub_const hprob μQ
      have hintNeg : ∀ P ∈ Pset, Integrable (fun ω ↦ -((X ω - μQ) ^ 2)) P := fun P hP ↦ by
        have := hprob P hP
        exact (hsub.integrable_sq hP).neg
      have hbddNeg : BddAbove ((fun P ↦ ∫ ω, -((X ω - μQ) ^ 2) ∂P) '' Pset) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨P, _, rfl⟩
        dsimp only
        rw [integral_neg]
        exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [lowerExpectation_apply,
        ← upperExpectation_measureConvexHull hPset hintNeg hbddNeg,
        ← lowerExpectation_apply, lowerExpectation_eq_sInf]
      have hbddQ : BddBelow ((fun R ↦ ∫ ω, (X ω - μQ) ^ 2 ∂R) '' measureConvexHull Pset) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨R, _, rfl⟩
        exact integral_nonneg fun _ ↦ sq_nonneg _
      exact csInf_le hbddQ ⟨Q, hQ, rfl⟩
    have hvar : ∫ ω, (X ω - μQ) ^ 2 ∂Q = Var[X; Q] := by
      rw [integral_sub_sq_eq_variance_add (hXco.memLp hQ) μQ]
      dsimp only [μQ]
      ring
    linarith
  · refine le_csInf ((nonempty_meanInterval hPset hprob hX).image _) ?_
    rintro _ ⟨μ, _, rfl⟩
    dsimp only
    rw [lowerExpectation_eq_sInf]
    refine le_csInf (hPset.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have := hprob P hP
    exact (csInf_le bddBelow_variance_set ⟨P, subset_measureConvexHull Pset hP, rfl⟩).trans
      (variance_le_integral_sub_sq (hX.memLp hP) μ)

/-- **Theorem 2.3 (ii), Part 2 (Variance Envelope Theorem — Lower Variance over `𝒫`)**
(`\label{vpt}`, `variance.tex:207`): `V̲(X) = inf_{P ∈ 𝒫} V_P(X)`. -/
theorem lowerVariance_eq_sInf {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    lowerVariance Pset X = sInf ((fun P ↦ Var[X; P]) '' Pset) := by
  rw [lowerVariance_eq_sInf_measureConvexHull hPset hprob hX]
  refine le_antisymm ?_ ?_
  · refine le_csInf (hPset.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    exact csInf_le bddBelow_variance_set ⟨P, subset_measureConvexHull Pset hP, rfl⟩
  · refine le_csInf ((measureConvexHull_nonempty_iff.mpr hPset).image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have := isProbabilityMeasure_of_mem_measureConvexHull hprob hQ
    have hXco := hasFiniteUpperSecondMoment_measureConvexHull hX
    calc
      sInf ((fun P ↦ Var[X; P]) '' Pset)
        ≤ lowerExpectation Pset (fun ω ↦ (X ω - ∫ x, X x ∂Q) ^ 2) := by
          rw [lowerExpectation_eq_sInf]
          refine le_csInf (hPset.image _) ?_
          rintro _ ⟨P, hP, rfl⟩
          have := hprob P hP
          exact (csInf_le bddBelow_variance_set ⟨P, hP, rfl⟩).trans
            (variance_le_integral_sub_sq (hX.memLp hP) _)
      _ ≤ Var[X; Q] := by
          have hsub := hX.sub_const hprob (∫ x, X x ∂Q)
          have hintNeg : ∀ P ∈ Pset, Integrable (fun ω ↦ -((X ω - ∫ x, X x ∂Q) ^ 2)) P :=
            fun P hP ↦ by
              have := hprob P hP
              exact (hsub.integrable_sq hP).neg
          have hbddNeg : BddAbove ((fun P ↦ ∫ ω, -((X ω - ∫ x, X x ∂Q) ^ 2) ∂P) '' Pset) := by
            refine ⟨0, ?_⟩
            rintro _ ⟨P, _, rfl⟩
            dsimp only
            rw [integral_neg]
            exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _)
          have hleQ : lowerExpectation Pset (fun ω ↦ (X ω - ∫ x, X x ∂Q) ^ 2) ≤
              ∫ ω, (X ω - ∫ x, X x ∂Q) ^ 2 ∂Q := by
            rw [lowerExpectation_apply,
              ← upperExpectation_measureConvexHull hPset hintNeg hbddNeg,
              ← lowerExpectation_apply, lowerExpectation_eq_sInf]
            have hbddQ : BddBelow ((fun R ↦ ∫ ω, (X ω - ∫ x, X x ∂Q) ^ 2 ∂R) ''
                measureConvexHull Pset) := by
              refine ⟨0, ?_⟩
              rintro _ ⟨R, _, rfl⟩
              exact integral_nonneg fun _ ↦ sq_nonneg _
            exact csInf_le hbddQ ⟨Q, hQ, rfl⟩
          have hvar : ∫ ω, (X ω - ∫ x, X x ∂Q) ^ 2 ∂Q = Var[X; Q] := by
            rw [integral_sub_sq_eq_variance_add (hXco.memLp hQ) (∫ x, X x ∂Q)]
            ring
          linarith

end VarianceEnvelopeTheorem

section GaussianMixtureWitness

/-- Bull-market Gaussian distribution `N(0.1, 0.4)` from Example 2.5 (`\label{em1}`,
`variance.tex:236`). -/
noncomputable def bullGaussian : Measure ℝ := gaussianReal (1 / 10) (2 / 5)

/-- Bear-market Gaussian distribution `N(-0.1, 0.4)` from Example 2.5 (`\label{em1}`,
`variance.tex:236`). -/
noncomputable def bearGaussian : Measure ℝ := gaussianReal (-1 / 10) (2 / 5)

/-- Equal-weight mixture `P* = (1/2) P₁ + (1/2) P₂` from Example 2.5 (`\label{em1}`,
`variance.tex:238`). -/
noncomputable def midpointGaussianMixture : Measure ℝ :=
  (1 / 2 : ℝ≥0) • bullGaussian + (1 / 2 : ℝ≥0) • bearGaussian

theorem midpointGaussianMixture_mem_measureConvexHull :
    midpointGaussianMixture ∈
      measureConvexHull ({bullGaussian, bearGaussian} : Set (Measure ℝ)) := by
  refine ⟨2, fun _ ↦ (1 / 2 : ℝ≥0), ![bullGaussian, bearGaussian], ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_two]
  · intro i
    fin_cases i <;> simp
  · simp [midpointGaussianMixture, Fin.sum_univ_two]

/-- Variance under `P* = (1/2)(P₁ + P₂)` equals `0.41` (`variance.tex:237`). -/
theorem variance_id_midpointGaussianMixture :
    Var[id; midpointGaussianMixture] = 41 / 100 := by
  have hP1 : IsProbabilityMeasure bullGaussian := instIsProbabilityMeasureGaussianReal _ _
  have hP2 : IsProbabilityMeasure bearGaussian := instIsProbabilityMeasureGaussianReal _ _
  have hX1 : MemLp (fun x : ℝ ↦ x) 2 bullGaussian := memLp_id_gaussianReal 2
  have hX2 : MemLp (fun x : ℝ ↦ x) 2 bearGaussian := memLp_id_gaussianReal 2
  have hmem : midpointGaussianMixture ∈
      measureConvexHull ({bullGaussian, bearGaussian} : Set (Measure ℝ)) :=
    midpointGaussianMixture_mem_measureConvexHull
  have hPstar : IsProbabilityMeasure midpointGaussianMixture := by
    refine isProbabilityMeasure_of_mem_measureConvexHull ?_ hmem
    rintro P (rfl | rfl) <;> assumption
  have hXstar : MemLp (id : ℝ → ℝ) 2 midpointGaussianMixture :=
    (hX1.smul_measure (by simp)).add_measure (hX2.smul_measure (by simp))
  have hm1 : ∫ x : ℝ, x ∂bullGaussian = 1 / 10 := integral_id_gaussianReal
  have hm2 : ∫ x : ℝ, x ∂bearGaussian = -1 / 10 := integral_id_gaussianReal
  have hv1 : Var[id; bullGaussian] = 2 / 5 := by simp [bullGaussian]
  have hv2 : Var[id; bearGaussian] = 2 / 5 := by simp [bearGaussian]
  have hv1' : Var[fun x : ℝ ↦ x; bullGaussian] = 2 / 5 := by simp [bullGaussian]
  have hv2' : Var[fun x : ℝ ↦ x; bearGaussian] = 2 / 5 := by simp [bearGaussian]
  have hk1 : ∫ x : ℝ, x ^ 2 ∂bullGaussian = 41 / 100 := by
    have h0 := integral_sub_sq_eq_variance_add hX1 0
    simp only [sub_zero] at h0
    rw [hm1, hv1'] at h0
    linarith
  have hk2 : ∫ x : ℝ, x ^ 2 ∂bearGaussian = 41 / 100 := by
    have h0 := integral_sub_sq_eq_variance_add hX2 0
    simp only [sub_zero] at h0
    rw [hm2, hv2'] at h0
    linarith
  have hm_star : ∫ x : ℝ, x ∂midpointGaussianMixture = 0 := by
    dsimp only [midpointGaussianMixture]
    rw [integral_add_measure (μ := (1 / 2 : ℝ≥0) • bullGaussian)
        (ν := (1 / 2 : ℝ≥0) • bearGaussian)
        ((hX1.integrable one_le_two).smul_measure (by simp))
        ((hX2.integrable one_le_two).smul_measure (by simp)),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, hm1, hm2]
    norm_num
  have hk_star : ∫ x : ℝ, x ^ 2 ∂midpointGaussianMixture = 41 / 100 := by
    dsimp only [midpointGaussianMixture]
    rw [integral_add_measure (μ := (1 / 2 : ℝ≥0) • bullGaussian)
        (ν := (1 / 2 : ℝ≥0) • bearGaussian)
        (hX1.integrable_sq.smul_measure (by simp))
        (hX2.integrable_sq.smul_measure (by simp)),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, hk1, hk2]
    norm_num
  have h0 := integral_sub_sq_eq_variance_add hXstar 0
  simp only [id_eq, sub_zero] at h0
  rw [hm_star, hk_star] at h0
  linarith

/-- **Example 2.5 — Upper and lower variances of two Gaussians** (`\label{em1}`,
`variance.tex:235-240`): for `X ~ N(0.1, 0.4)` under `P₁` and `X ~ N(-0.1, 0.4)` under `P₂`,
`V̄(X) = 0.41 > 0.4 = max {V_{P₁}(X), V_{P₂}(X)}` and `V̲(X) = 0.4 = V_{P₁}(X) = V_{P₂}(X)`. -/
theorem gaussianExample_upper_and_lower_variance :
    let Pset : Set (Measure ℝ) := {bullGaussian, bearGaussian}
    upperVariance Pset id = 41 / 100 ∧
      lowerVariance Pset id = 2 / 5 ∧
      max Var[id; bullGaussian] Var[id; bearGaussian] < upperVariance Pset id := by
  intro Pset
  have hPset : Pset.Nonempty := ⟨bullGaussian, by simp [Pset]⟩
  have hprob : ∀ P ∈ Pset, IsProbabilityMeasure P := by
    rintro P (rfl | rfl) <;> exact instIsProbabilityMeasureGaussianReal _ _
  have hX : HasFiniteUpperSecondMoment Pset id := by
    refine ⟨?_, ?_⟩
    · rintro P (rfl | rfl) <;> exact memLp_id_gaussianReal 2
    · exact (((Set.finite_singleton _).insert _).image _).bddAbove
  have hm1 : ∫ x : ℝ, x ∂bullGaussian = 1 / 10 := integral_id_gaussianReal
  have hm2 : ∫ x : ℝ, x ∂bearGaussian = -1 / 10 := integral_id_gaussianReal
  have hv1 : Var[id; bullGaussian] = 2 / 5 := by simp [bullGaussian]
  have hv2 : Var[id; bearGaussian] = 2 / 5 := by simp [bearGaussian]
  have hk1 : ∫ x : ℝ, x ^ 2 ∂bullGaussian = 41 / 100 := by
    have h0 := integral_sub_sq_eq_variance_add
      (memLp_id_gaussianReal (μ := 1 / 10) (v := 2 / 5) 2) 0
    simp only [id_eq, sub_zero] at h0
    change ∫ x : ℝ, x ^ 2 ∂bullGaussian =
      Var[id; bullGaussian] + (∫ x : ℝ, x ∂bullGaussian) ^ 2 at h0
    rw [hm1, hv1] at h0
    linarith
  have hk2 : ∫ x : ℝ, x ^ 2 ∂bearGaussian = 41 / 100 := by
    have h0 := integral_sub_sq_eq_variance_add
      (memLp_id_gaussianReal (μ := -1 / 10) (v := 2 / 5) 2) 0
    simp only [id_eq, sub_zero] at h0
    change ∫ x : ℝ, x ^ 2 ∂bearGaussian =
      Var[id; bearGaussian] + (∫ x : ℝ, x ∂bearGaussian) ^ 2 at h0
    rw [hm2, hv2] at h0
    linarith
  have hup : upperVariance Pset id = 41 / 100 := by
    refine le_antisymm ?_ ?_
    · have h0_mem : (0 : ℝ) ∈ meanInterval Pset id := by
        rw [mem_meanInterval_iff, lowerMean_def, upperMean_def, lowerExpectation_eq_sInf,
          upperExpectation_apply]
        have hlow_zero : sInf ((fun P ↦ ∫ ω : ℝ, id ω ∂P) '' Pset) ≤ 0 :=
          (csInf_le (hX.bddBelow_integral hprob) ⟨bearGaussian, by simp [Pset], hm2⟩).trans
            (by norm_num)
        have hup_zero : 0 ≤ sSup ((fun P ↦ ∫ ω : ℝ, id ω ∂P) '' Pset) :=
          (by norm_num : (0 : ℝ) ≤ 1 / 10).trans
            (le_csSup (hX.bddAbove_integral hprob) ⟨bullGaussian, by simp [Pset], hm1⟩)
        exact ⟨hlow_zero, hup_zero⟩
      have hlow_bdd : BddBelow ((fun v ↦ upperExpectation Pset (fun ω ↦ (id ω - v) ^ 2)) ''
          meanInterval Pset id) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨v, _, rfl⟩
        exact upperExpectation_sub_sq_nonneg hPset hprob hX v
      calc
        upperVariance Pset id
          ≤ upperExpectation Pset (fun ω ↦ (id ω - 0) ^ 2) := csInf_le hlow_bdd ⟨0, h0_mem, rfl⟩
        _ ≤ 41 / 100 := by
            refine upperExpectation_le hPset ?_
            rintro P (rfl | rfl) <;> simp [hk1, hk2]
    · rw [upperVariance_eq_sSup_measureConvexHull hPset hprob hX,
        ← variance_id_midpointGaussianMixture]
      exact le_csSup (bddAbove_variance_measureConvexHull hprob hX)
        ⟨midpointGaussianMixture, midpointGaussianMixture_mem_measureConvexHull, rfl⟩
  have hlow : lowerVariance Pset id = 2 / 5 := by
    rw [lowerVariance_eq_sInf hPset hprob hX]
    refine le_antisymm ?_ ?_
    · exact csInf_le bddBelow_variance_set ⟨bullGaussian, by simp [Pset], hv1⟩
    · refine le_csInf (hPset.image _) ?_
      rintro _ ⟨P, (rfl | rfl), rfl⟩ <;> linarith [hv1, hv2]
  refine ⟨hup, hlow, ?_⟩
  rw [hup, hv1, hv2]
  norm_num

end GaussianMixtureWitness

end Papers.arxiv_2311_12413
