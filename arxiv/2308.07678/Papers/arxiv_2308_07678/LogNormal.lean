module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Peng Lu, Qian-Qian Zhou,
   Xing-Wang Zhou, "The infimum values of the probability functions for some infinitely
   divisible distributions motivated by Chv\'{a}tal's theorem", arXiv:2308.07678,
   https://arxiv.org/abs/2308.07678. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Infimum Exceedance Probability for Log-Normal Distributions

This module formalizes Section 3.1 (Log-normal distribution) of Ze-Chun Hu, Peng Lu,
Qian-Qian Zhou, and Xing-Wang Zhou, *"The infimum values of the probability functions for some
infinitely divisible distributions motivated by Chv\'{a}tal's theorem"* (`arXiv:2308.07678`),
under standard Lean axioms.

For a log-normal random variable `X` with log-mean `\mu \in \mathbb{R}` and log-variance
`\sigma^2` (`\sigma > 0`), its expectation is `\mathrm{E}[X] = \exp(\mu + \sigma^2 / 2)` and,
for every `\kappa > 0`, the exceedance probability `\mathrm{P}(X \le \kappa \mathrm{E}[X])` reduces
to `\Phi(\log \kappa / \sigma + \sigma / 2)`, independent of `\mu`, where `\Phi` denotes the
standard Gaussian cumulative distribution function.

Depending on `\kappa`:
* When `0 < \kappa \le 1`, the reduced function
  `\sigma \mapsto \Phi(\log \kappa / \sigma + \sigma / 2)` is strictly increasing on `(0, \infty)`,
  so its infimum is attained in the right-hand limit `\sigma \to 0^+` and equals `0` if
  `\kappa < 1` and `1 / 2` if `\kappa = 1`.
* When `\kappa > 1`, the reduced function is strictly decreasing on `(0, \sqrt{2 \log \kappa}]`
  and strictly increasing on `[\sqrt{2 \log \kappa}, \infty)`, attaining its unique global
  minimum `\Phi(\sqrt{2 \log \kappa}) > 1 / 2` at `\sigma = \sqrt{2 \log \kappa}`.

## Main declarations

* `Papers.arxiv_2308_07678.logNormalAuxFn` and `Papers.arxiv_2308_07678.logNormalProbFn` — the
  auxiliary exponent function `\log \kappa / \sigma + \sigma / 2` and the reduced standard
  Gaussian probability function `\Phi(\log \kappa / \sigma + \sigma / 2)`.
* `Papers.arxiv_2308_07678.logNormal_prob_le_mul_expectation`,
  `Papers.arxiv_2308_07678.hasLaw_logNormal_prob_le_mul_expectation`, and
  `Papers.arxiv_2308_07678.sInf_logNormal_prob_eq_sInf_logNormalProbFn` — reduction of
  `\mathrm{P}(X \le \kappa \mathrm{E}[X])` and its infimum over `(\mu, \sigma)` to
  `logNormalProbFn`.
* `Papers.arxiv_2308_07678.logNormalProbFn_strictMonoOn_of_le_one`,
  `Papers.arxiv_2308_07678.logNormalProbFn_tendsto_nhdsGT_zero_of_le_one`,
  `Papers.arxiv_2308_07678.sInf_logNormalProbFn_of_le_one`, and
  `Papers.arxiv_2308_07678.sInf_logNormal_prob_of_le_one` — monotonicity, right-hand limit at
  zero, and infimum evaluation for `0 < \kappa \le 1`.
* `Papers.arxiv_2308_07678.logNormalProbFn_strictAntiOn_Ioc_of_gt_one`,
  `Papers.arxiv_2308_07678.logNormalProbFn_strictMonoOn_Ici_of_gt_one`,
  `Papers.arxiv_2308_07678.isMinOn_logNormalProbFn`,
  `Papers.arxiv_2308_07678.logNormalProbFn_min_lt`,
  `Papers.arxiv_2308_07678.logNormalProbFn_min_eq`,
  `Papers.arxiv_2308_07678.logNormalProbFn_min_gt_half`,
  `Papers.arxiv_2308_07678.sInf_logNormalProbFn_of_gt_one`, and
  `Papers.arxiv_2308_07678.sInf_logNormal_prob_of_gt_one` — piecewise monotonicity, global
  minimum, strict lower bound `1 / 2`, and infimum evaluation for `\kappa > 1`.

## Source correspondence

Formalizes Section 3.1 (Log-normal distribution) of `arXiv:2308.07678` (`main.tex`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal Topology

namespace Papers.arxiv_2308_07678

/-! ### Auxiliary and reduced probability functions -/

/-- Auxiliary exponent function `h_κ(σ) = log κ / σ + σ / 2` appearing in the log-normal
exceedance probability. -/
def logNormalAuxFn (κ σ : ℝ) : ℝ :=
  Real.log κ / σ + σ / 2

/-- Defining identity for `logNormalAuxFn`. -/
theorem logNormalAuxFn_def (κ σ : ℝ) :
    logNormalAuxFn κ σ = Real.log κ / σ + σ / 2 :=
  rfl

/-- Reduced probability function `g_κ(σ) = Φ(log κ / σ + σ / 2)` for the log-normal family,
where `Φ` is the standard Gaussian cumulative distribution function. -/
def logNormalProbFn (κ σ : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (logNormalAuxFn κ σ)

/-- Defining identity for `logNormalProbFn`. -/
theorem logNormalProbFn_def (κ σ : ℝ) :
    logNormalProbFn κ σ = cdf (gaussianReal 0 1) (logNormalAuxFn κ σ) :=
  rfl

/-! ### Probabilistic reduction and measure bridges -/

/-- For a log-normal law with log-mean `μ` and log-variance `σ ^ 2` (`σ > 0`), the probability
of not exceeding `κ` times the expectation (`κ > 0`) equals `logNormalProbFn κ σ` and is
independent of `μ`. -/
theorem logNormal_prob_le_mul_expectation (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    cdf (logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩)
      (κ * ∫ y, y ∂logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) = logNormalProbFn κ σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have hv0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change σ ^ 2 = 0 at hv0
    exact hσ.ne' (sq_eq_zero_iff.mp hv0)
  have hint : ∫ y, y ∂logNormalMeasure μ v = Real.exp (μ + σ ^ 2 / 2) :=
    integral_id_logNormalMeasure μ v
  have hx : 0 < κ * Real.exp (μ + σ ^ 2 / 2) := mul_pos hκ (Real.exp_pos _)
  rw [hint, cdf_logNormalMeasure_eq μ hv, ite_eq_right (not_le.mpr hx),
    logNormalProbFn_def, logNormalAuxFn_def, cdf_gaussianReal_zero_one]
  congr 2
  rw [Real.log_mul hκ.ne' (Real.exp_ne_zero _), Real.log_exp]
  have hsqrt : √(2 * (v : ℝ)) = √2 * σ := by
    change √(2 * σ ^ 2) = √2 * σ
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]
  rw [hsqrt]
  have hσne : σ ≠ 0 := hσ.ne'
  have harg : (Real.log κ + (μ + σ ^ 2 / 2) - μ) / (√2 * σ) =
      (Real.log κ / σ + σ / 2) / √2 := by
    rw [mul_comm √2 σ, ← div_div]
    congr 1
    field_simp
    ring
  rw [harg]

/-- Random-variable formulation of the log-normal exceedance identity: if `X` has a log-normal
law with parameters `μ` and `σ ^ 2` (`σ > 0`) under `P`, then for `κ > 0` the probability
`P(X ≤ κ E[X])` equals `logNormalProbFn κ σ`. -/
theorem hasLaw_logNormal_prob_le_mul_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hX : HasLaw X (logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    P.real {ω | X ω ≤ κ * ∫ ω', X ω' ∂P} = logNormalProbFn κ σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change HasLaw X (logNormalMeasure μ v) P at hX
  rw [hX.integral_eq]
  set c : ℝ := κ * ∫ y, y ∂logNormalMeasure μ v
  rw [hX.measureReal_eq (p := fun y : ℝ => y ≤ c) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real (logNormalMeasure μ v) c]
  exact logNormal_prob_le_mul_expectation μ hσ hκ

/-- Reduction of the infimum over all log-normal parameters `(μ, σ)` with `σ > 0` to the
one-parameter infimum of `logNormalProbFn κ` over `σ ∈ (0, ∞)`. -/
theorem sInf_logNormal_prob_eq_sInf_logNormalProbFn {κ : ℝ} (hκ : 0 < κ) :
    sInf {p : ℝ | ∃ μ : ℝ, ∃ σ > 0,
      p = cdf (logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩)
        (κ * ∫ y, y ∂logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩)} =
      sInf (logNormalProbFn κ '' Set.Ioi 0) := by
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨μ, σ, hσ, rfl⟩
    exact ⟨σ, hσ, (logNormal_prob_le_mul_expectation μ hσ hκ).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨0, σ, hσ, (logNormal_prob_le_mul_expectation 0 hσ hκ).symm⟩

/-! ### Private algebraic and order helpers -/

private lemma logNormalAuxFn_sub (κ σ₁ σ₂ : ℝ) (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) :
    logNormalAuxFn κ σ₂ - logNormalAuxFn κ σ₁ =
      (σ₂ - σ₁) * (σ₁ * σ₂ - 2 * Real.log κ) / (2 * σ₁ * σ₂) := by
  rw [logNormalAuxFn_def, logNormalAuxFn_def]
  field_simp
  ring

private lemma sInf_image_Ioi_zero_eq_of_strictMonoOn {f : ℝ → ℝ} {L : ℝ}
    (hmono : StrictMonoOn f (Set.Ioi 0))
    (htend : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L)) :
    sInf (f '' Set.Ioi 0) = L := by
  have hlower : ∀ y ∈ f '' Set.Ioi 0, L ≤ y := by
    rintro y ⟨σ, hσ : 0 < σ, rfl⟩
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hσ] with t ht
    exact (hmono ht.1 hσ ht.2).le
  refine le_antisymm ?_ (le_csInf ⟨f 1, 1, one_pos, rfl⟩ hlower)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hmem : f ⁻¹' Set.Iio (L + ε) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    htend (Iio_mem_nhds (lt_add_of_pos_right L hε))
  obtain ⟨σ, hσ_lt, hσ_pos⟩ := Filter.nonempty_of_mem (inter_mem hmem self_mem_nhdsWithin)
  exact (csInf_le ⟨L, hlower⟩ ⟨σ, hσ_pos, rfl⟩).trans (le_of_lt hσ_lt)

/-! ### Case `0 < κ ≤ 1` -/

/-- For `0 < κ ≤ 1`, `logNormalProbFn κ` is strictly increasing on `(0, ∞)`. -/
theorem logNormalProbFn_strictMonoOn_of_le_one {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    StrictMonoOn (logNormalProbFn κ) (Set.Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ h₁₂
  have hlog : Real.log κ ≤ 0 := Real.log_nonpos hκ₀.le hκ₁
  have hnum : 0 < σ₁ * σ₂ - 2 * Real.log κ := by nlinarith [hσ₁.out, hσ₂.out]
  have hdiff : 0 < logNormalAuxFn κ σ₂ - logNormalAuxFn κ σ₁ := by
    rw [logNormalAuxFn_sub κ σ₁ σ₂ hσ₁.out.ne' hσ₂.out.ne']
    have hσ₁' : 0 < σ₁ := hσ₁
    have hσ₂' : 0 < σ₂ := hσ₂
    positivity
  exact strictMono_cdf_gaussianReal 0 one_ne_zero (sub_pos.mp hdiff)

/-- For `0 < κ < 1`, `logNormalProbFn κ σ` converges to `0` as `σ → 0⁺`. -/
theorem logNormalProbFn_tendsto_nhdsGT_zero_of_lt_one {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    Filter.Tendsto (logNormalProbFn κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlog : Real.log κ < 0 := Real.log_neg hκ₀ hκ₁
  have hinv : Tendsto (fun σ : ℝ => (-Real.log κ) * σ⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_const_mul_atTop_of_pos (neg_pos.mpr hlog)).2 tendsto_inv_nhdsGT_zero
  have hdiv : Tendsto (fun σ : ℝ => Real.log κ / σ)
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp hinv
    refine hneg.congr fun σ => ?_
    simp only [Function.comp_apply, div_eq_mul_inv]
    ring
  have haux : Tendsto (logNormalAuxFn κ) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
    refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (1 / 2) hdiv)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
    rw [logNormalAuxFn_def]
    linarith [hσ.2]
  exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp haux

/-- For `κ = 1`, `logNormalProbFn 1 σ` converges to `1 / 2` as `σ → 0⁺`. -/
theorem logNormalProbFn_tendsto_nhdsGT_zero_one :
    Filter.Tendsto (logNormalProbFn 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  have hhalf : Tendsto (fun σ : ℝ => σ / 2) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hc : ContinuousAt (fun σ : ℝ => σ / 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)) ≤ 𝓝 0)
  have haux : Tendsto (logNormalAuxFn 1) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine hhalf.congr fun σ => ?_
    simp [logNormalAuxFn_def]
  have hcdf : Tendsto (cdf (gaussianReal 0 1)) (𝓝 0) (𝓝 (1 / 2)) := by
    have hc := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0).continuousAt
    simpa [cdf_gaussianReal_self 0 one_ne_zero] using hc.tendsto
  exact hcdf.comp haux

/-- For `0 < κ ≤ 1`, `logNormalProbFn κ σ` converges to `0` if `κ < 1` and `1 / 2` if `κ = 1`
as `σ → 0⁺`. -/
theorem logNormalProbFn_tendsto_nhdsGT_zero_of_le_one {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    Filter.Tendsto (logNormalProbFn κ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if κ < 1 then 0 else 1 / 2)) := by
  rcases lt_or_eq_of_le hκ₁ with hlt | rfl
  · rw [ite_eq_left hlt]
    exact logNormalProbFn_tendsto_nhdsGT_zero_of_lt_one hκ₀ hlt
  · rw [ite_eq_right (lt_irrefl 1)]
    exact logNormalProbFn_tendsto_nhdsGT_zero_one

/-- For `0 < κ < 1`, the infimum of `logNormalProbFn κ` over `(0, ∞)` is `0`. -/
theorem sInf_logNormalProbFn_of_lt_one {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    sInf (logNormalProbFn κ '' Set.Ioi 0) = 0 :=
  sInf_image_Ioi_zero_eq_of_strictMonoOn
    (logNormalProbFn_strictMonoOn_of_le_one hκ₀ hκ₁.le)
    (logNormalProbFn_tendsto_nhdsGT_zero_of_lt_one hκ₀ hκ₁)

/-- For `κ = 1`, the infimum of `logNormalProbFn 1` over `(0, ∞)` is `1 / 2`. -/
theorem sInf_logNormalProbFn_one :
    sInf (logNormalProbFn 1 '' Set.Ioi 0) = 1 / 2 :=
  sInf_image_Ioi_zero_eq_of_strictMonoOn
    (logNormalProbFn_strictMonoOn_of_le_one one_pos le_rfl)
    logNormalProbFn_tendsto_nhdsGT_zero_one

/-- For `0 < κ ≤ 1`, the infimum of `logNormalProbFn κ` over `(0, ∞)` equals `0` if `κ < 1` and
`1 / 2` if `κ = 1`. -/
theorem sInf_logNormalProbFn_of_le_one {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    sInf (logNormalProbFn κ '' Set.Ioi 0) = if κ < 1 then 0 else 1 / 2 :=
  sInf_image_Ioi_zero_eq_of_strictMonoOn
    (logNormalProbFn_strictMonoOn_of_le_one hκ₀ hκ₁)
    (logNormalProbFn_tendsto_nhdsGT_zero_of_le_one hκ₀ hκ₁)

/-- For `0 < κ ≤ 1`, the infimum of `P(X ≤ κ E[X])` across all log-normal laws equals `0` if
`κ < 1` and `1 / 2` if `κ = 1`. -/
theorem sInf_logNormal_prob_of_le_one {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    sInf {p : ℝ | ∃ μ : ℝ, ∃ σ > 0,
      p = cdf (logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩)
        (κ * ∫ y, y ∂logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩)} =
      if κ < 1 then 0 else 1 / 2 := by
  rw [sInf_logNormal_prob_eq_sInf_logNormalProbFn hκ₀, sInf_logNormalProbFn_of_le_one hκ₀ hκ₁]

/-! ### Case `κ > 1` -/

/-- For `κ > 1`, `logNormalProbFn κ` is strictly decreasing on `(0, √(2 log κ)]`. -/
theorem logNormalProbFn_strictAntiOn_Ioc_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    StrictAntiOn (logNormalProbFn κ) (Set.Ioc 0 √(2 * Real.log κ)) := by
  intro σ₁ hσ₁ σ₂ hσ₂ h₁₂
  set m : ℝ := √(2 * Real.log κ)
  have hlog : 0 < Real.log κ := Real.log_pos hκ
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hmsq : m ^ 2 = 2 * Real.log κ := Real.sq_sqrt (by positivity)
  have hnum : 0 < 2 * Real.log κ - σ₁ * σ₂ := by nlinarith [hσ₁.1, hσ₂.2]
  have hdiff : 0 < logNormalAuxFn κ σ₁ - logNormalAuxFn κ σ₂ := by
    rw [← neg_sub, logNormalAuxFn_sub κ σ₁ σ₂ hσ₁.1.ne' hσ₂.1.ne', ← neg_div,
      ← mul_neg, neg_sub]
    have hσ₁' : 0 < σ₁ := hσ₁.1
    have hσ₂' : 0 < σ₂ := hσ₂.1
    positivity
  exact strictMono_cdf_gaussianReal 0 one_ne_zero (sub_pos.mp hdiff)

/-- For `κ > 1`, `logNormalProbFn κ` is strictly increasing on `[√(2 log κ), ∞)`. -/
theorem logNormalProbFn_strictMonoOn_Ici_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    StrictMonoOn (logNormalProbFn κ) (Set.Ici √(2 * Real.log κ)) := by
  intro σ₁ hσ₁ σ₂ hσ₂ h₁₂
  set m : ℝ := √(2 * Real.log κ)
  have hlog : 0 < Real.log κ := Real.log_pos hκ
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hmsq : m ^ 2 = 2 * Real.log κ := Real.sq_sqrt (by positivity)
  have hσ₁_pos : 0 < σ₁ := hm.trans_le hσ₁
  have hσ₂_pos : 0 < σ₂ := hσ₁_pos.trans h₁₂
  have hnum : 0 < σ₁ * σ₂ - 2 * Real.log κ := by
    have h1 : m ≤ σ₁ := hσ₁
    have h2 : m < σ₂ := hσ₁.trans_lt h₁₂
    nlinarith
  have hdiff : 0 < logNormalAuxFn κ σ₂ - logNormalAuxFn κ σ₁ := by
    rw [logNormalAuxFn_sub κ σ₁ σ₂ hσ₁_pos.ne' hσ₂_pos.ne']
    positivity
  exact strictMono_cdf_gaussianReal 0 one_ne_zero (sub_pos.mp hdiff)

/-- For `κ > 1`, `logNormalProbFn κ` attains a global minimum on `(0, ∞)` at `√(2 log κ)`. -/
theorem isMinOn_logNormalProbFn {κ : ℝ} (hκ : 1 < κ) :
    IsMinOn (logNormalProbFn κ) (Set.Ioi 0) √(2 * Real.log κ) := by
  set m : ℝ := √(2 * Real.log κ)
  have hlog : 0 < Real.log κ := Real.log_pos hκ
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  intro σ hσ
  rcases le_total σ m with hle | hle
  · exact (logNormalProbFn_strictAntiOn_Ioc_of_gt_one hκ).antitoneOn
      ⟨hσ, hle⟩ ⟨hm, le_rfl⟩ hle
  · exact (logNormalProbFn_strictMonoOn_Ici_of_gt_one hκ).monotoneOn
      le_rfl hle hle

/-- For `κ > 1`, `√(2 log κ)` is the strict global minimizer of `logNormalProbFn κ` on `(0, ∞)`. -/
theorem logNormalProbFn_min_lt {κ σ : ℝ} (hκ : 1 < κ) (hσ : 0 < σ)
    (hne : σ ≠ √(2 * Real.log κ)) :
    logNormalProbFn κ √(2 * Real.log κ) < logNormalProbFn κ σ := by
  set m : ℝ := √(2 * Real.log κ)
  have hlog : 0 < Real.log κ := Real.log_pos hκ
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact logNormalProbFn_strictAntiOn_Ioc_of_gt_one hκ ⟨hσ, hlt.le⟩ ⟨hm, le_rfl⟩ hlt
  · exact logNormalProbFn_strictMonoOn_Ici_of_gt_one hκ le_rfl hgt.le hgt

/-- For `κ > 1`, the minimum value `logNormalProbFn κ √(2 log κ)` equals `Φ(√(2 log κ))`. -/
theorem logNormalProbFn_min_eq {κ : ℝ} (hκ : 1 < κ) :
    logNormalProbFn κ √(2 * Real.log κ) = cdf (gaussianReal 0 1) √(2 * Real.log κ) := by
  set m : ℝ := √(2 * Real.log κ)
  have hlog : 0 < Real.log κ := Real.log_pos hκ
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hmsq : m ^ 2 = 2 * Real.log κ := Real.sq_sqrt (by positivity)
  rw [logNormalProbFn_def]
  congr 1
  rw [logNormalAuxFn_def]
  have hmne : m ≠ 0 := hm.ne'
  have hlog_eq : Real.log κ = m ^ 2 / 2 := by linarith
  rw [hlog_eq]
  field_simp
  ring

/-- For `κ > 1`, the minimum value `Φ(√(2 log κ))` is strictly greater than `1 / 2`. -/
theorem logNormalProbFn_min_gt_half {κ : ℝ} (hκ : 1 < κ) :
    1 / 2 < cdf (gaussianReal 0 1) √(2 * Real.log κ) := by
  have hlog : 0 < Real.log κ := Real.log_pos hκ
  have hm : 0 < √(2 * Real.log κ) := Real.sqrt_pos.2 (by positivity)
  rw [← cdf_gaussianReal_self 0 one_ne_zero]
  exact strictMono_cdf_gaussianReal 0 one_ne_zero hm

/-- For `κ > 1`, the infimum of `logNormalProbFn κ` over `(0, ∞)` equals `Φ(√(2 log κ))`. -/
theorem sInf_logNormalProbFn_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    sInf (logNormalProbFn κ '' Set.Ioi 0) = cdf (gaussianReal 0 1) √(2 * Real.log κ) := by
  set m : ℝ := √(2 * Real.log κ)
  have hlog : 0 < Real.log κ := Real.log_pos hκ
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hmin : IsMinOn (logNormalProbFn κ) (Set.Ioi 0) m := isMinOn_logNormalProbFn hκ
  have hlower : ∀ y ∈ logNormalProbFn κ '' Set.Ioi 0, logNormalProbFn κ m ≤ y := by
    rintro y ⟨σ, hσ, rfl⟩
    exact hmin hσ
  have heq : sInf (logNormalProbFn κ '' Set.Ioi 0) = logNormalProbFn κ m :=
    le_antisymm
      (csInf_le ⟨logNormalProbFn κ m, hlower⟩ ⟨m, hm, rfl⟩)
      (le_csInf ⟨logNormalProbFn κ m, m, hm, rfl⟩ hlower)
  exact heq.trans (logNormalProbFn_min_eq hκ)

/-- For `κ > 1`, the infimum of `P(X ≤ κ E[X])` across all log-normal laws equals
`Φ(√(2 log κ))`. -/
theorem sInf_logNormal_prob_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    sInf {p : ℝ | ∃ μ : ℝ, ∃ σ > 0,
      p = cdf (logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩)
        (κ * ∫ y, y ∂logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩)} =
      cdf (gaussianReal 0 1) √(2 * Real.log κ) := by
  rw [sInf_logNormal_prob_eq_sInf_logNormalProbFn (zero_lt_one.trans hκ),
    sInf_logNormalProbFn_of_gt_one hκ]

end Papers.arxiv_2308_07678
