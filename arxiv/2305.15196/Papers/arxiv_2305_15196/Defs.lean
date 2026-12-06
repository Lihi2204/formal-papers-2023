module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonhun Lee, Myeongho Jeon, Myungjoo Kang,
   Kyunghyun Park, "Feature-aligned N-BEATS with Sinkhorn divergence", arXiv:2305.15196 (v1),
   https://arxiv.org/abs/2305.15196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

/-!
# Core Architecture and Marginal Feature Measures for Feature-Aligned N-BEATS

This module formalizes the foundational spaces, multi-source forecasting risk, doubly residual
stacking N-BEATS architecture, stack-wise marginal feature probability measures, coordinate
normalizing maps (`softmax` and `tanh`), and multilayer ReLU / basis-expansion operators from
Joonhun Lee, Myeongho Jeon, Myungjoo Kang, and Kyunghyun Park, *Feature-aligned N-BEATS with
Sinkhorn divergence* (`arXiv:2305.15196v1`), Sections 2, 3.1, 3.3, and Appendix A.

All Euclidean spaces are represented on canonical `EuclideanSpace ℝ (Fin d)` (`PiLp 2`) carriers,
feedforward ReLU layers and networks reuse `NeuralNetwork.AffineLayer` and `NeuralNetwork.ANNChain`,
and domain distributions are represented on `MeasureTheory.Measure` with `Measure.fst` and
`Measure.map`. For `softmax` into `(0, 1)^γ`, `softmaxVec` is defined for all `γ : ℕ` and
`softmaxNormalizer` records the non-degenerate latent dimension bound `2 ≤ γ`.

## Main declarations

* `forecastingRisk`, `optimalForecastingRisk`: multi-source expected forecasting loss across `K`
  source domains and its `ℝ≥0∞` infimum over measurable predictors `𝔉`.
* `residualOp`, `blockInput`, `stackForecast`, `blockRecurrenceInput`, `nbeatsForecast`:
  single-block backcast residual map `r^m`, block inputs `x_{m,l}`, intra-stack forecast `ŷ_m`,
  inter-stack input sequence, and full N-BEATS predictor `𝔉(x; Ψ, Ξ_↓, Ξ_↑)`.
* `stackInput`, `stackFeatureMap`, `normalizedStackFeature`, `marginalFeatureMeasure`:
  accumulated stack feature extractor `g^m`, normalized feature map `σ ∘ g^m`, and pushforward
  marginal feature measures `(σ ∘ g^m)_# ℙ^k_𝒳`.
* `openUnitBox`, `openSignedBox`, `softmaxVec`, `softmaxVec_one_not_mem_openUnitBox`,
  `softmaxNormalizer`, `tanhVec`, `tanhNormalizer`: Euclidean `softmax` and `tanh` normalizing
  functions into `(0, 1)^γ` and `(-1, 1)^γ`.
* `reluVec`, `fcLayer`, `annChainReluEval`, `basisLinearOp`, `parameterizedNbeatsForecast`,
  `parameterizedStackFeatureMap`, `parameterizedNormalizedStackFeature`,
  `trendBasisMatrix`, `seasonalityBasisMatrix`: fully connected ReLU networks on
  `NeuralNetwork.ANNChain`, generic / interpretable basis matrices, and `𝔉(x; Φ, Θ_↓, Θ_↑)`.

## Source correspondence

From `iclr2024_final.tex` (`arXiv:2305.15196v1`):
* Section 2, Eq. (2.1) (lines 118–125): `forecastingRisk`, `optimalForecastingRisk`.
* Eq. (2.2)–(2.4) (lines 127–146):
  `residualOp`, `blockInput`, `stackForecast`, `blockRecurrenceInput`, `nbeatsForecast`.
* Definition 3.1, Eq. (3.1)–(3.2) (lines 175–188):
  `residualOp`, `stackInput`, `stackFeatureMap`, `normalizedStackFeature`,
  `marginalFeatureMeasure`.
* Remark 3.2 (lines 190–196): `openUnitBox`, `openSignedBox`, `softmaxVec`,
  `softmaxVec_one_not_mem_openUnitBox`, `softmaxNormalizer`, `tanhVec`, `tanhNormalizer`.
* Section 3.3 (lines 266–271): `parameterizedNbeatsForecast`,
  `parameterizedStackFeatureMap`, `parameterizedNormalizedStackFeature`.
* Appendix A, Eq. (A.1)–(A.4) (lines 469–501): `reluVec`, `fcLayer`, `annChainReluEval`,
  `basisLinearOp`, `trendBasisMatrix`, `seasonalityBasisMatrix`.

## Formalization notes

* **Eq. (2.1) infimum (`optimalForecastingRisk`):** Since `l : ℝ^β × ℝ^β → ℝ_+` is nonnegative,
  `optimalForecastingRisk` takes the `ℝ≥0∞` infimum over Borel-measurable predictors using
  Lebesgue integration `∫⁻` of `ENNReal.ofReal (l (F x) y)`, avoiding Bochner-integral
  totalization to `0` on non-integrable predictors or heavy-tailed distributions.
* **Eq. (2.2)–(2.3) vs. Definition 3.1 / Lemma 3.4 / Figures 1 & 3:** Equations (2.2)–(2.3)
  write `x_{m,1} := x_{m-1,L}` (`L - 1` backcast transitions per preceding stack, exposed in
  `blockRecurrenceInput`), whereas Figures 1 & 3 depict a final backcast subtraction `⊖` at
  block `L` and Eq. (3.2) / Lemma 3.4 propagate `(r^n)^{(L)}` (`stackInput L`, used in
  `nbeatsForecast` and bridged via `blockRecurrenceInput_succ_eq_stackInput`).
* **Remark 3.2 (`softmaxNormalizer`, `2 ≤ γ`):** At `γ = 1`, `softmax(z)_0 = 1 ∉ (0, 1)`
  (`softmaxVec_one_not_mem_openUnitBox`). Thus `softmaxNormalizer : ℝ^γ → (0, 1)^γ` explicitly
  requires `2 ≤ γ`, while `softmaxVec` is defined for all `γ : ℕ`.
* **Appendix A Eq. (A.4) basis dimensions (`iclr2024_final.tex:483–496`):** `trendBasisMatrix`
  and `seasonalityBasisMatrix` omit the stray transpose on `t` inside coordinate entries, resolve
  the `(1, t, ..., t^{γ_↓})` vs. `ℝ^{β × γ_↓}` column-count ambiguity by indexing powers
  `0, ..., deg - 1` over `Fin deg`, and index harmonics over `Fin (1 + 2 * harmonics)`.
-/

public section

namespace Papers.arxiv_2305_15196

open MeasureTheory BigOperators
open scoped ENNReal

/-! ### Multi-source forecasting risk -/

/-- Multi-source expected forecasting risk `(1 / K) ∑_{k=1}^K 𝔼_{(x,y) ∼ ℙ^k}[l(𝔉(x), y)]` across
`K` source domain joint distributions on `ℝ^α × ℝ^β`. -/
@[nolint defsWithUnderscore]
noncomputable def forecastingRisk {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (F : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin β)) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ z, l (F z.1) z.2 ∂(P k)

theorem forecastingRisk_def {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ)
    (F : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin β)) :
    forecastingRisk P l F = (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ z, l (F z.1) z.2 ∂(P k) := by rfl

/-- When the pointwise loss `l` is nonnegative, the multi-source forecasting risk is nonnegative. -/
theorem forecastingRisk_nonneg {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    {l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ}
    (hl : ∀ yhat y, 0 ≤ l yhat y) (F : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin β)) :
    0 ≤ forecastingRisk P l F := by
  rw [forecastingRisk_def]
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact integral_nonneg fun z ↦ hl (F z.1) z.2

/-- Optimal multi-source forecasting risk `inf_{\mathfrak{F}} \mathcal{L}(\mathfrak{F})` in
`ℝ≥0∞` across Borel-measurable predictors `𝔉 : ℝ^α → ℝ^β`. Formulating the nonnegative risk
infimum via Lebesgue integration `∫⁻` on `ℝ≥0∞` prevents Bochner-integral totalization collapse
on non-integrable predictors or heavy-tailed distributions. -/
@[nolint defsWithUnderscore]
noncomputable def optimalForecastingRisk {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ) : ℝ≥0∞ :=
  ⨅ F : {F : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin β) // Measurable F},
    (K : ℝ≥0∞)⁻¹ * ∑ k : Fin K, ∫⁻ z, ENNReal.ofReal (l (F.1 z.1) z.2) ∂(P k)

theorem optimalForecastingRisk_def {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ) :
    optimalForecastingRisk P l =
      ⨅ F : {F : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin β) // Measurable F},
        (K : ℝ≥0∞)⁻¹ * ∑ k : Fin K, ∫⁻ z, ENNReal.ofReal (l (F.1 z.1) z.2) ∂(P k) := by
  rfl

/-- Any Borel-measurable predictor with `P k`-integrable nonnegative loss upper-bounds
`optimalForecastingRisk`. -/
theorem optimalForecastingRisk_le_forecastingRisk {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    {l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ}
    (hl : ∀ yhat y, 0 ≤ l yhat y)
    {F : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin β)}
    (hF : Measurable F)
    (hint : ∀ k : Fin K, Integrable (fun z ↦ l (F z.1) z.2) (P k)) :
    optimalForecastingRisk P l ≤ ENNReal.ofReal (forecastingRisk P l F) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact iInf_le_of_le ⟨fun _ ↦ 0, measurable_const⟩ (by simp [forecastingRisk_def])
  · refine iInf_le_of_le ⟨F, hF⟩ ?_
    rw [forecastingRisk_def, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg K)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hK),
      ← ENNReal.ofReal_natCast (n := K),
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ integral_nonneg fun z ↦ hl (F z.1) z.2]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hint k)
      (Filter.Eventually.of_forall fun z ↦ hl (F z.1) z.2)).symm.le

/-- Any uniform lower bound `c ≤ l yhat y` across probability-measure domains lower-bounds
`optimalForecastingRisk`, even when no predictor has finite Bochner integral. -/
theorem ofReal_le_optimalForecastingRisk {α β K : ℕ} (hK : 0 < K)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k : Fin K, IsProbabilityMeasure (P k)]
    {l : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β) → ℝ}
    {c : ℝ} (hl : ∀ yhat y, c ≤ l yhat y) :
    ENNReal.ofReal c ≤ optimalForecastingRisk P l := by
  refine le_iInf fun ⟨F, _⟩ ↦ ?_
  have hsum : (K : ℝ≥0∞) * ENNReal.ofReal c ≤
      ∑ k : Fin K, ∫⁻ z, ENNReal.ofReal (l (F z.1) z.2) ∂(P k) := by
    calc (K : ℝ≥0∞) * ENNReal.ofReal c
        = ∑ _k : Fin K, ENNReal.ofReal c := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ k : Fin K, ∫⁻ _z, ENNReal.ofReal c ∂(P k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [measure_univ]
      _ ≤ ∑ k : Fin K, ∫⁻ z, ENNReal.ofReal (l (F z.1) z.2) ∂(P k) :=
            Finset.sum_le_sum fun k _ ↦
              lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hl (F z.1) z.2)
  calc ENNReal.ofReal c
      = (K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) * ENNReal.ofReal c) :=
          (ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr hK.ne')
            (ENNReal.natCast_ne_top K)).symm
    _ ≤ (K : ℝ≥0∞)⁻¹ * ∑ k : Fin K, ∫⁻ z, ENNReal.ofReal (l (F z.1) z.2) ∂(P k) :=
          mul_le_mul_of_nonneg_left hsum zero_le

/-- Non-degenerate noisy-label Bayes-risk witness (`α = 1`, `β = 1`, `K = 2`) with distinct
source joint distributions `P 0 ≠ P 1` and squared Euclidean loss, showing
`0 < optimalForecastingRisk P l < ⊤`. -/
theorem exists_pos_optimalForecastingRisk_witness :
    ∃ (P : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (l : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ),
      (∀ k, IsProbabilityMeasure (P k)) ∧ P 0 ≠ P 1 ∧
        (∀ yhat y, 0 ≤ l yhat y) ∧
        0 < optimalForecastingRisk P l ∧ optimalForecastingRisk P l < ⊤ := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let P0 : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, e) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, -e)
  let P1 : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (e, e) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (e, -e)
  let P : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := ![P0, P1]
  let l : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun yhat y ↦ ‖yhat - y‖ ^ 2
  have he0 : e 0 = 1 := by simp [e]
  have hne : e ≠ 0 := by
    intro h
    have h0 : e 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun v ↦ v 0) h
    simp [he0] at h0
  have hP0_prob : IsProbabilityMeasure P0 :=
    ⟨by simp [P0, ENNReal.inv_two_add_inv_two]⟩
  have hP1_prob : IsProbabilityMeasure P1 :=
    ⟨by simp [P1, ENNReal.inv_two_add_inv_two]⟩
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ by
    fin_cases k
    · exact hP0_prob
    · exact hP1_prob
  have hP0_eq : P 0 = P0 := rfl
  have hP1_eq : P 1 = P1 := rfl
  have hP_ne : P 0 ≠ P 1 := by
    intro h
    have hmeas : MeasurableSet ({(0, e)} :
        Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) := measurableSet_singleton _
    have h0 : P 0 {(0, e)} = P 1 {(0, e)} := congrArg (fun μ ↦ μ {(0, e)}) h
    have hL : P 0 {(0, e)} ≠ 0 := by
      simp [P, P0, Measure.dirac_apply' _ hmeas]
    have hR : P 1 {(0, e)} = 0 := by
      have h1 : (0, e) ≠ (e, e) := fun heq ↦ hne (congrArg Prod.fst heq).symm
      have h2 : (0, e) ≠ (e, -e) := fun heq ↦ hne (congrArg Prod.fst heq).symm
      simp [P, P1, Measure.dirac_apply' _ hmeas, h1, h2]
    exact hL (h0.trans hR)
  have hpair_ge : ∀ u : EuclideanSpace ℝ (Fin 1),
      (2 : ℝ≥0∞) ≤ ENNReal.ofReal (‖u - e‖ ^ 2) + ENNReal.ofReal (‖u + e‖ ^ 2) := by
    intro u
    have h1 : ‖u - e‖ ^ 2 = (u 0 - 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [he0]
    have h2 : ‖u + e‖ ^ 2 = (u 0 + 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [he0]
    have hle : (2 : ℝ) ≤ ‖u - e‖ ^ 2 + ‖u + e‖ ^ 2 := by nlinarith [sq_nonneg (u 0)]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact (by norm_num : (2 : ℝ≥0∞) ≤ ENNReal.ofReal 2).trans (ENNReal.ofReal_le_ofReal hle)
  have hhalf_ge : ∀ u : EuclideanSpace ℝ (Fin 1),
      (1 : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (‖u - e‖ ^ 2) +
        (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (‖u + e‖ ^ 2) := by
    intro u
    calc (1 : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) * 2 := by
          rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      _ ≤ (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal (‖u - e‖ ^ 2) + ENNReal.ofReal (‖u + e‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hpair_ge u) zero_le
      _ = (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (‖u - e‖ ^ 2) +
          (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (‖u + e‖ ^ 2) := mul_add _ _ _
  have h_one_le : (1 : ℝ≥0∞) ≤ optimalForecastingRisk P l := by
    refine le_iInf fun ⟨F, _⟩ ↦ ?_
    have hk0 : (1 : ℝ≥0∞) ≤ ∫⁻ z, ENNReal.ofReal (l (F z.1) z.2) ∂(P 0) := by
      rw [hP0_eq]
      simp only [P0, l, lintegral_add_measure, lintegral_smul_measure,
        smul_eq_mul, lintegral_dirac, sub_neg_eq_add]
      exact hhalf_ge (F 0)
    have hk1 : (1 : ℝ≥0∞) ≤ ∫⁻ z, ENNReal.ofReal (l (F z.1) z.2) ∂(P 1) := by
      rw [hP1_eq]
      simp only [P1, l, lintegral_add_measure, lintegral_smul_measure,
        smul_eq_mul, lintegral_dirac, sub_neg_eq_add]
      exact hhalf_ge (F e)
    calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ * (1 + 1) := by
          rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ∑ k : Fin 2, ∫⁻ z, ENNReal.ofReal (l (F z.1) z.2) ∂(P k) := by
          rw [Fin.sum_univ_two]
          exact mul_le_mul_of_nonneg_left (add_le_add hk0 hk1) zero_le
  have hnorm_e : ‖e‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [he0]
  have h_le_one : optimalForecastingRisk P l ≤ 1 := by
    refine iInf_le_of_le ⟨fun _ ↦ 0, measurable_const⟩ ?_
    rw [Fin.sum_univ_two, hP0_eq, hP1_eq]
    simp only [P0, P1, l, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac, zero_sub, norm_neg, hnorm_e, ENNReal.ofReal_one, mul_one,
      ENNReal.inv_two_add_inv_two]
    norm_num
  exact ⟨P, l, hP_prob, hP_ne, fun _ _ ↦ sq_nonneg _, zero_lt_one.trans_le h_one_le,
    h_le_one.trans_lt ENNReal.one_lt_top⟩

/-! ### Doubly residual stacking architecture -/

/-- Single-block backcast residual operator `r^m(x) := x - (ξ^m_↑ ∘ ψ^m)(x)` on `ℝ^α`. -/
@[nolint defsWithUnderscore]
def residualOp {α γ : ℕ} (ψm : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (x : EuclideanSpace ℝ (Fin α)) : EuclideanSpace ℝ (Fin α) :=
  x - ξmUp (ψm x)

theorem residualOp_def {α γ : ℕ} (ψm : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)) :
    residualOp ψm ξmUp = fun x ↦ x - ξmUp (ψm x) := by rfl

@[simp] theorem residualOp_apply {α γ : ℕ} (ψm : EuclideanSpace ℝ (Fin α) →
  EuclideanSpace ℝ (Fin γ))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (x : EuclideanSpace ℝ (Fin α)) : residualOp ψm ξmUp x = x - ξmUp (ψm x) := by rfl

/-- Input `x_{m,l} := (r^m)^{[l]}(x₁)` entering block `l : Fin L` (0-indexed) of stack `m`
from stack input `x₁`. -/
@[nolint defsWithUnderscore]
def blockInput {α γ L : ℕ} (ψm : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (l : Fin L) (x₁ : EuclideanSpace ℝ (Fin α)) : EuclideanSpace ℝ (Fin α) :=
  (residualOp ψm ξmUp)^[l.val] x₁

theorem blockInput_def {α γ L : ℕ} (ψm : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (l : Fin L) (x₁ : EuclideanSpace ℝ (Fin α)) :
    blockInput ψm ξmUp l x₁ = (residualOp ψm ξmUp)^[l.val] x₁ := by rfl

@[simp] theorem blockInput_zero {α γ L : ℕ} (ψm : EuclideanSpace ℝ (Fin α) →
  EuclideanSpace ℝ (Fin γ))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (hL : 0 < L) (x₁ : EuclideanSpace ℝ (Fin α)) : blockInput ψm ξmUp ⟨0, hL⟩ x₁ = x₁ := by rfl

@[simp] theorem blockInput_succ {α γ L : ℕ} (ψm : EuclideanSpace ℝ (Fin α) →
  EuclideanSpace ℝ (Fin γ))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    {k : ℕ} (hk : k + 1 < L) (x₁ : EuclideanSpace ℝ (Fin α)) :
    blockInput ψm ξmUp ⟨k + 1, hk⟩ x₁ =
      residualOp ψm ξmUp (blockInput ψm ξmUp ⟨k, Nat.lt_of_succ_lt hk⟩ x₁) :=
  by rw [blockInput_def, blockInput_def, Function.iterate_succ_apply']

/-- Intra-stack forecast `ŷ_m := ∑_{l=1}^L (ξ^m_↓ ∘ ψ^m)(x_{m,l})` generated by `L` blocks sharing
extractor `ψm`, forecast branch `ξmDown`, and backcast branch `ξmUp` from stack input `x₁`. -/
@[nolint defsWithUnderscore]
def stackForecast {α β γ : ℕ} (L : ℕ)
    (ψm : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξmDown : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (x₁ : EuclideanSpace ℝ (Fin α)) : EuclideanSpace ℝ (Fin β) :=
  ∑ l ∈ Finset.range L, ξmDown (ψm ((residualOp ψm ξmUp)^[l] x₁))

theorem stackForecast_def {α β γ : ℕ} (L : ℕ)
    (ψm : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξmDown : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (x₁ : EuclideanSpace ℝ (Fin α)) :
    stackForecast L ψm ξmDown ξmUp x₁ =
      ∑ l ∈ Finset.range L, ξmDown (ψm ((residualOp ψm ξmUp)^[l] x₁)) := by rfl

@[simp] theorem stackForecast_zero {α β γ : ℕ}
    (ψm : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξmDown : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (x₁ : EuclideanSpace ℝ (Fin α)) :
    stackForecast 0 ψm ξmDown ξmUp x₁ = 0 := by simp [stackForecast]

@[simp] theorem stackForecast_one {α β γ : ℕ}
    (ψm : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξmDown : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (x₁ : EuclideanSpace ℝ (Fin α)) :
    stackForecast 1 ψm ξmDown ξmUp x₁ = ξmDown (ψm x₁) := by simp [stackForecast]

/-- Intra-stack forecast written as the sum `∑_{l=1}^L (ξ^m_↓ ∘ ψ^m)(x_{m,l})` over the `L`
block inputs `blockInput`. -/
theorem stackForecast_eq_sum_blockInput {α β γ : ℕ} (L : ℕ)
    (ψm : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξmDown : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (x₁ : EuclideanSpace ℝ (Fin α)) :
    stackForecast L ψm ξmDown ξmUp x₁ = ∑ l : Fin L, ξmDown (ψm (blockInput ψm ξmUp l x₁)) := by
  rw [stackForecast_def, ← Fin.sum_univ_eq_sum_range]
  simp_rw [blockInput_def]

/-- Auxiliary recursion applying `(r^{k-1})^{[steps]} ∘ ⋯ ∘ (r^0)^{[steps]}` across the first `k`
stacks of an `M`-stack N-BEATS architecture. -/
private def stackPrefixAux {α γ M : ℕ} (steps : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)) :
    (k : ℕ) → k ≤ M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin α)
  | 0, _, x => x
  | k + 1, hk, x =>
      have hk' : k < M := Nat.lt_of_succ_le hk
      (residualOp (ψ ⟨k, hk'⟩) (ξUp ⟨k, hk'⟩))^[steps]
        (stackPrefixAux steps ψ ξUp k (Nat.le_of_lt hk') x)

/-- Inter-stack input `((r^{m-1})^{(L)} ∘ ⋯ ∘ (r^1)^{(L)})(x)` entering stack `m` after `L`
residual steps in each preceding stack. -/
@[nolint defsWithUnderscore]
def stackInput {α γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) : EuclideanSpace ℝ (Fin α) :=
  stackPrefixAux L ψ ξUp m.val m.isLt.le x

@[simp] theorem stackInput_zero {α γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin α)) : stackInput L ψ ξUp ⟨0, hM⟩ x = x := by rfl

@[simp] theorem stackInput_succ {α γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    {k : ℕ} (hk : k + 1 < M) (x : EuclideanSpace ℝ (Fin α)) :
    stackInput L ψ ξUp ⟨k + 1, hk⟩ x =
      (residualOp (ψ ⟨k, Nat.lt_of_succ_lt hk⟩) (ξUp ⟨k, Nat.lt_of_succ_lt hk⟩))^[L]
        (stackInput L ψ ξUp ⟨k, Nat.lt_of_succ_lt hk⟩ x) := by rfl

/-- Inter-stack recurrence `x_{m,1} = x_{m-1,L}` from the literal display `x_{m,1} := x_{m-1,L}`
with `L - 1` intra-stack transitions per preceding stack. -/
@[nolint defsWithUnderscore]
def blockRecurrenceInput {α γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) : EuclideanSpace ℝ (Fin α) :=
  stackInput (L - 1) ψ ξUp m x

theorem blockRecurrenceInput_def {α γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) :
    blockRecurrenceInput L ψ ξUp m x = stackInput (L - 1) ψ ξUp m x := by rfl

/-- Shifting the block count by `1` equates the literal `L - 1`-step inter-stack recurrence
`blockRecurrenceInput (L + 1)` with `stackInput L`. -/
@[simp] theorem blockRecurrenceInput_succ_eq_stackInput {α γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) :
    blockRecurrenceInput (L + 1) ψ ξUp m x = stackInput L ψ ξUp m x := by rfl

/-- Literal Eq. (2.3) inter-stack recurrence `x_{m,1} = x_{m-1,L}` expressing the `(k + 1)`-st
stack input as the last (`L - 1` 0-indexed) block input of stack `k`. -/
theorem blockRecurrenceInput_succ_eq_blockInput_last {α γ M L : ℕ} (hL : 0 < L)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    {k : ℕ} (hk : k + 1 < M) (x : EuclideanSpace ℝ (Fin α)) :
    blockRecurrenceInput L ψ ξUp ⟨k + 1, hk⟩ x =
      blockInput (ψ ⟨k, Nat.lt_of_succ_lt hk⟩) (ξUp ⟨k, Nat.lt_of_succ_lt hk⟩)
        ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
        (blockRecurrenceInput L ψ ξUp ⟨k, Nat.lt_of_succ_lt hk⟩ x) := by
  rw [blockRecurrenceInput_def, stackInput_succ, blockInput_def, blockRecurrenceInput_def]

/-- Full doubly residual N-BEATS predictor `𝔉(x; Ψ, Ξ_↓, Ξ_↑) = ∑_{m=1}^M ŷ_m`, aggregating the
forecasts across all `M` stacks with `L` blocks per stack. -/
@[nolint defsWithUnderscore]
def nbeatsForecast {α β γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξDown : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (x : EuclideanSpace ℝ (Fin α)) : EuclideanSpace ℝ (Fin β) :=
  ∑ m : Fin M, stackForecast L (ψ m) (ξDown m) (ξUp m) (stackInput L ψ ξUp m x)

theorem nbeatsForecast_def {α β γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξDown : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (x : EuclideanSpace ℝ (Fin α)) :
    nbeatsForecast L ψ ξDown ξUp x =
      ∑ m : Fin M, stackForecast L (ψ m) (ξDown m) (ξUp m) (stackInput L ψ ξUp m x) := by rfl

theorem nbeatsForecast_eq_sum_blockRecurrenceInput {α β γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξDown : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (x : EuclideanSpace ℝ (Fin α)) :
    nbeatsForecast L ψ ξDown ξUp x =
      ∑ m : Fin M,
        stackForecast L (ψ m) (ξDown m) (ξUp m) (blockRecurrenceInput (L + 1) ψ ξUp m x) := by rfl

/-! ### Stack-wise feature maps and marginal feature measures -/

/-- Induced stack feature extractor
`g^m(x) := (ψ^m ∘ (r^m)^{(L-1)} ∘ (r^{m-1})^{(L)} ∘ ⋯ ∘ (r^1)^{(L)})(x)` at the `m`-th stack. -/
@[nolint defsWithUnderscore]
def stackFeatureMap {α γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) : EuclideanSpace ℝ (Fin γ) :=
  ψ m ((residualOp (ψ m) (ξUp m))^[L - 1] (stackInput L ψ ξUp m x))

theorem stackFeatureMap_def {α γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)) (m : Fin M) :
    stackFeatureMap L ψ ξUp m =
      fun x ↦ ψ m ((residualOp (ψ m) (ξUp m))^[L - 1] (stackInput L ψ ξUp m x)) := by rfl

@[simp] theorem stackFeatureMap_apply {α γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) :
    stackFeatureMap L ψ ξUp m x =
      ψ m ((residualOp (ψ m) (ξUp m))^[L - 1] (stackInput L ψ ξUp m x)) := by rfl

/-- For the first stack (`m = 0`), `g^1(x) = (ψ^1 ∘ (r^1)^{(L-1)})(x)`. -/
theorem stackFeatureMap_zero {α γ M : ℕ} (L : ℕ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin α)) :
    stackFeatureMap L ψ ξUp ⟨0, hM⟩ x =
      ψ ⟨0, hM⟩ ((residualOp (ψ ⟨0, hM⟩) (ξUp ⟨0, hM⟩))^[L - 1] x) := by rfl

/-- For `L > 0`, `g^m(x) = ψ^m(x_{m,L})` evaluates `ψ^m` on the final block input of stack `m`. -/
theorem stackFeatureMap_eq_blockInput {α γ M L : ℕ} (hL : 0 < L)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) :
    stackFeatureMap L ψ ξUp m x =
      ψ m (blockInput (ψ m) (ξUp m) ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩
        (stackInput L ψ ξUp m x)) := by rfl

/-- When `L = 1`, `nbeatsForecast` sums `ξ^m_↓(g^m(x))` across stacks, matching single-block
per-stack forecast accumulation. -/
theorem nbeatsForecast_one_eq_sum_stackFeatureMap {α β γ M : ℕ}
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξDown : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin β))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (x : EuclideanSpace ℝ (Fin α)) :
    nbeatsForecast 1 ψ ξDown ξUp x = ∑ m : Fin M, ξDown m (stackFeatureMap 1 ψ ξUp m x) := by
  simp [nbeatsForecast]

/-- Normalized stack feature map `σ ∘ g^m : ℝ^α → Z̃` into a feature subset `Z̃ ⊆ ℝ^γ`. -/
@[nolint defsWithUnderscore]
def normalizedStackFeature {α γ M : ℕ} {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) : Ztilde :=
  σ (stackFeatureMap L ψ ξUp m x)

theorem normalizedStackFeature_def {α γ M : ℕ} {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)) (m : Fin M) :
    normalizedStackFeature L σ ψ ξUp m = σ ∘ stackFeatureMap L ψ ξUp m := by rfl

@[simp] theorem normalizedStackFeature_apply {α γ M : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) :
    normalizedStackFeature L σ ψ ξUp m x = σ (stackFeatureMap L ψ ξUp m x) := by rfl

/-- Marginal feature measure `(σ ∘ g^m)_# ℙ^k_𝒳` on `Z̃` induced in stack `m` by source
domain `k`. -/
@[nolint defsWithUnderscore]
noncomputable def marginalFeatureMeasure {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (m : Fin M) (k : Fin K) : Measure Ztilde :=
  ((P k).fst).map (normalizedStackFeature L σ ψ ξUp m)

theorem marginalFeatureMeasure_def {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (m : Fin M) (k : Fin K) :
    marginalFeatureMeasure L σ ψ ξUp P m k =
      ((P k).fst).map (normalizedStackFeature L σ ψ ξUp m) := by rfl

/-- Every pushforward marginal feature measure `(σ ∘ g^m)_# ℙ^k_𝒳` of a joint probability measure
`ℙ^k` under a measurable normalized feature map is a probability measure on `Z̃`. -/
theorem isProbabilityMeasure_marginalFeatureMeasure {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ) (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ))
    (ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α))
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (m : Fin M) (k : Fin K) [IsProbabilityMeasure (P k)]
    (hmeas : Measurable (normalizedStackFeature L σ ψ ξUp m)) :
    IsProbabilityMeasure (marginalFeatureMeasure L σ ψ ξUp P m k) :=
  by exact ⟨by rw [marginalFeatureMeasure_def, Measure.map_apply hmeas MeasurableSet.univ]; simp⟩

/-! ### Normalizing functions (`softmax` and `tanh`) -/

/-- Open unit hypercube `(0, 1)^γ ⊆ ℝ^γ` equipped with the induced Euclidean metric. -/
@[nolint defsWithUnderscore]
def openUnitBox (γ : ℕ) : Set (EuclideanSpace ℝ (Fin γ)) :=
  {z | ∀ j : Fin γ, z j ∈ Set.Ioo (0 : ℝ) 1}

@[simp] theorem mem_openUnitBox_iff {γ : ℕ} {z : EuclideanSpace ℝ (Fin γ)} :
    z ∈ openUnitBox γ ↔ ∀ j : Fin γ, 0 < z j ∧ z j < 1 := by rfl

/-- Open signed hypercube `(-1, 1)^γ ⊆ ℝ^γ` equipped with the induced Euclidean metric. -/
@[nolint defsWithUnderscore]
def openSignedBox (γ : ℕ) : Set (EuclideanSpace ℝ (Fin γ)) :=
  {z | ∀ j : Fin γ, z j ∈ Set.Ioo (-1 : ℝ) 1}

@[simp] theorem mem_openSignedBox_iff {γ : ℕ} {z : EuclideanSpace ℝ (Fin γ)} :
    z ∈ openSignedBox γ ↔ ∀ j : Fin γ, -1 < z j ∧ z j < 1 := by rfl

/-- Coordinatewise `softmax` map on `ℝ^γ`, with `j`-th entry `exp (z j) / ∑ i, exp (z i)`. -/
@[nolint defsWithUnderscore]
noncomputable def softmaxVec {γ : ℕ} (z : EuclideanSpace ℝ (Fin γ)) : EuclideanSpace ℝ (Fin γ) :=
  WithLp.toLp 2 (Finset.univ.softmax fun i : Fin γ ↦ z i)

theorem softmaxVec_def {γ : ℕ} (z : EuclideanSpace ℝ (Fin γ)) :
    softmaxVec z = WithLp.toLp 2 (Finset.univ.softmax fun i : Fin γ ↦ z i) := by rfl

@[simp] theorem softmaxVec_apply {γ : ℕ} (z : EuclideanSpace ℝ (Fin γ)) (j : Fin γ) :
    softmaxVec z j = Real.exp (z j) / ∑ i : Fin γ, Real.exp (z i) := by
  simp [softmaxVec, Finset.softmax_apply]

/-- For `γ ≥ 2`, `softmaxVec z` lies strictly inside the open unit hypercube `(0, 1)^γ`. -/
theorem softmaxVec_mem_openUnitBox {γ : ℕ} (hγ : 2 ≤ γ) (z : EuclideanSpace ℝ (Fin γ)) :
    softmaxVec z ∈ openUnitBox γ := by
  rw [mem_openUnitBox_iff]
  intro j
  have hne : (Finset.univ : Finset (Fin γ)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hpos : 0 < softmaxVec z j := by
    simpa [softmaxVec] using Finset.softmax_pos hne (fun i : Fin γ ↦ z i) j
  have hlt : softmaxVec z j < 1 := by
    rw [softmaxVec_apply]
    have hexp_pos : ∀ i : Fin γ, 0 < Real.exp (z i) := fun i ↦ Real.exp_pos (z i)
    have hsum_pos : 0 < ∑ i : Fin γ, Real.exp (z i) :=
      Finset.sum_pos (fun i _ ↦ hexp_pos i) hne
    rw [div_lt_one hsum_pos]
    obtain ⟨k, hk⟩ : ∃ k : Fin γ, k ≠ j := by
      by_cases hj : j.val = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    calc
      Real.exp (z j) < Real.exp (z j) + Real.exp (z k) := lt_add_of_pos_right _ (hexp_pos k)
      _ = ∑ i ∈ ({j, k} : Finset (Fin γ)), Real.exp (z i) := by rw [Finset.sum_pair hk.symm]
      _ ≤ ∑ i : Fin γ, Real.exp (z i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ (hexp_pos i).le
  exact ⟨hpos, hlt⟩

/-- For `γ = 1`, `softmaxVec z` has unique entry `1` and therefore does not lie in `(0, 1)^1`,
certifying the necessity of `2 ≤ γ` in `softmaxNormalizer`. -/
theorem softmaxVec_one_not_mem_openUnitBox (z : EuclideanSpace ℝ (Fin 1)) :
    softmaxVec z ∉ openUnitBox 1 := by
  rw [mem_openUnitBox_iff]
  intro h
  have h1 : softmaxVec z 0 < 1 := (h 0).2
  have heq : softmaxVec z 0 = 1 := by
    rw [softmaxVec_apply, Fin.sum_univ_one]
    exact div_self (Real.exp_pos (z 0)).ne'
  linarith

/-- Subspace-valued `softmax` normalizer `ℝ^γ → (0, 1)^γ` for `γ ≥ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def softmaxNormalizer {γ : ℕ} (hγ : 2 ≤ γ)
    (z : EuclideanSpace ℝ (Fin γ)) : openUnitBox γ :=
  ⟨softmaxVec z, softmaxVec_mem_openUnitBox hγ z⟩

@[simp]
theorem coe_softmaxNormalizer {γ : ℕ} (hγ : 2 ≤ γ) (z : EuclideanSpace ℝ (Fin γ)) :
    (softmaxNormalizer hγ z : EuclideanSpace ℝ (Fin γ)) = softmaxVec z := by rfl

/-- Coordinatewise hyperbolic tangent map `tanh : ℝ^γ → ℝ^γ`. -/
@[nolint defsWithUnderscore]
noncomputable def tanhVec {γ : ℕ} (z : EuclideanSpace ℝ (Fin γ)) : EuclideanSpace ℝ (Fin γ) :=
  WithLp.toLp 2 (fun j : Fin γ ↦ Real.tanh (z j))

theorem tanhVec_def {γ : ℕ} (z : EuclideanSpace ℝ (Fin γ)) :
    tanhVec z = WithLp.toLp 2 (fun j : Fin γ ↦ Real.tanh (z j)) := by rfl

@[simp]
theorem tanhVec_apply {γ : ℕ} (z : EuclideanSpace ℝ (Fin γ)) (j : Fin γ) :
    tanhVec z j = Real.tanh (z j) := by rfl

/-- Exponential ratio identity `tanh t = (exp (2 t) - 1) / (exp (2 t) + 1)` for every real `t`. -/
theorem tanh_eq_exp_two_mul_div (t : ℝ) :
    Real.tanh t = (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp t := Real.exp_pos t
  have h2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  rw [h2]
  field_simp [hpos.ne']

/-- For every `γ : ℕ` and `z ∈ ℝ^γ`, `tanhVec z` lies strictly inside `(-1, 1)^γ`. -/
theorem tanhVec_mem_openSignedBox {γ : ℕ} (z : EuclideanSpace ℝ (Fin γ)) :
    tanhVec z ∈ openSignedBox γ := by
  rw [mem_openSignedBox_iff]
  intro j
  rw [tanhVec_apply, tanh_eq_exp_two_mul_div]
  have hexp : 0 < Real.exp (2 * z j) := Real.exp_pos (2 * z j)
  have hden : 0 < Real.exp (2 * z j) + 1 := by linarith
  exact ⟨(lt_div_iff₀ hden).2 (by linarith), (div_lt_iff₀ hden).2 (by linarith)⟩

/-- Subspace-valued `tanh` normalizer `ℝ^γ → (-1, 1)^γ`. -/
@[nolint defsWithUnderscore]
noncomputable def tanhNormalizer {γ : ℕ} (z : EuclideanSpace ℝ (Fin γ)) : openSignedBox γ :=
  ⟨tanhVec z, tanhVec_mem_openSignedBox z⟩

@[simp]
theorem coe_tanhNormalizer {γ : ℕ} (z : EuclideanSpace ℝ (Fin γ)) :
    (tanhNormalizer z : EuclideanSpace ℝ (Fin γ)) = tanhVec z := by rfl

/-! ### Fully connected ReLU networks and basis-expansion operators -/

/-- Coordinatewise rectified linear unit `ReLU(x)_i := max (x_i, 0)` on `ℝ^d`. -/
@[nolint defsWithUnderscore]
def reluVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu x.ofLp)

theorem reluVec_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    reluVec x = WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu x.ofLp) := by rfl

@[simp]
theorem reluVec_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    reluVec x i = NeuralNetwork.relu (x i) := by rfl

theorem reluVec_apply_eq_max {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    reluVec x i = max (x i) 0 := by rfl

/-- Single fully connected ReLU layer `FC(W, b)(x) := ReLU(W x + b)` on `EuclideanSpace`. -/
@[nolint defsWithUnderscore]
def fcLayer {dIn dOut : ℕ} (L : NeuralNetwork.AffineLayer dIn dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu (L.eval x.ofLp))

theorem fcLayer_def {dIn dOut : ℕ} (L : NeuralNetwork.AffineLayer dIn dOut) :
    fcLayer L = fun x ↦
      WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.relu (L.eval x.ofLp)) := by rfl

@[simp]
theorem fcLayer_apply {dIn dOut : ℕ} (L : NeuralNetwork.AffineLayer dIn dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) (i : Fin dOut) :
    fcLayer L x i = NeuralNetwork.relu ((L.weight.mulVec x.ofLp) i + L.bias i) := by rfl

/-- Equivalence between `fcLayer L x` and `reluVec (Matrix.toEuclideanLin L.weight x + b)`. -/
theorem fcLayer_eq_reluVec_toEuclideanLin {dIn dOut : ℕ}
    (L : NeuralNetwork.AffineLayer dIn dOut) (x : EuclideanSpace ℝ (Fin dIn)) :
    fcLayer L x = reluVec (Matrix.toEuclideanLin L.weight x + WithLp.toLp 2 L.bias) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Forward evaluation of a multilayer fully connected ReLU network `NeuralNetwork.ANNChain` on
Euclidean space, applying `relu` after every layer including the final output layer. -/
@[nolint defsWithUnderscore]
def annChainReluEval {dIn dOut : ℕ} (net : NeuralNetwork.ANNChain dIn dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dOut) :=
  WithLp.toLp 2
    (NeuralNetwork.multidimAct NeuralNetwork.relu (net.realize NeuralNetwork.relu x.ofLp))

theorem annChainReluEval_def {dIn dOut : ℕ} (net : NeuralNetwork.ANNChain dIn dOut) :
    annChainReluEval net = fun x ↦ WithLp.toLp 2
      (NeuralNetwork.multidimAct NeuralNetwork.relu (net.realize NeuralNetwork.relu x.ofLp)) := by
        rfl

@[simp]
theorem annChainReluEval_single {dIn dOut : ℕ}
    (L : NeuralNetwork.AffineLayer dIn dOut) (x : EuclideanSpace ℝ (Fin dIn)) :
    annChainReluEval (NeuralNetwork.ANNChain.single L) x = fcLayer L x := by rfl

@[simp]
theorem annChainReluEval_cons {dIn dMid dOut : ℕ}
    (head : NeuralNetwork.AffineLayer dIn dMid) (tail : NeuralNetwork.ANNChain dMid dOut)
    (x : EuclideanSpace ℝ (Fin dIn)) :
    annChainReluEval (NeuralNetwork.ANNChain.cons head tail) x =
      annChainReluEval tail (fcLayer head x) := by rfl

/-- Linear basis-expansion operator `z ↦ V W z` used for forecast (`ξ^m_↓`) and backcast (`ξ^m_↑`)
branches in N-BEATS. -/
@[nolint defsWithUnderscore]
noncomputable def basisLinearOp {dOut dBasis γ : ℕ}
    (V : Matrix (Fin dOut) (Fin dBasis) ℝ) (W : Matrix (Fin dBasis) (Fin γ) ℝ)
    (z : EuclideanSpace ℝ (Fin γ)) : EuclideanSpace ℝ (Fin dOut) :=
  Matrix.toEuclideanLin (V * W) z

theorem basisLinearOp_def {dOut dBasis γ : ℕ}
    (V : Matrix (Fin dOut) (Fin dBasis) ℝ) (W : Matrix (Fin dBasis) (Fin γ) ℝ) :
    basisLinearOp V W = Matrix.toEuclideanLin (V * W) := by rfl

@[simp]
theorem basisLinearOp_apply {dOut dBasis γ : ℕ}
    (V : Matrix (Fin dOut) (Fin dBasis) ℝ) (W : Matrix (Fin dBasis) (Fin γ) ℝ)
    (z : EuclideanSpace ℝ (Fin γ)) : basisLinearOp V W z = Matrix.toEuclideanLin (V * W) z := by rfl

/-- Generic N-BEATS (`N-BEATS-G`) employs the identity basis matrix `V = I`, reducing
`basisLinearOp 1 W` to `Matrix.toEuclideanLin W`. -/
theorem basisLinearOp_one {dOut γ : ℕ} (W : Matrix (Fin dOut) (Fin γ) ℝ)
    (z : EuclideanSpace ℝ (Fin γ)) :
    basisLinearOp (1 : Matrix (Fin dOut) (Fin dOut) ℝ) W z = Matrix.toEuclideanLin W z := by
  simp [basisLinearOp]

/-- Parameterized N-BEATS predictor `𝔉(x; Φ, Θ_↓, Θ_↑)` instantiating `nbeatsForecast` with
multilayer ReLU extractors `annChainReluEval (net m)` and linear basis-expansion branches
`basisLinearOp`, allowing stack-dependent basis dimensions `γDown m` and `γUp m`. -/
@[nolint defsWithUnderscore]
noncomputable def parameterizedNbeatsForecast {α β γ M : ℕ} {γDown γUp : Fin M → ℕ} (L : ℕ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (WDown : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (x : EuclideanSpace ℝ (Fin α)) : EuclideanSpace ℝ (Fin β) :=
  nbeatsForecast L (fun m ↦ annChainReluEval (net m))
    (fun m ↦ basisLinearOp (VDown m) (WDown m)) (fun m ↦ basisLinearOp (VUp m) (WUp m)) x

theorem parameterizedNbeatsForecast_def {α β γ M : ℕ} {γDown γUp : Fin M → ℕ} (L : ℕ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VDown : ∀ m : Fin M, Matrix (Fin β) (Fin (γDown m)) ℝ)
    (WDown : ∀ m : Fin M, Matrix (Fin (γDown m)) (Fin γ) ℝ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (x : EuclideanSpace ℝ (Fin α)) :
    parameterizedNbeatsForecast L net VDown WDown VUp WUp x =
      nbeatsForecast L (fun m ↦ annChainReluEval (net m))
        (fun m ↦ basisLinearOp (VDown m) (WDown m))
        (fun m ↦ basisLinearOp (VUp m) (WUp m)) x := by rfl

/-- Parameterized stack feature extractor `g^m_{Φ, Θ_↑}` instantiating `stackFeatureMap` with
multilayer ReLU extractors `annChainReluEval (net n)` and backcast branches
`basisLinearOp (VUp n) (WUp n)`. -/
@[nolint defsWithUnderscore]
noncomputable def parameterizedStackFeatureMap {α γ M : ℕ} {γUp : Fin M → ℕ} (L : ℕ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) : EuclideanSpace ℝ (Fin γ) :=
  stackFeatureMap L (fun n ↦ annChainReluEval (net n))
    (fun n ↦ basisLinearOp (VUp n) (WUp n)) m x

theorem parameterizedStackFeatureMap_def {α γ M : ℕ} {γUp : Fin M → ℕ} (L : ℕ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ) (m : Fin M) :
    parameterizedStackFeatureMap L net VUp WUp m =
      stackFeatureMap L (fun n ↦ annChainReluEval (net n))
        (fun n ↦ basisLinearOp (VUp n) (WUp n)) m := by rfl

@[simp]
theorem parameterizedStackFeatureMap_apply {α γ M : ℕ} {γUp : Fin M → ℕ} (L : ℕ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) :
    parameterizedStackFeatureMap L net VUp WUp m x =
      stackFeatureMap L (fun n ↦ annChainReluEval (net n))
        (fun n ↦ basisLinearOp (VUp n) (WUp n)) m x := by rfl

/-- Parameterized normalized stack feature map `σ ∘ g^m_{Φ, Θ_↑} : ℝ^α → Z̃`. -/
@[nolint defsWithUnderscore]
noncomputable def parameterizedNormalizedStackFeature {α γ M : ℕ} {γUp : Fin M → ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) : Ztilde :=
  normalizedStackFeature L σ (fun n ↦ annChainReluEval (net n))
    (fun n ↦ basisLinearOp (VUp n) (WUp n)) m x

theorem parameterizedNormalizedStackFeature_def {α γ M : ℕ} {γUp : Fin M → ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ) (m : Fin M) :
    parameterizedNormalizedStackFeature L σ net VUp WUp m =
      normalizedStackFeature L σ (fun n ↦ annChainReluEval (net n))
        (fun n ↦ basisLinearOp (VUp n) (WUp n)) m := by rfl

@[simp]
theorem parameterizedNormalizedStackFeature_apply {α γ M : ℕ} {γUp : Fin M → ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ)
    (σ : EuclideanSpace ℝ (Fin γ) → Ztilde)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ m : Fin M, Matrix (Fin α) (Fin (γUp m)) ℝ)
    (WUp : ∀ m : Fin M, Matrix (Fin (γUp m)) (Fin γ) ℝ)
    (m : Fin M) (x : EuclideanSpace ℝ (Fin α)) :
    parameterizedNormalizedStackFeature L σ net VUp WUp m x =
      σ (parameterizedStackFeatureMap L net VUp WUp m x) := by rfl

/-- Polynomial trend basis matrix `V_{t,p} = (t / horizon)^p` of interpretable N-BEATS
(`N-BEATS-I`). -/
@[nolint defsWithUnderscore]
noncomputable def trendBasisMatrix (horizon deg : ℕ) : Matrix (Fin horizon) (Fin deg) ℝ :=
  Matrix.of fun t p ↦ ((t.val : ℝ) / (horizon : ℝ)) ^ p.val

@[simp]
theorem trendBasisMatrix_apply (horizon deg : ℕ) (t : Fin horizon) (p : Fin deg) :
    trendBasisMatrix horizon deg t p = ((t.val : ℝ) / (horizon : ℝ)) ^ p.val := by rfl

/-- Fourier harmonic seasonality basis matrix of interpretable N-BEATS (`N-BEATS-I`) with constant
intercept column `1` followed by `harmonics` cosine columns `cos(2π (k + 1) t / horizon)` and
`harmonics` sine columns `sin(2π (k + 1) t / horizon)`. -/
@[nolint defsWithUnderscore]
noncomputable def seasonalityBasisMatrix (horizon harmonics : ℕ) :
    Matrix (Fin horizon) (Fin (1 + 2 * harmonics)) ℝ :=
  Matrix.of fun t j ↦
    if j.val = 0 then 1
    else if j.val ≤ harmonics then
      Real.cos (2 * Real.pi * (j.val : ℝ) * ((t.val : ℝ) / (horizon : ℝ)))
    else
      Real.sin (2 * Real.pi * ((j.val - harmonics : ℕ) : ℝ) * ((t.val : ℝ) / (horizon : ℝ)))

@[simp]
theorem seasonalityBasisMatrix_zero_col (horizon harmonics : ℕ) (t : Fin horizon) :
    seasonalityBasisMatrix horizon harmonics t 0 = 1 := by simp [seasonalityBasisMatrix]

@[simp]
theorem seasonalityBasisMatrix_cos_col (horizon harmonics : ℕ) (t : Fin horizon) (k : Fin harmonics)
    :
    seasonalityBasisMatrix horizon harmonics t ⟨k.val + 1, by omega⟩ =
      Real.cos (2 * Real.pi * ((k.val : ℝ) + 1) * ((t.val : ℝ) / (horizon : ℝ))) := by
  simp [seasonalityBasisMatrix, Nat.succ_le_of_lt k.isLt]

@[simp]
theorem seasonalityBasisMatrix_sin_col (horizon harmonics : ℕ) (t : Fin horizon) (k : Fin harmonics)
    :
    seasonalityBasisMatrix horizon harmonics t ⟨harmonics + k.val + 1, by omega⟩ =
      Real.sin (2 * Real.pi * ((k.val : ℝ) + 1) * ((t.val : ℝ) / (horizon : ℝ))) := by
  have hnotle : ¬ (harmonics + k.val + 1 ≤ harmonics) := by omega
  have hsub : harmonics + k.val + 1 - harmonics = k.val + 1 := by omega
  simp [seasonalityBasisMatrix, hnotle, hsub]

end Papers.arxiv_2305_15196
