module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meilin Jiang, Seonjoo Lee, James O'Malley,
   Yaakov Stern, Zhigang Li, "A Novel Causal Mediation Analysis Approach for Zero-Inflated
   Mediators", arXiv:2301.10064 (v1), https://arxiv.org/abs/2301.10064. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Zero.Hurdle
public import TauCeti.Probability.Distributions.NegativeBinomial.Zero.Inflated
public import TauCeti.Probability.Distributions.Poisson.Zero.Hurdle
public import TauCeti.Probability.Distributions.Poisson.Zero.Inflated

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.AtomMixture

/-!
# Zero-Inflated Distributions and False-Zero Mechanism

This module formalizes the distributional components of Sections 3.2-3.6 of Jiang et al.
(arXiv:2301.10064v1) under standard Lean axioms, reusing canonical `Mathlib` and `TauCeti`
probability carriers:

* `twoPartMeasure` (eq. (6)): general two-part mixture of `δ₀` and `G` via `atomMixture`.
* `logisticProb` (eqs. (10), (15), (19)): logistic link `unitInterval.sigmoid (γ₀ + γ₁ * x)`.
* `zilonMeasure` (eqs. (7)–(10)): zero-inflated log-normal law, density, mean, truncated moment.
* `zinbTwoPartMeasure` (eqs. (11)–(15)): zero-inflated negative binomial in `(μ, r)` parameters.
* `zipTwoPartMeasure` (eqs. (16)–(19)): zero-inflated Poisson equivalence, PMF, and mean.
* `falseZeroProb` (eq. (20)): false-zero detection probability `exp (-η ^ 2 * m)` for `m ≤ B`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_10064

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat

/-! ### Section 3.2: General Two-Part Zero-Inflated Distribution -/

/-- General two-part zero-inflated law assigning mass `Δ` to `0` and `(1 - Δ)` to `G`. -/
def twoPartMeasure (Δ : unitInterval) (G : Measure ℝ) : Measure ℝ :=
  G.atomMixture 0 Δ

/-- Definitional unfolding of `twoPartMeasure`. -/
theorem twoPartMeasure_def (Δ : unitInterval) (G : Measure ℝ) :
    twoPartMeasure Δ G = G.atomMixture 0 Δ := by rw [twoPartMeasure]

/-- Evaluation of `twoPartMeasure` on a measurable set. -/
@[simp]
theorem twoPartMeasure_apply (Δ : unitInterval) (G : Measure ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    twoPartMeasure Δ G s =
      ENNReal.ofReal (Δ : ℝ) * s.indicator 1 0 + ENNReal.ofReal (1 - (Δ : ℝ)) * G s := by
  rw [twoPartMeasure, Measure.atomMixture_apply _ _ _ hs]

/-- A two-part mixture of a probability measure is a probability measure. -/
instance isProbabilityMeasure_twoPartMeasure (Δ : unitInterval) (G : Measure ℝ)
    [IsProbabilityMeasure G] : IsProbabilityMeasure (twoPartMeasure Δ G) := by
  rw [twoPartMeasure]; infer_instance

/-- Real-valued mass of a measurable set under `twoPartMeasure`. -/
theorem twoPartMeasure_real_apply (Δ : unitInterval) (G : Measure ℝ) [IsFiniteMeasure G]
    {s : Set ℝ} (hs : MeasurableSet s) :
    (twoPartMeasure Δ G).real s = (Δ : ℝ) * s.indicator 1 0 + (1 - (Δ : ℝ)) * G.real s := by
  rw [twoPartMeasure, Measure.atomMixture_real_apply _ _ _ hs]

/-- Real mass at zero under `twoPartMeasure`, for a general finite measure `G`. -/
theorem twoPartMeasure_real_singleton_zero (Δ : unitInterval) (G : Measure ℝ)
    [IsFiniteMeasure G] :
    (twoPartMeasure Δ G).real {0} = (Δ : ℝ) + (1 - (Δ : ℝ)) * G.real {0} := by
  rw [twoPartMeasure, Measure.atomMixture_real_singleton]

/-- Real mass at zero under `twoPartMeasure` when `G` has no atom at zero. -/
theorem twoPartMeasure_real_singleton_zero_of_null (Δ : unitInterval) (G : Measure ℝ)
    [IsFiniteMeasure G] (hG : G {0} = 0) : (twoPartMeasure Δ G).real {0} = (Δ : ℝ) := by
  rw [twoPartMeasure_real_singleton_zero]; simp [measureReal_def, hG]

/-- Real mass of `(0, ∞)` under `twoPartMeasure` when `G` is supported on `(0, ∞)`. -/
theorem twoPartMeasure_real_Ioi_zero (Δ : unitInterval) (G : Measure ℝ)
    [IsProbabilityMeasure G] (hG : G (Iic 0) = 0) :
    (twoPartMeasure Δ G).real (Ioi 0) = 1 - (Δ : ℝ) := by
  have hIoi : G.real (Ioi 0) = 1 := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    simp [measureReal_def, hG]
  rw [twoPartMeasure_real_apply Δ G measurableSet_Ioi, indicator_of_notMem (by simp), hIoi]
  ring

/-- Integrability against `G` implies integrability against `twoPartMeasure Δ G`. -/
theorem integrable_twoPartMeasure {E : Type*} [NormedAddCommGroup E] (Δ : unitInterval)
    (G : Measure ℝ) {f : ℝ → E} (hf : Integrable f G) :
    Integrable f (twoPartMeasure Δ G) := by
  rw [twoPartMeasure]; exact Integrable.atomMixture hf 0 Δ

/-- Expectation of the identity against `twoPartMeasure`. -/
theorem integral_id_twoPartMeasure (Δ : unitInterval) (G : Measure ℝ) (hG : Integrable id G) :
    ∫ m, m ∂twoPartMeasure Δ G = (1 - (Δ : ℝ)) * ∫ m, m ∂G := by
  rw [twoPartMeasure, Measure.integral_id_atomMixture G 0 Δ hG, mul_zero, zero_add]

/-- Expectation of `1_{(M > 0)}` against `twoPartMeasure`. -/
theorem integral_indicator_Ioi_twoPartMeasure (Δ : unitInterval) (G : Measure ℝ)
    [IsProbabilityMeasure G] (hG : G (Iic 0) = 0) :
    ∫ m, (Ioi (0 : ℝ)).indicator 1 m ∂twoPartMeasure Δ G = 1 - (Δ : ℝ) := by
  rw [integral_indicator_one measurableSet_Ioi, twoPartMeasure_real_Ioi_zero Δ G hG]

/-! ### Logistic Link for Zero-Inflation Probabilities -/

/-- Logistic link `unitInterval.sigmoid (γ₀ + γ₁ * x)` for `log (p / (1 - p)) = γ₀ + γ₁ x`. -/
def logisticProb (γ₀ γ₁ x : ℝ) : unitInterval :=
  unitInterval.sigmoid (γ₀ + γ₁ * x)

/-- Definitional unfolding of `logisticProb`. -/
theorem logisticProb_def (γ₀ γ₁ x : ℝ) :
    logisticProb γ₀ γ₁ x = unitInterval.sigmoid (γ₀ + γ₁ * x) := by rw [logisticProb]

/-- Real coercion of `logisticProb` equals `Real.sigmoid (γ₀ + γ₁ * x)`. -/
@[simp]
theorem logisticProb_coe (γ₀ γ₁ x : ℝ) :
    (logisticProb γ₀ γ₁ x : ℝ) = Real.sigmoid (γ₀ + γ₁ * x) := by rw [logisticProb]; rfl

/-- The logistic link probability is strictly positive. -/
theorem logisticProb_pos (γ₀ γ₁ x : ℝ) : 0 < (logisticProb γ₀ γ₁ x : ℝ) := by
  rw [logisticProb_coe]; exact Real.sigmoid_pos _

/-- The logistic link probability is strictly less than one. -/
theorem logisticProb_lt_one (γ₀ γ₁ x : ℝ) : (logisticProb γ₀ γ₁ x : ℝ) < 1 := by
  rw [logisticProb_coe]; exact Real.sigmoid_lt_one _

/-- Exponential-fraction form `exp (γ₀ + γ₁ x) / (1 + exp (γ₀ + γ₁ x))`. -/
theorem logisticProb_coe_eq_exp_div (γ₀ γ₁ x : ℝ) :
    (logisticProb γ₀ γ₁ x : ℝ) = Real.exp (γ₀ + γ₁ * x) / (1 + Real.exp (γ₀ + γ₁ * x)) := by
  rw [logisticProb_coe, Real.sigmoid_def, Real.exp_neg]
  have hexp : Real.exp (γ₀ + γ₁ * x) ≠ 0 := Real.exp_ne_zero _
  field_simp; ring

/-- Equivalence between log-odds `log (p / (1 - p)) = t` and `p = Real.sigmoid t` on `(0, 1)`. -/
theorem log_odds_eq_iff_eq_sigmoid {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.log (p / (1 - p)) = t ↔ p = Real.sigmoid t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hdiv : 0 < p / (1 - p) := div_pos hp0 h1p
  have hlog : Real.log (p / (1 - p)) = t ↔ p / (1 - p) = Real.exp t :=
    ⟨fun h ↦ by rw [← h, Real.exp_log hdiv], fun h ↦ by rw [h, Real.log_exp]⟩
  have hsig : Real.sigmoid t = Real.exp t / (1 + Real.exp t) := by
    rw [Real.sigmoid_def, Real.exp_neg]
    have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
    field_simp; ring
  rw [hlog, hsig]
  have hden : 1 + Real.exp t ≠ 0 := by positivity
  constructor
  · intro h; rw [div_eq_iff h1p.ne'] at h; rw [eq_div_iff hden]; linarith
  · intro h; rw [h]; field_simp; ring

/-- Log-odds of `logisticProb γ₀ γ₁ x` recover the linear predictor `γ₀ + γ₁ * x`. -/
theorem log_odds_logisticProb (γ₀ γ₁ x : ℝ) :
    Real.log ((logisticProb γ₀ γ₁ x : ℝ) / (1 - (logisticProb γ₀ γ₁ x : ℝ))) = γ₀ + γ₁ * x :=
  (log_odds_eq_iff_eq_sigmoid (logisticProb_pos γ₀ γ₁ x) (logisticProb_lt_one γ₀ γ₁ x)).2
    (logisticProb_coe γ₀ γ₁ x)

/-! ### Section 3.3: Zero-Inflated Log-Normal (ZILoN) Distribution -/

/-- ZILoN distribution with zero weight `Δ`, log-mean `μ`, and log-variance `v = σ²`. -/
def zilonMeasure (Δ : unitInterval) (μ : ℝ) (v : ℝ≥0) : Measure ℝ :=
  twoPartMeasure Δ (TauCeti.Probability.logNormalMeasure μ v)

/-- Definitional unfolding of `zilonMeasure`. -/
theorem zilonMeasure_def (Δ : unitInterval) (μ : ℝ) (v : ℝ≥0) :
    zilonMeasure Δ μ v = twoPartMeasure Δ (TauCeti.Probability.logNormalMeasure μ v) := by
  rw [zilonMeasure]

/-- Evaluation of `zilonMeasure` on a measurable set. -/
@[simp]
theorem zilonMeasure_apply (Δ : unitInterval) (μ : ℝ) (v : ℝ≥0) {s : Set ℝ}
    (hs : MeasurableSet s) :
    zilonMeasure Δ μ v s =
      ENNReal.ofReal (Δ : ℝ) * s.indicator 1 0 +
        ENNReal.ofReal (1 - (Δ : ℝ)) * TauCeti.Probability.logNormalMeasure μ v s := by
  rw [zilonMeasure, twoPartMeasure_apply _ _ hs]

/-- A ZILoN distribution is a probability measure. -/
instance isProbabilityMeasure_zilonMeasure (Δ : unitInterval) (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (zilonMeasure Δ μ v) := by
  rw [zilonMeasure]; infer_instance

/-- Point mass of `zilonMeasure Δ μ v` at zero is `Δ`. -/
theorem zilonMeasure_real_singleton_zero (Δ : unitInterval) (μ : ℝ) (v : ℝ≥0) :
    (zilonMeasure Δ μ v).real {0} = (Δ : ℝ) := by
  have h0 : TauCeti.Probability.logNormalMeasure μ v {0} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr le_rfl)
      (TauCeti.Probability.logNormalMeasure_Iic_zero μ v)
  rw [zilonMeasure, twoPartMeasure_real_singleton_zero_of_null _ _ h0]

/-- ZILoN measure of `(-∞, 0]` is `ENNReal.ofReal Δ`. -/
theorem zilonMeasure_Iic_zero (Δ : unitInterval) (μ : ℝ) (v : ℝ≥0) :
    zilonMeasure Δ μ v (Iic 0) = ENNReal.ofReal (Δ : ℝ) := by
  rw [zilonMeasure_apply _ _ _ measurableSet_Iic,
    TauCeti.Probability.logNormalMeasure_Iic_zero, mul_zero, add_zero,
    indicator_of_mem (mem_Iic.mpr le_rfl), Pi.one_apply, mul_one]

/-- Real mass of `(0, ∞)` under `zilonMeasure Δ μ v` is `1 - Δ`. -/
theorem zilonMeasure_real_Ioi_zero (Δ : unitInterval) (μ : ℝ) (v : ℝ≥0) :
    (zilonMeasure Δ μ v).real (Ioi 0) = 1 - (Δ : ℝ) :=
  twoPartMeasure_real_Ioi_zero Δ _ (TauCeti.Probability.logNormalMeasure_Iic_zero μ v)

/-- Density decomposition of a ZILoN law (`v ≠ 0`) into `Δ δ₀` and `(1 - Δ) φ(·; μ, v)`. -/
theorem zilonMeasure_eq_add_withDensity (Δ : unitInterval) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    zilonMeasure Δ μ v =
      ENNReal.ofReal (Δ : ℝ) • Measure.dirac 0 +
        volume.withDensity (fun m ↦
          ENNReal.ofReal ((1 - (Δ : ℝ)) * TauCeti.Probability.logNormalPDFReal μ v m)) := by
  rw [zilonMeasure, twoPartMeasure, TauCeti.Probability.logNormalMeasure_eq_withDensity μ hv,
    Measure.atomMixture_withDensity]
  congr 1
  refine withDensity_congr_ae (ae_of_all _ fun m ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.logNormalPDF_eq_ofReal,
    ENNReal.ofReal_mul (unitInterval.one_sub_nonneg Δ)]

/-- Log-normal density parameterized by standard deviation `σ > 0`. -/
theorem logNormalPDFReal_sq_eq (μ : ℝ) {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m) :
    TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ m =
      (m * σ * √(2 * π))⁻¹ * Real.exp (-(Real.log m - μ) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have h := TauCeti.Probability.logNormalPDFReal_of_pos hm μ v
  have hsqrt : √(2 * π * σ ^ 2) = √(2 * π) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  change TauCeti.Probability.logNormalPDFReal μ v m = _
  rw [h, show (v : ℝ) = σ ^ 2 from rfl, hsqrt]; ring_nf

private lemma integrable_id_logNormalMeasure (μ : ℝ) (v : ℝ≥0) :
    Integrable id (TauCeti.Probability.logNormalMeasure μ v) := by
  change Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.logNormalMeasure μ v)
  simpa only [pow_one] using TauCeti.Probability.integrable_pow_logNormalMeasure μ v 1

/-- The identity function is integrable under `zilonMeasure Δ μ v`. -/
theorem integrable_id_zilonMeasure (Δ : unitInterval) (μ : ℝ) (v : ℝ≥0) :
    Integrable id (zilonMeasure Δ μ v) :=
  integrable_twoPartMeasure Δ _ (integrable_id_logNormalMeasure μ v)

/-- Mean of a ZILoN random variable: `(1 - Δ) * exp (μ + v / 2)`. -/
theorem integral_id_zilonMeasure (Δ : unitInterval) (μ : ℝ) (v : ℝ≥0) :
    ∫ m, m ∂zilonMeasure Δ μ v = (1 - (Δ : ℝ)) * Real.exp (μ + (v : ℝ) / 2) := by
  rw [zilonMeasure, integral_id_twoPartMeasure Δ _ (integrable_id_logNormalMeasure μ v),
    TauCeti.Probability.integral_id_logNormalMeasure]

/-- Mean of the positive-indicator `1_{(M > 0)}` under a ZILoN law is `1 - Δ`. -/
theorem integral_indicator_Ioi_zilonMeasure (Δ : unitInterval) (μ : ℝ) (v : ℝ≥0) :
    ∫ m, (Ioi (0 : ℝ)).indicator 1 m ∂zilonMeasure Δ μ v = 1 - (Δ : ℝ) :=
  integral_indicator_Ioi_twoPartMeasure Δ _ (TauCeti.Probability.logNormalMeasure_Iic_zero μ v)

/-- First moment integral of the log-normal density over `(0, ∞)` for `v ≠ 0`. -/
theorem integral_Ioi_mul_logNormalPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ m in Ioi 0, m * TauCeti.Probability.logNormalPDFReal μ v m =
      Real.exp (μ + (v : ℝ) / 2) := by
  have h1 := TauCeti.Probability.integral_id_logNormalMeasure μ v
  rw [TauCeti.Probability.logNormalMeasure_eq_withDensity μ hv] at h1
  have hpdf : TauCeti.Probability.logNormalPDF μ v =
      fun m ↦ ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal μ v m) := by
    funext m; exact TauCeti.Probability.logNormalPDF_eq_ofReal μ v m
  rw [hpdf, TauCeti.Probability.integral_withDensity_ofReal
    (TauCeti.Probability.measurable_logNormalPDFReal μ v).aemeasurable
    (ae_of_all _ (TauCeti.Probability.logNormalPDFReal_nonneg μ v))] at h1
  have hcompl : ∫ m in Ioi 0, m * TauCeti.Probability.logNormalPDFReal μ v m =
      ∫ m, TauCeti.Probability.logNormalPDFReal μ v m • m := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (ae_of_all _ fun m ↦ ?_); simp [smul_eq_mul, mul_comm]
    · intro m hm; rw [mem_Ioi, not_lt] at hm
      rw [TauCeti.Probability.logNormalPDFReal_of_nonpos hm, mul_zero]
  exact hcompl.trans h1

/-! ### Private Helpers for Discrete Zero-Truncated / Mixture Laws -/

private lemma convex_mem_Icc (ΔStar : unitInterval) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (ΔStar : ℝ) + (1 - (ΔStar : ℝ)) * q ∈ Icc (0 : ℝ) 1 := by
  refine ⟨add_nonneg (unitInterval.nonneg ΔStar)
    (mul_nonneg (unitInterval.one_sub_nonneg ΔStar) hq0), ?_⟩
  have hle := mul_le_of_le_one_right (unitInterval.one_sub_nonneg ΔStar) hq1
  linarith

private lemma cond_compl_zero_atomMixture_eq_atomMixture {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : ν {0} ≠ 1) {ΔStar Δ : unitInterval}
    (hΔ : (Δ : ℝ) = (ΔStar : ℝ) + (1 - (ΔStar : ℝ)) * ν.real {0}) :
    (ν[|{0}ᶜ]).atomMixture 0 Δ = ν.atomMixture 0 ΔStar := by
  have htrunc := ProbabilityTheory.isProbabilityMeasure_cond_compl_singleton h0
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    rw [Measure.cond_compl_zero_atomMixture_zero_real_singleton_zero,
      Measure.atomMixture_real_singleton, hΔ]
  · have h1 : 1 - ν.real {0} ≠ 0 := by
      intro heq; apply h0
      have hreal : ν.real {0} = 1 := by linarith
      rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at hreal
    rw [Measure.cond_compl_zero_atomMixture_zero_real_singleton ν Δ hk,
      Measure.atomMixture_real_singleton_of_ne ν (Ne.symm hk), hΔ]
    field_simp; ring

private lemma map_natCast_real_singleton (ν : Measure ℕ) (k : ℕ) :
    (ν.map (Nat.cast : ℕ → ℝ)).real {(k : ℝ)} = ν.real {k} := by
  rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton _)]
  congr 1; ext n; simp

private lemma map_natCast_real_singleton_zero (ν : Measure ℕ) :
    (ν.map (Nat.cast : ℕ → ℝ)).real {0} = ν.real {0} := by
  simpa only [Nat.cast_zero] using map_natCast_real_singleton ν 0

private lemma map_natCast_cond_compl_zero_Iic_zero (ν : Measure ℕ) :
    ((ν[|{0}ᶜ]).map (Nat.cast : ℕ → ℝ)) (Iic 0) = 0 := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Iic 0 = {0} := by ext n; simp
  rw [hpre, cond_compl_singleton_apply_self]

/-! ### Section 3.4: Zero-Inflated Negative Binomial (ZINB) Distribution -/

/-- Negative-binomial success probability `p = r / (r + μ)` in `(μ, r)` parameters. -/
def zinbSuccessProb (r μ : ℝ) : ℝ := r / (r + μ)

/-- Definitional unfolding of `zinbSuccessProb`. -/
theorem zinbSuccessProb_def (r μ : ℝ) : zinbSuccessProb r μ = r / (r + μ) := by
  rw [zinbSuccessProb]

/-- Positivity of `zinbSuccessProb r μ` when `0 < r` and `0 ≤ μ`. -/
theorem zinbSuccessProb_pos {r μ : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ) : 0 < zinbSuccessProb r μ := by
  rw [zinbSuccessProb]; exact div_pos hr (add_pos_of_pos_of_nonneg hr hμ)

/-- Strict upper bound `zinbSuccessProb r μ < 1` when `0 ≤ r` and `0 < μ`. -/
theorem zinbSuccessProb_lt_one {r μ : ℝ} (hr : 0 ≤ r) (hμ : 0 < μ) :
    zinbSuccessProb r μ < 1 := by
  rw [zinbSuccessProb]
  exact (div_lt_one (add_pos_of_nonneg_of_pos hr hμ)).mpr (lt_add_of_pos_right r hμ)

/-- Upper bound `zinbSuccessProb r μ ≤ 1` when `0 ≤ r` and `0 ≤ μ`. -/
theorem zinbSuccessProb_le_one {r μ : ℝ} (hr : 0 ≤ r) (hμ : 0 ≤ μ) :
    zinbSuccessProb r μ ≤ 1 := by
  rw [zinbSuccessProb]; exact div_le_one_of_le₀ (le_add_of_nonneg_right hμ) (add_nonneg hr hμ)

/-- Complement `1 - r / (r + μ) = μ / (r + μ)` when `0 < r` and `0 ≤ μ`. -/
theorem one_sub_zinbSuccessProb {r μ : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ) :
    1 - zinbSuccessProb r μ = μ / (r + μ) := by
  have hsum : r + μ ≠ 0 := (add_pos_of_pos_of_nonneg hr hμ).ne'
  rw [zinbSuccessProb]; field_simp; ring

private lemma div_add_pos {r μ : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ) : 0 < r / (r + μ) :=
  zinbSuccessProb_pos hr hμ

private lemma div_add_lt_one {r μ : ℝ} (hr : 0 ≤ r) (hμ : 0 < μ) : r / (r + μ) < 1 :=
  zinbSuccessProb_lt_one hr hμ

private lemma div_add_le_one {r μ : ℝ} (hr : 0 ≤ r) (hμ : 0 ≤ μ) : r / (r + μ) ≤ 1 :=
  zinbSuccessProb_le_one hr hμ

private lemma one_sub_div_add {r μ : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ) :
    1 - r / (r + μ) = μ / (r + μ) := by
  rw [← zinbSuccessProb_def, one_sub_zinbSuccessProb hr hμ]

/-- Untruncated negative-binomial zero mass `(r / (r + μ)) ^ r`. -/
def zinbZeroMass (r μ : ℝ) : ℝ := (r / (r + μ)) ^ r

/-- Definitional unfolding of `zinbZeroMass`. -/
theorem zinbZeroMass_def (r μ : ℝ) : zinbZeroMass r μ = (r / (r + μ)) ^ r := by
  rw [zinbZeroMass]

/-- Nonnegativity of `zinbZeroMass r μ` for `0 ≤ r` and `0 ≤ μ`. -/
theorem zinbZeroMass_nonneg {r μ : ℝ} (hr : 0 ≤ r) (hμ : 0 ≤ μ) : 0 ≤ zinbZeroMass r μ := by
  rw [zinbZeroMass]; exact Real.rpow_nonneg (div_nonneg hr (add_nonneg hr hμ)) r

/-- Upper bound `zinbZeroMass r μ ≤ 1` for `0 ≤ r` and `0 ≤ μ`. -/
theorem zinbZeroMass_le_one {r μ : ℝ} (hr : 0 ≤ r) (hμ : 0 ≤ μ) : zinbZeroMass r μ ≤ 1 := by
  rw [zinbZeroMass]
  exact Real.rpow_le_one (div_nonneg hr (add_nonneg hr hμ)) (zinbSuccessProb_le_one hr hμ) hr

/-- Total zero-inflation weight `Δ = Δ^* + (1 - Δ^*) (r / (r + μ)) ^ r` for ZINB. -/
def zinbDelta (ΔStar : unitInterval) (r μ : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((ΔStar : ℝ) + (1 - (ΔStar : ℝ)) * zinbZeroMass r μ)

/-- Definitional unfolding of `zinbDelta`. -/
theorem zinbDelta_def (ΔStar : unitInterval) (r μ : ℝ) :
    zinbDelta ΔStar r μ =
      Set.projIcc 0 1 zero_le_one ((ΔStar : ℝ) + (1 - (ΔStar : ℝ)) * zinbZeroMass r μ) := by
  rw [zinbDelta]

/-- Real value of `zinbDelta` when `0 ≤ r` and `0 ≤ μ`. -/
theorem zinbDelta_coe (ΔStar : unitInterval) {r μ : ℝ} (hr : 0 ≤ r) (hμ : 0 ≤ μ) :
    (zinbDelta ΔStar r μ : ℝ) = (ΔStar : ℝ) + (1 - (ΔStar : ℝ)) * zinbZeroMass r μ := by
  rw [zinbDelta, Set.projIcc_of_mem zero_le_one
    (convex_mem_Icc ΔStar (zinbZeroMass_nonneg hr hμ) (zinbZeroMass_le_one hr hμ))]

/-- Two-part ZINB law on `ℝ`, mixing `δ₀` (`Δ`) with zero-truncated negative binomial. -/
def zinbTwoPartMeasure (ΔStar : unitInterval) (r μ : ℝ) : Measure ℝ :=
  (((TauCeti.Probability.negativeBinomialMeasure r (r / (r + μ)))[|{0}ᶜ]).atomMixture 0
    (zinbDelta ΔStar r μ)).map (Nat.cast : ℕ → ℝ)

/-- Definitional unfolding of `zinbTwoPartMeasure`. -/
theorem zinbTwoPartMeasure_def (ΔStar : unitInterval) (r μ : ℝ) :
    zinbTwoPartMeasure ΔStar r μ =
      (((TauCeti.Probability.negativeBinomialMeasure r (r / (r + μ)))[|{0}ᶜ]).atomMixture 0
        (zinbDelta ΔStar r μ)).map (Nat.cast : ℕ → ℝ) := by
  rw [zinbTwoPartMeasure]

/-- Express `zinbTwoPartMeasure` via `twoPartMeasure` on the cast zero-truncated NB law. -/
theorem zinbTwoPartMeasure_eq_twoPartMeasure (ΔStar : unitInterval) (r μ : ℝ) :
    zinbTwoPartMeasure ΔStar r μ =
      twoPartMeasure (zinbDelta ΔStar r μ)
        (((TauCeti.Probability.negativeBinomialMeasure r (r / (r + μ)))[|{0}ᶜ]).map
          (Nat.cast : ℕ → ℝ)) := by
  rw [zinbTwoPartMeasure, twoPartMeasure, Measure.map_natCast_atomMixture_zero]

/-- For `0 < r` and `0 < μ`, `zinbTwoPartMeasure ΔStar r μ` is a probability measure. -/
theorem isProbabilityMeasure_zinbTwoPartMeasure (ΔStar : unitInterval) {r μ : ℝ} (hr : 0 < r)
    (hμ : 0 < μ) : IsProbabilityMeasure (zinbTwoPartMeasure ΔStar r μ) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure_cond_compl_zero
    hr (div_add_pos hr hμ.le) (div_add_lt_one hr.le hμ)
  rw [zinbTwoPartMeasure]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Equivalence between the two-part hurdle ZINB law and zero-inflated negative binomial. -/
theorem zinbTwoPartMeasure_eq_inflated (ΔStar : unitInterval) {r μ : ℝ} (hr : 0 < r)
    (hμ : 0 < μ) :
    zinbTwoPartMeasure ΔStar r μ =
      ((TauCeti.Probability.negativeBinomialMeasure r (r / (r + μ))).atomMixture 0 ΔStar).map
        (Nat.cast : ℕ → ℝ) := by
  have hp0 := div_add_pos hr hμ.le
  have hp1 := div_add_lt_one hr.le hμ
  have _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le hp0 hp1.le
  have h0 := TauCeti.Probability.negativeBinomialMeasure_singleton_zero_ne_one hr hp0 hp1
  have hΔ : (zinbDelta ΔStar r μ : ℝ) =
      (ΔStar : ℝ) + (1 - (ΔStar : ℝ)) *
        (TauCeti.Probability.negativeBinomialMeasure r (r / (r + μ))).real {0} := by
    rw [zinbDelta_coe ΔStar hr.le hμ.le,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero hr.le hp0 hp1.le,
      zinbZeroMass_def]
  rw [zinbTwoPartMeasure, cond_compl_zero_atomMixture_eq_atomMixture h0 hΔ]

/-- Mass at zero of `zinbTwoPartMeasure` equals `zinbDelta ΔStar r μ`. -/
theorem zinbTwoPartMeasure_real_singleton_zero (ΔStar : unitInterval) (r μ : ℝ) :
    (zinbTwoPartMeasure ΔStar r μ).real {0} = (zinbDelta ΔStar r μ : ℝ) := by
  rw [zinbTwoPartMeasure, map_natCast_real_singleton_zero,
    Measure.cond_compl_zero_atomMixture_zero_real_singleton_zero]

/-- Positive-count PMF of `zinbTwoPartMeasure` in the Gamma parameterization. -/
theorem zinbTwoPartMeasure_real_singleton_nat (ΔStar : unitInterval) {r μ : ℝ} (hr : 0 < r)
    (hμ : 0 < μ) {k : ℕ} (hk : 1 ≤ k) :
    (zinbTwoPartMeasure ΔStar r μ).real {(k : ℝ)} =
      (1 - (zinbDelta ΔStar r μ : ℝ)) * Real.Gamma (r + k) / (Real.Gamma r * k !) *
        (μ / (r + μ)) ^ k / ((r / (r + μ)) ^ (-r) - 1) := by
  have hne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hp0 := div_add_pos hr hμ.le
  have hp1 := div_add_lt_one hr.le hμ
  rw [zinbTwoPartMeasure, map_natCast_real_singleton,
    TauCeti.Probability.negativeBinomialMeasure_cond_compl_zero_atomMixture_zero_real_singleton
      (zinbDelta ΔStar r μ) hr.le hp0 hp1.le hne,
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne', one_sub_div_add hr hμ.le,
    Real.rpow_neg hp0.le r, Real.rpow_eq_pow, add_comm (k : ℝ) r]
  have hpr_pos : 0 < (r / (r + μ)) ^ r := Real.rpow_pos_of_pos hp0 r
  have hpr_lt : (r / (r + μ)) ^ r < 1 := Real.rpow_lt_one hp0.le hp1 hr
  have h1m : 1 - (r / (r + μ)) ^ r ≠ 0 := (sub_pos.mpr hpr_lt).ne'
  have hGr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  have hkf : (k ! : ℝ) ≠ 0 := by positivity
  have hpr_ne : (r / (r + μ)) ^ r ≠ 0 := hpr_pos.ne'
  have hden : ((r / (r + μ)) ^ r)⁻¹ - 1 ≠ 0 := fun heq ↦ by
    have hinv : ((r / (r + μ)) ^ r)⁻¹ = 1 := sub_eq_zero.mp heq
    rw [inv_eq_one] at hinv; exact hpr_lt.ne hinv
  field_simp

/-- Untruncated negative-binomial PMF in the `(μ, r)` parameterization (Section 3.4). -/
theorem negativeBinomialMeasure_param_real_singleton {r μ : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ)
    (k : ℕ) :
    (TauCeti.Probability.negativeBinomialMeasure r (r / (r + μ))).real {k} =
      Real.Gamma (r + k) / (Real.Gamma r * k !) * (μ / (r + μ)) ^ k * (r / (r + μ)) ^ r := by
  rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton hr.le
      (div_add_pos hr hμ) (div_add_le_one hr.le hμ),
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne', one_sub_div_add hr hμ,
    add_comm (k : ℝ) r, mul_comm (k ! : ℝ) (Real.Gamma r)]
  change Real.Gamma (r + k) / (Real.Gamma r * k !) * (r / (r + μ)) ^ r * (μ / (r + μ)) ^ k = _
  ring

/-- Mean of the negative-binomial law in the `(μ, r)` parameterization is `μ`. -/
theorem integral_id_map_cast_negativeBinomialMeasure_param {r μ : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ) :
    ∫ m, m ∂(TauCeti.Probability.negativeBinomialMeasure r (r / (r + μ))).map
      (Nat.cast : ℕ → ℝ) = μ := by
  rw [TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr.le
    (div_add_pos hr hμ) (div_add_le_one hr.le hμ), one_sub_div_add hr hμ]
  have hrne : r ≠ 0 := hr.ne'
  have hsum : r + μ ≠ 0 := (add_pos_of_pos_of_nonneg hr hμ).ne'
  field_simp

/-- Variance of the negative-binomial law in the `(μ, r)` parameterization is `μ + μ ^ 2 / r`. -/
theorem variance_id_map_cast_negativeBinomialMeasure_param {r μ : ℝ} (hr : 0 < r) (hμ : 0 ≤ μ) :
    variance id ((TauCeti.Probability.negativeBinomialMeasure r (r / (r + μ))).map
      (Nat.cast : ℕ → ℝ)) = μ + μ ^ 2 / r := by
  rw [TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hr.le
    (div_add_pos hr hμ) (div_add_le_one hr.le hμ), one_sub_div_add hr hμ]
  have hrne : r ≠ 0 := hr.ne'
  have hsum : r + μ ≠ 0 := (add_pos_of_pos_of_nonneg hr hμ).ne'
  field_simp

/-- Integrability of `id` under `zinbTwoPartMeasure` for `0 < r` and `0 < μ`. -/
theorem integrable_id_zinbTwoPartMeasure (ΔStar : unitInterval) {r μ : ℝ} (hr : 0 < r)
    (hμ : 0 < μ) : Integrable id (zinbTwoPartMeasure ΔStar r μ) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le
    (div_add_pos hr hμ.le) (div_add_lt_one hr.le hμ).le
  have hmem : MemLp (id : ℝ → ℝ) 1
      ((TauCeti.Probability.negativeBinomialMeasure r (r / (r + μ))).map
        (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 1
  rw [zinbTwoPartMeasure_eq_inflated ΔStar hr hμ, Measure.map_natCast_atomMixture_zero]
  exact Integrable.atomMixture (hmem.integrable le_rfl) 0 ΔStar

/-- Mean of a ZINB random variable is `(1 - ΔStar) * μ`. -/
theorem integral_id_zinbTwoPartMeasure (ΔStar : unitInterval) {r μ : ℝ} (hr : 0 < r)
    (hμ : 0 < μ) :
    ∫ m, m ∂zinbTwoPartMeasure ΔStar r μ = (1 - (ΔStar : ℝ)) * μ := by
  rw [zinbTwoPartMeasure_eq_inflated ΔStar hr hμ,
    TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure_atomMixture_zero
      ΔStar hr.le (div_add_pos hr hμ.le) (div_add_lt_one hr.le hμ).le,
    one_sub_div_add hr hμ.le]
  have hrne : r ≠ 0 := hr.ne'
  have hsum : r + μ ≠ 0 := (add_pos hr hμ).ne'
  field_simp

/-- Real mass of `(0, ∞)` under `zinbTwoPartMeasure` is `1 - Δ`. -/
theorem zinbTwoPartMeasure_real_Ioi_zero (ΔStar : unitInterval) {r μ : ℝ} (hr : 0 < r)
    (hμ : 0 < μ) :
    (zinbTwoPartMeasure ΔStar r μ).real (Ioi 0) = 1 - (zinbDelta ΔStar r μ : ℝ) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure_cond_compl_zero
    hr (div_add_pos hr hμ.le) (div_add_lt_one hr.le hμ)
  rw [zinbTwoPartMeasure_eq_twoPartMeasure]
  exact twoPartMeasure_real_Ioi_zero _ _ (map_natCast_cond_compl_zero_Iic_zero _)

/-- Mean of the positive-indicator `1_{(M > 0)}` under a ZINB law is `1 - Δ`. -/
theorem integral_indicator_Ioi_zinbTwoPartMeasure (ΔStar : unitInterval) {r μ : ℝ} (hr : 0 < r)
    (hμ : 0 < μ) :
    ∫ m, (Ioi (0 : ℝ)).indicator 1 m ∂zinbTwoPartMeasure ΔStar r μ =
      1 - (zinbDelta ΔStar r μ : ℝ) := by
  rw [integral_indicator_one measurableSet_Ioi, zinbTwoPartMeasure_real_Ioi_zero ΔStar hr hμ]

/-! ### Section 3.5: Zero-Inflated Poisson (ZIP) Distribution -/

/-- Total zero-inflation weight `Δ = Δ^* + (1 - Δ^*) exp (-λ)` for ZIP. -/
def zipDelta (ΔStar : unitInterval) (lam : ℝ≥0) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((ΔStar : ℝ) + (1 - (ΔStar : ℝ)) * Real.exp (-(lam : ℝ)))

/-- Definitional unfolding of `zipDelta`. -/
theorem zipDelta_def (ΔStar : unitInterval) (lam : ℝ≥0) :
    zipDelta ΔStar lam =
      Set.projIcc 0 1 zero_le_one ((ΔStar : ℝ) + (1 - (ΔStar : ℝ)) * Real.exp (-(lam : ℝ))) := by
  rw [zipDelta]

/-- Real coercion of `zipDelta` equals `ΔStar + (1 - ΔStar) * exp (-lam)`. -/
@[simp]
theorem zipDelta_coe (ΔStar : unitInterval) (lam : ℝ≥0) :
    (zipDelta ΔStar lam : ℝ) = (ΔStar : ℝ) + (1 - (ΔStar : ℝ)) * Real.exp (-(lam : ℝ)) := by
  have hexp : Real.exp (-(lam : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  rw [zipDelta, Set.projIcc_of_mem zero_le_one (convex_mem_Icc ΔStar (Real.exp_nonneg _) hexp)]

/-- Two-part ZIP law on `ℝ`, mixing `δ₀` (`Δ`) with zero-truncated Poisson. -/
def zipTwoPartMeasure (ΔStar : unitInterval) (lam : ℝ≥0) : Measure ℝ :=
  (((poissonMeasure lam)[|{0}ᶜ]).atomMixture 0 (zipDelta ΔStar lam)).map (Nat.cast : ℕ → ℝ)

/-- Definitional unfolding of `zipTwoPartMeasure`. -/
theorem zipTwoPartMeasure_def (ΔStar : unitInterval) (lam : ℝ≥0) :
    zipTwoPartMeasure ΔStar lam =
      (((poissonMeasure lam)[|{0}ᶜ]).atomMixture 0 (zipDelta ΔStar lam)).map
        (Nat.cast : ℕ → ℝ) := by
  rw [zipTwoPartMeasure]

/-- Express `zipTwoPartMeasure` via `twoPartMeasure` on the cast zero-truncated Poisson law. -/
theorem zipTwoPartMeasure_eq_twoPartMeasure (ΔStar : unitInterval) (lam : ℝ≥0) :
    zipTwoPartMeasure ΔStar lam =
      twoPartMeasure (zipDelta ΔStar lam)
        (((poissonMeasure lam)[|{0}ᶜ]).map (Nat.cast : ℕ → ℝ)) := by
  rw [zipTwoPartMeasure, twoPartMeasure, Measure.map_natCast_atomMixture_zero]

private lemma zipTwoPartMeasure_zero (ΔStar : unitInterval) :
    zipTwoPartMeasure ΔStar 0 = Measure.dirac 0 := by
  have hz : zipDelta ΔStar 0 = 1 := by ext; simp
  rw [zipTwoPartMeasure, hz, Measure.atomMixture_one, Measure.map_dirac' (by fun_prop),
    Nat.cast_zero]

/-- A two-part ZIP distribution is a probability measure for every `lam : ℝ≥0`. -/
instance isProbabilityMeasure_zipTwoPartMeasure (ΔStar : unitInterval) (lam : ℝ≥0) :
    IsProbabilityMeasure (zipTwoPartMeasure ΔStar lam) := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · rw [zipTwoPartMeasure_zero]; infer_instance
  · have _ := TauCeti.Probability.isProbabilityMeasure_poissonMeasure_cond_compl_zero hlam
    rw [zipTwoPartMeasure]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Equivalence between the two-part hurdle ZIP law and zero-inflated Poisson. -/
theorem zipTwoPartMeasure_eq_inflated (ΔStar : unitInterval) {lam : ℝ≥0} (hlam : lam ≠ 0) :
    zipTwoPartMeasure ΔStar lam =
      ((poissonMeasure lam).atomMixture 0 ΔStar).map (Nat.cast : ℕ → ℝ) := by
  have h0 : poissonMeasure lam {0} ≠ 1 :=
    TauCeti.Probability.poissonMeasure_singleton_zero_eq_one_iff.not.2 hlam
  have hΔ : (zipDelta ΔStar lam : ℝ) =
      (ΔStar : ℝ) + (1 - (ΔStar : ℝ)) * (poissonMeasure lam).real {0} := by
    rw [zipDelta_coe, TauCeti.Probability.poissonMeasure_real_singleton_zero]
  rw [zipTwoPartMeasure, cond_compl_zero_atomMixture_eq_atomMixture h0 hΔ]

/-- Mass at zero of `zipTwoPartMeasure` equals `zipDelta ΔStar lam`. -/
theorem zipTwoPartMeasure_real_singleton_zero (ΔStar : unitInterval) (lam : ℝ≥0) :
    (zipTwoPartMeasure ΔStar lam).real {0} = (zipDelta ΔStar lam : ℝ) := by
  rw [zipTwoPartMeasure, map_natCast_real_singleton_zero,
    Measure.cond_compl_zero_atomMixture_zero_real_singleton_zero]

/-- Positive-count PMF of `zipTwoPartMeasure`. -/
theorem zipTwoPartMeasure_real_singleton_nat (ΔStar : unitInterval) (lam : ℝ≥0) {k : ℕ}
    (hk : 1 ≤ k) :
    (zipTwoPartMeasure ΔStar lam).real {(k : ℝ)} =
      (1 - (zipDelta ΔStar lam : ℝ)) * (lam : ℝ) ^ k / (k ! * (Real.exp lam - 1)) := by
  rw [zipTwoPartMeasure, map_natCast_real_singleton,
    TauCeti.Probability.poissonMeasure_cond_compl_zero_atomMixture_zero_real_singleton
      (zipDelta ΔStar lam) (Nat.pos_iff_ne_zero.mp hk),
    mul_div_assoc']

/-- Integrability of `id` under `zipTwoPartMeasure`. -/
theorem integrable_id_zipTwoPartMeasure (ΔStar : unitInterval) (lam : ℝ≥0) :
    Integrable id (zipTwoPartMeasure ΔStar lam) := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · rw [zipTwoPartMeasure_zero]; exact integrable_dirac (by simp)
  · rw [zipTwoPartMeasure_eq_inflated ΔStar hlam, Measure.map_natCast_atomMixture_zero]
    exact Integrable.atomMixture
      ((TauCeti.Probability.memLp_id_map_cast_poissonMeasure lam 1).integrable le_rfl) 0 ΔStar

/-- Mean of a ZIP random variable is `(1 - ΔStar) * lam`. -/
theorem integral_id_zipTwoPartMeasure (ΔStar : unitInterval) (lam : ℝ≥0) :
    ∫ m, m ∂zipTwoPartMeasure ΔStar lam = (1 - (ΔStar : ℝ)) * lam := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · rw [zipTwoPartMeasure_zero]; simp
  · rw [zipTwoPartMeasure_eq_inflated ΔStar hlam,
      TauCeti.Probability.integral_id_map_cast_poissonMeasure_atomMixture_zero]

/-- Real mass of `(0, ∞)` under `zipTwoPartMeasure` is `1 - Δ`. -/
theorem zipTwoPartMeasure_real_Ioi_zero (ΔStar : unitInterval) (lam : ℝ≥0) :
    (zipTwoPartMeasure ΔStar lam).real (Ioi 0) = 1 - (zipDelta ΔStar lam : ℝ) := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · rw [zipTwoPartMeasure_zero]; simp
  · have _ := TauCeti.Probability.isProbabilityMeasure_poissonMeasure_cond_compl_zero hlam
    rw [zipTwoPartMeasure_eq_twoPartMeasure]
    exact twoPartMeasure_real_Ioi_zero _ _ (map_natCast_cond_compl_zero_Iic_zero _)

/-- Mean of the positive-indicator `1_{(M > 0)}` under a ZIP law is `1 - Δ`. -/
theorem integral_indicator_Ioi_zipTwoPartMeasure (ΔStar : unitInterval) (lam : ℝ≥0) :
    ∫ m, (Ioi (0 : ℝ)).indicator 1 m ∂zipTwoPartMeasure ΔStar lam =
      1 - (zipDelta ΔStar lam : ℝ) := by
  rw [integral_indicator_one measurableSet_Ioi, zipTwoPartMeasure_real_Ioi_zero ΔStar lam]

/-! ### Section 3.6: False-Zero Detection Probability Mechanism -/

/-- False-zero observation probability `P(M^* = 0 | M = m) = exp (-η² m)` for `m ≤ B` and `0`
for `m > B`. -/
def falseZeroProb (B η m : ℝ) : ℝ :=
  if m ≤ B then Real.exp (-η ^ 2 * m) else 0

/-- Definitional unfolding of `falseZeroProb`. -/
theorem falseZeroProb_def (B η m : ℝ) :
    falseZeroProb B η m = if m ≤ B then Real.exp (-η ^ 2 * m) else 0 := by rw [falseZeroProb]

/-- Evaluation of `falseZeroProb` at or below the threshold `B`. -/
@[simp]
theorem falseZeroProb_of_le {B η m : ℝ} (hm : m ≤ B) :
    falseZeroProb B η m = Real.exp (-η ^ 2 * m) := by
  rw [falseZeroProb, ite_eq_left_iff.mpr (fun h ↦ (h hm).elim)]

/-- Evaluation of `falseZeroProb` strictly above the threshold `B`. -/
@[simp]
theorem falseZeroProb_of_gt {B η m : ℝ} (hm : B < m) : falseZeroProb B η m = 0 := by
  rw [falseZeroProb, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hm h).elim)]

/-- The false-zero observation probability is always nonnegative. -/
theorem falseZeroProb_nonneg (B η m : ℝ) : 0 ≤ falseZeroProb B η m := by
  rw [falseZeroProb]; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- For `0 ≤ m`, the false-zero observation probability is at most one. -/
theorem falseZeroProb_le_one (B η : ℝ) {m : ℝ} (hm : 0 ≤ m) : falseZeroProb B η m ≤ 1 := by
  rw [falseZeroProb]; split_ifs
  · exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg η)) hm)
  · exact zero_le_one

/-- At `m = 0` with `0 ≤ B`, a true zero is observed as zero with probability `1`. -/
theorem falseZeroProb_zero {B : ℝ} (hB : 0 ≤ B) (η : ℝ) : falseZeroProb B η 0 = 1 := by
  rw [falseZeroProb_of_le hB, mul_zero, Real.exp_zero]

/-- For `m > 0`, `falseZeroProb B η m < 1` provided `η ≠ 0` when `m ≤ B`. -/
theorem falseZeroProb_lt_one {B η m : ℝ} (hm : 0 < m) (hη : m ≤ B → η ≠ 0) :
    falseZeroProb B η m < 1 := by
  by_cases hle : m ≤ B
  · rw [falseZeroProb_of_le hle, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_iff.mpr (hη hle))) hm
  · rw [falseZeroProb_of_gt (not_le.mp hle)]; exact zero_lt_one

/-- Positivity of `1 - falseZeroProb B η m` when `m > 0` and `η ≠ 0` if `m ≤ B`. -/
theorem one_sub_falseZeroProb_pos {B η m : ℝ} (hm : 0 < m) (hη : m ≤ B → η ≠ 0) :
    0 < 1 - falseZeroProb B η m :=
  sub_pos.mpr (falseZeroProb_lt_one hm hη)

/-- Nonnegativity of `1 - falseZeroProb B η m` for `0 ≤ m`. -/
theorem one_sub_falseZeroProb_nonneg (B η : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ 1 - falseZeroProb B η m :=
  sub_nonneg.mpr (falseZeroProb_le_one B η hm)

/-- Measurability of `falseZeroProb B η` in `m`. -/
@[fun_prop]
theorem measurable_falseZeroProb (B η : ℝ) : Measurable (falseZeroProb B η) := by
  have h : falseZeroProb B η = fun m ↦ if m ≤ B then Real.exp (-η ^ 2 * m) else 0 := by
    funext m; exact falseZeroProb_def B η m
  rw [h]; exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

/-- `falseZeroProb B η` is antitone on `[0, ∞)`. -/
theorem falseZeroProb_antitoneOn_nonneg (B η : ℝ) : AntitoneOn (falseZeroProb B η) (Ici 0) := by
  intro m₁ _ m₂ _ hle
  by_cases hm₂ : m₂ ≤ B
  · rw [falseZeroProb_of_le hm₂, falseZeroProb_of_le (hle.trans hm₂), Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr (sq_nonneg η))
  · rw [falseZeroProb_of_gt (not_le.mp hm₂)]; exact falseZeroProb_nonneg B η m₁

end Papers.arxiv_2301_10064
