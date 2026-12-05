module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashlyn Maria Mathai, Mahesh Kumar, "Optimal
   variable acceptance sampling plan for exponential distribution using Bayesian estimate under
   Type I hybrid censoring", arXiv:2311.16693, https://arxiv.org/abs/2311.16693v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Repetitive Group Acceptance Sampling Plans and Cost Optimization

Formalization of the repetitive group variable acceptance sampling plan framework and optimization
problems $P_1, P_2$ from Section 3 (Equations (15), (23)--(34)) and Section 4 (integer-threshold
restriction) of Mathai and Kumar (`main.tex`, `arXiv:2311.16693v1`).

## Main declarations

* **Probabilities & series** (Eqs. (23)--(25), (29)--(31)):
  `Papers.arxiv_2311_16693.samplingAcceptProb`,
  `samplingRejectProb`, `samplingContinueProb`, `longRunAcceptProb`, `longRunRejectProb`,
  `expectedSampleCount`, `expectedTestingCost`, standardized `gaussianReal 0 1` and `Real.toNNReal`
  forms, `tsum_continueProb_pow_mul_acceptProb_eq_longRunAcceptProb`,
  `tsum_continueProb_pow_mul_rejectProb_eq_longRunRejectProb`, and
  `tsum_succ_mul_continueProb_pow_eq_expectedSampleCount`.
* **Feasibility, monotonicity & cost lower bound** (Eqs. (15), (26)--(28), (32)--(34)):
  `Papers.arxiv_2311_16693.IsFeasibleThresholds`,
  `Papers.arxiv_2311_16693.IsFeasibleStdThresholds`,
  `isFeasibleThresholds_iff_isFeasibleStdThresholds`, `mul_lt_expectedTestingCost`,
  `longRunAcceptProb_strictAnti_left`, `longRunAcceptProb_strictAnti_right`,
  `longRunRejectProb_strictMono_left`, and `longRunRejectProb_strictMono_right`.
* **Non-attainment & repaired attainment**: `exists_isFeasibleThresholds_expectedTestingCost_lt`,
  `sInf_expectedTestingCost_eq`, `no_minimizer_of_interior_single_threshold`,
  `le_erfInv_of_isFeasibleThresholds`, `exists_upper_bound_of_isFeasibleThresholds`,
  `exists_minimizer_nat_thresholds`, `exists_minimizer_of_gap`,
  `exists_minimizer_of_gap_nonneg`, and `exists_no_minimizer_of_gap_open_zero`.

## Source correspondence

From `main.tex` (Section 3, lines 184--398, and Section 4):
* Eq. (15): `Papers.arxiv_2311_16693.IsFeasibleThresholds`.
* Eqs. (23)--(25), (29)--(31) (`\label{eq23}`--`\label{eq25}`, `\label{eq29}`--`\label{eq31}`):
  `Papers.arxiv_2311_16693.samplingAcceptProb`, `samplingRejectProb`, `samplingContinueProb`,
  `longRunAcceptProb`, `longRunRejectProb`, `expectedSampleCount`, `expectedTestingCost`.
* Eqs. (26)--(28), (32)--(34) (`\label{eq26}`--`\label{eq28}`, `\label{eq32}`--`\label{eq34}`):
  `Papers.arxiv_2311_16693.IsFeasibleStdThresholds` and continuous non-attainment.
* Section 4 Case Study (`line 551`): `Papers.arxiv_2311_16693.exists_minimizer_nat_thresholds`.

## Formalization Notes

1. In Section 3 (`\label{eq26}`--`\label{eq28}`, `\label{eq32}`--`\label{eq34}`), $P_1$ and $P_2$
   minimize $\mathrm{ETC}$ over $0 < t_1 < t_2$. Whenever an interior single threshold $t_0 > 0$
   exists ($p_r(t_0; \vartheta_A) < \alpha$ and $p_a(t_0; \vartheta_U) < \beta$), shrinking
   $t_2 \downarrow t_0$ with $t_1 = t_0$ drives $\mathrm{ETC} \downarrow C \mu_A$, whereas
   $C \mu_A < \mathrm{ETC}$ for every $t_1 < t_2$, so no continuous minimizer exists
   (`Papers.arxiv_2311_16693.no_minimizer_of_interior_single_threshold`). This explains why solver
   outputs in Tables 1--3 collapse $t_1 \approx t_2$ (and in two rows have $t_2 < t_1$).
   Attainment holds under integer restriction (`exists_minimizer_nat_thresholds`) or a positive
   gap $t_2 - t_1 \ge \delta$ with a closed lower bound (`exists_minimizer_of_gap`,
   `exists_minimizer_of_gap_nonneg`).
2. In `line 282`, "expected number of items failed is given by $\frac{1}{1-p_c}$" refers to the
   expected number of samples inspected (`line 280`, `line 346`, Sherman 1965).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_16693

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal Topology

/-! ### Single-sample and repetitive-group probabilities (Eqs. (23)--(25), (29)--(31)) -/

section RepetitiveGroupProbabilities

/-- Single-sample acceptance probability `p_a = 1 - cdf (gaussianReal μ v) t₂`
(Eqs. (23) and (29), matching `P(Y ≥ t₂)` for `v ≠ 0`). -/
def samplingAcceptProb (μ : ℝ) (v : ℝ≥0) (t₂ : ℝ) : ℝ := 1 - cdf (gaussianReal μ v) t₂
/-- Definitional expansion of `Papers.arxiv_2311_16693.samplingAcceptProb`. -/
lemma samplingAcceptProb_def (μ : ℝ) (v : ℝ≥0) (t₂ : ℝ) :
    samplingAcceptProb μ v t₂ = 1 - cdf (gaussianReal μ v) t₂ := rfl

/-- Single-sample rejection probability `p_r = cdf (gaussianReal μ v) t₁`
(Eqs. (24) and (30), matching `P(Y < t₁)` for `v ≠ 0`). -/
def samplingRejectProb (μ : ℝ) (v : ℝ≥0) (t₁ : ℝ) : ℝ := cdf (gaussianReal μ v) t₁
/-- Definitional expansion of `Papers.arxiv_2311_16693.samplingRejectProb`. -/
lemma samplingRejectProb_def (μ : ℝ) (v : ℝ≥0) (t₁ : ℝ) :
    samplingRejectProb μ v t₁ = cdf (gaussianReal μ v) t₁ := rfl

/-- Single-sample continuation probability `p_c = cdf (gaussianReal μ v) t₂ - cdf (gaussianReal μ v)
t₁` (Eqs. (25) and (31), matching `P(t₁ ≤ Y < t₂)` for `v ≠ 0` and `t₁ ≤ t₂`). -/
def samplingContinueProb (μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) : ℝ :=
  cdf (gaussianReal μ v) t₂ - cdf (gaussianReal μ v) t₁
/-- Definitional expansion of `Papers.arxiv_2311_16693.samplingContinueProb`. -/
lemma samplingContinueProb_def (μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) :
    samplingContinueProb μ v t₁ t₂ = cdf (gaussianReal μ v) t₂ - cdf (gaussianReal μ v) t₁ := rfl

/-- Long-run acceptance probability `P_a = p_a / (1 - p_c)` under repetitive group sampling. -/
def longRunAcceptProb (μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) : ℝ :=
  samplingAcceptProb μ v t₂ / (1 - samplingContinueProb μ v t₁ t₂)
/-- Definitional expansion of `Papers.arxiv_2311_16693.longRunAcceptProb`. -/
lemma longRunAcceptProb_def (μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) :
    longRunAcceptProb μ v t₁ t₂ =
      samplingAcceptProb μ v t₂ / (1 - samplingContinueProb μ v t₁ t₂) := rfl

/-- Long-run rejection probability `P_r = p_r / (1 - p_c)` under repetitive group sampling. -/
def longRunRejectProb (μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) : ℝ :=
  samplingRejectProb μ v t₁ / (1 - samplingContinueProb μ v t₁ t₂)
/-- Definitional expansion of `Papers.arxiv_2311_16693.longRunRejectProb`. -/
lemma longRunRejectProb_def (μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) :
    longRunRejectProb μ v t₁ t₂ =
      samplingRejectProb μ v t₁ / (1 - samplingContinueProb μ v t₁ t₂) := rfl

/-- Expected number of inspected samples `(1 - p_c)⁻¹` until a lot decision is reached. -/
def expectedSampleCount (μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) : ℝ :=
  (1 - samplingContinueProb μ v t₁ t₂)⁻¹
/-- Definitional expansion of `Papers.arxiv_2311_16693.expectedSampleCount`. -/
lemma expectedSampleCount_def (μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) :
    expectedSampleCount μ v t₁ t₂ = (1 - samplingContinueProb μ v t₁ t₂)⁻¹ := rfl

/-- Expected testing cost `ETC = C * μ / (1 - p_c)` at mean decision time `μ` and unit cost `C`.
-/
def expectedTestingCost (C μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) : ℝ :=
  C * μ / (1 - samplingContinueProb μ v t₁ t₂)
/-- Definitional expansion of `Papers.arxiv_2311_16693.expectedTestingCost`. -/
lemma expectedTestingCost_def (C μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) :
    expectedTestingCost C μ v t₁ t₂ = C * μ / (1 - samplingContinueProb μ v t₁ t₂) := rfl

/-- Expected testing cost equals `C * μ * expectedSampleCount μ v t₁ t₂`. -/
lemma expectedTestingCost_eq_mul_expectedSampleCount (C μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) :
    expectedTestingCost C μ v t₁ t₂ = C * μ * expectedSampleCount μ v t₁ t₂ := by
  rw [expectedTestingCost_def, expectedSampleCount_def, div_eq_mul_inv]

@[simp, grind =] lemma samplingContinueProb_self (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    samplingContinueProb μ v t t = 0 := by simp [samplingContinueProb_def]
@[simp, grind =] lemma longRunAcceptProb_self (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    longRunAcceptProb μ v t t = samplingAcceptProb μ v t := by simp [longRunAcceptProb_def]
@[simp, grind =] lemma longRunRejectProb_self (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    longRunRejectProb μ v t t = samplingRejectProb μ v t := by simp [longRunRejectProb_def]
@[simp, grind =] lemma expectedSampleCount_self (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    expectedSampleCount μ v t t = 1 := by simp [expectedSampleCount_def]
@[simp, grind =] lemma expectedTestingCost_self (C μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    expectedTestingCost C μ v t t = C * μ := by simp [expectedTestingCost_def]

/-- For `v ≠ 0`, `samplingAcceptProb μ v t₂ = (gaussianReal μ v).real (Set.Ici t₂)`. -/
theorem samplingAcceptProb_eq_measureReal_Ici (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₂ : ℝ) :
    samplingAcceptProb μ v t₂ = (gaussianReal μ v).real (Set.Ici t₂) := by
  have hns : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  rw [measureReal_congr Ioi_ae_eq_Ici.symm, ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, samplingAcceptProb_def]

/-- For `v ≠ 0`, `samplingRejectProb μ v t₁ = (gaussianReal μ v).real (Set.Iio t₁)`. -/
theorem samplingRejectProb_eq_measureReal_Iio (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ : ℝ) :
    samplingRejectProb μ v t₁ = (gaussianReal μ v).real (Set.Iio t₁) := by
  have hns : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, samplingRejectProb_def]

/-- For `v ≠ 0` and `t₁ ≤ t₂`, `samplingContinueProb μ v t₁ t₂ = (gaussianReal μ v).real
(Set.Ico t₁ t₂)`. -/
theorem samplingContinueProb_eq_measureReal_Ico (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    samplingContinueProb μ v t₁ t₂ = (gaussianReal μ v).real (Set.Ico t₁ t₂) := by
  have hns : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  rw [measureReal_congr Ico_ae_eq_Ioc, ← Iic_sdiff_Iic,
    measureReal_sdiff (Iic_subset_Iic.2 ht) measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real,
    samplingContinueProb_def]

/-- Standardization of `samplingAcceptProb` in terms of `1 - cdf (gaussianReal 0 1)`. -/
theorem samplingAcceptProb_eq_one_sub_stdCdf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₂ : ℝ) :
    samplingAcceptProb μ v t₂ = 1 - cdf (gaussianReal 0 1) ((t₂ - μ) / √(v : ℝ)) := by
  rw [samplingAcceptProb_def, cdf_gaussianReal_eq_cdf_zero_one μ hv t₂]

/-- Standardization of `samplingAcceptProb` in terms of `cdf (gaussianReal 0 1)` at
`(μ - t₂) / √v`. -/
theorem samplingAcceptProb_eq_stdCdf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₂ : ℝ) :
    samplingAcceptProb μ v t₂ = cdf (gaussianReal 0 1) ((μ - t₂) / √(v : ℝ)) := by
  rw [samplingAcceptProb_eq_one_sub_stdCdf μ hv t₂,
    show (μ - t₂) / √(v : ℝ) = -((t₂ - μ) / √(v : ℝ)) by ring, cdf_gaussianReal_zero_one_neg]

/-- Standardized upper-tail probability `(gaussianReal 0 1).real (Set.Ici ((t₂ - μ) / √v))`. -/
theorem samplingAcceptProb_eq_std_measureReal_Ici (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₂ : ℝ) :
    samplingAcceptProb μ v t₂ = (gaussianReal 0 1).real (Set.Ici ((t₂ - μ) / √(v : ℝ))) := by
  rw [samplingAcceptProb_eq_one_sub_stdCdf μ hv t₂,
    ← samplingAcceptProb_def 0 1 ((t₂ - μ) / √(v : ℝ)),
    samplingAcceptProb_eq_measureReal_Ici 0 one_ne_zero]

/-- Standardization of `samplingRejectProb` in terms of `cdf (gaussianReal 0 1)`. -/
theorem samplingRejectProb_eq_stdCdf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ : ℝ) :
    samplingRejectProb μ v t₁ = cdf (gaussianReal 0 1) ((t₁ - μ) / √(v : ℝ)) := by
  rw [samplingRejectProb_def, cdf_gaussianReal_eq_cdf_zero_one μ hv t₁]

/-- Standardized lower-tail probability `(gaussianReal 0 1).real (Set.Iio ((t₁ - μ) / √v))`. -/
theorem samplingRejectProb_eq_std_measureReal_Iio (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ : ℝ) :
    samplingRejectProb μ v t₁ = (gaussianReal 0 1).real (Set.Iio ((t₁ - μ) / √(v : ℝ))) := by
  rw [samplingRejectProb_eq_stdCdf μ hv t₁, ← samplingRejectProb_def 0 1 ((t₁ - μ) / √(v : ℝ)),
    samplingRejectProb_eq_measureReal_Iio 0 one_ne_zero]

/-- Standardization of `samplingContinueProb` in terms of `cdf (gaussianReal 0 1)`. -/
theorem samplingContinueProb_eq_stdCdf_sub (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ t₂ : ℝ) :
    samplingContinueProb μ v t₁ t₂ =
      cdf (gaussianReal 0 1) ((t₂ - μ) / √(v : ℝ)) -
        cdf (gaussianReal 0 1) ((t₁ - μ) / √(v : ℝ)) := by
  rw [samplingContinueProb_def, cdf_gaussianReal_eq_cdf_zero_one μ hv t₂,
    cdf_gaussianReal_eq_cdf_zero_one μ hv t₁]

/-- Standardized interval probability
`(gaussianReal 0 1).real (Set.Ico ((t₁ - μ) / √v) ((t₂ - μ) / √v))` for `t₁ ≤ t₂`. -/
theorem samplingContinueProb_eq_std_measureReal_Ico (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    samplingContinueProb μ v t₁ t₂ =
      (gaussianReal 0 1).real (Set.Ico ((t₁ - μ) / √(v : ℝ)) ((t₂ - μ) / √(v : ℝ))) := by
  have hle : (t₁ - μ) / √(v : ℝ) ≤ (t₂ - μ) / √(v : ℝ) :=
    div_le_div_of_nonneg_right (sub_le_sub_right ht μ) (Real.sqrt_nonneg _)
  rw [samplingContinueProb_eq_stdCdf_sub μ hv t₁ t₂,
    ← samplingContinueProb_def 0 1 ((t₁ - μ) / √(v : ℝ)) ((t₂ - μ) / √(v : ℝ)),
    samplingContinueProb_eq_measureReal_Ico 0 one_ne_zero hle]

/-- Real-valued variance helper for `samplingAcceptProb` via `Real.toNNReal`. -/
theorem samplingAcceptProb_toNNReal_eq_one_sub_stdCdf (μ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (t₂ : ℝ) :
    samplingAcceptProb μ σSq.toNNReal t₂ = 1 - cdf (gaussianReal 0 1) ((t₂ - μ) / √σSq) := by
  rw [samplingAcceptProb_eq_one_sub_stdCdf μ (Real.toNNReal_pos.2 hσ).ne' t₂,
    Real.coe_toNNReal σSq hσ.le]

/-- Real-valued variance helper for `samplingRejectProb` via `Real.toNNReal`. -/
theorem samplingRejectProb_toNNReal_eq_stdCdf (μ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (t₁ : ℝ) :
    samplingRejectProb μ σSq.toNNReal t₁ = cdf (gaussianReal 0 1) ((t₁ - μ) / √σSq) := by
  rw [samplingRejectProb_eq_stdCdf μ (Real.toNNReal_pos.2 hσ).ne' t₁,
    Real.coe_toNNReal σSq hσ.le]

/-- Real-valued variance helper for `samplingContinueProb` via `Real.toNNReal`. -/
theorem samplingContinueProb_toNNReal_eq_stdCdf_sub (μ : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (t₁ t₂ : ℝ) :
    samplingContinueProb μ σSq.toNNReal t₁ t₂ =
      cdf (gaussianReal 0 1) ((t₂ - μ) / √σSq) - cdf (gaussianReal 0 1) ((t₁ - μ) / √σSq) := by
  rw [samplingContinueProb_eq_stdCdf_sub μ (Real.toNNReal_pos.2 hσ).ne' t₁ t₂,
    Real.coe_toNNReal σSq hσ.le]

/-- Standardized expression for `expectedTestingCost` matching Eqs. (28) and (34). -/
theorem expectedTestingCost_eq_std_measureReal_Ico (C μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    expectedTestingCost C μ v t₁ t₂ =
      C * μ /
        (1 - (gaussianReal 0 1).real (Set.Ico ((t₁ - μ) / √(v : ℝ)) ((t₂ - μ) / √(v : ℝ)))) := by
  rw [expectedTestingCost_def, samplingContinueProb_eq_std_measureReal_Ico μ hv ht]

/-- Partition identity `p_a + p_r + p_c = 1`. -/
theorem samplingAcceptProb_add_rejectProb_add_continueProb (μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) :
    samplingAcceptProb μ v t₂ + samplingRejectProb μ v t₁ + samplingContinueProb μ v t₁ t₂ = 1 := by
  rw [samplingAcceptProb_def, samplingRejectProb_def, samplingContinueProb_def]; ring

/-- Complement of continuation probability: `1 - p_c = p_a + p_r`. -/
theorem one_sub_samplingContinueProb_eq (μ : ℝ) (v : ℝ≥0) (t₁ t₂ : ℝ) :
    1 - samplingContinueProb μ v t₁ t₂ =
      samplingAcceptProb μ v t₂ + samplingRejectProb μ v t₁ := by
  rw [samplingAcceptProb_def, samplingRejectProb_def, samplingContinueProb_def]; ring

/-- For `v ≠ 0`, `0 < samplingAcceptProb μ v t₂`. -/
theorem samplingAcceptProb_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₂ : ℝ) :
    0 < samplingAcceptProb μ v t₂ := by
  rw [samplingAcceptProb_def, sub_pos]; exact cdf_gaussianReal_lt_one μ hv t₂

/-- For `v ≠ 0`, `samplingAcceptProb μ v t₂ < 1`. -/
theorem samplingAcceptProb_lt_one (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₂ : ℝ) :
    samplingAcceptProb μ v t₂ < 1 := by
  rw [samplingAcceptProb_def, sub_lt_self_iff]; exact cdf_gaussianReal_pos μ hv t₂

/-- For `v ≠ 0`, `0 < samplingRejectProb μ v t₁`. -/
theorem samplingRejectProb_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ : ℝ) :
    0 < samplingRejectProb μ v t₁ := cdf_gaussianReal_pos μ hv t₁

/-- For `v ≠ 0`, `samplingRejectProb μ v t₁ < 1`. -/
theorem samplingRejectProb_lt_one (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ : ℝ) :
    samplingRejectProb μ v t₁ < 1 := cdf_gaussianReal_lt_one μ hv t₁

/-- For `v ≠ 0`, `samplingContinueProb μ v t₁ t₂ < 1`. -/
theorem samplingContinueProb_lt_one_of_ne_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ t₂ : ℝ) :
    samplingContinueProb μ v t₁ t₂ < 1 := by
  rw [samplingContinueProb_def]
  linarith [cdf_gaussianReal_pos μ hv t₁, cdf_gaussianReal_lt_one μ hv t₂]

/-- For `v ≠ 0`, `|samplingContinueProb μ v t₁ t₂| < 1`. -/
theorem abs_samplingContinueProb_lt_one (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ t₂ : ℝ) :
    |samplingContinueProb μ v t₁ t₂| < 1 := by
  rw [abs_lt, samplingContinueProb_def]
  constructor <;> linarith [cdf_gaussianReal_pos μ hv t₁, cdf_gaussianReal_lt_one μ hv t₁,
    cdf_gaussianReal_pos μ hv t₂, cdf_gaussianReal_lt_one μ hv t₂]

/-- When `t₁ ≤ t₂`, `0 ≤ samplingContinueProb μ v t₁ t₂`. -/
theorem samplingContinueProb_nonneg_of_le (μ : ℝ) (v : ℝ≥0) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    0 ≤ samplingContinueProb μ v t₁ t₂ := by
  rw [samplingContinueProb_def, sub_nonneg]; exact monotone_cdf (gaussianReal μ v) ht

/-- When `v ≠ 0` and `t₁ < t₂`, `0 < samplingContinueProb μ v t₁ t₂`. -/
theorem samplingContinueProb_pos_of_lt (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    0 < samplingContinueProb μ v t₁ t₂ := by
  rw [samplingContinueProb_def, sub_pos]; exact strictMono_cdf_gaussianReal μ hv ht

/-- For `v ≠ 0`, `0 < 1 - samplingContinueProb μ v t₁ t₂`. -/
theorem one_sub_samplingContinueProb_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ t₂ : ℝ) :
    0 < 1 - samplingContinueProb μ v t₁ t₂ :=
  sub_pos.2 (samplingContinueProb_lt_one_of_ne_zero μ hv t₁ t₂)

/-- For `v ≠ 0` and `t₁ < t₂`, `1 - samplingContinueProb μ v t₁ t₂ < 1`. -/
theorem one_sub_samplingContinueProb_lt_one_of_lt (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) : 1 - samplingContinueProb μ v t₁ t₂ < 1 :=
  sub_lt_self 1 (samplingContinueProb_pos_of_lt μ hv ht)

/-- For `v ≠ 0`, `0 < longRunAcceptProb μ v t₁ t₂`. -/
theorem longRunAcceptProb_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ t₂ : ℝ) :
    0 < longRunAcceptProb μ v t₁ t₂ :=
  div_pos (samplingAcceptProb_pos μ hv t₂) (one_sub_samplingContinueProb_pos μ hv t₁ t₂)

/-- For `v ≠ 0`, `0 < longRunRejectProb μ v t₁ t₂`. -/
theorem longRunRejectProb_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ t₂ : ℝ) :
    0 < longRunRejectProb μ v t₁ t₂ :=
  div_pos (samplingRejectProb_pos μ hv t₁) (one_sub_samplingContinueProb_pos μ hv t₁ t₂)

/-- For `v ≠ 0`, `longRunAcceptProb μ v t₁ t₂ + longRunRejectProb μ v t₁ t₂ = 1`. -/
theorem longRunAcceptProb_add_longRunRejectProb (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ t₂ : ℝ) :
    longRunAcceptProb μ v t₁ t₂ + longRunRejectProb μ v t₁ t₂ = 1 := by
  have hne := (one_sub_samplingContinueProb_pos μ hv t₁ t₂).ne'
  rw [longRunAcceptProb_def, longRunRejectProb_def, ← add_div,
    ← one_sub_samplingContinueProb_eq, div_self hne]

/-- For `v ≠ 0`, `longRunAcceptProb μ v t₁ t₂ < 1`. -/
theorem longRunAcceptProb_lt_one (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ t₂ : ℝ) :
    longRunAcceptProb μ v t₁ t₂ < 1 := by
  linarith [longRunAcceptProb_add_longRunRejectProb μ hv t₁ t₂, longRunRejectProb_pos μ hv t₁ t₂]

/-- For `v ≠ 0`, `longRunRejectProb μ v t₁ t₂ < 1`. -/
theorem longRunRejectProb_lt_one (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ t₂ : ℝ) :
    longRunRejectProb μ v t₁ t₂ < 1 := by
  linarith [longRunAcceptProb_add_longRunRejectProb μ hv t₁ t₂, longRunAcceptProb_pos μ hv t₁ t₂]

/-- Sherman (1965) geometric series identity `∑' k : ℕ, p_c ^ k * p_a = P_a`. -/
theorem tsum_continueProb_pow_mul_acceptProb_eq_longRunAcceptProb (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (t₁ t₂ : ℝ) :
    ∑' k : ℕ, samplingContinueProb μ v t₁ t₂ ^ k * samplingAcceptProb μ v t₂ =
      longRunAcceptProb μ v t₁ t₂ := by
  have hnorm : ‖samplingContinueProb μ v t₁ t₂‖ < 1 := by
    simpa only [Real.norm_eq_abs] using abs_samplingContinueProb_lt_one μ hv t₁ t₂
  have hsum := (hasSum_choose_mul_geometric_of_norm_lt_one 0 hnorm).mul_right
    (samplingAcceptProb μ v t₂)
  simpa [longRunAcceptProb_def, div_eq_inv_mul, mul_comm] using hsum.tsum_eq

/-- Sherman (1965) geometric series identity `∑' k : ℕ, p_c ^ k * p_r = P_r`. -/
theorem tsum_continueProb_pow_mul_rejectProb_eq_longRunRejectProb (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (t₁ t₂ : ℝ) :
    ∑' k : ℕ, samplingContinueProb μ v t₁ t₂ ^ k * samplingRejectProb μ v t₁ =
      longRunRejectProb μ v t₁ t₂ := by
  have hnorm : ‖samplingContinueProb μ v t₁ t₂‖ < 1 := by
    simpa only [Real.norm_eq_abs] using abs_samplingContinueProb_lt_one μ hv t₁ t₂
  have hsum := (hasSum_choose_mul_geometric_of_norm_lt_one 0 hnorm).mul_right
    (samplingRejectProb μ v t₁)
  simpa [longRunRejectProb_def, div_eq_inv_mul, mul_comm] using hsum.tsum_eq

/-- Sherman (1965) expected sample count series identity
`∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * p_c ^ k * (1 - p_c) = (1 - p_c)⁻¹`. -/
theorem tsum_succ_mul_continueProb_pow_eq_expectedSampleCount (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (t₁ t₂ : ℝ) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * samplingContinueProb μ v t₁ t₂ ^ k *
        (1 - samplingContinueProb μ v t₁ t₂) =
      expectedSampleCount μ v t₁ t₂ := by
  let pc := samplingContinueProb μ v t₁ t₂
  have hnorm : ‖pc‖ < 1 := by
    simpa only [Real.norm_eq_abs] using abs_samplingContinueProb_lt_one μ hv t₁ t₂
  have hne : 1 - pc ≠ 0 := (one_sub_samplingContinueProb_pos μ hv t₁ t₂).ne'
  have hsum := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm).mul_right (1 - pc)
  have htsum : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * pc ^ k * (1 - pc) = 1 / (1 - pc) ^ 2 * (1 - pc) := by
    simpa only [Nat.choose_one_right, one_add_one_eq_two] using hsum.tsum_eq
  rw [htsum, expectedSampleCount_def]
  change 1 / (1 - pc) ^ 2 * (1 - pc) = (1 - pc)⁻¹
  field_simp [hne]

/-- For `v ≠ 0`, `cdf (gaussianReal μ v)` is continuous on `ℝ`. -/
theorem continuous_cdf_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous (cdf (gaussianReal μ v)) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_cdf_gaussianReal μ hv x).continuousAt

/-- For `v ≠ 0`, `samplingContinueProb μ v` is jointly continuous in `(t₁, t₂)`. -/
theorem continuous_samplingContinueProb (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous (fun p : ℝ × ℝ ↦ samplingContinueProb μ v p.1 p.2) := by
  have hcdf := continuous_cdf_gaussianReal μ hv
  simp_rw [samplingContinueProb_def]
  exact (hcdf.comp continuous_snd).sub (hcdf.comp continuous_fst)

/-- For `v ≠ 0`, `longRunRejectProb μ v` is jointly continuous in `(t₁, t₂)`. -/
theorem continuous_longRunRejectProb (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous (fun p : ℝ × ℝ ↦ longRunRejectProb μ v p.1 p.2) := by
  have hcdf := continuous_cdf_gaussianReal μ hv
  simp_rw [longRunRejectProb_def, samplingRejectProb_def]
  exact (hcdf.comp continuous_fst).div
    (continuous_const.sub (continuous_samplingContinueProb μ hv))
    fun p ↦ (one_sub_samplingContinueProb_pos μ hv p.1 p.2).ne'

/-- For `v ≠ 0`, `longRunAcceptProb μ v` is jointly continuous in `(t₁, t₂)`. -/
theorem continuous_longRunAcceptProb (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous (fun p : ℝ × ℝ ↦ longRunAcceptProb μ v p.1 p.2) := by
  have hcdf := continuous_cdf_gaussianReal μ hv
  simp_rw [longRunAcceptProb_def, samplingAcceptProb_def]
  exact (continuous_const.sub (hcdf.comp continuous_snd)).div
    (continuous_const.sub (continuous_samplingContinueProb μ hv))
    fun p ↦ (one_sub_samplingContinueProb_pos μ hv p.1 p.2).ne'

/-- For `v ≠ 0`, `expectedTestingCost C μ v` is jointly continuous in `(t₁, t₂)`. -/
theorem continuous_expectedTestingCost (C μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous (fun p : ℝ × ℝ ↦ expectedTestingCost C μ v p.1 p.2) := by
  simp_rw [expectedTestingCost_def]
  exact continuous_const.div (continuous_const.sub (continuous_samplingContinueProb μ hv))
    fun p ↦ (one_sub_samplingContinueProb_pos μ hv p.1 p.2).ne'

end RepetitiveGroupProbabilities

/-! ### Feasibility, cost lower bound, and monotonicity (Eqs. (15), (26)--(28), (32)--(34)) -/

section FeasibilityAndMonotonicity

/-- Feasibility condition for thresholds `(t₁, t₂)` in optimization problems $P_1$ and $P_2$
(Eqs. (15), (26)--(27), and (32)--(33)). -/
def IsFeasibleThresholds (μA : ℝ) (vA : ℝ≥0) (μU : ℝ) (vU : ℝ≥0)
    (α β t₁ t₂ : ℝ) : Prop :=
  0 < t₁ ∧ t₁ < t₂ ∧ longRunRejectProb μA vA t₁ t₂ ≤ α ∧ longRunAcceptProb μU vU t₁ t₂ ≤ β

/-- Definitional expansion of `Papers.arxiv_2311_16693.IsFeasibleThresholds`. -/
lemma isFeasibleThresholds_def (μA : ℝ) (vA : ℝ≥0) (μU : ℝ) (vU : ℝ≥0)
    (α β t₁ t₂ : ℝ) :
    IsFeasibleThresholds μA vA μU vU α β t₁ t₂ ↔
      0 < t₁ ∧ t₁ < t₂ ∧ longRunRejectProb μA vA t₁ t₂ ≤ α ∧
        longRunAcceptProb μU vU t₁ t₂ ≤ β := Iff.rfl

/-- Explicit standardized Gaussian inequality form of feasibility matching Eqs. (28) and (34). -/
def IsFeasibleStdThresholds (μA : ℝ) (vA : ℝ≥0) (μU : ℝ) (vU : ℝ≥0)
    (α β t₁ t₂ : ℝ) : Prop :=
  0 < t₁ ∧ t₁ < t₂ ∧
    (gaussianReal 0 1).real (Set.Iio ((t₁ - μA) / √(vA : ℝ))) /
      (1 - (gaussianReal 0 1).real
        (Set.Ico ((t₁ - μA) / √(vA : ℝ)) ((t₂ - μA) / √(vA : ℝ)))) ≤ α ∧
    (gaussianReal 0 1).real (Set.Ici ((t₂ - μU) / √(vU : ℝ))) /
      (1 - (gaussianReal 0 1).real
        (Set.Ico ((t₁ - μU) / √(vU : ℝ)) ((t₂ - μU) / √(vU : ℝ)))) ≤ β

/-- Definitional expansion of `Papers.arxiv_2311_16693.IsFeasibleStdThresholds`. -/
lemma isFeasibleStdThresholds_def (μA : ℝ) (vA : ℝ≥0) (μU : ℝ) (vU : ℝ≥0)
    (α β t₁ t₂ : ℝ) :
    IsFeasibleStdThresholds μA vA μU vU α β t₁ t₂ ↔
      0 < t₁ ∧ t₁ < t₂ ∧
        (gaussianReal 0 1).real (Set.Iio ((t₁ - μA) / √(vA : ℝ))) /
          (1 - (gaussianReal 0 1).real
            (Set.Ico ((t₁ - μA) / √(vA : ℝ)) ((t₂ - μA) / √(vA : ℝ)))) ≤ α ∧
        (gaussianReal 0 1).real (Set.Ici ((t₂ - μU) / √(vU : ℝ))) /
          (1 - (gaussianReal 0 1).real
            (Set.Ico ((t₁ - μU) / √(vU : ℝ)) ((t₂ - μU) / √(vU : ℝ)))) ≤ β := Iff.rfl

/-- Equivalence between `IsFeasibleThresholds` and `IsFeasibleStdThresholds` for `vA ≠ 0` and
`vU ≠ 0`. -/
theorem isFeasibleThresholds_iff_isFeasibleStdThresholds (μA : ℝ) {vA : ℝ≥0} (hvA : vA ≠ 0)
    (μU : ℝ) {vU : ℝ≥0} (hvU : vU ≠ 0) (α β t₁ t₂ : ℝ) :
    IsFeasibleThresholds μA vA μU vU α β t₁ t₂ ↔
      IsFeasibleStdThresholds μA vA μU vU α β t₁ t₂ := by
  rw [isFeasibleThresholds_def, isFeasibleStdThresholds_def]
  constructor
  · rintro ⟨ht₁, hlt, hα, hβ⟩
    refine ⟨ht₁, hlt, ?_, ?_⟩
    · rwa [← samplingRejectProb_eq_std_measureReal_Iio μA hvA t₁,
        ← samplingContinueProb_eq_std_measureReal_Ico μA hvA hlt.le, ← longRunRejectProb_def]
    · rwa [← samplingAcceptProb_eq_std_measureReal_Ici μU hvU t₂,
        ← samplingContinueProb_eq_std_measureReal_Ico μU hvU hlt.le, ← longRunAcceptProb_def]
  · rintro ⟨ht₁, hlt, hα, hβ⟩
    refine ⟨ht₁, hlt, ?_, ?_⟩
    · rwa [longRunRejectProb_def, samplingRejectProb_eq_std_measureReal_Iio μA hvA t₁,
        samplingContinueProb_eq_std_measureReal_Ico μA hvA hlt.le]
    · rwa [longRunAcceptProb_def, samplingAcceptProb_eq_std_measureReal_Ici μU hvU t₂,
        samplingContinueProb_eq_std_measureReal_Ico μU hvU hlt.le]

/-- Equivalence between `IsFeasibleThresholds` and explicit `cdf (gaussianReal 0 1)` ratios
when `vA ≠ 0` and `vU ≠ 0`. -/
theorem isFeasibleThresholds_iff_stdCdf (μA : ℝ) {vA : ℝ≥0} (hvA : vA ≠ 0)
    (μU : ℝ) {vU : ℝ≥0} (hvU : vU ≠ 0) (α β t₁ t₂ : ℝ) :
    IsFeasibleThresholds μA vA μU vU α β t₁ t₂ ↔
      0 < t₁ ∧ t₁ < t₂ ∧
        cdf (gaussianReal 0 1) ((t₁ - μA) / √(vA : ℝ)) /
          (1 - (cdf (gaussianReal 0 1) ((t₂ - μA) / √(vA : ℝ)) -
            cdf (gaussianReal 0 1) ((t₁ - μA) / √(vA : ℝ)))) ≤ α ∧
        (1 - cdf (gaussianReal 0 1) ((t₂ - μU) / √(vU : ℝ))) /
          (1 - (cdf (gaussianReal 0 1) ((t₂ - μU) / √(vU : ℝ)) -
            cdf (gaussianReal 0 1) ((t₁ - μU) / √(vU : ℝ)))) ≤ β := by
  rw [isFeasibleThresholds_def, longRunRejectProb_def, longRunAcceptProb_def,
    samplingRejectProb_eq_stdCdf μA hvA t₁, samplingContinueProb_eq_stdCdf_sub μA hvA t₁ t₂,
    samplingAcceptProb_eq_one_sub_stdCdf μU hvU t₂,
    samplingContinueProb_eq_stdCdf_sub μU hvU t₁ t₂]

/-- Whenever `0 < C`, `0 < μA`, `vA ≠ 0`, and `t₁ < t₂`, the expected testing cost strictly exceeds
`C * μA`. -/
theorem mul_lt_expectedTestingCost {C μA : ℝ} (hC : 0 < C) (hμA : 0 < μA)
    {vA : ℝ≥0} (hvA : vA ≠ 0) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    C * μA < expectedTestingCost C μA vA t₁ t₂ := by
  have hden_pos := one_sub_samplingContinueProb_pos μA hvA t₁ t₂
  have hden_lt := one_sub_samplingContinueProb_lt_one_of_lt μA hvA ht
  rw [expectedTestingCost_def, lt_div_iff₀ hden_pos]
  exact mul_lt_of_lt_one_right (mul_pos hC hμA) hden_lt

/-- Non-strict lower bound `C * μA ≤ expectedTestingCost C μA vA t₁ t₂` when `0 ≤ C`, `0 ≤ μA`,
`vA ≠ 0`, and `t₁ ≤ t₂`. -/
theorem mul_le_expectedTestingCost {C μA : ℝ} (hC : 0 ≤ C) (hμA : 0 ≤ μA)
    {vA : ℝ≥0} (hvA : vA ≠ 0) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    C * μA ≤ expectedTestingCost C μA vA t₁ t₂ := by
  have hden_pos := one_sub_samplingContinueProb_pos μA hvA t₁ t₂
  have hden_le : 1 - samplingContinueProb μA vA t₁ t₂ ≤ 1 :=
    sub_le_self 1 (samplingContinueProb_nonneg_of_le μA vA ht)
  rw [expectedTestingCost_def, le_div_iff₀ hden_pos]
  exact mul_le_of_le_one_right (mul_nonneg hC hμA) hden_le

/-- Fixing `t₂`, `longRunAcceptProb μ v t₁ t₂` strictly decreases as `t₁` increases (`v ≠ 0`). -/
theorem longRunAcceptProb_strictAnti_left (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₂ : ℝ) :
    StrictAnti (fun t₁ ↦ longRunAcceptProb μ v t₁ t₂) := by
  intro t₁ t₁' hlt; dsimp only
  have hden_lt : 1 - samplingContinueProb μ v t₁ t₂ < 1 - samplingContinueProb μ v t₁' t₂ := by
    rw [samplingContinueProb_def, samplingContinueProb_def]
    linarith [strictMono_cdf_gaussianReal μ hv hlt]
  rw [longRunAcceptProb_def, longRunAcceptProb_def]
  exact div_lt_div_of_pos_left (samplingAcceptProb_pos μ hv t₂)
    (one_sub_samplingContinueProb_pos μ hv t₁ t₂) hden_lt

/-- Fixing `t₂`, `longRunRejectProb μ v t₁ t₂` strictly increases as `t₁` increases (`v ≠ 0`). -/
theorem longRunRejectProb_strictMono_left (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₂ : ℝ) :
    StrictMono (fun t₁ ↦ longRunRejectProb μ v t₁ t₂) := by
  intro t₁ t₁' hlt
  linarith [longRunAcceptProb_add_longRunRejectProb μ hv t₁ t₂,
    longRunAcceptProb_add_longRunRejectProb μ hv t₁' t₂,
    longRunAcceptProb_strictAnti_left μ hv t₂ hlt]

/-- Fixing `t₁`, `longRunRejectProb μ v t₁ t₂` strictly increases with `t₂`, i.e., strictly
decreases as `t₂` decreases (`v ≠ 0`). -/
theorem longRunRejectProb_strictMono_right (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ : ℝ) :
    StrictMono (fun t₂ ↦ longRunRejectProb μ v t₁ t₂) := by
  intro t₂ t₂' hlt; dsimp only
  have hden_lt : 1 - samplingContinueProb μ v t₁ t₂' < 1 - samplingContinueProb μ v t₁ t₂ := by
    rw [samplingContinueProb_def, samplingContinueProb_def]
    linarith [strictMono_cdf_gaussianReal μ hv hlt]
  rw [longRunRejectProb_def, longRunRejectProb_def]
  exact div_lt_div_of_pos_left (samplingRejectProb_pos μ hv t₁)
    (one_sub_samplingContinueProb_pos μ hv t₁ t₂') hden_lt

/-- Fixing `t₁`, `longRunAcceptProb μ v t₁ t₂` strictly decreases as `t₂` increases (`v ≠ 0`). -/
theorem longRunAcceptProb_strictAnti_right (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t₁ : ℝ) :
    StrictAnti (fun t₂ ↦ longRunAcceptProb μ v t₁ t₂) := by
  intro t₂ t₂' hlt
  linarith [longRunAcceptProb_add_longRunRejectProb μ hv t₁ t₂,
    longRunAcceptProb_add_longRunRejectProb μ hv t₁ t₂',
    longRunRejectProb_strictMono_right μ hv t₁ hlt]

end FeasibilityAndMonotonicity

/-! ### Continuous non-attainment when an interior single threshold exists -/

section NonAttainment

/-- When an interior single-threshold point `t₀ > 0` satisfies `p_r(t₀; μA, vA) < α` and
`p_a(t₀; μU, vU) < β`, feasible pairs `(t₁, t₂)` come arbitrarily close to `C * μA` from above.
-/
theorem exists_isFeasibleThresholds_expectedTestingCost_lt
    {μA μU α β C : ℝ} {vA vU : ℝ≥0} (hvA : vA ≠ 0) (hvU : vU ≠ 0)
    (ht₀ : ∃ t₀ > 0, samplingRejectProb μA vA t₀ < α ∧ samplingAcceptProb μU vU t₀ < β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₁ t₂ : ℝ, IsFeasibleThresholds μA vA μU vU α β t₁ t₂ ∧
      expectedTestingCost C μA vA t₁ t₂ < C * μA + ε := by
  rcases ht₀ with ⟨t₀, ht₀_pos, hα, hβ⟩
  have hf1 : Tendsto (fun t₂ ↦ longRunRejectProb μA vA t₀ t₂) (𝓝 t₀)
      (𝓝 (samplingRejectProb μA vA t₀)) := by
    have hc : Continuous fun t₂ : ℝ ↦ longRunRejectProb μA vA t₀ t₂ :=
      (continuous_longRunRejectProb μA hvA).comp (continuous_const.prodMk continuous_id)
    simpa only [longRunRejectProb_self] using hc.tendsto t₀
  have hf2 : Tendsto (fun t₂ ↦ expectedTestingCost C μA vA t₀ t₂) (𝓝 t₀) (𝓝 (C * μA)) := by
    have hc : Continuous fun t₂ : ℝ ↦ expectedTestingCost C μA vA t₀ t₂ :=
      (continuous_expectedTestingCost C μA hvA).comp (continuous_const.prodMk continuous_id)
    simpa only [expectedTestingCost_self] using hc.tendsto t₀
  have hev : ∀ᶠ t₂ in 𝓝 t₀, longRunRejectProb μA vA t₀ t₂ < α ∧
      expectedTestingCost C μA vA t₀ t₂ < C * μA + ε :=
    (hf1.eventually (eventually_lt_nhds hα)).and
      (hf2.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : dist (t₀ + δ / 2) t₀ < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
  obtain ⟨hPr_lt, hETC_lt⟩ := hball hmem
  have hPa_lt : longRunAcceptProb μU vU t₀ (t₀ + δ / 2) < β := by
    have hlt := longRunAcceptProb_strictAnti_right μU hvU t₀ (lt_add_of_pos_right t₀ (half_pos hδ))
    dsimp only at hlt; rw [longRunAcceptProb_self] at hlt; exact hlt.trans hβ
  exact ⟨t₀, t₀ + δ / 2, ⟨ht₀_pos, lt_add_of_pos_right t₀ (half_pos hδ), hPr_lt.le, hPa_lt.le⟩,
    hETC_lt⟩

/-- Under the interior single-threshold condition, the infimum of `expectedTestingCost` over all
feasible pairs `(t₁, t₂)` equals `C * μA`. -/
theorem sInf_expectedTestingCost_eq
    {μA μU α β C : ℝ} {vA vU : ℝ≥0} (hvA : vA ≠ 0) (hvU : vU ≠ 0)
    (hC : 0 ≤ C) (hμA : 0 ≤ μA)
    (ht₀ : ∃ t₀ > 0, samplingRejectProb μA vA t₀ < α ∧ samplingAcceptProb μU vU t₀ < β) :
    sInf { c : ℝ | ∃ t₁ t₂ : ℝ, IsFeasibleThresholds μA vA μU vU α β t₁ t₂ ∧
      c = expectedTestingCost C μA vA t₁ t₂ } = C * μA := by
  set S : Set ℝ := { c : ℝ | ∃ t₁ t₂ : ℝ, IsFeasibleThresholds μA vA μU vU α β t₁ t₂ ∧
    c = expectedTestingCost C μA vA t₁ t₂ }
  obtain ⟨t₁₀, t₂₀, hfeas₀, _⟩ :=
    exists_isFeasibleThresholds_expectedTestingCost_lt (C := C) hvA hvU ht₀ one_pos
  have hne : S.Nonempty := ⟨expectedTestingCost C μA vA t₁₀ t₂₀, t₁₀, t₂₀, hfeas₀, rfl⟩
  have hbdd : BddBelow S := ⟨C * μA, by
    rintro c ⟨t₁, t₂, hfeas, rfl⟩; exact mul_le_expectedTestingCost hC hμA hvA hfeas.2.1.le⟩
  refine le_antisymm ?_ (le_csInf hne ?_)
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨t₁, t₂, hfeas, hlt⟩ :=
      exists_isFeasibleThresholds_expectedTestingCost_lt (C := C) hvA hvU ht₀ hε
    exact (csInf_le hbdd ⟨t₁, t₂, hfeas, rfl⟩).trans_lt hlt
  · rintro c ⟨t₁, t₂, hfeas, rfl⟩; exact mul_le_expectedTestingCost hC hμA hvA hfeas.2.1.le

/-- Non-attainment for the continuous optimization problems $P_1, P_2$: when `0 < C`, `0 < μA`,
`vA ≠ 0`, `vU ≠ 0`, and an interior single threshold `t₀ > 0` exists, no feasible `(t₁, t₂)`
minimizes `expectedTestingCost`. -/
theorem no_minimizer_of_interior_single_threshold
    {μA μU α β C : ℝ} {vA vU : ℝ≥0} (hvA : vA ≠ 0) (hvU : vU ≠ 0)
    (hC : 0 < C) (hμA : 0 < μA)
    (ht₀ : ∃ t₀ > 0, samplingRejectProb μA vA t₀ < α ∧ samplingAcceptProb μU vU t₀ < β) :
    ∀ t₁ t₂ : ℝ, IsFeasibleThresholds μA vA μU vU α β t₁ t₂ →
      ∃ t₁' t₂' : ℝ, IsFeasibleThresholds μA vA μU vU α β t₁' t₂' ∧
        expectedTestingCost C μA vA t₁' t₂' < expectedTestingCost C μA vA t₁ t₂ := by
  intro t₁ t₂ hfeas
  have hgt := mul_lt_expectedTestingCost hC hμA hvA hfeas.2.1
  obtain ⟨t₁', t₂', hfeas', hlt⟩ :=
    exists_isFeasibleThresholds_expectedTestingCost_lt (C := C) hvA hvU ht₀ (sub_pos.2 hgt)
  exact ⟨t₁', t₂', hfeas', by linarith⟩

/-- Non-vacuity witness for the interior single-threshold condition whenever `0 < μU < μA`,
`α = 1 / 2`, `β = 1 / 2`, and both variances are nonzero. -/
theorem exists_interior_single_threshold_of_lt
    {μU μA : ℝ} (hU : 0 < μU) (hUA : μU < μA) {vA vU : ℝ≥0} (hvA : vA ≠ 0) (hvU : vU ≠ 0) :
    ∃ t₀ > 0, samplingRejectProb μA vA t₀ < 1 / 2 ∧ samplingAcceptProb μU vU t₀ < 1 / 2 := by
  let t₀ := (μU + μA) / 2
  refine ⟨t₀, by dsimp [t₀]; linarith, ?_, ?_⟩
  · rw [samplingRejectProb_def, ← cdf_gaussianReal_self μA hvA]
    exact strictMono_cdf_gaussianReal μA hvA (by dsimp [t₀]; linarith)
  · rw [samplingAcceptProb_def]
    have hlt := strictMono_cdf_gaussianReal μU hvU (show μU < t₀ by dsimp [t₀]; linarith)
    rw [cdf_gaussianReal_self μU hvU] at hlt; linarith

end NonAttainment

/-! ### Explicit upper bound and repaired attainment (integer and gap-constrained) -/

section UpperBoundAndAttainment

private theorem cdf_le_of_longRunRejectProb_le
    {μA : ℝ} {vA : ℝ≥0} (hvA : vA ≠ 0) {α t₁ t₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (ht₁ : 0 ≤ t₁)
    (hPr : longRunRejectProb μA vA t₁ t₂ ≤ α) :
    cdf (gaussianReal μA vA) t₂ ≤ 1 - (1 - α) / α * cdf (gaussianReal μA vA) 0 := by
  have hden_pos := one_sub_samplingContinueProb_pos μA hvA t₁ t₂
  rw [longRunRejectProb_def, samplingRejectProb_def, div_le_iff₀ hden_pos,
    samplingContinueProb_def] at hPr
  have hmono := monotone_cdf (gaussianReal μA vA) ht₁
  have h1 : (1 - α) * cdf (gaussianReal μA vA) 0 ≤ (1 - α) * cdf (gaussianReal μA vA) t₁ :=
    mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 hα₁.le)
  have h2 : (1 - α) * cdf (gaussianReal μA vA) t₁ ≤ α * (1 - cdf (gaussianReal μA vA) t₂) := by
    linarith
  have h3 : (1 - α) / α * cdf (gaussianReal μA vA) 0 ≤ 1 - cdf (gaussianReal μA vA) t₂ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hα₀]; linarith
  linarith

/-- Explicit `Real.erfInv` upper bound on `t₂` for any feasible pair `(t₁, t₂)` when `vA ≠ 0`
and `0 < α < 1`. -/
theorem le_erfInv_of_isFeasibleThresholds
    {μA μU α β t₁ t₂ : ℝ} {vA vU : ℝ≥0} (hvA : vA ≠ 0)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hfeas : IsFeasibleThresholds μA vA μU vU α β t₁ t₂) :
    t₂ ≤ μA + √(2 * (vA : ℝ)) *
      Real.erfInv (2 * (1 - (1 - α) / α * cdf (gaussianReal μA vA) 0) - 1) := by
  set p := 1 - (1 - α) / α * cdf (gaussianReal μA vA) 0
  have hcdf_le := cdf_le_of_longRunRejectProb_le hvA hα₀ hα₁ hfeas.1.le hfeas.2.2.1
  have hp_pos : 0 < p := (cdf_gaussianReal_pos μA hvA t₂).trans_le hcdf_le
  have hp_lt_one : p < 1 := by
    have h0 := cdf_gaussianReal_pos μA hvA 0
    have hratio : 0 < (1 - α) / α := div_pos (sub_pos.2 hα₁) hα₀
    linarith [mul_pos hratio h0]
  have hy : 2 * p - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc : 0 < √(2 * (vA : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have herf : TauCeti.Real.erf ((t₂ - μA) / √(2 * (vA : ℝ))) ≤ 2 * p - 1 := by
    rw [cdf_gaussianReal_eq μA hvA t₂] at hcdf_le; linarith
  have hdiv := (Real.le_erfInv_iff hy).2 herf
  rw [div_le_iff₀ hc] at hdiv; linarith

private theorem exists_upper_bound_of_longRunRejectProb_le
    (μA : ℝ) {vA : ℝ≥0} (hvA : vA ≠ 0) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ T : ℝ, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → longRunRejectProb μA vA t₁ t₂ ≤ α → t₂ ≤ T := by
  set p := 1 - (1 - α) / α * cdf (gaussianReal μA vA) 0
  have hp_lt_one : p < 1 := by
    have h0 := cdf_gaussianReal_pos μA hvA 0
    have hratio : 0 < (1 - α) / α := div_pos (sub_pos.2 hα₁) hα₀
    linarith [mul_pos hratio h0]
  obtain ⟨T, hT⟩ := ((tendsto_cdf_atTop (gaussianReal μA vA)).eventually
    (eventually_gt_nhds hp_lt_one)).exists
  refine ⟨T, fun t₁ t₂ ht₁ hPr ↦ ?_⟩
  have hcdf_le := cdf_le_of_longRunRejectProb_le hvA hα₀ hα₁ ht₁ hPr
  by_contra hnot
  exact absurd (hT.trans_le (monotone_cdf (gaussianReal μA vA) (not_le.1 hnot).le))
    (not_lt.2 hcdf_le)

/-- Every feasible threshold pair `(t₁, t₂)` satisfies `t₂ ≤ T` for a uniform upper bound `T`
depending only on `μA, vA, α` (`vA ≠ 0`, `0 < α < 1`). -/
theorem exists_upper_bound_of_isFeasibleThresholds
    (μA : ℝ) {vA : ℝ≥0} (hvA : vA ≠ 0) (μU : ℝ) (vU : ℝ≥0)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (β : ℝ) :
    ∃ T : ℝ, ∀ t₁ t₂ : ℝ, IsFeasibleThresholds μA vA μU vU α β t₁ t₂ → t₂ ≤ T := by
  obtain ⟨T, hT⟩ := exists_upper_bound_of_longRunRejectProb_le μA hvA hα₀ hα₁
  exact ⟨T, fun t₁ t₂ hfeas ↦ hT t₁ t₂ hfeas.1.le hfeas.2.2.1⟩

/-- Integer-threshold attainment (as in the Section 4 case study): whenever `vA ≠ 0`, `0 < α < 1`,
and at least one integer pair `(k₁, k₂) : ℕ × ℕ` is feasible, an optimal integer pair
`(k₁Opt, k₂Opt)` minimizing `expectedTestingCost` over all feasible integer pairs exists. -/
theorem exists_minimizer_nat_thresholds
    {μA μU α β C : ℝ} {vA vU : ℝ≥0} (hvA : vA ≠ 0)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hne : ∃ k₁ k₂ : ℕ, IsFeasibleThresholds μA vA μU vU α β k₁ k₂) :
    ∃ k₁Opt k₂Opt : ℕ, IsFeasibleThresholds μA vA μU vU α β k₁Opt k₂Opt ∧
      ∀ k₁ k₂ : ℕ, IsFeasibleThresholds μA vA μU vU α β k₁ k₂ →
        expectedTestingCost C μA vA k₁Opt k₂Opt ≤ expectedTestingCost C μA vA k₁ k₂ := by
  classical
  obtain ⟨T, hT⟩ := exists_upper_bound_of_isFeasibleThresholds μA hvA μU vU hα₀ hα₁ β
  set S : Finset (ℕ × ℕ) := (Finset.range (⌊T⌋₊ + 1) ×ˢ Finset.range (⌊T⌋₊ + 1)).filter
    fun p ↦ IsFeasibleThresholds μA vA μU vU α β p.1 p.2
  have hmem : ∀ k₁ k₂ : ℕ, IsFeasibleThresholds μA vA μU vU α β k₁ k₂ → (k₁, k₂) ∈ S := by
    intro k₁ k₂ hfeas
    have hk₂_floor : k₂ ≤ ⌊T⌋₊ := Nat.le_floor (hT k₁ k₂ hfeas)
    have hk₁_lt : k₁ < k₂ := by exact_mod_cast hfeas.2.1
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hfeas⟩
    · exact Finset.mem_range.2 (by omega)
    · exact Finset.mem_range.2 (by omega)
  obtain ⟨k₁₀, k₂₀, hfeas₀⟩ := hne
  obtain ⟨⟨k₁Opt, k₂Opt⟩, hp_mem, hp_min⟩ := Finset.exists_min_image S
    (fun p ↦ expectedTestingCost C μA vA p.1 p.2) ⟨(k₁₀, k₂₀), hmem k₁₀ k₂₀ hfeas₀⟩
  exact ⟨k₁Opt, k₂Opt, (Finset.mem_filter.1 hp_mem).2, fun k₁ k₂ hfeas ↦
    hp_min (k₁, k₂) (hmem k₁ k₂ hfeas)⟩

private theorem exists_minimizer_of_closed_bounded_set
    {μA μU α β C δ : ℝ} {vA : ℝ≥0} (hvA : vA ≠ 0) (vU : ℝ≥0)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ : 0 < δ)
    {S : Set (ℝ × ℝ)} (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hS_sub : ∀ p ∈ S,
      0 ≤ p.1 ∧ δ ≤ p.2 - p.1 ∧ longRunRejectProb μA vA p.1 p.2 ≤ α ∧
        longRunAcceptProb μU vU p.1 p.2 ≤ β) :
    ∃ t₁Opt t₂Opt : ℝ, (t₁Opt, t₂Opt) ∈ S ∧
      ∀ t₁ t₂ : ℝ, (t₁, t₂) ∈ S →
        expectedTestingCost C μA vA t₁Opt t₂Opt ≤ expectedTestingCost C μA vA t₁ t₂ := by
  obtain ⟨T, hT⟩ := exists_upper_bound_of_longRunRejectProb_le μA hvA hα₀ hα₁
  have hbox : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.prod isCompact_Icc
  have hS_box : S ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T := by
    intro p hp
    rcases hS_sub p hp with ⟨hp1, hgap, hPr, _⟩
    have hle : p.1 ≤ p.2 := by linarith
    have hp2 : p.2 ≤ T := hT p.1 p.2 hp1 hPr
    exact ⟨⟨hp1, hle.trans hp2⟩, ⟨hp1.trans hle, hp2⟩⟩
  obtain ⟨⟨t₁Opt, t₂Opt⟩, hmem, hmin⟩ := (hbox.of_isClosed_subset hS_closed hS_box).exists_isMinOn
    hS_ne (continuous_expectedTestingCost C μA hvA).continuousOn
  exact ⟨t₁Opt, t₂Opt, hmem, fun t₁ t₂ hp ↦ hmin hp⟩

private theorem isClosed_gap_constraints
    (μA : ℝ) {vA : ℝ≥0} (hvA : vA ≠ 0) (μU : ℝ) {vU : ℝ≥0} (hvU : vU ≠ 0) (α β δ : ℝ) :
    IsClosed { p : ℝ × ℝ | δ ≤ p.2 - p.1 ∧
      longRunRejectProb μA vA p.1 p.2 ≤ α ∧ longRunAcceptProb μU vU p.1 p.2 ≤ β } :=
  (isClosed_Ici.preimage (continuous_snd.sub continuous_fst)).inter
    ((isClosed_Iic.preimage (continuous_longRunRejectProb μA hvA)).inter
      (isClosed_Iic.preimage (continuous_longRunAcceptProb μU hvU)))

/-- Gap-constrained continuous attainment with a positive lower threshold bound `t₀ ≤ t₁`:
whenever `vA ≠ 0`, `vU ≠ 0`, `0 < α < 1`, `0 < t₀`, `0 < δ`, and the feasible set with
`t₀ ≤ t₁` and `δ ≤ t₂ - t₁` is nonempty, `expectedTestingCost` attains its minimum. -/
theorem exists_minimizer_of_gap
    {μA μU α β C t₀ δ : ℝ} {vA vU : ℝ≥0} (hvA : vA ≠ 0) (hvU : vU ≠ 0)
    (hα₀ : 0 < α) (hα₁ : α < 1) (ht₀ : 0 < t₀) (hδ : 0 < δ)
    (hne : ∃ t₁ t₂ : ℝ, t₀ ≤ t₁ ∧ δ ≤ t₂ - t₁ ∧
      IsFeasibleThresholds μA vA μU vU α β t₁ t₂) :
    ∃ t₁Opt t₂Opt : ℝ, t₀ ≤ t₁Opt ∧ δ ≤ t₂Opt - t₁Opt ∧
      IsFeasibleThresholds μA vA μU vU α β t₁Opt t₂Opt ∧
      ∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → δ ≤ t₂ - t₁ →
        IsFeasibleThresholds μA vA μU vU α β t₁ t₂ →
        expectedTestingCost C μA vA t₁Opt t₂Opt ≤ expectedTestingCost C μA vA t₁ t₂ := by
  set S : Set (ℝ × ℝ) := { p : ℝ × ℝ | t₀ ≤ p.1 ∧ δ ≤ p.2 - p.1 ∧
    IsFeasibleThresholds μA vA μU vU α β p.1 p.2 }
  have hS_eq : S = { p : ℝ × ℝ | t₀ ≤ p.1 } ∩
      { p : ℝ × ℝ | δ ≤ p.2 - p.1 ∧
        longRunRejectProb μA vA p.1 p.2 ≤ α ∧ longRunAcceptProb μU vU p.1 p.2 ≤ β } := by
    ext p; simp only [S, mem_inter_iff, mem_ofPred_eq, isFeasibleThresholds_def]
    exact ⟨fun ⟨h1, h2, _, _, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, ht₀.trans_le h1, by linarith, h3, h4⟩⟩
  have hS_closed : IsClosed S := hS_eq ▸
    (isClosed_Ici.preimage continuous_fst).inter (isClosed_gap_constraints μA hvA μU hvU α β δ)
  obtain ⟨t₁₀, t₂₀, h1, h2, hfeas⟩ := hne
  obtain ⟨t₁Opt, t₂Opt, hmem, hmin⟩ := exists_minimizer_of_closed_bounded_set (C := C) hvA vU
    hα₀ hα₁ hδ hS_closed ⟨(t₁₀, t₂₀), h1, h2, hfeas⟩ fun p hp ↦
      ⟨(ht₀.trans_le hp.1).le, hp.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  exact ⟨t₁Opt, t₂Opt, hmem.1, hmem.2.1, hmem.2.2, fun t₁ t₂ ht₁ hgap hfeas ↦
    hmin t₁ t₂ ⟨ht₁, hgap, hfeas⟩⟩

/-- Gap-constrained continuous attainment on the closed nonnegative threshold domain `0 ≤ t₁`:
whenever `vA ≠ 0`, `vU ≠ 0`, `0 < α < 1`, `0 < δ`, and the closed gap-constrained set is
nonempty, `expectedTestingCost` attains its minimum. -/
theorem exists_minimizer_of_gap_nonneg
    {μA μU α β C δ : ℝ} {vA vU : ℝ≥0} (hvA : vA ≠ 0) (hvU : vU ≠ 0)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ : 0 < δ)
    (hne : ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ δ ≤ t₂ - t₁ ∧
      longRunRejectProb μA vA t₁ t₂ ≤ α ∧ longRunAcceptProb μU vU t₁ t₂ ≤ β) :
    ∃ t₁Opt t₂Opt : ℝ, 0 ≤ t₁Opt ∧ δ ≤ t₂Opt - t₁Opt ∧
      longRunRejectProb μA vA t₁Opt t₂Opt ≤ α ∧ longRunAcceptProb μU vU t₁Opt t₂Opt ≤ β ∧
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → δ ≤ t₂ - t₁ →
        longRunRejectProb μA vA t₁ t₂ ≤ α → longRunAcceptProb μU vU t₁ t₂ ≤ β →
        expectedTestingCost C μA vA t₁Opt t₂Opt ≤ expectedTestingCost C μA vA t₁ t₂ := by
  set S : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 ≤ p.1 ∧ δ ≤ p.2 - p.1 ∧
    longRunRejectProb μA vA p.1 p.2 ≤ α ∧ longRunAcceptProb μU vU p.1 p.2 ≤ β }
  have hS_closed : IsClosed S :=
    (isClosed_Ici.preimage continuous_fst).inter (isClosed_gap_constraints μA hvA μU hvU α β δ)
  obtain ⟨t₁₀, t₂₀, h1, h2, h3, h4⟩ := hne
  obtain ⟨t₁Opt, t₂Opt, hmem, hmin⟩ := exists_minimizer_of_closed_bounded_set (C := C) hvA vU
    hα₀ hα₁ hδ hS_closed ⟨(t₁₀, t₂₀), h1, h2, h3, h4⟩ fun p hp ↦ hp
  exact ⟨t₁Opt, t₂Opt, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, fun t₁ t₂ ht₁ hgap hPr hPa ↦
    hmin t₁ t₂ ⟨ht₁, hgap, hPr, hPa⟩⟩

private theorem cdf_gaussianReal_one_reflect (m x : ℝ) :
    cdf (gaussianReal m 1) (2 * m - x) = 1 - cdf (gaussianReal m 1) x := by
  rw [cdf_gaussianReal_eq_cdf_zero_one m one_ne_zero (2 * m - x),
    cdf_gaussianReal_eq_cdf_zero_one m one_ne_zero x,
    show (2 * m - x - m) / √((1 : ℝ≥0) : ℝ) = -((x - m) / √((1 : ℝ≥0) : ℝ)) by ring,
    cdf_gaussianReal_zero_one_neg]

private theorem continueProb_two_one_strict_gt {t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ ≤ 1) :
    samplingContinueProb 2 1 0 2 < samplingContinueProb 2 1 t₁ (t₁ + 2) := by
  have hsplit : samplingContinueProb 2 1 t₁ (t₁ + 2) - samplingContinueProb 2 1 0 2 =
      (cdf (gaussianReal 2 1) (t₁ + 2) - cdf (gaussianReal 2 1) 2) -
        (cdf (gaussianReal 2 1) t₁ - cdf (gaussianReal 2 1) 0) := by
    rw [samplingContinueProb_def, samplingContinueProb_def]; ring
  rw [← sub_pos, hsplit]
  have hleft : cdf (gaussianReal 2 1) (t₁ + 2) - cdf (gaussianReal 2 1) 2 =
      (1 / √π) * ∫ s in (0 : ℝ)..(t₁ / √2), rexp (-s ^ 2) := by
    rw [cdf_gaussianReal_eq 2 one_ne_zero (t₁ + 2), cdf_gaussianReal_eq 2 one_ne_zero 2]
    simp only [NNReal.coe_one, mul_one, sub_self, zero_div, add_sub_cancel_right]
    rw [TauCeti.Real.erf_zero, TauCeti.Real.erf_def]
    have hπ : √π ≠ 0 := by positivity
    field_simp; ring
  have hright : cdf (gaussianReal 2 1) t₁ - cdf (gaussianReal 2 1) 0 =
      (1 / √π) * ∫ s in ((2 - t₁) / √2)..(2 / √2), rexp (-s ^ 2) := by
    rw [cdf_gaussianReal_eq 2 one_ne_zero t₁, cdf_gaussianReal_eq 2 one_ne_zero 0]
    simp only [NNReal.coe_one, mul_one, zero_sub]
    rw [show (t₁ - 2) / √2 = -((2 - t₁) / √2) by ring, show (-2 : ℝ) / √2 = -(2 / √2) by ring,
      TauCeti.Real.erf_neg, TauCeti.Real.erf_neg, TauCeti.Real.erf_def, TauCeti.Real.erf_def]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ rexp (-t ^ 2)) volume 0 ((2 - t₁) / √2) :=
      (by fun_prop : Continuous fun t : ℝ ↦ rexp (-t ^ 2)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ rexp (-t ^ 2)) volume ((2 - t₁) / √2) (2 / √2) :=
      (by fun_prop : Continuous fun t : ℝ ↦ rexp (-t ^ 2)).intervalIntegrable _ _
    have hsub := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    calc ((1 + -(2 / √π * ∫ t in (0 : ℝ)..((2 - t₁) / √2), rexp (-t ^ 2))) / 2 -
          (1 + -(2 / √π * ∫ t in (0 : ℝ)..(2 / √2), rexp (-t ^ 2))) / 2)
        = (1 / √π) * ((∫ t in (0 : ℝ)..(2 / √2), rexp (-t ^ 2)) -
            (∫ t in (0 : ℝ)..((2 - t₁) / √2), rexp (-t ^ 2))) := by ring
      _ = (1 / √π) * ∫ t in ((2 - t₁) / √2)..(2 / √2), rexp (-t ^ 2) := by
            rw [← hsub]; ring
  have hshift : ∫ s in ((2 - t₁) / √2)..(2 / √2), rexp (-s ^ 2) =
      ∫ s in (0 : ℝ)..(t₁ / √2), rexp (-((s + (2 - t₁) / √2) ^ 2)) := by
    have h := intervalIntegral.integral_comp_add_right
      (a := (0 : ℝ)) (b := t₁ / √2) (fun x : ℝ ↦ rexp (-x ^ 2)) ((2 - t₁) / √2)
    rw [zero_add, show t₁ / √2 + (2 - t₁) / √2 = 2 / √2 by ring] at h; exact h.symm
  have hint_lt : ∫ s in (0 : ℝ)..(t₁ / √2), rexp (-((s + (2 - t₁) / √2) ^ 2)) <
      ∫ s in (0 : ℝ)..(t₁ / √2), rexp (-s ^ 2) := by
    have hpos : 0 < t₁ / √2 := div_pos ht₁0 (Real.sqrt_pos.2 zero_lt_two)
    have hshift_pos : 0 < (2 - t₁) / √2 := div_pos (by linarith) (Real.sqrt_pos.2 zero_lt_two)
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpos
      (by fun_prop : Continuous fun s : ℝ ↦ rexp (-((s + (2 - t₁) / √2) ^ 2))).continuousOn
      (by fun_prop : Continuous fun s : ℝ ↦ rexp (-s ^ 2)).continuousOn
      (fun s hs ↦ ?_) ⟨0, ⟨le_rfl, hpos.le⟩, ?_⟩
    · have hs0 : 0 ≤ s := hs.1.le; rw [Real.exp_le_exp, neg_le_neg_iff]; nlinarith
    · rw [Real.exp_lt_exp, neg_lt_neg_iff, zero_add]; nlinarith
  rw [hleft, hright, hshift, ← mul_sub]
  exact mul_pos (div_pos one_pos (Real.sqrt_pos.2 Real.pi_pos)) (sub_pos.2 hint_lt)

/-- Sharpness counterexample for the open lower boundary `0 < t₁`: under a gap constraint
`δ ≤ t₂ - t₁` alone (without a positive lower cutoff `t₀ ≤ t₁` or relaxing `0 < t₁` to `0 ≤ t₁`),
the feasible set can be nonempty yet fail to attain the minimum of `expectedTestingCost`. -/
theorem exists_no_minimizer_of_gap_open_zero :
    ∃ (μA μU α β C δ : ℝ) (vA vU : ℝ≥0),
      vA ≠ 0 ∧ vU ≠ 0 ∧ 0 < C ∧ 0 < μA ∧ 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 0 < δ ∧
      (∃ t₁ t₂ : ℝ, δ ≤ t₂ - t₁ ∧ IsFeasibleThresholds μA vA μU vU α β t₁ t₂) ∧
      (∀ t₁ t₂ : ℝ, δ ≤ t₂ - t₁ → IsFeasibleThresholds μA vA μU vU α β t₁ t₂ →
        ∃ t₁' t₂' : ℝ, δ ≤ t₂' - t₁' ∧ IsFeasibleThresholds μA vA μU vU α β t₁' t₂' ∧
          expectedTestingCost C μA vA t₁' t₂' < expectedTestingCost C μA vA t₁ t₂) := by
  have hfeas_Ioo : ∀ t₁ : ℝ, 0 < t₁ → t₁ < 1 →
      2 ≤ (t₁ + 2) - t₁ ∧ IsFeasibleThresholds 2 1 0 1 (1 / 2) (1 / 2) t₁ (t₁ + 2) := by
    intro t₁ ht₁0 ht₁1
    refine ⟨by linarith, ht₁0, by linarith, ?_, ?_⟩
    · have h1 : cdf (gaussianReal 2 1) t₁ < 1 - cdf (gaussianReal 2 1) (t₁ + 2) := by
        rw [← cdf_gaussianReal_one_reflect 2 (t₁ + 2),
          show 2 * (2 : ℝ) - (t₁ + 2) = 2 - t₁ by ring]
        exact strictMono_cdf_gaussianReal 2 one_ne_zero (by linarith)
      have hden := one_sub_samplingContinueProb_pos 2 one_ne_zero t₁ (t₁ + 2)
      rw [longRunRejectProb_def, samplingRejectProb_def, div_le_iff₀ hden, samplingContinueProb_def]
      linarith
    · have h2 : 1 - cdf (gaussianReal 0 1) (t₁ + 2) < cdf (gaussianReal 0 1) t₁ := by
        rw [← cdf_gaussianReal_one_reflect 0 (t₁ + 2),
          show 2 * (0 : ℝ) - (t₁ + 2) = -(t₁ + 2) by ring]
        exact strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
      have hden := one_sub_samplingContinueProb_pos 0 one_ne_zero t₁ (t₁ + 2)
      rw [longRunAcceptProb_def, samplingAcceptProb_def, div_le_iff₀ hden, samplingContinueProb_def]
      linarith
  refine ⟨2, 0, 1 / 2, 1 / 2, 1, 2, 1, 1, one_ne_zero, one_ne_zero,
    one_pos, two_pos, by norm_num, by norm_num, by norm_num, by norm_num, two_pos,
    ⟨1 / 2, 5 / 2, by convert hfeas_Ioo (1 / 2) (by norm_num) (by norm_num) using 2 <;> norm_num⟩,
    ?_⟩
  intro t₁ t₂ hgap hfeas
  have hPr := hfeas.2.2.1
  have hden := one_sub_samplingContinueProb_pos 2 one_ne_zero t₁ t₂
  rw [longRunRejectProb_def, samplingRejectProb_def, div_le_iff₀ hden,
    samplingContinueProb_def] at hPr
  have hcdf_le : cdf (gaussianReal 2 1) t₁ ≤ cdf (gaussianReal 2 1) (4 - t₂) := by
    rw [show (4 : ℝ) - t₂ = 2 * 2 - t₂ by ring, cdf_gaussianReal_one_reflect 2 t₂]; linarith
  have hle4 : t₁ ≤ 4 - t₂ := (strictMono_cdf_gaussianReal 2 one_ne_zero).le_iff_le.1 hcdf_le
  have hpc_lt : samplingContinueProb 2 1 0 2 < samplingContinueProb 2 1 t₁ t₂ :=
    (continueProb_two_one_strict_gt hfeas.1 (by linarith)).trans_le <| by
      rw [samplingContinueProb_def, samplingContinueProb_def]
      exact sub_le_sub_right (monotone_cdf (gaussianReal 2 1) (by linarith)) _
  have hETC0 : expectedTestingCost 1 2 1 0 2 < expectedTestingCost 1 2 1 t₁ t₂ := by
    rw [expectedTestingCost_def, expectedTestingCost_def]
    exact div_lt_div_of_pos_left (by norm_num) hden (by linarith)
  have hcont : Tendsto (fun s : ℝ ↦ expectedTestingCost 1 2 1 s (s + 2)) (𝓝 (0 : ℝ))
      (𝓝 (expectedTestingCost 1 2 1 0 2)) := by
    have hc : Continuous fun s : ℝ ↦ expectedTestingCost 1 2 1 s (s + 2) :=
      (continuous_expectedTestingCost 1 2 one_ne_zero).comp
        (continuous_id.prodMk (continuous_id.add continuous_const))
    simpa only [zero_add] using hc.tendsto 0
  obtain ⟨δ', hδ', hball⟩ := Metric.tendsto_nhds_nhds.1 hcont
    (expectedTestingCost 1 2 1 t₁ t₂ - expectedTestingCost 1 2 1 0 2) (sub_pos.2 hETC0)
  set t₁' := min (1 / 2) (δ' / 2)
  have ht₁'_pos : 0 < t₁' := lt_min (by norm_num) (half_pos hδ')
  have hdist : dist t₁' 0 < δ' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₁'_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ')
  have hETC_lt : expectedTestingCost 1 2 1 t₁' (t₁' + 2) < expectedTestingCost 1 2 1 t₁ t₂ := by
    have h := hball hdist; rw [Real.dist_eq, abs_lt] at h; linarith [h.2]
  rcases hfeas_Ioo t₁' ht₁'_pos ((min_le_left _ _).trans_lt (by norm_num)) with ⟨hgap', hfeas'⟩
  exact ⟨t₁', t₁' + 2, hgap', hfeas', hETC_lt⟩

end UpperBoundAndAttainment

end Papers.arxiv_2311_16693
