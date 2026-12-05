module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05874.LowerBounds
public import Papers.arxiv_2311_05874.SumTest
public import Papers.arxiv_2311_05874.CountTest
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Moments.Covariance

import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Correlated Bernoulli Database Examples (arXiv:2311.05874)

Formalization of the correlated Bernoulli database model and detection bounds from Examples 2
and 4 (`main.tex` lines 310--346, 466--473) of Vered Paslev and Wasim Huleihel, *Testing
Dependency of Unlabeled Databases* (`arXiv:2311.05874v1`), under standard Lean axioms.

## Main results

- **Correlated Bernoulli model on `Bool`**:
  `Papers.arxiv_2311_05874.boolToReal`, `Papers.arxiv_2311_05874.bernoulliCorr`,
  `Papers.arxiv_2311_05874.bernoulliMarginal`, `Papers.arxiv_2311_05874.bernoulliNull`,
  `Papers.arxiv_2311_05874.bernoulliJoint`, probability/marginal/symmetry/mutual-a.c. lemmas,
  and `Papers.arxiv_2311_05874.bernoulli_pearson_corr`.
- **Example 2 (spectrum & lower bounds)**:
  `Papers.arxiv_2311_05874.likelihoodKernel_bernoulli`,
  `Papers.arxiv_2311_05874.bernoulliTransitionMatrix` (eigenvectors, trace, determinant),
  `Papers.arxiv_2311_05874.memLp_likelihoodKernel_bernoulliJoint`,
  `Papers.arxiv_2311_05874.kernelSingVals_bernoulli`,
  `Papers.arxiv_2311_05874.spectralRatioSum_bernoulli`,
  `Papers.arxiv_2311_05874.eigPowSum_bernoulli_one`,
  `Papers.arxiv_2311_05874.bernoulli_weak_detection_lower_bound`, and
  `Papers.arxiv_2311_05874.bernoulli_strong_detection_lower_bound_const_d`.
- **Example 4 (centered LLR, Sum test upper bound & `log 2` KL cap)**:
  `Papers.arxiv_2311_05874.bernoulliLogOddsRatio`,
  `Papers.arxiv_2311_05874.centeredLLR_bernoulli`,
  `Papers.arxiv_2311_05874.symmKLDiv_bernoulli`,
  `Papers.arxiv_2311_05874.variance_centeredLLR_bernoulli_Q`,
  `Papers.arxiv_2311_05874.variance_centeredLLR_bernoulli_Q_div_symmKLDiv_sq`,
  `Papers.arxiv_2311_05874.variance_centeredLLR_bernoulli_P`,
  `Papers.arxiv_2311_05874.klDiv_bernoulli_P_Q_le_chiSq`,
  `Papers.arxiv_2311_05874.klDiv_bernoulli_Q_P_le`,
  `Papers.arxiv_2311_05874.variance_centeredLLR_bernoulli_Q_le`,
  `Papers.arxiv_2311_05874.bernoulli_sum_strong_detection`,
  `Papers.arxiv_2311_05874.bernoulli_sum_strong_detection_of_bounded_marginals`,
  `Papers.arxiv_2311_05874.klDiv_bernoulli_P_Q_le_log_two`,
  `Papers.arxiv_2311_05874.cramerRatePos_bernoulli_Q_le_log_two`, and
  `Papers.arxiv_2311_05874.cramerRate_bernoulli_Q_le_log_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.05874v1`):
- Section 3, Example 2 (`\label{exmp:Bernoulli}`, lines 310--346): correlated Bernoulli measures,
  Pearson correlation (line 320), likelihood kernel (lines 324--328), transition matrix
  `\mathcal{M}` (lines 332--335), weak detection lower bound (`\eqref{eqn:condExample3}`,
  line 339), and fixed-`d` strong detection lower bound (line 343).
- Section 3, Example 4 (lines 466--473): centered LLR, exact KL/variance formulas, `O(\rho^2)`
  upper bounds (lines 469--472), Sum test strong detection, and the `log 2` cap on Bernoulli
  KL divergence and Cramér rate relevant to the fixed-`d` count test remark (line 472).

## Formalization Notes

1. In Example 2 (`main.tex` lines 326--327), the branches `(x, y) = (0, 0)` and `otherwise` of
   `\mathcal{L}(x, y)` are swapped; `likelihoodKernel_bernoulli` proves the true values
   `(1 - 2 τ p + τ^2 p) / (1 - τ p)^2` at `(false, false)` and `(1 - τ) / (1 - τ p)` off the
   diagonal.
2. In Example 4 (`main.tex` line 472), the remark that the fixed-`d` count test achieves strong
   detection under the same condition as the Gaussian case cannot hold via Theorem 5, because
   binary mutual information satisfies `D_KL(P || Q) ≤ log 2` (`klDiv_bernoulli_P_Q_le_log_two`,
   `cramerRate_bernoulli_Q_le_log_two`).
-/

public section

namespace Papers.arxiv_2311_05874

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

/-! ### 1. Canonical correlated Bernoulli measures on `Bool` -/

section BernoulliMeasures

/-- Indicator embedding `Bool → ℝ` sending `true ↦ 1` and `false ↦ 0`. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional unfolding of `boolToReal`. -/
theorem boolToReal_def (b : Bool) : boolToReal b = if b then 1 else 0 := by rfl

@[simp] theorem boolToReal_true : boolToReal true = 1 := by rfl
@[simp] theorem boolToReal_false : boolToReal false = 0 := by rfl

/-- Pearson correlation coefficient `\rho = \tau (1 - p) / (1 - \tau p)` (`main.tex` line 320). -/
noncomputable def bernoulliCorr (p τ : ℝ) : ℝ := τ * (1 - p) / (1 - τ * p)

/-- Definitional unfolding of `bernoulliCorr`. -/
theorem bernoulliCorr_def (p τ : ℝ) : bernoulliCorr p τ = τ * (1 - p) / (1 - τ * p) := by rfl

/-- Marginal law `P_X = P_Y = Bernoulli(τ p)` on `Bool`. -/
noncomputable def bernoulliMarginal (p τ : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - τ * p) • Measure.dirac false +
    ENNReal.ofReal (τ * p) • Measure.dirac true

/-- Definitional unfolding of `bernoulliMarginal`. -/
theorem bernoulliMarginal_def (p τ : ℝ) :
    bernoulliMarginal p τ =
      ENNReal.ofReal (1 - τ * p) • Measure.dirac false +
        ENNReal.ofReal (τ * p) • Measure.dirac true := by rfl

/-- Independent null law `Q_{XY} = P_X × P_Y` on `Bool × Bool`. -/
noncomputable def bernoulliNull (p τ : ℝ) : Measure (Bool × Bool) :=
  (bernoulliMarginal p τ).prod (bernoulliMarginal p τ)

/-- Definitional unfolding of `bernoulliNull`. -/
theorem bernoulliNull_def (p τ : ℝ) :
    bernoulliNull p τ = (bernoulliMarginal p τ).prod (bernoulliMarginal p τ) := by rfl

/-- Correlated joint law `P_{XY}` on `Bool × Bool` with `X ~ Bernoulli(τ p)`,
`Y | (X = 1) ~ Bernoulli(τ)`, and `Y | (X = 0) ~ Bernoulli(τ p (1 - τ) / (1 - τ p))`. -/
noncomputable def bernoulliJoint (p τ : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal (1 - 2 * τ * p + τ ^ 2 * p) • Measure.dirac (false, false) +
    ENNReal.ofReal (τ * p * (1 - τ)) • Measure.dirac (false, true) +
    ENNReal.ofReal (τ * p * (1 - τ)) • Measure.dirac (true, false) +
    ENNReal.ofReal (τ ^ 2 * p) • Measure.dirac (true, true)

/-- Definitional unfolding of `bernoulliJoint`. -/
theorem bernoulliJoint_def (p τ : ℝ) :
    bernoulliJoint p τ =
      ENNReal.ofReal (1 - 2 * τ * p + τ ^ 2 * p) • Measure.dirac (false, false) +
        ENNReal.ofReal (τ * p * (1 - τ)) • Measure.dirac (false, true) +
        ENNReal.ofReal (τ * p * (1 - τ)) • Measure.dirac (true, false) +
        ENNReal.ofReal (τ ^ 2 * p) • Measure.dirac (true, true) := by rfl

private lemma isFiniteMeasure_ofReal_smul_dirac {γ : Type*} [MeasurableSpace γ]
    (c : ℝ) (x : γ) : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) :=
  ⟨by simp⟩

/-- `bernoulliMarginal p τ` is always a finite measure. -/
instance instIsFiniteMeasureBernoulliMarginal (p τ : ℝ) :
    IsFiniteMeasure (bernoulliMarginal p τ) := by
  rw [bernoulliMarginal_def]
  have := isFiniteMeasure_ofReal_smul_dirac (1 - τ * p) false
  have := isFiniteMeasure_ofReal_smul_dirac (τ * p) true
  infer_instance

/-- `bernoulliNull p τ` is always a finite measure. -/
instance instIsFiniteMeasureBernoulliNull (p τ : ℝ) :
    IsFiniteMeasure (bernoulliNull p τ) := by
  rw [bernoulliNull_def]; infer_instance

/-- `bernoulliJoint p τ` is always a finite measure. -/
instance instIsFiniteMeasureBernoulliJoint (p τ : ℝ) :
    IsFiniteMeasure (bernoulliJoint p τ) := by
  rw [bernoulliJoint_def]
  have := isFiniteMeasure_ofReal_smul_dirac (1 - 2 * τ * p + τ ^ 2 * p) (false, false)
  have := isFiniteMeasure_ofReal_smul_dirac (τ * p * (1 - τ)) (false, true)
  have := isFiniteMeasure_ofReal_smul_dirac (τ * p * (1 - τ)) (true, false)
  have := isFiniteMeasure_ofReal_smul_dirac (τ ^ 2 * p) (true, true)
  infer_instance

private lemma mul_pos_of_Ioo {p τ : ℝ} (hp0 : 0 < p) (hτ0 : 0 < τ) : 0 < τ * p :=
  mul_pos hτ0 hp0

private lemma one_sub_mul_pos {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ1 : τ < 1) :
    0 < 1 - τ * p := by nlinarith

private lemma p00_eq_sq_add (p τ : ℝ) :
    1 - 2 * τ * p + τ ^ 2 * p = (1 - τ * p) ^ 2 + τ ^ 2 * p * (1 - p) := by ring

private lemma p00_pos {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) : 0 < 1 - 2 * τ * p + τ ^ 2 * p := by
  rw [p00_eq_sq_add]
  have := one_sub_mul_pos hp0 hp1 hτ1
  have : 0 < 1 - p := sub_pos.mpr hp1
  positivity

private lemma p10_pos {p τ : ℝ} (hp0 : 0 < p) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    0 < τ * p * (1 - τ) := by
  have : 0 < 1 - τ := sub_pos.mpr hτ1; positivity

private lemma p11_pos {p τ : ℝ} (hp0 : 0 < p) (hτ0 : 0 < τ) : 0 < τ ^ 2 * p := by positivity

/-- Strict positivity of `bernoulliCorr p τ` for `p, τ ∈ (0, 1)`. -/
theorem bernoulliCorr_pos {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) : 0 < bernoulliCorr p τ := by
  rw [bernoulliCorr_def]
  have : 0 < 1 - p := sub_pos.mpr hp1
  have := one_sub_mul_pos hp0 hp1 hτ1
  positivity

/-- Identity `1 - bernoulliCorr p τ = (1 - τ) / (1 - τ * p)`. -/
theorem one_sub_bernoulliCorr {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ1 : τ < 1) : 1 - bernoulliCorr p τ = (1 - τ) / (1 - τ * p) := by
  rw [bernoulliCorr_def]
  have hden : 1 - τ * p ≠ 0 := (one_sub_mul_pos hp0 hp1 hτ1).ne'
  field_simp [hden]; ring

/-- Strict upper bound `bernoulliCorr p τ < 1` for `p, τ ∈ (0, 1)`. -/
theorem bernoulliCorr_lt_one {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ1 : τ < 1) :
    bernoulliCorr p τ < 1 := by
  have hsub : 0 < 1 - bernoulliCorr p τ := by
    rw [one_sub_bernoulliCorr hp0 hp1 hτ1]
    have : 0 < 1 - τ := sub_pos.mpr hτ1
    have := one_sub_mul_pos hp0 hp1 hτ1
    positivity
  linarith

/-- `bernoulliMarginal p τ` is a probability measure for `p, τ ∈ (0, 1)`. -/
theorem isProbabilityMeasure_bernoulliMarginal {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) : IsProbabilityMeasure (bernoulliMarginal p τ) := by
  refine ⟨?_⟩
  rw [bernoulliMarginal_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (one_sub_mul_pos hp0 hp1 hτ1).le (mul_pos_of_Ioo hp0 hτ0).le]
  simp

/-- `bernoulliNull p τ` is a probability measure for `p, τ ∈ (0, 1)`. -/
theorem isProbabilityMeasure_bernoulliNull {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) : IsProbabilityMeasure (bernoulliNull p τ) := by
  have := isProbabilityMeasure_bernoulliMarginal hp0 hp1 hτ0 hτ1
  rw [bernoulliNull_def]; infer_instance

/-- `bernoulliJoint p τ` is a probability measure for `p, τ ∈ (0, 1)`. -/
theorem isProbabilityMeasure_bernoulliJoint {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) : IsProbabilityMeasure (bernoulliJoint p τ) := by
  refine ⟨?_⟩
  rw [bernoulliJoint_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  have h00 := (p00_pos hp0 hp1 hτ0 hτ1).le
  have h10 := (p10_pos hp0 hτ0 hτ1).le
  have h11 := (p11_pos hp0 hτ0).le
  rw [← ENNReal.ofReal_add h00 h10, ← ENNReal.ofReal_add (by linarith) h10,
    ← ENNReal.ofReal_add (by linarith) h11]
  have hsum : 1 - 2 * τ * p + τ ^ 2 * p + τ * p * (1 - τ) + τ * p * (1 - τ) + τ ^ 2 * p = 1 := by
    ring
  rw [hsum, ENNReal.ofReal_one]

private lemma bernoulliMarginal_singleton (p τ : ℝ) (a : Bool) :
    bernoulliMarginal p τ {a} =
      if a then ENNReal.ofReal (τ * p) else ENNReal.ofReal (1 - τ * p) := by
  rw [bernoulliMarginal_def]
  cases a <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma bernoulliNull_singleton (p τ : ℝ) (a b : Bool) :
    bernoulliNull p τ {(a, b)} =
      (if a then ENNReal.ofReal (τ * p) else ENNReal.ofReal (1 - τ * p)) *
      (if b then ENNReal.ofReal (τ * p) else ENNReal.ofReal (1 - τ * p)) := by
  rw [bernoulliNull_def, ← singleton_prod_singleton, Measure.prod_prod,
    bernoulliMarginal_singleton, bernoulliMarginal_singleton]

private lemma bernoulliJoint_singleton (p τ : ℝ) (a b : Bool) :
    bernoulliJoint p τ {(a, b)} =
      match a, b with
      | false, false => ENNReal.ofReal (1 - 2 * τ * p + τ ^ 2 * p)
      | false, true => ENNReal.ofReal (τ * p * (1 - τ))
      | true, false => ENNReal.ofReal (τ * p * (1 - τ))
      | true, true => ENNReal.ofReal (τ ^ 2 * p) := by
  rw [bernoulliJoint_def]
  cases a <;> cases b <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- First marginal of `bernoulliJoint p τ` equals `bernoulliMarginal p τ`. -/
theorem bernoulliJoint_map_fst {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (bernoulliJoint p τ).map Prod.fst = bernoulliMarginal p τ := by
  rw [bernoulliJoint_def, bernoulliMarginal_def]
  simp only [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst]
  rw [add_assoc (ENNReal.ofReal (1 - 2 * τ * p + τ ^ 2 * p) • _ + _),
    ← add_smul, ← add_smul,
    ← ENNReal.ofReal_add (p00_pos hp0 hp1 hτ0 hτ1).le (p10_pos hp0 hτ0 hτ1).le,
    ← ENNReal.ofReal_add (p10_pos hp0 hτ0 hτ1).le (p11_pos hp0 hτ0).le]
  have h1 : 1 - 2 * τ * p + τ ^ 2 * p + τ * p * (1 - τ) = 1 - τ * p := by ring
  have h2 : τ * p * (1 - τ) + τ ^ 2 * p = τ * p := by ring
  rw [h1, h2]

/-- Swap symmetry of `bernoulliJoint p τ`. -/
theorem bernoulliJoint_map_swap (p τ : ℝ) :
    (bernoulliJoint p τ).map Prod.swap = bernoulliJoint p τ := by
  rw [bernoulliJoint_def]
  simp only [Measure.map_add _ _ measurable_swap, Measure.map_smul _ measurable_swap.aemeasurable,
    Measure.map_dirac' measurable_swap, Prod.swap_prod_mk]
  ac_rfl

/-- Second marginal of `bernoulliJoint p τ` equals `bernoulliMarginal p τ`. -/
theorem bernoulliJoint_map_snd {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (bernoulliJoint p τ).map Prod.snd = bernoulliMarginal p τ := by
  have hcomp : Prod.snd = (Prod.fst : Bool × Bool → Bool) ∘ Prod.swap := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_swap, bernoulliJoint_map_swap,
    bernoulliJoint_map_fst hp0 hp1 hτ0 hτ1]

private lemma bool_pair_ac {μ ν : Measure (Bool × Bool)}
    (h : ∀ a b : Bool, ν {(a, b)} ≠ 0) : μ ≪ ν := by
  intro s hs0
  have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hx ↦
    h a b (measure_mono_null (singleton_subset_iff.mpr hx) hs0)
  simp [hs]

/-- Absolute continuity `bernoulliJoint p τ ≪ bernoulliNull p τ` for `p, τ ∈ (0, 1)`. -/
theorem bernoulliJoint_ac_null {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) : bernoulliJoint p τ ≪ bernoulliNull p τ := by
  refine bool_pair_ac fun a b ↦ ?_
  rw [bernoulliNull_singleton]
  have hq := mul_pos_of_Ioo hp0 hτ0
  have h1q := one_sub_mul_pos hp0 hp1 hτ1
  cases a <;> cases b <;> simp [ENNReal.ofReal_eq_zero, not_le.mpr hq, not_le.mpr h1q]

/-- Absolute continuity `bernoulliNull p τ ≪ bernoulliJoint p τ` for `p, τ ∈ (0, 1)`. -/
theorem bernoulliNull_ac_joint {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) : bernoulliNull p τ ≪ bernoulliJoint p τ := by
  refine bool_pair_ac fun a b ↦ ?_
  rw [bernoulliJoint_singleton]
  have h00 := p00_pos hp0 hp1 hτ0 hτ1
  have h10 := p10_pos hp0 hτ0 hτ1
  have h11 := p11_pos hp0 hτ0
  cases a <;> cases b <;> simp [ENNReal.ofReal_eq_zero, not_le.mpr h00, not_le.mpr h10,
    not_le.mpr h11]

private lemma integral_bernoulliMarginal {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (f : Bool → ℝ) :
    ∫ x, f x ∂(bernoulliMarginal p τ) = (1 - τ * p) * f false + (τ * p) * f true := by
  have := isFiniteMeasure_ofReal_smul_dirac (1 - τ * p) false
  have := isFiniteMeasure_ofReal_smul_dirac (τ * p) true
  rw [bernoulliMarginal_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (one_sub_mul_pos hp0 hp1 hτ1).le,
    ENNReal.toReal_ofReal (mul_pos_of_Ioo hp0 hτ0).le]

private lemma integral_bernoulliJoint {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (f : Bool × Bool → ℝ) :
    ∫ z, f z ∂(bernoulliJoint p τ) =
      (1 - 2 * τ * p + τ ^ 2 * p) * f (false, false) +
        (τ * p * (1 - τ)) * f (false, true) +
        (τ * p * (1 - τ)) * f (true, false) +
        (τ ^ 2 * p) * f (true, true) := by
  have := isFiniteMeasure_ofReal_smul_dirac (1 - 2 * τ * p + τ ^ 2 * p) (false, false)
  have := isFiniteMeasure_ofReal_smul_dirac (τ * p * (1 - τ)) (false, true)
  have := isFiniteMeasure_ofReal_smul_dirac (τ * p * (1 - τ)) (true, false)
  have := isFiniteMeasure_ofReal_smul_dirac (τ ^ 2 * p) (true, true)
  rw [bernoulliJoint_def,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (p00_pos hp0 hp1 hτ0 hτ1).le,
    ENNReal.toReal_ofReal (p10_pos hp0 hτ0 hτ1).le, ENNReal.toReal_ofReal (p11_pos hp0 hτ0).le]

private lemma integral_bernoulliNull {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (f : Bool × Bool → ℝ) :
    ∫ z, f z ∂(bernoulliNull p τ) =
      (1 - τ * p) ^ 2 * f (false, false) +
        (1 - τ * p) * (τ * p) * f (false, true) +
        (τ * p) * (1 - τ * p) * f (true, false) +
        (τ * p) ^ 2 * f (true, true) := by
  rw [bernoulliNull_def, integral_prod _ Integrable.of_finite]
  simp_rw [integral_bernoulliMarginal hp0 hp1 hτ0 hτ1]
  ring

private lemma eq_of_ae_eq_bernoulliMarginal {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {f g : Bool → ℝ}
    (h : f =ᵐ[bernoulliMarginal p τ] g) (b : Bool) : f b = g b := by
  by_contra hne
  have hb0 := measure_mono_null (singleton_subset_iff.mpr hne) (ae_iff.mp h)
  rw [bernoulliMarginal_singleton] at hb0
  have hq := mul_pos_of_Ioo hp0 hτ0
  have h1q := one_sub_mul_pos hp0 hp1 hτ1
  cases b <;> simp [ENNReal.ofReal_eq_zero, not_le.mpr hq, not_le.mpr h1q] at hb0

private lemma memLp_two_of_finite {γ : Type*} [MeasurableSpace γ] [Finite γ]
    [DiscreteMeasurableSpace γ] {μ : Measure γ} [IsFiniteMeasure μ] (f : γ → ℝ) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr .of_finite

/-- Exact Pearson correlation of the correlated Bernoulli pair `(X, Y) ~ bernoulliJoint p τ`
(`main.tex` line 320). -/
theorem bernoulli_pearson_corr {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    cov[fun z : Bool × Bool ↦ boolToReal z.1, fun z ↦ boolToReal z.2; bernoulliJoint p τ] /
        (Real.sqrt (variance (fun z : Bool × Bool ↦ boolToReal z.1) (bernoulliJoint p τ)) *
          Real.sqrt (variance (fun z : Bool × Bool ↦ boolToReal z.2) (bernoulliJoint p τ))) =
      bernoulliCorr p τ := by
  have := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  have hcov : cov[fun z : Bool × Bool ↦ boolToReal z.1, fun z ↦ boolToReal z.2;
      bernoulliJoint p τ] = τ ^ 2 * p * (1 - p) := by
    rw [covariance_eq_sub (memLp_two_of_finite _) (memLp_two_of_finite _)]
    change (∫ z, boolToReal z.1 * boolToReal z.2 ∂(bernoulliJoint p τ)) -
      (∫ z, boolToReal z.1 ∂(bernoulliJoint p τ)) *
        (∫ z, boolToReal z.2 ∂(bernoulliJoint p τ)) = _
    simp_rw [integral_bernoulliJoint hp0 hp1 hτ0 hτ1]; simp; ring
  have hvarX : variance (fun z : Bool × Bool ↦ boolToReal z.1) (bernoulliJoint p τ) =
      τ * p * (1 - τ * p) := by
    rw [variance_eq_sub (memLp_two_of_finite _)]
    change (∫ z, boolToReal z.1 ^ 2 ∂(bernoulliJoint p τ)) -
      (∫ z, boolToReal z.1 ∂(bernoulliJoint p τ)) ^ 2 = _
    simp_rw [integral_bernoulliJoint hp0 hp1 hτ0 hτ1]; simp; ring
  have hvarY : variance (fun z : Bool × Bool ↦ boolToReal z.2) (bernoulliJoint p τ) =
      τ * p * (1 - τ * p) := by
    rw [variance_eq_sub (memLp_two_of_finite _)]
    change (∫ z, boolToReal z.2 ^ 2 ∂(bernoulliJoint p τ)) -
      (∫ z, boolToReal z.2 ∂(bernoulliJoint p τ)) ^ 2 = _
    simp_rw [integral_bernoulliJoint hp0 hp1 hτ0 hτ1]; simp; ring
  have hqpos : 0 < τ * p * (1 - τ * p) :=
    mul_pos (mul_pos_of_Ioo hp0 hτ0) (one_sub_mul_pos hp0 hp1 hτ1)
  rw [hcov, hvarX, hvarY, Real.mul_self_sqrt hqpos.le, bernoulliCorr_def]
  have h1q : 1 - τ * p ≠ 0 := (one_sub_mul_pos hp0 hp1 hτ1).ne'
  field_simp [hp0.ne', hτ0.ne', h1q]

end BernoulliMeasures

/-! ### 2. Example 2: Likelihood kernel, matrix `\mathcal{M}`, spectrum, and lower bounds -/

section ExampleTwo

private lemma likelihoodKernel_bernoulli_singleton {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (a b : Bool) :
    likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ) (a, b) *
        (bernoulliNull p τ {(a, b)}).toReal =
      (bernoulliJoint p τ {(a, b)}).toReal := by
  have hset := Measure.setLIntegral_rnDeriv (bernoulliJoint_ac_null hp0 hp1 hτ0 hτ1) {(a, b)}
  rw [bernoulliNull_def, Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' (a, b) (Measure.measurable_rnDeriv _ _), smul_eq_mul] at hset
  have htoReal := congrArg ENNReal.toReal hset
  rw [ENNReal.toReal_mul, ← likelihoodKernel_apply (bernoulliMarginal p τ) (bernoulliJoint p τ)
    (a, b), ← bernoulliNull_def, mul_comm] at htoReal
  exact htoReal

/-- Exact pointwise formula for `likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ)`
(correcting the swapped `(0, 0)` and off-diagonal branches in `main.tex` lines 326--327). -/
theorem likelihoodKernel_bernoulli {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ) (true, true) = 1 / p ∧
    likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ) (false, false) =
      (1 - 2 * τ * p + τ ^ 2 * p) / (1 - τ * p) ^ 2 ∧
    likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ) (true, false) =
      (1 - τ) / (1 - τ * p) ∧
    likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ) (false, true) =
      (1 - τ) / (1 - τ * p) := by
  have hq := mul_pos_of_Ioo hp0 hτ0
  have h1q := one_sub_mul_pos hp0 hp1 hτ1
  have h00 := p00_pos hp0 hp1 hτ0 hτ1
  have h10 := p10_pos hp0 hτ0 hτ1
  have h11 := p11_pos hp0 hτ0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := likelihoodKernel_bernoulli_singleton hp0 hp1 hτ0 hτ1 true true
    rw [bernoulliNull_singleton, bernoulliJoint_singleton] at h
    simp only [ite_true, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le,
      ENNReal.toReal_ofReal h11.le] at h
    rw [eq_div_of_mul_eq (mul_ne_zero hq.ne' hq.ne') h]; field_simp [hp0.ne', hτ0.ne']
  · have h := likelihoodKernel_bernoulli_singleton hp0 hp1 hτ0 hτ1 false false
    rw [bernoulliNull_singleton, bernoulliJoint_singleton] at h
    simp only [Bool.false_eq_true, ite_false, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1q.le,
      ENNReal.toReal_ofReal h00.le] at h
    rw [eq_div_of_mul_eq (mul_ne_zero h1q.ne' h1q.ne') h, sq (1 - τ * p)]
  · have h := likelihoodKernel_bernoulli_singleton hp0 hp1 hτ0 hτ1 true false
    rw [bernoulliNull_singleton, bernoulliJoint_singleton] at h
    simp only [ite_true, Bool.false_eq_true, ite_false, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal h1q.le,
      ENNReal.toReal_ofReal h10.le] at h
    rw [eq_div_of_mul_eq (mul_ne_zero hq.ne' h1q.ne') h]; field_simp [hp0.ne', hτ0.ne', h1q.ne']
  · have h := likelihoodKernel_bernoulli_singleton hp0 hp1 hτ0 hτ1 false true
    rw [bernoulliNull_singleton, bernoulliJoint_singleton] at h
    simp only [Bool.false_eq_true, ite_false, ite_true, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal h1q.le,
      ENNReal.toReal_ofReal h10.le] at h
    rw [eq_div_of_mul_eq (mul_ne_zero h1q.ne' hq.ne') h]; field_simp [hp0.ne', hτ0.ne', h1q.ne']

/-- Rank-one decomposition of the Bernoulli likelihood kernel:
`L(x, y) = 1 + ρ * ((x - q) * (y - q)) / (q * (1 - q))`. -/
theorem likelihoodKernel_bernoulli_eq {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (a b : Bool) :
    likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ) (a, b) =
      1 + bernoulliCorr p τ * ((boolToReal a - τ * p) * (boolToReal b - τ * p)) /
        (τ * p * (1 - τ * p)) := by
  obtain ⟨htt, hff, htf, hft⟩ := likelihoodKernel_bernoulli hp0 hp1 hτ0 hτ1
  have h1q : 1 - τ * p ≠ 0 := (one_sub_mul_pos hp0 hp1 hτ1).ne'
  have h1q' : 1 - p * τ ≠ 0 := by linarith [one_sub_mul_pos hp0 hp1 hτ1]
  rw [bernoulliCorr_def]
  cases a <;> cases b
  · rw [hff]; simp only [boolToReal_false]; field_simp [hp0.ne', hτ0.ne', h1q, h1q']; ring
  · rw [hft]; simp only [boolToReal_false, boolToReal_true]
    field_simp [hp0.ne', hτ0.ne', h1q, h1q']; ring
  · rw [htf]; simp only [boolToReal_false, boolToReal_true]
    field_simp [hp0.ne', hτ0.ne', h1q, h1q']; ring
  · rw [htt]; simp only [boolToReal_true]; field_simp [hp0.ne', hτ0.ne', h1q, h1q']; ring

/-- The `2 × 2` conditional transition matrix `\mathcal{M}(x, y) = P_{XY}(x, y) / Q_X(x)`
(`main.tex` lines 332--335). -/
noncomputable def bernoulliTransitionMatrix (p τ : ℝ) : Matrix Bool Bool ℝ :=
  fun x y ↦ match x, y with
  | false, false => (1 - p * τ * (2 - τ)) / (1 - p * τ)
  | false, true => p * τ * (1 - τ) / (1 - p * τ)
  | true, false => 1 - τ
  | true, true => τ

/-- Definitional unfolding of `bernoulliTransitionMatrix`. -/
theorem bernoulliTransitionMatrix_def (p τ : ℝ) (x y : Bool) :
    bernoulliTransitionMatrix p τ x y =
      match x, y with
      | false, false => (1 - p * τ * (2 - τ)) / (1 - p * τ)
      | false, true => p * τ * (1 - τ) / (1 - p * τ)
      | true, false => 1 - τ
      | true, true => τ := by rfl

/-- The constant-one vector is an eigenvector of `bernoulliTransitionMatrix p τ` with
eigenvalue `1`. -/
theorem bernoulliTransitionMatrix_mulVec_one {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ1 : τ < 1) :
    (bernoulliTransitionMatrix p τ).mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
  have h1q : 1 - p * τ ≠ 0 := by linarith [one_sub_mul_pos hp0 hp1 hτ1]
  ext x
  cases x <;> simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, mul_one,
    bernoulliTransitionMatrix_def]
  · field_simp [h1q]; ring
  · ring

/-- The centered orthogonal vector `v false = -τ * p`, `v true = 1 - τ * p` is an eigenvector of
`bernoulliTransitionMatrix p τ` with eigenvalue `bernoulliCorr p τ`. -/
theorem bernoulliTransitionMatrix_mulVec_orth {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ1 : τ < 1) :
    (bernoulliTransitionMatrix p τ).mulVec (fun b ↦ if b then 1 - τ * p else -(τ * p)) =
      bernoulliCorr p τ • (fun b ↦ if b then 1 - τ * p else -(τ * p)) := by
  have h1q : 1 - τ * p ≠ 0 := (one_sub_mul_pos hp0 hp1 hτ1).ne'
  have h1q' : 1 - p * τ ≠ 0 := by linarith [one_sub_mul_pos hp0 hp1 hτ1]
  ext x
  cases x <;> simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul,
    bernoulliTransitionMatrix_def, bernoulliCorr_def, Bool.false_eq_true, ite_true, ite_false]
  · rw [show p * τ = τ * p by ring]; field_simp [h1q]; ring
  · field_simp [h1q]; ring

/-- Trace of `bernoulliTransitionMatrix p τ` equals `1 + bernoulliCorr p τ`. -/
theorem bernoulliTransitionMatrix_trace {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ1 : τ < 1) :
    Matrix.trace (bernoulliTransitionMatrix p τ) = 1 + bernoulliCorr p τ := by
  have h1q : 1 - τ * p ≠ 0 := (one_sub_mul_pos hp0 hp1 hτ1).ne'
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool,
    bernoulliTransitionMatrix_def, bernoulliCorr_def]
  rw [show p * τ = τ * p by ring]; field_simp [h1q]; ring

private def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i == 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Determinant of `bernoulliTransitionMatrix p τ` equals `bernoulliCorr p τ`. -/
theorem bernoulliTransitionMatrix_det {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ1 : τ < 1) :
    Matrix.det (bernoulliTransitionMatrix p τ) = bernoulliCorr p τ := by
  have h1q : 1 - τ * p ≠ 0 := (one_sub_mul_pos hp0 hp1 hτ1).ne'
  rw [← Matrix.det_reindex_self boolEquivFinTwo (bernoulliTransitionMatrix p τ),
    Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, boolEquivFinTwo, Equiv.coe_fn_symm_mk]
  change bernoulliTransitionMatrix p τ false false * bernoulliTransitionMatrix p τ true true -
    bernoulliTransitionMatrix p τ false true * bernoulliTransitionMatrix p τ true false = _
  simp only [bernoulliTransitionMatrix_def, bernoulliCorr_def]
  rw [show p * τ = τ * p by ring]; field_simp [h1q]; ring

/-- Square-integrability of the Bernoulli likelihood kernel under `bernoulliNull p τ`. -/
theorem memLp_likelihoodKernel_bernoulliJoint (p τ : ℝ) :
    MemLp (likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ)) 2
      (bernoulliNull p τ) :=
  memLp_two_of_finite _

/-- Complete singular value spectrum of the correlated Bernoulli likelihood kernel:
`λ_0 = 1`, `λ_1 = ρ = bernoulliCorr p τ`, and `λ_{n+2} = 0` for all `n`. -/
theorem kernelSingVals_bernoulli {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hmem : MemLp (likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ)) 2
      ((bernoulliMarginal p τ).prod (bernoulliMarginal p τ))) :
    kernelSingVals hmem 0 = 1 ∧
      kernelSingVals hmem 1 = bernoulliCorr p τ ∧
      ∀ n : ℕ, kernelSingVals hmem (n + 2) = 0 := by
  have := isProbabilityMeasure_bernoulliMarginal hp0 hp1 hτ0 hτ1
  have := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  have hswap := bernoulliJoint_map_swap p τ
  have hPQ : bernoulliJoint p τ ≪ (bernoulliMarginal p τ).prod (bernoulliMarginal p τ) :=
    bernoulliJoint_ac_null hp0 hp1 hτ0 hτ1
  have hfst := bernoulliJoint_map_fst hp0 hp1 hτ0 hτ1
  have hq := mul_pos_of_Ioo hp0 hτ0
  have h1q := one_sub_mul_pos hp0 hp1 hτ1
  have hρ := bernoulliCorr_pos hp0 hp1 hτ0 hτ1
  let orthBool : Bool → ℝ := fun b ↦ boolToReal b - τ * p
  have horth_mem : MemLp orthBool 2 (bernoulliMarginal p τ) := memLp_two_of_finite _
  let v : Lp ℝ 2 (bernoulliMarginal p τ) := horth_mem.toLp orthBool
  have hv_eval : ∀ b : Bool, v b = orthBool b :=
    fun b ↦ eq_of_ae_eq_bernoulliMarginal hp0 hp1 hτ0 hτ1 horth_mem.coeFn_toLp b
  have hv_mem : v ∈ orthSubmodule (bernoulliMarginal p τ) := by
    rw [mem_orthSubmodule_iff_integral, integral_bernoulliMarginal hp0 hp1 hτ0 hτ1,
      hv_eval false, hv_eval true]
    simp only [orthBool, boolToReal_false, boolToReal_true]; ring
  let v' : ↥(orthSubmodule (bernoulliMarginal p τ)) := ⟨v, hv_mem⟩
  have hv'_ne : v' ≠ 0 := by
    intro h0
    have hv0 : v = 0 := congrArg Subtype.val h0
    have h1 := eq_of_ae_eq_bernoulliMarginal hp0 hp1 hτ0 hτ1
      (Lp.coeFn_zero ℝ 2 (bernoulliMarginal p τ)) true
    rw [← hv0, hv_eval true] at h1
    simp only [orthBool, boolToReal_true, Pi.zero_apply] at h1
    linarith
  have hspan_all : ∀ u : ↥(orthSubmodule (bernoulliMarginal p τ)),
      (((u : Lp ℝ 2 (bernoulliMarginal p τ)) true) / (1 - τ * p)) • v' = u := by
    intro u
    have hu_int := mem_orthSubmodule_iff_integral.mp u.2
    rw [integral_bernoulliMarginal hp0 hp1 hτ0 hτ1] at hu_int
    have hu_false : (u : Lp ℝ 2 (bernoulliMarginal p τ)) false =
        -((τ * p) / (1 - τ * p)) * (u : Lp ℝ 2 (bernoulliMarginal p τ)) true := by
      have h1 : (u : Lp ℝ 2 (bernoulliMarginal p τ)) false * (1 - τ * p) =
          -(τ * p) * (u : Lp ℝ 2 (bernoulliMarginal p τ)) true := by linarith
      rw [eq_div_of_mul_eq h1q.ne' h1]; ring
    apply Subtype.ext; apply Lp.ext
    refine Filter.Eventually.of_forall fun b ↦ ?_
    have hcoe : ((((((u : Lp ℝ 2 (bernoulliMarginal p τ)) true) / (1 - τ * p)) • v' :
        ↥(orthSubmodule (bernoulliMarginal p τ))) : Lp ℝ 2 (bernoulliMarginal p τ)) : Bool → ℝ)
        =ᵐ[bernoulliMarginal p τ]
        fun x ↦ (((u : Lp ℝ 2 (bernoulliMarginal p τ)) true) / (1 - τ * p)) * v x :=
      Lp.coeFn_smul _ v
    rw [eq_of_ae_eq_bernoulliMarginal hp0 hp1 hτ0 hτ1 hcoe b, hv_eval b]
    cases b
    · simp only [orthBool, boolToReal_false, hu_false]; ring
    · simp only [orthBool, boolToReal_true]; field_simp [h1q.ne']
  have hTv' : likelihoodOrthCLM hmem v' = bernoulliCorr p τ • v' := by
    apply Subtype.ext
    rw [coe_likelihoodOrthCLM_apply hswap hPQ hfst hmem v']
    change likelihoodIntegralCLM hmem v = bernoulliCorr p τ • v
    apply Lp.ext
    refine Filter.Eventually.of_forall fun a ↦ ?_
    rw [eq_of_ae_eq_bernoulliMarginal hp0 hp1 hτ0 hτ1 (coeFn_likelihoodIntegralCLM hmem v) a,
      eq_of_ae_eq_bernoulliMarginal hp0 hp1 hτ0 hτ1 (Lp.coeFn_smul _ v) a,
      Pi.smul_apply, smul_eq_mul, integral_bernoulliMarginal hp0 hp1 hτ0 hτ1,
      likelihoodKernel_bernoulli_eq hp0 hp1 hτ0 hτ1 a false,
      likelihoodKernel_bernoulli_eq hp0 hp1 hτ0 hτ1 a true,
      hv_eval false, hv_eval true, hv_eval a]
    simp only [orthBool, boolToReal_false, boolToReal_true]
    field_simp [hq.ne', h1q.ne']; ring
  have hT_apply : ∀ u : ↥(orthSubmodule (bernoulliMarginal p τ)),
      likelihoodOrthCLM hmem u = bernoulliCorr p τ • u := fun u ↦ by
    rw [← hspan_all u, map_smul, hTv', smul_comm]
  have hrank : Module.rank ℝ ↥(orthSubmodule (bernoulliMarginal p τ)) ≤ 1 :=
    rank_le_one_iff.mpr ⟨v', fun u ↦ ⟨_, hspan_all u⟩⟩
  have hT_norm : ‖likelihoodOrthCLM hmem‖ = bernoulliCorr p τ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ hρ.le fun u ↦ ?_
      rw [hT_apply u, norm_smul, Real.norm_of_nonneg hρ.le]
    · have hv'_pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv'_ne
      have hle := ContinuousLinearMap.le_opNorm (likelihoodOrthCLM hmem) v'
      rw [hT_apply v', norm_smul, Real.norm_of_nonneg hρ.le] at hle
      exact le_of_mul_le_mul_right hle hv'_pos
  refine ⟨kernelSingVals_zero hmem, ?_, fun n ↦ ?_⟩
  · rw [kernelSingVals_one, hT_norm]
  · rw [kernelSingVals_succ]
    have hle : Module.rank ℝ ↥(orthSubmodule (bernoulliMarginal p τ)) ≤
        ((n + 1 : ℕ) : Cardinal) :=
      hrank.trans (by exact_mod_cast (by omega : 1 ≤ n + 1))
    rw [(likelihoodOrthCLM hmem).singularValue_eq_zero_of_rank_domain_le hle, NNReal.coe_zero]

/-- Spectral ratio sum `\sum_{i \ge 1} \lambda_i^2 / (1 - \lambda_i^2) = \rho^2 / (1 - \rho^2)`
(`main.tex` line 339). -/
theorem spectralRatioSum_bernoulli {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hmem : MemLp (likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ)) 2
      ((bernoulliMarginal p τ).prod (bernoulliMarginal p τ))) :
    spectralRatioSum (kernelSingVals hmem) =
      bernoulliCorr p τ ^ 2 / (1 - bernoulliCorr p τ ^ 2) := by
  obtain ⟨_, h1, htail⟩ := kernelSingVals_bernoulli hp0 hp1 hτ0 hτ1 hmem
  rw [spectralRatioSum_def, tsum_eq_single 0]
  · rw [zero_add, h1]
  · intro i hi; rcases i with _ | n
    · contradiction
    · rw [htail n]; norm_num

/-- First power sum `g_1 = \sum_{i \ge 0} \lambda_i^2 = 1 + \rho^2`. -/
theorem eigPowSum_bernoulli_one {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hmem : MemLp (likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ)) 2
      ((bernoulliMarginal p τ).prod (bernoulliMarginal p τ))) :
    eigPowSum (kernelSingVals hmem) 1 = 1 + bernoulliCorr p τ ^ 2 := by
  obtain ⟨h0, h1, htail⟩ := kernelSingVals_bernoulli hp0 hp1 hτ0 hτ1 hmem
  rw [eigPowSum_def, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair (by decide), h0, h1]; ring
  · intro i hi; rcases i with _ | _ | n
    · simp at hi
    · simp at hi
    · rw [htail n]; norm_num

/-- **Example 2, weak detection lower bound (`\eqref{eqn:condExample3}`, `main.tex` line 339)**:
if `d_k * ρ_k^2 / (1 - ρ_k^2) → 0`, then `minimaxRisk → 1` and weak detection is impossible. -/
theorem bernoulli_weak_detection_lower_bound (n d : ℕ → ℕ) (p τ : ℕ → ℝ)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (hτ0 : ∀ k, 0 < τ k) (hτ1 : ∀ k, τ k < 1)
    (htend : Tendsto (fun k ↦ (d k : ℝ) *
      (bernoulliCorr (p k) (τ k) ^ 2 / (1 - bernoulliCorr (p k) (τ k) ^ 2))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ minimaxRisk (n k) (d k)
        (bernoulliNull (p k) (τ k)) (bernoulliJoint (p k) (τ k))) atTop (𝓝 1) ∧
      ¬ IsWeakDetectionAdmissible n d
        (fun k ↦ bernoulliNull (p k) (τ k)) (fun k ↦ bernoulliJoint (p k) (τ k)) := by
  have : ∀ k, IsProbabilityMeasure (bernoulliMarginal (p k) (τ k)) :=
    fun k ↦ isProbabilityMeasure_bernoulliMarginal (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)
  have : ∀ k, IsProbabilityMeasure (bernoulliJoint (p k) (τ k)) :=
    fun k ↦ isProbabilityMeasure_bernoulliJoint (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)
  have hmem : ∀ k, MemLp (likelihoodKernel (bernoulliMarginal (p k) (τ k))
      (bernoulliJoint (p k) (τ k))) 2
      ((bernoulliMarginal (p k) (τ k)).prod (bernoulliMarginal (p k) (τ k))) :=
    fun k ↦ memLp_likelihoodKernel_bernoulliJoint (p k) (τ k)
  have hlt : ∀ᶠ k in atTop, ∀ i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 < 1 := by
    refine Eventually.of_forall fun k i ↦ ?_
    obtain ⟨_, h1, htail⟩ := kernelSingVals_bernoulli (hp0 k) (hp1 k) (hτ0 k) (hτ1 k) (hmem k)
    rcases i with _ | m
    · rw [zero_add, h1]
      have := bernoulliCorr_pos (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)
      have := bernoulliCorr_lt_one (hp0 k) (hp1 k) (hτ1 k)
      nlinarith
    · rw [htail m]; norm_num
  have htend' : Tendsto (fun k ↦ (d k : ℝ) * spectralRatioSum (kernelSingVals (hmem k)))
      atTop (𝓝 0) :=
    htend.congr fun k ↦ by
      rw [spectralRatioSum_bernoulli (hp0 k) (hp1 k) (hτ0 k) (hτ1 k) (hmem k)]
  have hLB := th_LB n d (fun k ↦ bernoulliNull_def (p k) (τ k))
    (Eventually.of_forall fun k ↦ bernoulliJoint_ac_null (hp0 k) (hp1 k) (hτ0 k) (hτ1 k))
    (Eventually.of_forall fun k ↦ bernoulliJoint_map_swap (p k) (τ k))
    (Eventually.of_forall fun k ↦ bernoulliJoint_map_fst (hp0 k) (hp1 k) (hτ0 k) (hτ1 k))
    hmem hlt htend'
  exact ⟨hLB.2.1, hLB.2.2⟩

/-- **Example 2, fixed-`d` strong detection lower bound (`main.tex` line 343)**: for fixed
`1 ≤ d` and `p, τ ∈ (0, 1)`, if `n → ∞` and `d < log(1 / ρ^2) / log(1 + ρ^2)`, then
`0 < liminf minimaxRisk` and strong detection is impossible. -/
theorem bernoulli_strong_detection_lower_bound_const_d {n : ℕ → ℕ} {d : ℕ} {p τ : ℝ}
    (hd : 1 ≤ d) (hp0 : 0 < p) (hp1 : p < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hn : Tendsto n atTop atTop)
    (hcond : (d : ℝ) < Real.log (1 / bernoulliCorr p τ ^ 2) /
      Real.log (1 + bernoulliCorr p τ ^ 2)) :
    0 < liminf (fun k ↦ minimaxRisk (n k) d (bernoulliNull p τ) (bernoulliJoint p τ)) atTop ∧
      ¬ IsStrongDetectionAdmissible n (fun _ ↦ d)
        (fun _ ↦ bernoulliNull p τ) (fun _ ↦ bernoulliJoint p τ) := by
  have := isProbabilityMeasure_bernoulliMarginal hp0 hp1 hτ0 hτ1
  have := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  have hmem : MemLp (likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ)) 2
      ((bernoulliMarginal p τ).prod (bernoulliMarginal p τ)) :=
    memLp_likelihoodKernel_bernoulliJoint p τ
  obtain ⟨_, h1, _⟩ := kernelSingVals_bernoulli hp0 hp1 hτ0 hτ1 hmem
  have heig := eigPowSum_bernoulli_one hp0 hp1 hτ0 hτ1 hmem
  rw [one_div, Real.log_inv, ← heig, ← h1] at hcond
  exact th_LB2_part1 hd (bernoulliNull_def p τ) (bernoulliJoint_ac_null hp0 hp1 hτ0 hτ1)
    (bernoulliJoint_map_swap p τ) (bernoulliJoint_map_fst hp0 hp1 hτ0 hτ1) hmem hn hcond

end ExampleTwo

/-! ### 3. Example 4: Centered LLR, exact KL/variance formulas, Sum test, and `log 2` KL cap -/

section ExampleFour

/-- Log-odds ratio `C(p, τ) = log(L(1,1) L(0,0) / L(1,0)^2)` governing the centered Bernoulli
log-likelihood kernel. -/
noncomputable def bernoulliLogOddsRatio (p τ : ℝ) : ℝ :=
  Real.log ((1 / p) * ((1 - 2 * τ * p + τ ^ 2 * p) / (1 - τ * p) ^ 2) /
    ((1 - τ) / (1 - τ * p)) ^ 2)

/-- Definitional unfolding of `bernoulliLogOddsRatio`. -/
theorem bernoulliLogOddsRatio_def (p τ : ℝ) :
    bernoulliLogOddsRatio p τ =
      Real.log ((1 / p) * ((1 - 2 * τ * p + τ ^ 2 * p) / (1 - τ * p) ^ 2) /
        ((1 - τ) / (1 - τ * p)) ^ 2) := by rfl

/-- Correlation-parameterized identity for `bernoulliLogOddsRatio`:
`C = log(1 + ρ / (q (1 - q) (1 - ρ)^2))`. -/
theorem bernoulliLogOddsRatio_eq {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    bernoulliLogOddsRatio p τ =
      Real.log (1 + bernoulliCorr p τ /
        (τ * p * (1 - τ * p) * (1 - bernoulliCorr p τ) ^ 2)) := by
  rw [bernoulliLogOddsRatio_def, one_sub_bernoulliCorr hp0 hp1 hτ1, bernoulliCorr_def]
  have h1q : 1 - τ * p ≠ 0 := (one_sub_mul_pos hp0 hp1 hτ1).ne'
  have h1q' : 1 - p * τ ≠ 0 := by linarith [one_sub_mul_pos hp0 hp1 hτ1]
  have h1τ : 1 - τ ≠ 0 := (sub_pos.mpr hτ1).ne'
  congr 1
  field_simp [hp0.ne', hτ0.ne', h1q, h1q', h1τ]
  ring

/-- Strict positivity of `bernoulliLogOddsRatio p τ` for `p, τ ∈ (0, 1)`. -/
theorem bernoulliLogOddsRatio_pos {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) : 0 < bernoulliLogOddsRatio p τ := by
  rw [bernoulliLogOddsRatio_eq hp0 hp1 hτ0 hτ1]
  have := bernoulliCorr_pos hp0 hp1 hτ0 hτ1
  have : 0 < 1 - bernoulliCorr p τ := sub_pos.mpr (bernoulliCorr_lt_one hp0 hp1 hτ1)
  have := mul_pos_of_Ioo hp0 hτ0
  have := one_sub_mul_pos hp0 hp1 hτ1
  exact Real.log_pos (by linarith [show 0 < bernoulliCorr p τ /
    (τ * p * (1 - τ * p) * (1 - bernoulliCorr p τ) ^ 2) by positivity])

private lemma llr_bernoulli_eq (p τ : ℝ) (z : Bool × Bool) :
    llr (bernoulliJoint p τ) (bernoulliNull p τ) z =
      Real.log (likelihoodKernel (bernoulliMarginal p τ) (bernoulliJoint p τ) z) := by
  rw [llr_def, bernoulliNull_def, likelihoodKernel_apply]

private lemma bernoulliLogOddsRatio_eq_llr_combo {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    bernoulliLogOddsRatio p τ =
      llr (bernoulliJoint p τ) (bernoulliNull p τ) (true, true) +
        llr (bernoulliJoint p τ) (bernoulliNull p τ) (false, false) -
        llr (bernoulliJoint p τ) (bernoulliNull p τ) (true, false) -
        llr (bernoulliJoint p τ) (bernoulliNull p τ) (false, true) := by
  obtain ⟨htt, hff, htf, hft⟩ := likelihoodKernel_bernoulli hp0 hp1 hτ0 hτ1
  simp_rw [llr_bernoulli_eq]
  rw [htt, hff, htf, hft, bernoulliLogOddsRatio_def]
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  have h00q : 0 < (1 - 2 * τ * p + τ ^ 2 * p) / (1 - τ * p) ^ 2 :=
    div_pos (p00_pos hp0 hp1 hτ0 hτ1) (sq_pos_of_pos (one_sub_mul_pos hp0 hp1 hτ1))
  have h10q : 0 < (1 - τ) / (1 - τ * p) :=
    div_pos (sub_pos.mpr hτ1) (one_sub_mul_pos hp0 hp1 hτ1)
  rw [Real.log_div (mul_pos h1p h00q).ne' (sq_pos_of_pos h10q).ne',
    Real.log_mul h1p.ne' h00q.ne', Real.log_pow]
  push_cast; ring

/-- Exact closed form of the centered log-likelihood kernel for correlated Bernoulli variables:
`\mathcal{K}(x, y) = C \cdot (x - \tau p) (y - \tau p)`. -/
theorem centeredLLR_bernoulli {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (x y : Bool) :
    centeredLLR (bernoulliJoint p τ) x y =
      bernoulliLogOddsRatio p τ * (boolToReal x - τ * p) * (boolToReal y - τ * p) := by
  have := isProbabilityMeasure_bernoulliMarginal hp0 hp1 hτ0 hτ1
  have := isProbabilityMeasure_bernoulliNull hp0 hp1 hτ0 hτ1
  have := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  rw [centeredLLR_def]
  dsimp only
  rw [bernoulliJoint_map_fst hp0 hp1 hτ0 hτ1, bernoulliJoint_map_snd hp0 hp1 hτ0 hτ1,
    ← bernoulliNull_def]
  have hklQ : (InformationTheory.klDiv (bernoulliNull p τ) (bernoulliJoint p τ)).toReal =
      -(∫ z, llr (bernoulliJoint p τ) (bernoulliNull p τ) z ∂(bernoulliNull p τ)) := by
    rw [integral_llr_Q_eq _ _ (bernoulliNull_ac_joint hp0 hp1 hτ0 hτ1), neg_neg]
  rw [hklQ, sub_neg_eq_add, integral_bernoulliMarginal hp0 hp1 hτ0 hτ1,
    integral_bernoulliMarginal hp0 hp1 hτ0 hτ1, integral_bernoulliNull hp0 hp1 hτ0 hτ1,
    bernoulliLogOddsRatio_eq_llr_combo hp0 hp1 hτ0 hτ1]
  cases x <;> cases y <;> simp only [boolToReal_false, boolToReal_true] <;> ring

/-- Exact symmetric KL (Jeffreys) divergence: `symmKLDiv P Q = C * ρ * q * (1 - q)`. -/
theorem symmKLDiv_bernoulli {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    symmKLDiv (bernoulliJoint p τ) (bernoulliNull p τ) =
      bernoulliLogOddsRatio p τ * bernoulliCorr p τ * (τ * p) * (1 - τ * p) := by
  have := isProbabilityMeasure_bernoulliMarginal hp0 hp1 hτ0 hτ1
  have := isProbabilityMeasure_bernoulliNull hp0 hp1 hτ0 hτ1
  have := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  have hQeq : bernoulliNull p τ =
      ((bernoulliJoint p τ).map Prod.fst).prod ((bernoulliJoint p τ).map Prod.snd) := by
    rw [bernoulliJoint_map_fst hp0 hp1 hτ0 hτ1, bernoulliJoint_map_snd hp0 hp1 hτ0 hτ1,
      bernoulliNull_def]
  rw [hQeq, ← integral_centeredLLR_P_eq_symmKLDiv (bernoulliJoint p τ)
    (hQeq ▸ bernoulliJoint_ac_null hp0 hp1 hτ0 hτ1)
    (hQeq ▸ bernoulliNull_ac_joint hp0 hp1 hτ0 hτ1) Integrable.of_finite Integrable.of_finite]
  simp_rw [centeredLLR_bernoulli hp0 hp1 hτ0 hτ1]
  rw [integral_bernoulliJoint hp0 hp1 hτ0 hτ1, bernoulliCorr_def]
  have h1q : 1 - τ * p ≠ 0 := (one_sub_mul_pos hp0 hp1 hτ1).ne'
  simp only [boolToReal_false, boolToReal_true]; field_simp [h1q]; ring

/-- Exact null variance of the centered LLR kernel:
`\mathrm{Var}_Q(\mathcal{K}) = C^2 q^2 (1 - q)^2`. -/
theorem variance_centeredLLR_bernoulli_Q {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    variance (fun z : Bool × Bool ↦ centeredLLR (bernoulliJoint p τ) z.1 z.2)
        (bernoulliNull p τ) =
      bernoulliLogOddsRatio p τ ^ 2 * (τ * p) ^ 2 * (1 - τ * p) ^ 2 := by
  have := isProbabilityMeasure_bernoulliNull hp0 hp1 hτ0 hτ1
  rw [variance_eq_sub (memLp_two_of_finite _)]
  change (∫ z, centeredLLR (bernoulliJoint p τ) z.1 z.2 ^ 2 ∂(bernoulliNull p τ)) -
    (∫ z, centeredLLR (bernoulliJoint p τ) z.1 z.2 ∂(bernoulliNull p τ)) ^ 2 = _
  simp_rw [centeredLLR_bernoulli hp0 hp1 hτ0 hτ1, integral_bernoulliNull hp0 hp1 hτ0 hτ1]
  simp only [boolToReal_false, boolToReal_true]; ring

/-- Exact cancellation: `\mathrm{Var}_Q(\mathcal{K}) / d_{\mathrm{SKL}}^2 = 1 / \rho^2`. -/
theorem variance_centeredLLR_bernoulli_Q_div_symmKLDiv_sq {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    variance (fun z : Bool × Bool ↦ centeredLLR (bernoulliJoint p τ) z.1 z.2)
        (bernoulliNull p τ) /
      symmKLDiv (bernoulliJoint p τ) (bernoulliNull p τ) ^ 2 =
      1 / bernoulliCorr p τ ^ 2 := by
  rw [variance_centeredLLR_bernoulli_Q hp0 hp1 hτ0 hτ1, symmKLDiv_bernoulli hp0 hp1 hτ0 hτ1]
  have hC := (bernoulliLogOddsRatio_pos hp0 hp1 hτ0 hτ1).ne'
  have hρ := (bernoulliCorr_pos hp0 hp1 hτ0 hτ1).ne'
  have h1q := (one_sub_mul_pos hp0 hp1 hτ1).ne'
  field_simp [hC, hρ, hp0.ne', hτ0.ne', h1q]

/-- Exact alternative variance of the centered LLR kernel:
`\mathrm{Var}_P(\mathcal{K}) = C^2 q (1 - q) ((1 - 2 q)^2 \rho + q (1 - q) (1 - \rho^2))`. -/
theorem variance_centeredLLR_bernoulli_P {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    variance (fun z : Bool × Bool ↦ centeredLLR (bernoulliJoint p τ) z.1 z.2)
        (bernoulliJoint p τ) =
      bernoulliLogOddsRatio p τ ^ 2 * (τ * p) * (1 - τ * p) *
        ((1 - 2 * (τ * p)) ^ 2 * bernoulliCorr p τ +
          (τ * p) * (1 - τ * p) * (1 - bernoulliCorr p τ ^ 2)) := by
  have := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  rw [variance_eq_sub (memLp_two_of_finite _)]
  change (∫ z, centeredLLR (bernoulliJoint p τ) z.1 z.2 ^ 2 ∂(bernoulliJoint p τ)) -
    (∫ z, centeredLLR (bernoulliJoint p τ) z.1 z.2 ∂(bernoulliJoint p τ)) ^ 2 = _
  simp_rw [centeredLLR_bernoulli hp0 hp1 hτ0 hτ1, integral_bernoulliJoint hp0 hp1 hτ0 hτ1]
  rw [bernoulliCorr_def]
  have h1q : 1 - τ * p ≠ 0 := (one_sub_mul_pos hp0 hp1 hτ1).ne'
  simp only [boolToReal_false, boolToReal_true]; field_simp [h1q]; ring

/-- Explicit `O(ρ^2)` upper bound `D_KL(P ‖ Q) ≤ χ^2(P ‖ Q) = ρ^2` (`main.tex` line 469). -/
theorem klDiv_bernoulli_P_Q_le_chiSq {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (InformationTheory.klDiv (bernoulliJoint p τ) (bernoulliNull p τ)).toReal ≤
      bernoulliCorr p τ ^ 2 := by
  have := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  have := isProbabilityMeasure_bernoulliNull hp0 hp1 hτ0 hτ1
  rw [← integral_llr_P_eq _ _ (bernoulliJoint_ac_null hp0 hp1 hτ0 hτ1)]
  simp_rw [llr_bernoulli_eq]
  rw [integral_bernoulliJoint hp0 hp1 hτ0 hτ1]
  obtain ⟨htt, hff, htf, hft⟩ := likelihoodKernel_bernoulli hp0 hp1 hτ0 hτ1
  rw [htt, hff, htf, hft]
  have h1q := one_sub_mul_pos hp0 hp1 hτ1
  have h00 := p00_pos hp0 hp1 hτ0 hτ1
  have h10 := p10_pos hp0 hτ0 hτ1
  have h11 := p11_pos hp0 hτ0
  have hlog_tt := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp0)
  have hlog_ff := Real.log_le_sub_one_of_pos (div_pos h00 (sq_pos_of_pos h1q))
  have hlog_tf := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hτ1) h1q)
  have hchi : (1 - 2 * τ * p + τ ^ 2 * p) *
        ((1 - 2 * τ * p + τ ^ 2 * p) / (1 - τ * p) ^ 2 - 1) +
      τ * p * (1 - τ) * ((1 - τ) / (1 - τ * p) - 1) +
      τ * p * (1 - τ) * ((1 - τ) / (1 - τ * p) - 1) +
      τ ^ 2 * p * (1 / p - 1) = bernoulliCorr p τ ^ 2 := by
    rw [bernoulliCorr_def]; field_simp [hp0.ne', h1q.ne']; ring
  nlinarith

/-- Explicit uniform `O(ρ^2)` upper bound `D_KL(Q ‖ P) ≤ ρ^2 / (1 - ρ)` (`main.tex` line 470). -/
theorem klDiv_bernoulli_Q_P_le {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (InformationTheory.klDiv (bernoulliNull p τ) (bernoulliJoint p τ)).toReal ≤
      bernoulliCorr p τ ^ 2 / (1 - bernoulliCorr p τ) := by
  have := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  have := isProbabilityMeasure_bernoulliNull hp0 hp1 hτ0 hτ1
  have hneg : (InformationTheory.klDiv (bernoulliNull p τ) (bernoulliJoint p τ)).toReal =
      -(∫ z, llr (bernoulliJoint p τ) (bernoulliNull p τ) z ∂(bernoulliNull p τ)) := by
    rw [integral_llr_Q_eq _ _ (bernoulliNull_ac_joint hp0 hp1 hτ0 hτ1), neg_neg]
  rw [hneg]; simp_rw [llr_bernoulli_eq]; rw [integral_bernoulliNull hp0 hp1 hτ0 hτ1]
  obtain ⟨htt, hff, htf, hft⟩ := likelihoodKernel_bernoulli hp0 hp1 hτ0 hτ1
  rw [htt, hff, htf, hft]
  set q : ℝ := τ * p
  set ρ : ℝ := bernoulliCorr p τ
  have hq : 0 < q := mul_pos_of_Ioo hp0 hτ0
  have h1q : 0 < 1 - q := one_sub_mul_pos hp0 hp1 hτ1
  have hρ : 0 < ρ := bernoulliCorr_pos hp0 hp1 hτ0 hτ1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr (bernoulliCorr_lt_one hp0 hp1 hτ1)
  have h00 := p00_pos hp0 hp1 hτ0 hτ1
  have h11 := p11_pos hp0 hτ0
  have hlog_tt : -Real.log (1 / p) ≤ p - 1 := by
    rw [← Real.log_inv, one_div, inv_inv]; exact Real.log_le_sub_one_of_pos hp0
  have hlog_ff : -Real.log ((1 - 2 * τ * p + τ ^ 2 * p) / (1 - q) ^ 2) ≤
      (1 - q) ^ 2 / (1 - 2 * τ * p + τ ^ 2 * p) - 1 := by
    rw [← Real.log_inv, inv_div]
    exact Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos h1q) h00)
  have hlog_tf : -Real.log ((1 - τ) / (1 - q)) ≤ (1 - q) / (1 - τ) - 1 := by
    rw [← Real.log_inv, inv_div]
    exact Real.log_le_sub_one_of_pos (div_pos h1q (sub_pos.mpr hτ1))
  have hsum_le :
      -((1 - q) ^ 2 * Real.log ((1 - 2 * τ * p + τ ^ 2 * p) / (1 - q) ^ 2) +
        (1 - q) * q * Real.log ((1 - τ) / (1 - q)) +
        q * (1 - q) * Real.log ((1 - τ) / (1 - q)) +
        q ^ 2 * Real.log (1 / p)) ≤
      (1 - q) ^ 2 * ((1 - q) ^ 2 / (1 - 2 * τ * p + τ ^ 2 * p) - 1) +
        2 * q * (1 - q) * ((1 - q) / (1 - τ) - 1) + q ^ 2 * (p - 1) := by
    nlinarith [sq_nonneg q, sq_nonneg (1 - q), mul_nonneg hq.le h1q.le]
  have hchi_eq :
      (1 - q) ^ 2 * ((1 - q) ^ 2 / (1 - 2 * τ * p + τ ^ 2 * p) - 1) +
        2 * q * (1 - q) * ((1 - q) / (1 - τ) - 1) + q ^ 2 * (p - 1) =
      ρ ^ 2 * (q ^ 2 * (1 - q) ^ 2 / (τ ^ 2 * p) +
        q ^ 2 * (1 - q) ^ 2 / (1 - 2 * τ * p + τ ^ 2 * p) +
        2 * q * (1 - q) / (1 - ρ)) := by
    have h1ρ_eq : 1 - ρ = (1 - τ) / (1 - q) := one_sub_bernoulliCorr hp0 hp1 hτ1
    have hρ_eq : ρ = τ * (1 - p) / (1 - q) := bernoulliCorr_def p τ
    have h1τ : 1 - τ ≠ 0 := (sub_pos.mpr hτ1).ne'
    have h1q_ne : 1 - τ * p ≠ 0 := h1q.ne'
    have h00_ne : 1 - τ * p * 2 + τ ^ 2 * p ≠ 0 := by linarith
    rw [h1ρ_eq, hρ_eq]
    dsimp only [q]
    field_simp
    ring
  have hterm1 : q ^ 2 * (1 - q) ^ 2 / (τ ^ 2 * p) ≤ (1 - q) ^ 2 := by
    rw [div_le_iff₀ h11]
    have : q ^ 2 ≤ τ ^ 2 * p := by dsimp only [q]; nlinarith [sq_pos_of_pos hτ0]
    nlinarith [sq_nonneg (1 - q)]
  have hterm2 : q ^ 2 * (1 - q) ^ 2 / (1 - 2 * τ * p + τ ^ 2 * p) ≤ q ^ 2 := by
    rw [div_le_iff₀ h00]
    have : (1 - q) ^ 2 ≤ 1 - 2 * τ * p + τ ^ 2 * p := by
      rw [p00_eq_sq_add]
      have : 0 < τ ^ 2 * p * (1 - p) := by have := sub_pos.mpr hp1; positivity
      dsimp only [q]; linarith
    nlinarith [sq_nonneg q]
  have hbr : q ^ 2 * (1 - q) ^ 2 / (τ ^ 2 * p) +
      q ^ 2 * (1 - q) ^ 2 / (1 - 2 * τ * p + τ ^ 2 * p) +
      2 * q * (1 - q) / (1 - ρ) ≤ 1 / (1 - ρ) := by
    have hsum12 : (1 - q) ^ 2 + q ^ 2 ≤ ((1 - q) ^ 2 + q ^ 2) / (1 - ρ) := by
      rw [le_div_iff₀ h1ρ]; nlinarith [sq_nonneg (1 - q), sq_nonneg q]
    have htotal : ((1 - q) ^ 2 + q ^ 2) / (1 - ρ) + 2 * q * (1 - q) / (1 - ρ) =
        1 / (1 - ρ) := by rw [← add_div]; congr 1; ring
    linarith
  calc _ ≤ ρ ^ 2 * (q ^ 2 * (1 - q) ^ 2 / (τ ^ 2 * p) +
        q ^ 2 * (1 - q) ^ 2 / (1 - 2 * τ * p + τ ^ 2 * p) +
        2 * q * (1 - q) / (1 - ρ)) := hsum_le.trans_eq hchi_eq
    _ ≤ ρ ^ 2 * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hbr (sq_nonneg ρ)
    _ = ρ ^ 2 / (1 - ρ) := by ring

/-- Explicit uniform `O(ρ^2)` upper bound `\mathrm{Var}_Q(\mathcal{K}) ≤ \rho^2 / (1 - \rho)^4`
(`main.tex` line 472). -/
theorem variance_centeredLLR_bernoulli_Q_le {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    variance (fun z : Bool × Bool ↦ centeredLLR (bernoulliJoint p τ) z.1 z.2)
        (bernoulliNull p τ) ≤
      bernoulliCorr p τ ^ 2 / (1 - bernoulliCorr p τ) ^ 4 := by
  rw [variance_centeredLLR_bernoulli_Q hp0 hp1 hτ0 hτ1]
  set q : ℝ := τ * p
  set ρ : ℝ := bernoulliCorr p τ
  have hq : 0 < q := mul_pos_of_Ioo hp0 hτ0
  have h1q : 0 < 1 - q := one_sub_mul_pos hp0 hp1 hτ1
  have hρ : 0 < ρ := bernoulliCorr_pos hp0 hp1 hτ0 hτ1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr (bernoulliCorr_lt_one hp0 hp1 hτ1)
  have hCpos := bernoulliLogOddsRatio_pos hp0 hp1 hτ0 hτ1
  have hCle : bernoulliLogOddsRatio p τ ≤ ρ / (q * (1 - q) * (1 - ρ) ^ 2) := by
    rw [bernoulliLogOddsRatio_eq hp0 hp1 hτ0 hτ1]
    have hx : 0 < ρ / (q * (1 - q) * (1 - ρ) ^ 2) := by positivity
    have hlog := Real.log_le_sub_one_of_pos
      (show 0 < 1 + ρ / (q * (1 - q) * (1 - ρ) ^ 2) by linarith)
    linarith
  have hCsq : bernoulliLogOddsRatio p τ ^ 2 ≤ (ρ / (q * (1 - q) * (1 - ρ) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hCpos.le hCle 2
  calc bernoulliLogOddsRatio p τ ^ 2 * q ^ 2 * (1 - q) ^ 2
      ≤ (ρ / (q * (1 - q) * (1 - ρ) ^ 2)) ^ 2 * q ^ 2 * (1 - q) ^ 2 := by gcongr
    _ = ρ ^ 2 / (1 - ρ) ^ 4 := by field_simp [hq.ne', h1q.ne', h1ρ.ne']

/-- **Example 4, Bernoulli Sum test strong detection**: `sumTest` achieves strong detection
whenever `d_k ρ_k^2 → ∞` and `d_k n_k q_k (1 - q_k) ρ_k → ∞` (where `q_k = τ_k p_k`). -/
theorem bernoulli_sum_strong_detection (n d : ℕ → ℕ) (p τ : ℕ → ℝ)
    (hn : ∀ᶠ k in atTop, 1 ≤ n k) (hd : ∀ᶠ k in atTop, 1 ≤ d k)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (hτ0 : ∀ k, 0 < τ k) (hτ1 : ∀ k, τ k < 1)
    (hdρ : Tendsto (fun k ↦ (d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2) atTop atTop)
    (hdnqρ : Tendsto (fun k ↦ (d k : ℝ) * (n k : ℝ) * (τ k * p k) * (1 - τ k * p k) *
      bernoulliCorr (p k) (τ k)) atTop atTop) :
    IsStrongDetectionAdmissible n d
      (fun k ↦ bernoulliNull (p k) (τ k)) (fun k ↦ bernoulliJoint (p k) (τ k)) := by
  have : ∀ k, IsProbabilityMeasure (bernoulliJoint (p k) (τ k)) :=
    fun k ↦ isProbabilityMeasure_bernoulliJoint (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)
  have : ∀ k, IsProbabilityMeasure (bernoulliNull (p k) (τ k)) :=
    fun k ↦ isProbabilityMeasure_bernoulliNull (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)
  have hQ : ∀ k, bernoulliNull (p k) (τ k) =
      ((bernoulliJoint (p k) (τ k)).map Prod.fst).prod
        ((bernoulliJoint (p k) (τ k)).map Prod.snd) := fun k ↦ by
    rw [bernoulliJoint_map_fst (hp0 k) (hp1 k) (hτ0 k) (hτ1 k),
      bernoulliJoint_map_snd (hp0 k) (hp1 k) (hτ0 k) (hτ1 k), bernoulliNull_def]
  have hkl : ∀ᶠ k in atTop, 0 < symmKLDiv (bernoulliJoint (p k) (τ k))
      (bernoulliNull (p k) (τ k)) := Eventually.of_forall fun k ↦ by
    rw [symmKLDiv_bernoulli (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)]
    have := bernoulliLogOddsRatio_pos (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)
    have := bernoulliCorr_pos (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)
    have := mul_pos_of_Ioo (hp0 k) (hτ0 k)
    have := one_sub_mul_pos (hp0 k) (hp1 k) (hτ1 k)
    positivity
  refine isStrongDetectionAdmissible_sumTest hQ hn hd
    (Eventually.of_forall fun k ↦ bernoulliJoint_ac_null (hp0 k) (hp1 k) (hτ0 k) (hτ1 k))
    (Eventually.of_forall fun k ↦ bernoulliNull_ac_joint (hp0 k) (hp1 k) (hτ0 k) (hτ1 k))
    (Eventually.of_forall fun _ ↦ memLp_two_of_finite _)
    (Eventually.of_forall fun _ ↦ memLp_two_of_finite _) hkl ?_
  have hupper : Tendsto (fun k ↦
      1 / ((d k : ℝ) * (n k : ℝ) * (τ k * p k) * (1 - τ k * p k) * bernoulliCorr (p k) (τ k)) +
      2 / ((d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2)) atTop (𝓝 0) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hdnqρ).add
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hdρ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun k ↦ add_nonneg
      (div_nonneg (variance_nonneg _ _) (by positivity))
      (div_nonneg (variance_nonneg _ _) (by positivity))) ?_
  filter_upwards [hn, hd] with k hnk hdk
  have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  have hnk_ge1 : (1 : ℝ) ≤ n k := by exact_mod_cast hnk
  have hdk_pos : (0 : ℝ) < d k := Nat.cast_pos.mpr hdk
  have hC := bernoulliLogOddsRatio_pos (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)
  have hρ := bernoulliCorr_pos (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)
  have hρ1 := bernoulliCorr_lt_one (hp0 k) (hp1 k) (hτ1 k)
  have hq := mul_pos_of_Ioo (hp0 k) (hτ0 k)
  have h1q := one_sub_mul_pos (hp0 k) (hp1 k) (hτ1 k)
  have hQ_ratio :
      variance (fun z : Bool × Bool ↦ centeredLLR (bernoulliJoint (p k) (τ k)) z.1 z.2)
        (bernoulliNull (p k) (τ k)) /
        ((d k : ℝ) * symmKLDiv (bernoulliJoint (p k) (τ k)) (bernoulliNull (p k) (τ k)) ^ 2) =
      1 / ((d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2) := by
    rw [variance_centeredLLR_bernoulli_Q (hp0 k) (hp1 k) (hτ0 k) (hτ1 k),
      symmKLDiv_bernoulli (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)]
    field_simp [hdk_pos.ne', hC.ne', hρ.ne', (hp0 k).ne', (hτ0 k).ne', h1q.ne']
  have hP_ratio :
      variance (fun z : Bool × Bool ↦ centeredLLR (bernoulliJoint (p k) (τ k)) z.1 z.2)
        (bernoulliJoint (p k) (τ k)) /
        ((d k : ℝ) * (n k : ℝ) *
          symmKLDiv (bernoulliJoint (p k) (τ k)) (bernoulliNull (p k) (τ k)) ^ 2) =
      (1 - 2 * (τ k * p k)) ^ 2 /
          ((d k : ℝ) * (n k : ℝ) * (τ k * p k) * (1 - τ k * p k) * bernoulliCorr (p k) (τ k)) +
        (1 - bernoulliCorr (p k) (τ k) ^ 2) /
          ((d k : ℝ) * (n k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2) := by
    rw [variance_centeredLLR_bernoulli_P (hp0 k) (hp1 k) (hτ0 k) (hτ1 k),
      symmKLDiv_bernoulli (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)]
    field_simp [hdk_pos.ne', hnk_pos.ne', hC.ne', hρ.ne', (hp0 k).ne', (hτ0 k).ne', h1q.ne']
  have hsq1 : (1 - 2 * (τ k * p k)) ^ 2 ≤ 1 := by nlinarith
  have htermA : (1 - 2 * (τ k * p k)) ^ 2 /
      ((d k : ℝ) * (n k : ℝ) * (τ k * p k) * (1 - τ k * p k) * bernoulliCorr (p k) (τ k)) ≤
      1 / ((d k : ℝ) * (n k : ℝ) * (τ k * p k) * (1 - τ k * p k) *
        bernoulliCorr (p k) (τ k)) := by gcongr
  have htermB : (1 - bernoulliCorr (p k) (τ k) ^ 2) /
      ((d k : ℝ) * (n k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2) ≤
      1 / ((d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2) := by
    have hnum : 1 - bernoulliCorr (p k) (τ k) ^ 2 ≤ 1 := by nlinarith
    have hden : (d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2 ≤
        (d k : ℝ) * (n k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2 := by
      have : 0 ≤ (d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2 := by positivity
      nlinarith
    exact div_le_div₀ zero_le_one hnum (by positivity) hden
  have htwo : 1 / ((d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2) +
      1 / ((d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2) =
      2 / ((d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2) := by ring
  rw [hQ_ratio, hP_ratio]; linarith

/-- **Example 4 corollary (bounded-away marginals)**: when `δ ≤ τ_k p_k ≤ 1 - δ` eventually for
some `δ > 0`, `d_k ρ_k^2 → ∞` alone suffices for `sumTest` strong detection
(`main.tex` line 472). -/
theorem bernoulli_sum_strong_detection_of_bounded_marginals (n d : ℕ → ℕ) (p τ : ℕ → ℝ)
    (hn : ∀ᶠ k in atTop, 1 ≤ n k) (hd : ∀ᶠ k in atTop, 1 ≤ d k)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (hτ0 : ∀ k, 0 < τ k) (hτ1 : ∀ k, τ k < 1)
    (hδ : ∃ δ > 0, ∀ᶠ k in atTop, δ ≤ τ k * p k ∧ τ k * p k ≤ 1 - δ)
    (hdρ : Tendsto (fun k ↦ (d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2) atTop atTop) :
    IsStrongDetectionAdmissible n d
      (fun k ↦ bernoulliNull (p k) (τ k)) (fun k ↦ bernoulliJoint (p k) (τ k)) := by
  obtain ⟨δ, hδ_pos, hδ_ev⟩ := hδ
  refine bernoulli_sum_strong_detection n d p τ hn hd hp0 hp1 hτ0 hτ1 hdρ ?_
  refine tendsto_atTop_mono' atTop ?_ (hdρ.const_mul_atTop (sq_pos_of_pos hδ_pos))
  filter_upwards [hn, hδ_ev] with k hnk ⟨hlo, hhi⟩
  have hnk1 : (1 : ℝ) ≤ n k := by exact_mod_cast hnk
  have hρ := bernoulliCorr_pos (hp0 k) (hp1 k) (hτ0 k) (hτ1 k)
  have hρ1 := bernoulliCorr_lt_one (hp0 k) (hp1 k) (hτ1 k)
  have hρsq : bernoulliCorr (p k) (τ k) ^ 2 ≤ bernoulliCorr (p k) (τ k) := by nlinarith
  have hqprod : δ ^ 2 ≤ (τ k * p k) * (1 - τ k * p k) := by nlinarith
  have hd_nn : (0 : ℝ) ≤ d k := Nat.cast_nonneg _
  have h1 : (d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2 ≤
      (d k : ℝ) * (n k : ℝ) * bernoulliCorr (p k) (τ k) := by
    calc (d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2
        ≤ (d k : ℝ) * bernoulliCorr (p k) (τ k) := mul_le_mul_of_nonneg_left hρsq hd_nn
      _ = (d k : ℝ) * 1 * bernoulliCorr (p k) (τ k) := by ring
      _ ≤ (d k : ℝ) * (n k : ℝ) * bernoulliCorr (p k) (τ k) := by gcongr
  calc δ ^ 2 * ((d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2)
      ≤ ((τ k * p k) * (1 - τ k * p k)) * ((d k : ℝ) * bernoulliCorr (p k) (τ k) ^ 2) := by gcongr
    _ ≤ ((τ k * p k) * (1 - τ k * p k)) * ((d k : ℝ) * (n k : ℝ) * bernoulliCorr (p k) (τ k)) :=
        mul_le_mul_of_nonneg_left h1 (by nlinarith)
    _ = (d k : ℝ) * (n k : ℝ) * (τ k * p k) * (1 - τ k * p k) * bernoulliCorr (p k) (τ k) := by
        ring

/-- Binary mutual information cap: for every `p, τ ∈ (0, 1)`,
`D_KL(bernoulliJoint p τ ‖ bernoulliNull p τ) ≤ log 2`. -/
theorem klDiv_bernoulli_P_Q_le_log_two {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (InformationTheory.klDiv (bernoulliJoint p τ) (bernoulliNull p τ)).toReal ≤ Real.log 2 := by
  have := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  have := isProbabilityMeasure_bernoulliNull hp0 hp1 hτ0 hτ1
  rw [← integral_llr_P_eq _ _ (bernoulliJoint_ac_null hp0 hp1 hτ0 hτ1)]
  simp_rw [llr_bernoulli_eq]; rw [integral_bernoulliJoint hp0 hp1 hτ0 hτ1]
  obtain ⟨htt, hff, htf, hft⟩ := likelihoodKernel_bernoulli hp0 hp1 hτ0 hτ1
  rw [htt, hff, htf, hft]
  set q : ℝ := τ * p
  set p00 : ℝ := 1 - 2 * τ * p + τ ^ 2 * p
  set p10 : ℝ := τ * p * (1 - τ)
  set p11 : ℝ := τ ^ 2 * p
  have hq : 0 < q := mul_pos_of_Ioo hp0 hτ0
  have h1q : 0 < 1 - q := one_sub_mul_pos hp0 hp1 hτ1
  have hp00 : 0 < p00 := p00_pos hp0 hp1 hτ0 hτ1
  have hp10 : 0 < p10 := p10_pos hp0 hτ0 hτ1
  have hp11 : 0 < p11 := p11_pos hp0 hτ0
  have hsum1 : p11 + p10 = q := by dsimp only [p11, p10, q]; ring
  have hsum2 : p00 + p10 = 1 - q := by dsimp only [p00, p10, q]; ring
  have hlog_tt : Real.log (1 / p) = Real.log τ - Real.log q := by
    rw [← Real.log_div hτ0.ne' hq.ne']; congr 1; dsimp only [q]; field_simp [hp0.ne', hτ0.ne']
  have hlog_tf : Real.log ((1 - τ) / (1 - q)) = Real.log (1 - τ) - Real.log (1 - q) :=
    Real.log_div (sub_pos.mpr hτ1).ne' h1q.ne'
  have hlog_ft : Real.log ((1 - τ) / (1 - q)) = Real.log (p10 / (1 - q)) - Real.log q := by
    rw [← Real.log_div (div_pos hp10 h1q).ne' hq.ne']
    congr 1; dsimp only [p10, q]; field_simp [hp0.ne', hτ0.ne', h1q.ne']
  have hlog_ff : Real.log (p00 / (1 - q) ^ 2) = Real.log (p00 / (1 - q)) - Real.log (1 - q) := by
    rw [← Real.log_div (div_pos hp00 h1q).ne' h1q.ne']; congr 1; field_simp [h1q.ne']
  have h1 : Real.log τ ≤ 0 := Real.log_nonpos hτ0.le hτ1.le
  have h2 : Real.log (1 - τ) ≤ 0 := Real.log_nonpos (sub_pos.mpr hτ1).le (by linarith)
  have h3 : Real.log (p10 / (1 - q)) ≤ 0 :=
    Real.log_nonpos (div_nonneg hp10.le h1q.le) ((div_le_one h1q).mpr (by linarith))
  have h4 : Real.log (p00 / (1 - q)) ≤ 0 :=
    Real.log_nonpos (div_nonneg hp00.le h1q.le) ((div_le_one h1q).mpr (by linarith))
  have hH : -(q * Real.log q + (1 - q) * Real.log (1 - q)) ≤ Real.log 2 := by
    have ha := Real.log_le_sub_one_of_pos (show 0 < (2 * q)⁻¹ by positivity)
    have hb := Real.log_le_sub_one_of_pos (show 0 < (2 * (1 - q))⁻¹ by positivity)
    rw [Real.log_inv, Real.log_mul (by norm_num) hq.ne'] at ha
    rw [Real.log_inv, Real.log_mul (by norm_num) h1q.ne'] at hb
    have hq_cancel : q * ((2 * q)⁻¹ - 1) = 1 / 2 - q := by field_simp [hq.ne']
    have h1q_cancel : (1 - q) * ((2 * (1 - q))⁻¹ - 1) = 1 / 2 - (1 - q) := by
      field_simp [h1q.ne']
    nlinarith
  have hdecomp :
      p00 * Real.log (p00 / (1 - q) ^ 2) + p10 * Real.log ((1 - τ) / (1 - q)) +
        p10 * Real.log ((1 - τ) / (1 - q)) + p11 * Real.log (1 / p) =
      p00 * Real.log (p00 / (1 - q)) + p10 * Real.log (p10 / (1 - q)) +
        p10 * Real.log (1 - τ) + p11 * Real.log τ -
        (q * Real.log q + (1 - q) * Real.log (1 - q)) := by
    rw [hlog_ff, hlog_tt]
    conv_lhs => arg 1; arg 1; arg 2; rw [hlog_ft]
    conv_lhs => arg 1; arg 2; rw [hlog_tf]
    linear_combination -hsum1 * Real.log q - hsum2 * Real.log (1 - q)
  rw [hdecomp]; nlinarith

/-- One-sided upper-tail Cramér rate cap under `bernoulliNull p τ`: for every
`t ≤ (klDiv (bernoulliJoint p τ) (bernoulliNull p τ)).toReal`,
`(cramerRatePos (llr P Q) Q t).toReal ≤ log 2`. -/
theorem cramerRatePos_bernoulli_Q_le_log_two {p τ t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (ht : t ≤ (InformationTheory.klDiv (bernoulliJoint p τ) (bernoulliNull p τ)).toReal) :
    (cramerRatePos (llr (bernoulliJoint p τ) (bernoulliNull p τ))
      (bernoulliNull p τ) t).toReal ≤ Real.log 2 := by
  have := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  have := isProbabilityMeasure_bernoulliNull hp0 hp1 hτ0 hτ1
  have hPQ := bernoulliJoint_ac_null hp0 hp1 hτ0 hτ1
  have hQP := bernoulliNull_ac_joint hp0 hp1 hτ0 hτ1
  have hkl_ne_top :
      InformationTheory.klDiv (bernoulliJoint p τ) (bernoulliNull p τ) ≠ ⊤ :=
    InformationTheory.klDiv_ne_top hPQ Integrable.of_finite
  have hle : cramerRatePos (llr (bernoulliJoint p τ) (bernoulliNull p τ)) (bernoulliNull p τ) t ≤
      InformationTheory.klDiv (bernoulliJoint p τ) (bernoulliNull p τ) :=
    (monotone_cramerRatePos _ _ ht).trans
      ((cramerRatePos_le_cramerRate _ _ _).trans_eq
        (cramerRate_llr_Q_klDiv_eq _ _ hPQ hQP Integrable.of_finite))
  exact (ENNReal.toReal_mono hkl_ne_top hle).trans
    (klDiv_bernoulli_P_Q_le_log_two hp0 hp1 hτ0 hτ1)

/-- Two-sided Cramér rate cap under `bernoulliNull p τ` on the admissible threshold interval
`[-D_KL(Q ‖ P), D_KL(P ‖ Q)]`: `(cramerRate (llr P Q) Q t).toReal ≤ log 2`. -/
theorem cramerRate_bernoulli_Q_le_log_two {p τ t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (ht : t ∈ Icc (-(InformationTheory.klDiv (bernoulliNull p τ) (bernoulliJoint p τ)).toReal)
      ((InformationTheory.klDiv (bernoulliJoint p τ) (bernoulliNull p τ)).toReal)) :
    (cramerRate (llr (bernoulliJoint p τ) (bernoulliNull p τ))
      (bernoulliNull p τ) t).toReal ≤ Real.log 2 := by
  have := isProbabilityMeasure_bernoulliJoint hp0 hp1 hτ0 hτ1
  have := isProbabilityMeasure_bernoulliNull hp0 hp1 hτ0 hτ1
  have hmean : ∫ z, llr (bernoulliJoint p τ) (bernoulliNull p τ) z ∂(bernoulliNull p τ) ≤ t := by
    rw [integral_llr_Q_eq _ _ (bernoulliNull_ac_joint hp0 hp1 hτ0 hτ1)]
    exact ht.1
  rw [cramerRate_eq_cramerRatePos_of_ge Integrable.of_finite hmean]
  exact cramerRatePos_bernoulli_Q_le_log_two hp0 hp1 hτ0 hτ1 ht.2

end ExampleFour

end Papers.arxiv_2311_05874
