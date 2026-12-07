/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, Ajit Rajwade (source paper);
  The Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richeek Das, Aaron Jerry Ninan, Adithya
   Bhaskar, Ajit Rajwade, "Performance Bounds for LASSO under Multiplicative Noise: Applications
   to Pooled RT-PCR Testing", arXiv:2305.17429v2 (staged May 27, 2023 source),
   https://arxiv.org/abs/2305.17429v2, DOI: https://doi.org/10.1016/j.sigpro.2023.109233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.BernoulliMatrixREC
public import Papers.arxiv_2305_17429.Concentration

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Data-Dependent Weights, Lemma 2.1, and Propositions 1–2 for RT-PCR Lasso

Data-dependent regularization weights, additive restricted eigenvalue lemma (Lemma 2.1), and
high-probability dual feasibility bounds (Propositions 1–2) from Das–Ninan–Bhaskar–Rajwade
(`arXiv:2305.17429v2`), *Performance Bounds for LASSO under Multiplicative LogNormal Noise:
Applications to Pooled RT-PCR Testing*, `main_paper.tex` Sec. 2.3:

1. **Data-dependent regularization weights**:
   `Papers.arxiv_2305_17429.rtPcrLassoWeight` (unweighted RT-PCR Lasso weight `\beta`) and
   `Papers.arxiv_2305_17429.rtPcrWLassoWeights` (weighted RT-PCR Lasso weights `\{\beta_k\}_k`),
   with `_def`, `_apply`, positivity, measurability, and positive scaling homogeneity APIs.
2. **Restricted eigenvalue lemma (Lemma 2.1)**:
   `Papers.arxiv_2305_17429.surrogateBernoulliMatrix_additiveREC_lemma1` and
   `Papers.arxiv_2305_17429.exists_surrogateBernoulliMatrix_additiveREC_lemma1`.
3. **High-probability dual feasibility (Propositions 1 and 2)**:
   `Papers.arxiv_2305_17429.rtPcrLassoWeight_dualGradientBound_tail`,
   `Papers.arxiv_2305_17429.exists_rtPcrLassoWeight_dualGradientBound_tail`,
   `Papers.arxiv_2305_17429.rtPcrWLassoWeights_dualGradientBound_tail`, and
   `Papers.arxiv_2305_17429.exists_rtPcrWLassoWeights_dualGradientBound_tail`.

Proposition 3, relative-error scaling invariance (Comment 4), and end-to-end recovery bounds live
in `Papers.arxiv_2305_17429.Recovery`.

## Main declarations

* `Papers.arxiv_2305_17429.rtPcrLassoWeight`,
  `Papers.arxiv_2305_17429.rtPcrLassoWeight_def`,
  `Papers.arxiv_2305_17429.rtPcrLassoWeight_nonneg`,
  `Papers.arxiv_2305_17429.rtPcrLassoWeight_pos_of_pos`,
  `Papers.arxiv_2305_17429.measurable_rtPcrLassoWeight`,
  `Papers.arxiv_2305_17429.rtPcrLassoWeight_smul_of_nonneg`.
* `Papers.arxiv_2305_17429.rtPcrWLassoWeights`,
  `Papers.arxiv_2305_17429.rtPcrWLassoWeights_def`,
  `Papers.arxiv_2305_17429.rtPcrWLassoWeights_apply`,
  `Papers.arxiv_2305_17429.rtPcrWLassoWeights_nonneg`,
  `Papers.arxiv_2305_17429.rtPcrWLassoWeights_pos_of_pos`,
  `Papers.arxiv_2305_17429.measurable_rtPcrWLassoWeights`,
  `Papers.arxiv_2305_17429.rtPcrWLassoWeights_smul_of_nonneg`,
  `Papers.arxiv_2305_17429.rtPcrWLassoWeights_smul_of_nonneg_apply`.
* `Papers.arxiv_2305_17429.surrogateBernoulliMatrix_additiveREC_lemma1`,
  `Papers.arxiv_2305_17429.exists_surrogateBernoulliMatrix_additiveREC_lemma1`.
* `Papers.arxiv_2305_17429.rtPcrLassoWeight_dualGradientBound_tail`,
  `Papers.arxiv_2305_17429.exists_rtPcrLassoWeight_dualGradientBound_tail`,
  `Papers.arxiv_2305_17429.rtPcrWLassoWeights_dualGradientBound_tail`,
  `Papers.arxiv_2305_17429.exists_rtPcrWLassoWeights_dualGradientBound_tail`.

## Source correspondence

Corresponds to `main_paper.tex` (Sec. 2.3):

* `Lemma 2.1`: `Papers.arxiv_2305_17429.surrogateBernoulliMatrix_additiveREC_lemma1`,
  `Papers.arxiv_2305_17429.exists_surrogateBernoulliMatrix_additiveREC_lemma1`.
* `Proposition 1`: `Papers.arxiv_2305_17429.rtPcrLassoWeight`,
  `Papers.arxiv_2305_17429.rtPcrLassoWeight_dualGradientBound_tail`,
  `Papers.arxiv_2305_17429.exists_rtPcrLassoWeight_dualGradientBound_tail`.
* `Proposition 2`: `Papers.arxiv_2305_17429.rtPcrWLassoWeights`,
  `Papers.arxiv_2305_17429.rtPcrWLassoWeights_dualGradientBound_tail`,
  `Papers.arxiv_2305_17429.exists_rtPcrWLassoWeights_dualGradientBound_tail`.
* Comment 4 weight scaling (`main_paper.tex:451-452`):
  `Papers.arxiv_2305_17429.rtPcrLassoWeight_smul_of_nonneg`,
  `Papers.arxiv_2305_17429.rtPcrWLassoWeights_smul_of_nonneg`,
  `Papers.arxiv_2305_17429.rtPcrWLassoWeights_smul_of_nonneg_apply`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17429

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

universe u₁ u₂ u₃

/-! ### 1. Data-Dependent Regularization Weights -/

section DataDependentWeights

/-- Data-dependent scalar regularization weight `β` for the unweighted surrogate RT-PCR Lasso
estimator:
$$\beta = \kappa \hat{\Lambda} \sqrt{6 W \ln p} +
c \left(\frac{3 \ln p}{n} + \frac{9 \max(q^2, (1-q)^2) \ln(p)^2}{n^2 q (1-q)}\right)
\hat{\Lambda}.$$ -/
def rtPcrLassoWeight {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (A : Matrix m J ℝ) (y : m → ℝ) (q κ c : ℝ) : ℝ :=
  let θ : ℝ := 3 * Real.log (Fintype.card J : ℝ)
  let lamHat : ℝ := rtPcrSignalL1Est y q κ θ
  let W : ℝ := surrogateWeightMax A q
  κ * lamHat * Real.sqrt (6 * W * Real.log (Fintype.card J : ℝ)) +
    c * (3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
      9 * max (q ^ 2) ((1 - q) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
        ((Fintype.card m : ℝ) ^ 2 * q * (1 - q))) * lamHat

/-- Definitional unfolding of `Papers.arxiv_2305_17429.rtPcrLassoWeight`. -/
lemma rtPcrLassoWeight_def {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (A : Matrix m J ℝ) (y : m → ℝ) (q κ c : ℝ) :
    rtPcrLassoWeight A y q κ c =
      κ * rtPcrSignalL1Est y q κ (3 * Real.log (Fintype.card J : ℝ)) *
          Real.sqrt (6 * surrogateWeightMax A q * Real.log (Fintype.card J : ℝ)) +
        c * (3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
          9 * max (q ^ 2) ((1 - q) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
            ((Fintype.card m : ℝ) ^ 2 * q * (1 - q))) *
          rtPcrSignalL1Est y q κ (3 * Real.log (Fintype.card J : ℝ)) := by rfl

/-- Nonnegativity of `rtPcrLassoWeight A y q κ c` when `0 < q < 1`, `0 ≤ κ`, `0 ≤ c`, and
`0 ≤ rtPcrSignalL1Est y q κ (3 * Real.log |J|)`. -/
lemma rtPcrLassoWeight_nonneg {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (A : Matrix m J ℝ) (y : m → ℝ) {q κ c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hlam : 0 ≤ rtPcrSignalL1Est y q κ (3 * Real.log (Fintype.card J : ℝ))) :
    0 ≤ rtPcrLassoWeight A y q κ c := by
  rw [rtPcrLassoWeight_def]
  have h1 : 1 ≤ (Fintype.card J : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog : 0 ≤ Real.log (Fintype.card J : ℝ) := Real.log_nonneg h1
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hMq2 : 0 ≤ max (q ^ 2) ((1 - q) ^ 2) := le_max_of_le_left (sq_nonneg _)
  positivity

/-- Strict positivity of `rtPcrLassoWeight A y q κ c` when `2 ≤ |J|`, `1 ≤ |m|`, `0 < q < 1`,
`0 ≤ κ`, `0 < c`, and `0 < rtPcrSignalL1Est y q κ (3 * Real.log |J|)`. -/
lemma rtPcrLassoWeight_pos_of_pos {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (A : Matrix m J ℝ) (y : m → ℝ)
    (hm : 1 ≤ Fintype.card m) (hp : 2 ≤ Fintype.card J) {q κ c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hlam : 0 < rtPcrSignalL1Est y q κ (3 * Real.log (Fintype.card J : ℝ))) :
    0 < rtPcrLassoWeight A y q κ c := by
  rw [rtPcrLassoWeight_def]
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr hm
  have hp1 : (1 : ℝ) < Fintype.card J := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 1 < 2) hp
  have hlog : 0 < Real.log (Fintype.card J : ℝ) := Real.log_pos hp1
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hMq2 : 0 ≤ max (q ^ 2) ((1 - q) ^ 2) := le_max_of_le_left (sq_nonneg _)
  have hterm1 : 0 ≤ κ * rtPcrSignalL1Est y q κ (3 * Real.log (Fintype.card J : ℝ)) *
      Real.sqrt (6 * surrogateWeightMax A q * Real.log (Fintype.card J : ℝ)) :=
    mul_nonneg (mul_nonneg hκ hlam.le) (Real.sqrt_nonneg _)
  have hcoef : 0 < 3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
      9 * max (q ^ 2) ((1 - q) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
        ((Fintype.card m : ℝ) ^ 2 * q * (1 - q)) :=
    add_pos_of_pos_of_nonneg (div_pos (mul_pos (by norm_num) hlog) hm_pos) (by positivity)
  exact add_pos_of_nonneg_of_pos hterm1 (mul_pos (mul_pos hc hcoef) hlam)

/-- Joint measurability of `(A, y) ↦ rtPcrLassoWeight A y q κ c` on
`Matrix m J ℝ × (m → ℝ)`. -/
theorem measurable_rtPcrLassoWeight {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (q κ c : ℝ) :
    Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦ rtPcrLassoWeight p.1 p.2 q κ c) := by
  have h_eq : (fun p : Matrix m J ℝ × (m → ℝ) ↦ rtPcrLassoWeight p.1 p.2 q κ c) =
      fun p ↦ κ * rtPcrSignalL1Est p.2 q κ (3 * Real.log (Fintype.card J : ℝ)) *
          Real.sqrt (6 * surrogateWeightMax p.1 q * Real.log (Fintype.card J : ℝ)) +
        c * (3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
          9 * max (q ^ 2) ((1 - q) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
            ((Fintype.card m : ℝ) ^ 2 * q * (1 - q))) *
          rtPcrSignalL1Est p.2 q κ (3 * Real.log (Fintype.card J : ℝ)) := by
    ext p; exact rtPcrLassoWeight_def p.1 p.2 q κ c
  rw [h_eq]
  have hL : Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦
      rtPcrSignalL1Est p.2 q κ (3 * Real.log (Fintype.card J : ℝ))) :=
    (measurable_rtPcrSignalL1Est q κ (3 * Real.log (Fintype.card J : ℝ))).comp measurable_snd
  have hW : Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦ surrogateWeightMax p.1 q) :=
    (measurable_surrogateWeightMax q).comp measurable_fst
  exact (((hL.const_mul κ).mul
    ((((hW.const_mul 6).mul_const (Real.log (Fintype.card J : ℝ))).sqrt))).add
    (hL.const_mul _))

/-- Positive scaling homogeneity of `Papers.arxiv_2305_17429.rtPcrLassoWeight` under
nonnegative rescaling of the observation vector `y`. -/
lemma rtPcrLassoWeight_smul_of_nonneg {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    {α : ℝ} (hα : 0 ≤ α) (A : Matrix m J ℝ) (y : m → ℝ) (q κ c : ℝ) :
    rtPcrLassoWeight A (α • y) q κ c = α * rtPcrLassoWeight A y q κ c := by
  rw [rtPcrLassoWeight_def, rtPcrLassoWeight_def,
    rtPcrSignalL1Est_smul_of_nonneg hα y q κ (3 * Real.log (Fintype.card J : ℝ))]
  ring

/-- Coordinatewise data-dependent regularization weights `β_k` for the weighted surrogate
RT-PCR Lasso estimator:
$$\beta_k = \sqrt{\bar{R}_k^\top y_2}\,
\frac{\kappa \sqrt{6 \ln p}}{1 - \kappa \sqrt{2 g(3 \ln p)}} +
c \left(\frac{3 \ln p}{n} + \frac{9 \max(q^2, (1-q)^2) \ln(p)^2}{n^2 q (1-q)}\right)
\hat{\Lambda}.$$ -/
def rtPcrWLassoWeights {m J : Type*} [Fintype m] [Fintype J]
    (A : Matrix m J ℝ) (y : m → ℝ) (q κ c : ℝ) : J → ℝ :=
  fun k ↦
    let θ : ℝ := 3 * Real.log (Fintype.card J : ℝ)
    let lamHat : ℝ := rtPcrSignalL1Est y q κ θ
    let rBarY2 : ℝ := ∑ l : m, surrogateNoiseSqMatrix A q l k * y l ^ 2
    Real.sqrt rBarY2 *
      (κ * Real.sqrt (6 * Real.log (Fintype.card J : ℝ)) /
        (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))) +
      c * (3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
        9 * max (q ^ 2) ((1 - q) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
          ((Fintype.card m : ℝ) ^ 2 * q * (1 - q))) * lamHat

/-- Definitional unfolding of `Papers.arxiv_2305_17429.rtPcrWLassoWeights`. -/
lemma rtPcrWLassoWeights_def {m J : Type*} [Fintype m] [Fintype J]
    (A : Matrix m J ℝ) (y : m → ℝ) (q κ c : ℝ) :
    rtPcrWLassoWeights A y q κ c = fun k ↦
      Real.sqrt (∑ l : m, surrogateNoiseSqMatrix A q l k * y l ^ 2) *
        (κ * Real.sqrt (6 * Real.log (Fintype.card J : ℝ)) /
          (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m)
            (3 * Real.log (Fintype.card J : ℝ))))) +
        c * (3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
          9 * max (q ^ 2) ((1 - q) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
            ((Fintype.card m : ℝ) ^ 2 * q * (1 - q))) *
          rtPcrSignalL1Est y q κ (3 * Real.log (Fintype.card J : ℝ)) := by rfl

/-- Coordinate evaluation of `Papers.arxiv_2305_17429.rtPcrWLassoWeights`. -/
@[simp, grind =]
lemma rtPcrWLassoWeights_apply {m J : Type*} [Fintype m] [Fintype J]
    (A : Matrix m J ℝ) (y : m → ℝ) (q κ c : ℝ) (k : J) :
    rtPcrWLassoWeights A y q κ c k =
      Real.sqrt (∑ l : m, surrogateNoiseSqMatrix A q l k * y l ^ 2) *
        (κ * Real.sqrt (6 * Real.log (Fintype.card J : ℝ)) /
          (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m)
            (3 * Real.log (Fintype.card J : ℝ))))) +
        c * (3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
          9 * max (q ^ 2) ((1 - q) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
            ((Fintype.card m : ℝ) ^ 2 * q * (1 - q))) *
          rtPcrSignalL1Est y q κ (3 * Real.log (Fintype.card J : ℝ)) := by rfl

/-- Nonnegativity of `rtPcrWLassoWeights A y q κ c k` when `0 < q < 1`, `0 ≤ κ`, `0 ≤ c`,
`κ √(2 g(3 log |J|)) < 1`, and `0 ≤ rtPcrSignalL1Est y q κ (3 * Real.log |J|)`. -/
lemma rtPcrWLassoWeights_nonneg {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (A : Matrix m J ℝ) (y : m → ℝ) {q κ c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hκ : 0 ≤ κ)
    (hc : 0 ≤ c)
    (hA3 : κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m)
      (3 * Real.log (Fintype.card J : ℝ))) < 1)
    (hlam : 0 ≤ rtPcrSignalL1Est y q κ (3 * Real.log (Fintype.card J : ℝ))) (k : J) :
    0 ≤ rtPcrWLassoWeights A y q κ c k := by
  rw [rtPcrWLassoWeights_apply]
  have h1 : 1 ≤ (Fintype.card J : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog : 0 ≤ Real.log (Fintype.card J : ℝ) := Real.log_nonneg h1
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have h1φ : 0 < 1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m)
      (3 * Real.log (Fintype.card J : ℝ))) := sub_pos.mpr hA3
  have hMq2 : 0 ≤ max (q ^ 2) ((1 - q) ^ 2) := le_max_of_le_left (sq_nonneg _)
  positivity

/-- Strict positivity of `rtPcrWLassoWeights A y q κ c k` when `2 ≤ |J|`, `1 ≤ |m|`, `0 < q < 1`,
`0 ≤ κ`, `0 < c`, `κ √(2 g(3 log |J|)) < 1`, and
`0 < rtPcrSignalL1Est y q κ (3 * Real.log |J|)`. -/
lemma rtPcrWLassoWeights_pos_of_pos {m J : Type*} [Fintype m] [Fintype J]
    (A : Matrix m J ℝ) (y : m → ℝ) (hm : 1 ≤ Fintype.card m) (hp : 2 ≤ Fintype.card J)
    {q κ c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hA3 : κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m)
      (3 * Real.log (Fintype.card J : ℝ))) < 1)
    (hlam : 0 < rtPcrSignalL1Est y q κ (3 * Real.log (Fintype.card J : ℝ))) (k : J) :
    0 < rtPcrWLassoWeights A y q κ c k := by
  rw [rtPcrWLassoWeights_apply]
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr hm
  have hp1 : (1 : ℝ) < Fintype.card J := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 1 < 2) hp
  have hlog : 0 < Real.log (Fintype.card J : ℝ) := Real.log_pos hp1
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have h1φ : 0 < 1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m)
      (3 * Real.log (Fintype.card J : ℝ))) := sub_pos.mpr hA3
  have hMq2 : 0 ≤ max (q ^ 2) ((1 - q) ^ 2) := le_max_of_le_left (sq_nonneg _)
  have hterm1 : 0 ≤ Real.sqrt (∑ l : m, surrogateNoiseSqMatrix A q l k * y l ^ 2) *
      (κ * Real.sqrt (6 * Real.log (Fintype.card J : ℝ)) /
        (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m)
          (3 * Real.log (Fintype.card J : ℝ))))) :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _)) h1φ.le)
  have hcoef : 0 < 3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
      9 * max (q ^ 2) ((1 - q) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
        ((Fintype.card m : ℝ) ^ 2 * q * (1 - q)) :=
    add_pos_of_pos_of_nonneg (div_pos (mul_pos (by norm_num) hlog) hm_pos) (by positivity)
  exact add_pos_of_nonneg_of_pos hterm1 (mul_pos (mul_pos hc hcoef) hlam)

/-- Coordinatewise joint measurability of `(A, y) ↦ rtPcrWLassoWeights A y q κ c k` on
`Matrix m J ℝ × (m → ℝ)`. -/
theorem measurable_rtPcrWLassoWeights {m J : Type*} [Fintype m] [Fintype J]
    (q κ c : ℝ) (k : J) :
    Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦ rtPcrWLassoWeights p.1 p.2 q κ c k) := by
  have h_eq : (fun p : Matrix m J ℝ × (m → ℝ) ↦ rtPcrWLassoWeights p.1 p.2 q κ c k) =
      fun p ↦ Real.sqrt (∑ l : m, surrogateNoiseSqMatrix p.1 q l k * p.2 l ^ 2) *
        (κ * Real.sqrt (6 * Real.log (Fintype.card J : ℝ)) /
          (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m)
            (3 * Real.log (Fintype.card J : ℝ))))) +
        c * (3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
          9 * max (q ^ 2) ((1 - q) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
            ((Fintype.card m : ℝ) ^ 2 * q * (1 - q))) *
          rtPcrSignalL1Est p.2 q κ (3 * Real.log (Fintype.card J : ℝ)) := by
    ext p; exact rtPcrWLassoWeights_apply p.1 p.2 q κ c k
  rw [h_eq]
  have hR : Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦
      ∑ l : m, surrogateNoiseSqMatrix p.1 q l k * p.2 l ^ 2) := by
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    have hRsq : Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦
        surrogateNoiseSqMatrix p.1 q l k) := by
      simp only [surrogateNoiseSqMatrix_apply]
      exact ((Matrix.measurable_apply (i := l) (j := k)).comp
        ((measurable_surrogateNoiseMatrix q).comp measurable_fst)).pow_const 2
    exact hRsq.mul (((measurable_pi_apply l).comp measurable_snd).pow_const 2)
  have hL : Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦
      rtPcrSignalL1Est p.2 q κ (3 * Real.log (Fintype.card J : ℝ))) :=
    (measurable_rtPcrSignalL1Est q κ (3 * Real.log (Fintype.card J : ℝ))).comp measurable_snd
  exact (hR.sqrt.mul measurable_const).add (measurable_const.mul hL)

/-- Positive scaling homogeneity of `Papers.arxiv_2305_17429.rtPcrWLassoWeights` under
nonnegative rescaling of the observation vector `y`. -/
lemma rtPcrWLassoWeights_smul_of_nonneg {m J : Type*} [Fintype m] [Fintype J]
    {α : ℝ} (hα : 0 ≤ α) (A : Matrix m J ℝ) (y : m → ℝ) (q κ c : ℝ) :
    rtPcrWLassoWeights A (α • y) q κ c = α • rtPcrWLassoWeights A y q κ c := by
  ext k
  simp only [rtPcrWLassoWeights_apply, Pi.smul_apply, smul_eq_mul,
    rtPcrSignalL1Est_smul_of_nonneg hα]
  have hsum : ∑ l : m, surrogateNoiseSqMatrix A q l k * (α * y l) ^ 2 =
      α ^ 2 * ∑ l : m, surrogateNoiseSqMatrix A q l k * y l ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]
  ring

/-- Coordinatewise positive scaling homogeneity of
`Papers.arxiv_2305_17429.rtPcrWLassoWeights` under nonnegative rescaling of `y`. -/
lemma rtPcrWLassoWeights_smul_of_nonneg_apply {m J : Type*} [Fintype m] [Fintype J]
    {α : ℝ} (hα : 0 ≤ α) (A : Matrix m J ℝ) (y : m → ℝ) (q κ c : ℝ) (k : J) :
    rtPcrWLassoWeights A (α • y) q κ c k = α * rtPcrWLassoWeights A y q κ c k := by
  simpa only [Pi.smul_apply, smul_eq_mul] using
    congrFun (rtPcrWLassoWeights_smul_of_nonneg hα A y q κ c) k

end DataDependentWeights

/-! ### 2. Lemma 2.1, Propositions 1 and 2, and Measurability Helpers -/

section Lemma1AndPropositions12

private lemma three_log_gt_one {p : ℕ} (hp : 2 ≤ p) : 1 < 3 * Real.log (p : ℝ) := by
  have hlog2 : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  linarith [Real.log_two_gt_d9]

private lemma two_le_card_of_assumptionA1 {n p : ℕ} {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hp : 2 ≤ p)
    (hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (p : ℝ) ≤ (n : ℝ) * (q : ℝ)) :
    2 ≤ n := by
  have hlog2 : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  have hlog_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) hlog2
  have hq_le : 12 * (q : ℝ) * Real.log (p : ℝ) ≤ (n : ℝ) * (q : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left (q : ℝ) (1 - (q : ℝ))) (by norm_num : (0 : ℝ) ≤ 12))
      hlog_pos.le
    exact hm.trans hA1
  have hn_ge : 12 * Real.log (p : ℝ) ≤ (n : ℝ) := by nlinarith [hq0]
  have hn_gt : (2 : ℝ) < (n : ℝ) := by linarith [Real.log_two_gt_d9]
  exact Nat.le_of_lt (by exact_mod_cast hn_gt : 2 < n)

private lemma assumptions_three_log {n p : ℕ} {q : unitInterval} {qA σ : ℝ} (hq0 : (0 : ℝ) < q)
    (hqA : 0 < qA)
    (hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (p : ℝ) ≤ (n : ℝ) * (q : ℝ)) (hA2 : 2 ≤ p)
    (hA3 : σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
      (surrogateLogThreshold n (3 * Real.log (p : ℝ))) ^ (-(1 / 2 : ℝ))) :
    2 ≤ n ∧ 1 < 3 * Real.log (p : ℝ) ∧
      4 * max (q : ℝ) (1 - (q : ℝ)) * (3 * Real.log (p : ℝ)) ≤ (n : ℝ) * (q : ℝ) ∧
      σ * Real.log (1 + qA) *
        Real.sqrt (2 * surrogateLogThreshold n (3 * Real.log (p : ℝ))) < 1 := by
  have hm2 : 2 ≤ n := two_le_card_of_assumptionA1 hq0 hA2 hA1
  refine ⟨hm2, three_log_gt_one hA2, by linarith,
    (assumptionA3_iff_kappa_mul_sqrt_lt (le_trans (by norm_num) hm2) hA2 hqA σ).mp hA3⟩

private lemma aemeasurable_matrix_of' {Ω m J : Type*} [MeasurableSpace Ω] [Finite m] [Finite J]
    {μ : Measure Ω} {A : m → J → Ω → ℝ} (hA : ∀ i j, AEMeasurable (A i j) μ) :
    AEMeasurable (fun ω ↦ Matrix.of fun i j ↦ A i j ω) μ := by
  classical
  let A' : m → J → Ω → ℝ := fun i j ↦ (hA i j).mk (A i j)
  have hmeas : Measurable (fun ω ↦ Matrix.of fun i j ↦ A' i j ω) :=
    Measurable.of_eval_matrix _ fun i j ↦ (hA i j).measurable_mk
  have hae : (fun ω ↦ Matrix.of fun i j ↦ A' i j ω) =ᵐ[μ] (fun ω ↦ Matrix.of fun i j ↦ A i j ω) :=
    (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hA i j).ae_eq_mk.symm).mono fun ω hω ↦ by
      ext i j; exact hω i j
  exact hmeas.aemeasurable.congr hae

private lemma aemeasurable_abs_t1_coord {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {Aω : Ω → Matrix m J ℝ} {yω : Ω → m → ℝ}
    (hA_ae : AEMeasurable Aω μ) (hy_ae : AEMeasurable yω μ) (xStar : J → ℝ) (q : ℝ) (k : J) :
    AEMeasurable (fun ω ↦
      |((surrogateNoiseMatrix (Aω ω) q)ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k|) μ := by
  refine continuous_abs.measurable.comp_aemeasurable ?_
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.sub_apply]
  refine Finset.aemeasurable_fun_sum (Finset.univ : Finset m) fun l _ ↦ ?_
  have hR : AEMeasurable (fun ω ↦ surrogateNoiseMatrix (Aω ω) q l k) μ :=
    ((Matrix.measurable_apply (i := l) (j := k)).comp
      (measurable_surrogateNoiseMatrix q)).comp_aemeasurable hA_ae
  have hAx : AEMeasurable (fun ω ↦ (Aω ω *ᵥ xStar) l) μ := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.aemeasurable_fun_sum (Finset.univ : Finset J) fun j _ ↦
      (Matrix.measurable_apply.comp_aemeasurable hA_ae).mul_const _
  exact hR.mul (((measurable_pi_apply l).comp_aemeasurable hy_ae).sub hAx)

private lemma aemeasurable_abs_t2_coord {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {Aω : Ω → Matrix m J ℝ} (hA_ae : AEMeasurable Aω μ)
    (xStar : J → ℝ) (q : ℝ) (k : J) :
    AEMeasurable (fun ω ↦ |(Matrix.surrogateBernoulliGramError (Aω ω) q *ᵥ xStar) k|) μ := by
  refine continuous_abs.measurable.comp_aemeasurable ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.aemeasurable_fun_sum (Finset.univ : Finset J) fun j _ ↦
    ((Matrix.measurable_apply.comp (measurable_surrogateBernoulliGramError
      q)).comp_aemeasurable hA_ae).mul_const _

private lemma nullMeasurableSet_t2SupEst {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {Aω : Ω → Matrix m J ℝ} {yω : Ω → m → ℝ}
    (hA_ae : AEMeasurable Aω μ) (hy_ae : AEMeasurable yω μ) (xStar : J → ℝ)
    (q c coef κ θ : ℝ) :
    NullMeasurableSet {ω | ∀ k : J,
      |(Matrix.surrogateBernoulliGramError (Aω ω) q *ᵥ xStar) k| ≤
        c * coef * rtPcrSignalL1Est (yω ω) q κ θ} μ := by
  have hset : {ω | ∀ k : J, |(Matrix.surrogateBernoulliGramError (Aω ω) q *ᵥ xStar) k| ≤
        c * coef * rtPcrSignalL1Est (yω ω) q κ θ} =
      ⋂ k : J, {ω | |(Matrix.surrogateBernoulliGramError (Aω ω) q *ᵥ xStar) k| ≤
        c * coef * rtPcrSignalL1Est (yω ω) q κ θ} := by ext ω; simp
  rw [hset]
  exact NullMeasurableSet.iInter fun k ↦ nullMeasurableSet_le
    (aemeasurable_abs_t2_coord hA_ae xStar q k)
    (aemeasurable_const.mul ((measurable_rtPcrSignalL1Est q κ θ).comp_aemeasurable hy_ae))

private lemma aemeasurable_rBarY2_coord {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} {Aω : Ω → Matrix m J ℝ} {yω : Ω → m → ℝ}
    (hA_ae : AEMeasurable Aω μ) (hy_ae : AEMeasurable yω μ) (q : ℝ) (k : J) :
    AEMeasurable (fun ω ↦
      ∑ l : m, surrogateNoiseSqMatrix (Aω ω) q l k * yω ω l ^ 2) μ := by
  refine Finset.aemeasurable_fun_sum (Finset.univ : Finset m) fun l _ ↦ ?_
  simp only [surrogateNoiseSqMatrix_apply]
  have hR : AEMeasurable (fun ω ↦ surrogateNoiseMatrix (Aω ω) q l k) μ :=
    ((Matrix.measurable_apply (i := l) (j := k)).comp
      (measurable_surrogateNoiseMatrix q)).comp_aemeasurable hA_ae
  exact (hR.pow_const 2).mul (((measurable_pi_apply l).comp_aemeasurable hy_ae).pow_const 2)

private lemma aemeasurable_obs_of_laws {Ω m J : Type*} [MeasurableSpace Ω] [Finite m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} {σ : ℝ}
    (xStar : J → ℝ) (qA : ℝ) (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    AEMeasurable Aω μ ∧
      AEMeasurable (fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)) μ := by
  have hA_ae : AEMeasurable (fun ω ↦ Matrix.of fun i j ↦ A i j ω) μ :=
    aemeasurable_matrix_of' hA_meas
  exact ⟨hA_ae, (measurable_rtPcrLinearizedObs_prod xStar qA).comp_aemeasurable
    (hA_ae.prodMk (aemeasurable_pi_iff.mpr fun i ↦ (hw_law i).aemeasurable))⟩

private lemma nullMeasurableSet_t1CoordEst {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {Aω : Ω → Matrix m J ℝ} {yω : Ω → m → ℝ}
    (hA_ae : AEMeasurable Aω μ) (hy_ae : AEMeasurable yω μ) (xStar : J → ℝ)
    (q cτ : ℝ) :
    NullMeasurableSet {ω | ∀ k : J,
      |((surrogateNoiseMatrix (Aω ω) q)ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
        Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) q l k * yω ω l ^ 2) *
          cτ} μ := by
  have hset : {ω | ∀ k : J,
      |((surrogateNoiseMatrix (Aω ω) q)ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
        Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) q l k * yω ω l ^ 2) * cτ} =
      ⋂ k : J, {ω |
        |((surrogateNoiseMatrix (Aω ω) q)ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
          Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) q l k * yω ω l ^ 2) * cτ} :=
    by ext ω; simp
  rw [hset]
  exact NullMeasurableSet.iInter fun k ↦ nullMeasurableSet_le
    (aemeasurable_abs_t1_coord hA_ae hy_ae xStar q k)
    ((aemeasurable_rBarY2_coord hA_ae hy_ae q k).sqrt.mul aemeasurable_const)

private lemma gramCoef_nonneg {n : ℕ} {q : unitInterval} {θ : ℝ} (hq1 : (q : ℝ) < 1)
    (hθ : 0 ≤ θ) :
    0 ≤ θ / (n : ℝ) + max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
      ((n : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ))) := by
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hMq2 : 0 ≤ max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := le_max_of_le_left (sq_nonneg _)
  positivity

private lemma exp_neg_three_log {p : ℕ} (hp : 2 ≤ p) :
    Real.exp (-(3 * Real.log (p : ℝ))) = 1 / (p : ℝ) ^ 3 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hp
  rw [Real.exp_neg, show (3 : ℝ) * Real.log (p : ℝ) = ((3 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log hp_pos, one_div]

private lemma prop1_failure_bound {p : ℕ} (hp : 2 ≤ p) :
    (3 * (p : ℝ) + 2) * Real.exp (-(3 * Real.log (p : ℝ))) +
        8 * (p : ℝ) ^ 2 * Real.exp (-(3 * Real.log (p : ℝ))) ≤
      10 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  rw [exp_neg_three_log hp]
  have hquad : 3 * (p : ℝ) + 2 ≤ 2 * (p : ℝ) ^ 2 := by nlinarith
  have hdiv : ((3 * (p : ℝ) + 2) * (1 / (p : ℝ) ^ 3) + 8 * (p : ℝ) ^ 2 * (1 / (p : ℝ) ^ 3)) =
      (3 * (p : ℝ) + 2 + 8 * (p : ℝ) ^ 2) / (p : ℝ) ^ 3 := by ring
  rw [hdiv, div_le_div_iff₀ (by positivity) hp_pos]
  nlinarith

/-- Explicit-constant additive restricted eigenvalue tail bound for centered rescaled Bernoulli
surrogate matrices: for `0 < q < 1` and `1 ≤ |m|`, with probability strictly larger than
`1 - 3 * exp (-((q (1 - q)) ^ 2 / 512) * |m|)`, `Matrix.surrogateBernoulliMatrix A q` satisfies
`HasAdditiveRestrictedEigenvalue` with `κ₁ = (144 / (q * (1 - q))) * √(log |J| / |m|)` and
`κ₂ = 1 / 4`. -/
theorem surrogateBernoulliMatrix_additiveREC_lemma1 {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) (hm : 1 ≤ Fintype.card m)
    (hA_indep : iIndepFun (Function.uncurry A) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) :
    1 - 3 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) <
      μ.real {ω | (Matrix.surrogateBernoulliMatrix
        (Matrix.of fun i j ↦ A i j ω) (q : ℝ)).HasAdditiveRestrictedEigenvalue
          (144 / ((q : ℝ) * (1 - (q : ℝ))) *
            Real.sqrt (Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ))) (1 / 4)} :=
  ProbabilityTheory.bernoulli_surrogateMatrix_additiveREC_prob_gt hq0 hq1 hm hA_indep hA_law

/-- Existential additive restricted eigenvalue tail bound for centered rescaled Bernoulli surrogate
matrices: for fixed Bernoulli density `0 < q < 1`, there exist positive constants `c, c', c'' > 0`
such that with probability strictly larger than `1 - c' * exp (-c'' * |m|)`,
`Matrix.surrogateBernoulliMatrix A q` satisfies `HasAdditiveRestrictedEigenvalue` with
`κ₁ = (c / (q * (1 - q))) * √(log |J| / |m|)` and `κ₂ = 1 / 4`. -/
theorem exists_surrogateBernoulliMatrix_additiveREC_lemma1 {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ c'' > (0 : ℝ),
      ∀ {Ω : Type u₁} {m : Type u₂} {J : Type u₃} [MeasurableSpace Ω] [Fintype m] [Fintype J]
        {μ : Measure Ω} {A : m → J → Ω → ℝ}, 1 ≤ Fintype.card m →
        iIndepFun (Function.uncurry A) μ →
        (∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) →
        1 - c' * Real.exp (-c'' * (Fintype.card m : ℝ)) <
          μ.real {ω | (Matrix.surrogateBernoulliMatrix
            (Matrix.of fun i j ↦ A i j ω) (q : ℝ)).HasAdditiveRestrictedEigenvalue
              (c / ((q : ℝ) * (1 - (q : ℝ))) *
                Real.sqrt (Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ))) (1 / 4)} :=
  ProbabilityTheory.exists_bernoulli_surrogateMatrix_additiveREC_constants hq0 hq1

/-- Explicit-constant dual feasibility bound for the uniform surrogate RT-PCR Lasso weight: under
`12 * max q (1 - q) * log |J| ≤ |m| * q`, `2 ≤ |J|`, the logarithmic variance threshold on `σ`,
i.i.d. `Ber(q)` design `A` and independent `N(0, σ^2)` noise `w`, plus `∀ k, 0 ≤ xStar k`,
`0 < q < 1`, `0 < qA`, and `0 ≤ σ`, for every `12 ≤ c` (in particular `c = 126`, already valid
whenever `|m| ≥ 2` as forced by the first two hypotheses), `rtPcrLassoWeight A y q κ c` satisfies
dual subgradient feasibility (`IsDualGradientBound`) for the surrogate system with probability
strictly larger than `1 - 10 / |J|`. -/
theorem rtPcrLassoWeight_dualGradientBound_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] [Nonempty J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    {xStar : J → ℝ} (hxStar : ∀ k : J, 0 ≤ xStar k) {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) {qA σ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ)
    (hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (Fintype.card J : ℝ) ≤
      (Fintype.card m : ℝ) * (q : ℝ))
    (hA2 : 2 ≤ Fintype.card J)
    (hA3 : σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
      (surrogateLogThreshold (Fintype.card m) (3 * Real.log (Fintype.card J : ℝ))) ^ (-(1 / 2 : ℝ)))
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA4 : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    {c : ℝ} (hc : 12 ≤ c) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    1 - 10 / (Fintype.card J : ℝ) <
      μ.real {ω | Optimization.IsDualGradientBound
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
        (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
        (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ c)} := by
  intro Aω yω κ
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let θ : ℝ := 3 * Real.log (Fintype.card J : ℝ)
  obtain ⟨hm2, hθ1, hqθ, hA3'⟩ := assumptions_three_log hq0 hqA hA1 hA2 hA3
  have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  obtain ⟨hA_ae, hy_ae⟩ :=
    aemeasurable_obs_of_laws xStar qA (fun i j ↦ (hA4 i j).aemeasurable) hw_law
  let coef : ℝ := θ / (Fintype.card m : ℝ) +
    max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
      ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))
  let E₁ : Set Ω := {ω | ∀ k : J,
    |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
      κ * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ *
        Real.sqrt (2 * θ * surrogateWeightMax (Aω ω) (q : ℝ))}
  let E₂ : Set Ω := {ω | ∀ k : J,
    |(Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k| ≤
      c * coef * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ}
  have hE1_meas : NullMeasurableSet E₁ μ := by
    have hset : E₁ = ⋂ k : J, {ω |
        |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
          κ * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ *
            Real.sqrt (2 * θ * surrogateWeightMax (Aω ω) (q : ℝ))} := by ext ω; simp [E₁]
    rw [hset]
    refine NullMeasurableSet.iInter fun k ↦ nullMeasurableSet_le ?_ ?_
    · exact aemeasurable_abs_t1_coord hA_ae hy_ae xStar (q : ℝ) k
    · exact (aemeasurable_const.mul ((measurable_rtPcrSignalL1Est (q : ℝ) κ θ).comp_aemeasurable
        hy_ae)).mul (AEMeasurable.sqrt (aemeasurable_const.mul
        ((measurable_surrogateWeightMax (q : ℝ)).comp_aemeasurable hA_ae)))
  have hE2_meas : NullMeasurableSet E₂ μ :=
    nullMeasurableSet_t2SupEst hA_ae hy_ae xStar (q : ℝ) c coef κ θ
  have hE1_tail := rtPcrSurrogate_t1_sup_est_tail hxStar hq0 hq1 hqA hσ hθ0 hqθ hA3'
    h_indep hA4 hw_law
  have hE2_tail := rtPcrSurrogate_t2_sup_est_tail hxStar hq0 hq1 hm2 hqA hσ hθ1 hqθ hA3'
    h_indep hA4 hw_law hc
  have hE1_fail : μ.real E₁ᶜ ≤ (3 * (Fintype.card J : ℝ) + 2) * Real.exp (-θ) := by
    rw [probReal_compl_eq_one_sub₀ hE1_meas]
    linarith
  have hE2_fail : μ.real E₂ᶜ < 8 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) := by
    rw [probReal_compl_eq_one_sub₀ hE2_meas]
    linarith
  have hsub : E₁ ∩ E₂ ⊆ {ω | Optimization.IsDualGradientBound
      (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
      (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
      (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ c)} := by
    rintro ω ⟨h1, h2⟩
    change Optimization.IsDualGradientBound _ _ _ _
    rw [Optimization.isDualGradientBound_iff]
    intro k
    rw [surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse_noisy
      (Aω ω) xStar (yω ω) hq0 hq1 hm2, Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    have hsplit : rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ c =
        κ * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ *
            Real.sqrt (2 * θ * surrogateWeightMax (Aω ω) (q : ℝ)) +
          c * coef * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ := by
      rw [rtPcrLassoWeight_def]
      have h6 : 6 * surrogateWeightMax (Aω ω) (q : ℝ) * Real.log (Fintype.card J : ℝ) =
          2 * θ * surrogateWeightMax (Aω ω) (q : ℝ) := by dsimp [θ]; ring
      have hc1 : 3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
          9 * max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
            ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ))) = coef := by dsimp [θ, coef]; ring
      rw [h6, hc1]
    rw [hsplit]
    exact add_le_add (h1 k) (h2 k)
  have hinter_meas : NullMeasurableSet (E₁ ∩ E₂) μ := hE1_meas.inter hE2_meas
  have hfail_total : μ.real (E₁ ∩ E₂)ᶜ < 10 / (Fintype.card J : ℝ) := by
    have hsum := measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ
    have hle10 := prop1_failure_bound hA2
    rw [Set.compl_inter]
    linarith
  have hinter_gt : 1 - 10 / (Fintype.card J : ℝ) < μ.real (E₁ ∩ E₂) := by
    have h1 := probReal_compl_eq_one_sub₀ hinter_meas
    linarith
  exact hinter_gt.trans_le (measureReal_mono hsub)

/-- Existential dual feasibility bound for the uniform surrogate RT-PCR Lasso weight: there exist
positive constants `c, c'` (with `c = 126`) satisfying `IsDualGradientBound` across all models
obeying `12 * max q (1 - q) * log |J| ≤ |m| * q`, `2 ≤ |J|`, the logarithmic variance threshold on
`σ`, i.i.d. `Ber(q)` design `A`, independent `N(0, σ^2)` noise `w`, `∀ k, 0 ≤ xStar k`,
`0 < q < 1`, `0 < qA`, and `0 ≤ σ` (already valid for all `n ≥ 2` and hence `n ≥ 20`). -/
theorem exists_rtPcrLassoWeight_dualGradientBound_tail :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), c = 126 ∧
      ∀ {Ω : Type u₁} {m : Type u₂} {J : Type u₃} [MeasurableSpace Ω] [Fintype m] [Fintype J]
        [Nonempty J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} {xStar : J → ℝ},
        (∀ k : J, 0 ≤ xStar k) →
        ∀ {q : unitInterval}, (0 : ℝ) < q → (q : ℝ) < 1 →
        ∀ {qA σ : ℝ}, 0 < qA → 0 ≤ σ →
        12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (Fintype.card J : ℝ) ≤
          (Fintype.card m : ℝ) * (q : ℝ) →
        2 ≤ Fintype.card J →
        σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
          (surrogateLogThreshold (Fintype.card m) (3 * Real.log (Fintype.card J : ℝ))) ^
            (-(1 / 2 : ℝ)) →
        iIndepFun (Sum.elim (Function.uncurry A) w) μ →
        (∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) →
        (∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) →
        1 - c' / (Fintype.card J : ℝ) <
          μ.real {ω | Optimization.IsDualGradientBound
            (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) (q : ℝ))
            (surrogateBernoulliResponse
              (rtPcrLinearizedObs (Matrix.of fun i j ↦ A i j ω) xStar qA (fun i ↦ w i ω))
              (q : ℝ))
            xStar
            (fun _ ↦ rtPcrLassoWeight (Matrix.of fun i j ↦ A i j ω)
              (rtPcrLinearizedObs (Matrix.of fun i j ↦ A i j ω) xStar qA (fun i ↦ w i ω))
              (q : ℝ) (σ * Real.log (1 + qA)) c)} :=
  ⟨126, by norm_num, 10, by norm_num, rfl,
    fun {Ω m J} _ _ _ _ {μ A w xStar} hxStar {q} hq0 hq1 {qA σ} hqA hσ hA1 hA2 hA3
      h_indep hA4 hw_law ↦
      rtPcrLassoWeight_dualGradientBound_tail hxStar hq0 hq1 hqA hσ hA1 hA2 hA3
        h_indep hA4 hw_law (by norm_num)⟩

/-- Explicit-constant dual feasibility bound for the coordinatewise surrogate RT-PCR weighted
Lasso weights: under `12 * max q (1 - q) * log |J| ≤ |m| * q`, `2 ≤ |J|`, the logarithmic variance
threshold on `σ`, i.i.d. `Ber(q)` design `A` and independent `N(0, σ^2)` noise `w`, plus
`∀ k, 0 ≤ xStar k`, `0 < q < 1`, `0 < qA`, and `0 ≤ σ`, for every `12 ≤ c` (in particular
`c = 126`), `rtPcrWLassoWeights A y q κ c` satisfies dual subgradient feasibility
(`IsDualGradientBound`) for the surrogate system with probability strictly larger than
`1 - 10 / |J|`. -/
theorem rtPcrWLassoWeights_dualGradientBound_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] [Nonempty J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    {xStar : J → ℝ} (hxStar : ∀ k : J, 0 ≤ xStar k) {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) {qA σ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ)
    (hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (Fintype.card J : ℝ) ≤
      (Fintype.card m : ℝ) * (q : ℝ))
    (hA2 : 2 ≤ Fintype.card J)
    (hA3 : σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
      (surrogateLogThreshold (Fintype.card m) (3 * Real.log (Fintype.card J : ℝ))) ^ (-(1 / 2 : ℝ)))
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA4 : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    {c : ℝ} (hc : 12 ≤ c) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    1 - 10 / (Fintype.card J : ℝ) <
      μ.real {ω | Optimization.IsDualGradientBound
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
        (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
        (rtPcrWLassoWeights (Aω ω) (yω ω) (q : ℝ) κ c)} := by
  intro Aω yω κ
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let θ : ℝ := 3 * Real.log (Fintype.card J : ℝ)
  obtain ⟨hm2, hθ1, hqθ, hA3'⟩ := assumptions_three_log hq0 hqA hA1 hA2 hA3
  have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  have hA_meas : ∀ i j, AEMeasurable (A i j) μ := fun i j ↦ (hA4 i j).aemeasurable
  obtain ⟨hA_ae, hy_ae⟩ := aemeasurable_obs_of_laws xStar qA hA_meas hw_law
  let coef : ℝ := θ / (Fintype.card m : ℝ) +
    max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
      ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))
  let cτ : ℝ := κ * Real.sqrt (2 * θ) /
    (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))
  let E₁ : Set Ω := {ω | ∀ k : J,
    |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
      Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l k * yω ω l ^ 2) * cτ}
  let E₂ : Set Ω := {ω | ∀ k : J,
    |(Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k| ≤
      c * coef * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ}
  have hE1_meas : NullMeasurableSet E₁ μ :=
    nullMeasurableSet_t1CoordEst hA_ae hy_ae xStar (q : ℝ) cτ
  have hE2_meas : NullMeasurableSet E₂ μ :=
    nullMeasurableSet_t2SupEst hA_ae hy_ae xStar (q : ℝ) c coef κ θ
  have hE1_tail := (rtPcrSurrogate_t1_coord_tail (q := q) xStar hqA hσ hθ0.le hA3'
    h_indep hA_meas hw_law).2
  have hE2_tail := rtPcrSurrogate_t2_sup_est_tail hxStar hq0 hq1 hm2 hqA hσ hθ1 hqθ hA3'
    h_indep hA4 hw_law hc
  have hE1_fail : μ.real E₁ᶜ ≤ 3 * (Fintype.card J : ℝ) * Real.exp (-θ) := by
    rw [probReal_compl_eq_one_sub₀ hE1_meas]
    linarith
  have hE2_fail : μ.real E₂ᶜ < 8 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) := by
    rw [probReal_compl_eq_one_sub₀ hE2_meas]
    linarith
  have hsub : E₁ ∩ E₂ ⊆ {ω | Optimization.IsDualGradientBound
      (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
      (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
      (rtPcrWLassoWeights (Aω ω) (yω ω) (q : ℝ) κ c)} := by
    rintro ω ⟨h1, h2⟩
    change Optimization.IsDualGradientBound _ _ _ _
    rw [Optimization.isDualGradientBound_iff]
    intro k
    rw [surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse_noisy
      (Aω ω) xStar (yω ω) hq0 hq1 hm2, Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    have hsplit : rtPcrWLassoWeights (Aω ω) (yω ω) (q : ℝ) κ c k =
        Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l k * yω ω l ^ 2) *
            cτ + c * coef * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ := by
      rw [rtPcrWLassoWeights_apply]
      have h6 : 6 * Real.log (Fintype.card J : ℝ) = 2 * θ := by dsimp [θ]; ring
      have hc1 : 3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
          9 * max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
            ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ))) = coef := by dsimp [θ, coef]; ring
      dsimp only [θ, cτ] at h6 hc1 ⊢
      rw [h6, hc1]
    rw [hsplit]
    exact add_le_add (h1 k) (h2 k)
  have hinter_meas : NullMeasurableSet (E₁ ∩ E₂) μ := hE1_meas.inter hE2_meas
  have hfail_total : μ.real (E₁ ∩ E₂)ᶜ < 10 / (Fintype.card J : ℝ) := by
    have hsum := measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ
    have hle10 := prop1_failure_bound hA2
    have h3le : 3 * (Fintype.card J : ℝ) * Real.exp (-θ) ≤
        (3 * (Fintype.card J : ℝ) + 2) * Real.exp (-θ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [Set.compl_inter]
    linarith
  have hinter_gt : 1 - 10 / (Fintype.card J : ℝ) < μ.real (E₁ ∩ E₂) := by
    have h1 := probReal_compl_eq_one_sub₀ hinter_meas
    linarith
  exact hinter_gt.trans_le (measureReal_mono hsub)

/-- Existential dual feasibility bound for the coordinatewise surrogate RT-PCR weighted Lasso
weights: there exist positive constants `c, c'` (with `c = 126`) satisfying `IsDualGradientBound`
across all models obeying `12 * max q (1 - q) * log |J| ≤ |m| * q`, `2 ≤ |J|`, the logarithmic
variance threshold on `σ`, i.i.d. `Ber(q)` design `A`, independent `N(0, σ^2)` noise `w`,
`∀ k, 0 ≤ xStar k`, `0 < q < 1`, `0 < qA`, and `0 ≤ σ` (already valid for all `n ≥ 2` and hence
`n ≥ 20`). -/
theorem exists_rtPcrWLassoWeights_dualGradientBound_tail :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), c = 126 ∧
      ∀ {Ω : Type u₁} {m : Type u₂} {J : Type u₃} [MeasurableSpace Ω] [Fintype m] [Fintype J]
        [Nonempty J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} {xStar : J → ℝ},
        (∀ k : J, 0 ≤ xStar k) →
        ∀ {q : unitInterval}, (0 : ℝ) < q → (q : ℝ) < 1 →
        ∀ {qA σ : ℝ}, 0 < qA → 0 ≤ σ →
        12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (Fintype.card J : ℝ) ≤
          (Fintype.card m : ℝ) * (q : ℝ) →
        2 ≤ Fintype.card J →
        σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
          (surrogateLogThreshold (Fintype.card m) (3 * Real.log (Fintype.card J : ℝ))) ^
            (-(1 / 2 : ℝ)) →
        iIndepFun (Sum.elim (Function.uncurry A) w) μ →
        (∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) →
        (∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) →
        1 - c' / (Fintype.card J : ℝ) <
          μ.real {ω | Optimization.IsDualGradientBound
            (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) (q : ℝ))
            (surrogateBernoulliResponse
              (rtPcrLinearizedObs (Matrix.of fun i j ↦ A i j ω) xStar qA (fun i ↦ w i ω))
              (q : ℝ))
            xStar
            (rtPcrWLassoWeights (Matrix.of fun i j ↦ A i j ω)
              (rtPcrLinearizedObs (Matrix.of fun i j ↦ A i j ω) xStar qA (fun i ↦ w i ω))
              (q : ℝ) (σ * Real.log (1 + qA)) c)} :=
  ⟨126, by norm_num, 10, by norm_num, rfl,
    fun {Ω m J} _ _ _ _ {μ A w xStar} hxStar {q} hq0 hq1 {qA σ} hqA hσ hA1 hA2 hA3
      h_indep hA4 hw_law ↦
      rtPcrWLassoWeights_dualGradientBound_tail hxStar hq0 hq1 hqA hσ hA1 hA2 hA3
        h_indep hA4 hw_law (by norm_num)⟩

end Lemma1AndPropositions12

end Papers.arxiv_2305_17429

end
