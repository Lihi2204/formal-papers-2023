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
   to Pooled RT-PCR Testing", arXiv:2305.17429v1 (staged May 27, 2023 source),
   https://arxiv.org/abs/2305.17429v1, DOI: https://doi.org/10.1016/j.sigpro.2023.109233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.BernoulliDesign
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# RT-PCR Multiplicative Noise Model, Surrogate Transform, and Estimator Thresholds

Models, deterministic identities, expectation identities, scaling laws, and analytic threshold
properties from Das–Ninan–Bhaskar–Rajwade (`arXiv:2305.17429v1`), *Performance Bounds for LASSO
under Multiplicative LogNormal Noise: Applications to Pooled RT-PCR Testing*:

1. **RT-PCR observation models**: exact multiplicative lognormal observations, linearized
   approximation, lognormal law of `(1 + qA) ^ w`, second-order Taylor error bound, and signal
   scaling homogeneity.
2. **Surrogate transforms and matrix identities**: centered rescaled responses, scaling
   homogeneity, surrogate noise operator `R`, entrywise square `R̄`, weight bound `W`, noisy
   residual decomposition, and $\{0, 1\}$-design quadratic form inequalities.
3. **Exact expectation identities**: $\mathbb{E}[\tilde{A}^\top \tilde{A}] = I_p$ and
   $\mathbb{E}[\tilde{A}^\top (\tilde{y} - \tilde{A} x^*)] = 0$ under the linearized model.
4. **Analytic thresholds and estimator**: threshold `g(θ)`, Bernstein slack `C_{n,θ}`, estimator
   `\hat{\Lambda}_θ`, Bernoulli-inequality bound, Comments 1 & 3 positivity/A3 guarantees, and
   Comment 4 positive scaling homogeneity of `\hat{\Lambda}_θ`.

## Main declarations

* `Papers.arxiv_2305_17429.rtPcrLogNormalObs`,
  `Papers.arxiv_2305_17429.rtPcrLogNormalObs_def`,
  `Papers.arxiv_2305_17429.rtPcrLogNormalObs_apply`,
  `Papers.arxiv_2305_17429.rtPcrLogNormalObs_smul`,
  `Papers.arxiv_2305_17429.rtPcrLinearizedObs`,
  `Papers.arxiv_2305_17429.rtPcrLinearizedObs_def`,
  `Papers.arxiv_2305_17429.rtPcrLinearizedObs_apply`,
  `Papers.arxiv_2305_17429.rtPcrLinearizedObs_smul`,
  `Papers.arxiv_2305_17429.abs_rtPcrLogNormalObs_sub_rtPcrLinearizedObs_le`,
  `Papers.arxiv_2305_17429.hasLaw_one_add_rpow_gaussianReal`.
* `Papers.arxiv_2305_17429.surrogateBernoulliResponse`,
  `Papers.arxiv_2305_17429.surrogateBernoulliResponse_def`,
  `Papers.arxiv_2305_17429.surrogateBernoulliResponse_apply`,
  `Papers.arxiv_2305_17429.surrogateBernoulliResponse_smul`,
  `Papers.arxiv_2305_17429.surrogateNoiseMatrix`,
  `Papers.arxiv_2305_17429.surrogateNoiseMatrix_def`,
  `Papers.arxiv_2305_17429.surrogateNoiseMatrix_apply`,
  `Papers.arxiv_2305_17429.surrogateNoiseSqMatrix`,
  `Papers.arxiv_2305_17429.surrogateNoiseSqMatrix_def`,
  `Papers.arxiv_2305_17429.surrogateNoiseSqMatrix_apply`,
  `Papers.arxiv_2305_17429.surrogateNoiseSqMatrix_nonneg`,
  `Papers.arxiv_2305_17429.surrogateWeightMax`,
  `Papers.arxiv_2305_17429.surrogateWeightMax_def`,
  `Papers.arxiv_2305_17429.le_surrogateWeightMax`,
  `Papers.arxiv_2305_17429.surrogateWeightMax_le`,
  `Papers.arxiv_2305_17429.surrogateWeightMax_nonneg`,
  `Papers.arxiv_2305_17429.surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse_noisy`,
  `Papers.arxiv_2305_17429.sum_mul_mulVec_sq_le_sup'_vecL1Norm_sq`,
  `Papers.arxiv_2305_17429.dotProduct_surrogateNoiseSqMatrix_col_mulVec_sq_le`.
* `Papers.arxiv_2305_17429.integral_surrogateBernoulliMatrix_transpose_mul`,
  `Papers.arxiv_2305_17429.integral_surrogateBernoulliMatrix_transpose_mulVec_sub`.
* `Papers.arxiv_2305_17429.surrogateLogThreshold`,
  `Papers.arxiv_2305_17429.surrogateLogThreshold_def`,
  `Papers.arxiv_2305_17429.surrogateLogThreshold_pos`,
  `Papers.arxiv_2305_17429.exp_neg_surrogateLogThreshold`,
  `Papers.arxiv_2305_17429.bernoulliQuantileSlack`,
  `Papers.arxiv_2305_17429.bernoulliQuantileSlack_def`,
  `Papers.arxiv_2305_17429.bernoulliQuantileSlack_nonneg`,
  `Papers.arxiv_2305_17429.bernoulliQuantileSlack_three_log`,
  `Papers.arxiv_2305_17429.rtPcrSignalL1Est`,
  `Papers.arxiv_2305_17429.rtPcrSignalL1Est_def`,
  `Papers.arxiv_2305_17429.rtPcrSignalL1Est_three_log`,
  `Papers.arxiv_2305_17429.one_sub_one_sub_inv_cube_rpow_gt`,
  `Papers.arxiv_2305_17429.assumptionA3_iff_kappa_mul_sqrt_lt`,
  `Papers.arxiv_2305_17429.assumptionA3_of_sigma_lt`,
  `Papers.arxiv_2305_17429.mul_sub_bernoulliQuantileSlack_pos_of_four_le`,
  `Papers.arxiv_2305_17429.mul_sub_bernoulliQuantileSlack_pos_of_eight_le_log`,
  `Papers.arxiv_2305_17429.rtPcrSignalL1Est_nonneg`,
  `Papers.arxiv_2305_17429.rtPcrSignalL1Est_pos_of_pos`,
  `Papers.arxiv_2305_17429.rtPcrSignalL1Est_smul_of_nonneg`.

## Source correspondence

Corresponds to `main_paper.tex` (Sec. 2) and
`supplemental.tex` (Secs. 1–3):

* `\label{eqn:cs_prob_noise}`, `\label{eqn:noisemodel}`: `rtPcrLogNormalObs`, `rtPcrLinearizedObs`,
  `hasLaw_one_add_rpow_gaussianReal`, `abs_rtPcrLogNormalObs_sub_rtPcrLinearizedObs_le`.
* `\label{eqn:surrogateA}`: `surrogateBernoulliResponse`,
  `integral_surrogateBernoulliMatrix_transpose_mul`,
  `integral_surrogateBernoulliMatrix_transpose_mulVec_sub`.
* `\label{T1T2}`, `\label{vkax2}`:
  `surrogateNoiseMatrix`, `surrogateNoiseSqMatrix`, `surrogateWeightMax`,
  `surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse_noisy`,
  `sum_mul_mulVec_sq_le_sup'_vecL1Norm_sq`, `dotProduct_surrogateNoiseSqMatrix_col_mulVec_sq_le`.
* `\label{prop1}`, Comments 1, 3, & 4:
  `surrogateLogThreshold`, `bernoulliQuantileSlack`, `rtPcrSignalL1Est`,
  `one_sub_one_sub_inv_cube_rpow_gt`, `assumptionA3_of_sigma_lt`,
  `mul_sub_bernoulliQuantileSlack_pos_of_four_le`,
  `mul_sub_bernoulliQuantileSlack_pos_of_eight_le_log`, `assumptionA3_iff_kappa_mul_sqrt_lt`,
  `rtPcrSignalL1Est_nonneg`, `rtPcrSignalL1Est_pos_of_pos`, `rtPcrLogNormalObs_smul`,
  `rtPcrLinearizedObs_smul`, `surrogateBernoulliResponse_smul`, `rtPcrSignalL1Est_smul_of_nonneg`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17429

open MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

/-! ### Part A — RT-PCR Observation Models -/

section ObservationModels

/-- Multiplicative lognormal RT-PCR pooled observation vector
$y_j = (A x^*)_j (1 + q_a)^{w_j}$. -/
def rtPcrLogNormalObs {m J : Type*} [Fintype J] (A : Matrix m J ℝ) (xStar : J → ℝ)
    (qA : ℝ) (w : m → ℝ) : m → ℝ :=
  fun j ↦ (A *ᵥ xStar) j * (1 + qA) ^ (w j)

/-- Definitional unfolding of `Papers.arxiv_2305_17429.rtPcrLogNormalObs`. -/
lemma rtPcrLogNormalObs_def {m J : Type*} [Fintype J] (A : Matrix m J ℝ) (xStar : J → ℝ)
    (qA : ℝ) (w : m → ℝ) :
    rtPcrLogNormalObs A xStar qA w = fun j ↦ (A *ᵥ xStar) j * (1 + qA) ^ (w j) := by rfl

@[simp, grind =]
lemma rtPcrLogNormalObs_apply {m J : Type*} [Fintype J] (A : Matrix m J ℝ) (xStar : J → ℝ)
    (qA : ℝ) (w : m → ℝ) (j : m) :
    rtPcrLogNormalObs A xStar qA w j = (A *ᵥ xStar) j * (1 + qA) ^ (w j) := by rfl

/-- Real scaling homogeneity of `rtPcrLogNormalObs` in the input signal `xStar`. -/
lemma rtPcrLogNormalObs_smul {m J : Type*} [Fintype J] (A : Matrix m J ℝ) (α : ℝ)
    (xStar : J → ℝ) (qA : ℝ) (w : m → ℝ) :
    rtPcrLogNormalObs A (α • xStar) qA w = α • rtPcrLogNormalObs A xStar qA w := by
  ext j
  simp only [rtPcrLogNormalObs_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
  ring

/-- First-order Taylor linearization of the RT-PCR multiplicative observation model:
$y_j = (A x^*)_j + (A x^*)_j \ln(1 + q_a)\, w_j$. -/
def rtPcrLinearizedObs {m J : Type*} [Fintype J] (A : Matrix m J ℝ) (xStar : J → ℝ)
    (qA : ℝ) (w : m → ℝ) : m → ℝ :=
  fun j ↦ (A *ᵥ xStar) j + (A *ᵥ xStar) j * Real.log (1 + qA) * w j

/-- Definitional unfolding of `Papers.arxiv_2305_17429.rtPcrLinearizedObs`. -/
lemma rtPcrLinearizedObs_def {m J : Type*} [Fintype J] (A : Matrix m J ℝ) (xStar : J → ℝ)
    (qA : ℝ) (w : m → ℝ) :
    rtPcrLinearizedObs A xStar qA w =
      fun j ↦ (A *ᵥ xStar) j + (A *ᵥ xStar) j * Real.log (1 + qA) * w j := by rfl

@[simp, grind =]
lemma rtPcrLinearizedObs_apply {m J : Type*} [Fintype J] (A : Matrix m J ℝ) (xStar : J → ℝ)
    (qA : ℝ) (w : m → ℝ) (j : m) :
    rtPcrLinearizedObs A xStar qA w j =
      (A *ᵥ xStar) j + (A *ᵥ xStar) j * Real.log (1 + qA) * w j := by rfl

/-- Real scaling homogeneity of `rtPcrLinearizedObs` in the input signal `xStar`. -/
lemma rtPcrLinearizedObs_smul {m J : Type*} [Fintype J] (A : Matrix m J ℝ) (α : ℝ)
    (xStar : J → ℝ) (qA : ℝ) (w : m → ℝ) :
    rtPcrLinearizedObs A (α • xStar) qA w = α • rtPcrLinearizedObs A xStar qA w := by
  ext j
  simp only [rtPcrLinearizedObs_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
  ring

/-- Second-order bound on the first-order Taylor approximation error between
`rtPcrLogNormalObs` and `rtPcrLinearizedObs` when `-1 < qA` and `|log(1 + qA) * w j| ≤ 1`. -/
theorem abs_rtPcrLogNormalObs_sub_rtPcrLinearizedObs_le {m J : Type*} [Fintype J]
    (A : Matrix m J ℝ) (xStar : J → ℝ) {qA : ℝ} (w : m → ℝ) (hqA : -1 < qA) {j : m}
    (hw : |Real.log (1 + qA) * w j| ≤ 1) :
    |rtPcrLogNormalObs A xStar qA w j - rtPcrLinearizedObs A xStar qA w j| ≤
      |(A *ᵥ xStar) j| * (Real.log (1 + qA) * w j) ^ 2 := by
  simp only [rtPcrLogNormalObs_apply, rtPcrLinearizedObs_apply]
  rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + qA), show (A *ᵥ xStar) j *
      Real.exp (Real.log (1 + qA) * w j) - ((A *ᵥ xStar) j + (A *ᵥ xStar) j *
        Real.log (1 + qA) * w j) = (A *ᵥ xStar) j *
      (Real.exp (Real.log (1 + qA) * w j) - 1 - Real.log (1 + qA) * w j) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hw) (abs_nonneg _)

/-- When `w` is centered Gaussian with variance `σ ^ 2` and `-1 < qA`, the multiplicative noise
factor `(1 + qA) ^ (w ω)` has log-normal law with log-mean `0` and log-variance
`(log (1 + qA) * σ) ^ 2`. -/
theorem hasLaw_one_add_rpow_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℝ} {σ qA : ℝ} (hw : HasLaw w (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    (hqA : -1 < qA) :
    HasLaw (fun ω ↦ (1 + qA) ^ (w ω))
      (TauCeti.Probability.logNormalMeasure 0 ⟨(Real.log (1 + qA) * σ) ^ 2, sq_nonneg _⟩) μ := by
  let v : ℝ≥0 := ⟨(Real.log (1 + qA) * σ) ^ 2, sq_nonneg _⟩
  have hmul : HasLaw (fun ω ↦ Real.log (1 + qA) * w ω) (gaussianReal 0 v) μ := by
    have hcm := gaussianReal_const_mul hw (Real.log (1 + qA))
    have hvar : NNReal.mk (Real.log (1 + qA) ^ 2) (sq_nonneg _) * ⟨σ ^ 2, sq_nonneg σ⟩ = v :=
      Subtype.ext (mul_pow (Real.log (1 + qA)) σ 2).symm
    convert hcm using 1; congr 1
    · exact (mul_zero _).symm
    · exact hvar.symm
  have hexp : HasLaw Real.exp (TauCeti.Probability.logNormalMeasure 0 v) (gaussianReal 0 v) :=
    ⟨Real.measurable_exp.aemeasurable, (TauCeti.Probability.logNormalMeasure_map_exp 0 v).symm⟩
  have hfun : (fun ω ↦ (1 + qA) ^ (w ω)) = (fun ω ↦ Real.exp (Real.log (1 + qA) * w ω)) :=
    funext fun ω ↦ Real.rpow_def_of_pos (by linarith) (w ω)
  exact hfun ▸ hexp.fun_comp hmul

end ObservationModels

/-! ### Part B — Surrogate Transforms and Deterministic Matrix Identities -/

section SurrogateOperators

/-- Centered and rescaled surrogate measurement vector
$\tilde{y}_i = \frac{|m| y_i - \sum_{l \in m} y_l}{(|m| - 1)\sqrt{|m|\, q(1-q)}}$. -/
def surrogateBernoulliResponse {m : Type*} [Fintype m] (y : m → ℝ) (q : ℝ) : m → ℝ :=
  fun i ↦ ((Fintype.card m : ℝ) * y i - ∑ l : m, y l) /
    (((Fintype.card m : ℝ) - 1) * Real.sqrt ((Fintype.card m : ℝ) * q * (1 - q)))

/-- Definitional unfolding of `Papers.arxiv_2305_17429.surrogateBernoulliResponse`. -/
lemma surrogateBernoulliResponse_def {m : Type*} [Fintype m] (y : m → ℝ) (q : ℝ) :
    surrogateBernoulliResponse y q =
      fun i ↦ ((Fintype.card m : ℝ) * y i - ∑ l : m, y l) /
        (((Fintype.card m : ℝ) - 1) * Real.sqrt ((Fintype.card m : ℝ) * q * (1 - q))) := by rfl

@[simp, grind =]
lemma surrogateBernoulliResponse_apply {m : Type*} [Fintype m] (y : m → ℝ) (q : ℝ) (i : m) :
    surrogateBernoulliResponse y q i =
      ((Fintype.card m : ℝ) * y i - ∑ l : m, y l) /
        (((Fintype.card m : ℝ) - 1) * Real.sqrt ((Fintype.card m : ℝ) * q * (1 - q))) := by rfl

/-- Real scaling homogeneity of `surrogateBernoulliResponse` in the observation vector `y`. -/
lemma surrogateBernoulliResponse_smul {m : Type*} [Fintype m] (α : ℝ) (y : m → ℝ) (q : ℝ) :
    surrogateBernoulliResponse (α • y) q = α • surrogateBernoulliResponse y q := by
  ext i
  simp only [surrogateBernoulliResponse_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Surrogate noise linear operator $R \in \mathbb{R}^{m \times J}$ with entries
$R_{l, k} = \frac{|m| A_{l,k} - \sum_{l'} A_{l',k}}{|m|(|m| - 1)q(1 - q)}$, satisfying
$\tilde{A}^\top (\tilde{y} - \tilde{A} x^*) = R^\top (y - A x^*) + M x^*$. -/
def surrogateNoiseMatrix {m J : Type*} [Fintype m] (A : Matrix m J ℝ) (q : ℝ) :
    Matrix m J ℝ :=
  Matrix.of fun l k ↦ ((Fintype.card m : ℝ) * A l k - ∑ l' : m, A l' k) /
    ((Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1) * q * (1 - q))

/-- Definitional unfolding of `Papers.arxiv_2305_17429.surrogateNoiseMatrix`. -/
lemma surrogateNoiseMatrix_def {m J : Type*} [Fintype m] (A : Matrix m J ℝ) (q : ℝ) :
    surrogateNoiseMatrix A q =
      Matrix.of fun l k ↦ ((Fintype.card m : ℝ) * A l k - ∑ l' : m, A l' k) /
        ((Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1) * q * (1 - q)) := by rfl

@[simp, grind =]
lemma surrogateNoiseMatrix_apply {m J : Type*} [Fintype m] (A : Matrix m J ℝ) (q : ℝ)
    (l : m) (k : J) :
    surrogateNoiseMatrix A q l k = ((Fintype.card m : ℝ) * A l k - ∑ l' : m, A l' k) /
      ((Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1) * q * (1 - q)) := by rfl

/-- Entrywise square $\bar{R}_{l, k} = R_{l, k}^2$ of
`Papers.arxiv_2305_17429.surrogateNoiseMatrix`. -/
def surrogateNoiseSqMatrix {m J : Type*} [Fintype m] (A : Matrix m J ℝ) (q : ℝ) :
    Matrix m J ℝ :=
  Matrix.of fun l k ↦ (surrogateNoiseMatrix A q l k) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2305_17429.surrogateNoiseSqMatrix`. -/
lemma surrogateNoiseSqMatrix_def {m J : Type*} [Fintype m] (A : Matrix m J ℝ) (q : ℝ) :
    surrogateNoiseSqMatrix A q = Matrix.of fun l k ↦ (surrogateNoiseMatrix A q l k) ^ 2 := by rfl

@[simp, grind =]
lemma surrogateNoiseSqMatrix_apply {m J : Type*} [Fintype m] (A : Matrix m J ℝ) (q : ℝ)
    (l : m) (k : J) :
    surrogateNoiseSqMatrix A q l k = (surrogateNoiseMatrix A q l k) ^ 2 := by rfl

/-- Every entry of `Papers.arxiv_2305_17429.surrogateNoiseSqMatrix` is nonnegative. -/
lemma surrogateNoiseSqMatrix_nonneg {m J : Type*} [Fintype m] (A : Matrix m J ℝ) (q : ℝ)
    (l : m) (k : J) : 0 ≤ surrogateNoiseSqMatrix A q l k := by
  rw [surrogateNoiseSqMatrix_apply]
  exact sq_nonneg _

/-- Uniform maximum entry $W = \max_{i,j \in J} (\bar{R}^\top A)_{i,j}$ controlling the
$\ell_1$-norm-squared bound on $\bar{R}_k^\top (A x^*)_2$. -/
def surrogateWeightMax {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (A : Matrix m J ℝ) (q : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun ij : J × J ↦ ((surrogateNoiseSqMatrix A q)ᵀ * A) ij.1 ij.2)

/-- Definitional unfolding of `Papers.arxiv_2305_17429.surrogateWeightMax`. -/
lemma surrogateWeightMax_def {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (A : Matrix m J ℝ) (q : ℝ) :
    surrogateWeightMax A q = Finset.univ.sup' Finset.univ_nonempty
      (fun ij : J × J ↦ ((surrogateNoiseSqMatrix A q)ᵀ * A) ij.1 ij.2) := by rfl

/-- Every entry of `((surrogateNoiseSqMatrix A q)ᵀ * A)` is bounded above by
`Papers.arxiv_2305_17429.surrogateWeightMax A q`. -/
lemma le_surrogateWeightMax {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (A : Matrix m J ℝ) (q : ℝ) (i j : J) :
    ((surrogateNoiseSqMatrix A q)ᵀ * A) i j ≤ surrogateWeightMax A q :=
  Finset.le_sup' (fun ij : J × J ↦ ((surrogateNoiseSqMatrix A q)ᵀ * A) ij.1 ij.2)
    (Finset.mem_univ (i, j))

/-- `Papers.arxiv_2305_17429.surrogateWeightMax A q` is bounded above by any uniform entrywise
upper bound on `((surrogateNoiseSqMatrix A q)ᵀ * A)`. -/
lemma surrogateWeightMax_le {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (A : Matrix m J ℝ) (q : ℝ) {B : ℝ}
    (hB : ∀ i j : J, ((surrogateNoiseSqMatrix A q)ᵀ * A) i j ≤ B) :
    surrogateWeightMax A q ≤ B :=
  Finset.sup'_le _ _ fun ij _ ↦ hB ij.1 ij.2

/-- When `A` has nonnegative entries, `Papers.arxiv_2305_17429.surrogateWeightMax A q` is
nonnegative. -/
lemma surrogateWeightMax_nonneg {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    (A : Matrix m J ℝ) (q : ℝ) (hA : ∀ l j, 0 ≤ A l j) :
    0 ≤ surrogateWeightMax A q := by
  let j₀ : J := Classical.arbitrary J
  refine le_trans ?_ (le_surrogateWeightMax A q j₀ j₀)
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (surrogateNoiseSqMatrix_nonneg A q l j₀) (hA l j₀)

/-- Exact noisy decomposition of the surrogate gradient residual: for `2 ≤ |m|` and `0 < q < 1`,
`(Matrix.surrogateBernoulliMatrix A q)ᵀ *ᵥ (surrogateBernoulliResponse y q -`
`Matrix.surrogateBernoulliMatrix A q *ᵥ xStar)` equals
`(surrogateNoiseMatrix A q)ᵀ *ᵥ (y - A *ᵥ xStar) +`
`Matrix.surrogateBernoulliGramError A q *ᵥ xStar`. -/
theorem surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse_noisy
    {m J : Type*} [Fintype m] [Fintype J] (A : Matrix m J ℝ) (xStar : J → ℝ) (y : m → ℝ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hm : 2 ≤ Fintype.card m) :
    (Matrix.surrogateBernoulliMatrix A q)ᵀ *ᵥ
        (surrogateBernoulliResponse y q - Matrix.surrogateBernoulliMatrix A q *ᵥ xStar) =
      (surrogateNoiseMatrix A q)ᵀ *ᵥ (y - A *ᵥ xStar) +
        Matrix.surrogateBernoulliGramError A q *ᵥ xStar := by
  let yStar : m → ℝ := A *ᵥ xStar
  let d : m → ℝ := y - yStar
  let n : ℝ := (Fintype.card m : ℝ)
  have hsplit : surrogateBernoulliResponse y q - Matrix.surrogateBernoulliMatrix A q *ᵥ xStar =
      (surrogateBernoulliResponse y q - surrogateBernoulliResponse yStar q) +
        (surrogateBernoulliResponse yStar q - Matrix.surrogateBernoulliMatrix A q *ᵥ xStar) :=
    (sub_add_sub_cancel _ _ _).symm
  have hresp0 :=
    Matrix.surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse A xStar hq0 hq1 hm
  simp_rw [← surrogateBernoulliResponse_def] at hresp0
  rw [hsplit, Matrix.mulVec_add, hresp0]
  congr 1
  have hn_pos : 0 < n := by
    have : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hm
    linarith
  have hsq : Real.sqrt (n * q * (1 - q)) ^ 2 = n * q * (1 - q) :=
    Real.sq_sqrt (mul_pos (mul_pos hn_pos hq0) (sub_pos.mpr hq1)).le
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.surrogateBernoulliMatrix_apply, surrogateNoiseMatrix_apply, Pi.sub_apply,
    surrogateBernoulliResponse_apply]
  have hLHS : ∑ i : m, ((A i k - q) / Real.sqrt (n * q * (1 - q))) *
        ((n * y i - ∑ l : m, y l) / ((n - 1) * Real.sqrt (n * q * (1 - q))) -
          (n * yStar i - ∑ l : m, yStar l) / ((n - 1) * Real.sqrt (n * q * (1 - q)))) =
      (∑ i : m, (A i k - q) * (n * d i - ∑ l : m, d l)) / (n * (n - 1) * q * (1 - q)) := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.sum_div _ _ _).symm
    have hnum : (n * y i - ∑ l : m, y l) - (n * yStar i - ∑ l : m, yStar l) =
        n * d i - ∑ l : m, d l := by simp only [d, Pi.sub_apply, Finset.sum_sub_distrib]; ring
    rw [← sub_div, hnum, div_mul_div_comm,
      mul_left_comm (Real.sqrt (n * q * (1 - q))) (n - 1), ← sq, hsq]
    congr 1; ring
  have hRHS : ∑ l : m, ((n * A l k - ∑ l' : m, A l' k) / (n * (n - 1) * q * (1 - q))) *
        (y l - ∑ x : J, A l x * xStar x) =
      (∑ l : m, (n * A l k - ∑ l' : m, A l' k) * d l) / (n * (n - 1) * q * (1 - q)) := by
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans (Finset.sum_div _ _ _).symm
    have hdl : y l - ∑ x : J, A l x * xStar x = d l := by
      simp only [d, yStar, Pi.sub_apply, Matrix.mulVec, dotProduct]
    rw [hdl, div_mul_eq_mul_div]
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  congr 1
  have hzero : ∑ i : m, q * (n * d i - ∑ l : m, d l) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    dsimp [n]; ring
  have hsum : ∑ i : m, (A i k - q) * (n * d i - ∑ l : m, d l) =
      ∑ i : m, A i k * (n * d i - ∑ l : m, d l) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hzero, sub_zero]
  rw [hsum]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Auxiliary quadratic bound for $\{0, 1\}$-valued matrices and nonnegative row weights:
$\sum_{l \in m} s_l ((Ax)_l)^2 \le (\max_{j \in J} \sum_{l \in m} s_l A_{l,j}) \|x\|_1^2$. -/
theorem sum_mul_mulVec_sq_le_sup'_vecL1Norm_sq {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    {s : m → ℝ} (hs : ∀ l, 0 ≤ s l) {A : Matrix m J ℝ} (hA : ∀ l j, A l j = 0 ∨ A l j = 1)
    (x : J → ℝ) :
    ∑ l : m, s l * (A *ᵥ x) l ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : J ↦ ∑ l : m, s l * A l j) *
        Matrix.vecL1Norm x ^ 2 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : J ↦ ∑ l : m, s l * A l j)
  have hAnn : ∀ l j, 0 ≤ A l j := fun l j ↦ by rcases hA l j with h | h <;> simp [h]
  have hAprod : ∀ l u v, A l u * A l v ≤ A l u := fun l u v ↦ by
    rcases hA l u with hu | hu <;> rcases hA l v with hv | hv <;> simp [hu, hv]
  have hrow_le : ∀ l : m, (A *ᵥ x) l ^ 2 ≤
      ∑ u : J, ∑ v : J, (A l u * A l v) * (|x u| * |x v|) := fun l ↦ by
    have habs : |(A *ᵥ x) l| ≤ ∑ j : J, A l j * |x j| := by
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hAnn l j)]
    calc (A *ᵥ x) l ^ 2 = |(A *ᵥ x) l| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j : J, A l j * |x j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ∑ u : J, ∑ v : J, (A l u * A l v) * (|x u| * |x v|) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  calc ∑ l : m, s l * (A *ᵥ x) l ^ 2
      ≤ ∑ l : m, s l * ∑ u : J, ∑ v : J, (A l u * A l v) * (|x u| * |x v|) :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hrow_le l) (hs l)
    _ = ∑ u : J, ∑ v : J, (∑ l : m, s l * (A l u * A l v)) * (|x u| * |x v|) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ ≤ ∑ u : J, ∑ v : J, M * (|x u| * |x v|) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left (hAprod l u v) (hs l)).trans
            (Finset.le_sup' (fun j : J ↦ ∑ l : m, s l * A l j) (Finset.mem_univ u)))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = M * Matrix.vecL1Norm x ^ 2 := by
        simp_rw [← Finset.mul_sum]
        rw [Matrix.vecL1Norm_def, sq, Finset.sum_mul, Finset.mul_sum]

/-- Uniform columnwise bound on $\bar{R}_k^\top (A x)_2$ for a $\{0, 1\}$-valued matrix $A$:
$\sum_{l \in m} \bar{R}_{l, k} ((Ax)_l)^2 \le W \|x\|_1^2$. -/
theorem dotProduct_surrogateNoiseSqMatrix_col_mulVec_sq_le {m J : Type*} [Fintype m] [Fintype J]
    [Nonempty J] {A : Matrix m J ℝ} (hA : ∀ l j, A l j = 0 ∨ A l j = 1) (q : ℝ)
    (x : J → ℝ) (k : J) :
    ∑ l : m, surrogateNoiseSqMatrix A q l k * (A *ᵥ x) l ^ 2 ≤
      surrogateWeightMax A q * Matrix.vecL1Norm x ^ 2 := by
  refine (sum_mul_mulVec_sq_le_sup'_vecL1Norm_sq
    (fun l ↦ surrogateNoiseSqMatrix_nonneg A q l k) hA x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using le_surrogateWeightMax A q k j

end SurrogateOperators

/-! ### Part C — Exact Expectation Identities -/

section SurrogateExpectations

private lemma integrable_centered_bernoulli_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {q : unitInterval} (hX : HasLaw X Ber((1 : ℝ), 0, q) μ)
    (hY : HasLaw Y Ber((1 : ℝ), 0, q) μ) :
    Integrable (fun ω ↦ (X ω - (q : ℝ)) * (Y ω - (q : ℝ))) μ := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hm : AEStronglyMeasurable (fun ω ↦ (X ω - (q : ℝ)) * (Y ω - (q : ℝ))) μ :=
    ((hX.aemeasurable.sub measurable_const.aemeasurable).mul
      (hY.aemeasurable.sub measurable_const.aemeasurable)).aestronglyMeasurable
  refine Integrable.of_bound hm 1 ?_
  filter_upwards [(centered_bernoulli_properties hX).2.2,
    (centered_bernoulli_properties hY).2.2] with ω h1 h2
  have hmax_le : max (q : ℝ) (1 - (q : ℝ)) ≤ 1 := max_le q.2.2 (sub_le_self 1 q.2.1)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (h1.trans hmax_le) (h2.trans hmax_le) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

private lemma integral_surrogateBernoulliGramError_eq_zero {Ω m J : Type*} [MeasurableSpace Ω]
    [Fintype m] {μ : Measure Ω} {A : m → J → Ω → ℝ} {q : unitInterval}
    (hA_indep : iIndepFun (Function.uncurry A) μ)
    (hA_law : ∀ i l, HasLaw (A i l) Ber((1 : ℝ), 0, q) μ) (k j : J) :
    Integrable (fun ω ↦ Matrix.surrogateBernoulliGramError
        (Matrix.of fun i l ↦ A i l ω) (q : ℝ) k j) μ ∧
      ∫ ω, Matrix.surrogateBernoulliGramError
          (Matrix.of fun i l ↦ A i l ω) (q : ℝ) k j ∂μ = 0 := by
  classical
  have : IsProbabilityMeasure μ := hA_indep.isProbabilityMeasure
  let n : ℝ := (Fintype.card m : ℝ)
  let d : ℝ := n * (n - 1) * (q : ℝ) * (1 - (q : ℝ))
  have hexpand : ∀ ω : Ω,
      Matrix.surrogateBernoulliGramError (Matrix.of fun i l ↦ A i l ω) (q : ℝ) k j =
        (-d⁻¹) * ∑ i : m, ∑ l ∈ Finset.univ.erase i,
          (A i k ω - (q : ℝ)) * (A l j ω - (q : ℝ)) := fun ω ↦ by
    rw [Matrix.surrogateBernoulliGramError_apply]; simp only [Matrix.of_apply]
    have hnum : (∑ i : m, (A i k ω - (q : ℝ))) * (∑ l : m, (A l j ω - (q : ℝ))) -
        ∑ i : m, (A i k ω - (q : ℝ)) * (A i j ω - (q : ℝ)) =
        ∑ i : m, ∑ l ∈ Finset.univ.erase i, (A i k ω - (q : ℝ)) * (A l j ω - (q : ℝ)) := by
      rw [Finset.sum_mul]
      have hrow : ∀ i : m, (A i k ω - (q : ℝ)) * ∑ l : m, (A l j ω - (q : ℝ)) =
          (A i k ω - (q : ℝ)) * (A i j ω - (q : ℝ)) +
            ∑ l ∈ Finset.univ.erase i, (A i k ω - (q : ℝ)) * (A l j ω - (q : ℝ)) := fun i ↦ by
        rw [Finset.mul_sum]; exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      simp_rw [hrow, Finset.sum_add_distrib]; ring
    rw [hnum, show n * (n - 1) * (q : ℝ) * (1 - (q : ℝ)) = d from rfl, div_eq_mul_inv]; ring
  have hterm_int : ∀ i : m, ∀ l ∈ Finset.univ.erase i,
      Integrable (fun ω ↦ (A i k ω - (q : ℝ)) * (A l j ω - (q : ℝ))) μ := fun i l _ ↦
    integrable_centered_bernoulli_mul (hA_law i k) (hA_law l j)
  have hterm_zero : ∀ i : m, ∀ l ∈ Finset.univ.erase i,
      ∫ ω, (A i k ω - (q : ℝ)) * (A l j ω - (q : ℝ)) ∂μ = 0 := fun i l hl ↦ by
    have hind : (fun ω ↦ A i k ω - (q : ℝ)) ⟂ᵢ[μ] (fun ω ↦ A l j ω - (q : ℝ)) :=
      (hA_indep.indepFun (i := (i, k)) (j := (l, j)) fun h ↦
        (Finset.ne_of_mem_erase hl) (Prod.mk.inj h).1.symm).comp
        (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
    rw [hind.integral_fun_mul_eq_mul_integral
        ((hA_law i k).aemeasurable.sub measurable_const.aemeasurable).aestronglyMeasurable
        ((hA_law l j).aemeasurable.sub measurable_const.aemeasurable).aestronglyMeasurable,
      (centered_bernoulli_properties (hA_law i k)).1, zero_mul]
  have hint_sum : Integrable (fun ω ↦ ∑ i : m, ∑ l ∈ Finset.univ.erase i,
      (A i k ω - (q : ℝ)) * (A l j ω - (q : ℝ))) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l hl ↦ hterm_int i l hl
  refine ⟨(funext hexpand) ▸ hint_sum.const_mul (-d⁻¹), ?_⟩
  simp_rw [hexpand, integral_const_mul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l hl ↦ hterm_int i l hl]
  have hzero_sum : ∑ i : m, ∫ ω, ∑ l ∈ Finset.univ.erase i,
      (A i k ω - (q : ℝ)) * (A l j ω - (q : ℝ)) ∂μ = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_finsetSum _ fun l hl ↦ hterm_int i l hl]
    exact Finset.sum_eq_zero fun l hl ↦ hterm_zero i l hl
  rw [hzero_sum, mul_zero]

private lemma integral_surrogateNoiseMatrix_mulVec_linearized_eq_zero {Ω m J : Type*}
    [MeasurableSpace Ω] [Fintype m] [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ}
    {w : m → Ω → ℝ} {xStar : J → ℝ} {q : unitInterval} {qA σ : ℝ}
    (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1) (hm : 2 ≤ Fintype.card m)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) (k : J) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    Integrable (fun ω ↦ ((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ
        (yω ω - Aω ω *ᵥ xStar)) k) μ ∧
      ∫ ω, ((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ
          (yω ω - Aω ω *ᵥ xStar)) k ∂μ = 0 := by
  classical
  intro Aω yω
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let F : m → Ω → ℝ := fun l ω ↦
    surrogateNoiseMatrix (Aω ω) (q : ℝ) l k * ((Aω ω *ᵥ xStar) l * Real.log (1 + qA))
  let φ : (m × J) ⊕ m → Ω → ℝ := Sum.elim (Function.uncurry A) w
  have hφ_meas : ∀ idx : (m × J) ⊕ m, AEMeasurable (φ idx) μ := fun idx ↦ by
    rcases idx with ⟨i, j⟩ | i
    · exact (hA_law i j).aemeasurable
    · exact (hw_law i).aemeasurable
  let S : Finset ((m × J) ⊕ m) := (Finset.univ : Finset (m × J)).image Sum.inl
  let n : ℝ := (Fintype.card m : ℝ)
  let den : ℝ := n * (n - 1) * (q : ℝ) * (1 - (q : ℝ))
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hm
  have hn1_pos : 0 < n - 1 := by linarith [show (2 : ℝ) ≤ n by dsimp [n]; exact_mod_cast hm]
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hden_pos : 0 < den := by dsimp [den]; positivity
  let G : m → (S → ℝ) → ℝ := fun l g ↦
    ((n * g ⟨Sum.inl (l, k), Finset.mem_image.mpr ⟨(l, k), Finset.mem_univ _, rfl⟩⟩ -
      ∑ l' : m, g ⟨Sum.inl (l', k), Finset.mem_image.mpr ⟨(l', k), Finset.mem_univ _, rfl⟩⟩) /
        den) *
      ((∑ j : J, g ⟨Sum.inl (l, j), Finset.mem_image.mpr ⟨(l, j), Finset.mem_univ _, rfl⟩⟩ *
        xStar j) * Real.log (1 + qA))
  have hG_meas : ∀ l : m, Measurable (G l) := fun l ↦ by
    refine Measurable.mul (Measurable.div_const ?_ den) (Measurable.mul
      (Finset.measurable_sum Finset.univ fun _ _ ↦ (measurable_pi_apply _).mul measurable_const)
      measurable_const)
    exact (measurable_const.mul (measurable_pi_apply _)).sub
      (Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_pi_apply _)
  have hF_eq : ∀ l ω, F l ω = G l (fun p : S ↦ φ p.1 ω) := fun l ω ↦ by
    simp only [F, G, φ, surrogateNoiseMatrix_apply, Matrix.mulVec, dotProduct,
      Aω, Matrix.of_apply, Sum.elim_inl, Function.uncurry_apply_pair]; rfl
  have hF_indep : ∀ l : m, (F l) ⟂ᵢ[μ] (w l) := fun l ↦ by
    have hST : Disjoint S {Sum.inr l} := Finset.disjoint_singleton_right.mpr fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨p, _, hp⟩; exact Sum.inl_ne_inr hp
    have hind_set := (h_indep.indepFun_finset₀ S {Sum.inr l} hST hφ_meas).comp
      (hG_meas l) (measurable_pi_apply ⟨Sum.inr l, Finset.mem_singleton_self _⟩)
    change (fun ω ↦ G l fun p : S ↦ φ p.1 ω) ⟂ᵢ[μ] (w l) at hind_set
    exact (funext fun ω ↦ (hF_eq l ω).symm) ▸ hind_set
  have hF_meas : ∀ l : m, AEStronglyMeasurable (F l) μ := fun l ↦ by
    rw [show F l = fun ω ↦ G l (fun p : S ↦ φ p.1 ω) from funext (hF_eq l)]
    exact ((hG_meas l).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun p ↦ hφ_meas p.1)).aestronglyMeasurable
  have hae_A01 : ∀ᵐ ω ∂μ, ∀ i j, A i j ω = 0 ∨ A i j ω = 1 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hA_law i j)
  have hterm_int : ∀ l : m, Integrable (fun ω ↦ F l ω * w l ω) μ := fun l ↦ by
    let C : ℝ := ((2 * n) / den) * (Matrix.vecL1Norm xStar * |Real.log (1 + qA)|)
    have hF_int : Integrable (F l) μ := by
      refine Integrable.of_bound (hF_meas l) C ?_
      filter_upwards [hae_A01] with ω hω
      have hA_abs : ∀ i j, |A i j ω| ≤ 1 := fun i j ↦ by rcases hω i j with h | h <;> simp [h]
      have hR_le : |surrogateNoiseMatrix (Aω ω) (q : ℝ) l k| ≤ (2 * n) / den := by
        rw [surrogateNoiseMatrix_apply, abs_div, abs_of_pos hden_pos]
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        calc |n * Aω ω l k - ∑ l' : m, Aω ω l' k|
            ≤ |n * Aω ω l k| + |∑ l' : m, Aω ω l' k| := abs_sub _ _
          _ ≤ n * 1 + ∑ l' : m, (1 : ℝ) := by
              refine add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun l' _ ↦ hA_abs l' k))
              rw [abs_mul, abs_of_pos hn_pos]
              exact mul_le_mul_of_nonneg_left (hA_abs l k) hn_pos.le
          _ = 2 * n := by simp [n]; ring
      have hAx_le : |(Aω ω *ᵥ xStar) l| ≤ Matrix.vecL1Norm xStar := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecL1Norm_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hA_abs l j)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul hR_le (mul_le_mul_of_nonneg_right hAx_le (abs_nonneg _))
        (by positivity) (by positivity)
    exact (hF_indep l).integrable_mul hF_int
      ((hw_law l).integrable ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl))
  have hterm_zero : ∀ l : m, ∫ ω, F l ω * w l ω ∂μ = 0 := fun l ↦ by
    have hw_mean : ∫ ω, w l ω ∂μ = 0 := (hw_law l).integral_eq.trans integral_id_gaussianReal
    rw [(hF_indep l).integral_fun_mul_eq_mul_integral (hF_meas l)
      (hw_law l).aemeasurable.aestronglyMeasurable, hw_mean, mul_zero]
  have hsum_eq : ∀ ω : Ω,
      ((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k =
        ∑ l : m, F l ω * w l ω := fun ω ↦ by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.transpose_apply, Pi.sub_apply, yω, rtPcrLinearizedObs_apply, F]
    ring
  refine ⟨(funext hsum_eq) ▸ integrable_finsetSum _ fun l _ ↦ hterm_int l, ?_⟩
  rw [integral_congr_ae (ae_of_all _ hsum_eq), integral_finsetSum _ fun l _ ↦ hterm_int l]
  exact Finset.sum_eq_zero fun l _ ↦ hterm_zero l

/-- First moment condition for the centered rescaled Bernoulli surrogate matrix: for `1 ≤ |m|`,
`0 < q < 1`, and i.i.d. `Ber(q)` entries `A i j`, the expected surrogate Gram matrix equals the
identity: $\mathbb{E}[(\tilde{A}^\top \tilde{A})_{k,j}] = \delta_{k,j}$. -/
theorem integral_surrogateBernoulliMatrix_transpose_mul {Ω m J : Type*} [MeasurableSpace Ω]
    [Fintype m] [DecidableEq J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {q : unitInterval}
    (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1) (hm : 1 ≤ Fintype.card m)
    (hA_indep : iIndepFun (Function.uncurry A) μ)
    (hA_law : ∀ i l, HasLaw (A i l) Ber((1 : ℝ), 0, q) μ) (k j : J) :
    ∫ ω, ((Matrix.surrogateBernoulliMatrix (Matrix.of fun i l ↦ A i l ω) (q : ℝ))ᵀ *
        Matrix.surrogateBernoulliMatrix (Matrix.of fun i l ↦ A i l ω) (q : ℝ)) k j ∂μ =
      if k = j then 1 else 0 := by
  have : IsProbabilityMeasure μ := hA_indep.isProbabilityMeasure
  let n : ℝ := (Fintype.card m : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hden_pos : 0 < n * (q : ℝ) * (1 - (q : ℝ)) := mul_pos (mul_pos hn_pos hq0) hq1'
  let s : ℝ := Real.sqrt (n * (q : ℝ) * (1 - (q : ℝ)))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hden_pos
  have hs_sq : s ^ 2 = n * (q : ℝ) * (1 - (q : ℝ)) := Real.sq_sqrt hden_pos.le
  let Z : J → m → Ω → ℝ := fun c i ω ↦ (A i c ω - (q : ℝ)) / s
  have hexpand : ∀ ω : Ω,
      ((Matrix.surrogateBernoulliMatrix (Matrix.of fun i l ↦ A i l ω) (q : ℝ))ᵀ *
        Matrix.surrogateBernoulliMatrix (Matrix.of fun i l ↦ A i l ω) (q : ℝ)) k j =
        ∑ i : m, Z k i ω * Z j i ω := fun ω ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.surrogateBernoulliMatrix_apply,
      Matrix.of_apply, Z]; rfl
  have hZ_meas : ∀ c i, AEStronglyMeasurable (Z c i) μ := fun c i ↦
    (((hA_law i c).aemeasurable.sub measurable_const.aemeasurable).div_const s).aestronglyMeasurable
  have hterm_int : ∀ i : m, Integrable (fun ω ↦ Z k i ω * Z j i ω) μ := fun i ↦ by
    refine Integrable.of_bound ((hZ_meas k i).mul (hZ_meas j i)) ((s⁻¹) ^ 2) ?_
    filter_upwards [(centered_bernoulli_properties (hA_law i k)).2.2,
      (centered_bernoulli_properties (hA_law i j)).2.2] with ω h1 h2
    have hmax_le : max (q : ℝ) (1 - (q : ℝ)) ≤ 1 := max_le q.2.2 (sub_le_self 1 q.2.1)
    have hb : ∀ {c}, |A i c ω - (q : ℝ)| ≤ max (q : ℝ) (1 - (q : ℝ)) → |Z c i ω| ≤ s⁻¹ :=
      fun {c} hc ↦ by
        rw [show Z c i ω = (A i c ω - (q : ℝ)) / s from rfl, abs_div, abs_of_pos hs_pos,
          div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hs_pos.le) (hc.trans hmax_le)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hb h1) (hb h2) (abs_nonneg _) (inv_nonneg.mpr hs_pos.le)
  simp_rw [hexpand]; rw [integral_finsetSum _ fun i _ ↦ hterm_int i]
  by_cases hkj : k = j
  · subst hkj
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hterm_diag : ∀ i : m, ∫ ω, Z k i ω * Z k i ω ∂μ = n⁻¹ := fun i ↦ by
      have hsq_eq : (fun ω ↦ Z k i ω * Z k i ω) =
          fun ω ↦ (s ^ 2)⁻¹ * (A i k ω - (q : ℝ)) ^ 2 := funext fun ω ↦ by simp only [Z]; ring
      rw [hsq_eq, integral_const_mul, (centered_bernoulli_properties (hA_law i k)).2.1, hs_sq]
      field_simp [hn_pos.ne', hq0.ne', hq1'.ne']
    simp_rw [hterm_diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hind : (Z k i) ⟂ᵢ[μ] (Z j i) :=
      (hA_indep.indepFun (i := (i, k)) (j := (i, j)) fun h ↦ hkj (Prod.mk.inj h).2).comp
        ((measurable_id.sub measurable_const).div_const s)
        ((measurable_id.sub measurable_const).div_const s)
    have hZ0 : ∫ ω, Z k i ω ∂μ = 0 := by
      have hdiv : (fun ω ↦ Z k i ω) = fun ω ↦ s⁻¹ * (A i k ω - (q : ℝ)) := funext fun ω ↦ by
        simp only [Z, div_eq_mul_inv, mul_comm]
      rw [hdiv, integral_const_mul, (centered_bernoulli_properties (hA_law i k)).1, mul_zero]
    rw [hind.integral_fun_mul_eq_mul_integral (hZ_meas k i) (hZ_meas j i), hZ0, zero_mul]

/-- Second moment condition for the linearized RT-PCR surrogate residual: for `2 ≤ |m|`,
`0 < q < 1`, mutually independent `Ber(q)` entries `A i j` and centered Gaussian cycle-time
errors `w i`, the linearized surrogate residual has expectation zero:
$\mathbb{E}[(\tilde{A}^\top (\tilde{y} - \tilde{A} x^*))_k] = 0$. -/
theorem integral_surrogateBernoulliMatrix_transpose_mulVec_sub {Ω m J : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    {xStar : J → ℝ} {q : unitInterval} {qA σ : ℝ}
    (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1) (hm : 2 ≤ Fintype.card m)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    ∀ k : J, ∫ ω, ((Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ
        (surrogateBernoulliResponse (yω ω) (q : ℝ) -
          Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ) *ᵥ xStar)) k ∂μ = 0 := by
  classical
  intro Aω yω k
  have hA_indep : iIndepFun (Function.uncurry A) μ :=
    h_indep.precomp (g := Sum.inl) Sum.inl_injective
  obtain ⟨ht1_int, ht1_zero⟩ :=
    integral_surrogateNoiseMatrix_mulVec_linearized_eq_zero hq0 hq1 hm h_indep hA_law hw_law k
  have hM_int : ∀ j : J, Integrable
      (fun ω ↦ Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) k j * xStar j) μ := fun j ↦
    (integral_surrogateBernoulliGramError_eq_zero hA_indep hA_law k j).1.mul_const _
  have ht2_eq : ∀ ω : Ω, (Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k =
      ∑ j : J, Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) k j * xStar j := fun ω ↦ by
    simp [Matrix.mulVec, dotProduct]
  have ht2_int : Integrable
      (fun ω ↦ (Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k) μ := by
    simp_rw [ht2_eq]; exact integrable_finsetSum _ fun j _ ↦ hM_int j
  have ht2_zero :
      ∫ ω, (Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k ∂μ = 0 := by
    simp_rw [ht2_eq]; rw [integral_finsetSum _ fun j _ ↦ hM_int j]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [integral_mul_const,
        (integral_surrogateBernoulliGramError_eq_zero hA_indep hA_law k j).2, zero_mul]
  have hsplit : ∀ ω : Ω,
      ((Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ
          (surrogateBernoulliResponse (yω ω) (q : ℝ) -
            Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ) *ᵥ xStar)) k =
        ((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k +
          (Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) *ᵥ xStar) k := fun ω ↦ by
    rw [surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse_noisy
      (Aω ω) xStar (yω ω) hq0 hq1 hm]; rfl
  simp_rw [hsplit]
  rw [integral_add ht1_int ht2_int, ht1_zero, ht2_zero, add_zero]

end SurrogateExpectations

/-! ### Part D — Analytic Estimators, Thresholds, and Comments 1, 3, & 4 -/

section ThresholdsAndEstimator

/-- Logarithmic tail-inversion threshold
$g(\theta) = \ln\left(\frac{1}{1 - (1 - e^{-\theta})^{1/n}}\right)$ for quadratic-form Gaussian
tail inversion. -/
def surrogateLogThreshold (n : ℕ) (θ : ℝ) : ℝ :=
  Real.log (1 / (1 - (1 - Real.exp (-θ)) ^ (1 / (n : ℝ))))

/-- Definitional unfolding of `Papers.arxiv_2305_17429.surrogateLogThreshold`. -/
lemma surrogateLogThreshold_def (n : ℕ) (θ : ℝ) :
    surrogateLogThreshold n θ =
      Real.log (1 / (1 - (1 - Real.exp (-θ)) ^ (1 / (n : ℝ)))) := by rfl

private lemma one_sub_one_sub_exp_neg_rpow_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    0 < 1 - (1 - Real.exp (-θ)) ^ (1 / (n : ℝ)) ∧
      1 - (1 - Real.exp (-θ)) ^ (1 / (n : ℝ)) < 1 := by
  have hexp0 : 0 < Real.exp (-θ) := Real.exp_pos _
  have hexp1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
  have hbase0 : 0 < 1 - Real.exp (-θ) := sub_pos.mpr hexp1
  have hbase1 : 1 - Real.exp (-θ) < 1 := sub_lt_self 1 hexp0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hpow0 : 0 < (1 - Real.exp (-θ)) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hbase0 _
  have hpow1 : (1 - Real.exp (-θ)) ^ (1 / (n : ℝ)) < 1 :=
    Real.rpow_lt_one hbase0.le hbase1 (one_div_pos.mpr hn_pos)
  exact ⟨sub_pos.mpr hpow1, sub_lt_self 1 hpow0⟩

/-- Positivity of `surrogateLogThreshold n θ` whenever `1 ≤ n` and `0 < θ`. -/
lemma surrogateLogThreshold_pos {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    0 < surrogateLogThreshold n θ := by
  obtain ⟨h0, h1⟩ := one_sub_one_sub_exp_neg_rpow_mem_Ioo hn hθ
  rw [surrogateLogThreshold_def]
  exact Real.log_pos (one_lt_one_div h0 h1)

/-- Exact inversion formula $\exp(-g(\theta)) = 1 - (1 - e^{-\theta})^{1/n}$ for
`1 ≤ n` and `0 < θ`. -/
lemma exp_neg_surrogateLogThreshold {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    Real.exp (-surrogateLogThreshold n θ) = 1 - (1 - Real.exp (-θ)) ^ (1 / (n : ℝ)) := by
  obtain ⟨h0, _⟩ := one_sub_one_sub_exp_neg_rpow_mem_Ioo hn hθ
  rw [surrogateLogThreshold_def, Real.exp_neg, Real.exp_log (one_div_pos.mpr h0), one_div, inv_inv]

/-- Bernstein quantile slack $C_{n,\theta} = \sqrt{2 n q (1 - q) \theta} +
\max(q, 1 - q)\,\theta / 3$ controlling the Bernoulli column-sum lower bound. -/
def bernoulliQuantileSlack (n : ℕ) (q θ : ℝ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) * q * (1 - q) * θ) + max q (1 - q) * θ / 3

/-- Definitional unfolding of `Papers.arxiv_2305_17429.bernoulliQuantileSlack`. -/
lemma bernoulliQuantileSlack_def (n : ℕ) (q θ : ℝ) :
    bernoulliQuantileSlack n q θ =
      Real.sqrt (2 * (n : ℝ) * q * (1 - q) * θ) + max q (1 - q) * θ / 3 := by rfl

/-- Nonnegativity of `bernoulliQuantileSlack n q θ` whenever `0 ≤ θ`. -/
lemma bernoulliQuantileSlack_nonneg (n : ℕ) (q : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ bernoulliQuantileSlack n q θ := by
  have hm : (0 : ℝ) ≤ max q (1 - q) := by
    linarith [le_max_left q (1 - q), le_max_right q (1 - q)]
  rw [bernoulliQuantileSlack_def]
  exact add_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg hm hθ) (by norm_num))

/-- Specialization of `bernoulliQuantileSlack` at `θ = 3 * Real.log p`. -/
@[simp, grind =]
lemma bernoulliQuantileSlack_three_log (n p : ℕ) (q : ℝ) :
    bernoulliQuantileSlack n q (3 * Real.log p) =
      Real.sqrt (6 * (n : ℝ) * q * (1 - q) * Real.log p) + max q (1 - q) * Real.log p := by
  rw [bernoulliQuantileSlack_def,
    show 2 * (n : ℝ) * q * (1 - q) * (3 * Real.log p) =
      6 * (n : ℝ) * q * (1 - q) * Real.log p by ring,
    show max q (1 - q) * (3 * Real.log p) / 3 = max q (1 - q) * Real.log p by ring]

/-- Data-dependent estimator $\hat{\Lambda}_\theta$ of $\|x^*\|_1$:
$$\hat{\Lambda}_\theta := \frac{1}{n q - C_{n,\theta}} \left(\sum_{i \in m} y_i +
\sqrt{\sum_{i \in m} y_i^2} \frac{\kappa\sqrt{2\theta}}{1 - \kappa\sqrt{2 g(\theta)}}\right).$$ -/
def rtPcrSignalL1Est {m : Type*} [Fintype m] (y : m → ℝ) (q κ θ : ℝ) : ℝ :=
  (∑ i : m, y i + Real.sqrt (∑ i : m, y i ^ 2) *
    (κ * Real.sqrt (2 * θ) / (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)))) /
    ((Fintype.card m : ℝ) * q - bernoulliQuantileSlack (Fintype.card m) q θ)

/-- Definitional unfolding of `Papers.arxiv_2305_17429.rtPcrSignalL1Est`. -/
lemma rtPcrSignalL1Est_def {m : Type*} [Fintype m] (y : m → ℝ) (q κ θ : ℝ) :
    rtPcrSignalL1Est y q κ θ =
      (∑ i : m, y i + Real.sqrt (∑ i : m, y i ^ 2) *
        (κ * Real.sqrt (2 * θ) /
          (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)))) /
        ((Fintype.card m : ℝ) * q - bernoulliQuantileSlack (Fintype.card m) q θ) := by rfl

/-- Specialization of `rtPcrSignalL1Est` at `θ = 3 * Real.log p` for the data-dependent
Lasso regularization weights. -/
lemma rtPcrSignalL1Est_three_log {m : Type*} [Fintype m] (y : m → ℝ) (q κ : ℝ) (p : ℕ) :
    rtPcrSignalL1Est y q κ (3 * Real.log p) =
      (∑ i : m, y i + Real.sqrt (∑ i : m, y i ^ 2) *
        (κ * Real.sqrt (6 * Real.log p) /
          (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) (3 * Real.log p))))) /
        ((Fintype.card m : ℝ) * q -
          Real.sqrt (6 * (Fintype.card m : ℝ) * q * (1 - q) * Real.log p) -
          max q (1 - q) * Real.log p) := by
  rw [rtPcrSignalL1Est_def, bernoulliQuantileSlack_three_log, sub_add_eq_sub_sub,
    show 2 * (3 * Real.log (p : ℝ)) = 6 * Real.log (p : ℝ) by ring]

/-- Strict Bernoulli-inequality comparison for the tail-inversion threshold: for `2 ≤ n ≤ p`,
$\frac{1}{n p^3} < 1 - \left(1 - \frac{1}{p^3}\right)^{1/n}$ and
$g(3 \ln p) < \ln(n p^3)$. -/
theorem one_sub_one_sub_inv_cube_rpow_gt {n p : ℕ} (hn : 2 ≤ n) (hnp : n ≤ p) :
    1 / ((n : ℝ) * (p : ℝ) ^ 3) < 1 - (1 - 1 / (p : ℝ) ^ 3) ^ (1 / (n : ℝ)) ∧
      surrogateLogThreshold n (3 * Real.log p) < Real.log ((n : ℝ) * (p : ℝ) ^ 3) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hn hnp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let s : ℝ := -(1 / (p : ℝ) ^ 3)
  have hs1 : -1 ≤ s := by
    dsimp [s]; rw [neg_le_neg_iff, div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
  have hbern := rpow_one_add_lt_one_add_mul_self hs1
    (neg_ne_zero.mpr (one_div_ne_zero (by positivity))) (one_div_pos.mpr hn_pos)
    ((div_lt_one hn_pos).mpr (by linarith))
  have h1s : 1 + s = 1 - 1 / (p : ℝ) ^ 3 := by dsimp [s]; ring
  have h1es : 1 + (1 / (n : ℝ)) * s = 1 - 1 / ((n : ℝ) * (p : ℝ) ^ 3) := by
    dsimp [s]; field_simp [hn_pos.ne', hp_pos.ne']; ring
  rw [h1s, h1es] at hbern
  have hgt : 1 / ((n : ℝ) * (p : ℝ) ^ 3) < 1 - (1 - 1 / (p : ℝ) ^ 3) ^ (1 / (n : ℝ)) := by linarith
  have hexp : Real.exp (-(3 * Real.log (p : ℝ))) = 1 / (p : ℝ) ^ 3 := by
    rw [Real.exp_neg, show (3 : ℝ) * Real.log (p : ℝ) = ((3 : ℕ) : ℝ) * Real.log (p : ℝ) by
        norm_num, Real.exp_nat_mul, Real.exp_log hp_pos, one_div]
  have hden0 : 0 < 1 / ((n : ℝ) * (p : ℝ) ^ 3) := by positivity
  refine ⟨hgt, ?_⟩
  rw [surrogateLogThreshold_def, hexp]
  refine Real.log_lt_log (one_div_pos.mpr (hden0.trans hgt)) ?_
  exact (one_div_lt_one_div_of_lt hden0 hgt).trans_eq (one_div_one_div _)

/-- Equivalence between the explicit standard-deviation upper bound and
$\kappa \sqrt{2 g(3 \ln p)} < 1$, where $\kappa = \sigma \ln(1 + q_a)$. -/
theorem assumptionA3_iff_kappa_mul_sqrt_lt {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) {qA : ℝ}
    (hqA : 0 < qA) (σ : ℝ) :
    σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
        (surrogateLogThreshold n (3 * Real.log p)) ^ (-(1 / 2 : ℝ)) ↔
      σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold n (3 * Real.log p)) < 1 := by
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 1 < 2) hp)
  have hg_pos : 0 < surrogateLogThreshold n (3 * Real.log p) :=
    surrogateLogThreshold_pos hn (by positivity)
  have hlogq : 0 < Real.log (1 + qA) := Real.log_pos (by linarith)
  have hden_pos :
      0 < Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold n (3 * Real.log p)) :=
    mul_pos hlogq (Real.sqrt_pos.mpr (by positivity))
  have hrhs_eq : (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
      (surrogateLogThreshold n (3 * Real.log p)) ^ (-(1 / 2 : ℝ)) =
      1 / (Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold n (3 * Real.log p))) := by
    rw [Real.rpow_neg hg_pos.le, ← Real.sqrt_eq_rpow,
      ← (Real.sqrt_mul (by norm_num) (surrogateLogThreshold n (3 * Real.log p))).symm]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', hlogq.ne',
      (Real.sqrt_pos.mpr hg_pos).ne']
  rw [hrhs_eq, lt_div_iff₀ hden_pos, mul_assoc]

/-- Sufficient noise standard-deviation bound: for `2 ≤ n ≤ p`, `0 < qA ≤ 1`, `0 ≤ σ`, if
$\sigma < \frac{1}{2 \ln 2 \sqrt{2 \ln p}}$, then $\kappa \sqrt{2 g(3 \ln p)} < 1$ and the
corresponding explicit upper bound on $\sigma$ both hold. -/
theorem assumptionA3_of_sigma_lt {n p : ℕ} (hn : 2 ≤ n) (hnp : n ≤ p) {qA σ : ℝ}
    (hqA0 : 0 < qA) (hqA1 : qA ≤ 1) (hσ0 : 0 ≤ σ)
    (hσ : σ < 1 / (2 * Real.log 2 * Real.sqrt (2 * Real.log p))) :
    σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold n (3 * Real.log p)) < 1 ∧
      σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
        (surrogateLogThreshold n (3 * Real.log p)) ^ (-(1 / 2 : ℝ)) := by
  have hp2 : 2 ≤ p := le_trans hn hnp
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq1 : Real.log (1 + qA) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  have hlog_le : Real.log ((n : ℝ) * (p : ℝ) ^ 3) ≤ 4 * Real.log (p : ℝ) := by
    have hnp' : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
    have hnp4 : (n : ℝ) * (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (4 : ℕ) :=
      (mul_le_mul_of_nonneg_right hnp' (by positivity)).trans_eq (by ring)
    exact (Real.log_le_log (by positivity) hnp4).trans_eq (by rw [Real.log_pow]; norm_num)
  have h2g_lt : 2 * surrogateLogThreshold n (3 * Real.log p) < 4 * (2 * Real.log (p : ℝ)) := by
    linarith [(one_sub_one_sub_inv_cube_rpow_gt hn hnp).2]
  have hsqrt_lt : Real.sqrt (2 * surrogateLogThreshold n (3 * Real.log p)) <
      2 * Real.sqrt (2 * Real.log (p : ℝ)) := by
    rw [show 2 * Real.sqrt (2 * Real.log (p : ℝ)) = Real.sqrt (4 * (2 * Real.log (p : ℝ))) by
      rw [show (4 : ℝ) * (2 * Real.log (p : ℝ)) = 2 ^ 2 * (2 * Real.log (p : ℝ)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (mul_nonneg (by norm_num)
      (surrogateLogThreshold_pos (le_trans (by norm_num) hn) (by positivity)).le) h2g_lt
  have hC_pos : 0 < 2 * Real.log 2 * Real.sqrt (2 * Real.log (p : ℝ)) := by positivity
  have hkappa_lt : σ * Real.log (1 + qA) *
      Real.sqrt (2 * surrogateLogThreshold n (3 * Real.log p)) < 1 := by
    calc σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold n (3 * Real.log p))
        ≤ σ * Real.log 2 * (2 * Real.sqrt (2 * Real.log (p : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlogq1 hσ0) hsqrt_lt.le
            (Real.sqrt_nonneg _) (mul_nonneg hσ0 hlog2.le)
      _ = σ * (2 * Real.log 2 * Real.sqrt (2 * Real.log (p : ℝ))) := by ring
      _ < (1 / (2 * Real.log 2 * Real.sqrt (2 * Real.log (p : ℝ)))) *
            (2 * Real.log 2 * Real.sqrt (2 * Real.log (p : ℝ))) := mul_lt_mul_of_pos_right hσ hC_pos
      _ = 1 := one_div_mul_cancel hC_pos.ne'
  refine ⟨hkappa_lt, (assumptionA3_iff_kappa_mul_sqrt_lt
    (le_trans (by norm_num) hn) hp2 hqA0 σ).mpr hkappa_lt⟩

/-- General denominator positivity threshold for $\hat{\Lambda}_\theta$:
if `0 < θ` and `4 * max q (1 - q) * θ ≤ n * q`, then `0 < n * q - bernoulliQuantileSlack n q θ`. -/
theorem mul_sub_bernoulliQuantileSlack_pos_of_four_le (n : ℕ) {q θ : ℝ} (hθ : 0 < θ)
    (hq : 4 * max q (1 - q) * θ ≤ (n : ℝ) * q) :
    0 < (n : ℝ) * q - bernoulliQuantileSlack n q θ := by
  let mQ : ℝ := max q (1 - q)
  have hmQ : (1 / 2 : ℝ) ≤ mQ := by
    dsimp [mQ]; linarith [le_max_left q (1 - q), le_max_right q (1 - q)]
  have ht_pos : 0 < mQ * θ := mul_pos (by linarith) hθ
  have hnq_pos : 0 < (n : ℝ) * q := by have : 4 * mQ * θ ≤ (n : ℝ) * q := hq; linarith
  have hrad_le : 2 * (n : ℝ) * q * (1 - q) * θ ≤ 2 * ((n : ℝ) * q) * (mQ * θ) := by
    rw [show 2 * (n : ℝ) * q * (1 - q) * θ = 2 * ((n : ℝ) * q) * ((1 - q) * θ) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hθ.le)
      (by positivity)
  have hsq_lt : 2 * (n : ℝ) * q * (1 - q) * θ < ((n : ℝ) * q - mQ * θ / 3) ^ 2 := by
    have hgap : ((n : ℝ) * q - mQ * θ / 3) ^ 2 - 2 * ((n : ℝ) * q) * (mQ * θ) =
        ((n : ℝ) * q) * ((n : ℝ) * q - (8 / 3) * (mQ * θ)) + (mQ * θ) ^ 2 / 9 := by ring
    linarith [mul_nonneg hnq_pos.le
        (sub_nonneg.mpr (by linarith : (8 / 3) * (mQ * θ) ≤ (n : ℝ) * q)),
      show (0 : ℝ) < (mQ * θ) ^ 2 / 9 by positivity]
  have hsqrt_lt := (Real.sqrt_lt' (by linarith : 0 < (n : ℝ) * q - mQ * θ / 3)).mpr hsq_lt
  rw [bernoulliQuantileSlack_def]
  change 0 < (n : ℝ) * q - (Real.sqrt (2 * (n : ℝ) * q * (1 - q) * θ) + mQ * θ / 3); linarith

/-- Sharp denominator positivity for the $\ell_1$-norm estimator at `θ = 3 * Real.log p`: if
`2 ≤ p` and `8 * max q (1 - q) * Real.log p ≤ n * q`, then
`0 < n * q - bernoulliQuantileSlack n q (3 * Real.log p)`. -/
theorem mul_sub_bernoulliQuantileSlack_pos_of_eight_le_log (n : ℕ) {p : ℕ} (hp : 2 ≤ p) {q : ℝ}
    (hq : 8 * max q (1 - q) * Real.log p ≤ (n : ℝ) * q) :
    0 < (n : ℝ) * q - bernoulliQuantileSlack n q (3 * Real.log p) := by
  let mQ : ℝ := max q (1 - q)
  have hL : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 1 < 2) hp)
  have hmQ : (1 / 2 : ℝ) ≤ mQ := by
    dsimp [mQ]; linarith [le_max_left q (1 - q), le_max_right q (1 - q)]
  have hML_pos : 0 < mQ * Real.log (p : ℝ) := mul_pos (by linarith) hL
  have hq' : 8 * (mQ * Real.log (p : ℝ)) ≤ (n : ℝ) * q := by simpa only [mul_assoc] using hq
  have hnq_pos : 0 < (n : ℝ) * q := by linarith
  have hrad_le : 6 * (n : ℝ) * q * (1 - q) * Real.log (p : ℝ) ≤
      6 * ((n : ℝ) * q) * (mQ * Real.log (p : ℝ)) := by
    rw [show 6 * (n : ℝ) * q * (1 - q) * Real.log (p : ℝ) =
      6 * ((n : ℝ) * q) * ((1 - q) * Real.log (p : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le)
      (by positivity)
  have hsq_lt : 6 * (n : ℝ) * q * (1 - q) * Real.log (p : ℝ) <
      ((n : ℝ) * q - mQ * Real.log (p : ℝ)) ^ 2 := by
    have hgap : ((n : ℝ) * q - mQ * Real.log (p : ℝ)) ^ 2 -
        6 * ((n : ℝ) * q) * (mQ * Real.log (p : ℝ)) =
        ((n : ℝ) * q) * ((n : ℝ) * q - 8 * (mQ * Real.log (p : ℝ))) +
          (mQ * Real.log (p : ℝ)) ^ 2 := by ring
    linarith [mul_nonneg hnq_pos.le (sub_nonneg.mpr hq'), sq_pos_of_pos hML_pos]
  have hsqrt_lt : Real.sqrt (6 * (n : ℝ) * q * (1 - q) * Real.log (p : ℝ)) <
      (n : ℝ) * q - mQ * Real.log (p : ℝ) :=
    (Real.sqrt_lt' (by linarith)).mpr hsq_lt
  rw [bernoulliQuantileSlack_three_log]
  change 0 < (n : ℝ) * q -
    (Real.sqrt (6 * (n : ℝ) * q * (1 - q) * Real.log (p : ℝ)) + mQ * Real.log (p : ℝ)); linarith

/-- Nonnegativity of `rtPcrSignalL1Est y q κ θ` when `y ≥ 0`, `0 ≤ κ`,
`κ * √(2 g(θ)) < 1`, and the denominator `|m| q - C_{|m|, θ}` is positive. -/
theorem rtPcrSignalL1Est_nonneg {m : Type*} [Fintype m] {y : m → ℝ} (hy : ∀ i, 0 ≤ y i)
    {q κ θ : ℝ} (hκ : 0 ≤ κ)
    (hA3 : κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (hdenom : 0 < (Fintype.card m : ℝ) * q - bernoulliQuantileSlack (Fintype.card m) q θ) :
    0 ≤ rtPcrSignalL1Est y q κ θ := by
  rw [rtPcrSignalL1Est_def]
  have hfrac : 0 ≤ κ * Real.sqrt (2 * θ) /
      (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)) :=
    div_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _)) (sub_pos.mpr hA3).le
  exact div_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ hy i)
    (mul_nonneg (Real.sqrt_nonneg _) hfrac)) hdenom.le

/-- Strict positivity of `rtPcrSignalL1Est y q κ θ` when `y ≥ 0` with at least one positive
coordinate `y i > 0`, `0 ≤ κ`, `κ * √(2 g(θ)) < 1`, and `0 < |m| q - C_{|m|, θ}`. -/
theorem rtPcrSignalL1Est_pos_of_pos {m : Type*} [Fintype m] {y : m → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hy_pos : ∃ i, 0 < y i) {q κ θ : ℝ} (hκ : 0 ≤ κ)
    (hA3 : κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (hdenom : 0 < (Fintype.card m : ℝ) * q - bernoulliQuantileSlack (Fintype.card m) q θ) :
    0 < rtPcrSignalL1Est y q κ θ := by
  rw [rtPcrSignalL1Est_def]
  obtain ⟨i₀, hi₀⟩ := hy_pos
  have hsum : 0 < ∑ i : m, y i := Finset.sum_pos' (fun i _ ↦ hy i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hfrac : 0 ≤ κ * Real.sqrt (2 * θ) /
      (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)) :=
    div_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _)) (sub_pos.mpr hA3).le
  exact div_pos (add_pos_of_pos_of_nonneg hsum (mul_nonneg (Real.sqrt_nonneg _) hfrac)) hdenom

/-- Positive scaling homogeneity of the $\ell_1$-norm estimator $\hat{\Lambda}_\theta$ under
nonnegative rescaling of the observation vector `y`. -/
theorem rtPcrSignalL1Est_smul_of_nonneg {m : Type*} [Fintype m] {α : ℝ} (hα : 0 ≤ α)
    (y : m → ℝ) (q κ θ : ℝ) :
    rtPcrSignalL1Est (α • y) q κ θ = α * rtPcrSignalL1Est y q κ θ := by
  rw [rtPcrSignalL1Est_def, rtPcrSignalL1Est_def]
  have hsum1 : ∑ i : m, (α • y) i = α * ∑ i : m, y i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hsum2 : ∑ i : m, (α • y) i ^ 2 = α ^ 2 * ∑ i : m, y i ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum1, hsum2, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]
  ring

end ThresholdsAndEstimator

end Papers.arxiv_2305_17429

end
