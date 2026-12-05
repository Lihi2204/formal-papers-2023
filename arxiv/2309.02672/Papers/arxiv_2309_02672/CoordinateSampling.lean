module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Jun Wan, Srinivas Devadas,
   "Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with
   Optimal Gaussian Noise and Application to Deep Learning", arXiv:2309.02672 (v1),
   https://arxiv.org/abs/2309.02672v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Coordinate-Wise Poisson Sampling and Privacy Amplification

This module formalizes Section 5.1 (Coordinate-Wise Poisson Sampling) and Appendices E and F of
Hanshen Xiao, Jun Wan, and Srinivas Devadas, *"Geometry of Sensitivity: Twice Sampling and Hybrid
Clipping in Differential Privacy with Optimal Gaussian Noise and Application to Deep Learning"*
(`arXiv:2309.02672v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_02672.poissonSubsetProb` and `Papers.arxiv_2309_02672.coordSubsampleProb`:
  probability distributions of `q`-Poisson subset sampling and `q`-coordinate-wise Poisson sampling.
* `Papers.arxiv_2309_02672.coordSubsampleExpect_eq_inputSubsampleExpect` and
  `Papers.arxiv_2309_02672.coordSubsampleMSE_eq_inputSubsampleMSE`: unbiasedness and equality of
  mean-squared estimation error between coordinate-wise and input-wise Poisson sampling.
* `Papers.arxiv_2309_02672.log_add_second_deriv_nonneg`,
  `Papers.arxiv_2309_02672.convexOn_log_add`, and
  `Papers.arxiv_2309_02672.convexOn_log_sum`: preservation of log-convexity under finite sums.
* `Papers.arxiv_2309_02672.subsampledGaussianMoment`,
  `Papers.arxiv_2309_02672.subsampledGaussianRDP`, and
  `Papers.arxiv_2309_02672.integral_subsampledGaussianPDFReal_eq_moment`: one-dimensional
  subsampled Gaussian Rényi moment, Rényi divergence bound, and Gaussian integral identity.
* `Papers.arxiv_2309_02672.coordSamplingLoss`, `Papers.arxiv_2309_02672.coordSamplingBound`,
  `Papers.arxiv_2309_02672.lpLinfSensitivitySet`, and
  `Papers.arxiv_2309_02672.dominatingSensitivityVec`: coordinate-wise Rényi divergence sum,
  dominating sensitivity vector, and worst-case maximization over the `ℓ_∞ ∩ ℓ_p` sensitivity set.
* `Papers.arxiv_2309_02672.coordSamplingTauBound` and asymptotic analyses as `d₀ → ∞`, in the
  small-`q` regime for `d₀ = 1`, and in the large-`q` regime for `d₀ = 1`.

## Source correspondence

* Algorithm 1 (`\label{alg: coordinate sampling}`, `main4-twiceSP.tex:77-90`) ->
  `coordSubsampleProb`, `coordSubsampleSum`, `coordSubsampleExpect`, `coordSubsampleMSE`
* Proposition 5.1 (`\label{prop: unbiasedness}`, `main4-twiceSP.tex:25-28`) ->
  `coordSubsampleExpect_eq_inputSubsampleExpect`, `coordSubsampleMSE_eq_inputSubsampleMSE`,
  `inputSubsampleMSE_eq_closed_form`, `coordSubsampleMSE_eq_closed_form`
* Lemma E.1 (`\label{lemma: log convex}`, `appen2-ts.tex:14-39`) ->
  `log_add_second_deriv_nonneg`, `convexOn_log_add`, `convexOn_log_sum`
* Equation (`\label{RDP Gaussian}`, `appen2-ts.tex:88-94`) ->
  `subsampledGaussianMoment`, `subsampledGaussianRDP`,
  `integral_subsampledGaussianPDFReal_eq_moment`
* Theorem 5.2 & Remark 5.1 (`\label{thm: privacy coordiante sampling}`,
  `main4-twiceSP.tex:32-52`, `appen2-ts.tex:42-119`) ->
  `dominatingSensitivityVec_mem_lpLinfSensitivitySet`,
  `coordSamplingLoss_dominatingSensitivityVec`, `coordSamplingLoss_le_coordSamplingBound`,
  `coordSamplingLoss_le_dominatingSensitivityVec`,
  `coordSamplingLoss_le_coordSamplingBound_general`
* Theorem 5.3 (`\label{thm: coordinate-wise-sampling improvement}`, `main4-twiceSP.tex:62-66`,
  `appen2-ts.tex:121-187`) ->
  `coordSamplingTauMoment_eq_one_add`, `sum_binomial_falling_two`,
  `tendsto_coordSamplingTauBound_atTop`, `coordSamplingTauBound_one_ge_small_q`,
  `coordSamplingTauBound_one_le_small_q`, `tendsto_coordSamplingTauBound_one_div_sq_zero`,
  `coordSamplingTauBound_one_ge_large_q_log`, `coordSamplingTauBound_one_ge_large_q`
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2309_02672

/-! ### Part 1: Coordinate-Wise vs. Input-Wise Poisson Sampling -/

/-- Probability of selecting a subset `I ⊆ Fin n` under `q`-Poisson sampling, where each index in
`Fin n` is included independently with probability `q`. -/
def poissonSubsetProb {n : ℕ} (q : ℝ) (I : Finset (Fin n)) : ℝ :=
  q ^ I.card * (1 - q) ^ (n - I.card)

theorem poissonSubsetProb_def {n : ℕ} (q : ℝ) (I : Finset (Fin n)) :
    poissonSubsetProb q I = q ^ I.card * (1 - q) ^ (n - I.card) := by rfl

@[simp, grind =]
theorem poissonSubsetProb_empty {n : ℕ} (q : ℝ) :
    poissonSubsetProb q (∅ : Finset (Fin n)) = (1 - q) ^ n := by simp [poissonSubsetProb]

@[simp, grind =]
theorem poissonSubsetProb_univ {n : ℕ} (q : ℝ) :
    poissonSubsetProb q (Finset.univ : Finset (Fin n)) = q ^ n := by simp [poissonSubsetProb]

theorem poissonSubsetProb_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (I : Finset (Fin n)) : 0 ≤ poissonSubsetProb q I := by
  unfold poissonSubsetProb; have : 0 ≤ 1 - q := sub_nonneg.mpr hq1; positivity

/-- The sum of `poissonSubsetProb q I` over all subsets `I : Finset (Fin n)` containing a fixed
subset `S : Finset (Fin n)` equals `q ^ S.card`. -/
theorem sum_poissonSubsetProb_of_subset {n : ℕ} (q : ℝ) (S : Finset (Fin n)) :
    ∑ I : Finset (Fin n) with S ⊆ I, poissonSubsetProb q I = q ^ S.card := by
  classical
  let f : Fin n → ℝ := fun _ ↦ q
  let g : Fin n → ℝ := fun i ↦ if i ∈ S then 0 else 1 - q
  have hprod : ∏ i : Fin n, (f i + g i) = q ^ S.card := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · have hS : ∀ i ∈ S, f i + g i = q := fun i hi ↦ by simp [f, g, hi]
      rw [Finset.prod_congr rfl hS, Finset.prod_const]
    · intro i _ hiS; simp [f, g, hiS]
  have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext I; simp
  have hexpand := Finset.prod_add f g (Finset.univ : Finset (Fin n))
  rw [hprod, hpow] at hexpand; rw [hexpand, Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hcard_sdiff : ((Finset.univ : Finset (Fin n)) \ I).card = n - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
  have hprod_f : ∏ i ∈ I, f i = q ^ I.card := by simp [f]
  rw [hprod_f]; split_ifs with hSI
  · have hgI : ∀ i ∈ (Finset.univ : Finset (Fin n)) \ I, g i = 1 - q := fun i hi ↦ by
      have hiS : i ∉ S := fun h ↦ (Finset.mem_sdiff.mp hi).2 (hSI h); simp [g, hiS]
    rw [Finset.prod_congr rfl hgI, Finset.prod_const, hcard_sdiff, poissonSubsetProb]
  · obtain ⟨i, hiS, hiI⟩ := Finset.not_subset.mp hSI
    rw [Finset.prod_eq_zero (i := i) (by simp [hiI]) (by simp [g, hiS]), mul_zero]

/-- The subset probabilities of `q`-Poisson sampling on `Fin n` sum to `1`. -/
@[simp, grind =]
theorem sum_poissonSubsetProb {n : ℕ} (q : ℝ) :
    ∑ I : Finset (Fin n), poissonSubsetProb q I = 1 := by
  simpa using sum_poissonSubsetProb_of_subset q (∅ : Finset (Fin n))

/-- First-order inclusion moment of `q`-Poisson subset sampling: a given element `i : Fin n` is
included with probability `q`. -/
@[simp]
theorem sum_poissonSubsetProb_mem {n : ℕ} (q : ℝ) (i : Fin n) :
    ∑ I : Finset (Fin n) with i ∈ I, poissonSubsetProb q I = q := by
  simpa [Finset.singleton_subset_iff] using
    sum_poissonSubsetProb_of_subset q ({i} : Finset (Fin n))

/-- Second-order joint inclusion moment of `q`-Poisson subset sampling: any two distinct elements
`i ≠ j` in `Fin n` are jointly included with probability `q ^ 2`. -/
theorem sum_poissonSubsetProb_mem_and_mem {n : ℕ} (q : ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ I : Finset (Fin n) with i ∈ I ∧ j ∈ I, poissonSubsetProb q I = q ^ 2 := by
  classical
  have h := sum_poissonSubsetProb_of_subset q ({i, j} : Finset (Fin n))
  have hsub : ∀ I : Finset (Fin n), ({i, j} : Finset (Fin n)) ⊆ I ↔ i ∈ I ∧ j ∈ I := by
    intro I; rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  simpa [hsub, Finset.card_pair hij] using h

/-- Empirical mean `(1 / n) ∑ᵢ yᵢ` of `n` processed vectors `y : Fin n → Fin d → ℝ`. -/
def empiricalMean {n d : ℕ} (y : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun l ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, y i l

theorem empiricalMean_def {n d : ℕ} (y : Fin n → Fin d → ℝ) :
    empiricalMean y = fun l ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, y i l := by rfl

@[simp, grind =]
theorem empiricalMean_apply {n d : ℕ} (y : Fin n → Fin d → ℝ) (l : Fin d) :
    empiricalMean y l = (n : ℝ)⁻¹ * ∑ i : Fin n, y i l := by rfl

/-- Sum of vectors over an input-level subsampled index set `I : Finset (Fin n)`. -/
def inputSubsampleSum {n d : ℕ} (y : Fin n → Fin d → ℝ) (I : Finset (Fin n)) : Fin d → ℝ :=
  fun l ↦ ∑ i ∈ I, y i l

theorem inputSubsampleSum_def {n d : ℕ} (y : Fin n → Fin d → ℝ) (I : Finset (Fin n)) :
    inputSubsampleSum y I = fun l ↦ ∑ i ∈ I, y i l := by rfl

@[simp, grind =]
theorem inputSubsampleSum_apply {n d : ℕ} (y : Fin n → Fin d → ℝ) (I : Finset (Fin n))
    (l : Fin d) : inputSubsampleSum y I l = ∑ i ∈ I, y i l := by rfl

/-- Expected rescaled estimator `𝔼[o' / (n q)]` under `q`-input-wise Poisson sampling. -/
def inputSubsampleExpect {n d : ℕ} (q : ℝ) (y : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun l ↦ ∑ I : Finset (Fin n), poissonSubsetProb q I * (inputSubsampleSum y I l / ((n : ℝ) * q))

theorem inputSubsampleExpect_def {n d : ℕ} (q : ℝ) (y : Fin n → Fin d → ℝ) :
    inputSubsampleExpect q y = fun l ↦ ∑ I : Finset (Fin n),
      poissonSubsetProb q I * (inputSubsampleSum y I l / ((n : ℝ) * q)) := by rfl

@[simp, grind =]
theorem inputSubsampleExpect_apply {n d : ℕ} (q : ℝ) (y : Fin n → Fin d → ℝ) (l : Fin d) :
    inputSubsampleExpect q y l = ∑ I : Finset (Fin n),
      poissonSubsetProb q I * (inputSubsampleSum y I l / ((n : ℝ) * q)) := by rfl

/-- Mean-squared estimation error `𝔼[‖o' / (n q) - μ‖₂²]` under `q`-input-wise Poisson sampling. -/
def inputSubsampleMSE {n d : ℕ} (q : ℝ) (y : Fin n → Fin d → ℝ) : ℝ :=
  ∑ I : Finset (Fin n), poissonSubsetProb q I *
    ∑ l : Fin d, (inputSubsampleSum y I l / ((n : ℝ) * q) - empiricalMean y l) ^ 2

theorem inputSubsampleMSE_def {n d : ℕ} (q : ℝ) (y : Fin n → Fin d → ℝ) :
    inputSubsampleMSE q y = ∑ I : Finset (Fin n), poissonSubsetProb q I *
      ∑ l : Fin d, (inputSubsampleSum y I l / ((n : ℝ) * q) - empiricalMean y l) ^ 2 := by rfl

/-- Product probability distribution of selecting `d` independent `q`-Poisson index subsets
`ℐ : Fin d → Finset (Fin n)` across coordinates. -/
def coordSubsampleProb {n d : ℕ} (q : ℝ) (ℐ : Fin d → Finset (Fin n)) : ℝ :=
  ∏ l : Fin d, poissonSubsetProb q (ℐ l)

theorem coordSubsampleProb_def {n d : ℕ} (q : ℝ) (ℐ : Fin d → Finset (Fin n)) :
    coordSubsampleProb q ℐ = ∏ l : Fin d, poissonSubsetProb q (ℐ l) := by rfl

@[simp, grind =]
theorem sum_coordSubsampleProb {n d : ℕ} (q : ℝ) :
    ∑ ℐ : Fin d → Finset (Fin n), coordSubsampleProb q ℐ = 1 := by
  classical
  unfold coordSubsampleProb
  have hpi : (Finset.univ : Finset (Fin d → Finset (Fin n))) =
      Fintype.piFinset (fun _ : Fin d ↦ (Finset.univ : Finset (Finset (Fin n)))) := by ext ℐ; simp
  rw [hpi, ← Finset.prod_univ_sum]; simp

/-- Coordinate-wise subsampled sum `(∑_{i ∈ ℐ_l} y_i(l))_{l=1}^d`. -/
def coordSubsampleSum {n d : ℕ} (y : Fin n → Fin d → ℝ) (ℐ : Fin d → Finset (Fin n)) :
    Fin d → ℝ :=
  fun l ↦ ∑ i ∈ ℐ l, y i l

theorem coordSubsampleSum_def {n d : ℕ} (y : Fin n → Fin d → ℝ) (ℐ : Fin d → Finset (Fin n)) :
    coordSubsampleSum y ℐ = fun l ↦ ∑ i ∈ ℐ l, y i l := by rfl

@[simp, grind =]
theorem coordSubsampleSum_apply {n d : ℕ} (y : Fin n → Fin d → ℝ) (ℐ : Fin d → Finset (Fin n))
    (l : Fin d) : coordSubsampleSum y ℐ l = ∑ i ∈ ℐ l, y i l := by rfl

/-- Expected rescaled estimator `𝔼[o / (n q)]` under `q`-coordinate-wise Poisson sampling. -/
def coordSubsampleExpect {n d : ℕ} (q : ℝ) (y : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun l ↦ ∑ ℐ : Fin d → Finset (Fin n),
    coordSubsampleProb q ℐ * (coordSubsampleSum y ℐ l / ((n : ℝ) * q))

theorem coordSubsampleExpect_def {n d : ℕ} (q : ℝ) (y : Fin n → Fin d → ℝ) :
    coordSubsampleExpect q y = fun l ↦ ∑ ℐ : Fin d → Finset (Fin n),
      coordSubsampleProb q ℐ * (coordSubsampleSum y ℐ l / ((n : ℝ) * q)) := by rfl

@[simp, grind =]
theorem coordSubsampleExpect_apply {n d : ℕ} (q : ℝ) (y : Fin n → Fin d → ℝ) (l : Fin d) :
    coordSubsampleExpect q y l = ∑ ℐ : Fin d → Finset (Fin n),
      coordSubsampleProb q ℐ * (coordSubsampleSum y ℐ l / ((n : ℝ) * q)) := by rfl

/-- Mean-squared estimation error `𝔼[‖o / (n q) - μ‖₂²]` under `q`-coordinate-wise Poisson
sampling. -/
def coordSubsampleMSE {n d : ℕ} (q : ℝ) (y : Fin n → Fin d → ℝ) : ℝ :=
  ∑ ℐ : Fin d → Finset (Fin n), coordSubsampleProb q ℐ *
    ∑ l : Fin d, (coordSubsampleSum y ℐ l / ((n : ℝ) * q) - empiricalMean y l) ^ 2

theorem coordSubsampleMSE_def {n d : ℕ} (q : ℝ) (y : Fin n → Fin d → ℝ) :
    coordSubsampleMSE q y = ∑ ℐ : Fin d → Finset (Fin n), coordSubsampleProb q ℐ *
      ∑ l : Fin d, (coordSubsampleSum y ℐ l / ((n : ℝ) * q) - empiricalMean y l) ^ 2 := by rfl

/-- Marginalization identity for coordinate-wise Poisson sampling: the expectation of any function
depending only on coordinate `l`'s sampled subset `ℐ l` under `coordSubsampleProb q` coincides
with its expectation under `poissonSubsetProb q`. -/
theorem sum_coordSubsampleProb_mul_coord {n d : ℕ} (q : ℝ) (l : Fin d)
    (φ : Finset (Fin n) → ℝ) :
    ∑ ℐ : Fin d → Finset (Fin n), coordSubsampleProb q ℐ * φ (ℐ l) =
      ∑ I : Finset (Fin n), poissonSubsetProb q I * φ I := by
  classical
  let F : Fin d → Finset (Fin n) → ℝ :=
    fun k I ↦ if k = l then poissonSubsetProb q I * φ I else poissonSubsetProb q I
  have hterm : ∀ ℐ : Fin d → Finset (Fin n),
      coordSubsampleProb q ℐ * φ (ℐ l) = ∏ k : Fin d, F k (ℐ k) := by
    intro ℐ; unfold coordSubsampleProb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ F k (ℐ k)) (Finset.mem_univ l)]
    have hFl : F l (ℐ l) = poissonSubsetProb q (ℐ l) * φ (ℐ l) := by simp [F]
    have hrest : ∏ k ∈ Finset.univ.erase l, F k (ℐ k) =
        ∏ k ∈ Finset.univ.erase l, poissonSubsetProb q (ℐ k) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [F, (Finset.mem_erase.mp hk).1]
    rw [hFl, hrest]; ring
  simp_rw [hterm]
  have hpi : (Finset.univ : Finset (Fin d → Finset (Fin n))) =
      Fintype.piFinset (fun _ : Fin d ↦ (Finset.univ : Finset (Finset (Fin n)))) := by ext ℐ; simp
  rw [hpi, ← Finset.prod_univ_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  have hrest : ∏ k ∈ Finset.univ.erase l, ∑ I : Finset (Fin n), F k I = 1 :=
    Finset.prod_eq_one fun k hk ↦ by simp [F, (Finset.mem_erase.mp hk).1]
  rw [hrest, mul_one]; simp [F]

/-- First moment of the subsampled sum `∑_{i ∈ I} a_i` under `q`-Poisson subset sampling. -/
theorem sum_poissonSubsetProb_mul_sum {n : ℕ} (q : ℝ) (a : Fin n → ℝ) :
    ∑ I : Finset (Fin n), poissonSubsetProb q I * (∑ i ∈ I, a i) = q * ∑ i : Fin n, a i := by
  classical
  have h1 : ∀ I : Finset (Fin n), poissonSubsetProb q I * (∑ i ∈ I, a i) =
      ∑ i : Fin n, (if i ∈ I then poissonSubsetProb q I * a i else 0) := by
    intro I; rw [Finset.mul_sum, ← Finset.sum_filter]; simp
  simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul, sum_poissonSubsetProb_mem, mul_comm]

/-- Second moment of the subsampled sum `∑_{i ∈ I} a_i` under `q`-Poisson subset sampling. -/
theorem sum_poissonSubsetProb_mul_sum_sq {n : ℕ} (q : ℝ) (a : Fin n → ℝ) :
    ∑ I : Finset (Fin n), poissonSubsetProb q I * (∑ i ∈ I, a i) ^ 2 =
      q * (1 - q) * (∑ i : Fin n, (a i) ^ 2) + q ^ 2 * (∑ i : Fin n, a i) ^ 2 := by
  classical
  have h1 : ∀ I : Finset (Fin n), poissonSubsetProb q I * (∑ i ∈ I, a i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        if i ∈ I ∧ j ∈ I then poissonSubsetProb q I * (a i * a j) else 0 := by
    intro I
    have hsum : ∑ i ∈ I, a i = ∑ i : Fin n, if i ∈ I then a i else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [hsum, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hi, hj]
  simp_rw [h1]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  have hinner : ∀ i j : Fin n,
      (∑ I : Finset (Fin n), if i ∈ I ∧ j ∈ I then poissonSubsetProb q I * (a i * a j) else 0) =
        (if i = j then q * (1 - q) * (a i) ^ 2 else 0) + q ^ 2 * (a i * a j) := by
    intro i j; rw [← Finset.sum_filter, ← Finset.sum_mul]
    by_cases hij : i = j
    · subst hij; simp only [and_self, sum_poissonSubsetProb_mem, ↓reduceIte]; ring
    · simp only [hij, ↓reduceIte, zero_add, sum_poissonSubsetProb_mem_and_mem q hij]
  simp_rw [hinner, Finset.sum_add_distrib]; congr 1
  · simp [Finset.mul_sum]
  · have h2 : (∑ i : Fin n, ∑ j : Fin n, q ^ 2 * (a i * a j)) =
        q ^ 2 * ∑ i : Fin n, ∑ j : Fin n, a i * a j := by simp_rw [← Finset.mul_sum]
    rw [h2, ← Finset.sum_mul_sum]; ring

/-- Input-wise `q`-Poisson sampling is an unbiased estimator of the empirical mean. -/
theorem inputSubsampleExpect_eq_empiricalMean {n d : ℕ} (hn : 0 < n) {q : ℝ} (hq : q ≠ 0)
    (y : Fin n → Fin d → ℝ) : inputSubsampleExpect q y = empiricalMean y := by
  ext l; unfold inputSubsampleExpect inputSubsampleSum empiricalMean
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  rw [sum_poissonSubsetProb_mul_sum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0, hq]

/-- Coordinate-wise and input-wise `q`-Poisson sampling have identical coordinate expectations,
and both equal the empirical mean `μ = (1 / n) ∑ᵢ yᵢ`. -/
theorem coordSubsampleExpect_eq_inputSubsampleExpect {n d : ℕ} (hn : 0 < n) {q : ℝ} (hq : q ≠ 0)
    (y : Fin n → Fin d → ℝ) :
    coordSubsampleExpect q y = inputSubsampleExpect q y ∧
      inputSubsampleExpect q y = empiricalMean y := by
  refine ⟨?_, inputSubsampleExpect_eq_empiricalMean hn hq y⟩
  ext l; unfold coordSubsampleExpect inputSubsampleExpect coordSubsampleSum inputSubsampleSum
  exact sum_coordSubsampleProb_mul_coord q l (fun I ↦ (∑ i ∈ I, y i l) / ((n : ℝ) * q))

/-- Coordinate-wise and input-wise `q`-Poisson sampling have identical mean-squared estimation
error around the empirical mean. -/
theorem coordSubsampleMSE_eq_inputSubsampleMSE {n d : ℕ} (q : ℝ) (y : Fin n → Fin d → ℝ) :
    coordSubsampleMSE q y = inputSubsampleMSE q y := by
  unfold coordSubsampleMSE inputSubsampleMSE coordSubsampleSum inputSubsampleSum
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ sum_coordSubsampleProb_mul_coord q l
    (fun I ↦ ((∑ i ∈ I, y i l) / ((n : ℝ) * q) - empiricalMean y l) ^ 2)

/-- Closed-form evaluation of the mean-squared estimation error under `q`-input-wise Poisson
sampling: `𝔼[‖o' / (n q) - μ‖₂²] = ((1 - q) / (n² q)) ∑ᵢ ∑_l yᵢ(l)²`. -/
theorem inputSubsampleMSE_eq_closed_form {n d : ℕ} (hn : 0 < n) {q : ℝ} (hq : q ≠ 0)
    (y : Fin n → Fin d → ℝ) :
    inputSubsampleMSE q y =
      ((1 - q) / ((n : ℝ) ^ 2 * q)) * ∑ i : Fin n, ∑ l : Fin d, (y i l) ^ 2 := by
  unfold inputSubsampleMSE inputSubsampleSum; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcoord : ∀ l : Fin d,
      (∑ I : Finset (Fin n),
        poissonSubsetProb q I * ((∑ i ∈ I, y i l) / ((n : ℝ) * q) - empiricalMean y l) ^ 2) =
        ((1 - q) / ((n : ℝ) ^ 2 * q)) * ∑ i : Fin n, (y i l) ^ 2 := by
    intro l; set μ := empiricalMean y l; set S := ∑ i : Fin n, y i l
    have hμ : μ = (n : ℝ)⁻¹ * S := rfl
    have hexp : ∀ I : Finset (Fin n),
        poissonSubsetProb q I * ((∑ i ∈ I, y i l) / ((n : ℝ) * q) - μ) ^ 2 =
          ((n : ℝ) * q)⁻¹ ^ 2 * (poissonSubsetProb q I * (∑ i ∈ I, y i l) ^ 2) -
            (2 * μ * ((n : ℝ) * q)⁻¹) * (poissonSubsetProb q I * ∑ i ∈ I, y i l) +
            μ ^ 2 * poissonSubsetProb q I := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_poissonSubsetProb_mul_sum_sq, sum_poissonSubsetProb_mul_sum, sum_poissonSubsetProb]
    change ((n : ℝ) * q)⁻¹ ^ 2 * (q * (1 - q) * (∑ i : Fin n, (y i l) ^ 2) + q ^ 2 * S ^ 2) -
        2 * μ * ((n : ℝ) * q)⁻¹ * (q * S) + μ ^ 2 * 1 =
      (1 - q) / ((n : ℝ) ^ 2 * q) * ∑ i : Fin n, (y i l) ^ 2
    rw [hμ]; field_simp [hn0, hq]; ring
  simp_rw [hcoord, ← Finset.mul_sum]; rw [Finset.sum_comm]

/-- Closed-form evaluation of the mean-squared estimation error under `q`-coordinate-wise Poisson
sampling: `𝔼[‖o / (n q) - μ‖₂²] = ((1 - q) / (n² q)) ∑ᵢ ∑_l yᵢ(l)²`. -/
theorem coordSubsampleMSE_eq_closed_form {n d : ℕ} (hn : 0 < n) {q : ℝ} (hq : q ≠ 0)
    (y : Fin n → Fin d → ℝ) :
    coordSubsampleMSE q y =
      ((1 - q) / ((n : ℝ) ^ 2 * q)) * ∑ i : Fin n, ∑ l : Fin d, (y i l) ^ 2 := by
  rw [coordSubsampleMSE_eq_inputSubsampleMSE, inputSubsampleMSE_eq_closed_form hn hq]

/-! ### Part 2: Log-Convexity of Sums -/

/-- Pointwise second-derivative inequality for the log-convexity of the sum of two positive
log-convex functions: if `0 < f`, `0 < g`, `f' ^ 2 ≤ f'' * f`, and `g' ^ 2 ≤ g'' * g`, then
`(f' + g') ^ 2 ≤ (f'' + g'') * (f + g)`. -/
theorem log_add_second_deriv_nonneg {f g f' g' f'' g'' : ℝ}
    (hf : 0 < f) (hg : 0 < g)
    (hlogf : f' ^ 2 ≤ f'' * f) (hlogg : g' ^ 2 ≤ g'' * g) :
    (f' + g') ^ 2 ≤ (f'' + g'') * (f + g) := by
  have hfg : 0 < f * g := mul_pos hf hg
  have h_id : (f * g) * ((f'' + g'') * (f + g) - (f' + g') ^ 2) =
      (f * g + g ^ 2) * (f'' * f - f' ^ 2) + (f * g + f ^ 2) * (g'' * g - g' ^ 2) +
        (f' * g - g' * f) ^ 2 := by ring
  have h1 : 0 ≤ (f * g + g ^ 2) * (f'' * f - f' ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hlogf)
  have h2 : 0 ≤ (f * g + f ^ 2) * (g'' * g - g' ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hlogg)
  have hprod : 0 ≤ (f * g) * ((f'' + g'') * (f + g) - (f' + g') ^ 2) := by
    linarith [sq_nonneg (f' * g - g' * f)]
  linarith [nonneg_of_mul_nonneg_right hprod hfg]

private theorem rpow_mul_rpow_add_le {u₁ v₁ u₂ v₂ a b : ℝ}
    (hu₁ : 0 < u₁) (hv₁ : 0 < v₁) (hu₂ : 0 < u₂) (hv₂ : 0 < v₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    u₁ ^ a * v₁ ^ b + u₂ ^ a * v₂ ^ b ≤ (u₁ + u₂) ^ a * (v₁ + v₂) ^ b := by
  set U := u₁ + u₂; set V := v₁ + v₂
  have hU : 0 < U := add_pos hu₁ hu₂; have hV : 0 < V := add_pos hv₁ hv₂
  have h1 := Real.geom_mean_le_arith_mean2_weighted ha hb
    (div_nonneg hu₁.le hU.le) (div_nonneg hv₁.le hV.le) hab
  have h2 := Real.geom_mean_le_arith_mean2_weighted ha hb
    (div_nonneg hu₂.le hU.le) (div_nonneg hv₂.le hV.le) hab
  rw [Real.div_rpow hu₁.le hU.le, Real.div_rpow hv₁.le hV.le, div_mul_div_comm] at h1
  rw [Real.div_rpow hu₂.le hU.le, Real.div_rpow hv₂.le hV.le, div_mul_div_comm] at h2
  have hsum : (u₁ ^ a * v₁ ^ b + u₂ ^ a * v₂ ^ b) / (U ^ a * V ^ b) ≤ 1 := by
    rw [add_div]
    calc
      u₁ ^ a * v₁ ^ b / (U ^ a * V ^ b) + u₂ ^ a * v₂ ^ b / (U ^ a * V ^ b)
        ≤ (a * (u₁ / U) + b * (v₁ / V)) + (a * (u₂ / U) + b * (v₂ / V)) := add_le_add h1 h2
      _ = a * ((u₁ + u₂) / U) + b * ((v₁ + v₂) / V) := by ring
      _ = a * 1 + b * 1 := by rw [div_self hU.ne', div_self hV.ne']
      _ = 1 := by linarith
  exact (div_le_one (by positivity)).mp hsum

/-- If `f` and `g` are positive on a convex set `D ⊆ ℝ` and both `log ∘ f` and `log ∘ g` are
convex on `D`, then `x ↦ log (f x + g x)` is convex on `D`. -/
theorem convexOn_log_add {D : Set ℝ} {f g : ℝ → ℝ}
    (hf_pos : ∀ x ∈ D, 0 < f x) (hg_pos : ∀ x ∈ D, 0 < g x)
    (hf : ConvexOn ℝ D (fun x ↦ Real.log (f x)))
    (hg : ConvexOn ℝ D (fun x ↦ Real.log (g x))) :
    ConvexOn ℝ D (fun x ↦ Real.log (f x + g x)) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ D := hf.1 hx hy ha hb hab
  have h_exp : ∀ {h : ℝ → ℝ}, (∀ z ∈ D, 0 < h z) → ConvexOn ℝ D (fun z ↦ Real.log (h z)) →
      h (a • x + b • y) ≤ (h x) ^ a * (h y) ^ b := fun {h} h_pos h_conv ↦ by
    have hlog := h_conv.2 hx hy ha hb hab; simp only [smul_eq_mul] at hlog ⊢
    have hx_p := h_pos x hx; have hy_p := h_pos y hy
    rw [← Real.log_rpow hx_p, ← Real.log_rpow hy_p,
      ← Real.log_mul (Real.rpow_pos_of_pos hx_p a).ne' (Real.rpow_pos_of_pos hy_p b).ne'] at hlog
    exact (Real.log_le_log_iff (h_pos _ hxy) (by positivity)).mp hlog
  have hfx := hf_pos x hx; have hfy := hf_pos y hy; have hgx := hg_pos x hx; have hgy := hg_pos y hy
  have hsum_ineq := (add_le_add (h_exp hf_pos hf) (h_exp hg_pos hg)).trans
    (rpow_mul_rpow_add_le hfx hfy hgx hgy ha hb hab)
  have hlog_le := Real.log_le_log (add_pos (hf_pos _ hxy) (hg_pos _ hxy)) hsum_ineq
  have hfgx : 0 < f x + g x := add_pos hfx hgx; have hfgy : 0 < f y + g y := add_pos hfy hgy
  rw [Real.log_mul (Real.rpow_pos_of_pos hfgx a).ne' (Real.rpow_pos_of_pos hfgy b).ne',
    Real.log_rpow hfgx, Real.log_rpow hfgy] at hlog_le
  simpa only [smul_eq_mul] using hlog_le

/-- Finite-sum generalization of log-convexity: if `s : Finset ι` is nonempty and every `F i`
(`i ∈ s`) is positive and log-convex on `D`, then `x ↦ log (∑ i ∈ s, F i x)` is convex on `D`. -/
theorem convexOn_log_sum {ι : Type*} {D : Set ℝ} {s : Finset ι} (hs : s.Nonempty)
    {F : ι → ℝ → ℝ} (hF_pos : ∀ i ∈ s, ∀ x ∈ D, 0 < F i x)
    (hF_conv : ∀ i ∈ s, ConvexOn ℝ D (fun x ↦ Real.log (F i x))) :
    ConvexOn ℝ D (fun x ↦ Real.log (∑ i ∈ s, F i x)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa using hF_conv a (Finset.mem_cons_self a ∅)
    · have hsum_pos : ∀ x ∈ D, 0 < ∑ i ∈ s, F i x :=
        fun x hx ↦ Finset.sum_pos (fun i hi ↦ hF_pos i (Finset.mem_cons_of_mem hi) x hx) hs_ne
      simpa only [Finset.sum_cons] using
        convexOn_log_add (hF_pos a (Finset.mem_cons_self a s)) hsum_pos
          (hF_conv a (Finset.mem_cons_self a s))
          (ih hs_ne (fun i hi ↦ hF_pos i (Finset.mem_cons_of_mem hi))
            (fun i hi ↦ hF_conv i (Finset.mem_cons_of_mem hi)))

/-! ### Part 3: One-Dimensional Subsampled Gaussian RDP and Coordinate-Wise Privacy Bound -/

/-- Rényi moment sum `(1 - q)^α + ∑_{v=1}^α C(α, v) (1 - q)^{α - v} q^v exp(v (v - 1) s² / (2 σ²))`
of the one-dimensional `q`-subsampled Gaussian mechanism. -/
def subsampledGaussianMoment (α : ℕ) (q σ s : ℝ) : ℝ :=
  (1 - q) ^ α + ∑ v ∈ Finset.Icc 1 α,
    (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
      Real.exp ((v : ℝ) * ((v : ℝ) - 1) * s ^ 2 / (2 * σ ^ 2))

theorem subsampledGaussianMoment_def (α : ℕ) (q σ s : ℝ) :
    subsampledGaussianMoment α q σ s = (1 - q) ^ α + ∑ v ∈ Finset.Icc 1 α,
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        Real.exp ((v : ℝ) * ((v : ℝ) - 1) * s ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Rényi divergence `D_α((1 - q) N(0, σ²) + q N(s, σ²) ‖ N(0, σ²))` of order `α` for the
one-dimensional `q`-subsampled Gaussian mechanism. -/
def subsampledGaussianRDP (α : ℕ) (q σ s : ℝ) : ℝ :=
  ((α : ℝ) - 1)⁻¹ * Real.log (subsampledGaussianMoment α q σ s)

theorem subsampledGaussianRDP_def (α : ℕ) (q σ s : ℝ) :
    subsampledGaussianRDP α q σ s =
      ((α : ℝ) - 1)⁻¹ * Real.log (subsampledGaussianMoment α q σ s) := by rfl

@[simp, grind =]
theorem subsampledGaussianMoment_neg (α : ℕ) (q σ s : ℝ) :
    subsampledGaussianMoment α q σ (-s) = subsampledGaussianMoment α q σ s := by
  unfold subsampledGaussianMoment; simp

@[simp, grind =]
theorem subsampledGaussianMoment_abs (α : ℕ) (q σ s : ℝ) :
    subsampledGaussianMoment α q σ |s| = subsampledGaussianMoment α q σ s := by
  unfold subsampledGaussianMoment; simp [sq_abs]

@[simp, grind =]
theorem subsampledGaussianRDP_neg (α : ℕ) (q σ s : ℝ) :
    subsampledGaussianRDP α q σ (-s) = subsampledGaussianRDP α q σ s := by
  simp [subsampledGaussianRDP]

@[simp, grind =]
theorem subsampledGaussianRDP_abs (α : ℕ) (q σ s : ℝ) :
    subsampledGaussianRDP α q σ |s| = subsampledGaussianRDP α q σ s := by
  simp [subsampledGaussianRDP]

/-- Full binomial sum representation of `subsampledGaussianMoment` over `v ∈ Finset.range (α + 1)`.
-/
theorem subsampledGaussianMoment_eq_sum_range (α : ℕ) (q σ s : ℝ) :
    subsampledGaussianMoment α q σ s = ∑ v ∈ Finset.range (α + 1),
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        Real.exp ((v : ℝ) * ((v : ℝ) - 1) * s ^ 2 / (2 * σ ^ 2)) := by
  unfold subsampledGaussianMoment
  have hrange : Finset.range (α + 1) = insert 0 (Finset.Icc 1 α) := by
    ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]; simp

private theorem sum_binomial_weights (α : ℕ) (q : ℝ) :
    ∑ v ∈ Finset.range (α + 1), (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v = 1 := by
  have h := add_pow q (1 - q) α; rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun v _ ↦ by ring).trans h.symm

@[simp, grind =]
theorem subsampledGaussianMoment_zero_sens (α : ℕ) (q σ : ℝ) :
    subsampledGaussianMoment α q σ 0 = 1 := by
  rw [subsampledGaussianMoment_eq_sum_range]
  have h : ∀ v ∈ Finset.range (α + 1),
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        Real.exp ((v : ℝ) * ((v : ℝ) - 1) * (0 : ℝ) ^ 2 / (2 * σ ^ 2)) =
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v := fun v _ ↦ by simp
  rw [Finset.sum_congr rfl h, sum_binomial_weights]

@[simp, grind =]
theorem subsampledGaussianRDP_zero_sens (α : ℕ) (q σ : ℝ) :
    subsampledGaussianRDP α q σ 0 = 0 := by simp [subsampledGaussianRDP]

/-- Regrouped representation of `subsampledGaussianMoment` separating the `v = 0` and `v = 1`
terms into `(1 - q)^{α - 1} (α q - q + 1)` and summing over `v ∈ Finset.Icc 2 α`. -/
theorem subsampledGaussianMoment_eq_regrouped {α : ℕ} (hα : 2 ≤ α) (q σ s : ℝ) :
    subsampledGaussianMoment α q σ s =
      (1 - q) ^ (α - 1) * ((α : ℝ) * q - q + 1) + ∑ v ∈ Finset.Icc 2 α,
        (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
          Real.exp ((v : ℝ) * ((v : ℝ) - 1) * s ^ 2 / (2 * σ ^ 2)) := by
  unfold subsampledGaussianMoment
  have hIcc : Finset.Icc 1 α = insert 1 (Finset.Icc 2 α) := by
    ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), ← add_assoc]; congr 1
  have hα_eq : α = (α - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hpow : (1 - q) ^ α = (1 - q) ^ (α - 1) * (1 - q) := by conv_lhs => rw [hα_eq, pow_succ]
  simp [hpow]; ring

private theorem binomial_exp_sum_eq_one_add {α : ℕ} (hα : 2 ≤ α) (q c : ℝ) :
    (1 - q) ^ α + ∑ v ∈ Finset.Icc 1 α,
        (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v * Real.exp ((v : ℝ) * ((v : ℝ) - 1) * c) =
      1 + ∑ v ∈ Finset.Icc 2 α,
        (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
          (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * c) - 1) := by
  have h1 := sum_binomial_weights α q
  have hrange0 : Finset.range (α + 1) = insert 0 (Finset.Icc 1 α) := by
    ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hIcc1 : Finset.Icc 1 α = insert 1 (Finset.Icc 2 α) := by
    ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hrange0, Finset.sum_insert (by simp)] at h1
  rw [hIcc1, Finset.sum_insert (by simp)] at h1 ⊢
  simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, mul_one, one_mul,
    Nat.choose_one_right, pow_one, sub_self, zero_mul, Real.exp_zero] at h1 ⊢
  have hsplit : ∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * c) - 1) =
    (∑ v ∈ Finset.Icc 2 α, (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        Real.exp ((v : ℝ) * ((v : ℝ) - 1) * c)) -
      ∑ v ∈ Finset.Icc 2 α, (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsplit]; linarith

/-- Centered representation of `subsampledGaussianMoment` as
`1 + ∑_{v=2}^α C(α, v) (1 - q)^{α - v} q^v (exp(v (v - 1) s² / (2 σ²)) - 1)`. -/
theorem subsampledGaussianMoment_eq_one_add {α : ℕ} (hα : 2 ≤ α) (q σ s : ℝ) :
    subsampledGaussianMoment α q σ s = 1 + ∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * s ^ 2 / (2 * σ ^ 2)) - 1) := by
  unfold subsampledGaussianMoment
  simpa [mul_div_assoc] using binomial_exp_sum_eq_one_add hα q (s ^ 2 / (2 * σ ^ 2))

private theorem binomial_exp_term_nonneg {α v : ℕ} (hv : v ∈ Finset.Icc 2 α)
    {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) :
    0 ≤ (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
      (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * c) - 1) := by
  rw [Finset.mem_Icc] at hv
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hv1 : 0 ≤ (v : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ v))
  have hexp : 0 ≤ Real.exp ((v : ℝ) * ((v : ℝ) - 1) * c) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  positivity

theorem subsampledGaussianMoment_ge_one {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (σ s : ℝ) : 1 ≤ subsampledGaussianMoment α q σ s := by
  rw [subsampledGaussianMoment_eq_one_add hα]
  have hsum : 0 ≤ ∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * s ^ 2 / (2 * σ ^ 2)) - 1) :=
    Finset.sum_nonneg fun v hv ↦ by
      simpa [mul_div_assoc] using binomial_exp_term_nonneg hv hq0 hq1 (by positivity)
  linarith

theorem subsampledGaussianMoment_pos {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (σ s : ℝ) : 0 < subsampledGaussianMoment α q σ s :=
  lt_of_lt_of_le zero_lt_one (subsampledGaussianMoment_ge_one hα hq0 hq1 σ s)

theorem subsampledGaussianRDP_nonneg {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (σ s : ℝ) : 0 ≤ subsampledGaussianRDP α q σ s := by
  unfold subsampledGaussianRDP
  have : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (by omega : 1 ≤ α)
  exact mul_nonneg (by positivity)
    (Real.log_nonneg (subsampledGaussianMoment_ge_one hα hq0 hq1 σ s))

private theorem gaussianPDFReal_mul_ratio_pow {v : ℝ≥0} (hv : v ≠ 0) (s : ℝ) (m : ℕ) (o : ℝ) :
    gaussianPDFReal 0 v o * (gaussianPDFReal s v o / gaussianPDFReal 0 v o) ^ m =
      Real.exp ((m : ℝ) * ((m : ℝ) - 1) * s ^ 2 / (2 * (v : ℝ))) *
        gaussianPDFReal ((m : ℝ) * s) v o := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_ne : (√(2 * π * (v : ℝ)))⁻¹ ≠ 0 := by positivity
  have hratio : gaussianPDFReal s v o / gaussianPDFReal 0 v o =
      Real.exp (-(o - s) ^ 2 / (2 * (v : ℝ)) - (-o ^ 2 / (2 * (v : ℝ)))) := by
    simp only [gaussianPDFReal, sub_zero]; rw [mul_div_mul_left _ _ hsqrt_ne, ← Real.exp_sub]
  rw [hratio, ← Real.exp_nat_mul]; simp only [gaussianPDFReal, sub_zero]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2; field_simp [hv_pos.ne']; ring

/-- Closed-form one-dimensional Gaussian integral identity: for variance `v = σ² > 0`, the
`α`-th moment of the likelihood ratio `((1 - q) N(0, σ²) + q N(s, σ²)) / N(0, σ²)` under
`N(0, σ²)` equals `subsampledGaussianMoment α q σ s`. -/
theorem integral_subsampledGaussianPDFReal_eq_moment (α : ℕ) (q σ s : ℝ)
    (v : ℝ≥0) (hv : v ≠ 0) (hσ : (v : ℝ) = σ ^ 2) :
    ∫ o : ℝ, gaussianPDFReal 0 v o *
        (((1 - q) * gaussianPDFReal 0 v o + q * gaussianPDFReal s v o) /
          gaussianPDFReal 0 v o) ^ α =
      subsampledGaussianMoment α q σ s := by
  have hpoint : ∀ o : ℝ, gaussianPDFReal 0 v o *
        (((1 - q) * gaussianPDFReal 0 v o + q * gaussianPDFReal s v o) /
          gaussianPDFReal 0 v o) ^ α =
      ∑ m ∈ Finset.range (α + 1),
        ((Nat.choose α m : ℝ) * (1 - q) ^ (α - m) * q ^ m *
          Real.exp ((m : ℝ) * ((m : ℝ) - 1) * s ^ 2 / (2 * σ ^ 2))) *
          gaussianPDFReal ((m : ℝ) * s) v o := by
    intro o
    have hpos : (0 : ℝ) < gaussianPDFReal 0 v o := gaussianPDFReal_pos 0 v o hv
    have hdiv : ((1 - q) * gaussianPDFReal 0 v o + q * gaussianPDFReal s v o) /
        gaussianPDFReal 0 v o = q * (gaussianPDFReal s v o / gaussianPDFReal 0 v o) + (1 - q) := by
      rw [add_div, mul_div_cancel_right₀ _ hpos.ne', mul_div_assoc, add_comm]
    rw [hdiv, add_pow, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_pow]
    have hterm : gaussianPDFReal 0 v o *
        (q ^ m * (gaussianPDFReal s v o / gaussianPDFReal 0 v o) ^ m *
          (1 - q) ^ (α - m) * (Nat.choose α m : ℝ)) =
        ((Nat.choose α m : ℝ) * (1 - q) ^ (α - m) * q ^ m) *
          (gaussianPDFReal 0 v o * (gaussianPDFReal s v o / gaussianPDFReal 0 v o) ^ m) := by ring
    rw [hterm, gaussianPDFReal_mul_ratio_pow hv s m o, hσ]; ring
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun m _ ↦ (integrable_gaussianPDFReal _ _).const_mul _),
    subsampledGaussianMoment_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

/-- Coordinate-wise Rényi divergence bound `∑_{l=1}^d subsampledGaussianRDP α q σ (s l)` for a
`d`-dimensional sensitivity vector `s : Fin d → ℝ`. -/
def coordSamplingLoss {d : ℕ} (α : ℕ) (q σ : ℝ) (s : Fin d → ℝ) : ℝ :=
  ∑ l : Fin d, subsampledGaussianRDP α q σ (s l)

theorem coordSamplingLoss_def {d : ℕ} (α : ℕ) (q σ : ℝ) (s : Fin d → ℝ) :
    coordSamplingLoss α q σ s = ∑ l : Fin d, subsampledGaussianRDP α q σ (s l) := by rfl

/-- Closed-form coordinate-wise sampling Rényi divergence bound
`(d₀ / (α - 1)) log (subsampledGaussianMoment α q σ c_inf)`. -/
def coordSamplingBound (α : ℕ) (d₀ q σ c_inf : ℝ) : ℝ :=
  (d₀ / ((α : ℝ) - 1)) * Real.log (subsampledGaussianMoment α q σ c_inf)

theorem coordSamplingBound_def (α : ℕ) (d₀ q σ c_inf : ℝ) :
    coordSamplingBound α d₀ q σ c_inf =
      (d₀ / ((α : ℝ) - 1)) * Real.log (subsampledGaussianMoment α q σ c_inf) := by rfl

theorem coordSamplingBound_eq_mul_rdp (α : ℕ) (d₀ q σ c_inf : ℝ) :
    coordSamplingBound α d₀ q σ c_inf = d₀ * subsampledGaussianRDP α q σ c_inf := by
  unfold coordSamplingBound subsampledGaussianRDP; ring

/-- The mixed `ℓ_∞ ∩ ℓ_p` sensitivity set
`S = {s ∈ ℝ^d | (∀ l, |s_l| ≤ c_∞) ∧ ∑_{l=1}^d |s_l|^p ≤ c_p^p}`. -/
def lpLinfSensitivitySet {d : ℕ} (p c_p c_inf : ℝ) : Set (Fin d → ℝ) :=
  { s | (∀ l : Fin d, |s l| ≤ c_inf) ∧ ∑ l : Fin d, |s l| ^ p ≤ c_p ^ p }

theorem lpLinfSensitivitySet_def {d : ℕ} (p c_p c_inf : ℝ) :
    lpLinfSensitivitySet p c_p c_inf =
      { s : Fin d → ℝ | (∀ l : Fin d, |s l| ≤ c_inf) ∧ ∑ l : Fin d, |s l| ^ p ≤ c_p ^ p } := by
  rfl

@[simp, grind =]
theorem mem_lpLinfSensitivitySet_iff {d : ℕ} {p c_p c_inf : ℝ} {s : Fin d → ℝ} :
    s ∈ lpLinfSensitivitySet p c_p c_inf ↔
      (∀ l : Fin d, |s l| ≤ c_inf) ∧ ∑ l : Fin d, |s l| ^ p ≤ c_p ^ p := by rfl

/-- Dominating sensitivity vector `(c_∞, ..., c_∞, 0, ..., 0)` with `d₀` active coordinates of
magnitude `c_∞` and `d - d₀` zero coordinates. -/
def dominatingSensitivityVec {d : ℕ} (d₀ : ℕ) (c_inf : ℝ) : Fin d → ℝ :=
  fun l ↦ if l.val < d₀ then c_inf else 0

theorem dominatingSensitivityVec_def {d : ℕ} (d₀ : ℕ) (c_inf : ℝ) :
    dominatingSensitivityVec (d := d) d₀ c_inf = fun l ↦ if l.val < d₀ then c_inf else 0 := by rfl

@[simp, grind =]
theorem dominatingSensitivityVec_apply {d : ℕ} (d₀ : ℕ) (c_inf : ℝ) (l : Fin d) :
    dominatingSensitivityVec d₀ c_inf l = if l.val < d₀ then c_inf else 0 := by rfl

private theorem card_fin_lt_eq {d d₀ : ℕ} (hd₀ : d₀ ≤ d) :
    (Finset.filter (fun l : Fin d ↦ l.val < d₀) Finset.univ).card = d₀ := by
  have hbij : (Finset.filter (fun l : Fin d ↦ l.val < d₀) Finset.univ).card =
      (Finset.range d₀).card :=
    Finset.card_bij (fun l _ ↦ l.val)
      (fun l hl ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hl).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hd₀⟩,
        by simp [Finset.mem_range.mp hk], rfl⟩)
  rw [hbij, Finset.card_range]

/-- When `d₀ ≤ d` and `d₀ · c_∞^p = c_p^p`, the dominating sensitivity vector belongs to
`lpLinfSensitivitySet p c_p c_inf`. -/
theorem dominatingSensitivityVec_mem_lpLinfSensitivitySet {d d₀ : ℕ} {p c_p c_inf : ℝ}
    (hp : 0 < p) (hc_inf : 0 < c_inf) (hd₀ : d₀ ≤ d)
    (hrel : (d₀ : ℝ) * c_inf ^ p = c_p ^ p) :
    dominatingSensitivityVec (d := d) d₀ c_inf ∈ lpLinfSensitivitySet p c_p c_inf := by
  rw [mem_lpLinfSensitivitySet_iff]; refine ⟨fun l ↦ ?_, ?_⟩
  · simp only [dominatingSensitivityVec_apply]; split_ifs
    · rw [abs_of_pos hc_inf]
    · rw [abs_zero]; exact hc_inf.le
  · have hterm : ∀ l : Fin d, |dominatingSensitivityVec d₀ c_inf l| ^ p =
        if l.val < d₀ then c_inf ^ p else 0 := fun l ↦ by
      simp only [dominatingSensitivityVec_apply]; split_ifs
      · rw [abs_of_pos hc_inf]
      · rw [abs_zero, Real.zero_rpow hp.ne']
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, card_fin_lt_eq hd₀, nsmul_eq_mul, hrel]

/-- Evaluating `coordSamplingLoss` on `dominatingSensitivityVec d₀ c_inf` yields
`coordSamplingBound α d₀ q σ c_inf`. -/
theorem coordSamplingLoss_dominatingSensitivityVec {d d₀ : ℕ} (hd₀ : d₀ ≤ d)
    (α : ℕ) (q σ c_inf : ℝ) :
    coordSamplingLoss α q σ (dominatingSensitivityVec (d := d) d₀ c_inf) =
      coordSamplingBound α (d₀ : ℝ) q σ c_inf := by
  unfold coordSamplingLoss
  have hterm : ∀ l : Fin d, subsampledGaussianRDP α q σ (dominatingSensitivityVec d₀ c_inf l) =
      if l.val < d₀ then subsampledGaussianRDP α q σ c_inf else 0 := fun l ↦ by
    simp only [dominatingSensitivityVec_apply]; split_ifs
    · rfl
    · exact subsampledGaussianRDP_zero_sens α q σ
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, card_fin_lt_eq hd₀, nsmul_eq_mul,
    coordSamplingBound_eq_mul_rdp]

private theorem convexOn_log_subsampledGaussianMoment_rpow (α : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (σ : ℝ) {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    ConvexOn ℝ (Set.Ici (0 : ℝ))
      (fun y : ℝ ↦ Real.log (subsampledGaussianMoment α q σ (y ^ (1 / p)))) := by
  classical
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  let c : ℕ → ℝ := fun v ↦ (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v
  let g : ℕ → ℝ → ℝ := fun v y ↦
    Real.exp (((v : ℝ) * ((v : ℝ) - 1) / (2 * σ ^ 2)) * y ^ (2 / p))
  have hc_nonneg : ∀ v ∈ Finset.range (α + 1), 0 ≤ c v := fun v _ ↦ by dsimp [c]; positivity
  let s' := (Finset.range (α + 1)).filter (fun v ↦ 0 < c v)
  have hs'_ne : s'.Nonempty := by
    by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hsum0 : ∑ v ∈ Finset.range (α + 1), c v = 0 := Finset.sum_eq_zero fun v hv ↦ by
      have hnot : v ∉ s' := by simp [h_empty]
      rw [Finset.mem_filter] at hnot
      exact le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨hv, hlt⟩) (hc_nonneg v hv)
    linarith [sum_binomial_weights α q]
  have heq : ∀ y ∈ Set.Ici (0 : ℝ),
      subsampledGaussianMoment α q σ (y ^ (1 / p)) = ∑ v ∈ s', c v * g v y := by
    intro y hy; rw [Set.mem_Ici] at hy; rw [subsampledGaussianMoment_eq_sum_range]
    have hsq : (y ^ (1 / p)) ^ 2 = y ^ (2 / p) := by
      rw [← Real.rpow_natCast (y ^ (1 / p)) 2, ← Real.rpow_mul hy]; congr 1; ring
    have hsum_eq : ∑ v ∈ Finset.range (α + 1),
        (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
          Real.exp ((v : ℝ) * ((v : ℝ) - 1) * (y ^ (1 / p)) ^ 2 / (2 * σ ^ 2)) =
        ∑ v ∈ Finset.range (α + 1), c v * g v y :=
      Finset.sum_congr rfl fun v _ ↦ by dsimp [c, g]; rw [hsq, mul_div_right_comm]
    have hsub : s' ⊆ Finset.range (α + 1) := Finset.filter_subset _ _
    rw [hsum_eq, ← Finset.sum_subset hsub]
    intro v hv hvs'; rw [Finset.mem_filter] at hvs'
    simp [le_antisymm (not_lt.mp fun hlt ↦ hvs' ⟨hv, hlt⟩) (hc_nonneg v hv)]
  have hconv_s' : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y ↦ Real.log (∑ v ∈ s', c v * g v y)) := by
    refine convexOn_log_sum hs'_ne (fun v hv y _ ↦ ?_) (fun v hv ↦ ?_)
    · rw [Finset.mem_filter] at hv; exact mul_pos hv.2 (Real.exp_pos _)
    · rw [Finset.mem_filter] at hv
      have hlog_eq : (fun y : ℝ ↦ Real.log (c v * g v y)) = fun y : ℝ ↦ Real.log (c v) +
          (((v : ℝ) * ((v : ℝ) - 1) / (2 * σ ^ 2)) • y ^ (2 / p)) := by
        ext y; dsimp [g]; rw [Real.log_mul hv.2.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [hlog_eq]
      have h_coeff : 0 ≤ (v : ℝ) * ((v : ℝ) - 1) / (2 * σ ^ 2) := by
        rcases Nat.eq_zero_or_pos v with rfl | hv_pos
        · simp
        · have : 0 ≤ (v : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hv_pos); positivity
      exact (convexOn_const (Real.log (c v)) (convex_Ici 0)).add
        ((convexOn_rpow ((one_le_div hp0).mpr hp2)).smul h_coeff)
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Set.Ici (0 : ℝ) := (convex_Ici 0) hx hy ha hb hab
  have h := hconv_s'.2 hx hy ha hb hab
  change Real.log (subsampledGaussianMoment α q σ ((a • x + b • y) ^ (1 / p))) ≤
    a • Real.log (subsampledGaussianMoment α q σ (x ^ (1 / p))) +
      b • Real.log (subsampledGaussianMoment α q σ (y ^ (1 / p)))
  rwa [heq (a • x + b • y) hxy, heq x hx, heq y hy]

/-- Pointwise secant bound for `subsampledGaussianRDP`: for `2 ≤ α`, `0 ≤ q ≤ 1`, `0 < p ≤ 2`,
`0 < c_∞`, and `|s| ≤ c_∞`,
`subsampledGaussianRDP α q σ s ≤ (|s|^p / c_∞^p) * subsampledGaussianRDP α q σ c_∞`. -/
theorem subsampledGaussianRDP_le_secant {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (σ : ℝ) {p c_inf s : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hc_inf : 0 < c_inf) (hs : |s| ≤ c_inf) :
    subsampledGaussianRDP α q σ s ≤
      (|s| ^ p / c_inf ^ p) * subsampledGaussianRDP α q σ c_inf := by
  have hconv := convexOn_log_subsampledGaussianMoment_rpow α hq0 hq1 σ hp0 hp2
  set y := |s| ^ p; set Y := c_inf ^ p
  have hy0 : 0 ≤ y := Real.rpow_nonneg (abs_nonneg s) p
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hc_inf p
  have hy_le_Y : y ≤ Y := Real.rpow_le_rpow (abs_nonneg s) hs hp0.le
  set b := y / Y
  have hb0 : 0 ≤ b := div_nonneg hy0 hY_pos.le
  have hb1 : b ≤ 1 := (div_le_one hY_pos).mpr hy_le_Y
  have hsec := hconv.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hY_pos.le
    (sub_nonneg.mpr hb1) hb0 (sub_add_cancel 1 b)
  simp only [smul_eq_mul, mul_zero, zero_add] at hsec
  have hbY : b * Y = y := div_mul_cancel₀ y hY_pos.ne'
  have hy_pow : y ^ (1 / p) = |s| := by
    dsimp [y]; rw [← Real.rpow_mul (abs_nonneg s), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hY_pow : Y ^ (1 / p) = c_inf := by
    dsimp [Y]; rw [← Real.rpow_mul hc_inf.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have h0_pow : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (one_div_ne_zero hp0.ne')
  rw [hbY, hy_pow, hY_pow, h0_pow, subsampledGaussianMoment_abs,
    subsampledGaussianMoment_zero_sens, Real.log_one, mul_zero, zero_add] at hsec
  have : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (by omega : 1 ≤ α)
  have hmul := mul_le_mul_of_nonneg_left hsec (by positivity : 0 ≤ ((α : ℝ) - 1)⁻¹)
  unfold subsampledGaussianRDP; linarith

/-- General `ℓ_∞ ∩ ℓ_p` coordinate-wise Rényi divergence bound (without requiring `(c_p / c_∞)^p`
to be an integer): for every `s ∈ lpLinfSensitivitySet p c_p c_inf`,
`coordSamplingLoss α q σ s ≤ coordSamplingBound α ((c_p / c_inf) ^ p) q σ c_inf`. -/
theorem coordSamplingLoss_le_coordSamplingBound_general {d α : ℕ} (hα : 2 ≤ α)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : ℝ) {p c_p c_inf : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hc_inf : 0 < c_inf) (hc_p : 0 ≤ c_p)
    {s : Fin d → ℝ} (hs : s ∈ lpLinfSensitivitySet p c_p c_inf) :
    coordSamplingLoss α q σ s ≤ coordSamplingBound α ((c_p / c_inf) ^ p) q σ c_inf := by
  rw [mem_lpLinfSensitivitySet_iff] at hs; unfold coordSamplingLoss
  have hsum_le : ∑ l : Fin d, subsampledGaussianRDP α q σ (s l) ≤
      ∑ l : Fin d, (|s l| ^ p / c_inf ^ p) * subsampledGaussianRDP α q σ c_inf :=
    Finset.sum_le_sum fun l _ ↦
      subsampledGaussianRDP_le_secant hα hq0 hq1 σ hp0 hp2 hc_inf (hs.1 l)
  rw [← Finset.sum_mul, ← Finset.sum_div] at hsum_le
  have hlp_le : (∑ l : Fin d, |s l| ^ p) / c_inf ^ p ≤ (c_p / c_inf) ^ p := by
    rw [Real.div_rpow hc_p hc_inf.le]
    exact div_le_div_of_nonneg_right hs.2 (Real.rpow_pos_of_pos hc_inf p).le
  rw [coordSamplingBound_eq_mul_rdp]
  exact hsum_le.trans
    (mul_le_mul_of_nonneg_right hlp_le (subsampledGaussianRDP_nonneg hα hq0 hq1 σ c_inf))

/-- Privacy amplification bound for `q`-coordinate-wise Poisson sampling under mixed `ℓ_∞` and
`ℓ_p` (`p ∈ (0, 2]`) clipping: when `d₀ · c_∞^p = c_p^p`, every sensitivity vector
`s ∈ lpLinfSensitivitySet p c_p c_inf` satisfies
`coordSamplingLoss α q σ s ≤ coordSamplingBound α d₀ q σ c_inf`. -/
theorem coordSamplingLoss_le_coordSamplingBound {d d₀ α : ℕ} (hα : 2 ≤ α)
    {q σ p c_p c_inf : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 < p) (hp2 : p ≤ 2) (hc_inf : 0 < c_inf) (hc_p : 0 < c_p)
    (hrel : (d₀ : ℝ) * c_inf ^ p = c_p ^ p)
    {s : Fin d → ℝ} (hs : s ∈ lpLinfSensitivitySet p c_p c_inf) :
    coordSamplingLoss α q σ s ≤ coordSamplingBound α (d₀ : ℝ) q σ c_inf := by
  have hgen :=
    coordSamplingLoss_le_coordSamplingBound_general hα hq0 hq1 σ hp0 hp2 hc_inf hc_p.le hs
  have hd₀_eq : (c_p / c_inf) ^ p = (d₀ : ℝ) := by
    rw [Real.div_rpow hc_p.le hc_inf.le, ← hrel,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hc_inf p).ne']
  rwa [hd₀_eq] at hgen

/-- Under `d₀ ≤ d` and `d₀ · c_∞^p = c_p^p`, `dominatingSensitivityVec d₀ c_inf` achieves the
maximum of `coordSamplingLoss α q σ` over `lpLinfSensitivitySet p c_p c_inf`. -/
theorem coordSamplingLoss_le_dominatingSensitivityVec {d d₀ α : ℕ} (hα : 2 ≤ α)
    {q σ p c_p c_inf : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 < p) (hp2 : p ≤ 2) (hc_inf : 0 < c_inf) (hc_p : 0 < c_p)
    (hd₀ : d₀ ≤ d) (hrel : (d₀ : ℝ) * c_inf ^ p = c_p ^ p)
    {s : Fin d → ℝ} (hs : s ∈ lpLinfSensitivitySet p c_p c_inf) :
    coordSamplingLoss α q σ s ≤
      coordSamplingLoss α q σ (dominatingSensitivityVec (d := d) d₀ c_inf) := by
  rw [coordSamplingLoss_dominatingSensitivityVec hd₀]
  exact coordSamplingLoss_le_coordSamplingBound hα hq0 hq1 hp0 hp2 hc_inf hc_p hrel hs

/-! ### Part 4: Asymptotic Privacy Improvement through Coordinate-Wise Sampling -/

/-- The `τ`-parameterized coordinate-wise Rényi divergence bound
`(d₀ / (α - 1)) log((1 - q)^α + ∑_{v=1}^α C(α, v) (1 - q)^{α - v} q^v exp(v (v - 1) τ / d₀))`,
where `τ = c_p² / (2 σ²)` and `c_∞² / (2 σ²) = τ / d₀` when `p = 2`. -/
def coordSamplingTauBound (α : ℕ) (q τ d₀ : ℝ) : ℝ :=
  (d₀ / ((α : ℝ) - 1)) * Real.log
    ((1 - q) ^ α + ∑ v ∈ Finset.Icc 1 α,
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / d₀))

theorem coordSamplingTauBound_def (α : ℕ) (q τ d₀ : ℝ) :
    coordSamplingTauBound α q τ d₀ = (d₀ / ((α : ℝ) - 1)) * Real.log
      ((1 - q) ^ α + ∑ v ∈ Finset.Icc 1 α,
        (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
          Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / d₀)) := by rfl

/-- Centered form of the moment sum inside `coordSamplingTauBound`:
`(1 - q)^α + ∑_{v=1}^α C(α, v) (1 - q)^{α - v} q^v exp(v (v - 1) τ / d₀) =
 1 + ∑_{v=2}^α C(α, v) (1 - q)^{α - v} q^v (exp(v (v - 1) τ / d₀) - 1)`. -/
theorem coordSamplingTauMoment_eq_one_add {α : ℕ} (hα : 2 ≤ α) (q τ d₀ : ℝ) :
    (1 - q) ^ α + ∑ v ∈ Finset.Icc 1 α,
        (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
          Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / d₀) =
      1 + ∑ v ∈ Finset.Icc 2 α,
        (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
          (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / d₀) - 1) := by
  simpa [mul_div_assoc] using binomial_exp_sum_eq_one_add hα q (τ / d₀)

private theorem choose_mul_falling_two (m k : ℕ) :
    Nat.choose (m + 2) (k + 2) * ((k + 2) * (k + 1)) =
      (m + 2) * (m + 1) * Nat.choose m k := by
  have h1 := Nat.add_one_mul_choose_eq (m + 1) (k + 1)
  have h2 := Nat.add_one_mul_choose_eq m k
  calc
    Nat.choose (m + 2) (k + 2) * ((k + 2) * (k + 1))
      = (Nat.choose (m + 2) (k + 2) * (k + 2)) * (k + 1) := by ring
    _ = ((m + 2) * Nat.choose (m + 1) (k + 1)) * (k + 1) := by rw [← h1]
    _ = (m + 2) * (Nat.choose (m + 1) (k + 1) * (k + 1)) := by ring
    _ = (m + 2) * ((m + 1) * Nat.choose m k) := by rw [← h2]
    _ = (m + 2) * (m + 1) * Nat.choose m k := by ring

private theorem choose_two_cast {α : ℕ} (hα : 2 ≤ α) :
    (Nat.choose α 2 : ℝ) = (α : ℝ) * ((α : ℝ) - 1) / 2 := by
  have h1 := choose_mul_falling_two (α - 2) 0
  rw [Nat.sub_add_cancel hα, Nat.choose_zero_right, mul_one] at h1
  have h3 := congrArg (Nat.cast (R := ℝ)) h1; push_cast at h3
  have : ((α - 2 : ℕ) : ℝ) = (α : ℝ) - 2 := Nat.cast_sub hα
  rw [this] at h3; linarith

/-- Second factorial moment identity of the binomial distribution:
`∑_{v=2}^α C(α, v) (1 - q)^{α - v} q^v v (v - 1) = α (α - 1) q²`. -/
theorem sum_binomial_falling_two {α : ℕ} (hα : 2 ≤ α) (q : ℝ) :
    ∑ v ∈ Finset.Icc 2 α,
        (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v * ((v : ℝ) * ((v : ℝ) - 1)) =
      (α : ℝ) * ((α : ℝ) - 1) * q ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, α = m + 2 := ⟨α - 2, (Nat.sub_add_cancel hα).symm⟩
  have hbij : ∑ v ∈ Finset.Icc 2 (m + 2),
      (Nat.choose (m + 2) v : ℝ) * (1 - q) ^ (m + 2 - v) * q ^ v * ((v : ℝ) * ((v : ℝ) - 1)) =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (m + 2) (k + 2) : ℝ) * (1 - q) ^ (m - k) * q ^ (k + 2) *
          (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) := by
    refine Finset.sum_bij (fun v _ ↦ v - 2) ?_ ?_ ?_ ?_
    · intro v hv; rw [Finset.mem_Icc] at hv; rw [Finset.mem_range]; omega
    · intro v₁ hv₁ v₂ hv₂ h; rw [Finset.mem_Icc] at hv₁ hv₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel k 2⟩
    · intro v hv; rw [Finset.mem_Icc] at hv
      have hv_eq : v - 2 + 2 = v := Nat.sub_add_cancel hv.1
      have hsub : m - (v - 2) = m + 2 - v := by omega
      rw [hv_eq, hsub]
  rw [hbij]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (Nat.choose (m + 2) (k + 2) : ℝ) * (1 - q) ^ (m - k) * q ^ (k + 2) *
        (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) =
      (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * q ^ 2) *
        ((Nat.choose m k : ℝ) * (1 - q) ^ (m - k) * q ^ k) := by
    intro k _
    have hnat : ((Nat.choose (m + 2) (k + 2) : ℝ) *
        (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))) =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (Nat.choose m k : ℝ) := by
      have hc := congrArg (Nat.cast (R := ℝ)) (choose_mul_falling_two m k)
      push_cast at hc ⊢; linarith
    rw [pow_add]; linear_combination ((1 - q) ^ (m - k) * (q ^ k * q ^ 2)) * hnat
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomial_weights m q, mul_one]

/-- As `d₀ → ∞`, the coordinate-wise Rényi divergence bound `coordSamplingTauBound α q τ d₀`
converges to `α q² τ`. -/
theorem tendsto_coordSamplingTauBound_atTop {α : ℕ} (hα : 2 ≤ α) (q τ : ℝ) :
    Tendsto (fun d₀ : ℝ ↦ coordSamplingTauBound α q τ d₀) atTop
      (nhds ((α : ℝ) * q ^ 2 * τ)) := by
  have hα1_ne : (α : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  let M : ℝ → ℝ := fun x ↦ 1 + ∑ v ∈ Finset.Icc 2 α,
    (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
      (Real.exp (((v : ℝ) * ((v : ℝ) - 1) * τ) * x) - 1)
  have hM0 : M 0 = 1 := by simp [M]
  have hM_deriv : HasDerivAt M ((α : ℝ) * ((α : ℝ) - 1) * q ^ 2 * τ) 0 := by
    have heach : ∀ v ∈ Finset.Icc 2 α,
        HasDerivAt
          (fun x : ℝ ↦ (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
            (Real.exp (((v : ℝ) * ((v : ℝ) - 1) * τ) * x) - 1))
          ((Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
            ((v : ℝ) * ((v : ℝ) - 1) * τ)) 0 := by
      intro v _
      have hlin : HasDerivAt (fun x : ℝ ↦ ((v : ℝ) * ((v : ℝ) - 1) * τ) * x)
          ((v : ℝ) * ((v : ℝ) - 1) * τ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((v : ℝ) * ((v : ℝ) - 1) * τ)
      have hexp : HasDerivAt
          (fun x : ℝ ↦ Real.exp (((v : ℝ) * ((v : ℝ) - 1) * τ) * x) - 1)
          ((v : ℝ) * ((v : ℝ) - 1) * τ) 0 := by
        simpa using (hlin.exp).sub_const (1 : ℝ)
      exact hexp.const_mul ((Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v)
    have hsum_deriv := HasDerivAt.fun_sum heach
    have hsum_val : (∑ v ∈ Finset.Icc 2 α,
        (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
          ((v : ℝ) * ((v : ℝ) - 1) * τ)) = (α : ℝ) * ((α : ℝ) - 1) * q ^ 2 * τ := by
      rw [← sum_binomial_falling_two hα q, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hsum_val] at hsum_deriv; exact hsum_deriv.const_add (1 : ℝ)
  let H : ℝ → ℝ := fun x ↦ ((α : ℝ) - 1)⁻¹ * Real.log (M x)
  have hH0 : H 0 = 0 := by simp [H, hM0]
  have hH_deriv : HasDerivAt H ((α : ℝ) * q ^ 2 * τ) 0 := by
    have hlog := hM_deriv.log (by linarith : M 0 ≠ 0); rw [hM0] at hlog
    have hmul := hlog.const_mul (((α : ℝ) - 1)⁻¹)
    have hval : ((α : ℝ) - 1)⁻¹ * (((α : ℝ) * ((α : ℝ) - 1) * q ^ 2 * τ) / 1) =
        (α : ℝ) * q ^ 2 * τ := by field_simp [hα1_ne]
    rwa [hval] at hmul
  have hslope : Tendsto (fun x : ℝ ↦ x⁻¹ * H x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((α : ℝ) * q ^ 2 * τ)) := by
    simpa [hH0, smul_eq_mul] using hH_deriv.tendsto_slope_zero_right
  refine (hslope.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d₀ _
  dsimp [Function.comp, H, M]
  rw [inv_inv, coordSamplingTauBound, coordSamplingTauMoment_eq_one_add hα]
  have hsum_eq : ∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ * d₀⁻¹) - 1) =
    ∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / d₀) - 1) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [div_eq_mul_inv]
  rw [hsum_eq]; ring

/-- Explicit small-`q` lower bound for `d₀ = 1` keeping the exact `v = 2` binomial term with
`exp (2 τ) - 1`. -/
theorem coordSamplingTauBound_one_ge_small_q_two_tau {α : ℕ} (hα : 2 ≤ α)
    {q τ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hτ : 0 ≤ τ) :
    ((α : ℝ) - 1)⁻¹ * Real.log
        (1 + ((α : ℝ) * ((α : ℝ) - 1) / 2) * (1 - q) ^ (α - 2) * q ^ 2 *
          (Real.exp (2 * τ) - 1)) ≤
      coordSamplingTauBound α q τ 1 := by
  rw [coordSamplingTauBound, coordSamplingTauMoment_eq_one_add hα, one_div]
  have hterm_nonneg : ∀ v ∈ Finset.Icc 2 α,
      0 ≤ (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1) :=
    fun v hv ↦ by simpa using binomial_exp_term_nonneg hv hq0 hq1 hτ
  have h2_mem : (2 : ℕ) ∈ Finset.Icc 2 α := Finset.mem_Icc.mpr ⟨le_rfl, hα⟩
  have hsum_ge := Finset.single_le_sum hterm_nonneg h2_mem
  have hv2 : (Nat.choose α 2 : ℝ) * (1 - q) ^ (α - 2) * q ^ 2 *
      (Real.exp (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * τ / 1) - 1) =
      ((α : ℝ) * ((α : ℝ) - 1) / 2) * (1 - q) ^ (α - 2) * q ^ 2 *
        (Real.exp (2 * τ) - 1) := by rw [choose_two_cast hα]; norm_num
  rw [hv2] at hsum_ge
  have hpos : 0 < 1 + ((α : ℝ) * ((α : ℝ) - 1) / 2) * (1 - q) ^ (α - 2) * q ^ 2 *
      (Real.exp (2 * τ) - 1) := by
    have : 0 ≤ ((α : ℝ) * ((α : ℝ) - 1) / 2) * (1 - q) ^ (α - 2) * q ^ 2 *
        (Real.exp (2 * τ) - 1) := by rw [← hv2]; exact hterm_nonneg 2 h2_mem
    linarith
  have : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (by omega : 1 ≤ α)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by linarith)) (by positivity)

/-- Explicit small-`q` lower bound for `d₀ = 1` with `exp τ - 1` (`appen2-ts.tex:172`). -/
theorem coordSamplingTauBound_one_ge_small_q {α : ℕ} (hα : 2 ≤ α)
    {q τ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hτ : 0 ≤ τ) :
    ((α : ℝ) - 1)⁻¹ * Real.log
        (1 + ((α : ℝ) * ((α : ℝ) - 1) / 2) * (1 - q) ^ (α - 2) * q ^ 2 *
          (Real.exp τ - 1)) ≤
      coordSamplingTauBound α q τ 1 := by
  refine le_trans ?_ (coordSamplingTauBound_one_ge_small_q_two_tau hα hq0 hq1 hτ)
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hα_ge : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hcoeff : 0 ≤ ((α : ℝ) * ((α : ℝ) - 1) / 2) * (1 - q) ^ (α - 2) * q ^ 2 := by
    have : 0 ≤ (α : ℝ) - 1 := by linarith
    positivity
  have hexp_le : Real.exp τ - 1 ≤ Real.exp (2 * τ) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 1
  have hexp_nonneg : 0 ≤ Real.exp τ - 1 := sub_nonneg.mpr (Real.one_le_exp hτ)
  have hpos : 0 < 1 + ((α : ℝ) * ((α : ℝ) - 1) / 2) * (1 - q) ^ (α - 2) * q ^ 2 *
      (Real.exp τ - 1) := by positivity
  have : 0 ≤ (α : ℝ) - 1 := by linarith
  have hle : 1 + ((α : ℝ) * ((α : ℝ) - 1) / 2) * (1 - q) ^ (α - 2) * q ^ 2 * (Real.exp τ - 1) ≤
      1 + ((α : ℝ) * ((α : ℝ) - 1) / 2) * (1 - q) ^ (α - 2) * q ^ 2 *
        (Real.exp (2 * τ) - 1) := by linarith [mul_le_mul_of_nonneg_left hexp_le hcoeff]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (by positivity)

private theorem nat_choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rcases n with _ | n
    · simp
    · obtain hlt | hle := lt_or_ge (n + 1) (k + 1)
      · rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le _
      · have h2 : Nat.choose (n + 1) (k + 1) ≤ (n + 1) * Nat.choose n k := by
          rw [Nat.add_one_mul_choose_eq n k]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        exact h2.trans ((Nat.mul_le_mul_left (n + 1) (ih n)).trans
          (by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) k)))

/-- Explicit small-`q` upper bound for `d₀ = 1` when `q^{1/6} ≤ 1 / (α exp(α τ))`
(`appen2-ts.tex:155-169`). -/
theorem coordSamplingTauBound_one_le_small_q {α : ℕ} (hα : 2 ≤ α)
    {q τ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hτ : 0 ≤ τ)
    (hq_small : q ^ (1 / 6 : ℝ) ≤ 1 / ((α : ℝ) * Real.exp ((α : ℝ) * τ))) :
    coordSamplingTauBound α q τ 1 ≤
      ((α : ℝ) - 1)⁻¹ * Real.log
        (1 + ((α : ℝ) * ((α : ℝ) - 1) / 2) * q ^ 2 * (Real.exp (2 * τ) - 1) +
          (α : ℝ) * q ^ (5 / 2 : ℝ)) := by
  rw [coordSamplingTauBound, coordSamplingTauMoment_eq_one_add hα, one_div]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1q_le : 1 - q ≤ 1 := sub_le_self 1 hq0.le
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
  have hIcc2 : Finset.Icc 2 α = insert 2 (Finset.Icc 3 α) := by
    ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hpos : 0 < 1 + (∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1)) := by
    have hsum_nonneg : 0 ≤ ∑ v ∈ Finset.Icc 2 α,
        (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
          (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1) :=
      Finset.sum_nonneg fun v hv ↦ by simpa using binomial_exp_term_nonneg hv hq0.le hq1 hτ
    linarith
  rw [hIcc2, Finset.sum_insert (by simp)] at hpos ⊢
  have hv2_le : (Nat.choose α 2 : ℝ) * (1 - q) ^ (α - 2) * q ^ 2 *
      (Real.exp (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * τ / 1) - 1) ≤
      ((α : ℝ) * ((α : ℝ) - 1) / 2) * q ^ 2 * (Real.exp (2 * τ) - 1) := by
    have hpow_le : (1 - q) ^ (α - 2) ≤ 1 := pow_le_one₀ h1q h1q_le
    have htwo : (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * τ / 1) = 2 * τ := by norm_num
    rw [choose_two_cast hα, htwo]
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    have : 0 ≤ (α : ℝ) - 1 := by linarith
    have : 0 ≤ Real.exp (2 * τ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right hpow_le
      (by positivity : 0 ≤ ((α : ℝ) * ((α : ℝ) - 1) / 2) * q ^ 2 * (Real.exp (2 * τ) - 1))]
  have hterm3 : ∀ v ∈ Finset.Icc 3 α,
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1) ≤ q ^ (5 / 2 : ℝ) := by
    intro v hv; rw [Finset.mem_Icc] at hv
    have hch : (Nat.choose α v : ℝ) ≤ (α : ℝ) ^ v := by exact_mod_cast nat_choose_le_pow α v
    have hpow1 : (1 - q) ^ (α - v) ≤ 1 := pow_le_one₀ h1q h1q_le
    have hv_le_α : (v : ℝ) ≤ (α : ℝ) := by exact_mod_cast hv.2
    have hv1_le_α : (v : ℝ) - 1 ≤ (α : ℝ) := by linarith
    have hexp_le : Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1 ≤
        (Real.exp ((α : ℝ) * τ)) ^ v := by
      rw [div_one, ← Real.exp_nat_mul]
      have harg : (v : ℝ) * ((v : ℝ) - 1) * τ ≤ (v : ℝ) * ((α : ℝ) * τ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv1_le_α (by positivity)) hτ
      exact (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr harg)
    have hexp_nonneg : 0 ≤ Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1 := by
      have : 0 ≤ (v : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ v))
      exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
    have hstep1 : (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1) ≤
        (q * ((α : ℝ) * Real.exp ((α : ℝ) * τ))) ^ v := by
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul hch hpow1 (by positivity) (by positivity))
        (le_rfl : q ^ v ≤ q ^ v) (by positivity) (by positivity)) hexp_le hexp_nonneg
        (by positivity)
      exact h1.trans_eq (by rw [mul_one, ← mul_pow, ← mul_pow]; ring)
    have hq_ae : q ^ (1 / 6 : ℝ) * ((α : ℝ) * Real.exp ((α : ℝ) * τ)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (by simpa [one_div] using hq_small)
    have hq_split : q = q ^ (5 / 6 : ℝ) * q ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hq0]; norm_num
    have hstep2 : (q * ((α : ℝ) * Real.exp ((α : ℝ) * τ))) ^ v ≤ (q ^ (5 / 6 : ℝ)) ^ v := by
      have hid : (q * ((α : ℝ) * Real.exp ((α : ℝ) * τ))) ^ v =
          (q ^ (5 / 6 : ℝ)) ^ v *
            (q ^ (1 / 6 : ℝ) * ((α : ℝ) * Real.exp ((α : ℝ) * τ))) ^ v := by
        conv_lhs => rw [hq_split, mul_assoc, mul_pow]
      rw [hid]; exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hq_ae)
        (by positivity)).trans_eq (mul_one _)
    have hstep3 : (q ^ (5 / 6 : ℝ)) ^ v ≤ q ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (q ^ (5 / 6 : ℝ)) v, ← Real.rpow_mul hq0.le]
      have hv3 : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv.1
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)
    exact hstep1.trans (hstep2.trans hstep3)
  have hsum3_le : ∑ v ∈ Finset.Icc 3 α,
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1) ≤ (α : ℝ) * q ^ (5 / 2 : ℝ) := by
    have hcard_nat : (Finset.Icc 3 α).card ≤ α := by rw [Nat.card_Icc]; omega
    exact (Finset.sum_le_sum hterm3).trans
      ((by rw [Finset.sum_const, nsmul_eq_mul] :
        (∑ _v ∈ Finset.Icc 3 α, q ^ (5 / 2 : ℝ)) ≤ _).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nat) (by positivity)))
  have : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (by omega : 1 ≤ α)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by linarith)) (by positivity)

/-- Small-`q` asymptotic limit for `d₀ = 1`: as `q → 0⁺`,
`coordSamplingTauBound α q τ 1 / q² → (α / 2) (exp (2 τ) - 1)`. -/
theorem tendsto_coordSamplingTauBound_one_div_sq_zero {α : ℕ} (hα : 2 ≤ α) (τ : ℝ) :
    Tendsto (fun q : ℝ ↦ coordSamplingTauBound α q τ 1 / q ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((α : ℝ) / 2) * (Real.exp (2 * τ) - 1))) := by
  let P : ℝ → ℝ := fun q ↦ ∑ v ∈ Finset.Icc 2 α,
    (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ (v - 2) *
      (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1)
  have hP_cont : Continuous P := by unfold P; fun_prop
  have hP0 : P 0 = ((α : ℝ) * ((α : ℝ) - 1) / 2) * (Real.exp (2 * τ) - 1) := by
    dsimp [P]
    have hIcc2 : Finset.Icc 2 α = insert 2 (Finset.Icc 3 α) := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc2, Finset.sum_insert (by simp)]
    have hrest : ∑ v ∈ Finset.Icc 3 α,
        (Nat.choose α v : ℝ) * (1 - (0 : ℝ)) ^ (α - v) * (0 : ℝ) ^ (v - 2) *
          (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [Finset.mem_Icc] at hv; simp [zero_pow (by omega : v - 2 ≠ 0)]
    rw [hrest, add_zero, choose_two_cast hα]; norm_num
  let L : ℝ → ℝ := fun u ↦ if u = 0 then 1 else Real.log (1 + u) / u
  have hL_id : ∀ u : ℝ, Real.log (1 + u) = u * L u := fun u ↦ by
    dsimp [L]; split_ifs with hu
    · simp [hu]
    · exact (mul_div_cancel₀ _ hu).symm
  have hL_tendsto : Tendsto L (nhds 0) (nhds 1) := by
    have hderiv : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).log (by norm_num)
    rw [← tendsto_inf_principal_nhds_iff_of_forall_eq (s := ({0} : Set ℝ)ᶜ) (by simp [L]),
      ← nhdsWithin]
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [Set.mem_compl_singleton_iff] at hu; simp [L, hu, smul_eq_mul, div_eq_inv_mul]
  have hu_tendsto : Tendsto (fun q : ℝ ↦ q ^ 2 * P q) (nhds 0) (nhds 0) := by
    have hq2 : Tendsto (fun q : ℝ ↦ q ^ 2) (nhds 0) (nhds 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    simpa using hq2.mul (hP_cont.tendsto 0)
  have hα1_ne : (α : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  have hprod_tendsto :
      Tendsto (fun q : ℝ ↦ ((α : ℝ) - 1)⁻¹ * (P q * L (q ^ 2 * P q)))
        (nhds 0) (nhds (((α : ℝ) / 2) * (Real.exp (2 * τ) - 1))) := by
    have h1 := (tendsto_const_nhds (x := ((α : ℝ) - 1)⁻¹)).mul
      ((hP_cont.tendsto 0).mul (hL_tendsto.comp hu_tendsto))
    have hval : ((α : ℝ) - 1)⁻¹ * (P 0 * 1) = ((α : ℝ) / 2) * (Real.exp (2 * τ) - 1) := by
      rw [hP0, mul_one]; field_simp [hα1_ne]
    rwa [hval] at h1
  refine (hprod_tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq_ne : q ≠ 0 := (Set.mem_Ioi.mp hq).ne'
  dsimp [coordSamplingTauBound]; rw [coordSamplingTauMoment_eq_one_add hα, one_div]
  have hsum_eq : (∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1)) = q ^ 2 * P q := by
    dsimp [P]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_Icc] at hv
    have hv_eq : q ^ v = q ^ 2 * q ^ (v - 2) := by
      conv_lhs => rw [← Nat.add_sub_of_le hv.1, pow_add]
    rw [hv_eq]; ring
  rw [hsum_eq, hL_id (q ^ 2 * P q)]; field_simp [hq_ne]

/-- Large-`q` logarithmic lower bound for `d₀ = 1` when `α (α - 1) τ ≥ 2` (`appen2-ts.tex:180-181`):
`coordSamplingTauBound α q τ 1 ≥ (α - 1)⁻¹ log(1 + (1 / 2) (q exp((α - 1) τ))^α)`. -/
theorem coordSamplingTauBound_one_ge_large_q_log {α : ℕ} (hα : 2 ≤ α)
    {q τ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hτ : 0 ≤ τ)
    (hατ : 2 ≤ (α : ℝ) * ((α : ℝ) - 1) * τ) :
    ((α : ℝ) - 1)⁻¹ * Real.log (1 + (1 / 2 : ℝ) * (q * Real.exp (((α : ℝ) - 1) * τ)) ^ α) ≤
      coordSamplingTauBound α q τ 1 := by
  rw [coordSamplingTauBound, coordSamplingTauMoment_eq_one_add hα, one_div ((α : ℝ) - 1)]
  have hterm_nonneg : ∀ v ∈ Finset.Icc 2 α,
      0 ≤ (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * τ / 1) - 1) :=
    fun v hv ↦ by simpa using binomial_exp_term_nonneg hv hq0 hq1 hτ
  have hsum_ge := Finset.single_le_sum hterm_nonneg (Finset.mem_Icc.mpr ⟨hα, le_rfl⟩)
  have hα_term : (Nat.choose α α : ℝ) * (1 - q) ^ (α - α) * q ^ α *
      (Real.exp ((α : ℝ) * ((α : ℝ) - 1) * τ / 1) - 1) =
      q ^ α * (Real.exp ((α : ℝ) * ((α : ℝ) - 1) * τ) - 1) := by simp
  rw [hα_term] at hsum_ge
  have hexp_half : (1 / 2 : ℝ) * Real.exp ((α : ℝ) * ((α : ℝ) - 1) * τ) ≤
      Real.exp ((α : ℝ) * ((α : ℝ) - 1) * τ) - 1 := by
    linarith [Real.add_one_le_exp ((α : ℝ) * ((α : ℝ) - 1) * τ)]
  have hpow_exp : (q * Real.exp (((α : ℝ) - 1) * τ)) ^ α =
      q ^ α * Real.exp ((α : ℝ) * ((α : ℝ) - 1) * τ) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hterm_ge : (1 / 2 : ℝ) * (q * Real.exp (((α : ℝ) - 1) * τ)) ^ α ≤
      q ^ α * (Real.exp ((α : ℝ) * ((α : ℝ) - 1) * τ) - 1) := by
    rw [hpow_exp]; nlinarith [mul_le_mul_of_nonneg_left hexp_half (by positivity : 0 ≤ q ^ α)]
  have : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (by omega : 1 ≤ α)
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (add_le_add_right (hterm_ge.trans hsum_ge) 1)) (by positivity)

/-- Explicit `Ω(α τ)` lower bound for `d₀ = 1` in the large-`q` regime when `α (α - 1) τ ≥ 2`
and `q ≥ 1 / exp((α - 1) τ / 2)` (`appen2-ts.tex:175-186`):
`coordSamplingTauBound α q τ 1 ≥ ((1 - log 2) / 2) (α τ)`. -/
theorem coordSamplingTauBound_one_ge_large_q {α : ℕ} (hα : 2 ≤ α)
    {q τ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hτ : 0 ≤ τ)
    (hατ : 2 ≤ (α : ℝ) * ((α : ℝ) - 1) * τ)
    (hq_large : 1 / Real.exp (((α : ℝ) - 1) * τ / 2) ≤ q) :
    ((1 - Real.log 2) / 2) * ((α : ℝ) * τ) ≤ coordSamplingTauBound α q τ 1 := by
  refine le_trans ?_ (coordSamplingTauBound_one_ge_large_q_log hα hq0 hq1 hτ hατ)
  have hα_ge : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hα1_pos : 0 < (α : ℝ) - 1 := by linarith
  have hq_exp : Real.exp (((α : ℝ) - 1) * τ / 2) ≤ q * Real.exp (((α : ℝ) - 1) * τ) := by
    have h1 := mul_le_mul_of_nonneg_right hq_large (Real.exp_pos (((α : ℝ) - 1) * τ)).le
    have hexp_div : 1 / Real.exp (((α : ℝ) - 1) * τ / 2) * Real.exp (((α : ℝ) - 1) * τ) =
        Real.exp (((α : ℝ) - 1) * τ / 2) := by
      rw [one_div_mul_eq_div, ← Real.exp_sub]; congr 1; ring
    rwa [hexp_div] at h1
  have hpow_ge : Real.exp ((α : ℝ) * ((α : ℝ) - 1) * τ / 2) ≤
      (q * Real.exp (((α : ℝ) - 1) * τ)) ^ α := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hq_exp α
    rw [← Real.exp_nat_mul] at h1
    exact (le_of_eq (by ring_nf)).trans h1
  have harg_ge : (1 / 2 : ℝ) * Real.exp ((α : ℝ) * ((α : ℝ) - 1) * τ / 2) ≤
      1 + (1 / 2 : ℝ) * (q * Real.exp (((α : ℝ) - 1) * τ)) ^ α := by
    linarith [mul_le_mul_of_nonneg_left hpow_ge (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hlog_ge : (α : ℝ) * ((α : ℝ) - 1) * τ / 2 - Real.log 2 ≤
      Real.log (1 + (1 / 2 : ℝ) * (q * Real.exp (((α : ℝ) - 1) * τ)) ^ α) := by
    have h1 := Real.log_le_log (by positivity) harg_ge
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at h1
    linarith
  have hdiv_ge := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hα1_pos.le)
  have hinv_le : ((α : ℝ) - 1)⁻¹ ≤ (α : ℝ) * τ / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hα1_pos (by norm_num)]; linarith
  have hlog2_le : ((α : ℝ) - 1)⁻¹ * Real.log 2 ≤ (Real.log 2 / 2) * ((α : ℝ) * τ) :=
    (mul_le_mul_of_nonneg_right hinv_le (Real.log_nonneg (by norm_num))).trans_eq (by ring)
  have hcancel : ((α : ℝ) - 1)⁻¹ * ((α : ℝ) * ((α : ℝ) - 1) * τ / 2 - Real.log 2) =
      (α : ℝ) * τ / 2 - ((α : ℝ) - 1)⁻¹ * Real.log 2 := by
    rw [mul_sub]; congr 1; field_simp [hα1_pos.ne']
  linarith

end Papers.arxiv_2309_02672
