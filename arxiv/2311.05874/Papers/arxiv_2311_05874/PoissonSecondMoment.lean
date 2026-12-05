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

public import TauCeti.Probability.Distributions.Poisson.Transforms

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Poisson Second-Moment Bounds for Database Detection

Spectral series definitions, binomial and logarithmic analytic inequalities, the Poisson cycle
product bound (`lem_PoisSecond`), asymptotic convergence to `1` (`tendsto_poissonMomentBound_one`,
`eventually_le_poissonMomentBound_tendsto_one`), and the finite-cycle tail product bound
(`prod_Icc_eigPowSum_le_exp_of_sum_le`) used in the lower-bound analysis of database correlation
detection.

## Main declarations

* `Papers.arxiv_2311_05874.eigPowSum`, `Papers.arxiv_2311_05874.spectralRatioSum`,
  `Papers.arxiv_2311_05874.spectralNegLogSum`, `Papers.arxiv_2311_05874.poissonMomentBound`:
  spectral power sums $g_k = \sum_{i \in \mathbb{N}} \lambda_i^{2k}$, spectral ratio sum
  $\sum_{i \ge 1} \lambda_i^2 / (1 - \lambda_i^2)$, negative log-determinant sum
  $-\sum_{i \ge 1} \log(1 - \lambda_i^2)$, and the Poisson second-moment upper bound
  $\mathcal{B}_{n,d}(\boldsymbol{\lambda})$.
* `Papers.arxiv_2311_05874.summable_eigPow`, `Papers.arxiv_2311_05874.one_le_eigPowSum`,
  `Papers.arxiv_2311_05874.eigPowSum_eq_one_add_tsum`,
  `Papers.arxiv_2311_05874.antitone_eigPowSum`,
  `Papers.arxiv_2311_05874.summable_spectralRatioSum`,
  `Papers.arxiv_2311_05874.summable_spectralNegLogSum`,
  `Papers.arxiv_2311_05874.spectralNegLogSum_nonneg`,
  `Papers.arxiv_2311_05874.spectralRatioSum_nonneg`,
  `Papers.arxiv_2311_05874.spectralNegLogSum_le_spectralRatioSum`: summability, monotonicity,
  and comparison API under `Summable (fun i ↦ lam i ^ 2)` and the unit-disk guard
  `∀ i, lam (i + 1) ^ 2 < 1`.
* `Papers.arxiv_2311_05874.one_add_pow_le_binomial_quad_tail`,
  `Papers.arxiv_2311_05874.neg_log_one_sub_mul_le`,
  `Papers.arxiv_2311_05874.sum_inv_mul_sq_eigPowSum_tail_le`: binomial quadratic remainder
  bound valid for all `x ≥ 0` and `d ≥ 1`, logarithmic sub-multiplicativity on `[0, 1)`, and
  quadratic tail cycle bound.
* `Papers.arxiv_2311_05874.poissPermLaw`,
  `Papers.arxiv_2311_05874.integral_exp_mul_log_eigPowSum_poissPermLaw`,
  `Papers.arxiv_2311_05874.lem_PoisSecond_d_one`, `Papers.arxiv_2311_05874.lem_PoisSecond`,
  `Papers.arxiv_2311_05874.lem_PoisSecond_le_poissonMomentBound`,
  `Papers.arxiv_2311_05874.tendsto_poissonMomentBound_one`,
  `Papers.arxiv_2311_05874.eventually_le_poissonMomentBound_tendsto_one`: product Poisson
  cycle-count measure $\bigotimes_{k=1}^m \mathrm{Poisson}(k^{-1})$, exact MGF identity,
  Poissonized second-moment upper bounds for $d = 1$ and $d \ge 1$, and asymptotic convergence to
  $1$.
* `Papers.arxiv_2311_05874.prod_Icc_eigPowSum_le_exp_of_sum_le`,
  `Papers.arxiv_2311_05874.prod_Icc_one_eigPowSum_le_exp_of_sum_le`: tail product bound over
  cycle lengths `m ≤ k ≤ n` and specialization `m = 1`.
* `Papers.arxiv_2311_05874.witnessLam`,
  `Papers.arxiv_2311_05874.witness_poissonMomentBound_two`,
  `Papers.arxiv_2311_05874.witness_lem_PoisSecond_two`: concrete numerical witness on finitely
  supported eigenvalues `(1, 1/2, 0, ...)`.

## Source correspondence

* `main.tex` (`arXiv:2311.05874v1`):
  - `line 593`: `eigPowSum`.
  - `\label{lem:PoisSecond}` (`lines 637–709`): `poissPermLaw`,
    `integral_exp_mul_log_eigPowSum_poissPermLaw`, `lem_PoisSecond_d_one`, `lem_PoisSecond`,
    `lem_PoisSecond_le_poissonMomentBound`, `poissonMomentBound`,
    `tendsto_poissonMomentBound_one`, `eventually_le_poissonMomentBound_tendsto_one`.
  - `\label{eq:bound-Dconst2}` (`lines 714–718`) and `\label{eq:tailBoundGen}`
    (`lines 740–751`): `prod_Icc_eigPowSum_le_exp_of_sum_le`,
    `prod_Icc_one_eigPowSum_le_exp_of_sum_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2311_05874

/-! ### 1. Spectral series definitions and summability API -/

/-- The `2 * k`-th spectral power sum $g_k = \sum_{i \in \mathbb{N}} \lambda_i^{2k}$. -/
noncomputable def eigPowSum (lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' i : ℕ, lam i ^ (2 * k)

/-- Definitional unfolding of `eigPowSum`. -/
theorem eigPowSum_def (lam : ℕ → ℝ) (k : ℕ) :
    eigPowSum lam k = ∑' i : ℕ, lam i ^ (2 * k) := rfl

@[simp, grind =]
theorem eigPowSum_zero_seq {k : ℕ} (hk : 1 ≤ k) : eigPowSum 0 k = 0 := by
  simp [eigPowSum, zero_pow (by omega : 2 * k ≠ 0)]

private lemma eigPow_nonneg (lam : ℕ → ℝ) (k i : ℕ) : 0 ≤ lam i ^ (2 * k) := by
  rw [mul_comm, pow_mul]
  positivity

/-- Every spectral power sum `eigPowSum lam k` is nonnegative. -/
theorem eigPowSum_nonneg (lam : ℕ → ℝ) (k : ℕ) : 0 ≤ eigPowSum lam k :=
  tsum_nonneg fun i ↦ eigPow_nonneg lam k i

private lemma pow_two_mul_le_one {x : ℝ} (hx : x ^ 2 ≤ 1) (m : ℕ) : x ^ (2 * m) ≤ 1 := by
  rw [pow_mul]
  exact pow_le_one₀ (sq_nonneg x) hx

/-- If `lam i ^ 2` is summable and `|lam i| ≤ 1` for all `i`, then `lam i ^ (2 * k)` is summable
for every `k ≥ 1`. -/
theorem summable_eigPow {lam : ℕ → ℝ} (hsum : Summable fun i : ℕ ↦ lam i ^ 2)
    (hle : ∀ i : ℕ, |lam i| ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun i : ℕ ↦ lam i ^ (2 * k) := by
  refine .of_nonneg_of_le (fun i ↦ eigPow_nonneg lam k i) (fun i ↦ ?_) hsum
  have hsq_le : lam i ^ 2 ≤ 1 := by
    rw [← sq_abs (lam i)]
    nlinarith [abs_nonneg (lam i), hle i]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [mul_add, mul_one, pow_add]
  exact mul_le_of_le_one_left (sq_nonneg (lam i)) (pow_two_mul_le_one hsq_le m)

/-- Tail summability of `lam (i + 1) ^ (2 * k)` for `k ≥ 1`. -/
theorem summable_eigPow_tail {lam : ℕ → ℝ} (hsum : Summable fun i : ℕ ↦ lam i ^ 2)
    (hle : ∀ i : ℕ, |lam i| ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun i : ℕ ↦ lam (i + 1) ^ (2 * k) :=
  (summable_eigPow hsum hle hk).comp_injective Nat.succ_injective

/-- Splitting the `i = 0` term off a summable `eigPowSum`. -/
theorem eigPowSum_eq_zero_add {lam : ℕ → ℝ} {k : ℕ}
    (hs : Summable fun i : ℕ ↦ lam i ^ (2 * k)) :
    eigPowSum lam k = lam 0 ^ (2 * k) + ∑' i : ℕ, lam (i + 1) ^ (2 * k) := by
  rw [eigPowSum, hs.tsum_eq_zero_add]

/-- When `lam 0 = 1` and the series is summable,
`eigPowSum lam k = 1 + ∑' i, lam (i + 1) ^ (2 * k)`. -/
theorem eigPowSum_eq_one_add_tsum {lam : ℕ → ℝ} {k : ℕ} (h0 : lam 0 = 1)
    (hs : Summable fun i : ℕ ↦ lam i ^ (2 * k)) :
    eigPowSum lam k = 1 + ∑' i : ℕ, lam (i + 1) ^ (2 * k) := by
  rw [eigPowSum_eq_zero_add hs, h0, one_pow]

/-- When `lam 0 = 1` and the series is summable, `1 ≤ eigPowSum lam k`. -/
theorem one_le_eigPowSum {lam : ℕ → ℝ} {k : ℕ} (h0 : lam 0 = 1)
    (hs : Summable fun i : ℕ ↦ lam i ^ (2 * k)) :
    1 ≤ eigPowSum lam k := by
  rw [eigPowSum_eq_one_add_tsum h0 hs]
  exact le_add_of_nonneg_right (tsum_nonneg fun i ↦ eigPow_nonneg lam k (i + 1))

/-- For `1 ≤ k ≤ k'`, the spectral power sum decreases: `eigPowSum lam k' ≤ eigPowSum lam k`. -/
theorem antitone_eigPowSum {lam : ℕ → ℝ} (hsum : Summable fun i : ℕ ↦ lam i ^ 2)
    (hle : ∀ i : ℕ, |lam i| ≤ 1) {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') :
    eigPowSum lam k' ≤ eigPowSum lam k := by
  have hsk := summable_eigPow hsum hle hk
  have hsk' := summable_eigPow hsum hle (hk.trans hkk')
  refine hsk'.tsum_le_tsum (fun i ↦ ?_) hsk
  have hsq_le : lam i ^ 2 ≤ 1 := by
    rw [← sq_abs (lam i)]
    nlinarith [abs_nonneg (lam i), hle i]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  rw [mul_add, pow_add]
  exact mul_le_of_le_one_right (eigPow_nonneg lam k i) (pow_two_mul_le_one hsq_le m)

/-- The spectral ratio sum $\sum_{i \ge 1} \frac{\lambda_i^2}{1 - \lambda_i^2}$. -/
noncomputable def spectralRatioSum (lam : ℕ → ℝ) : ℝ :=
  ∑' i : ℕ, lam (i + 1) ^ 2 / (1 - lam (i + 1) ^ 2)

/-- Definitional unfolding of `spectralRatioSum`. -/
theorem spectralRatioSum_def (lam : ℕ → ℝ) :
    spectralRatioSum lam = ∑' i : ℕ, lam (i + 1) ^ 2 / (1 - lam (i + 1) ^ 2) := rfl

@[simp, grind =]
theorem spectralRatioSum_zero : spectralRatioSum 0 = 0 := by
  simp [spectralRatioSum]

/-- The spectral negative logarithm sum $-\sum_{i \ge 1} \log(1 - \lambda_i^2)$. -/
noncomputable def spectralNegLogSum (lam : ℕ → ℝ) : ℝ :=
  ∑' i : ℕ, -Real.log (1 - lam (i + 1) ^ 2)

/-- Definitional unfolding of `spectralNegLogSum`. -/
theorem spectralNegLogSum_def (lam : ℕ → ℝ) :
    spectralNegLogSum lam = ∑' i : ℕ, -Real.log (1 - lam (i + 1) ^ 2) := rfl

@[simp, grind =]
theorem spectralNegLogSum_zero : spectralNegLogSum 0 = 0 := by
  simp [spectralNegLogSum]

private lemma spectralRatioTerm_nonneg {lam : ℕ → ℝ} (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1)
    (i : ℕ) : 0 ≤ lam (i + 1) ^ 2 / (1 - lam (i + 1) ^ 2) :=
  div_nonneg (sq_nonneg _) (sub_pos.mpr (hlt i)).le

private lemma spectralNegLogTerm_nonneg {lam : ℕ → ℝ} (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1)
    (i : ℕ) : 0 ≤ -Real.log (1 - lam (i + 1) ^ 2) := by
  have hpos : 0 < 1 - lam (i + 1) ^ 2 := sub_pos.mpr (hlt i)
  have hle : 1 - lam (i + 1) ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
  exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle)

private lemma neg_log_one_sub_le_div {u : ℝ} (hu : u < 1) :
    -Real.log (1 - u) ≤ u / (1 - u) := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hdiv : (1 - u)⁻¹ - 1 = u / (1 - u) := by
    field_simp [hpos.ne']
    ring
  linarith

/-- Under `Summable (fun i ↦ lam i ^ 2)` and `∀ i, lam (i + 1) ^ 2 < 1`, the spectral ratio
terms `lam (i + 1) ^ 2 / (1 - lam (i + 1) ^ 2)` are summable. -/
theorem summable_spectralRatioSum {lam : ℕ → ℝ} (hsum : Summable fun i : ℕ ↦ lam i ^ 2)
    (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) :
    Summable fun i : ℕ ↦ lam (i + 1) ^ 2 / (1 - lam (i + 1) ^ 2) := by
  have htail : Summable fun i : ℕ ↦ lam (i + 1) ^ 2 :=
    hsum.comp_injective Nat.succ_injective
  have htend : Tendsto (fun i : ℕ ↦ lam (i + 1) ^ 2) atTop (𝓝 0) :=
    htail.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i : ℕ, δ ≤ 1 - lam (i + 1) ^ 2 := by
    by_cases hN0 : N = 0
    · refine ⟨1 / 2, by norm_num, fun i ↦ ?_⟩
      have hi : lam (i + 1) ^ 2 < 1 / 2 := hN i (by omega)
      linarith
    · let S := Finset.range N
      have hSne : S.Nonempty := Finset.nonempty_range_iff.mpr hN0
      let m := S.inf' hSne fun i ↦ 1 - lam (i + 1) ^ 2
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        exact fun i _ ↦ sub_pos.mpr (hlt i)
      refine ⟨min (1 / 2) m, lt_min (by norm_num) hm_pos, fun i ↦ ?_⟩
      by_cases hi : i < N
      · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hi))
      · have hlt_half : lam (i + 1) ^ 2 < 1 / 2 := hN i (Nat.le_of_not_lt hi)
        exact (min_le_left _ _).trans (by linarith)
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ
  refine .of_nonneg_of_le (spectralRatioTerm_nonneg hlt) (fun i ↦ ?_) (htail.div_const δ)
  exact div_le_div_of_nonneg_left (sq_nonneg _) hδ_pos (hδ_le i)

/-- Under `Summable (fun i ↦ lam i ^ 2)` and `∀ i, lam (i + 1) ^ 2 < 1`, the spectral negative
logarithm terms `-Real.log (1 - lam (i + 1) ^ 2)` are summable. -/
theorem summable_spectralNegLogSum {lam : ℕ → ℝ} (hsum : Summable fun i : ℕ ↦ lam i ^ 2)
    (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) :
    Summable fun i : ℕ ↦ -Real.log (1 - lam (i + 1) ^ 2) :=
  .of_nonneg_of_le (spectralNegLogTerm_nonneg hlt)
    (fun i ↦ neg_log_one_sub_le_div (hlt i)) (summable_spectralRatioSum hsum hlt)

/-- Every term of `spectralRatioSum` is nonnegative under `∀ i, lam (i + 1) ^ 2 < 1`. -/
theorem spectralRatioSum_nonneg {lam : ℕ → ℝ} (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) :
    0 ≤ spectralRatioSum lam :=
  tsum_nonneg (spectralRatioTerm_nonneg hlt)

/-- Every term of `spectralNegLogSum` is nonnegative under `∀ i, lam (i + 1) ^ 2 < 1`. -/
theorem spectralNegLogSum_nonneg {lam : ℕ → ℝ} (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) :
    0 ≤ spectralNegLogSum lam :=
  tsum_nonneg (spectralNegLogTerm_nonneg hlt)

/-- Comparison between negative log-determinant sum and spectral ratio sum:
`spectralNegLogSum lam ≤ spectralRatioSum lam`. -/
theorem spectralNegLogSum_le_spectralRatioSum {lam : ℕ → ℝ}
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) :
    spectralNegLogSum lam ≤ spectralRatioSum lam :=
  (summable_spectralNegLogSum hsum hlt).tsum_le_tsum
    (fun i ↦ neg_log_one_sub_le_div (hlt i)) (summable_spectralRatioSum hsum hlt)

/-- The tail squared eigenvalue sum is bounded above by `spectralRatioSum lam`. -/
theorem tsum_tail_sq_le_spectralRatioSum {lam : ℕ → ℝ} (hsum : Summable fun i : ℕ ↦ lam i ^ 2)
    (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) :
    (∑' i : ℕ, lam (i + 1) ^ 2) ≤ spectralRatioSum lam := by
  have htail : Summable fun i : ℕ ↦ lam (i + 1) ^ 2 :=
    hsum.comp_injective Nat.succ_injective
  refine htail.tsum_le_tsum (fun i ↦ ?_) (summable_spectralRatioSum hsum hlt)
  have hpos : 0 < 1 - lam (i + 1) ^ 2 := sub_pos.mpr (hlt i)
  have hle1 : 1 - lam (i + 1) ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
  exact (le_div_iff₀ hpos).mpr (mul_le_of_le_one_right (sq_nonneg _) hle1)

/-- The upper bound $\mathcal{B}_{n,d}(\boldsymbol{\lambda})$ from the Poissonized second-moment
estimate, defined with real exponent `(d : ℝ) - 2` so `d = 1` does not truncate `1 - 2` to `0`. -/
noncomputable def poissonMomentBound (d : ℕ) (lam : ℕ → ℝ) : ℝ :=
  Real.exp ((d : ℝ) * spectralRatioSum lam +
    (eigPowSum lam 1) ^ ((d : ℝ) - 2) * ((d : ℝ) * spectralRatioSum lam) ^ 2)

/-- Definitional unfolding of `poissonMomentBound`. -/
theorem poissonMomentBound_def (d : ℕ) (lam : ℕ → ℝ) :
    poissonMomentBound d lam =
      Real.exp ((d : ℝ) * spectralRatioSum lam +
        (eigPowSum lam 1) ^ ((d : ℝ) - 2) * ((d : ℝ) * spectralRatioSum lam) ^ 2) := rfl

@[simp, grind =]
theorem poissonMomentBound_zero (lam : ℕ → ℝ) : poissonMomentBound 0 lam = 1 := by
  simp [poissonMomentBound]

/-! ### 2. Algebraic and analytic inequalities -/

/-- Binomial quadratic-tail bound: for all `x ≥ 0` and `d ≥ 1`,
`(1 + x) ^ d ≤ 1 + d * x + (d * (d - 1) / 2) * (1 + x) ^ ((d : ℝ) - 2) * x ^ 2`. -/
theorem one_add_pow_le_binomial_quad_tail {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    (1 + x) ^ d ≤
      1 + (d : ℝ) * x + ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + x) ^ ((d : ℝ) - 2) * x ^ 2 := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · norm_num
  · have hd2' : 2 ≤ d := hd2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd2'
    have hcast : ((k + 2 : ℕ) : ℝ) - 2 = (k : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_natCast]
    have hbin1 : (1 + x) ^ (k + 2) =
        1 + ((k + 2 : ℕ) : ℝ) * x +
          ∑ m ∈ Finset.range (k + 1), ((k + 2).choose (m + 2) : ℝ) * x ^ (m + 2) := by
      rw [add_comm 1 x, add_pow]
      simp only [one_pow, mul_one]
      have hs0 := Finset.sum_range_succ' (fun j ↦ x ^ j * ((k + 2).choose j : ℝ)) (k + 2)
      have hs1 := Finset.sum_range_succ' (fun j ↦ x ^ (j + 1) * ((k + 2).choose (j + 1) : ℝ))
        (k + 1)
      rw [hs0, hs1]
      simp only [zero_add, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.cast_one, mul_one]
      have hcongr : ∑ j ∈ Finset.range (k + 1),
          x ^ (j + 1 + 1) * ((k + 2).choose (j + 1 + 1) : ℝ) =
          ∑ m ∈ Finset.range (k + 1), ((k + 2).choose (m + 2) : ℝ) * x ^ (m + 2) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      rw [hcongr]
      push_cast
      ring
    have hbin2 : (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2) * (1 + x) ^ k * x ^ 2 =
        ∑ m ∈ Finset.range (k + 1),
          (((k + 2 : ℕ) : ℝ) * (k + 1 : ℝ) / 2 * (k.choose m : ℝ)) * x ^ (m + 2) := by
      rw [add_comm 1 x, add_pow]
      simp only [one_pow, mul_one, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      push_cast
      rw [pow_add]
      ring
    rw [hbin1, hbin2]
    gcongr with m _
    have hchoose : 2 * (k + 2).choose (m + 2) ≤ (k + 2) * (k + 1) * k.choose m := by
      have h1 := Nat.add_one_mul_choose_eq (k + 1) (m + 1)
      have h2 := Nat.add_one_mul_choose_eq k m
      have hmul : (m + 1) * ((k + 2).choose (m + 2) * (m + 2)) =
          (k + 2) * (k + 1) * k.choose m := by
        calc (m + 1) * ((k + 2).choose (m + 2) * (m + 2))
            = (m + 1) * ((k + 2) * (k + 1).choose (m + 1)) := by rw [← h1]
          _ = (k + 2) * ((k + 1).choose (m + 1) * (m + 1)) := by ring
          _ = (k + 2) * ((k + 1) * k.choose m) := by rw [← h2]
          _ = (k + 2) * (k + 1) * k.choose m := by ring
      have hle2 : 2 ≤ (m + 1) * (m + 2) := by nlinarith
      calc 2 * (k + 2).choose (m + 2)
          ≤ (m + 1) * (m + 2) * (k + 2).choose (m + 2) := Nat.mul_le_mul_right _ hle2
        _ = (m + 1) * ((k + 2).choose (m + 2) * (m + 2)) := by ring
        _ = (k + 2) * (k + 1) * k.choose m := hmul
    have hchooseR : (2 : ℝ) * ((k + 2).choose (m + 2) : ℝ) ≤
        ((k + 2 : ℕ) : ℝ) * (k + 1 : ℝ) * (k.choose m : ℝ) := by
      exact_mod_cast hchoose
    linarith

/-- Logarithmic sub-multiplicativity on `[0, 1)`:
`-Real.log (1 - x * y) ≤ (-Real.log (1 - x)) * (-Real.log (1 - y))`. -/
theorem neg_log_one_sub_mul_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    -Real.log (1 - x * y) ≤ (-Real.log (1 - x)) * (-Real.log (1 - y)) := by
  let f : ℝ → ℝ := fun t ↦ (-Real.log (1 - t)) * (-Real.log (1 - y)) + Real.log (1 - t * y)
  have hsub_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < 1 - t * y := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := ht.2
    nlinarith
  have hcont : ContinuousOn f (Set.Ico 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ -Real.log (1 - t)) (Set.Ico 0 1) := by
      refine ContinuousOn.neg (ContinuousOn.log (continuousOn_const.sub continuousOn_id) ?_)
      intro t ht
      exact (sub_pos.mpr ht.2).ne'
    have h2 : ContinuousOn (fun t : ℝ ↦ Real.log (1 - t * y)) (Set.Ico 0 1) := by
      refine ContinuousOn.log (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) ?_
      intro t ht
      exact (hsub_pos t ht).ne'
    exact (h1.mul continuousOn_const).add h2
  have hderiv : ∀ t ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt f
        ((-Real.log (1 - y)) / (1 - t) - y / (1 - t * y))
        (interior (Set.Ico (0 : ℝ) 1)) t := by
    intro t ht
    rw [interior_Ico] at ht
    have ht1 : t < 1 := ht.2
    have hpos1 : 0 < 1 - t := sub_pos.mpr ht1
    have hpos2 : 0 < 1 - t * y := hsub_pos t ⟨ht.1.le, ht1⟩
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have hd1' : HasDerivAt (fun u : ℝ ↦ -Real.log (1 - u)) (1 / (1 - t)) t := by
      simpa [Pi.neg_def, neg_div, neg_neg, one_div] using (hd1.log hpos1.ne').neg
    have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - u * y) (-y) t := by
      simpa using ((hasDerivAt_id t).mul_const y).const_sub (1 : ℝ)
    have hd2' : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u * y)) (-y / (1 - t * y)) t :=
      hd2.log hpos2.ne'
    have hdsum := (hd1'.mul_const (-Real.log (1 - y))).add hd2'
    convert hdsum.hasDerivWithinAt using 1
    ring
  have hnonneg : ∀ t ∈ interior (Set.Ico (0 : ℝ) 1),
      0 ≤ (-Real.log (1 - y)) / (1 - t) - y / (1 - t * y) := by
    intro t ht
    rw [interior_Ico] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hpos1 : 0 < 1 - t := sub_pos.mpr ht1
    have hpos2 : 0 < 1 - t * y := hsub_pos t ⟨ht0.le, ht1⟩
    have hlog_y : y ≤ -Real.log (1 - y) := by
      have := Real.log_le_sub_one_of_pos (sub_pos.mpr hy1)
      linarith
    have h1 : y / (1 - t * y) ≤ y / (1 - t) := by
      apply div_le_div_of_nonneg_left hy0 hpos1
      nlinarith
    have h2 : y / (1 - t) ≤ (-Real.log (1 - y)) / (1 - t) :=
      div_le_div_of_nonneg_right hlog_y hpos1.le
    linarith
  have hmono : MonotoneOn f (Set.Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hcont hderiv hnonneg
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

private lemma summable_eigPow_tail_of_lt {lam : ℕ → ℝ} (hsum : Summable fun i : ℕ ↦ lam i ^ 2)
    (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun i : ℕ ↦ lam (i + 1) ^ (2 * k) := by
  refine .of_nonneg_of_le (fun i ↦ eigPow_nonneg lam k (i + 1)) (fun i ↦ ?_)
    (hsum.comp_injective Nat.succ_injective)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [mul_add, mul_one, pow_add]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_two_mul_le_one (hlt i).le r)

/-- Quadratic cycle tail bound:
`∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * (∑' i, lam (i + 1) ^ (2 * k)) ^ 2 ≤ (spectralNegLogSum lam) ^ 2`.
-/
theorem sum_inv_mul_sq_eigPowSum_tail_le {lam : ℕ → ℝ} (m : ℕ)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * (∑' i : ℕ, lam (i + 1) ^ (2 * k)) ^ 2 ≤
      (spectralNegLogSum lam) ^ 2 := by
  have htail_sum : ∀ k ∈ Finset.Icc 1 m, Summable fun i : ℕ ↦ lam (i + 1) ^ (2 * k) :=
    fun k hk ↦ summable_eigPow_tail_of_lt hsum hlt (Finset.mem_Icc.mp hk).1
  have hprod_sum : ∀ k ∈ Finset.Icc 1 m,
      Summable fun p : ℕ × ℕ ↦
        (k : ℝ)⁻¹ * (lam (p.1 + 1) ^ 2 * lam (p.2 + 1) ^ 2) ^ k := by
    intro k hk
    have hs := htail_sum k hk
    have hsn : Summable fun i : ℕ ↦ ‖lam (i + 1) ^ (2 * k)‖ := by
      simpa [Real.norm_of_nonneg (eigPow_nonneg lam k (_ + 1))] using hs
    have hm := (summable_mul_of_summable_norm hsn hsn).mul_left (k : ℝ)⁻¹
    refine hm.congr fun p ↦ ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
  have hsq_eq : ∀ k ∈ Finset.Icc 1 m,
      (k : ℝ)⁻¹ * (∑' i : ℕ, lam (i + 1) ^ (2 * k)) ^ 2 =
        ∑' p : ℕ × ℕ, (k : ℝ)⁻¹ * (lam (p.1 + 1) ^ 2 * lam (p.2 + 1) ^ 2) ^ k := by
    intro k hk
    have hs := htail_sum k hk
    have hsn : Summable fun i : ℕ ↦ ‖lam (i + 1) ^ (2 * k)‖ := by
      simpa [Real.norm_of_nonneg (eigPow_nonneg lam k (_ + 1))] using hs
    rw [sq, tsum_mul_tsum_of_summable_norm hsn hsn, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
  rw [Finset.sum_congr rfl hsq_eq, ← Summable.tsum_finsetSum hprod_sum]
  have hneg_sum : Summable fun i : ℕ ↦ -Real.log (1 - lam (i + 1) ^ 2) :=
    summable_spectralNegLogSum hsum hlt
  have hneg_norm : Summable fun i : ℕ ↦ ‖-Real.log (1 - lam (i + 1) ^ 2)‖ := by
    simpa [Real.norm_of_nonneg (spectralNegLogTerm_nonneg hlt _)] using hneg_sum
  have hneg_prod :
      Summable fun p : ℕ × ℕ ↦
        (-Real.log (1 - lam (p.1 + 1) ^ 2)) * (-Real.log (1 - lam (p.2 + 1) ^ 2)) :=
    summable_mul_of_summable_norm hneg_norm hneg_norm
  have hLHS_sum :
      Summable fun p : ℕ × ℕ ↦
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * (lam (p.1 + 1) ^ 2 * lam (p.2 + 1) ^ 2) ^ k :=
    summable_sum hprod_sum
  have hsq_rhs :
      (spectralNegLogSum lam) ^ 2 =
        ∑' p : ℕ × ℕ,
          (-Real.log (1 - lam (p.1 + 1) ^ 2)) * (-Real.log (1 - lam (p.2 + 1) ^ 2)) := by
    rw [spectralNegLogSum, sq, tsum_mul_tsum_of_summable_norm hneg_norm hneg_norm]
  rw [hsq_rhs]
  refine hLHS_sum.tsum_le_tsum (fun p ↦ ?_) hneg_prod
  let x := lam (p.1 + 1) ^ 2
  let y := lam (p.2 + 1) ^ 2
  have hx0 : 0 ≤ x := sq_nonneg _
  have hx1 : x < 1 := hlt p.1
  have hy0 : 0 ≤ y := sq_nonneg _
  have hy1 : y < 1 := hlt p.2
  have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hxy1 : x * y < 1 := by nlinarith
  have hhas : HasSum (fun n : ℕ ↦ (x * y) ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - x * y)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hxy0])
  have hpart :
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * (x * y) ^ k ≤ -Real.log (1 - x * y) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    have hre :
        ∑ n ∈ Finset.range m, ((1 + n : ℕ) : ℝ)⁻¹ * (x * y) ^ (1 + n) =
          ∑ n ∈ Finset.range m, (x * y) ^ (n + 1) / ((n : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Nat.add_comm 1 n, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
    rw [hre]
    exact (hhas.summable.sum_le_tsum (Finset.range m) fun n _ ↦ by positivity).trans_eq
      hhas.tsum_eq
  exact hpart.trans (neg_log_one_sub_mul_le hx0 hx1 hy0 hy1)

/-! ### 3. Product Poisson cycle-count measure and Lemma 4 (`lem:PoisSecond`) -/

/-- The independent product Poisson law $\bigotimes_{k=1}^m \mathrm{Poisson}(k^{-1})$ on
`Fin m → ℕ`, indexing $P_1, \dots, P_m$ via `k : Fin m` with rate `(k.1 + 1)⁻¹`. -/
noncomputable def poissPermLaw (m : ℕ) : Measure (Fin m → ℕ) :=
  Measure.pi fun k : Fin m ↦ ProbabilityTheory.poissonMeasure ⟨((k.1 : ℝ) + 1)⁻¹, by positivity⟩

/-- Definitional unfolding of `poissPermLaw`. -/
theorem poissPermLaw_def (m : ℕ) :
    poissPermLaw m =
      Measure.pi fun k : Fin m ↦
        ProbabilityTheory.poissonMeasure ⟨((k.1 : ℝ) + 1)⁻¹, by positivity⟩ :=
  rfl

/-- `poissPermLaw m` is a probability measure for every `m : ℕ`. -/
instance instIsProbabilityMeasurePoissPermLaw (m : ℕ) : IsProbabilityMeasure (poissPermLaw m) := by
  rw [poissPermLaw]
  have hprob : ∀ k : Fin m,
      IsProbabilityMeasure
        (ProbabilityTheory.poissonMeasure ⟨((k.1 : ℝ) + 1)⁻¹, by positivity⟩) :=
    fun k ↦ ProbabilityTheory.instIsProbabilityMeasureNatPoissonMeasure _
  exact Measure.pi.instIsProbabilityMeasure _

/-- Integrability of the exponential linear combination of Poisson cycle counts. -/
theorem integrable_exp_mul_log_eigPowSum_poissPermLaw (d m : ℕ) (lam : ℕ → ℝ) :
    Integrable
      (fun p : Fin m → ℕ ↦
        Real.exp ((d : ℝ) * ∑ k : Fin m, (p k : ℝ) * Real.log (eigPowSum lam (k.1 + 1))))
      (poissPermLaw m) := by
  let r : Fin m → ℝ≥0 := fun k ↦ ⟨((k.1 : ℝ) + 1)⁻¹, by positivity⟩
  let θ : Fin m → ℝ := fun k ↦ Real.log (eigPowSum lam (k.1 + 1))
  have hint := TauCeti.Probability.integrable_exp_mul_sum_mul_natCast_pi_poissonMeasure r θ (d : ℝ)
  simpa only [poissPermLaw, mul_comm (θ _) (_ : ℝ)] using hint

/-- Exact moment-generating function identity for `poissPermLaw m`:
`∫ p, Real.exp (d * ∑ k, p k * Real.log (eigPowSum lam (k.1 + 1))) ∂(poissPermLaw m)`
equals `Real.exp (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ((eigPowSum lam k) ^ d - 1))`. -/
theorem integral_exp_mul_log_eigPowSum_poissPermLaw (d m : ℕ) (lam : ℕ → ℝ)
    (hpos : ∀ k : Fin m, 0 < eigPowSum lam (k.1 + 1)) :
    ∫ p : Fin m → ℕ,
      Real.exp ((d : ℝ) * ∑ k : Fin m, (p k : ℝ) * Real.log (eigPowSum lam (k.1 + 1)))
        ∂(poissPermLaw m) =
      Real.exp (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ((eigPowSum lam k) ^ d - 1)) := by
  let r : Fin m → ℝ≥0 := fun k ↦ ⟨((k.1 : ℝ) + 1)⁻¹, by positivity⟩
  let θ : Fin m → ℝ := fun k ↦ Real.log (eigPowSum lam (k.1 + 1))
  have hmgf := TauCeti.Probability.mgf_sum_mul_natCast_pi_poissonMeasure r θ (d : ℝ)
  have hLHS :
      ∫ p : Fin m → ℕ,
        Real.exp ((d : ℝ) * ∑ k : Fin m, (p k : ℝ) * Real.log (eigPowSum lam (k.1 + 1)))
          ∂(poissPermLaw m) =
        mgf (fun p : Fin m → ℕ ↦ ∑ k : Fin m, θ k * (p k : ℝ))
          (Measure.pi fun k : Fin m ↦ poissonMeasure (r k)) (d : ℝ) := by
    rw [ProbabilityTheory.mgf, poissPermLaw]
    congr 1
    ext p
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm]
  rw [hLHS, hmgf]
  congr 1
  have hcongr :
      ∑ k : Fin m, (r k : ℝ) * (Real.exp ((d : ℝ) * θ k) - 1) =
        ∑ k : Fin m, ((k.1 + 1 : ℕ) : ℝ)⁻¹ * ((eigPowSum lam (k.1 + 1)) ^ d - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Real.exp ((d : ℝ) * θ k) = (eigPowSum lam (k.1 + 1)) ^ d := by
      dsimp only [θ]
      rw [Real.exp_nat_mul, Real.exp_log (hpos k)]
    rw [hexp]
    dsimp only [r]
    push_cast
    rfl
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹ *
    ((eigPowSum lam (k + 1)) ^ d - 1)) m]
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.add_comm 1 k]

private lemma eigPowSum_pos_of_one {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hle : ∀ i : ℕ, |lam i| ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < eigPowSum lam k :=
  lt_of_lt_of_le zero_lt_one (one_le_eigPowSum h0 (summable_eigPow hsum hle hk))

private lemma sum_inv_mul_tail_le_spectralNegLogSum {lam : ℕ → ℝ} (m : ℕ)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ∑' i : ℕ, lam (i + 1) ^ (2 * k) ≤
      spectralNegLogSum lam := by
  have htail_sum : ∀ k ∈ Finset.Icc 1 m,
      Summable fun i : ℕ ↦ (k : ℝ)⁻¹ * lam (i + 1) ^ (2 * k) :=
    fun k hk ↦
      (summable_eigPow_tail_of_lt hsum hlt (Finset.mem_Icc.mp hk).1).mul_left (k : ℝ)⁻¹
  have hrewrite :
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ∑' i : ℕ, lam (i + 1) ^ (2 * k) =
        ∑' i : ℕ, ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * lam (i + 1) ^ (2 * k) := by
    have hmul :
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ∑' i : ℕ, lam (i + 1) ^ (2 * k) =
          ∑ k ∈ Finset.Icc 1 m, ∑' i : ℕ, (k : ℝ)⁻¹ * lam (i + 1) ^ (2 * k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tsum_mul_left]
    rw [hmul, ← Summable.tsum_finsetSum htail_sum]
  rw [hrewrite]
  have hLHS_sum :
      Summable fun i : ℕ ↦ ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * lam (i + 1) ^ (2 * k) :=
    summable_sum htail_sum
  refine hLHS_sum.tsum_le_tsum (fun i ↦ ?_) (summable_spectralNegLogSum hsum hlt)
  have hx0 : 0 ≤ lam (i + 1) ^ 2 := sq_nonneg _
  have hhas : HasSum (fun n : ℕ ↦ (lam (i + 1) ^ 2) ^ (n + 1) / ((n : ℝ) + 1))
      (-Real.log (1 - lam (i + 1) ^ 2)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hx0]; exact hlt i)
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  have hre :
      ∑ n ∈ Finset.range m, ((1 + n : ℕ) : ℝ)⁻¹ * lam (i + 1) ^ (2 * (1 + n)) =
        ∑ n ∈ Finset.range m, (lam (i + 1) ^ 2) ^ (n + 1) / ((n : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Nat.add_comm 1 n, Nat.cast_add, Nat.cast_one, div_eq_inv_mul, pow_mul]
  rw [hre]
  exact (hhas.summable.sum_le_tsum (Finset.range m) fun n _ ↦ by positivity).trans_eq
    hhas.tsum_eq

/-- Poissonized second-moment bound for `d = 1` (`lem:PoisSecond`, first inequality):
the expected exponential of `∑ k, p k * Real.log (eigPowSum lam (k.1 + 1))` under `poissPermLaw m`
is at most `Real.exp (spectralNegLogSum lam)`. -/
theorem lem_PoisSecond_d_one {m : ℕ} {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hle : ∀ i : ℕ, |lam i| ≤ 1) (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) :
    ∫ p : Fin m → ℕ,
      Real.exp (∑ k : Fin m, (p k : ℝ) * Real.log (eigPowSum lam (k.1 + 1)))
        ∂(poissPermLaw m) ≤
      Real.exp (spectralNegLogSum lam) := by
  have hpos : ∀ k : Fin m, 0 < eigPowSum lam (k.1 + 1) := fun k ↦
    eigPowSum_pos_of_one h0 hsum hle (Nat.succ_pos k.1)
  have hint := integral_exp_mul_log_eigPowSum_poissPermLaw 1 m lam hpos
  simp only [Nat.cast_one, one_mul, pow_one] at hint
  rw [hint]
  refine Real.exp_le_exp.mpr ?_
  have hsum_eq :
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * (eigPowSum lam k - 1) =
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ∑' i : ℕ, lam (i + 1) ^ (2 * k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [eigPowSum_eq_one_add_tsum h0 (summable_eigPow hsum hle hk1), add_sub_cancel_left]
  rw [hsum_eq]
  exact sum_inv_mul_tail_le_spectralNegLogSum m hsum hlt

/-- Poissonized second-moment bound for `d = 1` (`lem:PoisSecond`, spectral ratio bound). -/
theorem lem_PoisSecond_d_one_le_ratio {m : ℕ} {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hle : ∀ i : ℕ, |lam i| ≤ 1) (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) :
    ∫ p : Fin m → ℕ,
      Real.exp (∑ k : Fin m, (p k : ℝ) * Real.log (eigPowSum lam (k.1 + 1)))
        ∂(poissPermLaw m) ≤
      Real.exp (spectralRatioSum lam) :=
  (lem_PoisSecond_d_one h0 hle hlt hsum).trans
    (Real.exp_le_exp.mpr (spectralNegLogSum_le_spectralRatioSum hsum hlt))

/-- Poissonized second-moment bound for general `d ≥ 1` (`lem:PoisSecond`, first inequality). -/
theorem lem_PoisSecond {d m : ℕ} (hd : 1 ≤ d) {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hle : ∀ i : ℕ, |lam i| ≤ 1) (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) :
    ∫ p : Fin m → ℕ,
      Real.exp ((d : ℝ) * ∑ k : Fin m, (p k : ℝ) * Real.log (eigPowSum lam (k.1 + 1)))
        ∂(poissPermLaw m) ≤
      Real.exp ((d : ℝ) * spectralNegLogSum lam +
        (eigPowSum lam 1) ^ ((d : ℝ) - 2) * ((d : ℝ) * spectralNegLogSum lam) ^ 2) := by
  have hpos : ∀ k : Fin m, 0 < eigPowSum lam (k.1 + 1) := fun k ↦
    eigPowSum_pos_of_one h0 hsum hle (Nat.succ_pos k.1)
  rw [integral_exp_mul_log_eigPowSum_poissPermLaw d m lam hpos]
  refine Real.exp_le_exp.mpr ?_
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      (k : ℝ)⁻¹ * ((eigPowSum lam k) ^ d - 1) ≤
        (d : ℝ) * ((k : ℝ)⁻¹ * ∑' i : ℕ, lam (i + 1) ^ (2 * k)) +
          ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) *
            ((k : ℝ)⁻¹ * (∑' i : ℕ, lam (i + 1) ^ (2 * k)) ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : 0 ≤ (k : ℝ)⁻¹ := by positivity
    let x := ∑' i : ℕ, lam (i + 1) ^ (2 * k)
    have hx0 : 0 ≤ x := tsum_nonneg fun i ↦ eigPow_nonneg lam k (i + 1)
    have heig : eigPowSum lam k = 1 + x :=
      eigPowSum_eq_one_add_tsum h0 (summable_eigPow hsum hle hk1)
    have hbin := one_add_pow_le_binomial_quad_tail hx0 hd
    have hsub : (eigPowSum lam k) ^ d - 1 ≤
        (d : ℝ) * x +
          ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) * x ^ 2 := by
      have hquad :
          ((d : ℝ) * ((d : ℝ) - 1) / 2) * (1 + x) ^ ((d : ℝ) - 2) * x ^ 2 ≤
            ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) * x ^ 2 := by
        rcases eq_or_lt_of_le hd with rfl | hd2
        · norm_num
        · have hd2_nonneg : 0 ≤ (d : ℝ) - 2 := by
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
            linarith
          have hc_nonneg : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 := by
            have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            nlinarith
          have hant := antitone_eigPowSum hsum hle (le_refl 1) hk1
          rw [← heig]
          gcongr
          exact eigPowSum_nonneg lam k
      rw [heig]
      linarith
    calc (k : ℝ)⁻¹ * ((eigPowSum lam k) ^ d - 1)
        ≤ (k : ℝ)⁻¹ * ((d : ℝ) * x +
            ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) * x ^ 2) :=
          mul_le_mul_of_nonneg_left hsub hk_pos
      _ = (d : ℝ) * ((k : ℝ)⁻¹ * x) +
            ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) *
              ((k : ℝ)⁻¹ * x ^ 2) := by
          ring
  have hsum_le :
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ((eigPowSum lam k) ^ d - 1) ≤
        (d : ℝ) * (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ∑' i : ℕ, lam (i + 1) ^ (2 * k)) +
          ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) *
            (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * (∑' i : ℕ, lam (i + 1) ^ (2 * k)) ^ 2) := by
    calc ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ((eigPowSum lam k) ^ d - 1)
        ≤ ∑ k ∈ Finset.Icc 1 m,
            ((d : ℝ) * ((k : ℝ)⁻¹ * ∑' i : ℕ, lam (i + 1) ^ (2 * k)) +
              ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) *
                ((k : ℝ)⁻¹ * (∑' i : ℕ, lam (i + 1) ^ (2 * k)) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (d : ℝ) * (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ∑' i : ℕ, lam (i + 1) ^ (2 * k)) +
            ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) *
              (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * (∑' i : ℕ, lam (i + 1) ^ (2 * k)) ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ∑' i : ℕ, lam (i + 1) ^ (2 * k) ≤
      spectralNegLogSum lam := sum_inv_mul_tail_le_spectralNegLogSum m hsum hlt
  have h2 : ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * (∑' i : ℕ, lam (i + 1) ^ (2 * k)) ^ 2 ≤
      (spectralNegLogSum lam) ^ 2 := sum_inv_mul_sq_eigPowSum_tail_le m hsum hlt
  have hcoeff_nonneg :
      0 ≤ ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpow : 0 ≤ (eigPowSum lam 1) ^ ((d : ℝ) - 2) :=
      Real.rpow_nonneg (eigPowSum_nonneg lam 1) _
    exact mul_nonneg (by nlinarith) hpow
  have hle_mid :
      (d : ℝ) * (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * ∑' i : ℕ, lam (i + 1) ^ (2 * k)) +
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) *
          (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * (∑' i : ℕ, lam (i + 1) ^ (2 * k)) ^ 2) ≤
      (d : ℝ) * spectralNegLogSum lam +
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) *
          (spectralNegLogSum lam) ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d))
      (mul_le_mul_of_nonneg_left h2 hcoeff_nonneg)
  have hdd : (d : ℝ) * ((d : ℝ) - 1) / 2 ≤ (d : ℝ) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
  have hpow_nonneg : 0 ≤ (eigPowSum lam 1) ^ ((d : ℝ) - 2) :=
    Real.rpow_nonneg (eigPowSum_nonneg lam 1) _
  have hle_end :
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) *
          (spectralNegLogSum lam) ^ 2 ≤
        (eigPowSum lam 1) ^ ((d : ℝ) - 2) * ((d : ℝ) * spectralNegLogSum lam) ^ 2 := by
    calc ((d : ℝ) * ((d : ℝ) - 1) / 2) * (eigPowSum lam 1) ^ ((d : ℝ) - 2) *
            (spectralNegLogSum lam) ^ 2
        = ((d : ℝ) * ((d : ℝ) - 1) / 2) *
            ((eigPowSum lam 1) ^ ((d : ℝ) - 2) * (spectralNegLogSum lam) ^ 2) := by ring
      _ ≤ (d : ℝ) ^ 2 * ((eigPowSum lam 1) ^ ((d : ℝ) - 2) * (spectralNegLogSum lam) ^ 2) :=
          mul_le_mul_of_nonneg_right hdd (mul_nonneg hpow_nonneg (sq_nonneg _))
      _ = (eigPowSum lam 1) ^ ((d : ℝ) - 2) * ((d : ℝ) * spectralNegLogSum lam) ^ 2 := by ring
  linarith

/-- Comparison between the negative-logarithm upper bound and `poissonMomentBound d lam`. -/
theorem exp_negLog_quad_le_poissonMomentBound (d : ℕ) {lam : ℕ → ℝ}
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1) :
    Real.exp ((d : ℝ) * spectralNegLogSum lam +
      (eigPowSum lam 1) ^ ((d : ℝ) - 2) * ((d : ℝ) * spectralNegLogSum lam) ^ 2) ≤
      poissonMomentBound d lam := by
  rw [poissonMomentBound]
  refine Real.exp_le_exp.mpr ?_
  have hlog_le := spectralNegLogSum_le_spectralRatioSum hsum hlt
  have hlog_nonneg := spectralNegLogSum_nonneg hlt
  have hrat_nonneg := spectralRatioSum_nonneg hlt
  have hpow_nonneg : 0 ≤ (eigPowSum lam 1) ^ ((d : ℝ) - 2) :=
    Real.rpow_nonneg (eigPowSum_nonneg lam 1) _
  have hsq : ((d : ℝ) * spectralNegLogSum lam) ^ 2 ≤ ((d : ℝ) * spectralRatioSum lam) ^ 2 := by
    have hmul : (d : ℝ) * spectralNegLogSum lam ≤ (d : ℝ) * spectralRatioSum lam :=
      mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg d)
    exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg d) hlog_nonneg) hmul 2
  exact add_le_add (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg d))
    (mul_le_mul_of_nonneg_left hsq hpow_nonneg)

/-- Poissonized second-moment bound for general `d ≥ 1` (`lem:PoisSecond`, final
`poissonMomentBound` form). -/
theorem lem_PoisSecond_le_poissonMomentBound {d m : ℕ} (hd : 1 ≤ d) {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hle : ∀ i : ℕ, |lam i| ≤ 1) (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) :
    ∫ p : Fin m → ℕ,
      Real.exp ((d : ℝ) * ∑ k : Fin m, (p k : ℝ) * Real.log (eigPowSum lam (k.1 + 1)))
        ∂(poissPermLaw m) ≤
      poissonMomentBound d lam :=
  (lem_PoisSecond hd h0 hle hlt hsum).trans (exp_negLog_quad_le_poissonMomentBound d hsum hlt)

/-- If `(d_seq r : ℝ) * spectralRatioSum (lam_seq r) → 0`, then `poissonMomentBound` converges
to `1`. -/
theorem tendsto_poissonMomentBound_one {d_seq : ℕ → ℕ} {lam_seq : ℕ → ℕ → ℝ}
    (h0 : ∀ᶠ r in atTop, lam_seq r 0 = 1)
    (hlt : ∀ᶠ r in atTop, ∀ i : ℕ, lam_seq r (i + 1) ^ 2 < 1)
    (hsum : ∀ᶠ r in atTop, Summable fun i : ℕ ↦ lam_seq r i ^ 2)
    (htend : Tendsto (fun r ↦ (d_seq r : ℝ) * spectralRatioSum (lam_seq r)) atTop (𝓝 0)) :
    Tendsto (fun r ↦ poissonMomentBound (d_seq r) (lam_seq r)) atTop (𝓝 1) := by
  let u : ℕ → ℝ := fun r ↦ (d_seq r : ℝ) * spectralRatioSum (lam_seq r)
  let c : ℕ → ℝ := fun r ↦ (eigPowSum (lam_seq r) 1) ^ ((d_seq r : ℝ) - 2)
  have hquad : Tendsto (fun r ↦ c r * (u r) ^ 2) atTop (𝓝 0) := by
    have hexp_one : Tendsto (fun r ↦ Real.exp (u r)) atTop (𝓝 1) :=
      Real.tendsto_exp_nhds_zero_nhds_one.comp htend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hexp_one.mul (htend.pow 2))) ?_ ?_
    · filter_upwards with r
      exact mul_nonneg (Real.rpow_nonneg (eigPowSum_nonneg (lam_seq r) 1) _) (sq_nonneg _)
    · filter_upwards [h0, hlt, hsum] with r hr0 hrlt hrsum
      have hs1 : Summable fun i : ℕ ↦ lam_seq r i ^ (2 * 1) := by
        simpa using hrsum
      have h1_le : 1 ≤ eigPowSum (lam_seq r) 1 := one_le_eigPowSum hr0 hs1
      have hpow_le_d :
          c r ≤ (eigPowSum (lam_seq r) 1) ^ (d_seq r : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1_le (sub_le_self _ (by norm_num))
      have hd_le_exp :
          (eigPowSum (lam_seq r) 1) ^ (d_seq r : ℝ) ≤ Real.exp (u r) := by
        rw [eigPowSum_eq_one_add_tsum hr0 hs1, Real.rpow_natCast]
        have htail_nonneg : 0 ≤ ∑' i : ℕ, lam_seq r (i + 1) ^ (2 * 1) :=
          tsum_nonneg fun i ↦ eigPow_nonneg (lam_seq r) 1 (i + 1)
        have hexp_base :
            1 + ∑' i : ℕ, lam_seq r (i + 1) ^ (2 * 1) ≤
              Real.exp (∑' i : ℕ, lam_seq r (i + 1) ^ (2 * 1)) := by
          linarith [Real.add_one_le_exp (∑' i : ℕ, lam_seq r (i + 1) ^ (2 * 1))]
        have hpow_exp :
            (1 + ∑' i : ℕ, lam_seq r (i + 1) ^ (2 * 1)) ^ d_seq r ≤
              (Real.exp (∑' i : ℕ, lam_seq r (i + 1) ^ (2 * 1))) ^ d_seq r :=
          pow_le_pow_left₀ (by linarith) hexp_base (d_seq r)
        rw [← Real.exp_nat_mul] at hpow_exp
        refine hpow_exp.trans (Real.exp_le_exp.mpr ?_)
        have htail_le :
            (∑' i : ℕ, lam_seq r (i + 1) ^ (2 * 1)) ≤ spectralRatioSum (lam_seq r) := by
          simpa using tsum_tail_sq_le_spectralRatioSum hrsum hrlt
        exact mul_le_mul_of_nonneg_left htail_le (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (hpow_le_d.trans hd_le_exp) (sq_nonneg _)
  have hexp_arg : Tendsto (fun r ↦ u r + c r * (u r) ^ 2) atTop (𝓝 0) := by
    simpa using htend.add hquad
  simpa [poissonMomentBound, u, c, Function.comp_def] using
    Real.tendsto_exp_nhds_zero_nhds_one.comp hexp_arg

/-- Asymptotic `1 + o(1)` form of `lem:PoisSecond`: under `(d_seq r : ℝ) * spectralRatioSum
(lam_seq r) → 0`, the Poissonized second-moment integral is eventually bounded by `1 + ε r`
with `ε r → 0`. -/
theorem eventually_le_poissonMomentBound_tendsto_one {d_seq m_seq : ℕ → ℕ}
    {lam_seq : ℕ → ℕ → ℝ}
    (hd : ∀ᶠ r in atTop, 1 ≤ d_seq r)
    (h0 : ∀ᶠ r in atTop, lam_seq r 0 = 1)
    (hle : ∀ᶠ r in atTop, ∀ i : ℕ, |lam_seq r i| ≤ 1)
    (hlt : ∀ᶠ r in atTop, ∀ i : ℕ, lam_seq r (i + 1) ^ 2 < 1)
    (hsum : ∀ᶠ r in atTop, Summable fun i : ℕ ↦ lam_seq r i ^ 2)
    (htend : Tendsto (fun r ↦ (d_seq r : ℝ) * spectralRatioSum (lam_seq r)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ r in atTop,
        ∫ p : Fin (m_seq r) → ℕ,
          Real.exp ((d_seq r : ℝ) *
            ∑ k : Fin (m_seq r), (p k : ℝ) * Real.log (eigPowSum (lam_seq r) (k.1 + 1)))
            ∂(poissPermLaw (m_seq r)) ≤
          1 + ε r := by
  refine ⟨fun r ↦ poissonMomentBound (d_seq r) (lam_seq r) - 1, ?_, ?_⟩
  · simpa using (tendsto_poissonMomentBound_one h0 hlt hsum htend).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  · filter_upwards [hd, h0, hle, hlt, hsum] with r hrd hr0 hrle hrlt hrsum
    have hbd := lem_PoisSecond_le_poissonMomentBound (m := m_seq r) hrd hr0 hrle hrlt hrsum
    linarith

/-! ### 4. Core of Lemma 5(1) (`eq:bound-Dconst2` and `eq:tailBoundGen`) -/

/-- General tail-product bound over cycle lengths `m ≤ k ≤ n` (`eq:tailBoundGen`):
for any `N : ℕ → ℕ` with `∑ k ∈ Finset.Icc m n, N k ≤ n` and `1 ≤ m`,
`∏ k ∈ Finset.Icc m n, (eigPowSum lam k) ^ (d * N k) ≤
  Real.exp ((d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ (2 * m))`. -/
theorem prod_Icc_eigPowSum_le_exp_of_sum_le {d m n : ℕ} {lam : ℕ → ℝ} {N : ℕ → ℕ}
    (hm : 1 ≤ m) (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hle : ∀ i : ℕ, |lam i| ≤ 1)
    (hN : ∑ k ∈ Finset.Icc m n, N k ≤ n) :
    ∏ k ∈ Finset.Icc m n, (eigPowSum lam k) ^ (d * N k) ≤
      Real.exp ((d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ (2 * m)) := by
  have hprod_le_m :
      ∏ k ∈ Finset.Icc m n, (eigPowSum lam k) ^ (d * N k) ≤
        (eigPowSum lam m) ^ (d * ∑ k ∈ Finset.Icc m n, N k) := by
    calc ∏ k ∈ Finset.Icc m n, (eigPowSum lam k) ^ (d * N k)
        ≤ ∏ k ∈ Finset.Icc m n, (eigPowSum lam m) ^ (d * N k) := by
          refine Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (eigPowSum_nonneg lam k) _) ?_
          intro k hk
          exact pow_le_pow_left₀ (eigPowSum_nonneg lam k)
            (antitone_eigPowSum hsum hle hm (Finset.mem_Icc.mp hk).1) _
      _ = (eigPowSum lam m) ^ (∑ k ∈ Finset.Icc m n, d * N k) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = (eigPowSum lam m) ^ (d * ∑ k ∈ Finset.Icc m n, N k) := by
          rw [Finset.mul_sum]
  have htail_nonneg : 0 ≤ ∑' i : ℕ, lam (i + 1) ^ (2 * m) :=
    tsum_nonneg fun i ↦ eigPow_nonneg lam m (i + 1)
  have hexp_nonneg : 0 ≤ (d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ (2 * m) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg n)) htail_nonneg
  by_cases hm_le : 1 ≤ eigPowSum lam m
  · have hpow_n :
        (eigPowSum lam m) ^ (d * ∑ k ∈ Finset.Icc m n, N k) ≤ (eigPowSum lam m) ^ (d * n) :=
      pow_le_pow_right₀ hm_le (Nat.mul_le_mul_left d hN)
    have heig_le : eigPowSum lam m ≤ 1 + ∑' i : ℕ, lam (i + 1) ^ (2 * m) := by
      rw [eigPowSum_eq_zero_add (summable_eigPow hsum hle hm)]
      have h0_le : lam 0 ^ (2 * m) ≤ 1 := by
        have hsq : lam 0 ^ 2 ≤ 1 := by
          rw [← sq_abs (lam 0)]
          nlinarith [abs_nonneg (lam 0), hle 0]
        exact pow_two_mul_le_one hsq m
      linarith
    have hexp_base :
        eigPowSum lam m ≤ Real.exp (∑' i : ℕ, lam (i + 1) ^ (2 * m)) :=
      heig_le.trans (by linarith [Real.add_one_le_exp (∑' i : ℕ, lam (i + 1) ^ (2 * m))])
    have hexp_pow :
        (eigPowSum lam m) ^ (d * n) ≤
          (Real.exp (∑' i : ℕ, lam (i + 1) ^ (2 * m))) ^ (d * n) :=
      pow_le_pow_left₀ (eigPowSum_nonneg lam m) hexp_base (d * n)
    rw [← Real.exp_nat_mul] at hexp_pow
    calc ∏ k ∈ Finset.Icc m n, (eigPowSum lam k) ^ (d * N k)
        ≤ (eigPowSum lam m) ^ (d * ∑ k ∈ Finset.Icc m n, N k) := hprod_le_m
      _ ≤ (eigPowSum lam m) ^ (d * n) := hpow_n
      _ ≤ Real.exp (((d * n : ℕ) : ℝ) * ∑' i : ℕ, lam (i + 1) ^ (2 * m)) := hexp_pow
      _ = Real.exp ((d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ (2 * m)) := by
          push_cast; rfl
  · have hm_lt : eigPowSum lam m ≤ 1 := le_of_not_ge hm_le
    have hpow_le_one :
        (eigPowSum lam m) ^ (d * ∑ k ∈ Finset.Icc m n, N k) ≤ 1 :=
      pow_le_one₀ (eigPowSum_nonneg lam m) hm_lt
    exact hprod_le_m.trans (hpow_le_one.trans (Real.one_le_exp hexp_nonneg))

/-- Case `m = 1` of the tail-product bound (`eq:bound-Dconst2`):
for any `N : ℕ → ℕ` with `∑ k ∈ Finset.Icc 1 n, N k ≤ n`,
`∏ k ∈ Finset.Icc 1 n, (eigPowSum lam k) ^ (d * N k) ≤
  Real.exp ((d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ 2)`. -/
theorem prod_Icc_one_eigPowSum_le_exp_of_sum_le {d n : ℕ} {lam : ℕ → ℝ} {N : ℕ → ℕ}
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hle : ∀ i : ℕ, |lam i| ≤ 1)
    (hN : ∑ k ∈ Finset.Icc 1 n, N k ≤ n) :
    ∏ k ∈ Finset.Icc 1 n, (eigPowSum lam k) ^ (d * N k) ≤
      Real.exp ((d : ℝ) * (n : ℝ) * ∑' i : ℕ, lam (i + 1) ^ 2) := by
  simpa using prod_Icc_eigPowSum_le_exp_of_sum_le (m := 1) le_rfl hsum hle hN

/-! ### 5. Concrete numerical witness on finitely supported eigenvalues -/

/-- Finitely supported test eigenvalue sequence `(1, 1/2, 0, 0, ...)`. -/
noncomputable def witnessLam : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | _ + 2 => 0

private lemma witnessLam_zero : witnessLam 0 = 1 := rfl

private lemma witnessLam_abs_le_one (i : ℕ) : |witnessLam i| ≤ 1 := by
  rcases i with _ | _ | i <;> norm_num [witnessLam]

private lemma witnessLam_tail_sq_lt_one (i : ℕ) : witnessLam (i + 1) ^ 2 < 1 := by
  rcases i with _ | i <;> norm_num [witnessLam]

private lemma witnessLam_summable_sq : Summable fun i : ℕ ↦ witnessLam i ^ 2 := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun i hi ↦ ?_
  rcases i with _ | _ | i
  · simp at hi
  · simp at hi
  · simp [witnessLam]

private lemma witnessLam_eigPowSum_one : eigPowSum witnessLam 1 = 5 / 4 := by
  have hts :
      eigPowSum witnessLam 1 = ∑ i ∈ ({0, 1} : Finset ℕ), witnessLam i ^ 2 := by
    rw [eigPowSum]
    refine (tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun i hi ↦ ?_).trans ?_
    · rcases i with _ | _ | i
      · simp at hi
      · simp at hi
      · simp [witnessLam]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_one]
  rw [hts]
  norm_num [witnessLam]

private lemma witnessLam_spectralRatioSum : spectralRatioSum witnessLam = 1 / 3 := by
  rw [spectralRatioSum, tsum_eq_single 0]
  · norm_num [witnessLam]
  · intro i hi
    rcases i with _ | i
    · contradiction
    · norm_num [witnessLam]

/-- Exact evaluation of `poissonMomentBound` on `witnessLam` at `d = 1` and `d = 2`. -/
theorem witness_poissonMomentBound_two :
    poissonMomentBound 1 witnessLam = Real.exp (19 / 45) ∧
      poissonMomentBound 2 witnessLam = Real.exp (10 / 9) := by
  constructor
  · rw [poissonMomentBound, witnessLam_spectralRatioSum, witnessLam_eigPowSum_one]
    have hpow : (5 / 4 : ℝ) ^ (((1 : ℕ) : ℝ) - 2) = 4 / 5 := by
      rw [show ((1 : ℕ) : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      norm_num
    rw [hpow]
    norm_num
  · rw [poissonMomentBound, witnessLam_spectralRatioSum, witnessLam_eigPowSum_one]
    norm_num

/-- Verification of `lem_PoisSecond_d_one_le_ratio` on `witnessLam` for `m = 2`. -/
theorem witness_lem_PoisSecond_one :
    ∫ p : Fin 2 → ℕ,
      Real.exp (∑ k : Fin 2, (p k : ℝ) * Real.log (eigPowSum witnessLam (k.1 + 1)))
        ∂(poissPermLaw 2) ≤
      Real.exp (1 / 3) := by
  rw [← witnessLam_spectralRatioSum]
  exact lem_PoisSecond_d_one_le_ratio witnessLam_zero witnessLam_abs_le_one
    witnessLam_tail_sq_lt_one witnessLam_summable_sq

/-- Verification of `lem_PoisSecond` on the concrete sequence `witnessLam` for `d = 2` and `m = 2`.
-/
theorem witness_lem_PoisSecond_two :
    ∫ p : Fin 2 → ℕ,
      Real.exp ((2 : ℝ) * ∑ k : Fin 2, (p k : ℝ) * Real.log (eigPowSum witnessLam (k.1 + 1)))
        ∂(poissPermLaw 2) ≤
      Real.exp (10 / 9) := by
  rw [← witness_poissonMomentBound_two.2]
  exact lem_PoisSecond_le_poissonMomentBound (d := 2) (m := 2) (by norm_num) witnessLam_zero
    witnessLam_abs_le_one witnessLam_tail_sq_lt_one witnessLam_summable_sq

/-- Verification of `prod_Icc_one_eigPowSum_le_exp_of_sum_le` on `witnessLam` with `d = 2`,
`n = 2`, and `N k = 1` (`1 ≤ k ≤ 2`). -/
theorem witness_prod_Icc_one :
    ∏ k ∈ Finset.Icc 1 2, (eigPowSum witnessLam k) ^ (2 * 1) ≤ Real.exp 1 := by
  have hsum_N : ∑ _k ∈ Finset.Icc 1 2, (1 : ℕ) ≤ 2 := by norm_num
  have hbd := prod_Icc_one_eigPowSum_le_exp_of_sum_le (d := 2) (n := 2) (N := fun _ ↦ 1)
    witnessLam_summable_sq witnessLam_abs_le_one hsum_N
  have htail : ∑' i : ℕ, witnessLam (i + 1) ^ 2 = 1 / 4 := by
    rw [tsum_eq_single 0]
    · norm_num [witnessLam]
    · intro i hi
      rcases i with _ | i
      · contradiction
      · norm_num [witnessLam]
  rw [htail] at hbd
  norm_num at hbd
  exact hbd

end Papers.arxiv_2311_05874
