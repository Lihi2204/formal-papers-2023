module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyu Li, Zhongquan Tan, "The limit
   theorems on extreme order statistics and partial sums of i.i.d. random variables",
   arXiv:2312.09499v1, https://arxiv.org/abs/2312.09499v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_09499.Defs
public import Papers.arxiv_2312_09499.MultiLevelWeakLimits

import Papers.arxiv_2312_09499.AlmostSureLimits
import Papers.arxiv_2312_09499.SingleLevelWeakLimits
import TauCeti.Probability.Cdf

/-!
# Almost Sure Limit Theorems for Extreme Order Statistics and Partial Sums (Theorem 3.1)

Almost-sure logarithmic Cesàro limit theorems for normalized `k`-th largest order statistics and
joint top-`k` order statistics together with normalized partial sums `S_n / √n` (Theorem 3.1,
equations `\label{eq2.3}` and `\label{eq2.4}`) from Li and Tan (`arXiv:2312.09499`).

## Main declarations

- `Papers.«arxiv-2312.09499».theorem_3_1_almost_sure_kth_max_sum`: Theorem 3.1 (`\label{eq2.3}`)
  for `(a_n(M_n^{(k)} - b_n), S_n / √n)`.
- `Papers.«arxiv-2312.09499».theorem_3_1_almost_sure_k_largest_sum`: Theorem 3.1 (`\label{eq2.4}`)
  for `(a_n(M_n^{(1)} - b_n), ..., a_n(M_n^{(k)} - b_n), S_n / √n)` for arbitrary `x : Fin k → ℝ`.
- `Papers.«arxiv-2312.09499».theorem_3_1_almost_sure_k_largest_sum_of_antitone`: specialization of
  `\label{eq2.4}` to antitone levels with positive terminal limit CDF `0 < cdf G (x ⟨k - 1, _⟩)`,
  yielding `jointOrderStatLimit G x * Φ(y)`.

## Source correspondence

- `main.tex` (`arXiv:2312.09499`, Section 3):
  - Theorem 3.1 (`\label{eq2.3}`, lines 456–464, proof lines 503–575):
    `theorem_3_1_almost_sure_kth_max_sum`.
  - Theorem 3.1 (`\label{eq2.4}`, lines 465–472, proof line 576):
    `theorem_3_1_almost_sure_k_largest_sum`, `theorem_3_1_almost_sure_k_largest_sum_of_antitone`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology Nat

namespace Papers.arxiv_2312_09499

/-- **Theorem 3.1** (`\label{eq2.3}`, `main.tex`, lines 456–464,
proof lines 503–575): under `IsStandardIIDMaxDomain P X μ G a b`, for any `1 ≤ k` and `x, y : ℝ`,
`(1 / log N) ∑_{n=1}^N (1 / n) 1_{a_n (M_n^{(k)} - b_n) ≤ x, S_n / √n ≤ y}` converges `P`-almost
surely to `G(x) (∑_{i=0}^{k-1} (-log G(x))^i / i!) Φ(y)`. -/
theorem theorem_3_1_almost_sure_kth_max_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (1 / Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) *
          ({ω' | a n * (kthMax X n k ω' - b n) ≤ x ∧
            partialSum X n ω' / Real.sqrt (n : ℝ) ≤ y}).indicator (fun _ ↦ (1 : ℝ)) ω)
      atTop
      (𝓝 (cdf G x * (∑ i ∈ Finset.range k, (-Real.log (cdf G x)) ^ i / (i ! : ℝ)) *
        cdf (gaussianReal 0 1) y)) :=
  tendsto_ae_log_avg_kthMax_sum_of_tendsto h hk x y _ (theorem_2_3_kth_max_sum h hk x y)

/-- **Theorem 3.1** (`\label{eq2.4}`, `main.tex`, lines 465–472,
proof line 576): under `IsStandardIIDMaxDomain P X μ G a b`, for any `1 ≤ k`, arbitrary
`x : Fin k → ℝ`, and `y : ℝ`,
`(1 / log N) ∑_{n=1}^N (1 / n) 1_{∀ j, a_n (M_n^{(j+1)} - b_n) ≤ x_j ∧ S_n / √n ≤ y}` converges
`P`-almost surely to `jointOrderStatLimitAll G x * Φ(y)`. -/
theorem theorem_3_1_almost_sure_k_largest_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {k : ℕ} (hk : 1 ≤ k)
    (x : Fin k → ℝ) (y : ℝ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (1 / Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) *
          ({ω' | (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω' - b n) ≤ x j) ∧
            partialSum X n ω' / Real.sqrt (n : ℝ) ≤ y}).indicator (fun _ ↦ (1 : ℝ)) ω)
      atTop
      (𝓝 (jointOrderStatLimitAll G x * cdf (gaussianReal 0 1) y)) :=
  tendsto_ae_log_avg_k_largest_sum_of_tendsto h hk x y _ (theorem_2_5_k_largest_sum h hk x y)

/-- Specialization of Theorem 3.1 (`\label{eq2.4}`) to antitone thresholds `x : Fin k → ℝ` with
`0 < cdf G (x ⟨k - 1, _⟩)`, yielding limit `jointOrderStatLimit G x * Φ(y)`. -/
theorem theorem_3_1_almost_sure_k_largest_sum_of_antitone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {k : ℕ} (hk : 1 ≤ k)
    {x : Fin k → ℝ} (hx : Antitone x) (hx_pos : 0 < cdf G (x ⟨k - 1, by omega⟩)) (y : ℝ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (1 / Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) *
          ({ω' | (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω' - b n) ≤ x j) ∧
            partialSum X n ω' / Real.sqrt (n : ℝ) ≤ y}).indicator (fun _ ↦ (1 : ℝ)) ω)
      atTop
      (𝓝 (jointOrderStatLimit G x * cdf (gaussianReal 0 1) y)) :=
  tendsto_ae_log_avg_k_largest_sum_of_tendsto h hk x y _
    (theorem_2_5_k_largest_sum_of_antitone h hk hx hx_pos y)

end Papers.arxiv_2312_09499
