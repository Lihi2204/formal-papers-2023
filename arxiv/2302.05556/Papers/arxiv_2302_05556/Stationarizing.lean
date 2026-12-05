module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Ishizaki, Taichi Ichimura,
   Takahiro Kawaguchi, Yuichiro Yano, Yuko Hanado, "Higher-Order Allan Variance for Atomic
   Clocks of Arbitrary Order: Mathematical Foundation", arXiv:2302.05556 (v1),
   https://arxiv.org/abs/2302.05556, DOI: https://doi.org/10.1088/1681-7575/ad02fe. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05556.ClockProcess

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Stationarizing Aggregation and Necessity/Sufficiency of Binomial Weights

Formalization of Section III (`\label{sec:stationary}`, equations `(7)`–`(9)`, Theorem 1
`\label{thm:IIDG}`, and the Section IV.A equation `(15)` forward-difference bridge) of
`arXiv:2302.05556v1` (`manuscript4.0.tex`, lines 423–665 and 690)
under standard Lean axioms.

## Main declarations

- `aggregatedClockProcess`, `aggregatedClockProcess_binomial_eq_fwdDiff`.
- `aggStateWeight`, `aggStateWeight_smul`, `aggStateWeight_eq_vandermonde`,
  `aggStateWeight_eq_zero_iff`, `aggStateWeight_binomial_eq_zero`, `aggNoiseWeight`.
- `aggregatedStatePart`, `aggregatedNoisePart`, `aggregatedClockProcess_eq_add_ae`.
- `memLp_aggregatedStatePart`, `memLp_aggregatedNoisePart`, `memLp_aggregatedClockProcess`,
  `integral_aggregatedStatePart_eq`, `isIIDGaussianProcess_aggregatedNoisePart`,
  `integral_aggregatedNoisePart_eq_zero`, `variance_aggregatedNoisePart_eq`,
  `integral_aggregatedStatePart_mul_aggregatedNoisePart_eq_zero`,
  `integral_aggregatedClockProcess_eq`, `variance_aggregatedClockProcess_eq_add`.
- `isIIDGaussianProcess_aggregatedClockProcess_of_le`,
  `isIIDGaussianProcess_aggregatedClockProcess_binomial`,
  `aggStateWeight_eq_zero_of_identDistrib`, `aggStateWeight_eq_zero_of_isIIDGaussianProcess`,
  `exists_weights_isIIDGaussianProcess_iff`, `exists_all_ne_zero_weights_isIIDGaussianProcess_iff`,
  `isIIDGaussianProcess_aggregatedClockProcess_iff_smul`, `unique_weights_isIIDGaussianProcess_eq`,
  `exists_nontrivial_stationarizedClockProcess`.

## Source correspondence

Corresponds to `arXiv:2302.05556v1` (`manuscript4.0.tex`):
- Section III.A (`\eqref{eq:YNdef}`, `\eqref{eq:YNKrep}`, `\eqref{eq:XVun}`, lines 423–494):
  `aggregatedClockProcess`, `aggStateWeight`, `aggNoiseWeight`, `aggregatedStatePart`,
  `aggregatedNoisePart`, `aggregatedClockProcess_eq_add_ae`,
  `integral_aggregatedStatePart_mul_aggregatedNoisePart_eq_zero`.
- Section III.B (`\label{thm:IIDG}`, `\eqref{eq:bicoe}`, `\eqref{eq:meanY}`, lines 515–659):
  `isIIDGaussianProcess_aggregatedClockProcess_of_le`, `aggStateWeight_eq_zero_of_identDistrib`,
  `aggStateWeight_eq_zero_of_isIIDGaussianProcess`, `exists_weights_isIIDGaussianProcess_iff`,
  `exists_all_ne_zero_weights_isIIDGaussianProcess_iff`, `unique_weights_isIIDGaussianProcess_eq`.
- Section IV.A (forward-difference representation of `Y_N[K]`, line 690):
  `aggregatedClockProcess_binomial_eq_fwdDiff`.
-/

public section
noncomputable section
namespace Papers.arxiv_2302_05556

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

/-! ### 1. Aggregated discrete-time process and forward-difference link -/

/-- The aggregated discrete-time clock process
$Y_N[K] = \sum_{i = 0}^N \alpha_i \, y_\tau[N(K + 1) - i]$ of `arXiv:2302.05556` equation (7). -/
def aggregatedClockProcess {Ω : Type*} {n : ℕ} (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (τ : ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin (N + 1), α i * discreteClockReading c q W τ (N * (K + 1) - i.1) ω

theorem aggregatedClockProcess_def {Ω : Type*} {n : ℕ} (c q : Fin n → ℝ)
    (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) :
    aggregatedClockProcess c q W τ N α = fun K ω ↦
      ∑ i : Fin (N + 1), α i * discreteClockReading c q W τ (N * (K + 1) - i.1) ω := by rfl

@[simp, grind =]
theorem aggregatedClockProcess_apply {Ω : Type*} {n : ℕ} (c q : Fin n → ℝ)
    (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) (ω : Ω) :
    aggregatedClockProcess c q W τ N α K ω =
      ∑ i : Fin (N + 1), α i * discreteClockReading c q W τ (N * (K + 1) - i.1) ω := by rfl

/-- With alternating binomial weights, the aggregated process `Y_N[K]` equals the $N$-th order
forward difference $\Delta_\tau^N y(t_{NK})$ of the continuous-time clock reading. -/
theorem aggregatedClockProcess_binomial_eq_fwdDiff {Ω : Type*} {n : ℕ} (c q : Fin n → ℝ)
    (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ) (N K : ℕ) (ω : Ω) :
    aggregatedClockProcess c q W τ N (binomialAggWeights N) K ω =
      (fwdDiff τ)^[N] (fun t ↦ clockReading c q W t ω) (discreteClockTime τ (N * K)) := by
  rw [aggregatedClockProcess_apply, fwdDiff_iter_eq_sum_binomialAggWeights]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 ≤ N := Nat.le_of_lt_succ i.2
  rw [discreteClockReading_apply, discreteClockTime_apply, discreteClockTime_apply, nsmul_eq_mul]
  refine congrArg (fun t ↦ binomialAggWeights N i * clockReading c q W t ω) ?_
  have hidx : N * (K + 1) - i.1 = N * K + (N - i.1) := by rw [mul_add_one]; omega
  rw [hidx, Nat.cast_add, Nat.cast_mul, mul_add]
  ring

/-! ### 2. State and noise decomposition weights and `Y_N[K] = X_N[K] + V_N[K]` -/

/-- State-transition weight vector
$\beta = \sum_{i = 0}^N \alpha_i \, C A_\tau^{N - i} \in \mathbb{R}^n$ appearing in `X_N[K]`. -/
def aggStateWeight (n N : ℕ) (τ : ℝ) (α : Fin (N + 1) → ℝ) (m : Fin n) : ℝ :=
  (∑ i : Fin (N + 1), α i • (clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - i.1))) 0 m

theorem aggStateWeight_def (n N : ℕ) (τ : ℝ) (α : Fin (N + 1) → ℝ) :
    aggStateWeight n N τ α = fun m ↦ (∑ i : Fin (N + 1),
      α i • (clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - i.1))) 0 m := by rfl

@[simp, grind =]
theorem aggStateWeight_apply (n N : ℕ) (τ : ℝ) (α : Fin (N + 1) → ℝ) (m : Fin n) :
    aggStateWeight n N τ α m = (∑ i : Fin (N + 1),
      α i • (clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - i.1))) 0 m := by rfl

/-- Scaling the aggregation weight vector scales `aggStateWeight` by the same factor. -/
theorem aggStateWeight_smul (n N : ℕ) (τ s : ℝ) (α : Fin (N + 1) → ℝ) :
    aggStateWeight n N τ (s • α) = s • aggStateWeight n N τ α := by
  ext m
  simp only [aggStateWeight_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.smul_apply, mul_assoc]
  rw [← Finset.mul_sum]

/-- Vandermonde coordinate factorization of `aggStateWeight`. -/
theorem aggStateWeight_eq_vandermonde (n N : ℕ) (τ : ℝ) (α : Fin (N + 1) → ℝ) (m : Fin n) :
    aggStateWeight n N τ α m =
      τ ^ m.1 / (m.1.factorial : ℝ) * (clockVandermonde n N *ᵥ fun j ↦ α j.rev) m :=
  sum_smul_clockOutputMatrix_mul_clockTransitionMatrix_pow_apply n N τ α m

/-- For $\tau \neq 0$, `aggStateWeight n N τ α` vanishes if and only if the reversed weight
vector lies in the kernel of the rectangular Vandermonde matrix `clockVandermonde n N`. -/
theorem aggStateWeight_eq_zero_iff {n N : ℕ} {τ : ℝ} (hτ : τ ≠ 0) (α : Fin (N + 1) → ℝ) :
    aggStateWeight n N τ α = 0 ↔ (clockVandermonde n N *ᵥ fun j ↦ α j.rev) = 0 := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun m ↦ ?_
  rw [aggStateWeight_eq_vandermonde, Pi.zero_apply, mul_eq_zero, or_iff_right]
  exact div_ne_zero (pow_ne_zero _ hτ) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Whenever $n \le N$, the binomial weights annihilate `aggStateWeight` for every $\tau \in
\mathbb{R}$. -/
theorem aggStateWeight_binomial_eq_zero {n N : ℕ} (h : n ≤ N) (τ : ℝ) :
    aggStateWeight n N τ (binomialAggWeights N) = 0 := by
  ext m
  rw [aggStateWeight_apply, Pi.zero_apply]
  have hsum :
      (∑ i : Fin (N + 1), binomialAggWeights N i •
        (clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - i.1))) =
      clockOutputMatrix n *
        ∑ i : Fin (N + 1), binomialAggWeights N i • clockTransitionMatrix n τ ^ (N - i.1) := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Matrix.mul_smul _ _ _).symm
  rw [hsum, sum_binomialAggWeights_smul_clockTransitionMatrix_pow_eq_zero h τ, Matrix.mul_zero,
    Matrix.zero_apply]

/-- Noise-block weight vectors
$\sum_{j = 0}^i \alpha_j \, C A_\tau^{i - j} \in \mathbb{R}^n$ for $i \in \{0, \dots, N - 1\}$
appearing in `V_N[K]`. -/
def aggNoiseWeight (n N : ℕ) (τ : ℝ) (α : Fin (N + 1) → ℝ) (i : Fin N) (m : Fin n) : ℝ :=
  (∑ j : Fin (i.1 + 1),
    α ⟨j.1, by omega⟩ • (clockOutputMatrix n * clockTransitionMatrix n τ ^ (i.1 - j.1))) 0 m

theorem aggNoiseWeight_def (n N : ℕ) (τ : ℝ) (α : Fin (N + 1) → ℝ) :
    aggNoiseWeight n N τ α = fun i m ↦ (∑ j : Fin (i.1 + 1), α ⟨j.1, by omega⟩ •
      (clockOutputMatrix n * clockTransitionMatrix n τ ^ (i.1 - j.1))) 0 m := by rfl

@[simp, grind =]
theorem aggNoiseWeight_apply (n N : ℕ) (τ : ℝ) (α : Fin (N + 1) → ℝ) (i : Fin N) (m : Fin n) :
    aggNoiseWeight n N τ α i m = (∑ j : Fin (i.1 + 1), α ⟨j.1, by omega⟩ •
      (clockOutputMatrix n * clockTransitionMatrix n τ ^ (i.1 - j.1))) 0 m := by rfl

/-- State-dependent component $X_N[K] = \beta \cdot x[NK]$ of the aggregated process. -/
def aggregatedStatePart {Ω : Type*} {n : ℕ} (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (τ : ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) (ω : Ω) : ℝ :=
  aggStateWeight n N τ α ⬝ᵥ discreteClockState c q W τ (N * K) ω

theorem aggregatedStatePart_def {Ω : Type*} {n : ℕ} (c q : Fin n → ℝ)
    (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) :
    aggregatedStatePart c q W τ N α = fun K ω ↦
      aggStateWeight n N τ α ⬝ᵥ discreteClockState c q W τ (N * K) ω := by rfl

@[simp, grind =]
theorem aggregatedStatePart_apply {Ω : Type*} {n : ℕ} (c q : Fin n → ℝ)
    (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) (ω : Ω) :
    aggregatedStatePart c q W τ N α K ω =
      aggStateWeight n N τ α ⬝ᵥ discreteClockState c q W τ (N * K) ω := by rfl

/-- Noise-only component
$V_N[K] = \sum_{i = 0}^{N - 1} \bigl(\sum_{j = 0}^i \alpha_j C A_\tau^{i - j}\bigr)
v[N(K + 1) - 1 - i]$
of the aggregated process. -/
def aggregatedNoisePart {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (τ : ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin N, aggNoiseWeight n N τ α i ⬝ᵥ discreteClockNoise q W τ (N * (K + 1) - 1 - i.1) ω

theorem aggregatedNoisePart_def {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (τ : ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) :
    aggregatedNoisePart q W τ N α = fun K ω ↦ ∑ i : Fin N,
      aggNoiseWeight n N τ α i ⬝ᵥ discreteClockNoise q W τ (N * (K + 1) - 1 - i.1) ω := by rfl

@[simp, grind =]
theorem aggregatedNoisePart_apply {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (τ : ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) (ω : Ω) :
    aggregatedNoisePart q W τ N α K ω = ∑ i : Fin N,
      aggNoiseWeight n N τ α i ⬝ᵥ discreteClockNoise q W τ (N * (K + 1) - 1 - i.1) ω := by rfl

/-- Almost-sure decomposition $Y_N[K] = X_N[K] + V_N[K]$ of `arXiv:2302.05556` equation (8)
for all $K \in \mathbb{N}$ when $\tau \ge 0$. -/
theorem aggregatedClockProcess_eq_add_ae {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepBrownian W P)
    {τ : ℝ} (hτ : 0 ≤ τ) (c q : Fin n → ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) :
    ∀ᵐ ω ∂P, ∀ K : ℕ, aggregatedClockProcess c q W τ N α K ω =
      aggregatedStatePart c q W τ N α K ω + aggregatedNoisePart q W τ N α K ω := by
  filter_upwards [clockState_add_nat_mul_ae hW c q] with ω hadd K
  have ht_nk : 0 ≤ discreteClockTime τ (N * K) := by rw [discreteClockTime_apply]; positivity
  have hstep : ∀ j : Fin (N + 1), discreteClockState c q W τ (N * (K + 1) - j.1) ω =
      clockTransitionMatrix n τ ^ (N - j.1) *ᵥ discreteClockState c q W τ (N * K) ω +
        ∑ r : Fin (N - j.1), clockTransitionMatrix n τ ^ (N - j.1 - 1 - r.1) *ᵥ
          discreteClockNoise q W τ (N * K + r.1) ω := by
    intro j
    have hj : j.1 ≤ N := Nat.le_of_lt_succ j.2
    have hmul_idx : N * (K + 1) - j.1 = N * K + (N - j.1) := by rw [mul_add_one]; omega
    have htime : discreteClockTime τ (N * (K + 1) - j.1) =
        discreteClockTime τ (N * K) + ((N - j.1 : ℕ) : ℝ) * τ := by
      rw [hmul_idx, discreteClockTime_apply, discreteClockTime_apply, Nat.cast_add]; ring
    rw [discreteClockState_def, htime, hadd (discreteClockTime τ (N * K)) τ ht_nk hτ (N - j.1)]
    simp only [discreteClockState_def, discreteClockNoise_def]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    have hrtime : discreteClockTime τ (N * K) + (r.1 : ℝ) * τ =
        discreteClockTime τ (N * K + r.1) := by
      rw [discreteClockTime_apply, discreteClockTime_apply, Nat.cast_add]; ring
    rw [hrtime]
  rw [aggregatedClockProcess_apply]
  have hsplit : (∑ j : Fin (N + 1), α j * discreteClockReading c q W τ (N * (K + 1) - j.1) ω) =
      (∑ j : Fin (N + 1), α j * ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - j.1)) *ᵥ
        discreteClockState c q W τ (N * K) ω) 0) +
      ∑ j : Fin (N + 1), α j * (clockOutputMatrix n *ᵥ ∑ r : Fin (N - j.1),
        clockTransitionMatrix n τ ^ (N - j.1 - 1 - r.1) *ᵥ
          discreteClockNoise q W τ (N * K + r.1) ω) 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [discreteClockReading_eq_mulVec, hstep j, Matrix.mulVec_add, Pi.add_apply,
      Matrix.mulVec_mulVec, mul_add]
  rw [hsplit]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [aggregatedStatePart_apply]
    simp only [Matrix.mulVec, dotProduct, aggStateWeight_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · have hlhs : (∑ j : Fin (N + 1), α j * (clockOutputMatrix n *ᵥ ∑ r : Fin (N - j.1),
        clockTransitionMatrix n τ ^ (N - j.1 - 1 - r.1) *ᵥ
          discreteClockNoise q W τ (N * K + r.1) ω) 0) =
        ∑ j : Fin (N + 1), ∑ r : Fin (N - j.1), α j * ((clockOutputMatrix n *
          clockTransitionMatrix n τ ^ (N - j.1 - 1 - r.1)) *ᵥ
          discreteClockNoise q W τ (N * K + r.1) ω) 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.mulVec_mulVec]
    have hrhs : aggregatedNoisePart q W τ N α K ω = ∑ i : Fin N, ∑ j : Fin (i.1 + 1),
        α ⟨j.1, by omega⟩ * ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (i.1 - j.1)) *ᵥ
          discreteClockNoise q W τ (N * (K + 1) - 1 - i.1) ω) 0 := by
      rw [aggregatedNoisePart_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dotProduct, aggNoiseWeight_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    let e : (Σ j : Fin (N + 1), Fin (N - j.1)) ≃ (Σ i : Fin N, Fin (i.1 + 1)) :=
      { toFun := fun p ↦ ⟨⟨N - 1 - p.2.1, by have := p.2.2; omega⟩,
          ⟨p.1.1, by have := p.2.2; dsimp only; omega⟩⟩
        invFun := fun s ↦ ⟨⟨s.2.1, by have := s.1.2; have := s.2.2; omega⟩,
          ⟨N - 1 - s.1.1, by have := s.1.2; have := s.2.2; dsimp only; omega⟩⟩
        left_inv := fun p ↦ by
          have hp := p.2.2
          exact Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr (by dsimp only; omega))
        right_inv := fun s ↦ by
          have hs1 := s.1.2; have hs2 := s.2.2
          exact Sigma.ext (Fin.ext (by dsimp only; omega))
            (Fin.heq_ext_iff (by dsimp only; omega) |>.mpr (by simp)) }
    rw [hlhs, hrhs, ← Fintype.sum_sigma (f := fun p : (Σ j : Fin (N + 1), Fin (N - j.1)) ↦
        α p.1 * ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - p.1.1 - 1 - p.2.1)) *ᵥ
          discreteClockNoise q W τ (N * K + p.2.1) ω) 0),
      ← Fintype.sum_sigma (f := fun s : (Σ i : Fin N, Fin (i.1 + 1)) ↦
        α ⟨s.2.1, by have := s.1.2; have := s.2.2; omega⟩ *
          ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (s.1.1 - s.2.1)) *ᵥ
            discreteClockNoise q W τ (N * (K + 1) - 1 - s.1.1) ω) 0)]
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    have hp : p.2.1 < N - p.1.1 := p.2.2
    have hpow : N - p.1.1 - 1 - p.2.1 = N - 1 - p.2.1 - p.1.1 := by omega
    have htime : N * K + p.2.1 = N * (K + 1) - 1 - (N - 1 - p.2.1) := by rw [mul_add_one]; omega
    change α p.1 * ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - p.1.1 - 1 - p.2.1)) *ᵥ
        discreteClockNoise q W τ (N * K + p.2.1) ω) 0 =
      α p.1 * ((clockOutputMatrix n * clockTransitionMatrix n τ ^ (N - 1 - p.2.1 - p.1.1)) *ᵥ
        discreteClockNoise q W τ (N * (K + 1) - 1 - (N - 1 - p.2.1)) ω) 0
    rw [hpow, htime]

/-! ### 3. Square-integrability, moments, orthogonality, and IID Gaussian noise -/

section MomentsAndNoise
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma memLp_discreteClockState_coord (hW : IsIndepBrownian W P) (c q : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ) (m : Fin n) :
    MemLp (fun ω ↦ discreteClockState c q W τ k ω m) 2 P := by
  have ht : 0 ≤ discreteClockTime τ k := by rw [discreteClockTime_apply]; positivity
  simpa only [discreteClockState_apply] using memLp_clockState_coord hW c q ht m

private lemma memLp_discreteClockNoise_coord (hW : IsIndepBrownian W P) (q : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ) (m : Fin n) :
    MemLp (fun ω ↦ discreteClockNoise q W τ k ω m) 2 P := by
  simpa only [discreteClockNoise_apply] using
    memLp_clockStepNoise_coord hW q (discreteClockTime τ k) hτ m

/-- Every state component $X_N[K]$ belongs to $L^2(P)$ when $\tau \ge 0$. -/
theorem memLp_aggregatedStatePart (hW : IsIndepBrownian W P) {τ : ℝ} (hτ : 0 ≤ τ)
    (c q : Fin n → ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) :
    MemLp (aggregatedStatePart c q W τ N α K) 2 P := by
  have hfn : aggregatedStatePart c q W τ N α K = ∑ m : Fin n, fun ω ↦
      aggStateWeight n N τ α m * discreteClockState c q W τ (N * K) ω m := by
    ext ω; simp only [aggregatedStatePart_apply, dotProduct, Finset.sum_apply]
  rw [hfn]
  exact memLp_finsetSum' Finset.univ fun m _ ↦
    (memLp_discreteClockState_coord hW c q hτ (N * K) m).const_mul _

/-- Every noise component $V_N[K]$ belongs to $L^2(P)$ when $\tau \ge 0$. -/
theorem memLp_aggregatedNoisePart (hW : IsIndepBrownian W P) {τ : ℝ} (hτ : 0 ≤ τ)
    (q : Fin n → ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) :
    MemLp (aggregatedNoisePart q W τ N α K) 2 P := by
  have hfn : aggregatedNoisePart q W τ N α K = ∑ i : Fin N, ∑ m : Fin n, fun ω ↦
      aggNoiseWeight n N τ α i m * discreteClockNoise q W τ (N * (K + 1) - 1 - i.1) ω m := by
    ext ω; simp only [aggregatedNoisePart_apply, dotProduct, Finset.sum_apply]
  rw [hfn]
  exact memLp_finsetSum' Finset.univ fun i _ ↦ memLp_finsetSum' Finset.univ fun m _ ↦
    (memLp_discreteClockNoise_coord hW q hτ (N * (K + 1) - 1 - i.1) m).const_mul _

/-- Every aggregated observation $Y_N[K]$ belongs to $L^2(P)$ when $\tau \ge 0$. -/
theorem memLp_aggregatedClockProcess (hW : IsIndepBrownian W P) {τ : ℝ} (hτ : 0 ≤ τ)
    (c q : Fin n → ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) :
    MemLp (aggregatedClockProcess c q W τ N α K) 2 P := by
  refine ((memLp_aggregatedStatePart hW hτ c q N α K).add
    (memLp_aggregatedNoisePart hW hτ q N α K)).ae_eq ?_
  filter_upwards [aggregatedClockProcess_eq_add_ae hW hτ c q N α] with ω hω
  exact (hω K).symm

/-- Expectation of the state part $X_N[K]$ in terms of `aggStateWeight` and `clockMeanState`. -/
theorem integral_aggregatedStatePart_eq (hW : IsIndepBrownian W P) {τ : ℝ} (hτ : 0 ≤ τ)
    (c q : Fin n → ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) :
    ∫ ω, aggregatedStatePart c q W τ N α K ω ∂P =
      aggStateWeight n N τ α ⬝ᵥ clockMeanState c (discreteClockTime τ (N * K)) := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  simp_rw [aggregatedStatePart_apply, dotProduct]
  rw [integral_finsetSum Finset.univ fun m _ ↦
    ((memLp_discreteClockState_coord hW c q hτ (N * K) m).const_mul _).integrable one_le_two]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul]
  have ht : 0 ≤ discreteClockTime τ (N * K) := by rw [discreteClockTime_apply]; positivity
  simpa only [discreteClockState_apply] using
    congrArg (aggStateWeight n N τ α m * ·) (integral_clockState_eq hW c q ht m)

/-- For $1 \le N$ and $\tau \ge 0$, the noise component $K \mapsto V_N[K]$ is a scalar
`IsIIDGaussianProcess`. -/
theorem isIIDGaussianProcess_aggregatedNoisePart (hW : IsIndepBrownian W P) {N : ℕ}
    (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ) (q : Fin n → ℝ) (α : Fin (N + 1) → ℝ) :
    IsIIDGaussianProcess (aggregatedNoisePart q W τ N α) P := by
  rw [aggregatedNoisePart_def]
  exact (isIIDGaussianVecProcess_discreteClockNoise hW q hτ).blockLinear hN (aggNoiseWeight n N τ α)

/-- The noise component $V_N[K]$ has expectation zero for every $N \in \mathbb{N}$ and
$\tau \ge 0$. -/
theorem integral_aggregatedNoisePart_eq_zero (hW : IsIndepBrownian W P) {τ : ℝ} (hτ : 0 ≤ τ)
    (q : Fin n → ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) :
    ∫ ω, aggregatedNoisePart q W τ N α K ω ∂P = 0 := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  simp_rw [aggregatedNoisePart_apply, dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun m _ ↦
    ((memLp_discreteClockNoise_coord hW q hτ (N * (K + 1) - 1 - i.1) m).const_mul _).integrable
      one_le_two]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m _ ↦
    ((memLp_discreteClockNoise_coord hW q hτ (N * (K + 1) - 1 - i.1) m).const_mul _).integrable
      one_le_two]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_const_mul]
  have h0 : ∫ ω, discreteClockNoise q W τ (N * (K + 1) - 1 - i.1) ω m ∂P = 0 := by
    simpa only [discreteClockNoise_apply] using
      integral_clockStepNoise_eq_zero hW q (discreteClockTime τ (N * (K + 1) - 1 - i.1)) hτ m
  rw [h0, mul_zero]

/-- Constant variance of the noise component $V_N[K]$, independent of $K$ and initial state $c$. -/
theorem variance_aggregatedNoisePart_eq (hW : IsIndepBrownian W P) {τ : ℝ} (hτ : 0 ≤ τ)
    (q : Fin n → ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) :
    Var[aggregatedNoisePart q W τ N α K; P] = ∑ i : Fin N,
      aggNoiseWeight n N τ α i ⬝ᵥ (clockDiscreteNoiseCov q τ *ᵥ aggNoiseWeight n N τ α i) := by
  cases N with
  | zero =>
    have hzero : aggregatedNoisePart q W τ 0 α K = 0 := by ext ω; simp [aggregatedNoisePart_apply]
    simp [hzero]
  | succ m =>
    have hN : 1 ≤ m + 1 := Nat.succ_pos m
    have hIID := isIIDGaussianProcess_aggregatedNoisePart hW hN hτ q α
    have := hIID.isProbabilityMeasure
    rw [variance_of_integral_eq_zero (hIID.hasGaussianLaw K).aemeasurable
      (integral_aggregatedNoisePart_eq_zero hW hτ q (m + 1) α K)]
    have hsq := (isIIDGaussianVecProcess_discreteClockNoise hW q hτ).integral_blockLinear_sq_eq
      hN (aggNoiseWeight n (m + 1) τ α) K
    have hcov : Matrix.of (fun r s : Fin n ↦
        ∫ ω, discreteClockNoise q W τ 0 ω r * discreteClockNoise q W τ 0 ω s ∂P) =
        clockDiscreteNoiseCov q τ := by
      ext r s; rw [Matrix.of_apply, integral_discreteClockNoise_mul_eq hW q hτ 0 r s]
    rw [← hcov]
    simpa only [aggregatedNoisePart_def] using hsq

/-- Orthogonality $\mathbb{E}[X_N[K] V_N[K]] = 0$ of `arXiv:2302.05556` equation (9) for all
$K \in \mathbb{N}$ when $\tau \ge 0$. -/
theorem integral_aggregatedStatePart_mul_aggregatedNoisePart_eq_zero
    (hW : IsIndepBrownian W P) {τ : ℝ} (hτ : 0 ≤ τ) (c q : Fin n → ℝ) (N : ℕ)
    (α : Fin (N + 1) → ℝ) (K : ℕ) :
    ∫ ω, aggregatedStatePart c q W τ N α K ω * aggregatedNoisePart q W τ N α K ω ∂P = 0 := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  have hexp : (fun ω ↦ aggregatedStatePart c q W τ N α K ω * aggregatedNoisePart q W τ N α K ω) =
      fun ω ↦ ∑ m : Fin n, ∑ i : Fin N, ∑ r : Fin n,
        (aggStateWeight n N τ α m * aggNoiseWeight n N τ α i r) *
          (discreteClockState c q W τ (N * K) ω m *
            discreteClockNoise q W τ (N * (K + 1) - 1 - i.1) ω r) := by
    ext ω
    rw [aggregatedStatePart_apply, aggregatedNoisePart_apply, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hint_term : ∀ (m : Fin n) (i : Fin N) (r : Fin n), Integrable (fun ω ↦
      (aggStateWeight n N τ α m * aggNoiseWeight n N τ α i r) *
        (discreteClockState c q W τ (N * K) ω m *
          discreteClockNoise q W τ (N * (K + 1) - 1 - i.1) ω r)) P := fun m i r ↦
    ((memLp_discreteClockState_coord hW c q hτ (N * K) m).integrable_mul
      (memLp_discreteClockNoise_coord hW q hτ (N * (K + 1) - 1 - i.1) r)).const_mul _
  rw [hexp, integral_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun r _ ↦ hint_term m i r]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun r _ ↦ hint_term m i r]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun r _ ↦ hint_term m i r]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [integral_const_mul]
  have ht : 0 ≤ discreteClockTime τ (N * K) := by rw [discreteClockTime_apply]; positivity
  have hts : discreteClockTime τ (N * K) ≤ discreteClockTime τ (N * (K + 1) - 1 - i.1) := by
    rw [discreteClockTime_apply, discreteClockTime_apply]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by have := i.2; rw [mul_add_one]; omega)) hτ
  have h0 : ∫ ω, discreteClockState c q W τ (N * K) ω m *
      discreteClockNoise q W τ (N * (K + 1) - 1 - i.1) ω r ∂P = 0 := by
    simpa only [discreteClockState_apply, discreteClockNoise_apply] using
      integral_clockState_mul_clockStepNoise_eq_zero hW c q ht hts hτ m r
  rw [h0, mul_zero]

/-- Expectation of the aggregated process $Y_N[K]$ when $\tau \ge 0$, matching equation
`\eqref{eq:meanY}` of `arXiv:2302.05556`. -/
theorem integral_aggregatedClockProcess_eq (hW : IsIndepBrownian W P) {τ : ℝ} (hτ : 0 ≤ τ)
    (c q : Fin n → ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) :
    ∫ ω, aggregatedClockProcess c q W τ N α K ω ∂P =
      aggStateWeight n N τ α ⬝ᵥ clockMeanState c (discreteClockTime τ (N * K)) := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  have hae : aggregatedClockProcess c q W τ N α K =ᵐ[P] fun ω ↦
      aggregatedStatePart c q W τ N α K ω + aggregatedNoisePart q W τ N α K ω := by
    filter_upwards [aggregatedClockProcess_eq_add_ae hW hτ c q N α] with ω hω using hω K
  rw [integral_congr_ae hae,
    integral_add ((memLp_aggregatedStatePart hW hτ c q N α K).integrable one_le_two)
      ((memLp_aggregatedNoisePart hW hτ q N α K).integrable one_le_two),
    integral_aggregatedStatePart_eq hW hτ c q N α K,
    integral_aggregatedNoisePart_eq_zero hW hτ q N α K, add_zero]

/-- Additive variance decomposition $\mathrm{Var}(Y_N[K]) = \mathrm{Var}(X_N[K]) +
\mathrm{Var}(V_N[K])$ for $\tau \ge 0$. -/
theorem variance_aggregatedClockProcess_eq_add (hW : IsIndepBrownian W P) {τ : ℝ} (hτ : 0 ≤ τ)
    (c q : Fin n → ℝ) (N : ℕ) (α : Fin (N + 1) → ℝ) (K : ℕ) :
    Var[aggregatedClockProcess c q W τ N α K; P] =
      Var[aggregatedStatePart c q W τ N α K; P] + Var[aggregatedNoisePart q W τ N α K; P] := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  have hae : aggregatedClockProcess c q W τ N α K =ᵐ[P] fun ω ↦
      aggregatedStatePart c q W τ N α K ω + aggregatedNoisePart q W τ N α K ω := by
    filter_upwards [aggregatedClockProcess_eq_add_ae hW hτ c q N α] with ω hω using hω K
  have hX := memLp_aggregatedStatePart hW hτ c q N α K
  have hV := memLp_aggregatedNoisePart hW hτ q N α K
  have hcov : cov[aggregatedStatePart c q W τ N α K, aggregatedNoisePart q W τ N α K; P] = 0 := by
    rw [covariance_eq_sub hX hV]
    change (∫ ω, aggregatedStatePart c q W τ N α K ω * aggregatedNoisePart q W τ N α K ω ∂P) -
      (∫ ω, aggregatedStatePart c q W τ N α K ω ∂P) *
        ∫ ω, aggregatedNoisePart q W τ N α K ω ∂P = 0
    rw [integral_aggregatedStatePart_mul_aggregatedNoisePart_eq_zero hW hτ c q N α K,
      integral_aggregatedNoisePart_eq_zero hW hτ q N α K, mul_zero, sub_zero]
  rw [variance_congr hae, variance_fun_add hX hV, hcov, mul_zero, add_zero]

end MomentsAndNoise

/-! ### 4. Theorem 1 (`\label{thm:IIDG}`): sufficiency, necessity, and uniqueness -/

section Theorem1

private lemma isIIDGaussianProcess_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hf : IsIIDGaussianProcess f P) (hfg : ∀ K : ℕ, f K =ᵐ[P] g K) :
    IsIIDGaussianProcess g P := by
  refine ⟨hf.isGaussianProcess.congr hfg, fun k ↦ ?_, fun k k' hkk' ↦ ?_⟩
  · have hk := hf.identDistrib k
    exact ⟨hk.aemeasurable_fst.congr (hfg k), hk.aemeasurable_snd.congr (hfg 0), by
      rw [← Measure.map_congr (hfg k), ← Measure.map_congr (hfg 0), hk.map_eq]⟩
  · rw [← hf.crossMoment_eq_zero hkk']
    refine integral_congr_ae ?_
    filter_upwards [hfg k, hfg k'] with ω hω₁ hω₂ using by rw [hω₁, hω₂]

/-- Sufficiency of scaled binomial weights when $n \le N$, $1 \le N$, and $\tau \ge 0$: the
aggregated clock process `Y_N` is an `IsIIDGaussianProcess` for any initial condition $c$. -/
theorem isIIDGaussianProcess_aggregatedClockProcess_of_le {Ω : Type*} [MeasurableSpace Ω]
    {n N : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepBrownian W P)
    (hle : n ≤ N) (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ) (c q : Fin n → ℝ) (s : ℝ) :
    IsIIDGaussianProcess (aggregatedClockProcess c q W τ N (s • binomialAggWeights N)) P := by
  have hstate : aggStateWeight n N τ (s • binomialAggWeights N) = 0 := by
    rw [aggStateWeight_smul, aggStateWeight_binomial_eq_zero hle τ, smul_zero]
  refine isIIDGaussianProcess_congr
    (isIIDGaussianProcess_aggregatedNoisePart hW hN hτ q (s • binomialAggWeights N)) fun K ↦ ?_
  filter_upwards [aggregatedClockProcess_eq_add_ae hW hτ c q N (s • binomialAggWeights N)]
    with ω hω
  have hX : aggregatedStatePart c q W τ N (s • binomialAggWeights N) K ω = 0 := by
    simp [aggregatedStatePart_apply, hstate]
  linarith [hω K]

/-- Sufficiency of the unscaled binomial weights `binomialAggWeights N` when $n \le N$, $1 \le N$,
and $\tau \ge 0$. -/
theorem isIIDGaussianProcess_aggregatedClockProcess_binomial {Ω : Type*} [MeasurableSpace Ω]
    {n N : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepBrownian W P)
    (hle : n ≤ N) (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ) (c q : Fin n → ℝ) :
    IsIIDGaussianProcess (aggregatedClockProcess c q W τ N (binomialAggWeights N)) P := by
  simpa only [one_smul] using isIIDGaussianProcess_aggregatedClockProcess_of_le hW hle hN hτ c q 1

/-- Necessity of $\beta = 0$ from stationarity (`IdentDistrib (Y_N[1]) (Y_N[0])`) for all initial
values $c$, faithfully following lines 558–600 of `arXiv:2302.05556`: mean stationarity kills
$\beta_0, \dots, \beta_{n - 2}$ and variance stationarity kills $\beta_{n - 1}$ when
$q_{n - 1} \neq 0$, $1 \le n$, $1 \le N$, and $\tau > 0$. -/
theorem aggStateWeight_eq_zero_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {n N : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepBrownian W P)
    (hn : 1 ≤ n) (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {q : Fin n → ℝ} (hq : q ⟨n - 1, by omega⟩ ≠ 0) (α : Fin (N + 1) → ℝ)
    (hId : ∀ c : Fin n → ℝ,
      IdentDistrib (aggregatedClockProcess c q W τ N α 1)
        (aggregatedClockProcess c q W τ N α 0) P P) :
    aggStateWeight n N τ α = 0 := by
  set β : Fin n → ℝ := aggStateWeight n N τ α
  have hmean : ∀ c : Fin n → ℝ, β ⬝ᵥ clockMeanState c (τ * (N : ℝ)) = β ⬝ᵥ c := by
    intro c
    have h1 := integral_aggregatedClockProcess_eq hW hτ.le c q N α 1
    have h0 := integral_aggregatedClockProcess_eq hW hτ.le c q N α 0
    rw [mul_one, discreteClockTime_apply] at h1
    rw [mul_zero, discreteClockTime_apply, Nat.cast_zero, mul_zero, clockMeanState_zero] at h0
    rw [← h1, ← h0]
    exact (hId c).integral_eq
  have hprefix : ∀ k : ℕ, (hk : k < n - 1) → β ⟨k, by omega⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let m₀ : Fin n := ⟨k + 1, by omega⟩
      let k₀ : Fin n := ⟨k, by omega⟩
      have hsingle : β ⬝ᵥ clockMeanState (Pi.single m₀ 1) (τ * (N : ℝ)) = β m₀ := by
        rw [hmean, dotProduct, Finset.sum_eq_single m₀
          (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
          (fun h ↦ False.elim (h (Finset.mem_univ _))), Pi.single_eq_same, mul_one]
      have hcm : ∀ i : Fin n, clockMeanState (Pi.single m₀ 1) (τ * (N : ℝ)) i = if i ≤ m₀ then
          (τ * (N : ℝ)) ^ (m₀.1 - i.1) / ((m₀.1 - i.1).factorial : ℝ) else 0 := fun i ↦ by
        rw [clockMeanState_eq_sum, Finset.sum_eq_single m₀
          (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        split_ifs <;> simp
      have hterm : ∀ i : Fin n, β i * clockMeanState (Pi.single m₀ 1) (τ * (N : ℝ)) i =
          (if i = k₀ then β k₀ * (τ * (N : ℝ)) else 0) + if i = m₀ then β m₀ else 0 := by
        intro i; rw [hcm]
        rcases lt_trichotomy i.1 k with hilt | hieq | higt
        · have hi0 : β i = 0 := ih i.1 hilt (by omega)
          have hik₀ : i ≠ k₀ := fun h ↦ by simp [k₀, Fin.ext_iff] at h; omega
          have him₀ : i ≠ m₀ := fun h ↦ by simp [m₀, Fin.ext_iff] at h; omega
          simp [hi0, hik₀, him₀]
        · have hik₀ : i = k₀ := Fin.ext hieq; subst hik₀
          have him₀ : k₀ ≠ m₀ := fun h ↦ by simp [k₀, m₀, Fin.ext_iff] at h
          have hle : k₀ ≤ m₀ := Fin.le_def.mpr (by dsimp only [k₀, m₀]; omega)
          have hsub : m₀.1 - k₀.1 = 1 := by dsimp only [k₀, m₀]; omega
          simp only [hle, hsub, pow_one, Nat.factorial_one, Nat.cast_one, div_one, him₀,
            ↓reduceIte, add_zero]
        · rcases Nat.eq_or_lt_of_le higt with hieq1 | hgt1
          · have him₀ : i = m₀ := Fin.ext hieq1.symm; subst him₀
            have hik₀ : m₀ ≠ k₀ := fun h ↦ by simp [k₀, m₀, Fin.ext_iff] at h
            have hsub : m₀.1 - m₀.1 = 0 := Nat.sub_self _
            simp only [le_refl, hsub, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
              mul_one, hik₀, ↓reduceIte, zero_add]
          · have hik₀ : i ≠ k₀ := fun h ↦ by simp [k₀, Fin.ext_iff] at h; omega
            have him₀ : i ≠ m₀ := fun h ↦ by simp [m₀, Fin.ext_iff] at h; omega
            have hnle : ¬ i ≤ m₀ := by simp only [m₀, Fin.le_def]; omega
            simp [hik₀, him₀, hnle]
      have hsum_eq : β ⬝ᵥ clockMeanState (Pi.single m₀ 1) (τ * (N : ℝ)) =
          β k₀ * (τ * (N : ℝ)) + β m₀ := by
        simp only [dotProduct, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [hsum_eq] at hsingle
      have hτN : τ * (N : ℝ) ≠ 0 :=
        mul_ne_zero hτ.ne' (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN))
      exact (mul_eq_zero.mp (by linarith : β k₀ * (τ * (N : ℝ)) = 0)).resolve_right hτN
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  have hβ_ne : ∀ i : Fin n, i ≠ i₀ → β i = 0 := fun i hi ↦
    hprefix i.1 (by have hi1 := i.2; have hne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h); omega)
  have hvar_eq : Var[aggregatedStatePart 0 q W τ N α 1; P] =
      Var[aggregatedStatePart 0 q W τ N α 0; P] := by
    have hId0 := (hId 0).variance_eq
    rw [variance_aggregatedClockProcess_eq_add hW hτ.le 0 q N α 1,
      variance_aggregatedClockProcess_eq_add hW hτ.le 0 q N α 0,
      variance_aggregatedNoisePart_eq hW hτ.le q N α 1,
      variance_aggregatedNoisePart_eq hW hτ.le q N α 0] at hId0
    linarith
  have hX_single : ∀ K : ℕ, aggregatedStatePart 0 q W τ N α K =
      fun ω ↦ β i₀ * clockState 0 q W (discreteClockTime τ (N * K)) ω i₀ := fun K ↦ by
    ext ω
    rw [aggregatedStatePart_apply, dotProduct, Finset.sum_eq_single i₀
      (fun i _ hi ↦ by rw [show aggStateWeight n N τ α i = 0 from hβ_ne i hi, zero_mul])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [discreteClockState_apply, β]
  rw [hX_single 1, hX_single 0, variance_const_mul, variance_const_mul] at hvar_eq
  have hvar0 : Var[fun ω ↦ clockState 0 q W (discreteClockTime τ (N * 0)) ω i₀; P] = 0 := by
    rw [mul_zero, discreteClockTime_apply, Nat.cast_zero, mul_zero,
      variance_clockState_coord_eq hW 0 q le_rfl i₀]
    exact Finset.sum_eq_zero fun m _ ↦ by
      split_ifs <;> [rw [zero_pow (Nat.succ_ne_zero _), mul_zero]; rfl]
  have hvar1 : Var[fun ω ↦ clockState 0 q W (discreteClockTime τ (N * 1)) ω i₀; P] =
      (q i₀) ^ 2 * (τ * (N : ℝ)) := by
    rw [mul_one, discreteClockTime_apply, variance_clockState_coord_eq hW 0 q (by positivity) i₀,
      Finset.sum_eq_single i₀]
    · have hcoeff : allanStateCovCoeff i₀.1 i₀.1 i₀.1 = 1 := by
        rw [allanStateCovCoeff_def]; norm_num
      simp only [le_refl, ↓reduceIte, Nat.sub_self, mul_zero, zero_add, pow_one, hcoeff, one_mul]
    · intro m _ hm
      have hnle : ¬ i₀ ≤ m := by
        have hm1 := m.2; have hne : m.1 ≠ n - 1 := fun h ↦ hm (Fin.ext h)
        simp only [i₀, Fin.le_def]; omega
      simp [hnle]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  rw [hvar0, hvar1, mul_zero] at hvar_eq
  have hpos : (q i₀) ^ 2 * (τ * (N : ℝ)) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq)
    (mul_ne_zero hτ.ne' (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)))
  have hβi₀ : β i₀ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hvar_eq).resolve_right hpos)
  ext i
  by_cases hi : i = i₀ <;> [subst hi; exact hβ_ne i hi]
  exact hβi₀

/-- Necessity of $\beta = 0$ from `IsIIDGaussianProcess` for all initial values $c$, using only
the zero-mean property at $K = 0$ (hence valid without $q \neq 0$ and for every $N \in \mathbb{N}$
and $\tau \ge 0$). -/
theorem aggStateWeight_eq_zero_of_isIIDGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {n N : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepBrownian W P)
    {τ : ℝ} (hτ : 0 ≤ τ) (q : Fin n → ℝ) (α : Fin (N + 1) → ℝ)
    (hIID : ∀ c : Fin n → ℝ, IsIIDGaussianProcess (aggregatedClockProcess c q W τ N α) P) :
    aggStateWeight n N τ α = 0 := by
  have hdot : ∀ c : Fin n → ℝ, aggStateWeight n N τ α ⬝ᵥ c = 0 := fun c ↦ by
    have hmean0 := (hIID c).integral_eq_zero 0
    rw [integral_aggregatedClockProcess_eq hW hτ c q N α 0, mul_zero, discreteClockTime_apply,
      Nat.cast_zero, mul_zero, clockMeanState_zero] at hmean0
    exact hmean0
  exact dotProduct_self_eq_zero.mp (hdot (aggStateWeight n N τ α))

/-- Main existence characterization of Theorem 1 (`\label{thm:IIDG}`): for $1 \le n$ and
$\tau > 0$, there exists a nonzero weight vector $\alpha$ making `Y_N` an `IsIIDGaussianProcess`
for every initial value $c$ if and only if $n \le N$. -/
theorem exists_weights_isIIDGaussianProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    {n N : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepBrownian W P)
    (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) (q : Fin n → ℝ) :
    (∃ α : Fin (N + 1) → ℝ, α ≠ 0 ∧
        ∀ c : Fin n → ℝ, IsIIDGaussianProcess (aggregatedClockProcess c q W τ N α) P) ↔
      n ≤ N := by
  refine ⟨?_, fun hle ↦ ⟨binomialAggWeights N, binomialAggWeights_ne_zero N, fun c ↦
    isIIDGaussianProcess_aggregatedClockProcess_binomial hW hle (hn.trans hle) hτ.le c q⟩⟩
  rintro ⟨α, hα_ne, hIID⟩
  have hβ := aggStateWeight_eq_zero_of_isIIDGaussianProcess hW hτ.le q α hIID
  rw [aggStateWeight_eq_zero_iff hτ.ne'] at hβ
  by_contra hnot
  have hrev0 : (fun j : Fin (N + 1) ↦ α j.rev) = 0 :=
    (clockVandermonde_mulVec_eq_zero_iff_of_lt (Nat.lt_of_not_ge hnot) _).mp hβ
  exact hα_ne (funext fun i ↦ by
    simpa only [Fin.rev_rev, Pi.zero_apply] using congr_fun hrev0 i.rev)

/-- Nonzero-entry variant of Theorem 1 (`\label{thm:IIDG}`), matching equation `(7)` where every
weight $\alpha_i$ is nonzero: such a weight vector exists if and only if $n \le N$. -/
theorem exists_all_ne_zero_weights_isIIDGaussianProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    {n N : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepBrownian W P)
    (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) (q : Fin n → ℝ) :
    (∃ α : Fin (N + 1) → ℝ, (∀ i : Fin (N + 1), α i ≠ 0) ∧
        ∀ c : Fin n → ℝ, IsIIDGaussianProcess (aggregatedClockProcess c q W τ N α) P) ↔
      n ≤ N :=
  ⟨fun ⟨α, hα_all, hIID⟩ ↦ (exists_weights_isIIDGaussianProcess_iff hW hn hτ q).mp
      ⟨α, fun h ↦ hα_all 0 (congr_fun h 0), hIID⟩,
    fun hle ↦ ⟨binomialAggWeights N, binomialAggWeights_entry_ne_zero N, fun c ↦
      isIIDGaussianProcess_aggregatedClockProcess_binomial hW hle (hn.trans hle) hτ.le c q⟩⟩

/-- Unconstrained uniqueness part of Theorem 1 (`\label{thm:IIDG}`) at $N = n$: `Y_n` is an
`IsIIDGaussianProcess` for every initial value $c$ if and only if $\alpha$ is a scalar multiple of
`binomialAggWeights n`. -/
theorem isIIDGaussianProcess_aggregatedClockProcess_iff_smul {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepBrownian W P)
    (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) (q : Fin n → ℝ) (α : Fin (n + 1) → ℝ) :
    (∀ c : Fin n → ℝ, IsIIDGaussianProcess (aggregatedClockProcess c q W τ n α) P) ↔
      ∃ s : ℝ, α = s • binomialAggWeights n := by
  refine ⟨fun hIID ↦ ?_, fun ⟨s, hs⟩ c ↦ hs ▸
    isIIDGaussianProcess_aggregatedClockProcess_of_le hW le_rfl hn hτ.le c q s⟩
  have hβ := aggStateWeight_eq_zero_of_isIIDGaussianProcess hW hτ.le q α hIID
  rwa [aggStateWeight_eq_zero_iff hτ.ne', clockVandermonde_mulVec_rev_eq_zero_iff] at hβ

/-- Essential uniqueness of Theorem 1 (`\label{thm:IIDG}`) at $N = n$: a nonzero weight vector
$\alpha$ yields an `IsIIDGaussianProcess` for every initial value $c$ if and only if $\alpha$ is a
nonzero scalar multiple of `binomialAggWeights n`. -/
theorem unique_weights_isIIDGaussianProcess_eq {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepBrownian W P)
    (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) (q : Fin n → ℝ) (α : Fin (n + 1) → ℝ) :
    (α ≠ 0 ∧ ∀ c : Fin n → ℝ, IsIIDGaussianProcess (aggregatedClockProcess c q W τ n α) P) ↔
      ∃ s : ℝ, s ≠ 0 ∧ α = s • binomialAggWeights n := by
  constructor
  · rintro ⟨hα, hIID⟩
    obtain ⟨s, rfl⟩ := (isIIDGaussianProcess_aggregatedClockProcess_iff_smul hW hn hτ q α).mp hIID
    exact ⟨s, fun hs ↦ hα (by rw [hs, zero_smul]), rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨smul_ne_zero hs (binomialAggWeights_ne_zero n),
      (isIIDGaussianProcess_aggregatedClockProcess_iff_smul hW hn hτ q _).mpr ⟨s, rfl⟩⟩

/-! ### 5. Joint non-vacuity and sharpness witness -/

/-- Joint non-vacuity and sharpness witness on the canonical $3$-dimensional glued Wiener space:
for $n = 3$, $c = (1, 2, 3)$, $q = (1, 1, 1)$, and $\tau = 1$, binomial aggregation at $N = 3$
produces a non-degenerate `IsIIDGaussianProcess` with strictly positive constant variance, whereas
at $N = 2$ no nonzero weight vector $\alpha \in \mathbb{R}^3$ can stationarize `Y_2` across all
initial values. -/
theorem exists_nontrivial_stationarizedClockProcess :
    let W := piGluedWienerProcess (Fin 3)
    let P := piGluedWienerMeasure (Fin 3)
    let c : Fin 3 → ℝ := ![1, 2, 3]
    let q : Fin 3 → ℝ := ![1, 1, 1]
    Nontrivial (Fin 3 → ℕ → C(unitInterval, ℝ)) ∧
      IsIIDGaussianProcess (aggregatedClockProcess c q W 1 3 (binomialAggWeights 3)) P ∧
      (∀ K : ℕ, 0 < Var[aggregatedClockProcess c q W 1 3 (binomialAggWeights 3) K; P]) ∧
      (∀ α : Fin 3 → ℝ, α ≠ 0 →
        ¬ ∀ c' : Fin 3 → ℝ, IsIIDGaussianProcess (aggregatedClockProcess c' q W 1 2 α) P) := by
  dsimp only
  have hW := isIndepBrownian_piGluedWienerProcess (Fin 3)
  let W := piGluedWienerProcess (Fin 3)
  let P := piGluedWienerMeasure (Fin 3)
  let c : Fin 3 → ℝ := ![1, 2, 3]
  let q : Fin 3 → ℝ := ![1, 1, 1]
  refine ⟨inferInstance,
    isIIDGaussianProcess_aggregatedClockProcess_binomial hW le_rfl (by omega) zero_le_one c q,
    ?_, fun α hα hIID ↦ by
      have h32 : 3 ≤ 2 := (exists_weights_isIIDGaussianProcess_iff hW (by omega) one_pos q).mp
        ⟨α, hα, hIID⟩
      omega⟩
  intro K
  have hcongr : aggregatedClockProcess c q W 1 3 (binomialAggWeights 3) K =ᵐ[P]
      aggregatedNoisePart q W 1 3 (binomialAggWeights 3) K := by
    filter_upwards [aggregatedClockProcess_eq_add_ae hW zero_le_one c q 3 (binomialAggWeights 3)]
      with ω hω
    have hX : aggregatedStatePart c q W 1 3 (binomialAggWeights 3) K ω = 0 := by
      simp [aggregatedStatePart_apply, aggStateWeight_binomial_eq_zero le_rfl 1]
    linarith [hω K]
  rw [variance_congr hcongr, variance_aggregatedNoisePart_eq hW zero_le_one q 3 _ K]
  have hnonneg : ∀ i : Fin 3, 0 ≤ aggNoiseWeight 3 3 1 (binomialAggWeights 3) i ⬝ᵥ
      (clockDiscreteNoiseCov q 1 *ᵥ aggNoiseWeight 3 3 1 (binomialAggWeights 3) i) := fun i ↦ by
    rw [dotProduct_mulVec_clockDiscreteNoiseCov]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have h0_pos : 0 < aggNoiseWeight 3 3 1 (binomialAggWeights 3) 0 ⬝ᵥ
      (clockDiscreteNoiseCov q 1 *ᵥ aggNoiseWeight 3 3 1 (binomialAggWeights 3) 0) := by
    let u := aggNoiseWeight 3 3 1 (binomialAggWeights 3) 0
    have hu0 : u 0 = 1 := by simp [u, aggNoiseWeight_apply, clockOutputMatrix_apply]
    rw [dotProduct_mulVec_clockDiscreteNoiseCov]
    have hterm_nn : ∀ m : Fin 3, 0 ≤ (q m) ^ 2 * ∫ t in (0 : ℝ)..1, (∑ j : Fin 3,
        if j ≤ m then u j * t ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ) else 0) ^ 2 := fun m ↦
      mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    have hm0 : (q 0) ^ 2 * ∫ t in (0 : ℝ)..1, (∑ j : Fin 3, if j ≤ (0 : Fin 3) then
        u j * t ^ ((0 : Fin 3).1 - j.1) / (((0 : Fin 3).1 - j.1).factorial : ℝ) else 0) ^ 2 =
        1 := by
      have hsum0 : ∀ t : ℝ, (∑ j : Fin 3, if j ≤ (0 : Fin 3) then
          u j * t ^ ((0 : Fin 3).1 - j.1) / (((0 : Fin 3).1 - j.1).factorial : ℝ) else 0) =
          1 := fun t ↦ by
        rw [Finset.sum_eq_single (0 : Fin 3) (fun j _ hj ↦ by
            simp [show ¬ j ≤ (0 : Fin 3) from fun h ↦ hj (Fin.ext (Nat.le_zero.mp h))])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [hu0]
      simp_rw [hsum0]; simp [q]
    linarith [Finset.single_le_sum (fun m _ ↦ hterm_nn m) (Finset.mem_univ (0 : Fin 3))]
  linarith [Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ (0 : Fin 3))]

end Theorem1
end Papers.arxiv_2302_05556
end
