module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Ishizaki, Taichi Ichimura,
   Takahiro Kawaguchi, Yuichiro Yano, Yuko Hanado, "Higher-Order Allan Variance for Atomic
   Clocks of Arbitrary Order: Mathematical Foundation", arXiv:2302.05556 (v3),
   https://arxiv.org/abs/2302.05556, DOI: https://doi.org/10.1088/1681-7575/ad02fe. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Binomial Aggregation, Rectangular Vandermonde Kernels, and Higher-Order Allan Coefficients

Pure algebraic, combinatorial, and polynomial-integral infrastructure for the time-domain analysis
of higher-order Allan variance (`arXiv:2302.05556v3`,
`manuscript4.0.tex`, Sections III and IV).

## Main declarations

- **Binomial aggregation weights and forward differences**:
  - `Papers.«arxiv-2302.05556».binomialAggWeights`,
    `Papers.«arxiv-2302.05556».binomialAggWeights_def`,
    `Papers.«arxiv-2302.05556».binomialAggWeights_apply`,
    `Papers.«arxiv-2302.05556».binomialAggWeights_zero_right`,
    `Papers.«arxiv-2302.05556».binomialAggWeights_entry_ne_zero`,
    `Papers.«arxiv-2302.05556».binomialAggWeights_ne_zero`.
  - `Papers.«arxiv-2302.05556».fwdDiff_iter_eq_sum_binomialAggWeights`,
    `Papers.«arxiv-2302.05556».fwdDiff_two_apply`,
    `Papers.«arxiv-2302.05556».fwdDiff_three_apply`.
- **Rectangular Vandermonde matrix and kernel characterization**:
  - `Papers.«arxiv-2302.05556».clockVandermonde`,
    `Papers.«arxiv-2302.05556».clockVandermonde_def`,
    `Papers.«arxiv-2302.05556».clockVandermonde_apply`,
    `Papers.«arxiv-2302.05556».clockVandermonde_mulVec_rev_apply`.
  - `Papers.«arxiv-2302.05556».clockVandermonde_mulVec_eq_zero_iff_of_lt`,
    `Papers.«arxiv-2302.05556».sum_binomialAggWeights_mul_sub_pow_eq_zero`,
    `Papers.«arxiv-2302.05556».clockVandermonde_mulVec_rev_binomialAggWeights`,
    `Papers.«arxiv-2302.05556».clockVandermonde_mulVec_rev_eq_zero_iff`.
- **Higher-order Allan normalization constant and noise coefficients**:
  - `Papers.«arxiv-2302.05556».allanNormConst`,
    `Papers.«arxiv-2302.05556».allanNormConst_def`,
    `Papers.«arxiv-2302.05556».allanNormConst_eq_sum_sq`,
    `Papers.«arxiv-2302.05556».allanNormConst_pos`,
    `Papers.«arxiv-2302.05556».allanNormConst_ne_zero`,
    `Papers.«arxiv-2302.05556».allanNormConst_zero`,
    `Papers.«arxiv-2302.05556».allanNormConst_one`,
    `Papers.«arxiv-2302.05556».allanNormConst_two`,
    `Papers.«arxiv-2302.05556».allanNormConst_three`.
  - `Papers.«arxiv-2302.05556».allanCoeff`, `Papers.«arxiv-2302.05556».allanCoeff_def`,
    `Papers.«arxiv-2302.05556».allanCoeff_zero`,
    `Papers.«arxiv-2302.05556».sum_integral_binomial_shift_pow_sq`,
    `Papers.«arxiv-2302.05556».allanCoeff_two_one`,
    `Papers.«arxiv-2302.05556».allanCoeff_two_two`,
    `Papers.«arxiv-2302.05556».allanCoeff_three_one`,
    `Papers.«arxiv-2302.05556».allanCoeff_three_two`.
- **Time-dependent drift/state coefficients and Stirling-number vanishing criterion**:
  - `Papers.«arxiv-2302.05556».allanGamma`, `Papers.«arxiv-2302.05556».allanGamma_def`,
    `Papers.«arxiv-2302.05556».sum_binomialAggWeights_pow_eq_mul_allanGamma`.
  - `Papers.«arxiv-2302.05556».sum_choose_alt_pow_eq_factorial_mul_stirlingSecond`,
    `Papers.«arxiv-2302.05556».stirlingSecond_pos_of_le`,
    `Papers.«arxiv-2302.05556».allanGamma_eq_zero_of_le`,
    `Papers.«arxiv-2302.05556».allanGamma_eq_zero_iff`,
    `Papers.«arxiv-2302.05556».allanGamma_succ`,
    `Papers.«arxiv-2302.05556».allanGamma_two_one`,
    `Papers.«arxiv-2302.05556».allanGamma_two_two`,
    `Papers.«arxiv-2302.05556».allanGamma_two_three`,
    `Papers.«arxiv-2302.05556».allanGamma_three_one`,
    `Papers.«arxiv-2302.05556».allanGamma_three_two`,
    `Papers.«arxiv-2302.05556».allanGamma_three_three`.

## Source correspondence

Corresponds to `arXiv:2302.05556v3` (`manuscript4.0.tex`):
- Section III.B (`\label{thm:IIDG}`, `\eqref{eq:bicoe}`, lines 521–659):
  `Papers.«arxiv-2302.05556».binomialAggWeights`,
  `Papers.«arxiv-2302.05556».binomialAggWeights_entry_ne_zero`,
  `Papers.«arxiv-2302.05556».binomialAggWeights_ne_zero`,
  `Papers.«arxiv-2302.05556».clockVandermonde`,
  `Papers.«arxiv-2302.05556».clockVandermonde_mulVec_eq_zero_iff_of_lt`,
  `Papers.«arxiv-2302.05556».sum_binomialAggWeights_mul_sub_pow_eq_zero`,
  `Papers.«arxiv-2302.05556».clockVandermonde_mulVec_rev_binomialAggWeights`,
  `Papers.«arxiv-2302.05556».clockVandermonde_mulVec_rev_eq_zero_iff`.
- Section IV.A (`\label{def:hoaver}`, `\eqref{eq:highdiff}`, `\eqref{eq:hoallan}`, lines 675–745):
  `Papers.«arxiv-2302.05556».fwdDiff_iter_eq_sum_binomialAggWeights`,
  `Papers.«arxiv-2302.05556».fwdDiff_two_apply`,
  `Papers.«arxiv-2302.05556».fwdDiff_three_apply`,
  `Papers.«arxiv-2302.05556».allanNormConst`,
  `Papers.«arxiv-2302.05556».allanNormConst_eq_sum_sq`,
  `Papers.«arxiv-2302.05556».allanNormConst_pos`,
  `Papers.«arxiv-2302.05556».allanNormConst_two`,
  `Papers.«arxiv-2302.05556».allanNormConst_three`.
- Section IV.B (`\label{thm:highallan}`, `\eqref{eq:highallan}`, lines 762–964):
  `Papers.«arxiv-2302.05556».allanGamma`,
  `Papers.«arxiv-2302.05556».sum_binomialAggWeights_pow_eq_mul_allanGamma`,
  `Papers.«arxiv-2302.05556».allanCoeff`, `Papers.«arxiv-2302.05556».allanCoeff_zero`,
  `Papers.«arxiv-2302.05556».sum_integral_binomial_shift_pow_sq`.
- Section IV.C (`\label{lem:bicsum}`, lines 1099–1161):
  `Papers.«arxiv-2302.05556».sum_choose_alt_pow_eq_factorial_mul_stirlingSecond`,
  `Papers.«arxiv-2302.05556».stirlingSecond_pos_of_le`,
  `Papers.«arxiv-2302.05556».allanGamma_eq_zero_of_le`,
  `Papers.«arxiv-2302.05556».allanGamma_eq_zero_iff`,
  `Papers.«arxiv-2302.05556».allanGamma_succ`.
- Section IV.D (`\eqref{eq:suballan}`, `\eqref{eq:subhad}`, lines 1201–1219):
  `Papers.«arxiv-2302.05556».allanCoeff_two_one`,
  `Papers.«arxiv-2302.05556».allanCoeff_two_two`,
  `Papers.«arxiv-2302.05556».allanCoeff_three_one`,
  `Papers.«arxiv-2302.05556».allanCoeff_three_two`,
  `Papers.«arxiv-2302.05556».allanGamma_two_one`,
  `Papers.«arxiv-2302.05556».allanGamma_two_two`,
  `Papers.«arxiv-2302.05556».allanGamma_two_three`,
  `Papers.«arxiv-2302.05556».allanGamma_three_one`,
  `Papers.«arxiv-2302.05556».allanGamma_three_two`,
  `Papers.«arxiv-2302.05556».allanGamma_three_three`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05556

open scoped Matrix

/-! ### 1. Binomial aggregation weights and forward-difference bridge -/

/-- The alternating binomial aggregation weights $\alpha_i = \binom{N}{i} (-1)^i$ for
$i \in \{0, \dots, N\}$. -/
def binomialAggWeights (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  (N.choose i.1 : ℝ) * (-1 : ℝ) ^ i.1

theorem binomialAggWeights_def (N : ℕ) :
    binomialAggWeights N = fun i ↦ (N.choose i.1 : ℝ) * (-1 : ℝ) ^ i.1 := by
  rfl

@[simp, grind =]
theorem binomialAggWeights_apply (N : ℕ) (i : Fin (N + 1)) :
    binomialAggWeights N i = (N.choose i.1 : ℝ) * (-1 : ℝ) ^ i.1 := by
  rfl

/-- At index $0$, the binomial aggregation weight equals $1$. -/
theorem binomialAggWeights_zero_right (N : ℕ) : binomialAggWeights N 0 = 1 := by
  simp

/-- Every entry of `binomialAggWeights N` is nonzero. -/
theorem binomialAggWeights_entry_ne_zero (N : ℕ) (i : Fin (N + 1)) :
    binomialAggWeights N i ≠ 0 := by
  rw [binomialAggWeights_apply]
  refine mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.2)).ne'

/-- The weight vector `binomialAggWeights N` is nonzero for every $N \in \mathbb{N}$. -/
theorem binomialAggWeights_ne_zero (N : ℕ) : binomialAggWeights N ≠ 0 := by
  intro h
  exact binomialAggWeights_entry_ne_zero N 0 (congr_fun h 0)

section ForwardDiff

variable {M : Type*} [AddCommMonoid M]

/-- The $N$-th forward difference with step $\tau$ at $t$ equals the linear aggregation of shifted
values $f(t + (N - i)\tau)$ weighted by `binomialAggWeights N`. -/
theorem fwdDiff_iter_eq_sum_binomialAggWeights (f : M → ℝ) (τ t : M) (N : ℕ) :
    (fwdDiff τ)^[N] f t =
      ∑ i : Fin (N + 1), binomialAggWeights N i * f (t + (N - i.1) • τ) := by
  rw [fwdDiff_iter_eq_sum_shift, ← Fin.sum_univ_eq_sum_range]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 ≤ N := Nat.le_of_lt_succ i.2
  have hrev : (Fin.revPerm i).1 = N - i.1 := by simp [Fin.val_rev]
  rw [hrev, Nat.sub_sub_self hi, Nat.choose_symm hi, zsmul_eq_mul, binomialAggWeights_apply]
  push_cast
  ring

/-- Explicit expansion of the second-order forward difference
$\Delta_\tau^2 f(t) = f(t + 2\tau) - 2 f(t + \tau) + f(t)$. -/
theorem fwdDiff_two_apply (f : M → ℝ) (τ t : M) :
    (fwdDiff τ)^[2] f t = f (t + 2 • τ) - 2 * f (t + τ) + f t := by
  have h2 : (t + τ) + τ = t + 2 • τ := by rw [add_assoc, ← two_nsmul]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, fwdDiff, h2]
  ring

/-- Explicit expansion of the third-order forward difference
$\Delta_\tau^3 f(t) = f(t + 3\tau) - 3 f(t + 2\tau) + 3 f(t + \tau) - f(t)$. -/
theorem fwdDiff_three_apply (f : M → ℝ) (τ t : M) :
    (fwdDiff τ)^[3] f t =
      f (t + 3 • τ) - 3 * f (t + 2 • τ) + 3 * f (t + τ) - f t := by
  have h2 : (t + τ) + τ = t + 2 • τ := by rw [add_assoc, ← two_nsmul]
  have h3 : (t + τ) + 2 • τ = t + 3 • τ := by
    rw [add_assoc, show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]
  calc
    (fwdDiff τ)^[3] f t = fwdDiff τ ((fwdDiff τ)^[2] f) t :=
      congr_fun (Function.iterate_succ_apply' (fwdDiff τ) 2 f) t
    _ = (fwdDiff τ)^[2] f (t + τ) - (fwdDiff τ)^[2] f t := rfl
    _ = (f ((t + τ) + 2 • τ) - 2 * f ((t + τ) + τ) + f (t + τ)) -
          (f (t + 2 • τ) - 2 * f (t + τ) + f t) := by
        rw [fwdDiff_two_apply, fwdDiff_two_apply]
    _ = f (t + 3 • τ) - 3 * f (t + 2 • τ) + 3 * f (t + τ) - f t := by
        rw [h3, h2]
        ring

end ForwardDiff

/-! ### 2. Rectangular Vandermonde matrix and kernel characterization -/

/-- The $n \times (N + 1)$ rectangular Vandermonde matrix with $(m, j)$-entry $j^m$ for
$m \in \{0, \dots, n - 1\}$ and $j \in \{0, \dots, N\}$. -/
def clockVandermonde (n N : ℕ) : Matrix (Fin n) (Fin (N + 1)) ℝ :=
  Matrix.of fun m j ↦ (j.1 : ℝ) ^ m.1

theorem clockVandermonde_def (n N : ℕ) :
    clockVandermonde n N = Matrix.of fun m j ↦ (j.1 : ℝ) ^ m.1 := by
  rfl

@[simp, grind =]
theorem clockVandermonde_apply (n N : ℕ) (m : Fin n) (j : Fin (N + 1)) :
    clockVandermonde n N m j = (j.1 : ℝ) ^ m.1 := by
  rfl

/-- Coordinate formula for `clockVandermonde n N` acting on a reversed vector `j ↦ α j.rev`. -/
theorem clockVandermonde_mulVec_rev_apply (n N : ℕ) (α : Fin (N + 1) → ℝ) (m : Fin n) :
    (clockVandermonde n N *ᵥ fun j ↦ α j.rev) m =
      ∑ i : Fin (N + 1), α i * ((N - i.1 : ℕ) : ℝ) ^ m.1 := by
  simp only [Matrix.mulVec, dotProduct, clockVandermonde_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrev : (Fin.revPerm i).1 = N - i.1 := by simp [Fin.val_rev]
  have hrev2 : (Fin.revPerm i).rev = i := Fin.rev_rev i
  rw [hrev, hrev2, mul_comm]

/-- When $N < n$, the rectangular Vandermonde matrix `clockVandermonde n N` has trivial kernel. -/
theorem clockVandermonde_mulVec_eq_zero_iff_of_lt {n N : ℕ} (h : N < n)
    (v : Fin (N + 1) → ℝ) :
    clockVandermonde n N *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hinj : Function.Injective (fun j : Fin (N + 1) ↦ (j.1 : ℝ)) := by
      intro a b hab
      exact Fin.ext (Nat.cast_inj.mp hab)
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun m ↦ ?_
    have hm := congr_fun hv (Fin.castLE h m)
    simp only [Matrix.mulVec, dotProduct, clockVandermonde_apply, Fin.val_castLE,
      Pi.zero_apply] at hm
    simpa only [mul_comm] using hm
  · rintro rfl
    exact Matrix.mulVec_zero _

/-- Alternating binomial weights annihilate shifted monomials $(N - i)^m$ of degree $m < N$. -/
theorem sum_binomialAggWeights_mul_sub_pow_eq_zero {N m : ℕ} (hm : m < N) :
    ∑ i : Fin (N + 1), binomialAggWeights N i * ((N - i.1 : ℕ) : ℝ) ^ m = 0 := by
  have h0 : (fwdDiff (1 : ℝ))^[N] (fun r : ℝ ↦ r ^ m) 0 = 0 :=
    congr_fun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hm) 0
  rw [fwdDiff_iter_eq_sum_binomialAggWeights] at h0
  simpa only [zero_add, nsmul_one] using h0

/-- For $n \le N$, the reversed binomial weight vector lies in the right kernel of
`clockVandermonde n N`. -/
theorem clockVandermonde_mulVec_rev_binomialAggWeights {n N : ℕ} (h : n ≤ N) :
    (clockVandermonde n N *ᵥ fun j ↦ binomialAggWeights N j.rev) = 0 := by
  ext m
  rw [clockVandermonde_mulVec_rev_apply, Pi.zero_apply]
  exact sum_binomialAggWeights_mul_sub_pow_eq_zero (lt_of_lt_of_le m.2 h)

/-- At $N = n$, a reversed weight vector lies in the kernel of `clockVandermonde n n` if and only
if the weight vector is a scalar multiple of `binomialAggWeights n`. -/
theorem clockVandermonde_mulVec_rev_eq_zero_iff (n : ℕ) (α : Fin (n + 1) → ℝ) :
    (clockVandermonde n n *ᵥ fun j ↦ α j.rev) = 0 ↔
      ∃ s : ℝ, α = s • binomialAggWeights n := by
  constructor
  · intro hα
    refine ⟨α 0, ?_⟩
    let δ : Fin (n + 1) → ℝ := α - α 0 • binomialAggWeights n
    let w : Fin (n + 1) → ℝ := fun j ↦ δ j.rev
    have hw_ker : clockVandermonde n n *ᵥ w = 0 := by
      have hw_eq : w = (fun j ↦ α j.rev) - α 0 • fun j ↦ binomialAggWeights n j.rev := rfl
      rw [hw_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hα,
        clockVandermonde_mulVec_rev_binomialAggWeights le_rfl, smul_zero, sub_zero]
    have hw_last : w (Fin.last n) = 0 := by
      simp only [w, δ, Fin.rev_last, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        binomialAggWeights_zero_right, mul_one, sub_self]
    have hinj : Function.Injective (fun j : Fin n ↦ (j.1 : ℝ)) := by
      intro a b hab
      exact Fin.ext (Nat.cast_inj.mp hab)
    have hw_init : (fun j : Fin n ↦ w j.castSucc) = 0 := by
      refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun m ↦ ?_
      have hm := congr_fun hw_ker m
      simp only [Matrix.mulVec, dotProduct, clockVandermonde_apply, Pi.zero_apply] at hm
      rw [Fin.sum_univ_castSucc, hw_last, mul_zero, add_zero] at hm
      simpa only [Fin.val_castSucc, mul_comm] using hm
    have hw_zero : ∀ k : Fin (n + 1), w k = 0 :=
      Fin.lastCases hw_last fun j ↦ congr_fun hw_init j
    ext i
    have hδi : δ i = 0 := by
      have hw_rev : δ i.rev.rev = 0 := hw_zero i.rev
      rwa [Fin.rev_rev] at hw_rev
    exact sub_eq_zero.mp hδi
  · rintro ⟨s, rfl⟩
    have hsmul :
        (fun j : Fin (n + 1) ↦ (s • binomialAggWeights n) j.rev) =
          s • fun j ↦ binomialAggWeights n j.rev := rfl
    rw [hsmul, Matrix.mulVec_smul, clockVandermonde_mulVec_rev_binomialAggWeights le_rfl,
      smul_zero]

/-! ### 3. Normalization constant `allanNormConst` and noise coefficients `allanCoeff` -/

/-- The normalization constant
$r_0^{(N)} = \sum_{i=0}^{N-1} \sum_{j_1=0}^i \sum_{j_2=0}^i (-1)^{j_1 + j_2}
  \binom{N}{j_1} \binom{N}{j_2}$
of the $N$-th order Allan variance. -/
def allanNormConst (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j₁ ∈ Finset.range (i + 1), ∑ j₂ ∈ Finset.range (i + 1),
    (-1 : ℝ) ^ (j₁ + j₂) * (N.choose j₁ : ℝ) * (N.choose j₂ : ℝ)

theorem allanNormConst_def (N : ℕ) :
    allanNormConst N =
      ∑ i ∈ Finset.range N, ∑ j₁ ∈ Finset.range (i + 1), ∑ j₂ ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ (j₁ + j₂) * (N.choose j₁ : ℝ) * (N.choose j₂ : ℝ) := by
  rfl

/-- Representation of `allanNormConst N` as a sum of squared partial alternating binomial sums. -/
theorem allanNormConst_eq_sum_sq {N : ℕ} :
    allanNormConst N =
      ∑ i ∈ Finset.range N,
        (∑ j ∈ Finset.range (i + 1), (-1 : ℝ) ^ j * (N.choose j : ℝ)) ^ 2 := by
  rw [allanNormConst_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [pow_add]
  ring

/-- For $1 \le N$, the normalization constant `allanNormConst N` is strictly positive. -/
theorem allanNormConst_pos {N : ℕ} (hN : 1 ≤ N) : 0 < allanNormConst N := by
  rw [allanNormConst_eq_sum_sq]
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
  have h0_le :=
    Finset.single_le_sum
      (f := fun i ↦ (∑ j ∈ Finset.range (i + 1), (-1 : ℝ) ^ j * (N.choose j : ℝ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) h0_mem
  have h0_val : (∑ j ∈ Finset.range (0 + 1), (-1 : ℝ) ^ j * (N.choose j : ℝ)) ^ 2 = 1 := by
    simp
  linarith

/-- For $1 \le N$, the normalization constant `allanNormConst N` is nonzero. -/
theorem allanNormConst_ne_zero {N : ℕ} (hN : 1 ≤ N) : allanNormConst N ≠ 0 :=
  (allanNormConst_pos hN).ne'

@[simp, grind =]
theorem allanNormConst_zero : allanNormConst 0 = 0 := by
  simp [allanNormConst_eq_sum_sq]

@[simp, grind =]
theorem allanNormConst_one : allanNormConst 1 = 1 := by
  norm_num [allanNormConst_eq_sum_sq, Finset.sum_range_succ]

@[simp, grind =]
theorem allanNormConst_two : allanNormConst 2 = 2 := by
  norm_num [allanNormConst_eq_sum_sq, Finset.sum_range_succ]

@[simp, grind =]
theorem allanNormConst_three : allanNormConst 3 = 6 := by
  norm_num [allanNormConst_eq_sum_sq, Finset.sum_range_succ]

/-- The unnormalized $m$-th noise coefficient $r_m^{(N)}$ of the $N$-th order Allan variance. -/
def allanCoeff (N m : ℕ) : ℝ :=
  ((m.factorial : ℝ)⁻¹) ^ 2 *
    ∑ i ∈ Finset.range N, ∑ j₁ ∈ Finset.range (i + 1), ∑ j₂ ∈ Finset.range (i + 1),
      (-1 : ℝ) ^ (j₁ + j₂) * (N.choose j₁ : ℝ) * (N.choose j₂ : ℝ) *
        ∑ l ∈ Finset.range (m + 1),
          (m.choose l : ℝ) * (((i - j₁) * (i - j₂) : ℕ) : ℝ) ^ (m - l) *
            ∑ k ∈ Finset.range (l + 1),
              (l.choose k : ℝ) * ((2 * i - j₁ - j₂ : ℕ) : ℝ) ^ k /
                (2 * (l : ℝ) - (k : ℝ) + 1)

theorem allanCoeff_def (N m : ℕ) :
    allanCoeff N m =
      ((m.factorial : ℝ)⁻¹) ^ 2 *
        ∑ i ∈ Finset.range N, ∑ j₁ ∈ Finset.range (i + 1), ∑ j₂ ∈ Finset.range (i + 1),
          (-1 : ℝ) ^ (j₁ + j₂) * (N.choose j₁ : ℝ) * (N.choose j₂ : ℝ) *
            ∑ l ∈ Finset.range (m + 1),
              (m.choose l : ℝ) * (((i - j₁) * (i - j₂) : ℕ) : ℝ) ^ (m - l) *
                ∑ k ∈ Finset.range (l + 1),
                  (l.choose k : ℝ) * ((2 * i - j₁ - j₂ : ℕ) : ℝ) ^ k /
                    (2 * (l : ℝ) - (k : ℝ) + 1) := by
  rfl

@[simp, grind =]
theorem allanCoeff_zero (N : ℕ) : allanCoeff N 0 = allanNormConst N := by
  simp [allanCoeff_def, allanNormConst_def]

private lemma shifted_prod_pow_eq (a b τ t : ℝ) (m : ℕ) :
    (a * τ + t) ^ m * (b * τ + t) ^ m =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℝ) * (a * b) ^ (m - l) *
          ∑ k ∈ Finset.range (l + 1),
            (l.choose k : ℝ) * (a + b) ^ k * τ ^ (2 * (m - l) + k) * t ^ (2 * l - k) := by
  have hmul : (a * τ + t) * (b * τ + t) = ((a + b) * τ * t + t ^ 2) + a * b * τ ^ 2 := by ring
  rw [← mul_pow, hmul, add_pow]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [add_pow, Finset.mul_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkl : k ≤ l := Finset.mem_range_succ_iff.mp hk
  have ht : t ^ k * (t ^ 2) ^ (l - k) = t ^ (2 * l - k) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hτ : (τ ^ 2) ^ (m - l) * τ ^ k = τ ^ (2 * (m - l) + k) := by
    rw [← pow_mul, ← pow_add]
  calc
    ((a + b) * τ * t) ^ k * (t ^ 2) ^ (l - k) * (l.choose k : ℝ) *
        (a * b * τ ^ 2) ^ (m - l) * (m.choose l : ℝ)
      = (m.choose l : ℝ) * (a * b) ^ (m - l) *
          ((l.choose k : ℝ) * (a + b) ^ k * ((τ ^ 2) ^ (m - l) * τ ^ k) *
            (t ^ k * (t ^ 2) ^ (l - k))) := by
        simp only [mul_pow]
        ring
    _ = (m.choose l : ℝ) * (a * b) ^ (m - l) *
          ((l.choose k : ℝ) * (a + b) ^ k * τ ^ (2 * (m - l) + k) * t ^ (2 * l - k)) := by
        rw [ht, hτ]

private lemma integral_shifted_prod_pow (a b τ : ℝ) (m : ℕ) :
    (∫ t in (0 : ℝ)..τ, (a * τ + t) ^ m * (b * τ + t) ^ m) =
      (∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℝ) * (a * b) ^ (m - l) *
          ∑ k ∈ Finset.range (l + 1),
            (l.choose k : ℝ) * (a + b) ^ k / (2 * (l : ℝ) - (k : ℝ) + 1)) *
        τ ^ (2 * m + 1) := by
  simp_rw [shifted_prod_pow_eq a b τ _ m]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Finset.mem_range_succ_iff.mp hl
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · have hsum_k :
          (∑ k ∈ Finset.range (l + 1),
            ∫ t in (0 : ℝ)..τ,
              (l.choose k : ℝ) * (a + b) ^ k * τ ^ (2 * (m - l) + k) * t ^ (2 * l - k)) =
            (∑ k ∈ Finset.range (l + 1),
              (l.choose k : ℝ) * (a + b) ^ k / (2 * (l : ℝ) - (k : ℝ) + 1)) *
              τ ^ (2 * m + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkl : k ≤ l := Finset.mem_range_succ_iff.mp hk
        have hk2l : k ≤ 2 * l := by omega
        have hInt :
            (∫ t in (0 : ℝ)..τ,
              (l.choose k : ℝ) * (a + b) ^ k * τ ^ (2 * (m - l) + k) * t ^ (2 * l - k)) =
              (l.choose k : ℝ) * (a + b) ^ k * τ ^ (2 * (m - l) + k) *
                (∫ t in (0 : ℝ)..τ, t ^ (2 * l - k)) :=
          intervalIntegral.integral_const_mul _ _
        rw [hInt, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
        have hcast : ((2 * l - k : ℕ) : ℝ) + 1 = 2 * (l : ℝ) - (k : ℝ) + 1 := by
          rw [Nat.cast_sub hk2l, Nat.cast_mul, Nat.cast_ofNat]
        have hpow : τ ^ (2 * (m - l) + k) * τ ^ (2 * l - k + 1) = τ ^ (2 * m + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hcast]
        calc
          (l.choose k : ℝ) * (a + b) ^ k * τ ^ (2 * (m - l) + k) *
              (τ ^ (2 * l - k + 1) / (2 * (l : ℝ) - (k : ℝ) + 1))
            = (l.choose k : ℝ) * (a + b) ^ k *
                (τ ^ (2 * (m - l) + k) * τ ^ (2 * l - k + 1)) /
                  (2 * (l : ℝ) - (k : ℝ) + 1) := by ring
          _ = (l.choose k : ℝ) * (a + b) ^ k / (2 * (l : ℝ) - (k : ℝ) + 1) *
                τ ^ (2 * m + 1) := by
              rw [hpow]
              ring
      rw [hsum_k]
      ring
    · intro k _
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · intro l _
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

/-- Polynomial-integral representation of `allanCoeff N m`: integrating the squared partial
alternating binomial sum of $((i - j)\tau + t)^m$ over $[0, \tau]$ yields
`allanCoeff N m * τ ^ (2 * m + 1)`. -/
theorem sum_integral_binomial_shift_pow_sq (N m : ℕ) (τ : ℝ) :
    ((m.factorial : ℝ)⁻¹) ^ 2 *
      ∑ i ∈ Finset.range N,
        (∫ t in (0 : ℝ)..τ,
          (∑ j ∈ Finset.range (i + 1),
            (-1 : ℝ) ^ j * (N.choose j : ℝ) * (((i - j : ℕ) : ℝ) * τ + t) ^ m) ^ 2) =
      allanCoeff N m * τ ^ (2 * m + 1) := by
  rw [allanCoeff_def, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp :
      ∀ t : ℝ,
        (∑ j ∈ Finset.range (i + 1),
          (-1 : ℝ) ^ j * (N.choose j : ℝ) * (((i - j : ℕ) : ℝ) * τ + t) ^ m) ^ 2 =
          ∑ j₁ ∈ Finset.range (i + 1), ∑ j₂ ∈ Finset.range (i + 1),
            ((-1 : ℝ) ^ (j₁ + j₂) * (N.choose j₁ : ℝ) * (N.choose j₂ : ℝ)) *
              ((((i - j₁ : ℕ) : ℝ) * τ + t) ^ m * (((i - j₂ : ℕ) : ℝ) * τ + t) ^ m) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [pow_add]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
      have hj₁_le : j₁ ≤ i := Finset.mem_range_succ_iff.mp hj₁
      have hj₂_le : j₂ ≤ i := Finset.mem_range_succ_iff.mp hj₂
      rw [intervalIntegral.integral_const_mul, integral_shifted_prod_pow]
      have hab_mul :
          ((i - j₁ : ℕ) : ℝ) * ((i - j₂ : ℕ) : ℝ) = (((i - j₁) * (i - j₂) : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
      have hab_add :
          ((i - j₁ : ℕ) : ℝ) + ((i - j₂ : ℕ) : ℝ) = ((2 * i - j₁ - j₂ : ℕ) : ℝ) := by
        rw [← Nat.cast_add]
        congr 1
        omega
      rw [hab_mul, hab_add]
      ring
    · intro j₂ _
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · intro j₁ _
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

@[simp, grind =]
theorem allanCoeff_two_one : allanCoeff 2 1 = 2 / 3 := by
  norm_num [allanCoeff_def, Finset.sum_range_succ]

@[simp, grind =]
theorem allanCoeff_two_two : allanCoeff 2 2 = 23 / 30 := by
  norm_num [allanCoeff_def, Finset.sum_range_succ]

@[simp, grind =]
theorem allanCoeff_three_one : allanCoeff 3 1 = 1 := by
  norm_num [allanCoeff_def, Finset.sum_range_succ]

@[simp, grind =]
theorem allanCoeff_three_two : allanCoeff 3 2 = 11 / 20 := by
  norm_num [allanCoeff_def, Finset.sum_range_succ]

/-! ### 4. Time-dependent coefficient `allanGamma` and Stirling-number vanishing criterion -/

/-- The time-dependent coefficient
$\gamma_m^{(N)} = \frac{\tau^{m - 2}}{(m - 1)!} \sum_{i = 0}^N \binom{N}{i} (-1)^{N - i} i^{m - 1}$
governing the state-covariance term of the $N$-th order Allan variance. -/
def allanGamma (N : ℕ) (τ : ℝ) (m : ℕ) : ℝ :=
  τ ^ ((m : ℤ) - 2) / ((m - 1).factorial : ℝ) *
    ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (-1 : ℝ) ^ (N - i) * (i : ℝ) ^ (m - 1)

theorem allanGamma_def (N : ℕ) (τ : ℝ) (m : ℕ) :
    allanGamma N τ m =
      τ ^ ((m : ℤ) - 2) / ((m - 1).factorial : ℝ) *
        ∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * (-1 : ℝ) ^ (N - i) * (i : ℝ) ^ (m - 1) := by
  rfl

/-- For $1 \le m$ and $\tau \neq 0$, the binomial-weighted transition sum of
$((N - i)\tau)^{m - 1} / (m - 1)!$ equals $\tau \cdot \gamma_m^{(N)}$. -/
theorem sum_binomialAggWeights_pow_eq_mul_allanGamma {N m : ℕ} {τ : ℝ}
    (hm : 1 ≤ m) (hτ : τ ≠ 0) :
    ∑ i : Fin (N + 1),
      binomialAggWeights N i * (((N - i.1 : ℕ) : ℝ) * τ) ^ (m - 1) /
        ((m - 1).factorial : ℝ) =
      τ * allanGamma N τ m := by
  rw [← Equiv.sum_comp Fin.revPerm]
  have hsum :
      (∑ j : Fin (N + 1),
        binomialAggWeights N (Fin.revPerm j) *
          (((N - (Fin.revPerm j).1 : ℕ) : ℝ) * τ) ^ (m - 1) / ((m - 1).factorial : ℝ)) =
        τ ^ (m - 1) / ((m - 1).factorial : ℝ) *
          ∑ j : Fin (N + 1),
            (N.choose j.1 : ℝ) * (-1 : ℝ) ^ (N - j.1) * (j.1 : ℝ) ^ (m - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 ≤ N := Nat.le_of_lt_succ j.2
    have hrev : (Fin.revPerm j).1 = N - j.1 := by simp [Fin.val_rev]
    rw [binomialAggWeights_apply, hrev, Nat.sub_sub_self hj, Nat.choose_symm hj, mul_pow]
    ring
  have hfin_range :
      (∑ j : Fin (N + 1),
        (N.choose j.1 : ℝ) * (-1 : ℝ) ^ (N - j.1) * (j.1 : ℝ) ^ (m - 1)) =
        ∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * (-1 : ℝ) ^ (N - i) * (i : ℝ) ^ (m - 1) :=
    Fin.sum_univ_eq_sum_range
      (fun i ↦ (N.choose i : ℝ) * (-1 : ℝ) ^ (N - i) * (i : ℝ) ^ (m - 1)) (N + 1)
  rw [hsum, hfin_range, allanGamma_def, ← mul_assoc]
  congr 1
  have hzpow : τ * τ ^ ((m : ℤ) - 2) = τ ^ (m - 1) := by
    calc
      τ * τ ^ ((m : ℤ) - 2)
        = τ ^ (1 : ℤ) * τ ^ ((m : ℤ) - 2) := by rw [zpow_one]
      _ = τ ^ ((1 : ℤ) + ((m : ℤ) - 2)) := (zpow_add₀ hτ _ _).symm
      _ = τ ^ (((m - 1 : ℕ) : ℤ)) := by
          congr 1
          omega
      _ = τ ^ (m - 1) := zpow_natCast τ (m - 1)
  rw [← mul_div_assoc, hzpow]

private lemma sum_choose_alt_mul_choose_eq_ite (N j : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (-1 : ℝ) ^ (N - i) * (i.choose j : ℝ) =
      if N = j then 1 else 0 := by
  have h := fwdDiff_iter_choose_zero (R := ℝ) j N
  rw [fwdDiff_iter_eq_sum_shift] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [zero_add, nsmul_one, zsmul_eq_mul]
  push_cast
  ring

/-- The alternating binomial power sum $\sum_{i = 0}^N \binom{N}{i} (-1)^{N - i} i^k$ equals
$N! \, S(k, N)$, where $S(k, N)$ is the Stirling number of the second kind. -/
theorem sum_choose_alt_pow_eq_factorial_mul_stirlingSecond (N k : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (-1 : ℝ) ^ (N - i) * (i : ℝ) ^ k =
      (N.factorial : ℝ) * (Nat.stirlingSecond k N : ℝ) := by
  have hpow :
      ∀ i : ℕ,
        (i : ℝ) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (Nat.stirlingSecond k j : ℝ) * (j.factorial : ℝ) * (i.choose j : ℝ) := by
    intro i
    have hi := congr_arg (Nat.cast (R := ℝ)) (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial i k)
    simp only [Nat.cast_pow, Nat.cast_sum, Nat.cast_mul,
      Nat.descFactorial_eq_factorial_mul_choose] at hi
    rw [hi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hpow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner :
      ∀ j ∈ Finset.range (k + 1),
        (∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * (-1 : ℝ) ^ (N - i) *
            ((Nat.stirlingSecond k j : ℝ) * (j.factorial : ℝ) * (i.choose j : ℝ))) =
          (Nat.stirlingSecond k j : ℝ) * (j.factorial : ℝ) * (if N = j then 1 else 0) := by
    intro j _
    rw [← sum_choose_alt_mul_choose_eq_ite N j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl hinner]
  by_cases hNk : N ≤ k
  · rw [Finset.sum_eq_single N]
    · simp only [↓reduceIte, mul_one, mul_comm]
    · intro j _ hjN
      simp [hjN.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range_succ_iff.mpr hNk))
  · have hkN : k < N := Nat.lt_of_not_ge hNk
    rw [Nat.stirlingSecond_eq_zero_of_lt hkN, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ k := Finset.mem_range_succ_iff.mp hj
    have hNj : N ≠ j := by omega
    simp [hNj]

/-- For $1 \le N \le k$, the Stirling number of the second kind $S(k, N)$ is strictly positive. -/
theorem stirlingSecond_pos_of_le {k N : ℕ} (hN : 1 ≤ N) (h : N ≤ k) :
    0 < Nat.stirlingSecond k N := by
  induction k generalizing N with
  | zero => omega
  | succ k ih =>
    cases N with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp [Nat.stirlingSecond_one_right]
      | succ r =>
        rw [Nat.stirlingSecond_succ_succ]
        have hpos : 0 < Nat.stirlingSecond k (r + 1) := ih (by omega) (by omega)
        omega

/-- For $1 \le m \le N$ and any $\tau \in \mathbb{R}$, the coefficient `allanGamma N τ m`
vanishes. -/
theorem allanGamma_eq_zero_of_le {N m : ℕ} (hm : 1 ≤ m) (h : m ≤ N) (τ : ℝ) :
    allanGamma N τ m = 0 := by
  rw [allanGamma_def, sum_choose_alt_pow_eq_factorial_mul_stirlingSecond]
  have hlt : m - 1 < N := by omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, mul_zero]

/-- For $1 \le N$, $1 \le m$, and $\tau \neq 0$, the coefficient `allanGamma N τ m` vanishes if
and only if $m \le N$. -/
theorem allanGamma_eq_zero_iff {N m : ℕ} {τ : ℝ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hτ : τ ≠ 0) :
    allanGamma N τ m = 0 ↔ m ≤ N := by
  constructor
  · intro h0
    by_contra hnot
    have hlt : N ≤ m - 1 := by omega
    have hS : (Nat.stirlingSecond (m - 1) N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (stirlingSecond_pos_of_le hN hlt).ne'
    have hfac1 : ((m - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacN : (N.factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hlead : τ ^ ((m : ℤ) - 2) / ((m - 1).factorial : ℝ) ≠ 0 :=
      div_ne_zero (zpow_ne_zero _ hτ) hfac1
    rw [allanGamma_def, sum_choose_alt_pow_eq_factorial_mul_stirlingSecond] at h0
    exact mul_ne_zero hlead (mul_ne_zero hfacN hS) h0
  · exact fun h ↦ allanGamma_eq_zero_of_le hm h τ

/-- At $m = N + 1$ with $1 \le N$, the first nonvanishing state coefficient equals
$\gamma_{N + 1}^{(N)} = \tau^{N - 1}$. -/
theorem allanGamma_succ {N : ℕ} (hN : 1 ≤ N) (τ : ℝ) :
    allanGamma N τ (N + 1) = τ ^ (N - 1) := by
  rw [allanGamma_def, sum_choose_alt_pow_eq_factorial_mul_stirlingSecond]
  simp only [Nat.add_sub_cancel, Nat.stirlingSecond_self, Nat.cast_one, mul_one]
  have hexp : ((N + 1 : ℕ) : ℤ) - 2 = ((N - 1 : ℕ) : ℤ) := by omega
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hexp, zpow_natCast, div_mul_cancel₀ _ hfac]

@[simp, grind =]
theorem allanGamma_two_one (τ : ℝ) : allanGamma 2 τ 1 = 0 :=
  allanGamma_eq_zero_of_le le_rfl (by omega) τ

@[simp, grind =]
theorem allanGamma_two_two (τ : ℝ) : allanGamma 2 τ 2 = 0 :=
  allanGamma_eq_zero_of_le (by omega) le_rfl τ

@[simp, grind =]
theorem allanGamma_two_three (τ : ℝ) : allanGamma 2 τ 3 = τ := by
  simpa using allanGamma_succ (N := 2) (by omega) τ

@[simp, grind =]
theorem allanGamma_three_one (τ : ℝ) : allanGamma 3 τ 1 = 0 :=
  allanGamma_eq_zero_of_le le_rfl (by omega) τ

@[simp, grind =]
theorem allanGamma_three_two (τ : ℝ) : allanGamma 3 τ 2 = 0 :=
  allanGamma_eq_zero_of_le (by omega) (by omega) τ

@[simp, grind =]
theorem allanGamma_three_three (τ : ℝ) : allanGamma 3 τ 3 = 0 :=
  allanGamma_eq_zero_of_le (by omega) le_rfl τ

end Papers.arxiv_2302_05556

end
