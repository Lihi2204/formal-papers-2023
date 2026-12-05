module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Khoroshikh, V. G. Kurbatov, "An
   approximation of matrix exponential by a truncated Laguerre series", arXiv:2312.07291,
   https://arxiv.org/abs/2312.07291. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Generalized Laguerre Polynomials and Laguerre Functions

Defines the generalized Laguerre polynomials $L_n^\alpha(t)$ and scaled generalized Laguerre
functions $l_{n,\tau}^\alpha(t)$ ($\alpha > -1$, $\tau > 0$), establishes their derivative and
contiguous recurrence relations, proves weighted $L_2(0,\infty)$ orthogonality of $L_n^\alpha$ and
orthonormality of $l_{n,\tau}^\alpha$, and constructs the corresponding orthonormal sequence in
$L_2(0,\infty)$.

## Main declarations

- `Papers.arxiv_2312_07291.genLaguerrePoly`: generalized Laguerre polynomial $L_n^\alpha(t)$.
- `Papers.arxiv_2312_07291.laguerrePoly`: ordinary Laguerre polynomial $L_n(t) = L_n^0(t)$.
- `Papers.arxiv_2312_07291.hasDerivAt_genLaguerrePoly_succ`,
  `Papers.arxiv_2312_07291.genLaguerrePoly_sub_succ`,
  `Papers.arxiv_2312_07291.mul_genLaguerrePoly_add_one`,
  `Papers.arxiv_2312_07291.genLaguerrePoly_three_term`: differential and contiguous identities.
- `Papers.arxiv_2312_07291.integral_rpow_mul_exp_neg_mul_genLaguerrePoly_of_ne`,
  `Papers.arxiv_2312_07291.integral_rpow_mul_exp_neg_mul_genLaguerrePoly_self`: weighted
  orthogonality of $L_n^\alpha$ on $(0, \infty)$.
- `Papers.arxiv_2312_07291.genLaguerreFun`, `Papers.arxiv_2312_07291.laguerreFun`: scaled
  Laguerre functions $l_{n,\tau}^\alpha(t)$ and $l_{n,\tau}(t)$.
- `Papers.arxiv_2312_07291.integral_genLaguerreFun_mul`,
  `Papers.arxiv_2312_07291.orthonormal_genLaguerreLp`: $L_2(0, \infty)$ orthonormality of
  $\{l_{n,\tau}^\alpha\}_{n=0}^\infty$.

## Source correspondence

Corresponds to Section 1 (`\label{s:LF}`, lines 124–168) and the derivative identity in
Section 5 (line 534) of `LO.tex` (`arXiv:2312.07291`).

## Formalization Notes

- In `LO.tex` lines 130 and 156, the summation variable inside the series for $L_n^\alpha(t)$ and
  $l_{n,\tau}^\alpha(t)$ is written $\lambda^k$ and $(\tau\lambda)^{k+\alpha/2}$ instead of $t^k$
  and $(\tau t)^{k+\alpha/2}$; formalized with $t$.
-/

public section

open MeasureTheory Set Filter Topology PaperLib
open scoped Nat Polynomial RealInnerProductSpace

namespace Papers.arxiv_2312_07291

/-! ### Generalized Laguerre polynomials -/

/-- The generalized Laguerre polynomial of degree `n` and order `α`,
`L_n^α(t) = ∑_{k=0}^n (-1)^k * choose (n + α) (n - k) * t^k / k!`. -/
@[expose] noncomputable def genLaguerrePoly (n : ℕ) (α t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) * (t ^ k / (k ! : ℝ))

/-- Definitional unfolding of `genLaguerrePoly`. -/
lemma genLaguerrePoly_def (n : ℕ) (α t : ℝ) :
    genLaguerrePoly n α t = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) * (t ^ k / (k ! : ℝ)) := rfl

/-- The ordinary Laguerre polynomial `L_n(t) = L_n^0(t)`. -/
@[expose] noncomputable def laguerrePoly (n : ℕ) (t : ℝ) : ℝ :=
  genLaguerrePoly n 0 t

/-- Definitional unfolding of `laguerrePoly`. -/
lemma laguerrePoly_def (n : ℕ) (t : ℝ) : laguerrePoly n t = genLaguerrePoly n 0 t := rfl

@[simp]
lemma genLaguerrePoly_zero (α t : ℝ) : genLaguerrePoly 0 α t = 1 := by
  simp [genLaguerrePoly_def]

@[simp]
lemma genLaguerrePoly_one (α t : ℝ) : genLaguerrePoly 1 α t = 1 + α - t := by
  simp only [genLaguerrePoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Ring.choose_one_right, Ring.choose_zero_right]
  ring

/-- For `α = 0`, `laguerrePoly n t` agrees with `Polynomial.aeval t (Polynomial.laguerre n)`. -/
lemma laguerrePoly_eq_aeval (n : ℕ) (t : ℝ) :
    laguerrePoly n t = Polynomial.aeval t (Polynomial.laguerre n) := by
  rw [laguerrePoly_def, genLaguerrePoly_def, Polynomial.laguerre_def, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [add_zero, Ring.choose_natCast, Nat.choose_symm hkn, map_mul, map_div₀, map_pow,
    map_neg, map_one, map_natCast, Polynomial.aeval_C, Polynomial.aeval_X]
  ring

/-- Derivative of `L_{n+1}^α(t)` with respect to `t` equals `-L_n^{α+1}(t)`. -/
theorem hasDerivAt_genLaguerrePoly_succ (n : ℕ) (α t : ℝ) :
    HasDerivAt (genLaguerrePoly (n + 1) α) (-genLaguerrePoly n (α + 1) t) t := by
  let term : ℕ → ℝ → ℝ := fun k x ↦
    (-1 : ℝ) ^ k * Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n + 1 - k) * (x ^ k / (k ! : ℝ))
  have hterm : ∀ k ∈ Finset.range (n + 2),
      HasDerivAt (term k)
        ((-1 : ℝ) ^ k * Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n + 1 - k) *
          (((k : ℝ) * t ^ (k - 1)) / (k ! : ℝ))) t := by
    intro k _
    exact ((hasDerivAt_pow k t).div_const (k ! : ℝ)).const_mul _
  have hsum : HasDerivAt (∑ k ∈ Finset.range (n + 2), term k)
      (∑ k ∈ Finset.range (n + 2),
        (-1 : ℝ) ^ k * Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n + 1 - k) *
          (((k : ℝ) * t ^ (k - 1)) / (k ! : ℝ))) t :=
    HasDerivAt.sum hterm
  have heq : ∑ k ∈ Finset.range (n + 2),
      (-1 : ℝ) ^ k * Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n + 1 - k) *
        (((k : ℝ) * t ^ (k - 1)) / (k ! : ℝ)) =
      -genLaguerrePoly n (α + 1) t := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero, genLaguerrePoly_def,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
    have hchoose : Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n - k) =
        Ring.choose ((n : ℝ) + (α + 1)) (n - k) := by
      congr 1; push_cast; ring
    rw [hsub, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hfac]
    push_cast at hchoose ⊢
    rw [hchoose, pow_succ]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hk1]
  rw [heq] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp [genLaguerrePoly_def, term])

/-- Contiguous parameter relation `L_{n+1}^α(t) - L_n^α(t) = L_{n+1}^{α-1}(t)`. -/
theorem genLaguerrePoly_sub_succ (n : ℕ) (α t : ℝ) :
    genLaguerrePoly (n + 1) α t - genLaguerrePoly n α t = genLaguerrePoly (n + 1) (α - 1) t := by
  simp only [genLaguerrePoly_def]
  rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1)]
  have htop : (-1 : ℝ) ^ (n + 1) * Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n + 1 - (n + 1)) *
      (t ^ (n + 1) / ((n + 1)! : ℝ)) =
      (-1 : ℝ) ^ (n + 1) * Ring.choose (((n + 1 : ℕ) : ℝ) + (α - 1)) (n + 1 - (n + 1)) *
        (t ^ (n + 1) / ((n + 1)! : ℝ)) := by
    simp
  have hmid : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n + 1 - k) * (t ^ k / (k ! : ℝ)) -
      ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) * (t ^ k / (k ! : ℝ)) =
      ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * Ring.choose (((n + 1 : ℕ) : ℝ) + (α - 1)) (n + 1 - k) *
        (t ^ k / (k ! : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have h1 : k + m + 1 - k = m + 1 := by omega
    have h2 : k + m - k = m := by omega
    have hr : ((k + m + 1 : ℕ) : ℝ) + α = (((k + m : ℕ) : ℝ) + α) + 1 := by push_cast; ring
    have hr' : ((k + m + 1 : ℕ) : ℝ) + (α - 1) = ((k + m : ℕ) : ℝ) + α := by push_cast; ring
    rw [h1, h2, hr, hr', Ring.choose_succ_succ]
    ring
  linarith

/-- Contiguous multiplication relation
`t * L_n^{α+1}(t) = (n + α + 1) * L_n^α(t) - (n + 1) * L_{n+1}^α(t)`. -/
theorem mul_genLaguerrePoly_add_one (n : ℕ) (α t : ℝ) :
    t * genLaguerrePoly n (α + 1) t =
      ((n : ℝ) + α + 1) * genLaguerrePoly n α t - ((n : ℝ) + 1) * genLaguerrePoly (n + 1) α t := by
  simp only [genLaguerrePoly_def, Finset.mul_sum]
  have hzero : ((n : ℝ) + α + 1) * Ring.choose ((n : ℝ) + α) n -
      ((n : ℝ) + 1) * Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n + 1) = 0 := by
    have h1 : Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n + 1) =
        Ring.choose (((n : ℝ) + α) + 1) (n + 1) := by congr 1; push_cast; ring
    have hsmul := Ring.choose_smul_choose (((n : ℝ) + α) + 1) (Nat.le_add_left 1 n)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
      Nat.add_sub_cancel] at hsmul
    have hsub : (n : ℝ) + α + 1 - (1 : ℕ) = (n : ℝ) + α := by push_cast; ring
    rw [hsub] at hsmul
    rw [h1]
    push_cast at hsmul ⊢
    linarith
  rw [Finset.sum_range_succ (fun k ↦ t * ((-1 : ℝ) ^ k *
    Ring.choose ((n : ℝ) + (α + 1)) (n - k) * (t ^ k / (k ! : ℝ)))) n,
    Finset.sum_range_succ' (fun k ↦ ((n : ℝ) + α + 1) * ((-1 : ℝ) ^ k *
      Ring.choose ((n : ℝ) + α) (n - k) * (t ^ k / (k ! : ℝ)))) n,
    Finset.sum_range_succ' (fun k ↦ ((n : ℝ) + 1) * ((-1 : ℝ) ^ k *
      Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n + 1 - k) * (t ^ k / (k ! : ℝ)))) (n + 1),
    Finset.sum_range_succ (fun k ↦ ((n : ℝ) + 1) * ((-1 : ℝ) ^ (k + 1) *
      Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n + 1 - (k + 1)) *
        (t ^ (k + 1) / ((k + 1)! : ℝ)))) n]
  simp only [Nat.sub_self, Ring.choose_zero_right, mul_one, pow_zero, one_mul, tsub_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]
  simp_rw [pow_succ t, pow_succ (-1 : ℝ)]
  have htop : t * ((-1 : ℝ) ^ n * 1 * (t ^ n / (n ! : ℝ))) =
      -((n : ℝ) + 1) * ((-1 : ℝ) ^ n * -1 * 1 * (t ^ n * t / ((n + 1)! : ℝ))) := by
    have hfac : ((n + 1)! : ℝ) = (n + 1 : ℝ) * (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hfac]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn1]
  have hmid : ∑ x ∈ Finset.range n,
      t * ((-1 : ℝ) ^ x * Ring.choose ((n : ℝ) + (α + 1)) (n - x) * (t ^ x / (x ! : ℝ))) =
      ∑ x ∈ Finset.range n,
        (((n : ℝ) + α + 1) * ((-1 : ℝ) ^ x * -1 * Ring.choose ((n : ℝ) + α) (n - (x + 1)) *
          (t ^ x * t / ((x + 1)! : ℝ))) -
         ((n : ℝ) + 1) * ((-1 : ℝ) ^ x * -1 *
           Ring.choose (((n + 1 : ℕ) : ℝ) + α) (n + 1 - (x + 1)) *
           (t ^ x * t / ((x + 1)! : ℝ)))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkn
    have h1 : k + m + 1 - k = m + 1 := by omega
    have h2 : k + m + 1 - (k + 1) = m := by omega
    have h3 : k + m + 1 + 1 - (k + 1) = m + 1 := by omega
    rw [h1, h2, h3]
    have hch1 : Ring.choose (((k + m + 1 : ℕ) : ℝ) + (α + 1)) (m + 1) =
        Ring.choose (((k + m + 1 : ℕ) : ℝ) + α + 1) (m + 1) := by congr 1; ring
    have hch2 : Ring.choose (((k + m + 1 + 1 : ℕ) : ℝ) + α) (m + 1) =
        Ring.choose (((k + m + 1 : ℕ) : ℝ) + α + 1) (m + 1) := by congr 1; push_cast; ring
    have hrel := Ring.choose_smul_choose (((k + m + 1 : ℕ) : ℝ) + α + 1) (Nat.le_add_left 1 m)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
      Nat.add_sub_cancel] at hrel
    have hsub : ((k + m + 1 : ℕ) : ℝ) + α + 1 - (1 : ℕ) = ((k + m + 1 : ℕ) : ℝ) + α := by
      push_cast; ring
    rw [hsub] at hrel
    rw [hch1, hch2]
    have hfac : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [hfac]
    push_cast at hrel ⊢
    field_simp [hk1]
    have hrel' : Ring.choose ((k : ℝ) + (m : ℝ) + 1 + α + 1) (m + 1) * ((m : ℝ) + 1) =
        ((k : ℝ) + (m : ℝ) + 1 + α + 1) * Ring.choose ((k : ℝ) + (m : ℝ) + 1 + α) m := by
      linarith
    have hmul := congrArg (fun z : ℝ ↦ t * t ^ k * z) hrel'
    linarith
  rw [hmid, Finset.sum_sub_distrib]
  linarith

/-- Three-term recurrence relation for generalized Laguerre polynomials:
`(n + 2) * L_{n+2}^α(t) = (2n + α + 3 - t) * L_{n+1}^α(t) - (n + α + 1) * L_n^α(t)`. -/
theorem genLaguerrePoly_three_term (n : ℕ) (α t : ℝ) :
    ((n : ℝ) + 2) * genLaguerrePoly (n + 2) α t =
      (2 * (n : ℝ) + α + 3 - t) * genLaguerrePoly (n + 1) α t -
        ((n : ℝ) + α + 1) * genLaguerrePoly n α t := by
  have h1 := mul_genLaguerrePoly_add_one (n + 1) α t
  have h2 := mul_genLaguerrePoly_add_one n α t
  have h3 := genLaguerrePoly_sub_succ n (α + 1) t
  have h3' : genLaguerrePoly (n + 1) (α + 1) t - genLaguerrePoly n (α + 1) t =
      genLaguerrePoly (n + 1) α t := by simpa using h3
  push_cast at h1 h2
  have hdiff : t * (genLaguerrePoly (n + 1) (α + 1) t - genLaguerrePoly n (α + 1) t) =
      t * genLaguerrePoly (n + 1) α t := congrArg (t * ·) h3'
  linear_combination h1 - h2 - hdiff

/-! ### Weighted orthogonality of generalized Laguerre polynomials -/

private lemma sum_choose_neg_one_pow_succ_fn (n : ℕ) (f : ℝ → ℝ) (y : ℝ) :
    ∑ k ∈ Finset.range (n + 2),
      (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * f (y + (k : ℝ)) =
    -∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (n.choose k : ℝ) * (f (y + (k : ℝ) + 1) - f (y + (k : ℝ))) := by
  induction n generalizing y with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, add_zero]
    have hsplit : ∑ k ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ (k + 1) * ((m + 2).choose (k + 1) : ℝ) * f (y + ((k + 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ (k + 1) * ((m + 1).choose k : ℝ) * f (y + ((k + 1 : ℕ) : ℝ)) +
      ∑ k ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ (k + 1) * ((m + 1).choose (k + 1) : ℝ) * f (y + ((k + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hsplit, Finset.sum_range_succ (fun k ↦ (-1 : ℝ) ^ (k + 1) *
      ((m + 1).choose (k + 1) : ℝ) * f (y + ((k + 1 : ℕ) : ℝ))) (m + 1),
      Finset.sum_range_succ' (fun k ↦ (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) *
        (f (y + (k : ℝ) + 1) - f (y + (k : ℝ)))) (m + 1)]
    simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero]
    have h1 : ∑ k ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ (k + 1) * ((m + 1).choose k : ℝ) * f (y + ((k + 1 : ℕ) : ℝ)) =
      -∑ k ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) * f ((y + 1) + (k : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : y + ((k + 1 : ℕ) : ℝ) = (y + 1) + (k : ℝ) := by push_cast; ring
      rw [pow_succ, harg]
      ring
    have h1_split : ∑ k ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) * f ((y + 1) + (k : ℝ)) =
      f (y + 1) + ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (k + 1) * ((m + 1).choose (k + 1) : ℝ) * f (y + 1 + ((k + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ' (fun k ↦ (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) *
        f ((y + 1) + (k : ℝ))) (m + 1)]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, add_zero]
      ring
    have hrest : ∑ x ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (x + 1) * ((m + 1).choose (x + 1) : ℝ) *
          (f (y + ((x + 1 : ℕ) : ℝ) + 1) - f (y + ((x + 1 : ℕ) : ℝ))) =
      ∑ x ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (x + 1) * ((m + 1).choose (x + 1) : ℝ) * f (y + 1 + ((x + 1 : ℕ) : ℝ)) -
      ∑ x ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (x + 1) * ((m + 1).choose (x + 1) : ℝ) * f (y + ((x + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : y + 1 + ((k + 1 : ℕ) : ℝ) = y + ((k + 1 : ℕ) : ℝ) + 1 := by ring
      rw [harg]
      ring
    linarith

private lemma ascPochhammer_eval_add_one_sub (j : ℕ) (y : ℝ) :
    (ascPochhammer ℝ (j + 1)).eval (y + 1) - (ascPochhammer ℝ (j + 1)).eval y =
      ((j + 1 : ℕ) : ℝ) * (ascPochhammer ℝ j).eval (y + 1) := by
  have hr : (ascPochhammer ℝ (j + 1)).eval (y + 1) =
      (ascPochhammer ℝ j).eval (y + 1) * (y + 1 + (j : ℝ)) := by
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
  have hl : (ascPochhammer ℝ (j + 1)).eval y =
      y * (ascPochhammer ℝ j).eval (y + 1) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [hr, hl]
  push_cast
  ring

private lemma sum_choose_neg_one_pow_ascPochhammer :
    ∀ (n j : ℕ) (y : ℝ),
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ j).eval (y + (k : ℝ)) =
      if j < n then 0 else if j = n then (-1 : ℝ) ^ n * (n ! : ℝ) else
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ j).eval (y + (k : ℝ))
  | 0, 0, y => by simp
  | 0, j + 1, y => by simp
  | n + 1, 0, y => by
    have h := sum_choose_neg_one_pow_succ_fn n (fun z ↦ (ascPochhammer ℝ 0).eval z) y
    simp only [ascPochhammer_zero, Polynomial.eval_one, sub_self, mul_zero,
      Finset.sum_const_zero, neg_zero] at h
    simpa [Nat.succ_pos] using h
  | n + 1, j + 1, y => by
    have h := sum_choose_neg_one_pow_succ_fn n (fun z ↦ (ascPochhammer ℝ (j + 1)).eval z) y
    have hdiff : ∀ k : ℕ,
        (ascPochhammer ℝ (j + 1)).eval (y + (k : ℝ) + 1) -
          (ascPochhammer ℝ (j + 1)).eval (y + (k : ℝ)) =
        ((j + 1 : ℕ) : ℝ) * (ascPochhammer ℝ j).eval ((y + 1) + (k : ℝ)) := by
      intro k
      have harg : (y + 1) + (k : ℝ) = y + (k : ℝ) + 1 := by ring
      rw [harg]
      exact ascPochhammer_eval_add_one_sub j (y + (k : ℝ))
    simp_rw [hdiff] at h
    have hfactor : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          (((j + 1 : ℕ) : ℝ) * (ascPochhammer ℝ j).eval ((y + 1) + (k : ℝ))) =
      ((j + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ j).eval ((y + 1) + (k : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h, hfactor, sum_choose_neg_one_pow_ascPochhammer n j (y + 1)]
    by_cases hlt : j + 1 < n + 1
    · have hlt' : j < n := Nat.lt_of_succ_lt_succ hlt
      simp [hlt, hlt']
    · by_cases heq : j + 1 = n + 1
      · have heq' : j = n := Nat.succ.inj heq
        simp only [heq', lt_self_iff_false, ↓reduceIte, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        ring
      · have hlt' : ¬ j < n := fun h' ↦ hlt (Nat.succ_lt_succ h')
        have heq' : ¬ j = n := fun h' ↦ heq (congrArg Nat.succ h')
        simp only [hlt, heq, ↓reduceIte, hlt', heq']

private lemma gamma_add_nat_eq_ascPochhammer {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Real.Gamma (x + (j : ℝ)) = (ascPochhammer ℝ j).eval x * Real.Gamma x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : x + ((j + 1 : ℕ) : ℝ) = (x + (j : ℝ)) + 1 := by push_cast; ring
    have hne : x + (j : ℝ) ≠ 0 := by positivity
    rw [h1, Real.Gamma_add_one hne, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    ring

private lemma choose_add_self_mul_factorial (x : ℝ) (k : ℕ) :
    Ring.choose (x + (k : ℝ)) k * (k ! : ℝ) = (ascPochhammer ℝ k).eval (x + 1) := by
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
    have hsmul := Ring.choose_smul_choose (x + ((m + 1 : ℕ) : ℝ)) (Nat.le_add_left 1 m)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
      Nat.add_sub_cancel] at hsmul
    have hsub : x + ((m + 1 : ℕ) : ℝ) - (1 : ℕ) = x + (m : ℝ) := by push_cast; ring
    rw [hsub] at hsmul
    calc
      Ring.choose (x + ((m + 1 : ℕ) : ℝ)) (m + 1) * (((m + 1)! : ℕ) : ℝ)
        = (((m + 1 : ℕ) : ℝ) * Ring.choose (x + ((m + 1 : ℕ) : ℝ)) (m + 1)) * (m ! : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ = (x + ((m + 1 : ℕ) : ℝ)) * (Ring.choose (x + (m : ℝ)) m * (m ! : ℝ)) := by
            rw [hsmul]; ring
      _ = Polynomial.eval (x + 1) (ascPochhammer ℝ (m + 1)) := by
            rw [ih x, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_X, Polynomial.eval_natCast]
            push_cast; ring

private lemma choose_add_mul_ascPochhammer (α : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    Ring.choose ((n : ℝ) + α) (n - k) * (ascPochhammer ℝ k).eval (α + 1) =
      (n.choose k : ℝ) * Ring.choose ((n : ℝ) + α) n * (k ! : ℝ) := by
  have h1 := Ring.choose_smul_choose ((n : ℝ) + α) (Nat.sub_le n k)
  rw [Nat.sub_sub_self hkn, Nat.choose_symm hkn, nsmul_eq_mul] at h1
  have harg : (n : ℝ) + α - ((n - k : ℕ) : ℝ) = α + (k : ℝ) := by
    rw [Nat.cast_sub hkn]; ring
  have h2 := choose_add_self_mul_factorial α k
  rw [← harg] at h2
  calc
    Ring.choose ((n : ℝ) + α) (n - k) * (ascPochhammer ℝ k).eval (α + 1)
      = Ring.choose ((n : ℝ) + α) (n - k) *
          (Ring.choose ((n : ℝ) + α - ((n - k : ℕ) : ℝ)) k * (k ! : ℝ)) := by rw [h2]
    _ = (Ring.choose ((n : ℝ) + α) (n - k) *
          Ring.choose ((n : ℝ) + α - ((n - k : ℕ) : ℝ)) k) * (k ! : ℝ) := by ring
    _ = (n.choose k : ℝ) * Ring.choose ((n : ℝ) + α) n * (k ! : ℝ) := by rw [← h1]

private lemma integrable_finset_sum {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ t, ∑ i ∈ s, f i t ∂μ = ∑ i ∈ s, ∫ t, f i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integrability of weighted products of scaled generalized Laguerre polynomials on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_genLaguerrePoly_scaled {α c τ : ℝ} (hα : -1 < α)
    (hc : 0 < c) (n m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ α * Real.exp (-c * t) *
      genLaguerrePoly n α (τ * t) * genLaguerrePoly m α (τ * t)) (Set.Ioi 0) := by
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ i * Ring.choose ((n : ℝ) + α) (n - i) * (τ ^ i / (i ! : ℝ)) *
        ((-1 : ℝ) ^ j * Ring.choose ((m : ℝ) + α) (m - j) * (τ ^ j / (j ! : ℝ)))) *
      (t ^ ((α + (i : ℝ) + (j : ℝ) + 1) - 1) * Real.exp (-(c * t)))) (Set.Ioi 0) := by
    refine integrable_finset_sum (Finset.range (n + 1)) fun i _ ↦ ?_
    refine integrable_finset_sum (Finset.range (m + 1)) fun j _ ↦ ?_
    have ha : 0 < α + (i : ℝ) + (j : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
    exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hc).const_mul _
  refine hsum.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  simp only [genLaguerrePoly_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  have hrpow : t ^ ((α + (j : ℝ) + (i : ℝ) + 1) - 1) = t ^ α * t ^ j * t ^ i := by
    have heq : (α + (j : ℝ) + (i : ℝ) + 1) - 1 = α + (j : ℝ) + (i : ℝ) := by ring
    rw [heq, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_natCast, Real.rpow_natCast]
  rw [hrpow, mul_pow, mul_pow]
  have hexp : Real.exp (-(c * t)) = Real.exp (-c * t) := by ring_nf
  rw [hexp]
  ring

private lemma integrableOn_rpow_add_nat_mul_exp_neg_genLaguerrePoly {α : ℝ} (hα : -1 < α)
    (n j : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α + (j : ℝ)) * Real.exp (-t) * genLaguerrePoly n α t)
      (Set.Ioi 0) := by
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) / (k ! : ℝ)) *
        (t ^ ((α + (j : ℝ) + (k : ℝ) + 1) - 1) * Real.exp (-(1 * t)))) (Set.Ioi 0) := by
    refine integrable_finset_sum (Finset.range (n + 1)) fun k _ ↦ ?_
    have ha : 0 < α + (j : ℝ) + (k : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
    exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha zero_lt_one).const_mul _
  refine hsum.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  simp only [genLaguerrePoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : (α + (j : ℝ) + (k : ℝ) + 1) - 1 = (α + (j : ℝ)) + (k : ℝ) := by ring
  rw [heq, Real.rpow_add ht0, Real.rpow_natCast, one_mul]
  ring

private lemma integral_rpow_add_nat_mul_exp_neg_genLaguerrePoly {α : ℝ} (hα : -1 < α)
    (n j : ℕ) :
    ∫ t : ℝ in Set.Ioi 0, t ^ (α + (j : ℝ)) * Real.exp (-t) * genLaguerrePoly n α t =
      if j < n then 0 else if j = n then (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) + α + 1) else
        ∫ t : ℝ in Set.Ioi 0, t ^ (α + (j : ℝ)) * Real.exp (-t) * genLaguerrePoly n α t := by
  by_cases hle : j ≤ n
  · have hcongr : ∫ t : ℝ in Set.Ioi 0, t ^ (α + (j : ℝ)) * Real.exp (-t) * genLaguerrePoly n α t =
        ∫ t : ℝ in Set.Ioi 0, ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) / (k ! : ℝ)) *
            (t ^ ((α + (j : ℝ) + (k : ℝ) + 1) - 1) * Real.exp (-(1 * t))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      simp only [genLaguerrePoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrpow : t ^ ((α + (j : ℝ) + (k : ℝ) + 1) - 1) = t ^ (α + (j : ℝ)) * t ^ k := by
        have heq : (α + (j : ℝ) + (k : ℝ) + 1) - 1 = (α + (j : ℝ)) + (k : ℝ) := by ring
        rw [heq, Real.rpow_add ht0, Real.rpow_natCast]
      rw [hrpow, one_mul]
      ring
    rw [hcongr, integral_finset_sum]
    · have hterm : ∀ k ∈ Finset.range (n + 1),
          ∫ t : ℝ in Set.Ioi 0,
            ((-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) / (k ! : ℝ)) *
              (t ^ ((α + (j : ℝ) + (k : ℝ) + 1) - 1) * Real.exp (-(1 * t))) =
          Ring.choose ((n : ℝ) + α) n * Real.Gamma (α + 1) *
            ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ j).eval ((α + 1) + (k : ℝ))) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [integral_const_mul]
        have ha : 0 < α + (j : ℝ) + (k : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha zero_lt_one]
        simp only [one_div, inv_one, Real.one_rpow, one_mul]
        have hgam : Real.Gamma (α + (j : ℝ) + (k : ℝ) + 1) =
            (ascPochhammer ℝ k).eval (α + 1) *
              (ascPochhammer ℝ j).eval ((α + 1) + (k : ℝ)) * Real.Gamma (α + 1) := by
          have heq : α + (j : ℝ) + (k : ℝ) + 1 = ((α + 1) + (k : ℝ)) + (j : ℝ) := by ring
          have hpos_ak : 0 < α + 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
          rw [heq, gamma_add_nat_eq_ascPochhammer hpos_ak j,
            gamma_add_nat_eq_ascPochhammer (by linarith) k]
          ring
        rw [hgam]
        have hch := choose_add_mul_ascPochhammer α hkn
        have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        calc
          (-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) / (k ! : ℝ) *
              ((ascPochhammer ℝ k).eval (α + 1) *
                (ascPochhammer ℝ j).eval ((α + 1) + (k : ℝ)) * Real.Gamma (α + 1))
            = (-1 : ℝ) ^ k * (Ring.choose ((n : ℝ) + α) (n - k) *
                (ascPochhammer ℝ k).eval (α + 1)) / (k ! : ℝ) *
                (ascPochhammer ℝ j).eval ((α + 1) + (k : ℝ)) * Real.Gamma (α + 1) := by ring
          _ = (-1 : ℝ) ^ k * ((n.choose k : ℝ) * Ring.choose ((n : ℝ) + α) n * (k ! : ℝ)) /
                (k ! : ℝ) * (ascPochhammer ℝ j).eval ((α + 1) + (k : ℝ)) *
                Real.Gamma (α + 1) := by rw [hch]
          _ = Ring.choose ((n : ℝ) + α) n * Real.Gamma (α + 1) *
                ((-1 : ℝ) ^ k * (n.choose k : ℝ) *
                  (ascPochhammer ℝ j).eval ((α + 1) + (k : ℝ))) := by
              field_simp [hfac_ne]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_choose_neg_one_pow_ascPochhammer n j (α + 1)]
      by_cases hlt : j < n
      · simp [hlt]
      · have heq : j = n := le_antisymm hle (not_lt.mp hlt)
        simp only [heq, lt_self_iff_false, ↓reduceIte]
        have hch_n : Ring.choose ((n : ℝ) + α) n * (n ! : ℝ) =
            (ascPochhammer ℝ n).eval (α + 1) := by
          have h := choose_add_mul_ascPochhammer α (le_refl n)
          simp only [Nat.sub_self, Ring.choose_zero_right, one_mul, Nat.choose_self,
            Nat.cast_one] at h
          exact h.symm
        have hgam_n : Real.Gamma ((n : ℝ) + α + 1) =
            (ascPochhammer ℝ n).eval (α + 1) * Real.Gamma (α + 1) := by
          have heq' : (n : ℝ) + α + 1 = (α + 1) + (n : ℝ) := by ring
          rw [heq', gamma_add_nat_eq_ascPochhammer (by linarith) n]
        calc
          Ring.choose ((n : ℝ) + α) n * Real.Gamma (α + 1) * ((-1 : ℝ) ^ n * (n ! : ℝ))
            = (-1 : ℝ) ^ n * ((Ring.choose ((n : ℝ) + α) n * (n ! : ℝ)) * Real.Gamma (α + 1)) := by
              ring
          _ = (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) + α + 1) := by rw [hch_n, hgam_n]
    · intro k _
      have ha : 0 < α + (j : ℝ) + (k : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
      exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha zero_lt_one).const_mul _
  · have hlt : ¬ j < n := fun h ↦ hle h.le
    have heq : ¬ j = n := fun h ↦ hle h.le
    simp [hlt, heq]

/-- Weighted orthogonality of distinct generalized Laguerre polynomials on `(0, ∞)`:
for `-1 < α` and `n ≠ m`, `∫ t in Ioi 0, t^α * exp(-t) * L_n^α(t) * L_m^α(t) = 0`. -/
theorem integral_rpow_mul_exp_neg_mul_genLaguerrePoly_of_ne {α : ℝ} (hα : -1 < α)
    {n m : ℕ} (hnm : n ≠ m) :
    ∫ t : ℝ in Set.Ioi 0, t ^ α * Real.exp (-t) *
      genLaguerrePoly n α t * genLaguerrePoly m α t = 0 := by
  wlog hmn : m < n generalizing n m
  · have hlt : n < m := lt_of_le_of_ne (not_lt.mp hmn) hnm
    have hcomm : (fun t : ℝ ↦ t ^ α * Real.exp (-t) *
        genLaguerrePoly n α t * genLaguerrePoly m α t) =
      (fun t : ℝ ↦ t ^ α * Real.exp (-t) *
        genLaguerrePoly m α t * genLaguerrePoly n α t) := by
      ext t; ring
    rw [hcomm]
    exact this hnm.symm hlt
  have hcongr : ∫ t : ℝ in Set.Ioi 0, t ^ α * Real.exp (-t) *
      genLaguerrePoly n α t * genLaguerrePoly m α t =
    ∫ t : ℝ in Set.Ioi 0, ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ j * Ring.choose ((m : ℝ) + α) (m - j) / (j ! : ℝ)) *
        (t ^ (α + (j : ℝ)) * Real.exp (-t) * genLaguerrePoly n α t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [genLaguerrePoly_def m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_add ht, Real.rpow_natCast]
    ring
  rw [hcongr, integral_finset_sum]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hmn
    rw [integral_const_mul, integral_rpow_add_nat_mul_exp_neg_genLaguerrePoly hα n j]
    simp [hjn]
  · intro j _
    exact (integrableOn_rpow_add_nat_mul_exp_neg_genLaguerrePoly hα n j).const_mul _

/-- Weighted squared-norm identity for generalized Laguerre polynomials on `(0, ∞)`:
for `-1 < α`, `∫ t in Ioi 0, t^α * exp(-t) * L_n^α(t) * L_n^α(t) = Γ(n + α + 1) / n!`. -/
theorem integral_rpow_mul_exp_neg_mul_genLaguerrePoly_self {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∫ t : ℝ in Set.Ioi 0, t ^ α * Real.exp (-t) *
      genLaguerrePoly n α t * genLaguerrePoly n α t =
    Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ) := by
  have hcongr : ∫ t : ℝ in Set.Ioi 0, t ^ α * Real.exp (-t) *
      genLaguerrePoly n α t * genLaguerrePoly n α t =
    ∫ t : ℝ in Set.Ioi 0, ∑ j ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ j * Ring.choose ((n : ℝ) + α) (n - j) / (j ! : ℝ)) *
        (t ^ (α + (j : ℝ)) * Real.exp (-t) * genLaguerrePoly n α t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    conv_lhs => arg 2; rw [genLaguerrePoly_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_add ht, Real.rpow_natCast]
    ring
  rw [hcongr, integral_finset_sum _ (fun j _ ↦
      (integrableOn_rpow_add_nat_mul_exp_neg_genLaguerrePoly hα n j).const_mul _),
    Finset.sum_range_succ]
  have hlow : ∑ x ∈ Finset.range n,
      ∫ t : ℝ in Set.Ioi 0, ((-1 : ℝ) ^ x * Ring.choose ((n : ℝ) + α) (n - x) / (x ! : ℝ)) *
        (t ^ (α + (x : ℝ)) * Real.exp (-t) * genLaguerrePoly n α t) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [integral_const_mul, integral_rpow_add_nat_mul_exp_neg_genLaguerrePoly hα n j]
    simp [Finset.mem_range.mp hj]
  rw [hlow, zero_add, integral_const_mul,
    integral_rpow_add_nat_mul_exp_neg_genLaguerrePoly hα n n]
  simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, Ring.choose_zero_right, mul_one]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : ℝ) ^ n / (n ! : ℝ) * ((-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) + α + 1))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ) := by ring
    _ = Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ) := by rw [hsq, one_mul]

/-! ### Scaled generalized Laguerre functions and `L₂(0, ∞)` orthonormality -/

/-- The generalized Laguerre function of index `n`, scale `τ > 0`, and order `α > -1`:
`l_{n,τ}^α(t) = √(n! / Γ(n + α + 1)) * τ^{(α+1)/2} * t^{α/2} * exp(-τ t / 2) * L_n^α(τ t)`. -/
@[expose] noncomputable def genLaguerreFun (n : ℕ) (τ α t : ℝ) : ℝ :=
  Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) *
    τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) * genLaguerrePoly n α (τ * t)

/-- Definitional unfolding of `genLaguerreFun`. -/
lemma genLaguerreFun_def (n : ℕ) (τ α t : ℝ) :
    genLaguerreFun n τ α t =
      Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) *
        τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) * genLaguerrePoly n α (τ * t) :=
  rfl

/-- The ordinary Laguerre function `l_{n,τ}(t) = l_{n,τ}^0(t)`. -/
@[expose] noncomputable def laguerreFun (n : ℕ) (τ t : ℝ) : ℝ :=
  genLaguerreFun n τ 0 t

/-- Definitional unfolding of `laguerreFun`. -/
lemma laguerreFun_def (n : ℕ) (τ t : ℝ) : laguerreFun n τ t = genLaguerreFun n τ 0 t := rfl

/-- Explicit series expansion (`\eqref{e:Laguerre functions:alpha}`) for `genLaguerreFun`. -/
lemma genLaguerreFun_eq_sum {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (α : ℝ) {t : ℝ} (ht : 0 < t) :
    genLaguerreFun n τ α t =
      Real.sqrt (τ * (n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) * Real.exp (-τ * t / 2) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) *
            ((τ * t) ^ ((k : ℝ) + α / 2) / (k ! : ℝ)) := by
  rw [genLaguerreFun_def, genLaguerrePoly_def, Finset.mul_sum]
  have hsqrt : Real.sqrt (τ * (n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) =
      Real.sqrt τ * Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) := by
    rw [mul_div_assoc, Real.sqrt_mul hτ.le]
  have hτ_pow : τ ^ ((α + 1) / 2) = Real.sqrt τ * τ ^ (α / 2) := by
    have heq : (α + 1) / 2 = 1 / 2 + α / 2 := by ring
    rw [heq, Real.rpow_add hτ, Real.sqrt_eq_rpow]
  rw [hsqrt, hτ_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrpow : (τ * t) ^ ((k : ℝ) + α / 2) = τ ^ k * t ^ k * τ ^ (α / 2) * t ^ (α / 2) := by
    rw [Real.rpow_add (mul_pos hτ ht)]
    rw [Real.rpow_natCast, mul_pow, Real.mul_rpow hτ.le ht.le]
    ring
  rw [hrpow]
  ring

/-- `L₂(0, ∞)` orthonormality of the generalized Laguerre functions `l_{n,τ}^α` (`0 < τ`, `-1 < α`):
`∫ t in Ioi 0, l_{n,τ}^α(t) * l_{m,τ}^α(t) = if n = m then 1 else 0`. -/
theorem integral_genLaguerreFun_mul {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n m : ℕ) :
    ∫ t : ℝ in Set.Ioi 0, genLaguerreFun n τ α t * genLaguerreFun m τ α t =
      if n = m then 1 else 0 := by
  let c : ℝ := Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) *
      Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + α + 1))
  have hcongr : ∫ t : ℝ in Set.Ioi 0, genLaguerreFun n τ α t * genLaguerreFun m τ α t =
      c * ∫ t : ℝ in Set.Ioi 0, τ * ((τ * t) ^ α * Real.exp (-(τ * t)) *
        genLaguerrePoly n α (τ * t) * genLaguerrePoly m α (τ * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    simp only [genLaguerreFun_def, c]
    have hτ_pow : τ ^ ((α + 1) / 2) * τ ^ ((α + 1) / 2) = τ * τ ^ α := by
      rw [← Real.rpow_add hτ]
      have heq : (α + 1) / 2 + (α + 1) / 2 = 1 + α := by ring
      rw [heq, Real.rpow_add hτ, Real.rpow_one]
    have ht_pow : t ^ (α / 2) * t ^ (α / 2) = t ^ α := by
      rw [← Real.rpow_add ht0]
      ring_nf
    have hexp : Real.exp (-τ * t / 2) * Real.exp (-τ * t / 2) = Real.exp (-(τ * t)) := by
      rw [← Real.exp_add]
      ring_nf
    have hτt_pow : (τ * t) ^ α = τ ^ α * t ^ α := Real.mul_rpow hτ.le ht0.le
    calc
      Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) * τ ^ ((α + 1) / 2) * t ^ (α / 2) *
          Real.exp (-τ * t / 2) * genLaguerrePoly n α (τ * t) *
        (Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + α + 1)) * τ ^ ((α + 1) / 2) * t ^ (α / 2) *
          Real.exp (-τ * t / 2) * genLaguerrePoly m α (τ * t))
        = (Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) *
            Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + α + 1))) *
          (τ ^ ((α + 1) / 2) * τ ^ ((α + 1) / 2)) * (t ^ (α / 2) * t ^ (α / 2)) *
          (Real.exp (-τ * t / 2) * Real.exp (-τ * t / 2)) *
          genLaguerrePoly n α (τ * t) * genLaguerrePoly m α (τ * t) := by ring
      _ = c * (τ * ((τ * t) ^ α * Real.exp (-(τ * t)) *
            genLaguerrePoly n α (τ * t) * genLaguerrePoly m α (τ * t))) := by
          rw [hτ_pow, ht_pow, hexp, hτt_pow]; ring
  have hscale : ∫ t : ℝ in Set.Ioi 0, τ * ((τ * t) ^ α * Real.exp (-(τ * t)) *
        genLaguerrePoly n α (τ * t) * genLaguerrePoly m α (τ * t)) =
      ∫ u : ℝ in Set.Ioi 0, u ^ α * Real.exp (-u) *
        genLaguerrePoly n α u * genLaguerrePoly m α u := by
    rw [integral_const_mul]
    simpa [smul_eq_mul, mul_zero] using MeasureTheory.integral_comp_mul_left_Ioi'
      (fun u : ℝ ↦ u ^ α * Real.exp (-u) * genLaguerrePoly n α u * genLaguerrePoly m α u) 0 hτ
  rw [hcongr, hscale]
  by_cases hnm : n = m
  · subst hnm
    rw [integral_rpow_mul_exp_neg_mul_genLaguerrePoly_self hα n]
    simp only [↓reduceIte, c]
    have hg : 0 < Real.Gamma ((n : ℝ) + α + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpos : 0 ≤ (n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1) := by positivity
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Real.mul_self_sqrt hpos]
    field_simp [hg.ne', hfac]
  · rw [integral_rpow_mul_exp_neg_mul_genLaguerrePoly_of_ne hα hnm]
    simp [hnm]

/-- Integrability of products `l_{n,τ}^α * l_{m,τ}^α` on `(0, ∞)`. -/
theorem integrableOn_genLaguerreFun_mul {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ genLaguerreFun n τ α t * genLaguerreFun m τ α t) (Set.Ioi 0) := by
  let c : ℝ := Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) *
      Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + α + 1)) * τ ^ (α + 1)
  have hint :=
    (integrableOn_rpow_mul_exp_neg_mul_genLaguerrePoly_scaled (τ := τ) hα hτ n m).const_mul c
  refine IntegrableOn.congr_fun hint (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  simp only [genLaguerreFun_def, c]
  have hτ_pow : τ ^ ((α + 1) / 2) * τ ^ ((α + 1) / 2) = τ ^ (α + 1) := by
    rw [← Real.rpow_add hτ]; ring_nf
  have ht_pow : t ^ (α / 2) * t ^ (α / 2) = t ^ α := by
    rw [← Real.rpow_add ht0]; ring_nf
  have hexp : Real.exp (-τ * t / 2) * Real.exp (-τ * t / 2) = Real.exp (-τ * t) := by
    rw [← Real.exp_add]; ring_nf
  calc
    c * (t ^ α * Real.exp (-τ * t) *
          genLaguerrePoly n α (τ * t) * genLaguerrePoly m α (τ * t))
      = (Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) *
          Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + α + 1))) *
        (τ ^ ((α + 1) / 2) * τ ^ ((α + 1) / 2)) * (t ^ (α / 2) * t ^ (α / 2)) *
        (Real.exp (-τ * t / 2) * Real.exp (-τ * t / 2)) *
        genLaguerrePoly n α (τ * t) * genLaguerrePoly m α (τ * t) := by
        rw [hτ_pow, ht_pow, hexp]; ring
    _ = Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) * τ ^ ((α + 1) / 2) * t ^ (α / 2) *
          Real.exp (-τ * t / 2) * genLaguerrePoly n α (τ * t) *
        (Real.sqrt ((m ! : ℝ) / Real.Gamma ((m : ℝ) + α + 1)) * τ ^ ((α + 1) / 2) * t ^ (α / 2) *
          Real.exp (-τ * t / 2) * genLaguerrePoly m α (τ * t)) := by ring

/-- Each scaled generalized Laguerre function belongs to `L₂(0, ∞)`. -/
theorem memLp_genLaguerreFun {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) :
    MemLp (genLaguerreFun n τ α) 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hmeas : AEStronglyMeasurable (genLaguerreFun n τ α) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have h1 : ContinuousOn (fun t : ℝ ↦
        Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) * τ ^ ((α + 1) / 2) * t ^ (α / 2))
        (Set.Ioi (0 : ℝ)) :=
      continuousOn_const.mul (ContinuousOn.rpow_const (fun _ _ ↦ continuousWithinAt_id)
        (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ Or.inl (ne_of_gt ht)))
    have h2 : ContinuousOn (fun t : ℝ ↦ Real.exp (-τ * t / 2)) (Set.Ioi (0 : ℝ)) :=
      (Real.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ ↦ -τ * t / 2)).continuousOn
    have h3 : ContinuousOn (fun t : ℝ ↦ genLaguerrePoly n α (τ * t)) (Set.Ioi (0 : ℝ)) := by
      unfold genLaguerrePoly
      classical
      induction Finset.range (n + 1) using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert k s hks ih =>
        simp_rw [Finset.sum_insert hks]
        exact (by fun_prop : Continuous fun t : ℝ ↦
          (-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + α) (n - k) *
            ((τ * t) ^ k / (k ! : ℝ))).continuousOn.add ih
    exact (h1.mul h2).mul h3
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq : (fun x : ℝ ↦ genLaguerreFun n τ α x ^ 2) =
      fun x : ℝ ↦ genLaguerreFun n τ α x * genLaguerreFun n τ α x := by ext x; ring
  rw [hsq]
  exact integrableOn_genLaguerreFun_mul hτ hα n n

/-- The `L₂(0, ∞)` element representing `genLaguerreFun n τ α`. -/
noncomputable def genLaguerreLp {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) :
    Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
  (memLp_genLaguerreFun hτ hα n).toLp (genLaguerreFun n τ α)

/-- Orthonormality of `{genLaguerreLp hτ hα n}_{n=0}^∞` in
`Lp ℝ 2 (volume.restrict (Set.Ioi 0))`. -/
theorem orthonormal_genLaguerreLp {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) :
    Orthonormal ℝ (genLaguerreLp hτ hα) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [genLaguerreLp, genLaguerreLp, L2.inner_def]
  have hae : (fun t : ℝ ↦
      inner ℝ ((memLp_genLaguerreFun hτ hα n).toLp (genLaguerreFun n τ α) t)
        ((memLp_genLaguerreFun hτ hα m).toLp (genLaguerreFun m τ α) t)) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ genLaguerreFun n τ α t * genLaguerreFun m τ α t := by
    filter_upwards [(memLp_genLaguerreFun hτ hα n).coeFn_toLp,
      (memLp_genLaguerreFun hτ hα m).coeFn_toLp] with t htn htm
    rw [htn, htm, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  exact integral_genLaguerreFun_mul hτ hα n m

end Papers.arxiv_2312_07291
