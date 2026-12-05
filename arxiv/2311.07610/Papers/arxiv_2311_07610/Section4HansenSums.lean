module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak,
   and Taras Goy, "Fibonacci sums modulo 5", arXiv:2311.07610 (v1),
   https://arxiv.org/abs/2311.07610. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_07610.LucasGibonacci
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2311_07610.HansenCosecantSums
import Papers.arxiv_2311_07610.TrigModFive

/-!
# Alternating Cosine-Quadratic Fibonacci and Lucas Sums Modulo 5

Lean 4 formalization (under standard Lean axioms) of the finite alternating trigonometric Fibonacci
and Lucas summation identities derived from Hansen's cosecant-cosine sum `(41.2.16.1)` in the second
half of Section 4 (lines 756–825) of Kunle Adegoke, Robert Frontczak, and Taras Goy, *Fibonacci sums
modulo 5* (`arXiv:2311.07610v1`), together with modulo-5 denominator non-vanishing guards,
proof-intermediate specializations at $x = \pi / 5$ and $x = 3\pi / 5$, and formal
singular/counterexample witnesses for the $5 \mid n$ boundary case.

## Main declarations (in namespace `Papers.arxiv_2311_07610`)

- **Quadratic cosine denominator non-vanishing guards and $5 \mid n$ singularity witness**:
  - `goldenRatio_sub_two_mul_cos_pi_mul_div_ne_zero`
  - `goldenConj_sub_two_mul_cos_pi_mul_div_ne_zero`
  - `four_mul_cos_sq_sub_two_mul_cos_sub_one_ne_zero`
  - `exists_mem_Icc_four_mul_cos_sq_sub_two_mul_cos_sub_one_eq_zero_of_dvd`
- **Proof-intermediate Hansen specializations at $\pi / 5$ and $3\pi / 5$**:
  - `two_mul_sum_div_goldenRatio_sub_two_mul_cos`
  - `two_mul_sum_div_goldenConj_sub_two_mul_cos`
- **Parameterized Fibonacci and Lucas cosine-quadratic sums and $n = 5$ counterexamples**:
  - `sum_lucas_add_cos_div_four_mul_cos_sq_sub`
  - `sum_fib_add_cos_div_four_mul_cos_sq_sub`
  - `not_forall_sum_lucas_div_four_mul_cos_sq_sub`
  - `not_forall_sum_fib_div_four_mul_cos_sq_sub`
- **Specializations at $t = 0$ and $t = 1$ and $n = 5$ counterexamples**:
  - `sum_four_mul_cos_sub_one_div_four_mul_cos_sq_sub`
  - `sum_one_div_four_mul_cos_sq_sub`
  - `sum_cos_half_sq_div_four_mul_cos_sq_sub`
  - `sum_cos_div_four_mul_cos_sq_sub`
  - `not_forall_sum_four_mul_cos_sub_one_div`
  - `not_forall_sum_one_div_four_mul_cos_sq_sub`
  - `not_forall_sum_cos_div_four_mul_cos_sq_sub`

## Source correspondence

- `arXiv:2311.07610v1`, Section 4 (declarations in `Papers.arxiv_2311_07610`):
  - Denominator factorization $4\cos^2(\pi k / n) - 2\cos(\pi k / n) - 1 =
    (\alpha - 2\cos(\pi k / n))(\beta - 2\cos(\pi k / n))$ and non-vanishing for $5 \nmid n$
    (lines 758–792):
    `goldenRatio_sub_two_mul_cos_pi_mul_div_ne_zero`,
    `goldenConj_sub_two_mul_cos_pi_mul_div_ne_zero`,
    `four_mul_cos_sq_sub_two_mul_cos_sub_one_ne_zero`.
  - Proof-intermediate specializations of `\label{eq.cscwk7d}` at $x = \pi / 5$ and $x = 3\pi / 5$
    (lines 784–790):
    `two_mul_sum_div_goldenRatio_sub_two_mul_cos`,
    `two_mul_sum_div_goldenConj_sub_two_mul_cos`.
  - Theorem `\label{thm.z1mhbc2}` (lines 758–781) for $5 \nmid n$, together with $5 \mid n$
    singularity and $n = 5$ counterexample witnesses:
    `sum_lucas_add_cos_div_four_mul_cos_sq_sub`,
    `sum_fib_add_cos_div_four_mul_cos_sq_sub`,
    `exists_mem_Icc_four_mul_cos_sq_sub_two_mul_cos_sub_one_eq_zero_of_dvd`,
    `not_forall_sum_lucas_div_four_mul_cos_sq_sub`,
    `not_forall_sum_fib_div_four_mul_cos_sq_sub`.
  - Corollary at $t = 0$ and $t = 1$ (lines 795–824) for $5 \nmid n$, together with $n = 5$
    counterexample witnesses:
    `sum_four_mul_cos_sub_one_div_four_mul_cos_sq_sub`,
    `sum_one_div_four_mul_cos_sq_sub`,
    `sum_cos_half_sq_div_four_mul_cos_sq_sub`,
    `sum_cos_div_four_mul_cos_sq_sub`,
    `not_forall_sum_four_mul_cos_sub_one_div`,
    `not_forall_sum_one_div_four_mul_cos_sq_sub`,
    `not_forall_sum_cos_div_four_mul_cos_sq_sub`.

## Formalization Notes

- In Section 4, Theorem `\label{thm.z1mhbc2}` (lines 758–781 of `arXiv:2311.07610v1`) and the
  subsequent Corollary (lines 795–824) state the summation identities for every positive integer
  $n$, listing $0$ for the $n \equiv 0 \pmod 5$ branch on the right-hand side. Specializing
  Hansen's identity `\label{eq.cscwk7d}` at $x = \pi / 5$ and $x = 3\pi / 5$ (lines 783–790)
  requires $\sin(n\pi / 5) \neq 0$ and $\sin(3n\pi / 5) \neq 0$, i.e., $5 \nmid n$. Whenever
  $5 \mid n$ and $1 \le n$, the index $k = n / 5 \in \{1, \dots, n\}$ (as well as $k = 3n / 5$)
  satisfies $\cos(\pi k / n) = \cos(\pi / 5) = \alpha / 2$, so the summand denominator
  $4\cos^2(\pi k / n) - 2\cos(\pi k / n) - 1$ vanishes
  (`exists_mem_Icc_four_mul_cos_sq_sub_two_mul_cos_sub_one_eq_zero_of_dvd`), while on the
  right-hand side the divergent factor $\sin(\pi / 5) / \sin(n\pi / 5)$ was replaced by the value
  $0$ of its reciprocal $\sin(n\pi / 5) / \sin(\pi / 5)$ from Lemma 3. Moreover, even if the
  singular $k = 1, 3$ terms at $n = 5$ are omitted (matching division-by-zero totalization
  $a / 0 = 0$), evaluating at $n = 5, t = 0$ yields $1 / 2 \neq 1$ and $7 / 10 \neq 3 / 5$ in the
  two identities of `\label{thm.z1mhbc2}` (`not_forall_sum_lucas_div_four_mul_cos_sq_sub`,
  `not_forall_sum_fib_div_four_mul_cos_sq_sub`) and $1 / 2 \neq 1$, $7 / 10 \neq 3 / 5$, and
  $3 / 10 \neq 2 / 5$ in the first, second, and fourth displays of the Corollary
  (`not_forall_sum_four_mul_cos_sub_one_div`, `not_forall_sum_one_div_four_mul_cos_sq_sub`,
  `not_forall_sum_cos_div_four_mul_cos_sq_sub`). Imposing $5 \nmid n$ makes every denominator
  nonzero (`four_mul_cos_sq_sub_two_mul_cos_sub_one_ne_zero`) and all six identities hold
  (`sum_lucas_add_cos_div_four_mul_cos_sq_sub`, `sum_fib_add_cos_div_four_mul_cos_sq_sub`,
  `sum_four_mul_cos_sub_one_div_four_mul_cos_sq_sub`, `sum_one_div_four_mul_cos_sq_sub`,
  `sum_cos_half_sq_div_four_mul_cos_sq_sub`, `sum_cos_div_four_mul_cos_sq_sub`).
-/

public section

namespace Papers.arxiv_2311_07610

/-! ### Quadratic denominator factorization, non-vanishing guards, and $5 \mid n$ singularity -/

private lemma four_mul_sq_sub_two_mul_sub_one_eq_mul (c : ℝ) :
    4 * c ^ 2 - 2 * c - 1 = (Real.goldenRatio - 2 * c) * (Real.goldenConj - 2 * c) := by
  have hadd := Real.goldenRatio_add_goldenConj
  have hmul := Real.goldenRatio_mul_goldenConj
  linear_combination -hmul + 2 * c * hadd

/-- For any natural number $n$ not divisible by $5$ and any index $k \in \mathbb{N}$, the linear
factor $\varphi - 2\cos(\pi k / n)$ is nonzero. -/
theorem goldenRatio_sub_two_mul_cos_pi_mul_div_ne_zero {n : ℕ} (h5 : ¬ 5 ∣ n) (k : ℕ) :
    Real.goldenRatio - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ≠ 0 := by
  have hsin : Real.sin ((n : ℝ) * (Real.pi / 5)) ≠ 0 := by
    rw [← mul_div_assoc]
    exact (sin_natCast_mul_pi_div_five_ne_zero_and_three_mul h5).1
  have hcos := real_cos_sub_cos_pi_mul_div_ne_zero k hsin
  rw [cos_pi_div_five_eq_goldenRatio_div_two] at hcos
  intro h0
  exact hcos (by linarith)

/-- For any natural number $n$ not divisible by $5$ and any index $k \in \mathbb{N}$, the conjugate
linear factor $\psi - 2\cos(\pi k / n)$ is nonzero. -/
theorem goldenConj_sub_two_mul_cos_pi_mul_div_ne_zero {n : ℕ} (h5 : ¬ 5 ∣ n) (k : ℕ) :
    Real.goldenConj - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ≠ 0 := by
  have hsin : Real.sin ((n : ℝ) * (3 * Real.pi / 5)) ≠ 0 := by
    have harg : (n : ℝ) * (3 * Real.pi / 5) = 3 * (n : ℝ) * Real.pi / 5 := by ring
    rw [harg]
    exact (sin_natCast_mul_pi_div_five_ne_zero_and_three_mul h5).2
  have hcos := real_cos_sub_cos_pi_mul_div_ne_zero k hsin
  rw [cos_three_mul_pi_div_five_eq_goldenConj_div_two] at hcos
  intro h0
  exact hcos (by linarith)

/-- For any natural number $n$ not divisible by $5$ and any index $k \in \mathbb{N}$, the quadratic
denominator $4\cos^2(\pi k / n) - 2\cos(\pi k / n) - 1$ is nonzero. -/
theorem four_mul_cos_sq_sub_two_mul_cos_sub_one_ne_zero {n : ℕ} (h5 : ¬ 5 ∣ n) (k : ℕ) :
    4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
      2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1 ≠ 0 := by
  rw [four_mul_sq_sub_two_mul_sub_one_eq_mul]
  exact mul_ne_zero (goldenRatio_sub_two_mul_cos_pi_mul_div_ne_zero h5 k)
    (goldenConj_sub_two_mul_cos_pi_mul_div_ne_zero h5 k)

/-- Whenever $1 \le n$ and $5 \mid n$, there exists $k \in \{1, \dots, n\}$ (namely $k = n / 5$) at
which the denominator $4\cos^2(\pi k / n) - 2\cos(\pi k / n) - 1$ vanishes. -/
theorem exists_mem_Icc_four_mul_cos_sq_sub_two_mul_cos_sub_one_eq_zero_of_dvd
    {n : ℕ} (hn : 1 ≤ n) (h5 : 5 ∣ n) :
    ∃ k ∈ Finset.Icc 1 n,
      4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
        2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1 = 0 := by
  refine ⟨n / 5, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hn_eq : (n : ℝ) = 5 * ((n / 5 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' h5).symm
  have hk_ne : ((n / 5 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Real.pi * ((n / 5 : ℕ) : ℝ) / (n : ℝ) = Real.pi / 5 := by
    rw [hn_eq]
    field_simp [hk_ne]
  rw [harg, cos_pi_div_five_eq_goldenRatio_div_two, four_mul_sq_sub_two_mul_sub_one_eq_mul]
  ring

/-! ### Proof-intermediate specializations of Hansen's sum at $\pi / 5$ and $3\pi / 5$ -/

private lemma four_mul_goldenRatio_mul_sin_pi_div_five_sq :
    4 * Real.goldenRatio * Real.sin (Real.pi / 5) ^ 2 = Real.sqrt 5 := by
  rw [Real.sin_sq, cos_pi_div_five_eq_goldenRatio_div_two]
  have hsq := Real.goldenRatio_sq
  have hadd := Real.goldenRatio_add_goldenConj
  have hsub := Real.goldenRatio_sub_goldenConj
  linear_combination -(Real.goldenRatio + 1) * hsq + hadd + hsub

private lemma four_mul_goldenConj_mul_sin_three_mul_pi_div_five_sq :
    4 * Real.goldenConj * Real.sin (3 * Real.pi / 5) ^ 2 = -Real.sqrt 5 := by
  rw [Real.sin_sq, cos_three_mul_pi_div_five_eq_goldenConj_div_two]
  have hsq := Real.goldenConj_sq
  have hadd := Real.goldenRatio_add_goldenConj
  have hsub := Real.goldenRatio_sub_goldenConj
  linear_combination -(Real.goldenConj + 1) * hsq + hadd - hsub

/-- For any positive integer $n$ not divisible by $5$, specializing Hansen's finite alternating sum
at $x = \pi / 5$ gives the $\varphi$-denominator identity
$2 \sum_{k = 1}^n (-1)^k / (\varphi - 2\cos(\pi k / n)) =
1 / (2 - \varphi) + (-1)^n / (2 + \varphi) -
(4 n \varphi / \sqrt{5}) (\sin(\pi / 5) / \sin(n\pi / 5))$. -/
theorem two_mul_sum_div_goldenRatio_sub_two_mul_cos {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    2 * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ k / (Real.goldenRatio - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) =
      1 / (2 - Real.goldenRatio) + (-1 : ℝ) ^ n / (2 + Real.goldenRatio) -
        4 * (n : ℝ) * Real.goldenRatio / Real.sqrt 5 *
          (Real.sin (Real.pi / 5) / Real.sin ((n : ℝ) * Real.pi / 5)) := by
  have hsin : Real.sin ((n : ℝ) * Real.pi / 5) ≠ 0 :=
    (sin_natCast_mul_pi_div_five_ne_zero_and_three_mul h5).1
  have hsin' : Real.sin ((n : ℝ) * (Real.pi / 5)) ≠ 0 := by rwa [← mul_div_assoc]
  have hH := real_sum_neg_one_pow_div_cos_sub_cos_pi_mul_div hn hsin'
  rw [← mul_div_assoc, cos_pi_div_five_eq_goldenRatio_div_two] at hH
  have hLHS : ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ k / (Real.goldenRatio / 2 - Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) =
    2 * ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ k / (Real.goldenRatio - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show Real.goldenRatio / 2 - Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) =
      (Real.goldenRatio - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) / 2 by ring,
      div_div_eq_mul_div]
    ring
  have hmid : 1 / 2 * (1 / (1 - Real.goldenRatio / 2) + (-1 : ℝ) ^ n / (1 + Real.goldenRatio / 2)) =
      1 / (2 - Real.goldenRatio) + (-1 : ℝ) ^ n / (2 + Real.goldenRatio) := by
    have h2m : 2 - Real.goldenRatio ≠ 0 := by linarith [Real.goldenRatio_lt_two]
    have h2p : 2 + Real.goldenRatio ≠ 0 := by linarith [Real.goldenRatio_pos]
    have h1m : 1 - Real.goldenRatio / 2 ≠ 0 := by linarith [Real.goldenRatio_lt_two]
    have h1p : 1 + Real.goldenRatio / 2 ≠ 0 := by linarith [Real.goldenRatio_pos]
    field_simp
  have htail : (n : ℝ) / (Real.sin (Real.pi / 5) * Real.sin ((n : ℝ) * Real.pi / 5)) =
      4 * (n : ℝ) * Real.goldenRatio / Real.sqrt 5 *
        (Real.sin (Real.pi / 5) / Real.sin ((n : ℝ) * Real.pi / 5)) := by
    have hs5 : Real.sqrt 5 ≠ 0 := by positivity
    have hp5 : Real.sin (Real.pi / 5) ≠ 0 := sin_pi_div_five_ne_zero
    rw [← four_mul_goldenRatio_mul_sin_pi_div_five_sq]
    field_simp [hs5, hp5, hsin, Real.goldenRatio_ne_zero]
  rw [← hLHS, hH, hmid, htail]

/-- For any positive integer $n$ not divisible by $5$, specializing Hansen's finite alternating sum
at $x = 3\pi / 5$ gives the $\psi$-denominator identity
$2 \sum_{k = 1}^n (-1)^k / (\psi - 2\cos(\pi k / n)) =
1 / (2 - \psi) + (-1)^n / (2 + \psi) +
(4 n \psi / \sqrt{5}) (\sin(3\pi / 5) / \sin(3n\pi / 5))$. -/
theorem two_mul_sum_div_goldenConj_sub_two_mul_cos {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    2 * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ k / (Real.goldenConj - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) =
      1 / (2 - Real.goldenConj) + (-1 : ℝ) ^ n / (2 + Real.goldenConj) +
        4 * (n : ℝ) * Real.goldenConj / Real.sqrt 5 *
          (Real.sin (3 * Real.pi / 5) / Real.sin (3 * (n : ℝ) * Real.pi / 5)) := by
  have hsin : Real.sin (3 * (n : ℝ) * Real.pi / 5) ≠ 0 :=
    (sin_natCast_mul_pi_div_five_ne_zero_and_three_mul h5).2
  have harg : (n : ℝ) * (3 * Real.pi / 5) = 3 * (n : ℝ) * Real.pi / 5 := by ring
  have hsin' : Real.sin ((n : ℝ) * (3 * Real.pi / 5)) ≠ 0 := by rwa [harg]
  have hH := real_sum_neg_one_pow_div_cos_sub_cos_pi_mul_div hn hsin'
  rw [harg, cos_three_mul_pi_div_five_eq_goldenConj_div_two] at hH
  have hLHS : ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ k / (Real.goldenConj / 2 - Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) =
    2 * ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ k / (Real.goldenConj - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show Real.goldenConj / 2 - Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) =
      (Real.goldenConj - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) / 2 by ring,
      div_div_eq_mul_div]
    ring
  have hmid : 1 / 2 * (1 / (1 - Real.goldenConj / 2) + (-1 : ℝ) ^ n / (1 + Real.goldenConj / 2)) =
      1 / (2 - Real.goldenConj) + (-1 : ℝ) ^ n / (2 + Real.goldenConj) := by
    have h2m : 2 - Real.goldenConj ≠ 0 := by linarith [Real.goldenConj_neg]
    have h2p : 2 + Real.goldenConj ≠ 0 := by linarith [Real.neg_one_lt_goldenConj]
    have h1m : 1 - Real.goldenConj / 2 ≠ 0 := by linarith [Real.goldenConj_neg]
    have h1p : 1 + Real.goldenConj / 2 ≠ 0 := by linarith [Real.neg_one_lt_goldenConj]
    field_simp
  have htail : -((n : ℝ) / (Real.sin (3 * Real.pi / 5) * Real.sin (3 * (n : ℝ) * Real.pi / 5))) =
      4 * (n : ℝ) * Real.goldenConj / Real.sqrt 5 *
        (Real.sin (3 * Real.pi / 5) / Real.sin (3 * (n : ℝ) * Real.pi / 5)) := by
    have hs5 : Real.sqrt 5 ≠ 0 := by positivity
    have hp5 : Real.sin (3 * Real.pi / 5) ≠ 0 := sin_three_mul_pi_div_five_ne_zero
    have h1m5 : 1 - Real.sqrt 5 ≠ 0 := by
      have hlt := Real.goldenConj_neg
      rw [Real.goldenConj] at hlt
      linarith
    have hsq : Real.sqrt 5 = -(4 * Real.goldenConj * Real.sin (3 * Real.pi / 5) ^ 2) := by
      linarith [four_mul_goldenConj_mul_sin_three_mul_pi_div_five_sq]
    rw [hsq]
    field_simp [hs5, hp5, hsin, h1m5]
  rw [← hLHS, hH, sub_eq_add_neg, hmid, htail]

/-! ### Partial-fraction Binet decomposition and parameterized Lucas/Fibonacci sums -/

private lemma goldenRatio_zpow_sub_one (t : ℤ) :
    Real.goldenRatio ^ (t - 1) = -Real.goldenConj * Real.goldenRatio ^ t := by
  rw [zpow_sub₀ Real.goldenRatio_ne_zero, zpow_one, div_eq_mul_inv, Real.inv_goldenRatio]
  ring

private lemma goldenConj_zpow_sub_one (t : ℤ) :
    Real.goldenConj ^ (t - 1) = -Real.goldenRatio * Real.goldenConj ^ t := by
  rw [zpow_sub₀ Real.goldenConj_ne_zero, zpow_one, div_eq_mul_inv, Real.inv_goldenConj]
  ring

private lemma one_div_two_sub_goldenRatio :
    1 / (2 - Real.goldenRatio) = Real.goldenRatio ^ (2 : ℤ) := by
  rw [zpow_ofNat, div_eq_iff (by linarith [Real.goldenRatio_lt_two])]
  linear_combination (Real.goldenRatio - 1) * Real.goldenRatio_sq

private lemma one_div_two_sub_goldenConj :
    1 / (2 - Real.goldenConj) = Real.goldenConj ^ (2 : ℤ) := by
  rw [zpow_ofNat, div_eq_iff (by linarith [Real.goldenConj_neg])]
  linear_combination (Real.goldenConj - 1) * Real.goldenConj_sq

private lemma one_div_two_add_goldenRatio :
    1 / (2 + Real.goldenRatio) = Real.goldenRatio ^ (-1 : ℤ) / Real.sqrt 5 := by
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have h2p : 2 + Real.goldenRatio ≠ 0 := by linarith [Real.goldenRatio_pos]
  rw [zpow_neg_one, Real.inv_goldenRatio, div_eq_div_iff h2p hs5]
  linear_combination -(1 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma one_div_two_add_goldenConj :
    1 / (2 + Real.goldenConj) = -Real.goldenConj ^ (-1 : ℤ) / Real.sqrt 5 := by
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have h2p : 2 + Real.goldenConj ≠ 0 := by linarith [Real.neg_one_lt_goldenConj]
  rw [zpow_neg_one, Real.inv_goldenConj, neg_neg, div_eq_div_iff h2p hs5]
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma neg_one_pow_inv (m : ℕ) : ((-1 : ℝ) ^ m)⁻¹ = (-1 : ℝ) ^ m :=
  inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)

private lemma sin_pi_div_five_div_sin_natCast {n : ℕ} (h5 : ¬ 5 ∣ n) :
    Real.sin (Real.pi / 5) / Real.sin ((n : ℝ) * Real.pi / 5) =
      if n % 5 = 1 ∨ n % 5 = 4 then (-1 : ℝ) ^ (n / 5)
      else (-1 : ℝ) ^ (n / 5) * Real.goldenRatio⁻¹ := by
  have hq := sin_intCast_mul_pi_div_five_div_sin (n : ℤ)
  have hmod : (n : ℤ) % 5 = ((n % 5 : ℕ) : ℤ) := by omega
  have hdiv : (n : ℤ) / 5 = ((n / 5 : ℕ) : ℤ) := by omega
  have hn0 : ((n % 5 : ℕ) : ℤ) ≠ 0 := by omega
  have hcond : (((n % 5 : ℕ) : ℤ) = 1 ∨ ((n % 5 : ℕ) : ℤ) = 4) ↔ (n % 5 = 1 ∨ n % 5 = 4) := by
    omega
  rw [Int.cast_natCast, hmod, hdiv, zpow_natCast] at hq
  simp only [hn0, ↓reduceIte, hcond] at hq
  rw [← inv_div, hq]
  split_ifs with h14
  · exact neg_one_pow_inv (n / 5)
  · rw [mul_inv, neg_one_pow_inv]

private lemma sin_three_mul_pi_div_five_div_sin_natCast {n : ℕ} (h5 : ¬ 5 ∣ n) :
    Real.sin (3 * Real.pi / 5) / Real.sin (3 * (n : ℝ) * Real.pi / 5) =
      if n % 5 = 1 ∨ n % 5 = 4 then (-1 : ℝ) ^ (n / 5)
      else (-1 : ℝ) ^ (n / 5) * Real.goldenConj⁻¹ := by
  have hq := sin_three_mul_intCast_mul_pi_div_five_div_sin (n : ℤ)
  have hmod : (n : ℤ) % 5 = ((n % 5 : ℕ) : ℤ) := by omega
  have hdiv : (n : ℤ) / 5 = ((n / 5 : ℕ) : ℤ) := by omega
  have hn0 : ((n % 5 : ℕ) : ℤ) ≠ 0 := by omega
  have hcond : (((n % 5 : ℕ) : ℤ) = 1 ∨ ((n % 5 : ℕ) : ℤ) = 4) ↔ (n % 5 = 1 ∨ n % 5 = 4) := by
    omega
  rw [Int.cast_natCast, hmod, hdiv, zpow_natCast] at hq
  simp only [hn0, ↓reduceIte, hcond] at hq
  rw [← inv_div, hq]
  split_ifs with h14
  · exact neg_one_pow_inv (n / 5)
  · rw [mul_inv, neg_one_pow_inv]

private lemma goldenRatio_zpow_mul_two_mul_sum {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) (t : ℤ) :
    Real.goldenRatio ^ t *
        (2 * ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ k / (Real.goldenRatio - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) =
      Real.goldenRatio ^ (t + 2) + (-1 : ℝ) ^ n * Real.goldenRatio ^ (t - 1) / Real.sqrt 5 -
        4 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) / Real.sqrt 5 *
          (if n % 5 = 1 ∨ n % 5 = 4 then Real.goldenRatio ^ (t + 1) else Real.goldenRatio ^ t) := by
  rw [two_mul_sum_div_goldenRatio_sub_two_mul_cos hn h5, one_div_two_sub_goldenRatio,
    div_eq_mul_one_div ((-1 : ℝ) ^ n), one_div_two_add_goldenRatio,
    sin_pi_div_five_div_sin_natCast h5]
  have hp2 : Real.goldenRatio ^ t * Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio ^ (t + 2) :=
    (zpow_add₀ Real.goldenRatio_ne_zero t 2).symm
  have hpm1 : Real.goldenRatio ^ t * Real.goldenRatio ^ (-1 : ℤ) = Real.goldenRatio ^ (t - 1) := by
    rw [← zpow_add₀ Real.goldenRatio_ne_zero, sub_eq_add_neg]
  have hp1 : Real.goldenRatio ^ t * Real.goldenRatio = Real.goldenRatio ^ (t + 1) :=
    (zpow_add_one₀ Real.goldenRatio_ne_zero t).symm
  split_ifs with h14
  · linear_combination hp2 + (-1 : ℝ) ^ n / Real.sqrt 5 * hpm1 -
      4 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) / Real.sqrt 5 * hp1
  · have hmul : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 :=
      mul_inv_cancel₀ Real.goldenRatio_ne_zero
    linear_combination hp2 + (-1 : ℝ) ^ n / Real.sqrt 5 * hpm1 -
      4 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) * Real.goldenRatio ^ t / Real.sqrt 5 * hmul

private lemma goldenConj_zpow_mul_two_mul_sum {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) (t : ℤ) :
    Real.goldenConj ^ t *
        (2 * ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ k / (Real.goldenConj - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) =
      Real.goldenConj ^ (t + 2) - (-1 : ℝ) ^ n * Real.goldenConj ^ (t - 1) / Real.sqrt 5 +
        4 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) / Real.sqrt 5 *
          (if n % 5 = 1 ∨ n % 5 = 4 then Real.goldenConj ^ (t + 1) else Real.goldenConj ^ t) := by
  rw [two_mul_sum_div_goldenConj_sub_two_mul_cos hn h5, one_div_two_sub_goldenConj,
    div_eq_mul_one_div ((-1 : ℝ) ^ n), one_div_two_add_goldenConj,
    sin_three_mul_pi_div_five_div_sin_natCast h5]
  have hp2 : Real.goldenConj ^ t * Real.goldenConj ^ (2 : ℤ) = Real.goldenConj ^ (t + 2) :=
    (zpow_add₀ Real.goldenConj_ne_zero t 2).symm
  have hpm1 : Real.goldenConj ^ t * Real.goldenConj ^ (-1 : ℤ) = Real.goldenConj ^ (t - 1) := by
    rw [← zpow_add₀ Real.goldenConj_ne_zero, sub_eq_add_neg]
  have hp1 : Real.goldenConj ^ t * Real.goldenConj = Real.goldenConj ^ (t + 1) :=
    (zpow_add_one₀ Real.goldenConj_ne_zero t).symm
  split_ifs with h14
  · linear_combination hp2 - (-1 : ℝ) ^ n / Real.sqrt 5 * hpm1 +
      4 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) / Real.sqrt 5 * hp1
  · have hmul : Real.goldenConj * Real.goldenConj⁻¹ = 1 :=
      mul_inv_cancel₀ Real.goldenConj_ne_zero
    linear_combination hp2 - (-1 : ℝ) ^ n / Real.sqrt 5 * hpm1 +
      4 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) * Real.goldenConj ^ t / Real.sqrt 5 * hmul

private lemma neg_one_pow_pred_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℝ) ^ (k - 1) = -(-1 : ℝ) ^ k := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  ring

private lemma lucas_summand_eq {n k : ℕ} (h5 : ¬ 5 ∣ n) (hk : 1 ≤ k) (t : ℤ) :
    (-1 : ℝ) ^ (k - 1) *
        ((Int.lucas (t - 1) : ℝ) +
          2 * (Int.lucas t : ℝ) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
      Real.goldenRatio ^ t *
        ((-1 : ℝ) ^ k / (Real.goldenRatio - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) +
      Real.goldenConj ^ t *
        ((-1 : ℝ) ^ k / (Real.goldenConj - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) := by
  have ha := goldenRatio_sub_two_mul_cos_pi_mul_div_ne_zero h5 k
  have hb := goldenConj_sub_two_mul_cos_pi_mul_div_ne_zero h5 k
  rw [neg_one_pow_pred_of_one_le hk, four_mul_sq_sub_two_mul_sub_one_eq_mul,
    coe_lucas_eq (t - 1), coe_lucas_eq t, goldenRatio_zpow_sub_one,
    goldenConj_zpow_sub_one, ← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ ha hb]
  congr 1
  ring

private lemma fib_summand_eq {n k : ℕ} (h5 : ¬ 5 ∣ n) (hk : 1 ≤ k) (t : ℤ) :
    (-1 : ℝ) ^ (k - 1) *
        ((Int.fib (t - 1) : ℝ) +
          2 * (Int.fib t : ℝ) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
      (Real.goldenRatio ^ t *
        ((-1 : ℝ) ^ k / (Real.goldenRatio - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) -
      Real.goldenConj ^ t *
        ((-1 : ℝ) ^ k / (Real.goldenConj - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))))) /
        Real.sqrt 5 := by
  have ha := goldenRatio_sub_two_mul_cos_pi_mul_div_ne_zero h5 k
  have hb := goldenConj_sub_two_mul_cos_pi_mul_div_ne_zero h5 k
  rw [Real.coe_intFib_eq (t - 1), Real.coe_intFib_eq t,
    show (-1 : ℝ) ^ (k - 1) *
        ((Real.goldenRatio ^ (t - 1) - Real.goldenConj ^ (t - 1)) / Real.sqrt 5 +
          2 * ((Real.goldenRatio ^ t - Real.goldenConj ^ t) / Real.sqrt 5) *
            Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
      ((-1 : ℝ) ^ (k - 1) *
        ((Real.goldenRatio ^ (t - 1) - Real.goldenConj ^ (t - 1)) +
          2 * (Real.goldenRatio ^ t - Real.goldenConj ^ t) *
            Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1)) / Real.sqrt 5 by ring]
  congr 1
  rw [neg_one_pow_pred_of_one_le hk, four_mul_sq_sub_two_mul_sub_one_eq_mul,
    goldenRatio_zpow_sub_one, goldenConj_zpow_sub_one, ← mul_div_assoc, ← mul_div_assoc,
    div_sub_div _ _ ha hb]
  congr 1
  ring

/-- For any positive integer $n$ not divisible by $5$ and any integer $t$, the finite alternating
Lucas-cosine sum $\sum_{k = 1}^n (-1)^{k - 1} (L_{t - 1} + 2 L_t \cos(\pi k / n)) /
(4\cos^2(\pi k / n) - 2\cos(\pi k / n) - 1)$ evaluates in closed form according to $n \bmod 5$. -/
theorem sum_lucas_add_cos_div_four_mul_cos_sq_sub {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) *
          ((Int.lucas (t - 1) : ℝ) +
            2 * (Int.lucas t : ℝ) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
          (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
            2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
      1 / 2 * ((Int.lucas (t + 2) : ℝ) + (-1 : ℝ) ^ n * (Int.fib (t - 1) : ℝ)) -
        2 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) *
          (if n % 5 = 0 then 0
           else if n % 5 = 1 ∨ n % 5 = 4 then (Int.fib (t + 1) : ℝ)
           else (Int.fib t : ℝ)) := by
  have hsum : ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) *
        ((Int.lucas (t - 1) : ℝ) +
          2 * (Int.lucas t : ℝ) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
      1 / 2 *
        (Real.goldenRatio ^ t *
          (2 * ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℝ) ^ k / (Real.goldenRatio - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) +
        Real.goldenConj ^ t *
          (2 * ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℝ) ^ k / (Real.goldenConj - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))))) := by
    calc
      _ = ∑ k ∈ Finset.Icc 1 n,
          (Real.goldenRatio ^ t *
            ((-1 : ℝ) ^ k / (Real.goldenRatio - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) +
          Real.goldenConj ^ t *
            ((-1 : ℝ) ^ k / (Real.goldenConj - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))))) :=
        Finset.sum_congr rfl fun k hk ↦ lucas_summand_eq h5 (Finset.mem_Icc.mp hk).1 t
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hn0 : n % 5 ≠ 0 := by omega
  rw [hsum, goldenRatio_zpow_mul_two_mul_sum hn h5 t, goldenConj_zpow_mul_two_mul_sum hn h5 t,
    coe_lucas_eq (t + 2), Real.coe_intFib_eq (t - 1)]
  simp only [hn0, ↓reduceIte]
  split_ifs with h14
  · rw [Real.coe_intFib_eq (t + 1)]
    ring
  · rw [Real.coe_intFib_eq t]
    ring

/-- For any positive integer $n$ not divisible by $5$ and any integer $t$, the finite alternating
Fibonacci-cosine sum $\sum_{k = 1}^n (-1)^{k - 1} (F_{t - 1} + 2 F_t \cos(\pi k / n)) /
(4\cos^2(\pi k / n) - 2\cos(\pi k / n) - 1)$ evaluates in closed form according to $n \bmod 5$. -/
theorem sum_fib_add_cos_div_four_mul_cos_sq_sub {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) *
          ((Int.fib (t - 1) : ℝ) +
            2 * (Int.fib t : ℝ) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
          (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
            2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
      1 / 2 * ((Int.fib (t + 2) : ℝ) + (-1 : ℝ) ^ n / 5 * (Int.lucas (t - 1) : ℝ)) -
        2 * (-1 : ℝ) ^ (n / 5) / 5 * (n : ℝ) *
          (if n % 5 = 0 then 0
           else if n % 5 = 1 ∨ n % 5 = 4 then (Int.lucas (t + 1) : ℝ)
           else (Int.lucas t : ℝ)) := by
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum : ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) *
        ((Int.fib (t - 1) : ℝ) +
          2 * (Int.fib t : ℝ) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
      1 / (2 * Real.sqrt 5) *
        (Real.goldenRatio ^ t *
          (2 * ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℝ) ^ k / (Real.goldenRatio - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) -
        Real.goldenConj ^ t *
          (2 * ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℝ) ^ k / (Real.goldenConj - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))))) := by
    calc
      _ = ∑ k ∈ Finset.Icc 1 n,
          ((Real.goldenRatio ^ t *
            ((-1 : ℝ) ^ k / (Real.goldenRatio - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) -
          Real.goldenConj ^ t *
            ((-1 : ℝ) ^ k / (Real.goldenConj - 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))))) *
            (Real.sqrt 5)⁻¹) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [fib_summand_eq h5 (Finset.mem_Icc.mp hk).1 t, div_eq_mul_inv]
      _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
  have hn0 : n % 5 ≠ 0 := by omega
  rw [hsum, goldenRatio_zpow_mul_two_mul_sum hn h5 t, goldenConj_zpow_mul_two_mul_sum hn h5 t,
    Real.coe_intFib_eq (t + 2), coe_lucas_eq (t - 1)]
  simp only [hn0, ↓reduceIte]
  split_ifs with h14
  · rw [coe_lucas_eq (t + 1)]
    field_simp [hs5]
    linear_combination (-((-1 : ℝ) ^ n * (Real.goldenRatio ^ (t - 1) + Real.goldenConj ^ (t - 1))) +
      4 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) *
        (Real.goldenRatio ^ (t + 1) + Real.goldenConj ^ (t + 1))) * hsq5
  · rw [coe_lucas_eq t]
    field_simp [hs5]
    linear_combination (-((-1 : ℝ) ^ n * (Real.goldenRatio ^ (t - 1) + Real.goldenConj ^ (t - 1))) +
      4 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) *
        (Real.goldenRatio ^ t + Real.goldenConj ^ t)) * hsq5

/-! ### Specializations at $t = 0$ and $t = 1$ -/

private lemma int_fib_neg_one : Int.fib (-1) = 1 := by
  have h := Int.fib_add_two (-1)
  rw [show (-1 : ℤ) + 2 = 1 by norm_num, show (-1 : ℤ) + 1 = 0 by norm_num,
    Int.fib_one, Int.fib_zero] at h
  omega

private lemma int_fib_two : Int.fib 2 = 1 := by
  have h := Int.fib_add_two 0
  rw [zero_add, zero_add, Int.fib_zero, Int.fib_one] at h
  omega

private lemma int_fib_three : Int.fib 3 = 2 := by
  have h := Int.fib_add_two 1
  rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
    Int.fib_one, int_fib_two] at h
  omega

/-- For any positive integer $n$ not divisible by $5$,
$\sum_{k = 1}^n (-1)^{k - 1} (4\cos(\pi k / n) - 1) / (4\cos^2(\pi k / n) - 2\cos(\pi k / n) - 1)
= (3 + (-1)^n) / 2 - 2 (-1)^{\lfloor n / 5 \rfloor} n \cdot \mathbf{1}_{n \equiv 1, 4 \pmod 5}$. -/
theorem sum_four_mul_cos_sub_one_div_four_mul_cos_sq_sub {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) /
          (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
            2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
      (3 + (-1 : ℝ) ^ n) / 2 -
        2 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) *
          (if n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 then 0 else 1) := by
  have h0 := sum_lucas_add_cos_div_four_mul_cos_sq_sub hn h5 0
  rw [zero_sub, zero_add, zero_add, Int.lucas_neg_one, Int.lucas_zero, Int.lucas_two,
    int_fib_neg_one, Int.fib_one, Int.fib_zero] at h0
  push_cast at h0
  have hlhs : ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) * (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) * (-1 + 2 * 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have hmod : (if n % 5 = 0 then (0 : ℝ) else if n % 5 = 1 ∨ n % 5 = 4 then 1 else 0) =
      if n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 then 0 else 1 := by
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr <;> simp [hr]
  rw [hlhs, h0, hmod]
  ring

/-- For any positive integer $n$ not divisible by $5$,
$\sum_{k = 1}^n (-1)^{k - 1} / (4\cos^2(\pi k / n) - 2\cos(\pi k / n) - 1)$ evaluates in closed
form according to $n \bmod 5$. -/
theorem sum_one_div_four_mul_cos_sq_sub {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) /
          (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
            2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
      (5 - (-1 : ℝ) ^ n) / 10 -
        2 * (-1 : ℝ) ^ (n / 5) / 5 * (n : ℝ) *
          (if n % 5 = 0 then 0
           else if n % 5 = 1 ∨ n % 5 = 4 then 1
           else 2) := by
  have h0 := sum_fib_add_cos_div_four_mul_cos_sq_sub hn h5 0
  rw [zero_sub, zero_add, zero_add, int_fib_neg_one, Int.fib_zero, int_fib_two,
    Int.lucas_neg_one, Int.lucas_one, Int.lucas_zero] at h0
  push_cast at h0
  have hlhs : ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) * (1 + 2 * 0 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, h0]
  ring

/-- For any positive integer $n$ not divisible by $5$,
$\sum_{k = 1}^n (-1)^{k - 1} \cos^2(\pi k / (2n)) / (4\cos^2(\pi k / n) - 2\cos(\pi k / n) - 1) =
1 / 2 - ((-1)^{\lfloor n / 5 \rfloor} / 2) n$. -/
theorem sum_cos_half_sq_div_four_mul_cos_sq_sub {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * Real.cos (Real.pi * (k : ℝ) / (2 * (n : ℝ))) ^ 2 /
          (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
            2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
      1 / 2 - (-1 : ℝ) ^ (n / 5) / 2 * (n : ℝ) * (if n % 5 = 0 then 0 else 1) := by
  have h1 := sum_lucas_add_cos_div_four_mul_cos_sq_sub hn h5 1
  rw [sub_self, show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
    Int.lucas_zero, Int.lucas_one, lucas_three, Int.fib_zero, int_fib_two, Int.fib_one,
    ite_self] at h1
  push_cast at h1
  have hlhs : ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) * (2 + 2 * 1 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
    4 * ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) * Real.cos (Real.pi * (k : ℝ) / (2 * (n : ℝ))) ^ 2 /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : Real.pi * (k : ℝ) / (n : ℝ) = 2 * (Real.pi * (k : ℝ) / (2 * (n : ℝ))) := by ring
    rw [harg, Real.cos_two_mul]
    ring
  rw [hlhs] at h1
  linear_combination (1 / 4 : ℝ) * h1

/-- For any positive integer $n$ not divisible by $5$,
$\sum_{k = 1}^n (-1)^{k - 1} \cos(\pi k / n) / (4\cos^2(\pi k / n) - 2\cos(\pi k / n) - 1)$
evaluates in closed form according to $n \bmod 5$. -/
theorem sum_cos_div_four_mul_cos_sq_sub {n : ℕ} (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) /
          (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
            2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
      (5 + (-1 : ℝ) ^ n) / 10 -
        (-1 : ℝ) ^ (n / 5) / 5 * (n : ℝ) *
          (if n % 5 = 0 then 0
           else if n % 5 = 1 ∨ n % 5 = 4 then 3
           else 1) := by
  have h1 := sum_fib_add_cos_div_four_mul_cos_sq_sub hn h5 1
  rw [sub_self, show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
    Int.fib_zero, Int.fib_one, int_fib_three, Int.lucas_zero, Int.lucas_two, Int.lucas_one] at h1
  push_cast at h1
  have hlhs : ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) * (0 + 2 * 1 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
    2 * ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) /
        (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
          2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs] at h1
  linear_combination (1 / 2 : ℝ) * h1

/-! ### Counterexamples at $n = 5$ for the unguarded $1 \le n$ statements -/

private lemma sum_Icc_five_weight_div_four_mul_cos_sq_sub (w : ℝ → ℝ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 5,
        (-1 : ℝ) ^ (k - 1) * w (Real.cos (Real.pi * (k : ℝ) / (5 : ℝ))) /
          (4 * Real.cos (Real.pi * (k : ℝ) / (5 : ℝ)) ^ 2 -
            2 * Real.cos (Real.pi * (k : ℝ) / (5 : ℝ)) - 1) =
      w (-Real.goldenConj / 2) * (Real.goldenRatio / 2) +
        w (-Real.goldenRatio / 2) * (Real.goldenConj / 2) + w (-1) / 5 := by
  have hIcc : Finset.Icc (1 : ℕ) 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have hc1 : Real.cos (Real.pi * ((1 : ℕ) : ℝ) / (5 : ℝ)) = Real.goldenRatio / 2 := by
    rw [Nat.cast_one, mul_one, cos_pi_div_five_eq_goldenRatio_div_two]
  have hc2 : Real.cos (Real.pi * ((2 : ℕ) : ℝ) / (5 : ℝ)) = -Real.goldenConj / 2 := by
    rw [Nat.cast_ofNat, show Real.pi * (2 : ℝ) / 5 = 2 * Real.pi / 5 by ring,
      cos_two_mul_pi_div_five_eq_neg_goldenConj_div_two]
  have hc3 : Real.cos (Real.pi * ((3 : ℕ) : ℝ) / (5 : ℝ)) = Real.goldenConj / 2 := by
    rw [Nat.cast_ofNat, show Real.pi * (3 : ℝ) / 5 = 3 * Real.pi / 5 by ring,
      cos_three_mul_pi_div_five_eq_goldenConj_div_two]
  have hc4 : Real.cos (Real.pi * ((4 : ℕ) : ℝ) / (5 : ℝ)) = -Real.goldenRatio / 2 := by
    rw [Nat.cast_ofNat, show Real.pi * (4 : ℝ) / 5 = 4 * Real.pi / 5 by ring,
      cos_four_mul_pi_div_five_eq_neg_goldenRatio_div_two]
  have hc5 : Real.cos (Real.pi * ((5 : ℕ) : ℝ) / (5 : ℝ)) = -1 := by
    rw [Nat.cast_ofNat, show Real.pi * (5 : ℝ) / 5 = Real.pi by ring, Real.cos_pi]
  have hd1 : 4 * (Real.goldenRatio / 2) ^ 2 - 2 * (Real.goldenRatio / 2) - 1 = 0 := by
    linear_combination Real.goldenRatio_sq
  have hd2 : 4 * (-Real.goldenConj / 2) ^ 2 - 2 * (-Real.goldenConj / 2) - 1 =
      2 * Real.goldenConj := by
    linear_combination Real.goldenConj_sq
  have hd3 : 4 * (Real.goldenConj / 2) ^ 2 - 2 * (Real.goldenConj / 2) - 1 = 0 := by
    linear_combination Real.goldenConj_sq
  have hd4 : 4 * (-Real.goldenRatio / 2) ^ 2 - 2 * (-Real.goldenRatio / 2) - 1 =
      2 * Real.goldenRatio := by
    linear_combination Real.goldenRatio_sq
  rw [hc1, hc2, hc3, hc4, hc5, hd1, hd2, hd3, hd4]
  have ht2 : (-1 : ℝ) ^ (2 - 1) * w (-Real.goldenConj / 2) / (2 * Real.goldenConj) =
      w (-Real.goldenConj / 2) * (Real.goldenRatio / 2) := by
    rw [div_eq_mul_inv, mul_inv, Real.inv_goldenConj]
    ring
  have ht4 : (-1 : ℝ) ^ (4 - 1) * w (-Real.goldenRatio / 2) / (2 * Real.goldenRatio) =
      w (-Real.goldenRatio / 2) * (Real.goldenConj / 2) := by
    rw [div_eq_mul_inv, mul_inv, Real.inv_goldenRatio]
    ring
  rw [ht2, ht4]
  norm_num
  ring

private lemma sum_Icc_five_one_div_four_mul_cos_sq_sub :
    ∑ k ∈ Finset.Icc (1 : ℕ) 5,
        (-1 : ℝ) ^ (k - 1) /
          (4 * Real.cos (Real.pi * (k : ℝ) / (5 : ℝ)) ^ 2 -
            2 * Real.cos (Real.pi * (k : ℝ) / (5 : ℝ)) - 1) = 7 / 10 := by
  have hw := sum_Icc_five_weight_div_four_mul_cos_sq_sub (fun _ ↦ 1)
  simp only [mul_one, one_mul] at hw
  rw [hw]
  linear_combination (1 / 2 : ℝ) * Real.goldenRatio_add_goldenConj

private lemma sum_Icc_five_cos_div_four_mul_cos_sq_sub :
    ∑ k ∈ Finset.Icc (1 : ℕ) 5,
        (-1 : ℝ) ^ (k - 1) * Real.cos (Real.pi * (k : ℝ) / (5 : ℝ)) /
          (4 * Real.cos (Real.pi * (k : ℝ) / (5 : ℝ)) ^ 2 -
            2 * Real.cos (Real.pi * (k : ℝ) / (5 : ℝ)) - 1) = 3 / 10 := by
  rw [sum_Icc_five_weight_div_four_mul_cos_sq_sub (fun c ↦ c)]
  linear_combination -(1 / 2 : ℝ) * Real.goldenRatio_mul_goldenConj

/-- Without the $5 \nmid n$ hypothesis, the universal Lucas-cosine summation statement over all
positive integers $n$ is false (even under $a / 0 = 0$, evaluating to $1 / 2 \neq 1$ at
$n = 5, t = 0$). -/
theorem not_forall_sum_lucas_div_four_mul_cos_sq_sub :
    ¬ ∀ (n : ℕ), 1 ≤ n → ∀ (t : ℤ),
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k - 1) *
            ((Int.lucas (t - 1) : ℝ) +
              2 * (Int.lucas t : ℝ) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
            (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
              2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
        1 / 2 * ((Int.lucas (t + 2) : ℝ) + (-1 : ℝ) ^ n * (Int.fib (t - 1) : ℝ)) -
          2 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) *
            (if n % 5 = 0 then 0
             else if n % 5 = 1 ∨ n % 5 = 4 then (Int.fib (t + 1) : ℝ)
             else (Int.fib t : ℝ)) := by
  intro hall
  have h5 := hall 5 (by norm_num) 0
  have hw := sum_Icc_five_weight_div_four_mul_cos_sq_sub
    (fun c ↦ (Int.lucas ((0 : ℤ) - 1) : ℝ) + 2 * (Int.lucas (0 : ℤ) : ℝ) * c)
  rw [Nat.cast_ofNat] at h5
  rw [hw] at h5
  norm_num [Int.lucas_neg_one, Int.lucas_zero, Int.lucas_two, int_fib_neg_one] at h5
  linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]

/-- Without the $5 \nmid n$ hypothesis, the universal Fibonacci-cosine summation statement over all
positive integers $n$ is false (even under $a / 0 = 0$, evaluating to $7 / 10 \neq 3 / 5$ at
$n = 5, t = 0$). -/
theorem not_forall_sum_fib_div_four_mul_cos_sq_sub :
    ¬ ∀ (n : ℕ), 1 ≤ n → ∀ (t : ℤ),
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k - 1) *
            ((Int.fib (t - 1) : ℝ) +
              2 * (Int.fib t : ℝ) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) /
            (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
              2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
        1 / 2 * ((Int.fib (t + 2) : ℝ) + (-1 : ℝ) ^ n / 5 * (Int.lucas (t - 1) : ℝ)) -
          2 * (-1 : ℝ) ^ (n / 5) / 5 * (n : ℝ) *
            (if n % 5 = 0 then 0
             else if n % 5 = 1 ∨ n % 5 = 4 then (Int.lucas (t + 1) : ℝ)
             else (Int.lucas t : ℝ)) := by
  intro hall
  have h5 := hall 5 (by norm_num) 0
  norm_num [int_fib_neg_one, int_fib_two, Int.lucas_neg_one] at h5
  rw [sum_Icc_five_one_div_four_mul_cos_sq_sub] at h5
  norm_num at h5

/-- Without the $5 \nmid n$ hypothesis, the universal $(4\cos(\pi k / n) - 1)$ summation statement
over all positive integers $n$ is false (evaluating to $1 / 2 \neq 1$ at $n = 5$ under
$a / 0 = 0$). -/
theorem not_forall_sum_four_mul_cos_sub_one_div :
    ¬ ∀ (n : ℕ), 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k - 1) * (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) /
            (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
              2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
        (3 + (-1 : ℝ) ^ n) / 2 -
          2 * (-1 : ℝ) ^ (n / 5) * (n : ℝ) *
            (if n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 then 0 else 1) := by
  intro hall
  have h5 := hall 5 (by norm_num)
  rw [Nat.cast_ofNat, sum_Icc_five_weight_div_four_mul_cos_sq_sub (fun c ↦ 4 * c - 1)] at h5
  norm_num at h5
  linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]

/-- Without the $5 \nmid n$ hypothesis, the universal $(-1)^{k - 1}$ reciprocal quadratic-cosine
summation statement over all positive integers $n$ is false (evaluating to $7 / 10 \neq 3 / 5$ at
$n = 5$ under $a / 0 = 0$). -/
theorem not_forall_sum_one_div_four_mul_cos_sq_sub :
    ¬ ∀ (n : ℕ), 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k - 1) /
            (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
              2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
        (5 - (-1 : ℝ) ^ n) / 10 -
          2 * (-1 : ℝ) ^ (n / 5) / 5 * (n : ℝ) *
            (if n % 5 = 0 then 0
             else if n % 5 = 1 ∨ n % 5 = 4 then 1
             else 2) := by
  intro hall
  have h5 := hall 5 (by norm_num)
  rw [Nat.cast_ofNat, sum_Icc_five_one_div_four_mul_cos_sq_sub] at h5
  norm_num at h5

/-- Without the $5 \nmid n$ hypothesis, the universal $(-1)^{k - 1} \cos(\pi k / n)$
quadratic-cosine summation statement over all positive integers $n$ is false (evaluating to
$3 / 10 \neq 2 / 5$ at $n = 5$ under $a / 0 = 0$). -/
theorem not_forall_sum_cos_div_four_mul_cos_sq_sub :
    ¬ ∀ (n : ℕ), 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k - 1) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) /
            (4 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 -
              2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) - 1) =
        (5 + (-1 : ℝ) ^ n) / 10 -
          (-1 : ℝ) ^ (n / 5) / 5 * (n : ℝ) *
            (if n % 5 = 0 then 0
             else if n % 5 = 1 ∨ n % 5 = 4 then 3
             else 1) := by
  intro hall
  have h5 := hall 5 (by norm_num)
  rw [Nat.cast_ofNat, sum_Icc_five_cos_div_four_mul_cos_sq_sub] at h5
  norm_num at h5

end Papers.arxiv_2311_07610
