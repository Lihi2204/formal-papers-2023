module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Hye Kyung Kim, Taekyun Kim,
   "New approach to $\lambda$-Stirling numbers", arXiv:2308.09486,
   https://arxiv.org/abs/2308.09486. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.RStirlingFirst

import PaperLib.Combinatorics.Enumerative.WeightedStirling

/-!
# Generalized Factorials, $\lambda$-Stirling Numbers, and $\lambda$-$r$-Stirling Numbers

Foundational definitions, polynomial basis expansions, triangular recurrences, specializations,
and alternating binomial sum formulas from Section 1 of Kim, Kim, and Kim,
*New approach to $\lambda$-Stirling numbers* (`arXiv:2308.09486v1`).

## Main declarations

- `lambdaAscFactorial`, `lambdaAscPochhammer`: generalized rising factorial
  $\langle x \rangle_{n, \lambda} = \prod_{j=0}^{n-1} (x + j\lambda)$ and its polynomial lift.
- `lambdaStirlingFirst`, `lambdaAscFactorial_eq_sum_lambdaStirlingFirst`: unsigned
  $\lambda$-Stirling numbers of the first kind $\genfrac{[}{]}{0pt}{}{n}{k}_\lambda$.
- `lambdaStirlingSecond`, `pow_eq_sum_lambdaStirlingSecond_mul_degenerateDescFactorial`,
  `lambdaStirlingSecond_eq_alternating_sum`: $\lambda$-Stirling numbers of the second kind
  $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$.
- `lambdaRStirlingFirst`, `lambdaAscFactorial_add_eq_sum_lambdaRStirlingFirst`,
  `degenerateDescFactorial_eq_sum_lambdaRStirlingFirst`: $\lambda$-analogues of unsigned
  $r$-Stirling numbers of the first kind $\genfrac{[}{]}{0pt}{}{n+r}{k+r}_{r,\lambda}$.
- `lambdaRStirlingSecond`, `add_natCast_pow_eq_sum_lambdaRStirlingSecond`,
  `lambdaRStirlingSecond_eq_alternating_sum`: $\lambda$-analogues of $r$-Stirling numbers of the
  second kind $\genfrac{\{}{\}}{0pt}{}{n+r}{k+r}_{r,\lambda}$.
- `lambdaBinom`: $\lambda$-analogues of binomial coefficients $\binom{x}{n}_\lambda$.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.09486v1`, Section 1):

- `\label{eq01}`: `degenerateDescFactorial` (imported from
  `PaperLib.Combinatorics.Enumerative.DegenerateStirling`).
- `\label{eq04}`: `degenerateStirlingFirst`,
  `degenerateDescFactorial_eq_sum_degenerateStirlingFirst`.
- `\label{eq05}`, `\label{eq05-1}`: `lambdaAscFactorial`, `lambdaStirlingFirst`,
  `lambdaAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial`,
  `lambdaStirlingFirst_eq_neg_one_pow_mul_degenerateStirlingFirst`,
  `lambdaAscFactorial_eq_sum_lambdaStirlingFirst`.
- `\label{eq06}`, `\label{eq11}`: `lambdaStirlingSecond`,
  `pow_eq_sum_lambdaStirlingSecond_mul_degenerateDescFactorial`,
  `lambdaStirlingSecond_eq_alternating_sum`.
- `\label{eq07}`, `\label{eq08}`: `lambdaRStirlingFirst`,
  `lambdaAscFactorial_add_eq_sum_lambdaRStirlingFirst`,
  `degenerateDescFactorial_eq_sum_lambdaRStirlingFirst`.
- `\label{eq09}`, `\label{eq10}`: `lambdaRStirlingSecond`,
  `add_natCast_pow_eq_sum_lambdaRStirlingSecond`,
  `lambdaRStirlingSecond_eq_alternating_sum`.
- `\label{eq12}`: `lambdaBinom`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09486

open Finset Polynomial

/-! ### Generalized rising factorials -/

section LambdaAscFactorial

variable {A : Type*} [CommRing A]

/-- The generalized rising factorial sequence
$\langle x \rangle_{n, \lambda} = \prod_{j=0}^{n-1} (x + j\lambda)$ in a commutative ring $A$. -/
def lambdaAscFactorial (lam x : A) (n : ℕ) : A :=
  ∏ j ∈ Finset.range n, (x + (j : A) * lam)

/-- Unfolding identity for `lambdaAscFactorial`. -/
theorem lambdaAscFactorial_def (lam x : A) (n : ℕ) :
    lambdaAscFactorial lam x n = ∏ j ∈ Finset.range n, (x + (j : A) * lam) := rfl

@[simp, grind =] theorem lambdaAscFactorial_zero (lam x : A) :
    lambdaAscFactorial lam x 0 = 1 := by simp [lambdaAscFactorial_def]

/-- Successor recurrence $\langle x \rangle_{n + 1, \lambda} = \langle x \rangle_{n, \lambda}
(x + n\lambda)$. -/
theorem lambdaAscFactorial_succ (lam x : A) (n : ℕ) :
    lambdaAscFactorial lam x (n + 1) =
      lambdaAscFactorial lam x n * (x + (n : A) * lam) := by
  simp [lambdaAscFactorial_def, Finset.prod_range_succ]

@[simp, grind =] theorem lambdaAscFactorial_one (lam x : A) :
    lambdaAscFactorial lam x 1 = x := by simp [lambdaAscFactorial_succ]

/-- Degree-2 evaluation $\langle x \rangle_{2, \lambda} = x(x + \lambda)$. -/
theorem lambdaAscFactorial_two (lam x : A) :
    lambdaAscFactorial lam x 2 = x * (x + lam) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, lambdaAscFactorial_succ]; simp

@[simp, grind =] theorem lambdaAscFactorial_zero_left (x : A) (n : ℕ) :
    lambdaAscFactorial (0 : A) x n = x ^ n := by simp [lambdaAscFactorial_def]

@[simp, grind =] theorem lambdaAscFactorial_one_left (x : A) (n : ℕ) :
    lambdaAscFactorial (1 : A) x n = (ascPochhammer A n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lambdaAscFactorial_succ, ih, ascPochhammer_succ_eval, mul_one]

/-- Relation $\langle x \rangle_{n, \lambda} = (x)_{n, -\lambda}$ with the degenerate falling
factorial. -/
theorem lambdaAscFactorial_eq_degenerateDescFactorial_neg (lam x : A) (n : ℕ) :
    lambdaAscFactorial lam x n = degenerateDescFactorial (-lam) x n := by
  simp [lambdaAscFactorial_def, degenerateDescFactorial_def, sub_eq_add_neg]

/-- Reflection identity $\langle x \rangle_{n, \lambda} = (-1)^n (-x)_{n, \lambda}$. -/
theorem lambdaAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial (lam x : A) (n : ℕ) :
    lambdaAscFactorial lam x n = (-1 : A) ^ n * degenerateDescFactorial lam (-x) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lambdaAscFactorial_succ, ih, degenerateDescFactorial_succ, pow_succ]
    ring

/-- Homogeneity scaling $c^n \langle x \rangle_{n, \lambda} = \langle cx \rangle_{n, c\lambda}$. -/
theorem pow_mul_lambdaAscFactorial (c lam x : A) (n : ℕ) :
    c ^ n * lambdaAscFactorial lam x n = lambdaAscFactorial (c * lam) (c * x) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, lambdaAscFactorial_succ, lambdaAscFactorial_succ, ← ih]; ring

/-- Ring homomorphisms preserve generalized rising factorials. -/
theorem RingHom.map_lambdaAscFactorial {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (lambdaAscFactorial lam x n) = lambdaAscFactorial (f lam) (f x) n := by
  simp [lambdaAscFactorial_def, map_prod]

end LambdaAscFactorial

section LambdaAscPochhammer

variable {A : Type*} [CommRing A]

/-- Shifted generalized rising Pochhammer polynomial
$\prod_{j=0}^{n-1} (X + x_0 + j\lambda) \in A[X]$. -/
noncomputable def lambdaAscPochhammer (lam x0 : A) (n : ℕ) : A[X] :=
  ∏ j ∈ Finset.range n, (X + C (x0 + (j : A) * lam))

/-- Unfolding identity for `lambdaAscPochhammer`. -/
theorem lambdaAscPochhammer_def (lam x0 : A) (n : ℕ) :
    lambdaAscPochhammer lam x0 n =
      ∏ j ∈ Finset.range n, (X + C (x0 + (j : A) * lam)) := rfl

@[simp, grind =] theorem lambdaAscPochhammer_zero (lam x0 : A) :
    lambdaAscPochhammer lam x0 0 = 1 := by simp [lambdaAscPochhammer_def]

/-- Successor recurrence for `lambdaAscPochhammer`. -/
theorem lambdaAscPochhammer_succ (lam x0 : A) (n : ℕ) :
    lambdaAscPochhammer lam x0 (n + 1) =
      lambdaAscPochhammer lam x0 n * (X + C (x0 + (n : A) * lam)) := by
  simp [lambdaAscPochhammer_def, Finset.prod_range_succ]

@[simp, grind =] theorem eval_lambdaAscPochhammer (lam x0 x : A) (n : ℕ) :
    (lambdaAscPochhammer lam x0 n).eval x = lambdaAscFactorial lam (x0 + x) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lambdaAscPochhammer_succ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, ih, lambdaAscFactorial_succ]
    ring

/-- Every polynomial `lambdaAscPochhammer lam x0 n` is monic. -/
theorem monic_lambdaAscPochhammer (lam x0 : A) (n : ℕ) :
    (lambdaAscPochhammer lam x0 n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _

@[simp] theorem natDegree_lambdaAscPochhammer [Nontrivial A] (lam x0 : A) (n : ℕ) :
    (lambdaAscPochhammer lam x0 n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lambdaAscPochhammer_succ,
      (monic_lambdaAscPochhammer lam x0 n).natDegree_mul (Polynomial.monic_X_add_C _),
      ih, Polynomial.natDegree_X_add_C]

end LambdaAscPochhammer

/-! ### Unsigned $\lambda$-Stirling numbers of the first kind -/

section LambdaStirlingFirst

variable {A : Type*} [CommRing A]

/-- Unsigned $\lambda$-Stirling number of the first kind
$\genfrac{[}{]}{0pt}{}{n}{k}_\lambda = \genfrac{[}{]}{0pt}{}{n}{k} \lambda^{n - k}$ in a
commutative ring $A$. -/
def lambdaStirlingFirst (lam : A) (n k : ℕ) : A :=
  (Nat.stirlingFirst n k : A) * lam ^ (n - k)

/-- Unfolding identity for `lambdaStirlingFirst`. -/
theorem lambdaStirlingFirst_def (lam : A) (n k : ℕ) :
    lambdaStirlingFirst lam n k = (Nat.stirlingFirst n k : A) * lam ^ (n - k) := rfl

/-- Base value $\genfrac{[}{]}{0pt}{}{0}{0}_\lambda = 1$. -/
theorem lambdaStirlingFirst_zero_zero (lam : A) : lambdaStirlingFirst lam 0 0 = 1 := by
  simp [lambdaStirlingFirst_def]

@[simp, grind =] theorem lambdaStirlingFirst_zero_succ (lam : A) (k : ℕ) :
    lambdaStirlingFirst lam 0 (k + 1) = 0 := by simp [lambdaStirlingFirst_def]

@[simp, grind =] theorem lambdaStirlingFirst_succ_zero (lam : A) (n : ℕ) :
    lambdaStirlingFirst lam (n + 1) 0 = 0 := by simp [lambdaStirlingFirst_def]

@[simp, grind =] theorem lambdaStirlingFirst_self (lam : A) (n : ℕ) :
    lambdaStirlingFirst lam n n = 1 := by
  simp [lambdaStirlingFirst_def, Nat.stirlingFirst_self]

/-- Unsigned $\lambda$-Stirling numbers of the first kind vanish for $n < k$. -/
theorem lambdaStirlingFirst_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    lambdaStirlingFirst lam n k = 0 := by
  simp [lambdaStirlingFirst_def, Nat.stirlingFirst_eq_zero_of_lt h]

@[simp, grind =] theorem lambdaStirlingFirst_zero_left (n k : ℕ) :
    lambdaStirlingFirst (0 : A) n k = if n = k then 1 else 0 := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · simp [lambdaStirlingFirst_eq_zero_of_lt (0 : A) hlt, hlt.ne]
  · simp
  · simp [lambdaStirlingFirst_def, zero_pow (by omega : n - k ≠ 0), hgt.ne']

@[simp, grind =] theorem lambdaStirlingFirst_one_left (n k : ℕ) :
    lambdaStirlingFirst (1 : A) n k = (Nat.stirlingFirst n k : A) := by
  simp [lambdaStirlingFirst_def]

/-- Sign relation $\genfrac{[}{]}{0pt}{}{n}{k}_\lambda = (-1)^{n - k} S_{1, \lambda}(n, k)$. -/
theorem lambdaStirlingFirst_eq_neg_one_pow_mul_degenerateStirlingFirst (lam : A) (n k : ℕ) :
    lambdaStirlingFirst lam n k = (-1 : A) ^ (n - k) * degenerateStirlingFirst lam n k := by
  simp only [lambdaStirlingFirst_def, degenerateStirlingFirst_def, Nat.signedStirlingFirst_def,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Signed relation $S_{1, \lambda}(n, k) = (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k}_\lambda$. -/
theorem degenerateStirlingFirst_eq_neg_one_pow_mul_lambdaStirlingFirst (lam : A) (n k : ℕ) :
    degenerateStirlingFirst lam n k = (-1 : A) ^ (n - k) * lambdaStirlingFirst lam n k := by
  rw [lambdaStirlingFirst_eq_neg_one_pow_mul_degenerateStirlingFirst, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  norm_num

/-- Triangular recurrence
$\genfrac{[}{]}{0pt}{}{n + 1}{k + 1}_\lambda = \genfrac{[}{]}{0pt}{}{n}{k}_\lambda +
n\lambda \genfrac{[}{]}{0pt}{}{n}{k + 1}_\lambda$. -/
theorem lambdaStirlingFirst_succ_succ (lam : A) (n k : ℕ) :
    lambdaStirlingFirst lam (n + 1) (k + 1) =
      lambdaStirlingFirst lam n k + (n : A) * lam * lambdaStirlingFirst lam n (k + 1) := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [lambdaStirlingFirst_eq_zero_of_lt lam (Nat.succ_lt_succ hlt),
      lambdaStirlingFirst_eq_zero_of_lt lam hlt,
      lambdaStirlingFirst_eq_zero_of_lt lam (Nat.lt_succ_of_lt hlt)]; ring
  · rw [lambdaStirlingFirst_self, lambdaStirlingFirst_self,
      lambdaStirlingFirst_eq_zero_of_lt lam n.lt_succ_self]; ring
  · simp only [lambdaStirlingFirst_def, Nat.succ_sub_succ_eq_sub, Nat.stirlingFirst_succ_succ,
      Nat.cast_add, Nat.cast_mul]
    have hpow : lam ^ (n - k) = lam * lam ^ (n - (k + 1)) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
    rw [add_mul, mul_assoc (n : A) lam, ← mul_assoc lam,
      mul_comm lam (Nat.stirlingFirst _ _ : A), mul_assoc (Nat.stirlingFirst _ _ : A), ← hpow]
    ring

/-- First-column evaluation $\genfrac{[}{]}{0pt}{}{n + 1}{1}_\lambda = n!\, \lambda^n$. -/
theorem lambdaStirlingFirst_succ_one (lam : A) (n : ℕ) :
    lambdaStirlingFirst lam (n + 1) 1 = (n.factorial : A) * lam ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lambdaStirlingFirst_succ_succ, lambdaStirlingFirst_succ_zero, zero_add, ih,
      Nat.factorial_succ]
    push_cast
    rw [pow_succ']
    ring

/-- Monomial expansion
$\langle x \rangle_{n, \lambda} = \sum_{k=0}^{n} \genfrac{[}{]}{0pt}{}{n}{k}_\lambda x^k$. -/
theorem lambdaAscFactorial_eq_sum_lambdaStirlingFirst (lam x : A) (n : ℕ) :
    lambdaAscFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1), lambdaStirlingFirst lam n k * x ^ k := by
  rw [lambdaAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial,
    degenerateDescFactorial_eq_sum_degenerateStirlingFirst, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [degenerateStirlingFirst_eq_neg_one_pow_mul_lambdaStirlingFirst, neg_eq_neg_one_mul x,
    mul_pow]
  have hpow : (-1 : A) ^ n * ((-1 : A) ^ (n - k) * (-1 : A) ^ k) = 1 := by
    rw [← pow_add, ← pow_add, show n + (n - k + k) = 2 * n by omega, pow_mul]
    norm_num
  calc (-1 : A) ^ n * ((-1 : A) ^ (n - k) * lambdaStirlingFirst lam n k * ((-1 : A) ^ k * x ^ k))
    _ = ((-1 : A) ^ n * ((-1 : A) ^ (n - k) * (-1 : A) ^ k)) *
          (lambdaStirlingFirst lam n k * x ^ k) := by ring
    _ = lambdaStirlingFirst lam n k * x ^ k := by rw [hpow, one_mul]

end LambdaStirlingFirst

/-! ### $\lambda$-Stirling numbers of the second kind -/

section LambdaStirlingSecond

variable {A : Type*} [CommRing A]

/-- $\lambda$-Stirling number of the second kind
$\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda = \genfrac{\{}{\}}{0pt}{}{n}{k} \lambda^{n - k}$ in a
commutative ring $A$. -/
def lambdaStirlingSecond (lam : A) (n k : ℕ) : A :=
  (Nat.stirlingSecond n k : A) * lam ^ (n - k)

/-- Unfolding identity for `lambdaStirlingSecond`. -/
theorem lambdaStirlingSecond_def (lam : A) (n k : ℕ) :
    lambdaStirlingSecond lam n k = (Nat.stirlingSecond n k : A) * lam ^ (n - k) := rfl

/-- Base value $\genfrac{\{}{\}}{0pt}{}{0}{0}_\lambda = 1$. -/
theorem lambdaStirlingSecond_zero_zero (lam : A) : lambdaStirlingSecond lam 0 0 = 1 := by
  simp [lambdaStirlingSecond_def]

@[simp, grind =] theorem lambdaStirlingSecond_zero_succ (lam : A) (k : ℕ) :
    lambdaStirlingSecond lam 0 (k + 1) = 0 := by simp [lambdaStirlingSecond_def]

@[simp, grind =] theorem lambdaStirlingSecond_succ_zero (lam : A) (n : ℕ) :
    lambdaStirlingSecond lam (n + 1) 0 = 0 := by simp [lambdaStirlingSecond_def]

@[simp, grind =] theorem lambdaStirlingSecond_self (lam : A) (n : ℕ) :
    lambdaStirlingSecond lam n n = 1 := by
  simp [lambdaStirlingSecond_def, Nat.stirlingSecond_self]

/-- $\lambda$-Stirling numbers of the second kind vanish for $n < k$. -/
theorem lambdaStirlingSecond_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    lambdaStirlingSecond lam n k = 0 := by
  simp [lambdaStirlingSecond_def, Nat.stirlingSecond_eq_zero_of_lt h]

@[simp, grind =] theorem lambdaStirlingSecond_zero_left (n k : ℕ) :
    lambdaStirlingSecond (0 : A) n k = if n = k then 1 else 0 := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · simp [lambdaStirlingSecond_eq_zero_of_lt (0 : A) hlt, hlt.ne]
  · simp
  · simp [lambdaStirlingSecond_def, zero_pow (by omega : n - k ≠ 0), hgt.ne']

@[simp, grind =] theorem lambdaStirlingSecond_one_left (n k : ℕ) :
    lambdaStirlingSecond (1 : A) n k = (Nat.stirlingSecond n k : A) := by
  simp [lambdaStirlingSecond_def]

/-- Triangular recurrence
$\genfrac{\{}{\}}{0pt}{}{n + 1}{k + 1}_\lambda = \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda +
(k + 1)\lambda \genfrac{\{}{\}}{0pt}{}{n}{k + 1}_\lambda$. -/
theorem lambdaStirlingSecond_succ_succ (lam : A) (n k : ℕ) :
    lambdaStirlingSecond lam (n + 1) (k + 1) =
      lambdaStirlingSecond lam n k +
        ((k + 1 : ℕ) : A) * lam * lambdaStirlingSecond lam n (k + 1) := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [lambdaStirlingSecond_eq_zero_of_lt lam (Nat.succ_lt_succ hlt),
      lambdaStirlingSecond_eq_zero_of_lt lam hlt,
      lambdaStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_of_lt hlt)]; ring
  · rw [lambdaStirlingSecond_self, lambdaStirlingSecond_self,
      lambdaStirlingSecond_eq_zero_of_lt lam n.lt_succ_self]; ring
  · simp only [lambdaStirlingSecond_def, Nat.succ_sub_succ_eq_sub, Nat.stirlingSecond_succ_succ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    have hpow : lam ^ (n - k) = lam * lam ^ (n - (k + 1)) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
    calc ((k + 1) * ↑(n.stirlingSecond (k + 1)) + ↑(n.stirlingSecond k)) * lam ^ (n - k)
      _ = ↑(n.stirlingSecond k) * lam ^ (n - k) +
            (k + 1) * ↑(n.stirlingSecond (k + 1)) * (lam * lam ^ (n - (k + 1))) := by
          rw [hpow]; ring
      _ = ↑(n.stirlingSecond k) * lam ^ (n - k) +
            (k + 1) * lam * (↑(n.stirlingSecond (k + 1)) * lam ^ (n - (k + 1))) := by ring

/-- Degenerate falling factorial expansion
$x^n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda (x)_{k, \lambda}$. -/
theorem pow_eq_sum_lambdaStirlingSecond_mul_degenerateDescFactorial (lam x : A) (n : ℕ) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        lambdaStirlingSecond lam n k * degenerateDescFactorial lam x k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k ∈ Finset.range (n + 1),
        lambdaStirlingSecond lam n k * degenerateDescFactorial lam x k * x =
          lambdaStirlingSecond lam n k * degenerateDescFactorial lam x (k + 1) +
            ((k : A) * lam * lambdaStirlingSecond lam n k) *
              degenerateDescFactorial lam x k := fun k _ ↦ by
      rw [degenerateDescFactorial_succ]
      ring
    have hrhs :
        ∑ k ∈ Finset.range (n + 2),
          lambdaStirlingSecond lam (n + 1) k * degenerateDescFactorial lam x k =
        ∑ k ∈ Finset.range (n + 1),
          lambdaStirlingSecond lam (n + 1) (k + 1) * degenerateDescFactorial lam x (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [lambdaStirlingSecond_succ_zero]
    rw [pow_succ, ih, Finset.sum_mul, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hrhs,
      Finset.sum_range_succ' (fun k ↦ (k : A) * lam * lambdaStirlingSecond lam n k *
        degenerateDescFactorial lam x k) n, Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero,
      Finset.sum_range_succ (fun k ↦ lambdaStirlingSecond lam n k *
        degenerateDescFactorial lam x (k + 1)) n,
      Finset.sum_range_succ (fun k ↦ lambdaStirlingSecond lam (n + 1) (k + 1) *
        degenerateDescFactorial lam x (k + 1)) n,
      lambdaStirlingSecond_self, lambdaStirlingSecond_self,
      add_right_comm _ (1 * degenerateDescFactorial lam x (n + 1)),
      ← Finset.sum_add_distrib]
    refine congrArg (· + 1 * degenerateDescFactorial lam x (n + 1))
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [lambdaStirlingSecond_succ_succ, Nat.cast_add, Nat.cast_one]
    ring

/-- Factorial-scaled alternating binomial sum formula for `lambdaStirlingSecond`. -/
theorem factorial_mul_lambdaStirlingSecond_eq_alternating_sum (lam : A) (n k : ℕ) :
    (k.factorial : A) * lambdaStirlingSecond lam n k =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : A) * (-1 : A) ^ (k - l) * lam ^ (n - k) * (l : A) ^ n := by
  have h := congrArg (Int.cast : ℤ → A)
    (Nat.factorial_mul_stirlingSecond_eq_alternating_sum n k)
  push_cast at h
  rw [lambdaStirlingSecond_def, ← mul_assoc, h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Explicit alternating sum formula for $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$ over any
field $K$ of characteristic zero. -/
theorem lambdaStirlingSecond_eq_alternating_sum {K : Type*} [Field K] [CharZero K]
    (lam : K) (n k : ℕ) :
    lambdaStirlingSecond lam n k =
      (1 / (k.factorial : K)) *
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : K) * (-1 : K) ^ (k - l) * lam ^ (n - k) * (l : K) ^ n := by
  have hfac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← factorial_mul_lambdaStirlingSecond_eq_alternating_sum, one_div, inv_mul_cancel_left₀ hfac]

end LambdaStirlingSecond

/-! ### $\lambda$-analogues of unsigned $r$-Stirling numbers of the first kind -/

section LambdaRStirlingFirst

variable {A : Type*} [CommRing A]

/-- The $\lambda$-analogue of the unsigned $r$-Stirling number of the first kind
$\genfrac{[}{]}{0pt}{}{n + r}{k + r}_{r, \lambda}$, defined as the coefficient of $x^k$ in
$\langle x + r \rangle_{n, \lambda} = \prod_{j=0}^{n-1} (x + r + j\lambda)$. -/
noncomputable def lambdaRStirlingFirst (lam : A) (r n k : ℕ) : A :=
  (lambdaAscPochhammer lam (r : A) n).coeff k

/-- Unfolding identity for `lambdaRStirlingFirst`. -/
theorem lambdaRStirlingFirst_def (lam : A) (r n k : ℕ) :
    lambdaRStirlingFirst lam r n k = (lambdaAscPochhammer lam (r : A) n).coeff k := rfl

@[simp, grind =] theorem lambdaRStirlingFirst_zero_nth (lam : A) (r k : ℕ) :
    lambdaRStirlingFirst lam r 0 k = if k = 0 then 1 else 0 := by
  simp [lambdaRStirlingFirst_def, Polynomial.coeff_one]

/-- Vanishing above the main diagonal ($n < k$). -/
theorem lambdaRStirlingFirst_eq_zero_of_lt (lam : A) (r : ℕ) {n k : ℕ} (h : n < k) :
    lambdaRStirlingFirst lam r n k = 0 := by
  induction n generalizing k with
  | zero =>
    have hk : k ≠ 0 := by omega
    simp [hk]
  | succ n ih =>
    rw [lambdaRStirlingFirst_def, lambdaAscPochhammer_succ, mul_add, Polynomial.coeff_add,
      Polynomial.coeff_mul_C]
    cases k with
    | zero => omega
    | succ k =>
      rw [Polynomial.coeff_mul_X, ← lambdaRStirlingFirst_def, ← lambdaRStirlingFirst_def,
        ih (by omega : n < k), ih (by omega : n < k + 1)]
      ring

/-- Diagonal identity $\genfrac{[}{]}{0pt}{}{n + r}{n + r}_{r, \lambda} = 1$. -/
@[simp, grind =] theorem lambdaRStirlingFirst_self (lam : A) (r n : ℕ) :
    lambdaRStirlingFirst lam r n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lambdaRStirlingFirst_def, lambdaAscPochhammer_succ, mul_add, Polynomial.coeff_add,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ← lambdaRStirlingFirst_def,
      ← lambdaRStirlingFirst_def, ih, lambdaRStirlingFirst_eq_zero_of_lt lam r n.lt_succ_self]
    ring

/-- Zero-column evaluation
$\genfrac{[}{]}{0pt}{}{n + r}{r}_{r, \lambda} = \langle r \rangle_{n, \lambda}$. -/
@[simp, grind =] theorem lambdaRStirlingFirst_zero_right (lam : A) (r n : ℕ) :
    lambdaRStirlingFirst lam r n 0 = lambdaAscFactorial lam (r : A) n := by
  rw [lambdaRStirlingFirst_def, Polynomial.coeff_zero_eq_eval_zero, eval_lambdaAscPochhammer,
    add_zero]

/-- Triangular recurrence
$\genfrac{[}{]}{0pt}{}{n + 1 + r}{k + 1 + r}_{r, \lambda} =
\genfrac{[}{]}{0pt}{}{n + r}{k + r}_{r, \lambda} +
(r + n\lambda) \genfrac{[}{]}{0pt}{}{n + r}{k + 1 + r}_{r, \lambda}$. -/
theorem lambdaRStirlingFirst_succ_succ (lam : A) (r n k : ℕ) :
    lambdaRStirlingFirst lam r (n + 1) (k + 1) =
      lambdaRStirlingFirst lam r n k +
        ((r : A) + (n : A) * lam) * lambdaRStirlingFirst lam r n (k + 1) := by
  rw [lambdaRStirlingFirst_def, lambdaAscPochhammer_succ, mul_add, Polynomial.coeff_add,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ← lambdaRStirlingFirst_def,
    ← lambdaRStirlingFirst_def]
  ring

/-- Specialization at $r = 0$: $\genfrac{[}{]}{0pt}{}{n}{k}_{0, \lambda} =
\genfrac{[}{]}{0pt}{}{n}{k}_\lambda$. -/
@[simp, grind =] theorem lambdaRStirlingFirst_zero_r (lam : A) (n k : ℕ) :
    lambdaRStirlingFirst lam 0 n k = lambdaStirlingFirst lam n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      simp only [lambdaRStirlingFirst_zero_right, Nat.cast_zero, lambdaStirlingFirst_succ_zero]
      rw [lambdaAscFactorial_def, Finset.prod_range_succ']
      simp
    | succ k =>
      rw [lambdaRStirlingFirst_succ_succ, lambdaStirlingFirst_succ_succ, ih k, ih (k + 1)]
      simp

section
open PaperLib

/-- Specialization at $\lambda = 1$: $\genfrac{[}{]}{0pt}{}{n + r}{k + r}_{r, 1} =
\genfrac{[}{]}{0pt}{}{n + r}{k + r}_r$. -/
@[simp, grind =] theorem lambdaRStirlingFirst_one_left (r n k : ℕ) :
    lambdaRStirlingFirst (1 : A) r n k = (Nat.rStirlingFirst r (n + r) (k + r) : A) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [lambdaRStirlingFirst_zero_nth,
        Nat.rStirlingFirst_eq_zero_of_lt (by omega : 0 + r < k + 1 + r)]
      simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [lambdaRStirlingFirst_zero_right, lambdaAscFactorial_succ,
        ← lambdaRStirlingFirst_zero_right, ih 0, zero_add,
        show n + 1 + r = (n + r) + 1 by omega]
      cases r with
      | zero =>
        rw [Nat.rStirlingFirst_zero_right (Nat.succ_pos _)]
        cases n with
        | zero => simp
        | succ n => simp [Nat.rStirlingFirst_zero_right (Nat.succ_pos _)]
      | succ r =>
        rw [Nat.rStirlingFirst_succ_succ_of_le (by omega : r + 1 ≤ n + (r + 1)),
          Nat.rStirlingFirst_eq_zero_of_lt_right (by omega : r < r + 1)]
        push_cast; ring
    | succ k =>
      rw [lambdaRStirlingFirst_succ_succ, ih k, ih (k + 1),
        show n + 1 + r = (n + r) + 1 by omega, show k + 1 + r = (k + r) + 1 by omega,
        Nat.rStirlingFirst_succ_succ_of_le (by omega : r ≤ n + r)]
      push_cast; ring

end

/-- Specialization at $\lambda = 0$: $\genfrac{[}{]}{0pt}{}{n + r}{k + r}_{r, 0} =
\binom{n}{k} r^{n - k}$. -/
@[simp, grind =] theorem lambdaRStirlingFirst_zero_left (r n k : ℕ) :
    lambdaRStirlingFirst (0 : A) r n k = (n.choose k : A) * (r : A) ^ (n - k) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      simp [lambdaRStirlingFirst_zero_right, pow_succ]
    | succ k =>
      rw [lambdaRStirlingFirst_succ_succ, ih k, ih (k + 1), Nat.choose_succ_succ]
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]
      · simp
      · have hpow : (r : A) ^ (n - k) = (r : A) * (r : A) ^ (n - (k + 1)) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
        simp only [Nat.succ_sub_succ_eq_sub, Nat.cast_add, mul_zero, add_zero]
        rw [add_mul, hpow]; ring

/-- Defining expansion
$\langle x + r \rangle_{n, \lambda} =
\sum_{k=0}^{n} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_{r, \lambda} x^k$. -/
theorem lambdaAscFactorial_add_eq_sum_lambdaRStirlingFirst (lam x : A) (r n : ℕ) :
    lambdaAscFactorial lam (x + (r : A)) n =
      ∑ k ∈ Finset.range (n + 1), lambdaRStirlingFirst lam r n k * x ^ k := by
  have hdeg : (lambdaAscPochhammer lam (r : A) n).natDegree ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [lambdaAscPochhammer_succ]
      have h1 : (X + C ((r : A) + (n : A) * lam)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; omega))
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih h1)
  have hpoly : lambdaAscPochhammer lam (r : A) n =
      ∑ k ∈ Finset.range (n + 1), C (lambdaRStirlingFirst lam r n k) * X ^ k := by
    ext m
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · simp only [Finset.mem_range, not_lt] at hm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
  have heval := congrArg (Polynomial.eval x) hpoly
  rw [eval_lambdaAscPochhammer, add_comm (r : A) x, Polynomial.eval_finsetSum] at heval
  simpa using heval

/-- Falling-factorial expansion
$(x)_{n, \lambda} = \sum_{k=0}^{n} (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n + r}{k + r}_{r, \lambda}
(x + r)^k$. -/
theorem degenerateDescFactorial_eq_sum_lambdaRStirlingFirst (lam x : A) (r n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ (n - k) * lambdaRStirlingFirst lam r n k * (x + (r : A)) ^ k := by
  have h := lambdaAscFactorial_add_eq_sum_lambdaRStirlingFirst lam (-(x + (r : A))) r n
  have harg : -(x + (r : A)) + (r : A) = -x := by ring
  rw [harg, lambdaAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial, neg_neg] at h
  have hmul := congrArg (fun z : A ↦ (-1 : A) ^ n * z) h
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [neg_eq_neg_one_mul (x + (r : A)), mul_pow]
  have heven : (-1 : A) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have hsign : (-1 : A) ^ n * (-1 : A) ^ k = (-1 : A) ^ (n - k) := by
    calc (-1 : A) ^ n * (-1 : A) ^ k = (-1 : A) ^ (n + k) := (pow_add _ _ _).symm
      _ = (-1 : A) ^ ((n - k) + 2 * k) := by congr 1; omega
      _ = (-1 : A) ^ (n - k) * (-1 : A) ^ (2 * k) := pow_add _ _ _
      _ = (-1 : A) ^ (n - k) := by rw [heven, mul_one]
  calc (-1 : A) ^ n * (lambdaRStirlingFirst lam r n k * ((-1 : A) ^ k * (x + (r : A)) ^ k))
    _ = ((-1 : A) ^ n * (-1 : A) ^ k) * lambdaRStirlingFirst lam r n k * (x + (r : A)) ^ k := by
          ring
    _ = (-1 : A) ^ (n - k) * lambdaRStirlingFirst lam r n k * (x + (r : A)) ^ k := by
          rw [hsign]

end LambdaRStirlingFirst

/-! ### $\lambda$-analogues of $r$-Stirling numbers of the second kind -/

section LambdaRStirlingSecond

variable {A : Type*} [CommRing A]

/-- The $\lambda$-analogue of the $r$-Stirling number of the second kind
$\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} =
\sum_{m=k}^{n} \binom{n}{m} \genfrac{\{}{\}}{0pt}{}{m}{k} r^{n - m} \lambda^{m - k}$. -/
def lambdaRStirlingSecond (lam : A) (r n k : ℕ) : A :=
  ∑ m ∈ Finset.Icc k n,
    (n.choose m : A) * (Nat.stirlingSecond m k : A) * (r : A) ^ (n - m) * lam ^ (m - k)

/-- Unfolding identity for `lambdaRStirlingSecond`. -/
theorem lambdaRStirlingSecond_def (lam : A) (r n k : ℕ) :
    lambdaRStirlingSecond lam r n k =
      ∑ m ∈ Finset.Icc k n,
        (n.choose m : A) * (Nat.stirlingSecond m k : A) * (r : A) ^ (n - m) * lam ^ (m - k) := rfl

/-- Vanishing above the main diagonal ($n < k$). -/
theorem lambdaRStirlingSecond_eq_zero_of_lt (lam : A) (r : ℕ) {n k : ℕ} (h : n < k) :
    lambdaRStirlingSecond lam r n k = 0 := by
  simp [lambdaRStirlingSecond_def, Finset.Icc_eq_empty_of_lt h]

/-- Diagonal identity $\genfrac{\{}{\}}{0pt}{}{n + r}{n + r}_{r, \lambda} = 1$. -/
@[simp, grind =] theorem lambdaRStirlingSecond_self (lam : A) (r n : ℕ) :
    lambdaRStirlingSecond lam r n n = 1 := by
  simp [lambdaRStirlingSecond_def, Nat.stirlingSecond_self]

/-- Specialization at $r = 0$: $\genfrac{\{}{\}}{0pt}{}{n}{k}_{0, \lambda} =
\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$. -/
@[simp, grind =] theorem lambdaRStirlingSecond_zero_r (lam : A) (n k : ℕ) :
    lambdaRStirlingSecond lam 0 n k = lambdaStirlingSecond lam n k := by
  rcases lt_or_ge n k with hlt | hle
  · rw [lambdaRStirlingSecond_eq_zero_of_lt lam 0 hlt, lambdaStirlingSecond_eq_zero_of_lt lam hlt]
  · rw [lambdaRStirlingSecond_def, lambdaStirlingSecond_def,
      Finset.sum_eq_single n]
    · simp
    · intro m hm hne
      have hmn : m < n := lt_of_le_of_ne (Finset.mem_Icc.mp hm).2 hne
      simp [zero_pow (by omega : n - m ≠ 0)]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hle, le_rfl⟩) hnot

/-- Specialization at $\lambda = 1$: $\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, 1} =
\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r$. -/
@[simp, grind =] theorem lambdaRStirlingSecond_one_left (r n k : ℕ) :
    lambdaRStirlingSecond (1 : A) r n k = (Nat.rStirlingSecond r (n + r) (k + r) : A) := by
  rcases lt_or_ge n k with hlt | hle
  · rw [lambdaRStirlingSecond_eq_zero_of_lt (1 : A) r hlt,
      Nat.rStirlingSecond_eq_zero_of_lt (by omega : n + r < k + r), Nat.cast_zero]
  · have hnat := Nat.rStirlingSecond_add_eq_sum_choose r n k
    have hcast : (Nat.rStirlingSecond r (n + r) (k + r) : A) =
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : A) * (Nat.stirlingSecond m k : A) * (r : A) ^ (n - m) := by
      rw [hnat]
      push_cast
      rfl
    rw [hcast, lambdaRStirlingSecond_def]
    simp only [one_pow, mul_one]
    refine Finset.sum_subset (s₁ := Finset.Icc k n) (s₂ := Finset.range (n + 1))
      (f := fun m ↦ (n.choose m : A) * (Nat.stirlingSecond m k : A) * (r : A) ^ (n - m))
      (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
      (fun m hm hnot ↦ ?_)
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hmk : m < k := by
        rw [Finset.mem_Icc, not_and_or] at hnot
        rcases hnot with h1 | h2
        · exact Nat.lt_of_not_ge h1
        · exact absurd hmn h2
      rw [Nat.stirlingSecond_eq_zero_of_lt hmk]
      simp only [Nat.cast_zero, mul_zero, zero_mul]

/-- Specialization at $\lambda = 0$: $\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, 0} =
\binom{n}{k} r^{n - k}$. -/
@[simp, grind =] theorem lambdaRStirlingSecond_zero_left (r n k : ℕ) :
    lambdaRStirlingSecond (0 : A) r n k = (n.choose k : A) * (r : A) ^ (n - k) := by
  rcases lt_or_ge n k with hlt | hle
  · rw [lambdaRStirlingSecond_eq_zero_of_lt (0 : A) r hlt, Nat.choose_eq_zero_of_lt hlt]
    simp only [Nat.cast_zero, zero_mul]
  · rw [lambdaRStirlingSecond_def, Finset.sum_eq_single k]
    · simp [Nat.stirlingSecond_self]
    · intro m hm hne
      have hkm : k < m := lt_of_le_of_ne (Finset.mem_Icc.mp hm).1 hne.symm
      simp [zero_pow (by omega : m - k ≠ 0)]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩) hnot

/-- Defining degenerate falling-factorial expansion
$(x + r)^n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} (x)_{k, \lambda}$. -/
theorem add_natCast_pow_eq_sum_lambdaRStirlingSecond (lam x : A) (r n : ℕ) :
    (x + (r : A)) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        lambdaRStirlingSecond lam r n k * degenerateDescFactorial lam x k := by
  rw [add_pow]
  have hinner :
      ∑ m ∈ Finset.range (n + 1),
          x ^ m * (r : A) ^ (n - m) * (n.choose m : A) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1),
            (if k ≤ m then
              (n.choose m : A) * (Nat.stirlingSecond m k : A) * (r : A) ^ (n - m) *
                lam ^ (m - k) * degenerateDescFactorial lam x k
            else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [pow_eq_sum_lambdaStirlingSecond_mul_degenerateDescFactorial lam x m,
      ← Finset.sum_subset (s₁ := Finset.range (m + 1)) (s₂ := Finset.range (n + 1))
        (Finset.range_mono (Nat.succ_le_succ hmn))
        (fun k _ hnot ↦ by
          have hmk : m < k := by
            simp only [Finset.mem_range, not_lt] at hnot
            omega
          exact ite_eq_right_iff.mpr fun hkm ↦ absurd hkm (by omega))]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hkm
    · simp only [lambdaStirlingSecond_def]; ring
    · have hmk : m < k := Nat.lt_of_not_ge hkm
      rw [lambdaStirlingSecond_eq_zero_of_lt lam hmk, zero_mul, zero_mul, zero_mul]
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [lambdaRStirlingSecond_def, Finset.sum_mul]
  calc ∑ m ∈ Finset.range (n + 1),
        if k ≤ m then
          (n.choose m : A) * (Nat.stirlingSecond m k : A) * (r : A) ^ (n - m) * lam ^ (m - k) *
            degenerateDescFactorial lam x k
        else 0
    _ = ∑ m ∈ Finset.Icc k n,
          if k ≤ m then
            (n.choose m : A) * (Nat.stirlingSecond m k : A) * (r : A) ^ (n - m) * lam ^ (m - k) *
              degenerateDescFactorial lam x k
          else 0 := by
        symm
        refine Finset.sum_subset (s₁ := Finset.Icc k n) (s₂ := Finset.range (n + 1))
          (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
          (fun m hm hnot ↦ ?_)
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hmk : ¬ k ≤ m := fun hkm ↦ hnot (Finset.mem_Icc.mpr ⟨hkm, hmn⟩)
        exact ite_eq_right_iff.mpr fun hkm ↦ absurd hkm hmk
    _ = ∑ m ∈ Finset.Icc k n,
          (n.choose m : A) * (Nat.stirlingSecond m k : A) * (r : A) ^ (n - m) * lam ^ (m - k) *
            degenerateDescFactorial lam x k := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        exact ite_eq_left_iff.mpr fun hkm ↦ absurd (Finset.mem_Icc.mp hm).1 hkm

/-- Scaled alternating sum identity
$\lambda^k k! \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda} =
\sum_{l=0}^{k} \binom{k}{l} (-1)^{k - l} (l\lambda + r)^n$. -/
theorem pow_mul_factorial_mul_lambdaRStirlingSecond_eq_alternating_sum
    (lam : A) (r n k : ℕ) :
    lam ^ k * (k.factorial : A) * lambdaRStirlingSecond lam r n k =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : A) * (-1 : A) ^ (k - l) * ((l : A) * lam + (r : A)) ^ n := by
  have hexp :
      ∑ l ∈ Finset.range (k + 1),
          (k.choose l : A) * (-1 : A) ^ (k - l) * ((l : A) * lam + (r : A)) ^ n =
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : A) * (r : A) ^ (n - m) * lam ^ m *
            ∑ l ∈ Finset.range (k + 1),
              (k.choose l : A) * (-1 : A) ^ (k - l) * (l : A) ^ m := by
    have h1 : ∀ l ∈ Finset.range (k + 1),
        (k.choose l : A) * (-1 : A) ^ (k - l) * ((l : A) * lam + (r : A)) ^ n =
          ∑ m ∈ Finset.range (n + 1),
            (n.choose m : A) * (r : A) ^ (n - m) * lam ^ m *
              ((k.choose l : A) * (-1 : A) ^ (k - l) * (l : A) ^ m) := fun l _ ↦ by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.mul_sum]
  rw [hexp]
  have hstirling : ∀ m : ℕ,
      (∑ l ∈ Finset.range (k + 1),
        (k.choose l : A) * (-1 : A) ^ (k - l) * (l : A) ^ m) =
      (k.factorial : A) * (Nat.stirlingSecond m k : A) := fun m ↦ by
    have h := congrArg (Int.cast : ℤ → A)
      (Nat.factorial_mul_stirlingSecond_eq_alternating_sum m k).symm
    push_cast at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hstirling]
  rw [lambdaRStirlingSecond_def, Finset.mul_sum]
  have hsub :
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : A) * (r : A) ^ (n - m) * lam ^ m *
          ((k.factorial : A) * (Nat.stirlingSecond m k : A)) =
      ∑ m ∈ Finset.Icc k n,
        (n.choose m : A) * (r : A) ^ (n - m) * lam ^ m *
          ((k.factorial : A) * (Nat.stirlingSecond m k : A)) := by
    symm
    refine Finset.sum_subset (s₁ := Finset.Icc k n) (s₂ := Finset.range (n + 1))
      (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
      (fun m hm hnot ↦ ?_)
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hmk : m < k := by
      rw [Finset.mem_Icc, not_and_or] at hnot
      rcases hnot with h1 | h2
      · exact Nat.lt_of_not_ge h1
      · exact absurd hmn h2
    simp [Nat.stirlingSecond_eq_zero_of_lt hmk]
  rw [hsub]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hkm : k ≤ m := (Finset.mem_Icc.mp hm).1
  have hpow : lam ^ m = lam ^ k * lam ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  rw [hpow]; ring

/-- Explicit alternating sum formula for $\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_{r, \lambda}$
when $\lambda \ne 0$ in a field $K$ of characteristic zero. -/
theorem lambdaRStirlingSecond_eq_alternating_sum {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ 0) (r n k : ℕ) :
    lambdaRStirlingSecond lam r n k =
      (1 / lam ^ k) * (1 / (k.factorial : K)) *
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : K) * (-1 : K) ^ (k - l) * ((l : K) * lam + (r : K)) ^ n := by
  have hfac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow : lam ^ k ≠ 0 := pow_ne_zero k hlam
  rw [← pow_mul_factorial_mul_lambdaRStirlingSecond_eq_alternating_sum, one_div, one_div]
  calc lambdaRStirlingSecond lam r n k
    _ = (lam ^ k)⁻¹ * (lam ^ k * lambdaRStirlingSecond lam r n k) :=
          (inv_mul_cancel_left₀ hpow _).symm
    _ = (lam ^ k)⁻¹ * (lam ^ k * ((k.factorial : K)⁻¹ *
          ((k.factorial : K) * lambdaRStirlingSecond lam r n k))) := by
          rw [inv_mul_cancel_left₀ hfac]
    _ = (lam ^ k)⁻¹ * (k.factorial : K)⁻¹ *
          (lam ^ k * ↑k.factorial * lambdaRStirlingSecond lam r n k) := by ring

end LambdaRStirlingSecond

/-! ### $\lambda$-analogues of binomial coefficients -/

section LambdaBinom

variable {K : Type*} [Field K]

/-- The $\lambda$-analogue of the binomial coefficient
$\binom{x}{n}_\lambda = \frac{(x)_{n, \lambda}}{n!}$ over a field $K$. -/
noncomputable def lambdaBinom (lam x : K) (n : ℕ) : K :=
  degenerateDescFactorial lam x n / (n.factorial : K)

/-- Unfolding identity for `lambdaBinom`. -/
theorem lambdaBinom_def (lam x : K) (n : ℕ) :
    lambdaBinom lam x n = degenerateDescFactorial lam x n / (n.factorial : K) := rfl

@[simp, grind =] theorem lambdaBinom_zero (lam x : K) :
    lambdaBinom lam x 0 = 1 := by simp [lambdaBinom_def]

@[simp, grind =] theorem lambdaBinom_one (lam x : K) :
    lambdaBinom lam x 1 = x := by simp [lambdaBinom_def]

/-- Factorial clearing identity $n!\, \binom{x}{n}_\lambda = (x)_{n, \lambda}$. -/
theorem factorial_mul_lambdaBinom [CharZero K] (lam x : K) (n : ℕ) :
    (n.factorial : K) * lambdaBinom lam x n = degenerateDescFactorial lam x n := by
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [lambdaBinom_def, mul_div_cancel₀ _ hfac]

end LambdaBinom

/-! ### Intended-domain non-vacuity witness -/

/-- Non-degenerate evaluation witness on $\mathbb{R}$ ($\lambda = 2$, $r = 3$, $n = 4$, $k = 2$). -/
theorem exists_lambdaStirling_witness :
    ∃ (lam : ℝ) (r n k : ℕ), 0 < lam ∧ 0 < r ∧ k < n ∧
      0 < lambdaRStirlingFirst lam r n k ∧ 0 < lambdaRStirlingSecond lam r n k := by
  refine ⟨2, 3, 4, 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have h : lambdaRStirlingFirst (2 : ℝ) 3 4 2 = 206 := by
      simp only [lambdaRStirlingFirst_succ_succ, lambdaRStirlingFirst_self,
        lambdaRStirlingFirst_zero_right, lambdaAscFactorial_succ, lambdaAscFactorial_zero,
        Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
      norm_num
    linarith
  · have h : lambdaRStirlingSecond (2 : ℝ) 3 4 2 = 154 := by
      rw [lambdaRStirlingSecond_def,
        Finset.sum_Icc_succ_top (by omega : 2 ≤ 4),
        Finset.sum_Icc_succ_top (by omega : 2 ≤ 3),
        Finset.Icc_self, Finset.sum_singleton]
      norm_num [Nat.stirlingSecond, Nat.choose]
    linarith

end Papers.arxiv_2308_09486
