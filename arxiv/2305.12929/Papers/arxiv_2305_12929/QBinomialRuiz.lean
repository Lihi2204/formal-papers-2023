module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, R. B. Bapat, and Mohammad Farrokhi
Derakhshandeh Ghouchan, "Moore-Penrose inverses of incidence matrices", arXiv:2305.12929 (v1),
https://arxiv.org/abs/2305.12929v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Binomial

import PaperLib.RingTheory.HabiroRing.QFallingFactorial

/-!
# Gauss's $q$-Binomial Formula, Ruiz's $q$-Analogue Identity, and Shifted $q$-Binomial Sums

This module formalizes the $q$-binomial algebraic foundations from Section 3 ("Vector space
inclusion incidence matrices", lines 133–215) of A. Azimi, R. B. Bapat, and M. Farrokhi D. G.,
*Moore-Penrose inverses of incidence matrices*, `arXiv:2305.12929v1`, under standard Lean axioms.

Specifically, we define the generalized integer-top Gaussian $q$-binomial coefficient
`Papers.arxiv_2305_12929.intQBinom` needed to express the candidate Moore–Penrose inverse $M^*$
uniformly across the boundary diagonal case `r = c`, `i = c` (where the top parameter `c - i - 1`
equals `-1` and the bottom parameter `r - i` equals `0`), prove Gauss's $q$-binomial expansion over
arbitrary commutative rings and over `ℝ`, deduce Ruiz's $q$-analogue alternating polynomial
vanishing identity over arbitrary fields at nonzero parameters `q`, establish the shifted
$q$-binomial alternating sum vanishing identity used in the off-diagonal entries of $M M^*$ and
$M^* M$, and prove the denominator-cleared $q$-binomial absorption identities for row and column
products.

## Main declarations

- `Papers.arxiv_2305_12929.intQBinom`, `Papers.arxiv_2305_12929.intQBinom_def`,
  `Papers.arxiv_2305_12929.intQBinom_zero_right`,
  `Papers.arxiv_2305_12929.intQBinom_natCast_left`,
  `Papers.arxiv_2305_12929.intQBinom_one_left`,
  `Papers.arxiv_2305_12929.intQBinom_sub_one_eq_natCast`: generalized integer-top Gaussian
  $q$-binomial coefficient $\binom{x}{m}_q$ for $x \in \mathbb{Z}$ and $m \in \mathbb{N}$ over a
  division ring, its specialization at $q = 1$ to `((Ring.choose x m : ℤ) : K)`, and its boundary
  evaluation at $x = c - i - 1$, $m = r - i$ for $i \le r \le c$.
- `Papers.arxiv_2305_12929.prod_add_pow_mul_eq_sum_qBinom`,
  `Papers.arxiv_2305_12929.prod_add_pow_mul_eq_sum_qBinom_real`: Gauss's $q$-binomial formula
  $\prod_{i=0}^{n-1} (x + q^i a) = \sum_{i=0}^n \binom{n}{i}_q q^{\binom{i}{2}} a^i x^{n-i}$
  over arbitrary commutative rings and over $\mathbb{R}$.
- `Papers.arxiv_2305_12929.sum_neg_one_pow_mul_qBinom_div_pow_mul_eval_eq_zero`,
  `Papers.arxiv_2305_12929.sum_neg_one_pow_mul_qBinom_div_pow_mul_eval_eq_zero_of_natDegree_lt`,
  `Papers.arxiv_2305_12929.sum_neg_one_pow_mul_qBinom_nat_div_pow_mul_eval_real_eq_zero`: Ruiz's
  $q$-analogue alternating sum identity
  $\sum_{i=0}^n (-1)^i \binom{n}{i}_q q^{-(i(n-i) + \binom{i}{2})} p(q^i) = 0$ for polynomials of
  degree strictly less than $n$.
- `Papers.arxiv_2305_12929.sum_neg_one_pow_qBinom_div_pow_mul_qBinom_add_eq_zero`: shifted
  $q$-binomial alternating sum identity
  $\sum_{j=0}^d (-1)^j \binom{d}{j}_q q^{-(j(d-j) + \binom{j}{2})} \binom{B+j}{d-1}_q = 0$
  for $q \ge 2$ and $d \ge 1$ over characteristic-zero fields.
- `Papers.arxiv_2305_12929.qBinom_identity_row`,
  `Papers.arxiv_2305_12929.qBinom_identity_col`: denominator-cleared $q$-binomial absorption
  identities over $\mathbb{N}$ for the off-diagonal entries of $M M^*$ and $M^* M$.

## Source correspondence

From `main.tex` (`arXiv:2305.12929v1`), Section 3 (lines 133–215):

- Lines 135–138 (candidate entry numerator $\binom{c - i - 1}{r - i}_q$ including the diagonal
  boundary $r = c$, $i = c$): `Papers.arxiv_2305_12929.intQBinom`,
  `Papers.arxiv_2305_12929.intQBinom_def`, `Papers.arxiv_2305_12929.intQBinom_zero_right`,
  `Papers.arxiv_2305_12929.intQBinom_natCast_left`,
  `Papers.arxiv_2305_12929.intQBinom_one_left`,
  `Papers.arxiv_2305_12929.intQBinom_sub_one_eq_natCast`.
- Proposition 3.3 (, lines 162–165):
  `Papers.arxiv_2305_12929.prod_add_pow_mul_eq_sum_qBinom`,
  `Papers.arxiv_2305_12929.prod_add_pow_mul_eq_sum_qBinom_real`.
- Corollary 3.4 (, lines 167–174):
  `Papers.arxiv_2305_12929.sum_neg_one_pow_mul_qBinom_div_pow_mul_eval_eq_zero`,
  `Papers.arxiv_2305_12929.sum_neg_one_pow_mul_qBinom_div_pow_mul_eval_eq_zero_of_natDegree_lt`,
  `Papers.arxiv_2305_12929.sum_neg_one_pow_mul_qBinom_nat_div_pow_mul_eval_real_eq_zero`.
- Lemma 3.5 (, algebraic steps in
  lines 187–194 and 197–205):
  `Papers.arxiv_2305_12929.sum_neg_one_pow_qBinom_div_pow_mul_qBinom_add_eq_zero`,
  `Papers.arxiv_2305_12929.qBinom_identity_row`,
  `Papers.arxiv_2305_12929.qBinom_identity_col`.

Note on Corollary 3.4 (lines 167–170): the display in the source writes
`1 / q^{i(n-i) + \binom{i}{2}}` without repeating the ambient standing assumption that `q` is
nonzero (in Section 3, `q` is a prime power). Over a general field `K`, the identity requires
`q ≠ 0` (at `q = 0`, Lean's totalized `1 / 0 = 0` makes every `i ≥ 1` term vanish while the `i = 0`
term equals `p(1)`, which is nonzero for `p = 1` and `n = 1`), and holds for every polynomial `p`
with `p.degree < n`, including the zero polynomial and `n = 0`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_12929

/-! ### Private bridge to `QAnalogue` -/

section QAnalogueBridge

private lemma qAnalogue_qBinom_eq_qBinom {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    QAnalogue.qBinom q n k = qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ, qBinom_succ_succ, ih, ih]

private lemma natCast_qBinom {R : Type*} [Semiring R] (q n k : ℕ) :
    ((qBinom q n k : ℕ) : R) = qBinom (q : R) n k :=
  RingHom.map_qBinom (Nat.castRingHom R) q n k

private lemma qAnalogue_qInt_pos {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    0 < QAnalogue.qInt q m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 k, QAnalogue.qInt_succ]
  exact Nat.add_pos_right _ (Nat.one_le_pow k q hq)

private lemma qAnalogue_qFactorial_pos {q n : ℕ} (hq : 1 ≤ q) :
    0 < QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qFactorial_succ]
    exact Nat.mul_pos ih (qAnalogue_qInt_pos hq (Nat.succ_pos n))

private lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a * b + a.choose 2 + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ (a + b) 1, Nat.choose_one_right, ih,
      Nat.choose_succ_succ b 1, Nat.choose_one_right]
    ring

private lemma choose_two_split {n i : ℕ} (hi : i ≤ n) :
    i * (n - i) + i.choose 2 + (n - i).choose 2 = n.choose 2 := by
  have h := choose_two_add i (n - i)
  rw [Nat.add_sub_of_le hi] at h
  exact h.symm

end QAnalogueBridge

/-! ### Generalized integer-top Gaussian `q`-binomial coefficients -/

section IntQBinom

private lemma neg_one_pow_eq_intCast_negOnePow {R : Type*} [Ring R] (m : ℕ) :
    (-1 : R) ^ m = (((Int.negOnePow (m : ℤ) : ℤˣ) : ℤ) : R) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, Int.natCast_add, Int.natCast_one, Int.negOnePow_succ, Units.val_neg,
      Int.cast_neg, neg_one_mul]

/-- Generalized Gaussian $q$-binomial coefficient $\binom{x}{m}_q$ over a division ring `K` for an
integer top argument `x : ℤ` and natural bottom argument `m : ℕ`: equal to `1` when `m = 0`,
`qBinom q x.toNat m` when `0 ≤ x`, and
`(-1)^m * (q ^ ((-x).toNat * m + m.choose 2))⁻¹ * qBinom q ((-x).toNat + m - 1) m` when `x < 0`. -/
noncomputable def intQBinom {K : Type*} [DivisionRing K] (q : K) (x : ℤ) (m : ℕ) : K :=
  if m = 0 then 1
  else if 0 ≤ x then qBinom q x.toNat m
  else (-1 : K) ^ m * (q ^ ((-x).toNat * m + m.choose 2))⁻¹ *
    qBinom q ((-x).toNat + m - 1) m

/-- Explicit conditional unfolding of `intQBinom`. -/
theorem intQBinom_def {K : Type*} [DivisionRing K] (q : K) (x : ℤ) (m : ℕ) :
    intQBinom q x m =
      if m = 0 then 1
      else if 0 ≤ x then qBinom q x.toNat m
      else (-1 : K) ^ m * (q ^ ((-x).toNat * m + m.choose 2))⁻¹ *
        qBinom q ((-x).toNat + m - 1) m := rfl

/-- Over any division ring `K`, `intQBinom q x 0 = 1` for all `q : K` and `x : ℤ`. -/
@[simp, grind =]
theorem intQBinom_zero_right {K : Type*} [DivisionRing K] (q : K) (x : ℤ) :
    intQBinom q x 0 = 1 := by
  rw [intQBinom_def]
  simp

/-- On nonnegative integer top arguments `(n : ℤ)`, `intQBinom` agrees with `qBinom`. -/
@[simp, grind =]
theorem intQBinom_natCast_left {K : Type*} [DivisionRing K] (q : K) (n m : ℕ) :
    intQBinom q (n : ℤ) m = qBinom q n m := by
  rw [intQBinom_def]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    simp [hm, hnn]

/-- Evaluating `intQBinom` at `q = 1` over a division ring `K` recovers
`((Ring.choose x m : ℤ) : K)` for all `x : ℤ` and `m : ℕ`. -/
@[simp]
theorem intQBinom_one_left {K : Type*} [DivisionRing K] (x : ℤ) (m : ℕ) :
    intQBinom (1 : K) x m = ((Ring.choose x m : ℤ) : K) := by
  rw [intQBinom_def]
  split_ifs with hm hx
  · subst hm
    rw [Ring.choose_zero_right, Int.cast_one]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    rw [Int.toNat_natCast, qBinom_one_eq_choose, Ring.choose_natCast, Int.cast_natCast]
  · cases x with
    | ofNat n => exact absurd (Int.natCast_nonneg n) hx
    | negSucc n =>
      have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      have htoNat : (-Int.negSucc n).toNat = n + 1 := rfl
      have htop : ((n + 1 : ℕ) : ℤ) + (m : ℤ) - 1 = ((n + 1 + m - 1 : ℕ) : ℤ) := by omega
      rw [htoNat, one_pow, inv_one, mul_one, qBinom_one_eq_choose, hneg, Ring.choose_neg,
        htop, Ring.choose_natCast, Units.smul_def, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
        neg_one_pow_eq_intCast_negOnePow]

/-- Boundary evaluation of `intQBinom` at top `c - i - 1` and bottom `r - i`: for natural numbers
`q, r, c, i` with `r ≤ c` and `i ≤ r` over a division ring `K`,
`intQBinom (q : K) ((c : ℤ) - (i : ℤ) - 1) (r - i)` equals `1` if `r = i` and
`((qBinom q (c - 1 - i) (r - i) : ℕ) : K)` otherwise. -/
theorem intQBinom_sub_one_eq_natCast {K : Type*} [DivisionRing K] (q : ℕ) {r c i : ℕ}
    (hrc : r ≤ c) (hir : i ≤ r) :
    intQBinom (q : K) ((c : ℤ) - (i : ℤ) - 1) (r - i) =
      (((if r = i then 1 else qBinom q (c - 1 - i) (r - i)) : ℕ) : K) := by
  by_cases hri : r = i
  · subst hri
    simp
  · have hlt : i < c := lt_of_lt_of_le (lt_of_le_of_ne hir (Ne.symm hri)) hrc
    have hcast : (c : ℤ) - (i : ℤ) - 1 = ((c - 1 - i : ℕ) : ℤ) := by omega
    simp only [hri, ↓reduceIte]
    rw [hcast, intQBinom_natCast_left, natCast_qBinom]

end IntQBinom

/-! ### Gauss's `q`-binomial formula (Proposition 3.3) -/

section GaussBinomial

/-- **Gauss's $q$-binomial formula.** Over any commutative ring `R`, for all `x, a, q : R` and
`n : ℕ`, `∏ i ∈ Finset.range n, (x + q ^ i * a)` equals
`∑ i ∈ Finset.range (n + 1), qBinom q n i * q ^ (i.choose 2) * a ^ i * x ^ (n - i)`. -/
theorem prod_add_pow_mul_eq_sum_qBinom {R : Type*} [CommRing R] (x a q : R) (n : ℕ) :
    ∏ i ∈ Finset.range n, (x + q ^ i * a) =
      ∑ i ∈ Finset.range (n + 1), qBinom q n i * q ^ (i.choose 2) * a ^ i * x ^ (n - i) := by
  have hfall := QAnalogue.qFallingFactorial_eq_sum_qBinom q x (-a) n
  rw [QAnalogue.qFallingFactorial_def] at hfall
  have hprod : (∏ i ∈ Finset.range n, (x + q ^ i * a)) =
      ∏ i ∈ Finset.range n, (x - q ^ i * (-a)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hprod, hfall]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qAnalogue_qBinom_eq_qBinom, neg_eq_neg_one_mul a, mul_pow]
  have hsign : (-1 : R) ^ i * (-1 : R) ^ i = 1 := by
    rw [← mul_pow]
    simp
  calc (-1 : R) ^ i * q ^ i.choose 2 * qBinom q n i * x ^ (n - i) * ((-1 : R) ^ i * a ^ i)
      = ((-1 : R) ^ i * (-1 : R) ^ i) *
          (qBinom q n i * q ^ i.choose 2 * a ^ i * x ^ (n - i)) := by ring
    _ = qBinom q n i * q ^ i.choose 2 * a ^ i * x ^ (n - i) := by rw [hsign, one_mul]

/-- Real specialization of Gauss's $q$-binomial formula for `x, a, q : ℝ` and `n : ℕ`. -/
theorem prod_add_pow_mul_eq_sum_qBinom_real (x a q : ℝ) (n : ℕ) :
    ∏ i ∈ Finset.range n, (x + q ^ i * a) =
      ∑ i ∈ Finset.range (n + 1), qBinom q n i * q ^ (i.choose 2) * a ^ i * x ^ (n - i) :=
  prod_add_pow_mul_eq_sum_qBinom x a q n

end GaussBinomial

/-! ### Ruiz's `q`-analogue alternating sum identity (Corollary 3.4) -/

section RuizQAnalogue

private lemma sum_neg_one_pow_qBinom_div_pow_mul_pow_eq_zero {K : Type*} [Field K]
    {q : K} (hq : q ≠ 0) {n m : ℕ} (hm : m < n) :
    ∑ i ∈ Finset.range (n + 1),
      (-1 : K) ^ i * qBinom q n i * (1 / q ^ (i * (n - i) + i.choose 2)) * (q ^ i) ^ m = 0 := by
  have hprod0 : ∏ k ∈ Finset.range n, (-(q ^ m) + q ^ k * (1 : K)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hm) ?_
    ring
  rw [prod_add_pow_mul_eq_sum_qBinom] at hprod0
  have hrev := Finset.sum_range_reflect
    (fun j ↦ qBinom q n j * q ^ j.choose 2 * (1 : K) ^ j * (-(q ^ m)) ^ (n - j)) (n + 1)
  simp only [Nat.add_sub_cancel] at hrev
  rw [← hrev] at hprod0
  have hqpow : q ^ n.choose 2 ≠ 0 := pow_ne_zero _ hq
  apply mul_left_cancel₀ hqpow
  rw [mul_zero, Finset.mul_sum]
  refine Eq.trans ?_ hprod0
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit := choose_two_split hin
  have hden : q ^ (i * (n - i) + i.choose 2) ≠ 0 := pow_ne_zero _ hq
  have hqcancel : q ^ n.choose 2 * (1 / q ^ (i * (n - i) + i.choose 2)) =
      q ^ (n - i).choose 2 := by
    rw [← hsplit, pow_add, mul_one_div, mul_div_cancel_left₀ _ hden]
  have hsymm : qBinom q n (n - i) = qBinom q n i := qBinom_symm q hin
  have hmpow : (-(q ^ m)) ^ i = (-1 : K) ^ i * (q ^ i) ^ m := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm m i]
  have hsub : n - (n - i) = i := by omega
  rw [hsymm, hsub, hmpow, one_pow, mul_one]
  calc q ^ n.choose 2 *
        ((-1 : K) ^ i * qBinom q n i * (1 / q ^ (i * (n - i) + i.choose 2)) * (q ^ i) ^ m)
      = (q ^ n.choose 2 * (1 / q ^ (i * (n - i) + i.choose 2))) *
          ((-1 : K) ^ i * qBinom q n i * (q ^ i) ^ m) := by ring
    _ = q ^ (n - i).choose 2 * ((-1 : K) ^ i * qBinom q n i * (q ^ i) ^ m) := by rw [hqcancel]
    _ = qBinom q n i * q ^ (n - i).choose 2 * ((-1 : K) ^ i * (q ^ i) ^ m) := by ring

/-- **Ruiz's $q$-analogue identity.** Over any field `K` and nonzero parameter `q ≠ 0`, if
`p : Polynomial K` has degree strictly less than `n : ℕ` (including `p = 0` when `n = 0`), then
`∑ i ∈ Finset.range (n + 1), (-1 : K) ^ i * qBinom q n i *
  (1 / q ^ (i * (n - i) + i.choose 2)) * p.eval (q ^ i) = 0`. -/
theorem sum_neg_one_pow_mul_qBinom_div_pow_mul_eval_eq_zero {K : Type*} [Field K]
    {q : K} (hq : q ≠ 0) {n : ℕ} {p : Polynomial K} (hp : p.degree < (n : WithBot ℕ)) :
    ∑ i ∈ Finset.range (n + 1),
      (-1 : K) ^ i * qBinom q n i * (1 / q ^ (i * (n - i) + i.choose 2)) * p.eval (q ^ i) = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hnd : p.natDegree < n := by
      rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact WithBot.coe_lt_coe.mp hp
    have hexpand : ∀ x : K,
        p.eval x = ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * x ^ m :=
      fun x ↦ Polynomial.eval_eq_sum_range (p := p) x
    have hrew :
        (∑ i ∈ Finset.range (n + 1),
          (-1 : K) ^ i * qBinom q n i * (1 / q ^ (i * (n - i) + i.choose 2)) * p.eval (q ^ i)) =
        ∑ m ∈ Finset.range (p.natDegree + 1),
          p.coeff m * (∑ i ∈ Finset.range (n + 1),
            (-1 : K) ^ i * qBinom q n i * (1 / q ^ (i * (n - i) + i.choose 2)) * (q ^ i) ^ m) := by
      calc ∑ i ∈ Finset.range (n + 1),
              (-1 : K) ^ i * qBinom q n i * (1 / q ^ (i * (n - i) + i.choose 2)) * p.eval (q ^ i)
          = ∑ i ∈ Finset.range (n + 1),
              ∑ m ∈ Finset.range (p.natDegree + 1),
                p.coeff m *
                  ((-1 : K) ^ i * qBinom q n i *
                    (1 / q ^ (i * (n - i) + i.choose 2)) * (q ^ i) ^ m) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hexpand (q ^ i), Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            ring
        _ = ∑ m ∈ Finset.range (p.natDegree + 1),
              p.coeff m * (∑ i ∈ Finset.range (n + 1),
                (-1 : K) ^ i * qBinom q n i *
                  (1 / q ^ (i * (n - i) + i.choose 2)) * (q ^ i) ^ m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
    rw [hrew]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmn : m < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hnd
    rw [sum_neg_one_pow_qBinom_div_pow_mul_pow_eq_zero hq hmn, mul_zero]

/-- `natDegree` formulation of Ruiz's $q$-analogue identity: over any field `K` with `q ≠ 0`, if
`p.natDegree < n`, then
`∑ i ∈ Finset.range (n + 1), (-1 : K) ^ i * qBinom q n i *
  (1 / q ^ (i * (n - i) + i.choose 2)) * p.eval (q ^ i) = 0`. -/
theorem sum_neg_one_pow_mul_qBinom_div_pow_mul_eval_eq_zero_of_natDegree_lt {K : Type*} [Field K]
    {q : K} (hq : q ≠ 0) {n : ℕ} {p : Polynomial K} (hp : p.natDegree < n) :
    ∑ i ∈ Finset.range (n + 1),
      (-1 : K) ^ i * qBinom q n i * (1 / q ^ (i * (n - i) + i.choose 2)) * p.eval (q ^ i) = 0 := by
  refine sum_neg_one_pow_mul_qBinom_div_pow_mul_eval_eq_zero hq ?_
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [Polynomial.degree_eq_natDegree hp0]
    exact WithBot.coe_lt_coe.mpr hp

/-- Positive natural parameter specialization of Ruiz's $q$-analogue identity over `ℝ`: for
`1 ≤ q` and `p : Polynomial ℝ` with `p.degree < (n : WithBot ℕ)`,
`∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * ((qBinom q n i : ℕ) : ℝ) *
  (1 / (q : ℝ) ^ (i * (n - i) + i.choose 2)) * p.eval ((q : ℝ) ^ i) = 0`. -/
theorem sum_neg_one_pow_mul_qBinom_nat_div_pow_mul_eval_real_eq_zero {q n : ℕ} (hq : 1 ≤ q)
    {p : Polynomial ℝ} (hp : p.degree < (n : WithBot ℕ)) :
    ∑ i ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ i * ((qBinom q n i : ℕ) : ℝ) *
        (1 / (q : ℝ) ^ (i * (n - i) + i.choose 2)) * p.eval ((q : ℝ) ^ i) = 0 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := sum_neg_one_pow_mul_qBinom_div_pow_mul_eval_eq_zero (K := ℝ) hq0 hp
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [natCast_qBinom]

end RuizQAnalogue

/-! ### Shifted `q`-binomial alternating sum vanishing -/

section ShiftedQBinomSum

private noncomputable def shiftedQBinomPoly (K : Type*) [Field K] (q B m : ℕ) : Polynomial K :=
  ∏ t ∈ Finset.range m,
    Polynomial.C (((q : K) ^ t * ((q : K) ^ (t + 1) - 1))⁻¹) *
      (Polynomial.C ((q : K) ^ B) * Polynomial.X - Polynomial.C ((q : K) ^ t))

private lemma natDegree_shiftedQBinomPoly_le (K : Type*) [Field K] (q B m : ℕ) :
    (shiftedQBinomPoly K q B m).natDegree ≤ m := by
  induction m with
  | zero =>
    simp [shiftedQBinomPoly]
  | succ m ih =>
    rw [shiftedQBinomPoly, Finset.prod_range_succ, ← shiftedQBinomPoly]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hlin :
        (Polynomial.C (((q : K) ^ m * ((q : K) ^ (m + 1) - 1))⁻¹) *
          (Polynomial.C ((q : K) ^ B) * Polynomial.X - Polynomial.C ((q : K) ^ m))).natDegree ≤
          1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [sub_eq_add_neg, ← Polynomial.C_neg]
      exact Polynomial.natDegree_linear_le
    exact Nat.add_le_add ih hlin

private lemma eval_shiftedQBinomPoly {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q)
    (B m j : ℕ) :
    (shiftedQBinomPoly K q B m).eval ((q : K) ^ j) = ((qBinom q (B + j) m : ℕ) : K) := by
  induction m with
  | zero =>
    simp [shiftedQBinomPoly]
  | succ m ih =>
    rw [shiftedQBinomPoly, Finset.prod_range_succ, ← shiftedQBinomPoly,
      Polynomial.eval_mul, ih, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C, ← pow_add]
    have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqt : (q : K) ^ m ≠ 0 := pow_ne_zero m hq0
    have hqm1_nat : 1 < q ^ (m + 1) := one_lt_pow₀ (by omega : 1 < q) (Nat.succ_ne_zero m)
    have hqm1 : (q : K) ^ (m + 1) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hqm1_nat.ne'
    have hden : (q : K) ^ m * ((q : K) ^ (m + 1) - 1) ≠ 0 := mul_ne_zero hqt hqm1
    rw [natCast_qBinom, natCast_qBinom]
    rcases lt_or_ge (B + j) m with hlt | hge
    · rw [qBinom_eq_zero_of_lt (q : K) hlt,
        qBinom_eq_zero_of_lt (q : K) (Nat.lt_succ_of_lt hlt), zero_mul]
    · have hstep := qBinom_mul_pow_sub_one_ring (q : K) (B + j) m
      have hpow_diff : (q : K) ^ (B + j) - (q : K) ^ m =
          (q : K) ^ m * ((q : K) ^ (B + j - m) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hge]
      rw [hpow_diff]
      apply mul_right_cancel₀ hden
      calc qBinom (q : K) (B + j) m *
              ((((q : K) ^ m * ((q : K) ^ (m + 1) - 1))⁻¹) *
                ((q : K) ^ m * ((q : K) ^ (B + j - m) - 1))) *
              ((q : K) ^ m * ((q : K) ^ (m + 1) - 1))
          = qBinom (q : K) (B + j) m * ((q : K) ^ (B + j - m) - 1) * (q : K) ^ m *
              ((((q : K) ^ m * ((q : K) ^ (m + 1) - 1))⁻¹) *
                ((q : K) ^ m * ((q : K) ^ (m + 1) - 1))) := by ring
        _ = qBinom (q : K) (B + j) m * ((q : K) ^ (B + j - m) - 1) * (q : K) ^ m := by
              rw [inv_mul_cancel₀ hden, mul_one]
        _ = qBinom (q : K) (B + j) (m + 1) * ((q : K) ^ (m + 1) - 1) * (q : K) ^ m := by
              rw [← hstep]
        _ = qBinom (q : K) (B + j) (m + 1) * ((q : K) ^ m * ((q : K) ^ (m + 1) - 1)) := by ring

/-- **Shifted $q$-binomial alternating sum vanishing.** Over any characteristic-zero field `K`,
for natural numbers `q, d, B` with `2 ≤ q` and `1 ≤ d`,
`∑ j ∈ Finset.range (d + 1), (-1 : K) ^ j * ((qBinom q d j : ℕ) : K) /
  (q : K) ^ (j * (d - j) + j.choose 2) * ((qBinom q (B + j) (d - 1) : ℕ) : K) = 0`. -/
theorem sum_neg_one_pow_qBinom_div_pow_mul_qBinom_add_eq_zero {K : Type*} [Field K] [CharZero K]
    {q d B : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    ∑ j ∈ Finset.range (d + 1),
      (-1 : K) ^ j * ((qBinom q d j : ℕ) : K) / (q : K) ^ (j * (d - j) + j.choose 2) *
        ((qBinom q (B + j) (d - 1) : ℕ) : K) = 0 := by
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg : (shiftedQBinomPoly K q B (d - 1)).natDegree < d :=
    lt_of_le_of_lt (natDegree_shiftedQBinomPoly_le K q B (d - 1)) (Nat.sub_lt hd Nat.zero_lt_one)
  have hruiz :=
    sum_neg_one_pow_mul_qBinom_div_pow_mul_eval_eq_zero_of_natDegree_lt hq0 hdeg
  refine Eq.trans ?_ hruiz
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_shiftedQBinomPoly hq B (d - 1) j, natCast_qBinom, natCast_qBinom, div_eq_mul_one_div]

end ShiftedQBinomSum

/-! ### Denominator-cleared `q`-binomial absorption identities -/

section QBinomAbsorption

/-- Denominator-cleared $q$-binomial row absorption identity over `ℕ`: for `1 ≤ q`, `k ≤ i`,
`i ≤ r`, `k < r`, `r < c`, and `r + c ≤ n`,
`(if r + i ≤ c + k then qBinom q (r - k) (i - k) *
  qBinom q (n - 2 * r + k) (c + k - (r + i)) else 0) *
  qBinom q (c - 1 - i) (r - i) * (qBinom q (r - k) 1 * qBinom q (n - r) (r - k))`
equals
`qBinom q (c - r) 1 * qBinom q (c - 1 - i) (r - 1 - k) * qBinom q (r - k) (i - k) *
  (qBinom q (n - r) (c - r) * qBinom q (n - c) (r - i))`. -/
theorem qBinom_identity_row {q n r c k i : ℕ}
    (hq : 1 ≤ q) (hki : k ≤ i) (hir : i ≤ r) (hkr : k < r) (hrc : r < c) (hrcn : r + c ≤ n) :
    (if r + i ≤ c + k then
        qBinom q (r - k) (i - k) * qBinom q (n - 2 * r + k) (c + k - (r + i))
      else 0) * qBinom q (c - 1 - i) (r - i) *
        (qBinom q (r - k) 1 * qBinom q (n - r) (r - k)) =
      qBinom q (c - r) 1 * qBinom q (c - 1 - i) (r - 1 - k) * qBinom q (r - k) (i - k) *
        (qBinom q (n - r) (c - r) * qBinom q (n - c) (r - i)) := by
  simp only [← qAnalogue_qBinom_eq_qBinom]
  split_ifs with hric
  · set a₁ := c + k - (r + i)
    set b₁ := n - c - (r - i)
    set a₂ := r - i
    set b₂ := c - 1 - r
    set a₃ := r - k
    set a₄ := r - 1 - k
    set a₅ := c - r
    have h1 : QAnalogue.qBinom q (n - 2 * r + k) a₁ * QAnalogue.qFactorial q a₁ *
        QAnalogue.qFactorial q b₁ = QAnalogue.qFactorial q (n - 2 * r + k) :=
      (show n - 2 * r + k - a₁ = b₁ by omega) ▸
        QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (n := n - 2 * r + k) (k := a₁) (by omega)
    have h2 : QAnalogue.qBinom q (c - 1 - i) a₂ * QAnalogue.qFactorial q a₂ *
        QAnalogue.qFactorial q b₂ = QAnalogue.qFactorial q (c - 1 - i) :=
      (show c - 1 - i - a₂ = b₂ by omega) ▸
        QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (n := c - 1 - i) (k := a₂) (by omega)
    have h3 : QAnalogue.qBinom q (n - r) a₃ * QAnalogue.qFactorial q a₃ *
        QAnalogue.qFactorial q (n - 2 * r + k) = QAnalogue.qFactorial q (n - r) :=
      (show n - r - a₃ = n - 2 * r + k by omega) ▸
        QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (n := n - r) (k := a₃) (by omega)
    have h4 : QAnalogue.qBinom q (c - 1 - i) a₄ * QAnalogue.qFactorial q a₄ *
        QAnalogue.qFactorial q a₁ = QAnalogue.qFactorial q (c - 1 - i) :=
      (show c - 1 - i - a₄ = a₁ by omega) ▸
        QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (n := c - 1 - i) (k := a₄) (by omega)
    have h5 : QAnalogue.qBinom q (n - r) a₅ * QAnalogue.qFactorial q a₅ *
        QAnalogue.qFactorial q (n - c) = QAnalogue.qFactorial q (n - r) :=
      (show n - r - a₅ = n - c by omega) ▸
        QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (n := n - r) (k := a₅) (by omega)
    have h6 : QAnalogue.qBinom q (n - c) a₂ * QAnalogue.qFactorial q a₂ *
        QAnalogue.qFactorial q b₁ = QAnalogue.qFactorial q (n - c) :=
      (show n - c - a₂ = b₁ by omega) ▸
        QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (n := n - c) (k := a₂) (by omega)
    have hf4 : QAnalogue.qBinom q a₃ 1 * QAnalogue.qFactorial q a₄ =
        QAnalogue.qFactorial q a₃ := by
      rw [QAnalogue.qBinom_one_right, mul_comm, show a₃ = a₄ + 1 by omega,
        QAnalogue.qFactorial_succ]
    have hf5 : QAnalogue.qBinom q a₅ 1 * QAnalogue.qFactorial q b₂ =
        QAnalogue.qFactorial q a₅ := by
      rw [QAnalogue.qBinom_one_right, mul_comm, show a₅ = b₂ + 1 by omega,
        QAnalogue.qFactorial_succ]
    set P := QAnalogue.qFactorial q a₁ * QAnalogue.qFactorial q b₁ *
      QAnalogue.qFactorial q a₂ * QAnalogue.qFactorial q b₂ * QAnalogue.qFactorial q a₄
    have hP : 0 < P :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (qAnalogue_qFactorial_pos hq) (qAnalogue_qFactorial_pos hq))
        (qAnalogue_qFactorial_pos hq)) (qAnalogue_qFactorial_pos hq))
        (qAnalogue_qFactorial_pos hq)
    refine Nat.mul_right_cancel hP ?_
    calc QAnalogue.qBinom q a₃ (i - k) * QAnalogue.qBinom q (n - 2 * r + k) a₁ *
            QAnalogue.qBinom q (c - 1 - i) a₂ *
            (QAnalogue.qBinom q a₃ 1 * QAnalogue.qBinom q (n - r) a₃) * P
        = QAnalogue.qBinom q a₃ (i - k) *
            (QAnalogue.qBinom q (n - 2 * r + k) a₁ * QAnalogue.qFactorial q a₁ *
              QAnalogue.qFactorial q b₁) *
            (QAnalogue.qBinom q (c - 1 - i) a₂ * QAnalogue.qFactorial q a₂ *
              QAnalogue.qFactorial q b₂) *
            (QAnalogue.qBinom q (n - r) a₃ *
              (QAnalogue.qBinom q a₃ 1 * QAnalogue.qFactorial q a₄)) := by dsimp [P]; ring
      _ = QAnalogue.qBinom q a₃ (i - k) * QAnalogue.qFactorial q (c - 1 - i) *
            (QAnalogue.qBinom q (n - r) a₃ * QAnalogue.qFactorial q a₃ *
              QAnalogue.qFactorial q (n - 2 * r + k)) := by rw [h1, h2, hf4]; ring
      _ = QAnalogue.qBinom q a₃ (i - k) * QAnalogue.qFactorial q (c - 1 - i) *
            QAnalogue.qFactorial q (n - r) := by rw [h3]
      _ = QAnalogue.qBinom q a₃ (i - k) * QAnalogue.qFactorial q (c - 1 - i) *
            (QAnalogue.qBinom q (n - r) a₅ * QAnalogue.qFactorial q a₅ *
              QAnalogue.qFactorial q (n - c)) := by rw [← h5]
      _ = QAnalogue.qBinom q a₃ (i - k) *
            (QAnalogue.qBinom q (c - 1 - i) a₄ * QAnalogue.qFactorial q a₄ *
              QAnalogue.qFactorial q a₁) *
            (QAnalogue.qBinom q (n - c) a₂ * QAnalogue.qFactorial q a₂ *
              QAnalogue.qFactorial q b₁) *
            (QAnalogue.qBinom q (n - r) a₅ *
              (QAnalogue.qBinom q a₅ 1 * QAnalogue.qFactorial q b₂)) := by
            rw [← h4, ← h6, ← hf5]; ring
      _ = QAnalogue.qBinom q a₅ 1 * QAnalogue.qBinom q (c - 1 - i) a₄ *
            QAnalogue.qBinom q a₃ (i - k) *
            (QAnalogue.qBinom q (n - r) a₅ * QAnalogue.qBinom q (n - c) a₂) * P := by
            dsimp [P]; ring
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega : c - 1 - i < r - 1 - k)]
    simp

/-- Denominator-cleared $q$-binomial column absorption identity over `ℕ`: for `1 ≤ q`, `i ≤ r`,
`k < c`, and `r < c`,
`qBinom q k i * qBinom q (c - k) (r - i) * qBinom q (c - 1 - i) (r - i) *
  (qBinom q (c - k) 1 * qBinom q c k)`
equals
`qBinom q (c - r) 1 * qBinom q (c - 1 - i) (c - 1 - k) * qBinom q (c - k) (r - i) *
  (qBinom q c r * qBinom q r i)`. -/
theorem qBinom_identity_col {q r c k i : ℕ}
    (hq : 1 ≤ q) (hir : i ≤ r) (hkc : k < c) (hrc : r < c) :
    qBinom q k i * qBinom q (c - k) (r - i) * qBinom q (c - 1 - i) (r - i) *
        (qBinom q (c - k) 1 * qBinom q c k) =
      qBinom q (c - r) 1 * qBinom q (c - 1 - i) (c - 1 - k) * qBinom q (c - k) (r - i) *
        (qBinom q c r * qBinom q r i) := by
  simp only [← qAnalogue_qBinom_eq_qBinom]
  by_cases hik : i ≤ k
  · set a₁ := r - i
    set b₁ := c - 1 - r
    set a₂ := c - k
    set a₃ := c - 1 - k
    set a₄ := c - r
    have h1 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hik
    have h2 : QAnalogue.qBinom q (c - 1 - i) a₁ * QAnalogue.qFactorial q a₁ *
        QAnalogue.qFactorial q b₁ = QAnalogue.qFactorial q (c - 1 - i) :=
      (show c - 1 - i - a₁ = b₁ by omega) ▸
        QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (n := c - 1 - i) (k := a₁) (by omega)
    have h3 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (Nat.le_of_lt hkc)
    have h4 : QAnalogue.qBinom q (c - 1 - i) a₃ * QAnalogue.qFactorial q a₃ *
        QAnalogue.qFactorial q (k - i) = QAnalogue.qFactorial q (c - 1 - i) :=
      (show c - 1 - i - a₃ = k - i by omega) ▸
        QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (n := c - 1 - i) (k := a₃) (by omega)
    have h5 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (Nat.le_of_lt hrc)
    have h6 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hir
    have hf3 : QAnalogue.qBinom q a₂ 1 * QAnalogue.qFactorial q a₃ =
        QAnalogue.qFactorial q a₂ := by
      rw [QAnalogue.qBinom_one_right, mul_comm, show a₂ = a₃ + 1 by omega,
        QAnalogue.qFactorial_succ]
    have hf4 : QAnalogue.qBinom q a₄ 1 * QAnalogue.qFactorial q b₁ =
        QAnalogue.qFactorial q a₄ := by
      rw [QAnalogue.qBinom_one_right, mul_comm, show a₄ = b₁ + 1 by omega,
        QAnalogue.qFactorial_succ]
    set Q := QAnalogue.qFactorial q i * QAnalogue.qFactorial q (k - i) *
      QAnalogue.qFactorial q a₁ * QAnalogue.qFactorial q b₁ * QAnalogue.qFactorial q a₃
    have hQ : 0 < Q :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (qAnalogue_qFactorial_pos hq) (qAnalogue_qFactorial_pos hq))
        (qAnalogue_qFactorial_pos hq)) (qAnalogue_qFactorial_pos hq))
        (qAnalogue_qFactorial_pos hq)
    refine Nat.mul_right_cancel hQ ?_
    calc QAnalogue.qBinom q k i * QAnalogue.qBinom q a₂ a₁ *
            QAnalogue.qBinom q (c - 1 - i) a₁ *
            (QAnalogue.qBinom q a₂ 1 * QAnalogue.qBinom q c k) * Q
        = QAnalogue.qBinom q a₂ a₁ *
            (QAnalogue.qBinom q k i * QAnalogue.qFactorial q i *
              QAnalogue.qFactorial q (k - i)) *
            (QAnalogue.qBinom q (c - 1 - i) a₁ * QAnalogue.qFactorial q a₁ *
              QAnalogue.qFactorial q b₁) *
            (QAnalogue.qBinom q c k *
              (QAnalogue.qBinom q a₂ 1 * QAnalogue.qFactorial q a₃)) := by dsimp [Q]; ring
      _ = QAnalogue.qBinom q a₂ a₁ * QAnalogue.qFactorial q (c - 1 - i) *
            (QAnalogue.qBinom q c k * QAnalogue.qFactorial q k *
              QAnalogue.qFactorial q a₂) := by rw [h1, h2, hf3]; ring
      _ = QAnalogue.qBinom q a₂ a₁ * QAnalogue.qFactorial q (c - 1 - i) *
            QAnalogue.qFactorial q c := by rw [h3]
      _ = QAnalogue.qBinom q a₂ a₁ * QAnalogue.qFactorial q (c - 1 - i) *
            (QAnalogue.qBinom q c r * QAnalogue.qFactorial q r *
              QAnalogue.qFactorial q a₄) := by rw [← h5]
      _ = QAnalogue.qBinom q a₂ a₁ *
            (QAnalogue.qBinom q (c - 1 - i) a₃ * QAnalogue.qFactorial q a₃ *
              QAnalogue.qFactorial q (k - i)) *
            (QAnalogue.qBinom q r i * QAnalogue.qFactorial q i *
              QAnalogue.qFactorial q a₁) *
            (QAnalogue.qBinom q c r *
              (QAnalogue.qBinom q a₄ 1 * QAnalogue.qFactorial q b₁)) := by
            rw [← h4, ← h6, ← hf4]; ring
      _ = QAnalogue.qBinom q a₄ 1 * QAnalogue.qBinom q (c - 1 - i) a₃ *
            QAnalogue.qBinom q a₂ a₁ *
            (QAnalogue.qBinom q c r * QAnalogue.qBinom q r i) * Q := by
            dsimp [Q]; ring
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega : k < i),
      QAnalogue.qBinom_eq_zero_of_lt q (by omega : c - 1 - i < c - 1 - k)]
    simp

end QBinomAbsorption

end Papers.arxiv_2305_12929
