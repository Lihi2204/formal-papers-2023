module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar,
   "Irreducibility via location of zeros", arXiv:2309.08502, https://arxiv.org/abs/2309.08502.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.IsPrimePow
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_08502.MainTheorems

/-!
# Parametric Families of Irreducible Integer Polynomials via Location of Zeros

This module formalizes under standard Lean axioms the six parametric polynomial families
$F_1, F_2, F_3, F_4, F_5, F_6 \in \mathbb{Z}[X]$ from Section 3 of Jitender Singh and Sanjeev
Kumar, *Irreducibility via location of zeros* (`arXiv:2309.08502v1`), proving unconditional
irreducibility for $F_3, F_4, F_5, F_6$ and providing concrete discrepancy witnesses together
with sharp repaired root-enclosure and irreducibility theorems for $F_1$ and $F_2$.

## Main declarations

* `Papers.«arxiv-2309.08502».example3Poly`, `Papers.«arxiv-2309.08502».irreducible_example3Poly`:
  the trinomial $-p^2 + X \pm p^{k - m} d X^m$ and its irreducibility at $\alpha = p$, $n = p^2$.
* `Papers.«arxiv-2309.08502».example4Poly`, `Papers.«arxiv-2309.08502».coeff_example4Poly_of_lt`,
  `Papers.«arxiv-2309.08502».irreducible_example4Poly`: the shifted geometric-sum family
  $\sum_{j=1}^{m-1} (X - p)^j \pm p^{2k - 2} d X^m$, its binomial expansion, and irreducibility.
* `Papers.«arxiv-2309.08502».example5Poly`, `Papers.«arxiv-2309.08502».irreducible_example5Poly`:
  the quadrinomial $(p^m - p) + X \pm p^{1 + 2m + j} d X^j - X^m$ and its irreducibility via
  unscaled annular zero separation on $\alpha = 1 / p$, $\beta = p^2$, $n = p$.
* `Papers.«arxiv-2309.08502».example6Poly`, `Papers.«arxiv-2309.08502».irreducible_example6Poly`:
  the quadrinomial $(p^m - p) + X \pm p^k d X^j - X^m$ ($k \ge 3m - 2j$) and its irreducibility
  via scaled annular zero separation on $\alpha = 1$, $\beta = p + d$, $n = p$.
* `Papers.«arxiv-2309.08502».example1Poly`, `Papers.«arxiv-2309.08502».perron_dom_example1Poly`,
  `Papers.«arxiv-2309.08502».example1Poly_discrepancy_not_coprime`,
  `Papers.«arxiv-2309.08502».example1Poly_discrepancy_not_pow_dvd_hasseDeriv`,
  `Papers.«arxiv-2309.08502».irreducible_example1Poly_of_ell_eq_one`: the family $F_1$, Perron
  dominance, $\ell \ge 2$ discrepancy witnesses, and $\ell = 1$ irreducibility.
* `Papers.«arxiv-2309.08502».example2Poly`,
  `Papers.«arxiv-2309.08502».example2Poly_discrepancy_witness`,
  `Papers.«arxiv-2309.08502».annulus_dom_example2Poly_of_two_mul_j_le`,
  `Papers.«arxiv-2309.08502».norm_lt_or_lt_norm_example2Poly_of_two_mul_j_le`,
  `Papers.«arxiv-2309.08502».example2RepairedPoly`,
  `Papers.«arxiv-2309.08502».irreducible_example2RepairedPoly`: the family $F_2$, its discrepancy
  witness, repaired zero-separation theorem, and repaired irreducible $\ell = 1$ family.

## Source correspondence

* `JSSK2023v4.tex` (`arXiv:2309.08502v1`), Section 3, Example 1 (lines 288–300): `example1Poly`,
  `perron_dom_example1Poly`, `example1Poly_discrepancy_not_coprime`,
  `example1Poly_discrepancy_not_pow_dvd_hasseDeriv`, `irreducible_example1Poly_of_ell_eq_one`.
* `JSSK2023v4.tex` (`arXiv:2309.08502v1`), Section 3, Example 2 (lines 301–314): `example2Poly`,
  `example2Poly_discrepancy_witness`, `annulus_dom_example2Poly_of_two_mul_j_le`,
  `norm_lt_or_lt_norm_example2Poly_of_two_mul_j_le`, `example2RepairedPoly`,
  `irreducible_example2RepairedPoly`.
* `JSSK2023v4.tex` (`arXiv:2309.08502v1`), Section 3, Example 3 (lines 315–330): `example3Poly`,
  `irreducible_example3Poly`.
* `JSSK2023v4.tex` (`arXiv:2309.08502v1`), Section 3, Example 4 (lines 331–341): `example4Poly`,
  `coeff_example4Poly_of_lt`, `irreducible_example4Poly`.
* `JSSK2023v4.tex` (`arXiv:2309.08502v1`), Section 3, Example 5 (lines 342–353): `example5Poly`,
  `irreducible_example5Poly`.
* `JSSK2023v4.tex` (`arXiv:2309.08502v1`), Section 3, Example 6 (lines 354–365): `example6Poly`,
  `irreducible_example6Poly`.
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

/-! ### Private algebraic and analytic helpers -/

private lemma isPrimitive_of_coeff_isUnit {f : ℤ[X]} (i : ℕ) (hu : IsUnit (f.coeff i)) :
    f.IsPrimitive := by
  rintro r ⟨q, hq⟩
  refine isUnit_of_dvd_unit ⟨q.coeff i, ?_⟩ hu
  simpa [Polynomial.coeff_C_mul] using congr_arg (fun P : ℤ[X] ↦ P.coeff i) hq

private lemma natDegree_eq_of_coeff_ne_zero_of_forall_gt {f : ℤ[X]} {m : ℕ}
    (hm : f.coeff m ≠ 0) (hgt : ∀ i, m < i → f.coeff i = 0) : f.natDegree = m :=
  le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt)
    (Polynomial.le_natDegree_of_ne_zero hm)

private lemma abs_eps_eq_one {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : |(ε : ℝ)| = 1 := by
  rcases hε with rfl | rfl <;> norm_num

private lemma eps_ne_zero {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ε ≠ 0 := by
  rcases hε with rfl | rfl <;> decide

private lemma eps_mul_pow_mul_ne_zero {p d : ℕ} {ε : ℤ} (hp : p.Prime) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) (e : ℕ) : ε * (p : ℤ) ^ e * (d : ℤ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (eps_ne_zero hε) (pow_ne_zero e (by exact_mod_cast hp.ne_zero)))
    (by exact_mod_cast (by omega : d ≠ 0))

private lemma abs_cast_eps_mul_pow_mul {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (p e d : ℕ) :
    |((ε * (p : ℤ) ^ e * (d : ℤ) : ℤ) : ℝ)| = (p : ℝ) ^ e * (d : ℝ) := by
  push_cast
  rw [abs_mul, abs_mul, abs_eps_eq_one hε, one_mul,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _), abs_of_nonneg (Nat.cast_nonneg d)]

private lemma pow_le_pow_mul_real {p a b d : ℕ} (hp : p.Prime) (hab : a ≤ b) (hd1 : 1 ≤ d) :
    (p : ℝ) ^ a ≤ (p : ℝ) ^ b * (d : ℝ) := by
  have hnat : p ^ a ≤ p ^ b * d :=
    (Nat.pow_le_pow_right hp.pos hab).trans (by simpa using Nat.mul_le_mul_left (p ^ b) hd1)
  exact_mod_cast hnat

private lemma natAbs_eps_mul_natCast {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (a : ℕ) :
    (ε * (a : ℤ)).natAbs = a := by
  rcases hε with rfl | rfl <;> simp

private lemma not_prime_dvd_of_dvd_one {p : ℕ} (hp : p.Prime) (h1 : (p : ℤ) ∣ 1) : False := by
  have hp_le : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h1
  have hp2 := hp.two_le
  omega

private lemma coprime_pow_natAbs_of_dvd_sub_one {p : ℕ} (hp : p.Prime) (k : ℕ) {z : ℤ}
    (hz : (p : ℤ) ∣ z - 1) : (p ^ k).Coprime z.natAbs := by
  refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).pow_left k
  have hsub := dvd_sub (Int.ofNat_dvd_left.mpr hdvd) hz
  rw [sub_sub_cancel] at hsub
  exact not_prime_dvd_of_dvd_one hp hsub

private lemma sum_pow_range_lt {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, p ^ i < p ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := sum_pow_range_lt hp n
    calc
      ∑ i ∈ Finset.range n, p ^ i + p ^ n < p ^ n + p ^ n := by omega
      _ = 2 * p ^ n := (two_mul _).symm
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hp

private lemma sum_pow_injOn_lt {p B : ℕ} (hp : 2 ≤ p) {s : Finset ℕ} {e : ℕ → ℕ}
    (hinj : Set.InjOn e s) (hB : ∀ i ∈ s, e i < B) : ∑ i ∈ s, p ^ e i < p ^ B := by
  have hle : ∑ i ∈ s, p ^ e i ≤ ∑ r ∈ Finset.range B, p ^ r := by
    rw [← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
    rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (hB i hi)
  exact hle.trans_lt (sum_pow_range_lt hp B)

private lemma nat_lt_pow_self {p : ℕ} (hp : 2 ≤ p) : ∀ n : ℕ, n < p ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_lt_pow_self hp n
    have hp1 : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
    rw [pow_succ']
    calc
      n + 1 < p ^ n + p ^ n := by omega
      _ = 2 * p ^ n := (two_mul _).symm
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hp

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℤ[X]) (i : ℕ) :
    (∑ x ∈ s, g x).coeff i = ∑ x ∈ s, (g x).coeff i :=
  map_sum (Polynomial.lcoeff ℤ i) g s

private lemma eval_finset_sum_int {ι : Type*} (s : Finset ι) (g : ι → ℤ[X]) (x : ℤ) :
    (∑ j ∈ s, g j).eval x = ∑ j ∈ s, (g j).eval x :=
  map_sum (Polynomial.evalRingHom x) g s

/-! ### Trinomial family `-p^2 + X ± p^(k - m) d X^m` -/

/-- The integer trinomial family `-p^2 + X + ε p^(k - m) d X^m` in `ℤ[X]`, where `ε = ±1` encodes
the sign of the leading monomial. -/
@[nolint defsWithUnderscore]
noncomputable def example3Poly (p m k d : ℕ) (ε : ℤ) : ℤ[X] :=
  -C ((p : ℤ) ^ 2) + X + C (ε * (p : ℤ) ^ (k - m) * (d : ℤ)) * X ^ m

/-- Unfolding identity for `example3Poly`. -/
theorem example3Poly_def (p m k d : ℕ) (ε : ℤ) :
    example3Poly p m k d ε =
      -C ((p : ℤ) ^ 2) + X + C (ε * (p : ℤ) ^ (k - m) * (d : ℤ)) * X ^ m := by rfl

/-- Pointwise evaluation formula for `example3Poly` at any integer argument `x`. -/
@[simp, grind =]
theorem eval_example3Poly (p m k d : ℕ) (ε x : ℤ) :
    (example3Poly p m k d ε).eval x =
      -(p : ℤ) ^ 2 + x + ε * (p : ℤ) ^ (k - m) * (d : ℤ) * x ^ m := by simp [example3Poly]

private lemma coeff_example3Poly_of_two_le {p m k d : ℕ} (hm : 2 ≤ m) (ε : ℤ) (i : ℕ) :
    (example3Poly p m k d ε).coeff i =
      if i = 0 then -(p : ℤ) ^ 2
      else if i = 1 then 1
      else if i = m then ε * (p : ℤ) ^ (k - m) * (d : ℤ)
      else 0 := by
  simp only [example3Poly, coeff_add, coeff_neg, coeff_C, coeff_X, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]; split_ifs <;> omega

/-- For every prime `p`, integers `m ≥ 2`, `k ≥ m + 2`, `1 ≤ d ≤ p * (p - 1)`, and sign
`ε ∈ {1, -1}`, the trinomial `example3Poly p m k d ε` is irreducible in `ℤ[X]`. -/
theorem irreducible_example3Poly {p m k d : ℕ} {ε : ℤ} (hp : p.Prime) (hm : 2 ≤ m)
    (hk : m + 2 ≤ k) (hd1 : 1 ≤ d) (hdp : d ≤ p * (p - 1)) (hε : ε = 1 ∨ ε = -1) :
    Irreducible (example3Poly p m k d ε) := by
  set f := example3Poly p m k d ε
  have hp2 : 2 ≤ p := hp.two_le
  have hcm : f.coeff m = ε * (p : ℤ) ^ (k - m) * (d : ℤ) := by
    simp [f, coeff_example3Poly_of_two_le hm, show m ≠ 0 by omega, show m ≠ 1 by omega]
  have hdeg : f.natDegree = m := by
    refine natDegree_eq_of_coeff_ne_zero_of_forall_gt
      (hcm ▸ eps_mul_pow_mul_ne_zero hp hd1 hε _) fun i hi ↦ ?_
    simp [f, coeff_example3Poly_of_two_le hm, show i ≠ 0 by omega, show i ≠ 1 by omega, hi.ne']
  have hf_prim : f.IsPrimitive := by
    refine isPrimitive_of_coeff_isUnit 1 ?_
    have hc1 : f.coeff 1 = 1 := by simp [f, coeff_example3Poly_of_two_le hm]
    exact hc1 ▸ isUnit_one
  have heval : f.eval ((p ^ 2 : ℕ) : ℤ) = ε * ((p ^ (k + m) * d : ℕ) : ℤ) := by
    rw [eval_example3Poly]; push_cast
    have hpow : (p : ℤ) ^ (k - m) * ((p : ℤ) ^ 2) ^ m = (p : ℤ) ^ (k + m) := by
      rw [← pow_mul, ← pow_add, show k - m + 2 * m = k + m by omega]
    linear_combination ε * (d : ℤ) * hpow
  have hnatAbs : (f.eval ((p ^ 2 : ℕ) : ℤ)).natAbs = p ^ (k + m) * d := by
    rw [heval, natAbs_eps_mul_natCast hε]
  have hderiv_dvd : (p : ℤ) ∣ f.derivative.eval ((p ^ 2 : ℕ) : ℤ) - 1 := by
    have hder : f.derivative =
        1 + C (ε * (p : ℤ) ^ (k - m) * (d : ℤ)) * (C (m : ℤ) * X ^ (m - 1)) := by
      simp only [f, example3Poly, derivative_add, derivative_neg, derivative_C, derivative_X,
        derivative_C_mul, derivative_X_pow, C_eq_natCast]; ring
    rw [hder]
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) ε) _) _
  have hn_bound : p + d ≤ p ^ 2 := by
    calc
      p + d ≤ p + p * (p - 1) := Nat.add_le_add_left hdp p
      _ = p * (1 + (p - 1)) := by rw [mul_add, mul_one]
      _ = p ^ 2 := by rw [show 1 + (p - 1) = p by omega, sq]
  refine irreducible_of_perron_prime_or_primePow hf_prim (α := (p : ℝ))
    (by exact_mod_cast hp.pos) ?_ (n := p ^ 2) hd1 (by exact_mod_cast hn_bound)
    (hnatAbs ▸ dvd_mul_left d _) ?_
  · rw [hdeg]
    have hsplit : Finset.range m = insert 0 (insert 1 (Finset.Ico 2 m)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hsum : ∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| * (p : ℝ) ^ i = (p : ℝ) ^ 2 + (p : ℝ) := by
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hzero : ∑ i ∈ Finset.Ico 2 m, |(f.coeff i : ℝ)| * (p : ℝ) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          simp [f, coeff_example3Poly_of_two_le hm, show i ≠ 0 by omega, show i ≠ 1 by omega,
            show i ≠ m by omega]
      have hc0 : f.coeff 0 = -(p : ℤ) ^ 2 := by simp [f, coeff_example3Poly_of_two_le hm]
      have hc1 : f.coeff 1 = 1 := by simp [f, coeff_example3Poly_of_two_le hm]
      rw [hzero, hc0, hc1]; push_cast
      rw [abs_neg, abs_of_nonneg (sq_nonneg (p : ℝ)), abs_one]; ring
    rw [hsum, hcm, abs_cast_eps_mul_pow_mul hε, mul_right_comm, ← pow_add,
      show k - m + m = k by omega]
    have hp3 : p ^ 2 + p < p ^ 3 := by
      calc
        p ^ 2 + p < 2 * p ^ 2 := by nlinarith
        _ ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hp2
        _ = p ^ 3 := (pow_succ' p 2).symm
    have hnat_lt : p ^ 2 + p < p ^ k * d :=
      hp3.trans_le ((Nat.pow_le_pow_right hp.pos (by omega : 3 ≤ k)).trans
        (by simpa using Nat.mul_le_mul_left (p ^ k) hd1))
    exact_mod_cast hnat_lt
  · right; rw [hnatAbs, Nat.mul_div_cancel _ (by omega)]
    exact ⟨hp.isPrimePow.pow (by omega), coprime_pow_natAbs_of_dvd_sub_one hp (k + m) hderiv_dvd⟩

/-! ### Shifted geometric-sum family `∑_{j=1}^{m-1} (X - p)^j ± p^(2k - 2) d X^m` -/

/-- The shifted geometric-sum polynomial family
`∑_{j=1}^{m-1} (X - p)^j + ε p^(2k - 2) d X^m` in `ℤ[X]`. -/
@[nolint defsWithUnderscore]
noncomputable def example4Poly (p m k d : ℕ) (ε : ℤ) : ℤ[X] :=
  (∑ j ∈ Finset.Ico 1 m, (X - C (p : ℤ)) ^ j) + C (ε * (p : ℤ) ^ (2 * k - 2) * (d : ℤ)) * X ^ m

/-- Unfolding identity for `example4Poly`. -/
theorem example4Poly_def (p m k d : ℕ) (ε : ℤ) :
    example4Poly p m k d ε =
      (∑ j ∈ Finset.Ico 1 m, (X - C (p : ℤ)) ^ j) +
        C (ε * (p : ℤ) ^ (2 * k - 2) * (d : ℤ)) * X ^ m := by rfl

/-- Pointwise evaluation formula for `example4Poly` at any integer argument `x`. -/
@[simp, grind =]
theorem eval_example4Poly (p m k d : ℕ) (ε x : ℤ) :
    (example4Poly p m k d ε).eval x =
      (∑ j ∈ Finset.Ico 1 m, (x - (p : ℤ)) ^ j) +
        ε * (p : ℤ) ^ (2 * k - 2) * (d : ℤ) * x ^ m := by simp [example4Poly, eval_finset_sum_int]

private lemma coeff_X_sub_C_pow (a : ℤ) (j i : ℕ) :
    ((X - C a) ^ j).coeff i = (j.choose i : ℤ) * (-a) ^ (j - i) := by
  have hexp : (X - C a) ^ j =
      ∑ r ∈ Finset.range (j + 1), C ((-a) ^ (j - r) * (j.choose r : ℤ)) * X ^ r := by
    rw [sub_eq_add_neg, ← C_neg, add_pow]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ r)]
  rw [hexp, coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hij : i ≤ j
  · rw [Finset.sum_ite_eq _ _]
    simp only [Finset.mem_range, Nat.lt_succ_of_le hij, ↓reduceIte]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun r hr ↦ by rw [Finset.mem_range] at hr; split_ifs <;> omega

/-- Explicit binomial expansion for the lower-degree coefficients of `example4Poly`: for every
`i < m`, the `i`-th coefficient equals `∑_{j = max 1 i}^{m - 1} j.choose i * (-p)^(j - i)`. -/
theorem coeff_example4Poly_of_lt {p m k d i : ℕ} (hi : i < m) (ε : ℤ) :
    (example4Poly p m k d ε).coeff i =
      ∑ j ∈ Finset.Ico (max 1 i) m, (j.choose i : ℤ) * (-(p : ℤ)) ^ (j - i) := by
  rw [example4Poly_def, coeff_add, coeff_C_mul, coeff_X_pow]
  simp only [hi.ne, ↓reduceIte, mul_zero, add_zero]
  rw [coeff_finset_sum]; simp_rw [coeff_X_sub_C_pow]; symm
  refine Finset.sum_subset (fun j hj ↦ ?_) fun j hj hnot ↦ ?_
  · rw [Finset.mem_Ico] at hj ⊢; omega
  · rw [Finset.mem_Ico] at hj hnot; simp [Nat.choose_eq_zero_of_lt (by omega : j < i)]

/-- Specialization of `coeff_example4Poly_of_lt` to positive indices `1 ≤ i < m`, matching the
indexing `∑_{j = i}^{m - 1} j.choose i * (-p)^(j - i)`. -/
theorem coeff_example4Poly_of_pos_of_lt {p m k d i : ℕ} (hi1 : 1 ≤ i) (hi : i < m) (ε : ℤ) :
    (example4Poly p m k d ε).coeff i =
      ∑ j ∈ Finset.Ico i m, (j.choose i : ℤ) * (-(p : ℤ)) ^ (j - i) := by
  rw [coeff_example4Poly_of_lt hi, Nat.max_eq_right hi1]

private lemma sum_one_add_pow_Ico_le {p : ℕ} (hp : 2 ≤ p) :
    ∀ {m : ℕ}, 2 ≤ m →
      ∑ j ∈ Finset.Ico 1 m, (1 + (p : ℝ)) ^ j ≤ (p : ℝ) ^ (2 * m - 2) - 1 := by
  intro m hm
  have hbase : 1 + (p : ℝ) ≤ (p : ℝ) ^ 2 - 1 := by
    nlinarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp]
  induction m, hm using Nat.le_induction with
  | base =>
    have hIco : Finset.Ico 1 2 = {1} := by decide
    simpa [hIco] using hbase
  | succ m hm ih =>
    have hshift : ∑ j ∈ Finset.Ico 1 (m + 1), (1 + (p : ℝ)) ^ j =
        (1 + (p : ℝ)) * (1 + ∑ j ∈ Finset.Ico 1 m, (1 + (p : ℝ)) ^ j) := by
      have hsplit : Finset.Ico 1 (m + 1) = insert 1 (Finset.Ico 2 (m + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), pow_one]
      have hbij : ∑ j ∈ Finset.Ico 2 (m + 1), (1 + (p : ℝ)) ^ j =
          ∑ t ∈ Finset.Ico 1 m, (1 + (p : ℝ)) * (1 + (p : ℝ)) ^ t := by
        refine Finset.sum_nbij (· - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
          (fun t ht ↦ ?_) fun j hj ↦ ?_
        · rw [Finset.mem_Ico] at hj ⊢; omega
        · simp only [Finset.coe_Ico, Set.mem_Ico] at hj₁ hj₂; dsimp only at heq; omega
        · simp only [Finset.coe_Ico, Set.mem_Ico, Set.mem_image] at ht ⊢
          exact ⟨t + 1, ⟨by omega, by omega⟩, by omega⟩
        · rw [Finset.mem_Ico] at hj; rw [← pow_succ', show j - 1 + 1 = j by omega]
      rw [hbij, ← Finset.mul_sum, mul_add, mul_one]
    have h1_pos : 0 ≤ 1 + ∑ j ∈ Finset.Ico 1 m, (1 + (p : ℝ)) ^ j :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hpow_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (2 * m - 2) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    rw [hshift]
    calc
      (1 + (p : ℝ)) * (1 + ∑ j ∈ Finset.Ico 1 m, (1 + (p : ℝ)) ^ j)
          ≤ ((p : ℝ) ^ 2 - 1) * (p : ℝ) ^ (2 * m - 2) :=
            mul_le_mul hbase (by linarith) h1_pos (by linarith)
      _ = (p : ℝ) ^ 2 * (p : ℝ) ^ (2 * m - 2) - (p : ℝ) ^ (2 * m - 2) := by ring
      _ = (p : ℝ) ^ (2 * (m + 1) - 2) - (p : ℝ) ^ (2 * m - 2) := by
            rw [← pow_add, show 2 + (2 * m - 2) = 2 * (m + 1) - 2 by omega]
      _ ≤ (p : ℝ) ^ (2 * (m + 1) - 2) - 1 := by linarith

/-- For every prime `p`, integers `2 ≤ m ≤ k`, `1 ≤ d` with `1 + d ≤ p`, and sign `ε ∈ {1, -1}`,
the polynomial `example4Poly p m k d ε` is irreducible in `ℤ[X]`. -/
theorem irreducible_example4Poly {p m k d : ℕ} {ε : ℤ} (hp : p.Prime) (hm : 2 ≤ m)
    (hk : m ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p) (hε : ε = 1 ∨ ε = -1) :
    Irreducible (example4Poly p m k d ε) := by
  set f := example4Poly p m k d ε
  have hcoeff_ge : ∀ i, m ≤ i →
      (∑ j ∈ Finset.Ico 1 m, (X - C (p : ℤ)) ^ j).coeff i = 0 := fun i hi ↦ by
    rw [coeff_finset_sum]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      rw [coeff_X_sub_C_pow, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have hcm : f.coeff m = ε * (p : ℤ) ^ (2 * k - 2) * (d : ℤ) := by
    rw [show f = example4Poly p m k d ε from rfl, example4Poly_def, coeff_add, hcoeff_ge m le_rfl,
      zero_add, coeff_C_mul, coeff_X_pow]; simp
  have hdeg : f.natDegree = m := by
    refine natDegree_eq_of_coeff_ne_zero_of_forall_gt
      (hcm ▸ eps_mul_pow_mul_ne_zero hp hd1 hε _) fun i hi ↦ ?_
    rw [show f = example4Poly p m k d ε from rfl, example4Poly_def, coeff_add, hcoeff_ge i hi.le,
      zero_add, coeff_C_mul, coeff_X_pow]; simp [hi.ne']
  have hf_prim : f.IsPrimitive := by
    refine isPrimitive_of_coeff_isUnit (m - 1) ?_
    have hIco : Finset.Ico (m - 1) m = {m - 1} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    have hcm1 : f.coeff (m - 1) = 1 := by
      rw [coeff_example4Poly_of_pos_of_lt (by omega) (by omega), hIco, Finset.sum_singleton,
        Nat.choose_self, Nat.sub_self, pow_zero]; norm_num
    exact hcm1 ▸ isUnit_one
  have heval : f.eval (p : ℤ) = ε * ((p ^ (2 * k - 2 + m) * d : ℕ) : ℤ) := by
    rw [eval_example4Poly, sub_self]
    have hsum0 : ∑ j ∈ Finset.Ico 1 m, (0 : ℤ) ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ zero_pow (by rw [Finset.mem_Ico] at hj; omega)
    rw [hsum0, zero_add]; push_cast; rw [mul_right_comm _ (d : ℤ), mul_assoc ε, ← pow_add]; ring
  have hnatAbs : (f.eval (p : ℤ)).natAbs = p ^ (2 * k - 2 + m) * d := by
    rw [heval, natAbs_eps_mul_natCast hε]
  have hderiv_dvd : (p : ℤ) ∣ f.derivative.eval (p : ℤ) - 1 := by
    have hsplit_Ico : Finset.Ico 1 m = insert 1 (Finset.Ico 2 m) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsum_der : ((∑ j ∈ Finset.Ico 1 m, (X - C (p : ℤ)) ^ j).derivative).eval (p : ℤ) = 1 := by
      rw [hsplit_Ico, Finset.sum_insert (by simp), derivative_add, pow_one, derivative_sub,
        derivative_X, derivative_C, sub_zero, derivative_sum, eval_add, eval_one,
        eval_finset_sum_int]
      have htail : ∑ j ∈ Finset.Ico 2 m, (((X - C (p : ℤ)) ^ j).derivative).eval (p : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_Ico] at hj; simp [derivative_pow, zero_pow (by omega : j - 1 ≠ 0)]
      rw [htail, add_zero]
    have hder_eval : f.derivative.eval (p : ℤ) - 1 =
        ε * (p : ℤ) ^ (2 * k - 2) * (d : ℤ) * ((m : ℤ) * (p : ℤ) ^ (m - 1)) := by
      rw [show f = example4Poly p m k d ε from rfl, example4Poly_def, derivative_add, eval_add,
        hsum_der, derivative_C_mul, derivative_X_pow]; simp [add_sub_cancel_left]
    rw [hder_eval]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) ε) _) _
  refine irreducible_of_perron_prime_or_primePow hf_prim (α := 1) zero_lt_one ?_
    (n := p) hd1 (by exact_mod_cast hpd) (hnatAbs ▸ dvd_mul_left d _) ?_
  · rw [hdeg]
    have hlhs_le : ∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i ≤
        ∑ j ∈ Finset.Ico 1 m, (1 + (p : ℝ)) ^ j := by
      calc
        ∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| * (1 : ℝ) ^ i
            = ∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| := by simp
        _ ≤ ∑ i ∈ Finset.range m,
            ∑ j ∈ Finset.Ico 1 m, (j.choose i : ℝ) * (p : ℝ) ^ (j - i) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              have hci : f.coeff i =
                  ∑ j ∈ Finset.Ico 1 m, (j.choose i : ℤ) * (-(p : ℤ)) ^ (j - i) := by
                rw [show f = example4Poly p m k d ε from rfl, example4Poly_def, coeff_add,
                  coeff_C_mul, coeff_X_pow]
                simp only [hi.ne, ↓reduceIte, mul_zero, add_zero]
                rw [coeff_finset_sum]; simp_rw [coeff_X_sub_C_pow]
              rw [hci, Int.cast_sum]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              push_cast; rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
                abs_of_nonneg (Nat.cast_nonneg p)]
        _ = ∑ j ∈ Finset.Ico 1 m,
            ∑ i ∈ Finset.range m, (j.choose i : ℝ) * (p : ℝ) ^ (j - i) := Finset.sum_comm
        _ = ∑ j ∈ Finset.Ico 1 m, (1 + (p : ℝ)) ^ j := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Finset.mem_Ico] at hj
              have hsub : ∑ i ∈ Finset.range m, (j.choose i : ℝ) * (p : ℝ) ^ (j - i) =
                  ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (p : ℝ) ^ (j - i) := by
                symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot ↦ ?_
                rw [Finset.mem_range] at hnot; simp [Nat.choose_eq_zero_of_lt (by omega : j < i)]
              rw [hsub, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcm, one_pow, mul_one, abs_cast_eps_mul_pow_mul hε]
    have hpow_mono := pow_le_pow_mul_real hp (by omega : 2 * m - 2 ≤ 2 * k - 2) hd1
    have hind := sum_one_add_pow_Ico_le hp.two_le hm
    linarith
  · right; rw [hnatAbs, Nat.mul_div_cancel _ (by omega)]
    exact ⟨hp.isPrimePow.pow (by omega),
      coprime_pow_natAbs_of_dvd_sub_one hp (2 * k - 2 + m) hderiv_dvd⟩

/-! ### Shared structure for the quadrinomials `(p^m - p) + X ± p^K d X^j - X^m` -/

private noncomputable def quadrinomialAux (p j m K d : ℕ) (ε : ℤ) : ℤ[X] :=
  C ((p : ℤ) ^ m - (p : ℤ)) + X + C (ε * (p : ℤ) ^ K * (d : ℤ)) * X ^ j - X ^ m

private lemma coeff_quadrinomialAux {p j m K d : ℕ} (hj2 : 2 ≤ j) (hjm : j < m) (ε : ℤ) (i : ℕ) :
    (quadrinomialAux p j m K d ε).coeff i =
      if i = 0 then (p : ℤ) ^ m - (p : ℤ)
      else if i = 1 then 1
      else if i = j then ε * (p : ℤ) ^ K * (d : ℤ)
      else if i = m then -1
      else 0 := by
  simp only [quadrinomialAux, sub_eq_add_neg, coeff_add, coeff_neg, coeff_C, coeff_X, coeff_C_mul,
    coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs <;> omega

private lemma natDegree_quadrinomialAux {p j m K d : ℕ} (hj2 : 2 ≤ j) (hjm : j < m) (ε : ℤ) :
    (quadrinomialAux p j m K d ε).natDegree = m := by
  refine natDegree_eq_of_coeff_ne_zero_of_forall_gt ?_ fun i hi ↦ ?_
  · simp [coeff_quadrinomialAux hj2 hjm, show m ≠ 0 by omega, show m ≠ 1 by omega, hjm.ne']
  · simp [coeff_quadrinomialAux hj2 hjm, show i ≠ 0 by omega, show i ≠ 1 by omega,
      show i ≠ j by omega, hi.ne']

private lemma isPrimitive_quadrinomialAux {p j m K d : ℕ} (hj2 : 2 ≤ j) (hjm : j < m) (ε : ℤ) :
    (quadrinomialAux p j m K d ε).IsPrimitive := by
  refine isPrimitive_of_coeff_isUnit m ?_
  have hcm : (quadrinomialAux p j m K d ε).coeff m = -1 := by
    simp [coeff_quadrinomialAux hj2 hjm, show m ≠ 0 by omega, show m ≠ 1 by omega, hjm.ne']
  exact hcm ▸ isUnit_neg_one

private lemma eval_quadrinomialAux_at_prime (p j m K d : ℕ) (ε : ℤ) :
    (quadrinomialAux p j m K d ε).eval (p : ℤ) = ε * ((p ^ (K + j) * d : ℕ) : ℤ) := by
  simp only [quadrinomialAux, eval_sub, eval_add, eval_C, eval_X, eval_mul, eval_pow]; push_cast
  have hpow : (p : ℤ) ^ K * (p : ℤ) ^ j = (p : ℤ) ^ (K + j) := (pow_add _ K j).symm
  linear_combination ε * (d : ℤ) * hpow

private lemma natAbs_eval_quadrinomialAux {p j m K d : ℕ} {ε : ℤ} (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) :
    d ∣ ((quadrinomialAux p j m K d ε).eval (p : ℤ)).natAbs ∧
      ((quadrinomialAux p j m K d ε).eval (p : ℤ)).natAbs / d = p ^ (K + j) := by
  have h : ((quadrinomialAux p j m K d ε).eval (p : ℤ)).natAbs = p ^ (K + j) * d := by
    rw [eval_quadrinomialAux_at_prime, natAbs_eps_mul_natCast hε]
  exact ⟨h ▸ dvd_mul_left d _, by rw [h, Nat.mul_div_cancel _ (by omega)]⟩

private lemma dvd_derivative_quadrinomialAux_sub_one {p j m K d : ℕ} (hj2 : 2 ≤ j) (hm : 3 ≤ m)
    (ε : ℤ) : (p : ℤ) ∣ (quadrinomialAux p j m K d ε).derivative.eval (p : ℤ) - 1 := by
  have hder : (quadrinomialAux p j m K d ε).derivative.eval (p : ℤ) - 1 =
      ε * (p : ℤ) ^ K * (d : ℤ) * ((j : ℤ) * (p : ℤ) ^ (j - 1)) -
        (m : ℤ) * (p : ℤ) ^ (m - 1) := by
    simp only [quadrinomialAux, derivative_sub, derivative_add, derivative_C, derivative_X,
      derivative_C_mul, derivative_X_pow, eval_sub, eval_add, eval_zero, eval_one, eval_mul,
      eval_C, eval_pow, eval_X]; ring
  rw [hder]
  exact dvd_sub
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _) _)
    (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _)

private lemma sum_erase_quadrinomialAux {p j m K d : ℕ} (hp2 : 2 ≤ p) (hm : 3 ≤ m)
    (hj2 : 2 ≤ j) (hjm : j < m) (ε : ℤ) (r : ℝ) :
    ∑ i ∈ (Finset.range (m + 1)).erase j,
        |((quadrinomialAux p j m K d ε).coeff i : ℝ)| * r ^ i =
      ((p : ℝ) ^ m - (p : ℝ)) + r + r ^ m := by
  have hsub_eq : ∑ i ∈ (Finset.range (m + 1)).erase j,
      |((quadrinomialAux p j m K d ε).coeff i : ℝ)| * r ^ i =
      ∑ i ∈ ({0, 1, m} : Finset ℕ), |((quadrinomialAux p j m K d ε).coeff i : ℝ)| * r ^ i := by
    symm; refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hnot ↦ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_erase, Finset.mem_range]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
      rw [Finset.mem_erase, Finset.mem_range] at hi
      simp [coeff_quadrinomialAux hj2 hjm, show i ≠ 0 by omega, show i ≠ 1 by omega, hi.1,
        show i ≠ m by omega]
  rw [hsub_eq, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton]
  have hc0 : (quadrinomialAux p j m K d ε).coeff 0 = (p : ℤ) ^ m - (p : ℤ) := by
    simp [coeff_quadrinomialAux hj2 hjm]
  have hc1 : (quadrinomialAux p j m K d ε).coeff 1 = 1 := by simp [coeff_quadrinomialAux hj2 hjm]
  have hcm : (quadrinomialAux p j m K d ε).coeff m = -1 := by
    simp [coeff_quadrinomialAux hj2 hjm, show m ≠ 0 by omega, show m ≠ 1 by omega, hjm.ne']
  have hpm_ge : (p : ℝ) ≤ (p : ℝ) ^ m := by
    exact_mod_cast (by simpa using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ m) : p ≤ p ^ m)
  rw [hc0, hc1, hcm]; push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr hpm_ge), abs_one, abs_neg, abs_one]; ring

private lemma annulus_sep_bounds_of_le_pred {p d : ℕ} (hp : p.Prime) (hdp : d ≤ p - 1) :
    1 / (p : ℝ) < (p : ℝ) ^ 2 ∧ 1 / (p : ℝ) + (d : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ (p : ℝ) ^ 2 - (d : ℝ) := by
  have hp2 := hp.two_le
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hdp_real : (d : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ p)
  have hinv_le : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  exact ⟨by nlinarith, by linarith, by nlinarith⟩

private lemma annulus_dom_quadrinomialAux {p j m k d : ℕ} {ε : ℤ} (hp : p.Prime) (hm : 3 ≤ m)
    (hj2 : 2 ≤ j) (hjm : j < m) (hk : 2 * m + 1 ≤ k) (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1) :
    ∑ i ∈ (Finset.range ((quadrinomialAux p j m (k + j) d ε).natDegree + 1)).erase j,
        |((quadrinomialAux p j m (k + j) d ε).coeff i : ℝ)| * ((p : ℝ) ^ 2) ^ i <
      |((quadrinomialAux p j m (k + j) d ε).coeff j : ℝ)| * (1 / (p : ℝ)) ^ j := by
  have hp2 : 2 ≤ p := hp.two_le
  rw [natDegree_quadrinomialAux hj2 hjm ε, sum_erase_quadrinomialAux hp2 hm hj2 hjm ε ((p : ℝ) ^ 2)]
  have hcj : (quadrinomialAux p j m (k + j) d ε).coeff j = ε * (p : ℤ) ^ (k + j) * (d : ℤ) := by
    simp [coeff_quadrinomialAux hj2 hjm, show j ≠ 0 by omega, show j ≠ 1 by omega]
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hcj, abs_cast_eps_mul_pow_mul hε, one_div, inv_pow, pow_add _ k j,
    mul_right_comm ((p : ℝ) ^ k), mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hp_ne), mul_one]
  have hm_le : p ^ m + p ^ 2 ≤ p ^ (2 * m) := by
    calc
      p ^ m + p ^ 2 ≤ 2 * p ^ (2 * m - 1) := by
        simpa [two_mul] using Nat.add_le_add (Nat.pow_le_pow_right hp.pos (by omega))
          (Nat.pow_le_pow_right hp.pos (by omega))
      _ ≤ p * p ^ (2 * m - 1) := Nat.mul_le_mul_right _ hp2
      _ = p ^ (2 * m) := by rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
  have h2m_le : 2 * p ^ (2 * m) ≤ p ^ (2 * m + 1) := by
    simpa [pow_succ'] using Nat.mul_le_mul_right (p ^ (2 * m)) hp2
  have hm_real : (p : ℝ) ^ m + (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (2 * m) := by exact_mod_cast hm_le
  have h2m_real : 2 * (p : ℝ) ^ (2 * m) ≤ (p : ℝ) ^ (2 * m + 1) := by exact_mod_cast h2m_le
  have hp_pos_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsq_pow : ((p : ℝ) ^ 2) ^ m = (p : ℝ) ^ (2 * m) := (pow_mul (p : ℝ) 2 m).symm
  have hk_le := pow_le_pow_mul_real hp hk hd1
  linarith

/-! ### Quadrinomial family `(p^m - p) + X ± p^(1 + 2m + j) d X^j - X^m` -/

/-- The quadrinomial family `(p^m - p) + X + ε p^(1 + 2m + j) d X^j - X^m` in `ℤ[X]`. -/
@[nolint defsWithUnderscore]
noncomputable def example5Poly (p j m d : ℕ) (ε : ℤ) : ℤ[X] :=
  C ((p : ℤ) ^ m - (p : ℤ)) + X + C (ε * (p : ℤ) ^ (1 + 2 * m + j) * (d : ℤ)) * X ^ j - X ^ m

/-- Unfolding identity for `example5Poly`. -/
theorem example5Poly_def (p j m d : ℕ) (ε : ℤ) :
    example5Poly p j m d ε =
      C ((p : ℤ) ^ m - (p : ℤ)) + X +
        C (ε * (p : ℤ) ^ (1 + 2 * m + j) * (d : ℤ)) * X ^ j - X ^ m := by rfl

/-- Pointwise evaluation formula for `example5Poly` at any integer argument `x`. -/
@[simp, grind =]
theorem eval_example5Poly (p j m d : ℕ) (ε x : ℤ) :
    (example5Poly p j m d ε).eval x =
      ((p : ℤ) ^ m - (p : ℤ)) + x +
        ε * (p : ℤ) ^ (1 + 2 * m + j) * (d : ℤ) * x ^ j - x ^ m := by simp [example5Poly]

/-- For every prime `p`, integers `m ≥ 3`, `2 ≤ j ≤ m - 1`, `1 ≤ d ≤ p - 1`, and sign
`ε ∈ {1, -1}`, the quadrinomial `example5Poly p j m d ε` is irreducible in `ℤ[X]`. -/
theorem irreducible_example5Poly {p j m d : ℕ} {ε : ℤ} (hp : p.Prime) (hm : 3 ≤ m)
    (hj2 : 2 ≤ j) (hjm : j ≤ m - 1) (hd1 : 1 ≤ d) (hdp : d ≤ p - 1) (hε : ε = 1 ∨ ε = -1) :
    Irreducible (example5Poly p j m d ε) := by
  change Irreducible (quadrinomialAux p j m ((1 + 2 * m) + j) d ε)
  have hjm_lt : j < m := by omega
  have hdeg : (quadrinomialAux p j m ((1 + 2 * m) + j) d ε).natDegree = m :=
    natDegree_quadrinomialAux hj2 hjm_lt ε
  rcases annulus_sep_bounds_of_le_pred hp hdp with ⟨hαβ, hαn, hnβ⟩
  rcases natAbs_eval_quadrinomialAux (p := p) (j := j) (m := m) (K := (1 + 2 * m) + j) hd1 hε with
    ⟨hdvd, hquot⟩
  have hp_pos_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  refine irreducible_of_annulus_prime_or_primePow (isPrimitive_quadrinomialAux hj2 hjm_lt ε)
    (α := 1 / (p : ℝ)) (β := (p : ℝ) ^ 2) (j := j) (by positivity) hαβ (by omega)
    (annulus_dom_quadrinomialAux hp hm hj2 hjm_lt (by omega) hd1 hε)
    (n := p) hd1 hαn hnβ hdvd ?_
  right; rw [hquot]
  exact ⟨hp.isPrimePow.pow (by omega), coprime_pow_natAbs_of_dvd_sub_one hp _
    (dvd_derivative_quadrinomialAux_sub_one (p := p) hj2 hm ε)⟩

/-! ### Quadrinomial family `(p^m - p) + X ± p^k d X^j - X^m` (`k ≥ 3m - 2j`) -/

/-- The quadrinomial family `(p^m - p) + X + ε p^k d X^j - X^m` in `ℤ[X]`. -/
@[nolint defsWithUnderscore]
noncomputable def example6Poly (p j m k d : ℕ) (ε : ℤ) : ℤ[X] :=
  C ((p : ℤ) ^ m - (p : ℤ)) + X + C (ε * (p : ℤ) ^ k * (d : ℤ)) * X ^ j - X ^ m

/-- Unfolding identity for `example6Poly`. -/
theorem example6Poly_def (p j m k d : ℕ) (ε : ℤ) :
    example6Poly p j m k d ε =
      C ((p : ℤ) ^ m - (p : ℤ)) + X + C (ε * (p : ℤ) ^ k * (d : ℤ)) * X ^ j - X ^ m := by rfl

/-- Pointwise evaluation formula for `example6Poly` at any integer argument `x`. -/
@[simp, grind =]
theorem eval_example6Poly (p j m k d : ℕ) (ε x : ℤ) :
    (example6Poly p j m k d ε).eval x =
      ((p : ℤ) ^ m - (p : ℤ)) + x + ε * (p : ℤ) ^ k * (d : ℤ) * x ^ j - x ^ m := by
  simp [example6Poly]

/-- For every prime `p`, integers `m ≥ 3`, `2 ≤ j ≤ m - 1`, `k ≥ 3 * m - 2 * j`, `1 ≤ d ≤ p - 1`,
and sign `ε ∈ {1, -1}`, the quadrinomial `example6Poly p j m k d ε` is irreducible in `ℤ[X]`. -/
theorem irreducible_example6Poly {p j m k d : ℕ} {ε : ℤ} (hp : p.Prime) (hm : 3 ≤ m)
    (hj2 : 2 ≤ j) (hjm : j ≤ m - 1) (hk : 3 * m - 2 * j ≤ k) (hd1 : 1 ≤ d) (hdp : d ≤ p - 1)
    (hε : ε = 1 ∨ ε = -1) : Irreducible (example6Poly p j m k d ε) := by
  change Irreducible (quadrinomialAux p j m k d ε)
  set f := quadrinomialAux p j m k d ε
  have hjm_lt : j < m := by omega
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hdp_real : (d : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ p)
  have hdeg : f.natDegree = m := natDegree_quadrinomialAux hj2 hjm_lt ε
  rcases natAbs_eval_quadrinomialAux (p := p) (j := j) (m := m) (K := k) hd1 hε with ⟨hdvd, hquot⟩
  refine irreducible_of_scaled_annulus_prime_or_primePow (isPrimitive_quadrinomialAux hj2 hjm_lt ε)
    (α := 1) (β := (p : ℝ) + (d : ℝ)) (j := j) zero_lt_one (by linarith) (by omega) ?_
    (n := p) hd1 (by linarith) (by linarith) hdvd ?_
  · rw [hdeg, div_one, sum_erase_quadrinomialAux hp.two_le hm hj2 hjm_lt ε 1, one_pow]
    have hcj : f.coeff j = ε * (p : ℤ) ^ k * (d : ℤ) := by
      simp [f, coeff_quadrinomialAux hj2 hjm_lt, show j ≠ 0 by omega, show j ≠ 1 by omega]
    rw [hcj, one_pow, mul_one, abs_cast_eps_mul_pow_mul hε]
    have hpow_lt : ((p : ℝ) + (d : ℝ)) ^ (m - j) < ((p : ℝ) ^ 2) ^ (m - j) :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) (by omega)
    have hpm_pos : 0 < (p : ℝ) ^ m - (p : ℝ) + 1 + 1 := by
      have hpm_ge : (p : ℝ) ≤ (p : ℝ) ^ m := by
        exact_mod_cast (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ m) : p ≤ p ^ m)
      linarith
    calc
      ((p : ℝ) + (d : ℝ)) ^ (m - j) * ((p : ℝ) ^ m - (p : ℝ) + 1 + 1)
          < ((p : ℝ) ^ 2) ^ (m - j) * ((p : ℝ) ^ m - (p : ℝ) + 1 + 1) :=
            mul_lt_mul_of_pos_right hpow_lt hpm_pos
      _ ≤ ((p : ℝ) ^ 2) ^ (m - j) * (p : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (p : ℝ) ^ (3 * m - 2 * j) := by
            rw [← pow_mul, ← pow_add, show 2 * (m - j) + m = 3 * m - 2 * j by omega]
      _ ≤ (p : ℝ) ^ k * (d : ℝ) := pow_le_pow_mul_real hp hk hd1
  · right; rw [hquot]
    exact ⟨hp.isPrimePow.pow (by omega), coprime_pow_natAbs_of_dvd_sub_one hp _
      (dvd_derivative_quadrinomialAux_sub_one (p := p) hj2 hm ε)⟩

/-! ### Polynomial family `∑_{i=0}^{ℓ-1} p^(ℓ - i) X^i - ℓ X^ℓ ± p^k d X^m`: dominance,
higher-order discrepancy witnesses, and `ℓ = 1` irreducibility -/

/-- The polynomial family `∑_{i=0}^{ℓ-1} p^(ℓ - i) X^i - ℓ X^ℓ + ε p^k d X^m` in `ℤ[X]`. -/
@[nolint defsWithUnderscore]
noncomputable def example1Poly (p ℓ m k d : ℕ) (ε : ℤ) : ℤ[X] :=
  (∑ i ∈ Finset.range ℓ, C ((p : ℤ) ^ (ℓ - i)) * X ^ i) - C (ℓ : ℤ) * X ^ ℓ +
    C (ε * (p : ℤ) ^ k * (d : ℤ)) * X ^ m

/-- Unfolding identity for `example1Poly`. -/
theorem example1Poly_def (p ℓ m k d : ℕ) (ε : ℤ) :
    example1Poly p ℓ m k d ε =
      (∑ i ∈ Finset.range ℓ, C ((p : ℤ) ^ (ℓ - i)) * X ^ i) - C (ℓ : ℤ) * X ^ ℓ +
        C (ε * (p : ℤ) ^ k * (d : ℤ)) * X ^ m := by rfl

/-- Pointwise evaluation formula for `example1Poly` at any integer argument `x`. -/
@[simp, grind =]
theorem eval_example1Poly (p ℓ m k d : ℕ) (ε x : ℤ) :
    (example1Poly p ℓ m k d ε).eval x =
      (∑ i ∈ Finset.range ℓ, (p : ℤ) ^ (ℓ - i) * x ^ i) - (ℓ : ℤ) * x ^ ℓ +
        ε * (p : ℤ) ^ k * (d : ℤ) * x ^ m := by
  simp [example1Poly, eval_finset_sum_int]

/-- At `x = p`, the lower-degree sum `∑_{i=0}^{ℓ-1} p^(ℓ - i) p^i = ℓ p^ℓ` cancels `-ℓ p^ℓ`
identically, yielding `(example1Poly p ℓ m k d ε).eval p = ε * p^(k + m) * d`. -/
theorem eval_example1Poly_at_prime (p ℓ m k d : ℕ) (ε : ℤ) :
    (example1Poly p ℓ m k d ε).eval (p : ℤ) = ε * (p : ℤ) ^ (k + m) * (d : ℤ) := by
  rw [eval_example1Poly]
  have heq : ∀ i ∈ Finset.range ℓ, (p : ℤ) ^ (ℓ - i) * (p : ℤ) ^ i = (p : ℤ) ^ ℓ := fun i hi ↦ by
    rw [Finset.mem_range] at hi; rw [← pow_add, show ℓ - i + i = ℓ by omega]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_self,
    zero_add, mul_right_comm _ (d : ℤ), mul_assoc ε, ← pow_add]

private lemma coeff_example1Poly {p ℓ m k d : ℕ} (hm : ℓ < m) (ε : ℤ) (i : ℕ) :
    (example1Poly p ℓ m k d ε).coeff i =
      if i < ℓ then (p : ℤ) ^ (ℓ - i)
      else if i = ℓ then -(ℓ : ℤ)
      else if i = m then ε * (p : ℤ) ^ k * (d : ℤ)
      else 0 := by
  rw [example1Poly_def, coeff_add, coeff_sub, coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hiℓ : i < ℓ
  · rw [Finset.sum_ite_eq _ _]
    simp only [Finset.mem_range, hiℓ, ↓reduceIte, show i ≠ ℓ by omega, show i ≠ m by omega]; ring
  · have hsum0 : (∑ x ∈ Finset.range ℓ, if i = x then (p : ℤ) ^ (ℓ - x) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; split_ifs <;> omega
    rw [hsum0, zero_sub]; simp only [hiℓ, ↓reduceIte]; split_ifs <;> omega

/-- Perron's strict coefficient dominance inequality at radius `α = 1` holds for `example1Poly`
across the entire parameter range `1 ≤ ℓ < m`, `m + ℓ ≤ k`, `1 ≤ d`, prime `p`, and `ε = ±1`. -/
theorem perron_dom_example1Poly {p ℓ m k d : ℕ} {ε : ℤ} (hp : p.Prime) (hℓ : 1 ≤ ℓ)
    (hm : ℓ < m) (hk : m + ℓ ≤ k) (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1) :
    ∑ i ∈ Finset.range m, |((example1Poly p ℓ m k d ε).coeff i : ℝ)| <
      |((example1Poly p ℓ m k d ε).coeff m : ℝ)| := by
  set f := example1Poly p ℓ m k d ε
  have hp2 : 2 ≤ p := hp.two_le
  have hlhs : ∑ i ∈ Finset.range m, |(f.coeff i : ℝ)| =
      (∑ i ∈ Finset.range ℓ, (p : ℝ) ^ (ℓ - i)) + (ℓ : ℝ) := by
    have hsplit : Finset.range m = Finset.range ℓ ∪ (insert ℓ (Finset.Ico (ℓ + 1) m)) := by
      ext; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range ℓ) (insert ℓ (Finset.Ico (ℓ + 1) m)) := by
      rw [Finset.disjoint_left]; intro i hi₁ hi₂
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hi₁ hi₂; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
    have hsum1 : ∑ i ∈ Finset.range ℓ, |(f.coeff i : ℝ)| =
        ∑ i ∈ Finset.range ℓ, (p : ℝ) ^ (ℓ - i) := Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hci : f.coeff i = (p : ℤ) ^ (ℓ - i) := by simp [f, coeff_example1Poly hm, hi]
      rw [hci]; push_cast; exact abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _)
    have hc : f.coeff ℓ = -(ℓ : ℤ) := by simp [f, coeff_example1Poly hm]
    have hsum0 : ∑ i ∈ Finset.Ico (ℓ + 1) m, |(f.coeff i : ℝ)| = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        simp [f, coeff_example1Poly hm, show ¬ i < ℓ by omega, show i ≠ ℓ by omega, hi.2.ne]
    rw [hsum1, hc, hsum0, add_zero]; push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg ℓ)]
  have hcm : f.coeff m = ε * (p : ℤ) ^ k * (d : ℤ) := by
    simp [f, coeff_example1Poly hm, show ¬ m < ℓ by omega, hm.ne']
  rw [hlhs, hcm, abs_cast_eps_mul_pow_mul hε]
  have hgeom := sum_pow_injOn_lt hp2
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by simp only [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂; omega)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; omega : ∀ i ∈ Finset.range ℓ, ℓ - i < ℓ + 1)
  have hℓ_lt := (nat_lt_pow_self hp2 ℓ).trans_le (Nat.pow_le_pow_right hp.pos ℓ.le_succ)
  exact_mod_cast (calc
    (∑ i ∈ Finset.range ℓ, p ^ (ℓ - i)) + ℓ < 2 * p ^ (ℓ + 1) := by
      simpa [two_mul] using Nat.add_lt_add hgeom hℓ_lt
    _ ≤ p * p ^ (ℓ + 1) := Nat.mul_le_mul_right _ hp2
    _ = p ^ (ℓ + 2) := (pow_succ' p (ℓ + 1)).symm
    _ ≤ p ^ k * d := (Nat.pow_le_pow_right hp.pos (by omega : ℓ + 2 ≤ k)).trans
      (by simpa using Nat.mul_le_mul_left (p ^ k) hd1))

/-- Concrete witness `(p, ℓ, m, k, d, ε) = (5, 2, 3, 5, 1, 1)` satisfying every parameter
assumption for `example1Poly` (`1 ≤ ℓ`, `ℓ < m`, `m + ℓ ≤ k`, `1 ≤ d`, `1 + d ≤ p`, `p` prime,
`p.Coprime ℓ`, `k.Coprime ℓ`), for which `(example1Poly 5 2 3 5 1 1).eval 5 = 5 ^ 8`, the
prime-power exponent `5 + 3 = 8` is not coprime to `ℓ = 2`, the first Hasse derivative at `5` is
not divisible by `5 ^ 8`, and `5 ^ 5 * 1 < 5 ^ (3 + 2 + 1)`. -/
theorem example1Poly_discrepancy_not_coprime :
    (1 ≤ 2 ∧ 2 < 3 ∧ 3 + 2 ≤ 5 ∧ 1 ≤ 1 ∧ 1 + 1 ≤ 5 ∧
      Nat.Prime 5 ∧ Nat.Coprime 5 2 ∧ Nat.Coprime 5 2) ∧
    (example1Poly 5 2 3 5 1 1).eval 5 = 5 ^ 8 * 1 ∧
    5 ^ 5 * 1 < 5 ^ (3 + 2 + 1) ∧ ¬ (5 + 3).Coprime 2 ∧
    ¬ ((5 : ℤ) ^ 8) ∣ (Polynomial.hasseDeriv 1 (example1Poly 5 2 3 5 1 1)).eval 5 := by
  refine ⟨by decide, ?_, by decide, by decide, ?_⟩
  · simpa using eval_example1Poly_at_prime 5 2 3 5 1 1
  · rw [← eval_iterate_derivative_ediv_factorial]
    simp [example1Poly, Finset.sum_range_succ, derivative_pow]

/-- Concrete witness `(p, ℓ, m, k, d, ε) = (5, 2, 4, 7, 1, 1)` satisfying all parameter
assumptions for `example1Poly` together with `(7 + 4).Coprime 2`, for which
`(example1Poly 5 2 4 7 1 1).eval 5 = 5 ^ 11` while `5 ^ 11` does not divide the first Hasse
derivative `(hasseDeriv 1 (example1Poly 5 2 4 7 1 1)).eval 5`. -/
theorem example1Poly_discrepancy_not_pow_dvd_hasseDeriv :
    (1 ≤ 2 ∧ 2 < 4 ∧ 4 + 2 ≤ 7 ∧ 1 ≤ 1 ∧ 1 + 1 ≤ 5 ∧
      Nat.Prime 5 ∧ Nat.Coprime 5 2 ∧ Nat.Coprime 7 2 ∧ (7 + 4).Coprime 2) ∧
    (example1Poly 5 2 4 7 1 1).eval 5 = 5 ^ 11 * 1 ∧
    ¬ ((5 : ℤ) ^ 11) ∣ (Polynomial.hasseDeriv 1 (example1Poly 5 2 4 7 1 1)).eval 5 := by
  refine ⟨by decide, by simpa using eval_example1Poly_at_prime 5 2 4 7 1 1, ?_⟩
  rw [← eval_iterate_derivative_ediv_factorial]
  simp [example1Poly, Finset.sum_range_succ, derivative_pow]

/-- Sharp repaired irreducibility theorem for the `ℓ = 1` subfamily of `example1Poly`: for every
prime `p`, integers `m ≥ 2`, `k ≥ m + 1`, `1 ≤ d` with `1 + d ≤ p`, and sign `ε ∈ {1, -1}`, the
polynomial `example1Poly p 1 m k d ε = p - X + ε p^k d X^m` is irreducible in `ℤ[X]`. -/
theorem irreducible_example1Poly_of_ell_eq_one {p m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hm : 2 ≤ m) (hk : m + 1 ≤ k) (hd1 : 1 ≤ d) (hpd : 1 + d ≤ p) (hε : ε = 1 ∨ ε = -1) :
    Irreducible (example1Poly p 1 m k d ε) := by
  set f := example1Poly p 1 m k d ε
  have hm_lt : 1 < m := by omega
  have hcm : f.coeff m = ε * (p : ℤ) ^ k * (d : ℤ) := by
    simp [f, coeff_example1Poly hm_lt, show ¬ m < 1 by omega, hm_lt.ne']
  have hdeg : f.natDegree = m := by
    refine natDegree_eq_of_coeff_ne_zero_of_forall_gt
      (hcm ▸ eps_mul_pow_mul_ne_zero hp hd1 hε _) fun i hi ↦ ?_
    simp [f, coeff_example1Poly hm_lt, show ¬ i < 1 by omega, show i ≠ 1 by omega, hi.ne']
  have hf_prim : f.IsPrimitive := by
    refine isPrimitive_of_coeff_isUnit 1 ?_
    have hc1 : f.coeff 1 = -1 := by simp [f, coeff_example1Poly hm_lt]
    exact hc1 ▸ isUnit_neg_one
  have hfn : f.eval (p : ℤ) = (p : ℤ) ^ (k + m) * (d : ℤ) ∨
      f.eval (p : ℤ) = -((p : ℤ) ^ (k + m) * (d : ℤ)) := by
    rw [eval_example1Poly_at_prime]; rcases hε with rfl | rfl <;> [left; right] <;> ring
  refine irreducible_of_perron_prime_pow hf_prim (α := 1) zero_lt_one ?_
    (n := p) (d := d) (k := k + m) (ℓ := 1) (p := p) (by omega) (by omega) hp
    (Nat.not_dvd_of_pos_of_lt hd1 (by omega)) (by exact_mod_cast hpd) hfn
    (Nat.coprime_one_right _) ?_ ?_
  · rw [hdeg]; simpa using perron_dom_example1Poly hp le_rfl hm_lt hk hd1 hε
  · intro i hi
    rw [show i = 0 by omega, Polynomial.hasseDeriv_zero, LinearMap.id_apply,
      eval_example1Poly_at_prime]
    exact dvd_mul_of_dvd_left (dvd_mul_left ((p : ℤ) ^ (k + m)) ε) (d : ℤ)
  · intro _ hp_dvd
    rw [Polynomial.hasseDeriv_one] at hp_dvd
    have hf_eq : f = C (p : ℤ) - X + C (ε * (p : ℤ) ^ k * (d : ℤ)) * X ^ m := by
      simp [f, example1Poly]
    have hder_add : (p : ℤ) ∣ f.derivative.eval (p : ℤ) + 1 := by
      rw [hf_eq]
      simp only [derivative_add, derivative_sub, derivative_C, derivative_X, derivative_C_mul,
        derivative_X_pow, zero_sub, eval_add, eval_neg, eval_one, eval_mul, eval_C, eval_pow,
        eval_X]
      rw [show -1 + ε * (p : ℤ) ^ k * (d : ℤ) * ((m : ℤ) * (p : ℤ) ^ (m - 1)) + 1 =
        ε * (p : ℤ) ^ k * (d : ℤ) * ((m : ℤ) * (p : ℤ) ^ (m - 1)) by ring]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) ε) _) _
    have hsub := dvd_sub hder_add hp_dvd
    rw [add_sub_cancel_left] at hsub; exact not_prime_dvd_of_dvd_one hp hsub

/-! ### Polynomial family `p^m + ∑_{i=1}^{ℓ-1} p^(ℓ - i) X^i - (ℓ - 1) X^ℓ ± p^(k - j) d X^j - X^m`:
discrepancy witness, repaired annular dominance, and repaired irreducible family -/

/-- The polynomial family
`p^m + ∑_{i=1}^{ℓ-1} p^(ℓ - i) X^i - (ℓ - 1) X^ℓ + ε p^(k - j) d X^j - X^m` in `ℤ[X]`. -/
@[nolint defsWithUnderscore]
noncomputable def example2Poly (p ℓ j m k d : ℕ) (ε : ℤ) : ℤ[X] :=
  C ((p : ℤ) ^ m) + (∑ i ∈ Finset.Ico 1 ℓ, C ((p : ℤ) ^ (ℓ - i)) * X ^ i) -
    C ((ℓ : ℤ) - 1) * X ^ ℓ + C (ε * (p : ℤ) ^ (k - j) * (d : ℤ)) * X ^ j - X ^ m

/-- Unfolding identity for `example2Poly`. -/
theorem example2Poly_def (p ℓ j m k d : ℕ) (ε : ℤ) :
    example2Poly p ℓ j m k d ε =
      C ((p : ℤ) ^ m) + (∑ i ∈ Finset.Ico 1 ℓ, C ((p : ℤ) ^ (ℓ - i)) * X ^ i) -
        C ((ℓ : ℤ) - 1) * X ^ ℓ + C (ε * (p : ℤ) ^ (k - j) * (d : ℤ)) * X ^ j - X ^ m := by rfl

/-- Pointwise evaluation formula for `example2Poly` at any integer argument `x`. -/
@[simp, grind =]
theorem eval_example2Poly (p ℓ j m k d : ℕ) (ε x : ℤ) :
    (example2Poly p ℓ j m k d ε).eval x =
      (p : ℤ) ^ m + (∑ i ∈ Finset.Ico 1 ℓ, (p : ℤ) ^ (ℓ - i) * x ^ i) -
        ((ℓ : ℤ) - 1) * x ^ ℓ + ε * (p : ℤ) ^ (k - j) * (d : ℤ) * x ^ j - x ^ m := by
  simp [example2Poly, eval_finset_sum_int]

/-- For `1 ≤ ℓ` and `j ≤ k`, evaluating `example2Poly` at `x = p` cancels both `p^m - p^m` and
`∑_{i=1}^{ℓ-1} p^ℓ - (ℓ - 1) p^ℓ`, yielding `ε * p^k * d`. -/
theorem eval_example2Poly_at_prime {p ℓ j m k d : ℕ} (hℓ : 1 ≤ ℓ) (hjk : j ≤ k) (ε : ℤ) :
    (example2Poly p ℓ j m k d ε).eval (p : ℤ) = ε * (p : ℤ) ^ k * (d : ℤ) := by
  rw [eval_example2Poly]
  have heq : ∀ i ∈ Finset.Ico 1 ℓ, (p : ℤ) ^ (ℓ - i) * (p : ℤ) ^ i = (p : ℤ) ^ ℓ := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi; rw [← pow_add, show ℓ - i + i = ℓ by omega]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Int.ofNat_sub hℓ,
    Nat.cast_one]
  have hpow : (p : ℤ) ^ (k - j) * (p : ℤ) ^ j = (p : ℤ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  linear_combination ε * (d : ℤ) * hpow

private lemma coeff_example2Poly {p ℓ j m k d : ℕ} (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j < m)
    (ε : ℤ) (i : ℕ) :
    (example2Poly p ℓ j m k d ε).coeff i =
      if i = 0 then (p : ℤ) ^ m
      else if i < ℓ then (p : ℤ) ^ (ℓ - i)
      else if i = ℓ then -((ℓ : ℤ) - 1)
      else if i = j then ε * (p : ℤ) ^ (k - j) * (d : ℤ)
      else if i = m then -1
      else 0 := by
  rw [example2Poly_def, coeff_sub, coeff_add, coeff_sub, coeff_add, coeff_finset_sum]
  simp only [coeff_C, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi0 : i = 0
  · subst hi0
    have hsum0 : (∑ x ∈ Finset.Ico 1 ℓ, if 0 = x then (p : ℤ) ^ (ℓ - x) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_Ico] at hx; split_ifs <;> omega
    rw [hsum0]; split_ifs <;> omega
  · by_cases hiℓ : i < ℓ
    · rw [Finset.sum_ite_eq _ _]
      simp only [Finset.mem_Ico, show 1 ≤ i by omega, hiℓ, and_self, ↓reduceIte, hi0,
        show i ≠ ℓ by omega, show i ≠ j by omega, show i ≠ m by omega]; ring
    · have hsum0 : (∑ x ∈ Finset.Ico 1 ℓ, if i = x then (p : ℤ) ^ (ℓ - x) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_Ico] at hx; split_ifs <;> omega
      rw [hsum0]; simp only [hi0, hiℓ, ↓reduceIte]; split_ifs <;> omega

/-- Concrete witness `(p, ℓ, j, m, k, d, ε) = (3, 2, 5, 6, 21, 1, 1)` satisfying all parameter
assumptions for `example2Poly` (`2 ≤ ℓ`, `ℓ < j`, `2 * (m + ℓ) + j ≤ k`, `j + 1 ≤ m`, `1 ≤ d`,
`1 + d ≤ p`, `p` prime, `p.Coprime (ℓ - 1)`, `k.Coprime ℓ`), for which
`(example2Poly 3 2 5 6 21 1 1).eval 3 = 3 ^ 21`, while BOTH the annular dominance inequality at
`α = 1 / 3`, `β = 9`, `j = 5` and the prime-power derivative divisibility `3 ^ 21 ∣ F_2'(3)` fail.
-/
theorem example2Poly_discrepancy_witness :
    (2 ≤ 2 ∧ 2 < 5 ∧ 2 * (6 + 2) + 5 ≤ 21 ∧ 5 + 1 ≤ 6 ∧ 1 ≤ 1 ∧ 1 + 1 ≤ 3 ∧
      Nat.Prime 3 ∧ Nat.Coprime 3 (2 - 1) ∧ Nat.Coprime 21 2) ∧
    (example2Poly 3 2 5 6 21 1 1).eval 3 = 3 ^ 21 * 1 ∧
    ¬ (∑ i ∈ (Finset.range 7).erase 5,
          |((example2Poly 3 2 5 6 21 1 1).coeff i : ℝ)| * (9 : ℝ) ^ i <
        |((example2Poly 3 2 5 6 21 1 1).coeff 5 : ℝ)| * ((1 : ℝ) / 3) ^ 5) ∧
    ¬ ((3 : ℤ) ^ 21) ∣ (Polynomial.hasseDeriv 1 (example2Poly 3 2 5 6 21 1 1)).eval 3 := by
  have hIco : Finset.Ico 1 2 = {1} := by decide
  refine ⟨by decide, by simp, ?_, ?_⟩
  · have herase : (Finset.range 7).erase 5 = {0, 1, 2, 3, 4, 6} := by decide
    rw [herase]; simp [example2Poly, hIco, coeff_X]; norm_num
  · rw [← eval_iterate_derivative_ediv_factorial]; simp [example2Poly, hIco, derivative_pow]

/-- Strengthening the lower bound on `k` to `2 * (m + ℓ) + 2 * j ≤ k` restores the unscaled
annular dominance inequality for `example2Poly p ℓ j m k d ε` at `α = 1 / p`, `β = p ^ 2`, and
index `j`. -/
theorem annulus_dom_example2Poly_of_two_mul_j_le {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + 2 * j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) :
    ∑ i ∈ (Finset.range (m + 1)).erase j,
        |((example2Poly p ℓ j m k d ε).coeff i : ℝ)| * ((p : ℝ) ^ 2) ^ i <
      |((example2Poly p ℓ j m k d ε).coeff j : ℝ)| * (1 / (p : ℝ)) ^ j := by
  set f := example2Poly p ℓ j m k d ε
  have hjm_lt : j < m := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hlhs : ∑ i ∈ (Finset.range (m + 1)).erase j, |(f.coeff i : ℝ)| * ((p : ℝ) ^ 2) ^ i =
      (p : ℝ) ^ m + (∑ i ∈ Finset.Ico 1 ℓ, (p : ℝ) ^ (ℓ + i)) +
        ((ℓ : ℝ) - 1) * (p : ℝ) ^ (2 * ℓ) + (p : ℝ) ^ (2 * m) := by
    set A : Finset ℕ := insert 0 (insert ℓ (insert m (Finset.Ico 1 ℓ)))
    have hsub_eq : ∑ i ∈ (Finset.range (m + 1)).erase j, |(f.coeff i : ℝ)| * ((p : ℝ) ^ 2) ^ i =
        ∑ i ∈ A, |(f.coeff i : ℝ)| * ((p : ℝ) ^ 2) ^ i := by
      symm; refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hnot ↦ ?_
      · simp only [A, Finset.mem_insert, Finset.mem_Ico] at hi
        rw [Finset.mem_erase, Finset.mem_range]; omega
      · simp only [A, Finset.mem_insert, Finset.mem_Ico] at hnot
        rw [Finset.mem_erase, Finset.mem_range] at hi
        simp [f, coeff_example2Poly hℓ hj hjm_lt, show i ≠ 0 by omega, show ¬ i < ℓ by omega,
          show i ≠ ℓ by omega, hi.1, show i ≠ m by omega]
    rw [hsub_eq, show A = insert 0 (insert ℓ (insert m (Finset.Ico 1 ℓ))) from rfl,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega)]
    have h0 : f.coeff 0 = (p : ℤ) ^ m := by simp [f, coeff_example2Poly hℓ hj hjm_lt]
    have h1 : f.coeff ℓ = -((ℓ : ℤ) - 1) := by
      simp [f, coeff_example2Poly hℓ hj hjm_lt, show ℓ ≠ 0 by omega]
    have hm1 : f.coeff m = -1 := by
      simp [f, coeff_example2Poly hℓ hj hjm_lt, show m ≠ 0 by omega, show ¬ m < ℓ by omega,
        show m ≠ ℓ by omega, hjm_lt.ne']
    have hsum_Ico : ∑ i ∈ Finset.Ico 1 ℓ, |(f.coeff i : ℝ)| * ((p : ℝ) ^ 2) ^ i =
        ∑ i ∈ Finset.Ico 1 ℓ, (p : ℝ) ^ (ℓ + i) := Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      have hci : f.coeff i = (p : ℤ) ^ (ℓ - i) := by
        simp [f, coeff_example2Poly hℓ hj hjm_lt, show i ≠ 0 by omega, hi.2]
      rw [hci]; push_cast
      rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _), ← pow_mul, ← pow_add,
        show ℓ - i + 2 * i = ℓ + i by omega]
    rw [h0, h1, hm1, hsum_Ico, pow_zero, mul_one, ← pow_mul, ← pow_mul]; push_cast
    rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _), abs_neg,
      abs_of_nonneg (by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]), abs_neg, abs_one]
    ring
  have hrhs : |(f.coeff j : ℝ)| * (1 / (p : ℝ)) ^ j = (p : ℝ) ^ (k - 2 * j) * (d : ℝ) := by
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hcj : f.coeff j = ε * (p : ℤ) ^ (k - j) * (d : ℤ) := by
      simp [f, coeff_example2Poly hℓ hj hjm_lt, show j ≠ 0 by omega, show ¬ j < ℓ by omega, hj.ne']
    rw [hcj, abs_cast_eps_mul_pow_mul hε, one_div, inv_pow,
      show (p : ℝ) ^ (k - j) = (p : ℝ) ^ (k - 2 * j) * (p : ℝ) ^ j by
        rw [← pow_add, show k - 2 * j + j = k - j by omega],
      mul_right_comm ((p : ℝ) ^ (k - 2 * j)), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero j hp_ne), mul_one]
  rw [hlhs, hrhs]
  set E := 2 * m + 2 * ℓ - 2
  have hgeom : ∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i) < p ^ (2 * ℓ) :=
    sum_pow_injOn_lt hp2 (fun _ _ _ _ heq ↦ by omega)
      (fun i hi ↦ by rw [Finset.mem_Ico] at hi; omega)
  have hmid : (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i)) + (ℓ - 1) * p ^ (2 * ℓ) < p ^ E := by
    calc
      (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i)) + (ℓ - 1) * p ^ (2 * ℓ)
          < (1 + (ℓ - 1)) * p ^ (2 * ℓ) := by
            rw [add_mul, one_mul]; exact Nat.add_lt_add_right hgeom _
      _ = ℓ * p ^ (2 * ℓ) := by rw [show 1 + (ℓ - 1) = ℓ by omega]
      _ < p ^ ℓ * p ^ (2 * ℓ) :=
          Nat.mul_lt_mul_of_pos_right (nat_lt_pow_self hp2 ℓ) (pow_pos hp.pos _)
      _ = p ^ (3 * ℓ) := by rw [← pow_add, show ℓ + 2 * ℓ = 3 * ℓ by omega]
      _ ≤ p ^ E := Nat.pow_le_pow_right hp.pos (by omega : 3 * ℓ ≤ E)
  have hm_le_E : p ^ m ≤ p ^ E := Nat.pow_le_pow_right hp.pos (by omega : m ≤ E)
  have h2m_le_E : p ^ (2 * m) ≤ p ^ E := Nat.pow_le_pow_right hp.pos (by omega : 2 * m ≤ E)
  have hnat_lt : p ^ m + (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i)) + (ℓ - 1) * p ^ (2 * ℓ) +
      p ^ (2 * m) < p ^ (k - 2 * j) * d := by
    calc
      p ^ m + (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i)) + (ℓ - 1) * p ^ (2 * ℓ) + p ^ (2 * m)
          < 4 * p ^ E := by have := pow_pos hp.pos E; omega
      _ ≤ p ^ 2 * p ^ E := Nat.mul_le_mul_right _ (by nlinarith)
      _ = p ^ (2 * (m + ℓ)) := by rw [← pow_add, show 2 + E = 2 * (m + ℓ) by omega]
      _ ≤ p ^ (k - 2 * j) * d :=
          (Nat.pow_le_pow_right hp.pos (by omega : 2 * (m + ℓ) ≤ k - 2 * j)).trans
            (by simpa using Nat.mul_le_mul_left (p ^ (k - 2 * j)) hd1)
  have hcast_eq : (p : ℝ) ^ m + (∑ i ∈ Finset.Ico 1 ℓ, (p : ℝ) ^ (ℓ + i)) +
      ((ℓ : ℝ) - 1) * (p : ℝ) ^ (2 * ℓ) + (p : ℝ) ^ (2 * m) =
      ((p ^ m + (∑ i ∈ Finset.Ico 1 ℓ, p ^ (ℓ + i)) + (ℓ - 1) * p ^ (2 * ℓ) +
        p ^ (2 * m) : ℕ) : ℝ) := by
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  rw [hcast_eq]; exact_mod_cast hnat_lt

/-- Under the strengthened exponent bound `2 * (m + ℓ) + 2 * j ≤ k`, every complex root `θ` of
`example2Poly p ℓ j m k d ε` lies strictly outside the closed annulus `1 / p ≤ ‖θ‖ ≤ p ^ 2`. -/
theorem norm_lt_or_lt_norm_example2Poly_of_two_mul_j_le {p ℓ j m k d : ℕ} {ε : ℤ} (hp : p.Prime)
    (hℓ : 2 ≤ ℓ) (hj : ℓ < j) (hm : j + 1 ≤ m) (hk : 2 * (m + ℓ) + 2 * j ≤ k) (hd1 : 1 ≤ d)
    (hε : ε = 1 ∨ ε = -1) {θ : ℂ} (hθ : Polynomial.aeval θ (example2Poly p ℓ j m k d ε) = 0) :
    ‖θ‖ < 1 / (p : ℝ) ∨ (p : ℝ) ^ 2 < ‖θ‖ := by
  have hjm_lt : j < m := by omega
  have hdeg : (example2Poly p ℓ j m k d ε).natDegree = m := by
    refine natDegree_eq_of_coeff_ne_zero_of_forall_gt ?_ fun i hi ↦ ?_
    · simp [coeff_example2Poly hℓ hj hjm_lt, show m ≠ 0 by omega, show ¬ m < ℓ by omega,
        show m ≠ ℓ by omega, hjm_lt.ne']
    · simp [coeff_example2Poly hℓ hj hjm_lt, show i ≠ 0 by omega, show ¬ i < ℓ by omega,
        show i ≠ ℓ by omega, show i ≠ j by omega, hi.ne']
  have hp_pos_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rcases annulus_sep_bounds_of_le_pred hp (Nat.zero_le _) with ⟨hαβ, -, -⟩
  refine norm_lt_or_lt_norm_of_annulus_dom (α := 1 / (p : ℝ)) (β := (p : ℝ) ^ 2)
    (by positivity) hαβ (j := j) (by omega) ?_ hθ
  rw [hdeg]; exact annulus_dom_example2Poly_of_two_mul_j_le hp hℓ hj hm hk hd1 hε

/-- Repaired `ℓ = 1` quadrinomial family `(p^m - p) + X + ε p^(k + j) d X^j - X^m` in `ℤ[X]`,
where the exponent `k + j` ensures `|coeff j| * (1 / p)^j = p^k * d` at `α = 1 / p`. -/
@[nolint defsWithUnderscore]
noncomputable def example2RepairedPoly (p j m k d : ℕ) (ε : ℤ) : ℤ[X] :=
  C ((p : ℤ) ^ m - (p : ℤ)) + X + C (ε * (p : ℤ) ^ (k + j) * (d : ℤ)) * X ^ j - X ^ m

/-- Unfolding identity for `example2RepairedPoly`. -/
theorem example2RepairedPoly_def (p j m k d : ℕ) (ε : ℤ) :
    example2RepairedPoly p j m k d ε =
      C ((p : ℤ) ^ m - (p : ℤ)) + X + C (ε * (p : ℤ) ^ (k + j) * (d : ℤ)) * X ^ j - X ^ m := by rfl

/-- Pointwise evaluation formula for `example2RepairedPoly` at any integer argument `x`. -/
@[simp, grind =]
theorem eval_example2RepairedPoly (p j m k d : ℕ) (ε x : ℤ) :
    (example2RepairedPoly p j m k d ε).eval x =
      ((p : ℤ) ^ m - (p : ℤ)) + x + ε * (p : ℤ) ^ (k + j) * (d : ℤ) * x ^ j - x ^ m := by
  simp [example2RepairedPoly]

/-- For every prime `p`, integers `m ≥ 3`, `2 ≤ j ≤ m - 1`, `k ≥ 2 * m + 1`, `1 ≤ d ≤ p - 1`,
and sign `ε ∈ {1, -1}`, the repaired family `example2RepairedPoly p j m k d ε` is irreducible in
`ℤ[X]`, proved via `irreducible_of_annulus_prime_pow` at `ℓ = 1`, `α = 1 / p`, `β = p ^ 2`, and
`n = p`. -/
theorem irreducible_example2RepairedPoly {p j m k d : ℕ} {ε : ℤ} (hp : p.Prime) (hm : 3 ≤ m)
    (hj2 : 2 ≤ j) (hjm : j ≤ m - 1) (hk : 2 * m + 1 ≤ k) (hd1 : 1 ≤ d) (hdp : d ≤ p - 1)
    (hε : ε = 1 ∨ ε = -1) : Irreducible (example2RepairedPoly p j m k d ε) := by
  change Irreducible (quadrinomialAux p j m (k + j) d ε)
  set f := quadrinomialAux p j m (k + j) d ε
  have hjm_lt : j < m := by omega
  have hdeg : f.natDegree = m := natDegree_quadrinomialAux hj2 hjm_lt ε
  rcases annulus_sep_bounds_of_le_pred hp hdp with ⟨hαβ, hαn, hnβ⟩
  have hp_pos_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hfn : f.eval (p : ℤ) = (p : ℤ) ^ (k + j + j) * (d : ℤ) ∨
      f.eval (p : ℤ) = -((p : ℤ) ^ (k + j + j) * (d : ℤ)) := by
    rw [eval_quadrinomialAux_at_prime]; push_cast
    rcases hε with rfl | rfl <;> [left; right] <;> ring
  refine irreducible_of_annulus_prime_pow (isPrimitive_quadrinomialAux hj2 hjm_lt ε)
    (α := 1 / (p : ℝ)) (β := (p : ℝ) ^ 2) (j := j) (by positivity) hαβ (by omega)
    (annulus_dom_quadrinomialAux hp hm hj2 hjm_lt hk hd1 hε)
    (n := p) (d := d) (k := k + j + j) (ℓ := 1) (p := p) (by omega) (by omega) hp
    (Nat.not_dvd_of_pos_of_lt hd1 (by omega)) hαn hnβ hfn (Nat.coprime_one_right _) ?_ ?_
  · intro i hi
    rw [show i = 0 by omega, Polynomial.hasseDeriv_zero, LinearMap.id_apply,
      eval_quadrinomialAux_at_prime]; push_cast
    exact dvd_mul_of_dvd_right (dvd_mul_right ((p : ℤ) ^ (k + j + j)) (d : ℤ)) ε
  · intro _ hp_dvd
    rw [Polynomial.hasseDeriv_one] at hp_dvd
    have hsub := dvd_sub hp_dvd
      (dvd_derivative_quadrinomialAux_sub_one (p := p) (j := j) (m := m) (K := k + j) (d := d)
        hj2 hm ε)
    rw [sub_sub_cancel] at hsub; exact not_prime_dvd_of_dvd_one hp hsub

end Papers.arxiv_2309_08502
