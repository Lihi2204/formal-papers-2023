module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Avitabile, Sandro Mattarei, "The
   Artin-Hasse series and Laguerre polynomials modulo a prime", arXiv:2308.14736,
   https://arxiv.org/abs/2308.14736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.ZMod.Factorial
import Mathlib.NumberTheory.Wilson

/-!
# Stirling Numbers of the First Kind and Pochhammer Polynomials Modulo a Prime

This module establishes, in Lean with standard Lean axioms, the combinatorial and modular
identities for unsigned Stirling numbers of the first kind and rising/falling Pochhammer
polynomials required for expanding generalized Laguerre polynomials of degree $p - 1$ modulo a
prime $p$.

## Main declarations

- `Papers.arxiv_2308_14736.sum_range_stirlingFirst_mul_choose`,
  `Papers.arxiv_2308_14736.sum_Icc_stirlingFirst_mul_choose`: binomial convolution identity
  $\sum_{t=m}^{n} \genfrac{[}{]}{0pt}{}{n}{t} \binom{t}{m} =
  \genfrac{[}{]}{0pt}{}{n+1}{m+1}$ for unsigned Stirling numbers of the first kind.
- `Papers.arxiv_2308_14736.eval_add_one_ascPochhammer`,
  `Papers.arxiv_2308_14736.ascPochhammer_comp_X_pow_add_one`: monomial expansions of
  $(y + 1)^{\overline{n}}$ and $(X^p + 1)^{\overline{n}}$ over any commutative semiring via
  shifted unsigned Stirling numbers of the first kind.
- `Papers.arxiv_2308_14736.ascPochhammer_prime_zmod`,
  `Papers.arxiv_2308_14736.ascPochhammer_pred_prime_comp_X_add_one`: identities
  $X^{\overline{p}} = X^p - X$ and $(X + 1)^{\overline{p - 1}} = X^{p - 1} - 1$ in
  $(\mathbb{Z}/p\mathbb{Z})[X]$.
- `Papers.arxiv_2308_14736.stirlingFirst_prime`,
  `Papers.arxiv_2308_14736.neg_sum_range_stirlingFirst_prime_mul`: reduction of
  $\genfrac{[}{]}{0pt}{}{p}{k}$ modulo a prime $p$ and the resulting $k = 0$ Stirling-sum collapse
  for indices $r < p$.
- `Papers.arxiv_2308_14736.factorial_mul_factorial_sub_pred_prime`,
  `Papers.arxiv_2308_14736.inv_factorial_sub_pred_mul_inv_factorial_prime`,
  `Papers.arxiv_2308_14736.choose_pred_prime`,
  `Papers.arxiv_2308_14736.inv_factorial_mul_eval_descPochhammer_neg_sub_one`,
  `Papers.arxiv_2308_14736.C_inv_factorial_mul_descPochhammer_comp_neg_sub_one`: Wilson
  factorial reflection and falling-to-rising Pochhammer conversion modulo $p$ across all primes
  $p$ (including $p = 2$).

## Source correspondence

Formalizes the algebraic and combinatorial infrastructure of Marina Avitabile and Sandro Mattarei,
*The Artin-Hasse series and Laguerre polynomials modulo a prime* (`arXiv:2308.14736`, Section 3):

- Proof of Proposition 4 (rising-factorial binomial expansion and Stirling convolution):
  `Papers.arxiv_2308_14736.sum_range_stirlingFirst_mul_choose`,
  `Papers.arxiv_2308_14736.sum_Icc_stirlingFirst_mul_choose`,
  `Papers.arxiv_2308_14736.eval_add_one_ascPochhammer`,
  `Papers.arxiv_2308_14736.ascPochhammer_comp_X_pow_add_one`.
- Proof of Theorem 1 and Proposition 4 (mod-$p$ rising-factorial polynomial, prime-row
  Stirling numbers, and $k = 0$ coefficient collapse):
  `Papers.arxiv_2308_14736.ascPochhammer_prime_zmod`,
  `Papers.arxiv_2308_14736.ascPochhammer_pred_prime_comp_X_add_one`,
  `Papers.arxiv_2308_14736.stirlingFirst_prime`,
  `Papers.arxiv_2308_14736.neg_sum_range_stirlingFirst_prime_mul`.
- Proof of Proposition 4 (conversion of $\binom{-y - 1}{p - 1 - k} \frac{(-1)^k}{k!}$ to
  $(-1)^{k + 1} (y + 1)^{\overline{p - 1 - k}}$ modulo $p$):
  `Papers.arxiv_2308_14736.factorial_mul_factorial_sub_pred_prime`,
  `Papers.arxiv_2308_14736.inv_factorial_sub_pred_mul_inv_factorial_prime`,
  `Papers.arxiv_2308_14736.choose_pred_prime`,
  `Papers.arxiv_2308_14736.inv_factorial_mul_eval_descPochhammer_neg_sub_one`,
  `Papers.arxiv_2308_14736.C_inv_factorial_mul_descPochhammer_comp_neg_sub_one`.
-/

public section

namespace Papers.arxiv_2308_14736

open Polynomial

/-! ### Binomial convolution of unsigned Stirling numbers of the first kind -/

/-- Full-range binomial convolution identity
$\sum_{t=0}^{n} \genfrac{[}{]}{0pt}{}{n}{t} \binom{t}{m} = \genfrac{[}{]}{0pt}{}{n + 1}{m + 1}$
for unsigned Stirling numbers of the first kind and all $n, m \in \mathbb{N}$. -/
theorem sum_range_stirlingFirst_mul_choose (n m : ℕ) :
    ∑ t ∈ Finset.range (n + 1), Nat.stirlingFirst n t * t.choose m =
      Nat.stirlingFirst (n + 1) (m + 1) := by
  have hlhs : ((ascPochhammer ℕ n).comp (X + 1)).coeff m =
      ∑ t ∈ Finset.range (n + 1), Nat.stirlingFirst n t * t.choose m := by
    rw [ascPochhammer_eq_sum_C_stirlingFirst ℕ n, Polynomial.sum_comp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
    have hbinom : ∀ k j : ℕ, ((X + 1 : ℕ[X]) ^ k).coeff j = k.choose j := by
      intro k
      induction k with
      | zero =>
        intro j
        rw [pow_zero, ← C_1]
        cases j with
        | zero => rw [coeff_C_zero, Nat.choose_zero_right]
        | succ j => rw [coeff_C_succ, Nat.choose_eq_zero_of_lt (Nat.succ_pos j)]
      | succ k ih =>
        intro j
        rw [pow_succ, mul_add, mul_one, coeff_add]
        cases j with
        | zero =>
          rw [mul_coeff_zero, coeff_X_zero, mul_zero, zero_add, ih 0, Nat.choose_zero_right,
            Nat.choose_zero_right]
        | succ j =>
          rw [coeff_mul_X, ih j, ih (j + 1), Nat.choose_succ_succ]
    rw [hbinom t m, Nat.cast_id]
  have hrhs : (ascPochhammer ℕ (n + 1)).coeff (m + 1) =
      ((ascPochhammer ℕ n).comp (X + 1)).coeff m := by
    rw [ascPochhammer_succ_left, mul_comm, coeff_mul_X]
  rw [← hlhs, ← hrhs, coeff_ascPochhammer, Nat.cast_id]

/-- Binomial convolution identity
$\sum_{t=m}^{n} \genfrac{[}{]}{0pt}{}{n}{t} \binom{t}{m} = \genfrac{[}{]}{0pt}{}{n + 1}{m + 1}$
for unsigned Stirling numbers of the first kind and all $n, m \in \mathbb{N}$. -/
theorem sum_Icc_stirlingFirst_mul_choose (n m : ℕ) :
    ∑ t ∈ Finset.Icc m n, Nat.stirlingFirst n t * t.choose m =
      Nat.stirlingFirst (n + 1) (m + 1) := by
  rw [← sum_range_stirlingFirst_mul_choose n m]
  refine Finset.sum_subset (fun t ht ↦ ?_) fun t ht hnot ↦ ?_
  · rw [Finset.mem_Icc] at ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2)
  · have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have htm : t < m := by
      rw [Finset.mem_Icc, not_and_or] at hnot
      omega
    rw [Nat.choose_eq_zero_of_lt htm, mul_zero]

/-! ### Shifted rising Pochhammer expansions -/

private lemma ascPochhammer_comp_X_add_one {R : Type*} [Semiring R] (n : ℕ) :
    (ascPochhammer R n).comp (X + 1) =
      ∑ j ∈ Finset.range (n + 1), C (Nat.stirlingFirst (n + 1) (j + 1) : R) * X ^ j := by
  have hnat : (ascPochhammer ℕ n).comp (X + 1) =
      ∑ j ∈ Finset.range (n + 1), C (Nat.stirlingFirst (n + 1) (j + 1)) * (X : ℕ[X]) ^ j := by
    ext m
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range]
    have hcoeff : ((ascPochhammer ℕ n).comp (X + 1)).coeff m =
        Nat.stirlingFirst (n + 1) (m + 1) := by
      rw [← coeff_mul_X ((ascPochhammer ℕ n).comp (X + 1)) m, mul_comm,
        ← ascPochhammer_succ_left ℕ n, coeff_ascPochhammer, Nat.cast_id]
    rw [hcoeff]
    split_ifs with hm
    · rfl
    · exact Nat.stirlingFirst_eq_zero_of_lt (by omega)
  rw [← ascPochhammer_map (Nat.castRingHom R), ← Polynomial.map_X (Nat.castRingHom R),
    ← Polynomial.map_one (Nat.castRingHom R), ← Polynomial.map_add,
    ← Polynomial.map_comp, hnat, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Over any commutative semiring $R$, evaluating the rising Pochhammer polynomial
$X^{\overline{n}}$ at $y + 1$ yields $\sum_{j=0}^{n} \genfrac{[}{]}{0pt}{}{n + 1}{j + 1} y^j$. -/
theorem eval_add_one_ascPochhammer {R : Type*} [CommSemiring R] (n : ℕ) (y : R) :
    (ascPochhammer R n).eval (y + 1) =
      ∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst (n + 1) (j + 1) : R) * y ^ j := by
  have h := congrArg (Polynomial.eval y) (ascPochhammer_comp_X_add_one (R := R) n)
  simpa [eval_comp, eval_finsetSum] using h

/-- Over any commutative semiring $R$, composing the rising Pochhammer polynomial $X^{\overline{n}}$
with $X^p + 1$ yields $\sum_{j=0}^{n} \genfrac{[}{]}{0pt}{}{n + 1}{j + 1} X^{p j}$. -/
theorem ascPochhammer_comp_X_pow_add_one {R : Type*} [CommSemiring R] (n p : ℕ) :
    (ascPochhammer R n).comp (Polynomial.X ^ p + 1) =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (Nat.stirlingFirst (n + 1) (j + 1) : R) * Polynomial.X ^ (p * j) := by
  have hxp : (X ^ p + 1 : R[X]) = (X + 1 : R[X]).comp (X ^ p) := by simp
  rw [hxp, ← comp_assoc, ascPochhammer_comp_X_add_one, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]

/-! ### Prime-degree Pochhammer polynomials and Stirling numbers modulo `p` -/

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for a prime $p$, the rising Pochhammer polynomial of degree $p$
is $X^{\overline{p}} = X^p - X$. -/
theorem ascPochhammer_prime_zmod (p : ℕ) [Fact p.Prime] :
    ascPochhammer (ZMod p) p = Polynomial.X ^ p - Polynomial.X := by
  classical
  have hp : p.Prime := Fact.out
  set D : (ZMod p)[X] := ascPochhammer (ZMod p) p - (X ^ p - X)
  have hdeg : D.degree < p := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hgt
    · simp [D, coeff_ascPochhammer, Nat.stirlingFirst_self, coeff_X_pow, coeff_X, hp.ne_one.symm]
    · have hp2 : 2 ≤ p := hp.two_le
      have hne1 : 1 ≠ m := by omega
      simp [D, coeff_ascPochhammer, Nat.stirlingFirst_eq_zero_of_lt hgt, coeff_X_pow, coeff_X,
        hgt.ne', hne1]
  have hD : D = 0 := by
    by_contra hne
    have hndeg : D.natDegree < p := (natDegree_lt_iff_degree_lt hne).mpr hdeg
    have hroots : (Finset.univ : Finset (ZMod p)) ⊆ D.roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
      have hasc : (ascPochhammer (ZMod p) p).eval x = 0 := by
        have hx : -(((-x).val : ℕ) : ZMod p) = x := by
          rw [ZMod.natCast_zmod_val, neg_neg]
        rw [← hx]
        exact ascPochhammer_eval_neg_natCast_of_lt (ZMod.val_lt (-x))
      simp [D, hasc, ZMod.pow_card]
    have hcard : p ≤ D.natDegree := by
      calc
        p = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
        _ ≤ D.roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ Multiset.card D.roots := Multiset.toFinset_card_le D.roots
        _ ≤ D.natDegree := card_roots' D
    exact not_lt_of_ge hcard hndeg
  exact sub_eq_zero.mp hD

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for a prime $p$, composing $X^{\overline{p - 1}}$ with $X + 1$
gives $(X + 1)^{\overline{p - 1}} = X^{p - 1} - 1$. -/
theorem ascPochhammer_pred_prime_comp_X_add_one (p : ℕ) [Fact p.Prime] :
    (ascPochhammer (ZMod p) (p - 1)).comp (Polynomial.X + 1) =
      Polynomial.X ^ (p - 1) - 1 := by
  have hp : p.Prime := Fact.out
  apply mul_left_cancel₀ (X_ne_zero : (X : (ZMod p)[X]) ≠ 0)
  rw [← ascPochhammer_succ_left, Nat.sub_add_cancel hp.pos, ascPochhammer_prime_zmod, mul_sub,
    mul_one, ← pow_succ', Nat.sub_add_cancel hp.pos]

/-- Modulo a prime $p$, the unsigned Stirling number of the first kind $\genfrac{[}{]}{0pt}{}{p}{k}$
equals $1$ when $k = p$, $-1$ when $k = 1$, and $0$ otherwise. -/
theorem stirlingFirst_prime (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (Nat.stirlingFirst p k : ZMod p) =
      if k = p then 1 else if k = 1 then -1 else 0 := by
  have hp : p.Prime := Fact.out
  rw [← coeff_ascPochhammer (ZMod p) p k, ascPochhammer_prime_zmod, coeff_sub,
    coeff_X_pow, coeff_X]
  rcases eq_or_ne k p with rfl | hkp
  · simp [hp.ne_one.symm]
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp [hkp]
    · simp [hkp, hk1, hk1.symm]

/-- For a prime $p$, any sequence $c : \mathbb{N} \to \mathbb{Z}/p\mathbb{Z}$, and $r < p$, the
negated prime-row Stirling convolution $-\sum_{j=0}^{r} \genfrac{[}{]}{0pt}{}{p}{j + 1} c(r - j)$
equals $c(p - 1) - c(0)$ when $r = p - 1$ and $c(r)$ when $r < p - 1$. -/
theorem neg_sum_range_stirlingFirst_prime_mul (p : ℕ) [Fact p.Prime] (c : ℕ → ZMod p)
    {r : ℕ} (hr : r < p) :
    -∑ j ∈ Finset.range (r + 1), (Nat.stirlingFirst p (j + 1) : ZMod p) * c (r - j) =
      if r = p - 1 then c (p - 1) - c 0 else c r := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  rw [Finset.sum_range_succ']
  have h0 : (Nat.stirlingFirst p 1 : ZMod p) = -1 := by
    rw [stirlingFirst_prime]
    simp [hp.ne_one.symm]
  rw [Nat.sub_zero, h0]
  split_ifs with hrp
  · subst hrp
    have htail :
        ∑ k ∈ Finset.range (p - 1),
            (Nat.stirlingFirst p (k + 1 + 1) : ZMod p) * c (p - 1 - (k + 1)) = c 0 := by
      rw [Finset.sum_eq_single (p - 2)]
      · have hp2' : p - 2 + 1 + 1 = p := by omega
        have hsub : p - 1 - (p - 2 + 1) = 0 := by omega
        rw [hp2', hsub, stirlingFirst_prime]
        simp
      · intro k hk hne
        have hklt : k < p - 1 := Finset.mem_range.mp hk
        have hnep : k + 1 + 1 ≠ p := by omega
        have hne1 : k + 1 + 1 ≠ 1 := by omega
        rw [stirlingFirst_prime, ite_eq_right hnep, ite_eq_right hne1, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega : p - 2 < p - 1)) hnot
    rw [htail]
    ring
  · have htail :
        ∑ k ∈ Finset.range r,
            (Nat.stirlingFirst p (k + 1 + 1) : ZMod p) * c (r - (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt : k < r := Finset.mem_range.mp hk
      have hnep : k + 1 + 1 ≠ p := by omega
      have hne1 : k + 1 + 1 ≠ 1 := by omega
      rw [stirlingFirst_prime, ite_eq_right hnep, ite_eq_right hne1, zero_mul]
    rw [htail]
    ring

/-! ### Wilson factorial reflection and falling-to-rising Pochhammer conversion modulo `p` -/

/-- Wilson factorial reflection in $\mathbb{Z}/p\mathbb{Z}$: for a prime $p$ and $k < p$,
$k!\, (p - 1 - k)! = (-1)^{k + 1}$ in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem factorial_mul_factorial_sub_pred_prime (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p) :
    (k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p) = (-1 : ZMod p) ^ (k + 1) := by
  have hle : k ≤ p - 1 := Nat.le_sub_one_of_lt hk
  have hnat : (p - 1 - k).factorial * (p - 1).descFactorial k = (p - 1).factorial :=
    Nat.factorial_mul_descFactorial hle
  have hmod : ((p - 1 - k).factorial : ZMod p) * ((-1 : ZMod p) ^ k * (k.factorial : ZMod p)) =
      -1 := by
    rw [← ZMod.cast_descFactorial hk.le, ← Nat.cast_mul, hnat, ZMod.wilsons_lemma]
  calc
    (k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p)
        = ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) *
            ((k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p)) := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1 : ZMod p) ^ k *
          (((p - 1 - k).factorial : ZMod p) * ((-1 : ZMod p) ^ k * (k.factorial : ZMod p))) := by
        ring
    _ = (-1 : ZMod p) ^ (k + 1) := by
        rw [hmod, pow_succ]

/-- Inverse Wilson factorial reflection in $\mathbb{Z}/p\mathbb{Z}$: for a prime $p$ and $k < p$,
$((p - 1 - k)!)^{-1} (k!)^{-1} = (-1)^{k + 1}$ in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem inv_factorial_sub_pred_mul_inv_factorial_prime (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk : k < p) :
    ((p - 1 - k).factorial : ZMod p)⁻¹ * (k.factorial : ZMod p)⁻¹ = (-1 : ZMod p) ^ (k + 1) := by
  rw [mul_comm, ← mul_inv, factorial_mul_factorial_sub_pred_prime p hk, ← inv_pow, inv_neg, inv_one]

/-- Modulo a prime $p$, the binomial coefficient $\binom{p - 1}{k}$ equals $(-1)^k$ in
$\mathbb{Z}/p\mathbb{Z}$ for all $k < p$. -/
theorem choose_pred_prime (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p) :
    ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
  have hle : k ≤ p - 1 := Nat.le_sub_one_of_lt hk
  have hnat := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial hle)
  simp only [Nat.cast_mul, ZMod.wilsons_lemma, mul_assoc,
    factorial_mul_factorial_sub_pred_prime p hk] at hnat
  calc
    ((p - 1).choose k : ZMod p)
        = (((p - 1).choose k : ZMod p) * (-1 : ZMod p) ^ (k + 1)) * (-1 : ZMod p) ^ (k + 1) := by
          rw [mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    _ = -1 * (-1 : ZMod p) ^ (k + 1) := by rw [hnat]
    _ = (-1 : ZMod p) ^ k := by
        rw [pow_succ]
        ring

/-- Over any commutative $(\mathbb{Z}/p\mathbb{Z})$-algebra $R$ for a prime $p$, any $y \in R$, and
any $k < p$, the falling Pochhammer binomial factor at $-y - 1$ satisfies
$((p - 1 - k)!)^{-1} (-y - 1)^{\underline{p - 1 - k}} (-1)^k (k!)^{-1} =
(-1)^{k + 1} (y + 1)^{\overline{p - 1 - k}}$. -/
theorem inv_factorial_mul_eval_descPochhammer_neg_sub_one (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] [Algebra (ZMod p) R] (y : R) {k : ℕ} (hk : k < p) :
    algebraMap (ZMod p) R (((p - 1 - k).factorial : ZMod p)⁻¹) *
        (descPochhammer R (p - 1 - k)).eval (-y - 1) *
        algebraMap (ZMod p) R ((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) =
      (-1 : R) ^ (k + 1) * (ascPochhammer R (p - 1 - k)).eval (y + 1) := by
  have hp : p.Prime := Fact.out
  have hdesc : (descPochhammer R (p - 1 - k)).eval (-y - 1) =
      (-1 : R) ^ (p - 1 - k) * (ascPochhammer R (p - 1 - k)).eval (y + 1) := by
    have h := ascPochhammer_eval_neg_eq_descPochhammer R (-y - 1) (p - 1 - k)
    have hneg : -(-y - 1) = y + 1 := by ring
    rw [hneg] at h
    calc
      (descPochhammer R (p - 1 - k)).eval (-y - 1)
          = ((-1 : R) ^ (p - 1 - k) * (-1 : R) ^ (p - 1 - k)) *
              (descPochhammer R (p - 1 - k)).eval (-y - 1) := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      _ = (-1 : R) ^ (p - 1 - k) * (ascPochhammer R (p - 1 - k)).eval (y + 1) := by
          rw [mul_assoc, ← h]
  have hneg_alg : ∀ m : ℕ, (-1 : R) ^ m = algebraMap (ZMod p) R ((-1 : ZMod p) ^ m) := by
    intro m
    rw [map_pow, map_neg, map_one]
  have hpow_pred : (-1 : ZMod p) ^ (p - 1) = 1 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0))
    rw [← pow_succ', Nat.sub_add_cancel hp.pos, ZMod.pow_card, mul_one]
  have hscalar :
      (((p - 1 - k).factorial : ZMod p)⁻¹) * (-1 : ZMod p) ^ (p - 1 - k) *
          ((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) =
        (-1 : ZMod p) ^ (k + 1) := by
    have hsum : p - 1 - k + k = p - 1 := Nat.sub_add_cancel (Nat.le_sub_one_of_lt hk)
    calc
      (((p - 1 - k).factorial : ZMod p)⁻¹) * (-1 : ZMod p) ^ (p - 1 - k) *
            ((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹)
          = (((p - 1 - k).factorial : ZMod p)⁻¹ * (k.factorial : ZMod p)⁻¹) *
              ((-1 : ZMod p) ^ (p - 1 - k) * (-1 : ZMod p) ^ k) := by ring
      _ = (-1 : ZMod p) ^ (k + 1) * (-1 : ZMod p) ^ (p - 1) := by
          rw [inv_factorial_sub_pred_mul_inv_factorial_prime p hk, ← pow_add, hsum]
      _ = (-1 : ZMod p) ^ (k + 1) := by rw [hpow_pred, mul_one]
  rw [hdesc, hneg_alg (p - 1 - k), hneg_alg (k + 1)]
  calc
    algebraMap (ZMod p) R (((p - 1 - k).factorial : ZMod p)⁻¹) *
          (algebraMap (ZMod p) R ((-1 : ZMod p) ^ (p - 1 - k)) *
            (ascPochhammer R (p - 1 - k)).eval (y + 1)) *
          algebraMap (ZMod p) R ((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹)
        = (algebraMap (ZMod p) R (((p - 1 - k).factorial : ZMod p)⁻¹) *
            algebraMap (ZMod p) R ((-1 : ZMod p) ^ (p - 1 - k)) *
            algebraMap (ZMod p) R ((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹)) *
            (ascPochhammer R (p - 1 - k)).eval (y + 1) := by ring
    _ = algebraMap (ZMod p) R ((((p - 1 - k).factorial : ZMod p)⁻¹) *
          (-1 : ZMod p) ^ (p - 1 - k) *
          ((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹)) *
          (ascPochhammer R (p - 1 - k)).eval (y + 1) := by
        rw [← map_mul, ← map_mul]
    _ = algebraMap (ZMod p) R ((-1 : ZMod p) ^ (k + 1)) *
          (ascPochhammer R (p - 1 - k)).eval (y + 1) := by rw [hscalar]

/-- Polynomial composition version of `inv_factorial_mul_eval_descPochhammer_neg_sub_one` in
$(\mathbb{Z}/p\mathbb{Z})[X]$ for a prime $p$, $q \in (\mathbb{Z}/p\mathbb{Z})[X]$, and $k < p$. -/
theorem C_inv_factorial_mul_descPochhammer_comp_neg_sub_one (p : ℕ) [Fact p.Prime]
    (q : (ZMod p)[X]) {k : ℕ} (hk : k < p) :
    Polynomial.C (((p - 1 - k).factorial : ZMod p)⁻¹) *
        (descPochhammer (ZMod p) (p - 1 - k)).comp (-q - 1) *
        Polynomial.C ((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) =
      (-1 : (ZMod p)[X]) ^ (k + 1) * (ascPochhammer (ZMod p) (p - 1 - k)).comp (q + 1) := by
  have h := inv_factorial_mul_eval_descPochhammer_neg_sub_one p (R := (ZMod p)[X]) q hk
  have hdesc : (descPochhammer (ZMod p)[X] (p - 1 - k)).eval (-q - 1) =
      (descPochhammer (ZMod p) (p - 1 - k)).comp (-q - 1) := by
    rw [← descPochhammer_map (C : ZMod p →+* (ZMod p)[X]), eval_map, comp_eq_aeval, aeval_def,
      algebraMap_eq]
  have hasc : (ascPochhammer (ZMod p)[X] (p - 1 - k)).eval (q + 1) =
      (ascPochhammer (ZMod p) (p - 1 - k)).comp (q + 1) := by
    rw [← ascPochhammer_map (C : ZMod p →+* (ZMod p)[X]), eval_map, comp_eq_aeval, aeval_def,
      algebraMap_eq]
  rw [algebraMap_eq, hdesc, hasc] at h
  exact h

end Papers.arxiv_2308_14736
