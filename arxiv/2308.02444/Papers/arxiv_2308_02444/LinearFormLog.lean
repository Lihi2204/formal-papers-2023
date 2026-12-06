module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Stewart, "On sequences of integers
   with small prime factors", arXiv:2308.02444, https://arxiv.org/abs/2308.02444. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.AbcConjecture

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat

/-!
# Rational Heights, Linear Forms in Logarithms, and the abc Conjecture

This module formalizes the preliminary height characterizations, linear-form-in-logarithms lower
bounds, and the pairwise-coprime positive-integer formulation of the $abc$ conjecture from
Section 2 (together with the prime linear-form corollary used in Section 3) of C. L. Stewart,
*On sequences of integers with small prime factors* (`arXiv:2308.02444`).

The linear-form lower bounds (`Rat.exists_linearForm_log_lower_bound` and
`Nat.exists_prime_linearForm_log_lower_bound`) deduce Stewart's rational and prime logarithm
estimates from Matveev's explicit lower bound (`PaperLib.Real.matveev_linearForm_log`); all other
results in this module are proved under standard Lean axioms.

## Main declarations

- `Rat.mulHeight₁_eq_max_of_coprime`: for coprime integers $a, b$ with $b > 0$, the multiplicative
  height `Height.mulHeight₁ ((a : ℚ) / b)` equals $\max(\lvert a \rvert, \lvert b \rvert)$.
- `Rat.abs_log_le_log_mulHeight₁`: for $\alpha \in \mathbb{Q}$ with $\alpha > 0$,
  $\lvert \log \alpha \rvert \le \log H(\alpha)$.
- `Nat.linearIndependent_rat_log_prime`: the real logarithms $\log p_1, \dots, \log p_n$ of
  distinct primes are linearly independent over $\mathbb{Q}$.
- `Rat.exists_linearForm_log_lower_bound`: universal positive constant $c_0 > 0$ such that any
  $\mathbb{Q}$-linearly independent tuple of logarithms of positive rationals $\alpha_1, \dots,
  \alpha_n$ with heights bounded by $A_i \ge 3$ and nonzero integer coefficients $\lvert b_i \rvert
  \le B$ ($B \ge 3$) satisfies $\log \lvert \sum_i b_i \log \alpha_i \rvert > -c_0^n \bigl(\prod_i
  \log A_i\bigr) \log B$.
- `Nat.exists_prime_linearForm_log_lower_bound`: prime-base specialization for distinct primes
  $p_1, \dots, p_r$ and integer exponents $l_1, \dots, l_r$ (not all zero, allowing zero entries
  and $p_j = 2$) bounded by $B \ge 3$.
- `TauCeti.abcConjecture_iff_pairwise_coprime_pos`: equivalence between `TauCeti.AbcConjecture`
  and the formulation in terms of pairwise coprime positive integers $x + y = z$ and the squarefree
  radical $G = \prod_{p \mid x y z} p$.

## Source correspondence

- Section 2, rational height definition (lines 191–194): `Rat.mulHeight₁_eq_max_of_coprime`,
  `Rat.abs_log_le_log_mulHeight₁`.
- Section 2, Lemma 3 (`\label{lem 1}`, lines 195–208): `Rat.exists_linearForm_log_lower_bound`.
- Section 3, prime linear-form step (`\label{12}`, lines 253–265):
  `Nat.linearIndependent_rat_log_prime`, `Nat.exists_prime_linearForm_log_lower_bound`.
- Section 2, Conjecture 5 (`\label{con}`, lines 223–238):
  `TauCeti.abcConjecture_iff_pairwise_coprime_pos`.

## Formalization notes

None.
-/

public section

namespace Rat

/-- For coprime integers `a` and `b` with `0 < b`, the multiplicative height of `(a : ℚ) / b`
equals `max |(a : ℝ)| |(b : ℝ)|`. -/
theorem mulHeight₁_eq_max_of_coprime {a b : ℤ} (hab : IsCoprime a b) (hb : 0 < b) :
    Height.mulHeight₁ ((a : ℚ) / b) = max |(a : ℝ)| |(b : ℝ)| := by
  have hcop : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_nat_coprime.mp hab
  have hnum : ((a : ℚ) / b).num = a := num_div_eq_of_coprime hb hcop
  have hden : (((a : ℚ) / b).den : ℤ) = b := den_div_eq_of_coprime hb hcop
  have hb_pos : (0 : ℝ) < b := Int.cast_pos.mpr hb
  have hb_eq : (((a : ℚ) / b).den : ℝ) = |(b : ℝ)| := by
    rw [show (((a : ℚ) / b).den : ℝ) = ((((a : ℚ) / b).den : ℤ) : ℝ) by norm_cast,
      hden, abs_of_pos hb_pos]
  rw [mulHeight₁_eq_max, hnum, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, hb_eq]

/-- For every positive rational number `α`, the absolute value of `log α` is bounded above by the
logarithm of its multiplicative height `Height.mulHeight₁ α`. -/
theorem abs_log_le_log_mulHeight₁ {α : ℚ} (hα : 0 < α) :
    |Real.log (α : ℝ)| ≤ Real.log (Height.mulHeight₁ α) := by
  have hnum_pos : 0 < α.num := Rat.num_pos.mpr hα
  have hnum_ge : (1 : ℝ) ≤ (α.num : ℝ) := by exact_mod_cast hnum_pos
  have hden_ge : (1 : ℝ) ≤ (α.den : ℝ) := by exact_mod_cast α.den_pos
  have hnum_le : (α.num : ℝ) ≤ Height.mulHeight₁ α := by
    rw [mulHeight₁_eq_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs,
      abs_of_pos (by linarith : (0 : ℝ) < α.num)]
    exact le_max_left _ _
  have hden_le : (α.den : ℝ) ≤ Height.mulHeight₁ α := den_le_mulHeight₁ α
  have hlog_num_nn : 0 ≤ Real.log (α.num : ℝ) := Real.log_nonneg hnum_ge
  have hlog_den_nn : 0 ≤ Real.log (α.den : ℝ) := Real.log_nonneg hden_ge
  have hlog_num_le : Real.log (α.num : ℝ) ≤ Real.log (Height.mulHeight₁ α) :=
    Real.log_le_log (by linarith) hnum_le
  have hlog_den_le : Real.log (α.den : ℝ) ≤ Real.log (Height.mulHeight₁ α) :=
    Real.log_le_log (by linarith) hden_le
  rw [Rat.cast_def, Real.log_div (by linarith) (by linarith), abs_le]
  constructor <;> linarith

end Rat

namespace Nat

private lemma prod_prime_pow_factorization {n : ℕ} {p : Fin n → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (u : Fin n → ℕ) (k : Fin n) :
    (∏ i : Fin n, p i ^ u i).factorization (p k) = u k := by
  rw [Nat.factorization_prod_apply fun i _ ↦ pow_ne_zero (u i) (hp i).ne_zero]
  rw [Finset.sum_eq_single k]
  · exact Nat.factorization_pow_self (hp k)
  · intro i _ hik
    have hp_ne : p i ≠ p k := fun h ↦ hik (hinj h)
    rw [Nat.factorization_pow, Finsupp.smul_apply, (hp i).factorization,
      Finsupp.single_eq_of_ne hp_ne.symm, smul_eq_mul, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma int_linearForm_log_prime_eq_zero {n : ℕ} {p : Fin n → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {b : Fin n → ℤ}
    (hsum : ∑ i : Fin n, (b i : ℝ) * Real.log (p i : ℝ) = 0) :
    ∀ i, b i = 0 := by
  let u : Fin n → ℕ := fun i ↦ (b i).toNat
  let v : Fin n → ℕ := fun i ↦ (-b i).toNat
  have hbuv : ∀ i : Fin n, b i = (u i : ℤ) - (v i : ℤ) := by
    intro i; dsimp [u, v]; omega
  have hsum_eq :
      ∑ i : Fin n, (u i : ℝ) * Real.log (p i : ℝ) =
        ∑ i : Fin n, (v i : ℝ) * Real.log (p i : ℝ) := by
    have hsub :
        (∑ i : Fin n, (u i : ℝ) * Real.log (p i : ℝ)) -
          (∑ i : Fin n, (v i : ℝ) * Real.log (p i : ℝ)) =
            ∑ i : Fin n, (b i : ℝ) * Real.log (p i : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hbuv i, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul]
    linarith
  have hexp_pow : ∀ w : Fin n → ℕ,
      Real.exp (∑ i : Fin n, (w i : ℝ) * Real.log (p i : ℝ)) =
        ((∏ i : Fin n, p i ^ w i : ℕ) : ℝ) := by
    intro w
    rw [Real.exp_sum, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp_pos : (0 : ℝ) < (p i : ℝ) := Nat.cast_pos.mpr (hp i).pos
    rw [mul_comm, Real.exp_mul, Real.exp_log hp_pos, Real.rpow_natCast, Nat.cast_pow]
  have hprod_real :
      ((∏ i : Fin n, p i ^ u i : ℕ) : ℝ) = ((∏ i : Fin n, p i ^ v i : ℕ) : ℝ) := by
    rw [← hexp_pow u, ← hexp_pow v, hsum_eq]
  have hprod_nat : ∏ i : Fin n, p i ^ u i = ∏ i : Fin n, p i ^ v i :=
    Nat.cast_injective hprod_real
  intro k
  have huk_vk : u k = v k := by
    have hf := congrArg (fun m : ℕ ↦ m.factorization (p k)) hprod_nat
    rwa [prod_prime_pow_factorization hp hinj u k,
      prod_prime_pow_factorization hp hinj v k] at hf
  have hbk := hbuv k
  rw [huk_vk, sub_self] at hbk
  exact hbk

/-- The real logarithms `log (p i)` of an injective family of prime numbers `p : Fin n → ℕ` are
linearly independent over `ℚ`. -/
theorem linearIndependent_rat_log_prime
    {n : ℕ} {p : Fin n → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun i : Fin n ↦ Real.log (p i : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let D : ℕ := ∏ j : Fin n, (c j).den
  let b : Fin n → ℤ := fun k ↦
    (c k).num * ∏ j ∈ Finset.univ.erase k, ((c j).den : ℤ)
  have hb_eq : ∀ k : Fin n, (b k : ℝ) = (D : ℝ) * (c k : ℝ) := by
    intro k
    have hD_split :
        (D : ℝ) = ((c k).den : ℝ) * ∏ j ∈ Finset.univ.erase k, ((c j).den : ℝ) := by
      dsimp [D]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (c j).den) (Finset.mem_univ k)]
      push_cast
      rfl
    have hden_ne : ((c k).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c k).den_nz
    rw [hD_split, Rat.cast_def]
    dsimp [b]
    push_cast
    field_simp [hden_ne]
  have hb_sum : ∑ k : Fin n, (b k : ℝ) * Real.log (p k : ℝ) = 0 := by
    have hc' : ∑ k : Fin n, (c k : ℝ) * Real.log (p k : ℝ) = 0 := by
      simpa [Rat.smul_def] using hc
    calc ∑ k : Fin n, (b k : ℝ) * Real.log (p k : ℝ)
        = ∑ k : Fin n, (D : ℝ) * ((c k : ℝ) * Real.log (p k : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hb_eq k, mul_assoc]
      _ = (D : ℝ) * ∑ k : Fin n, (c k : ℝ) * Real.log (p k : ℝ) :=
            (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hc', mul_zero]
  have hbi : b i = 0 := int_linearForm_log_prime_eq_zero hp hinj hb_sum i
  dsimp [b] at hbi
  have hprod_ne : (∏ j ∈ Finset.univ.erase i, ((c j).den : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Int.natCast_ne_zero.mpr (c j).den_nz
  have hnum_zero : (c i).num = 0 :=
    (_root_.mul_eq_zero.mp hbi).resolve_right hprod_ne
  exact Rat.num_eq_zero.mp hnum_zero

end Nat

namespace Rat

private lemma one_lt_log_three : 1 < Real.log 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1 / 6 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h1 6
  rw [← Real.exp_nat_mul] at h6
  have hexp_neg : Real.exp ((6 : ℕ) * (-1 / 6 : ℝ)) = Real.exp (-1) := by ring_nf
  rw [hexp_neg] at h6
  have hmul : (5 / 6 : ℝ) ^ 6 * Real.exp 1 ≤ 1 := by
    calc (5 / 6 : ℝ) ^ 6 * Real.exp 1
        ≤ Real.exp (-1) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right h6 (Real.exp_pos 1).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hexp_lt3 : Real.exp 1 < 3 := by
    have hnum : (1 : ℝ) < (5 / 6 : ℝ) ^ 6 * 3 := by norm_num
    nlinarith
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp_lt3

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hsq : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h1 2
  rw [← Real.exp_nat_mul] at hsq
  have h2e : (2 : ℝ) < Real.exp 1 := by norm_num at hsq; linarith
  rw [← Real.log_exp 1]
  exact Real.log_lt_log zero_lt_two h2e

private lemma abs_exp_sub_one_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  rcases le_or_gt x 0 with hx0 | hx0
  · have hexp_le1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx0
    have h1x : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hx0]
    linarith
  · have hx_half : x ≤ 1 / 2 := (le_abs_self x).trans hx
    have hexp_ge1 : 1 ≤ Real.exp x := Real.one_le_exp hx0.le
    have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      calc (1 - x) * Real.exp x
          ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_half_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hm : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
        calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
            ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      linarith
    have hexp_le2 : Real.exp x ≤ 2 :=
      (Real.exp_le_exp.mpr hx_half).trans hexp_half_le2
    rw [abs_of_nonneg (by linarith), abs_of_pos hx0]
    nlinarith

private lemma matveevLowerBoundRHS_one_add_one_le {n : ℕ} (hn : 1 ≤ n) {A : Fin n → ℝ}
    (hprod_ge1 : 1 ≤ ∏ i : Fin n, Real.log (A i)) {B : ℝ} (hlogB_ge1 : 1 ≤ Real.log B) :
    PaperLib.Real.matveevLowerBoundRHS n 1 B (fun i ↦ Real.log (A i)) + 1 ≤
      (76800000 : ℝ) ^ n * (∏ i : Fin n, Real.log (A i)) * Real.log B := by
  rw [PaperLib.Real.matveevLowerBoundRHS_def]
  simp only [Nat.cast_one, one_pow, mul_one, Real.log_one, add_zero]
  have hn_rpow : (n : ℝ) ^ (4.5 : ℝ) ≤ (32 : ℝ) ^ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hr1 : (n : ℝ) ^ (4.5 : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hr2 : (n : ℝ) ^ (5 : ℝ) = (n : ℝ) ^ (5 : ℕ) := Real.rpow_natCast (n : ℝ) 5
    have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (n : ℝ) ^ (4.5 : ℝ)
        ≤ (n : ℝ) ^ (5 : ℕ) := hr1.trans_eq hr2
      _ ≤ ((2 : ℝ) ^ n) ^ (5 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg n) hn2 5
      _ = (32 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h30_n : 1.4 * (30 : ℝ) ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) ≤ 37800 * (960 : ℝ) ^ n := by
    calc 1.4 * (30 : ℝ) ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ)
        = 37800 * (30 : ℝ) ^ n * (n : ℝ) ^ (4.5 : ℝ) := by rw [pow_add]; ring
      _ ≤ 37800 * (30 : ℝ) ^ n * (32 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hn_rpow (by positivity)
      _ = 37800 * (960 : ℝ) ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
  have h1logB : 1 + Real.log B ≤ 2 * Real.log B := by linarith
  have hprod_nn : 0 ≤ ∏ i : Fin n, Real.log (A i) := by linarith
  have hM_le :
      1.4 * (30 : ℝ) ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) *
          (∏ i : Fin n, Real.log (A i)) ≤
        75600 * (960 : ℝ) ^ n * (∏ i : Fin n, Real.log (A i)) * Real.log B := by
    have hstep := mul_le_mul h30_n h1logB (by linarith) (by positivity)
    have hstep2 := mul_le_mul_of_nonneg_right hstep hprod_nn
    linarith
  have hcoef : 75600 * (960 : ℝ) ^ n + 1 ≤ (76800000 : ℝ) ^ n := by
    have h960_ge1 : (1 : ℝ) ≤ (960 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h80000 : (75601 : ℝ) ≤ (80000 : ℝ) ^ n := by
      calc (75601 : ℝ) ≤ 80000 := by norm_num
        _ = (80000 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (80000 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    calc 75600 * (960 : ℝ) ^ n + 1
        ≤ 75601 * (960 : ℝ) ^ n := by linarith
      _ ≤ (80000 : ℝ) ^ n * (960 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right h80000 (by positivity)
      _ = (76800000 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hprod_B_ge1 : 1 ≤ (∏ i : Fin n, Real.log (A i)) * Real.log B :=
    one_le_mul_of_one_le_of_one_le hprod_ge1 hlogB_ge1
  calc 1.4 * (30 : ℝ) ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) *
          (∏ i : Fin n, Real.log (A i)) + 1
      ≤ 75600 * (960 : ℝ) ^ n * (∏ i : Fin n, Real.log (A i)) * Real.log B +
          1 * ((∏ i : Fin n, Real.log (A i)) * Real.log B) := by linarith
    _ = (75600 * (960 : ℝ) ^ n + 1) * ((∏ i : Fin n, Real.log (A i)) * Real.log B) := by ring
    _ ≤ (76800000 : ℝ) ^ n * ((∏ i : Fin n, Real.log (A i)) * Real.log B) :=
        mul_le_mul_of_nonneg_right hcoef (by linarith)
    _ = (76800000 : ℝ) ^ n * (∏ i : Fin n, Real.log (A i)) * Real.log B := by ring

/-- Universal lower bound for a linear form in logarithms of positive rational numbers: there
exists an absolute constant `c₀ > 0` such that whenever `1 ≤ n`, `α : Fin n → ℚ` are positive
rationals with multiplicative heights bounded by `A i ≥ 3` whose real logarithms are `ℚ`-linearly
independent, and `b : Fin n → ℤ` are nonzero integers with `|(b i : ℝ)| ≤ B` and `3 ≤ B`,
`-c₀ ^ n * (∏ i, log (A i)) * log B < log |∑ i, b i * log (α i)|`. -/
theorem exists_linearForm_log_lower_bound :
    ∃ c₀ > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∀ (α : Fin n → ℚ) (A : Fin n → ℝ) (b : Fin n → ℤ) (B : ℝ),
        (∀ i, 0 < α i) →
        (∀ i, Height.mulHeight₁ (α i) ≤ A i) →
        (∀ i, 3 ≤ A i) →
        LinearIndependent ℚ (fun i : Fin n ↦ Real.log (α i : ℝ)) →
        (∀ i, b i ≠ 0) →
        (∀ i, |(b i : ℝ)| ≤ B) →
        3 ≤ B →
        -c₀ ^ n * (∏ i, Real.log (A i)) * Real.log B <
          Real.log |∑ i, (b i : ℝ) * Real.log (α i : ℝ)| := by
  refine ⟨76800000, by norm_num, fun {n} hn α A b B hα hHA hA3 hlin hb_ne hbB hB3 ↦ ?_⟩
  set Λ : ℝ := ∑ i : Fin n, (b i : ℝ) * Real.log (α i : ℝ)
  have hlog3 : 1 < Real.log 3 := one_lt_log_three
  have hlogA_gt1 : ∀ i : Fin n, 1 < Real.log (A i) := fun i ↦
    hlog3.trans_le (Real.log_le_log (by norm_num) (hA3 i))
  have hlogB_gt1 : 1 < Real.log B :=
    hlog3.trans_le (Real.log_le_log (by norm_num) hB3)
  have hprod_ge1 : 1 ≤ ∏ i : Fin n, Real.log (A i) := by
    rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin n)))]
    gcongr with i
    exact (hlogA_gt1 i).le
  rcases le_or_gt (1 / 2 : ℝ) |Λ| with hΛ_big | hΛ_small
  · have hlog_ge : -1 < Real.log |Λ| := by
      have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log |Λ| := Real.log_le_log (by norm_num) hΛ_big
      rw [one_div, Real.log_inv] at h1
      linarith [log_two_lt_one]
    have hpow_ge : (76800000 : ℝ) ≤ (76800000 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 76800000) hn
    have hprod_B_ge1 : 1 ≤ (∏ i : Fin n, Real.log (A i)) * Real.log B :=
      one_le_mul_of_one_le_of_one_le hprod_ge1 hlogB_gt1.le
    have hC_gt1 : 1 < (76800000 : ℝ) ^ n * (∏ i : Fin n, Real.log (A i)) * Real.log B := by
      calc (1 : ℝ) < 76800000 * 1 := by norm_num
        _ ≤ (76800000 : ℝ) ^ n * ((∏ i : Fin n, Real.log (A i)) * Real.log B) :=
            mul_le_mul hpow_ge hprod_B_ge1 zero_le_one (by positivity)
        _ = (76800000 : ℝ) ^ n * (∏ i : Fin n, Real.log (A i)) * Real.log B := by ring
    linarith
  · have hΛ_ne : Λ ≠ 0 := by
      intro hΛ0
      let i₀ : Fin n := ⟨0, by omega⟩
      have hlin' : ∑ i : Fin n, (b i : ℚ) • Real.log (α i : ℝ) = 0 := by
        simpa [Λ, Rat.smul_def] using hΛ0
      have hbi0 : (b i₀ : ℚ) = 0 :=
        Fintype.linearIndependent_iff.mp hlin (fun i ↦ (b i : ℚ)) hlin' i₀
      exact hb_ne i₀ (Int.cast_eq_zero.mp hbi0)
    let E : IntermediateField ℚ ℝ := ⊥
    let γ : Fin n → E := fun i ↦ algebraMap ℚ E (α i)
    have hγ_coe : ∀ i : Fin n, (γ i : ℝ) = (α i : ℝ) := fun i ↦ by
      change E.val (algebraMap ℚ E (α i)) = (α i : ℝ)
      simp
    have hγ_pos : ∀ i : Fin n, 0 < (γ i : ℝ) := fun i ↦ by
      rw [hγ_coe i]
      exact Rat.cast_pos.mpr (hα i)
    have hform_eq : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) = Real.exp Λ - 1 := by
      rw [PaperLib.Real.mulLinearFormSubOne_eq_exp_sub_one b hγ_pos]
      simp_rw [hγ_coe]
      rfl
    have hform_ne : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0 := by
      rw [hform_eq, sub_ne_zero, ne_eq, Real.exp_eq_one_iff]
      exact hΛ_ne
    have hfinrank : Module.finrank ℚ E = 1 := IntermediateField.finrank_bot
    have hA_bound : ∀ i : Fin n,
        max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
          (max |Real.log (γ i : ℝ)| 0.16) ≤ Real.log (A i) := by
      intro i
      rw [hfinrank, Nat.cast_one, one_mul, hγ_coe i, NumberField.absLogHeight₁_ratCast,
        Height.logHeight₁_eq_log_mulHeight₁]
      have hlogH_le : Real.log (Height.mulHeight₁ (α i)) ≤ Real.log (A i) :=
        Real.log_le_log (Height.mulHeight₁_pos (α i)) (hHA i)
      refine max_le hlogH_le (max_le ?_ ?_)
      · exact (abs_log_le_log_mulHeight₁ (hα i)).trans hlogH_le
      · linarith [hlogA_gt1 i]
    have hmat := PaperLib.Real.matveev_linearForm_log hn E γ b B (fun i ↦ Real.log (A i))
      hγ_pos hb_ne hform_ne hbB hA_bound
    rw [hfinrank, hform_eq] at hmat
    have habs_le : |Real.exp Λ - 1| ≤ 2 * |Λ| :=
      abs_exp_sub_one_le_two_mul_abs hΛ_small.le
    have hlog_upper : Real.log |Real.exp Λ - 1| < 1 + Real.log |Λ| := by
      have hexp_ne : Real.exp Λ - 1 ≠ 0 := by rwa [← hform_eq]
      calc Real.log |Real.exp Λ - 1|
          ≤ Real.log (2 * |Λ|) := Real.log_le_log (abs_pos.mpr hexp_ne) habs_le
        _ = Real.log 2 + Real.log |Λ| :=
            Real.log_mul two_ne_zero (abs_pos.mpr hΛ_ne).ne'
        _ < 1 + Real.log |Λ| := by linarith [log_two_lt_one]
    have hM_bound := matveevLowerBoundRHS_one_add_one_le hn hprod_ge1 hlogB_gt1.le
    linarith

end Rat

namespace Nat

/-- Prime-base linear-form-in-logarithms lower bound: there exists an absolute constant `c₃ > 1`
such that for any `1 ≤ r`, any injective family of primes `p : Fin r → ℕ`, any integer exponent
tuple `l : Fin r → ℤ` with at least one nonzero entry and `|(l j : ℝ)| ≤ B` (`3 ≤ B`),
`-c₃ ^ r * (∏ j, log (p j)) * log B < log |∑ j, l j * log (p j)|`. -/
theorem exists_prime_linearForm_log_lower_bound :
    ∃ c₃ > 1, ∀ {r : ℕ}, 1 ≤ r →
      ∀ (p : Fin r → ℕ) (l : Fin r → ℤ) (B : ℝ),
        (∀ j, (p j).Prime) →
        Function.Injective p →
        (∃ j, l j ≠ 0) →
        (∀ j, |(l j : ℝ)| ≤ B) →
        3 ≤ B →
        -c₃ ^ r * (∏ j, Real.log (p j : ℝ)) * Real.log B <
          Real.log |∑ j, (l j : ℝ) * Real.log (p j : ℝ)| := by
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := Rat.exists_linearForm_log_lower_bound
  let c₃ : ℝ := 2 * max c₀ 1
  have hc₃_gt1 : 1 < c₃ := by
    have h1 : (1 : ℝ) ≤ max c₀ 1 := le_max_right c₀ 1
    dsimp [c₃]
    linarith
  refine ⟨c₃, hc₃_gt1, fun {r} _ p l B hp hinj hl_ne hlB hB3 ↦ ?_⟩
  let S : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ l j ≠ 0
  obtain ⟨j₀, hj₀⟩ := hl_ne
  have hS_nonempty : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hS_card_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_nonempty
  have hS_card_le : S.card ≤ r := by simpa using S.card_le_univ
  let e : Fin S.card ↪o Fin r := S.orderEmbOfFin rfl
  let α' : Fin S.card → ℚ := fun k ↦ (p (e k) : ℚ)
  let A' : Fin S.card → ℝ := fun k ↦ max (p (e k) : ℝ) 3
  let b' : Fin S.card → ℤ := fun k ↦ l (e k)
  have hα'_pos : ∀ k : Fin S.card, 0 < α' k := fun k ↦
    Nat.cast_pos.mpr (hp (e k)).pos
  have hHA' : ∀ k : Fin S.card, Height.mulHeight₁ (α' k) ≤ A' k := by
    intro k
    have : NeZero (p (e k)) := ⟨(hp (e k)).ne_zero⟩
    rw [show α' k = ((p (e k) : ℕ) : ℚ) from rfl, Rat.mulHeight₁_natCast]
    exact le_max_left _ _
  have hA'3 : ∀ k : Fin S.card, 3 ≤ A' k := fun k ↦ le_max_right _ _
  have hlin' : LinearIndependent ℚ (fun k : Fin S.card ↦ Real.log (α' k : ℝ)) := by
    have hp' : ∀ k : Fin S.card, (p (e k)).Prime := fun k ↦ hp (e k)
    have hinj' : Function.Injective (fun k : Fin S.card ↦ p (e k)) := hinj.comp e.injective
    simpa [α'] using linearIndependent_rat_log_prime hp' hinj'
  have hb'_ne : ∀ k : Fin S.card, b' k ≠ 0 := fun k ↦
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl k)).2
  have hb'B : ∀ k : Fin S.card, |(b' k : ℝ)| ≤ B := fun k ↦ hlB (e k)
  have hlow := hc₀_bound hS_card_pos α' A' b' B hα'_pos hHA' hA'3 hlin' hb'_ne hb'B hB3
  have hmap_S : Finset.univ.map e.toEmbedding = S := by ext; simp [e]
  have hsum_eq :
      (∑ k : Fin S.card, (b' k : ℝ) * Real.log (α' k : ℝ)) =
        ∑ j : Fin r, (l j : ℝ) * Real.log (p j : ℝ) := by
    have h1 :
        (∑ k : Fin S.card, (b' k : ℝ) * Real.log (α' k : ℝ)) =
          ∑ j ∈ S, (l j : ℝ) * Real.log (p j : ℝ) := by
      conv_rhs => rw [← hmap_S, Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [b', α']
    rw [h1]
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
    have hlj : l j = 0 := by
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    simp [hlj]
  have hlog4_gt1 : 1 ≤ 2 * Real.log 2 := by
    have hlog34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Rat.one_lt_log_three]
  have h2log_ge1 : ∀ j : Fin r, 1 ≤ 2 * Real.log (p j : ℝ) := by
    intro j
    have hp2 : (2 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast (hp j).two_le
    have hlog2_le : Real.log 2 ≤ Real.log (p j : ℝ) := Real.log_le_log zero_lt_two hp2
    linarith
  have hlog_max_le : ∀ j : Fin r, Real.log (max (p j : ℝ) 3) ≤ 2 * Real.log (p j : ℝ) := by
    intro j
    rcases le_or_gt 3 (p j) with hp3 | hp3
    · have hp3' : (3 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast hp3
      rw [max_eq_left hp3']
      have hnn : 0 ≤ Real.log (p j : ℝ) := Real.log_nonneg (by linarith)
      linarith
    · have hp2 : p j = 2 := by
        have h2 := (hp j).two_le
        omega
      rw [hp2, Nat.cast_ofNat, max_eq_right (by norm_num : (2 : ℝ) ≤ 3)]
      have hlog34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith
  have hprod_le :
      (∏ k : Fin S.card, Real.log (A' k)) ≤ 2 ^ r * ∏ j : Fin r, Real.log (p j : ℝ) := by
    have hprod_S :
        (∏ k : Fin S.card, Real.log (A' k)) = ∏ j ∈ S, Real.log (max (p j : ℝ) 3) := by
      conv_rhs => rw [← hmap_S, Finset.prod_map]
      rfl
    rw [hprod_S]
    have hle_S :
        (∏ j ∈ S, Real.log (max (p j : ℝ) 3)) ≤ ∏ j ∈ S, (2 * Real.log (p j : ℝ)) := by
      gcongr with j
      · intro k _
        exact Real.log_nonneg (by linarith [le_max_right (p k : ℝ) 3])
      · exact hlog_max_le j
    have h1_Sc : 1 ≤ ∏ j ∈ Sᶜ, (2 * Real.log (p j : ℝ)) := by
      rw [← Finset.prod_const_one (s := Sᶜ)]
      gcongr with j
      exact h2log_ge1 j
    have hS_nn : 0 ≤ ∏ j ∈ S, (2 * Real.log (p j : ℝ)) :=
      Finset.prod_nonneg fun j _ ↦ by linarith [h2log_ge1 j]
    have hsplit :
        (∏ j ∈ S, (2 * Real.log (p j : ℝ))) * (∏ j ∈ Sᶜ, (2 * Real.log (p j : ℝ))) =
          ∏ j : Fin r, (2 * Real.log (p j : ℝ)) :=
      Finset.prod_mul_prod_compl S fun j ↦ 2 * Real.log (p j : ℝ)
    calc ∏ j ∈ S, Real.log (max (p j : ℝ) 3)
        ≤ (∏ j ∈ S, (2 * Real.log (p j : ℝ))) * 1 := by linarith
      _ ≤ (∏ j ∈ S, (2 * Real.log (p j : ℝ))) * (∏ j ∈ Sᶜ, (2 * Real.log (p j : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_Sc hS_nn
      _ = ∏ j : Fin r, (2 * Real.log (p j : ℝ)) := hsplit
      _ = 2 ^ r * ∏ j : Fin r, Real.log (p j : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc_pow : c₀ ^ S.card ≤ (max c₀ 1) ^ r := by
    calc c₀ ^ S.card
        ≤ (max c₀ 1) ^ S.card := pow_le_pow_left₀ hc₀_pos.le (le_max_left c₀ 1) S.card
      _ ≤ (max c₀ 1) ^ r := pow_le_pow_right₀ (le_max_right c₀ 1) hS_card_le
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hprodA'_nn : 0 ≤ ∏ k : Fin S.card, Real.log (A' k) :=
    Finset.prod_nonneg fun k _ ↦ Real.log_nonneg (by linarith [hA'3 k])
  have htotal_le :
      c₀ ^ S.card * (∏ k : Fin S.card, Real.log (A' k)) * Real.log B ≤
        c₃ ^ r * (∏ j : Fin r, Real.log (p j : ℝ)) * Real.log B := by
    have hmul1 :
        c₀ ^ S.card * (∏ k : Fin S.card, Real.log (A' k)) ≤
          (max c₀ 1) ^ r * (2 ^ r * ∏ j : Fin r, Real.log (p j : ℝ)) :=
      mul_le_mul hc_pow hprod_le hprodA'_nn (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 hlogB_nn
    have hc₃_pow : (max c₀ 1) ^ r * 2 ^ r = c₃ ^ r := by
      dsimp [c₃]
      rw [mul_comm, mul_pow]
    calc c₀ ^ S.card * (∏ k : Fin S.card, Real.log (A' k)) * Real.log B
        ≤ (max c₀ 1) ^ r * (2 ^ r * ∏ j : Fin r, Real.log (p j : ℝ)) * Real.log B := hmul2
      _ = ((max c₀ 1) ^ r * 2 ^ r) * (∏ j : Fin r, Real.log (p j : ℝ)) * Real.log B := by ring
      _ = c₃ ^ r * (∏ j : Fin r, Real.log (p j : ℝ)) * Real.log B := by rw [hc₃_pow]
  rw [hsum_eq] at hlow
  linarith

end Nat

namespace TauCeti

/-- Equivalence between `TauCeti.AbcConjecture` and the formulation over pairwise coprime positive
integers `x, y, z` satisfying `x + y = z` with strict inequality against the squarefree radical
`∏ p ∈ (x * y * z).primeFactors, p`. -/
theorem abcConjecture_iff_pairwise_coprime_pos :
    TauCeti.AbcConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ c > 0, ∀ x y z : ℕ,
        0 < x → 0 < y → 0 < z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        x + y = z →
        (z : ℝ) < c * ((∏ p ∈ (x * y * z).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) := by
  rw [abcConjecture_iff_nat]
  refine forall₂_congr fun ε _ ↦ ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨c, _, hc⟩ ↦ ?_⟩
  · refine ⟨max C 0 + 1, by positivity, fun x y z hx hy _ hxy _ _ hxyz ↦ ?_⟩
    have hle := hC x y z hx hy hxy hxyz
    rw [Nat.radical_eq_prod_primeFactors] at hle
    have hrad_pos :
        0 < ((∏ p ∈ (x * y * z).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) := by
      rw [← Nat.radical_eq_prod_primeFactors]
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.radical_pos _)) (1 + ε)
    have hC_lt : C < max C 0 + 1 := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
    exact hle.trans_lt (mul_lt_mul_of_pos_right hC_lt hrad_pos)
  · refine ⟨c, fun a b z ha hb hab habz ↦ ?_⟩
    have hz : 0 < z := by omega
    have haz : a.Coprime z := by
      rw [← habz]
      exact Nat.coprime_self_add_right.mpr hab
    have hbz : b.Coprime z := by
      rw [← habz, add_comm]
      exact Nat.coprime_self_add_right.mpr hab.symm
    have hlt := hc a b z ha hb hz hab haz hbz habz
    rw [← Nat.radical_eq_prod_primeFactors] at hlt
    exact hlt.le

end TauCeti

end
