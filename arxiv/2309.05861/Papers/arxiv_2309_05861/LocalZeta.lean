module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun Hye Lee, Ramin Takloo-Bighash, "A two
   variable zeta function associated to the space of binary forms of degree $d$",
   arXiv:2309.05861, https://arxiv.org/abs/2309.05861. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2309_05861.ModularSquares
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# Local Zeta Functions, Euler Product, and Gamma Factors

This module formalizes the single-variable Dirichlet series $Z_{n, A, B}(s)$, its local prime
factors $Z_{n, A, B, p}(s)$, its Euler product expansion, the explicit closed-form local
evaluations, and the factored rational correction $\gamma_{n, A, B, p}(p^{-s})$ from Section 2
(lines 196–353) of Eun Hye Lee and Ramin Takloo-Bighash, *A two variable zeta function associated
to the space of binary forms of degree $d$* (`main.tex`,
`arXiv:2309.05861v3`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2309_05861.dirichletZetaN`: the inner Dirichlet series $Z_{n, A, B}(s)$ over
  $m \ge 1$ with $\gcd(m, B) = 1$, together with `dirichletZetaN_eq_tsum_countQuadCongruence`.
* `Papers.arxiv_2309_05861.localZetaPrime`: the local prime factor $Z_{n, A, B, p}(s)$.
* `Papers.arxiv_2309_05861.localZetaPrime_eq_of_not_dvd_two_mul`,
  `Papers.arxiv_2309_05861.localZetaPrime_eq_of_dvd_of_not_dvd`,
  `Papers.arxiv_2309_05861.localZetaPrime_eq_of_dvd_of_dvd`: closed-form local evaluations for
  odd primes $p \nmid B$ on $\mathrm{Re}(s) > 1$.
* `Papers.arxiv_2309_05861.localZetaPrime_two_eq_of_ord_zero`,
  `Papers.arxiv_2309_05861.localZetaPrime_two_eq_of_ord_one`,
  `Papers.arxiv_2309_05861.localZetaPrime_two_eq_of_ord_two`,
  `Papers.arxiv_2309_05861.localZetaPrime_two_eq_of_three_le_ord`,
  `Papers.arxiv_2309_05861.localZetaPrime_two_ord_one_witness`: local evaluations at $p = 2$
  across all four $2$-adic valuations of $A$, with the corrected $2 / 2^s$ linear term in the
  $\mathrm{ord}_2(A) = 1$, $n \equiv -B \pmod 8$ regime and an explicit witness at
  $A = 2, B = 1, n = 7, s = 2$.
* `Papers.arxiv_2309_05861.dirichletZetaN_eq_tprod`: the Euler product
  `HasProd (fun p ↦ localZetaPrime n A B p.1 s) (dirichletZetaN n A B s)` for $\mathrm{Re}(s) > 1$.
* `Papers.arxiv_2309_05861.gammaFactor`,
  `Papers.arxiv_2309_05861.localZetaPrime_eq_gammaFactor`,
  `Papers.arxiv_2309_05861.gammaFactor_eq_one_of_not_dvd`,
  `Papers.arxiv_2309_05861.gammaFactor_congr`,
  `Papers.arxiv_2309_05861.gammaFactor_period_A_counterexample`: the rational correction
  $\gamma_{n, A, B, p}$, periodicity modulo $8 \lvert A \rvert$, and counterexample to period
  $\lvert A \rvert$ when $B$ is odd.
* `Papers.arxiv_2309_05861.aCoeff`, `Papers.arxiv_2309_05861.aCoeff_congr`: the finite product
  $a_{n, A, B}(s) = \prod_{p \mid 2 \lvert A \rvert} \gamma_{n, A, B, p}(p^{-s})$ and its
  periodicity modulo $8 \lvert A \rvert$.

## Source correspondence

* Inner Dirichlet series and Euler product (lines 196–215): `dirichletZetaN`,
  `dirichletZetaN_eq_tsum_countQuadCongruence`, `localZetaPrime`, `dirichletZetaN_eq_tprod`.
* Odd-prime local evaluations (lines 220–241): `localZetaPrime_eq_of_not_dvd_two_mul`,
  `localZetaPrime_eq_of_dvd_of_not_dvd`, `localZetaPrime_eq_of_dvd_of_dvd`.
* Dyadic local evaluations (lines 246–327): `localZetaPrime_two_eq_of_ord_zero`,
  `localZetaPrime_two_eq_of_ord_one`, `localZetaPrime_two_eq_of_ord_two`,
  `localZetaPrime_two_eq_of_three_le_ord`, `localZetaPrime_two_ord_one_witness`.
* Factored gamma coefficients and finite product $a_{n, A, B}(s)$ (lines 330–353):
  `gammaFactor`, `localZetaPrime_eq_gammaFactor`, `gammaFactor_eq_one_of_not_dvd`,
  `gammaFactor_congr`, `gammaFactor_period_A_counterexample`, `aCoeff`, `aCoeff_congr`.

## Formalization Notes

* Line 279 (`arXiv:2309.05861v3`): for $\mathrm{ord}_2(A) = 1$ and $n \equiv -B \pmod 8$, the
  source writes $1 + 1 / 2^s + 4 \cdot 2^{-2s} / (1 - 2^{-s})$, whereas the $k = 1$ term has
  $C(2^2, -n f_4(B)) = 2$, giving $1 + 2 / 2^s + 4 \cdot 2^{-2s} / (1 - 2^{-s})$
  (`localZetaPrime_two_eq_of_ord_one`, `localZetaPrime_two_ord_one_witness`).
* Line 340 (`arXiv:2309.05861v3`): the remark claims that when $B$ is odd the period $8A$ of
  $\gamma_{n, A, B, p}$ can be replaced by $A$; at $A = 1, B = 1, p = 2$, $n_1 = 1$ and $n_2 = 3$
  satisfy $1 \equiv 3 \pmod 1$ with distinct $\gamma$ factors at $x = 1 / 4$
  (`gammaFactor_period_A_counterexample`).
-/

public section

namespace Papers.arxiv_2309_05861

open Complex Filter Finset
open scoped Topology

/-! ### Definitions of `dirichletZetaN` and `localZetaPrime` -/

/-- The single-variable Dirichlet series $Z_{n, A, B}(s)$ obtained by summing
$C(m |A|, -n f_{m |A|}(B)) / m^s$ over positive integers $m$ coprime to $|B|$. -/
@[expose] noncomputable def dirichletZetaN (n : ℕ) (A B : ℤ) (s : ℂ) : ℂ :=
  ∑' m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs },
    (countSqMod (m.1 * A.natAbs) (-((n : ℤ) * oddModInv (m.1 * A.natAbs) B)) : ℂ) /
      (m.1 : ℂ) ^ s

/-- Unfolding lemma for `dirichletZetaN`. -/
theorem dirichletZetaN_def (n : ℕ) (A B : ℤ) (s : ℂ) :
    dirichletZetaN n A B s =
      ∑' m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs },
        (countSqMod (m.1 * A.natAbs) (-((n : ℤ) * oddModInv (m.1 * A.natAbs) B)) : ℂ) /
          (m.1 : ℂ) ^ s :=
  rfl

/-- Equivalence between the `countSqMod` form in `dirichletZetaN` and `countQuadCongruence` when
`A > 0` and `gcd(|A|, |B|) = 1`. -/
theorem dirichletZetaN_eq_tsum_countQuadCongruence {n : ℕ} {A B : ℤ} {s : ℂ} (hA : 0 < A)
    (hAB : Nat.Coprime A.natAbs B.natAbs) :
    dirichletZetaN n A B s =
      ∑' m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs },
        (countQuadCongruence A B m.1 n : ℂ) / (m.1 : ℂ) ^ s := by
  rw [dirichletZetaN_def]
  refine tsum_congr fun m ↦ ?_
  have hcount : countQuadCongruence A B m.1 n =
      countSqMod (m.1 * A.natAbs) (-((n : ℤ) * oddModInv (m.1 * A.natAbs) B)) := by
    rw [countQuadCongruence_eq_countSqMod m.2.2 hAB hA m.2.1]; congr 1; ring
  rw [hcount]

/-- The local prime factor $Z_{n, A, B, p}(s)$ defined by
$\sum_{k=0}^\infty C(p^{k + \mathrm{ord}_p(|A|)}, -n f_{p^{k + \mathrm{ord}_p(|A|)}}(B)) / p^{k s}$.
-/
@[expose] noncomputable def localZetaPrime (n : ℕ) (A B : ℤ) (p : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ,
    (countSqMod (p ^ (k + A.natAbs.factorization p))
      (-((n : ℤ) * oddModInv (p ^ (k + A.natAbs.factorization p)) B)) : ℂ) /
      (p : ℂ) ^ ((k : ℂ) * s)

/-- Unfolding lemma for `localZetaPrime`. -/
theorem localZetaPrime_def (n : ℕ) (A B : ℤ) (p : ℕ) (s : ℂ) :
    localZetaPrime n A B p s =
      ∑' k : ℕ,
        (countSqMod (p ^ (k + A.natAbs.factorization p))
          (-((n : ℤ) * oddModInv (p ^ (k + A.natAbs.factorization p)) B)) : ℂ) /
          (p : ℂ) ^ ((k : ℂ) * s) :=
  rfl

/-! ### Helper lemmas for geometric sums, prime powers, and `ZMod 8` arithmetic -/

private lemma norm_prime_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

private lemma prime_cpow_neg_one_sub_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := fun h ↦
  (norm_prime_cpow_neg_lt_one hp hs).ne (by rw [(sub_eq_zero.mp h).symm, norm_one])

private lemma prime_cpow_neg_one_add_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    1 + (p : ℂ) ^ (-s) ≠ 0 := fun h ↦
  (norm_prime_cpow_neg_lt_one hp hs).ne (by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one])

private lemma cpow_neg_two_mul (z s : ℂ) : z ^ (-2 * s) = (z ^ (-s)) ^ 2 := by
  rw [show (-2 * s : ℂ) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]

private lemma cpow_two_mul (z s : ℂ) : z ^ (2 * s) = (z ^ s) ^ 2 := by
  rw [show (2 * s : ℂ) = ((2 : ℕ) : ℂ) * s by push_cast; ring, Complex.cpow_nat_mul]

private lemma prime_cpow_neg_mul_inv (p k : ℕ) (s : ℂ) :
    ((p : ℂ) ^ ((k : ℂ) * s))⁻¹ = ((p : ℂ) ^ (-s)) ^ k := by
  rw [Complex.cpow_nat_mul, Complex.cpow_neg, inv_pow]

private lemma tsum_nat_shift_geometric {f : ℕ → ℂ} {m : ℕ} {c x : ℂ} (hx : ‖x‖ < 1)
    (h : ∀ k : ℕ, f (k + m) = c * x ^ (k + m)) :
    (∑' k : ℕ, f k) = (∑ k ∈ Finset.range m, f k) + c * x ^ m * (1 - x)⁻¹ := by
  have hsum : HasSum (fun k : ℕ ↦ f (k + m)) (c * x ^ m * (1 - x)⁻¹) := by
    refine ((hasSum_geometric_of_norm_lt_one hx).mul_left (c * x ^ m)).congr_fun fun k ↦ ?_
    rw [h k, pow_add, mul_comm (x ^ k) (x ^ m), mul_assoc]
  exact hsum.sum_range_add.tsum_eq

private lemma tsum_nat_eq_sum_range {f : ℕ → ℂ} {m : ℕ} (h : ∀ k : ℕ, m ≤ k → f k = 0) :
    (∑' k : ℕ, f k) = ∑ k ∈ Finset.range m, f k :=
  tsum_eq_sum fun k hk ↦ h k (by simpa [Finset.mem_range] using hk)

private lemma localZetaPrime_term_eq (n : ℕ) (A B : ℤ) (p : ℕ) (s : ℂ) (k : ℕ) :
    (countSqMod (p ^ (k + A.natAbs.factorization p))
      (-((n : ℤ) * oddModInv (p ^ (k + A.natAbs.factorization p)) B)) : ℂ) /
      (p : ℂ) ^ ((k : ℂ) * s) =
    (countSqMod (p ^ (k + A.natAbs.factorization p))
      (-oddModInv (p ^ (k + A.natAbs.factorization p)) B * (n : ℤ)) : ℂ) *
      ((p : ℂ) ^ (-s)) ^ k := by
  rw [div_eq_mul_inv, prime_cpow_neg_mul_inv p k s]
  congr 2; exact countSqMod_congr_right (by push_cast; ring)

private lemma isCoprime_int_pow_of_not_dvd {p : ℕ} (hp : p.Prime) {B : ℤ}
    (hpB : ¬ p ∣ B.natAbs) (α : ℕ) : IsCoprime B (p ^ α : ℕ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
  exact ((hp.coprime_iff_not_dvd.mpr hpB).pow_left α).symm

private lemma modEq_int_eight_iff_zmod {a b : ℤ} :
    a ≡ b [ZMOD 8] ↔ (a : ZMod 8) = (b : ZMod 8) := by
  rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff]

private lemma zmod8_odd_partition (m b : ZMod 8) (hm : m.val % 2 = 1) (hb : b.val % 2 = 1) :
    m = -b ∨ m = -b + 4 ∨ m = -b + 2 ∨ m = -b + 6 := by revert m b hm hb; decide

private lemma zmod8_chi8_neg_mul_of_eq (m b : ZMod 8) (hb : b.val % 2 = 1) (h : m = -b) :
    ZMod.χ₈ (-m * b) = 1 := by subst h; revert b hb; decide

private lemma zmod8_chi8_neg_mul_of_eq_add_four (m b : ZMod 8) (hb : b.val % 2 = 1)
    (h : m = -b + 4) : ZMod.χ₈ (-m * b) = -1 := by subst h; revert b hb; decide

private lemma zmod8_chi8_neg_mul_trichotomy (m b : ZMod 8) (hm : m.val % 2 = 1)
    (hb : b.val % 2 = 1) : ZMod.χ₈ (-m * b) = 1 ∨ ZMod.χ₈ (-m * b) = -1 := by
  revert m b hm hb; decide

private lemma zmod8_cast_four_of_eq (m b : ZMod 8) (h : m = -b) :
    (ZMod.cast m : ZMod 4) = -(ZMod.cast b : ZMod 4) := by subst h; simp

private lemma zmod8_cast_four_of_eq_add_four (m b : ZMod 8) (h : m = -b + 4) :
    (ZMod.cast m : ZMod 4) = -(ZMod.cast b : ZMod 4) := by subst h; revert b; decide

private lemma zmod8_cast_four_ne_of_add_two_or_six (m b : ZMod 8)
    (h : m = -b + 2 ∨ m = -b + 6) : (ZMod.cast m : ZMod 4) ≠ -(ZMod.cast b : ZMod 4) := by
  rcases h with rfl | rfl <;> revert b <;> decide

private lemma odd_int_zmod8_val_mod_two {x : ℤ} (hx : ¬ 2 ∣ x.natAbs) :
    (x : ZMod 8).val % 2 = 1 := by
  obtain ⟨t, rfl⟩ :=
    Int.not_even_iff_odd.mp fun he ↦ hx (even_iff_two_dvd.mp (Int.natAbs_even.mpr he))
  have hval : (((2 * t + 1 : ℤ) : ZMod 8).val : ℤ) = (2 * t + 1) % 8 := ZMod.val_intCast _
  omega

private lemma odd_nat_zmod8_val_mod_two {n : ℕ} (hn : Odd n) : (n : ZMod 8).val % 2 = 1 := by
  have h2 : ¬ 2 ∣ (n : ℤ).natAbs := by
    rw [Int.natAbs_natCast]; exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hn)
  simpa using odd_int_zmod8_val_mod_two h2

private lemma odd_nat_modEq_eight_cases {n : ℕ} {B : ℤ} (hn : Odd n) (hB : ¬ 2 ∣ B.natAbs) :
    (n : ℤ) ≡ -B [ZMOD 8] ∨ (n : ℤ) ≡ -B + 4 [ZMOD 8] ∨
      (n : ℤ) ≡ -B + 2 [ZMOD 8] ∨ (n : ℤ) ≡ -B + 6 [ZMOD 8] := by
  simpa only [modEq_int_eight_iff_zmod, Int.cast_natCast, Int.cast_neg, Int.cast_add,
    Int.cast_ofNat] using zmod8_odd_partition (n : ZMod 8) (B : ZMod 8)
    (odd_nat_zmod8_val_mod_two hn) (odd_int_zmod8_val_mod_two hB)

private lemma zmod8_to_zmod4_nat_int (n : ℕ) (B : ℤ) :
    (ZMod.cast (n : ZMod 8) : ZMod 4) = (n : ZMod 4) ∧
      (ZMod.cast (B : ZMod 8) : ZMod 4) = (B : ZMod 4) :=
  ⟨ZMod.cast_natCast (by norm_num : 4 ∣ 8) n, ZMod.cast_intCast (by norm_num : 4 ∣ 8) B⟩

private lemma modEq_eight_ne_neg_of_add_four {n : ℕ} {B : ℤ} (h : (n : ℤ) ≡ -B + 4 [ZMOD 8]) :
    (n : ZMod 8) ≠ -(B : ZMod 8) := by
  rw [modEq_int_eight_iff_zmod, Int.cast_natCast, Int.cast_add, Int.cast_neg] at h
  intro h0; rw [h0] at h
  exact (by decide : ((4 : ℤ) : ZMod 8) ≠ 0) (by linear_combination -h)

private lemma modEq_eight_ne_neg_of_add_two_or_six {n : ℕ} {B : ℤ}
    (h : (n : ℤ) ≡ -B + 2 [ZMOD 8] ∨ (n : ℤ) ≡ -B + 6 [ZMOD 8]) :
    (n : ZMod 8) ≠ -(B : ZMod 8) := by
  rw [modEq_int_eight_iff_zmod, modEq_int_eight_iff_zmod] at h
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_neg, Int.cast_ofNat] at h
  intro h0; rw [h0] at h
  rcases h with h2 | h6
  · exact (by decide : ((2 : ℤ) : ZMod 8) ≠ 0) (by linear_combination -h2)
  · exact (by decide : ((6 : ℤ) : ZMod 8) ≠ 0) (by linear_combination -h6)

private lemma modEq_eight_to_zmod4 {n : ℕ} {B : ℤ} (h : (n : ℤ) ≡ -B [ZMOD 8]) :
    (n : ZMod 4) = -(B : ZMod 4) := by
  rw [modEq_int_eight_iff_zmod, Int.cast_natCast, Int.cast_neg] at h
  have hc := zmod8_cast_four_of_eq (n : ZMod 8) (B : ZMod 8) h
  rwa [(zmod8_to_zmod4_nat_int n B).1, (zmod8_to_zmod4_nat_int n B).2] at hc

private lemma modEq_eight_add_four_to_zmod4 {n : ℕ} {B : ℤ} (h : (n : ℤ) ≡ -B + 4 [ZMOD 8]) :
    (n : ZMod 4) = -(B : ZMod 4) := by
  rw [modEq_int_eight_iff_zmod, Int.cast_natCast, Int.cast_add, Int.cast_neg] at h
  have hc := zmod8_cast_four_of_eq_add_four (n : ZMod 8) (B : ZMod 8) h
  rwa [(zmod8_to_zmod4_nat_int n B).1, (zmod8_to_zmod4_nat_int n B).2] at hc

private lemma modEq_eight_add_two_or_six_to_zmod4 {n : ℕ} {B : ℤ}
    (h : (n : ℤ) ≡ -B + 2 [ZMOD 8] ∨ (n : ℤ) ≡ -B + 6 [ZMOD 8]) :
    (n : ZMod 4) ≠ -(B : ZMod 4) := by
  rw [modEq_int_eight_iff_zmod, modEq_int_eight_iff_zmod] at h
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_neg, Int.cast_ofNat] at h
  have hc := zmod8_cast_four_ne_of_add_two_or_six (n : ZMod 8) (B : ZMod 8) h
  rwa [(zmod8_to_zmod4_nat_int n B).1, (zmod8_to_zmod4_nat_int n B).2] at hc

private lemma not_modEq_neg_and_add_four_of_add_two_or_six {n : ℕ} {B : ℤ}
    (h26 : (n : ℤ) ≡ -B + 2 [ZMOD 8] ∨ (n : ℤ) ≡ -B + 6 [ZMOD 8]) :
    ¬ (n : ℤ) ≡ -B [ZMOD 8] ∧ ¬ (n : ℤ) ≡ -B + 4 [ZMOD 8] :=
  ⟨by rw [modEq_int_eight_iff_zmod, Int.cast_natCast, Int.cast_neg]
      exact modEq_eight_ne_neg_of_add_two_or_six h26,
   fun h4 ↦ modEq_eight_add_two_or_six_to_zmod4 h26 (modEq_eight_add_four_to_zmod4 h4)⟩

private lemma not_modEq_neg_of_add_four {n : ℕ} {B : ℤ} (h4 : (n : ℤ) ≡ -B + 4 [ZMOD 8]) :
    ¬ (n : ℤ) ≡ -B [ZMOD 8] := by
  rw [modEq_int_eight_iff_zmod, Int.cast_natCast, Int.cast_neg]
  exact modEq_eight_ne_neg_of_add_four h4

/-! ### Closed-form evaluations of `localZetaPrime` for `Re(s) > 1` -/

/-- Closed-form evaluation of `localZetaPrime n A B p s` when `p` is an odd prime with
`p ∤ B` and `p ∤ A`, for squarefree `n` and `Re(s) > 1`. -/
theorem localZetaPrime_eq_of_not_dvd_two_mul {n : ℕ} {A B : ℤ} {p : ℕ} {s : ℂ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpB : ¬ p ∣ B.natAbs) (hpA : ¬ p ∣ A.natAbs)
    (hn_sq : Squarefree n) (hs : 1 < s.re) :
    localZetaPrime n A B p s =
      ((1 - (p : ℂ) ^ (-2 * s)) / (1 - (p : ℂ) ^ (-s))) *
        (1 - (p : ℂ) ^ (-s) * (@legendreSym p ⟨hp⟩ (-((n : ℤ) * B)) : ℂ))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hord : A.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpA
  have hx_norm : ‖(p : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one hp hs
  have h1x : 1 - (p : ℂ) ^ (-s) ≠ 0 := prime_cpow_neg_one_sub_ne_zero hp hs
  have hterm (k : ℕ) := localZetaPrime_term_eq n A B p s k
  rw [localZetaPrime_def]; simp_rw [hterm, hord, add_zero, cpow_neg_two_mul]
  set x : ℂ := (p : ℂ) ^ (-s)
  by_cases hpn : p ∣ n
  · have hp2n : ¬ p ^ 2 ∣ n := fun h ↦
      hp.not_dvd_one (Nat.dvd_one.mpr (Nat.isUnit_iff.mp (hn_sq p (by simpa only [sq] using h))))
    have hleg0 : @legendreSym p ⟨hp⟩ (-((n : ℤ) * B)) = 0 := by
      rw [legendreSym.eq_zero_iff]; push_cast
      rw [(ZMod.natCast_eq_zero_iff n p).mpr hpn, zero_mul, neg_zero]
    rw [hleg0, Int.cast_zero, mul_zero, sub_zero, inv_one, mul_one]
    have hsum2 : (∑' k : ℕ, (countSqMod (p ^ k) (-oddModInv (p ^ k) B * n) : ℂ) * x ^ k) =
        ∑ k ∈ Finset.range 2, (countSqMod (p ^ k) (-oddModInv (p ^ k) B * n) : ℂ) * x ^ k := by
      refine tsum_nat_eq_sum_range fun k hk ↦ ?_
      rw [countSqMod_prime_pow_neg_oddModInv_of_exact_dvd hp (dvd_pow_self p (by omega))
        (pow_pos hp.pos k) (isCoprime_int_pow_of_not_dvd hp hpB k) hpn hp2n (by omega),
        ite_eq_right (by omega)]; simp
    rw [hsum2, Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : countSqMod (p ^ 0) (-oddModInv (p ^ 0) B * n) = 1 := by
      rw [pow_zero]; exact countSqMod_one _
    have hc1 : countSqMod (p ^ 1) (-oddModInv (p ^ 1) B * n) = 1 := by
      rw [countSqMod_prime_pow_neg_oddModInv_of_exact_dvd hp (dvd_pow_self p one_ne_zero)
        (pow_pos hp.pos 1) (isCoprime_int_pow_of_not_dvd hp hpB 1) hpn hp2n zero_lt_one,
        ite_eq_left rfl]
    rw [hc0, hc1, Nat.cast_one, pow_zero, pow_one, mul_one, one_mul]; field_simp; ring
  · have hleg_eq : @legendreSym p ⟨hp⟩ (-((n : ℤ) * B)) = @legendreSym p ⟨hp⟩ (-B * n) := by
      congr 1; ring
    have hnonzero : ((-B * (n : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
      have h0' : (p : ℤ) ∣ -(B * (n : ℤ)) := by
        simpa only [show -(B * (n : ℤ)) = -B * (n : ℤ) by ring] using h0
      rcases hp_int.dvd_or_dvd (dvd_neg.mp h0') with hB | hn_dvd
      · exact hpB (Int.natCast_dvd.mp (Int.natAbs_dvd.mpr hB))
      · exact hpn (Int.natCast_dvd.mp hn_dvd)
    have htri : @legendreSym p ⟨hp⟩ (-B * n) = 1 ∨ @legendreSym p ⟨hp⟩ (-B * n) = -1 :=
      legendreSym.eq_one_or_neg_one p hnonzero
    have hshift :
        (∑' k : ℕ, (countSqMod (p ^ k) (-oddModInv (p ^ k) B * n) : ℂ) * x ^ k) =
          (∑ k ∈ Finset.range 1,
            (countSqMod (p ^ k) (-oddModInv (p ^ k) B * n) : ℂ) * x ^ k) +
          (1 + (@legendreSym p ⟨hp⟩ (-B * n) : ℂ)) * x ^ 1 * (1 - x)⁻¹ := by
      refine tsum_nat_shift_geometric hx_norm fun k ↦ ?_
      have hc := countSqMod_prime_pow_neg_oddModInv_of_not_dvd hp hp2
        (dvd_pow_self p (Nat.succ_ne_zero k)) (pow_pos hp.pos (k + 1))
        (isCoprime_int_pow_of_not_dvd hp hpB (k + 1)) hpn (Nat.succ_pos k)
      have hcC : (countSqMod (p ^ (k + 1)) (-oddModInv (p ^ (k + 1)) B * n) : ℂ) =
          1 + (@legendreSym p ⟨hp⟩ (-B * n) : ℂ) := by exact_mod_cast hc
      rw [hcC]
    rw [hshift, Finset.sum_range_one]
    have hc0 : countSqMod (p ^ 0) (-oddModInv (p ^ 0) B * n) = 1 := by
      rw [pow_zero]; exact countSqMod_one _
    rw [hc0, Nat.cast_one, pow_zero, pow_one, mul_one, hleg_eq]
    rcases htri with h1 | hm1
    · rw [h1, Int.cast_one]
      have hdenom : 1 - x * 1 ≠ 0 := by simpa using h1x
      field_simp; ring
    · rw [hm1, Int.cast_neg, Int.cast_one, show 1 - x * (-1 : ℂ) = 1 + x by ring]
      have h1ax : 1 + x ≠ 0 := prime_cpow_neg_one_add_ne_zero hp hs
      field_simp [h1x, h1ax]; ring

/-- Closed-form evaluation of `localZetaPrime n A B p s` when `p` is an odd prime with
`p ∤ B`, `p ∣ A`, and `p ∤ n`, for `A > 0` and `Re(s) > 1`. -/
theorem localZetaPrime_eq_of_dvd_of_not_dvd {n : ℕ} {A B : ℤ} {p : ℕ} {s : ℂ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpB : ¬ p ∣ B.natAbs) (hA : 0 < A) (hpA : p ∣ A.natAbs)
    (hpn : ¬ p ∣ n) (hs : 1 < s.re) :
    localZetaPrime n A B p s =
      (1 + (@legendreSym p ⟨hp⟩ (-((n : ℤ) * B)) : ℂ)) * (1 - (p : ℂ) ^ (-s))⁻¹ := by
  have hord_pos : 0 < A.natAbs.factorization p :=
    hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hA.ne') hpA
  have hx_norm : ‖(p : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one hp hs
  have hleg_eq : @legendreSym p ⟨hp⟩ (-((n : ℤ) * B)) = @legendreSym p ⟨hp⟩ (-B * n) := by
    congr 1; ring
  have hterm (k : ℕ) := localZetaPrime_term_eq n A B p s k
  rw [localZetaPrime_def]; simp_rw [hterm]
  have hshift :
      (∑' k : ℕ, (countSqMod (p ^ (k + A.natAbs.factorization p))
        (-oddModInv (p ^ (k + A.natAbs.factorization p)) B * n) : ℂ) * ((p : ℂ) ^ (-s)) ^ k) =
        (∑ k ∈ Finset.range 0, (countSqMod (p ^ (k + A.natAbs.factorization p))
          (-oddModInv (p ^ (k + A.natAbs.factorization p)) B * n) : ℂ) * ((p : ℂ) ^ (-s)) ^ k) +
          (1 + (@legendreSym p ⟨hp⟩ (-B * n) : ℂ)) * ((p : ℂ) ^ (-s)) ^ 0 *
            (1 - (p : ℂ) ^ (-s))⁻¹ := by
    refine tsum_nat_shift_geometric hx_norm fun k ↦ ?_
    rw [add_zero]
    have hα : 0 < k + A.natAbs.factorization p := by omega
    have hc : (countSqMod (p ^ (k + A.natAbs.factorization p))
        (-oddModInv (p ^ (k + A.natAbs.factorization p)) B * n) : ℂ) =
        1 + (@legendreSym p ⟨hp⟩ (-B * n) : ℂ) := by
      exact_mod_cast countSqMod_prime_pow_neg_oddModInv_of_not_dvd hp hp2
        (dvd_pow_self p hα.ne') (pow_pos hp.pos _)
        (isCoprime_int_pow_of_not_dvd hp hpB (k + A.natAbs.factorization p)) hpn hα
    rw [hc]
  rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one, ← hleg_eq] at hshift
  exact hshift

/-- Closed-form evaluation of `localZetaPrime n A B p s` when `p` is an odd prime with
`p ∤ B`, `p ∣ A`, and `p ∣ n`, for `A > 0` and squarefree `n`. -/
theorem localZetaPrime_eq_of_dvd_of_dvd {n : ℕ} {A B : ℤ} {p : ℕ} {s : ℂ}
    (hp : p.Prime) (_hp2 : p ≠ 2) (hpB : ¬ p ∣ B.natAbs) (hA : 0 < A) (hpA : p ∣ A.natAbs)
    (hpn : p ∣ n) (hn_sq : Squarefree n) :
    localZetaPrime n A B p s = if A.natAbs.factorization p = 1 then 1 else 0 := by
  have hord_pos : 0 < A.natAbs.factorization p :=
    hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hA.ne') hpA
  have hp2n : ¬ p ^ 2 ∣ n := fun h ↦
    hp.not_dvd_one (Nat.dvd_one.mpr (Nat.isUnit_iff.mp (hn_sq p (by simpa only [sq] using h))))
  have hterm (k : ℕ) := localZetaPrime_term_eq n A B p s k
  rw [localZetaPrime_def]; simp_rw [hterm]
  have hc (k : ℕ) :
      countSqMod (p ^ (k + A.natAbs.factorization p))
        (-oddModInv (p ^ (k + A.natAbs.factorization p)) B * n) =
      if k + A.natAbs.factorization p = 1 then 1 else 0 := by
    have hα : 0 < k + A.natAbs.factorization p := by omega
    exact countSqMod_prime_pow_neg_oddModInv_of_exact_dvd hp (dvd_pow_self p hα.ne')
      (pow_pos hp.pos _) (isCoprime_int_pow_of_not_dvd hp hpB _) hpn hp2n hα
  split_ifs with hord1
  · have hsum1 :
        (∑' k : ℕ, (countSqMod (p ^ (k + A.natAbs.factorization p))
          (-oddModInv (p ^ (k + A.natAbs.factorization p)) B * n) : ℂ) *
          ((p : ℂ) ^ (-s)) ^ k) =
        ∑ k ∈ Finset.range 1,
          (countSqMod (p ^ (k + A.natAbs.factorization p))
            (-oddModInv (p ^ (k + A.natAbs.factorization p)) B * n) : ℂ) *
            ((p : ℂ) ^ (-s)) ^ k := by
      refine tsum_nat_eq_sum_range fun k hk ↦ ?_
      rw [hc k, ite_eq_right (by omega)]; simp
    rw [hsum1, Finset.sum_range_one, hc 0, zero_add, ite_eq_left hord1, Nat.cast_one, pow_zero,
      mul_one]
  · refine (tsum_nat_eq_sum_range (m := 0) fun k _ ↦ ?_).trans (by simp)
    rw [hc k, ite_eq_right (by omega)]; simp

/-! ### Dyadic (`p = 2`) local evaluations -/

private lemma localZetaPrime_two_coeff (n : ℕ) {B : ℤ} (hB : ¬ 2 ∣ B.natAbs) (hn_odd : Odd n)
    {α : ℕ} (hα : 0 < α) :
    countSqMod (2 ^ α) (-oddModInv (2 ^ α) B * n) =
      if α = 1 then 1
      else if α = 2 then (if (n : ZMod 4) = -(B : ZMod 4) then 2 else 0)
      else (if (n : ZMod 8) = -(B : ZMod 8) then 4 else 0) :=
  countSqMod_two_pow_neg_oddModInv (dvd_refl _) (pow_pos (by decide) α)
    (isCoprime_int_pow_of_not_dvd Nat.prime_two hB α) hn_odd hα

private lemma localZetaPrime_two_coeff_zero (n : ℕ) (B : ℤ) :
    countSqMod (2 ^ 0) (-oddModInv (2 ^ 0) B * n) = 1 := by rw [pow_zero]; exact countSqMod_one _

private lemma localZetaPrime_two_coeff_one {n : ℕ} {B : ℤ} (hB : ¬ 2 ∣ B.natAbs)
    (hn_odd : Odd n) : countSqMod (2 ^ 1) (-oddModInv (2 ^ 1) B * n) = 1 := by
  rw [localZetaPrime_two_coeff n hB hn_odd zero_lt_one, ite_eq_left rfl]

private lemma localZetaPrime_two_coeff_two_of_mod_four {n : ℕ} {B : ℤ} (hB : ¬ 2 ∣ B.natAbs)
    (hn_odd : Odd n) (h4 : (n : ZMod 4) = -(B : ZMod 4)) :
    countSqMod (2 ^ 2) (-oddModInv (2 ^ 2) B * n) = 2 := by
  rw [localZetaPrime_two_coeff n hB hn_odd (by decide)]; simp [h4]

private lemma localZetaPrime_two_coeff_two_of_ne_mod_four {n : ℕ} {B : ℤ} (hB : ¬ 2 ∣ B.natAbs)
    (hn_odd : Odd n) (h4 : (n : ZMod 4) ≠ -(B : ZMod 4)) :
    countSqMod (2 ^ 2) (-oddModInv (2 ^ 2) B * n) = 0 := by
  rw [localZetaPrime_two_coeff n hB hn_odd (by decide)]; simp [h4]

private lemma localZetaPrime_two_coeff_ge_three_of_mod_eight {n : ℕ} {B : ℤ} (hB : ¬ 2 ∣ B.natAbs)
    (hn_odd : Odd n) {α : ℕ} (hα : 3 ≤ α) (h8 : (n : ZMod 8) = -(B : ZMod 8)) :
    countSqMod (2 ^ α) (-oddModInv (2 ^ α) B * n) = 4 := by
  rw [localZetaPrime_two_coeff n hB hn_odd (by omega)]
  simp [show α ≠ 1 by omega, show α ≠ 2 by omega, h8]

private lemma localZetaPrime_two_coeff_ge_three_of_ne_mod_eight {n : ℕ} {B : ℤ}
    (hB : ¬ 2 ∣ B.natAbs) (hn_odd : Odd n) {α : ℕ} (hα : 3 ≤ α)
    (h8 : (n : ZMod 8) ≠ -(B : ZMod 8)) :
    countSqMod (2 ^ α) (-oddModInv (2 ^ α) B * n) = 0 := by
  rw [localZetaPrime_two_coeff n hB hn_odd (by omega)]
  simp [show α ≠ 1 by omega, show α ≠ 2 by omega, h8]

/-- Closed-form evaluation of `localZetaPrime n A B 2 s` in the regime `ord_2(|A|) = 0` when
`2 ∤ B`, `Odd n`, and `Re(s) > 1`. -/
theorem localZetaPrime_two_eq_of_ord_zero {n : ℕ} {A B : ℤ} {s : ℂ} (hB : ¬ 2 ∣ B.natAbs)
    (hord : A.natAbs.factorization 2 = 0) (hn_odd : Odd n) (hs : 1 < s.re) :
    localZetaPrime n A B 2 s =
      if (n : ℤ) ≡ -B [ZMOD 8] then
        ((1 - (2 : ℂ) ^ (-2 * s)) / (1 - (2 : ℂ) ^ (-s))) *
          ((2 * (2 : ℂ) ^ (-2 * s) - (2 : ℂ) ^ (-s) + 1) / (1 - (2 : ℂ) ^ (-s)))
      else if (n : ℤ) ≡ -B + 4 [ZMOD 8] then
        1 + 1 / (2 : ℂ) ^ s + 2 / (2 : ℂ) ^ (2 * s)
      else
        1 + 1 / (2 : ℂ) ^ s := by
  have hx_norm : ‖((2 : ℕ) : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one Nat.prime_two hs
  set x : ℂ := ((2 : ℕ) : ℂ) ^ (-s)
  have h1x : 1 - x ≠ 0 := prime_cpow_neg_one_sub_ne_zero Nat.prime_two hs
  have hx_eq : (2 : ℂ) ^ (-s) = x := rfl
  have hx_inv : ((2 : ℂ) ^ s)⁻¹ = x := (Complex.cpow_neg (2 : ℂ) s).symm
  have hx2 : (2 : ℂ) ^ (-2 * s) = x ^ 2 := cpow_neg_two_mul 2 s
  have hx2_inv : ((2 : ℂ) ^ (2 * s))⁻¹ = x ^ 2 := by
    rw [cpow_two_mul, ← inv_pow, ← Complex.cpow_neg]; rfl
  have hterm (k : ℕ) := localZetaPrime_term_eq n A B 2 s k
  rw [localZetaPrime_def]; simp_rw [hterm, hord, add_zero]
  rcases odd_nat_modEq_eight_cases hn_odd hB with h0 | h4 | h26
  · rw [ite_eq_left h0]
    have h8 : (n : ZMod 8) = -(B : ZMod 8) := by simpa [modEq_int_eight_iff_zmod] using h0
    have h4z : (n : ZMod 4) = -(B : ZMod 4) := modEq_eight_to_zmod4 h0
    have hshift :
        (∑' k : ℕ, (countSqMod (2 ^ k) (-oddModInv (2 ^ k) B * n) : ℂ) * x ^ k) =
          (∑ k ∈ Finset.range 3,
            (countSqMod (2 ^ k) (-oddModInv (2 ^ k) B * n) : ℂ) * x ^ k) +
          (4 : ℂ) * x ^ 3 * (1 - x)⁻¹ := by
      refine tsum_nat_shift_geometric hx_norm fun k ↦ ?_
      rw [localZetaPrime_two_coeff_ge_three_of_mod_eight hB hn_odd (by omega) h8]; norm_num
    rw [hshift, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      localZetaPrime_two_coeff_zero, localZetaPrime_two_coeff_one hB hn_odd,
      localZetaPrime_two_coeff_two_of_mod_four hB hn_odd h4z, hx2, hx_eq]
    push_cast; field_simp [h1x]; ring
  · rw [ite_eq_right (not_modEq_neg_of_add_four h4), ite_eq_left h4]
    have h8 : (n : ZMod 8) ≠ -(B : ZMod 8) := modEq_eight_ne_neg_of_add_four h4
    have h4z : (n : ZMod 4) = -(B : ZMod 4) := modEq_eight_add_four_to_zmod4 h4
    have hsum3 :
        (∑' k : ℕ, (countSqMod (2 ^ k) (-oddModInv (2 ^ k) B * n) : ℂ) * x ^ k) =
          ∑ k ∈ Finset.range 3,
            (countSqMod (2 ^ k) (-oddModInv (2 ^ k) B * n) : ℂ) * x ^ k := by
      refine tsum_nat_eq_sum_range fun k hk ↦ ?_
      rw [localZetaPrime_two_coeff_ge_three_of_ne_mod_eight hB hn_odd hk h8]; simp
    rw [hsum3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      localZetaPrime_two_coeff_zero, localZetaPrime_two_coeff_one hB hn_odd,
      localZetaPrime_two_coeff_two_of_mod_four hB hn_odd h4z]
    simp only [div_eq_mul_inv, hx_inv, hx2_inv]; push_cast; ring
  · obtain ⟨hnot0, hnot4⟩ := not_modEq_neg_and_add_four_of_add_two_or_six h26
    rw [ite_eq_right hnot0, ite_eq_right hnot4]
    have h8 : (n : ZMod 8) ≠ -(B : ZMod 8) := modEq_eight_ne_neg_of_add_two_or_six h26
    have h4z : (n : ZMod 4) ≠ -(B : ZMod 4) := modEq_eight_add_two_or_six_to_zmod4 h26
    have hsum2 :
        (∑' k : ℕ, (countSqMod (2 ^ k) (-oddModInv (2 ^ k) B * n) : ℂ) * x ^ k) =
          ∑ k ∈ Finset.range 2,
            (countSqMod (2 ^ k) (-oddModInv (2 ^ k) B * n) : ℂ) * x ^ k := by
      refine tsum_nat_eq_sum_range fun k hk ↦ ?_
      rcases eq_or_lt_of_le hk with rfl | hk3
      · rw [localZetaPrime_two_coeff_two_of_ne_mod_four hB hn_odd h4z]; simp
      · rw [localZetaPrime_two_coeff_ge_three_of_ne_mod_eight hB hn_odd hk3 h8]; simp
    rw [hsum2, Finset.sum_range_succ, Finset.sum_range_one,
      localZetaPrime_two_coeff_zero, localZetaPrime_two_coeff_one hB hn_odd]
    simp only [div_eq_mul_inv, hx_inv]; push_cast; ring

/-- Closed-form evaluation of `localZetaPrime n A B 2 s` in the regime `ord_2(|A|) = 1` when
`2 ∤ B`, `Odd n`, and `Re(s) > 1` (with the corrected `2 / 2^s` linear term when
`n ≡ -B [ZMOD 8]`). -/
theorem localZetaPrime_two_eq_of_ord_one {n : ℕ} {A B : ℤ} {s : ℂ} (hB : ¬ 2 ∣ B.natAbs)
    (hord : A.natAbs.factorization 2 = 1) (hn_odd : Odd n) (hs : 1 < s.re) :
    localZetaPrime n A B 2 s =
      if (n : ℤ) ≡ -B [ZMOD 8] then
        1 + 2 / (2 : ℂ) ^ s + 4 * (2 : ℂ) ^ (-2 * s) / (1 - (2 : ℂ) ^ (-s))
      else if (n : ℤ) ≡ -B + 4 [ZMOD 8] then
        1 + 2 / (2 : ℂ) ^ s
      else
        1 := by
  have hx_norm : ‖((2 : ℕ) : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one Nat.prime_two hs
  set x : ℂ := ((2 : ℕ) : ℂ) ^ (-s)
  have h1x : 1 - x ≠ 0 := prime_cpow_neg_one_sub_ne_zero Nat.prime_two hs
  have hx_eq : (2 : ℂ) ^ (-s) = x := rfl
  have hx_inv : ((2 : ℂ) ^ s)⁻¹ = x := (Complex.cpow_neg (2 : ℂ) s).symm
  have hx2 : (2 : ℂ) ^ (-2 * s) = x ^ 2 := cpow_neg_two_mul 2 s
  have hterm (k : ℕ) := localZetaPrime_term_eq n A B 2 s k
  rw [localZetaPrime_def]; simp_rw [hterm, hord]
  rcases odd_nat_modEq_eight_cases hn_odd hB with h0 | h4 | h26
  · rw [ite_eq_left h0]
    have h8 : (n : ZMod 8) = -(B : ZMod 8) := by simpa [modEq_int_eight_iff_zmod] using h0
    have h4z : (n : ZMod 4) = -(B : ZMod 4) := modEq_eight_to_zmod4 h0
    have hshift :
        (∑' k : ℕ, (countSqMod (2 ^ (k + 1)) (-oddModInv (2 ^ (k + 1)) B * n) : ℂ) * x ^ k) =
          (∑ k ∈ Finset.range 2,
            (countSqMod (2 ^ (k + 1)) (-oddModInv (2 ^ (k + 1)) B * n) : ℂ) * x ^ k) +
          (4 : ℂ) * x ^ 2 * (1 - x)⁻¹ := by
      refine tsum_nat_shift_geometric hx_norm fun k ↦ ?_
      rw [show k + 2 + 1 = k + 3 by omega,
        localZetaPrime_two_coeff_ge_three_of_mod_eight hB hn_odd (by omega) h8]; norm_num
    rw [hshift, Finset.sum_range_succ, Finset.sum_range_one, zero_add,
      localZetaPrime_two_coeff_one hB hn_odd, show 1 + 1 = 2 from rfl,
      localZetaPrime_two_coeff_two_of_mod_four hB hn_odd h4z, hx2, hx_eq,
      div_eq_mul_inv (2 : ℂ) ((2 : ℂ) ^ s), hx_inv]
    push_cast; field_simp [h1x]
  · rw [ite_eq_right (not_modEq_neg_of_add_four h4), ite_eq_left h4]
    have h8 : (n : ZMod 8) ≠ -(B : ZMod 8) := modEq_eight_ne_neg_of_add_four h4
    have h4z : (n : ZMod 4) = -(B : ZMod 4) := modEq_eight_add_four_to_zmod4 h4
    have hsum2 :
        (∑' k : ℕ, (countSqMod (2 ^ (k + 1)) (-oddModInv (2 ^ (k + 1)) B * n) : ℂ) * x ^ k) =
          ∑ k ∈ Finset.range 2,
            (countSqMod (2 ^ (k + 1)) (-oddModInv (2 ^ (k + 1)) B * n) : ℂ) * x ^ k := by
      refine tsum_nat_eq_sum_range fun k hk ↦ ?_
      rw [localZetaPrime_two_coeff_ge_three_of_ne_mod_eight hB hn_odd (by omega) h8]; simp
    rw [hsum2, Finset.sum_range_succ, Finset.sum_range_one, zero_add,
      localZetaPrime_two_coeff_one hB hn_odd, show 1 + 1 = 2 from rfl,
      localZetaPrime_two_coeff_two_of_mod_four hB hn_odd h4z,
      div_eq_mul_inv (2 : ℂ) ((2 : ℂ) ^ s), hx_inv]
    push_cast; ring
  · obtain ⟨hnot0, hnot4⟩ := not_modEq_neg_and_add_four_of_add_two_or_six h26
    rw [ite_eq_right hnot0, ite_eq_right hnot4]
    have h8 : (n : ZMod 8) ≠ -(B : ZMod 8) := modEq_eight_ne_neg_of_add_two_or_six h26
    have h4z : (n : ZMod 4) ≠ -(B : ZMod 4) := modEq_eight_add_two_or_six_to_zmod4 h26
    have hsum1 :
        (∑' k : ℕ, (countSqMod (2 ^ (k + 1)) (-oddModInv (2 ^ (k + 1)) B * n) : ℂ) * x ^ k) =
          ∑ k ∈ Finset.range 1,
            (countSqMod (2 ^ (k + 1)) (-oddModInv (2 ^ (k + 1)) B * n) : ℂ) * x ^ k := by
      refine tsum_nat_eq_sum_range fun k hk ↦ ?_
      rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [show 1 + 1 = 2 from rfl, localZetaPrime_two_coeff_two_of_ne_mod_four hB hn_odd h4z]
        simp
      · rw [localZetaPrime_two_coeff_ge_three_of_ne_mod_eight hB hn_odd (by omega) h8]; simp
    rw [hsum1, Finset.sum_range_one, zero_add, localZetaPrime_two_coeff_one hB hn_odd]; simp

/-- Witness at `A = 2, B = 1, n = 7, s = 2` certifying `localZetaPrime 7 2 1 2 2 = 11 / 6` and
refuting the printed `1 + 1 / 2^s + 4 * 2^(-2s) / (1 - 2^(-s))` formula on line 279 of the source.
-/
theorem localZetaPrime_two_ord_one_witness :
    ((2 : ℤ).natAbs.factorization 2 = 1 ∧ (7 : ℤ) ≡ -(1 : ℤ) [ZMOD 8]) ∧
      localZetaPrime 7 2 1 2 (2 : ℂ) = 11 / 6 ∧
      localZetaPrime 7 2 1 2 (2 : ℂ) =
        1 + 2 / (2 : ℂ) ^ (2 : ℂ) +
          4 * (2 : ℂ) ^ (-2 * (2 : ℂ)) / (1 - (2 : ℂ) ^ (-(2 : ℂ))) ∧
      localZetaPrime 7 2 1 2 (2 : ℂ) ≠
        1 + 1 / (2 : ℂ) ^ (2 : ℂ) +
          4 * (2 : ℂ) ^ (-2 * (2 : ℂ)) / (1 - (2 : ℂ) ^ (-(2 : ℂ))) := by
  have hord : (2 : ℤ).natAbs.factorization 2 = 1 := by
    rw [show (2 : ℤ).natAbs = 2 from rfl, Nat.Prime.factorization_self Nat.prime_two]
  have hmod : ((7 : ℕ) : ℤ) ≡ -(1 : ℤ) [ZMOD 8] := by decide
  have hval := localZetaPrime_two_eq_of_ord_one (n := 7) (A := 2) (B := 1) (s := (2 : ℂ))
    (by decide) hord (by decide) (by norm_num)
  rw [ite_eq_left hmod] at hval
  have h2pow : (2 : ℂ) ^ (2 : ℂ) = 4 := by norm_num
  have h2neg : (2 : ℂ) ^ (-(2 : ℂ)) = 1 / 4 := by rw [Complex.cpow_neg, h2pow]; norm_num
  have h2neg2 : (2 : ℂ) ^ (-2 * (2 : ℂ)) = 1 / 16 := by rw [cpow_neg_two_mul, h2neg]; norm_num
  have h116 : (1 + 2 / (2 : ℂ) ^ (2 : ℂ) +
      4 * (2 : ℂ) ^ (-2 * (2 : ℂ)) / (1 - (2 : ℂ) ^ (-(2 : ℂ)))) = 11 / 6 := by
    rw [h2pow, h2neg, h2neg2]; norm_num
  have h1912 : (1 + 1 / (2 : ℂ) ^ (2 : ℂ) +
      4 * (2 : ℂ) ^ (-2 * (2 : ℂ)) / (1 - (2 : ℂ) ^ (-(2 : ℂ)))) = 19 / 12 := by
    rw [h2pow, h2neg, h2neg2]; norm_num
  refine ⟨⟨hord, hmod⟩, hval.trans h116, hval, ?_⟩
  rw [hval, h116, h1912]; norm_num

/-- Closed-form evaluation of `localZetaPrime n A B 2 s` in the regime `ord_2(|A|) = 2` when
`2 ∤ B`, `Odd n`, and `Re(s) > 1`. -/
theorem localZetaPrime_two_eq_of_ord_two {n : ℕ} {A B : ℤ} {s : ℂ} (hB : ¬ 2 ∣ B.natAbs)
    (hord : A.natAbs.factorization 2 = 2) (hn_odd : Odd n) (hs : 1 < s.re) :
    localZetaPrime n A B 2 s =
      if (n : ℤ) ≡ -B [ZMOD 8] then
        2 + 4 * (2 : ℂ) ^ (-s) / (1 - (2 : ℂ) ^ (-s))
      else if (n : ℤ) ≡ -B + 4 [ZMOD 8] then
        2
      else
        0 := by
  have hx_norm : ‖((2 : ℕ) : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one Nat.prime_two hs
  set x : ℂ := ((2 : ℕ) : ℂ) ^ (-s)
  have hx_eq : (2 : ℂ) ^ (-s) = x := rfl
  have hterm (k : ℕ) := localZetaPrime_term_eq n A B 2 s k
  rw [localZetaPrime_def]; simp_rw [hterm, hord]
  rcases odd_nat_modEq_eight_cases hn_odd hB with h0 | h4 | h26
  · rw [ite_eq_left h0]
    have h8 : (n : ZMod 8) = -(B : ZMod 8) := by simpa [modEq_int_eight_iff_zmod] using h0
    have h4z : (n : ZMod 4) = -(B : ZMod 4) := modEq_eight_to_zmod4 h0
    have hshift :
        (∑' k : ℕ, (countSqMod (2 ^ (k + 2)) (-oddModInv (2 ^ (k + 2)) B * n) : ℂ) * x ^ k) =
          (∑ k ∈ Finset.range 1,
            (countSqMod (2 ^ (k + 2)) (-oddModInv (2 ^ (k + 2)) B * n) : ℂ) * x ^ k) +
          (4 : ℂ) * x ^ 1 * (1 - x)⁻¹ := by
      refine tsum_nat_shift_geometric hx_norm fun k ↦ ?_
      rw [show k + 1 + 2 = k + 3 by omega,
        localZetaPrime_two_coeff_ge_three_of_mod_eight hB hn_odd (by omega) h8]; norm_num
    rw [hshift, Finset.sum_range_one, zero_add,
      localZetaPrime_two_coeff_two_of_mod_four hB hn_odd h4z, pow_zero, pow_one, mul_one,
      hx_eq, div_eq_mul_inv]
    push_cast; ring
  · rw [ite_eq_right (not_modEq_neg_of_add_four h4), ite_eq_left h4]
    have h8 : (n : ZMod 8) ≠ -(B : ZMod 8) := modEq_eight_ne_neg_of_add_four h4
    have h4z : (n : ZMod 4) = -(B : ZMod 4) := modEq_eight_add_four_to_zmod4 h4
    have hsum1 :
        (∑' k : ℕ, (countSqMod (2 ^ (k + 2)) (-oddModInv (2 ^ (k + 2)) B * n) : ℂ) * x ^ k) =
          ∑ k ∈ Finset.range 1,
            (countSqMod (2 ^ (k + 2)) (-oddModInv (2 ^ (k + 2)) B * n) : ℂ) * x ^ k := by
      refine tsum_nat_eq_sum_range fun k hk ↦ ?_
      rw [localZetaPrime_two_coeff_ge_three_of_ne_mod_eight hB hn_odd (by omega) h8]; simp
    rw [hsum1, Finset.sum_range_one, zero_add,
      localZetaPrime_two_coeff_two_of_mod_four hB hn_odd h4z, pow_zero, mul_one]; norm_num
  · obtain ⟨hnot0, hnot4⟩ := not_modEq_neg_and_add_four_of_add_two_or_six h26
    rw [ite_eq_right hnot0, ite_eq_right hnot4]
    have h8 : (n : ZMod 8) ≠ -(B : ZMod 8) := modEq_eight_ne_neg_of_add_two_or_six h26
    have h4z : (n : ZMod 4) ≠ -(B : ZMod 4) := modEq_eight_add_two_or_six_to_zmod4 h26
    refine (tsum_nat_eq_sum_range (m := 0) fun k _ ↦ ?_).trans (by simp)
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [zero_add, localZetaPrime_two_coeff_two_of_ne_mod_four hB hn_odd h4z]; simp
    · rw [localZetaPrime_two_coeff_ge_three_of_ne_mod_eight hB hn_odd (by omega) h8]; simp

/-- Closed-form evaluation of `localZetaPrime n A B 2 s` in the regime `3 ≤ ord_2(|A|)` when
`2 ∤ B`, `Odd n`, and `Re(s) > 1`. -/
theorem localZetaPrime_two_eq_of_three_le_ord {n : ℕ} {A B : ℤ} {s : ℂ} (hB : ¬ 2 ∣ B.natAbs)
    (hord : 3 ≤ A.natAbs.factorization 2) (hn_odd : Odd n) (hs : 1 < s.re) :
    localZetaPrime n A B 2 s =
      if (n : ℤ) ≡ -B [ZMOD 8] then 4 / (1 - (2 : ℂ) ^ (-s)) else 0 := by
  have hx_norm : ‖((2 : ℕ) : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one Nat.prime_two hs
  set x : ℂ := ((2 : ℕ) : ℂ) ^ (-s)
  have hx_eq : (2 : ℂ) ^ (-s) = x := rfl
  have hterm (k : ℕ) := localZetaPrime_term_eq n A B 2 s k
  rw [localZetaPrime_def]; simp_rw [hterm]
  by_cases h0 : (n : ℤ) ≡ -B [ZMOD 8]
  · rw [ite_eq_left h0]
    have h8 : (n : ZMod 8) = -(B : ZMod 8) := by simpa [modEq_int_eight_iff_zmod] using h0
    have hshift :
        (∑' k : ℕ, (countSqMod (2 ^ (k + A.natAbs.factorization 2))
          (-oddModInv (2 ^ (k + A.natAbs.factorization 2)) B * n) : ℂ) * x ^ k) =
          (∑ k ∈ Finset.range 0,
            (countSqMod (2 ^ (k + A.natAbs.factorization 2))
              (-oddModInv (2 ^ (k + A.natAbs.factorization 2)) B * n) : ℂ) * x ^ k) +
            (4 : ℂ) * x ^ 0 * (1 - x)⁻¹ := by
      refine tsum_nat_shift_geometric hx_norm fun k ↦ ?_
      rw [add_zero, localZetaPrime_two_coeff_ge_three_of_mod_eight hB hn_odd (by omega) h8]
      norm_num
    rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one, ← div_eq_mul_inv,
      ← hx_eq] at hshift
    exact hshift
  · rw [ite_eq_right h0]
    have h8 : (n : ZMod 8) ≠ -(B : ZMod 8) := by simpa [modEq_int_eight_iff_zmod] using h0
    refine (tsum_nat_eq_sum_range (m := 0) fun k _ ↦ ?_).trans (by simp)
    rw [localZetaPrime_two_coeff_ge_three_of_ne_mod_eight hB hn_odd (by omega) h8]; simp

/-! ### Absolute convergence and the Euler product for `Z_{n, A, B}(s)` -/

private lemma summable_norm_dirichletZetaN_aux {n : ℕ} {A B : ℤ} {s : ℂ} (hA : 0 < A)
    (hAB : Nat.Coprime A.natAbs B.natAbs) (hn : 0 < n) (hn_odd : Odd n) (hn_sq : Squarefree n)
    (hs : 1 < s.re) :
    Summable fun m : ℕ ↦
      ‖if 0 < m ∧ Nat.Coprime m B.natAbs then
        (countQuadCongruence A B m n : ℂ) / (m : ℂ) ^ s
      else 0‖ := by
  let ε : ℝ := (s.re - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨K, _, hK⟩ := TauCeti.exists_pow_card_primeFactors_le_mul_rpow (C := 2) (by norm_num) hε
  have hpow_ne : ∀ m : ℕ, m ≠ 0 → m * A.natAbs ≠ 0 :=
    fun m hm ↦ mul_ne_zero hm (Int.natAbs_ne_zero.mpr hA.ne')
  have hsum_p : Summable fun m : ℕ ↦ (4 * K * (A.natAbs : ℝ) ^ ε) * ((m : ℝ) ^ (s.re - ε))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by dsimp [ε]; linarith)).mul_left _
  refine hsum_p.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  split_ifs with hm
  · rcases hm with ⟨hm_pos, hmB⟩
    have hle_real : (countQuadCongruence A B m n : ℝ) ≤
        4 * (2 : ℝ) ^ (m * A.natAbs).primeFactors.card := by
      exact_mod_cast countQuadCongruence_le hn_sq hn_odd hn hAB hmB hA hm_pos
    have hcard_le : (2 : ℝ) ^ (m * A.natAbs).primeFactors.card ≤
        K * (A.natAbs : ℝ) ^ ε * (m : ℝ) ^ ε := by
      have hk := hK (m * A.natAbs) (hpow_ne m hm_pos.ne')
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg A.natAbs)] at hk
      linarith [hk]
    have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hm_pos, Complex.norm_natCast]
    have hnum : (countQuadCongruence A B m n : ℝ) ≤
        (4 * K * (A.natAbs : ℝ) ^ ε) * (m : ℝ) ^ ε := by nlinarith
    have hrpow : (m : ℝ) ^ ε / (m : ℝ) ^ s.re = ((m : ℝ) ^ (s.re - ε))⁻¹ := by
      rw [Real.rpow_sub hm_pos_r, div_eq_mul_inv, inv_div, div_eq_mul_inv, mul_comm]
    calc (countQuadCongruence A B m n : ℝ) / (m : ℝ) ^ s.re
        ≤ ((4 * K * (A.natAbs : ℝ) ^ ε) * (m : ℝ) ^ ε) / (m : ℝ) ^ s.re := by gcongr
      _ = (4 * K * (A.natAbs : ℝ) ^ ε) * ((m : ℝ) ^ ε / (m : ℝ) ^ s.re) := mul_div_assoc _ _ _
      _ = (4 * K * (A.natAbs : ℝ) ^ ε) * ((m : ℝ) ^ (s.re - ε))⁻¹ := by rw [hrpow]
  · rw [norm_zero]; positivity

private lemma countQuadCongruence_eq_prod_superset {A B : ℤ} {m n : ℕ} {S : Finset ℕ}
    (hmB : Nat.Coprime m B.natAbs) (hAB : Nat.Coprime A.natAbs B.natAbs)
    (hA : 0 < A) (hm : 0 < m) (hS : (m * A.natAbs).primeFactors ⊆ S) :
    countQuadCongruence A B m n =
      ∏ p ∈ S,
        countSqMod (p ^ (m * A.natAbs).factorization p)
          (-oddModInv (p ^ (m * A.natAbs).factorization p) B * n) := by
  have hA_ne : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA.ne'
  rw [countQuadCongruence_eq_prod_primeFactors_local hmB hAB hA hm, Finset.prod_subset hS]
  intro p _ hp_not
  by_cases hp : p.Prime
  · have hndvd : ¬ p ∣ m * A.natAbs := fun h ↦
      hp_not (Nat.mem_primeFactors.mpr ⟨hp, h, mul_ne_zero hm.ne' hA_ne⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]; exact countSqMod_one _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]; exact countSqMod_one _

private lemma countQuadCongruence_mul_eq {A B : ℤ} {m₁ m₂ n : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcop : Nat.Coprime m₁ m₂)
    (hm₁B : Nat.Coprime m₁ B.natAbs) (hm₂B : Nat.Coprime m₂ B.natAbs)
    (hAB : Nat.Coprime A.natAbs B.natAbs) (hA : 0 < A) :
    countQuadCongruence A B (m₁ * m₂) n * countQuadCongruence A B 1 n =
      countQuadCongruence A B m₁ n * countQuadCongruence A B m₂ n := by
  have hA_ne : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA.ne'
  set S : Finset ℕ := (m₁ * m₂ * A.natAbs).primeFactors
  have hm12_pos : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
  have hS1 : (1 * A.natAbs).primeFactors ⊆ S := by
    rw [one_mul]
    exact Nat.primeFactors_mono (dvd_mul_left A.natAbs (m₁ * m₂)) (mul_ne_zero hm12_pos.ne' hA_ne)
  have hSm₁ : (m₁ * A.natAbs).primeFactors ⊆ S :=
    Nat.primeFactors_mono ⟨m₂, by ring⟩ (mul_ne_zero hm12_pos.ne' hA_ne)
  have hSm₂ : (m₂ * A.natAbs).primeFactors ⊆ S :=
    Nat.primeFactors_mono ⟨m₁, by ring⟩ (mul_ne_zero hm12_pos.ne' hA_ne)
  rw [countQuadCongruence_eq_prod_superset (hm₁B.mul_left hm₂B) hAB hA hm12_pos (Subset.refl _),
    countQuadCongruence_eq_prod_superset (Nat.coprime_one_left _) hAB hA one_pos hS1,
    countQuadCongruence_eq_prod_superset hm₁B hAB hA hm₁ hSm₁,
    countQuadCongruence_eq_prod_superset hm₂B hAB hA hm₂ hSm₂,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hpS ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have h1 : (1 * A.natAbs).factorization p = A.natAbs.factorization p := by rw [one_mul]
  have hf1 : (m₁ * A.natAbs).factorization p = m₁.factorization p + A.natAbs.factorization p := by
    rw [Nat.factorization_mul hm₁.ne' hA_ne, Finsupp.add_apply]
  have hf2 : (m₂ * A.natAbs).factorization p = m₂.factorization p + A.natAbs.factorization p := by
    rw [Nat.factorization_mul hm₂.ne' hA_ne, Finsupp.add_apply]
  have hf12 : (m₁ * m₂ * A.natAbs).factorization p =
      m₁.factorization p + m₂.factorization p + A.natAbs.factorization p := by
    rw [Nat.factorization_mul hm12_pos.ne' hA_ne, Nat.factorization_mul hm₁.ne' hm₂.ne',
      Finsupp.add_apply, Finsupp.add_apply]
  rw [h1, hf1, hf2, hf12]
  by_cases hp1 : p ∣ m₁
  · have hp2 : ¬ p ∣ m₂ := fun h ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp1 h)
    rw [Nat.factorization_eq_zero_of_not_dvd hp2, add_zero, zero_add]
  · rw [Nat.factorization_eq_zero_of_not_dvd hp1, zero_add, zero_add]; ring

private lemma countQuadCongruence_primePow_mul_eq {A B : ℤ} {p e n : ℕ}
    (hp : p.Prime) (hpeB : Nat.Coprime (p ^ e) B.natAbs)
    (hAB : Nat.Coprime A.natAbs B.natAbs) (hA : 0 < A) :
    countQuadCongruence A B (p ^ e) n *
        countSqMod (p ^ A.natAbs.factorization p)
          (-((n : ℤ) * oddModInv (p ^ A.natAbs.factorization p) B)) =
      countSqMod (p ^ (e + A.natAbs.factorization p))
          (-((n : ℤ) * oddModInv (p ^ (e + A.natAbs.factorization p)) B)) *
        countQuadCongruence A B 1 n := by
  have hA_ne : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA.ne'
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  set S : Finset ℕ := insert p A.natAbs.primeFactors
  have hSpe : (p ^ e * A.natAbs).primeFactors ⊆ S := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    rcases hq_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hqp | hqA
    · exact Finset.mem_insert.mpr
        (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hqp)))
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hq_prime, hqA, hA_ne⟩)
  have hprod_pe := countQuadCongruence_eq_prod_superset (n := n) hpeB hAB hA hpe_pos hSpe
  have hprod_1 : countQuadCongruence A B 1 n =
      ∏ q ∈ S,
        countSqMod (q ^ A.natAbs.factorization q)
          (-oddModInv (q ^ A.natAbs.factorization q) B * n) := by
    have h := countQuadCongruence_eq_prod_superset (S := S) (n := n) (Nat.coprime_one_left _) hAB
      hA one_pos (by rw [one_mul]; exact Finset.subset_insert p _)
    simpa only [one_mul] using h
  rw [hprod_pe, hprod_1, ← Finset.mul_prod_erase S _ (Finset.mem_insert_self p _),
    ← Finset.mul_prod_erase S _ (Finset.mem_insert_self p _)]
  have hq_rest :
      ∏ q ∈ S.erase p,
        countSqMod (q ^ (p ^ e * A.natAbs).factorization q)
          (-oddModInv (q ^ (p ^ e * A.natAbs).factorization q) B * n) =
      ∏ q ∈ S.erase p,
        countSqMod (q ^ A.natAbs.factorization q)
          (-oddModInv (q ^ A.natAbs.factorization q) B * n) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hfac_q : (p ^ e * A.natAbs).factorization q = A.natAbs.factorization q := by
      rw [Nat.factorization_mul hpe_pos.ne' hA_ne, Finsupp.add_apply,
        Nat.Prime.factorization_pow hp, Finsupp.single_eq_of_ne hqp, zero_add]
    rw [hfac_q]
  have hfac_p : (p ^ e * A.natAbs).factorization p = e + A.natAbs.factorization p := by
    rw [Nat.factorization_mul hpe_pos.ne' hA_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
  rw [hq_rest, hfac_p,
    show (-oddModInv (p ^ (e + A.natAbs.factorization p)) B * (n : ℤ)) =
      -((n : ℤ) * oddModInv (p ^ (e + A.natAbs.factorization p)) B) by ring,
    show (-oddModInv (p ^ A.natAbs.factorization p) B * (n : ℤ)) =
      -((n : ℤ) * oddModInv (p ^ A.natAbs.factorization p) B) by ring]
  ring

private lemma localZetaPrime_eq_zero_of_base_eq_zero {n : ℕ} {A B : ℤ} {p : ℕ} {s : ℂ}
    (hp : p.Prime) (hpB : ¬ p ∣ B.natAbs) (hA : 0 < A) (hpA : p ∣ A.natAbs)
    (hn_odd : Odd n) (hn_sq : Squarefree n)
    (hc0 : countSqMod (p ^ A.natAbs.factorization p)
      (-((n : ℤ) * oddModInv (p ^ A.natAbs.factorization p) B)) = 0) :
    localZetaPrime n A B p s = 0 ∧
      ∀ k : ℕ, countSqMod (p ^ (k + A.natAbs.factorization p))
        (-oddModInv (p ^ (k + A.natAbs.factorization p)) B * n) = 0 := by
  have hα_pos : 0 < A.natAbs.factorization p :=
    hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hA.ne') hpA
  have hc0' : countSqMod (p ^ A.natAbs.factorization p)
      (-oddModInv (p ^ A.natAbs.factorization p) B * n) = 0 := by
    rwa [show (-oddModInv (p ^ A.natAbs.factorization p) B * (n : ℤ)) =
      -((n : ℤ) * oddModInv (p ^ A.natAbs.factorization p) B) by ring]
  have hall : ∀ k : ℕ, countSqMod (p ^ (k + A.natAbs.factorization p))
      (-oddModInv (p ^ (k + A.natAbs.factorization p)) B * n) = 0 := by
    intro k
    have hk_pos : 0 < k + A.natAbs.factorization p := by omega
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [localZetaPrime_two_coeff n hpB hn_odd hα_pos] at hc0'
      rw [localZetaPrime_two_coeff n hpB hn_odd hk_pos]
      by_cases hα1 : A.natAbs.factorization 2 = 1
      · rw [ite_eq_left hα1] at hc0'; exact absurd hc0' one_ne_zero
      · by_cases hα2 : A.natAbs.factorization 2 = 2
        · rw [ite_eq_right hα1, ite_eq_left hα2] at hc0'
          have h4ne : (n : ZMod 4) ≠ -(B : ZMod 4) := fun h4 ↦ by
            rw [ite_eq_left h4] at hc0'; exact absurd hc0' (by decide)
          have h8ne : (n : ZMod 8) ≠ -(B : ZMod 8) := fun h8 ↦
            h4ne (modEq_eight_to_zmod4 (modEq_int_eight_iff_zmod.mpr (by
              simpa only [Int.cast_natCast, Int.cast_neg] using h8)))
          have hne1 : k + A.natAbs.factorization 2 ≠ 1 := by omega
          by_cases h2 : k + A.natAbs.factorization 2 = 2
          · rw [ite_eq_right hne1, ite_eq_left h2, ite_eq_right h4ne]
          · rw [ite_eq_right hne1, ite_eq_right h2, ite_eq_right h8ne]
        · have hα3 : 3 ≤ A.natAbs.factorization 2 := by omega
          rw [ite_eq_right hα1, ite_eq_right hα2] at hc0'
          have h8ne : (n : ZMod 8) ≠ -(B : ZMod 8) := fun h8 ↦ by
            rw [ite_eq_left h8] at hc0'; exact absurd hc0' (by decide)
          rw [ite_eq_right (show k + A.natAbs.factorization 2 ≠ 1 by omega),
            ite_eq_right (show k + A.natAbs.factorization 2 ≠ 2 by omega), ite_eq_right h8ne]
    · by_cases hpn : p ∣ n
      · have hp2n : ¬ p ^ 2 ∣ n := fun h ↦
          hp.not_dvd_one (Nat.dvd_one.mpr
            (Nat.isUnit_iff.mp (hn_sq p (by simpa only [sq] using h))))
        rw [countSqMod_prime_pow_neg_oddModInv_of_exact_dvd hp (dvd_pow_self p hα_pos.ne')
          (pow_pos hp.pos _) (isCoprime_int_pow_of_not_dvd hp hpB _) hpn hp2n hα_pos] at hc0'
        have hne1 : A.natAbs.factorization p ≠ 1 := fun h1 ↦ by
          rw [ite_eq_left h1] at hc0'; exact absurd hc0' one_ne_zero
        rw [countSqMod_prime_pow_neg_oddModInv_of_exact_dvd hp (dvd_pow_self p hk_pos.ne')
          (pow_pos hp.pos _) (isCoprime_int_pow_of_not_dvd hp hpB _) hpn hp2n hk_pos,
          ite_eq_right (by omega)]
      · have hconst0 := countSqMod_prime_pow_neg_oddModInv_of_not_dvd hp hp2
          (dvd_pow_self p hα_pos.ne') (pow_pos hp.pos _)
          (isCoprime_int_pow_of_not_dvd hp hpB _) hpn hα_pos
        have hconstk := countSqMod_prime_pow_neg_oddModInv_of_not_dvd hp hp2
          (dvd_pow_self p hk_pos.ne') (pow_pos hp.pos _)
          (isCoprime_int_pow_of_not_dvd hp hpB _) hpn hk_pos
        rw [hc0'] at hconst0; omega
  refine ⟨?_, hall⟩
  rw [localZetaPrime_def]
  refine (tsum_nat_eq_sum_range (m := 0) fun k _ ↦ ?_).trans (by simp)
  rw [localZetaPrime_term_eq n A B p s k, hall k]; simp

private lemma hasProd_of_factor_zero {ι : Type*} (f : ι → ℂ) {i₀ : ι} (hi₀ : f i₀ = 0) :
    HasProd f 0 := by
  change Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, f i) atTop (𝓝 0)
  exact tendsto_atTop_of_eventually_const (i₀ := {i₀}) fun s hs ↦
    Finset.prod_eq_zero (hs (Finset.mem_singleton_self i₀)) hi₀

private lemma hasProd_mul_finite_support {ι : Type*} {c u : ι → ℂ} {L : ℂ}
    (hu : HasProd u L) (S : Finset ι) (hc : ∀ i, i ∉ S → c i = 1) :
    HasProd (fun i ↦ c i * u i) ((∏ i ∈ S, c i) * L) := by
  have hmul : Tendsto (fun T : Finset ι ↦ (∏ i ∈ S, c i) * ∏ i ∈ T, u i) atTop
      (𝓝 ((∏ i ∈ S, c i) * L)) := tendsto_const_nhds.mul hu
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop S] with T hST
  rw [Finset.prod_mul_distrib, Finset.prod_subset hST fun i _ hiS ↦ hc i hiS]

/-- The Euler product expansion for $Z_{n, A, B}(s)$ on $\mathrm{Re}(s) > 1$:
`∏'_{p ∤ B} Z_{n, A, B, p}(s) = Z_{n, A, B}(s)`. -/
theorem dirichletZetaN_eq_tprod {n : ℕ} {A B : ℤ} {s : ℂ} (hA : 0 < A)
    (hAB : IsCoprime A B) (hn : 0 < n) (hn_odd : Odd n) (hn_sq : Squarefree n)
    (hs : 1 < s.re) :
    HasProd (fun p : { p : ℕ // p.Prime ∧ ¬ p ∣ B.natAbs } ↦ localZetaPrime n A B p.1 s)
      (dirichletZetaN n A B s) := by
  have hAB_nat : Nat.Coprime A.natAbs B.natAbs := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd] at hAB
    exact Nat.coprime_iff_gcd_eq_one.mpr hAB
  have hA_ne : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA.ne'
  rw [dirichletZetaN_eq_tsum_countQuadCongruence hA hAB_nat]
  let c₀ : ℕ → ℕ := fun p ↦
    countSqMod (p ^ A.natAbs.factorization p)
      (-((n : ℤ) * oddModInv (p ^ A.natAbs.factorization p) B))
  let C₀ : ℕ := countQuadCongruence A B 1 n
  have hC₀_prod : C₀ = ∏ p ∈ A.natAbs.primeFactors, c₀ p := by
    dsimp [C₀, c₀]
    rw [countQuadCongruence_eq_prod_primeFactors_local (Nat.coprime_one_left _) hAB_nat hA one_pos,
      one_mul]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    congr 1; ring
  by_cases hC₀ : C₀ = 0
  · rw [hC₀_prod, Finset.prod_eq_zero_iff] at hC₀
    obtain ⟨p₀, hp₀_mem, hp₀_zero⟩ := hC₀
    have hp₀ : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
    have hp₀A : p₀ ∣ A.natAbs := Nat.dvd_of_mem_primeFactors hp₀_mem
    have hp₀B : ¬ p₀ ∣ B.natAbs := fun h ↦
      hp₀.not_dvd_one (hAB_nat.gcd_eq_one ▸ Nat.dvd_gcd hp₀A h)
    obtain ⟨hloc0, hall0⟩ :=
      localZetaPrime_eq_zero_of_base_eq_zero hp₀ hp₀B hA hp₀A hn_odd hn_sq hp₀_zero
    have hzeta0 : (∑' m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs },
        (countQuadCongruence A B m.1 n : ℂ) / (m.1 : ℂ) ^ s) = 0 := by
      have hfun : (fun m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ↦
          (countQuadCongruence A B m.1 n : ℂ) / (m.1 : ℂ) ^ s) = fun _ ↦ 0 := by
        ext m
        have hm_prod :=
          countQuadCongruence_eq_prod_primeFactors_local (n := n) m.2.2 hAB_nat hA m.2.1
        have hp₀_mA : p₀ ∈ (m.1 * A.natAbs).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp₀, dvd_mul_of_dvd_right hp₀A m.1,
            mul_ne_zero m.2.1.ne' hA_ne⟩
        have hfac_eq : (m.1 * A.natAbs).factorization p₀ =
            m.1.factorization p₀ + A.natAbs.factorization p₀ := by
          rw [Nat.factorization_mul m.2.1.ne' hA_ne, Finsupp.add_apply]
        have hfactor_zero :
            countSqMod (p₀ ^ (m.1 * A.natAbs).factorization p₀)
              (-oddModInv (p₀ ^ (m.1 * A.natAbs).factorization p₀) B * n) = 0 := by
          rw [hfac_eq]; exact hall0 (m.1.factorization p₀)
        have hc_zero : countQuadCongruence A B m.1 n = 0 := by
          rw [hm_prod]; exact Finset.prod_eq_zero hp₀_mA hfactor_zero
        simp [hc_zero]
      rw [hfun, tsum_zero]
    rw [hzeta0]
    exact hasProd_of_factor_zero _ (i₀ := ⟨p₀, hp₀, hp₀B⟩) hloc0
  · have hC₀_ne : (C₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC₀
    have hc₀_ne : ∀ p : ℕ, (c₀ p : ℂ) ≠ 0 := by
      intro p
      by_cases hpA : p ∈ A.natAbs.primeFactors
      · intro h0; exact hC₀ (hC₀_prod ▸ Finset.prod_eq_zero hpA (Nat.cast_eq_zero.mp h0))
      · by_cases hp : p.Prime
        · have hndvd : ¬ p ∣ A.natAbs := fun h ↦ hpA (Nat.mem_primeFactors.mpr ⟨hp, h, hA_ne⟩)
          dsimp [c₀]; rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero, countSqMod_one]
          exact Nat.cast_ne_zero.mpr one_ne_zero
        · dsimp [c₀]; rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero, countSqMod_one]
          exact Nat.cast_ne_zero.mpr one_ne_zero
    let g : ℕ → ℂ := fun m ↦
      if 0 < m ∧ Nat.Coprime m B.natAbs then
        ((countQuadCongruence A B m n : ℂ) / (C₀ : ℂ)) / (m : ℂ) ^ s
      else 0
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = 1 := by
      have h1pos : 0 < (1 : ℕ) ∧ Nat.Coprime 1 B.natAbs := ⟨one_pos, Nat.coprime_one_left _⟩
      dsimp [g]; rw [ite_eq_left h1pos]
      rw [show countQuadCongruence A B 1 n = C₀ from rfl, div_self hC₀_ne, Nat.cast_one,
        Complex.one_cpow, div_one]
    have hg_mul : ∀ {m₁ m₂ : ℕ}, Nat.Coprime m₁ m₂ → g (m₁ * m₂) = g m₁ * g m₂ := by
      intro m₁ m₂ hcop
      by_cases hm₁ : 0 < m₁
      · by_cases hm₂ : 0 < m₂
        · by_cases hm₁B : Nat.Coprime m₁ B.natAbs
          · by_cases hm₂B : Nat.Coprime m₂ B.natAbs
            · have hm12 : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
              dsimp [g]
              rw [ite_eq_left ⟨hm12, hm₁B.mul_left hm₂B⟩, ite_eq_left ⟨hm₁, hm₁B⟩,
                ite_eq_left ⟨hm₂, hm₂B⟩]
              have hcmul : (countQuadCongruence A B (m₁ * m₂) n : ℂ) * (C₀ : ℂ) =
                  (countQuadCongruence A B m₁ n : ℂ) * (countQuadCongruence A B m₂ n : ℂ) := by
                exact_mod_cast countQuadCongruence_mul_eq hm₁ hm₂ hcop hm₁B hm₂B hAB_nat hA
              have hdiv_eq : (countQuadCongruence A B (m₁ * m₂) n : ℂ) / (C₀ : ℂ) =
                  ((countQuadCongruence A B m₁ n : ℂ) / (C₀ : ℂ)) *
                    ((countQuadCongruence A B m₂ n : ℂ) / (C₀ : ℂ)) := by
                field_simp [hC₀_ne]; exact hcmul
              rw [hdiv_eq, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]; ring
            · have hm2 : g m₂ = 0 := by dsimp [g]; exact ite_eq_right (fun h ↦ hm₂B h.2)
              have hm12 : g (m₁ * m₂) = 0 := by
                dsimp [g]
                exact ite_eq_right (fun h ↦ hm₂B (h.2.coprime_dvd_left (dvd_mul_left m₂ m₁)))
              rw [hm12, hm2, mul_zero]
          · have hm1 : g m₁ = 0 := by dsimp [g]; exact ite_eq_right (fun h ↦ hm₁B h.2)
            have hm12 : g (m₁ * m₂) = 0 := by
              dsimp [g]
              exact ite_eq_right (fun h ↦ hm₁B (h.2.coprime_dvd_left (dvd_mul_right m₁ m₂)))
            rw [hm12, hm1, zero_mul]
        · have hm₂0 : m₂ = 0 := by omega
          subst hm₂0; simp [g]
      · have hm₁0 : m₁ = 0 := by omega
        subst hm₁0; simp [g]
    have hg_sum : Summable (fun m : ℕ ↦ ‖g m‖) := by
      have hbase := (summable_norm_dirichletZetaN_aux hA hAB_nat hn hn_odd hn_sq hs).mul_right
        (‖(C₀ : ℂ)‖⁻¹)
      refine hbase.congr fun m ↦ ?_
      dsimp [g]
      split_ifs with hm
      · rw [div_right_comm, norm_div, norm_div, norm_div, mul_comm, ← div_eq_inv_mul]
      · simp
    have hep := EulerProduct.eulerProduct_hasProd hg1 hg_mul hg_sum hg0
    have htsum_eq : ∑' m : ℕ, g m =
        (∑' m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs },
          (countQuadCongruence A B m.1 n : ℂ) / (m.1 : ℂ) ^ s) / (C₀ : ℂ) := by
      have hsupp : Function.support g ⊆ { m : ℕ | 0 < m ∧ Nat.Coprime m B.natAbs } := by
        intro m hm; by_contra hnot
        have hnot' : ¬ (0 < m ∧ Nat.Coprime m B.natAbs) := hnot
        exact hm (by dsimp [g]; exact ite_eq_right hnot')
      rw [← tsum_subtype_eq_of_support_subset hsupp, ← tsum_div_const]
      refine tsum_congr fun m ↦ ?_
      have hm2 : 0 < m.1 ∧ Nat.Coprime m.1 B.natAbs := m.2
      dsimp [g]; rw [ite_eq_left hm2, div_right_comm]
    rw [htsum_eq] at hep
    have hlocal_eq : ∀ p : Nat.Primes,
        ∑' e : ℕ, g (p.1 ^ e) =
          if ¬ p.1 ∣ B.natAbs then (c₀ p.1 : ℂ)⁻¹ * localZetaPrime n A B p.1 s else 1 := by
      intro p
      by_cases hpB : ¬ p.1 ∣ B.natAbs
      · rw [ite_eq_left hpB, localZetaPrime_def, ← tsum_mul_left]
        refine tsum_congr fun e ↦ ?_
        have hpe_pos : 0 < p.1 ^ e := pow_pos p.prop.pos e
        have hpeB : Nat.Coprime (p.1 ^ e) B.natAbs :=
          (p.prop.coprime_iff_not_dvd.mpr hpB).pow_left e
        have hpe_eq : ((p.1 ^ e : ℕ) : ℂ) ^ s = ((p.1 : ℕ) : ℂ) ^ ((e : ℂ) * s) := by
          rw [Nat.cast_pow]; exact (Complex.natCast_cpow_natCast_mul p.1 e s).symm
        dsimp [g]; rw [ite_eq_left ⟨hpe_pos, hpeB⟩, hpe_eq]
        have hc_ident_c : (countQuadCongruence A B (p.1 ^ e) n : ℂ) * (c₀ p.1 : ℂ) =
            (countSqMod (p.1 ^ (e + A.natAbs.factorization p.1))
              (-((n : ℤ) * oddModInv (p.1 ^ (e + A.natAbs.factorization p.1)) B)) : ℂ) *
              (C₀ : ℂ) := by
          exact_mod_cast countQuadCongruence_primePow_mul_eq p.prop hpeB hAB_nat hA
        have hcp_ne : (c₀ p.1 : ℂ) ≠ 0 := hc₀_ne p.1
        have hdiv : (countQuadCongruence A B (p.1 ^ e) n : ℂ) / (C₀ : ℂ) =
            (c₀ p.1 : ℂ)⁻¹ *
              (countSqMod (p.1 ^ (e + A.natAbs.factorization p.1))
                (-((n : ℤ) * oddModInv (p.1 ^ (e + A.natAbs.factorization p.1)) B)) : ℂ) := by
          field_simp [hC₀_ne, hcp_ne]; rw [hc_ident_c]; ring
        rw [hdiv, mul_div_assoc]
      · rw [ite_eq_right hpB]
        have hpB_dvd : p.1 ∣ B.natAbs := not_not.mp hpB
        have hsum1 : ∑' e : ℕ, g (p.1 ^ e) = ∑ e ∈ Finset.range 1, g (p.1 ^ e) := by
          refine tsum_nat_eq_sum_range fun e he ↦ ?_
          have hnot : ¬ (0 < p.1 ^ e ∧ Nat.Coprime (p.1 ^ e) B.natAbs) := fun ⟨_, hcop⟩ ↦
            p.prop.not_dvd_one (hcop.gcd_eq_one ▸
              Nat.dvd_gcd (dvd_pow_self p.1 (by omega)) hpB_dvd)
          dsimp [g]; exact ite_eq_right hnot
        rw [hsum1, Finset.sum_range_one, pow_zero, hg1]
    have hep' : HasProd
        (fun p : Nat.Primes ↦
          if ¬ p.1 ∣ B.natAbs then (c₀ p.1 : ℂ)⁻¹ * localZetaPrime n A B p.1 s else 1)
        ((∑' m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs },
          (countQuadCongruence A B m.1 n : ℂ) / (m.1 : ℂ) ^ s) / (C₀ : ℂ)) := by
      simpa only [funext hlocal_eq] using hep
    have hsub : HasProd
        (fun p : { p : Nat.Primes // ¬ p.1 ∣ B.natAbs } ↦
          (c₀ p.1.1 : ℂ)⁻¹ * localZetaPrime n A B p.1.1 s)
        ((∑' m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs },
          (countQuadCongruence A B m.1 n : ℂ) / (m.1 : ℂ) ^ s) / (C₀ : ℂ)) := by
      have hsupp : Function.mulSupport (fun p : Nat.Primes ↦
          if ¬ p.1 ∣ B.natAbs then (c₀ p.1 : ℂ)⁻¹ * localZetaPrime n A B p.1 s else 1) ⊆
          { p : Nat.Primes | ¬ p.1 ∣ B.natAbs } := by
        intro p hp; by_contra hnot; exact hp (ite_eq_right hnot)
      have hsub' := (hasProd_subtype_iff_of_mulSupport_subset hsupp).mpr hep'
      refine hsub'.congr_fun fun p ↦ ?_
      have hp2 : ¬ p.1.1 ∣ B.natAbs := p.2
      exact (ite_eq_left hp2).symm
    let e_primes : { p : Nat.Primes // ¬ p.1 ∣ B.natAbs } ≃
        { p : ℕ // p.Prime ∧ ¬ p ∣ B.natAbs } :=
      { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
        invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub_eq := e_primes.symm.hasProd_iff.mpr hsub
    let S_A : Finset { p : ℕ // p.Prime ∧ ¬ p ∣ B.natAbs } :=
      A.natAbs.primeFactors.attach.image fun p ↦
        ⟨p.1, Nat.prime_of_mem_primeFactors p.2, fun hB ↦
          (Nat.prime_of_mem_primeFactors p.2).not_dvd_one
            (hAB_nat.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors p.2) hB)⟩
    have hfin := hasProd_mul_finite_support hsub_eq S_A (c := fun p ↦ (c₀ p.1 : ℂ)) fun p hpS ↦ by
      have hp_not_A : p.1 ∉ A.natAbs.primeFactors := fun hpA ↦
        hpS (Finset.mem_image.mpr ⟨⟨p.1, hpA⟩, Finset.mem_attach _ _, rfl⟩)
      have hndvd : ¬ p.1 ∣ A.natAbs := fun h ↦
        hp_not_A (Nat.mem_primeFactors.mpr ⟨p.2.1, h, hA_ne⟩)
      dsimp [c₀]; rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero, countSqMod_one,
        Nat.cast_one]
    have hprod_S : ∏ p ∈ S_A, (c₀ p.1 : ℂ) = (C₀ : ℂ) := by
      rw [hC₀_prod, Nat.cast_prod]; dsimp [S_A]; rw [Finset.prod_image]
      · simp only [Finset.prod_attach A.natAbs.primeFactors (fun p ↦ (c₀ p : ℂ))]
      · intro x _ y _ hxy
        exact Subtype.ext (congrArg (Subtype.val : { p : ℕ // p.Prime ∧ ¬ p ∣ B.natAbs } → ℕ) hxy)
    rw [hprod_S, mul_div_cancel₀ _ hC₀_ne] at hfin
    refine hfin.congr_fun fun p ↦ ?_
    change localZetaPrime n A B p.1 s = (c₀ p.1 : ℂ) * ((c₀ p.1 : ℂ)⁻¹ * localZetaPrime n A B p.1 s)
    rw [← mul_assoc, mul_inv_cancel₀ (hc₀_ne p.1), one_mul]

/-! ### Factored rational gamma factors and `a_{n, A, B}(s)` -/

/-- The rational function $\gamma_{n, A, B, p}(X)$ such that
$Z_{n, A, B, p}(s) = \gamma_{n, A, B, p}(p^{-s}) \cdot \frac{1 - p^{-2s}}{1 - p^{-s}} \cdot
\left(1 - p^{-s} \left(\frac{-n B}{p}\right)\right)^{-1}$ for primes $p \nmid B$. -/
@[expose] noncomputable def gammaFactor (n : ℕ) (A B : ℤ) (p : ℕ) (x : ℂ) : ℂ :=
  if ¬ p.Prime ∨ ¬ p ∣ 2 * A.natAbs then 1
  else if p = 2 then
    let α₂ := A.natAbs.factorization 2
    let κ₂ : ℂ := (TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 : ℂ)
    if α₂ = 0 then
      if (n : ZMod 8) = -(B : ZMod 8) then 2 * x ^ 2 - x + 1
      else if (n : ZMod 8) = -(B : ZMod 8) + 4 then 1 + x + 2 * x ^ 2
      else 1 - κ₂ * x
    else if α₂ = 1 then
      if (n : ZMod 8) = -(B : ZMod 8) then (1 + x + 2 * x ^ 2) / (1 + x)
      else if (n : ZMod 8) = -(B : ZMod 8) + 4 then 1 + 2 * x
      else (1 - κ₂ * x) / (1 + x)
    else if α₂ = 2 then
      if (n : ZMod 4) = -(B : ZMod 4) then 2 else 0
    else
      if (n : ZMod 8) = -(B : ZMod 8) then 4 / (1 + x) else 0
  else
    if p ∣ n then
      if A.natAbs.factorization p = 1 then (1 + x)⁻¹ else 0
    else
      let κ := TauCeti.kroneckerSym (-((n : ℤ) * B)) p
      if κ = 1 then 2 / (1 + x)
      else if κ = -1 then 0
      else (1 - x ^ 2)⁻¹

/-- Unfolding lemma for `gammaFactor`. -/
theorem gammaFactor_def (n : ℕ) (A B : ℤ) (p : ℕ) (x : ℂ) :
    gammaFactor n A B p x =
      if ¬ p.Prime ∨ ¬ p ∣ 2 * A.natAbs then 1
      else if p = 2 then
        let α₂ := A.natAbs.factorization 2
        let κ₂ : ℂ := (TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 : ℂ)
        if α₂ = 0 then
          if (n : ZMod 8) = -(B : ZMod 8) then 2 * x ^ 2 - x + 1
          else if (n : ZMod 8) = -(B : ZMod 8) + 4 then 1 + x + 2 * x ^ 2
          else 1 - κ₂ * x
        else if α₂ = 1 then
          if (n : ZMod 8) = -(B : ZMod 8) then (1 + x + 2 * x ^ 2) / (1 + x)
          else if (n : ZMod 8) = -(B : ZMod 8) + 4 then 1 + 2 * x
          else (1 - κ₂ * x) / (1 + x)
        else if α₂ = 2 then
          if (n : ZMod 4) = -(B : ZMod 4) then 2 else 0
        else
          if (n : ZMod 8) = -(B : ZMod 8) then 4 / (1 + x) else 0
      else
        if p ∣ n then
          if A.natAbs.factorization p = 1 then (1 + x)⁻¹ else 0
        else
          let κ := TauCeti.kroneckerSym (-((n : ℤ) * B)) p
          if κ = 1 then 2 / (1 + x)
          else if κ = -1 then 0
          else (1 - x ^ 2)⁻¹ :=
  rfl

/-- For primes `p ∤ 2 |A|`, `gammaFactor n A B p x = 1`. -/
theorem gammaFactor_eq_one_of_not_dvd {n : ℕ} {A B : ℤ} {p : ℕ} {x : ℂ}
    (hp : ¬ p ∣ 2 * A.natAbs) : gammaFactor n A B p x = 1 := by
  rw [gammaFactor_def]; exact ite_eq_left (Or.inr hp)

private lemma localZetaPrime_two_eq_gammaFactor {n : ℕ} {A B : ℤ} {s : ℂ}
    (hB : ¬ 2 ∣ B.natAbs) (hn_odd : Odd n) (hs : 1 < s.re) :
    localZetaPrime n A B 2 s =
      gammaFactor n A B 2 ((2 : ℂ) ^ (-s)) *
        ((1 - (2 : ℂ) ^ (-2 * s)) / (1 - (2 : ℂ) ^ (-s))) *
        (1 - (2 : ℂ) ^ (-s) * (TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 : ℂ))⁻¹ := by
  set x : ℂ := (2 : ℂ) ^ (-s)
  have hx_eq : (2 : ℂ) ^ (-s) = x := rfl
  have h1x : 1 - x ≠ 0 := prime_cpow_neg_one_sub_ne_zero Nat.prime_two hs
  have h1ax : 1 + x ≠ 0 := prime_cpow_neg_one_add_ne_zero Nat.prime_two hs
  have hx2 : (2 : ℂ) ^ (-2 * s) = x ^ 2 := cpow_neg_two_mul 2 s
  have hκ₂_eq : TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 =
      ZMod.χ₈ (-(n : ZMod 8) * (B : ZMod 8)) := by
    rw [TauCeti.kroneckerSym_two_right]; congr 1; push_cast; ring
  have hm_odd := odd_nat_zmod8_val_mod_two hn_odd
  have hb_odd := odd_int_zmod8_val_mod_two hB
  have hκ₂_tri : TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 = 1 ∨
      TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 = -1 := by
    rw [hκ₂_eq]; exact zmod8_chi8_neg_mul_trichotomy (n : ZMod 8) (B : ZMod 8) hm_odd hb_odd
  have hnot_cond : ¬ (¬ (2 : ℕ).Prime ∨ ¬ 2 ∣ 2 * A.natAbs) :=
    not_or.mpr ⟨not_not.mpr Nat.prime_two, not_not.mpr (dvd_mul_right 2 _)⟩
  have hx_inv : 1 / (2 : ℂ) ^ s = x := by rw [one_div, ← Complex.cpow_neg]
  have hx2_inv : 1 / (2 : ℂ) ^ (2 * s) = x ^ 2 := by
    rw [one_div, cpow_two_mul, ← inv_pow, ← Complex.cpow_neg]
  have h2s : 2 / (2 : ℂ) ^ s = 2 * x := by rw [div_eq_mul_inv, ← one_div, hx_inv]
  have h22s : 2 / (2 : ℂ) ^ (2 * s) = 2 * x ^ 2 := by rw [div_eq_mul_inv, ← one_div, hx2_inv]
  rw [gammaFactor_def, ite_eq_right hnot_cond, ite_eq_left rfl]; dsimp only
  rcases odd_nat_modEq_eight_cases hn_odd hB with h0 | h4 | h26
  · have h8 : (n : ZMod 8) = -(B : ZMod 8) := by simpa [modEq_int_eight_iff_zmod] using h0
    have h4z : (n : ZMod 4) = -(B : ZMod 4) := modEq_eight_to_zmod4 h0
    have hκ1 : TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 = 1 := by
      rw [hκ₂_eq]; exact zmod8_chi8_neg_mul_of_eq (n : ZMod 8) (B : ZMod 8) hb_odd h8
    by_cases hα0 : A.natAbs.factorization 2 = 0
    · rw [localZetaPrime_two_eq_of_ord_zero hB hα0 hn_odd hs, ite_eq_left h0, ite_eq_left hα0,
        ite_eq_left h8, hκ1, Int.cast_one, mul_one, hx2, hx_eq]; field_simp [h1x]
    · by_cases hα1 : A.natAbs.factorization 2 = 1
      · rw [localZetaPrime_two_eq_of_ord_one hB hα1 hn_odd hs, ite_eq_left h0, ite_eq_right hα0,
          ite_eq_left hα1, ite_eq_left h8, hκ1, Int.cast_one, mul_one, hx2, h2s, hx_eq]
        field_simp [h1x, h1ax]; ring
      · by_cases hα2 : A.natAbs.factorization 2 = 2
        · rw [localZetaPrime_two_eq_of_ord_two hB hα2 hn_odd hs, ite_eq_left h0, ite_eq_right hα0,
            ite_eq_right hα1, ite_eq_left hα2, ite_eq_left h4z, hκ1, Int.cast_one, mul_one,
            hx2, hx_eq]
          field_simp [h1x]; ring
        · have hα3 : 3 ≤ A.natAbs.factorization 2 := by omega
          rw [localZetaPrime_two_eq_of_three_le_ord hB hα3 hn_odd hs, ite_eq_left h0,
            ite_eq_right hα0, ite_eq_right hα1, ite_eq_right hα2, ite_eq_left h8, hκ1,
            Int.cast_one, mul_one, hx2, hx_eq]
          field_simp [h1x, h1ax]; ring
  · have hnot0 := not_modEq_neg_of_add_four h4
    have h8 : (n : ZMod 8) = -(B : ZMod 8) + 4 := by
      simpa [modEq_int_eight_iff_zmod] using h4
    have hne8 := modEq_eight_ne_neg_of_add_four h4
    have h4z : (n : ZMod 4) = -(B : ZMod 4) := modEq_eight_add_four_to_zmod4 h4
    have hκm1 : TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 = -1 := by
      rw [hκ₂_eq]; exact zmod8_chi8_neg_mul_of_eq_add_four (n : ZMod 8) (B : ZMod 8) hb_odd h8
    by_cases hα0 : A.natAbs.factorization 2 = 0
    · rw [localZetaPrime_two_eq_of_ord_zero hB hα0 hn_odd hs, ite_eq_right hnot0, ite_eq_left h4,
        ite_eq_left hα0, ite_eq_right hne8, ite_eq_left h8, hκm1, Int.cast_neg, Int.cast_one,
        hx_inv, hx2, h22s, show 1 - x * (-1 : ℂ) = 1 + x by ring]
      field_simp [h1x, h1ax]; ring
    · by_cases hα1 : A.natAbs.factorization 2 = 1
      · rw [localZetaPrime_two_eq_of_ord_one hB hα1 hn_odd hs, ite_eq_right hnot0, ite_eq_left h4,
          ite_eq_right hα0, ite_eq_left hα1, ite_eq_right hne8, ite_eq_left h8, hκm1,
          Int.cast_neg, Int.cast_one, hx2, h2s, show 1 - x * (-1 : ℂ) = 1 + x by ring]
        field_simp [h1x, h1ax]; ring
      · by_cases hα2 : A.natAbs.factorization 2 = 2
        · rw [localZetaPrime_two_eq_of_ord_two hB hα2 hn_odd hs, ite_eq_right hnot0,
            ite_eq_left h4, ite_eq_right hα0, ite_eq_right hα1, ite_eq_left hα2,
            ite_eq_left h4z, hκm1, Int.cast_neg, Int.cast_one, hx2,
            show 1 - x * (-1 : ℂ) = 1 + x by ring]
          field_simp [h1x, h1ax]; ring
        · have hα3 : 3 ≤ A.natAbs.factorization 2 := by omega
          rw [localZetaPrime_two_eq_of_three_le_ord hB hα3 hn_odd hs, ite_eq_right hnot0,
            ite_eq_right hα0, ite_eq_right hα1, ite_eq_right hα2, ite_eq_right hne8,
            zero_mul, zero_mul]
  · obtain ⟨hnot0, hnot4⟩ := not_modEq_neg_and_add_four_of_add_two_or_six h26
    have hne8 := modEq_eight_ne_neg_of_add_two_or_six h26
    have h4z := modEq_eight_add_two_or_six_to_zmod4 h26
    have hne84 : (n : ZMod 8) ≠ -(B : ZMod 8) + 4 := by
      intro h4z'
      have hc4 := zmod8_cast_four_of_eq_add_four (n : ZMod 8) (B : ZMod 8) h4z'
      rw [(zmod8_to_zmod4_nat_int n B).1, (zmod8_to_zmod4_nat_int n B).2] at hc4
      exact h4z hc4
    by_cases hα0 : A.natAbs.factorization 2 = 0
    · rw [localZetaPrime_two_eq_of_ord_zero hB hα0 hn_odd hs, ite_eq_right hnot0,
        ite_eq_right hnot4, ite_eq_left hα0, ite_eq_right hne8, ite_eq_right hne84, hx_inv, hx2]
      rcases hκ₂_tri with hκ | hκ <;> rw [hκ]
      · rw [Int.cast_one, one_mul, mul_one]; field_simp [h1x]; ring
      · rw [Int.cast_neg, Int.cast_one, show 1 - (-1 : ℂ) * x = 1 + x by ring,
          show 1 - x * (-1 : ℂ) = 1 + x by ring]
        field_simp [h1x, h1ax]; ring
    · by_cases hα1 : A.natAbs.factorization 2 = 1
      · rw [localZetaPrime_two_eq_of_ord_one hB hα1 hn_odd hs, ite_eq_right hnot0,
          ite_eq_right hnot4, ite_eq_right hα0, ite_eq_left hα1, ite_eq_right hne8,
          ite_eq_right hne84, hx2]
        rcases hκ₂_tri with hκ | hκ <;> rw [hκ]
        · rw [Int.cast_one, one_mul, mul_one]; field_simp [h1x, h1ax]; ring
        · rw [Int.cast_neg, Int.cast_one, show 1 - (-1 : ℂ) * x = 1 + x by ring,
            show 1 - x * (-1 : ℂ) = 1 + x by ring]
          field_simp [h1x, h1ax]; ring
      · by_cases hα2 : A.natAbs.factorization 2 = 2
        · rw [localZetaPrime_two_eq_of_ord_two hB hα2 hn_odd hs, ite_eq_right hnot0,
            ite_eq_right hnot4, ite_eq_right hα0, ite_eq_right hα1, ite_eq_left hα2,
            ite_eq_right h4z, zero_mul, zero_mul]
        · have hα3 : 3 ≤ A.natAbs.factorization 2 := by omega
          rw [localZetaPrime_two_eq_of_three_le_ord hB hα3 hn_odd hs, ite_eq_right hnot0,
            ite_eq_right hα0, ite_eq_right hα1, ite_eq_right hα2, ite_eq_right hne8,
            zero_mul, zero_mul]

/-- Factorization of `localZetaPrime n A B p s` through `gammaFactor n A B p ((p : ℂ) ^ (-s))`
for every prime `p ∤ B` on `Re(s) > 1`. -/
theorem localZetaPrime_eq_gammaFactor {n : ℕ} {A B : ℤ} {p : ℕ} {s : ℂ}
    (hp : p.Prime) (hpB : ¬ p ∣ B.natAbs) (hA : 0 < A) (hn_odd : Odd n)
    (hn_sq : Squarefree n) (hs : 1 < s.re) :
    localZetaPrime n A B p s =
      gammaFactor n A B p ((p : ℂ) ^ (-s)) *
        ((1 - (p : ℂ) ^ (-2 * s)) / (1 - (p : ℂ) ^ (-s))) *
        (1 - (p : ℂ) ^ (-s) * (TauCeti.kroneckerSym (-((n : ℤ) * B)) p : ℂ))⁻¹ := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact localZetaPrime_two_eq_gammaFactor hpB hn_odd hs
  · have h1x : 1 - (p : ℂ) ^ (-s) ≠ 0 := prime_cpow_neg_one_sub_ne_zero hp hs
    have h1ax : 1 + (p : ℂ) ^ (-s) ≠ 0 := prime_cpow_neg_one_add_ne_zero hp hs
    have hx2 : (p : ℂ) ^ (-2 * s) = ((p : ℂ) ^ (-s)) ^ 2 := cpow_neg_two_mul (p : ℂ) s
    have : Fact p.Prime := ⟨hp⟩
    have hkron : TauCeti.kroneckerSym (-((n : ℤ) * B)) p = @legendreSym p ⟨hp⟩ (-((n : ℤ) * B)) :=
      TauCeti.kroneckerSym_eq_legendreSym (-((n : ℤ) * B)) p hp2
    by_cases hpA : p ∣ A.natAbs
    · have hp2A : p ∣ 2 * A.natAbs := dvd_mul_of_dvd_right hpA 2
      have hnot_cond : ¬ (¬ p.Prime ∨ ¬ p ∣ 2 * A.natAbs) :=
        not_or.mpr ⟨not_not.mpr hp, not_not.mpr hp2A⟩
      rw [gammaFactor_def, ite_eq_right hnot_cond, ite_eq_right hp2]
      by_cases hpn : p ∣ n
      · have hleg0 : @legendreSym p ⟨hp⟩ (-((n : ℤ) * B)) = 0 := by
          rw [legendreSym.eq_zero_iff]; push_cast
          rw [(ZMod.natCast_eq_zero_iff n p).mpr hpn, zero_mul, neg_zero]
        rw [localZetaPrime_eq_of_dvd_of_dvd hp hp2 hpB hA hpA hpn hn_sq, ite_eq_left hpn,
          hkron, hleg0, Int.cast_zero, mul_zero, sub_zero, inv_one, mul_one, hx2]
        split_ifs
        · field_simp [h1x, h1ax]; ring
        · simp
      · have hnonzero : ((-((n : ℤ) * B) : ℤ) : ZMod p) ≠ 0 := by
          intro h0; rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
          have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
          rcases hp_int.dvd_or_dvd (dvd_neg.mp h0) with hn_dvd | hB
          · exact hpn (Int.natCast_dvd.mp hn_dvd)
          · exact hpB (Int.natCast_dvd.mp (Int.natAbs_dvd.mpr hB))
        have htri : @legendreSym p ⟨hp⟩ (-((n : ℤ) * B)) = 1 ∨
            @legendreSym p ⟨hp⟩ (-((n : ℤ) * B)) = -1 :=
          legendreSym.eq_one_or_neg_one p hnonzero
        rw [localZetaPrime_eq_of_dvd_of_not_dvd hp hp2 hpB hA hpA hpn hs, ite_eq_right hpn, hkron]
        dsimp only
        rcases htri with h1 | hm1
        · rw [h1, ite_eq_left rfl, Int.cast_one, mul_one, hx2]; field_simp [h1x, h1ax]; ring
        · rw [hm1, ite_eq_right (by norm_num), ite_eq_left rfl, Int.cast_neg, Int.cast_one,
            zero_mul, zero_mul, add_neg_cancel, zero_mul]
    · have hp_not_2A : ¬ p ∣ 2 * A.natAbs := fun h ↦ by
        rcases hp.dvd_mul.mp h with h2 | hA'
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        · exact hpA hA'
      rw [gammaFactor_eq_one_of_not_dvd hp_not_2A, one_mul, hkron]
      exact localZetaPrime_eq_of_not_dvd_two_mul hp hp2 hpB hpA hn_sq hs

/-- Periodicity of `gammaFactor n A B p x` in `n` modulo `8 * |A|`. -/
theorem gammaFactor_congr {n₁ n₂ : ℕ} {A B : ℤ} {p : ℕ} {x : ℂ}
    (hn : n₁ ≡ n₂ [MOD 8 * A.natAbs]) :
    gammaFactor n₁ A B p x = gammaFactor n₂ A B p x := by
  by_cases hA0 : A = 0
  · have h8A : 8 * A.natAbs = 0 := by simp [hA0]
    rw [h8A, Nat.modEq_zero_iff] at hn; subst hn; rfl
  · rw [gammaFactor_def, gammaFactor_def]
    by_cases hnot : ¬ p.Prime ∨ ¬ p ∣ 2 * A.natAbs
    · rw [ite_eq_left hnot, ite_eq_left hnot]
    · rw [ite_eq_right hnot, ite_eq_right hnot]
      by_cases hp2 : p = 2
      · rw [ite_eq_left hp2, ite_eq_left hp2]
        have hmod8 : n₁ ≡ n₂ [MOD 8] := hn.of_dvd (dvd_mul_right 8 A.natAbs)
        have hz8 : (n₁ : ZMod 8) = (n₂ : ZMod 8) :=
          (ZMod.natCast_eq_natCast_iff n₁ n₂ 8).mpr hmod8
        have hz4 : (n₁ : ZMod 4) = (n₂ : ZMod 4) :=
          (ZMod.natCast_eq_natCast_iff n₁ n₂ 4).mpr (hmod8.of_dvd (by decide))
        have hkron2 : TauCeti.kroneckerSym (-((n₁ : ℤ) * B)) 2 =
            TauCeti.kroneckerSym (-((n₂ : ℤ) * B)) 2 := by
          rw [TauCeti.kroneckerSym_two_right, TauCeti.kroneckerSym_two_right]
          exact congrArg (fun z : ZMod 8 ↦ ZMod.χ₈ z) (by push_cast; rw [hz8])
        simp only [hz8, hz4, hkron2]
      · rw [ite_eq_right hp2, ite_eq_right hp2]
        have hp : p.Prime := not_not.mp (not_or.mp hnot).1
        have hp2A : p ∣ 2 * A.natAbs := not_not.mp (not_or.mp hnot).2
        have hpA : p ∣ A.natAbs := by
          rcases hp.dvd_mul.mp hp2A with h2 | hA'
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2) hp2
          · exact hA'
        have hmodp : n₁ ≡ n₂ [MOD p] := hn.of_dvd (dvd_mul_of_dvd_right hpA 8)
        have hdvd_iff : p ∣ n₁ ↔ p ∣ n₂ := Nat.ModEq.dvd_iff hmodp (dvd_refl p)
        have hzp : (n₁ : ZMod p) = (n₂ : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff n₁ n₂ p).mpr hmodp
        have hkronp : TauCeti.kroneckerSym (-((n₁ : ℤ) * B)) p =
            TauCeti.kroneckerSym (-((n₂ : ℤ) * B)) p := by
          have : Fact p.Prime := ⟨hp⟩
          rw [TauCeti.kroneckerSym_eq_legendreSym _ p hp2,
            TauCeti.kroneckerSym_eq_legendreSym _ p hp2]
          have heq_z : ((-((n₁ : ℤ) * B) : ℤ) : ZMod p) =
              ((-((n₂ : ℤ) * B) : ℤ) : ZMod p) := by
            push_cast; rw [hzp]
          simp only [legendreSym, heq_z]
        simp only [hdvd_iff, hkronp]

/-- Counterexample refuting the remark that when $B$ is odd the period $8 |A|$ of
`gammaFactor` can be replaced by $|A|$: for $A = 1, B = 1, p = 2$, the positive odd squarefree
integers $n_1 = 1$ and $n_2 = 3$ satisfy $1 \equiv 3 \pmod 1$, yet
`gammaFactor 1 1 1 2 (1 / 4) ≠ gammaFactor 3 1 1 2 (1 / 4)`. -/
theorem gammaFactor_period_A_counterexample :
    Odd (1 : ℤ) ∧ (1 : ℕ) ≡ (3 : ℕ) [MOD (1 : ℤ).natAbs] ∧
      Odd (1 : ℕ) ∧ Squarefree (1 : ℕ) ∧ Odd (3 : ℕ) ∧ Squarefree (3 : ℕ) ∧
      gammaFactor 1 1 1 2 (1 / 4 : ℂ) ≠ gammaFactor 3 1 1 2 (1 / 4 : ℂ) := by
  have h1 : gammaFactor 1 1 1 2 (1 / 4 : ℂ) = 3 / 4 := by
    rw [gammaFactor_def]
    have hcond : ¬ (¬ (2 : ℕ).Prime ∨ ¬ 2 ∣ 2 * (1 : ℤ).natAbs) := by decide
    have hα : (1 : ℤ).natAbs.factorization 2 = 0 := by simp
    have h8a : ((1 : ℕ) : ZMod 8) ≠ -((1 : ℤ) : ZMod 8) := by decide
    have h8b : ((1 : ℕ) : ZMod 8) ≠ -((1 : ℤ) : ZMod 8) + 4 := by decide
    have hkron : TauCeti.kroneckerSym (-(((1 : ℕ) : ℤ) * (1 : ℤ))) 2 = 1 := by
      rw [TauCeti.kroneckerSym_two_right]; decide
    rw [ite_eq_right hcond, ite_eq_left rfl]; dsimp only
    rw [ite_eq_left hα, ite_eq_right h8a, ite_eq_right h8b, hkron]; norm_num
  have h3 : gammaFactor 3 1 1 2 (1 / 4 : ℂ) = 11 / 8 := by
    rw [gammaFactor_def]
    have hcond : ¬ (¬ (2 : ℕ).Prime ∨ ¬ 2 ∣ 2 * (1 : ℤ).natAbs) := by decide
    have hα : (1 : ℤ).natAbs.factorization 2 = 0 := by simp
    have h8a : ((3 : ℕ) : ZMod 8) ≠ -((1 : ℤ) : ZMod 8) := by decide
    have h8b : ((3 : ℕ) : ZMod 8) = -((1 : ℤ) : ZMod 8) + 4 := by decide
    rw [ite_eq_right hcond, ite_eq_left rfl]; dsimp only
    rw [ite_eq_left hα, ite_eq_right h8a, ite_eq_left h8b]; norm_num
  refine ⟨by decide, by decide, by decide, squarefree_one, by decide, ?_, ?_⟩
  · exact (by decide : Nat.Prime 3).prime.squarefree
  · rw [h1, h3]; norm_num

/-! ### The finite correction product `a_{n, A, B}(s)` -/

/-- The finite correction factor
$a_{n, A, B}(s) = \prod_{p \mid 2 |A|} \gamma_{n, A, B, p}(p^{-s})$. -/
@[expose] noncomputable def aCoeff (n : ℕ) (A B : ℤ) (s : ℂ) : ℂ :=
  ∏ p ∈ (2 * A.natAbs).primeFactors, gammaFactor n A B p ((p : ℂ) ^ (-s))

/-- Unfolding lemma for `aCoeff`. -/
theorem aCoeff_def (n : ℕ) (A B : ℤ) (s : ℂ) :
    aCoeff n A B s = ∏ p ∈ (2 * A.natAbs).primeFactors, gammaFactor n A B p ((p : ℂ) ^ (-s)) :=
  rfl

/-- Periodicity of `aCoeff n A B s` in `n` modulo `8 * |A|`. -/
theorem aCoeff_congr {n₁ n₂ : ℕ} {A B : ℤ} {s : ℂ} (hn : n₁ ≡ n₂ [MOD 8 * A.natAbs]) :
    aCoeff n₁ A B s = aCoeff n₂ A B s := by
  rw [aCoeff_def, aCoeff_def]
  exact Finset.prod_congr rfl fun p _ ↦ gammaFactor_congr hn

end Papers.arxiv_2309_05861
