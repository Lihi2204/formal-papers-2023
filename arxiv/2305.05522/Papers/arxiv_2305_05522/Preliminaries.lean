module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Goodman, "On Power Sums and the
   Kummer Congruences", arXiv:2305.05522, https://arxiv.org/abs/2305.05522v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import PaperLib.NumberTheory.Supercongruence.Wolstenholme

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for "On Power Sums and the Kummer Congruences" (`arXiv:2305.05522`)

Core definitions, preliminary power-sum and Bernoulli-number congruences (Lemmas 1–3),
lifting-the-exponent helpers, and counterexamples + sharp repairs for Lemma 1 from Samuel Goodman,
*"On Power Sums and the Kummer Congruences"* (`arXiv:2305.05522`).

## Main declarations

* `Papers.arxiv_2305_05522.vParam`, `Papers.arxiv_2305_05522.dParam`,
  `Papers.arxiv_2305_05522.modulusExp`, `Papers.arxiv_2305_05522.goodmanPoly`,
  `Papers.arxiv_2305_05522.residueMultiset`, `Papers.arxiv_2305_05522.cosetResidueMultiset`:
  canonical parameters $v, d, 3a+t+v+2$, polynomial $f(x) = x^{(k+p^a(p-1))p^t} +
  x^{(k-p^a(p-1))p^t}$, and residue multisets $\mathfrak{S}$ and $\mathfrak{S}_x$.
* `Papers.arxiv_2305_05522.lemma1_counterexample_five_two`,
  `Papers.arxiv_2305_05522.lemma1_counterexample_five_fourteen`:
  counterexamples showing that Lemma 1 as stated fails at $r = 2$ and at $a = 1, r \equiv 2
  \pmod{p - 1}$.
* `Papers.arxiv_2305_05522.sum_Icc_pow_qModEq_bernoulli`,
  `Papers.arxiv_2305_05522.sum_Icc_pow_qModEq_bernoulli_succ`:
  repaired Lemma 1 ($\pmod{p^{2a + v_p(r)}}$ unconditionally for $p > 3$, $a \ge 1$, $r \ge 2$
  even; and $\pmod{p^{2a + v_p(r) + 1}}$ under the sharp extra condition $r > 2$ and
  $a \ge 2 \vee \neg (p - 1 \mid r - 2) \vee p \mid r - 1$).
* `Papers.arxiv_2305_05522.sum_Icc_pow_modEq_zero`:
  Lemma 2 ($\sum_{n=1}^{p^a} n^k \equiv 0 \pmod{p^{r+a}}$).
* `Papers.arxiv_2305_05522.isModIntegral_bernoulli_div`,
  `Papers.arxiv_2305_05522.padicValRat_bernoulli_div_nonneg`:
  Lemma 3 (Adams' Theorem: $B_s / s$ is $p$-integral for even $s \ge 2$ with $p - 1 \nmid s$).
* `Papers.arxiv_2305_05522.int_pow_add_prime_pow_sub_pow`,
  `Papers.arxiv_2305_05522.int_geomSum_dvd_of_modEq`:
  lifting-the-exponent divisibility for binomial powers and geometric sums.

## Source correspondence

* `main.tex`:
  - Introduction, Lemma 1: `lemma1_counterexample_five_two`, `lemma1_counterexample_five_fourteen`,
    `sum_Icc_pow_qModEq_bernoulli`, `sum_Icc_pow_qModEq_bernoulli_succ`.
  - Introduction, Lemma 2: `sum_Icc_pow_modEq_zero`.
  - Introduction, Lemma 3 (Adams' Theorem): `isModIntegral_bernoulli_div`,
    `padicValRat_bernoulli_div_nonneg`.
  - Section "Theorem 1" & Section "Theorem 3": `vParam`, `dParam`, `modulusExp`, `goodmanPoly`,
    `residueMultiset`, `cosetResidueMultiset`.

## Formalization Notes

* Lemma 1 in `main.tex` claims $\sum_{n=1}^{p^a} n^r \equiv p^a B_r
  \pmod{p^{2a + v_p(r) + 1}}$ for all primes $p > 3$, integers $a \ge 1$, and even $r \ge 2$.
  This fails for $r = 2$ (where $\sum_{n=1}^{p^a} n^2 - p^a B_2 = \frac{1}{2}p^{2a} +
  \frac{1}{3}p^{3a}$ has valuation $2a$) and for $a = 1$ when $p - 1 \mid r - 2$ and
  $p \nmid r - 1$ (e.g. $p = 5, a = 1, r = 14$). Unconditionally the congruence holds modulo
  $p^{2a + v_p(r)}$, and modulo $p^{2a + v_p(r) + 1}$ under the sharp extra hypothesis above.
-/

@[expose] public section

open Finset Nat Polynomial

namespace Papers.arxiv_2305_05522

/-! ### Core Parameters, Polynomial, and Residue Multisets -/

/-- The exponent parameter $v = \min(v_p(k) - 2a - 1, t)$ from Theorem 1. -/
def vParam (p a t k : ℕ) : ℕ :=
  min (padicValNat p k - (2 * a + 1)) t

/-- Definitional unfolding of `vParam`. -/
theorem vParam_def (p a t k : ℕ) :
    vParam p a t k = min (padicValNat p k - (2 * a + 1)) t :=
  rfl

/-- Upper bound $v \le v_p(k) - (2a + 1)$. -/
theorem vParam_le_left (p a t k : ℕ) :
    vParam p a t k ≤ padicValNat p k - (2 * a + 1) :=
  min_le_left _ _

/-- Upper bound $v \le t$. -/
theorem vParam_le_right (p a t k : ℕ) :
    vParam p a t k ≤ t :=
  min_le_right _ _

/-- When $p$ is prime, $k > 0$, and $p^{2a+1} \mid k$, we have $2a + 1 + v \le v_p(k)$ and
$p^{2a + 1 + v} \mid k$. -/
theorem pow_two_mul_add_one_add_vParam_dvd {p a t k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hdvd : p ^ (2 * a + 1) ∣ k) :
    2 * a + 1 + vParam p a t k ≤ padicValNat p k ∧ p ^ (2 * a + 1 + vParam p a t k) ∣ k := by
  have hle : 2 * a + 1 ≤ padicValNat p k := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hk.ne').mp hdvd
  have hv : 2 * a + 1 + vParam p a t k ≤ padicValNat p k := by
    have := vParam_le_left p a t k
    omega
  refine ⟨hv, ?_⟩
  rw [Nat.padicValNat_def] at hv
  exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hk.ne').mpr hv

/-- The root-of-unity order $d = \frac{p - 1}{\gcd(k, p - 1)}$ from Theorem 1. -/
def dParam (p k : ℕ) : ℕ :=
  (p - 1) / Nat.gcd k (p - 1)

/-- Definitional unfolding of `dParam`. -/
theorem dParam_def (p k : ℕ) :
    dParam p k = (p - 1) / Nat.gcd k (p - 1) :=
  rfl

/-- Multiplication identity $\gcd(k, p - 1) \cdot d = p - 1$. -/
theorem gcd_mul_dParam (p k : ℕ) :
    Nat.gcd k (p - 1) * dParam p k = p - 1 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right k (p - 1))

/-- Positivity of $d$ for $p > 1$. -/
theorem dParam_pos {p : ℕ} (hp : 1 < p) (k : ℕ) : 0 < dParam p k := by
  have hpos : 0 < p - 1 := by omega
  have hle : Nat.gcd k (p - 1) ≤ p - 1 := Nat.le_of_dvd hpos (Nat.gcd_dvd_right k (p - 1))
  exact Nat.div_pos hle (Nat.gcd_pos_of_pos_right k hpos)

/-- Divisibility $d \mid p - 1$. -/
theorem dParam_dvd (p k : ℕ) : dParam p k ∣ p - 1 :=
  ⟨Nat.gcd k (p - 1), (gcd_mul_dParam p k).symm.trans (mul_comm _ _)⟩

/-- The modulus exponent $3a + t + v + 2$ from Theorem 1 and Theorem 3. -/
def modulusExp (a t v : ℕ) : ℕ :=
  3 * a + t + v + 2

/-- Definitional unfolding of `modulusExp`. -/
theorem modulusExp_def (a t v : ℕ) :
    modulusExp a t v = 3 * a + t + v + 2 :=
  rfl

/-- Lower bound $2 \le 3a + t + v + 2$. -/
theorem two_le_modulusExp (a t v : ℕ) : 2 ≤ modulusExp a t v := by
  rw [modulusExp_def]
  omega

/-- The polynomial $f(x) = x^{(k + p^a(p-1)) p^t} + x^{(k - p^a(p-1)) p^t} \in \mathbb{Z}[x]$
from Lemma 4. -/
noncomputable def goodmanPoly (p a t k : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ ((k + p ^ a * (p - 1)) * p ^ t) +
    Polynomial.X ^ ((k - p ^ a * (p - 1)) * p ^ t)

/-- Definitional unfolding of `goodmanPoly`. -/
theorem goodmanPoly_def (p a t k : ℕ) :
    goodmanPoly p a t k =
      Polynomial.X ^ ((k + p ^ a * (p - 1)) * p ^ t) +
        Polynomial.X ^ ((k - p ^ a * (p - 1)) * p ^ t) :=
  rfl

/-- Evaluation of `goodmanPoly` at an integer $x$. -/
@[simp, grind =]
theorem goodmanPoly_eval (p a t k : ℕ) (x : ℤ) :
    (goodmanPoly p a t k).eval x =
      x ^ ((k + p ^ a * (p - 1)) * p ^ t) + x ^ ((k - p ^ a * (p - 1)) * p ^ t) := by
  simp [goodmanPoly_def]

/-- When $p$ is prime, $k > 0$, and $p^{2a+1} \mid k$, we have $p^a (p - 1) < k$. -/
theorem pow_mul_pred_lt_of_pow_dvd {p a k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hdvd : p ^ (2 * a + 1) ∣ k) :
    p ^ a * (p - 1) < k := by
  have hp_pos : 0 < p := hp.pos
  have h1 : p ^ a * (p - 1) < p ^ (a + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hp_pos zero_lt_one) (pow_pos hp_pos a)
  have h2 : p ^ (a + 1) ≤ p ^ (2 * a + 1) :=
    Nat.pow_le_pow_right hp_pos (by omega)
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Nat.le_of_dvd hk hdvd)

/-- Pointwise multiplicative action of a monoid `M` on `Multiset α` via `m • S = S.map (m • ·)`. -/
scoped instance instSMulMultiset {M α : Type*} [SMul M α] : SMul M (Multiset α) where
  smul m S := S.map (m • ·)

/-- Pointwise `MulAction` of a monoid `M` on `Multiset α`. -/
scoped instance instMulActionMultiset {M α : Type*} [Monoid M] [MulAction M α] :
    MulAction M (Multiset α) where
  one_smul S := by
    change S.map ((1 : M) • ·) = S
    simp [one_smul]
  mul_smul m₁ m₂ S := by
    change S.map ((m₁ * m₂) • ·) = (S.map (m₂ • ·)).map (m₁ • ·)
    simp [mul_smul]

/-- Unfolding of `m • S` on `Multiset α`. -/
@[simp]
theorem smul_multiset_eq_map {M α : Type*} [SMul M α] (m : M) (S : Multiset α) :
    m • S = S.map (m • ·) :=
  rfl

/-- The multiset $\mathfrak{S}$ of invertible residues modulo $p^{3a+t+v+2}$ attained by
$n^{(k+p^a(p-1))p^t} + n^{(k-p^a(p-1))p^t}$ as $n$ varies from $1$ to $p^{a+1}$ with
multiplicity. -/
noncomputable def residueMultiset (p a t k : ℕ) :
    Multiset (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ := by
  classical
  exact (Finset.Icc 1 (p ^ (a + 1))).val.filterMap fun (n : ℕ) ↦
    let r : ZMod (p ^ modulusExp a t (vParam p a t k)) :=
      ((goodmanPoly p a t k).eval (n : ℤ) : ℤ)
    if h : IsUnit r then some h.unit else none

/-- Definitional unfolding of `residueMultiset`. -/
theorem residueMultiset_def (p a t k : ℕ) :
    residueMultiset p a t k = by
      classical
      exact (Finset.Icc 1 (p ^ (a + 1))).val.filterMap fun (n : ℕ) ↦
        let r : ZMod (p ^ modulusExp a t (vParam p a t k)) :=
          ((goodmanPoly p a t k).eval (n : ℤ) : ℤ)
        if h : IsUnit r then some h.unit else none :=
  rfl

/-- Left multiplication action on `residueMultiset`. -/
theorem residueMultiset_smul (p a t k : ℕ)
    (g : (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ) :
    g • residueMultiset p a t k = (residueMultiset p a t k).map (g * ·) :=
  rfl

/-- The multiset $\mathfrak{S}_x$ of residues modulo $p^{3a+t+v+2}$ attained by
$n^{(k+p^a(p-1))p^t} + n^{(k-p^a(p-1))p^t}$ as $n \equiv x \pmod p$ varies from $1$ to
$p^{a+1}$ with multiplicity. -/
noncomputable def cosetResidueMultiset (p a t k x : ℕ) :
    Multiset (ZMod (p ^ modulusExp a t (vParam p a t k))) :=
  ((Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ n ≡ x [MOD p])).val.map fun (n : ℕ) ↦
    (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) :
      ZMod (p ^ modulusExp a t (vParam p a t k)))

/-- Definitional unfolding of `cosetResidueMultiset`. -/
theorem cosetResidueMultiset_def (p a t k x : ℕ) :
    cosetResidueMultiset p a t k x =
      ((Finset.Icc 1 (p ^ (a + 1))).filter (fun n ↦ n ≡ x [MOD p])).val.map fun (n : ℕ) ↦
        (((goodmanPoly p a t k).eval (n : ℤ) : ℤ) :
          ZMod (p ^ modulusExp a t (vParam p a t k))) :=
  rfl

/-! ### Preliminary Congruence & Valuation Helpers -/

/-- For a prime $p$ and $m \ge 1$, an integer cast `(a : ZMod (p ^ m))` is a unit iff `a` is
coprime to `p` (as an integer, `¬ (p : ℤ) ∣ a`). -/
theorem isUnit_intCast_zmod_prime_pow_iff {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (a : ℤ) :
    IsUnit (a : ZMod (p ^ m)) ↔ ¬ (p : ℤ) ∣ a := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have habs : IsUnit (a : ZMod (p ^ m)) ↔ IsUnit (a.natAbs : ZMod (p ^ m)) := by
    rcases Int.natAbs_eq a with ha | ha
    · conv_lhs => rw [ha]
      rw [Int.cast_natCast]
    · conv_lhs => rw [ha]
      rw [Int.cast_neg, IsUnit.neg_iff, Int.cast_natCast]
  rw [habs, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hm, Nat.coprime_comm,
    hp.coprime_iff_not_dvd, Int.natCast_dvd]

/-- For an odd prime $p$ and $1 \le k$, $(x + p^k y)^m - x^m$ is divisible by
$p^{k + v_p(m)}$ for all $x, y \in \mathbb{Z}$ and $m \in \mathbb{N}$. -/
theorem int_pow_add_prime_pow_sub_pow {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk : 1 ≤ k) (x y : ℤ) (m : ℕ) :
    ((p : ℤ) ^ (k + padicValNat p m)) ∣ (x + (p : ℤ) ^ k * y) ^ m - x ^ m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hp3 : 3 ≤ p := by
    obtain ⟨q, rfl⟩ := hp_odd
    have := hp.two_le
    omega
  set e := padicValNat p m
  have hm_dvd : p ^ e ∣ m := by
    change p ^ padicValNat p m ∣ m
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd p m
  obtain ⟨m₀, hm_eq⟩ := hm_dvd
  have hstep : ∀ (r : ℕ) (hr : 1 ≤ r) (A B : ℤ),
      ((p : ℤ) ^ (r + 1)) ∣ (A + (p : ℤ) ^ r * B) ^ p - A ^ p := by
    intro r hr A B
    rw [add_pow]
    have htop : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_self p)
    rw [← Finset.add_sum_erase _ _ htop, Nat.choose_self, Nat.cast_one, mul_one,
      Nat.sub_self, pow_zero, mul_one, add_sub_cancel_left]
    refine Finset.dvd_sum fun i hi ↦ ?_
    obtain ⟨hi_ne, hi_lt⟩ := Finset.mem_erase.mp hi
    rw [Finset.mem_range] at hi_lt
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        mul_pow, ← pow_mul]
      have hexp : r + 1 ≤ r * p := by nlinarith
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp) (B ^ p)
    · have hidvd : p ∣ p.choose i := by
        have hmul_c : i * p.choose i = p * (p - 1).choose (i - 1) := by
          have hraw := Nat.add_one_mul_choose_eq (p - 1) (i - 1)
          rw [show p - 1 + 1 = p by omega, show i - 1 + 1 = i by omega] at hraw
          linarith
        have hcop_ip : Nat.Coprime p i :=
          hp.coprime_iff_not_dvd.mpr fun hpi ↦ absurd (Nat.le_of_dvd (by omega) hpi) (by omega)
        exact hcop_ip.dvd_of_dvd_mul_left ⟨(p - 1).choose (i - 1), hmul_c⟩
      have hp_dvd : (p : ℤ) ∣ (p.choose i : ℤ) := Int.natCast_dvd_natCast.mpr hidvd
      have hsub_pos : 1 ≤ p - i := by omega
      have hpow_dvd : ((p : ℤ) ^ r) ∣ ((p : ℤ) ^ r * B) ^ (p - i) := by
        rw [mul_pow]
        have hd1 : ((p : ℤ) ^ r) ∣ ((p : ℤ) ^ r) ^ (p - i) := by
          simpa using pow_dvd_pow ((p : ℤ) ^ r) hsub_pos
        exact dvd_mul_of_dvd_left hd1 _
      have hmul : (p : ℤ) ^ (r + 1) ∣ ((p : ℤ) ^ r * B) ^ (p - i) * (p.choose i : ℤ) := by
        rw [pow_succ]
        exact mul_dvd_mul hpow_dvd hp_dvd
      simpa [mul_assoc] using dvd_mul_of_dvd_right hmul (A ^ i)
  have hpow_e : ∀ (j : ℕ) (A B : ℤ),
      ((p : ℤ) ^ (k + j)) ∣ (A + (p : ℤ) ^ k * B) ^ (p ^ j) - A ^ (p ^ j) := by
    intro j
    induction j with
    | zero =>
      intro A B
      simp
    | succ j ih =>
      intro A B
      obtain ⟨C, hC⟩ := ih A B
      have hEq : (A + (p : ℤ) ^ k * B) ^ (p ^ (j + 1)) =
          (A ^ (p ^ j) + (p : ℤ) ^ (k + j) * C) ^ p := by
        rw [pow_succ, pow_mul, ← sub_eq_iff_eq_add'.mp hC]
      have hAp : A ^ (p ^ (j + 1)) = (A ^ (p ^ j)) ^ p := by
        rw [pow_succ, pow_mul]
      rw [hEq, hAp, ← add_assoc]
      exact hstep (k + j) (by omega) (A ^ (p ^ j)) C
  obtain ⟨C, hC⟩ := hpow_e e x y
  rw [hm_eq, pow_mul, pow_mul, sub_eq_iff_eq_add'.mp hC]
  have hd := sub_dvd_pow_sub_pow (x ^ (p ^ e) + (p : ℤ) ^ (k + e) * C) (x ^ (p ^ e)) m₀
  rw [add_sub_cancel_left] at hd
  exact dvd_trans (dvd_mul_right ((p : ℤ) ^ (k + e)) C) hd

/-- Lifting-the-exponent divisibility for geometric sums: if $p$ is an odd prime,
$p \mid X - G$, and $p \nmid G$, then $p^{v_p(m)} \mid \sum_{i < m} X^{m - 1 - i} G^i$. -/
theorem int_geomSum_dvd_of_modEq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {X G : ℤ} (hXG : (p : ℤ) ∣ X - G) (hG : ¬ (p : ℤ) ∣ G) (m : ℕ) :
    ((p : ℤ) ^ padicValNat p m) ∣ ∑ i ∈ Finset.range m, X ^ (m - 1 - i) * G ^ i := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  set S : ℤ := ∑ i ∈ Finset.range m, X ^ (m - 1 - i) * G ^ i
  rcases eq_or_ne S 0 with hS0 | hS0
  · simp [hS0]
  rcases eq_or_ne X G with rfl | hne
  · have hS_eq : S = (m : ℤ) * X ^ (m - 1) := by
      simp only [S]
      have hterm : ∀ i ∈ Finset.range m, X ^ (m - 1 - i) * X ^ i = X ^ (m - 1) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [← pow_add, show m - 1 - i + i = m - 1 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hS_eq]
    have hm_dvd : p ^ padicValNat p m ∣ m := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p m
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hm_dvd) _
  · have hdiff0 : X - G ≠ 0 := sub_ne_zero.mpr hne
    have : Fact p.Prime := ⟨hp⟩
    set k := padicValInt p (X - G)
    have hk_pos : 1 ≤ k :=
      (padicValInt_dvd_iff 1 (X - G)).mp (by simpa using hXG) |>.resolve_left hdiff0
    have hpk_dvd : (p : ℤ) ^ k ∣ X - G := padicValInt_dvd (X - G)
    obtain ⟨y, hy⟩ := hpk_dvd
    have hX_eq : X = G + (p : ℤ) ^ k * y := by linarith
    have hpow_dvd := int_pow_add_prime_pow_sub_pow hp hp_odd hk_pos G y m
    rw [← hX_eq] at hpow_dvd
    have hmul_eq : (X - G) * S = X ^ m - G ^ m := by
      have hgs : (G - X) * S = G ^ m - X ^ m := by
        have hraw := (Commute.all G X).mul_geom_sum₂ m
        have hsum : (∑ i ∈ Finset.range m, G ^ i * X ^ (m - 1 - i)) = S :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rwa [hsum] at hraw
      linear_combination -hgs
    rw [← hmul_eq] at hpow_dvd
    have hle : k + padicValNat p m ≤ padicValInt p ((X - G) * S) :=
      (padicValInt_dvd_iff (k + padicValNat p m) ((X - G) * S)).mp hpow_dvd |>.resolve_left
        (mul_ne_zero hdiff0 hS0)
    rw [padicValInt.mul hdiff0 hS0] at hle
    have hvS : padicValNat p m ≤ padicValInt p S := by omega
    exact (padicValInt_dvd_iff (padicValNat p m) S).mpr (Or.inr hvS)

/-! ### Lemma 1: Counterexamples and Sharp Repairs -/

/-- Counterexample to Lemma 1 as stated at $p = 5, a = 1, r = 2$:
$\sum_{n=1}^{5} n^2 - 5 B_2 = 55 - 5/6 = 325/6 = 5^2 \cdot 13 / 6 \not\equiv 0 \pmod{5^3}$. -/
theorem lemma1_counterexample_five_two :
    ¬ Rat.QModEq (5 ^ (2 * 1 + padicValNat 5 2 + 1))
        (∑ n ∈ Finset.Icc (1 : ℕ) (5 ^ 1), (n : ℚ) ^ 2) ((5 ^ 1 : ℚ) * bernoulli 2) := by
  have hv : padicValNat 5 2 = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (by decide)
  rw [hv, Rat.qModEq_iff]
  have hdiff :
      (∑ n ∈ Finset.Icc (1 : ℕ) (5 ^ 1), (n : ℚ) ^ 2) - (5 ^ 1 : ℚ) * bernoulli 2 = 325 / 6 := by
    norm_num [Finset.sum_Icc_succ_top, bernoulli_two]
  rw [hdiff]
  intro ⟨_, hdvd⟩
  norm_num at hdvd

/-- Helper evaluation $B_{14} = 7 / 6$ via the Bernoulli recurrence. -/
private lemma bernoulli_fourteen_eq : bernoulli 14 = 7 / 6 := by
  have ho3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have ho5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have ho7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have ho9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have ho11 : bernoulli 11 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have ho13 : bernoulli 13 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hb6 : bernoulli 6 = 1 / 42 := by
    have hc72 : Nat.choose 7 2 = 21 := by decide
    have hc74 : Nat.choose 7 4 = 35 := by decide
    have h7 := sum_bernoulli 7
    simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ,
      bernoulli_zero, bernoulli_one, bernoulli_two, ho3, ho5, hb4, hc72, hc74] at h7
    norm_num at h7
    linarith
  have hb8 : bernoulli 8 = -1 / 30 := by
    have hc92 : Nat.choose 9 2 = 36 := by decide
    have hc94 : Nat.choose 9 4 = 126 := by decide
    have hc96 : Nat.choose 9 6 = 84 := by decide
    have h9 := sum_bernoulli 9
    simp only [show (9 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ,
      bernoulli_zero, bernoulli_one, bernoulli_two, ho3, hb4, ho5, hb6, ho7,
      hc92, hc94, hc96] at h9
    norm_num at h9
    linarith
  have hb10 : bernoulli 10 = 5 / 66 := by
    have hc112 : Nat.choose 11 2 = 55 := by decide
    have hc114 : Nat.choose 11 4 = 330 := by decide
    have hc116 : Nat.choose 11 6 = 462 := by decide
    have hc118 : Nat.choose 11 8 = 165 := by decide
    have h11 := sum_bernoulli 11
    simp only [show (11 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ,
      bernoulli_zero, bernoulli_one, bernoulli_two, ho3, hb4, ho5, hb6, ho7, hb8, ho9,
      hc112, hc114, hc116, hc118] at h11
    norm_num at h11
    linarith
  have hb12 : bernoulli 12 = -691 / 2730 := by
    have hc132 : Nat.choose 13 2 = 78 := by decide
    have hc134 : Nat.choose 13 4 = 715 := by decide
    have hc136 : Nat.choose 13 6 = 1716 := by decide
    have hc138 : Nat.choose 13 8 = 1287 := by decide
    have hc1310 : Nat.choose 13 10 = 286 := by decide
    have h13 := sum_bernoulli 13
    simp only [show (13 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ,
      bernoulli_zero, bernoulli_one, bernoulli_two, ho3, hb4, ho5, hb6, ho7, hb8, ho9, hb10,
      ho11, hc132, hc134, hc136, hc138, hc1310] at h13
    norm_num at h13
    linarith
  have hc152 : Nat.choose 15 2 = 105 := by decide
  have hc154 : Nat.choose 15 4 = 1365 := by decide
  have hc156 : Nat.choose 15 6 = 5005 := by decide
  have hc158 : Nat.choose 15 8 = 6435 := by decide
  have hc1510 : Nat.choose 15 10 = 3003 := by decide
  have hc1512 : Nat.choose 15 12 = 455 := by decide
  have hs := sum_bernoulli 15
  simp only [show (15 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ,
    bernoulli_zero, bernoulli_one, bernoulli_two, ho3, hb4, ho5, hb6, ho7, hb8, ho9, hb10,
    ho11, hb12, ho13, hc152, hc154, hc156, hc158, hc1510, hc1512] at hs
  norm_num at hs
  linarith

/-- Counterexample to Lemma 1 as stated at $p = 5, a = 1, r = 14$ (where $r \ge 4$ and
$r \equiv 2 \pmod{p - 1}$): $\sum_{n=1}^{5} n^{14} - 5 B_{14} \not\equiv 0 \pmod{5^3}$. -/
theorem lemma1_counterexample_five_fourteen :
    ¬ Rat.QModEq (5 ^ (2 * 1 + padicValNat 5 14 + 1))
        (∑ n ∈ Finset.Icc (1 : ℕ) (5 ^ 1), (n : ℚ) ^ 14) ((5 ^ 1 : ℚ) * bernoulli 14) := by
  have hv : padicValNat 5 14 = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (by decide)
  rw [hv, bernoulli_fourteen_eq, Rat.qModEq_iff]
  have hdiff :
      (∑ n ∈ Finset.Icc (1 : ℕ) (5 ^ 1), (n : ℚ) ^ 14) - (5 ^ 1 : ℚ) * (7 / 6) =
        38260502575 / 6 := by
    norm_num [Finset.sum_Icc_succ_top]
  rw [hdiff]
  intro ⟨_, hdvd⟩
  norm_num at hdvd

/-- For any prime $p > 3$ and any $m \in \mathbb{N}$, `(p : ℚ) * bernoulli' m` is $p$-integral. -/
private lemma isModIntegral_prime_mul_bernoulli' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (m : ℕ) :
    Rat.IsModIntegral p ((p : ℚ) * bernoulli' m) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [bernoulli'_one, mul_one_div]
    have hcop2 : (2 : ℕ).Coprime p :=
      (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    exact (Rat.isModIntegral_natCast p p).div_natCast two_ne_zero hcop2
  · rw [← bernoulli_eq_bernoulli'_of_ne_one hm1]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
    · rw [show k + k = 2 * k by omega] at hk
      subst hk
      obtain ⟨Z, hZ⟩ := Bernoulli.vonStaudt_clausen k
      set S : ℚ := ∑ q ∈ Finset.range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q
      have hB : (p : ℚ) * bernoulli (2 * k) = ((p : ℤ) * Z : ℤ) - (p : ℚ) * S := by
        have hZ' : bernoulli (2 * k) + S = (Z : ℚ) := hZ.symm
        push_cast
        linear_combination (p : ℚ) * hZ'
      rw [hB]
      refine Rat.IsModIntegral.sub (Rat.isModIntegral_intCast p ((p : ℤ) * Z)) ?_
      rw [Finset.mul_sum]
      refine Rat.isModIntegral_sum _ _ fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      obtain ⟨_, hq_prime, _⟩ := hq
      rcases eq_or_ne q p with hqp | hqp
      · subst hqp
        have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [mul_one_div, div_self hq0]
        exact Rat.isModIntegral_one q
      · have hcopq : q.Coprime p := (Nat.coprime_primes hq_prime hp).mpr hqp
        rw [mul_one_div]
        exact (Rat.isModIntegral_natCast p p).div_natCast hq_prime.ne_zero hcopq
    · have hm_gt : 1 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp at hodd
        · omega
      rw [bernoulli_eq_zero_of_odd hodd hm_gt, mul_zero]
      exact Rat.isModIntegral_zero p

/-- Binomial identity for Faulhaber terms: for $1 \le j \le r$,
`((r + 1).choose (r - j) : ℚ) / (r + 1) = (r : ℚ) * ((r - 1).choose (j - 1) : ℚ) / (j * (j + 1))`.
-/
private lemma faulhaber_coeff_identity {r j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    ((r + 1).choose (r - j) : ℚ) / (r + 1 : ℚ) =
      (r : ℚ) * ((r - 1).choose (j - 1) : ℚ) / ((j : ℚ) * (j + 1 : ℚ)) := by
  have hsymm : (r + 1).choose (r - j) = (r + 1).choose (j + 1) := by
    rw [← Nat.choose_symm (by omega : r - j ≤ r + 1),
      show r + 1 - (r - j) = j + 1 by omega]
  have h1 : (r + 1) * r.choose j = (r + 1).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq r j
  have h2 : r * (r - 1).choose (j - 1) = r.choose j * j := by
    have hraw := Nat.add_one_mul_choose_eq (r - 1) (j - 1)
    rwa [show r - 1 + 1 = r by omega, show j - 1 + 1 = j by omega] at hraw
  have hnat : (r + 1).choose (j + 1) * (j * (j + 1)) =
      (r * (r - 1).choose (j - 1)) * (r + 1) := by
    calc (r + 1).choose (j + 1) * (j * (j + 1))
        = ((r + 1).choose (j + 1) * (j + 1)) * j := by ring
      _ = ((r + 1) * r.choose j) * j := by rw [← h1]
      _ = (r.choose j * j) * (r + 1) := by ring
      _ = (r * (r - 1).choose (j - 1)) * (r + 1) := by rw [← h2]
  rw [hsymm]
  have hr1 : (r + 1 : ℚ) ≠ 0 := by positivity
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj1' : (j + 1 : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hr1 (mul_ne_zero hj0 hj1')]
  exact_mod_cast hnat

/-- Valuation bound for higher Faulhaber indices: for $p \ge 5$, $a \ge 1$, $j \ge 3$,
$2a + 2 + v_p(j(j+1)) \le a(j+1)$. -/
private lemma faulhaber_higher_index_bound {p a j : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ha : 0 < a) (hj : 3 ≤ j) :
    2 * a + 2 + padicValNat p (j * (j + 1)) ≤ a * (j + 1) := by
  have hp4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
  have hp5 : 5 ≤ p := by omega
  have hj0 : j ≠ 0 := by omega
  have hj1 : j + 1 ≠ 0 := by omega
  rw [Nat.padicValNat_def, ← Nat.factorization_def (j * (j + 1)) hp,
    Nat.factorization_mul hj0 hj1, Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_def j hp, Nat.factorization_def (j + 1) hp]
  have hcop : Nat.Coprime j (j + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right j)
  have hzero : multiplicity p j = 0 ∨ multiplicity p (j + 1) = 0 := by
    by_contra h
    push Not at h
    have hdj : p ∣ j := by
      simpa using (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hj0).mpr (Nat.pos_of_ne_zero h.1)
    have hdj1 : p ∣ j + 1 := by
      simpa using (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hj1).mpr (Nat.pos_of_ne_zero h.2)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdj hdj1)
  have hbound : multiplicity p j + multiplicity p (j + 1) ≤ j - 3 := by
    rcases hzero with h0 | h0
    · rw [h0, zero_add]
      obtain ⟨m, hm_eq⟩ : ∃ m, m = multiplicity p (j + 1) := ⟨_, rfl⟩
      rw [← hm_eq]
      rcases eq_or_ne m 0 with hm0 | hm0
      · omega
      · have hle : p ^ m ≤ j + 1 :=
          Nat.le_of_dvd (by omega) (hm_eq ▸ pow_multiplicity_dvd p (j + 1))
        have hp_le : 5 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp5 m
        have hlin : m + 4 ≤ 5 ^ m := by
          clear h0 hle hp_le hcop hj0 hj1 hm_eq
          induction m with
          | zero => omega
          | succ n ih =>
            rcases eq_or_ne n 0 with rfl | hn0
            · omega
            · have h5 : 5 ≤ 5 ^ n := Nat.le_self_pow hn0 5
              calc (n + 1) + 4 = (n + 4) + 1 := by omega
                _ ≤ 5 ^ n + 5 ^ n := by omega
                _ ≤ 5 ^ n * 5 := by omega
                _ = 5 ^ (n + 1) := (pow_succ 5 n).symm
        have hm_le : m + 4 ≤ j + 1 := by linarith
        omega
    · rw [h0, add_zero]
      obtain ⟨m, hm_eq⟩ : ∃ m, m = multiplicity p j := ⟨_, rfl⟩
      rw [← hm_eq]
      rcases eq_or_ne m 0 with hm0 | hm0
      · omega
      · have hle : p ^ m ≤ j := Nat.le_of_dvd (by omega) (hm_eq ▸ pow_multiplicity_dvd p j)
        have hp_le : 5 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp5 m
        have hlin : m + 3 ≤ 5 ^ m := by
          clear h0 hle hp_le hcop hj0 hj1 hm_eq
          induction m with
          | zero => omega
          | succ n ih =>
            rcases eq_or_ne n 0 with rfl | hn0
            · omega
            · have h5 : 5 ≤ 5 ^ n := Nat.le_self_pow hn0 5
              calc (n + 1) + 3 = (n + 3) + 1 := by omega
                _ ≤ 5 ^ n + 5 ^ n := by omega
                _ ≤ 5 ^ n * 5 := by omega
                _ = 5 ^ (n + 1) := (pow_succ 5 n).symm
        have hm_le : m + 3 ≤ j := by linarith
        omega
  have ha_mul : 2 * a + (j - 1) ≤ a * (j + 1) := by
    have h1 : j - 1 ≤ a * (j - 1) := Nat.le_mul_of_pos_left (j - 1) ha
    have h2 : a * (j + 1) = 2 * a + a * (j - 1) := by
      zify [show 1 ≤ j by omega]
      ring
    linarith
  have hstep1 : 2 * a + 2 + (multiplicity p j + multiplicity p (j + 1)) ≤ 2 * a + (j - 1) := by
    omega
  exact le_trans hstep1 ha_mul

/-- Decomposition $n = p^{v_p(n)} \cdot (n / p^{v_p(n)})$ for prime $p$. -/
private lemma prime_pow_padicValNat_mul_div {p n : ℕ} (hp : p.Prime) :
    p ^ padicValNat p n * (n / p ^ padicValNat p n) = n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hp]
  exact Nat.ordProj_mul_ordCompl_eq_self n p

/-- Common Faulhaber congruence engine for repaired Lemma 1: for prime $p > 3$, $a \ge 1$,
even $r \ge 2$, and exponent $E \le 2a + v_p(r) + 1$ such that the $j = 1$ and $j = 2$
Faulhaber remainder terms are congruent to $0$ modulo $p^E$, we have
$\sum_{n=1}^{p^a} n^r \equiv p^a B_r \pmod{p^E}$. -/
private lemma sum_Icc_pow_qModEq_bernoulli_of_terms {p a r E : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ha : 0 < a) (hr_pos : 0 < r) (hr_even : Even r) (hE : E ≤ 2 * a + padicValNat p r + 1)
    (hT1 : Rat.QModEq (p ^ E)
      (bernoulli' (r - 1) * ((r + 1).choose (r - 1) : ℚ) * (p ^ a : ℚ) ^ 2 / (r + 1 : ℚ)) 0)
    (hT2 : 2 ≤ r → Rat.QModEq (p ^ E)
      (bernoulli' (r - 2) * ((r + 1).choose (r - 2) : ℚ) * (p ^ a : ℚ) ^ 3 / (r + 1 : ℚ)) 0) :
    Rat.QModEq (p ^ E) (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ r)
      ((p ^ a : ℚ) * bernoulli r) := by
  have hIco : (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ r) =
      ∑ n ∈ Finset.Ico 1 (p ^ a + 1), (n : ℚ) ^ r := rfl
  rw [hIco, sum_Ico_pow]
  have hr1 : r ≠ 1 := by
    obtain ⟨m, rfl⟩ := hr_even
    omega
  have htop : r ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_self r)
  rw [← Finset.add_sum_erase _ _ htop]
  have hmain :
      bernoulli' r * ((r + 1).choose r : ℚ) * ((p ^ a : ℕ) : ℚ) ^ (r + 1 - r) / (r + 1 : ℚ) =
      (p ^ a : ℚ) * bernoulli r := by
    rw [show r + 1 - r = 1 by omega, pow_one, Nat.choose_succ_self_right,
      ← bernoulli_eq_bernoulli'_of_ne_one hr1]
    have hr_ne : (r + 1 : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hr_ne]
  rw [hmain]
  suffices hrem : Rat.QModEq (p ^ E)
      (∑ x ∈ (Finset.range (r + 1)).erase r,
        bernoulli' x * ((r + 1).choose x : ℚ) * ((p ^ a : ℕ) : ℚ) ^ (r + 1 - x) / (r + 1 : ℚ)) 0 by
    simpa using (Rat.QModEq.refl (p ^ E) ((p ^ a : ℚ) * bernoulli r)).add hrem
  have hbij :
      (∑ x ∈ (Finset.range (r + 1)).erase r,
        bernoulli' x * ((r + 1).choose x : ℚ) * ((p ^ a : ℕ) : ℚ) ^ (r + 1 - x) / (r + 1 : ℚ)) =
      ∑ j ∈ Finset.Ico 1 (r + 1),
        bernoulli' (r - j) * ((r + 1).choose (r - j) : ℚ) *
          (p ^ a : ℚ) ^ (j + 1) / (r + 1 : ℚ) := by
    refine Finset.sum_bij' (fun x _ ↦ r - x) (fun j _ ↦ r - j) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_range] at hx
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_range] at hx
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      omega
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_range] at hx
      rw [show r + 1 - x = (r - x) + 1 by omega, show r - (r - x) = x by omega]
      push_cast
      rfl
  rw [hbij, show (0 : ℚ) = ∑ _ ∈ Finset.Ico 1 (r + 1), (0 : ℚ) by simp]
  refine Rat.QModEq.sum (Finset.Ico 1 (r + 1)) fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rcases eq_or_ne j 1 with rfl | hj1
  · exact hT1
  rcases eq_or_ne j 2 with rfl | hj2
  · exact hT2 (by omega)
  have hj3 : 3 ≤ j := by omega
  have hjr : j ≤ r := by omega
  have hcoeff := faulhaber_coeff_identity (r := r) (j := j) (by omega) hjr
  have : Fact p.Prime := ⟨hp⟩
  set vr := padicValNat p r
  set r' := r / p ^ vr
  have hr_decomp : p ^ vr * r' = r := prime_pow_padicValNat_mul_div hp
  have hr'_cop : r'.Coprime p := by
    dsimp only [vr, r']
    rw [Nat.padicValNat_def, ← Nat.factorization_def r hp]
    exact (Nat.coprime_ordCompl hp hr_pos.ne').symm
  have hj_ne : j * (j + 1) ≠ 0 := by positivity
  set vj := padicValNat p (j * (j + 1))
  set m' := (j * (j + 1)) / p ^ vj
  have hj_decomp : p ^ vj * m' = j * (j + 1) := by
    dsimp only [vj, m']
    rw [Nat.padicValNat_def, ← Nat.factorization_def (j * (j + 1)) hp]
    exact Nat.ordProj_mul_ordCompl_eq_self (j * (j + 1)) p
  have hm'_ne : m' ≠ 0 := by
    have hdvd_vj : p ^ vj ∣ j * (j + 1) := by
      dsimp only [vj]
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p _
    exact Nat.div_ne_zero_iff.mpr
      ⟨pow_ne_zero vj hp.ne_zero, Nat.le_of_dvd (by positivity) hdvd_vj⟩
  have hm'_cop : m'.Coprime p := by
    dsimp only [vj, m']
    rw [Nat.padicValNat_def, ← Nat.factorization_def (j * (j + 1)) hp]
    exact (Nat.coprime_ordCompl hp hj_ne).symm
  set K := a * (j + 1) + vr - 1 - vj
  have hbound : 2 * a + 2 + vj ≤ a * (j + 1) := faulhaber_higher_index_bound hp hp3 ha hj3
  have hEK : E ≤ K := by omega
  have hK_eq : a * (j + 1) + vr = K + 1 + vj := by omega
  have hterm_eq :
      bernoulli' (r - j) * ((r + 1).choose (r - j) : ℚ) * (p ^ a : ℚ) ^ (j + 1) / (r + 1 : ℚ) =
      (p : ℚ) ^ K * (((p : ℚ) * bernoulli' (r - j)) * ((r - 1).choose (j - 1) : ℚ) *
        ((r' : ℚ) / (m' : ℚ))) := by
    have hj_q : ((j : ℚ) * (j + 1 : ℚ)) = ((p ^ vj : ℕ) : ℚ) * (m' : ℚ) := by
      exact_mod_cast hj_decomp.symm
    have hr_q : (r : ℚ) = ((p ^ vr : ℕ) : ℚ) * (r' : ℚ) := by
      exact_mod_cast hr_decomp.symm
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hm'_q : (m' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_ne
    have hpow_split : (p : ℚ) ^ (a * (j + 1)) * (p : ℚ) ^ vr =
        (p : ℚ) ^ K * (p : ℚ) * (p : ℚ) ^ vj := by
      rw [← pow_add, hK_eq, pow_add, pow_add, pow_one]
    calc bernoulli' (r - j) * ((r + 1).choose (r - j) : ℚ) * (p ^ a : ℚ) ^ (j + 1) / (r + 1 : ℚ)
        = bernoulli' (r - j) * (((r + 1).choose (r - j) : ℚ) / (r + 1 : ℚ)) *
            (p : ℚ) ^ (a * (j + 1)) := by rw [← pow_mul]; ring
      _ = bernoulli' (r - j) * ((r : ℚ) * ((r - 1).choose (j - 1) : ℚ) /
            ((j : ℚ) * (j + 1 : ℚ))) * (p : ℚ) ^ (a * (j + 1)) := by rw [hcoeff]
      _ = bernoulli' (r - j) * ((((p ^ vr : ℕ) : ℚ) * (r' : ℚ)) *
            ((r - 1).choose (j - 1) : ℚ) / (((p ^ vj : ℕ) : ℚ) * (m' : ℚ))) *
            (p : ℚ) ^ (a * (j + 1)) := by rw [hr_q, hj_q]
      _ = bernoulli' (r - j) * ((r' : ℚ) / (m' : ℚ)) * ((r - 1).choose (j - 1) : ℚ) *
            ((p : ℚ) ^ (a * (j + 1)) * (p : ℚ) ^ vr / (p : ℚ) ^ vj) := by
            push_cast; field_simp [hp_ne, hm'_q]
      _ = (p : ℚ) ^ K * (((p : ℚ) * bernoulli' (r - j)) * ((r - 1).choose (j - 1) : ℚ) *
            ((r' : ℚ) / (m' : ℚ))) := by
            rw [hpow_split]; field_simp [hp_ne]
  rw [hterm_eq]
  refine Rat.qModEq_mul_prime_pow_zero ?_ hEK
  exact ((isModIntegral_prime_mul_bernoulli' hp hp3 (r - j)).mul
    (Rat.isModIntegral_natCast p ((r - 1).choose (j - 1)))).mul
    ((Rat.isModIntegral_natCast p r').div_natCast hm'_ne hm'_cop)

/-- **Repaired Lemma 1 (Unconditional Congruence)**: For any prime $p > 3$, positive integer $a$,
and positive even integer $r$,
$$\sum_{n=1}^{p^a} n^r \equiv p^a B_r \pmod{p^{2a + v_p(r)}}.$$ -/
theorem sum_Icc_pow_qModEq_bernoulli {p a r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ha : 0 < a) (hr_pos : 0 < r) (hr_even : Even r) :
    Rat.QModEq (p ^ (2 * a + padicValNat p r))
      (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ r) ((p ^ a : ℚ) * bernoulli r) := by
  have hcop2 : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hcop6 : (6 : ℕ).Coprime p := by
    have hcop3 : (3 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    simpa [show 2 * 3 = 6 by rfl] using hcop2.mul_left hcop3
  refine sum_Icc_pow_qModEq_bernoulli_of_terms hp hp3 ha hr_pos hr_even (by omega) ?_ ?_
  · rcases eq_or_ne r 2 with rfl | hr2
    · have hv2 : padicValNat p 2 = 0 := by
        rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd fun hd ↦ by
          have := Nat.le_of_dvd (by omega) hd
          omega
      have hc31 : ((2 + 1).choose (2 - 1) : ℚ) = 3 := by norm_num
      have h1 :
          bernoulli' (2 - 1) * ((2 + 1).choose (2 - 1) : ℚ) * (p ^ a : ℚ) ^ 2 / ((2 : ℕ) + 1 : ℚ) =
          (p : ℚ) ^ (2 * a) * ((1 : ℚ) / 2) := by
        rw [show 2 - 1 = 1 by rfl, bernoulli'_one, hc31, ← pow_mul, mul_comm a 2]
        ring
      rw [hv2, add_zero, h1]
      exact Rat.qModEq_mul_prime_pow_zero
        ((Rat.isModIntegral_one p).div_natCast two_ne_zero hcop2) (le_refl _)
    · obtain ⟨m, rfl⟩ := hr_even
      have hr_odd : Odd (m + m - 1) := Nat.Even.sub_odd (by omega) ⟨m, rfl⟩ odd_one
      have hr1_gt : 1 < m + m - 1 := by omega
      rw [bernoulli'_eq_zero_of_odd hr_odd hr1_gt, zero_mul, zero_mul, zero_div]
  · intro hr2
    set vr := padicValNat p r
    set r' := r / p ^ vr
    have hr_decomp : p ^ vr * r' = r := prime_pow_padicValNat_mul_div hp
    have hcoeff := faulhaber_coeff_identity (r := r) (j := 2) (by omega) hr2
    have hK_eq : 3 * a + vr = (2 * a + vr + (a - 1)) + 1 := by omega
    have hterm_eq :
        bernoulli' (r - 2) * ((r + 1).choose (r - 2) : ℚ) * (p ^ a : ℚ) ^ 3 / (r + 1 : ℚ) =
        (p : ℚ) ^ (2 * a + vr + (a - 1)) * (((p : ℚ) * bernoulli' (r - 2)) *
          ((r - 1).choose 1 : ℚ) * ((r' : ℚ) / 6)) := by
      have hr_q : (r : ℚ) = ((p ^ vr : ℕ) : ℚ) * (r' : ℚ) := by
        exact_mod_cast hr_decomp.symm
      have hpow_split : (p : ℚ) ^ (3 * a) * (p : ℚ) ^ vr =
          (p : ℚ) ^ (2 * a + vr + (a - 1)) * (p : ℚ) := by
        rw [← pow_add, hK_eq, pow_succ]
      calc bernoulli' (r - 2) * ((r + 1).choose (r - 2) : ℚ) * (p ^ a : ℚ) ^ 3 / (r + 1 : ℚ)
          = bernoulli' (r - 2) * (((r + 1).choose (r - 2) : ℚ) / (r + 1 : ℚ)) *
              (p : ℚ) ^ (3 * a) := by rw [← pow_mul, mul_comm a 3]; ring
        _ = bernoulli' (r - 2) * ((r : ℚ) * ((r - 1).choose 1 : ℚ) / 6) *
              (p : ℚ) ^ (3 * a) := by rw [hcoeff]; norm_num
        _ = bernoulli' (r - 2) * ((r' : ℚ) / 6) * ((r - 1).choose 1 : ℚ) *
              ((p : ℚ) ^ (3 * a) * (p : ℚ) ^ vr) := by
              rw [hr_q]; push_cast; ring
        _ = (p : ℚ) ^ (2 * a + vr + (a - 1)) * (((p : ℚ) * bernoulli' (r - 2)) *
              ((r - 1).choose 1 : ℚ) * ((r' : ℚ) / 6)) := by
              rw [hpow_split]; ring
    rw [hterm_eq]
    refine Rat.qModEq_mul_prime_pow_zero ?_ (by omega)
    exact ((isModIntegral_prime_mul_bernoulli' hp hp3 (r - 2)).mul
      (Rat.isModIntegral_natCast p ((r - 1).choose 1))).mul
      ((Rat.isModIntegral_natCast p r').div_natCast (by norm_num) hcop6)

/-- **Repaired Lemma 1 (Sharp Modulo-$p^{2a + v_p(r) + 1}$ Form)**: For prime $p > 3$, positive
integer $a$, and even integer $r > 2$ such that $a \ge 2$, $(p - 1) \nmid (r - 2)$, or
$p \mid (r - 1)$, we have
$$\sum_{n=1}^{p^a} n^r \equiv p^a B_r \pmod{p^{2a + v_p(r) + 1}}.$$ -/
theorem sum_Icc_pow_qModEq_bernoulli_succ {p a r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ha : 0 < a) (hr2 : 2 < r) (hr_even : Even r)
    (hcond : 2 ≤ a ∨ ¬ ((p - 1) ∣ (r - 2)) ∨ p ∣ (r - 1)) :
    Rat.QModEq (p ^ (2 * a + padicValNat p r + 1))
      (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ r) ((p ^ a : ℚ) * bernoulli r) := by
  have hcop2 : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hcop6 : (6 : ℕ).Coprime p := by
    have hcop3 : (3 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    simpa [show 2 * 3 = 6 by rfl] using hcop2.mul_left hcop3
  refine sum_Icc_pow_qModEq_bernoulli_of_terms hp hp3 ha (by omega) hr_even (le_refl _) ?_ ?_
  · have hr_odd : Odd (r - 1) := Nat.Even.sub_odd (by omega) hr_even odd_one
    rw [bernoulli'_eq_zero_of_odd hr_odd (by omega), zero_mul, zero_mul, zero_div]
  · intro _
    set vr := padicValNat p r
    set r' := r / p ^ vr
    have hr_decomp : p ^ vr * r' = r := prime_pow_padicValNat_mul_div hp
    have hcoeff := faulhaber_coeff_identity (r := r) (j := 2) (by omega) (by omega)
    rcases hcond with ha2 | hndvd | hdvd
    · have hK_eq : 3 * a + vr = (2 * a + vr + (a - 1)) + 1 := by omega
      have hterm_eq :
          bernoulli' (r - 2) * ((r + 1).choose (r - 2) : ℚ) * (p ^ a : ℚ) ^ 3 / (r + 1 : ℚ) =
          (p : ℚ) ^ (2 * a + vr + (a - 1)) * (((p : ℚ) * bernoulli' (r - 2)) *
            ((r - 1).choose 1 : ℚ) * ((r' : ℚ) / 6)) := by
        have hr_q : (r : ℚ) = ((p ^ vr : ℕ) : ℚ) * (r' : ℚ) := by
          exact_mod_cast hr_decomp.symm
        have hpow_split : (p : ℚ) ^ (3 * a) * (p : ℚ) ^ vr =
            (p : ℚ) ^ (2 * a + vr + (a - 1)) * (p : ℚ) := by
          rw [← pow_add, hK_eq, pow_succ]
        calc bernoulli' (r - 2) * ((r + 1).choose (r - 2) : ℚ) * (p ^ a : ℚ) ^ 3 / (r + 1 : ℚ)
            = bernoulli' (r - 2) * (((r + 1).choose (r - 2) : ℚ) / (r + 1 : ℚ)) *
                (p : ℚ) ^ (3 * a) := by rw [← pow_mul, mul_comm a 3]; ring
          _ = bernoulli' (r - 2) * ((r : ℚ) * ((r - 1).choose 1 : ℚ) / 6) *
                (p : ℚ) ^ (3 * a) := by rw [hcoeff]; norm_num
          _ = bernoulli' (r - 2) * ((r' : ℚ) / 6) * ((r - 1).choose 1 : ℚ) *
                ((p : ℚ) ^ (3 * a) * (p : ℚ) ^ vr) := by
                rw [hr_q]; push_cast; ring
          _ = (p : ℚ) ^ (2 * a + vr + (a - 1)) * (((p : ℚ) * bernoulli' (r - 2)) *
                ((r - 1).choose 1 : ℚ) * ((r' : ℚ) / 6)) := by
                rw [hpow_split]; ring
      rw [hterm_eq]
      refine Rat.qModEq_mul_prime_pow_zero ?_ (by omega)
      exact ((isModIntegral_prime_mul_bernoulli' hp hp3 (r - 2)).mul
        (Rat.isModIntegral_natCast p ((r - 1).choose 1))).mul
        ((Rat.isModIntegral_natCast p r').div_natCast (by norm_num) hcop6)
    · have hr2_even : Even (r - 2) := by
        obtain ⟨m, rfl⟩ := hr_even
        exact ⟨m - 1, by omega⟩
      obtain ⟨m, hm⟩ := hr2_even
      rw [show m + m = 2 * m by omega] at hm
      have hm_pos : 0 < m := by omega
      have hB_int : Rat.IsModIntegral p (bernoulli' (r - 2)) := by
        rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega), hm]
        by_contra hden
        have hpk : p - 1 ∣ 2 * m := by
          by_contra hnpk
          obtain ⟨Z, hZ⟩ := Bernoulli.vonStaudt_clausen m
          set S : ℚ := ∑ q ∈ Finset.range (2 * m + 2) with q.Prime ∧ (q - 1) ∣ 2 * m,
            (1 : ℚ) / q
          have hB_eq : bernoulli (2 * m) = (Z : ℚ) - S := by linarith
          have hS_int : Rat.IsModIntegral p S := by
            refine Rat.isModIntegral_sum _ _ fun q hq ↦ ?_
            rw [Finset.mem_filter] at hq
            obtain ⟨_, hq_prime, hq_dvd⟩ := hq
            have hqp : q ≠ p := fun heq ↦ hnpk (heq ▸ hq_dvd)
            exact (Rat.isModIntegral_one p).div_natCast hq_prime.ne_zero
              ((Nat.coprime_primes hq_prime hp).mpr hqp)
          exact hden (hB_eq ▸ (Rat.isModIntegral_intCast p Z).sub hS_int)
        exact hndvd (hm ▸ hpk)
      have hterm_eq :
          bernoulli' (r - 2) * ((r + 1).choose (r - 2) : ℚ) * (p ^ a : ℚ) ^ 3 / (r + 1 : ℚ) =
          (p : ℚ) ^ (3 * a + vr) * (bernoulli' (r - 2) * ((r - 1).choose 1 : ℚ) *
            ((r' : ℚ) / 6)) := by
        have hr_q : (r : ℚ) = ((p ^ vr : ℕ) : ℚ) * (r' : ℚ) := by
          exact_mod_cast hr_decomp.symm
        calc bernoulli' (r - 2) * ((r + 1).choose (r - 2) : ℚ) * (p ^ a : ℚ) ^ 3 / (r + 1 : ℚ)
            = bernoulli' (r - 2) * (((r + 1).choose (r - 2) : ℚ) / (r + 1 : ℚ)) *
                (p : ℚ) ^ (3 * a) := by rw [← pow_mul, mul_comm a 3]; ring
          _ = bernoulli' (r - 2) * ((r : ℚ) * ((r - 1).choose 1 : ℚ) / 6) *
                (p : ℚ) ^ (3 * a) := by rw [hcoeff]; norm_num
          _ = (p : ℚ) ^ (3 * a + vr) * (bernoulli' (r - 2) * ((r - 1).choose 1 : ℚ) *
                ((r' : ℚ) / 6)) := by
                rw [hr_q, pow_add]; push_cast; ring
      rw [hterm_eq]
      refine Rat.qModEq_mul_prime_pow_zero ?_ (by omega)
      exact (hB_int.mul (Rat.isModIntegral_natCast p ((r - 1).choose 1))).mul
        ((Rat.isModIntegral_natCast p r').div_natCast (by norm_num) hcop6)
    · obtain ⟨q, hq⟩ := hdvd
      have hterm_eq :
          bernoulli' (r - 2) * ((r + 1).choose (r - 2) : ℚ) * (p ^ a : ℚ) ^ 3 / (r + 1 : ℚ) =
          (p : ℚ) ^ (3 * a + vr) * (((p : ℚ) * bernoulli' (r - 2)) * (q : ℚ) *
            ((r' : ℚ) / 6)) := by
        have hr_q : (r : ℚ) = ((p ^ vr : ℕ) : ℚ) * (r' : ℚ) := by
          exact_mod_cast hr_decomp.symm
        have hr1_q : ((r - 1).choose 1 : ℚ) = (p : ℚ) * (q : ℚ) := by
          rw [Nat.choose_one_right]
          exact_mod_cast hq
        calc bernoulli' (r - 2) * ((r + 1).choose (r - 2) : ℚ) * (p ^ a : ℚ) ^ 3 / (r + 1 : ℚ)
            = bernoulli' (r - 2) * (((r + 1).choose (r - 2) : ℚ) / (r + 1 : ℚ)) *
                (p : ℚ) ^ (3 * a) := by rw [← pow_mul, mul_comm a 3]; ring
          _ = bernoulli' (r - 2) * ((r : ℚ) * ((r - 1).choose 1 : ℚ) / 6) *
                (p : ℚ) ^ (3 * a) := by rw [hcoeff]; norm_num
          _ = (p : ℚ) ^ (3 * a + vr) * (((p : ℚ) * bernoulli' (r - 2)) * (q : ℚ) *
                ((r' : ℚ) / 6)) := by
                rw [hr_q, hr1_q, pow_add]; push_cast; ring
      rw [hterm_eq]
      refine Rat.qModEq_mul_prime_pow_zero ?_ (by omega)
      exact ((isModIntegral_prime_mul_bernoulli' hp hp3 (r - 2)).mul
        (Rat.isModIntegral_natCast p q)).mul
        ((Rat.isModIntegral_natCast p r').div_natCast (by norm_num) hcop6)

/-! ### Lemma 2: Power Sums Vanishing Modulo $p^{r + a}$ -/

/-- **Lemma 2**: For an odd prime $p$, $a \ge 1$, $r \ge 0$, and $k \ge r + a$ with $p^r \mid k$
and $(p - 1) \nmid k$, we have
$$\sum_{n=1}^{p^a} n^k \equiv 0 \pmod{p^{r + a}}.$$ -/
theorem sum_Icc_pow_modEq_zero {p a r k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (ha : 0 < a) (hk_ge : r + a ≤ k) (hdvd : p ^ r ∣ k) (hndvd : ¬ ((p - 1) ∣ k)) :
    p ^ (r + a) ∣ ∑ n ∈ Finset.Icc 1 (p ^ a), n ^ k := by
  have hra_pos : 0 < r + a := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ (r + a)) := ⟨pow_ne_zero (r + a) hp.ne_zero⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  set F := (Finset.Icc 1 (p ^ a)).filter (fun n ↦ ¬ (p ∣ n))
  have hsplit : (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ZMod (p ^ (r + a))) ^ k) =
      (∑ n ∈ (Finset.Icc 1 (p ^ a)).filter (fun n ↦ p ∣ n), (n : ZMod (p ^ (r + a))) ^ k) +
      (∑ n ∈ F, (n : ZMod (p ^ (r + a))) ^ k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p ^ a)) (fun n ↦ p ∣ n)]
  rw [hsplit]
  have hmul_zero :
      (∑ n ∈ (Finset.Icc 1 (p ^ a)).filter (fun n ↦ p ∣ n), (n : ZMod (p ^ (r + a))) ^ k) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hn).2
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p hk_ge) (m ^ k)
  rw [hmul_zero, zero_add]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  set c : ℕ := ((g : ZMod p)).val
  have hc_cop : Nat.Coprime c p := by
    rw [← ZMod.isUnit_iff_coprime]
    simp [c]
  have hc_ndvd : ¬ (p ∣ c) := hp.coprime_iff_not_dvd.mp hc_cop.symm
  have hc_pow_ne : (c : ZMod p) ^ k ≠ 1 := by
    intro heq
    have hgk : g ^ k = 1 := by
      ext
      simpa [c, Units.val_pow_eq_pow_val] using heq
    exact hndvd (hord_g ▸ orderOf_dvd_iff_pow_eq_one.mpr hgk)
  set S : ZMod (p ^ (r + a)) := ∑ n ∈ F, (n : ZMod (p ^ (r + a))) ^ k
  have hS_fixed : (c : ZMod (p ^ (r + a))) ^ k * S = S := by
    rw [Finset.mul_sum]
    have hterm : ∀ n ∈ F,
        (c : ZMod (p ^ (r + a))) ^ k * (n : ZMod (p ^ (r + a))) ^ k =
        (((c * n) % (p ^ a) : ℕ) : ZMod (p ^ (r + a))) ^ k := by
      intro n hn
      set m : ℕ := (c * n) % (p ^ a)
      have hmod : (c * n) ≡ m [MOD p ^ a] := (Nat.mod_modEq (c * n) (p ^ a)).symm
      have hdvd_a : ((p : ℤ) ^ a) ∣ (((c * n : ℕ) : ℤ) - (m : ℤ)) := by
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          Int.cast_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
        exact hmod
      obtain ⟨y, hy⟩ := hdvd_a
      have hcn_eq : ((c * n : ℕ) : ℤ) = (m : ℤ) + (p : ℤ) ^ a * y := by linarith
      have hlte := int_pow_add_prime_pow_sub_pow hp hp_odd ha (m : ℤ) y k
      rw [← hcn_eq] at hlte
      have hvk : r + a ≤ a + padicValNat p k := by
        rw [Nat.padicValNat_def]
        have hk0 : k ≠ 0 := by
          rintro rfl
          exact hndvd (dvd_zero (p - 1))
        have := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hk0).mp hdvd
        omega
      have hdvd_ra : ((p : ℤ) ^ (r + a)) ∣ (((c * n : ℕ) : ℤ) ^ k - (m : ℤ) ^ k) :=
        dvd_trans (pow_dvd_pow (p : ℤ) hvk) hlte
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
        Int.cast_natCast, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, mul_pow,
        sub_eq_zero] at hdvd_ra
      exact hdvd_ra
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_nbij (fun n ↦ (c * n) % (p ^ a)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro n hn
      have hn_ndvd : ¬ (p ∣ n) := (Finset.mem_filter.mp hn).2
      have hm_ndvd : ¬ (p ∣ (c * n) % (p ^ a)) := by
        intro hpm
        have hpa : p ∣ p ^ a := dvd_pow_self p ha.ne'
        have hpcn : p ∣ c * n := (Nat.dvd_mod_iff hpa).mp hpm
        rcases hp.dvd_mul.mp hpcn with hpc | hpn
        · exact hc_ndvd hpc
        · exact hn_ndvd hpn
      have hm_lt : (c * n) % (p ^ a) < p ^ a := Nat.mod_lt _ (pow_pos hp.pos a)
      have hm_pos : 1 ≤ (c * n) % (p ^ a) :=
        Nat.pos_of_ne_zero fun h0 ↦ hm_ndvd (h0 ▸ dvd_zero p)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_lt.le⟩, hm_ndvd⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1_le : n₁ ≤ p ^ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).2
      have h2_le : n₂ ≤ p ^ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).2
      have h1_lt : n₁ < p ^ a := lt_of_le_of_ne h1_le fun h ↦
        (Finset.mem_filter.mp hn₁).2 (h ▸ dvd_pow_self p ha.ne')
      have h2_lt : n₂ < p ^ a := lt_of_le_of_ne h2_le fun h ↦
        (Finset.mem_filter.mp hn₂).2 (h ▸ dvd_pow_self p ha.ne')
      have hmod_cn : c * n₁ ≡ c * n₂ [MOD p ^ a] := heq
      have hcop_ca : Nat.Coprime c (p ^ a) := by
        rw [Nat.coprime_pow_right_iff ha]
        exact hc_cop
      have hmod_n : n₁ ≡ n₂ [MOD p ^ a] := Nat.ModEq.cancel_left_of_coprime hcop_ca.symm hmod_cn
      exact hmod_n.eq_of_lt_of_lt h1_lt h2_lt
    · intro m hm
      have hm_le : m ≤ p ^ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hm_lt : m < p ^ a := lt_of_le_of_ne hm_le fun h ↦
        (Finset.mem_filter.mp hm).2 (h ▸ dvd_pow_self p ha.ne')
      have hcop_ca : Nat.Coprime c (p ^ a) := by
        rw [Nat.coprime_pow_right_iff ha]
        exact hc_cop
      have hunit_c : IsUnit (c : ZMod (p ^ a)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact hcop_ca
      set n : ℕ := ((hunit_c.unit⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)).val * m % (p ^ a)
      have hn_lt : n < p ^ a := Nat.mod_lt _ (pow_pos hp.pos a)
      have hn_mod : c * n ≡ m [MOD p ^ a] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp only [n, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
        have hinv : (c : ZMod (p ^ a)) * ((hunit_c.unit⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) = 1 :=
          hunit_c.mul_val_inv
        calc (c : ZMod (p ^ a)) *
              (((hunit_c.unit⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) * (m : ZMod (p ^ a)))
            = ((c : ZMod (p ^ a)) * ((hunit_c.unit⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a))) *
                (m : ZMod (p ^ a)) := by ring
          _ = 1 * (m : ZMod (p ^ a)) := by rw [hinv]
          _ = (m : ZMod (p ^ a)) := one_mul _
      have hn_ndvd : ¬ (p ∣ n) := by
        intro hpn
        have hpa : p ∣ p ^ a := dvd_pow_self p ha.ne'
        have hpm : p ∣ m := (Nat.ModEq.dvd_iff hn_mod hpa).mp (dvd_mul_of_dvd_right hpn c)
        exact (Finset.mem_filter.mp hm).2 hpm
      have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ hn_ndvd (h0 ▸ dvd_zero p)
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hn_lt.le⟩, hn_ndvd⟩,
        Eq.trans hn_mod (Nat.mod_eq_of_lt hm_lt)⟩
  have hunit_sub : IsUnit ((c : ZMod (p ^ (r + a))) ^ k - 1) := by
    have hndvd_sub : ¬ ((p : ℤ) ∣ ((c : ℤ) ^ k - 1)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
        Int.cast_one, sub_eq_zero]
      exact hc_pow_ne
    simpa using (isUnit_intCast_zmod_prime_pow_iff hp hra_pos ((c : ℤ) ^ k - 1)).mpr hndvd_sub
  obtain ⟨u_sub, hu_sub⟩ := hunit_sub
  have hmul : (u_sub : ZMod (p ^ (r + a))) * S = 0 := by
    rw [hu_sub, sub_mul, one_mul, hS_fixed, sub_self]
  have hres := congrArg (fun z ↦ (u_sub⁻¹ : ZMod (p ^ (r + a))) * z) hmul
  simpa [← mul_assoc, Units.inv_mul] using hres

/-! ### Lemma 3: Adams' Theorem -/

/-- **Lemma 3 (Adams' Theorem)**: For any prime $p$ and any positive even integer $s$ not divisible
by $p - 1$, $B_s / s$ is $p$-integral. -/
theorem isModIntegral_bernoulli_div {p s : ℕ} (hp : p.Prime) (hs_pos : 0 < s)
    (hs_even : Even s) (hndvd : ¬ ((p - 1) ∣ s)) :
    Rat.IsModIntegral p (bernoulli s / (s : ℚ)) := by
  have hp_odd : Odd p := by
    by_contra hne
    have hp2 : p = 2 := (Nat.Prime.even_iff hp).mp (Nat.not_odd_iff_even.mp hne)
    rw [hp2] at hndvd
    exact hndvd (one_dvd s)
  have hp3_or : p = 3 ∨ 3 < p := by
    obtain ⟨q, rfl⟩ := hp_odd
    have := hp.two_le
    omega
  rcases hp3_or with rfl | hp3
  · exfalso
    obtain ⟨m, rfl⟩ := hs_even
    exact hndvd ⟨m, by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  set vs := padicValNat p s
  set a := vs + 1
  have hL1 := sum_Icc_pow_qModEq_bernoulli hp hp3 (by omega : 0 < a) hs_pos hs_even
  have hs_dvd_vs : p ^ vs ∣ s := by
    dsimp only [vs]
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd p s
  have ha_ge : vs + a ≤ s := by
    have hpow_le : p ^ vs ≤ s := Nat.le_of_dvd hs_pos hs_dvd_vs
    have hlin : 2 * vs + 1 ≤ p ^ vs := by
      clear hL1 hs_dvd_vs hndvd hs_even hs_pos
      induction vs with
      | zero => simp
      | succ n ih =>
        calc 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
          _ ≤ p ^ n + 3 * p ^ n := by
            have : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
            omega
          _ = p ^ n * 4 := by ring
          _ ≤ p ^ n * p := Nat.mul_le_mul_left _ (by omega)
          _ = p ^ (n + 1) := (pow_succ p n).symm
    dsimp only [a]
    omega
  have hL2 : p ^ (vs + a) ∣ ∑ n ∈ Finset.Icc 1 (p ^ a), n ^ s :=
    sum_Icc_pow_modEq_zero hp hp_odd (by omega : 0 < a) ha_ge hs_dvd_vs hndvd
  have hsum_q : Rat.QModEq (p ^ (vs + a)) (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ s) 0 := by
    obtain ⟨M, hM⟩ := hL2
    have hcast : (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ s) =
        (p : ℚ) ^ (vs + a) * (M : ℚ) := by
      exact_mod_cast hM
    rw [hcast]
    exact Rat.qModEq_mul_prime_pow_zero (Rat.isModIntegral_natCast p M) (le_refl _)
  have hvk_le : vs + a ≤ 2 * a + padicValNat p s := by
    dsimp only [a, vs]
    omega
  have hB_q : Rat.QModEq (p ^ (vs + a)) ((p ^ a : ℚ) * bernoulli s) 0 :=
    (hL1.symm.of_dvd (pow_dvd_pow p hvk_le)).trans hsum_q
  set s' := s / p ^ vs
  have hs_decomp : p ^ vs * s' = s := by
    dsimp only [vs, s']
    rw [Nat.padicValNat_def, ← Nat.factorization_def s hp]
    exact Nat.ordProj_mul_ordCompl_eq_self s p
  have hs'_ne : s' ≠ 0 :=
    (Nat.div_ne_zero_iff_of_dvd hs_dvd_vs).mpr ⟨hs_pos.ne', pow_ne_zero vs hp.ne_zero⟩
  have hs'_cop : s'.Coprime p := by
    dsimp only [vs, s']
    rw [Nat.padicValNat_def, ← Nat.factorization_def s hp]
    exact (Nat.coprime_ordCompl hp hs_pos.ne').symm
  have hprod_eq : (p ^ a : ℚ) * bernoulli s =
      ((p ^ (vs + a) : ℕ) : ℚ) * ((s' : ℚ) * (bernoulli s / (s : ℚ))) := by
    have hs_q : (s : ℚ) = ((p ^ vs : ℕ) : ℚ) * (s' : ℚ) := by exact_mod_cast hs_decomp.symm
    have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    have hpow : (p ^ a : ℚ) * (s : ℚ) = ((p ^ (vs + a) : ℕ) : ℚ) * (s' : ℚ) := by
      rw [hs_q]
      push_cast
      rw [← mul_assoc, ← pow_add, add_comm a vs]
    calc (p ^ a : ℚ) * bernoulli s
        = ((p ^ a : ℚ) * (s : ℚ)) * (bernoulli s / (s : ℚ)) := by
            field_simp [hs_ne]
      _ = ((p ^ (vs + a) : ℕ) : ℚ) * ((s' : ℚ) * (bernoulli s / (s : ℚ))) := by
            rw [hpow]; ring
  rw [hprod_eq] at hB_q
  set q : ℚ := (s' : ℚ) * (bernoulli s / (s : ℚ))
  have hq_int : Rat.IsModIntegral p q := by
    obtain ⟨hden, K, hK⟩ := hB_q
    rw [sub_zero] at hden hK
    set P := p ^ (vs + a)
    have hP_pos : 0 < P := pow_pos hp.pos _
    have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
    have hq_eq : q = (K : ℚ) / ((((P : ℚ) * q).den : ℕ) : ℚ) := by
      have hnum := Rat.num_div_den ((P : ℚ) * q)
      rw [hK] at hnum
      push_cast at hnum
      rw [div_eq_iff (Nat.cast_ne_zero.mpr ((P : ℚ) * q).den_ne_zero)] at hnum
      have hmul_q : (P : ℚ) * (q * (((P : ℚ) * q).den : ℚ)) = (P : ℚ) * (K : ℚ) := by
        linear_combination -hnum
      exact (eq_div_iff (Nat.cast_ne_zero.mpr ((P : ℚ) * q).den_ne_zero)).mpr
        (mul_left_cancel₀ hP_ne hmul_q)
    have hcop_den : ((P : ℚ) * q).den.Coprime p :=
      hden.coprime_dvd_right (dvd_pow_self p (by omega))
    exact (Rat.isModIntegral_and_dvd_num_of_eq_div ((P : ℚ) * q).den_ne_zero hcop_den hq_eq).1
  have hfinal : bernoulli s / (s : ℚ) = q / (s' : ℚ) := by
    have hs'_q : (s' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs'_ne
    dsimp only [q]
    field_simp [hs'_q]
  rw [hfinal]
  exact hq_int.div_natCast hs'_ne hs'_cop

/-- **Lemma 3 (Valuation Form)**: For any prime $p$ and any positive even integer $s$ not
divisible by $p - 1$, $v_p(B_s / s) \ge 0$. -/
theorem padicValRat_bernoulli_div_nonneg {p s : ℕ} (hp : p.Prime) (hs_pos : 0 < s)
    (hs_even : Even s) (hndvd : ¬ ((p - 1) ∣ s)) :
    0 ≤ padicValRat p (bernoulli s / (s : ℚ)) := by
  have hint := isModIntegral_bernoulli_div hp hs_pos hs_even hndvd
  have : Fact p.Prime := ⟨hp⟩
  rw [_root_.padicValRat_def, ← Nat.padicValNat_def]
  have hden0 : padicValNat p (bernoulli s / (s : ℚ)).den = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hint.symm)
  rw [hden0, Nat.cast_zero, sub_zero]
  exact Int.natCast_nonneg _

end Papers.arxiv_2305_05522
