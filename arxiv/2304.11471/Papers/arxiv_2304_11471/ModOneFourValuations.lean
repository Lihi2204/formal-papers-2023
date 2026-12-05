module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, Thomas W. Müller,
   "The congruence properties of Romik's sequence of Taylor coefficients of Jacobi's theta
   function $\theta_3$", arXiv:2304.11471, https://arxiv.org/abs/2304.11471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.LegendreKummer
public import Papers.arxiv_2304_11471.PartitionsAndMatrices

/-!
# $p$-adic Valuation Bounds for $\mathbf{R}^{-1}$ Modulo Prime Powers with $p \equiv 1 \pmod{4}$

This module formalizes the $p$-adic valuation and prime-power divisibility bounds for the unsigned
summand of $R_y^{-1}(2n, 2k)$ from Section 11 of Krattenthaler and Müller
(`arXiv:2304.11471`) under standard Lean axioms.

## Main declarations

* `romikRInvUnsignedTerm`, `romikRInvUnsignedTerm_den_dvd`,
  `romikRInvUnsignedTerm_quot_eq_choose_mul`, `romikRInvOf_two_mul_eq_sum_romikRInvUnsignedTerm`,
  `mul_coord_le_of_mem_oddPartitionTuples`: unsigned summand of $R_y^{-1}(2n, 2k)$, exact
  denominator divisibility, and partition-sum decomposition.
* `neg_half_le_digit_defect`, `lem18_div_ge`, `lem18_digit_defect_gt`,
  `lem18_digit_defect_ge_add_three_eighths`, `lem18_digit_defect_ge_of_mul_sub_one_le`,
  `lem18_digit_defect_pos`: base-$p$ digit-defect bounds for primes $p \equiv 1 \pmod{4}$.
* `lem16_pow_dvd_of_lt_add_one`, `lem16_padicValInt_ge`, `lem16_pow_carries_dvd`,
  `rem_max12_eq_padicValNat`, `lem17_pow_dvd`, `lem17_padicValInt_ge_nat`, `lem17_padicValInt_ge`:
  generic and small-multiplicity carry-plus-defect valuation bounds on `romikRInvUnsignedTerm`.
* `modOneFourMaxBound`, `lem13_pow_dvd`, `lem13_padicValInt_ge`: prime-power divisibility and
  valuation form of the shifted interval-maximum bound with factor $p^{\lfloor 2k/p \rfloor}$.

## Source correspondence

* `main.tex` (`arXiv:2304.11471`, Section 11 `\label{sec:9}`):
  * `\eqref{eq:TSumme}`, `\eqref{eq:Tshort}`: `romikRInvUnsignedTerm`, `romikRInvUnsignedTerm_def`,
    `romikRInvUnsignedTerm_den_dvd`, `romikRInvUnsignedTerm_quot_eq_choose_mul`,
    `romikRInvOf_two_mul_eq_sum_romikRInvUnsignedTerm`, `mul_coord_le_of_mem_oddPartitionTuples`.
  * Remark `\ref{rem:-1/2}`: `neg_half_le_digit_defect`.
  * Lemma `\ref{lem:16}` (`\eqref{eq:max11}`): `lem16_pow_dvd_of_lt_add_one`,
    `lem16_padicValInt_ge`, `lem16_pow_carries_dvd`.
  * Lemma `\ref{lem:17}` and Remark `\ref{rem:max12}` (`\eqref{eq:max12}`):
    `rem_max12_eq_padicValNat`, `lem17_pow_dvd`, `lem17_padicValInt_ge_nat`, `lem17_padicValInt_ge`.
  * Lemma `\ref{lem:18}` (`\eqref{eq:N-1}`--`\eqref{eq:N-4}`): `lem18_div_ge`,
    `lem18_digit_defect_gt`, `lem18_digit_defect_ge_add_three_eighths`,
    `lem18_digit_defect_ge_of_mul_sub_one_le`, `lem18_digit_defect_pos`.
  * Lemma `\ref{lem:13}` (`\eqref{eq:max6}`): `modOneFourMaxBound`, `modOneFourMaxBound_def`,
    `lem13_pow_dvd`, `lem13_padicValInt_ge`.

## Formalization Notes

* In `arXiv:2304.11471` (`main.tex`, lines 3475--3494 and 3739--3756), the standalone statements
  of Lemmas `\ref{lem:16}` and `\ref{lem:13}` extract the summand of `\eqref{eq:TSumme}` and
  `\eqref{eq:Tshort}` (lines 3966--4012) while omitting $c_1 = 0$ (used in the proof of Lemma
  `\ref{lem:16}` at line 3524: "for all odd $i \ge 3$ with $i \ne p$") and writing upper product
  index $2n - 2k$ rather than $2n - 2k + 1$ (with $1 \le k \le n$). Without $c_1 = 0$, taking
  $p = 5$, $k = 1$, $n = 3$, and $y = u$ gives counterexamples $(m, c_1, c_3) = (17, 15, 2)$ to
  `\eqref{eq:max11}` and $(m, c_1, c_3) = (27, 25, 2)$ to `\eqref{eq:max6}`. Both lemmas (and
  Lemma `\ref{lem:17}`) are formalized with $c \in \mathcal{P}^o_{2n - 2k + m, m}$, $c_1 = 0$, and
  $1 \le k \le n$ (product over $1 \le i \le 2n - 2k + 1$), matching `\eqref{eq:TSumme}` and
  `\eqref{eq:Tshort}` where they are applied in the proof of Theorem `\ref{thm:12}`.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2304_11471

section UnsignedTerm

/-- The unsigned partition summand of $R_y^{-1}(2n, 2k)$:
$\frac{(2n + m - 1)!}{(2k - 1)! \prod_{i=1}^{2n - 2k + 1} i!^{c_i} c_i!}
\prod_{i=1}^{2n - 2k + 1} y\big(\tfrac{i - 1}{2}\big)^{c_i}$. -/
def romikRInvUnsignedTerm (y : ℕ → ℤ) (n k m : ℕ) (c : ℕ → ℕ) : ℤ :=
  (((2 * n + m - 1)! /
    ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!)) : ℕ) : ℤ) *
    ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), y ((i - 1) / 2) ^ c i

/-- Definitional expansion of `romikRInvUnsignedTerm`. -/
theorem romikRInvUnsignedTerm_def (y : ℕ → ℤ) (n k m : ℕ) (c : ℕ → ℕ) :
    romikRInvUnsignedTerm y n k m c =
      (((2 * n + m - 1)! /
        ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!)) : ℕ) : ℤ) *
        ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), y ((i - 1) / 2) ^ c i := by
  rfl

/-- For any odd-part partition tuple $c \in \mathcal{P}^o_{N, K}$ and $p \in \mathbb{N}$,
$p c_p \le N$. -/
theorem mul_coord_le_of_mem_oddPartitionTuples {N K : ℕ} {c : ℕ →₀ ℕ}
    (hc : c ∈ oddPartitionTuples N K) (p : ℕ) : p * c p ≤ N := by
  rw [mem_oddPartitionTuples, mem_partitionTuples] at hc
  by_cases hp : p ∈ Finset.Icc 1 N
  · rw [← hc.1.2.2]
    exact Finset.single_le_sum (f := fun i ↦ i * c i) (fun _ _ ↦ Nat.zero_le _) hp
  · simp [Finsupp.notMem_support_iff.mp fun h ↦ hp (hc.1.1 h)]

private lemma oddPartition_support_subset_Icc {n k m : ℕ} {c : ℕ →₀ ℕ} (hkn : k ≤ n)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    c.support ⊆ Finset.Icc 1 (2 * n - 2 * k + 1) := by
  have hc' : c ∈ oddPartitionTuples (2 * (n - k) + m) m :=
    (show 2 * n - 2 * k = 2 * (n - k) by omega) ▸ hc
  intro i hi
  obtain ⟨hi3, hile⟩ :=
    (oddPartitionTuples_zero_one_bound hc' hc1).1 i (Finsupp.mem_support_iff.mp hi)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma prod_factorial_dvd_shifted {n k m : ℕ} {c : ℕ →₀ ℕ} (hkn : k ≤ n)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    (∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!)) ∣ (2 * n - 2 * k + m)! := by
  have hsub1 := oddPartition_support_subset_Icc hkn hc hc1
  rw [mem_oddPartitionTuples, mem_partitionTuples] at hc
  have h1 := Finset.prod_subset hsub1 (f := fun i ↦ i ! ^ c i * (c i)!)
    fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]
  have h2 := Finset.prod_subset hc.1.1 (f := fun i ↦ i ! ^ c i * (c i)!)
    fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]
  rw [← h1, h2]
  exact partitionProdFactorial_dvd hc.1.2.2

/-- Exact factorial divisibility for the denominator of `romikRInvUnsignedTerm`: for $1 \le k \le n$
and $c \in \mathcal{P}^o_{2n - 2k + m, m}$ with $c_1 = 0$,
$(2k - 1)! \prod_{i=1}^{2n - 2k + 1} i!^{c_i} c_i! \mid (2n + m - 1)!$. -/
theorem romikRInvUnsignedTerm_den_dvd {n k m : ℕ} {c : ℕ →₀ ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!)) ∣
      (2 * n + m - 1)! := by
  have hdvd := prod_factorial_dvd_shifted hkn hc hc1
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * n - 2 * k + m ≤ 2 * n + m - 1)
  rw [show 2 * n + m - 1 - (2 * n - 2 * k + m) = 2 * k - 1 by omega] at hch
  rw [← hch, show (2 * n + m - 1).choose (2 * n - 2 * k + m) * (2 * n - 2 * k + m)! * (2 * k - 1)! =
      (2 * n + m - 1).choose (2 * n - 2 * k + m) * ((2 * k - 1)! * (2 * n - 2 * k + m)!) by ring]
  exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hdvd) _

/-- Binomial-times-partition decomposition of the factorial quotient in `romikRInvUnsignedTerm`. -/
theorem romikRInvUnsignedTerm_quot_eq_choose_mul {n k m : ℕ} {c : ℕ →₀ ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    (2 * n + m - 1)! /
        ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!)) =
      (2 * n + m - 1).choose (2 * n - 2 * k + m) *
        ((2 * n - 2 * k + m)! /
          ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!)) := by
  set P := ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!)
  have hdvd : P ∣ (2 * n - 2 * k + m)! := prod_factorial_dvd_shifted hkn hc hc1
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦
    mul_pos (pow_pos (Nat.factorial_pos i) _) (Nat.factorial_pos _)
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * n - 2 * k + m ≤ 2 * n + m - 1)
  rw [show 2 * n + m - 1 - (2 * n - 2 * k + m) = 2 * k - 1 by omega,
    ← Nat.mul_div_cancel' hdvd] at hch
  have hrew : (2 * n + m - 1)! = ((2 * k - 1)! * P) *
      ((2 * n + m - 1).choose (2 * n - 2 * k + m) * ((2 * n - 2 * k + m)! / P)) := by
    rw [← hch]; ring
  rw [hrew, Nat.mul_div_cancel_left _ (mul_pos (Nat.factorial_pos _) hP_pos)]

/-- Expansion of $R_y^{-1}(2n, 2k)$ for $1 \le k \le n$ as a signed power-of-$2$ sum of
`romikRInvUnsignedTerm` over $m \le n - k$ and $c \in \mathcal{P}^o_{2n - 2k + m, m}$ with
$c_1 = 0$. -/
theorem romikRInvOf_two_mul_eq_sum_romikRInvUnsignedTerm (y : ℕ → ℤ) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    romikRInvOf y (2 * n) (2 * k) =
      ∑ m ∈ Finset.range (n - k + 1),
        ∑ c ∈ (oddPartitionTuples (2 * n - 2 * k + m) m).filter (fun c ↦ c 1 = 0),
          (-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) * romikRInvUnsignedTerm y n k m c := by
  conv_lhs => rw [show 2 * n = 2 * k + 2 * (n - k) by omega, romikRInvOf_add_two_mul,
    romikRInvShiftPoly_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show 2 * (n - k) = 2 * n - 2 * k by omega]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_filter] at hc
  rw [show 2 * ((n - k : ℕ) : ℤ) + (m : ℤ) + ((2 * k : ℕ) : ℤ) - 1 =
      ((2 * n + m - 1 : ℕ) : ℤ) by omega,
    Ring.choose_natCast, romikRInvUnsignedTerm_def,
    romikRInvUnsignedTerm_quot_eq_choose_mul hk hkn hc.1 hc.2, ← Int.natCast_ediv, Nat.cast_mul]
  ring

end UnsignedTerm

section DigitDefectBounds

private lemma five_le_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) : 5 ≤ p := by
  have := hp.two_le; omega

private lemma digits_sum_eq_mod_add_div {p : ℕ} (hp : 1 < p) (N : ℕ) :
    (p.digits N).sum = N % p + (p.digits (N / p)).sum := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [Nat.digits_def' hp hN, List.sum_cons]

private lemma digits_sum_mul_prime {p : ℕ} (hp : 1 < p) (M : ℕ) :
    (p.digits (p * M)).sum = (p.digits M).sum := by
  rw [digits_sum_eq_mod_add_div hp (p * M), Nat.mul_mod_right, zero_add,
    Nat.mul_div_cancel_left M (by omega : 0 < p)]

private lemma digits_sum_pow_mul {p : ℕ} (hp : 1 < p) : ∀ ℓ M : ℕ,
    (p.digits (p ^ ℓ * M)).sum = (p.digits M).sum
  | 0, _ => by simp
  | ℓ + 1, M => by rw [pow_succ', mul_assoc, digits_sum_mul_prime hp, digits_sum_pow_mul hp ℓ]

private lemma digits_sum_of_lt {p N : ℕ} (hN : N < p) : (p.digits N).sum = N := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · rw [Nat.digits_of_lt p N hpos.ne' hN, List.sum_singleton]

private lemma two_mul_digits_sum_le_add_pred {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (N : ℕ) :
    2 * (p.digits N).sum ≤ N + (p - 1) := by
  have := digits_sum_eq_mod_add_div hp.one_lt N
  have := Nat.digits_sum_le hp (N / p)
  have := Nat.mod_lt N hp.pos
  have : 2 * (N / p) ≤ p * (N / p) := Nat.mul_le_mul_right (N / p) (by omega)
  have := Nat.mod_add_div N p
  omega

private lemma rat_le_digit_defect_of_mul {p N : ℕ} {q : ℚ} (hp : 1 < p)
    (h : 2 * ((p : ℚ) - 1) * q ≤ (N : ℚ) - 2 * ((p.digits N).sum : ℚ)) :
    q ≤ (N : ℚ) / (2 * ((p : ℚ) - 1)) - ((p.digits N).sum : ℚ) / ((p : ℚ) - 1) := by
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp)
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := hp1_pos.ne'
  rw [show (N : ℚ) / (2 * ((p : ℚ) - 1)) - ((p.digits N).sum : ℚ) / ((p : ℚ) - 1) =
      ((N : ℚ) - 2 * ((p.digits N).sum : ℚ)) / (2 * ((p : ℚ) - 1)) by
        field_simp [hp1_ne],
    le_div_iff₀ (by positivity)]
  linarith

/-- Lower bound $-\frac{1}{2} \le \frac{N}{2(p - 1)} - \frac{s_p(N)}{p - 1}$ for every odd prime
$p$ and $N \in \mathbb{N}$. -/
theorem neg_half_le_digit_defect {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : ℕ) :
    -(1 / 2 : ℚ) ≤
      (N : ℚ) / (2 * ((p : ℚ) - 1)) - ((p.digits N).sum : ℚ) / ((p : ℚ) - 1) := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le hp2.symm
  have hcast : ((2 * (p.digits N).sum : ℕ) : ℚ) ≤ ((N + (p - 1) : ℕ) : ℚ) :=
    Nat.cast_le.mpr (two_mul_digits_sum_le_add_pred hp hp3 N)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_sub hp.one_le, Nat.cast_one] at hcast
  exact rat_le_digit_defect_of_mul hp.one_lt (by linarith)

private lemma pow_ge_mul_of_five_le {p : ℕ} (hp5 : 5 ≤ p) : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ * p ≤ p ^ ℓ
  | 0, h => absurd h (by decide)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_ge_mul_of_five_le hp5 (k + 1) (by omega)
    have hpos : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    calc
      (k + 2) * p = (k + 1) * p + p := by ring
      _ ≤ p ^ (k + 1) + p := Nat.add_le_add_right ih p
      _ ≤ p ^ (k + 1) * 5 := by nlinarith
      _ ≤ p ^ (k + 1) * p := Nat.mul_le_mul_left _ hp5
      _ = p ^ (k + 2) := (pow_succ p (k + 1)).symm

/-- For a prime $p \equiv 1 \pmod{4}$ and $p^\ell \le N$, $\ell \le \lfloor N / p \rfloor$. -/
theorem lem18_div_ge {p ℓ N : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (hN : p ^ ℓ ≤ N) :
    ℓ ≤ N / p := by
  have hp5 := five_le_of_mod_four_eq_one hp hp1
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact Nat.zero_le _
  · exact (Nat.le_div_iff_mul_le (by omega)).mpr ((pow_ge_mul_of_five_le hp5 ℓ hℓ).trans hN)

/-- Strict lower bound $\frac{N}{2p} - \frac{3}{2} < \frac{N}{2(p - 1)} - \frac{s_p(N)}{p - 1}$
for every prime $p \equiv 1 \pmod{4}$ and all $N \in \mathbb{N}$. -/
theorem lem18_digit_defect_gt {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (N : ℕ) :
    (N : ℚ) / (2 * (p : ℚ)) - 3 / 2 <
      (N : ℚ) / (2 * ((p : ℚ) - 1)) - ((p.digits N).sum : ℚ) / ((p : ℚ) - 1) := by
  have hp5 := five_le_of_mod_four_eq_one hp hp1
  set r₀ := N % p
  set q₀ := N / p
  set r₁ := q₀ % p
  set q₁ := q₀ / p
  have hn₀ : r₀ < p := Nat.mod_lt N hp.pos
  have hn₁ : r₁ < p := Nat.mod_lt q₀ hp.pos
  have hN_eq : N = r₀ + p * (r₁ + p * q₁) := by
    dsimp only [r₀, q₀, r₁, q₁]
    rw [Nat.mod_add_div (N / p) p, Nat.mod_add_div N p]
  have hs_le : (p.digits N).sum ≤ r₀ + r₁ + q₁ := by
    rw [digits_sum_eq_mod_add_div hp.one_lt N, digits_sum_eq_mod_add_div hp.one_lt q₀, add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.digits_sum_le hp q₁) r₁) r₀
  have hint : -3 * (p : ℤ) * ((p : ℤ) - 1) < (N : ℤ) - 2 * (p : ℤ) * ((p.digits N).sum : ℤ) := by
    have hN_z : (N : ℤ) = (r₀ : ℤ) + (p : ℤ) * ((r₁ : ℤ) + (p : ℤ) * (q₁ : ℤ)) := by
      exact_mod_cast hN_eq
    have hs_z : ((p.digits N).sum : ℤ) ≤ (r₀ : ℤ) + (r₁ : ℤ) + (q₁ : ℤ) := by
      exact_mod_cast hs_le
    have hp5_z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    have hn₀_z : (r₀ : ℤ) ≤ (p : ℤ) - 1 := Int.le_sub_one_of_lt (Int.ofNat_lt.mpr hn₀)
    have hn₁_z : (r₁ : ℤ) ≤ (p : ℤ) - 1 := Int.le_sub_one_of_lt (Int.ofNat_lt.mpr hn₁)
    have h0 : (r₀ : ℤ) * (2 * (p : ℤ) - 1) ≤ ((p : ℤ) - 1) * (2 * (p : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right hn₀_z (by linarith)
    have h1 : (r₁ : ℤ) * (p : ℤ) ≤ ((p : ℤ) - 1) * (p : ℤ) :=
      mul_le_mul_of_nonneg_right hn₁_z (by linarith)
    have h2 : 0 ≤ (q₁ : ℤ) * (p : ℤ) * ((p : ℤ) - 2) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
    have hp_mul : 2 * (p : ℤ) * ((p.digits N).sum : ℤ) ≤
        2 * (p : ℤ) * ((r₀ : ℤ) + (r₁ : ℤ) + (q₁ : ℤ)) :=
      mul_le_mul_of_nonneg_left hs_z (by linarith)
    linarith [show (r₀ : ℤ) + (p : ℤ) * ((r₁ : ℤ) + (p : ℤ) * (q₁ : ℤ)) -
        2 * (p : ℤ) * ((r₀ : ℤ) + (r₁ : ℤ) + (q₁ : ℤ)) =
        -(r₀ : ℤ) * (2 * (p : ℤ) - 1) - (r₁ : ℤ) * (p : ℤ) +
        (q₁ : ℤ) * (p : ℤ) * ((p : ℤ) - 2) by ring,
      show -((p : ℤ) - 1) * (2 * (p : ℤ) - 1) - ((p : ℤ) - 1) * (p : ℤ) -
        (-3 * (p : ℤ) * ((p : ℤ) - 1)) = (p : ℤ) - 1 by ring]
  have hq : -3 * (p : ℚ) * ((p : ℚ) - 1) < (N : ℚ) - 2 * (p : ℚ) * ((p.digits N).sum : ℚ) := by
    exact_mod_cast hint
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hden_pos : (0 : ℚ) < 2 * (p : ℚ) * ((p : ℚ) - 1) := by positivity
  rw [← mul_lt_mul_iff_right₀ hden_pos]
  have hlhs : 2 * (p : ℚ) * ((p : ℚ) - 1) * ((N : ℚ) / (2 * (p : ℚ)) - 3 / 2) =
      (N : ℚ) * ((p : ℚ) - 1) - 3 * (p : ℚ) * ((p : ℚ) - 1) := by
    have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
    field_simp [hp_ne]
  have hrhs : 2 * (p : ℚ) * ((p : ℚ) - 1) *
      ((N : ℚ) / (2 * ((p : ℚ) - 1)) - ((p.digits N).sum : ℚ) / ((p : ℚ) - 1)) =
      (N : ℚ) * (p : ℚ) - 2 * (p : ℚ) * ((p.digits N).sum : ℚ) := by
    have hp1_ne : (p : ℚ) - 1 ≠ 0 := hp1_pos.ne'
    field_simp [hp1_ne]
  rw [hlhs, hrhs]
  linarith

private lemma digit_defect_num_ge_lead {p ℓ N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hN₂ : N < p ^ (ℓ + 1)) :
    -((p : ℤ) - 1) + ((N / p ^ ℓ : ℕ) : ℤ) * ((p : ℤ) ^ ℓ - 2) ≤
      (N : ℤ) - 2 * ((p.digits N).sum : ℤ) := by
  let R := N % p ^ ℓ
  let q := N / p ^ ℓ
  have hN_eq : R + p ^ ℓ * q = N := Nat.mod_add_div N (p ^ ℓ)
  have hq_lt : q < p := Nat.div_lt_of_lt_mul (pow_succ p ℓ ▸ hN₂)
  have hs_le : (p.digits N).sum ≤ (p.digits R).sum + q := by
    calc
      (p.digits N).sum ≤ (p.digits R).sum + (p.digits (p ^ ℓ * q)).sum :=
        hN_eq ▸ Nat.digits_sum_add_le hp R (p ^ ℓ * q)
      _ = (p.digits R).sum + q := by
        rw [digits_sum_pow_mul (by omega) ℓ q, digits_sum_of_lt hq_lt]
  have hR_le := two_mul_digits_sum_le_add_pred hp (by omega) R
  have hN_z : (R : ℤ) + (p : ℤ) ^ ℓ * (q : ℤ) = (N : ℤ) := by exact_mod_cast hN_eq
  have hs_z : ((p.digits N).sum : ℤ) ≤ ((p.digits R).sum : ℤ) + (q : ℤ) := by exact_mod_cast hs_le
  have hR_z : 2 * ((p.digits R).sum : ℤ) ≤ (R : ℤ) + ((p : ℤ) - 1) := by
    have hc := Int.ofNat_le.mpr hR_le
    omega
  linarith

private lemma pow_ge_quad_of_two_le {p : ℕ} (hp5 : 5 ≤ p) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → 2 * ((p : ℤ) - 1) * (ℓ : ℤ) + (p : ℤ) ^ 2 - 4 * (p : ℤ) + 4 ≤ (p : ℤ) ^ ℓ
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, _ => by ring_nf; rfl
  | k + 3, _ => by
    have ih := pow_ge_quad_of_two_le hp5 (k + 2) (by omega)
    have hp5_z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    have hk_pow : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ (k + 2) := pow_le_pow_right₀ (by omega) (by omega)
    have h25 : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
    have h2_le : (2 : ℤ) ≤ (p : ℤ) ^ (k + 2) := by linarith
    have hp1_nn : (0 : ℤ) ≤ (p : ℤ) - 1 := by linarith
    have hstep : ((p : ℤ) - 1) * 2 ≤ ((p : ℤ) - 1) * (p : ℤ) ^ (k + 2) :=
      mul_le_mul_of_nonneg_left h2_le hp1_nn
    rw [show (p : ℤ) ^ (k + 3) = (p : ℤ) ^ (k + 2) + ((p : ℤ) - 1) * (p : ℤ) ^ (k + 2) by ring]
    push_cast at ih ⊢
    linarith

/-- Lower bound $\ell + \frac{3}{8} \le \frac{N}{2(p - 1)} - \frac{s_p(N)}{p - 1}$ for a prime
$p \equiv 1 \pmod{4}$, $\ell \ge 2$, and $p^\ell \le N < p^{\ell + 1}$. -/
theorem lem18_digit_defect_ge_add_three_eighths {p ℓ N : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hℓ : 2 ≤ ℓ) (hN₁ : p ^ ℓ ≤ N) (hN₂ : N < p ^ (ℓ + 1)) :
    (ℓ : ℚ) + 3 / 8 ≤
      (N : ℚ) / (2 * ((p : ℚ) - 1)) - ((p.digits N).sum : ℚ) / ((p : ℚ) - 1) := by
  have hp5 := five_le_of_mod_four_eq_one hp hp1
  have hlead := digit_defect_num_ge_lead hp hp5 hN₂
  have hq_z : (1 : ℤ) ≤ ((N / p ^ ℓ : ℕ) : ℤ) :=
    by exact_mod_cast Nat.div_pos hN₁ (pow_pos (by omega) ℓ)
  have hpow_ge := pow_ge_quad_of_two_le hp5 ℓ hℓ
  have hp5_z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have hpow2 : (2 : ℤ) ≤ (p : ℤ) ^ ℓ := by
    have := (Nat.pow_le_pow_left hp5 2).trans (Nat.pow_le_pow_right (by omega) hℓ)
    exact_mod_cast (by omega : 2 ≤ p ^ ℓ)
  have hmul : (p : ℤ) ^ ℓ - 2 ≤ ((N / p ^ ℓ : ℕ) : ℤ) * ((p : ℤ) ^ ℓ - 2) :=
    le_mul_of_one_le_left (by linarith) hq_z
  have h8 : 0 ≤ 2 * ((p : ℤ) - 5) * (4 * (p : ℤ) - 3) :=
    mul_nonneg (mul_nonneg (by decide) (by linarith)) (by linarith)
  have hint : 16 * ((p : ℤ) - 1) * (ℓ : ℤ) + 6 * ((p : ℤ) - 1) ≤
      8 * ((N : ℤ) - 2 * ((p.digits N).sum : ℤ)) := by
    linarith [show 8 * (-((p : ℤ) - 1) + (2 * ((p : ℤ) - 1) * (ℓ : ℤ) + (p : ℤ) ^ 2 -
        4 * (p : ℤ) + 4 - 2)) - (16 * ((p : ℤ) - 1) * (ℓ : ℤ) + 6 * ((p : ℤ) - 1)) =
        2 * ((p : ℤ) - 5) * (4 * (p : ℤ) - 3) by ring]
  have hrat := Int.cast_mono (R := ℚ) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one] at hrat
  exact rat_le_digit_defect_of_mul hp.one_lt (by linarith)

private lemma pow_ge_two_mul_add_three {p : ℕ} (hp5 : 5 ≤ p) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → 2 * ℓ + 3 ≤ p ^ ℓ
  | 0, h => absurd h (by decide)
  | 1, _ => by simpa using hp5
  | k + 2, _ => by
    have ih := pow_ge_two_mul_add_three hp5 (k + 1) (by omega)
    have := Nat.mul_le_mul hp5 ih
    rw [pow_succ']
    omega

/-- Lower bound $\ell \le \frac{N}{2(p - 1)} - \frac{s_p(N)}{p - 1}$ for a prime
$p \equiv 1 \pmod{4}$, $\ell \ge 1$, and $p^\ell (p - 1) \le N < p^{\ell + 1}$. -/
theorem lem18_digit_defect_ge_of_mul_sub_one_le {p ℓ N : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hℓ : 1 ≤ ℓ) (hN₁ : p ^ ℓ * (p - 1) ≤ N) (hN₂ : N < p ^ (ℓ + 1)) :
    (ℓ : ℚ) ≤
      (N : ℚ) / (2 * ((p : ℚ) - 1)) - ((p.digits N).sum : ℚ) / ((p : ℚ) - 1) := by
  have hp5 := five_le_of_mod_four_eq_one hp hp1
  have hlead := digit_defect_num_ge_lead hp hp5 hN₂
  have hq_ge : p - 1 ≤ N / p ^ ℓ :=
    (Nat.le_div_iff_mul_le (pow_pos (by omega) ℓ)).mpr (mul_comm (p - 1) (p ^ ℓ) ▸ hN₁)
  have hq_z : (p : ℤ) - 1 ≤ ((N / p ^ ℓ : ℕ) : ℤ) := by
    have := Int.ofNat_le.mpr hq_ge; omega
  have hpow_z : 2 * (ℓ : ℤ) + 3 ≤ (p : ℤ) ^ ℓ :=
    by exact_mod_cast pow_ge_two_mul_add_three hp5 ℓ hℓ
  have hp5_z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have h1 : ((p : ℤ) - 1) * ((p : ℤ) ^ ℓ - 2) ≤ ((N / p ^ ℓ : ℕ) : ℤ) * ((p : ℤ) ^ ℓ - 2) :=
    mul_le_mul_of_nonneg_right hq_z (by linarith)
  have h2 : 2 * ((p : ℤ) - 1) * (ℓ : ℤ) ≤ -((p : ℤ) - 1) + ((p : ℤ) - 1) * ((p : ℤ) ^ ℓ - 2) := by
    have := mul_le_mul_of_nonneg_left hpow_z (show (0 : ℤ) ≤ (p : ℤ) - 1 by linarith)
    linarith
  have hrat := Int.cast_mono (R := ℚ) ((h2.trans (by linarith)).trans hlead)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at hrat
  exact rat_le_digit_defect_of_mul hp.one_lt hrat

/-- Strict positivity $0 < \frac{N}{2(p - 1)} - \frac{s_p(N)}{p - 1}$ for a prime
$p \equiv 1 \pmod{4}$ and $2p \le N < p^2$. -/
theorem lem18_digit_defect_pos {p N : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (hN₁ : 2 * p ≤ N)
    (hN₂ : N < p ^ 2) :
    (0 : ℚ) < (N : ℚ) / (2 * ((p : ℚ) - 1)) - ((p.digits N).sum : ℚ) / ((p : ℚ) - 1) := by
  have hp5 := five_le_of_mod_four_eq_one hp hp1
  have hlead := digit_defect_num_ge_lead hp hp5 (ℓ := 1) (by simpa using hN₂)
  rw [pow_one, pow_one] at hlead
  have hq_z : (2 : ℤ) ≤ ((N / p : ℕ) : ℤ) :=
    by exact_mod_cast (Nat.le_div_iff_mul_le (by omega)).mpr hN₁
  have hp5_z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have hmul : 2 * ((p : ℤ) - 2) ≤ ((N / p : ℕ) : ℤ) * ((p : ℤ) - 2) :=
    mul_le_mul_of_nonneg_right hq_z (by linarith)
  have hpos_z : (0 : ℤ) < (N : ℤ) - 2 * ((p.digits N).sum : ℤ) := by linarith
  have hrat : (0 : ℚ) < (N : ℚ) - 2 * ((p.digits N).sum : ℚ) := by exact_mod_cast hpos_z
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := hp1_pos.ne'
  rw [show (N : ℚ) / (2 * ((p : ℚ) - 1)) - ((p.digits N).sum : ℚ) / ((p : ℚ) - 1) =
      ((N : ℚ) - 2 * ((p.digits N).sum : ℚ)) / (2 * ((p : ℚ) - 1)) by field_simp [hp1_ne]]
  exact div_pos hrat (by positivity)

end DigitDefectBounds

section GenericAndRestrictedBounds

private lemma pow_padicValNat_dvd_self (p n : ℕ) : p ^ padicValNat p n ∣ n := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd p n

private lemma le_padicValNat_of_pow_dvd {p r n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : p ^ r ∣ n) :
    r ≤ padicValNat p n := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact (hp.pow_dvd_iff_le_factorization hn).mp hd

private lemma padicValNat_mul_eq {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  simp only [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  rw [Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply]

private lemma padicValNat_pow_eq {p a k : ℕ} (hp : p.Prime) :
    padicValNat p (a ^ k) = k * padicValNat p a := by
  simp [Nat.padicValNat_def, ← Nat.factorization_def _ hp]

private lemma legendre_int {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ((p : ℤ) - 1) * (padicValNat p (M !) : ℤ) = (M : ℤ) - ((p.digits M).sum : ℤ) := by
  have h1 := legendre_formula hp M
  have h2 := Nat.digits_sum_le hp M
  have hnat : (p - 1) * padicValNat p (M !) + (p.digits M).sum = M := by omega
  have hz : (((p - 1) * padicValNat p (M !) + (p.digits M).sum : ℕ) : ℤ) = (M : ℤ) :=
    congrArg Nat.cast hnat
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at hz
  linarith

private lemma digits_sum_and_div_of_lt_two_mul {p i : ℕ} (hp : p.Prime) (hip : p < i)
    (hi2p : i < 2 * p) : (p.digits i).sum = (i - p) + 1 ∧ (i - 1) / p = 1 := by
  constructor
  · conv_lhs => rw [show i = (i - p) + p * 1 by omega, digits_sum_eq_mod_add_div hp.one_lt]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add,
      digits_sum_of_lt hp.one_lt]
  · rw [show i - 1 = (i - 1 - p) + p * 1 by omega, Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt (by omega), zero_add]

private def termKnownExponent (p n k m : ℕ) (c : ℕ → ℕ) : ℕ :=
  padicValNat p
      ((2 * n + m - 1)! /
        ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!))) +
    ∑ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), c i * ((i - 1) / p)

private lemma pow_termKnownExponent_dvd {p : ℕ} {y : ℕ → ℤ} {n k m : ℕ} {c : ℕ →₀ ℕ}
    (hy : ∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) :
    ((p ^ termKnownExponent p n k m c : ℕ) : ℤ) ∣ romikRInvUnsignedTerm y n k m c := by
  set S := Finset.Icc 1 (2 * n - 2 * k + 1)
  have hdvd_y : ((p ^ (∑ i ∈ S, c i * ((i - 1) / p)) : ℕ) : ℤ) ∣
      ∏ i ∈ S, y ((i - 1) / 2) ^ c i := by
    rw [← Finset.prod_pow_eq_pow_sum, Nat.cast_prod]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
    rcases eq_or_ne (c i) 0 with hci | hci
    · simp [hci]
    · have hc_mem := hc
      rw [mem_oddPartitionTuples, mem_partitionTuples] at hc_mem
      obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp fun he ↦
        hci (hc_mem.2 i (hc_mem.1.1 (Finsupp.mem_support_iff.mpr hci)) he)
      have hdiv_le : (((2 * j + 1 - 1) / p) * p + 1) / 2 ≤ (2 * j + 1 - 1) / 2 := by
        have := Nat.div_mul_le_self (2 * j) p; rw [Nat.add_sub_cancel]; omega
      rw [mul_comm (c (2 * j + 1)), pow_mul, Nat.cast_pow]
      exact pow_dvd_pow_of_dvd (hy _ _ hdiv_le) _
  rw [romikRInvUnsignedTerm_def, termKnownExponent, pow_add, Nat.cast_mul]
  exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr (pow_padicValNat_dvd_self p _)) hdvd_y

private lemma padicValNat_prod_factorial {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (c : ℕ → ℕ) :
    padicValNat p (∏ i ∈ s, (i ! ^ c i * (c i)!)) =
      ∑ i ∈ s, (c i * padicValNat p (i !) + padicValNat p ((c i)!)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.padicValNat_def]
  | insert a s ha ih =>
    have h1 : a ! ^ c a * (c a)! ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero _)
    have h2 : ∏ i ∈ s, (i ! ^ c i * (c i)!) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero i)) (Nat.factorial_ne_zero _)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat_mul_eq hp h1 h2,
      padicValNat_mul_eq hp (pow_ne_zero _ (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero _),
      padicValNat_pow_eq hp, ih]

private lemma legendre_expansion_termKnownExponent {p n k m : ℕ} {c : ℕ →₀ ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0) :
    ((p : ℤ) - 1) * (termKnownExponent p n k m c : ℤ) =
      ((2 * n - 2 * k + m - p * c p : ℕ) : ℤ) - ((p.digits (2 * n + m - 1)).sum : ℤ) +
        ((p.digits (2 * k - 1)).sum : ℤ) + ((p.digits (p * c p)).sum : ℤ) +
        ∑ i ∈ (Finset.Icc 1 (2 * n - 2 * k + 1)).erase p,
          (-((i + 1 : ℕ) : ℤ) * (c i : ℤ) + (c i : ℤ) * ((p.digits i).sum : ℤ) +
            ((p.digits (c i)).sum : ℤ) +
            ((p : ℤ) - 1) * (c i : ℤ) * (((i - 1) / p : ℕ) : ℤ)) := by
  let S := Finset.Icc 1 (2 * n - 2 * k + 1)
  let D := (2 * k - 1)! * ∏ i ∈ S, (i ! ^ c i * (c i)!)
  let Q := (2 * n + m - 1)! / D
  have hdvd : D ∣ (2 * n + m - 1)! := romikRInvUnsignedTerm_den_dvd hk hkn hc hc1
  have hP_ne : ∏ i ∈ S, (i ! ^ c i * (c i)!) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero i)) (Nat.factorial_ne_zero _)
  have hD_ne : D ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero _) hP_ne
  have hQ_ne : Q ≠ 0 := fun hQ ↦ by
    have hmul : D * Q = (2 * n + m - 1)! := Nat.mul_div_cancel' hdvd
    rw [hQ, mul_zero] at hmul
    exact Nat.factorial_ne_zero _ hmul.symm
  have hval : padicValNat p (2 * n + m - 1)! = padicValNat p (2 * k - 1)! +
      (∑ i ∈ S, (c i * padicValNat p (i !) + padicValNat p ((c i)!))) + padicValNat p Q := by
    have hmul : D * Q = (2 * n + m - 1)! := Nat.mul_div_cancel' hdvd
    rw [← hmul, padicValNat_mul_eq hp hD_ne hQ_ne,
      padicValNat_mul_eq hp (Nat.factorial_ne_zero _) hP_ne, padicValNat_prod_factorial hp]
  have hval_z := congrArg (fun t : ℕ ↦ ((p : ℤ) - 1) * (t : ℤ)) hval
  rw [Nat.cast_add, Nat.cast_add, mul_add, mul_add, Nat.cast_sum, Finset.mul_sum,
    legendre_int hp (2 * n + m - 1), legendre_int hp (2 * k - 1)] at hval_z
  have hsum_leg : ∑ i ∈ S, ((p : ℤ) - 1) *
        (((c i * padicValNat p (i !) + padicValNat p ((c i)!)) : ℕ) : ℤ) =
      ∑ i ∈ S, ((c i : ℤ) * ((i : ℤ) - ((p.digits i).sum : ℤ)) +
        ((c i : ℤ) - ((p.digits (c i)).sum : ℤ))) := Finset.sum_congr rfl fun i _ ↦ by
    rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, mul_comm ((p : ℤ) - 1) (c i : ℤ),
      mul_assoc, legendre_int hp i, legendre_int hp (c i)]
  rw [hsum_leg] at hval_z
  let F : ℕ → ℤ := fun i ↦
    -((i + 1 : ℕ) : ℤ) * (c i : ℤ) + (c i : ℤ) * ((p.digits i).sum : ℤ) +
      ((p.digits (c i)).sum : ℤ) + ((p : ℤ) - 1) * (c i : ℤ) * (((i - 1) / p : ℕ) : ℤ)
  have hcombined : ((p : ℤ) - 1) * (termKnownExponent p n k m c : ℤ) =
      ((2 * n - 2 * k + m : ℕ) : ℤ) - ((p.digits (2 * n + m - 1)).sum : ℤ) +
        ((p.digits (2 * k - 1)).sum : ℤ) + ∑ i ∈ S, F i := by
    rw [termKnownExponent, Nat.cast_add, mul_add, Nat.cast_sum, Finset.mul_sum]
    have hmerge : -∑ i ∈ S, ((c i : ℤ) * ((i : ℤ) - ((p.digits i).sum : ℤ)) +
          ((c i : ℤ) - ((p.digits (c i)).sum : ℤ))) +
        ∑ i ∈ S, ((p : ℤ) - 1) * (((c i * ((i - 1) / p)) : ℕ) : ℤ) = ∑ i ∈ S, F i := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [F]; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
    have hdiff : ((2 * n + m - 1 : ℕ) : ℤ) - ((2 * k - 1 : ℕ) : ℤ) =
        ((2 * n - 2 * k + m : ℕ) : ℤ) := by omega
    linarith
  have hFp : F p = -((p * c p : ℕ) : ℤ) + ((p.digits (p * c p)).sum : ℤ) := by
    dsimp only [F]
    have hsp : (p.digits p).sum = 1 := by
      simpa [digits_sum_of_lt hp.one_lt] using digits_sum_mul_prime hp.one_lt 1
    rw [hsp, Nat.div_eq_of_lt (Nat.sub_lt hp.pos zero_lt_one),
      ← digits_sum_mul_prime hp.one_lt (c p), Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero]
    ring
  have hsplit_S : ∑ i ∈ S, F i = F p + ∑ i ∈ S.erase p, F i := by
    by_cases hpS : p ∈ S
    · exact (Finset.add_sum_erase S F hpS).symm
    · have hcp0 : c p = 0 :=
        Finsupp.notMem_support_iff.mp fun h ↦ hpS (oddPartition_support_subset_Icc hkn hc hc1 h)
      simp [Finset.erase_eq_of_notMem hpS, hFp, hcp0]
  have hp_le := mul_coord_le_of_mem_oddPartitionTuples hc p
  have hsub_z : ((2 * n - 2 * k + m : ℕ) : ℤ) - ((p * c p : ℕ) : ℤ) =
      ((2 * n - 2 * k + m - p * c p : ℕ) : ℤ) := by omega
  rw [hcombined, hsplit_S, hFp]
  linarith

private lemma odd_aux12_nonneg {p i : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hi3 : 3 ≤ i)
    (hodd : Odd i) (hip : i ≠ p) :
    0 ≤ -((i + 2 : ℕ) : ℤ) + 2 * ((p.digits i).sum : ℤ) +
      2 * ((p : ℤ) - 1) * (((i - 1) / p : ℕ) : ℤ) := by
  rcases lt_or_gt_of_ne hip with hip_lt | hip_gt
  · rw [digits_sum_of_lt hip_lt, Nat.div_eq_of_lt (by omega : i - 1 < p)]; omega
  · rcases lt_or_ge i (2 * p) with hi2p | hi2p
    · obtain ⟨hsi, hdiv⟩ := digits_sum_and_div_of_lt_two_mul hp hip_gt hi2p
      rw [hsi, hdiv]; omega
    · obtain ⟨u, rfl⟩ := hodd
      have hsi_z : (1 : ℤ) ≤ ((p.digits (2 * u + 1)).sum : ℤ) :=
        by exact_mod_cast Nat.digits_sum_pos_of_pos hp (by omega)
      have hp5_z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
      rcases le_or_gt (2 * u + 1) (2 * p + 3) with hi_mid | hi_big
      · have hdiv_z : (2 : ℤ) ≤ (((2 * u + 1 - 1) / p : ℕ) : ℤ) :=
          by exact_mod_cast (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
        have hi_z : ((2 * u + 1 + 2 : ℕ) : ℤ) ≤ 2 * (p : ℤ) + 5 := by omega
        have hm : 4 * ((p : ℤ) - 1) ≤ 2 * ((p : ℤ) - 1) * (((2 * u + 1 - 1) / p : ℕ) : ℤ) := by
          have := mul_le_mul_of_nonneg_left hdiv_z (show (0 : ℤ) ≤ 2 * ((p : ℤ) - 1) by linarith)
          linarith
        linarith
      · obtain ⟨v, hv⟩ := hp.eq_two_or_odd'.resolve_left (by omega)
        have hi5_z : 2 * (p : ℤ) + 5 ≤ 2 * (u : ℤ) + 1 := by omega
        have hp_div : 2 * u + 1 - p ≤ p * ((2 * u + 1 - 1) / p) := by
          have := Nat.mod_lt (2 * u) hp.pos
          have := Nat.mod_add_div (2 * u) p
          rw [Nat.add_sub_cancel]; omega
        have hp_div_z : 2 * (u : ℤ) + 1 - (p : ℤ) ≤
            (p : ℤ) * (((2 * u + 1 - 1) / p : ℕ) : ℤ) := by
          have := Int.ofNat_le.mpr hp_div; omega
        rw [show ((2 * u + 1 + 2 : ℕ) : ℤ) = 2 * (u : ℤ) + 3 by omega]
        set E : ℤ := -(2 * (u : ℤ) + 3) + 2 * ((p.digits (2 * u + 1)).sum : ℤ) +
          2 * ((p : ℤ) - 1) * (((2 * u + 1 - 1) / p : ℕ) : ℤ)
        have hpE : 0 ≤ (p : ℤ) * E := by
          have h1 : 2 * (p : ℤ) ≤ (p : ℤ) * (2 * ((p.digits (2 * u + 1)).sum : ℤ)) := by
            have := mul_le_mul_of_nonneg_left hsi_z (show (0 : ℤ) ≤ 2 * (p : ℤ) by linarith)
            linarith
          have h2 : 2 * ((p : ℤ) - 1) * (2 * (u : ℤ) + 1 - (p : ℤ)) ≤
              (p : ℤ) * (2 * ((p : ℤ) - 1) * (((2 * u + 1 - 1) / p : ℕ) : ℤ)) := by
            have := mul_le_mul_of_nonneg_left hp_div_z
              (show (0 : ℤ) ≤ 2 * ((p : ℤ) - 1) by linarith)
            linarith
          have h3 : ((p : ℤ) - 2) * (2 * (p : ℤ) + 5) ≤ ((p : ℤ) - 2) * (2 * (u : ℤ) + 1) :=
            mul_le_mul_of_nonneg_left hi5_z (by linarith)
          dsimp only [E]
          linarith [show (p : ℤ) * (-(2 * (u : ℤ) + 3)) + 2 * (p : ℤ) +
              2 * ((p : ℤ) - 1) * (2 * (u : ℤ) + 1 - (p : ℤ)) =
              ((p : ℤ) - 2) * (2 * (u : ℤ) + 1) - 2 * (p : ℤ) ^ 2 + 2 * (p : ℤ) by ring,
            show ((p : ℤ) - 2) * (2 * (p : ℤ) + 5) - 2 * (p : ℤ) ^ 2 + 2 * (p : ℤ) =
              3 * (p : ℤ) - 10 by ring]
        exact nonneg_of_mul_nonneg_right hpE (by linarith)

private lemma sum_erase_mul_coord {n k m p : ℕ} {c : ℕ →₀ ℕ} (hkn : k ≤ n)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    ∑ i ∈ (Finset.Icc 1 (2 * n - 2 * k + 1)).erase p, i * c i = 2 * n - 2 * k + m - p * c p := by
  have hsum_N : ∑ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), i * c i = 2 * n - 2 * k + m := by
    have hsub1 := oddPartition_support_subset_Icc hkn hc hc1
    rw [mem_oddPartitionTuples, mem_partitionTuples] at hc
    rw [← Finset.sum_subset hsub1 (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]),
      Finset.sum_subset hc.1.1 (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]), hc.1.2.2]
  by_cases hpS : p ∈ Finset.Icc 1 (2 * n - 2 * k + 1)
  · have h := Finset.add_sum_erase (Finset.Icc 1 (2 * n - 2 * k + 1)) (fun i ↦ i * c i) hpS
    omega
  · have hcp0 : c p = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ hpS (oddPartition_support_subset_Icc hkn hc hc1 h)
    rw [Finset.erase_eq_of_notMem hpS, hsum_N, hcp0, mul_zero, Nat.sub_zero]

private lemma carries_digits_identities {p n k m : ℕ} {c : ℕ →₀ ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) :
    ((p.digits (2 * n + m - 1 - p * c p)).sum : ℤ) + ((p.digits (p * c p)).sum : ℤ) -
        ((p.digits (2 * n + m - 1)).sum : ℤ) =
      ((p : ℤ) - 1) * (Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) : ℤ) ∧
    ((p.digits (2 * n - 2 * k + m - p * c p)).sum : ℤ) + ((p.digits (2 * k - 1)).sum : ℤ) -
        ((p.digits (2 * n + m - 1 - p * c p)).sum : ℤ) =
      ((p : ℤ) - 1) * (Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1) : ℤ) := by
  have hp_le := mul_coord_le_of_mem_oddPartitionTuples hc p
  have h1 := Nat.digits_sum_add_add_mul_padicCarries hp (2 * n + m - 1 - p * c p) (p * c p)
  have h2 := Nat.digits_sum_add_add_mul_padicCarries hp (2 * n - 2 * k + m - p * c p) (2 * k - 1)
  rw [show 2 * n + m - 1 - p * c p + p * c p = 2 * n + m - 1 by omega] at h1
  rw [show 2 * n - 2 * k + m - p * c p + (2 * k - 1) = 2 * n + m - 1 - p * c p by omega] at h2
  have hz1 := congrArg (Nat.cast (R := ℤ)) h1
  have hz2 := congrArg (Nat.cast (R := ℤ)) h2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at hz1 hz2
  exact ⟨by linarith, by linarith⟩

private lemma lem16_rat_le_termKnownExponent {p n k m : ℕ} {c : ℕ →₀ ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    (Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) : ℚ) +
        (Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1) : ℚ) +
        ((2 * n - 2 * k + m - p * c p : ℕ) : ℚ) / (2 * ((p : ℚ) - 1)) -
        (((p.digits (2 * n - 2 * k + m - p * c p)).sum : ℕ) : ℚ) / ((p : ℚ) - 1) ≤
      (termKnownExponent p n k m c : ℚ) := by
  have hp5 := five_le_of_mod_four_eq_one hp hp1
  have hleg := legendre_expansion_termKnownExponent hp hk hkn hc hc1
  let S := Finset.Icc 1 (2 * n - 2 * k + 1)
  let M := 2 * n - 2 * k + m - p * c p
  have hsum_term : -(M : ℤ) ≤ 2 * ∑ i ∈ S.erase p,
      (-((i + 1 : ℕ) : ℤ) * (c i : ℤ) + (c i : ℤ) * ((p.digits i).sum : ℤ) +
        ((p.digits (c i)).sum : ℤ) +
        ((p : ℤ) - 1) * (c i : ℤ) * (((i - 1) / p : ℕ) : ℤ)) := by
    rw [Finset.mul_sum, show (M : ℤ) = ((∑ i ∈ S.erase p, i * c i : ℕ) : ℤ) by
      rw [sum_erase_mul_coord hkn hc hc1], Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rcases eq_or_ne (c i) 0 with hci | hci
    · simp [hci]
    · have hc' : c ∈ oddPartitionTuples (2 * (n - k) + m) m :=
        (show 2 * n - 2 * k = 2 * (n - k) by omega) ▸ hc
      have hi3 : 3 ≤ i := ((oddPartitionTuples_zero_one_bound hc' hc1).1 i hci).1
      have hc_mem := hc
      rw [mem_oddPartitionTuples, mem_partitionTuples] at hc_mem
      have hi_odd := Nat.not_even_iff_odd.mp fun he ↦
        hci (hc_mem.2 i (hc_mem.1.1 (Finsupp.mem_support_iff.mpr hci)) he)
      have hmul_nonneg := mul_nonneg (Nat.cast_nonneg (c i))
        (odd_aux12_nonneg hp hp5 hi3 hi_odd (Finset.ne_of_mem_erase hi))
      have : (0 : ℤ) ≤ ((p.digits (c i)).sum : ℤ) := Nat.cast_nonneg _
      rw [Nat.cast_add, Nat.cast_ofNat] at hmul_nonneg
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      linarith
  obtain ⟨hc1_id, hc2_id⟩ := carries_digits_identities hp hk hkn hc
  have hint : 2 * ((p : ℤ) - 1) *
        ((Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) : ℤ) +
          (Nat.padicCarries p M (2 * k - 1) : ℤ)) +
        ((M : ℤ) - 2 * ((p.digits M).sum : ℤ)) ≤
      2 * ((p : ℤ) - 1) * (termKnownExponent p n k m c : ℤ) := by linarith
  have hrat := Int.cast_mono (R := ℚ) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one] at hrat
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := hp1_pos.ne'
  have h2p1_pos : (0 : ℚ) < 2 * ((p : ℚ) - 1) := by positivity
  rw [← mul_le_mul_iff_left₀ h2p1_pos]
  have hlhs : 2 * ((p : ℚ) - 1) *
      ((Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) : ℚ) +
        (Nat.padicCarries p M (2 * k - 1) : ℚ) +
        (M : ℚ) / (2 * ((p : ℚ) - 1)) - ((p.digits M).sum : ℚ) / ((p : ℚ) - 1)) =
      2 * ((p : ℚ) - 1) *
        ((Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) : ℚ) +
          (Nat.padicCarries p M (2 * k - 1) : ℚ)) +
        ((M : ℚ) - 2 * ((p.digits M).sum : ℚ)) := by
    field_simp [hp1_ne]
    ring
  dsimp only [M] at hlhs hrat
  linarith

/-- Unconditional prime-power divisibility form of the generic valuation bound on
`romikRInvUnsignedTerm` for a prime $p \equiv 1 \pmod{4}$. -/
theorem lem16_pow_dvd_of_lt_add_one {p : ℕ} {y : ℕ → ℤ} {n k m r : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0)
    (hr : (r : ℚ) < 1 + ((Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) : ℚ) +
      (Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1) : ℚ) +
      ((2 * n - 2 * k + m - p * c p : ℕ) : ℚ) / (2 * ((p : ℚ) - 1)) -
      (((p.digits (2 * n - 2 * k + m - p * c p)).sum : ℕ) : ℚ) / ((p : ℚ) - 1))) :
    ((p ^ r : ℕ) : ℤ) ∣ romikRInvUnsignedTerm y n k m c := by
  have hle := lem16_rat_le_termKnownExponent hp hp1 hk hkn hc hc1
  have hlt : r < termKnownExponent p n k m c + 1 := by
    exact_mod_cast (show (r : ℚ) < ((termKnownExponent p n k m c + 1 : ℕ) : ℚ) by
      rw [Nat.cast_add, Nat.cast_one]; linarith)
  exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (Nat.le_of_lt_succ hlt))).trans
    (pow_termKnownExponent_dvd hy hc)

/-- Valuation form of the generic carry-plus-defect lower bound on `romikRInvUnsignedTerm` for a
prime $p \equiv 1 \pmod{4}$ when the summand is nonzero. -/
theorem lem16_padicValInt_ge {p : ℕ} {y : ℕ → ℤ} {n k m : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0) (hnez : romikRInvUnsignedTerm y n k m c ≠ 0) :
    (Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) : ℚ) +
        (Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1) : ℚ) +
        ((2 * n - 2 * k + m - p * c p : ℕ) : ℚ) / (2 * ((p : ℚ) - 1)) -
        (((p.digits (2 * n - 2 * k + m - p * c p)).sum : ℕ) : ℚ) / ((p : ℚ) - 1) ≤
      (padicValInt p (romikRInvUnsignedTerm y n k m c) : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : (p : ℤ) ^ termKnownExponent p n k m c ∣ romikRInvUnsignedTerm y n k m c := by
    simpa only [Nat.cast_pow] using pow_termKnownExponent_dvd hy hc
  have hval_ge := ((padicValInt_dvd_iff _ _).mp hdvd).resolve_left hnez
  exact (lem16_rat_le_termKnownExponent hp hp1 hk hkn hc hc1).trans (by exact_mod_cast hval_ge)

/-- Integer carry divisibility corollary: for a prime $p \equiv 1 \pmod{4}$, the product of the
two carry powers $p^{C_1 + C_2}$ divides `romikRInvUnsignedTerm y n k m c`. -/
theorem lem16_pow_carries_dvd {p : ℕ} {y : ℕ → ℤ} {n k m : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0) :
    ((p ^ (Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) +
        Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1)) : ℕ) : ℤ) ∣
      romikRInvUnsignedTerm y n k m c := by
  have hp5 := five_le_of_mod_four_eq_one hp hp1
  have hdef := neg_half_le_digit_defect hp (by omega) (2 * n - 2 * k + m - p * c p)
  refine lem16_pow_dvd_of_lt_add_one hp hp1 hy hk hkn hc hc1 ?_
  rw [Nat.cast_add]; linarith

/-- Legendre identity equating $\frac{2n - 2k + m - p c_p}{p - 1} -
\frac{s_p(2n - 2k + m - p c_p)}{p - 1}$ to $v_p((2n - 2k + m - p c_p)!)$ over $\mathbb{Q}$. -/
theorem rem_max12_eq_padicValNat {p : ℕ} (hp : p.Prime) (n k m : ℕ) (c : ℕ → ℕ) :
    ((2 * n - 2 * k + m - p * c p : ℕ) : ℚ) / ((p : ℚ) - 1) -
        (((p.digits (2 * n - 2 * k + m - p * c p)).sum : ℕ) : ℚ) / ((p : ℚ) - 1) =
      (padicValNat p (2 * n - 2 * k + m - p * c p)! : ℚ) := by
  set M := 2 * n - 2 * k + m - p * c p
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hz := congrArg (Int.cast (R := ℚ)) (legendre_int hp M)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hz
  rw [← sub_div, div_eq_iff (ne_of_gt hp1_pos), mul_comm]
  exact hz.symm

private lemma lem17_nat_le_termKnownExponent {p n k m : ℕ} {c : ℕ →₀ ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0)
    (hc_ge : ∀ i : ℕ, 2 * p ≤ i → c i = 0)
    (hc_lt : ∀ i : ℕ, 1 ≤ i → i < 2 * p → i ≠ p → c i < p) :
    Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) +
        Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1) +
        padicValNat p (2 * n - 2 * k + m - p * c p)! ≤
      termKnownExponent p n k m c := by
  have hp5 := five_le_of_mod_four_eq_one hp hp1
  have hleg := legendre_expansion_termKnownExponent hp hk hkn hc hc1
  let S := Finset.Icc 1 (2 * n - 2 * k + 1)
  let M := 2 * n - 2 * k + m - p * c p
  have hsum_nonneg : 0 ≤ ∑ i ∈ S.erase p,
      (-((i + 1 : ℕ) : ℤ) * (c i : ℤ) + (c i : ℤ) * ((p.digits i).sum : ℤ) +
        ((p.digits (c i)).sum : ℤ) +
        ((p : ℤ) - 1) * (c i : ℤ) * (((i - 1) / p : ℕ) : ℤ)) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rcases eq_or_ne (c i) 0 with hci | hci
    · simp [hci]
    · have hi1 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).1
      have hip := Finset.ne_of_mem_erase hi
      have hi2p : i < 2 * p := by by_contra! hge; exact hci (hc_ge i hge)
      rw [digits_sum_of_lt (hc_lt i hi1 hi2p hip)]
      rcases lt_or_gt_of_ne hip with hip_lt | hip_gt
      · rw [digits_sum_of_lt hip_lt, Nat.div_eq_of_lt (by omega : i - 1 < p)]
        push_cast; ring_nf; exact le_rfl
      · obtain ⟨hsi, hdiv⟩ := digits_sum_and_div_of_lt_two_mul hp hip_gt hi2p
        rw [hsi, hdiv]; push_cast
        rw [show ((i - p : ℕ) : ℤ) = (i : ℤ) - (p : ℤ) by omega]; ring_nf; exact le_rfl
  obtain ⟨hc1_id, hc2_id⟩ := carries_digits_identities hp hk hkn hc
  have hleg_M := legendre_int hp M
  have hint : ((p : ℤ) - 1) *
        ((Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) +
          Nat.padicCarries p M (2 * k - 1) + padicValNat p (M !) : ℕ) : ℤ) ≤
      ((p : ℤ) - 1) * (termKnownExponent p n k m c : ℤ) := by push_cast; linarith
  have hp1_pos : (0 : ℤ) < (p : ℤ) - 1 := by
    have : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    linarith
  exact_mod_cast le_of_mul_le_mul_left hint hp1_pos

/-- Improved unconditional prime-power divisibility bound on `romikRInvUnsignedTerm` when $c_i = 0$
for $i \ge 2p$ and $c_i < p$ for $1 \le i < 2p$ with $i \ne p$. -/
theorem lem17_pow_dvd {p : ℕ} {y : ℕ → ℤ} {n k m : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0) (hc_ge : ∀ i : ℕ, 2 * p ≤ i → c i = 0)
    (hc_lt : ∀ i : ℕ, 1 ≤ i → i < 2 * p → i ≠ p → c i < p) :
    ((p ^ (Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) +
        Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1) +
        padicValNat p (2 * n - 2 * k + m - p * c p)!) : ℕ) : ℤ) ∣
      romikRInvUnsignedTerm y n k m c :=
  (Int.natCast_dvd_natCast.mpr
    (pow_dvd_pow p (lem17_nat_le_termKnownExponent hp hp1 hk hkn hc hc1 hc_ge hc_lt))).trans
    (pow_termKnownExponent_dvd hy hc)

/-- Natural-number valuation form of the improved bound on `romikRInvUnsignedTerm` when $c_i = 0$
for $i \ge 2p$, $c_i < p$ for $1 \le i < 2p$ ($i \ne p$), and the summand is nonzero. -/
theorem lem17_padicValInt_ge_nat {p : ℕ} {y : ℕ → ℤ} {n k m : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0) (hc_ge : ∀ i : ℕ, 2 * p ≤ i → c i = 0)
    (hc_lt : ∀ i : ℕ, 1 ≤ i → i < 2 * p → i ≠ p → c i < p)
    (hnez : romikRInvUnsignedTerm y n k m c ≠ 0) :
    Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) +
        Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1) +
        padicValNat p (2 * n - 2 * k + m - p * c p)! ≤
      padicValInt p (romikRInvUnsignedTerm y n k m c) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : (p : ℤ) ^ (Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) +
      Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1) +
      padicValNat p (2 * n - 2 * k + m - p * c p)!) ∣
      romikRInvUnsignedTerm y n k m c := by
    simpa only [Nat.cast_pow] using lem17_pow_dvd hp hp1 hy hk hkn hc hc1 hc_ge hc_lt
  exact ((padicValInt_dvd_iff _ _).mp hdvd).resolve_left hnez

/-- Rational carry-plus-defect valuation form of the improved bound on `romikRInvUnsignedTerm` when
$c_i = 0$ for $i \ge 2p$, $c_i < p$ for $1 \le i < 2p$ ($i \ne p$), and the summand is nonzero. -/
theorem lem17_padicValInt_ge {p : ℕ} {y : ℕ → ℤ} {n k m : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0) (hc_ge : ∀ i : ℕ, 2 * p ≤ i → c i = 0)
    (hc_lt : ∀ i : ℕ, 1 ≤ i → i < 2 * p → i ≠ p → c i < p)
    (hnez : romikRInvUnsignedTerm y n k m c ≠ 0) :
    (Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) : ℚ) +
        (Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1) : ℚ) +
        ((2 * n - 2 * k + m - p * c p : ℕ) : ℚ) / ((p : ℚ) - 1) -
        (((p.digits (2 * n - 2 * k + m - p * c p)).sum : ℕ) : ℚ) / ((p : ℚ) - 1) ≤
      (padicValInt p (romikRInvUnsignedTerm y n k m c) : ℚ) := by
  rw [add_sub_assoc, rem_max12_eq_padicValNat hp n k m c]
  exact_mod_cast lem17_padicValInt_ge_nat hp hp1 hy hk hkn hc hc1 hc_ge hc_lt hnez

end GenericAndRestrictedBounds

section MaxValuationBound

/-- The interval-maximum target exponent $1 + \max_{c_p < i \le \lfloor (2n + m - 1)/p \rfloor}
v_p(i)$ when $c_p < \lfloor (2n + m - 1) / p \rfloor$, and $0$ otherwise. -/
def modOneFourMaxBound (p n m : ℕ) (c : ℕ → ℕ) : ℕ :=
  if c p < (2 * n + m - 1) / p then
    1 + (Finset.Ioc (c p) ((2 * n + m - 1) / p)).sup (padicValNat p)
  else 0

/-- Definitional expansion of `modOneFourMaxBound`. -/
theorem modOneFourMaxBound_def (p n m : ℕ) (c : ℕ → ℕ) :
    modOneFourMaxBound p n m c =
      if c p < (2 * n + m - 1) / p then
        1 + (Finset.Ioc (c p) ((2 * n + m - 1) / p)).sup (padicValNat p)
      else 0 := by
  rfl

private lemma modOneFourMaxBound_le_carries_add_log {p n m : ℕ} {c : ℕ → ℕ} (hp : p.Prime)
    (hp_le : p * c p ≤ 2 * n + m - 1) (hβ : 1 ≤ Nat.log p (2 * n + m - 1 - p * c p)) :
    modOneFourMaxBound p n m c ≤
      Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) +
        Nat.log p (2 * n + m - 1 - p * c p) := by
  let U := 2 * n + m - 1
  let A := U - p * c p
  let β := Nat.log p A
  have hU_eq : A + p * c p = U := Nat.sub_add_cancel hp_le
  have hA_lt : A < p ^ (β + 1) := Nat.lt_pow_succ_log_self hp.one_lt A
  rw [modOneFourMaxBound_def]
  split_ifs with hcp
  · let n₁ := U % p ^ (β + 1)
    let Q_hi := U / p ^ (β + 1)
    have hU_div : Q_hi * p ^ (β + 1) + n₁ = U := by
      dsimp only [Q_hi, n₁]; rw [mul_comm, add_comm]; exact Nat.mod_add_div U (p ^ (β + 1))
    have hn₁_lt : n₁ < p ^ (β + 1) := Nat.mod_lt U (pow_pos hp.pos (β + 1))
    rcases lt_or_ge n₁ A with hn₁_A | hA_n₁
    · have hQ_pos : 0 < Q_hi := by
        by_contra! hQ0
        rw [Nat.le_zero.mp hQ0, zero_mul, zero_add] at hU_div
        omega
      let v := padicValNat p Q_hi
      let n₀ := Q_hi / p ^ v
      let α := β + 1 + v
      have hn₀_mul : n₀ * p ^ v = Q_hi := Nat.div_mul_cancel (pow_padicValNat_dvd_self p Q_hi)
      have hn₀_ndvd : ¬ (p ∣ n₀) := by
        rintro ⟨t, ht⟩
        have hQ_eq : Q_hi = p ^ (v + 1) * t := by rw [← hn₀_mul, ht, pow_succ']; ring
        have hv_lt : v + 1 ≤ v := le_padicValNat_of_pow_dvd hp hQ_pos.ne' ⟨t, hQ_eq⟩
        omega
      have hU_α : A + p * c p = n₀ * p ^ α + n₁ := by
        rw [hU_eq, ← hU_div, ← hn₀_mul, show α = v + (β + 1) by omega, pow_add]; ring
      have hcarries : α - β ≤ Nat.padicCarries p A (p * c p) :=
        Nat.sub_le_padicCarries_of_zero_block hp.one_lt (by omega) hU_α hn₁_A hA_lt
      have hsup : (Finset.Ioc (c p) (U / p)).sup (padicValNat p) ≤ α - 1 := by
        refine Finset.sup_le fun i hi ↦ ?_
        rw [Finset.mem_Ioc] at hi
        by_contra! hval
        obtain ⟨q, rfl⟩ := (pow_dvd_pow p (by omega : α ≤ padicValNat p i)).trans
          (pow_padicValNat_dvd_self p i)
        have hpow_pos : 0 < p ^ α := pow_pos hp.pos α
        have hpow_le : p ^ (β + 1) ≤ p ^ α := Nat.pow_le_pow_right hp.one_le (by omega)
        have hpi_le_U : p * (p ^ α * q) ≤ U :=
          (Nat.mul_le_mul_left p hi.2).trans (Nat.mul_div_le U p)
        have hpcp_lt_pi : p * c p < p * (p ^ α * q) := Nat.mul_lt_mul_of_pos_left hi.1 hp.pos
        have hupper : (q * p) * p ^ α < (n₀ + 1) * p ^ α := by
          calc
            (q * p) * p ^ α = p * (p ^ α * q) := by ring
            _ ≤ n₀ * p ^ α + n₁ := by rwa [← hU_eq, hU_α] at hpi_le_U
            _ < n₀ * p ^ α + p ^ α := Nat.add_lt_add_left (hn₁_lt.trans_le hpow_le) _
            _ = (n₀ + 1) * p ^ α := by ring
        have hlower : n₀ * p ^ α < (q * p + 1) * p ^ α := by
          have hA_α : A < p ^ α := hA_lt.trans_le hpow_le
          have hpq : p * (p ^ α * q) = (q * p) * p ^ α := by ring
          calc
            n₀ * p ^ α ≤ n₀ * p ^ α + n₁ := Nat.le_add_right _ _
            _ = A + p * c p := hU_α.symm
            _ < p ^ α + (q * p) * p ^ α := by omega
            _ = (q * p + 1) * p ^ α := by ring
        have hqp_le : q * p < n₀ + 1 := lt_of_mul_lt_mul_right hupper hpow_pos.le
        have hn₀_le : n₀ < q * p + 1 := lt_of_mul_lt_mul_right hlower hpow_pos.le
        exact hn₀_ndvd ⟨q, by rw [mul_comm]; omega⟩
      have hα_pos : 1 ≤ α := by omega
      change 1 + (Finset.Ioc (c p) (U / p)).sup (padicValNat p) ≤
        Nat.padicCarries p A (p * c p) + β
      omega
    · have hsup : (Finset.Ioc (c p) (U / p)).sup (padicValNat p) ≤ β - 1 := by
        refine Finset.sup_le fun i hi ↦ ?_
        rw [Finset.mem_Ioc] at hi
        by_contra! hval
        obtain ⟨q, rfl⟩ := (pow_dvd_pow p (by omega : β ≤ padicValNat p i)).trans
          (pow_padicValNat_dvd_self p i)
        have hpow_pos : 0 < p ^ (β + 1) := pow_pos hp.pos (β + 1)
        have hQ_le_pcp : Q_hi * p ^ (β + 1) ≤ p * c p := by omega
        have hpcp_lt : p * c p < q * p ^ (β + 1) := by
          calc
            p * c p < p * (p ^ β * q) := Nat.mul_lt_mul_of_pos_left hi.1 hp.pos
            _ = q * p ^ (β + 1) := by rw [pow_succ]; ring
        have hpi_lt : q * p ^ (β + 1) < (Q_hi + 1) * p ^ (β + 1) := by
          calc
            q * p ^ (β + 1) = p * (p ^ β * q) := by rw [pow_succ]; ring
            _ ≤ U := (Nat.mul_le_mul_left p hi.2).trans (Nat.mul_div_le U p)
            _ = Q_hi * p ^ (β + 1) + n₁ := hU_div.symm
            _ < Q_hi * p ^ (β + 1) + p ^ (β + 1) := Nat.add_lt_add_left hn₁_lt _
            _ = (Q_hi + 1) * p ^ (β + 1) := by ring
        have h1 : Q_hi < q := lt_of_mul_lt_mul_right (hQ_le_pcp.trans_lt hpcp_lt) hpow_pos.le
        have h2 : q < Q_hi + 1 := lt_of_mul_lt_mul_right hpi_lt hpow_pos.le
        omega
      have hβ' : 1 ≤ β := hβ
      change 1 + (Finset.Ioc (c p) (U / p)).sup (padicValNat p) ≤
        Nat.padicCarries p A (p * c p) + β
      omega
  · exact Nat.zero_le _

private lemma one_le_carries_of_lt_pow {p β a b : ℕ} (hp : p.Prime) (hβ : 1 ≤ β)
    (ha : a < p ^ β) (hb : b < p ^ β) (hab : p ^ β ≤ a + b) :
    1 ≤ Nat.padicCarries p a b := by
  have hcarry : p ^ β ≤ a % p ^ β + b % p ^ β := by rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.one_le_padicCarries_of_mod_lt hp.one_lt hβ
    ((Nat.pow_le_mod_add_mod_iff hp.pos).mp hcarry)

private lemma pow_carries_add_dvd_of_rat_lt {p : ℕ} {y : ℕ → ℤ} {n k m β : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0)
    (hbound : (β : ℚ) < 1 + ((2 * k / p : ℕ) : ℚ) +
      (Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1) : ℚ) +
      (((2 * n - 2 * k + m - p * c p : ℕ) : ℚ) / (2 * ((p : ℚ) - 1)) -
        (((p.digits (2 * n - 2 * k + m - p * c p)).sum : ℕ) : ℚ) / ((p : ℚ) - 1))) :
    ((p ^ (Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) + β) : ℕ) : ℤ) ∣
      ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvUnsignedTerm y n k m c := by
  set C₁ := Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p)
  rcases le_or_gt (C₁ + β) (2 * k / p) with hle | hgt
  · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hle)) _
  · rw [show C₁ + β = 2 * k / p + (C₁ + β - 2 * k / p) by omega, pow_add, Nat.cast_mul]
    refine mul_dvd_mul_left _ (lem16_pow_dvd_of_lt_add_one hp hp1 hy hk hkn hc hc1 ?_)
    rw [Nat.cast_sub hgt.le, Nat.cast_add]; linarith

/-- Unconditional prime-power divisibility form of the shifted maximum-valuation bound: for a
prime $p \equiv 1 \pmod{4}$, $1 \le k \le n$, and $c \in \mathcal{P}^o_{2n - 2k + m, m}$ with
$c_1 = 0$, $p^{\mathrm{modOneFourMaxBound}(p, n, m, c)}$ divides
$p^{\lfloor 2k / p \rfloor} \cdot \mathrm{romikRInvUnsignedTerm}(y, n, k, m, c)$. -/
theorem lem13_pow_dvd {p : ℕ} {y : ℕ → ℤ} {n k m : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0) :
    ((p ^ modOneFourMaxBound p n m c : ℕ) : ℤ) ∣
      ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvUnsignedTerm y n k m c := by
  have hp5 := five_le_of_mod_four_eq_one hp hp1
  let U := 2 * n + m - 1
  let A := U - p * c p
  let M := 2 * n - 2 * k + m - p * c p
  let β := Nat.log p A
  let γ := Nat.log p (2 * k - 1)
  have hp_le_N : p * c p ≤ 2 * n - 2 * k + m := mul_coord_le_of_mem_oddPartitionTuples hc p
  have hp_le_U : p * c p ≤ U := by dsimp only [U]; omega
  have hM_add : M + (2 * k - 1) = A := by dsimp only [M, A, U]; omega
  rcases Nat.eq_zero_or_pos β with hβ0 | hβ_pos
  · have hA_lt_p : A < p := by simpa [β, hβ0] using Nat.lt_pow_succ_log_self hp.one_lt A
    have hU_div : U / p = c p := by
      have hU_eq : A + c p * p = U := by rw [mul_comm]; exact Nat.sub_add_cancel hp_le_U
      rw [← hU_eq, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hA_lt_p, zero_add]
    have hmb0 : modOneFourMaxBound p n m c = 0 := by
      rw [modOneFourMaxBound_def, ite_eq_right]
      change ¬ c p < U / p; omega
    rw [hmb0, pow_zero, Nat.cast_one]; exact one_dvd _
  · have hmb_le : modOneFourMaxBound p n m c ≤ Nat.padicCarries p A (p * c p) + β :=
      modOneFourMaxBound_le_carries_add_log hp hp_le_U hβ_pos
    suffices hdvd_main : ((p ^ (Nat.padicCarries p A (p * c p) + β) : ℕ) : ℤ) ∣
        ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvUnsignedTerm y n k m c from
      (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hmb_le)).trans hdvd_main
    have hpβ_le_A : p ^ β ≤ A := Nat.pow_log_le_self p (by omega : A ≠ 0)
    have hA_lt_pβ1 : A < p ^ (β + 1) := Nat.lt_pow_succ_log_self hp.one_lt A
    have hpγ_le : p ^ γ ≤ 2 * k - 1 := Nat.pow_log_le_self p (by omega : 2 * k - 1 ≠ 0)
    have h2k_lt_pγ1 : 2 * k - 1 < p ^ (γ + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * k - 1)
    have hγ_le_β : γ ≤ β := Nat.log_mono_right (by omega : 2 * k - 1 ≤ A)
    let C₂ := Nat.padicCarries p M (2 * k - 1)
    by_cases hM_big : p ^ β ≤ M ∧ 2 ≤ β
    · have hd := lem18_digit_defect_ge_add_three_eighths hp hp1 hM_big.2 hM_big.1 (by omega)
      refine pow_carries_add_dvd_of_rat_lt hp hp1 hy hk hkn hc hc1 ?_
      have : (0 : ℚ) ≤ ((2 * k / p : ℕ) : ℚ) := Nat.cast_nonneg _
      have : (0 : ℚ) ≤ (C₂ : ℚ) := Nat.cast_nonneg _
      linarith
    rcases lt_or_eq_of_le hγ_le_β with hγ_lt_β | hγ_eq_β
    · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hγ_lt_β) with hγ1_lt_β | hγ1_eq_β
      · have hβ2 : 2 ≤ β := by omega
        have hM_lt : M < p ^ β := by omega
        have h2k_lt_β1 : 2 * k - 1 < p ^ (β - 1) :=
          h2k_lt_pγ1.trans_le (Nat.pow_le_pow_right hp.one_le (by omega))
        have hM_mul_ge : p ^ (β - 1) * (p - 1) ≤ M := by
          have hpβ_split : p ^ β = p ^ (β - 1) * (p - 1) + p ^ (β - 1) := by
            conv_lhs => rw [show β = (β - 1) + 1 by omega, pow_succ]
            zify [hp.one_le]; ring
          omega
        have hd := lem18_digit_defect_ge_of_mul_sub_one_le hp hp1 (by omega : 1 ≤ β - 1)
          hM_mul_ge (by rwa [show β - 1 + 1 = β by omega])
        have hC₂_ge : 1 ≤ C₂ := one_le_carries_of_lt_pow hp hβ_pos hM_lt
          (h2k_lt_β1.trans_le (Nat.pow_le_pow_right hp.one_le (by omega))) (by omega)
        refine pow_carries_add_dvd_of_rat_lt hp hp1 hy hk hkn hc hc1 ?_
        rw [Nat.cast_sub hβ_pos, Nat.cast_one] at hd
        have : (0 : ℚ) ≤ ((2 * k / p : ℕ) : ℚ) := Nat.cast_nonneg _
        have : (1 : ℚ) ≤ (C₂ : ℚ) := by exact_mod_cast hC₂_ge
        linarith
      · rcases Nat.eq_zero_or_pos γ with hγ0 | hγ_pos
        · have hβ1 : β = 1 := by omega
          have hp_le_A : p ≤ A := by simpa [hβ1] using hpβ_le_A
          have hA_lt_p2 : A < p ^ 2 := by simpa [hβ1] using hA_lt_pβ1
          have h2k_lt_p : 2 * k - 1 < p := by simpa [hγ0] using h2k_lt_pγ1
          rcases le_or_gt (2 * p) M with hM_ge2p | hM_lt2p
          · have hd := lem18_digit_defect_pos hp hp1 hM_ge2p (by omega : M < p ^ 2)
            refine pow_carries_add_dvd_of_rat_lt hp hp1 hy hk hkn hc hc1 ?_
            rw [hβ1, Nat.cast_one]
            have : (0 : ℚ) ≤ ((2 * k / p : ℕ) : ℚ) := Nat.cast_nonneg _
            have : (0 : ℚ) ≤ (C₂ : ℚ) := Nat.cast_nonneg _
            linarith
          · have hsum_M : ∑ i ∈ (Finset.Icc 1 (2 * n - 2 * k + 1)).erase p, i * c i = M :=
              sum_erase_mul_coord hkn hc hc1
            have hc_ge : ∀ i : ℕ, 2 * p ≤ i → c i = 0 := fun i hi2p ↦ by
              by_contra hci
              have hi_mem : i ∈ (Finset.Icc 1 (2 * n - 2 * k + 1)).erase p := Finset.mem_erase.mpr
                ⟨by omega,
                  oddPartition_support_subset_Icc hkn hc hc1 (Finsupp.mem_support_iff.mpr hci)⟩
              have hle_M : i * c i ≤ M :=
                hsum_M ▸ Finset.single_le_sum (f := fun j ↦ j * c j)
                  (fun _ _ ↦ Nat.zero_le _) hi_mem
              have := hi2p.trans (Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero hci))
              omega
            have hc_lt : ∀ i : ℕ, 1 ≤ i → i < 2 * p → i ≠ p → c i < p := fun i _ _ hip ↦ by
              by_contra! hci_ge
              have hci_ne : c i ≠ 0 := by omega
              have hc' : c ∈ oddPartitionTuples (2 * (n - k) + m) m :=
                (show 2 * n - 2 * k = 2 * (n - k) by omega) ▸ hc
              have hi3 : 3 ≤ i := ((oddPartitionTuples_zero_one_bound hc' hc1).1 i hci_ne).1
              have hi_mem : i ∈ (Finset.Icc 1 (2 * n - 2 * k + 1)).erase p := Finset.mem_erase.mpr
                ⟨hip,
                  oddPartition_support_subset_Icc hkn hc hc1 (Finsupp.mem_support_iff.mpr hci_ne)⟩
              have hle_M : i * c i ≤ M :=
                hsum_M ▸ Finset.single_le_sum (f := fun j ↦ j * c j)
                  (fun _ _ ↦ Nat.zero_le _) hi_mem
              have := Nat.mul_le_mul hi3 hci_ge
              omega
            have hdvd17 := lem17_pow_dvd hp hp1 hy hk hkn hc hc1 hc_ge hc_lt
            have h1_le : 1 ≤ C₂ + padicValNat p (M !) := by
              rcases le_or_gt p M with hpM | hMp
              · have := le_padicValNat_of_pow_dvd hp (Nat.factorial_ne_zero M)
                  (pow_one p ▸ Nat.dvd_factorial hp.pos hpM)
                omega
              · have : 1 ≤ C₂ := one_le_carries_of_lt_pow hp (le_refl 1)
                  (by simpa using hMp) (by simpa using h2k_lt_p) (by simpa [hM_add] using hp_le_A)
                omega
            have hexp : Nat.padicCarries p A (p * c p) + β ≤
                Nat.padicCarries p A (p * c p) + C₂ + padicValNat p (M !) := by omega
            exact dvd_mul_of_dvd_right
              ((Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hexp)).trans hdvd17) _
        · have hβ2 : 2 ≤ β := by omega
          have hM_lt : M < p ^ β := by omega
          have h2k_div : γ ≤ 2 * k / p := lem18_div_ge hp hp1 (by omega : p ^ γ ≤ 2 * k)
          have hC₂_ge : 1 ≤ C₂ := one_le_carries_of_lt_pow hp hβ_pos hM_lt
            (by rwa [← hγ1_eq_β]) (by omega)
          have hd := neg_half_le_digit_defect hp (by omega) M
          refine pow_carries_add_dvd_of_rat_lt hp hp1 hy hk hkn hc hc1 ?_
          have h1 : (γ : ℚ) ≤ ((2 * k / p : ℕ) : ℚ) := by exact_mod_cast h2k_div
          have h2 : (1 : ℚ) ≤ (C₂ : ℚ) := by exact_mod_cast hC₂_ge
          have h3 : (β : ℚ) = (γ : ℚ) + 1 := by exact_mod_cast hγ1_eq_β.symm
          linarith
    · have h2k_div : β ≤ 2 * k / p :=
        lem18_div_ge hp hp1 (by rw [← hγ_eq_β]; omega : p ^ β ≤ 2 * k)
      have hd := neg_half_le_digit_defect hp (by omega) M
      refine pow_carries_add_dvd_of_rat_lt hp hp1 hy hk hkn hc hc1 ?_
      have h1 : (β : ℚ) ≤ ((2 * k / p : ℕ) : ℚ) := by exact_mod_cast h2k_div
      have h2 : (0 : ℚ) ≤ (C₂ : ℚ) := Nat.cast_nonneg _
      linarith

private lemma padicValInt_prime_pow {p : ℕ} [Fact p.Prime] :
    ∀ r : ℕ, padicValInt p ((p : ℤ) ^ r) = r
  | 0 => by simp
  | r + 1 => by
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
    rw [pow_succ, padicValInt.mul (pow_ne_zero r hp_ne) hp_ne, padicValInt_prime_pow r,
      padicValInt_self]

/-- Valuation form of the shifted maximum-valuation lower bound: when
`romikRInvUnsignedTerm y n k m c` is nonzero,
`modOneFourMaxBound p n m c ≤ 2 * k / p + padicValInt p (romikRInvUnsignedTerm y n k m c)`. -/
theorem lem13_padicValInt_ge {p : ℕ} {y : ℕ → ℤ} {n k m : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m)
    (hc1 : c 1 = 0) (hnez : romikRInvUnsignedTerm y n k m c ≠ 0) :
    modOneFourMaxBound p n m c ≤ 2 * k / p + padicValInt p (romikRInvUnsignedTerm y n k m c) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pow_ne : ((p : ℤ) ^ (2 * k / p)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hdvd : (p : ℤ) ^ modOneFourMaxBound p n m c ∣
      (p : ℤ) ^ (2 * k / p) * romikRInvUnsignedTerm y n k m c := by
    simpa only [Nat.cast_pow] using lem13_pow_dvd hp hp1 hy hk hkn hc hc1
  have hle := ((padicValInt_dvd_iff _ _).mp hdvd).resolve_left (mul_ne_zero hp_pow_ne hnez)
  rwa [padicValInt.mul hp_pow_ne hnez, padicValInt_prime_pow] at hle

end MaxValuationBound

end Papers.arxiv_2304_11471

end
