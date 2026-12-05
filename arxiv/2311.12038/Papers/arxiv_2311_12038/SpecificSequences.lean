module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyo Jin Ihn, "Modular Arithmetic Study on
   Ascending and Descending Operations Related with Collatz Conjecture", arXiv:2311.12038 (v1),
   https://arxiv.org/abs/2311.12038v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12038.PrimitiveSequences

/-!
# Specific Consecutive Descending Operations (Section 4)

This module formalizes Section 4 of Kyo Jin Ihn,
*Modular Arithmetic Study on Ascending and Descending Operations Related with Collatz Conjecture
and Origin of the Operation* (`arXiv:2311.12038v1`):

1. **Growth vs. contraction threshold (Section 4.1)**: one descending step strictly increases
   $x_k$ when $\nu_2(3x_k + 1) = 1$, and strictly decreases $x_k > 1$ when
   $\nu_2(3x_k + 1) \ge 2$.
2. **One-halving descending families (Section 4.1)**:
   $x_k = -1 + 2^{k+1} 3^{n - k} j$ ($0 \le k \le n$, $j \ge 1$) satisfies
   $\mathrm{desc}(x_k) = x_{k-1}$ with $\nu_2(3x_k + 1) = 1$; for $m_0 = 3^n(2h - 1) + 1$, the
   first-generation odd $x_1 = (2^{m_0} - 1)/3$ lies in the $k = 0$ progression, yielding
   arbitrarily long $1$-halving chains terminating in $1$ after $m_0$ final halvings, including
   the paper's $h = 1$ examples for $n = 1, 2, 3$.
3. **Two-halving descending families (Section 4.2)**:
   $x_k = 1 + 2^{2k+1} 3^{n - k} j$ ($0 \le k \le n$, $j \ge 0$) satisfies
   $\mathrm{desc}(x_k) = x_{k-1}$ with $\nu_2(3x_k + 1) = 2$; for $m_0 = 2(3^n h + 1)$, the
   first-generation odd $x_1 = (2^{m_0} - 1)/3 = \sum_{i=0}^{3^n h} 4^i$ lies in the $k = 0$
   progression, yielding arbitrarily long $2$-halving chains terminating in $1$, including the
   paper's $h = 1$ examples for $n = 0, 1, 2$.

## Main declarations

- `descendingStep_gt_of_halvingCount_eq_one`, `descendingStep_lt_of_two_le_halvingCount`:
  growth/shrinkage threshold by halving count.
- `oneHalvingTerm`, `odd_oneHalvingTerm`, `halvingCount_and_descendingStep_oneHalvingTerm`,
  `iterate_descendingStep_oneHalvingTerm`, `oneHalving_origin_connection`,
  `oneHalving_examples_h_eq_one`: Section 4.1 one-halving families and examples.
- `twoHalvingTerm`, `odd_twoHalvingTerm`, `halvingCount_and_descendingStep_twoHalvingTerm`,
  `iterate_descendingStep_twoHalvingTerm`, `twoHalving_origin_connection`,
  `twoHalving_examples_h_eq_one`: Section 4.2 two-halving families and examples.

## Source correspondence

- `main.tex` (`arXiv:2311.12038v1`):
  - Section 4.1 (lines 313–327): `descendingStep_gt_of_halvingCount_eq_one`,
    `descendingStep_lt_of_two_le_halvingCount`, `oneHalvingTerm`,
    `halvingCount_and_descendingStep_oneHalvingTerm`, `iterate_descendingStep_oneHalvingTerm`,
    `oneHalving_origin_connection`, `oneHalving_examples_h_eq_one`.
  - Section 4.2 (lines 331–341): `twoHalvingTerm`,
    `halvingCount_and_descendingStep_twoHalvingTerm`, `iterate_descendingStep_twoHalvingTerm`,
    `twoHalving_origin_connection`, `twoHalving_examples_h_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_12038

open Finset

/-! ### 1. Growth vs. Contraction Threshold -/

/-- When $\nu_2(3x + 1) = 1$, a descending step strictly increases $x$: $\mathrm{desc}(x) > x$. -/
theorem descendingStep_gt_of_halvingCount_eq_one {x : ℕ} (hm : halvingCount x = 1) :
    x < descendingStep x := by
  have h := two_pow_halvingCount_mul_descendingStep x
  rw [hm, pow_one] at h
  omega

/-- When $\nu_2(3x + 1) \ge 2$ and $x > 1$, a descending step strictly decreases $x$:
$\mathrm{desc}(x) < x$. -/
theorem descendingStep_lt_of_two_le_halvingCount {x : ℕ} (hx : 1 < x)
    (hm : 2 ≤ halvingCount x) :
    descendingStep x < x := by
  have h := two_pow_halvingCount_mul_descendingStep x
  have hpow : 4 ≤ 2 ^ halvingCount x := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ halvingCount x := Nat.pow_le_pow_right (by omega) hm
  have hd_pos : 1 ≤ descendingStep x := descendingStep_pos x
  nlinarith

/-! ### 2. Section 4.1: Descending Operations with One Halving Operation -/

/-- Closed-form $k$-th term $x_k = -1 + 2^{k+1} 3^{n - k} j$ of an $n$-step one-halving
descending sequence. -/
def oneHalvingTerm (n j k : ℕ) : ℕ :=
  2 ^ (k + 1) * 3 ^ (n - k) * j - 1

/-- Definitional unfolding of `oneHalvingTerm`. -/
lemma oneHalvingTerm_def (n j k : ℕ) :
    oneHalvingTerm n j k = 2 ^ (k + 1) * 3 ^ (n - k) * j - 1 :=
  rfl

/-- Every term `oneHalvingTerm n j k` ($j \ge 1$) is odd. -/
theorem odd_oneHalvingTerm (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    Odd (oneHalvingTerm n j k) := by
  rw [oneHalvingTerm_def, pow_succ', mul_assoc, mul_assoc]
  have hpos : 1 ≤ 2 ^ k * (3 ^ (n - k) * j) :=
    Nat.mul_pos (Nat.two_pow_pos k) (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) hj)
  refine ⟨2 ^ k * (3 ^ (n - k) * j) - 1, ?_⟩
  omega

/-- Congruence $x_k \equiv -1 \pmod{2^{k+1} 3^{n - k}}$ for `oneHalvingTerm`. -/
theorem oneHalvingTerm_add_one_dvd (n j k : ℕ) (hj : 1 ≤ j) :
    2 ^ (k + 1) * 3 ^ (n - k) ∣ oneHalvingTerm n j k + 1 := by
  rw [oneHalvingTerm_def]
  have hpos : 1 ≤ 2 ^ (k + 1) * 3 ^ (n - k) * j :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.one_le_pow _ _ (by omega))) hj
  rw [Nat.sub_add_cancel hpos]
  exact dvd_mul_right _ j

/-- One-step recurrence for `oneHalvingTerm`: for $j \ge 1$ and $1 \le k \le n$,
$\nu_2(3 x_k + 1) = 1$ and $\mathrm{desc}(x_k) = x_{k-1}$. -/
theorem halvingCount_and_descendingStep_oneHalvingTerm {n j k : ℕ} (hj : 1 ≤ j)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    halvingCount (oneHalvingTerm n j k) = 1 ∧
      descendingStep (oneHalvingTerm n j k) = oneHalvingTerm n j (k - 1) := by
  have hodd_prev := odd_oneHalvingTerm n hj (k - 1)
  have hexp_k : k = (k - 1) + 1 := by omega
  have hexp_nk : n - (k - 1) = (n - k) + 1 := by omega
  have hpos_k : 1 ≤ 2 ^ (k + 1) * 3 ^ (n - k) * j :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.one_le_pow _ _ (by omega))) hj
  have hpos_prev : 1 ≤ 2 ^ (k - 1 + 1) * 3 ^ (n - (k - 1)) * j :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.one_le_pow _ _ (by omega))) hj
  have hmul : 2 ^ 1 * oneHalvingTerm n j (k - 1) = 3 * oneHalvingTerm n j k + 1 := by
    simp only [oneHalvingTerm_def]
    zify [hpos_k, hpos_prev]
    have h2 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ (k - 1 + 1) := by
      conv_lhs => rw [hexp_k, pow_succ']
    have h3 : (3 : ℤ) ^ (n - (k - 1)) = 3 * (3 : ℤ) ^ (n - k) := by
      rw [hexp_nk, pow_succ']
    rw [h2, h3]
    ring
  exact (descendingStep_unique hodd_prev hmul).imp Eq.symm Eq.symm

/-- Iterated $k$-step descent along `oneHalvingTerm`:
$\mathrm{desc}^k(x_n) = x_{n - k}$ for all $k \le n$. -/
theorem iterate_descendingStep_oneHalvingTerm {n j : ℕ} (hj : 1 ≤ j) {k : ℕ} (hk : k ≤ n) :
    descendingStep^[k] (oneHalvingTerm n j n) = oneHalvingTerm n j (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hstep := (halvingCount_and_descendingStep_oneHalvingTerm hj (by omega : 1 ≤ n - k)
      (by omega : n - k ≤ n)).2
    have hsub : n - k - 1 = n - (k + 1) := by omega
    rwa [hsub] at hstep

/-- **Section 4.1 connection to origin $1$**: for $n \in \mathbb{N}$ and $h \ge 1$, with
$m_0 = 3^n(2h - 1) + 1$, the first-generation odd $x_1 = \mathrm{asc}(m_0, 1)$ satisfies
$x_1 = -1 + 2 \cdot 3^n j$ for some $j \ge 1$, so $x_{n+1} = -1 + 2^{n+1} j$ descends via
$n$ one-halving steps to $x_1$ and in $n + 1$ steps to $1$, with $\nu_2(3 x_1 + 1) = m_0$. -/
theorem oneHalving_origin_connection (n : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    let m₀ := 3 ^ n * (2 * h - 1) + 1
    ∃ j : ℕ, 1 ≤ j ∧
      ascendingStep m₀ 1 = oneHalvingTerm n j 0 ∧
      descendingStep^[n] (oneHalvingTerm n j n) = ascendingStep m₀ 1 ∧
      descendingStep^[n + 1] (oneHalvingTerm n j n) = 1 ∧
      halvingCount (ascendingStep m₀ 1) = m₀ := by
  intro m₀
  have h3odd : Odd (3 ^ n) := Odd.pow (by decide : Odd 3)
  have hodd_prod : Odd (3 ^ n * (2 * h - 1)) := h3odd.mul ⟨h - 1, by omega⟩
  have hm₀_even : Even m₀ := by
    obtain ⟨r, hr⟩ := hodd_prod
    exact ⟨r + 1, by omega⟩
  have hm₀_pos : 1 ≤ m₀ := by omega
  have hvalid : IsValidAscending m₀ 1 :=
    ⟨by decide, by decide, hm₀_pos, by
      obtain ⟨r, hr⟩ := hm₀_even
      rw [hr, ← two_mul]
      exact theorem1_mod_one (by decide : 1 ≡ 1 [MOD 3])⟩
  have h3x1 : 3 * ascendingStep m₀ 1 + 1 = 2 ^ m₀ := by
    simpa using three_mul_ascendingStep_add_one hvalid
  have hx1_odd : Odd (ascendingStep m₀ 1) := odd_ascendingStep hvalid
  have hwag : 3 ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 := (theorem7_wagstaff_divisibility n).1
  have hodd_exp : Odd (2 * h - 1) := ⟨h - 1, by omega⟩
  have hdvd_odd : 2 ^ (3 ^ n) + 1 ∣ 2 ^ (3 ^ n * (2 * h - 1)) + 1 := by
    rw [pow_mul]
    simpa using hodd_exp.nat_add_dvd_pow_add_pow (2 ^ (3 ^ n)) 1
  have hdvd_3n1 : 3 ^ (n + 1) ∣ 2 ^ (3 ^ n * (2 * h - 1)) + 1 := dvd_trans hwag hdvd_odd
  have hdvd_3n : 3 ^ n ∣ ascendingStep m₀ 1 + 1 := by
    have hmul2 : 3 * (ascendingStep m₀ 1 + 1) = 2 * (2 ^ (3 ^ n * (2 * h - 1)) + 1) := by
      have hm0_split : 2 ^ m₀ = 2 * 2 ^ (3 ^ n * (2 * h - 1)) := by
        simp only [m₀, pow_succ']
      omega
    obtain ⟨c, hc⟩ := hdvd_3n1
    rw [pow_succ', mul_assoc] at hc
    have h3_eq : ascendingStep m₀ 1 + 1 = 2 * (3 ^ n * c) := by omega
    exact ⟨2 * c, by linarith⟩
  have hdvd_2 : 2 ∣ ascendingStep m₀ 1 + 1 := by
    obtain ⟨r, hr⟩ := hx1_odd
    omega
  have hcop : Nat.Coprime 2 (3 ^ n) := (by decide : Nat.Coprime 2 3).pow_right n
  have hdvd_23 : 2 * 3 ^ n ∣ ascendingStep m₀ 1 + 1 :=
    hcop.mul_dvd_of_dvd_of_dvd hdvd_2 hdvd_3n
  obtain ⟨j, hj_eq⟩ := hdvd_23
  have hj_pos : 1 ≤ j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp at hj_eq
    · omega
  have hx1_term : ascendingStep m₀ 1 = oneHalvingTerm n j 0 := by
    simp only [oneHalvingTerm_def, zero_add, pow_one, Nat.sub_zero]
    omega
  refine ⟨j, hj_pos, hx1_term, ?_, ?_, halvingCount_ascendingStep hvalid⟩
  · rw [iterate_descendingStep_oneHalvingTerm hj_pos (le_refl n), Nat.sub_self, hx1_term]
  · rw [Function.iterate_succ_apply',
      iterate_descendingStep_oneHalvingTerm hj_pos (le_refl n), Nat.sub_self, ← hx1_term]
    exact descendingStep_ascendingStep hvalid

/-- **Section 4.1 numerical examples ($h = 1$, $n = 1, 2, 3$)**:
- $n = 1$: $3 \to [1] \to 5 \to [4] \to 1$,
- $n = 2$: $151 \to [1] \to 227 \to [1] \to 341 \to [10] \to 1$,
- $n = 3$: $26512143 \to [1] \to 39768215 \to [1] \to 59652323 \to [1] \to 89478485 \to [28] \to 1$.
-/
theorem oneHalving_examples_h_eq_one :
    (descendingStep 3 = 5 ∧ descendingStep 5 = 1) ∧
    (descendingStep 151 = 227 ∧ descendingStep 227 = 341 ∧ descendingStep 341 = 1) ∧
    (descendingStep 26512143 = 39768215 ∧ descendingStep 39768215 = 59652323 ∧
      descendingStep 59652323 = 89478485 ∧ descendingStep 89478485 = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (descendingStep_unique (x := 3) (m := 1) (by decide : Odd 5) (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 5) (m := 4) (by decide : Odd 1) (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 151) (m := 1) (by decide : Odd 227) (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 227) (m := 1) (by decide : Odd 341) (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 341) (m := 10) (by decide : Odd 1) (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 26512143) (m := 1) (by decide : Odd 39768215)
      (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 39768215) (m := 1) (by decide : Odd 59652323)
      (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 59652323) (m := 1) (by decide : Odd 89478485)
      (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 89478485) (m := 28) (by decide : Odd 1)
      (by norm_num)).2.symm

/-! ### 3. Section 4.2: Descending Operations with Two Halving Operations -/

/-- Closed-form $k$-th term $x_k = 1 + 2^{2k+1} 3^{n - k} j$ of an $n$-step two-halving
descending sequence. -/
def twoHalvingTerm (n j k : ℕ) : ℕ :=
  2 ^ (2 * k + 1) * 3 ^ (n - k) * j + 1

/-- Definitional unfolding of `twoHalvingTerm`. -/
lemma twoHalvingTerm_def (n j k : ℕ) :
    twoHalvingTerm n j k = 2 ^ (2 * k + 1) * 3 ^ (n - k) * j + 1 :=
  rfl

/-- Every term `twoHalvingTerm n j k` is odd. -/
theorem odd_twoHalvingTerm (n j k : ℕ) : Odd (twoHalvingTerm n j k) := by
  rw [twoHalvingTerm_def, pow_succ', mul_assoc, mul_assoc]
  exact ⟨2 ^ (2 * k) * (3 ^ (n - k) * j), by ring⟩

/-- One-step recurrence for `twoHalvingTerm`: for all $j \in \mathbb{N}$ and $1 \le k \le n$,
$\nu_2(3 x_k + 1) = 2$ and $\mathrm{desc}(x_k) = x_{k-1}$. -/
theorem halvingCount_and_descendingStep_twoHalvingTerm {n j k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    halvingCount (twoHalvingTerm n j k) = 2 ∧
      descendingStep (twoHalvingTerm n j k) = twoHalvingTerm n j (k - 1) := by
  have hodd_prev := odd_twoHalvingTerm n j (k - 1)
  have hexp_k : 2 * k + 1 = (2 * (k - 1) + 1) + 2 := by omega
  have hexp_nk : n - (k - 1) = (n - k) + 1 := by omega
  have hmul : 2 ^ 2 * twoHalvingTerm n j (k - 1) = 3 * twoHalvingTerm n j k + 1 := by
    simp only [twoHalvingTerm_def]
    have h2 : 2 ^ (2 * k + 1) = 4 * 2 ^ (2 * (k - 1) + 1) := by
      rw [hexp_k, pow_add]
      ring
    have h3 : 3 ^ (n - (k - 1)) = 3 * 3 ^ (n - k) := by
      rw [hexp_nk, pow_succ']
    rw [h2, h3]
    ring
  exact (descendingStep_unique hodd_prev hmul).imp Eq.symm Eq.symm

/-- Iterated $k$-step descent along `twoHalvingTerm`:
$\mathrm{desc}^k(x_n) = x_{n - k}$ for all $k \le n$. -/
theorem iterate_descendingStep_twoHalvingTerm (n j : ℕ) {k : ℕ} (hk : k ≤ n) :
    descendingStep^[k] (twoHalvingTerm n j n) = twoHalvingTerm n j (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hstep := (halvingCount_and_descendingStep_twoHalvingTerm (j := j) (by omega : 1 ≤ n - k)
      (by omega : n - k ≤ n)).2
    have hsub : n - k - 1 = n - (k + 1) := by omega
    rwa [hsub] at hstep

/-- **Section 4.2 connection to origin $1$**: for $n \in \mathbb{N}$ and $h \ge 1$, with
$m_0 = 2(3^n h + 1)$, the first-generation odd
$x_1 = \mathrm{asc}(m_0, 1) = \sum_{i=0}^{3^n h} 4^i$ satisfies $x_1 = 1 + 2 \cdot 3^n j$ for
some $j \ge 1$, so $x_{n+1} = 1 + 2^{2n+1} j$ descends via $n$ two-halving steps to $x_1$ and in
$n + 1$ steps to $1$, with $\nu_2(3 x_1 + 1) = m_0$. -/
theorem twoHalving_origin_connection (n : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    let m₀ := 2 * (3 ^ n * h + 1)
    ∃ j : ℕ, 1 ≤ j ∧
      ascendingStep m₀ 1 = twoHalvingTerm n j 0 ∧
      descendingStep^[n] (twoHalvingTerm n j n) = ascendingStep m₀ 1 ∧
      descendingStep^[n + 1] (twoHalvingTerm n j n) = 1 ∧
      halvingCount (ascendingStep m₀ 1) = m₀ := by
  intro m₀
  have hm₀_even : Even m₀ := ⟨3 ^ n * h + 1, by simp [m₀]; omega⟩
  have hm₀_pos : 1 ≤ m₀ := by omega
  have hvalid : IsValidAscending m₀ 1 :=
    ⟨by decide, by decide, hm₀_pos, theorem1_mod_one (by decide : 1 ≡ 1 [MOD 3])⟩
  have h3x1 : 3 * ascendingStep m₀ 1 + 1 = 2 ^ m₀ := by
    simpa using three_mul_ascendingStep_add_one hvalid
  have hx1_odd : Odd (ascendingStep m₀ 1) := odd_ascendingStep hvalid
  have hmer : 3 ^ (n + 1) ∣ 2 ^ (2 * 3 ^ n) - 1 := (theorem6_mersenne_divisibility n).1
  have hdvd_h : 2 ^ (2 * 3 ^ n) - 1 ∣ 2 ^ (2 * 3 ^ n * h) - 1 := by
    rw [pow_mul 2 (2 * 3 ^ n) h]
    simpa using Nat.sub_dvd_pow_sub_pow (2 ^ (2 * 3 ^ n)) 1 h
  have hdvd_3n1 : 3 ^ (n + 1) ∣ 2 ^ (2 * 3 ^ n * h) - 1 := dvd_trans hmer hdvd_h
  have hpos_pow : 1 ≤ 2 ^ (2 * 3 ^ n * h) := Nat.one_le_two_pow
  have hdvd_3n : 3 ^ n ∣ ascendingStep m₀ 1 - 1 := by
    have hmul4 : 3 * (ascendingStep m₀ 1 - 1) = 4 * (2 ^ (2 * 3 ^ n * h) - 1) := by
      have hm0_split : 2 ^ m₀ = 4 * 2 ^ (2 * 3 ^ n * h) := by
        simp only [m₀, show 2 * (3 ^ n * h + 1) = 2 + 2 * 3 ^ n * h by ring, pow_add]
        norm_num
      have hx1_ge1 : 1 ≤ ascendingStep m₀ 1 := by obtain ⟨r, hr⟩ := hx1_odd; omega
      omega
    obtain ⟨c, hc⟩ := hdvd_3n1
    rw [pow_succ', mul_assoc, ← mul_assoc 2] at hc
    have h3_eq : ascendingStep m₀ 1 - 1 = 4 * (3 ^ n * c) := by linarith
    exact ⟨4 * c, by linarith⟩
  have hdvd_2 : 2 ∣ ascendingStep m₀ 1 - 1 := by
    obtain ⟨r, hr⟩ := hx1_odd
    omega
  have hcop : Nat.Coprime 2 (3 ^ n) := (by decide : Nat.Coprime 2 3).pow_right n
  have hdvd_23 : 2 * 3 ^ n ∣ ascendingStep m₀ 1 - 1 :=
    hcop.mul_dvd_of_dvd_of_dvd hdvd_2 hdvd_3n
  obtain ⟨j, hj_eq⟩ := hdvd_23
  have hx1_ge1 : 1 ≤ ascendingStep m₀ 1 := by obtain ⟨r, hr⟩ := hx1_odd; omega
  have hj_pos : 1 ≤ j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp at hj_eq
      have h1_eq : ascendingStep m₀ 1 = 1 := by omega
      have hpow4 : 2 ^ m₀ = 4 := by omega
      have hm0_eq2 : m₀ = 2 := by
        have : 2 ^ m₀ = 2 ^ 2 := by simpa using hpow4
        exact Nat.pow_right_injective (by omega : 1 < 2) this
      have : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by omega)
      simp only [m₀] at hm0_eq2
      nlinarith
    · omega
  have hx1_term : ascendingStep m₀ 1 = twoHalvingTerm n j 0 := by
    simp only [twoHalvingTerm_def, mul_zero, zero_add, pow_one, Nat.sub_zero]
    omega
  refine ⟨j, hj_pos, hx1_term, ?_, ?_, halvingCount_ascendingStep hvalid⟩
  · rw [iterate_descendingStep_twoHalvingTerm n j (le_refl n), Nat.sub_self, hx1_term]
  · rw [Function.iterate_succ_apply',
      iterate_descendingStep_twoHalvingTerm n j (le_refl n), Nat.sub_self, ← hx1_term]
    exact descendingStep_ascendingStep hvalid

/-- **Section 4.2 numerical examples ($h = 1$, $n = 0, 1, 2$)**:
- $n = 0$: $1 \to [2] \to 1$,
- $n = 1$: $113 \to [2] \to 85 \to [8] \to 1$,
- $n = 2$: $621377 \to [2] \to 466033 \to [2] \to 349525 \to [20] \to 1$.
-/
theorem twoHalving_examples_h_eq_one :
    descendingStep 1 = 1 ∧
    (descendingStep 113 = 85 ∧ descendingStep 85 = 1) ∧
    (descendingStep 621377 = 466033 ∧ descendingStep 466033 = 349525 ∧
      descendingStep 349525 = 1) := by
  refine ⟨descendingStep_one, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact (descendingStep_unique (x := 113) (m := 2) (by decide : Odd 85) (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 85) (m := 8) (by decide : Odd 1) (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 621377) (m := 2) (by decide : Odd 466033)
      (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 466033) (m := 2) (by decide : Odd 349525)
      (by norm_num)).2.symm
  · exact (descendingStep_unique (x := 349525) (m := 20) (by decide : Odd 1)
      (by norm_num)).2.symm

end Papers.arxiv_2311_12038
