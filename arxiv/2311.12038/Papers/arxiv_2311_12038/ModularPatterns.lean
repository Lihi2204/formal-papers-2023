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

public import Papers.arxiv_2311_12038.AscendingDescending
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Units

/-!
# Modular Arithmetic Patterns and Prime-Power Congruences (Sections 2.3–3.1)

This module formalizes Sections 2.3–2.4 and Section 3.1 of Kyo Jin Ihn,
*Modular Arithmetic Study on Ascending and Descending Operations Related with Collatz Conjecture
and Origin of the Operation* (`arXiv:2311.12038v1`):

1. **Modulo-6 congruence of first-generation odds (`Theorem 4`)**: if $m \equiv m_0 \pmod 6$,
   then the corresponding first-generation odds from an odd $x_0$ not divisible by $3$ satisfy
   $y_1 \equiv x_1 \pmod 6$; advancing the doubling count by $+2$ increments $x_1 \bmod 3$ by
   $+1$, yielding exact $1/3$ density of terminal multiples of $3$ and infinitely many terminal
   predecessors for every odd not divisible by $3$.
2. **Prime-power binomial congruences (`Theorem 5`)**: $(p + 1)^{p^n} \equiv 1 \pmod{p^{n+1}}$
   for every prime $p$ and $(p - 1)^{p^n} \equiv -1 \pmod{p^{n+1}}$ for every odd prime $p$.
3. **Mersenne and Wagstaff divisibilities (`Theorems 6 and 7`)**:
   $3^{n+1} \mid 2^{2 \cdot 3^n} - 1$, $3 \nmid 2^{3^n} - 1$, and $3^n \mid (2^{3^n} + 1)/3$.
4. **Geometric-product factorizations (`Theorem 8`)**:
   $\sum_{j=0}^{2^a - 1} x^j = \prod_{k=0}^{a-1} (x^{2^k} + 1)$ and
   $\sum_{j=0}^{m-1} x^{2^a j} = (\sum_{j=0}^{m-1} x^j)
   \prod_{k=0}^{a-1} \sum_{j=0}^{m-1} (-x^{2^k})^j$ for odd $m$.
5. **Higher modular congruence (`Theorem 9`)**:
   $m \equiv m_0 \pmod{2 \cdot 3^n}$ implies $y_1 \equiv x_1 \pmod{2 \cdot 3^n}$.

## Main declarations

- `theorem4_mod_six`, `ascendingStep_add_two_eq`, `card_multiple_of_three_first_gen`,
  `exists_infinite_terminal_predecessors`, `branching_total_sum`: Theorem 4 and Sections 2.3–2.4.
- `theorem5_prime_add_one_pow_congr`, `theorem5_odd_prime_sub_one_pow_congr`: Theorem 5.
- `theorem6_mersenne_divisibility`, `theorem7_wagstaff_divisibility`: Theorems 6 and 7.
- `theorem8_pow_two_geom_prod`, `theorem8_odd_block_geom_prod`: Theorem 8.
- `theorem9_mod_two_mul_three_pow`: Theorem 9.

## Source correspondence

- `main.tex` (`arXiv:2311.12038v1`):
  - Section 2.3, Theorem 4 (lines 235–247): `theorem4_mod_six`, `ascendingStep_add_two_eq`,
    `card_multiple_of_three_first_gen`, `exists_infinite_terminal_predecessors`.
  - Section 2.4 (lines 251–253): `branching_total_sum`.
  - Section 3.1, Theorem 5 (lines 258–262): `theorem5_prime_add_one_pow_congr`,
    `theorem5_odd_prime_sub_one_pow_congr`.
  - Section 3.1, Theorems 6–7 (lines 264–272): `theorem6_mersenne_divisibility`,
    `theorem7_wagstaff_divisibility`.
  - Section 3.1, Theorem 8 (lines 274–280): `theorem8_pow_two_geom_prod`,
    `theorem8_odd_block_geom_prod`.
  - Section 3.1, Theorem 9 (lines 282–286): `theorem9_mod_two_mul_three_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2311_12038

open Finset

/-- Decidability of `IsValidAscending m x` via `isValidAscending_iff`. -/
scoped instance instDecidableIsValidAscending (m x : ℕ) : Decidable (IsValidAscending m x) :=
  decidable_of_iff (x % 2 = 1 ∧ ¬ 3 ∣ x ∧ 1 ≤ m ∧ 2 ^ m * x ≡ 1 [MOD 3])
    (by rw [isValidAscending_iff, Nat.odd_iff])

/-- Helper transferring integer divisibility `(m : ℤ) ∣ (a : ℤ) - (b : ℤ)` to natural-number
divisibility `m ∣ a - b` when `b ≤ a`. -/
lemma nat_dvd_sub_of_int_dvd {m a b : ℕ} (hba : b ≤ a)
    (hdvd : (m : ℤ) ∣ (a : ℤ) - (b : ℤ)) : m ∣ a - b := by
  obtain ⟨c, hc⟩ := hdvd
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_mul] at hc
    have hab : a = b := by omega
    simp [hab]
  · have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast pos_of_ne_zero hm0
    have hc0 : 0 ≤ c := by
      by_contra hlt
      nlinarith
    refine ⟨c.toNat, ?_⟩
    zify [hba]
    rw [hc, Int.toNat_of_nonneg hc0]

/-! ### 1. Theorem 4 and Modulo-3 Density of Terminal Numbers (Sections 2.3–2.4) -/

/-- $2^{6k} \equiv 1 \pmod 9$ for every $k \in \mathbb{N}$. -/
theorem two_pow_six_mul_modEq_one (k : ℕ) : 2 ^ (6 * k) ≡ 1 [MOD 9] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 6 * (k + 1) = 6 * k + 6 by omega, pow_add]
    exact (ih.mul_right (2 ^ 6)).trans (by decide : 1 * 2 ^ 6 ≡ 1 [MOD 9])

/-- **Theorem 4**: for a positive odd integer $x_0$ not divisible by $3$ and $m_0 < 6$, if
$x_1 = \mathrm{asc}(m_0, x_0)$ and $y_1 = \mathrm{asc}(m, x_0)$ are valid ascending steps with
$m \equiv m_0 \pmod 6$, then $y_1 \equiv x_1 \pmod 6$. -/
theorem theorem4_mod_six {x₀ m₀ m : ℕ} (hm₀_lt : m₀ < 6)
    (hx₁ : IsValidAscending m₀ x₀) (hy₁ : IsValidAscending m x₀)
    (hmod : m ≡ m₀ [MOD 6]) :
    ascendingStep m x₀ ≡ ascendingStep m₀ x₀ [MOD 6] := by
  have hx₁_eq := three_mul_ascendingStep_add_one hx₁
  have hy₁_eq := three_mul_ascendingStep_add_one hy₁
  have hx₁_odd := odd_ascendingStep hx₁
  have hy₁_odd := odd_ascendingStep hy₁
  have hmod9 : 2 ^ m ≡ 2 ^ m₀ [MOD 9] := by
    have hm1 := hy₁.2.2.1
    obtain ⟨k, hk⟩ : ∃ k, m = m₀ + 6 * k :=
      ⟨(m - m₀) / 6, by rw [Nat.ModEq] at hmod; omega⟩
    rw [hk, pow_add]
    simpa using (two_pow_six_mul_modEq_one k).mul_left (2 ^ m₀)
  have hmul9 : 2 ^ m * x₀ ≡ 2 ^ m₀ * x₀ [MOD 9] := hmod9.mul_right x₀
  rw [Nat.ModEq] at hmul9 ⊢
  obtain ⟨a, ha⟩ := hx₁_odd
  obtain ⟨b, hb⟩ := hy₁_odd
  omega

/-- Increasing the doubling count by $2$ advances the generated odd by $+1$ modulo $3$:
$\mathrm{asc}(m + 2, x_0) = 4 \cdot \mathrm{asc}(m, x_0) + 1$. -/
theorem ascendingStep_add_two_eq {m x₀ : ℕ} (h : IsValidAscending m x₀) :
    ascendingStep (m + 2) x₀ = 4 * ascendingStep m x₀ + 1 := by
  have heq := three_mul_ascendingStep_add_one h
  rw [ascendingStep_def, pow_add]
  have hpos : 1 ≤ 2 ^ m * 2 ^ 2 * x₀ := by
    have := Nat.two_pow_pos m
    obtain ⟨k, rfl⟩ := h.1
    nlinarith
  apply Nat.div_eq_of_eq_mul_left (by omega : 0 < 3)
  rw [Nat.sub_eq_iff_eq_add hpos]
  linarith

/-- Modular shift by $+1 \pmod 3$ when increasing doublings by $2$. -/
theorem ascendingStep_add_two_modEq {m x₀ : ℕ} (h : IsValidAscending m x₀) :
    ascendingStep (m + 2) x₀ ≡ ascendingStep m x₀ + 1 [MOD 3] := by
  rw [ascendingStep_add_two_eq h, Nat.ModEq]
  omega

/-- Among $3k$ consecutive valid doubling counts $m_0, m_0 + 2, \dots, m_0 + 2(3k - 1)$,
exactly $k$ produce multiples of $3$ (exact ratio $1/3$). -/
theorem card_multiple_of_three_first_gen {m₀ x₀ : ℕ} (h : IsValidAscending m₀ x₀) (k : ℕ) :
    ((range (3 * k)).filter fun j ↦ 3 ∣ ascendingStep (m₀ + 2 * j) x₀).card = k := by
  have hm₀_pos : 1 ≤ m₀ := h.2.2.1
  have hstep : ∀ j : ℕ, ascendingStep (m₀ + 2 * (j + 1)) x₀ % 3 =
      (ascendingStep (m₀ + 2 * j) x₀ + 1) % 3 := by
    intro j
    have hvalid : IsValidAscending (m₀ + 2 * j) x₀ := by
      refine ⟨h.1, h.2.1, by omega, ?_⟩
      rw [show m₀ + 2 * j = 2 * j + m₀ by omega, pow_add, mul_assoc]
      exact ((two_pow_two_mul_modEq_one j).mul h.2.2.2).trans (by decide : 1 * 1 ≡ 1 [MOD 3])
    have h2 := ascendingStep_add_two_eq hvalid
    rw [show m₀ + 2 * (j + 1) = m₀ + 2 * j + 2 by omega, h2]
    omega
  have hmod : ∀ j : ℕ, ascendingStep (m₀ + 2 * j) x₀ % 3 =
      (ascendingStep m₀ x₀ + j) % 3 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hstep j]
      omega
  induction k with
  | zero => simp
  | succ k ih =>
    have hnot : ∀ x, 3 * k ≤ x →
        x ∉ (range (3 * k)).filter fun j ↦ 3 ∣ ascendingStep (m₀ + 2 * j) x₀ := by
      intro x hx hmem
      rw [mem_filter, mem_range] at hmem
      omega
    rw [show 3 * (k + 1) = ((3 * k + 1) + 1) + 1 by omega,
      range_add_one, range_add_one, range_add_one,
      filter_insert, filter_insert, filter_insert]
    have hd0 : (3 ∣ ascendingStep (m₀ + 2 * (3 * k)) x₀) ↔
        (ascendingStep m₀ x₀ + 3 * k) % 3 = 0 := by
      rw [Nat.dvd_iff_mod_eq_zero, hmod]
    have hd1 : (3 ∣ ascendingStep (m₀ + 2 * (3 * k + 1)) x₀) ↔
        (ascendingStep m₀ x₀ + (3 * k + 1)) % 3 = 0 := by
      rw [Nat.dvd_iff_mod_eq_zero, hmod]
    have hd2 : (3 ∣ ascendingStep (m₀ + 2 * (3 * k + 2)) x₀) ↔
        (ascendingStep m₀ x₀ + (3 * k + 2)) % 3 = 0 := by
      rw [Nat.dvd_iff_mod_eq_zero, hmod]
    have hrem : (ascendingStep m₀ x₀ + 3 * k) % 3 = 0 ∨
        (ascendingStep m₀ x₀ + 3 * k) % 3 = 1 ∨
        (ascendingStep m₀ x₀ + 3 * k) % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · have p0 : 3 ∣ ascendingStep (m₀ + 2 * (3 * k)) x₀ := hd0.mpr hr
      have p1 : ¬ 3 ∣ ascendingStep (m₀ + 2 * (3 * k + 1)) x₀ := by rw [hd1]; omega
      have p2 : ¬ 3 ∣ ascendingStep (m₀ + 2 * (3 * k + 2)) x₀ := by rw [hd2]; omega
      simp only [p0, p1, p2, ↓reduceIte]
      rw [card_insert_of_notMem (hnot (3 * k) (by omega)), ih]
    · have p0 : ¬ 3 ∣ ascendingStep (m₀ + 2 * (3 * k)) x₀ := by rw [hd0]; omega
      have p1 : ¬ 3 ∣ ascendingStep (m₀ + 2 * (3 * k + 1)) x₀ := by rw [hd1]; omega
      have p2 : 3 ∣ ascendingStep (m₀ + 2 * (3 * k + 2)) x₀ := hd2.mpr (by omega)
      simp only [p0, p1, p2, ↓reduceIte]
      rw [card_insert_of_notMem (hnot (3 * k + 2) (by omega)), ih]
    · have p0 : ¬ 3 ∣ ascendingStep (m₀ + 2 * (3 * k)) x₀ := by rw [hd0]; omega
      have p1 : 3 ∣ ascendingStep (m₀ + 2 * (3 * k + 1)) x₀ := hd1.mpr (by omega)
      have p2 : ¬ 3 ∣ ascendingStep (m₀ + 2 * (3 * k + 2)) x₀ := by rw [hd2]; omega
      simp only [p0, p1, p2, ↓reduceIte]
      rw [card_insert_of_notMem (hnot (3 * k + 1) (by omega)), ih]

/-- Every positive odd integer $y$ not divisible by $3$ is generated in one descending step from
arbitrarily large odd multiples of $3$ (terminal numbers). -/
theorem exists_infinite_terminal_predecessors {y : ℕ} (hy : Odd y) (h3 : ¬ 3 ∣ y) (B : ℕ) :
    ∃ x₁ : ℕ, B ≤ x₁ ∧ Odd x₁ ∧ 3 ∣ x₁ ∧ descendingStep x₁ = y := by
  have hy3 : y % 3 = 1 ∨ y % 3 = 2 := by omega
  obtain ⟨m₀, hm₀, hm₀_pos⟩ : ∃ m₀, IsValidAscending m₀ y ∧ 1 ≤ m₀ := by
    rcases hy3 with h1 | h2
    · exact ⟨2, ⟨hy, h3, by omega, theorem1_mod_one (x := y) (m := 1) h1⟩, by omega⟩
    · exact ⟨1, ⟨hy, h3, by omega, theorem1_mod_two (x := y) (m := 1) h2 (by omega)⟩, by omega⟩
  have hex : ∃ j < 3 * 1, 3 ∣ ascendingStep (m₀ + 2 * j) y := by
    have hc := card_multiple_of_three_first_gen hm₀ 1
    rw [mul_one] at hc
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hc]; omega)
    rw [mem_filter, mem_range] at hj
    exact ⟨j, hj.1, hj.2⟩
  obtain ⟨j, -, hj3⟩ := hex
  set m₁ := m₀ + 2 * j + 6 * (B + 1)
  have hvalid : IsValidAscending m₁ y := by
    refine ⟨hy, h3, by omega, ?_⟩
    have hsplit : m₁ = 2 * (j + 3 * (B + 1)) + m₀ := by omega
    rw [hsplit, pow_add, mul_assoc]
    exact ((two_pow_two_mul_modEq_one _).mul hm₀.2.2.2).trans (by decide : 1 * 1 ≡ 1 [MOD 3])
  have h3_m₁ : 3 ∣ ascendingStep m₁ y := by
    have h0valid : IsValidAscending (m₀ + 2 * j) y := by
      refine ⟨hy, h3, by omega, ?_⟩
      rw [show m₀ + 2 * j = 2 * j + m₀ by omega, pow_add, mul_assoc]
      exact ((two_pow_two_mul_modEq_one j).mul hm₀.2.2.2).trans (by decide : 1 * 1 ≡ 1 [MOD 3])
    have hmul9 : 2 ^ m₁ * y ≡ 2 ^ (m₀ + 2 * j) * y [MOD 9] := by
      rw [show m₁ = (m₀ + 2 * j) + 6 * (B + 1) by omega, pow_add, mul_assoc,
        mul_comm (2 ^ (6 * (B + 1))) y, ← mul_assoc]
      simpa using (two_pow_six_mul_modEq_one (B + 1)).mul_left (2 ^ (m₀ + 2 * j) * y)
    have heq1 := three_mul_ascendingStep_add_one hvalid
    have heq0 := three_mul_ascendingStep_add_one h0valid
    rw [Nat.ModEq] at hmul9
    omega
  refine ⟨ascendingStep m₁ y, ?_, odd_ascendingStep hvalid, h3_m₁,
    descendingStep_ascendingStep hvalid⟩
  have heq := three_mul_ascendingStep_add_one hvalid
  have hpow : 3 * B + 2 ≤ 2 ^ m₁ := by
    have hlt : m₁ < 2 ^ m₁ := Nat.lt_two_pow_self
    omega
  have hy1 : 1 ≤ y := by obtain ⟨k, rfl⟩ := hy; omega
  have hmul_le : (3 * B + 2) * 1 ≤ 2 ^ m₁ * y := Nat.mul_le_mul hpow hy1
  omega

/-- Section 2.4 branching geometric sum:
$(M - 1) \sum_{k=0}^{n} M^k + 1 = M^{n+1}$ for $M \ge 1$. -/
theorem branching_total_sum {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    (M - 1) * (∑ k ∈ range (n + 1), M ^ k) + 1 = M ^ (n + 1) := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hpow : 1 ≤ M ^ (n + 1) := Nat.one_le_pow _ _ hM
    zify [hM, hpow] at ih ⊢
    rw [pow_succ (M : ℤ)]
    linear_combination ih

/-! ### 2. Theorems 5, 6, 7, 8, and 9 (Section 3.1) -/

/-- Helper for Theorem 5: if $a \equiv 1 \pmod{p^{n+1}}$, then $a^p \equiv 1 \pmod{p^{n+2}}$. -/
private lemma pow_prime_modEq_one_of_modEq_one {p n : ℕ} {a : ℤ}
    (ha : a ≡ 1 [ZMOD (p ^ (n + 1) : ℤ)]) :
    a ^ p ≡ 1 [ZMOD (p ^ (n + 2) : ℤ)] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ha.symm
  have ha_eq : a = 1 + (p : ℤ) ^ (n + 1) * k := by linarith
  rw [ha_eq, add_pow, sum_range_succ]
  simp only [Nat.sub_self, pow_zero, one_pow, mul_one, one_mul, Nat.choose_self, Nat.cast_one]
  rw [Int.modEq_iff_dvd]
  suffices hdiv : ((p : ℤ) ^ (n + 2)) ∣
      ∑ x ∈ range p, ((p : ℤ) ^ (n + 1) * k) ^ (p - x) * (p.choose x : ℤ) by
    obtain ⟨c, hc⟩ := hdiv
    refine ⟨-c, ?_⟩
    linear_combination -hc
  refine Finset.dvd_sum fun x hx ↦ ?_
  have hx_lt : x < p := mem_range.mp hx
  by_cases hxp : x = p - 1
  · subst hxp
    have hsub1 : p - (p - 1) = 1 := by omega
    have hch : p.choose (p - 1) = p := by
      rw [← Nat.choose_symm (by omega : p - 1 ≤ p), Nat.sub_sub_self (by omega),
        Nat.choose_one_right]
    rw [hsub1, pow_one, hch]
    refine ⟨k, ?_⟩
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    ring
  · rw [mul_pow, mul_assoc]
    refine dvd_mul_of_dvd_left ?_ _
    rw [← pow_mul]
    have hexp_le : n + 2 ≤ (n + 1) * (p - x) :=
      calc
        n + 2 ≤ (n + 1) * 2 := by omega
        _ ≤ (n + 1) * (p - x) := Nat.mul_le_mul_left _ (by omega)
    exact pow_dvd_pow (p : ℤ) hexp_le

/-- **Theorem 5 (plus case, valid for every prime $p$ including $p = 2$)**:
$(p + 1)^{p^n} \equiv 1 \pmod{p^{n+1}}$ for all $n \in \mathbb{N}$. -/
theorem theorem5_prime_add_one_pow_congr (p n : ℕ) :
    ((p : ℤ) + 1) ^ (p ^ n) ≡ 1 [ZMOD (p ^ (n + 1) : ℤ)] := by
  induction n with
  | zero =>
    rw [pow_zero, pow_one, pow_one, Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  | succ n ih =>
    conv_lhs => rw [pow_succ, pow_mul]
    exact pow_prime_modEq_one_of_modEq_one ih

/-- **Theorem 5 (minus case for odd primes $p$)**:
$(p - 1)^{p^n} \equiv -1 \pmod{p^{n+1}}$ for every odd prime $p$ and $n \in \mathbb{N}$. -/
theorem theorem5_odd_prime_sub_one_pow_congr {p : ℕ} (hp : Odd p) (n : ℕ) :
    ((p : ℤ) - 1) ^ (p ^ n) ≡ -1 [ZMOD (p ^ (n + 1) : ℤ)] := by
  induction n with
  | zero =>
    rw [pow_zero, pow_one, pow_one, Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  | succ n ih =>
    conv_lhs => rw [pow_succ, pow_mul]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ih.symm
    have ha_eq : ((p : ℤ) - 1) ^ (p ^ n) = -1 + (p : ℤ) ^ (n + 1) * k := by linarith
    rw [ha_eq, add_pow, sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    rw [hp.neg_one_pow, Int.modEq_iff_dvd]
    suffices hdiv : ((p : ℤ) ^ (n + 2)) ∣
        ∑ x ∈ range p, (-1 : ℤ) ^ x * ((p : ℤ) ^ (n + 1) * k) ^ (p - x) *
          (p.choose x : ℤ) by
      obtain ⟨c, hc⟩ := hdiv
      refine ⟨-c, ?_⟩
      linear_combination -hc
    refine Finset.dvd_sum fun x hx ↦ ?_
    have hx_lt : x < p := mem_range.mp hx
    by_cases hxp : x = p - 1
    · subst hxp
      have hsub1 : p - (p - 1) = 1 := by omega
      have hch : p.choose (p - 1) = p := by
        rw [← Nat.choose_symm (by omega : p - 1 ≤ p), Nat.sub_sub_self (by omega),
          Nat.choose_one_right]
      rw [hsub1, pow_one, hch]
      refine ⟨(-1 : ℤ) ^ (p - 1) * k, ?_⟩
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
      ring
    · rw [mul_pow, mul_assoc, ← pow_mul]
      have hexp_le : n + 2 ≤ (n + 1) * (p - x) :=
        calc
          n + 2 ≤ (n + 1) * 2 := by omega
          _ ≤ (n + 1) * (p - x) := Nat.mul_le_mul_left _ (by omega)
      exact dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp_le) _) _) _

/-- **Theorem 6 (Mersenne divisibility)**: for every $n \in \mathbb{N}$,
$3^{n+1} \mid 2^{2 \cdot 3^n} - 1$ and $3 \nmid 2^{3^n} - 1$. -/
theorem theorem6_mersenne_divisibility (n : ℕ) :
    3 ^ (n + 1) ∣ 2 ^ (2 * 3 ^ n) - 1 ∧ ¬ 3 ∣ 2 ^ (3 ^ n) - 1 := by
  have hplus := theorem5_prime_add_one_pow_congr 3 n
  have hminus := theorem5_odd_prime_sub_one_pow_congr (by decide : Odd 3) n
  have h4 : ((3 : ℤ) + 1) ^ (3 ^ n) = (2 : ℤ) ^ (2 * 3 ^ n) := by
    rw [show (3 : ℤ) + 1 = 2 ^ 2 by norm_num, ← pow_mul]
  have h2 : ((3 : ℤ) - 1) ^ (3 ^ n) = (2 : ℤ) ^ (3 ^ n) := by norm_num
  rw [Nat.cast_ofNat] at hplus hminus
  rw [h4, Int.modEq_iff_dvd] at hplus
  rw [h2, Int.modEq_iff_dvd] at hminus
  have hpos1 : 1 ≤ 2 ^ (2 * 3 ^ n) := Nat.one_le_two_pow
  have hpos2 : 1 ≤ 2 ^ (3 ^ n) := Nat.one_le_two_pow
  have hdvd1 : 3 ^ (n + 1) ∣ 2 ^ (2 * 3 ^ n) - 1 := by
    refine nat_dvd_sub_of_int_dvd hpos1 ?_
    obtain ⟨c, hc⟩ := hplus
    exact ⟨-c, by push_cast; linarith⟩
  have hdvd_add : 3 ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 := by
    zify
    obtain ⟨c, hc⟩ := hminus
    exact ⟨-c, by linarith⟩
  have h3_add : 3 ∣ 2 ^ (3 ^ n) + 1 := dvd_trans (dvd_pow_self 3 (by omega)) hdvd_add
  refine ⟨hdvd1, ?_⟩
  omega

/-- **Theorem 7 (Wagstaff divisibility)**: for every $n \in \mathbb{N}$,
$3^{n+1} \mid 2^{3^n} + 1$, hence $3^n \mid (2^{3^n} + 1) / 3$. -/
theorem theorem7_wagstaff_divisibility (n : ℕ) :
    3 ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 ∧ 3 ^ n ∣ (2 ^ (3 ^ n) + 1) / 3 := by
  have hminus := theorem5_odd_prime_sub_one_pow_congr (by decide : Odd 3) n
  have h2 : ((3 : ℤ) - 1) ^ (3 ^ n) = (2 : ℤ) ^ (3 ^ n) := by norm_num
  rw [Nat.cast_ofNat] at hminus
  rw [h2, Int.modEq_iff_dvd] at hminus
  have hdvd : 3 ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 := by
    zify
    obtain ⟨c, hc⟩ := hminus
    exact ⟨-c, by linarith⟩
  refine ⟨hdvd, ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  rw [pow_succ', mul_assoc] at hk
  exact ⟨k, by rw [hk, Nat.mul_div_cancel_left _ (by omega)]⟩

/-- **Theorem 8 (first identity)**: for any $x$ in a commutative semiring and $a \in \mathbb{N}$,
$\sum_{j=0}^{2^a - 1} x^j = \prod_{k=0}^{a-1} (x^{2^k} + 1)$. -/
theorem theorem8_pow_two_geom_prod {R : Type*} [CommSemiring R] (x : R) (a : ℕ) :
    ∑ j ∈ range (2 ^ a), x ^ j = ∏ k ∈ range a, (x ^ (2 ^ k) + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', two_mul, sum_range_add, prod_range_succ, ← ih]
    have hshift : ∑ i ∈ range (2 ^ a), x ^ (2 ^ a + i) =
        x ^ (2 ^ a) * ∑ i ∈ range (2 ^ a), x ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ pow_add x (2 ^ a) i
    rw [hshift]
    ring

/-- Auxiliary identity for odd $m = 2r + 1$ in a commutative ring:
$(\sum_{j=0}^{2r} y^j)(\sum_{j=0}^{2r} (-y)^j) = \sum_{j=0}^{2r} y^{2j}$. -/
private lemma geom_mul_alt_geom_of_two_mul_add_one {R : Type*} [CommRing R] (y : R) (r : ℕ) :
    (∑ j ∈ range (2 * r + 1), y ^ j) * (∑ j ∈ range (2 * r + 1), (-y) ^ j) =
      ∑ j ∈ range (2 * r + 1), y ^ (2 * j) := by
  have htel1 : ∀ n : ℕ, (y - 1) * ∑ j ∈ range n, y ^ j = y ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  have htel2 : ∀ n : ℕ, (y + 1) * ∑ j ∈ range n, (-y) ^ j = 1 - (-y) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  induction r with
  | zero => simp
  | succ r ih =>
    set A := ∑ j ∈ range (2 * r + 1), y ^ j
    set B := ∑ j ∈ range (2 * r + 1), (-y) ^ j
    set u := y ^ (2 * r + 1)
    have hA : (y - 1) * A = u - 1 := htel1 (2 * r + 1)
    have hB : (y + 1) * B = u + 1 := by
      have h := htel2 (2 * r + 1)
      have hneg : (-y) ^ (2 * r + 1) = -u := Odd.neg_pow ⟨r, rfl⟩ y
      rw [hneg] at h
      linear_combination h
    have hLHS1 : ∑ j ∈ range (2 * (r + 1) + 1), y ^ j = A + u + y * u := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by omega,
        sum_range_succ, sum_range_succ]
      simp only [A, u, pow_succ']
    have hLHS2 : ∑ j ∈ range (2 * (r + 1) + 1), (-y) ^ j = B - u + y * u := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by omega,
        sum_range_succ, sum_range_succ]
      have hneg1 : (-y) ^ (2 * r + 1) = -u := Odd.neg_pow ⟨r, rfl⟩ y
      have hneg2 : (-y) ^ (2 * r + 1 + 1) = y * u := by
        rw [pow_succ', hneg1]
        ring
      simp only [B, hneg1, hneg2]
      ring
    have hRHS : ∑ j ∈ range (2 * (r + 1) + 1), y ^ (2 * j) =
        (∑ j ∈ range (2 * r + 1), y ^ (2 * j)) + u ^ 2 + y ^ 2 * u ^ 2 := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by omega,
        sum_range_succ, sum_range_succ]
      have hy41 : y ^ (2 * (2 * r + 1)) = u ^ 2 := by
        rw [show 2 * (2 * r + 1) = (2 * r + 1) + (2 * r + 1) by omega, pow_add]
        ring
      have hy42 : y ^ (2 * (2 * r + 1 + 1)) = y ^ 2 * u ^ 2 := by
        rw [show 2 * (2 * r + 1 + 1) = (2 * r + 1) + (2 * r + 1) + 2 by omega,
          pow_add, pow_add]
        ring
      rw [hy41, hy42]
    rw [hLHS1, hLHS2, hRHS, ← ih]
    linear_combination u * hA + u * hB

/-- **Theorem 8 (second identity)**: for any $x$ in a commutative ring, odd $m$, and
$a \in \mathbb{N}$,
$\sum_{j=0}^{m-1} x^{2^a j} = (\sum_{j=0}^{m-1} x^j)
\prod_{k=0}^{a-1} \sum_{j=0}^{m-1} (-x^{2^k})^j$. -/
theorem theorem8_odd_block_geom_prod {R : Type*} [CommRing R] (x : R) {m : ℕ} (hm : Odd m)
    (a : ℕ) :
    ∑ j ∈ range m, x ^ (2 ^ a * j) =
      (∑ j ∈ range m, x ^ j) * ∏ k ∈ range a, ∑ j ∈ range m, (-x ^ (2 ^ k)) ^ j := by
  obtain ⟨r, rfl⟩ := hm
  induction a with
  | zero => simp
  | succ a ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih]
    have hstep := geom_mul_alt_geom_of_two_mul_add_one (x ^ (2 ^ a)) r
    have hlhs : ∑ j ∈ range (2 * r + 1), (x ^ (2 ^ a)) ^ (2 * j) =
        ∑ j ∈ range (2 * r + 1), x ^ (2 ^ (a + 1) * j) := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← pow_mul, pow_succ', mul_assoc, mul_left_comm]
    have hrhs : ∑ j ∈ range (2 * r + 1), (x ^ (2 ^ a)) ^ j =
        ∑ j ∈ range (2 * r + 1), x ^ (2 ^ a * j) := by
      refine sum_congr rfl fun j _ ↦ by rw [← pow_mul]
    rw [← hlhs, ← hrhs]
    exact hstep.symm

/-- **Theorem 9**: for a positive odd integer $x_0$ not divisible by $3$, if
$x_1 = \mathrm{asc}(m_0, x_0)$ and $y_1 = \mathrm{asc}(m, x_0)$ are valid ascending steps with
$m \equiv m_0 \pmod{2 \cdot 3^n}$, then $y_1 \equiv x_1 \pmod{2 \cdot 3^n}$. -/
theorem theorem9_mod_two_mul_three_pow {x₀ m₀ m : ℕ} (n : ℕ)
    (hx₁ : IsValidAscending m₀ x₀) (hy₁ : IsValidAscending m x₀)
    (hmod : m ≡ m₀ [MOD 2 * 3 ^ n]) :
    ascendingStep m x₀ ≡ ascendingStep m₀ x₀ [MOD 2 * 3 ^ n] := by
  have hx₁_eq := three_mul_ascendingStep_add_one hx₁
  have hy₁_eq := three_mul_ascendingStep_add_one hy₁
  have hx₁_odd := odd_ascendingStep hx₁
  have hy₁_odd := odd_ascendingStep hy₁
  have hdvd3 := (theorem6_mersenne_divisibility n).1
  have h1_z : (2 : ℤ) ^ (2 * 3 ^ n) ≡ 1 [ZMOD ((3 ^ (n + 1) : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hpos : 1 ≤ 2 ^ (2 * 3 ^ n) := Nat.one_le_two_pow
    obtain ⟨c, hc⟩ := hdvd3
    refine ⟨-(c : ℤ), ?_⟩
    zify [hpos] at hc
    push_cast
    linear_combination -hc
  have hpow_step : ∀ k : ℕ, (2 : ℤ) ^ (2 * 3 ^ n * k) ≡ 1 [ZMOD ((3 ^ (n + 1) : ℕ) : ℤ)] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [show 2 * 3 ^ n * (k + 1) = 2 * 3 ^ n * k + 2 * 3 ^ n by ring, pow_add]
      simpa using ih.mul h1_z
  have hmod3_z : (2 : ℤ) ^ m ≡ (2 : ℤ) ^ m₀ [ZMOD ((3 ^ (n + 1) : ℕ) : ℤ)] := by
    rcases le_total m₀ m with hle | hle
    · obtain ⟨k, hk⟩ : ∃ k, m = m₀ + 2 * 3 ^ n * k := by
        obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
        exact ⟨k, by omega⟩
      conv_lhs => rw [hk, pow_add]
      simpa using (hpow_step k).mul_left ((2 : ℤ) ^ m₀)
    · obtain ⟨k, hk⟩ : ∃ k, m₀ = m + 2 * 3 ^ n * k := by
        obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
        exact ⟨k, by omega⟩
      conv_rhs => rw [hk, pow_add]
      simpa using ((hpow_step k).mul_left ((2 : ℤ) ^ m)).symm
  have hmul3_z : (2 : ℤ) ^ m * (x₀ : ℤ) ≡ (2 : ℤ) ^ m₀ * (x₀ : ℤ)
      [ZMOD ((3 ^ (n + 1) : ℕ) : ℤ)] :=
    hmod3_z.mul_right (x₀ : ℤ)
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmul3_z
  have h3_dvd_z : ((3 ^ n : ℕ) : ℤ) ∣ (ascendingStep m₀ x₀ : ℤ) - (ascendingStep m x₀ : ℤ) := by
    refine ⟨c, mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) ?_⟩
    zify at hx₁_eq hy₁_eq
    calc
      3 * ((ascendingStep m₀ x₀ : ℤ) - (ascendingStep m x₀ : ℤ)) =
          (2 : ℤ) ^ m₀ * (x₀ : ℤ) - (2 : ℤ) ^ m * (x₀ : ℤ) := by linarith
      _ = ((3 ^ (n + 1) : ℕ) : ℤ) * c := hc
      _ = 3 * (((3 ^ n : ℕ) : ℤ) * c) := by push_cast; rw [pow_succ']; ring
  have h2_dvd_z : (2 : ℤ) ∣ (ascendingStep m₀ x₀ : ℤ) - (ascendingStep m x₀ : ℤ) := by
    obtain ⟨a, ha⟩ := hx₁_odd
    obtain ⟨b, hb⟩ := hy₁_odd
    exact ⟨(a : ℤ) - (b : ℤ), by omega⟩
  have hcop : IsCoprime (2 : ℤ) ((3 ^ n : ℕ) : ℤ) := by
    exact_mod_cast (by decide : Nat.Coprime 2 3).pow_right n
  have h23_dvd_z : ((2 * 3 ^ n : ℕ) : ℤ) ∣
      (ascendingStep m₀ x₀ : ℤ) - (ascendingStep m x₀ : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact hcop.mul_dvd h2_dvd_z h3_dvd_z
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  exact h23_dvd_z

end Papers.arxiv_2311_12038
