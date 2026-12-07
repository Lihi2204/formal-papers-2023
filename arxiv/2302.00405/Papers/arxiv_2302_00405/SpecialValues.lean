module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narad Rampersad, Jeffrey Shallit,
   "Rudin-Shapiro Sums Via Automata Theory and Logic", arXiv:2302.00405 (v3),
   https://arxiv.org/abs/2302.00405. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.RegularExpressions
public import Papers.arxiv_2302_00405.DyadicExtrema

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Special Values, Base-`4` Regular Languages, and Half-Block Extrema of `t(n)`

This module formalizes Section 6 (*Special values*) of Narad Rampersad and Jeffrey Shallit,
*Rudin-Shapiro Sums Via Automata Theory and Logic* (`arXiv:2302.00405v3`), under standard Lean
axioms:

1. **Dyadic special values** (`rssums3.tex:682-735`, Theorem 9 (a)–(l)): closed forms for
   $s(2^k)$, $s(2^k - 1)$, $s(2^k - 2)$, $s(3 \cdot 2^{2k} - 1)$, $s(3 \cdot 2^{2k + 1} - 1)$,
   $t(2^{2k})$, $t(2^{2k + 1})$, $t(2^{2k} - 1)$, $t(2^{2k + 1} - 1)$, $t(2^{2k} - 2)$,
   $t(2^{2k + 1} - 2)$, and $t(3 \cdot 2^k - 1)$.
2. **Base-$4$ regular-expression characterizations** (`rssums3.tex:739-788`, Theorem 10
   `\label{nullstellensatz}`, Theorem 11): $t(n) = 0 \iff (n)_4 \in 13^* \cup 2\{0, 2\}^* 13^*$
   (together with `IsLeast` and infinitude of zeros of $t$), and
   $s(n) = t(n) \iff n = 0 \vee (n)_4 \in 3^* \cup 1\{0, 1\}^* 03^*$.
3. **Half-block maxima of $t(n)$ and pseudo-square evaluations** (`rssums3.tex:792-874`, Theorem 12
   `\label{satz12}`, Theorem 13 (a1)–(e)): maxima of $t(n)$ on $[4^k, 2 \cdot 4^k - 1]$ and
   $[2 \cdot 4^k, 4^{k + 1} - 1]$, and closed forms including $t(2^{2k + 1} - 1 - 2 m(s)) = 2s$
   and $t(2^{2k + 2} - 1 - 2 m(s)) = 2^{k + 1} - 2s$ for $0 \le s < 2^k$.

## Main declarations

- `Papers.arxiv_2302_00405.rudinShapiroS_two_pow`,
  `Papers.arxiv_2302_00405.rudinShapiroS_two_pow_sub_one`,
  `Papers.arxiv_2302_00405.rudinShapiroS_two_pow_sub_two`,
  `Papers.arxiv_2302_00405.rudinShapiroT_three_mul_two_pow_sub_one`.
- `Papers.arxiv_2302_00405.rudinShapiroTZeroRegex`,
  `Papers.arxiv_2302_00405.rudinShapiroT_eq_zero_iff_mem_regex`,
  `Papers.arxiv_2302_00405.rudinShapiroSTEqualRegex`,
  `Papers.arxiv_2302_00405.rudinShapiroS_eq_rudinShapiroT_iff`.
- `Papers.arxiv_2302_00405.isGreatest_rudinShapiroT_first_half_Icc`,
  `Papers.arxiv_2302_00405.rudinShapiroT_eq_max_first_half_iff`,
  `Papers.arxiv_2302_00405.isGreatest_rudinShapiroT_second_half_Icc`,
  `Papers.arxiv_2302_00405.rudinShapiroT_eq_max_second_half_iff`.
- `Papers.arxiv_2302_00405.rudinShapiroT_two_pow_odd_sub_one_sub_two_mul_pseudoSquare`,
  `Papers.arxiv_2302_00405.rudinShapiroT_two_pow_even_succ_sub_one_sub_two_mul_pseudoSquare`,
  `Papers.arxiv_2302_00405.rudinShapiroT_two_mul_two_pow_even_succ_sub_one_div_three`.

## Source correspondence

- `rssums3.tex:682-735` (Theorem 9): `rudinShapiroS_two_pow`, `rudinShapiroS_two_pow_sub_one`,
  `rudinShapiroS_two_pow_sub_two`, `rudinShapiroS_three_mul_two_pow_even_sub_one`,
  `rudinShapiroS_three_mul_two_pow_odd_sub_one`, `rudinShapiroT_two_pow_even`,
  `rudinShapiroT_two_pow_odd`, `rudinShapiroT_two_pow_even_sub_one`,
  `rudinShapiroT_two_pow_odd_sub_one`, `rudinShapiroT_two_pow_even_sub_two`,
  `rudinShapiroT_two_pow_odd_sub_two`, `rudinShapiroT_three_mul_two_pow_sub_one`.
- `rssums3.tex:755-788` (Theorem 10 `\label{nullstellensatz}`, Theorem 11):
  `rudinShapiroTZeroRegex`, `rudinShapiroT_eq_zero_iff_mem_regex`, `isLeast_range_rudinShapiroT`,
  `infinite_rudinShapiroT_eq_zero`, `rudinShapiroSTEqualRegex`,
  `rudinShapiroS_eq_rudinShapiroT_iff`.
- `rssums3.tex:792-819` (Theorem 12 `\label{satz12}`): `three_dvd_two_pow_even_sub_one`,
  `isGreatest_rudinShapiroT_first_half_Icc`, `rudinShapiroT_eq_max_first_half_iff`,
  `isGreatest_rudinShapiroT_second_half_Icc`, `rudinShapiroT_eq_max_second_half_iff`.
- `rssums3.tex:838-874` (Theorem 13): `rudinShapiroS_four_mul_two_pow_even_sub_one_div_three`,
  `rudinShapiroS_two_pow_even_succ_sub_one`,
  `rudinShapiroT_five_mul_two_pow_even_sub_two_div_three`,
  `two_mul_pseudoSquare_le_two_pow_odd_sub_one`,
  `rudinShapiroT_two_pow_odd_sub_one_sub_two_mul_pseudoSquare`,
  `rudinShapiroT_two_pow_even_succ_sub_one_sub_two_mul_pseudoSquare`,
  `rudinShapiroT_rudinShapiroMaxArg`,
  `rudinShapiroT_two_mul_two_pow_even_succ_sub_one_div_three`.

## Formalization Notes

None in Section 6.
-/

public section

namespace Papers.arxiv_2302_00405

private lemma two_pow_ge_one (n : ℕ) : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
private lemma four_pow_ge_one (n : ℕ) : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
private lemma four_pow_eq_two_pow (k : ℕ) : 4 ^ k = 2 ^ (2 * k) := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
private lemma neg_one_pow_of_mod_two_eq_one {u : ℕ} (hu : u % 2 = 1) : (-1 : ℤ) ^ u = -1 := by
  obtain ⟨w, hw⟩ : ∃ w, u = 2 * w + 1 := ⟨u / 2, by omega⟩
  rw [hw, (odd_two_mul_add_one w).neg_one_pow]
private lemma rudinShapiro_two_vals :
    rudinShapiroS 2 = 3 ∧ rudinShapiroT 2 = 1 ∧ rudinShapiroS 3 = 2 ∧ rudinShapiroT 3 = 2 := by
  have ha2 : TauCeti.rudinShapiroSign 2 = 1 := by simpa using TauCeti.rudinShapiroSign_two_pow 1
  exact ⟨by rw [show (2 : ℕ) = 1 + 1 by rfl, rudinShapiroS_succ, rudinShapiroS_one, ha2]; norm_num,
    by rw [show (2 : ℕ) = 1 + 1 by rfl, rudinShapiroT_succ, rudinShapiroT_one, ha2]; norm_num,
    by rw [show (3 : ℕ) = 4 * 0 + 3 by rfl, rudinShapiroS_four_mul_add_three]; simp,
    by rw [show (3 : ℕ) = 4 * 0 + 3 by rfl, rudinShapiroT_four_mul_add_three]; simp⟩
private lemma rudinShapiro_four_to_seven :
    (rudinShapiroS 4 = 3 ∧ rudinShapiroT 4 = 3) ∧ (rudinShapiroS 5 = 4 ∧ rudinShapiroT 5 = 2) ∧
      (rudinShapiroS 6 = 3 ∧ rudinShapiroT 6 = 1) ∧
      (rudinShapiroS 7 = 4 ∧ rudinShapiroT 7 = 0) := by
  have h1 := TauCeti.rudinShapiroSign_one
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [show (4 : ℕ) = 4 * 1 by rfl, rudinShapiroS_four_mul, rudinShapiroS_one, h1]; norm_num
  · rw [show (4 : ℕ) = 4 * 1 by rfl, rudinShapiroT_four_mul (by decide), rudinShapiroT_zero, h1]
    norm_num
  · rw [show (5 : ℕ) = 4 * 1 + 1 by rfl, rudinShapiroS_four_mul_add_one, rudinShapiroS_one]; rfl
  · rw [show (5 : ℕ) = 4 * 1 + 1 by rfl, rudinShapiroT_four_mul_add_one (by decide)]; simp
  · rw [show (6 : ℕ) = 4 * 1 + 2 by rfl, rudinShapiroS_four_mul_add_two, rudinShapiroS_one, h1]
    norm_num
  · rw [show (6 : ℕ) = 4 * 1 + 2 by rfl, rudinShapiroT_four_mul_add_two (by decide)]; simp
  · rw [show (7 : ℕ) = 4 * 1 + 3 by rfl, rudinShapiroS_four_mul_add_three, rudinShapiroS_one]; rfl
  · rw [show (7 : ℕ) = 4 * 1 + 3 by rfl, rudinShapiroT_four_mul_add_three, rudinShapiroT_one]; rfl
private lemma three_mul_min_second_arg (k : ℕ) : 3 * ((5 * 4 ^ k - 2) / 3) = 5 * 4 ^ k - 2 :=
  Nat.mul_div_cancel' (three_dvd_five_mul_four_pow_sub_two k)
private lemma min_second_arg_succ (k : ℕ) :
    (5 * 4 ^ (k + 1) - 2) / 3 = 4 * ((5 * 4 ^ k - 2) / 3) + 2 := by
  have := three_mul_min_second_arg (k + 1); have := three_mul_min_second_arg k
  have := four_pow_ge_one k; have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
  omega
private lemma min_second_arg_parity_sign (k : ℕ) :
    (-1 : ℤ) ^ ((5 * 4 ^ k - 2) / 3) * TauCeti.rudinShapiroSign ((5 * 4 ^ k - 2) / 3) = -1 := by
  induction k with
  | zero => simp [TauCeti.rudinShapiroSign_one]
  | succ m ih =>
    rw [min_second_arg_succ]; set L := (5 * 4 ^ m - 2) / 3
    have hpow1 : (-1 : ℤ) ^ (4 * L + 2) = 1 := by
      rw [show 4 * L + 2 = 2 * (2 * L + 1) by ring, (even_two_mul (2 * L + 1)).neg_one_pow]
    have hsign : TauCeti.rudinShapiroSign (4 * L + 2) = -1 := by
      rw [show 4 * L + 2 = 2 * (2 * L + 1) by ring, TauCeti.rudinShapiroSign_two_mul,
        TauCeti.rudinShapiroSign_two_mul_add_one]; exact ih
    rw [hpow1, hsign]; norm_num
private lemma rudinShapiroMaxArg_zero : rudinShapiroMaxArg 0 = 2 := by
  rw [rudinShapiroMaxArg_def]; decide
private lemma rudinShapiroMaxArg_succ (k : ℕ) :
    rudinShapiroMaxArg (k + 1) = 4 * rudinShapiroMaxArg k + 2 := by
  have := three_mul_rudinShapiroMaxArg (k + 1); have := three_mul_rudinShapiroMaxArg k
  have := two_pow_ge_one (2 * k + 2); have : 2 ^ (2 * (k + 1) + 2) = 4 * 2 ^ (2 * k + 2) := by ring
  omega
private lemma rudinShapiroMaxArg_parity_sign (k : ℕ) :
    TauCeti.rudinShapiroSign (rudinShapiroMaxArg k) = 1 ∧
      (-1 : ℤ) ^ (rudinShapiroMaxArg k) = 1 := by
  induction k with
  | zero =>
    rw [rudinShapiroMaxArg_zero]; exact ⟨by simpa using TauCeti.rudinShapiroSign_two_pow 1, by rfl⟩
  | succ m ih =>
    rw [rudinShapiroMaxArg_succ, show 4 * rudinShapiroMaxArg m + 2 =
      2 * (2 * rudinShapiroMaxArg m + 1) by ring]
    exact ⟨by rw [TauCeti.rudinShapiroSign_two_mul, TauCeti.rudinShapiroSign_two_mul_add_one,
      ih.2, ih.1, one_mul], (even_two_mul _).neg_one_pow⟩

/-! ### Section 6: Special Values of `s` and `t` -/

private lemma neg_one_pow_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) : (-1 : ℤ) ^ (2 ^ m - 1) = -1 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have := two_pow_ge_one u; have : 2 ^ (u + 1) = 2 * 2 ^ u := by ring
  exact neg_one_pow_of_mod_two_eq_one (by omega)

private lemma rudinShapiroSign_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.rudinShapiroSign (2 ^ k - 1) = -(-1 : ℤ) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp [TauCeti.rudinShapiroSign_one]
  | succ m ih =>
    have := two_pow_ge_one (m + 1); have : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
    rw [show 2 ^ (m + 1 + 1) - 1 = 2 * (2 ^ (m + 1) - 1) + 1 by omega,
      TauCeti.rudinShapiroSign_two_mul_add_one, neg_one_pow_two_pow_sub_one (by omega), ih]; ring

private lemma rudinShapiroT_two_pow_sub_two_aux {m : ℕ} (hm : 2 ≤ m) :
    rudinShapiroT (2 ^ m - 2) = rudinShapiroT (2 ^ m - 1) - (-1 : ℤ) ^ m := by
  have : 4 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
  have hsucc := rudinShapiroT_succ (2 ^ m - 2)
  rw [show 2 ^ m - 2 + 1 = 2 ^ m - 1 by omega, neg_one_pow_two_pow_sub_one (by omega),
    rudinShapiroSign_two_pow_sub_one (by omega)] at hsucc; linarith

/-- Special value $s(2^k) = 2^{\lfloor (k + 1) / 2 \rfloor} + 1$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroS_two_pow (k : ℕ) : rudinShapiroS (2 ^ k) = (2 : ℤ) ^ ((k + 1) / 2) + 1 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show (2 * m + 1) / 2 = m by omega]; rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simpa [add_comm] using
        rudinShapiroS_add_two_pow_even_low (n := 0) (Nat.one_le_iff_ne_zero.mpr hm0) (by omega)
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    simpa [add_comm] using rudinShapiroS_add_two_pow_odd_low (k := m) (n := 0) (by omega)

/-- Special value $s(2^k - 1) = 2^{\lfloor (k + 1) / 2 \rfloor}$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroS_two_pow_sub_one (k : ℕ) :
    rudinShapiroS (2 ^ k - 1) = (2 : ℤ) ^ ((k + 1) / 2) := by
  have := two_pow_ge_one k; have hsucc := rudinShapiroS_succ (2 ^ k - 1)
  rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega, rudinShapiroS_two_pow,
    TauCeti.rudinShapiroSign_two_pow] at hsucc; linarith

/-- Special value $s(2^k - 2) = 2^{\lfloor (k + 1) / 2 \rfloor} + (-1)^k$ for $k \ge 1$. -/
theorem rudinShapiroS_two_pow_sub_two {k : ℕ} (hk : 1 ≤ k) :
    rudinShapiroS (2 ^ k - 2) = (2 : ℤ) ^ ((k + 1) / 2) + (-1 : ℤ) ^ k := by
  have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  have hsucc := rudinShapiroS_succ (2 ^ k - 2)
  rw [show 2 ^ k - 2 + 1 = 2 ^ k - 1 by omega, rudinShapiroS_two_pow_sub_one,
    rudinShapiroSign_two_pow_sub_one hk] at hsucc; linarith

/-- Special value $s(3 \cdot 2^{2k} - 1) = 3 \cdot 2^k$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroS_three_mul_two_pow_even_sub_one (k : ℕ) :
    rudinShapiroS (3 * 2 ^ (2 * k) - 1) = 3 * (2 : ℤ) ^ k := by
  have := two_pow_ge_one (2 * k); have : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by ring
  rw [show 3 * 2 ^ (2 * k) - 1 = (2 ^ (2 * k) - 1) + 2 ^ (2 * k + 1) by omega,
    rudinShapiroS_add_two_pow_odd_low le_rfl, rudinShapiroS_two_pow_sub_one,
    show (2 * k + 1) / 2 = k by omega]; ring

/-- Special value $s(3 \cdot 2^{2k + 1} - 1) = 2^{k + 2}$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroS_three_mul_two_pow_odd_sub_one (k : ℕ) :
    rudinShapiroS (3 * 2 ^ (2 * k + 1) - 1) = (2 : ℤ) ^ (k + 2) := by
  have := two_pow_ge_one (2 * k + 1); have : 2 ^ (2 * (k + 1)) = 2 * 2 ^ (2 * k + 1) := by ring
  rw [show 3 * 2 ^ (2 * k + 1) - 1 = (2 ^ (2 * k + 1) - 1) + 2 ^ (2 * (k + 1)) by omega,
    rudinShapiroS_add_two_pow_even_low (k := k + 1) (by omega)
      (by rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]),
    rudinShapiroS_two_pow_sub_one, show (2 * k + 1 + 1) / 2 = k + 1 by omega]; ring

/-- Special value $t(2^{2k}) = 2^k + 1$ for $k \ge 1$. -/
theorem rudinShapiroT_two_pow_even {k : ℕ} (hk : 1 ≤ k) :
    rudinShapiroT (2 ^ (2 * k)) = (2 : ℤ) ^ k + 1 := by
  simpa [add_comm] using
    rudinShapiroT_add_two_pow_even_low (n := 0) hk (Nat.pos_of_ne_zero (by positivity))

/-- Special value $t(2^{2k + 1}) = 1$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroT_two_pow_odd (k : ℕ) : rudinShapiroT (2 ^ (2 * k + 1)) = 1 := by
  simpa using rudinShapiroT_add_two_pow_odd_low (k := k) (n := 0) (by positivity)

/-- Special value $t(2^{2k} - 1) = 2^k$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroT_two_pow_even_sub_one (k : ℕ) :
    rudinShapiroT (2 ^ (2 * k) - 1) = (2 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have := two_pow_ge_one (2 * m); have : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by ring
    rw [show 2 ^ (2 * (m + 1)) - 1 = 4 * (2 ^ (2 * m) - 1) + 3 by omega,
      rudinShapiroT_four_mul_add_three, ih]; ring

/-- Special value $t(2^{2k + 1} - 1) = 0$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroT_two_pow_odd_sub_one (k : ℕ) : rudinShapiroT (2 ^ (2 * k + 1) - 1) = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have := two_pow_ge_one (2 * m + 1)
    have : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by ring
    rw [show 2 ^ (2 * (m + 1) + 1) - 1 = 4 * (2 ^ (2 * m + 1) - 1) + 3 by omega,
      rudinShapiroT_four_mul_add_three, ih, mul_zero]

/-- Special value $t(2^{2k} - 2) = 2^k - 1$ for $k \ge 1$. -/
theorem rudinShapiroT_two_pow_even_sub_two {k : ℕ} (hk : 1 ≤ k) :
    rudinShapiroT (2 ^ (2 * k) - 2) = (2 : ℤ) ^ k - 1 := by
  rw [rudinShapiroT_two_pow_sub_two_aux (by omega), rudinShapiroT_two_pow_even_sub_one,
    (even_two_mul k).neg_one_pow]

/-- Special value $t(2^{2k + 1} - 2) = 1$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroT_two_pow_odd_sub_two (k : ℕ) : rudinShapiroT (2 ^ (2 * k + 1) - 2) = 1 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [rudinShapiroT_two_pow_sub_two_aux (by omega), rudinShapiroT_two_pow_odd_sub_one,
      (odd_two_mul_add_one k).neg_one_pow]; norm_num

/-- Special value $t(3 \cdot 2^k - 1) = 2^{\lfloor (k + 1) / 2 \rfloor}$ for $k \in \mathbb{N}$. -/
theorem rudinShapiroT_three_mul_two_pow_sub_one (k : ℕ) :
    rudinShapiroT (3 * 2 ^ k - 1) = (2 : ℤ) ^ ((k + 1) / 2) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have := two_pow_ge_one (2 * m); have : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by ring
    rw [show 3 * 2 ^ (2 * m) - 1 = (2 ^ (2 * m) - 1) + 2 ^ (2 * m + 1) by omega,
      rudinShapiroT_add_two_pow_odd_low (by omega), rudinShapiroT_two_pow_even_sub_one,
      show (2 * m + 1) / 2 = m by omega]
  · have := two_pow_ge_one (2 * m + 1); have : 2 ^ (2 * (m + 1)) = 2 * 2 ^ (2 * m + 1) := by ring
    rw [show 3 * 2 ^ (2 * m + 1) - 1 = (2 ^ (2 * m + 1) - 1) + 2 ^ (2 * (m + 1)) by omega,
      rudinShapiroT_add_two_pow_even_low (k := m + 1) (by omega)
        (by rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; omega),
      rudinShapiroT_two_pow_odd_sub_one, zero_add, show (2 * m + 1 + 1) / 2 = m + 1 by omega]

/-! ### Section 6: Base-`4` Regular Expression Characterizations -/

/-- Base-$4$ regular expression $13^* \cup 2\{0, 2\}^* 13^*$ over `Fin 4` for $t(n) = 0$. -/
def rudinShapiroTZeroRegex : RegularExpression (Fin 4) :=
  RegularExpression.char (1 : Fin 4) * (RegularExpression.char 3).star +
    RegularExpression.char (2 : Fin 4) *
      (RegularExpression.char (0 : Fin 4) + RegularExpression.char 2).star *
      RegularExpression.char 1 * (RegularExpression.char 3).star

/-- Unfolded formula for `rudinShapiroTZeroRegex`. -/
theorem rudinShapiroTZeroRegex_def :
    rudinShapiroTZeroRegex = RegularExpression.char (1 : Fin 4) * (RegularExpression.char 3).star +
      RegularExpression.char (2 : Fin 4) *
        (RegularExpression.char (0 : Fin 4) + RegularExpression.char 2).star *
        RegularExpression.char 1 * (RegularExpression.char 3).star := by rfl

/-- Base-$4$ regular expression $3^* \cup 1\{0, 1\}^* 03^*$ over `Fin 4` for $s(n) = t(n)$. -/
def rudinShapiroSTEqualRegex : RegularExpression (Fin 4) :=
  (RegularExpression.char (3 : Fin 4)).star +
    RegularExpression.char (1 : Fin 4) *
      (RegularExpression.char (0 : Fin 4) + RegularExpression.char 1).star *
      RegularExpression.char 0 * (RegularExpression.char 3).star

/-- Unfolded formula for `rudinShapiroSTEqualRegex`. -/
theorem rudinShapiroSTEqualRegex_def :
    rudinShapiroSTEqualRegex = (RegularExpression.char (3 : Fin 4)).star +
      RegularExpression.char (1 : Fin 4) *
        (RegularExpression.char (0 : Fin 4) + RegularExpression.char 1).star *
        RegularExpression.char 0 * (RegularExpression.char 3).star := by rfl

private def headPairRegex (h a b : Fin 4) : RegularExpression (Fin 4) :=
  RegularExpression.char h * (RegularExpression.char a + RegularExpression.char b).star
private lemma mem_singleton_lang_iff {α : Type*} (x y : List α) :
    x ∈ ({y} : Language α) ↔ x = y := Iff.rfl
private lemma mem_star_iff_forall {α : Type*} (R : RegularExpression α) (P : α → Prop)
    (hR : ∀ y, y ∈ R.matches' ↔ ∃ x, P x ∧ y = [x]) (w : List α) :
    w ∈ R.star.matches' ↔ ∀ x ∈ w, P x := by
  rw [RegularExpression.matches'_star, Language.mem_kstar]
  refine ⟨fun ⟨L, hw, hL⟩ x hx ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨y, hyL, hxy⟩ := List.mem_flatten.mp (hw ▸ hx)
    obtain ⟨c, hc, rfl⟩ := (hR y).mp (hL y hyL); simpa [List.mem_singleton.mp hxy] using hc
  · induction w with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons d xs ih =>
      obtain ⟨L, rfl, hL⟩ := ih (fun x hx ↦ hw x (List.mem_cons_of_mem d hx))
      refine ⟨[d] :: L, by simp, fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ ?_) (hL y)⟩
      exact (hR [d]).mpr ⟨d, hw d List.mem_cons_self, rfl⟩
private lemma mem_char_star_iff {α : Type*} (c : α) (w : List α) :
    w ∈ (RegularExpression.char c).star.matches' ↔ ∀ x ∈ w, x = c :=
  mem_star_iff_forall _ _ (fun y ↦ by
    rw [RegularExpression.matches'_char, mem_singleton_lang_iff]
    exact ⟨fun h ↦ ⟨c, rfl, h⟩, fun ⟨_, hx, hy⟩ ↦ hy.trans (hx ▸ rfl)⟩) w
private lemma mem_headPairRegex_iff (h a b : Fin 4) (w : List (Fin 4)) :
    w ∈ (headPairRegex h a b).matches' ↔ ∃ u, w = h :: u ∧ ∀ x ∈ u, x = a ∨ x = b := by
  have hstar := mem_star_iff_forall (RegularExpression.char a + RegularExpression.char b)
    (fun x ↦ x = a ∨ x = b) (fun y ↦ by
      simp only [RegularExpression.matches'_add, RegularExpression.matches'_char, Language.mem_add,
        mem_singleton_lang_iff]
      exact ⟨fun hy ↦ hy.elim (⟨a, Or.inl rfl, ·⟩) (⟨b, Or.inr rfl, ·⟩),
        fun ⟨_, hx, hy⟩ ↦ hx.elim (fun ha ↦ Or.inl (hy.trans (ha ▸ rfl)))
          (fun hb ↦ Or.inr (hy.trans (hb ▸ rfl)))⟩)
  simp only [headPairRegex, RegularExpression.matches'_mul, RegularExpression.matches'_char,
    Language.mem_mul, mem_singleton_lang_iff]
  exact ⟨fun ⟨t, ht, u, hu, htu⟩ ↦ ⟨u, htu.symm.trans (ht ▸ rfl), (hstar u).mp hu⟩,
    fun ⟨u, hw, hu⟩ ↦ ⟨[h], rfl, u, (hstar u).mpr hu, hw.symm⟩⟩
private lemma snoc_mem_headPairRegex_iff (h a b d : Fin 4) {xs : List (Fin 4)} (hne : xs ≠ []) :
    xs ++ [d] ∈ (headPairRegex h a b).matches' ↔
      xs ∈ (headPairRegex h a b).matches' ∧ (d = a ∨ d = b) := by
  rw [mem_headPairRegex_iff, mem_headPairRegex_iff]
  cases xs with
  | nil => contradiction
  | cons c tail =>
    simp only [List.cons_append, List.cons.injEq]; constructor
    · rintro ⟨u, ⟨rfl, rfl⟩, hu⟩
      exact ⟨⟨tail, ⟨rfl, rfl⟩, fun x hx ↦ hu x (List.mem_append_left [d] hx)⟩, hu d (by simp)⟩
    · rintro ⟨⟨u, ⟨rfl, rfl⟩, hu⟩, hd⟩
      exact ⟨tail ++ [d], ⟨rfl, rfl⟩, fun x hx ↦ (List.mem_append.mp hx).elim (hu x)
        fun hxd ↦ List.mem_singleton.mp hxd ▸ hd⟩
private lemma snoc_mem_mul_char_star_same {α : Type*} (P : Language α) (c : α)
    (hno : ∀ u ∈ P, ∀ ys : List α, u ≠ ys ++ [c]) (xs : List α) :
    xs ++ [c] ∈ P * (RegularExpression.char c).star.matches' ↔
      xs ∈ P * (RegularExpression.char c).star.matches' := by
  rw [Language.mem_mul, Language.mem_mul]; constructor
  · rintro ⟨u, hu, v, hv, huv⟩; have hvall := (mem_char_star_iff c v).mp hv
    cases v using List.reverseRecOn with
    | nil => simp only [List.append_nil] at huv; exact absurd huv (hno u hu xs)
    | append_singleton v' e =>
      rw [← List.append_assoc] at huv
      exact ⟨u, hu, v', (mem_char_star_iff c v').mpr
        (fun x hx ↦ hvall x (List.mem_append_left [e] hx)), List.append_inj_left' huv rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; have hvall := (mem_char_star_iff c v).mp hv
    exact ⟨u, hu, v ++ [c], (mem_char_star_iff c _).mpr fun x hx ↦
      (List.mem_append.mp hx).elim (hvall x) List.mem_singleton.mp, by simp⟩
private lemma snoc_mem_mul_char_star_ne {α : Type*} (P : Language α) {c d : α} (hdc : d ≠ c)
    (xs : List α) :
    xs ++ [d] ∈ P * (RegularExpression.char c).star.matches' ↔ xs ++ [d] ∈ P := by
  rw [Language.mem_mul]
  refine ⟨?_, fun hmem ↦ ⟨xs ++ [d], hmem, [], (mem_char_star_iff c []).mpr (by simp),
    List.append_nil _⟩⟩
  rintro ⟨u, hu, v, hv, huv⟩; have hvall := (mem_char_star_iff c v).mp hv
  cases v using List.reverseRecOn with
  | nil => rw [List.append_nil] at huv; exact huv ▸ hu
  | append_singleton v' e =>
    rw [← List.append_assoc] at huv
    exact absurd ((by simpa using List.append_inj_right' huv rfl : e = d).symm.trans
      (hvall e (by simp))) hdc
private lemma msdDigits_four_small :
    msdDigits 4 1 = [1] ∧ msdDigits 4 2 = [2] ∧ msdDigits 4 3 = [3] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (symm; apply eq_msdDigits_of_msdValue_eq (by decide) (by simp); decide +revert)
private lemma rudinShapiroT_ne_zero_of_even (n : ℕ) (hn : n % 2 = 0) : rudinShapiroT n ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have := (rudinShapiroS_and_T_parity (2 * m)).2.1; omega
private lemma msdDigits_headPair_ind (A : ℕ → Prop) (h a b : Fin 4)
    (h1 : A 1 ↔ (1 : Fin 4) = h) (h2 : A 2 ↔ (2 : Fin 4) = h) (h3 : A 3 ↔ (3 : Fin 4) = h)
    (hstep : ∀ p ≥ 1, ∀ (d : ℕ) (hd : d < 4),
      A (4 * p + d) ↔ A p ∧ ((⟨d, hd⟩ : Fin 4) = a ∨ (⟨d, hd⟩ : Fin 4) = b)) :
    ∀ {n : ℕ}, 1 ≤ n → (A n ↔ msdDigits 4 n ∈ (headPairRegex h a b).matches') := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; obtain ⟨hd1, hd2, hd3⟩ := msdDigits_four_small
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n <;> simp [hd1, hd2, hd3, mem_headPairRegex_iff, h1, h2, h3, eq_comm]
    · obtain ⟨p, d, hd, rfl⟩ : ∃ p d, d < 4 ∧ n = 4 * p + d := ⟨n / 4, n % 4, by omega, by omega⟩
      have hp0 : p ≠ 0 := by omega
      rw [msdDigits_mul_add (b := 4) (by decide) hd (Or.inl hp0),
        snoc_mem_headPairRegex_iff h a b ⟨d, hd⟩ (msdDigits_eq_nil_iff.not.mpr hp0),
        hstep p (by omega) d hd, ih p (by omega) (by omega)]
private lemma msdDigits_prefix_three_star_ind (A : ℕ → Prop) (R₀ : RegularExpression (Fin 4))
    (h a b e : Fin 4) (he3 : e ≠ 3) (hR₀ : ∀ w ∈ R₀.matches', w = [] ∨ w = [e])
    (h1 : A 1 ↔ [(1 : Fin 4)] ∈ R₀.matches') (h2 : A 2 ↔ [(2 : Fin 4)] ∈ R₀.matches')
    (h3 : A 3 ↔ [] ∈ R₀.matches')
    (hstep : ∀ q ≥ 1, ∀ (r : ℕ) (hr : r < 4), (⟨r, hr⟩ : Fin 4) ≠ 3 →
      (A (4 * q + r) ↔ (⟨r, hr⟩ : Fin 4) = e ∧ msdDigits 4 q ∈ (headPairRegex h a b).matches'))
    (hs3 : ∀ q ≥ 1, A (4 * q + 3) ↔ A q) :
    ∀ {m : ℕ}, 1 ≤ m → (A m ↔ msdDigits 4 m ∈
      ((R₀ + headPairRegex h a b * RegularExpression.char e) *
        (RegularExpression.char 3).star).matches') := by
  let P : Language (Fin 4) := (R₀ + headPairRegex h a b * RegularExpression.char e).matches'
  have hmemP (w : List (Fin 4)) :
      w ∈ P ↔ w ∈ R₀.matches' ∨ ∃ u ∈ (headPairRegex h a b).matches', w = u ++ [e] := by
    change w ∈ R₀.matches' + (headPairRegex h a b).matches' * {[e]} ↔ _
    simp only [Language.mem_add, Language.mem_mul, mem_singleton_lang_iff]
    exact ⟨fun hw ↦ hw.elim Or.inl fun ⟨u, hu, _, hv, hvw⟩ ↦ Or.inr ⟨u, hu, hvw.symm.trans
      (hv ▸ rfl)⟩, fun hw ↦ hw.elim Or.inl fun ⟨u, hu, hw⟩ ↦ Or.inr ⟨u, hu, [e], rfl, hw.symm⟩⟩
  have hno3 : ∀ u ∈ P, ∀ ys : List (Fin 4), u ≠ ys ++ [3] := by
    rintro u hu ys rfl; rcases (hmemP (ys ++ [3])).mp hu with hu0 | ⟨_, _, heq⟩
    · rcases hR₀ _ hu0 with hnil | h1e
      · simp at hnil
      · have := congrArg List.reverse h1e; simp [he3.symm] at this
    · have := congrArg List.reverse heq; simp [he3.symm] at this
  have hsing (d : Fin 4) : [d] ∈ P ↔ [d] ∈ R₀.matches' := by
    rw [hmemP]; refine or_iff_left fun ⟨u, hu, heq⟩ ↦ ?_
    obtain ⟨_, rfl, _⟩ := (mem_headPairRegex_iff h a b u).mp hu; simp at heq
  intro m; rw [RegularExpression.matches'_mul]
  change 1 ≤ m → (A m ↔ msdDigits 4 m ∈ P * (RegularExpression.char 3).star.matches')
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1; obtain ⟨hd1, hd2, hd3⟩ := msdDigits_four_small
    rcases lt_or_ge m 4 with hm4 | hm4
    · interval_cases m
      · rw [hd1, show ([1] : List (Fin 4)) = [] ++ [1] by rfl,
          snoc_mem_mul_char_star_ne P (by decide : (1 : Fin 4) ≠ 3), List.nil_append, hsing, h1]
      · rw [hd2, show ([2] : List (Fin 4)) = [] ++ [2] by rfl,
          snoc_mem_mul_char_star_ne P (by decide : (2 : Fin 4) ≠ 3), List.nil_append, hsing, h2]
      · rw [hd3, show ([3] : List (Fin 4)) = [] ++ [3] by rfl, snoc_mem_mul_char_star_same P 3 hno3,
          h3, Language.mem_mul]
        refine ⟨fun hnil ↦ ⟨[], (hmemP []).mpr (Or.inl hnil), [], (mem_char_star_iff 3 []).mpr
          (by simp), rfl⟩, fun ⟨u, hu, _, _, huv⟩ ↦ ?_⟩
        rcases (hmemP []).mp ((List.append_eq_nil_iff.mp huv).1 ▸ hu) with h0 | ⟨_, _, h0⟩
        · exact h0
        · simp at h0
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ m = 4 * q + r := ⟨m / 4, m % 4, by omega, by omega⟩
      rw [msdDigits_mul_add (b := 4) (by decide) hr (Or.inl (by omega))]
      rcases eq_or_ne (⟨r, hr⟩ : Fin 4) 3 with hr3 | hr3
      · have hr_eq : r = 3 := congrArg Fin.val hr3; subst hr_eq
        rw [hs3 q (by omega), show (⟨3, hr⟩ : Fin 4) = 3 by rfl,
          snoc_mem_mul_char_star_same P 3 hno3, ih q (by omega) (by omega)]
      · rw [snoc_mem_mul_char_star_ne P hr3, hstep q (by omega) r hr hr3, hmemP]
        refine ⟨fun ⟨heq, hqmem⟩ ↦ Or.inr ⟨msdDigits 4 q, hqmem, heq ▸ rfl⟩, ?_⟩
        rintro (hr0 | ⟨u, hu, heq⟩)
        · rcases hR₀ _ hr0 with hnil | h1e
          · simp at hnil
          · have hlen := congrArg List.length h1e
            simp only [List.length_append, List.length_singleton] at hlen
            exact absurd (List.eq_nil_of_length_eq_zero (by omega))
              ((msdDigits_eq_nil_iff (b := 4) (n := q)).not.mpr (by omega))
        · exact ⟨by simpa using List.append_inj_right' heq rfl,
            (List.append_inj_left' heq rfl) ▸ hu⟩

private lemma rudinShapiroT_sub_one_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroT (n - 1) = 0 ↔ msdDigits 4 n ∈ (headPairRegex 2 0 2).matches' := by
  refine msdDigits_headPair_ind (fun m ↦ rudinShapiroT (m - 1) = 0) 2 0 2
    (by simp) (by simp) (by rw [show 3 - 1 = 2 by rfl, rudinShapiro_two_vals.2.1]; decide)
    (fun p hp1 d hd ↦ ?_) hn
  interval_cases d
  · rw [show 4 * p + 0 - 1 = 4 * (p - 1) + 3 by omega, rudinShapiroT_four_mul_add_three]; simp
  · simp [rudinShapiroT_ne_zero_of_even (4 * p) (by omega)]
  · rw [show 4 * p + 2 - 1 = 4 * p + 1 by omega, rudinShapiroT_four_mul_add_one hp1]; simp
  · simp [rudinShapiroT_ne_zero_of_even (4 * p + 2) (by omega)]

/-- Characterization of zeros of $t$: $t(n) = 0$ iff $(n)_4 \in 13^* \cup 2\{0, 2\}^* 13^*$. -/
theorem rudinShapiroT_eq_zero_iff_mem_regex (n : ℕ) :
    rudinShapiroT n = 0 ↔ msdDigits 4 n ∈ rudinShapiroTZeroRegex.matches' := by
  have hmatch : rudinShapiroTZeroRegex.matches' =
      ((RegularExpression.char (1 : Fin 4) + headPairRegex 2 0 2 * RegularExpression.char 1) *
        (RegularExpression.char 3).star).matches' := by
    simp only [headPairRegex, rudinShapiroTZeroRegex, RegularExpression.matches'_add,
      RegularExpression.matches'_mul, add_mul]
  rw [hmatch]; rcases eq_or_ne n 0 with rfl | hn0
  · simp only [rudinShapiroT_zero, one_ne_zero, msdDigits_zero, RegularExpression.matches'_mul,
      RegularExpression.matches'_add, RegularExpression.matches'_char, Language.mem_mul,
      Language.mem_add, mem_singleton_lang_iff, false_iff]
    rintro ⟨u, rfl | ⟨_, _, _, rfl, huv'⟩, _, _, huv⟩
    · simp at huv
    · rcases List.append_eq_nil_iff.mp huv with ⟨rfl, _⟩; simp at huv'
  · refine msdDigits_prefix_three_star_ind (fun m ↦ rudinShapiroT m = 0)
      (RegularExpression.char 1) 2 0 2 1 (by decide) (fun w hw ↦ Or.inr hw)
      (by simp [mem_singleton_lang_iff])
      (by simp [rudinShapiro_two_vals.2.1, mem_singleton_lang_iff])
      (by simp [rudinShapiro_two_vals.2.2.2, mem_singleton_lang_iff]) (fun q hq1 r hr hr3 ↦ ?_)
      (fun q _ ↦ by rw [rudinShapiroT_four_mul_add_three]; simp) (Nat.one_le_iff_ne_zero.mpr hn0)
    interval_cases r
    · simp [rudinShapiroT_ne_zero_of_even (4 * q) (by omega)]
    · rw [rudinShapiroT_four_mul_add_one hq1]; simp [rudinShapiroT_sub_one_eq_zero_iff hq1]
    · simp [rudinShapiroT_ne_zero_of_even (4 * q + 2) (by omega)]
    · exact absurd rfl hr3

/-- The minimum value of $t(n)$ over $\mathbb{N}$ is $0$. -/
theorem isLeast_range_rudinShapiroT : IsLeast (Set.range rudinShapiroT) 0 := by
  exact ⟨⟨1, rudinShapiroT_one⟩, fun _ ⟨n, h⟩ ↦ h ▸ rudinShapiroT_nonneg n⟩

/-- The alternating Rudin–Shapiro sum $t(n)$ equals $0$ for infinitely many $n \in \mathbb{N}$. -/
theorem infinite_rudinShapiroT_eq_zero : {n : ℕ | rudinShapiroT n = 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ 2 ^ (2 * k + 1) - 1) (fun a b hab ↦ ?_) rudinShapiroT_two_pow_odd_sub_one
  dsimp only at hab; have := two_pow_ge_one (2 * a + 1); have := two_pow_ge_one (2 * b + 1)
  have := Nat.pow_right_injective (by decide : 2 ≤ 2) (by omega : 2 ^ (2 * a + 1) = 2 ^ (2 * b + 1))
  omega

private lemma rudinShapiroS_eq_T_four_steps :
    (∀ q, 1 ≤ q → (rudinShapiroS (4 * q) = rudinShapiroT (4 * q) ↔
        rudinShapiroS (q - 1) = rudinShapiroT (q - 1))) ∧
      (∀ q, rudinShapiroS (4 * q + 1) ≠ rudinShapiroT (4 * q + 1)) ∧
      (∀ q, rudinShapiroS (4 * q + 2) ≠ rudinShapiroT (4 * q + 2)) ∧
      (∀ q, rudinShapiroS (4 * q + 3) = rudinShapiroT (4 * q + 3) ↔
        rudinShapiroS q = rudinShapiroT q) := by
  refine ⟨fun q hq1 ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · have hs := rudinShapiroS_two_mul (show 1 ≤ 2 * q by omega)
    have ht := rudinShapiroT_two_mul (show 1 ≤ 2 * q by omega)
    rw [show 2 * (2 * q) = 4 * q by ring, show 2 * q - 1 = 2 * (q - 1) + 1 by omega] at hs ht
    have := rudinShapiroT_two_mul_add_one (q - 1); omega
  · have hs := rudinShapiroS_two_mul_add_one (2 * q)
    have ht := rudinShapiroT_two_mul_add_one (2 * q)
    have := rudinShapiroT_ne_zero_of_even (2 * q) (by omega)
    rw [show 2 * (2 * q) + 1 = 4 * q + 1 by ring] at hs ht; omega
  · have hs := rudinShapiroS_two_mul (show 1 ≤ 2 * q + 1 by omega)
    have ht := rudinShapiroT_two_mul (show 1 ≤ 2 * q + 1 by omega)
    have := rudinShapiroT_ne_zero_of_even (2 * q) (by omega)
    rw [show 2 * (2 * q + 1) = 4 * q + 2 by ring, show 2 * q + 1 - 1 = 2 * q by omega] at hs ht
    omega
  · have hs := rudinShapiroS_two_mul_add_one (2 * q + 1)
    have ht := rudinShapiroT_two_mul_add_one (2 * q + 1)
    have := rudinShapiroT_two_mul_add_one q
    rw [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring] at hs ht; omega

private lemma rudinShapiroS_sub_one_eq_T_iff {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroS (n - 1) = rudinShapiroT (n - 1) ↔
      msdDigits 4 n ∈ (headPairRegex 1 0 1).matches' := by
  obtain ⟨hs2, ht2, _, _⟩ := rudinShapiro_two_vals
  obtain ⟨h40, h41, h42, h43⟩ := rudinShapiroS_eq_T_four_steps
  refine msdDigits_headPair_ind (fun m ↦ rudinShapiroS (m - 1) = rudinShapiroT (m - 1)) 1 0 1
    (by simp) (by simp) (by rw [show 3 - 1 = 2 by rfl, hs2, ht2]; decide) (fun p hp1 d hd ↦ ?_) hn
  interval_cases d
  · rw [show 4 * p + 0 - 1 = 4 * (p - 1) + 3 by omega, h43 (p - 1)]; simp
  · rw [show 4 * p + 1 - 1 = 4 * p by omega, h40 p hp1]; simp
  · simp [show 4 * p + 2 - 1 = 4 * p + 1 by omega, h41 p]
  · simp [show 4 * p + 3 - 1 = 4 * p + 2 by omega, h42 p]

/-- Characterization of $s(n) = t(n)$: $n = 0$ or $(n)_4 \in 3^* \cup 1\{0, 1\}^* 03^*$. -/
theorem rudinShapiroS_eq_rudinShapiroT_iff (n : ℕ) :
    rudinShapiroS n = rudinShapiroT n ↔
      n = 0 ∨ msdDigits 4 n ∈ rudinShapiroSTEqualRegex.matches' := by
  have hmatch : rudinShapiroSTEqualRegex.matches' =
      (((1 : RegularExpression (Fin 4)) + headPairRegex 1 0 1 * RegularExpression.char 0) *
        (RegularExpression.char 3).star).matches' := by
    simp only [headPairRegex, rudinShapiroSTEqualRegex, RegularExpression.matches'_add,
      RegularExpression.matches'_mul, RegularExpression.matches'_epsilon, add_mul, one_mul]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [hmatch, or_iff_right hn0]
    obtain ⟨hs2, ht2, hs3, ht3⟩ := rudinShapiro_two_vals
    obtain ⟨h40, h41, h42, h43⟩ := rudinShapiroS_eq_T_four_steps
    refine msdDigits_prefix_three_star_ind (fun m ↦ rudinShapiroS m = rudinShapiroT m)
      1 1 0 1 0 (by decide) (fun w hw ↦ Or.inl hw) (by simp) (by simp [hs2, ht2])
      (by simp [hs3, ht3]) (fun q hq1 r hr hr3 ↦ ?_) (fun q _ ↦ h43 q)
      (Nat.one_le_iff_ne_zero.mpr hn0)
    interval_cases r
    · simp [h40 q hq1, rudinShapiroS_sub_one_eq_T_iff hq1]
    · simp [h41 q]
    · simp [h42 q]
    · exact absurd rfl hr3

/-! ### Section 6: Half-Block Maxima of `t(n)` and Pseudo-Square Special Values -/

/-- Exact divisibility $3 \mid 2^{2k} - 1$ for every $k \in \mathbb{N}$. -/
theorem three_dvd_two_pow_even_sub_one (k : ℕ) : 3 ∣ 2 ^ (2 * k) - 1 := by
  induction k with
  | zero => decide
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih; have := two_pow_ge_one (2 * m)
    have : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by ring
    exact ⟨4 * c + 1, by omega⟩

private lemma three_mul_first_half_arg (k : ℕ) :
    3 * (4 * (2 ^ (2 * k) - 1) / 3) = 4 * (2 ^ (2 * k) - 1) := by
  obtain ⟨c, hc⟩ := three_dvd_two_pow_even_sub_one k
  rw [hc, show 4 * (3 * c) = 3 * (4 * c) by ring, Nat.mul_div_cancel_left _ (by decide)]

private lemma rudinShapiroT_le_two_pow_of_lt_four_pow (k : ℕ) {n : ℕ} (hn : n < 4 ^ k) :
    rudinShapiroT n ≤ (2 : ℤ) ^ k := by
  induction k generalizing n with
  | zero => rcases (by omega : n = 0) with rfl; simp
  | succ k ih =>
    have hpow_even := four_pow_eq_two_pow k; have : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
    have : 2 * 4 ^ k = 2 ^ (2 * k + 1) ∧ 4 ^ (k + 1) = 4 * 4 ^ k ∧
      (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := ⟨by rw [hpow_even]; ring, by ring, by ring⟩
    rcases lt_or_ge n (4 ^ k) with hlt1 | hge1
    · linarith [ih hlt1]
    · rcases lt_or_ge n (2 * 4 ^ k) with hlt2 | hge2
      · rcases eq_or_ne k 0 with rfl | hk0
        · rcases (by omega : n = 1) with rfl; simp
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          set m := n - 2 ^ (2 * k); rw [show n = m + 2 ^ (2 * k) by omega]
          rcases lt_or_ge m (2 ^ (2 * k - 1)) with hmlo | hmhi
          · have : 2 ^ (2 * k - 1) < 2 ^ (2 * k) := Nat.pow_lt_pow_right (by decide) (by omega)
            rw [rudinShapiroT_add_two_pow_even_low hk1 hmlo]
            linarith [ih (show m < 4 ^ k by omega)]
          · rw [rudinShapiroT_add_two_pow_even_high hk1 hmhi (by omega)]
            linarith [rudinShapiroT_nonneg m]
      · set m := n - 2 ^ (2 * k + 1); rw [show n = m + 2 ^ (2 * k + 1) by omega]
        rcases lt_or_ge m (2 ^ (2 * k)) with hmlo | hmhi
        · rw [rudinShapiroT_add_two_pow_odd_low hmlo]; linarith [ih (show m < 4 ^ k by omega)]
        · rw [rudinShapiroT_add_two_pow_odd_high hmhi (by omega)]; linarith [rudinShapiroT_nonneg m]

private lemma rudinShapiroT_zero_on_first_half (k : ℕ) {m : ℕ}
    (hlo : 4 ^ k ≤ m) (hhi : m < 2 * 4 ^ k) :
    rudinShapiroT (m - 1) ≠ 0 ∧ (rudinShapiroT m = 0 ↔ m = 2 * 4 ^ k - 1) := by
  induction k generalizing m with
  | zero => rcases (by omega : m = 1) with rfl; simp
  | succ k ih =>
    have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    have := four_pow_ge_one k
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ m = 4 * q + r := ⟨m / 4, m % 4, by omega, by omega⟩
    obtain ⟨ih_sub, ih_eq⟩ := ih (show 4 ^ k ≤ q by omega) (show q < 2 * 4 ^ k by omega)
    have hev0 := rudinShapiroT_ne_zero_of_even (4 * q + 0) (by omega)
    have hev2 := rudinShapiroT_ne_zero_of_even (4 * q + 2) (by omega)
    interval_cases r
    · rw [show 4 * q + 0 - 1 = 4 * (q - 1) + 3 by omega, rudinShapiroT_four_mul_add_three]
      exact ⟨by omega, ⟨fun h ↦ absurd h hev0, by omega⟩⟩
    · rw [rudinShapiroT_four_mul_add_one (by omega)]
      exact ⟨by simpa using hev0, ⟨fun _ ↦ absurd (by omega) ih_sub, by omega⟩⟩
    · rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega, rudinShapiroT_four_mul_add_one (by omega)]
      exact ⟨by omega, ⟨fun h ↦ absurd h hev2, by omega⟩⟩
    · rw [rudinShapiroT_four_mul_add_three]
      exact ⟨by simpa [show 4 * q + 3 - 1 = 4 * q + 2 by omega] using hev2, by simp [ih_eq]; omega⟩

private lemma max_first_half_core {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hn : n ∈ Set.Icc (4 ^ k) (2 * 4 ^ k - 1)) :
    rudinShapiroT n ≤ (2 : ℤ) ^ (k + 1) - 1 ∧
      (rudinShapiroT n = (2 : ℤ) ^ (k + 1) - 1 ↔ n = 4 * (2 ^ (2 * k) - 1) / 3) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction j generalizing n with
  | zero => rcases hn with ⟨_, _⟩; have := rudinShapiro_four_to_seven; interval_cases n <;> simp_all
  | succ j ih =>
    rcases hn with ⟨hlo, hhi⟩; set K := j + 1; have hK1 : 1 ≤ K := by omega
    have h4K_eq := four_pow_eq_two_pow K; have := four_pow_eq_two_pow (K + 1)
    have hpow_half : 2 ^ (2 * (K + 1) - 1) = 2 * 4 ^ K := by
      rw [show 2 * (K + 1) - 1 = 2 * K + 1 by omega, h4K_eq]; ring
    have : 4 ^ (K + 1) = 4 * 4 ^ K ∧ (2 : ℤ) ^ (K + 1 + 1) = 2 * (2 : ℤ) ^ (K + 1) ∧
      (2 : ℤ) ^ (K + 1) = 2 * (2 : ℤ) ^ K := ⟨by ring, by ring, by ring⟩
    have : (2 : ℤ) ≤ (2 : ℤ) ^ K := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hK1
    have := three_mul_first_half_arg K; have := three_mul_first_half_arg (K + 1)
    have : 4 ≤ 4 ^ K := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 4) hK1
    have hA : 4 * (2 ^ (2 * (K + 1)) - 1) / 3 = 4 * (2 ^ (2 * K) - 1) / 3 + 2 ^ (2 * (K + 1)) := by
      omega
    set m := n - 2 ^ (2 * (K + 1)); rw [show n = m + 2 ^ (2 * (K + 1)) by omega]
    rcases lt_or_ge m (2 ^ (2 * (K + 1) - 1)) with hmlo | hmhi
    · rw [rudinShapiroT_add_two_pow_even_low (by omega) hmlo]
      rcases lt_or_ge m (4 ^ K) with hm4 | hm4
      · have := rudinShapiroT_le_two_pow_of_lt_four_pow K hm4
        exact ⟨by linarith, ⟨fun _ ↦ by linarith, fun _ ↦ by omega⟩⟩
      · obtain ⟨htm_le, htm_iff⟩ := ih ⟨hm4, by omega⟩
        exact ⟨by linarith, ⟨fun _ ↦ by rw [htm_iff.mp (by linarith), hA],
          fun _ ↦ by have := htm_iff.mpr (by omega); linarith⟩⟩
    · rw [rudinShapiroT_add_two_pow_even_high (by omega) hmhi (by omega)]
      have := rudinShapiroT_nonneg m; exact ⟨by linarith, ⟨fun _ ↦ by linarith, fun _ ↦ by omega⟩⟩

/-- For $k \ge 1$, the maximum value of $t(n)$ over $[4^k, 2 \cdot 4^k - 1]$ is $2^{k + 1} - 1$. -/
theorem isGreatest_rudinShapiroT_first_half_Icc {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest (rudinShapiroT '' Set.Icc (4 ^ k) (2 * 4 ^ k - 1)) ((2 : ℤ) ^ (k + 1) - 1) := by
  have := three_mul_first_half_arg k; have := four_pow_eq_two_pow k
  have : 4 ≤ 4 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 4) hk
  have hmem : 4 * (2 ^ (2 * k) - 1) / 3 ∈ Set.Icc (4 ^ k) (2 * 4 ^ k - 1) := ⟨by omega, by omega⟩
  exact ⟨⟨_, hmem, (max_first_half_core hk hmem).2.mpr rfl⟩,
    fun _ ⟨_, hn, h⟩ ↦ h ▸ (max_first_half_core hk hn).1⟩

/-- On $[4^k, 2 \cdot 4^k - 1]$ ($k \ge 1$), $t(n) = 2^{k + 1} - 1$ iff $n = 4(2^{2k} - 1) / 3$. -/
theorem rudinShapiroT_eq_max_first_half_iff {k n : ℕ} (hk : 1 ≤ k)
    (hn : n ∈ Set.Icc (4 ^ k) (2 * 4 ^ k - 1)) :
    rudinShapiroT n = (2 : ℤ) ^ (k + 1) - 1 ↔ n = 4 * (2 ^ (2 * k) - 1) / 3 := by
  exact (max_first_half_core hk hn).2

private lemma max_second_half_core {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hn : n ∈ Set.Icc (2 * 4 ^ k) (4 ^ (k + 1) - 1)) :
    rudinShapiroT n ≤ (2 : ℤ) ^ (k + 1) ∧
      (rudinShapiroT n = (2 : ℤ) ^ (k + 1) ↔ n = 2 ^ (2 * k + 2) - 1) := by
  rcases hn with ⟨hlo, hhi⟩; have hpow_even := four_pow_eq_two_pow k
  have : 4 ≤ 4 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 4) hk
  have : 2 * 4 ^ k = 2 ^ (2 * k + 1) ∧ 4 ^ (k + 1) = 2 * 2 ^ (2 * k + 1) ∧
    2 ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) ∧ (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k :=
    ⟨by rw [hpow_even]; ring, by rw [pow_succ', hpow_even]; ring, by ring, by ring⟩
  have : (2 : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  set m := n - 2 ^ (2 * k + 1); rw [show n = m + 2 ^ (2 * k + 1) by omega]
  rcases lt_or_ge m (2 ^ (2 * k)) with hmlo | hmhi
  · rw [rudinShapiroT_add_two_pow_odd_low hmlo]
    have := rudinShapiroT_le_two_pow_of_lt_four_pow k (show m < 4 ^ k by omega)
    exact ⟨by linarith, ⟨fun _ ↦ by linarith, fun _ ↦ by omega⟩⟩
  · rw [rudinShapiroT_add_two_pow_odd_high hmhi (by omega)]; have := rudinShapiroT_nonneg m
    have hzero := (rudinShapiroT_zero_on_first_half k (m := m) (by omega) (by omega)).2
    exact ⟨by linarith, ⟨fun _ ↦ by have := hzero.mp (by linarith); omega,
      fun _ ↦ by rw [hzero.mpr (by omega)]; ring⟩⟩

/-- Maximum value $2^{k + 1}$ of $t(n)$ over $[2 \cdot 4^k, 4^{k + 1} - 1]$ ($k \ge 1$). -/
theorem isGreatest_rudinShapiroT_second_half_Icc {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest (rudinShapiroT '' Set.Icc (2 * 4 ^ k) (4 ^ (k + 1) - 1)) ((2 : ℤ) ^ (k + 1)) := by
  have : 4 ≤ 4 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 4) hk
  have : 4 ^ (k + 1) = 4 * 4 ^ k ∧ 2 ^ (2 * k + 2) = 4 * 4 ^ k :=
    ⟨by ring, by rw [pow_add, ← four_pow_eq_two_pow]; ring⟩
  have hmem : 2 ^ (2 * k + 2) - 1 ∈ Set.Icc (2 * 4 ^ k) (4 ^ (k + 1) - 1) := ⟨by omega, by omega⟩
  exact ⟨⟨_, hmem, (max_second_half_core hk hmem).2.mpr rfl⟩,
    fun _ ⟨_, hn, h⟩ ↦ h ▸ (max_second_half_core hk hn).1⟩

/-- On $[2 \cdot 4^k, 4^{k + 1} - 1]$ ($k \ge 1$), $t(n) = 2^{k + 1}$ iff $n = 2^{2k + 2} - 1$. -/
theorem rudinShapiroT_eq_max_second_half_iff {k n : ℕ} (hk : 1 ≤ k)
    (hn : n ∈ Set.Icc (2 * 4 ^ k) (4 ^ (k + 1) - 1)) :
    rudinShapiroT n = (2 : ℤ) ^ (k + 1) ↔ n = 2 ^ (2 * k + 2) - 1 := by
  exact (max_second_half_core hk hn).2

/-- Special value $s(4(2^{2k} - 1) / 3) = 2^{k + 1} - 1$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroS_four_mul_two_pow_even_sub_one_div_three (k : ℕ) :
    rudinShapiroS (4 * (2 ^ (2 * k) - 1) / 3) = (2 : ℤ) ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have := three_mul_first_half_arg m; have := three_mul_first_half_arg (m + 1)
    have := two_pow_ge_one (2 * m); have : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by ring
    have : 2 ^ (2 * (m + 1) - 1) = 2 * 2 ^ (2 * m) := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
    rw [show 4 * (2 ^ (2 * (m + 1)) - 1) / 3 = 4 * (2 ^ (2 * m) - 1) / 3 + 2 ^ (2 * (m + 1)) by
      omega, rudinShapiroS_add_two_pow_even_low (k := m + 1) (by omega) (by omega), ih]; ring

/-- Special value $s(2^{2k + 2} - 1) = 2^{k + 1}$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroS_two_pow_even_succ_sub_one (k : ℕ) :
    rudinShapiroS (2 ^ (2 * k + 2) - 1) = (2 : ℤ) ^ (k + 1) := by
  simpa [show (2 * k + 2 + 1) / 2 = k + 1 by omega] using rudinShapiroS_two_pow_sub_one (2 * k + 2)

/-- Special value $t((5 \cdot 2^{2k} - 2) / 3) = 2^k - 1$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroT_five_mul_two_pow_even_sub_two_div_three (k : ℕ) :
    rudinShapiroT ((5 * 2 ^ (2 * k) - 2) / 3) = (2 : ℤ) ^ k - 1 := by
  rw [← four_pow_eq_two_pow]; induction k with
  | zero => simp
  | succ m ih =>
    rw [min_second_arg_succ, (rudinShapiroT_four_mul_uniform _).2.2, ih,
      min_second_arg_parity_sign m]; ring

private lemma three_mul_pseudoSquare_le_four_pow_sub_one {k s : ℕ} (hs : s < 2 ^ k) :
    3 * pseudoSquare s ≤ 2 ^ (2 * k) - 1 := by
  induction k generalizing s with
  | zero => rcases (by omega : s = 0) with rfl; simp
  | succ m ih =>
    have : 2 ^ (m + 1) = 2 * 2 ^ m ∧ 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := ⟨by ring, by ring⟩
    have := two_pow_ge_one (2 * m); rcases Nat.even_or_odd' s with ⟨q, rfl | rfl⟩ <;>
      (have := ih (s := q) (by omega); simp [pseudoSquare_two_mul, pseudoSquare_two_mul_add_one];
        omega)

/-- Guard bound $2 m(s) \le 2^{2k + 1} - 1$ for $s < 2^k$. -/
theorem two_mul_pseudoSquare_le_two_pow_odd_sub_one {k s : ℕ} (hs : s < 2 ^ k) :
    2 * pseudoSquare s ≤ 2 ^ (2 * k + 1) - 1 := by
  have := three_mul_pseudoSquare_le_four_pow_sub_one hs; have := two_pow_ge_one (2 * k)
  have : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by ring
  omega

private lemma pseudoSquare_odd_sign_and_T {k s : ℕ} (hs : s < 2 ^ k) :
    TauCeti.rudinShapiroSign (2 ^ (2 * k + 1) - 1 - 2 * pseudoSquare s) = 1 ∧
      rudinShapiroT (2 ^ (2 * k + 1) - 1 - 2 * pseudoSquare s) = 2 * (s : ℤ) := by
  induction k generalizing s with
  | zero => rcases (by omega : s = 0) with rfl; simp [TauCeti.rudinShapiroSign_one]
  | succ m ih =>
    have : 2 ^ (m + 1) = 2 * 2 ^ m ∧ 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) ∧
      2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := ⟨by ring, by ring, by ring⟩
    have := two_pow_ge_one (2 * m); rcases Nat.even_or_odd' s with ⟨q, rfl | rfl⟩ <;>
      (obtain ⟨ihS, ihT⟩ := ih (s := q) (by omega);
       have := three_mul_pseudoSquare_le_four_pow_sub_one (k := m) (s := q) (by omega);
       set u := 2 ^ (2 * m + 1) - 1 - 2 * pseudoSquare q;
       have hu_neg : (-1 : ℤ) ^ u = -1 := neg_one_pow_of_mod_two_eq_one (by omega))
    · have hstep : 2 ^ (2 * (m + 1) + 1) - 1 - 2 * pseudoSquare (2 * q) = 4 * u + 3 := by
        rw [pseudoSquare_two_mul]; omega
      exact ⟨by rw [hstep, show 4 * u + 3 = 2 * (2 * u + 1) + 1 by ring,
          TauCeti.rudinShapiroSign_two_mul_add_one, TauCeti.rudinShapiroSign_two_mul_add_one,
          (odd_two_mul_add_one u).neg_one_pow, hu_neg, ihS]; norm_num,
        by rw [hstep, rudinShapiroT_four_mul_add_three, ihT]; push_cast; ring⟩
    · have hstep : 2 ^ (2 * (m + 1) + 1) - 1 - 2 * pseudoSquare (2 * q + 1) = 4 * u + 1 := by
        rw [pseudoSquare_two_mul_add_one]; omega
      have hsucc := rudinShapiroT_succ (u - 1)
      rw [show u - 1 + 1 = u by omega, ihT, hu_neg, ihS] at hsucc
      exact ⟨by rw [hstep, show 4 * u + 1 = 2 * (2 * u) + 1 by ring,
          TauCeti.rudinShapiroSign_two_mul_add_one, (even_two_mul u).neg_one_pow, one_mul,
          TauCeti.rudinShapiroSign_two_mul, ihS],
        by rw [hstep, rudinShapiroT_four_mul_add_one (by omega)]; push_cast; linarith⟩

/-- Pseudo-square evaluation $t(2^{2k + 1} - 1 - 2 m(s)) = 2s$ for every $0 \le s < 2^k$. -/
theorem rudinShapiroT_two_pow_odd_sub_one_sub_two_mul_pseudoSquare {k s : ℕ} (hs : s < 2 ^ k) :
    rudinShapiroT (2 ^ (2 * k + 1) - 1 - 2 * pseudoSquare s) = 2 * (s : ℤ) := by
  exact (pseudoSquare_odd_sign_and_T hs).2

/-- Pseudo-square evaluation $t(2^{2k + 2} - 1 - 2 m(s)) = 2^{k + 1} - 2s$ for $0 \le s < 2^k$. -/
theorem rudinShapiroT_two_pow_even_succ_sub_one_sub_two_mul_pseudoSquare {k s : ℕ}
    (hs : s < 2 ^ k) :
    rudinShapiroT (2 ^ (2 * k + 2) - 1 - 2 * pseudoSquare s) = (2 : ℤ) ^ (k + 1) - 2 * (s : ℤ) := by
  have := three_mul_pseudoSquare_le_four_pow_sub_one hs; have := two_pow_ge_one (2 * k)
  have : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) ∧ 2 ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) :=
    ⟨by ring, by ring⟩
  set u := 2 ^ (2 * k + 1) - 1 - 2 * pseudoSquare s
  rw [show 2 ^ (2 * k + 2) - 1 - 2 * pseudoSquare s = u + 2 ^ (2 * k + 1) by omega,
    rudinShapiroT_add_two_pow_odd_high (by omega) (by omega),
    rudinShapiroT_two_pow_odd_sub_one_sub_two_mul_pseudoSquare hs]; ring

/-- Evaluation $t(M_k) = 1$ at the extremal index $M_k = 2(2^{2k + 2} - 1) / 3$. -/
@[simp]
theorem rudinShapiroT_rudinShapiroMaxArg (k : ℕ) : rudinShapiroT (rudinShapiroMaxArg k) = 1 := by
  induction k with
  | zero => rw [rudinShapiroMaxArg_zero]; exact rudinShapiro_two_vals.2.1
  | succ m ih =>
    obtain ⟨haM, hparM⟩ := rudinShapiroMaxArg_parity_sign m
    rw [rudinShapiroMaxArg_succ, (rudinShapiroT_four_mul_uniform _).2.2, ih, hparM, haM]; norm_num

/-- Special value $t(2(2^{2k + 2} - 1) / 3) = 1$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroT_two_mul_two_pow_even_succ_sub_one_div_three (k : ℕ) :
    rudinShapiroT (2 * (2 ^ (2 * k + 2) - 1) / 3) = 1 := by
  rw [← rudinShapiroMaxArg_def]; exact rudinShapiroT_rudinShapiroMaxArg k

end Papers.arxiv_2302_00405
