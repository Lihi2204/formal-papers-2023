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

public import Papers.arxiv_2302_00405.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic Block Shifts and Interval Extrema of the Rudin–Shapiro Sum `s(n)`

This module formalizes Section 5 (*More lemmas*) and the interval-extrema theorem of Section 4
(*Proofs of results*) of Narad Rampersad and Jeffrey Shallit, *Rudin-Shapiro Sums Via Automata
Theory and Logic* (`arXiv:2302.00405v3`), under standard Lean axioms:

1. **Dyadic block recurrences** (`rssums3.tex:609-647`, Theorem 7, `\label{eq17}`–`\label{eq20}`):
   low-half and high-half shift identities for $s(n + 2^{2k})$, $s(n + 2^{2k + 1})$,
   $t(n + 2^{2k})$, and $t(n + 2^{2k + 1})$.
2. **Even-dyadic upper bound and maximizers** (`rssums3.tex:651-672`, Theorem 8):
   $s(n) \le 2^{k + 1}$ on $[2^{2k}, 2^{2k + 1})$, with equality if and only if
   $n = 2^{2k + 1} - 1 - \sum_{0 \le r < k} e_r 2^{2r + 1}$ for $e_r \in \{0, 1\}$.
3. **Minimum and maximum of $s(n)$ on $[4^k, 4^{k + 1} - 1]$** (`rssums3.tex:499-527`, Theorem
5): minimum $2^k + 1$ for $k \ge 1$ attained iff $n = 4^k$ or
   $n = (5 \cdot 4^k - 2) / 3$, and maximum $2^{k + 2} - 1$ for $k \ge 0$ attained uniquely at
   $n = M_k = \frac{2}{3}(2^{2k + 2} - 1)$.

## Main declarations

- `Papers.arxiv_2302_00405.rudinShapiroS_add_two_pow_even_low`,
  `Papers.arxiv_2302_00405.rudinShapiroS_add_two_pow_even_high`,
  `Papers.arxiv_2302_00405.rudinShapiroS_add_two_pow_odd_low`,
  `Papers.arxiv_2302_00405.rudinShapiroS_add_two_pow_odd_high`.
- `Papers.arxiv_2302_00405.rudinShapiroT_add_two_pow_even_low`,
  `Papers.arxiv_2302_00405.rudinShapiroT_add_two_pow_even_high`,
  `Papers.arxiv_2302_00405.rudinShapiroT_add_two_pow_odd_low`,
  `Papers.arxiv_2302_00405.rudinShapiroT_add_two_pow_odd_high`.
- `Papers.arxiv_2302_00405.rudinShapiroS_le_and_eq_iff_on_even_dyadic`,
  `Papers.arxiv_2302_00405.rudinShapiroS_eq_two_pow_succ_iff_sub_on_even_dyadic`.
- `Papers.arxiv_2302_00405.isLeast_rudinShapiroS_four_pow_Icc`,
  `Papers.arxiv_2302_00405.rudinShapiroS_eq_min_four_pow_iff`,
  `Papers.arxiv_2302_00405.isGreatest_rudinShapiroS_four_pow_Icc`,
  `Papers.arxiv_2302_00405.rudinShapiroS_eq_max_four_pow_iff`.

## Source correspondence

- `rssums3.tex:499-527` (Theorem 5): `three_dvd_five_mul_four_pow_sub_two`,
  `isLeast_rudinShapiroS_four_pow_Icc`, `rudinShapiroS_eq_min_four_pow_iff`,
  `rudinShapiroS_rudinShapiroMaxArg`, `isGreatest_rudinShapiroS_four_pow_Icc`,
  `rudinShapiroS_eq_max_four_pow_iff`.
- `rssums3.tex:609-647` (Theorem 7): `rudinShapiroS_add_two_pow_even_low`,
  `rudinShapiroS_add_two_pow_even_high`,
  `rudinShapiroS_add_two_pow_odd_low`, `rudinShapiroS_add_two_pow_odd_high`,
  `rudinShapiroT_add_two_pow_even_low`, `rudinShapiroT_add_two_pow_even_high`,
  `rudinShapiroT_add_two_pow_odd_low`, `rudinShapiroT_add_two_pow_odd_high`.
- `rssums3.tex:651-672` (Theorem 8): `sum_mul_two_pow_odd_le`,
  `rudinShapiroS_le_and_eq_iff_on_even_dyadic`,
  `rudinShapiroS_eq_two_pow_succ_iff_sub_on_even_dyadic`.

## Formalization Notes

None in the sections covered by this module.
-/

public section

namespace Papers.arxiv_2302_00405

open scoped BigOperators

/-! ### Section 5: Dyadic Block Recurrences and Extremal Binary Decompositions -/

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
private lemma rudinShapiroS_four_mul_add_bounds (q : ℕ) {r : ℕ} (hr : r < 4) :
    2 * rudinShapiroS q - 1 ≤ rudinShapiroS (4 * q + r) ∧
      rudinShapiroS (4 * q + r) ≤ 2 * rudinShapiroS q + 1 := by
  have ha : -1 ≤ TauCeti.rudinShapiroSign q ∧ TauCeti.rudinShapiroSign q ≤ 1 := by
    rcases rudinShapiroSign_eq_one_or_neg_one q with h | h <;> omega
  have hp : -1 ≤ (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q ∧
      (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q ≤ 1 := by
    rcases neg_one_pow_eq_or ℤ q with h | h <;> rw [h] <;> omega
  interval_cases r <;> simp only [Nat.add_zero, rudinShapiroS_four_mul,
    rudinShapiroS_four_mul_add_one, rudinShapiroS_four_mul_add_two,
    rudinShapiroS_four_mul_add_three] <;> omega
private lemma dyadic_four_step {q N r : ℕ} (hr : r < 4) {ε Cs Ct : ℤ}
    (hs : rudinShapiroS (q + 2 ^ (N + 1)) = ε * rudinShapiroS q + Cs)
    (ht : rudinShapiroT (q + 2 ^ (N + 1)) = ε * rudinShapiroT q + Ct)
    (ha : TauCeti.rudinShapiroSign (q + 2 ^ (N + 1)) = ε * TauCeti.rudinShapiroSign q) :
    rudinShapiroS (4 * q + r + 2 ^ (N + 3)) = ε * rudinShapiroS (4 * q + r) + 2 * Cs ∧
      rudinShapiroT (4 * q + r + 2 ^ (N + 3)) = ε * rudinShapiroT (4 * q + r) + 2 * Ct := by
  have hpar : (-1 : ℤ) ^ (q + 2 ^ (N + 1)) = (-1 : ℤ) ^ q := by
    rw [pow_add, pow_succ', (even_two_mul (2 ^ N)).neg_one_pow, mul_one]
  rw [show 4 * q + r + 2 ^ (N + 3) = 4 * (q + 2 ^ (N + 1)) + r by ring]
  obtain ⟨u10, u11, u12⟩ := rudinShapiroT_four_mul_uniform (q + 2 ^ (N + 1))
  obtain ⟨u00, u01, u02⟩ := rudinShapiroT_four_mul_uniform q
  interval_cases r
  · simp only [Nat.add_zero]
    rw [rudinShapiroS_four_mul, rudinShapiroS_four_mul, u10, u00, hs, ht, hpar, ha]
    exact ⟨by ring, by ring⟩
  · rw [rudinShapiroS_four_mul_add_one, rudinShapiroS_four_mul_add_one, u11, u01, hs, ht, hpar, ha]
    exact ⟨by ring, by ring⟩
  · rw [rudinShapiroS_four_mul_add_two, rudinShapiroS_four_mul_add_two, u12, u02, hs, ht, hpar, ha]
    exact ⟨by ring, by ring⟩
  · rw [rudinShapiroS_four_mul_add_three, rudinShapiroS_four_mul_add_three,
      rudinShapiroT_four_mul_add_three, rudinShapiroT_four_mul_add_three, hs, ht]
    exact ⟨by ring, by ring⟩
private lemma dyadic_shift_low_step (N : ℕ) (Cs Ct : ℤ)
    (hs : ∀ q < 2 ^ N, rudinShapiroS (q + 2 ^ (N + 1)) = rudinShapiroS q + Cs)
    (ht : ∀ q < 2 ^ N, rudinShapiroT (q + 2 ^ (N + 1)) = rudinShapiroT q + Ct) :
    ∀ n < 2 ^ (N + 2), rudinShapiroS (n + 2 ^ (N + 3)) = rudinShapiroS n + 2 * Cs ∧
      rudinShapiroT (n + 2 ^ (N + 3)) = rudinShapiroT n + 2 * Ct := by
  intro n hn; have : 2 ^ (N + 2) = 4 * 2 ^ N := by ring
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
  have hq : q < 2 ^ N := by omega
  have ha : TauCeti.rudinShapiroSign (q + 2 ^ (N + 1)) = 1 * TauCeti.rudinShapiroSign q := by
    rw [one_mul, add_comm]; exact TauCeti.rudinShapiroSign_two_pow_succ_add hq
  simpa using dyadic_four_step hr (by simpa using hs q hq) (by simpa using ht q hq) ha
private lemma dyadic_shift_high_step (N : ℕ) (Cs Ct : ℤ)
    (hs : ∀ q, 2 ^ N ≤ q → q < 2 ^ (N + 1) →
      rudinShapiroS (q + 2 ^ (N + 1)) = -rudinShapiroS q + Cs)
    (ht : ∀ q, 2 ^ N ≤ q → q < 2 ^ (N + 1) →
      rudinShapiroT (q + 2 ^ (N + 1)) = -rudinShapiroT q + Ct) :
    ∀ n, 2 ^ (N + 2) ≤ n → n < 2 ^ (N + 3) →
      rudinShapiroS (n + 2 ^ (N + 3)) = -rudinShapiroS n + 2 * Cs ∧
        rudinShapiroT (n + 2 ^ (N + 3)) = -rudinShapiroT n + 2 * Ct := by
  intro n hlo hhi
  have : 2 ^ (N + 2) = 4 * 2 ^ N ∧ 2 ^ (N + 3) = 4 * 2 ^ (N + 1) ∧ 2 ^ (N + 1) = 2 * 2 ^ N :=
    ⟨by ring, by ring, by ring⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
  have ha : TauCeti.rudinShapiroSign (q + 2 ^ (N + 1)) = -1 * TauCeti.rudinShapiroSign q := by
    rw [show q + 2 ^ (N + 1) = 2 ^ (N + 1) + 2 ^ N + (q - 2 ^ N) by omega,
      TauCeti.rudinShapiroSign_two_pow_succ_add_two_pow_add (by omega),
      show 2 ^ N + (q - 2 ^ N) = q by omega]; ring
  simpa using dyadic_four_step hr (by simpa using hs q (by omega) (by omega))
    (by simpa using ht q (by omega) (by omega)) ha
private lemma dyadic_even_pair (m : ℕ) :
    (∀ n < 2 ^ (2 * m + 1),
      rudinShapiroS (n + 2 ^ (2 * m + 2)) = rudinShapiroS n + (2 : ℤ) ^ (m + 1) ∧
        rudinShapiroT (n + 2 ^ (2 * m + 2)) = rudinShapiroT n + (2 : ℤ) ^ (m + 1)) ∧
    (∀ n, 2 ^ (2 * m + 1) ≤ n → n < 2 ^ (2 * m + 2) →
      rudinShapiroS (n + 2 ^ (2 * m + 2)) = -rudinShapiroS n + 3 * (2 : ℤ) ^ (m + 1) ∧
        rudinShapiroT (n + 2 ^ (2 * m + 2)) = -rudinShapiroT n + (2 : ℤ) ^ (m + 1)) := by
  induction m with
  | zero =>
    have := rudinShapiro_two_vals; have := rudinShapiro_four_to_seven
    exact ⟨fun n _ ↦ by interval_cases n <;> simp_all, fun n _ _ ↦ by interval_cases n <;> simp_all⟩
  | succ m ih =>
    have he : 2 * m + 1 + 3 = 2 * (m + 1) + 2 := by omega
    refine ⟨fun n hn ↦ ?_, fun n hlo hhi ↦ ?_⟩
    · have h := dyadic_shift_low_step (2 * m + 1) ((2 : ℤ) ^ (m + 1)) ((2 : ℤ) ^ (m + 1))
        (fun q hq ↦ (ih.1 q hq).1) (fun q hq ↦ (ih.1 q hq).2) n hn
      rw [he] at h; exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩
    · have h := dyadic_shift_high_step (2 * m + 1) (3 * (2 : ℤ) ^ (m + 1)) ((2 : ℤ) ^ (m + 1))
        (fun q h1 h2 ↦ (ih.2 q h1 h2).1) (fun q h1 h2 ↦ (ih.2 q h1 h2).2) n hlo hhi
      rw [he] at h; exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩
private lemma dyadic_odd_pair (k : ℕ) :
    (∀ n < 2 ^ (2 * k), rudinShapiroS (n + 2 ^ (2 * k + 1)) = rudinShapiroS n + (2 : ℤ) ^ (k + 1) ∧
      rudinShapiroT (n + 2 ^ (2 * k + 1)) = rudinShapiroT n) ∧
    (∀ n, 2 ^ (2 * k) ≤ n → n < 2 ^ (2 * k + 1) →
      rudinShapiroS (n + 2 ^ (2 * k + 1)) = -rudinShapiroS n + (2 : ℤ) ^ (k + 2) ∧
        rudinShapiroT (n + 2 ^ (2 * k + 1)) = -rudinShapiroT n + (2 : ℤ) ^ (k + 1)) := by
  induction k with
  | zero =>
    have := rudinShapiro_two_vals
    exact ⟨fun n _ ↦ by interval_cases n; simp_all, fun n _ _ ↦ by interval_cases n; simp_all⟩
  | succ k ih =>
    have he : 2 * k + 3 = 2 * (k + 1) + 1 := by omega
    refine ⟨fun n hn ↦ ?_, fun n hlo hhi ↦ ?_⟩
    · have h := dyadic_shift_low_step (2 * k) ((2 : ℤ) ^ (k + 1)) 0
        (fun q hq ↦ (ih.1 q hq).1) (fun q hq ↦ by rw [(ih.1 q hq).2, add_zero]) n hn
      rw [he] at h; exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩
    · have h := dyadic_shift_high_step (2 * k) ((2 : ℤ) ^ (k + 2)) ((2 : ℤ) ^ (k + 1))
        (fun q h1 h2 ↦ (ih.2 q h1 h2).1) (fun q h1 h2 ↦ (ih.2 q h1 h2).2) n hlo hhi
      rw [he] at h; exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

/-- Low-half even dyadic shift $s(n + 2^{2k}) = s(n) + 2^k$ ($k \ge 1$, $n \le 2^{2k - 1} - 1$). -/
theorem rudinShapiroS_add_two_pow_even_low {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ 2 ^ (2 * k - 1) - 1) :
    rudinShapiroS (n + 2 ^ (2 * k)) = rudinShapiroS n + (2 : ℤ) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; have := two_pow_ge_one (2 * m + 1)
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hn
  simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using ((dyadic_even_pair m).1 n (by omega)).1

/-- High-half even shift $s(n + 2^{2k}) = -s(n) + 3 \cdot 2^k$ ($k \ge 1$, $2^{2k-1} \le n$). -/
theorem rudinShapiroS_add_two_pow_even_high {k n : ℕ} (hk : 1 ≤ k)
    (hlo : 2 ^ (2 * k - 1) ≤ n) (hhi : n ≤ 2 ^ (2 * k) - 1) :
    rudinShapiroS (n + 2 ^ (2 * k)) = -rudinShapiroS n + 3 * (2 : ℤ) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; have := two_pow_ge_one (2 * m + 2)
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hlo
  rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hhi ⊢
  exact ((dyadic_even_pair m).2 n hlo (by omega)).1

/-- Low-half odd dyadic shift $s(n + 2^{2k + 1}) = s(n) + 2^{k + 1}$ ($n \le 2^{2k} - 1$). -/
theorem rudinShapiroS_add_two_pow_odd_low {k n : ℕ} (hn : n ≤ 2 ^ (2 * k) - 1) :
    rudinShapiroS (n + 2 ^ (2 * k + 1)) = rudinShapiroS n + (2 : ℤ) ^ (k + 1) := by
  have := two_pow_ge_one (2 * k); exact ((dyadic_odd_pair k).1 n (by omega)).1

/-- High-half odd shift $s(n + 2^{2k + 1}) = -s(n) + 2^{k + 2}$ ($2^{2k} \le n \le 2^{2k+1}-1$). -/
theorem rudinShapiroS_add_two_pow_odd_high {k n : ℕ} (hlo : 2 ^ (2 * k) ≤ n)
    (hhi : n ≤ 2 ^ (2 * k + 1) - 1) :
    rudinShapiroS (n + 2 ^ (2 * k + 1)) = -rudinShapiroS n + (2 : ℤ) ^ (k + 2) := by
  have := two_pow_ge_one (2 * k + 1); exact ((dyadic_odd_pair k).2 n hlo (by omega)).1

/-- Low-half even-power dyadic shift $t(n + 2^{2k}) = t(n) + 2^k$ ($k \ge 1$, $n < 2^{2k - 1}$). -/
theorem rudinShapiroT_add_two_pow_even_low {k n : ℕ} (hk : 1 ≤ k) (hn : n < 2 ^ (2 * k - 1)) :
    rudinShapiroT (n + 2 ^ (2 * k)) = rudinShapiroT n + (2 : ℤ) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hn
  simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using ((dyadic_even_pair m).1 n hn).2

/-- High-half even shift $t(n + 2^{2k}) = -t(n) + 2^k$ ($k \ge 1$, $2^{2k - 1} \le n < 2^{2k}$). -/
theorem rudinShapiroT_add_two_pow_even_high {k n : ℕ} (hk : 1 ≤ k) (hlo : 2 ^ (2 * k - 1) ≤ n)
    (hhi : n < 2 ^ (2 * k)) :
    rudinShapiroT (n + 2 ^ (2 * k)) = -rudinShapiroT n + (2 : ℤ) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hlo
  rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hhi ⊢; exact ((dyadic_even_pair m).2 n hlo hhi).2

/-- Low-half odd-power dyadic invariance $t(n + 2^{2k + 1}) = t(n)$ ($n < 2^{2k}$). -/
theorem rudinShapiroT_add_two_pow_odd_low {k n : ℕ} (hn : n < 2 ^ (2 * k)) :
    rudinShapiroT (n + 2 ^ (2 * k + 1)) = rudinShapiroT n := by
  exact ((dyadic_odd_pair k).1 n hn).2

/-- High-half odd reflection $t(n + 2^{2k + 1}) = -t(n) + 2^{k + 1}$ ($2^{2k} \le n < 2^{2k+1}$). -/
theorem rudinShapiroT_add_two_pow_odd_high {k n : ℕ} (hlo : 2 ^ (2 * k) ≤ n)
    (hhi : n < 2 ^ (2 * k + 1)) :
    rudinShapiroT (n + 2 ^ (2 * k + 1)) = -rudinShapiroT n + (2 : ℤ) ^ (k + 1) := by
  exact ((dyadic_odd_pair k).2 n hlo hhi).2

/-- Guard bound $\sum_{0 \le r < k} e_r 2^{2r + 1} \le 2^{2k + 1} - 1$ for $e_r \in \{0, 1\}$. -/
theorem sum_mul_two_pow_odd_le {k : ℕ} {e : ℕ → ℕ} (he : ∀ r < k, e r = 0 ∨ e r = 1) :
    ∑ r ∈ Finset.range k, e r * 2 ^ (2 * r + 1) ≤ 2 ^ (2 * k + 1) - 1 := by
  have htight : 3 * ∑ r ∈ Finset.range k, e r * 2 ^ (2 * r + 1) ≤ 2 * (2 ^ (2 * k) - 1) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add]; have hm := ih (fun r hr ↦ he r (by omega))
      have hem : e m ≤ 1 := by rcases he m (by omega) with h0 | h1 <;> omega
      have : e m * 2 ^ (2 * m + 1) ≤ 2 ^ (2 * m + 1) := by nlinarith [two_pow_ge_one (2 * m + 1)]
      have : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) ∧ 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) :=
        ⟨by ring, by ring⟩
      have := two_pow_ge_one (2 * m); omega
  have : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by ring
  have := two_pow_ge_one (2 * k); omega

private lemma sum_range_succ_odd_pow (k : ℕ) (f : ℕ → ℕ) :
    ∑ r ∈ Finset.range (k + 1), f r * 2 ^ (2 * r + 1) =
      4 * ∑ r ∈ Finset.range k, f (r + 1) * 2 ^ (2 * r + 1) + 2 * f 0 := by
  rw [Finset.sum_range_succ', Finset.mul_sum, show 2 ^ (2 * 0 + 1) = 2 by rfl,
    Finset.sum_congr rfl fun x _ ↦ show f (x + 1) * 2 ^ (2 * (x + 1) + 1) =
      4 * (f (x + 1) * 2 ^ (2 * x + 1)) by ring]; ring

/-- On $[2^{2k}, 2^{2k + 1})$, $s(n) \le 2^{k + 1}$, with equality iff
$n + \sum_{0 \le r < k} e_r 2^{2r + 1} = 2^{2k + 1} - 1$ for $e_r \in \{0, 1\}$. -/
theorem rudinShapiroS_le_and_eq_iff_on_even_dyadic (k : ℕ) {n : ℕ}
    (hn : n ∈ Set.Ico (2 ^ (2 * k)) (2 ^ (2 * k + 1))) :
    rudinShapiroS n ≤ (2 : ℤ) ^ (k + 1) ∧
      (rudinShapiroS n = (2 : ℤ) ^ (k + 1) ↔
        ∃ e : ℕ → ℕ, (∀ r < k, e r = 0 ∨ e r = 1) ∧
          n + ∑ r ∈ Finset.range k, e r * 2 ^ (2 * r + 1) = 2 ^ (2 * k + 1) - 1) := by
  induction k generalizing n with
  | zero =>
    rcases hn with ⟨hlo, hhi⟩; rcases (by omega : n = 1) with rfl
    exact ⟨by simp, ⟨fun _ ↦ ⟨fun _ ↦ 0, by simp, by simp⟩, fun _ ↦ by simp⟩⟩
  | succ k ih =>
    rcases hn with ⟨hlo, hhi⟩
    have : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) ∧ 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) :=
      ⟨by ring, by ring⟩
    obtain ⟨q, d, hd, rfl⟩ : ∃ q d, d < 4 ∧ n = 4 * q + d := ⟨n / 4, n % 4, by omega, by omega⟩
    have hqmem : q ∈ Set.Ico (2 ^ (2 * k)) (2 ^ (2 * k + 1)) := ⟨by omega, by omega⟩
    obtain ⟨hqle, hqiff⟩ := ih hqmem
    have hpow_next : (2 : ℤ) ^ (k + 1 + 1) = 2 * (2 : ℤ) ^ (k + 1) := by ring
    have hub : rudinShapiroS (4 * q + d) ≤ (2 : ℤ) ^ (k + 1 + 1) ∧
        (rudinShapiroS (4 * q + d) = (2 : ℤ) ^ (k + 1 + 1) ↔
          rudinShapiroS q = (2 : ℤ) ^ (k + 1) ∧ (d = 1 ∨ d = 3)) := by
      rcases lt_or_eq_of_le hqle with hqlt | hqeq
      · have hbd := (rudinShapiroS_four_mul_add_bounds q hd).2
        have hstrict : rudinShapiroS (4 * q + d) < (2 : ℤ) ^ (k + 1 + 1) := by omega
        exact ⟨le_of_lt hstrict, ⟨fun h ↦ absurd h (ne_of_lt hstrict), fun _ ↦ by omega⟩⟩
      · have ⟨haq, hnegq⟩ : TauCeti.rudinShapiroSign q = 1 ∧ (-1 : ℤ) ^ q = -1 := by
          rcases eq_or_ne k 0 with rfl | hk0
          · rcases hqmem with ⟨_, _⟩; rcases (by omega : q = 1) with rfl
            exact ⟨TauCeti.rudinShapiroSign_one, by norm_num⟩
          · have hpar := (rudinShapiroS_and_T_parity q).1
            have : ((2 : ℤ) ^ (k + 1)) % 2 = 0 := by rw [pow_succ']; omega
            obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ 2 * k by omega)
            have : 2 ^ (2 * k) % 2 = 0 := by rw [hu, pow_succ']; omega
            have hqm1 := (ih (n := q - 1) ⟨by omega, by omega⟩).1
            have hsucc := rudinShapiroS_succ (q - 1)
            rw [show q - 1 + 1 = q by omega] at hsucc
            exact ⟨by rcases rudinShapiroSign_eq_one_or_neg_one q with h | h <;> linarith,
              neg_one_pow_of_mod_two_eq_one (by omega)⟩
        interval_cases d
        · rw [Nat.add_zero, rudinShapiroS_four_mul, hqeq, haq]; exact ⟨by omega, by simp; omega⟩
        · rw [rudinShapiroS_four_mul_add_one, hqeq]; exact ⟨by omega, by simp [hpow_next]⟩
        · rw [rudinShapiroS_four_mul_add_two, hqeq, hnegq, haq]; exact ⟨by omega, by simp; omega⟩
        · rw [rudinShapiroS_four_mul_add_three, hqeq]; exact ⟨by omega, by simp [hpow_next]⟩
    refine ⟨hub.1, hub.2.trans ?_⟩; rw [hqiff]; have := two_pow_ge_one (2 * k + 1)
    have htarget : 2 ^ (2 * (k + 1) + 1) - 1 = 4 * (2 ^ (2 * k + 1) - 1) + 3 := by omega
    refine ⟨fun ⟨⟨e', he', hsum'⟩, hd13⟩ ↦ ?_, fun ⟨e, he, hsum⟩ ↦ ?_⟩
    · refine ⟨fun r ↦ if r = 0 then (3 - d) / 2 else e' (r - 1), fun r hr ↦ ?_, ?_⟩
      · rcases eq_or_ne r 0 with rfl | hr0
        · dsimp; rcases hd13 with rfl | rfl <;> decide
        · simpa [hr0] using he' (r - 1) (by omega)
      · rw [sum_range_succ_odd_pow, htarget]
        change 4 * q + d + (4 * ∑ r ∈ Finset.range k, e' r * 2 ^ (2 * r + 1) + 2 * ((3 - d) / 2)) =
          _
        rcases hd13 with rfl | rfl <;> omega
    · rw [sum_range_succ_odd_pow k e, htarget] at hsum; have he0 := he 0 (by omega)
      refine ⟨⟨fun r ↦ e (r + 1), fun r hr ↦ he (r + 1) (by omega), ?_⟩, ?_⟩
      · dsimp only; rcases he0 with h0 | h1 <;> omega
      · rcases he0 with h0 | h1 <;> omega

/-- Subtracted-sum equality characterization on $[2^{2k}, 2^{2k + 1})$: $s(n) = 2^{k + 1}$ holds
iff $n = 2^{2k + 1} - 1 - \sum_{0 \le r < k} e_r 2^{2r + 1}$ with $e_r \in \{0, 1\}$. -/
theorem rudinShapiroS_eq_two_pow_succ_iff_sub_on_even_dyadic (k : ℕ) {n : ℕ}
    (hn : n ∈ Set.Ico (2 ^ (2 * k)) (2 ^ (2 * k + 1))) :
    rudinShapiroS n = (2 : ℤ) ^ (k + 1) ↔
      ∃ e : ℕ → ℕ, (∀ r < k, e r = 0 ∨ e r = 1) ∧
        n = 2 ^ (2 * k + 1) - 1 - ∑ r ∈ Finset.range k, e r * 2 ^ (2 * r + 1) := by
  rw [(rudinShapiroS_le_and_eq_iff_on_even_dyadic k hn).2]
  exact exists_congr fun e ↦ and_congr_right fun he ↦ by have := sum_mul_two_pow_odd_le he; omega

/-! ### Section 4: Minimum and Maximum of `s(n)` on `[4^k, 4^(k + 1) - 1]` -/

/-- Exact divisibility $3 \mid 5 \cdot 4^k - 2$ for every $k \in \mathbb{N}$. -/
theorem three_dvd_five_mul_four_pow_sub_two (k : ℕ) : 3 ∣ 5 * 4 ^ k - 2 := by
  induction k with
  | zero => decide
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih; have := four_pow_ge_one m; have : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
    exact ⟨4 * c + 2, by omega⟩

private lemma three_mul_min_second_arg (k : ℕ) : 3 * ((5 * 4 ^ k - 2) / 3) = 5 * 4 ^ k - 2 :=
  Nat.mul_div_cancel' (three_dvd_five_mul_four_pow_sub_two k)
private lemma min_second_arg_succ (k : ℕ) :
    (5 * 4 ^ (k + 1) - 2) / 3 = 4 * ((5 * 4 ^ k - 2) / 3) + 2 := by
  have := three_mul_min_second_arg (k + 1); have := three_mul_min_second_arg k
  have := four_pow_ge_one k; have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
  omega
private lemma min_second_arg_parity_sign (k : ℕ) :
    (-1 : ℤ) ^ ((5 * 4 ^ k - 2) / 3) * TauCeti.rudinShapiroSign ((5 * 4 ^ k - 2) / 3) = -1 ∧
      (1 ≤ k → TauCeti.rudinShapiroSign ((5 * 4 ^ k - 2) / 3) = -1) := by
  induction k with
  | zero => simp [TauCeti.rudinShapiroSign_one]
  | succ m ih =>
    rw [min_second_arg_succ]; set L := (5 * 4 ^ m - 2) / 3
    have hpow1 : (-1 : ℤ) ^ (4 * L + 2) = 1 := by
      rw [show 4 * L + 2 = 2 * (2 * L + 1) by ring, (even_two_mul (2 * L + 1)).neg_one_pow]
    have hsign : TauCeti.rudinShapiroSign (4 * L + 2) = -1 := by
      rw [show 4 * L + 2 = 2 * (2 * L + 1) by ring, TauCeti.rudinShapiroSign_two_mul,
        TauCeti.rudinShapiroSign_two_mul_add_one]; exact ih.1
    exact ⟨by rw [hpow1, hsign]; norm_num, fun _ ↦ hsign⟩
private lemma rudinShapiroS_four_mul_of_pos_sign {q : ℕ}
    (ha : TauCeti.rudinShapiroSign q = 1) (hp : (-1 : ℤ) ^ q = 1) :
    rudinShapiroS (4 * q + 0) = 2 * rudinShapiroS q - 1 ∧
      rudinShapiroS (4 * q + 1) = 2 * rudinShapiroS q ∧
      rudinShapiroS (4 * q + 2) = 2 * rudinShapiroS q + 1 ∧
      rudinShapiroS (4 * q + 3) = 2 * rudinShapiroS q :=
  ⟨by rw [Nat.add_zero, rudinShapiroS_four_mul, ha], rudinShapiroS_four_mul_add_one q,
    by rw [rudinShapiroS_four_mul_add_two, hp, ha, one_mul], rudinShapiroS_four_mul_add_three q⟩
private lemma min_four_pow_core {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hn : n ∈ Set.Icc (4 ^ k) (4 ^ (k + 1) - 1)) :
    (2 : ℤ) ^ k + 1 ≤ rudinShapiroS n ∧
      (rudinShapiroS n = (2 : ℤ) ^ k + 1 ↔ n = 4 ^ k ∨ n = (5 * 4 ^ k - 2) / 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m generalizing n with
  | zero =>
    rcases hn with ⟨hlo, hhi⟩; rcases lt_or_ge n 8 with hn8 | hn8
    · have := rudinShapiro_four_to_seven; interval_cases n <;> simp_all
    · have hgt : (3 : ℤ) < rudinShapiroS n := by
        set u := n - 8; rw [show n = u + 2 ^ (2 * 1 + 1) by omega]
        rcases lt_or_ge u 4 with hu4 | hu4
        · rw [rudinShapiroS_add_two_pow_odd_low (by omega)]
          have := one_le_rudinShapiroS u; norm_num at *; omega
        · rw [rudinShapiroS_add_two_pow_odd_high (by omega) (by omega)]
          have := (rudinShapiroS_le_and_eq_iff_on_even_dyadic 1 ⟨by omega, by omega⟩).1
          norm_num at *; omega
      exact ⟨le_of_lt (by simpa using hgt),
        ⟨fun h ↦ absurd (by simpa using h : rudinShapiroS n = 3) (ne_of_gt hgt),
          fun h ↦ by rcases h with h | h <;> norm_num at h <;> omega⟩⟩
  | succ m ih =>
    rcases hn with ⟨hlo, hhi⟩
    have hp : 4 ^ (m + 1 + 1) = 4 * 4 ^ (m + 1) ∧ 4 ^ (m + 1 + 1 + 1) = 4 * 4 ^ (m + 1 + 1) ∧
      (2 : ℤ) ^ (m + 1 + 1) = 2 * (2 : ℤ) ^ (m + 1) := ⟨by ring, by ring, by ring⟩
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
    obtain ⟨hqmin, hqiff⟩ := ih (n := q) ⟨by omega, by omega⟩
    have hLsucc := min_second_arg_succ (m + 1)
    have h4neL : 4 ^ (m + 1) ≠ (5 * 4 ^ (m + 1) - 2) / 3 := by
      have := three_mul_min_second_arg (m + 1)
      have : 4 ≤ 4 ^ (m + 1) :=
        by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 4) (show 1 ≤ m + 1 by omega)
      omega
    rcases lt_or_eq_of_le hqmin with hqgt | hqeq
    · have hbd := (rudinShapiroS_four_mul_add_bounds q hr).1
      have hgt : (2 : ℤ) ^ (m + 1 + 1) + 1 < rudinShapiroS (4 * q + r) := by omega
      exact ⟨le_of_lt hgt, ⟨fun h ↦ absurd h (ne_of_gt hgt), fun h ↦ h.elim
        (fun _ ↦ absurd (hqiff.mpr (Or.inl (by omega))) (by omega))
        (fun _ ↦ absurd (hqiff.mpr (Or.inr (by omega))) (by omega))⟩⟩
    · rcases hqiff.mp hqeq.symm with rfl | hqL
      · obtain ⟨hs0, hs1, hs2, hs3⟩ := rudinShapiroS_four_mul_of_pos_sign (q := 4 ^ (m + 1))
          (by rw [four_pow_eq_two_pow]; exact TauCeti.rudinShapiroSign_two_pow _)
          (by rw [show (4 : ℕ) ^ (m + 1) = 2 * (2 * 4 ^ m) by ring, (even_two_mul _).neg_one_pow])
        interval_cases r <;> rw [← hqeq] at hs0 hs1 hs2 hs3
        · rw [hs0]; exact ⟨by omega, ⟨fun _ ↦ Or.inl hp.1.symm, by omega⟩⟩
        all_goals (try rw [hs1]); (try rw [hs2]); (try rw [hs3])
        all_goals exact ⟨by omega, ⟨by omega, fun h ↦ by rcases h with h | h <;> omega⟩⟩
      · subst hqL; obtain ⟨hLpar, hL2⟩ := min_second_arg_parity_sign (m + 1)
        have haL := hL2 (by omega)
        interval_cases r
        · simp only [Nat.add_zero]; rw [rudinShapiroS_four_mul, ← hqeq, haL]
          exact ⟨by omega, ⟨by omega, fun h ↦ by rcases h with h | h <;> omega⟩⟩
        · rw [rudinShapiroS_four_mul_add_one, ← hqeq]
          exact ⟨by omega, ⟨by omega, fun h ↦ by rcases h with h | h <;> omega⟩⟩
        · rw [rudinShapiroS_four_mul_add_two, ← hqeq, hLpar]
          exact ⟨by omega, ⟨fun _ ↦ Or.inr hLsucc.symm, by omega⟩⟩
        · rw [rudinShapiroS_four_mul_add_three, ← hqeq]
          exact ⟨by omega, ⟨by omega, fun h ↦ by rcases h with h | h <;> omega⟩⟩

/-- For $k \ge 1$, the minimum value of $s(n)$ over $[4^k, 4^{k + 1} - 1]$ is $2^k + 1$. -/
theorem isLeast_rudinShapiroS_four_pow_Icc {k : ℕ} (hk : 1 ≤ k) :
    IsLeast (rudinShapiroS '' Set.Icc (4 ^ k) (4 ^ (k + 1) - 1)) ((2 : ℤ) ^ k + 1) := by
  have := four_pow_ge_one k; have : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
  have hmem : 4 ^ k ∈ Set.Icc (4 ^ k) (4 ^ (k + 1) - 1) := ⟨le_rfl, by omega⟩
  exact ⟨⟨4 ^ k, hmem, (min_four_pow_core hk hmem).2.mpr (Or.inl rfl)⟩,
    fun _ ⟨_, hn, h⟩ ↦ h ▸ (min_four_pow_core hk hn).1⟩

/-- Characterization of $s(n) = 2^k + 1$ on $[4^k, 4^{k + 1} - 1]$ ($k \ge 1$). -/
theorem rudinShapiroS_eq_min_four_pow_iff {k n : ℕ} (hk : 1 ≤ k)
    (hn : n ∈ Set.Icc (4 ^ k) (4 ^ (k + 1) - 1)) :
    rudinShapiroS n = (2 : ℤ) ^ k + 1 ↔ n = 4 ^ k ∨ n = (5 * 4 ^ k - 2) / 3 := by
  exact (min_four_pow_core hk hn).2

/-- Global lower bound $2^k + 1 \le s(n)$ whenever $4^k \le n$. -/
theorem two_pow_add_one_le_rudinShapiroS_of_four_pow_le {k n : ℕ} (hn : 4 ^ k ≤ n) :
    (2 : ℤ) ^ k + 1 ≤ rudinShapiroS n := by
  rcases lt_or_ge n (4 ^ (k + 1)) with hlt | hge
  · rcases eq_or_ne k 0 with rfl | hk0
    · have := rudinShapiro_two_vals; interval_cases n <;> simp_all
    · exact (min_four_pow_core (Nat.one_le_iff_ne_zero.mpr hk0) ⟨hn, by omega⟩).1
  · have : k + 1 < 4 ^ (k + 1) := Nat.lt_pow_self (by decide)
    have : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (k + 1) :=
      by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ k)
    linarith [two_pow_add_one_le_rudinShapiroS_of_four_pow_le (k := k + 1) hge]
termination_by n - k

private lemma rudinShapiroMaxArg_zero : rudinShapiroMaxArg 0 = 2 := by
  rw [rudinShapiroMaxArg_def]; decide

private lemma rudinShapiroMaxArg_succ (k : ℕ) :
    rudinShapiroMaxArg (k + 1) = 4 * rudinShapiroMaxArg k + 2 := by
  have := three_mul_rudinShapiroMaxArg (k + 1); have := three_mul_rudinShapiroMaxArg k
  have := two_pow_ge_one (2 * k + 2); have : 2 ^ (2 * (k + 1) + 2) = 4 * 2 ^ (2 * k + 2) := by ring
  omega

private lemma rudinShapiroMaxArg_mem_Icc (k : ℕ) :
    rudinShapiroMaxArg k ∈ Set.Icc (4 ^ k) (4 ^ (k + 1) - 1) := by
  have := three_mul_rudinShapiroMaxArg k; have := four_pow_ge_one k
  have : 2 ^ (2 * k + 2) = 4 * 4 ^ k ∧ 4 ^ (k + 1) = 4 * 4 ^ k :=
    ⟨by rw [pow_add, ← four_pow_eq_two_pow]; ring, by ring⟩
  exact ⟨by omega, by omega⟩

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

private lemma max_four_pow_core (k : ℕ) {n : ℕ} (hn : n ∈ Set.Icc (4 ^ k) (4 ^ (k + 1) - 1)) :
    rudinShapiroS n ≤ (2 : ℤ) ^ (k + 2) - 1 ∧
      (rudinShapiroS n = (2 : ℤ) ^ (k + 2) - 1 ↔ n = rudinShapiroMaxArg k) := by
  induction k generalizing n with
  | zero =>
    rcases hn with ⟨hlo, hhi⟩; have := rudinShapiro_two_vals
    rw [rudinShapiroMaxArg_zero]; interval_cases n <;> simp_all
  | succ k ih =>
    rcases hn with ⟨hlo, hhi⟩
    have hp : 4 ^ (k + 1) = 4 * 4 ^ k ∧ 4 ^ (k + 1 + 1) = 4 * 4 ^ (k + 1) ∧
      (2 : ℤ) ^ (k + 1 + 2) = 2 * (2 : ℤ) ^ (k + 2) := ⟨by ring, by ring, by ring⟩
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
    obtain ⟨hqmax, hqiff⟩ := ih (n := q) ⟨by omega, by omega⟩
    have hMsucc := rudinShapiroMaxArg_succ k
    rcases lt_or_eq_of_le hqmax with hqlt | hqeq
    · have hbd := (rudinShapiroS_four_mul_add_bounds q hr).2
      have hlt : rudinShapiroS (4 * q + r) < (2 : ℤ) ^ (k + 1 + 2) - 1 := by omega
      exact ⟨le_of_lt hlt,
        ⟨fun h ↦ absurd h (ne_of_lt hlt), fun _ ↦ absurd (hqiff.mpr (by omega)) (by omega)⟩⟩
    · rcases hqiff.mp hqeq with rfl
      obtain ⟨haM, hparM⟩ := rudinShapiroMaxArg_parity_sign k
      obtain ⟨hs0, hs1, hs2, hs3⟩ := rudinShapiroS_four_mul_of_pos_sign haM hparM
      interval_cases r <;> rw [hqeq] at hs0 hs1 hs2 hs3
      · rw [hs0]; exact ⟨by omega, ⟨by omega, by omega⟩⟩
      · rw [hs1]; exact ⟨by omega, ⟨by omega, by omega⟩⟩
      · rw [hs2]; exact ⟨by omega, ⟨fun _ ↦ hMsucc.symm, by omega⟩⟩
      · rw [hs3]; exact ⟨by omega, ⟨by omega, by omega⟩⟩

/-- Evaluation $s(M_k) = 2^{k + 2} - 1$ at the extremal argument `rudinShapiroMaxArg k`. -/
@[simp]
theorem rudinShapiroS_rudinShapiroMaxArg (k : ℕ) :
    rudinShapiroS (rudinShapiroMaxArg k) = (2 : ℤ) ^ (k + 2) - 1 := by
  exact (max_four_pow_core k (rudinShapiroMaxArg_mem_Icc k)).2.mpr rfl

/-- Maximum value $2^{k + 2} - 1$ of $s(n)$ over $[4^k, 4^{k + 1} - 1]$ for $k \in \mathbb{N}$. -/
theorem isGreatest_rudinShapiroS_four_pow_Icc (k : ℕ) :
    IsGreatest (rudinShapiroS '' Set.Icc (4 ^ k) (4 ^ (k + 1) - 1)) ((2 : ℤ) ^ (k + 2) - 1) := by
  exact ⟨⟨rudinShapiroMaxArg k, rudinShapiroMaxArg_mem_Icc k, rudinShapiroS_rudinShapiroMaxArg k⟩,
    fun _ ⟨_, hn, h⟩ ↦ h ▸ (max_four_pow_core k hn).1⟩

/-- On $[4^k, 4^{k + 1} - 1]$, $s(n) = 2^{k + 2} - 1$ iff $n = M_k$ (`rudinShapiroMaxArg k`). -/
theorem rudinShapiroS_eq_max_four_pow_iff {k n : ℕ}
    (hn : n ∈ Set.Icc (4 ^ k) (4 ^ (k + 1) - 1)) :
    rudinShapiroS n = (2 : ℤ) ^ (k + 2) - 1 ↔ n = rudinShapiroMaxArg k := by
  exact (max_four_pow_core k hn).2

end Papers.arxiv_2302_00405
