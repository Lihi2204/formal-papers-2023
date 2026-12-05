module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narad Rampersad, Jeffrey Shallit,
   "Rudin-Shapiro Sums Via Automata Theory and Logic", arXiv:2302.00405 (v1),
   https://arxiv.org/abs/2302.00405. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2302_00405.Automata
public import Papers.arxiv_2302_00405.PreimageCounting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Last-Occurrence Function `ω(k)` for Rudin–Shapiro Sums

This module formalizes Subsection 4.1 (*The $\omega$ function*) of Narad Rampersad and Jeffrey
Shallit, *Rudin-Shapiro Sums Via Automata Theory and Logic* (`arXiv:2302.00405v1`), under standard
Lean axioms:

1. **Extremal characterization, monotonicity, and `(2, 4)`-synchronization**
   (`rssums3.tex:545-565`): boundedness of $\{n \in \mathbb{N} \mid s(n) = k\}$, `IsGreatest`
   property of $\omega(k)$ for $k \ge 1$, lower bound $s(n) \ge k + 1$ for $n > \omega(k)$, strict
   monotonicity on $[1, \infty)$, and $(2, 4)$-synchronization of both $\omega(k)$ and
   $\omega(n + 1) - \omega(n)$.
2. **Even and odd recurrences** (`rssums3.tex:577-602`, Theorem 6):
   $\omega(2n) = 4\omega(n) + 3$ for $n \ge 1$ and $\omega(2n + 1) = 4\omega(n + 1) + 2$ for
   $n \ge 2$ whenever $n + 1 \ne 2^r$ for all $r \ge 2$.
3. **Sharp linear upper bound on $\omega(s(n))$** (`rssums3.tex:566-575`):
   $3\omega(s(n)) + 2 \le 10n$ ($\omega(s(n)) \le (10n - 2)/3$) for all $n \ge 2$, with equality at
   $n = 2^{2i + 1}$ for every $i \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2302_00405.rudinShapiroS_le_sub_two_pow`,
  `Papers.arxiv_2302_00405.bddAbove_rudinShapiroS_preimage`,
  `Papers.arxiv_2302_00405.isGreatest_rudinShapiroOmega`,
  `Papers.arxiv_2302_00405.rudinShapiroS_rudinShapiroOmega`,
  `Papers.arxiv_2302_00405.lt_rudinShapiroS_of_rudinShapiroOmega_lt`,
  `Papers.arxiv_2302_00405.rudinShapiroOmega_strictMonoOn`.
- `Papers.arxiv_2302_00405.rudinShapiroOmega_two_mul`,
  `Papers.arxiv_2302_00405.rudinShapiroOmega_two_mul_add_one`,
  `Papers.arxiv_2302_00405.isSynchronized_rudinShapiroOmega`,
  `Papers.arxiv_2302_00405.isSynchronized_rudinShapiroOmega_diff`.
- `Papers.arxiv_2302_00405.rudinShapiroOmega_rudinShapiroS_le`,
  `Papers.arxiv_2302_00405.rudinShapiroOmega_rudinShapiroS_le_real`,
  `Papers.arxiv_2302_00405.rudinShapiroOmega_rudinShapiroS_two_pow_odd`.

## Source correspondence

- `rssums3.tex:547-575` (Subsection 4.1): `bddAbove_rudinShapiroS_preimage`,
  `isGreatest_rudinShapiroOmega`, `lt_rudinShapiroS_of_rudinShapiroOmega_lt`,
  `rudinShapiroOmega_strictMonoOn`, `isSynchronized_rudinShapiroOmega`,
  `isSynchronized_rudinShapiroOmega_diff`, `rudinShapiroOmega_rudinShapiroS_le`,
  `rudinShapiroOmega_rudinShapiroS_le_real`, `rudinShapiroOmega_rudinShapiroS_two_pow_odd`.
- `rssums3.tex:577-602` (Theorem 6):
  `rudinShapiroOmega_two_mul`, `rudinShapiroOmega_two_mul_add_one`.

## Formalization Notes

None in Subsection 4.1.
-/

public section

namespace Papers.arxiv_2302_00405

/-! ### Base-`4` Sign, Extremal, and Sub-Dyadic Helpers -/

private lemma sign_four_mul (n : ℕ) :
    TauCeti.rudinShapiroSign (4 * n) = TauCeti.rudinShapiroSign n := by
  rw [show 4 * n = 2 * (2 * n) by ring, TauCeti.rudinShapiroSign_two_mul,
    TauCeti.rudinShapiroSign_two_mul]

private lemma sign_four_mul_add_one (n : ℕ) :
    TauCeti.rudinShapiroSign (4 * n + 1) = TauCeti.rudinShapiroSign n := by
  rw [show 4 * n + 1 = 2 * (2 * n) + 1 by ring, TauCeti.rudinShapiroSign_two_mul_add_one,
    (even_two_mul n).neg_one_pow, one_mul, TauCeti.rudinShapiroSign_two_mul]

private lemma sign_four_mul_add_two (n : ℕ) :
    TauCeti.rudinShapiroSign (4 * n + 2) = (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n := by
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by ring, TauCeti.rudinShapiroSign_two_mul,
    TauCeti.rudinShapiroSign_two_mul_add_one]

private lemma sign_four_mul_add_three (n : ℕ) :
    TauCeti.rudinShapiroSign (4 * n + 3) = -((-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n) := by
  rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by ring, TauCeti.rudinShapiroSign_two_mul_add_one,
    (odd_two_mul_add_one n).neg_one_pow, neg_one_mul, TauCeti.rudinShapiroSign_two_mul_add_one]

private lemma parSign_four_mul_add_one (n : ℕ) :
    (-1 : ℤ) ^ (4 * n + 1) * TauCeti.rudinShapiroSign (4 * n + 1) =
      -TauCeti.rudinShapiroSign n := by
  rw [show 4 * n + 1 = 2 * (2 * n) + 1 by ring, (odd_two_mul_add_one (2 * n)).neg_one_pow,
    neg_one_mul, show 2 * (2 * n) + 1 = 4 * n + 1 by ring, sign_four_mul_add_one]

private lemma parSign_four_mul_add_two (n : ℕ) :
    (-1 : ℤ) ^ (4 * n + 2) * TauCeti.rudinShapiroSign (4 * n + 2) =
      (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n := by
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by ring, (even_two_mul (2 * n + 1)).neg_one_pow, one_mul,
    show 2 * (2 * n + 1) = 4 * n + 2 by ring, sign_four_mul_add_two]

private lemma parSign_four_mul_add_three (n : ℕ) :
    (-1 : ℤ) ^ (4 * n + 3) * TauCeti.rudinShapiroSign (4 * n + 3) =
      (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n := by
  rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by ring, (odd_two_mul_add_one (2 * n + 1)).neg_one_pow,
    show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring, sign_four_mul_add_three]; ring

private lemma sign_bounds (n : ℕ) :
    (-1 ≤ TauCeti.rudinShapiroSign n ∧ TauCeti.rudinShapiroSign n ≤ 1) ∧
      (-1 ≤ (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n ∧
        (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n ≤ 1) := by
  refine ⟨by rcases rudinShapiroSign_eq_one_or_neg_one n with h | h <;> omega, ?_⟩
  rcases neg_one_pow_eq_or ℤ n with hp | hp <;>
    rcases rudinShapiroSign_eq_one_or_neg_one n with h | h <;> rw [hp, h] <;> omega

private lemma parSign_eq_one_or_neg_one (n : ℕ) :
    (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n = 1 ∨
      (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n = -1 := by
  rcases neg_one_pow_eq_or ℤ n with hp | hp <;>
    rcases rudinShapiroSign_eq_one_or_neg_one n with h | h <;> rw [hp, h] <;> omega

private lemma sign_of_parSign_eq_one {q : ℕ}
    (hpq : (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q = 1) :
    (Even q ∧ TauCeti.rudinShapiroSign q = 1) ∨ (Odd q ∧ TauCeti.rudinShapiroSign q = -1) := by
  rcases Nat.even_or_odd q with hqe | hqo
  · rw [hqe.neg_one_pow, one_mul] at hpq; exact Or.inl ⟨hqe, hpq⟩
  · rw [hqo.neg_one_pow, neg_one_mul] at hpq; exact Or.inr ⟨hqo, by omega⟩

private lemma rudinShapiroS_four_mul_add_bounds (q : ℕ) {r : ℕ} (hr : r < 4) :
    2 * rudinShapiroS q - 1 ≤ rudinShapiroS (4 * q + r) ∧
      rudinShapiroS (4 * q + r) ≤ 2 * rudinShapiroS q + 1 := by
  have hb := sign_bounds q
  interval_cases r <;>
    simp only [add_zero, rudinShapiroS_four_mul, rudinShapiroS_four_mul_add_one,
      rudinShapiroS_four_mul_add_two, rudinShapiroS_four_mul_add_three] <;> omega

private lemma rudinShapiroS_div_four_bounds (m : ℕ) :
    2 * rudinShapiroS (m / 4) - 1 ≤ rudinShapiroS m ∧
      rudinShapiroS m ≤ 2 * rudinShapiroS (m / 4) + 1 := by
  have h := rudinShapiroS_four_mul_add_bounds (m / 4) (r := m % 4) (by omega)
  rwa [show 4 * (m / 4) + m % 4 = m by omega] at h

private lemma rudinShapiroS_two : rudinShapiroS 2 = 3 := by
  simpa using rudinShapiroS_four_mul_add_two 0

private lemma rudinShapiroS_three : rudinShapiroS 3 = 2 := by
  simpa using rudinShapiroS_four_mul_add_three 0

private lemma rudinShapiroSign_two_val : TauCeti.rudinShapiroSign 2 = 1 := by
  simpa using TauCeti.rudinShapiroSign_two_pow 1

private lemma rudinShapiroSign_three_val : TauCeti.rudinShapiroSign 3 = -1 := by
  simpa using sign_four_mul_add_three 0

private lemma rudinShapiroS_small :
    rudinShapiroS 4 = 3 ∧ rudinShapiroS 5 = 4 ∧ rudinShapiroS 6 = 3 ∧ rudinShapiroS 7 = 4 :=
  ⟨by simpa using rudinShapiroS_four_mul 1, by simpa using rudinShapiroS_four_mul_add_one 1,
   by simpa using rudinShapiroS_four_mul_add_two 1,
   by simpa using rudinShapiroS_four_mul_add_three 1⟩

private lemma toNat_rudinShapiroS (n : ℕ) : ((rudinShapiroS n).toNat : ℤ) = rudinShapiroS n :=
  Int.toNat_of_nonneg (by linarith [one_le_rudinShapiroS n])

private lemma toNat_rudinShapiroS_eq_iff {n k : ℕ} :
    (rudinShapiroS n).toNat = k ↔ rudinShapiroS n = (k : ℤ) := by
  have := one_le_rudinShapiroS n; omega

private lemma two_le_rudinShapiroS_of_pos {n : ℕ} (hn : 1 ≤ n) : 2 ≤ rudinShapiroS n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n <;> simp [rudinShapiroS_two, rudinShapiroS_three]
    · have := ih (n / 4) (by omega) (by omega); have := rudinShapiroS_div_four_bounds n; omega

private lemma rudinShapiroS_four_pow_priv (m : ℕ) : rudinShapiroS (4 ^ m) = (2 : ℤ) ^ m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha : TauCeti.rudinShapiroSign (4 ^ m) = 1 := by
      rw [show 4 ^ m = (2 ^ 2) ^ m by rfl, ← pow_mul]
      exact TauCeti.rudinShapiroSign_two_pow (2 * m)
    rw [pow_succ', rudinShapiroS_four_mul, ih, ha]; ring

private lemma rudinShapiroMaxArg_zero_priv : rudinShapiroMaxArg 0 = 2 := by
  have := three_mul_rudinShapiroMaxArg 0; omega

private lemma rudinShapiroMaxArg_succ_priv (k : ℕ) :
    rudinShapiroMaxArg (k + 1) = 4 * rudinShapiroMaxArg k + 2 := by
  have h1 := three_mul_rudinShapiroMaxArg k; have h2 := three_mul_rudinShapiroMaxArg (k + 1)
  have hpow : 2 ^ (2 * (k + 1) + 2) = 4 * 2 ^ (2 * k + 2) := by ring
  have hpos := Nat.one_le_pow (2 * k + 2) 2 (by decide); omega

private lemma rudinShapiroMaxArg_props (k : ℕ) :
    rudinShapiroS (rudinShapiroMaxArg k) = (2 : ℤ) ^ (k + 2) - 1 ∧
      TauCeti.rudinShapiroSign (rudinShapiroMaxArg k) = 1 ∧
      Even (rudinShapiroMaxArg k) := by
  induction k with
  | zero =>
    rw [rudinShapiroMaxArg_zero_priv, rudinShapiroS_two, rudinShapiroSign_two_val]
    exact ⟨by norm_num, rfl, ⟨1, rfl⟩⟩
  | succ k ih =>
    obtain ⟨hs, ha, hev⟩ := ih; rw [rudinShapiroMaxArg_succ_priv]
    have hpar : (-1 : ℤ) ^ rudinShapiroMaxArg k = 1 := hev.neg_one_pow
    exact ⟨by rw [rudinShapiroS_four_mul_add_two, hs, hpar, ha]; ring,
      by rw [sign_four_mul_add_two, hpar, ha, one_mul],
      ⟨2 * rudinShapiroMaxArg k + 1, by omega⟩⟩

private lemma rudinShapiroS_le_sub_two_pow_aux :
    ∀ d i n : ℕ, 3 * n + 2 * 4 ^ i < 8 * 4 ^ (d + i) →
      rudinShapiroS n ≤ (2 : ℤ) ^ (d + i + 2) - (2 : ℤ) ^ (i + 1) ∧
        (rudinShapiroS n = (2 : ℤ) ^ (d + i + 2) - (2 : ℤ) ^ (i + 1) →
          TauCeti.rudinShapiroSign n = 1 ∧
            (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n = -1) := by
  intro d i
  induction i with
  | zero =>
    simp only [add_zero, zero_add, pow_zero, pow_one]
    induction d with
    | zero =>
      intro n hn; rw [show (2 : ℤ) ^ (0 + 2) - 2 = 2 by norm_num]
      have hn2 : n < 2 := by norm_num at hn; omega
      interval_cases n <;> simp
    | succ d ihd =>
      intro n hn
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hpow4 : 4 ^ (d + 1) = 4 * 4 ^ d := by ring
      have hpow2 : (2 : ℤ) ^ (d + 1 + 2) = 2 * (2 : ℤ) ^ (d + 2) := by ring
      by_cases hq : 3 * q + 2 * 1 < 8 * 4 ^ d
      · have := (ihd q hq).1; have := rudinShapiroS_four_mul_add_bounds q hr
        exact ⟨by omega, by omega⟩
      · have hmax := three_mul_rudinShapiroMaxArg d
        have hpow_max : 2 ^ (2 * d + 2) = 4 * 4 ^ d := by
          rw [pow_add, show (2 : ℕ) ^ (2 * d) = (2 ^ 2) ^ d by rw [pow_mul]]; ring
        obtain rfl : q = rudinShapiroMaxArg d := by omega
        have hr2 : r < 2 := by omega
        obtain ⟨hsm, ham, _⟩ := rudinShapiroMaxArg_props d
        interval_cases r
        · rw [add_zero, rudinShapiroS_four_mul, hsm, ham]; exact ⟨by omega, by omega⟩
        · rw [rudinShapiroS_four_mul_add_one, hsm, parSign_four_mul_add_one,
            sign_four_mul_add_one, ham]; exact ⟨by omega, fun _ ↦ ⟨rfl, rfl⟩⟩
  | succ i ihi =>
    intro n hn
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
    have hq_lt : 3 * q + 2 * 4 ^ i < 8 * 4 ^ (d + i) := by
      have : 4 ^ (i + 1) = 4 * 4 ^ i := by ring
      have : 4 ^ (d + (i + 1)) = 4 * 4 ^ (d + i) := by ring
      omega
    obtain ⟨hsq, heq_ih⟩ := ihi q hq_lt
    have hB : (2 : ℤ) ^ (d + (i + 1) + 2) - (2 : ℤ) ^ (i + 1 + 1) =
        2 * ((2 : ℤ) ^ (d + i + 2) - (2 : ℤ) ^ (i + 1)) := by ring
    rcases lt_or_eq_of_le hsq with hlt | heq_q
    · have := rudinShapiroS_four_mul_add_bounds q hr; exact ⟨by omega, by omega⟩
    · obtain ⟨haq, hpq⟩ := heq_ih heq_q
      interval_cases r
      · rw [add_zero, rudinShapiroS_four_mul, heq_q, haq]; exact ⟨by omega, by omega⟩
      · rw [rudinShapiroS_four_mul_add_one, heq_q, parSign_four_mul_add_one,
          sign_four_mul_add_one, haq]; exact ⟨by omega, fun _ ↦ ⟨rfl, rfl⟩⟩
      · rw [rudinShapiroS_four_mul_add_two, heq_q, hpq]; exact ⟨by omega, by omega⟩
      · rw [rudinShapiroS_four_mul_add_three, heq_q, parSign_four_mul_add_three,
          sign_four_mul_add_three, hpq]; exact ⟨by omega, fun _ ↦ ⟨by norm_num, rfl⟩⟩

/-- Whenever $3n + 2 \cdot 4^i < 8 \cdot 4^{d + i}$, the Rudin–Shapiro sum satisfies
$s(n) \le 2^{d + i + 2} - 2^{i + 1}$. -/
theorem rudinShapiroS_le_sub_two_pow {d i n : ℕ} (h : 3 * n + 2 * 4 ^ i < 8 * 4 ^ (d + i)) :
    rudinShapiroS n ≤ (2 : ℤ) ^ (d + i + 2) - (2 : ℤ) ^ (i + 1) :=
  (rudinShapiroS_le_sub_two_pow_aux d i n h).1

/-! ### Extremal Properties, Recurrences, and Sharp Linear Bound for `ω(k)` -/

/-- For every $k \in \mathbb{N}$, the preimage $\{n \in \mathbb{N} \mid s(n) = k\}$ is bounded
above. -/
theorem bddAbove_rudinShapiroS_preimage (k : ℕ) :
    BddAbove {n : ℕ | rudinShapiroS n = (k : ℤ)} :=
  (finite_rudinShapiroS_preimage k).bddAbove

/-- At $k = 0$, the preimage of $0$ under $s$ is empty and $\omega(0) = 0$. -/
@[simp]
theorem rudinShapiroOmega_zero : rudinShapiroOmega 0 = 0 := by
  have hemp : {n : ℕ | rudinShapiroS n = ↑(0 : ℕ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun n hn ↦ by
      have := one_le_rudinShapiroS n; simp only [Set.mem_ofPred_eq] at hn; omega
  rw [rudinShapiroOmega_def, hemp]; simp

/-- For every $k \ge 1$, $\omega(k)$ is the greatest natural number $n$ satisfying $s(n) = k$. -/
theorem isGreatest_rudinShapiroOmega {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {n : ℕ | rudinShapiroS n = (k : ℤ)} (rudinShapiroOmega k) := by
  have hne : {n : ℕ | rudinShapiroS n = (k : ℤ)}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [ncard_rudinShapiroS_eq]; omega)
  rw [rudinShapiroOmega_def]
  exact ⟨Nat.sSup_mem hne (bddAbove_rudinShapiroS_preimage k),
    fun n hn ↦ le_csSup (bddAbove_rudinShapiroS_preimage k) hn⟩

/-- For every $k \ge 1$, $s(\omega(k)) = k$. -/
theorem rudinShapiroS_rudinShapiroOmega {k : ℕ} (hk : 1 ≤ k) :
    rudinShapiroS (rudinShapiroOmega k) = (k : ℤ) :=
  (isGreatest_rudinShapiroOmega hk).1

/-- Any index $n$ with $s(n) = k$ satisfies $n \le \omega(k)$. -/
theorem le_rudinShapiroOmega_of_rudinShapiroS_eq {n k : ℕ} (h : rudinShapiroS n = (k : ℤ)) :
    n ≤ rudinShapiroOmega k :=
  (isGreatest_rudinShapiroOmega (by have := one_le_rudinShapiroS n; omega)).2 h

private lemma rudinShapiroOmega_eq_of_mem_of_gt {k x : ℕ} (hmem : rudinShapiroS x = (k : ℤ))
    (hgt : ∀ m : ℕ, x < m → rudinShapiroS m ≠ (k : ℤ)) : rudinShapiroOmega k = x := by
  have hk : 1 ≤ k := by have := one_le_rudinShapiroS x; omega
  rcases eq_or_lt_of_le (le_rudinShapiroOmega_of_rudinShapiroS_eq hmem) with rfl | hlt
  · rfl
  · exact absurd (rudinShapiroS_rudinShapiroOmega hk) (hgt (rudinShapiroOmega k) hlt)

/-- Since $s(0) = 1$ and $s(n) \ge 2$ for $n \ge 1$, we have $\omega(1) = 0$. -/
@[simp]
theorem rudinShapiroOmega_one : rudinShapiroOmega 1 = 0 := by
  refine rudinShapiroOmega_eq_of_mem_of_gt (by simp) fun _ hm ↦ ?_
  have := two_le_rudinShapiroS_of_pos hm; omega

private lemma exists_gt_rudinShapiroS_eq {n N : ℕ} {v : ℤ} (hlo : rudinShapiroS n < v) :
    n ≤ N → v ≤ rudinShapiroS N → ∃ t : ℕ, n < t ∧ t ≤ N ∧ rudinShapiroS t = v := by
  induction N with
  | zero =>
    intro hle hhi; obtain rfl : n = 0 := by omega
    omega
  | succ N ih =>
    intro hle hhi; have hstep := rudinShapiroS_succ N; have hb := (sign_bounds (N + 1)).1
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨N + 1, by omega, le_rfl, by omega⟩
    · by_cases hN : v ≤ rudinShapiroS N
      · obtain ⟨t, ht1, ht2, ht3⟩ := ih (by omega) hN; exact ⟨t, ht1, by omega, ht3⟩
      · exact ⟨N + 1, by omega, le_rfl, by omega⟩

/-- For every $k \in \mathbb{N}$ and every $n > \omega(k)$, we have $s(n) \ge k + 1$. -/
theorem lt_rudinShapiroS_of_rudinShapiroOmega_lt {k n : ℕ} (h : rudinShapiroOmega k < n) :
    (k : ℤ) + 1 ≤ rudinShapiroS n := by
  by_contra hlt; push Not at hlt
  have hne : rudinShapiroS n ≠ (k : ℤ) := fun heq ↦
    not_lt_of_ge (le_rudinShapiroOmega_of_rudinShapiroS_eq heq) h
  let m := max k n
  have hm_n : n ≤ 4 ^ m :=
    le_trans (le_max_right k n) (le_of_lt (Nat.lt_pow_self (a := 4) (by decide)))
  have hm_s : (k : ℤ) ≤ rudinShapiroS (4 ^ m) := by
    rw [rudinShapiroS_four_pow_priv]
    have hpow_z : (m : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
    have hkm : k ≤ m := le_max_left k n; omega
  obtain ⟨t, hnt, _, hst⟩ := exists_gt_rudinShapiroS_eq (v := (k : ℤ)) (by omega) hm_n hm_s
  have := le_rudinShapiroOmega_of_rudinShapiroS_eq hst; omega

/-- Strict step inequality $\omega(k) < \omega(k + 1)$ for every $k \ge 1$. -/
theorem rudinShapiroOmega_lt_succ {k : ℕ} (hk : 1 ≤ k) :
    rudinShapiroOmega k < rudinShapiroOmega (k + 1) := by
  by_contra hle; push Not at hle
  have hs1 := rudinShapiroS_rudinShapiroOmega (k := k + 1) (by omega)
  have hs0 := rudinShapiroS_rudinShapiroOmega hk
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hs1; omega
  · have := lt_rudinShapiroS_of_rudinShapiroOmega_lt hlt; omega

/-- The last-occurrence map $\omega$ is strictly increasing on $\{k : \mathbb{N} \mid 1 \le k\}$. -/
theorem rudinShapiroOmega_strictMonoOn : StrictMonoOn rudinShapiroOmega (Set.Ici 1) := by
  intro a ha b _ hab; have ha1 : 1 ≤ a := ha
  exact Nat.le_induction (rudinShapiroOmega_lt_succ ha1)
    (fun _ hmn ih ↦ ih.trans (rudinShapiroOmega_lt_succ (by omega))) b hab

/-- Even-argument recurrence $\omega(2n) = 4\omega(n) + 3$ for all $n \ge 1$. -/
theorem rudinShapiroOmega_two_mul {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroOmega (2 * n) = 4 * rudinShapiroOmega n + 3 := by
  refine rudinShapiroOmega_eq_of_mem_of_gt ?_ fun m hm ↦ ?_
  · rw [rudinShapiroS_four_mul_add_three, rudinShapiroS_rudinShapiroOmega hn]; push_cast; ring
  · have := lt_rudinShapiroS_of_rudinShapiroOmega_lt (show rudinShapiroOmega n < m / 4 by omega)
    have := rudinShapiroS_div_four_bounds m; omega

private lemma rudinShapiroOmega_two_pow (r : ℕ) : rudinShapiroOmega (2 ^ r) = 4 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpos := Nat.one_le_pow r 2 (by decide); have h4pos := Nat.one_le_pow r 4 (by decide)
    rw [pow_succ', rudinShapiroOmega_two_mul hpos, ih, pow_succ']; omega

private lemma rudinShapiroS_odd_ones_and_sign (k : ℕ) :
    rudinShapiroS (2 ^ (2 * k + 1) - 1) = (2 : ℤ) ^ (k + 1) ∧
      (-1 : ℤ) ^ (2 ^ (2 * k + 1) - 1) * TauCeti.rudinShapiroSign (2 ^ (2 * k + 1) - 1) = -1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hs, hpar⟩ := ih
    have hpos := Nat.one_le_pow (2 * k + 1) 2 (by decide)
    have hstep : 2 ^ (2 * (k + 1) + 1) - 1 = 4 * (2 ^ (2 * k + 1) - 1) + 3 := by
      have : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
      omega
    rw [hstep, rudinShapiroS_four_mul_add_three, hs, parSign_four_mul_add_three, hpar]
    exact ⟨by ring, rfl⟩

private lemma rudinShapiroS_ge_on_upper_dyadic (m : ℕ) :
    ∀ q : ℕ, 2 ^ (2 * m + 1) ≤ q →
      (2 : ℤ) ^ (m + 1) ≤ rudinShapiroS q ∧
        (rudinShapiroS q = (2 : ℤ) ^ (m + 1) →
          TauCeti.rudinShapiroSign q = -1 ∧ (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q = 1) := by
  induction m with
  | zero =>
    intro q hq
    rcases eq_or_lt_of_le (show 2 ≤ q by simpa using hq) with rfl | hgt2
    · rw [rudinShapiroS_two]; exact ⟨by norm_num, fun h ↦ absurd h (by norm_num)⟩
    · rcases eq_or_lt_of_le (show 3 ≤ q by omega) with rfl | hgt3
      · rw [rudinShapiroS_three, rudinShapiroSign_three_val]
        exact ⟨by norm_num, fun _ ↦ ⟨rfl, by norm_num⟩⟩
      · have hw2 : rudinShapiroOmega 2 = 3 := by simpa using rudinShapiroOmega_two_pow 1
        have := lt_rudinShapiroS_of_rudinShapiroOmega_lt (hw2 ▸ hgt3)
        exact ⟨by omega, fun h ↦ by norm_num at h; omega⟩
  | succ m ih =>
    intro q hq
    obtain ⟨u, v, hv, rfl⟩ : ∃ u v, v < 4 ∧ q = 4 * u + v := ⟨q / 4, q % 4, by omega, by omega⟩
    have hu : 2 ^ (2 * m + 1) ≤ u := by
      have : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by ring
      omega
    obtain ⟨hsu, hequ⟩ := ih u hu
    have hexp : (2 : ℤ) ^ (m + 1 + 1) = 2 * (2 : ℤ) ^ (m + 1) := by ring
    rcases lt_or_eq_of_le hsu with hlt | heq_u
    · have := rudinShapiroS_four_mul_add_bounds u hv; exact ⟨by omega, by omega⟩
    · obtain ⟨hau, hpu⟩ := hequ heq_u.symm
      interval_cases v
      · rw [add_zero, rudinShapiroS_four_mul, ← heq_u, hau]; exact ⟨by omega, by omega⟩
      · rw [rudinShapiroS_four_mul_add_one, ← heq_u, parSign_four_mul_add_one,
          sign_four_mul_add_one, hau]; exact ⟨by omega, fun _ ↦ ⟨rfl, by norm_num⟩⟩
      · rw [rudinShapiroS_four_mul_add_two, ← heq_u, hpu]; exact ⟨by omega, by omega⟩
      · rw [rudinShapiroS_four_mul_add_three, ← heq_u, parSign_four_mul_add_three,
          sign_four_mul_add_three, hpu]; exact ⟨by omega, fun _ ↦ ⟨by norm_num, rfl⟩⟩

private lemma rudinShapiroOmega_two_pow_sub_one {r : ℕ} (hr : 2 ≤ r) :
    rudinShapiroOmega (2 ^ r - 1) = 2 ^ (2 * r - 1) - 2 ∧
      (-1 : ℤ) ^ rudinShapiroOmega (2 ^ r - 1) *
        TauCeti.rudinShapiroSign (rudinShapiroOmega (2 ^ r - 1)) = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  let q₀ := 2 ^ (2 * k + 1) - 1
  have hpos_q := Nat.one_le_pow (2 * k + 1) 2 (by decide)
  have hx_eq : 2 ^ (2 * (k + 2) - 1) - 2 = 4 * q₀ + 2 := by
    rw [show 2 * (k + 2) - 1 = (2 * k + 1) + 2 by omega, pow_add]; omega
  obtain ⟨hsq₀, hpq₀⟩ := rudinShapiroS_odd_ones_and_sign k
  have hpow_pos := Nat.one_le_pow (k + 2) 2 (by decide)
  have hmem : rudinShapiroS (4 * q₀ + 2) = ((2 ^ (k + 2) - 1 : ℕ) : ℤ) := by
    rw [rudinShapiroS_four_mul_add_two, hsq₀, hpq₀, Nat.cast_sub hpow_pos]; push_cast; ring
  have hgt : ∀ y : ℕ, 4 * q₀ + 2 < y → rudinShapiroS y ≠ ((2 ^ (k + 2) - 1 : ℕ) : ℤ) := by
    intro y hy; rw [Nat.cast_sub hpow_pos]; push_cast
    have hpow_step : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by ring
    rcases eq_or_lt_of_le (show 4 * q₀ + 3 ≤ y by omega) with rfl | hy4
    · rw [rudinShapiroS_four_mul_add_three, hsq₀]; omega
    · obtain ⟨q, v, hv, rfl⟩ : ∃ q v, v < 4 ∧ y = 4 * q + v := ⟨y / 4, y % 4, by omega, by omega⟩
      obtain ⟨hsq, heqq⟩ := rudinShapiroS_ge_on_upper_dyadic k q (by omega)
      rcases lt_or_eq_of_le hsq with hlt | heq_q
      · have := rudinShapiroS_four_mul_add_bounds q hv; omega
      · obtain ⟨haq, hpq⟩ := heqq heq_q.symm
        interval_cases v
        · rw [add_zero, rudinShapiroS_four_mul, ← heq_q, haq]; omega
        · rw [rudinShapiroS_four_mul_add_one, ← heq_q]; omega
        · rw [rudinShapiroS_four_mul_add_two, ← heq_q, hpq]; omega
        · rw [rudinShapiroS_four_mul_add_three, ← heq_q]; omega
  have homega := rudinShapiroOmega_eq_of_mem_of_gt hmem hgt
  exact ⟨by rw [homega, hx_eq], by rw [homega, parSign_four_mul_add_two]; exact hpq₀⟩

private lemma omega_odd_of_parSign_neg_one {n : ℕ} (hn : 1 ≤ n)
    (hpar : (-1 : ℤ) ^ rudinShapiroOmega (n + 1) *
      TauCeti.rudinShapiroSign (rudinShapiroOmega (n + 1)) = -1) :
    rudinShapiroOmega (2 * n + 1) = 4 * rudinShapiroOmega (n + 1) + 2 := by
  refine rudinShapiroOmega_eq_of_mem_of_gt ?_ fun m hm ↦ ?_
  · rw [rudinShapiroS_four_mul_add_two, rudinShapiroS_rudinShapiroOmega (by omega), hpar]
    push_cast; ring
  · rcases eq_or_lt_of_le (show 4 * rudinShapiroOmega (n + 1) + 3 ≤ m by omega) with rfl | hm4
    · rw [rudinShapiroS_four_mul_add_three, rudinShapiroS_rudinShapiroOmega (by omega)]
      push_cast; omega
    · have := lt_rudinShapiroS_of_rudinShapiroOmega_lt
        (show rudinShapiroOmega (n + 1) < m / 4 by omega)
      have := rudinShapiroS_div_four_bounds m; omega

private lemma parSign_rudinShapiroOmega_of_not_pow_two :
    ∀ m : ℕ, 1 ≤ m → (∀ r : ℕ, m ≠ 2 ^ r) →
      (-1 : ℤ) ^ rudinShapiroOmega m * TauCeti.rudinShapiroSign (rudinShapiroOmega m) = -1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hnotpow; have hm2 : 2 ≤ m := by have := hnotpow 0; omega
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [rudinShapiroOmega_two_mul (by omega), parSign_four_mul_add_three]
      exact ih k (by omega) (by omega) fun r hkr ↦ hnotpow (r + 1) (by rw [hkr, pow_succ'])
    · by_cases hpow : ∃ r : ℕ, k + 1 = 2 ^ r
      · obtain ⟨r, hr_eq⟩ := hpow
        have hr1 : 1 ≤ r := by
          rcases r with _ | r
          · rw [pow_zero] at hr_eq; omega
          · omega
        rw [show 2 * k + 1 = 2 ^ (r + 1) - 1 by rw [pow_succ']; omega]
        exact (rudinShapiroOmega_two_pow_sub_one (by omega)).2
      · push Not at hpow; have hk_par := ih (k + 1) (by omega) (by omega) hpow
        rw [omega_odd_of_parSign_neg_one (by omega) hk_par, parSign_four_mul_add_two]; exact hk_par

/-- Odd-argument recurrence $\omega(2n + 1) = 4\omega(n + 1) + 2$ for $n \ge 2$ whenever
$n + 1 \neq 2^r$ for all $r \ge 2$. -/
theorem rudinShapiroOmega_two_mul_add_one {n : ℕ} (hn : 2 ≤ n)
    (hpow : ∀ r : ℕ, 2 ≤ r → n + 1 ≠ 2 ^ r) :
    rudinShapiroOmega (2 * n + 1) = 4 * rudinShapiroOmega (n + 1) + 2 := by
  have hnotpow : ∀ r : ℕ, n + 1 ≠ 2 ^ r := fun r ↦ by
    rcases lt_or_ge r 2 with hr2 | hr2
    · interval_cases r <;> omega
    · exact hpow r hr2
  exact omega_odd_of_parSign_neg_one (by omega)
    (parSign_rudinShapiroOmega_of_not_pow_two (n + 1) (by omega) hnotpow)

private lemma rudinShapiroOmega_two_mul_sub_one_le {k : ℕ} (hk : 1 ≤ k) :
    rudinShapiroOmega (2 * k - 1) ≤ 4 * rudinShapiroOmega k + 2 := by
  have hlt := rudinShapiroOmega_strictMonoOn (show 1 ≤ 2 * k - 1 by omega)
    (show 1 ≤ 2 * k by omega) (show 2 * k - 1 < 2 * k by omega)
  rw [rudinShapiroOmega_two_mul hk] at hlt; omega

private lemma rudinShapiroOmega_two_mul_add_one_le (k : ℕ) :
    rudinShapiroOmega (2 * k + 1) ≤ 4 * rudinShapiroOmega (k + 1) + 2 := by
  simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using
    rudinShapiroOmega_two_mul_sub_one_le (k := k + 1) (by omega)

private lemma pred_rudinShapiroS_of_sign_neg_one {q : ℕ} (hq : 1 ≤ q)
    (haq : TauCeti.rudinShapiroSign q = -1) :
    2 ≤ q - 1 ∧ (rudinShapiroS (q - 1)).toNat = (rudinShapiroS q).toNat + 1 := by
  have hq3 : 3 ≤ q := by
    rcases lt_or_ge q 3 with hlt | hge
    · interval_cases q
      · simp at haq
      · rw [rudinShapiroSign_two_val] at haq; norm_num at haq
    · exact hge
  have hstep := rudinShapiroS_succ (q - 1); rw [show q - 1 + 1 = q by omega, haq] at hstep
  have := one_le_rudinShapiroS (q - 1); have := one_le_rudinShapiroS q; exact ⟨by omega, by omega⟩

private lemma omega_rudinShapiroS_mutual :
    ∀ n : ℕ,
      (2 ≤ n → 3 * rudinShapiroOmega (rudinShapiroS n).toNat + 2 ≤ 10 * n) ∧
        (Even n → TauCeti.rudinShapiroSign n = 1 →
          (∀ r : ℕ, (rudinShapiroS n).toNat + 1 ≠ 2 ^ r) →
            3 * rudinShapiroOmega ((rudinShapiroS n).toNat + 1) + 2 ≤ 10 * n + 5) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨fun hn2 ↦ ?_, fun heven ha hnotpow ↦ ?_⟩
    · rcases lt_or_ge n 8 with hn8 | hn8
      · have hw2 : rudinShapiroOmega 2 = 3 := by simpa using rudinShapiroOmega_two_pow 1
        have hw3 : rudinShapiroOmega 3 = 6 := by
          simpa using (rudinShapiroOmega_two_pow_sub_one (r := 2) (by decide)).1
        have hw4 : rudinShapiroOmega 4 = 15 := by simpa using rudinShapiroOmega_two_pow 2
        obtain ⟨hs4, hs5, hs6, hs7⟩ := rudinShapiroS_small
        interval_cases n <;>
          simp only [rudinShapiroS_two, rudinShapiroS_three, hs4, hs5, hs6, hs7] <;>
          norm_num [hw2, hw3, hw4]
      · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
          ⟨n / 4, n % 4, by omega, by omega⟩
        have hsq_ge2 : 2 ≤ (rudinShapiroS q).toNat := by
          have := two_le_rudinShapiroS_of_pos (n := q) (by omega); omega
        have hih_q := (ih q (by omega)).1 (by omega)
        interval_cases r
        · rw [add_zero, rudinShapiroS_four_mul]
          rcases rudinShapiroSign_eq_one_or_neg_one q with haq | haq
          · rw [show (2 * rudinShapiroS q - TauCeti.rudinShapiroSign q).toNat =
              2 * (rudinShapiroS q).toNat - 1 by omega]
            have := rudinShapiroOmega_two_mul_sub_one_le (k := (rudinShapiroS q).toNat) (by omega)
            omega
          · obtain ⟨hqm1, hto_qm1⟩ := pred_rudinShapiroS_of_sign_neg_one (by omega) haq
            rw [show (2 * rudinShapiroS q - TauCeti.rudinShapiroSign q).toNat =
              2 * (rudinShapiroS q).toNat + 1 by omega]
            have hle := rudinShapiroOmega_two_mul_add_one_le (rudinShapiroS q).toNat
            rw [← hto_qm1] at hle; have := (ih (q - 1) (by omega)).1 hqm1; omega
        · rw [rudinShapiroS_four_mul_add_one,
            show (2 * rudinShapiroS q).toNat = 2 * (rudinShapiroS q).toNat by omega,
            rudinShapiroOmega_two_mul (by omega)]; omega
        · rw [rudinShapiroS_four_mul_add_two]
          rcases parSign_eq_one_or_neg_one q with hpq | hpq
          · rw [show (2 * rudinShapiroS q + (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q).toNat =
              2 * (rudinShapiroS q).toNat + 1 by rw [hpq]; omega]
            rcases sign_of_parSign_eq_one hpq with ⟨hqe, haq⟩ | ⟨_, haq⟩
            · by_cases hpow2 : ∃ j : ℕ, (rudinShapiroS q).toNat + 1 = 2 ^ j
              · obtain ⟨j, hj⟩ := hpow2
                have hj2 : 2 ≤ j := by rcases j with _ | _ | j <;> omega
                rw [show 2 * (rudinShapiroS q).toNat + 1 = 2 ^ (j + 1) - 1 by
                    rw [pow_succ']; omega,
                  (rudinShapiroOmega_two_pow_sub_one (r := j + 1) (by omega)).1]
                have hq_min : 8 * 4 ^ (j - 2) ≤ 3 * q + 2 := by
                  by_contra hlt_max; push Not at hlt_max
                  have hceil := rudinShapiroS_le_sub_two_pow (d := j - 2) (i := 0) (n := q)
                    (by simpa using hlt_max)
                  rw [show j - 2 + 0 + 2 = j by omega] at hceil
                  have hpos := Nat.one_le_pow j 2 (by decide)
                  have hsq_eq : rudinShapiroS q = (2 : ℤ) ^ j - 1 := by
                    rw [← toNat_rudinShapiroS q, show (rudinShapiroS q).toNat = 2 ^ j - 1 by omega,
                      Nat.cast_sub hpos]; push_cast; rfl
                  omega
                have hexp_omega : 2 ^ (2 * (j + 1) - 1) = 32 * 4 ^ (j - 2) := by
                  obtain ⟨t, rfl⟩ : ∃ t, j = t + 2 := ⟨j - 2, by omega⟩
                  rw [show 2 * (t + 2 + 1) - 1 = 2 * t + 5 by omega, show t + 2 - 2 = t by omega,
                    pow_add, show (4 : ℕ) ^ t = (2 ^ 2) ^ t by rfl, ← pow_mul]; ring
                have := Nat.one_le_pow (j - 2) 4 (by decide); omega
              · push Not at hpow2; have := (ih q (by omega)).2 hqe haq hpow2
                have := rudinShapiroOmega_two_mul_add_one_le (rudinShapiroS q).toNat; omega
            · obtain ⟨hqm1, hto_qm1⟩ := pred_rudinShapiroS_of_sign_neg_one (by omega) haq
              have hle := rudinShapiroOmega_two_mul_add_one_le (rudinShapiroS q).toNat
              rw [← hto_qm1] at hle; have := (ih (q - 1) (by omega)).1 hqm1; omega
          · rw [show (2 * rudinShapiroS q + (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q).toNat =
              2 * (rudinShapiroS q).toNat - 1 by rw [hpq]; omega]
            have := rudinShapiroOmega_two_mul_sub_one_le (k := (rudinShapiroS q).toNat) (by omega)
            omega
        · rw [rudinShapiroS_four_mul_add_three,
            show (2 * rudinShapiroS q).toNat = 2 * (rudinShapiroS q).toNat by omega,
            rudinShapiroOmega_two_mul (by omega)]; omega
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact absurd (by simp : (rudinShapiroS 0).toNat + 1 = 2 ^ 1) (hnotpow 1)
      · rcases eq_or_ne n 2 with rfl | hn2_ne
        · exact absurd (by rw [rudinShapiroS_two]; rfl) (hnotpow 2)
        · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 4 * m ∨ n = 4 * m + 2 := by
            obtain ⟨u, rfl⟩ := heven; rcases Nat.even_or_odd' u with ⟨m, rfl | rfl⟩
            · exact ⟨m, Or.inl (by ring)⟩
            · exact ⟨m, Or.inr (by ring)⟩
          · have hm_pos : 1 ≤ m := by omega
            have ham : TauCeti.rudinShapiroSign m = 1 := by rw [← sign_four_mul]; exact ha
            have hsm_pos := one_le_rudinShapiroS m
            have hto : (rudinShapiroS (4 * m)).toNat + 1 = 2 * (rudinShapiroS m).toNat := by
              rw [rudinShapiroS_four_mul, ham]; omega
            have hm2 : 2 ≤ m := by
              rcases eq_or_lt_of_le hm_pos with rfl | hgt
              · exact absurd (by rw [hto, rudinShapiroS_one]; rfl) (hnotpow 2)
              · omega
            rw [hto, rudinShapiroOmega_two_mul (by omega)]
            have := (ih m (by omega)).1 hm2; omega
          · have hm_pos : 1 ≤ m := by omega
            have hpm : (-1 : ℤ) ^ m * TauCeti.rudinShapiroSign m = 1 := by
              rw [← sign_four_mul_add_two]; exact ha
            have hsm_pos := one_le_rudinShapiroS m
            have hto : (rudinShapiroS (4 * m + 2)).toNat + 1 =
                2 * ((rudinShapiroS m).toNat + 1) := by
              rw [rudinShapiroS_four_mul_add_two, hpm]; omega
            rw [hto, rudinShapiroOmega_two_mul (by omega)]
            rcases sign_of_parSign_eq_one hpm with ⟨hme, ham⟩ | ⟨_, ham⟩
            · have := (ih m (by omega)).2 hme ham fun r hr_eq ↦
                hnotpow (r + 1) (by rw [hto, hr_eq, pow_succ'])
              omega
            · obtain ⟨hmm1, hto_m1⟩ := pred_rudinShapiroS_of_sign_neg_one hm_pos ham
              rw [← hto_m1]; have := (ih (m - 1) (by omega)).1 hmm1; omega

/-- Sharp linear upper bound $3\omega(s(n)) + 2 \le 10n$ for all $n \ge 2$. -/
theorem rudinShapiroOmega_rudinShapiroS_le {n : ℕ} (hn : 2 ≤ n) :
    3 * rudinShapiroOmega (rudinShapiroS n).toNat + 2 ≤ 10 * n :=
  (omega_rudinShapiroS_mutual n).1 hn

/-- Real division form $\omega(s(n)) \le (10n - 2) / 3$ for all $n \ge 2$. -/
theorem rudinShapiroOmega_rudinShapiroS_le_real {n : ℕ} (hn : 2 ≤ n) :
    (rudinShapiroOmega (rudinShapiroS n).toNat : ℝ) ≤ (10 * (n : ℝ) - 2) / 3 := by
  have h : (3 * rudinShapiroOmega (rudinShapiroS n).toNat + 2 : ℝ) ≤ (10 * n : ℕ) := by
    exact_mod_cast rudinShapiroOmega_rudinShapiroS_le hn
  push_cast at h; linarith

private lemma rudinShapiroS_two_pow_odd_priv (i : ℕ) :
    rudinShapiroS (2 ^ (2 * i + 1)) = (2 : ℤ) ^ (i + 1) + 1 := by
  induction i with
  | zero => simpa using rudinShapiroS_two
  | succ i ih =>
    rw [show 2 ^ (2 * (i + 1) + 1) = 4 * 2 ^ (2 * i + 1) by ring, rudinShapiroS_four_mul, ih,
      TauCeti.rudinShapiroSign_two_pow]; ring

/-- Optimality of $3\omega(s(n)) + 2 \le 10n$: equality holds at $n = 2^{2i + 1}$ for every
$i \in \mathbb{N}$. -/
theorem rudinShapiroOmega_rudinShapiroS_two_pow_odd (i : ℕ) :
    3 * rudinShapiroOmega (rudinShapiroS (2 ^ (2 * i + 1))).toNat + 2 =
      10 * 2 ^ (2 * i + 1) := by
  rw [toNat_rudinShapiroS_eq_iff.mpr (by rw [rudinShapiroS_two_pow_odd_priv]; rfl)]
  induction i with
  | zero =>
    have hw3 : rudinShapiroOmega 3 = 6 := by
      simpa using (rudinShapiroOmega_two_pow_sub_one (r := 2) (by decide)).1
    norm_num [hw3]
  | succ i ih =>
    have h2 : 2 ≤ 2 ^ (i + 1) := by rw [pow_succ']; have := Nat.one_le_pow i 2 (by decide); omega
    have hnotpow : ∀ r : ℕ, 2 ≤ r → 2 ^ (i + 1) + 1 ≠ 2 ^ r := fun r hr _ ↦ by
      obtain ⟨u, rfl⟩ : ∃ u, r = u + 2 := ⟨r - 2, by omega⟩
      have : (2 ^ (i + 1) + 1) % 2 = 1 := by rw [pow_succ']; omega
      have : 2 ^ (u + 2) % 2 = 0 := by rw [pow_succ']; omega
      omega
    rw [show 2 ^ (i + 1 + 1) + 1 = 2 * 2 ^ (i + 1) + 1 by ring,
      rudinShapiroOmega_two_mul_add_one h2 hnotpow,
      show 2 ^ (2 * (i + 1) + 1) = 4 * 2 ^ (2 * i + 1) by ring]; linarith

/-! ### `(2, 4)`-Synchronization of `ω(k)` and `ω(n + 1) - ω(n)` -/

private def kStep (st : Fin 5) (b : Fin 2) : Fin 5 :=
  match st.val, b.val with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, _ => 3
  | 2, 0 => 2 | 2, _ => 4
  | 3, 0 => 4 | 3, _ => 3
  | _, _ => 4

private def kState (k : ℕ) : Fin 5 :=
  (msdDigits 2 k).foldl kStep 0

private lemma kState_zero : kState 0 = 0 := by simp [kState]

private lemma kState_two_mul_add (k : ℕ) (b : Fin 2) :
    kState (2 * k + b.val) = kStep (kState k) b := by
  by_cases h0 : k = 0 ∧ b.val = 0
  · obtain ⟨rfl, hb0⟩ := h0
    have hb : b = 0 := Fin.ext hb0
    rw [mul_zero, hb, Fin.val_zero, add_zero, kState_zero]; rfl
  · have hor : k ≠ 0 ∨ b.val ≠ 0 := by omega
    simp [kState, msdDigits_mul_add (b := 2) (by decide) b.isLt hor]

private lemma not_two_pow_of_odd_ge_three {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (r : ℕ) :
    m ≠ 2 ^ r := by
  rcases r with _ | r
  · omega
  · rw [pow_succ']; omega

private lemma fin5_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma kState_props :
    ∀ k : ℕ,
      (kState k = 0 → k = 0) ∧
        (kState k = 1 → k = 1) ∧
        (kState k = 2 → ∃ r : ℕ, 1 ≤ r ∧ k = 2 ^ r) ∧
        (kState k = 3 → ∃ r : ℕ, 2 ≤ r ∧ k = 2 ^ r - 1) ∧
        (kState k = 4 → 2 ≤ k ∧ (∀ r : ℕ, k ≠ 2 ^ r) ∧ (∀ r : ℕ, 2 ≤ r → k + 1 ≠ 2 ^ r)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [kState_zero]
      exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    · obtain ⟨q, b, rfl⟩ : ∃ (q : ℕ) (b : Fin 2), k = 2 * q + b.val :=
        ⟨k / 2, ⟨k % 2, Nat.mod_lt _ (by decide)⟩, by dsimp only; omega⟩
      obtain ⟨ih0, ih1, ih2, ih3, ih4⟩ := ih q (by omega)
      rw [kState_two_mul_add q b]
      rcases fin5_cases (kState q) with hst | hst | hst | hst | hst <;>
        rcases fin2_cases b with rfl | rfl <;> rw [hst]
      · simp only [Fin.val_zero] at hk0; exfalso; have := ih0 hst; omega
      · have hq0 := ih0 hst; subst hq0
        exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ rfl, fun h ↦ absurd h (by decide),
          fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      · have hq1 := ih1 hst; subst hq1
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun _ ↦ ⟨1, le_rfl, rfl⟩, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      · have hq1 := ih1 hst; subst hq1
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun h ↦ absurd h (by decide), fun _ ↦ ⟨2, le_rfl, rfl⟩, fun h ↦ absurd h (by decide)⟩
      · obtain ⟨m, hm1, rfl⟩ := ih2 hst
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun _ ↦ ⟨m + 1, by omega, by rw [show (0 : Fin 2).val = 0 from rfl, add_zero, pow_succ']⟩,
          fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      · obtain ⟨m, hm1, rfl⟩ := ih2 hst
        have hpos := Nat.one_le_pow m 2 (by decide)
        have hm2 : 2 ≤ 2 ^ m := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm1
          rw [pow_succ']; have := Nat.one_le_pow t 2 (by decide); omega
        have h2e : 2 ^ m % 2 = 0 := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm1; rw [pow_succ']; omega
        have hb1 : (1 : Fin 2).val = 1 := rfl
        refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun _ ↦ ⟨by rw [hb1]; omega, ?_, ?_⟩⟩
        · rw [hb1]; exact not_two_pow_of_odd_ge_three (by omega) (by omega)
        · rw [hb1]; intro s hs2 heq
          obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
          rw [pow_succ'] at heq
          exact not_two_pow_of_odd_ge_three (m := 2 ^ m + 1)
            (by omega) (by omega) u (by omega)
      · obtain ⟨m, hm2, rfl⟩ := ih3 hst
        have hm_ge4 : 4 ≤ 2 ^ m := by
          obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
          rw [pow_add]; have := Nat.one_le_pow t 2 (by decide); omega
        have h2e : 2 ^ m % 2 = 0 := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm2; rw [pow_add]; omega
        have hb0 : (0 : Fin 2).val = 0 := rfl
        refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun _ ↦ ⟨by rw [hb0]; omega, ?_, ?_⟩⟩
        · rw [hb0, add_zero]; intro s heq
          rcases s with _ | s
          · omega
          · rw [pow_succ'] at heq
            exact not_two_pow_of_odd_ge_three (m := 2 ^ m - 1) (by omega) (by omega) s (by omega)
        · rw [hb0, add_zero]; intro s _ heq
          exact not_two_pow_of_odd_ge_three (m := 2 * (2 ^ m - 1) + 1) (by omega) (by omega) s heq
      · obtain ⟨m, hm2, rfl⟩ := ih3 hst
        have hpos := Nat.one_le_pow m 2 (by decide)
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun h ↦ absurd h (by decide),
          fun _ ↦ ⟨m + 1, by omega, by rw [show (1 : Fin 2).val = 1 from rfl, pow_succ']; omega⟩,
          fun h ↦ absurd h (by decide)⟩
      · obtain ⟨hq2, hnp, _⟩ := ih4 hst
        have hb0 : (0 : Fin 2).val = 0 := rfl
        refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun _ ↦ ⟨by rw [hb0]; omega, ?_, ?_⟩⟩
        · rw [hb0, add_zero]; intro s heq
          rcases s with _ | s
          · omega
          · rw [pow_succ'] at heq; exact hnp s (by omega)
        · rw [hb0, add_zero]; intro s _ heq
          exact not_two_pow_of_odd_ge_three (m := 2 * q + 1) (by omega) (by omega) s heq
      · obtain ⟨hq2, _, hnp1⟩ := ih4 hst
        have hb1 : (1 : Fin 2).val = 1 := rfl
        refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun _ ↦ ⟨by rw [hb1]; omega, ?_, ?_⟩⟩
        · rw [hb1]; exact not_two_pow_of_odd_ge_three (by omega) (by omega)
        · rw [hb1]; intro s hs2 heq
          obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
          rw [pow_succ'] at heq
          have hu2 : 2 ≤ u := by rcases u with _ | _ | u <;> omega
          exact hnp1 u hu2 (by omega)

private def encode5 (δ : ℤ) : Option (Fin 5) :=
  if h : -2 ≤ δ ∧ δ ≤ 2 then some ⟨(δ + 2).toNat, by omega⟩ else none

private def stepEnc5 (opt : Option (Fin 5)) (e : ℤ) (d : Fin 4) : Option (Fin 5) :=
  match opt with
  | none => none
  | some u => encode5 (4 * ((u.val : ℤ) - 2) + e - (d.val : ℤ))

private lemma stepEnc5_encode5 (δ e : ℤ) (he : -6 ≤ e ∧ e ≤ 6) (d : Fin 4) :
    stepEnc5 (encode5 δ) e d = encode5 (4 * δ + e - (d.val : ℤ)) := by
  have hd := d.isLt
  by_cases hδ : -2 ≤ δ ∧ δ ≤ 2
  · have hδeq : ((δ + 2).toNat : ℤ) - 2 = δ := by
      have := Int.toNat_of_nonneg (show 0 ≤ δ + 2 by omega); omega
    simp only [encode5, hδ, and_self, ↓reduceDIte, stepEnc5]
    rw [show ((⟨(δ + 2).toNat, by omega⟩ : Fin 5).val : ℤ) - 2 = δ from hδeq]
  · have hout : ¬(-2 ≤ 4 * δ + e - (d.val : ℤ) ∧ 4 * δ + e - (d.val : ℤ) ≤ 2) := by omega
    rw [encode5, dite_eq_right (fun h ↦ False.elim (hδ h)),
      encode5, dite_eq_right (fun h ↦ False.elim (hout h))]; rfl

private lemma encode5_eq_some_two_iff (δ : ℤ) : encode5 δ = some 2 ↔ δ = 0 := by
  by_cases hδ : -2 ≤ δ ∧ δ ≤ 2
  · simp only [encode5, hδ, and_self, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]
    change (δ + 2).toNat = 2 ↔ δ = 0; omega
  · simp only [encode5, hδ, ↓reduceDIte, reduceCtorEq, false_iff]; omega

private def twoFourPairDFA (rule : Fin 5 → Fin 2 → (Fin 2 × ℤ) × (Fin 2 × ℤ)) (selSecond : Bool) :
    DFA (Fin 2 × Fin 4) (Fin 5 × Option (Fin 5) × Option (Fin 5)) where
  step q a :=
    let ((i₀, e₀), (i₁, e₁)) := rule q.1 a.1
    let src₀ := if i₀ = 0 then q.2.1 else q.2.2
    let src₁ := if i₁ = 0 then q.2.1 else q.2.2
    (kStep q.1 a.1, stepEnc5 src₀ e₀ a.2, stepEnc5 src₁ e₁ a.2)
  start := (0, some 2, some 2)
  accept := {q | (if selSecond then q.2.2 == some 2 else q.2.1 == some 2) = true}

private lemma twoFourPairDFA_eval_eq (rule : Fin 5 → Fin 2 → (Fin 2 × ℤ) × (Fin 2 × ℤ))
    (selSecond : Bool) (f₀ f₁ : ℕ → ℕ) (hf₀0 : f₀ 0 = 0) (hf₁0 : f₁ 0 = 0)
    (hbd : ∀ st b,
      (-6 ≤ (rule st b).1.2 ∧ (rule st b).1.2 ≤ 6) ∧
        (-6 ≤ (rule st b).2.2 ∧ (rule st b).2.2 ≤ 6))
    (hrec : ∀ k (b : Fin 2),
      let ((i₀, e₀), (i₁, e₁)) := rule (kState k) b
      (f₀ (2 * k + b.val) : ℤ) = 4 * ((if i₀ = 0 then f₀ k else f₁ k) : ℤ) + e₀ ∧
        (f₁ (2 * k + b.val) : ℤ) = 4 * ((if i₁ = 0 then f₀ k else f₁ k) : ℤ) + e₁)
    (w : List (Fin 2 × Fin 4)) :
    (twoFourPairDFA rule selSecond).eval w =
      (kState (msdValue 2 (w.map Prod.fst)),
        encode5 ((f₀ (msdValue 2 (w.map Prod.fst)) : ℤ) - (msdValue 4 (w.map Prod.snd) : ℤ)),
        encode5 ((f₁ (msdValue 2 (w.map Prod.fst)) : ℤ) - (msdValue 4 (w.map Prod.snd) : ℤ))) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [twoFourPairDFA, kState_zero, hf₀0, hf₁0, encode5]
  | append_singleton xs a ih =>
    rw [DFA.eval_append_singleton, ih, List.map_append, List.map_singleton, msdValue_snoc,
      mul_comm _ 2, List.map_append, List.map_singleton, msdValue_snoc, mul_comm _ 4]
    set k := msdValue 2 (xs.map Prod.fst)
    set n := msdValue 4 (xs.map Prod.snd)
    obtain ⟨hb₀, hb₁⟩ := hbd (kState k) a.1
    have hr := hrec k a.1
    dsimp only [twoFourPairDFA] at hr ⊢
    rw [kState_two_mul_add]
    congr 1; congr 1
    · by_cases h0 : (rule (kState k) a.1).1.1 = 0 <;>
        simp only [h0, ↓reduceIte] at hr ⊢ <;>
        rw [stepEnc5_encode5 _ _ hb₀, hr.1] <;> congr 1 <;> push_cast <;> ring
    · by_cases h1 : (rule (kState k) a.1).2.1 = 0 <;>
        simp only [h1, ↓reduceIte] at hr ⊢ <;>
        rw [stepEnc5_encode5 _ _ hb₁, hr.2] <;> congr 1 <;> push_cast <;> ring

private def omegaRule (st : Fin 5) (b : Fin 2) : (Fin 2 × ℤ) × (Fin 2 × ℤ) :=
  match st, b with
  | 0, 0 => ((0, 0), (0, 0))
  | 0, _ => ((0, 0), (0, 3))
  | 1, 0 | 3, 0 => ((0, 3), (0, 6))
  | 1, _ | 3, _ => ((0, 6), (1, 3))
  | _, 0 => ((0, 3), (1, 2))
  | _, _ => ((1, 2), (1, 3))

private lemma omegaRule_spec (k : ℕ) (b : Fin 2) :
    let ((i₀, e₀), (i₁, e₁)) := omegaRule (kState k) b
    (rudinShapiroOmega (2 * k + b.val) : ℤ) =
        4 * ((if i₀ = 0 then rudinShapiroOmega k else rudinShapiroOmega (k + 1)) : ℤ) + e₀ ∧
      (rudinShapiroOmega (2 * k + b.val + 1) : ℤ) =
        4 * ((if i₁ = 0 then rudinShapiroOmega k else rudinShapiroOmega (k + 1)) : ℤ) + e₁ := by
  have hw2 : rudinShapiroOmega 2 = 3 := by simpa using rudinShapiroOmega_two_pow 1
  have hw3 : rudinShapiroOmega 3 = 6 := by
    simpa using (rudinShapiroOmega_two_pow_sub_one (r := 2) (by decide)).1
  have hw4 : rudinShapiroOmega 4 = 15 := by simpa using rudinShapiroOmega_two_pow 2
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := kState_props k
  rcases fin5_cases (kState k) with hst | hst | hst | hst | hst <;>
    rcases fin2_cases b with rfl | rfl <;> rw [hst]
  · have hk := hp0 hst; subst hk; simp [omegaRule]
  · have hk := hp0 hst; subst hk; simp [omegaRule, hw2]
  · have hk := hp1 hst; subst hk; simp [omegaRule, hw2, hw3]
  · have hk := hp1 hst; subst hk; simp [omegaRule, hw2, hw3, hw4]
  · obtain ⟨m, hm1, rfl⟩ := hp2 hst
    have hk2 : 2 ≤ 2 ^ m := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm1; rw [pow_succ']
      have := Nat.one_le_pow t 2 (by decide); omega
    have h2e : 2 ^ m % 2 = 0 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm1; rw [pow_succ']; omega
    have hnotpow : ∀ r : ℕ, 2 ≤ r → 2 ^ m + 1 ≠ 2 ^ r := by
      intro r _ heq; exact not_two_pow_of_odd_ge_three (by omega) (by omega) r heq
    have hev := rudinShapiroOmega_two_mul (n := 2 ^ m) (by omega)
    have hod := rudinShapiroOmega_two_mul_add_one hk2 hnotpow
    rw [show omegaRule 2 0 = ((0, 3), (1, 2)) from rfl]
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right h10, show (0 : Fin 2).val = 0 from rfl, add_zero]; omega
  · obtain ⟨m, hm1, rfl⟩ := hp2 hst
    have hk2 : 2 ≤ 2 ^ m := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm1; rw [pow_succ']
      have := Nat.one_le_pow t 2 (by decide); omega
    have h2e : 2 ^ m % 2 = 0 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm1; rw [pow_succ']; omega
    have hnotpow : ∀ r : ℕ, 2 ≤ r → 2 ^ m + 1 ≠ 2 ^ r := by
      intro r _ heq; exact not_two_pow_of_odd_ge_three (by omega) (by omega) r heq
    have hod := rudinShapiroOmega_two_mul_add_one hk2 hnotpow
    have hev1 := rudinShapiroOmega_two_mul (n := 2 ^ m + 1) (by omega)
    rw [show omegaRule 2 1 = ((1, 2), (1, 3)) from rfl]
    dsimp only
    rw [ite_eq_right h10, show (1 : Fin 2).val = 1 from rfl,
      show 2 * 2 ^ m + 1 + 1 = 2 * (2 ^ m + 1) by omega]; omega
  · obtain ⟨m, hm2, rfl⟩ := hp3 hst
    have hm_ge4 : 4 ≤ 2 ^ m := by
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
      rw [pow_add]; have := Nat.one_le_pow t 2 (by decide); omega
    have hev := rudinShapiroOmega_two_mul (n := 2 ^ m - 1) (by omega)
    have hw_cur := (rudinShapiroOmega_two_pow_sub_one hm2).1
    have hw_nxt := (rudinShapiroOmega_two_pow_sub_one (r := m + 1) (by omega)).1
    have hstep_m : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by rw [pow_succ']; omega
    have hexp_m : 2 ^ (2 * (m + 1) - 1) = 4 * 2 ^ (2 * m - 1) := by
      rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, pow_add]; ring
    have h2pos2 : 2 ≤ 2 ^ (2 * m - 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
      rw [show 2 * (t + 2) - 1 = 2 * t + 3 by omega, pow_add]
      have := Nat.one_le_pow (2 * t) 2 (by decide); omega
    rw [show omegaRule 3 0 = ((0, 3), (0, 6)) from rfl]
    dsimp only
    rw [ite_eq_left rfl, show (0 : Fin 2).val = 0 from rfl, add_zero, hstep_m]; omega
  · obtain ⟨m, hm2, rfl⟩ := hp3 hst
    have hm_ge4 : 4 ≤ 2 ^ m := by
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
      rw [pow_add]; have := Nat.one_le_pow t 2 (by decide); omega
    have hw_cur := (rudinShapiroOmega_two_pow_sub_one hm2).1
    have hw_nxt := (rudinShapiroOmega_two_pow_sub_one (r := m + 1) (by omega)).1
    have hstep_m : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by rw [pow_succ']; omega
    have hexp_m : 2 ^ (2 * (m + 1) - 1) = 4 * 2 ^ (2 * m - 1) := by
      rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, pow_add]; ring
    have h2pos2 : 2 ≤ 2 ^ (2 * m - 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
      rw [show 2 * (t + 2) - 1 = 2 * t + 3 by omega, pow_add]
      have := Nat.one_le_pow (2 * t) 2 (by decide); omega
    have hev1 := rudinShapiroOmega_two_mul (n := 2 ^ m - 1 + 1) (by omega)
    rw [show omegaRule 3 1 = ((0, 6), (1, 3)) from rfl]
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right h10, show (1 : Fin 2).val = 1 from rfl,
      show 2 * (2 ^ m - 1) + 1 + 1 = 2 * (2 ^ m - 1 + 1) by omega, hstep_m]; omega
  · obtain ⟨hk2, _, hnp1⟩ := hp4 hst
    have hev := rudinShapiroOmega_two_mul (n := k) (by omega)
    have hod := rudinShapiroOmega_two_mul_add_one hk2 hnp1
    rw [show omegaRule 4 0 = ((0, 3), (1, 2)) from rfl]
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right h10, show (0 : Fin 2).val = 0 from rfl, add_zero]; omega
  · obtain ⟨hk2, _, hnp1⟩ := hp4 hst
    have hod := rudinShapiroOmega_two_mul_add_one hk2 hnp1
    have hev1 := rudinShapiroOmega_two_mul (n := k + 1) (by omega)
    rw [show omegaRule 4 1 = ((1, 2), (1, 3)) from rfl]
    dsimp only
    rw [ite_eq_right h10, show (1 : Fin 2).val = 1 from rfl,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega]; omega

/-- The last-occurrence function $\omega(k)$ is $(2, 4)$-synchronized. -/
theorem isSynchronized_rudinShapiroOmega : IsSynchronized 2 4 rudinShapiroOmega := by
  refine IsSynchronized.of_dfa (twoFourPairDFA omegaRule false)
    (isSynchronizedBy_iff.mpr fun w ↦ ?_)
  rw [DFA.mem_accepts, twoFourPairDFA_eval_eq omegaRule false rudinShapiroOmega
    (fun k ↦ rudinShapiroOmega (k + 1)) rudinShapiroOmega_zero rudinShapiroOmega_one
    (fun st b ↦ by fin_cases st <;> fin_cases b <;> decide) omegaRule_spec w]
  change (encode5 _ == some 2) = true ↔ _
  rw [beq_iff_eq, encode5_eq_some_two_iff]; omega

private def omegaDiffRule (st : Fin 5) (b : Fin 2) : (Fin 2 × ℤ) × (Fin 2 × ℤ) :=
  match st, b with
  | 0, 0 => ((0, 0), (0, 0))
  | 0, _ => ((0, 0), (0, 3))
  | 1, 0 | 3, 0 => ((0, 0), (0, 3))
  | 1, _ | 3, _ => ((0, 0), (1, -3))
  | _, 0 => ((0, 0), (1, -1))
  | _, _ => ((0, 0), (0, 1))

private lemma rudinShapiroOmega_le_succ (k : ℕ) :
    rudinShapiroOmega k ≤ rudinShapiroOmega (k + 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact le_of_lt (rudinShapiroOmega_lt_succ (by omega))

private lemma omegaDiffRule_spec (k : ℕ) (b : Fin 2) :
    let ((i₀, e₀), (i₁, e₁)) := omegaDiffRule (kState k) b
    ((0 : ℕ) : ℤ) =
        4 * (if i₀ = 0 then ((0 : ℕ) : ℤ) else
          ((rudinShapiroOmega (k + 1) - rudinShapiroOmega k : ℕ) : ℤ)) + e₀ ∧
      ((rudinShapiroOmega (2 * k + b.val + 1) - rudinShapiroOmega (2 * k + b.val) : ℕ) : ℤ) =
        4 * (if i₁ = 0 then ((0 : ℕ) : ℤ) else
          ((rudinShapiroOmega (k + 1) - rudinShapiroOmega k : ℕ) : ℤ)) + e₁ := by
  have hrel : ∀ st : Fin 5, ∀ b : Fin 2,
      (omegaDiffRule st b).1 = (0, 0) ∧
      ((omegaDiffRule st b).2.1 = 0 → (omegaRule st b).1.1 = (omegaRule st b).2.1 ∧
        (omegaDiffRule st b).2.2 = (omegaRule st b).2.2 - (omegaRule st b).1.2) ∧
      ((omegaDiffRule st b).2.1 ≠ 0 → (omegaRule st b).1.1 = 0 ∧ (omegaRule st b).2.1 = 1 ∧
        (omegaDiffRule st b).2.2 = (omegaRule st b).2.2 - (omegaRule st b).1.2) := by decide
  obtain ⟨h1, h0eq, h1eq⟩ := hrel (kState k) b
  have hr := omegaRule_spec k b
  rcases h_om : omegaRule (kState k) b with ⟨⟨i₀, e₀⟩, ⟨i₁, e₁⟩⟩
  rcases h_df : omegaDiffRule (kState k) b with ⟨⟨j₀, d₀⟩, ⟨j₁, d₁⟩⟩
  rw [h_om] at hr h0eq h1eq
  rw [h_df] at h1 h0eq h1eq
  dsimp only at hr h1 h0eq h1eq ⊢
  have hsub1 : ((rudinShapiroOmega (k + 1) - rudinShapiroOmega k : ℕ) : ℤ) =
      (rudinShapiroOmega (k + 1) : ℤ) - rudinShapiroOmega k :=
    Int.ofNat_sub (rudinShapiroOmega_le_succ k)
  have hsub2 :
      ((rudinShapiroOmega (2 * k + b.val + 1) - rudinShapiroOmega (2 * k + b.val) : ℕ) : ℤ) =
        (rudinShapiroOmega (2 * k + b.val + 1) : ℤ) - rudinShapiroOmega (2 * k + b.val) :=
    Int.ofNat_sub (rudinShapiroOmega_le_succ (2 * k + b.val))
  refine ⟨?_, ?_⟩
  · have hj0 : j₀ = 0 := congrArg Prod.fst h1
    have hd0 : d₀ = 0 := congrArg Prod.snd h1
    rw [ite_eq_left hj0, hd0]; norm_num
  · by_cases hj1 : j₁ = 0
    · obtain ⟨hi, hd⟩ := h0eq hj1
      rw [ite_eq_left hj1, hd, hsub2]
      rw [← hi] at hr
      by_cases hi0 : i₀ = 0
      · rw [ite_eq_left hi0] at hr; omega
      · rw [ite_eq_right hi0] at hr; omega
    · obtain ⟨hi0, hi1, hd⟩ := h1eq hj1
      have hi1ne : i₁ ≠ 0 := by rw [hi1]; decide
      rw [ite_eq_right hj1, hd, hsub1, hsub2]
      rw [ite_eq_left hi0, ite_eq_right hi1ne] at hr; omega

/-- The first-difference function $n \mapsto \omega(n + 1) - \omega(n)$ is $(2, 4)$-synchronized. -/
theorem isSynchronized_rudinShapiroOmega_diff :
    IsSynchronized 2 4 (fun n ↦ rudinShapiroOmega (n + 1) - rudinShapiroOmega n) := by
  refine IsSynchronized.of_dfa (twoFourPairDFA omegaDiffRule true)
    (isSynchronizedBy_iff.mpr fun w ↦ ?_)
  rw [DFA.mem_accepts, twoFourPairDFA_eval_eq omegaDiffRule true (fun _ ↦ 0)
    (fun k ↦ rudinShapiroOmega (k + 1) - rudinShapiroOmega k) rfl (by simp)
    (fun st b ↦ by fin_cases st <;> fin_cases b <;> decide) omegaDiffRule_spec w]
  change (encode5 _ == some 2) = true ↔ _
  rw [beq_iff_eq, encode5_eq_some_two_iff]; omega

end Papers.arxiv_2302_00405
