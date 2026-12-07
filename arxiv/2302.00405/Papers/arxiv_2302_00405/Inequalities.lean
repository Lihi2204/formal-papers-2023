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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Computability.RegularExpressions
public import Papers.arxiv_2302_00405.LastOccurrence

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Brillhart–Morton Inequalities, Exceptional Base-`4` Languages, and `ω` Bounds

This module formalizes Section 7 (*Inequalities*) of Narad Rampersad and Jeffrey Shallit,
*Rudin-Shapiro Sums Via Automata Theory and Logic* (`arXiv:2302.00405v3`), under standard Lean
axioms:

1. **Unboundedness and pseudo-square bounds for $s(n)$** (`rssums3.tex:884-977`, Theorem 14
   `\label{rsbounds}`, Lemma 15 `\label{pseudosquare}`, Lemma 16 `\label{lemma13}`, Corollary 17):
   unboundedness of $s(n)$ and $t(n)$, $(3n + 7) / 5 \le m(s(n)) \le 3n + 1$ for $n \ge 1$,
   infinitude of equality witnesses for both bounds, and $\sqrt{(3n + 7) / 5} \le s(n)$.
2. **Exceptional set, interval partition $I_k$, $J_{k, i}$, $M_k$, and $s(n) \le \sqrt{6n}$**
   (`rssums3.tex:984-1080`, Theorem 18): base-$4$ regular-expression characterization
   $m(s(n)) > 2n \iff (n)_4 \in \{0, 2\}^* \cup \{0, 2\}^* 1 \{1, 3\}^*$, interval partition
   $J_{k, i} = [M_k - M_i, M_k - M_{i - 1})$ of $I'_k = [2^{2k + 1}, M_k]$, bounds on $I_k$,
   $J_{k, i}$, and $M_k$, full coverage of $n \ge 1$, and $s(n) \le \sqrt{6n}$.
3. **Pseudo-square bound for $t(n)$, Brillhart–Morton bounds, and $\omega$ bounds**
   (`rssums3.tex:893-900`, `1083-1141`, Lemma 19 `\label{thm17}`, Theorem 20, Lemma 21,
   Corollary 22): $m(t(n)) \le n + 1$ with equality iff $(n)_4 \in (0 \cup 11^*0)^* 3^*$,
   $t(n) \le \sqrt{3n}$, the combined Brillhart–Morton bounds, $\omega(k) \le \frac{5}{3} m(k)$,
   and $\omega(k) \le \frac{5}{3} k^2$.

## Main declarations

- `Papers.arxiv_2302_00405.not_bddAbove_range_rudinShapiroS`,
  `Papers.arxiv_2302_00405.not_bddAbove_range_rudinShapiroT`,
  `Papers.arxiv_2302_00405.pseudoSquare_rudinShapiroS_nat_bounds`,
  `Papers.arxiv_2302_00405.pseudoSquare_rudinShapiroS_bounds`,
  `Papers.arxiv_2302_00405.infinite_pseudoSquare_rudinShapiroS_eq_lower`,
  `Papers.arxiv_2302_00405.infinite_pseudoSquare_rudinShapiroS_eq_upper`,
  `Papers.arxiv_2302_00405.sqrt_three_mul_add_seven_div_five_le_rudinShapiroS`.
- `Papers.arxiv_2302_00405.rudinShapiroExceptionalRegex`,
  `Papers.arxiv_2302_00405.two_mul_lt_pseudoSquare_rudinShapiroS_iff`,
  `Papers.arxiv_2302_00405.intervalJ`, `Papers.arxiv_2302_00405.mem_intervalJ_iff`,
  `Papers.arxiv_2302_00405.biUnion_intervalJ_union_singleton`,
  `Papers.arxiv_2302_00405.rudinShapiroS_le_on_interval_I`,
  `Papers.arxiv_2302_00405.rudinShapiroS_le_on_interval_J`,
  `Papers.arxiv_2302_00405.rudinShapiroS_sq_lt_six_mul_maxArg`,
  `Papers.arxiv_2302_00405.rudinShapiroS_interval_cover`,
  `Papers.arxiv_2302_00405.rudinShapiroS_le_sqrt_six_mul`.
- `Papers.arxiv_2302_00405.rudinShapiroMTRegex`,
  `Papers.arxiv_2302_00405.pseudoSquare_rudinShapiroT_le_and_eq_iff`,
  `Papers.arxiv_2302_00405.rudinShapiroT_le_sqrt_three_mul`,
  `Papers.arxiv_2302_00405.brillhart_morton_bounds`,
  `Papers.arxiv_2302_00405.rudinShapiroOmega_le_five_div_three_pseudoSquare`,
  `Papers.arxiv_2302_00405.rudinShapiroOmega_le_five_div_three_sq`.

## Source correspondence

- `rssums3.tex:884-977` (Section 7, Theorem 14 `\label{rsbounds}`, Lemma 16 `\label{lemma13}`,
  Corollary 17): `not_bddAbove_range_rudinShapiroS`, `not_bddAbove_range_rudinShapiroT`,
  `pseudoSquare_rudinShapiroS_nat_bounds`, `pseudoSquare_rudinShapiroS_bounds`,
  `infinite_pseudoSquare_rudinShapiroS_eq_lower`, `infinite_pseudoSquare_rudinShapiroS_eq_upper`,
  `sqrt_three_mul_add_seven_div_five_le_rudinShapiroS`, `brillhart_morton_bounds`.
- `rssums3.tex:984-1080` (exceptional set `{0,2}* ∪ {0,2}*1{1,3}*`, $I_k$, $J_{k, i}$, $M_k$,
  Theorem 18): `rudinShapiroExceptionalRegex`, `two_mul_lt_pseudoSquare_rudinShapiroS_iff`,
  `intervalJ`, `mem_intervalJ_iff`, `biUnion_intervalJ_union_singleton`,
  `rudinShapiroS_le_on_interval_I`, `rudinShapiroS_le_on_interval_J`,
  `rudinShapiroS_sq_lt_six_mul_maxArg`, `rudinShapiroS_interval_cover`,
  `rudinShapiroS_le_sqrt_six_mul`.
- `rssums3.tex:1083-1141` (Lemma 19 `\label{thm17}`, Theorem 20, Lemma 21, Corollary 22):
  `rudinShapiroMTRegex`, `pseudoSquare_rudinShapiroT_le_and_eq_iff`,
  `rudinShapiroT_le_sqrt_three_mul`, `three_mul_rudinShapiroOmega_le_five_mul_pseudoSquare`,
  `rudinShapiroOmega_le_five_div_three_pseudoSquare`, `rudinShapiroOmega_le_five_div_three_sq`.

## Formalization Notes

None in Section 7.
-/

public section

namespace Papers.arxiv_2302_00405

/-! ### Unboundedness and Base-`4` Sign Helpers -/

/-- The range of the Rudin–Shapiro summatory function $s(n)$ is not bounded above. -/
theorem not_bddAbove_range_rudinShapiroS : ¬ BddAbove (Set.range rudinShapiroS) := by
  rintro ⟨B, hB⟩
  let k : ℕ := B.toNat + 1
  have hle := hB ⟨rudinShapiroOmega k, rfl⟩
  rw [rudinShapiroS_rudinShapiroOmega (by omega)] at hle
  omega

/-- The range of the Rudin–Shapiro alternating sum $t(n)$ is not bounded above. -/
theorem not_bddAbove_range_rudinShapiroT : ¬ BddAbove (Set.range rudinShapiroT) := by
  rintro ⟨B, hB⟩
  let k : ℕ := B.toNat + 1
  obtain ⟨n, hn⟩ := (infinite_rudinShapiroT_preimage k).nonempty
  simp only [Set.mem_ofPred_eq] at hn
  have hle := hB ⟨n, rfl⟩
  rw [hn] at hle
  omega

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

private lemma parSign_eq_one_or_neg_one (n : ℕ) :
    (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n = 1 ∨
      (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n = -1 := by
  rcases neg_one_pow_eq_or ℤ n with hp | hp <;>
    rcases rudinShapiroSign_eq_one_or_neg_one n with h | h <;> rw [hp, h] <;> omega

private lemma rudinShapiroS_two : rudinShapiroS 2 = 3 := by
  simpa using rudinShapiroS_four_mul_add_two 0

private lemma rudinShapiroS_three : rudinShapiroS 3 = 2 := by
  simpa using rudinShapiroS_four_mul_add_three 0

private lemma rudinShapiroSign_two_val : TauCeti.rudinShapiroSign 2 = 1 := by
  simpa using TauCeti.rudinShapiroSign_two_pow 1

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

/-! ### Pseudo-Square Bounds on `s(n)` and Tightness -/

private lemma pseudoSquare_two_mul_sub_one_le {x : ℕ} (hx : 1 ≤ x) :
    pseudoSquare (2 * x - 1) + 3 ≤ 4 * pseudoSquare x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.even_or_odd' x with ⟨u, rfl | rfl⟩
    · rw [show 2 * (2 * u) - 1 = 2 * (2 * u - 1) + 1 by omega, pseudoSquare_two_mul_add_one,
        pseudoSquare_two_mul]
      have := ih u (by omega) (by omega); omega
    · rw [show 2 * (2 * u + 1) - 1 = 2 * (2 * u) + 1 by omega, pseudoSquare_two_mul_add_one,
        pseudoSquare_two_mul, pseudoSquare_two_mul_add_one]; omega

private lemma pseudoSquare_two_mul_sub_one_of_odd {x : ℕ} (hodd : Odd x) :
    pseudoSquare (2 * x - 1) + 3 = 4 * pseudoSquare x := by
  obtain ⟨u, rfl⟩ := hodd
  rw [show 2 * (2 * u + 1) - 1 = 2 * (2 * u) + 1 by omega, pseudoSquare_two_mul_add_one,
    pseudoSquare_two_mul, pseudoSquare_two_mul_add_one]; omega

private lemma three_mul_pseudoSquare_two_pow_sub_one (k : ℕ) :
    3 * pseudoSquare (2 ^ k - 1) = 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos := Nat.one_le_pow k 2 (by decide); have h4pos := Nat.one_le_pow k 4 (by decide)
    rw [show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by rw [pow_succ']; omega,
      pseudoSquare_two_mul_add_one, pow_succ']; omega

private lemma pseudoSquare_rudinShapiroS_upper_aux :
    ∀ n : ℕ, pseudoSquare (rudinShapiroS n).toNat ≤ 3 * n + 1 ∧
      (TauCeti.rudinShapiroSign n = -1 → pseudoSquare (rudinShapiroS n).toNat + 1 ≤ 3 * n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      obtain ⟨hup, hneg⟩ := ih q (by omega)
      have hsq_pos : 1 ≤ (rudinShapiroS q).toNat := by have := one_le_rudinShapiroS q; omega
      have hm1 := pseudoSquare_two_mul_sub_one_le hsq_pos
      interval_cases r
      · rw [add_zero, rudinShapiroS_four_mul, sign_four_mul]
        rcases rudinShapiroSign_eq_one_or_neg_one q with haq | haq
        · rw [show (2 * rudinShapiroS q - TauCeti.rudinShapiroSign q).toNat =
            2 * (rudinShapiroS q).toNat - 1 by omega, haq]
          exact ⟨by omega, fun h ↦ absurd h (by decide)⟩
        · rw [show (2 * rudinShapiroS q - TauCeti.rudinShapiroSign q).toNat =
            2 * (rudinShapiroS q).toNat + 1 by omega, pseudoSquare_two_mul_add_one]
          have := hneg haq; exact ⟨by omega, fun _ ↦ by omega⟩
      · rw [rudinShapiroS_four_mul_add_one, sign_four_mul_add_one,
          show (2 * rudinShapiroS q).toNat = 2 * (rudinShapiroS q).toNat by omega,
          pseudoSquare_two_mul]
        exact ⟨by omega, fun haq ↦ by have := hneg haq; omega⟩
      · rw [rudinShapiroS_four_mul_add_two]
        rcases parSign_eq_one_or_neg_one q with hpq | hpq
        · rw [show (2 * rudinShapiroS q + (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q).toNat =
            2 * (rudinShapiroS q).toNat + 1 by rw [hpq]; omega, pseudoSquare_two_mul_add_one]
          exact ⟨by omega, fun _ ↦ by omega⟩
        · rw [show (2 * rudinShapiroS q + (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q).toNat =
            2 * (rudinShapiroS q).toNat - 1 by rw [hpq]; omega]
          exact ⟨by omega, fun _ ↦ by omega⟩
      · rw [rudinShapiroS_four_mul_add_three,
          show (2 * rudinShapiroS q).toNat = 2 * (rudinShapiroS q).toNat by omega,
          pseudoSquare_two_mul]
        exact ⟨by omega, fun _ ↦ by omega⟩

private lemma pseudoSquare_rudinShapiroS_lower_aux :
    ∀ n : ℕ, 1 ≤ n → 3 * n + 7 ≤ 5 * pseudoSquare (rudinShapiroS n).toNat := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; rcases lt_or_ge n 8 with hn8 | hn8
    · have hm2 : pseudoSquare 2 = 4 := by simpa using pseudoSquare_two_mul 1
      have hm3 : pseudoSquare 3 = 5 := by simpa using pseudoSquare_two_mul_add_one 1
      have hm4 : pseudoSquare 4 = 16 := by simpa using pseudoSquare_two_pow 2
      obtain ⟨hs4, hs5, hs6, hs7⟩ := rudinShapiroS_small
      interval_cases n <;>
        simp only [rudinShapiroS_one, rudinShapiroS_two, rudinShapiroS_three,
          hs4, hs5, hs6, hs7] <;> norm_num [hm2, hm3, hm4]
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hih_q := ih q (by omega) (by omega)
      have hsq_pos : 1 ≤ (rudinShapiroS q).toNat := by have := one_le_rudinShapiroS q; omega
      have hsub_case : ∀ r' ≤ 2,
          (TauCeti.rudinShapiroSign q = 1 ∨ (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q = -1) →
          3 * (4 * q + r') + 7 ≤ 5 * pseudoSquare (2 * (rudinShapiroS q).toNat - 1) := by
        intro r' hr' hsign_cond
        rcases Nat.even_or_odd' q with ⟨m, hqe | hqo⟩
        · have hpar := (rudinShapiroS_and_T_parity q).1
          have hm_eq := pseudoSquare_two_mul_sub_one_of_odd
            (x := (rudinShapiroS q).toNat) ⟨(rudinShapiroS q).toNat / 2, by omega⟩
          omega
        · obtain ⟨u, rfl | rfl⟩ : ∃ u, q = 4 * u + 1 ∨ q = 4 * u + 3 := by
            rcases Nat.even_or_odd' m with ⟨u, rfl | rfl⟩
            · exact ⟨u, Or.inl (by omega)⟩
            · exact ⟨u, Or.inr (by omega)⟩
          · have hau : TauCeti.rudinShapiroSign u = 1 := by
              have := sign_four_mul_add_one u; have := parSign_four_mul_add_one u; omega
            have hsu := one_le_rudinShapiroS u
            rw [show 2 * (rudinShapiroS (4 * u + 1)).toNat - 1 =
                2 * (rudinShapiroS (4 * u)).toNat + 1 by
                  rw [rudinShapiroS_four_mul_add_one, rudinShapiroS_four_mul, hau]; omega,
              pseudoSquare_two_mul_add_one]
            have := ih (4 * u) (by omega) (by omega); omega
          · have hpu : (-1 : ℤ) ^ u * TauCeti.rudinShapiroSign u = -1 := by
              have := sign_four_mul_add_three u; have := parSign_four_mul_add_three u; omega
            have hsu := one_le_rudinShapiroS u
            rw [show 2 * (rudinShapiroS (4 * u + 3)).toNat - 1 =
                2 * (rudinShapiroS (4 * u + 2)).toNat + 1 by
                  rw [rudinShapiroS_four_mul_add_three, rudinShapiroS_four_mul_add_two, hpu]; omega,
              pseudoSquare_two_mul_add_one]
            have := ih (4 * u + 2) (by omega) (by omega); omega
      interval_cases r
      · rw [add_zero, rudinShapiroS_four_mul]
        rcases rudinShapiroSign_eq_one_or_neg_one q with haq | haq
        · rw [show (2 * rudinShapiroS q - TauCeti.rudinShapiroSign q).toNat =
            2 * (rudinShapiroS q).toNat - 1 by omega]
          simpa using hsub_case 0 (by decide) (Or.inl haq)
        · rw [show (2 * rudinShapiroS q - TauCeti.rudinShapiroSign q).toNat =
            2 * (rudinShapiroS q).toNat + 1 by omega, pseudoSquare_two_mul_add_one]; omega
      · rw [rudinShapiroS_four_mul_add_one,
          show (2 * rudinShapiroS q).toNat = 2 * (rudinShapiroS q).toNat by omega,
          pseudoSquare_two_mul]; omega
      · rw [rudinShapiroS_four_mul_add_two]
        rcases parSign_eq_one_or_neg_one q with hpq | hpq
        · rw [show (2 * rudinShapiroS q + (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q).toNat =
            2 * (rudinShapiroS q).toNat + 1 by rw [hpq]; omega, pseudoSquare_two_mul_add_one]; omega
        · rw [show (2 * rudinShapiroS q + (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q).toNat =
            2 * (rudinShapiroS q).toNat - 1 by rw [hpq]; omega]
          exact hsub_case 2 le_rfl (Or.inr hpq)
      · rw [rudinShapiroS_four_mul_add_three,
          show (2 * rudinShapiroS q).toNat = 2 * (rudinShapiroS q).toNat by omega,
          pseudoSquare_two_mul]; omega

/-- Natural-number linear bounds $3n + 7 \le 5 m(s(n))$ and $m(s(n)) \le 3n + 1$ for every
$n \ge 1$. -/
theorem pseudoSquare_rudinShapiroS_nat_bounds {n : ℕ} (hn : 1 ≤ n) :
    3 * n + 7 ≤ 5 * pseudoSquare (rudinShapiroS n).toNat ∧
      pseudoSquare (rudinShapiroS n).toNat ≤ 3 * n + 1 :=
  ⟨pseudoSquare_rudinShapiroS_lower_aux n hn, (pseudoSquare_rudinShapiroS_upper_aux n).1⟩

/-- Real linear bounds $(3n + 7) / 5 \le m(s(n)) \le 3n + 1$ for every $n \ge 1$. -/
theorem pseudoSquare_rudinShapiroS_bounds {n : ℕ} (hn : 1 ≤ n) :
    (3 * (n : ℝ) + 7) / 5 ≤ (pseudoSquare (rudinShapiroS n).toNat : ℝ) ∧
      (pseudoSquare (rudinShapiroS n).toNat : ℝ) ≤ 3 * (n : ℝ) + 1 := by
  obtain ⟨hlo, hhi⟩ := pseudoSquare_rudinShapiroS_nat_bounds hn
  have hlo' : (3 * n + 7 : ℝ) ≤ 5 * (pseudoSquare (rudinShapiroS n).toNat : ℝ) := by
    exact_mod_cast hlo
  exact ⟨by linarith, by exact_mod_cast hhi⟩

private def lowerTightSeq : ℕ → ℕ
  | 0 => 6
  | k + 1 => 4 * lowerTightSeq k + 2

private lemma lowerTightSeq_props (k : ℕ) :
    1 ≤ lowerTightSeq k ∧ rudinShapiroS (lowerTightSeq k) = (2 : ℤ) ^ (k + 1) + 1 ∧
      (-1 : ℤ) ^ lowerTightSeq k * TauCeti.rudinShapiroSign (lowerTightSeq k) = -1 ∧
      5 * pseudoSquare (rudinShapiroS (lowerTightSeq k)).toNat = 3 * lowerTightSeq k + 7 := by
  induction k with
  | zero =>
    dsimp only [lowerTightSeq]
    have hs6 := rudinShapiroS_small.2.2.1
    have hp6 : (-1 : ℤ) ^ 6 * TauCeti.rudinShapiroSign 6 = -1 := by
      simpa using parSign_four_mul_add_two 1
    have hm3 : pseudoSquare 3 = 5 := by simpa using pseudoSquare_two_mul_add_one 1
    exact ⟨by decide, hs6, hp6, by rw [hs6]; norm_num [hm3]⟩
  | succ k ih =>
    dsimp only [lowerTightSeq]; obtain ⟨h1, hs, hp, heq⟩ := ih
    have hs1 : rudinShapiroS (4 * lowerTightSeq k + 2) = (2 : ℤ) ^ (k + 2) + 1 := by
      rw [rudinShapiroS_four_mul_add_two, hs, hp]; ring
    have hm_pow (j : ℕ) : pseudoSquare (2 ^ (j + 1) + 1) = 4 ^ (j + 1) + 1 := by
      rw [pow_succ', pseudoSquare_two_mul_add_one, pseudoSquare_two_pow, pow_succ']
    refine ⟨by omega, hs1, by rwa [parSign_four_mul_add_two], ?_⟩
    rw [toNat_rudinShapiroS_eq_iff.mpr (by rw [hs]; rfl), hm_pow k] at heq
    rw [toNat_rudinShapiroS_eq_iff.mpr (by rw [hs1]; rfl), hm_pow (k + 1)]
    have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
    omega

/-- Infinitely many $n \ge 1$ attain the lower bound $5 m(s(n)) = 3n + 7$. -/
theorem infinite_pseudoSquare_rudinShapiroS_eq_lower :
    {n : ℕ | 1 ≤ n ∧ 5 * pseudoSquare (rudinShapiroS n).toNat = 3 * n + 7}.Infinite := by
  have hmono : StrictMono lowerTightSeq := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [lowerTightSeq]; have := (lowerTightSeq_props k).1; omega
  exact Set.infinite_of_injective_forall_mem hmono.injective fun k ↦
    ⟨(lowerTightSeq_props k).1, (lowerTightSeq_props k).2.2.2⟩

private def upperTightSeq : ℕ → ℕ
  | 0 => 1
  | k + 1 => 4 * upperTightSeq k + 1

private lemma upperTightSeq_props (k : ℕ) :
    1 ≤ upperTightSeq k ∧ rudinShapiroS (upperTightSeq k) = (2 : ℤ) ^ (k + 1) ∧
      TauCeti.rudinShapiroSign (upperTightSeq k) = 1 ∧
      3 * upperTightSeq k + 1 = 4 ^ (k + 1) ∧
      pseudoSquare (rudinShapiroS (upperTightSeq k)).toNat = 3 * upperTightSeq k + 1 := by
  induction k with
  | zero =>
    have hm2 : pseudoSquare 2 = 4 := by simpa using pseudoSquare_two_mul 1
    simp [upperTightSeq, hm2]
  | succ k ih =>
    dsimp only [upperTightSeq]; obtain ⟨h1, hs, ha, h3, _⟩ := ih
    have hs1 : rudinShapiroS (4 * upperTightSeq k + 1) = (2 : ℤ) ^ (k + 2) := by
      rw [rudinShapiroS_four_mul_add_one, hs]; ring
    have h3_1 : 3 * (4 * upperTightSeq k + 1) + 1 = 4 ^ (k + 2) := by
      have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      omega
    exact ⟨by omega, hs1, by rw [sign_four_mul_add_one, ha], h3_1, by
      rw [toNat_rudinShapiroS_eq_iff.mpr (by rw [hs1]; rfl), pseudoSquare_two_pow, h3_1]⟩

/-- Infinitely many $n \ge 1$ attain the upper bound $m(s(n)) = 3n + 1$. -/
theorem infinite_pseudoSquare_rudinShapiroS_eq_upper :
    {n : ℕ | 1 ≤ n ∧ pseudoSquare (rudinShapiroS n).toNat = 3 * n + 1}.Infinite := by
  have hmono : StrictMono upperTightSeq := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [upperTightSeq]; have := (upperTightSeq_props k).1; omega
  exact Set.infinite_of_injective_forall_mem hmono.injective fun k ↦
    ⟨(upperTightSeq_props k).1, (upperTightSeq_props k).2.2.2.2⟩

/-- Strengthened lower bound $\sqrt{(3n + 7) / 5} \le s(n)$ for all $n \ge 1$. -/
theorem sqrt_three_mul_add_seven_div_five_le_rudinShapiroS {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt ((3 * (n : ℝ) + 7) / 5) ≤ (rudinShapiroS n : ℝ) := by
  have hlo := (pseudoSquare_rudinShapiroS_bounds hn).1
  have hps : (pseudoSquare (rudinShapiroS n).toNat : ℝ) ≤ ((rudinShapiroS n).toNat : ℝ) ^ 2 := by
    exact_mod_cast (pseudoSquare_bounds (rudinShapiroS n).toNat).2
  have hcast : ((rudinShapiroS n).toNat : ℝ) = (rudinShapiroS n : ℝ) := by
    exact_mod_cast toNat_rudinShapiroS n
  rw [hcast] at hps; have hs_pos := one_le_rudinShapiroS n
  exact Real.sqrt_le_iff.mpr ⟨by exact_mod_cast (show (0 : ℤ) ≤ rudinShapiroS n by omega),
    le_trans hlo hps⟩

/-! ### Exceptional Set `{0, 2}* ∪ {0, 2}* 1 {1, 3}*`, Interval Partition, and `s(n) ≤ √(6n)` -/

/-- On the non-exceptional class $m(s(n)) \le 2n$, we have $s(n)^2 \le 6n$. -/
theorem rudinShapiroS_sq_le_six_mul_of_pseudoSquare_le {n : ℕ}
    (h : pseudoSquare (rudinShapiroS n).toNat ≤ 2 * n) : rudinShapiroS n ^ 2 ≤ 6 * (n : ℤ) := by
  have hlo := (pseudoSquare_bounds (rudinShapiroS n).toNat).1
  have hcast : (((rudinShapiroS n).toNat : ℤ)) ^ 2 ≤ 6 * (n : ℤ) := by
    exact_mod_cast (show ((rudinShapiroS n).toNat) ^ 2 ≤ 6 * n by omega)
  rwa [toNat_rudinShapiroS] at hcast

private lemma pseudoSquare_mod_four (x : ℕ) :
    pseudoSquare x % 2 = x % 2 ∧ (x % 2 = 0 → pseudoSquare x % 4 = 0) := by
  rcases Nat.even_or_odd' x with ⟨u, rfl | rfl⟩
  · rw [pseudoSquare_two_mul]; omega
  · rw [pseudoSquare_two_mul_add_one]; omega

private lemma pseudoSquare_rudinShapiroS_le_two_mul_step {q r : ℕ} (hr : r < 4)
    (hle : pseudoSquare (rudinShapiroS q).toNat ≤ 2 * q) :
    pseudoSquare (rudinShapiroS (4 * q + r)).toNat ≤ 2 * (4 * q + r) := by
  have hsq_pos : 1 ≤ (rudinShapiroS q).toNat := by have := one_le_rudinShapiroS q; omega
  have hm1 := pseudoSquare_two_mul_sub_one_le hsq_pos
  interval_cases r
  · rw [add_zero, rudinShapiroS_four_mul]
    rcases rudinShapiroSign_eq_one_or_neg_one q with haq | haq
    · rw [show (2 * rudinShapiroS q - TauCeti.rudinShapiroSign q).toNat =
        2 * (rudinShapiroS q).toNat - 1 by omega]; omega
    · rw [show (2 * rudinShapiroS q - TauCeti.rudinShapiroSign q).toNat =
        2 * (rudinShapiroS q).toNat + 1 by omega, pseudoSquare_two_mul_add_one]
      rcases lt_or_eq_of_le hle with hlt | heq
      · omega
      · obtain ⟨_, hp4⟩ := pseudoSquare_mod_four (rudinShapiroS q).toNat
        have hpar := (rudinShapiroS_and_T_parity q).1; have := hp4 (by omega); omega
  · rw [rudinShapiroS_four_mul_add_one,
      show (2 * rudinShapiroS q).toNat = 2 * (rudinShapiroS q).toNat by omega,
      pseudoSquare_two_mul]; omega
  · rw [rudinShapiroS_four_mul_add_two]
    rcases parSign_eq_one_or_neg_one q with hpq | hpq
    · rw [show (2 * rudinShapiroS q + (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q).toNat =
        2 * (rudinShapiroS q).toNat + 1 by rw [hpq]; omega, pseudoSquare_two_mul_add_one]; omega
    · rw [show (2 * rudinShapiroS q + (-1 : ℤ) ^ q * TauCeti.rudinShapiroSign q).toNat =
        2 * (rudinShapiroS q).toNat - 1 by rw [hpq]; omega]; omega
  · rw [rudinShapiroS_four_mul_add_three,
      show (2 * rudinShapiroS q).toNat = 2 * (rudinShapiroS q).toNat by omega,
      pseudoSquare_two_mul]; omega

/-- Base-$4$ regular expression $\{0, 2\}^* \cup \{0, 2\}^* 1 \{1, 3\}^*$ over `Fin 4`
characterizing the exceptional set $\{n \in \mathbb{N} \mid m(s(n)) > 2n\}$. -/
def rudinShapiroExceptionalRegex : RegularExpression (Fin 4) :=
  (RegularExpression.char (0 : Fin 4) + RegularExpression.char (2 : Fin 4)).star +
    (RegularExpression.char (0 : Fin 4) + RegularExpression.char (2 : Fin 4)).star *
      RegularExpression.char (1 : Fin 4) *
      (RegularExpression.char (1 : Fin 4) + RegularExpression.char (3 : Fin 4)).star

/-- Unfolded formula for `rudinShapiroExceptionalRegex`. -/
theorem rudinShapiroExceptionalRegex_def :
    rudinShapiroExceptionalRegex =
      (RegularExpression.char (0 : Fin 4) + RegularExpression.char (2 : Fin 4)).star +
        (RegularExpression.char (0 : Fin 4) + RegularExpression.char (2 : Fin 4)).star *
          RegularExpression.char (1 : Fin 4) *
          (RegularExpression.char (1 : Fin 4) + RegularExpression.char (3 : Fin 4)).star := by
  rfl

private lemma msdDigits_four_snoc {q : ℕ} (d : Fin 4) (h : q ≠ 0 ∨ d.val ≠ 0) :
    msdDigits 4 (4 * q + d.val) = msdDigits 4 q ++ [d] :=
  msdDigits_mul_add (b := 4) (by decide) d.isLt h

private lemma mem_two_char_star_iff (d₁ d₂ : Fin 4) (x : List (Fin 4)) :
    x ∈ ((RegularExpression.char d₁ + RegularExpression.char d₂).star).matches' ↔
      ∀ c ∈ x, c = d₁ ∨ c = d₂ := by
  rw [RegularExpression.matches'_star, RegularExpression.matches'_add,
    RegularExpression.matches'_char, RegularExpression.matches'_char, Language.mem_kstar]
  refine ⟨fun ⟨L, hflat, hL⟩ c hc ↦ ?_, ?_⟩
  · subst hflat; obtain ⟨y, hyL, hcy⟩ := List.mem_flatten.mp hc
    rcases hL y hyL with rfl | rfl <;> [exact Or.inl (by simpa using hcy);
      exact Or.inr (by simpa using hcy)]
  · induction x with
    | nil => intro _; exact ⟨[], rfl, by simp⟩
    | cons c xs ih =>
      intro h; obtain ⟨L, rfl, hL⟩ := ih fun a ha ↦ h a (List.mem_cons_of_mem c ha)
      rcases h c List.mem_cons_self with hc | hc <;> subst hc
      · exact ⟨[c] :: L, rfl, fun y hy ↦ (List.mem_cons.mp hy).elim Or.inl (hL y)⟩
      · exact ⟨[c] :: L, rfl, fun y hy ↦ (List.mem_cons.mp hy).elim Or.inr (hL y)⟩

private def IsZeroTwoWord (x : List (Fin 4)) : Prop := ∀ c ∈ x, c = 0 ∨ c = 2

private def IsZeroTwoOneOddWord (x : List (Fin 4)) : Prop :=
  ∃ u v : List (Fin 4), IsZeroTwoWord u ∧ (∀ c ∈ v, c = 1 ∨ c = 3) ∧ x = u ++ [1] ++ v

private lemma mem_rudinShapiroExceptionalRegex_iff (x : List (Fin 4)) :
    x ∈ rudinShapiroExceptionalRegex.matches' ↔
      IsZeroTwoWord x ∨ IsZeroTwoOneOddWord x := by
  rw [rudinShapiroExceptionalRegex_def, RegularExpression.matches'_add,
    RegularExpression.matches'_mul, RegularExpression.matches'_mul,
    RegularExpression.matches'_char, Language.mem_add, mem_two_char_star_iff]
  refine or_congr Iff.rfl (Language.mem_mul.trans ⟨?_, ?_⟩)
  · rintro ⟨ab, hab, v, hv, rfl⟩
    obtain ⟨u, hu, oneL, hone, rfl⟩ := Language.mem_mul.mp hab
    rw [show oneL = [1] from hone]
    exact ⟨u, v, (mem_two_char_star_iff 0 2 u).mp hu, (mem_two_char_star_iff 1 3 v).mp hv, rfl⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨u ++ [1], Language.append_mem_mul ((mem_two_char_star_iff 0 2 u).mpr hu) rfl,
      v, (mem_two_char_star_iff 1 3 v).mpr hv, rfl⟩

private lemma isZeroTwoWord_snoc_iff (xs : List (Fin 4)) (d : Fin 4) :
    IsZeroTwoWord (xs ++ [d]) ↔ IsZeroTwoWord xs ∧ (d = 0 ∨ d = 2) := by
  simp only [IsZeroTwoWord, List.mem_append, List.mem_singleton]
  exact ⟨fun h ↦ ⟨fun c hc ↦ h c (Or.inl hc), h d (Or.inr rfl)⟩,
    fun ⟨hxs, hd⟩ c hc ↦ hc.elim (hxs c) fun h ↦ h ▸ hd⟩

private lemma isZeroTwoOneOddWord_snoc_iff (xs : List (Fin 4)) (d : Fin 4) :
    IsZeroTwoOneOddWord (xs ++ [d]) ↔
      (IsZeroTwoWord xs ∧ d = 1) ∨ (IsZeroTwoOneOddWord xs ∧ (d = 1 ∨ d = 3)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, hu, hv, heq⟩
    cases v using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at heq
      have hd1 : d = 1 := (List.cons.inj (List.append_inj_right' heq rfl)).1
      subst hd1
      exact Or.inl ⟨(List.append_inj_left' heq rfl) ▸ hu, rfl⟩
    | append_singleton vs c =>
      have heq' : xs ++ [d] = (u ++ [1] ++ vs) ++ [c] := by
        simpa [List.append_assoc] using heq
      have hdc : d = c := (List.cons.inj (List.append_inj_right' heq' rfl)).1
      subst hdc
      exact Or.inr ⟨⟨u, vs, hu, fun a ha ↦ hv a (List.mem_append_left [d] ha),
        List.append_inj_left' heq' rfl⟩, hv d (by simp)⟩
  · rintro (⟨hxs, rfl⟩ | ⟨⟨u, v, hu, hv, rfl⟩, hd⟩)
    · exact ⟨xs, [], hxs, by simp, by simp⟩
    · refine ⟨u, v ++ [d], hu, fun c hc ↦ ?_, by simp [List.append_assoc]⟩
      rcases List.mem_append.mp hc with hcv | hcd
      · exact hv c hcv
      · exact (List.mem_singleton.mp hcd) ▸ hd

private lemma exceptional_zero_two_props :
    ∀ q : ℕ, IsZeroTwoWord (msdDigits 4 q) →
      Even q ∧ TauCeti.rudinShapiroSign q = 1 ∧ Odd (rudinShapiroS q).toNat ∧
        pseudoSquare (rudinShapiroS q).toNat = 2 * q + 1 := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact ⟨⟨0, rfl⟩, by simp, ⟨0, by simp⟩, by simp⟩
    · obtain ⟨u, r, hr, rfl⟩ : ∃ u r, r < 4 ∧ q = 4 * u + r := ⟨q / 4, q % 4, by omega, by omega⟩
      let d : Fin 4 := ⟨r, hr⟩
      have hsnoc : msdDigits 4 (4 * u + r) = msdDigits 4 u ++ [d] :=
        msdDigits_four_snoc d
          (if hu : u = 0 then Or.inr (by change r ≠ 0; omega) else Or.inl hu)
      rw [hsnoc, isZeroTwoWord_snoc_iff] at hq
      obtain ⟨hu_word, hd⟩ := hq
      obtain ⟨hu_ev, hau, hsu_odd, hmsu⟩ := ih u (by omega) hu_word
      have hsu_pos : 1 ≤ (rudinShapiroS u).toNat := by have := one_le_rudinShapiroS u; omega
      rcases hd with hd0 | hd2
      · have hr0 : r = 0 := congrArg Fin.val hd0
        subst hr0
        have hto : (rudinShapiroS (4 * u + 0)).toNat = 2 * (rudinShapiroS u).toNat - 1 := by
          rw [add_zero, rudinShapiroS_four_mul, hau]; omega
        have hm_sub := pseudoSquare_two_mul_sub_one_of_odd hsu_odd
        exact ⟨⟨2 * u, by omega⟩, by rw [add_zero, sign_four_mul, hau],
          ⟨(rudinShapiroS u).toNat - 1, by omega⟩, by rw [hto]; omega⟩
      · have hr2 : r = 2 := congrArg Fin.val hd2
        subst hr2
        have hpar_u : (-1 : ℤ) ^ u * TauCeti.rudinShapiroSign u = 1 := by
          rw [hu_ev.neg_one_pow, hau, one_mul]
        have hto : (rudinShapiroS (4 * u + 2)).toNat = 2 * (rudinShapiroS u).toNat + 1 := by
          rw [rudinShapiroS_four_mul_add_two, hpar_u]; omega
        exact ⟨⟨2 * u + 1, by omega⟩, by rw [sign_four_mul_add_two, hpar_u],
          ⟨(rudinShapiroS u).toNat, by omega⟩,
          by rw [hto, pseudoSquare_two_mul_add_one, hmsu]; omega⟩

private lemma exceptional_one_odd_props :
    ∀ p : ℕ, IsZeroTwoOneOddWord (msdDigits 4 p) →
      Odd p ∧ TauCeti.rudinShapiroSign p = 1 ∧
        2 * p + 2 ≤ pseudoSquare (rudinShapiroS p).toNat ∧
        pseudoSquare (2 * (rudinShapiroS p).toNat - 1) ≤ 8 * p := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp
    rcases eq_or_ne p 0 with rfl | hp0
    · obtain ⟨u, v, _, _, hnil⟩ := hp
      simp at hnil
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ p = 4 * q + r := ⟨p / 4, p % 4, by omega, by omega⟩
      let d : Fin 4 := ⟨r, hr⟩
      have hsnoc : msdDigits 4 (4 * q + r) = msdDigits 4 q ++ [d] :=
        msdDigits_four_snoc d
          (if hq : q = 0 then Or.inr (by change r ≠ 0; omega) else Or.inl hq)
      rw [hsnoc, isZeroTwoOneOddWord_snoc_iff] at hp
      have hsq_pos : 1 ≤ (rudinShapiroS q).toNat := by have := one_le_rudinShapiroS q; omega
      rcases hp with ⟨hq_zt, hd1⟩ | ⟨hq_oddw, hd13⟩
      · have hr1 : r = 1 := congrArg Fin.val hd1
        subst hr1
        obtain ⟨_, haq, hsq_odd, hmsq⟩ := exceptional_zero_two_props q hq_zt
        have hto : (rudinShapiroS (4 * q + 1)).toNat = 2 * (rudinShapiroS q).toNat := by
          rw [rudinShapiroS_four_mul_add_one]; omega
        have hm_sub := pseudoSquare_two_mul_sub_one_of_odd hsq_odd
        have hm4 : pseudoSquare (2 * (2 * (rudinShapiroS q).toNat) - 1) =
            4 * pseudoSquare (2 * (rudinShapiroS q).toNat - 1) + 1 := by
          rw [show 2 * (2 * (rudinShapiroS q).toNat) - 1 =
            2 * (2 * (rudinShapiroS q).toNat - 1) + 1 by omega, pseudoSquare_two_mul_add_one]
        exact ⟨⟨2 * q, by omega⟩, by rw [sign_four_mul_add_one, haq],
          by rw [hto, pseudoSquare_two_mul, hmsq]; omega,
          by rw [hto, hm4]; omega⟩
      · obtain ⟨hq_odd, haq, hmsq_ge, hm_sub_le⟩ := ih q (by omega) hq_oddw
        have hm4 : pseudoSquare (2 * (2 * (rudinShapiroS q).toNat) - 1) =
            4 * pseudoSquare (2 * (rudinShapiroS q).toNat - 1) + 1 := by
          rw [show 2 * (2 * (rudinShapiroS q).toNat) - 1 =
            2 * (2 * (rudinShapiroS q).toNat - 1) + 1 by omega, pseudoSquare_two_mul_add_one]
        rcases hd13 with hd1 | hd3
        · have hr1 : r = 1 := congrArg Fin.val hd1
          subst hr1
          have hto : (rudinShapiroS (4 * q + 1)).toNat = 2 * (rudinShapiroS q).toNat := by
            rw [rudinShapiroS_four_mul_add_one]; omega
          exact ⟨⟨2 * q, by omega⟩, by rw [sign_four_mul_add_one, haq],
            by rw [hto, pseudoSquare_two_mul]; omega,
            by rw [hto, hm4]; omega⟩
        · have hr3 : r = 3 := congrArg Fin.val hd3
          subst hr3
          have hto : (rudinShapiroS (4 * q + 3)).toNat = 2 * (rudinShapiroS q).toNat := by
            rw [rudinShapiroS_four_mul_add_three]; omega
          exact ⟨⟨2 * q + 1, by omega⟩,
            by rw [sign_four_mul_add_three, hq_odd.neg_one_pow, haq]; ring,
            by rw [hto, pseudoSquare_two_mul]; omega,
            by rw [hto, hm4]; omega⟩

private lemma pseudoSquare_rudinShapiroS_le_two_mul_of_not_mem :
    ∀ n : ℕ, ¬(IsZeroTwoWord (msdDigits 4 n) ∨ IsZeroTwoOneOddWord (msdDigits 4 n)) →
      pseudoSquare (rudinShapiroS n).toNat ≤ 2 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnot
    rcases eq_or_ne n 0 with rfl | hn0
    · exact False.elim (hnot (Or.inl (by simp [IsZeroTwoWord])))
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      let d : Fin 4 := ⟨r, hr⟩
      have hsnoc : msdDigits 4 (4 * q + r) = msdDigits 4 q ++ [d] :=
        msdDigits_four_snoc d
          (if hq : q = 0 then Or.inr (by change r ≠ 0; omega) else Or.inl hq)
      rw [hsnoc, isZeroTwoWord_snoc_iff, isZeroTwoOneOddWord_snoc_iff] at hnot
      by_cases hq_mem : IsZeroTwoWord (msdDigits 4 q) ∨ IsZeroTwoOneOddWord (msdDigits 4 q)
      · rcases hq_mem with hq_zt | hq_oddw
        · have hr0 : r ≠ 0 := fun h0 ↦ hnot (Or.inl ⟨hq_zt, Or.inl (Fin.ext h0)⟩)
          have hr2 : r ≠ 2 := fun h2 ↦ hnot (Or.inl ⟨hq_zt, Or.inr (Fin.ext h2)⟩)
          have hr1 : r ≠ 1 := fun h1 ↦ hnot (Or.inr (Or.inl ⟨hq_zt, Fin.ext h1⟩))
          have hd3 : r = 3 := by omega
          subst hd3
          obtain ⟨_, _, _, hmsq⟩ := exceptional_zero_two_props q hq_zt
          have hto : (rudinShapiroS (4 * q + 3)).toNat = 2 * (rudinShapiroS q).toNat := by
            rw [rudinShapiroS_four_mul_add_three]; omega
          rw [hto, pseudoSquare_two_mul, hmsq]; omega
        · have hr1 : r ≠ 1 := fun h1 ↦ hnot (Or.inr (Or.inr ⟨hq_oddw, Or.inl (Fin.ext h1)⟩))
          have hr3 : r ≠ 3 := fun h3 ↦ hnot (Or.inr (Or.inr ⟨hq_oddw, Or.inr (Fin.ext h3)⟩))
          have hdr : r = 0 ∨ r = 2 := by omega
          obtain ⟨hq_odd, haq, _, hm_sub_le⟩ := exceptional_one_odd_props q hq_oddw
          have hsq_pos : 1 ≤ (rudinShapiroS q).toNat := by have := one_le_rudinShapiroS q; omega
          rcases hdr with rfl | rfl
          · have hto : (rudinShapiroS (4 * q + 0)).toNat = 2 * (rudinShapiroS q).toNat - 1 := by
              rw [add_zero, rudinShapiroS_four_mul, haq]; omega
            rw [hto]; omega
          · have hto : (rudinShapiroS (4 * q + 2)).toNat = 2 * (rudinShapiroS q).toNat - 1 := by
              rw [rudinShapiroS_four_mul_add_two, hq_odd.neg_one_pow, haq]; omega
            rw [hto]; omega
      · exact pseudoSquare_rudinShapiroS_le_two_mul_step hr (ih q (by omega) hq_mem)

/-- Exact regular-expression characterization of the exceptional set: $m(s(n)) > 2n$ if and only
if the canonical base-$4$ expansion $(n)_4$ matches $\{0, 2\}^* \cup \{0, 2\}^* 1 \{1, 3\}^*$. -/
theorem two_mul_lt_pseudoSquare_rudinShapiroS_iff (n : ℕ) :
    2 * n < pseudoSquare (rudinShapiroS n).toNat ↔
      msdDigits 4 n ∈ rudinShapiroExceptionalRegex.matches' := by
  rw [mem_rudinShapiroExceptionalRegex_iff]
  refine ⟨fun hlt ↦ by_contra fun hnot ↦
    not_lt_of_ge (pseudoSquare_rudinShapiroS_le_two_mul_of_not_mem n hnot) hlt, fun hmem ↦ ?_⟩
  rcases hmem with hzt | hoddw
  · have := (exceptional_zero_two_props n hzt).2.2.2; omega
  · have := (exceptional_one_odd_props n hoddw).2.2.1; omega

private lemma rudinShapiroMaxArg_div_two_eq (k : ℕ) :
    rudinShapiroMaxArg k / 2 = upperTightSeq k := by
  have hmax := three_mul_rudinShapiroMaxArg k; have hup := (upperTightSeq_props k).2.2.2.1
  obtain ⟨m, hm⟩ := (rudinShapiroMaxArg_props k).2.2
  have hpow : 2 ^ (2 * k + 2) = 4 ^ (k + 1) := by
    rw [pow_add, show (2 : ℕ) ^ (2 * k) = (2 ^ 2) ^ k by rw [pow_mul]]; ring
  omega

/-- On the interval $I_k = [M_k / 2, 2^{2k + 1})$, we have $s(n) \le 2^{k + 1}$ and
$s(n)^2 \le 4n$. -/
theorem rudinShapiroS_le_on_interval_I {k n : ℕ} (hlo : rudinShapiroMaxArg k / 2 ≤ n)
    (hhi : n < 2 ^ (2 * k + 1)) :
    rudinShapiroS n ≤ (2 : ℤ) ^ (k + 1) ∧ rudinShapiroS n ^ 2 ≤ 4 * (n : ℤ) := by
  have hpow_hi : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', show (2 : ℕ) ^ (2 * k) = (2 ^ 2) ^ k by rw [pow_mul]]; ring
  have hs_le : rudinShapiroS n ≤ (2 : ℤ) ^ (k + 1) := by
    have haux := rudinShapiroS_le_sub_two_pow (d := 0) (i := k) (n := n) (by rw [zero_add]; omega)
    rw [zero_add, show (2 : ℤ) ^ (k + 2) - (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (k + 1) by ring] at haux
    exact haux
  rw [rudinShapiroMaxArg_div_two_eq] at hlo
  have hup := (upperTightSeq_props k).2.2.2.1; have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
  have h4pos := Nat.one_le_pow k 4 (by decide); have hs_pos := one_le_rudinShapiroS n
  have hsq_pow : ((2 : ℤ) ^ (k + 1)) ^ 2 = (4 * 4 ^ k : ℕ) := by
    push_cast; rw [← pow_mul, show (k + 1) * 2 = 2 + 2 * k by ring, pow_add, pow_mul]; norm_num
  have h4n_z : ((4 * 4 ^ k : ℕ) : ℤ) ≤ 4 * (n : ℤ) := by
    exact_mod_cast (show 4 * 4 ^ k ≤ 4 * n by omega)
  exact ⟨hs_le, by nlinarith⟩

/-- Half-open subinterval $J_{k, i} = [M_k - M_i, M_k - M_{i - 1})$ (with $M_{-1} = 0$ at $i = 0$)
partitioning $[2^{2k + 1}, M_k)$ for $0 \le i < k$. -/
def intervalJ (k i : ℕ) : Set ℕ :=
  Set.Ico (rudinShapiroMaxArg k - rudinShapiroMaxArg i)
    (rudinShapiroMaxArg k - if i = 0 then 0 else rudinShapiroMaxArg (i - 1))

/-- Equivalence between $n \in J_{k, i}$ ($0 \le i < k$) and the linear endpoint inequalities
$8 \cdot 4^k \le 3n + 8 \cdot 4^i$ and $3n + 2 \cdot 4^i < 8 \cdot 4^k$. -/
theorem mem_intervalJ_iff {k i n : ℕ} (hik : i < k) :
    n ∈ intervalJ k i ↔ 8 * 4 ^ k ≤ 3 * n + 8 * 4 ^ i ∧ 3 * n + 2 * 4 ^ i < 8 * 4 ^ k := by
  have hmk := three_mul_rudinShapiroMaxArg k
  have hmi := three_mul_rudinShapiroMaxArg i
  have hpk : 2 ^ (2 * k + 2) = 4 * 4 ^ k := by
    rw [pow_add, show (2 : ℕ) ^ (2 * k) = (2 ^ 2) ^ k by rw [pow_mul]]; ring
  have hpi : 2 ^ (2 * i + 2) = 4 * 4 ^ i := by
    rw [pow_add, show (2 : ℕ) ^ (2 * i) = (2 ^ 2) ^ i by rw [pow_mul]]; ring
  have h4i_le : 4 ^ i ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hik.le
  have := Nat.one_le_pow k 4 (by decide)
  have := Nat.one_le_pow i 4 (by decide)
  rw [intervalJ, Set.mem_Ico]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [↓reduceIte, Nat.sub_zero, pow_zero] at hmi hpi ⊢
    omega
  · have hmi1 := three_mul_rudinShapiroMaxArg (i - 1)
    have hpi1 : 2 ^ (2 * (i - 1) + 2) = 4 ^ i := by
      obtain ⟨u, rfl⟩ : ∃ u, i = u + 1 := ⟨i - 1, by omega⟩
      rw [Nat.add_sub_cancel, show 2 * u + 2 = 2 * (u + 1) by omega, pow_mul]; norm_num
    have := Nat.one_le_pow (i - 1) 4 (by decide)
    simp only [hi0, ↓reduceIte]
    omega

/-- For every $k \ge 1$, the subintervals $J_{k, 0}, \dots, J_{k, k - 1}$ together with $\{M_k\}$
cover the upper dyadic interval $I'_k = [2^{2k + 1}, M_k]$, and are pairwise disjoint. -/
theorem biUnion_intervalJ_union_singleton {k : ℕ} (hk : 1 ≤ k) :
    (⋃ i < k, intervalJ k i) ∪ {rudinShapiroMaxArg k} =
      Set.Icc (2 ^ (2 * k + 1)) (rudinShapiroMaxArg k) ∧
    (Set.Iio k).PairwiseDisjoint (intervalJ k) := by
  have hmk := three_mul_rudinShapiroMaxArg k
  have hpk : 2 ^ (2 * k + 2) = 4 * 4 ^ k := by
    rw [pow_add, show (2 : ℕ) ^ (2 * k) = (2 ^ 2) ^ k by rw [pow_mul]]; ring
  have hpk_half : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', show (2 : ℕ) ^ (2 * k) = (2 ^ 2) ^ k by rw [pow_mul]]; ring
  have := Nat.one_le_pow k 4 (by decide)
  refine ⟨?_, ?_⟩
  · ext n
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Set.mem_singleton_iff, Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hik, hni⟩ | rfl)
      · rw [mem_intervalJ_iff hik] at hni
        have h4i : 4 * 4 ^ i ≤ 4 ^ k := by
          obtain ⟨t, rfl⟩ : ∃ t, k = i + 1 + t := ⟨k - i - 1, by omega⟩
          rw [pow_add, pow_succ']; have := Nat.one_le_pow t 4 (by decide); nlinarith
        have := Nat.one_le_pow i 4 (by decide)
        omega
      · omega
    · rintro ⟨hlo, hhi⟩
      rcases eq_or_lt_of_le hhi with rfl | hlt
      · exact Or.inr rfl
      · suffices ∀ d ≤ k, 3 * n + 2 * 4 ^ (k - d) < 8 * 4 ^ k →
            ∃ i < k, n ∈ intervalJ k i by
          exact Or.inl (this k le_rfl (by simp; omega))
        intro d
        induction d with
        | zero => intro _ h0; simp only [Nat.sub_zero] at h0; omega
        | succ d ih =>
          intro hdk hd_hi
          by_cases hd_lo : 8 * 4 ^ k ≤ 3 * n + 8 * 4 ^ (k - (d + 1))
          · exact ⟨k - (d + 1), by omega,
              (mem_intervalJ_iff (by omega)).mpr ⟨hd_lo, hd_hi⟩⟩
          · apply ih (by omega); rw [show k - d = k - (d + 1) + 1 by omega, pow_succ']; omega
  · intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    rw [Function.onFun, Set.disjoint_left]
    intro n hni hnj
    rw [mem_intervalJ_iff hi] at hni
    rw [mem_intervalJ_iff hj] at hnj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h4 : 4 * 4 ^ i ≤ 4 ^ j := by
        obtain ⟨t, rfl⟩ : ∃ t, j = i + 1 + t := ⟨j - i - 1, by omega⟩
        rw [pow_add, pow_succ']; have := Nat.one_le_pow t 4 (by decide); nlinarith
      omega
    · have h4 : 4 * 4 ^ j ≤ 4 ^ i := by
        obtain ⟨t, rfl⟩ : ∃ t, i = j + 1 + t := ⟨i - j - 1, by omega⟩
        rw [pow_add, pow_succ']; have := Nat.one_le_pow t 4 (by decide); nlinarith
      omega

/-- On each subinterval $J_{k, i}$ ($0 \le i < k$, $8 \cdot 4^k \le 3n + 8 \cdot 4^i$, and
$3n + 2 \cdot 4^i < 8 \cdot 4^k$), we have $s(n) \le 2^{k + 2} - 2^{i + 1}$ and
$s(n)^2 < 6n$. -/
theorem rudinShapiroS_le_on_interval_J {k i n : ℕ} (hik : i < k)
    (hlo : 8 * 4 ^ k ≤ 3 * n + 8 * 4 ^ i) (hhi : 3 * n + 2 * 4 ^ i < 8 * 4 ^ k) :
    rudinShapiroS n ≤ (2 : ℤ) ^ (k + 2) - (2 : ℤ) ^ (i + 1) ∧
      rudinShapiroS n ^ 2 < 6 * (n : ℤ) := by
  have hd : k - i + i = k := by omega
  have hs_le : rudinShapiroS n ≤ (2 : ℤ) ^ (k + 2) - (2 : ℤ) ^ (i + 1) := by
    have haux := rudinShapiroS_le_sub_two_pow (d := k - i) (i := i) (n := n) (by rw [hd]; exact hhi)
    rwa [hd] at haux
  refine ⟨hs_le, ?_⟩; have hs_pos := one_le_rudinShapiroS n
  let A : ℤ := (2 : ℤ) ^ k; let B : ℤ := (2 : ℤ) ^ i
  have hB_pos : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hAB : 2 * B ≤ A := by
    obtain ⟨t, ht⟩ : ∃ t, k = i + 1 + t := ⟨k - i - 1, by omega⟩
    have hpow_t : (1 : ℤ) ≤ (2 : ℤ) ^ t := one_le_pow₀ (by norm_num)
    change 2 * (2 : ℤ) ^ i ≤ (2 : ℤ) ^ k; rw [ht, pow_add, pow_succ']; nlinarith
  have h4_sq (m : ℕ) : (4 : ℤ) ^ m = ((2 : ℤ) ^ m) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
  have hlo_z : 8 * A ^ 2 ≤ 3 * (n : ℤ) + 8 * B ^ 2 := by
    have hlo' : ((8 * 4 ^ k : ℕ) : ℤ) ≤ ((3 * n + 8 * 4 ^ i : ℕ) : ℤ) := by exact_mod_cast hlo
    push_cast at hlo'; rw [h4_sq k, h4_sq i] at hlo'; exact hlo'
  have hbound : (2 : ℤ) ^ (k + 2) - (2 : ℤ) ^ (i + 1) = 4 * A - 2 * B := by
    change (2 : ℤ) ^ (k + 2) - (2 : ℤ) ^ (i + 1) = 4 * (2 : ℤ) ^ k - 2 * (2 : ℤ) ^ i; ring
  rw [hbound] at hs_le; nlinarith

/-- At every extremal endpoint $M_k$, we have $s(M_k)^2 < 6 M_k$. -/
theorem rudinShapiroS_sq_lt_six_mul_maxArg (k : ℕ) :
    rudinShapiroS (rudinShapiroMaxArg k) ^ 2 < 6 * (rudinShapiroMaxArg k : ℤ) := by
  rw [(rudinShapiroMaxArg_props k).1]
  have hmax := three_mul_rudinShapiroMaxArg k; have hpos := Nat.one_le_pow (2 * k + 2) 2 (by decide)
  have hmax_z : 3 * (rudinShapiroMaxArg k : ℤ) = 2 * ((2 : ℤ) ^ (2 * k + 2) - 1) := by
    have hcast : ((3 * rudinShapiroMaxArg k : ℕ) : ℤ) = ((2 * (2 ^ (2 * k + 2) - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast hmax
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hpos,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast; exact hcast
  let C : ℤ := (2 : ℤ) ^ (k + 2)
  have hC4 : 4 ≤ C := by
    change (4 : ℤ) ≤ (2 : ℤ) ^ (k + 2); rw [pow_add]
    have : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num); nlinarith
  have hC_sq : C ^ 2 = 4 * (2 : ℤ) ^ (2 * k + 2) := by
    change ((2 : ℤ) ^ (k + 2)) ^ 2 = 4 * (2 : ℤ) ^ (2 * k + 2); rw [← pow_mul]; ring
  change (C - 1) ^ 2 < 6 * (rudinShapiroMaxArg k : ℤ); nlinarith

private lemma exists_subinterval_J {k n : ℕ} (hlo : 2 * 4 ^ k ≤ n)
    (hhi : n < rudinShapiroMaxArg k) :
    ∃ i : ℕ, i < k ∧ 8 * 4 ^ k ≤ 3 * n + 8 * 4 ^ i ∧ 3 * n + 2 * 4 ^ i < 8 * 4 ^ k := by
  have hk : 1 ≤ k := by
    rcases k with _ | k
    · rw [rudinShapiroMaxArg_zero_priv] at hhi; norm_num at hlo; omega
    · omega
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', show (2 : ℕ) ^ (2 * k) = (2 ^ 2) ^ k by rw [pow_mul]]; ring
  have hmem : n ∈ Set.Icc (2 ^ (2 * k + 1)) (rudinShapiroMaxArg k) := ⟨by omega, hhi.le⟩
  rw [← (biUnion_intervalJ_union_singleton hk).1] at hmem
  rcases hmem with hU | hsingleton
  · simp only [Set.mem_iUnion, exists_prop] at hU
    obtain ⟨i, hik, hiJ⟩ := hU
    rw [mem_intervalJ_iff hik] at hiJ
    exact ⟨i, hik, hiJ.1, hiJ.2⟩
  · simp only [Set.mem_singleton_iff] at hsingleton; omega

/-- Every $n \ge 1$ lies in the non-exceptional class $m(s(n)) \le 2n$, in some interval $I_k$,
in some subinterval $J_{k, i}$ ($0 \le i < k$), or at an extremal endpoint $M_k$. -/
theorem rudinShapiroS_interval_cover {n : ℕ} (hn : 1 ≤ n) :
    pseudoSquare (rudinShapiroS n).toNat ≤ 2 * n ∨
      (∃ k : ℕ, rudinShapiroMaxArg k / 2 ≤ n ∧ n < 2 ^ (2 * k + 1)) ∨
      (∃ k i : ℕ, i < k ∧ 8 * 4 ^ k ≤ 3 * n + 8 * 4 ^ i ∧ 3 * n + 2 * 4 ^ i < 8 * 4 ^ k) ∨
      (∃ k : ℕ, n = rudinShapiroMaxArg k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n
      · refine Or.inr (Or.inl ⟨0, ?_, by decide⟩); rw [rudinShapiroMaxArg_zero_priv]
      · exact Or.inr (Or.inr (Or.inr ⟨0, rudinShapiroMaxArg_zero_priv.symm⟩))
      · have hm2 : pseudoSquare 2 = 4 := by simpa using pseudoSquare_two_mul 1
        refine Or.inl ?_; rw [rudinShapiroS_three]; norm_num [hm2]
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      rcases ih q (by omega) (by omega) with hclass1 | ⟨k, hIlo, hIhi⟩ | ⟨k, i, hik, hJlo, hJhi⟩ |
        ⟨k, rfl⟩
      · exact Or.inl (pseudoSquare_rudinShapiroS_le_two_mul_step hr hclass1)
      · rw [rudinShapiroMaxArg_div_two_eq] at hIlo
        by_cases hboundary : q = upperTightSeq k ∧ r = 0
        · obtain ⟨rfl, rfl⟩ := hboundary; refine Or.inl ?_
          obtain ⟨_, hus, hua, hu3, _⟩ := upperTightSeq_props k
          have hpos := Nat.one_le_pow (k + 2) 2 (by decide)
          rw [toNat_rudinShapiroS_eq_iff.mpr (show rudinShapiroS (4 * upperTightSeq k + 0) =
            ((2 ^ (k + 2) - 1 : ℕ) : ℤ) by
              rw [add_zero, rudinShapiroS_four_mul, hus, hua, Nat.cast_sub hpos]; push_cast; ring)]
          have := three_mul_pseudoSquare_two_pow_sub_one (k + 2)
          have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
          omega
        · refine Or.inr (Or.inl ⟨k + 1, ?_, ?_⟩)
          · rw [rudinShapiroMaxArg_div_two_eq]; dsimp only [upperTightSeq]; omega
          · have : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
            omega
      · have hmax_k := three_mul_rudinShapiroMaxArg k
        have hpow_k : 2 ^ (2 * k + 2) = 4 * 4 ^ k := by
          rw [pow_add, show (2 : ℕ) ^ (2 * k) = (2 ^ 2) ^ k by rw [pow_mul]]; ring
        have h4i_le : 4 * 4 ^ i ≤ 4 ^ k := by
          obtain ⟨t, rfl⟩ : ∃ t, k = i + 1 + t := ⟨k - i - 1, by omega⟩
          rw [pow_add, pow_succ']; have := Nat.one_le_pow t 4 (by decide); nlinarith
        have := Nat.one_le_pow i 4 (by decide)
        obtain ⟨i', hi'1, hi'2, hi'3⟩ := exists_subinterval_J (k := k + 1) (n := 4 * q + r)
          (by rw [pow_succ']; omega) (by rw [rudinShapiroMaxArg_succ_priv]; omega)
        exact Or.inr (Or.inr (Or.inl ⟨k + 1, i', hi'1, hi'2, hi'3⟩))
      · have hmax_k := three_mul_rudinShapiroMaxArg k
        have hpow_k : 2 ^ (2 * k + 2) = 4 * 4 ^ k := by
          rw [pow_add, show (2 : ℕ) ^ (2 * k) = (2 ^ 2) ^ k by rw [pow_mul]]; ring
        have := Nat.one_le_pow k 4 (by decide)
        rcases (show r < 2 ∨ r = 2 ∨ r = 3 by omega) with hr2 | rfl | rfl
        · obtain ⟨i', hi'1, hi'2, hi'3⟩ := exists_subinterval_J (k := k + 1)
            (n := 4 * rudinShapiroMaxArg k + r) (by rw [pow_succ']; omega)
            (by rw [rudinShapiroMaxArg_succ_priv]; omega)
          exact Or.inr (Or.inr (Or.inl ⟨k + 1, i', hi'1, hi'2, hi'3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨k + 1, (rudinShapiroMaxArg_succ_priv k).symm⟩))
        · refine Or.inl ?_; obtain ⟨hsm, _, _⟩ := rudinShapiroMaxArg_props k
          have hpos := Nat.one_le_pow (k + 2) 2 (by decide)
          rw [toNat_rudinShapiroS_eq_iff.mpr (show
            rudinShapiroS (4 * rudinShapiroMaxArg k + 3) = ((2 * (2 ^ (k + 2) - 1) : ℕ) : ℤ) by
              rw [rudinShapiroS_four_mul_add_three, hsm, Nat.cast_mul, Nat.cast_ofNat,
                Nat.cast_sub hpos]; push_cast; rfl), pseudoSquare_two_mul]
          have := three_mul_pseudoSquare_two_pow_sub_one (k + 2)
          have : 4 ^ (k + 2) = 16 * 4 ^ k := by ring
          omega

/-- Squared Brillhart–Morton upper bound $s(n)^2 \le 6n$ for every $n \ge 1$. -/
theorem rudinShapiroS_sq_le_six_mul {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroS n ^ 2 ≤ 6 * (n : ℤ) := by
  rcases rudinShapiroS_interval_cover hn with h1 | ⟨k, hlo, hhi⟩ | ⟨k, i, hik, hlo, hhi⟩ |
    ⟨k, rfl⟩
  · exact rudinShapiroS_sq_le_six_mul_of_pseudoSquare_le h1
  · have := (rudinShapiroS_le_on_interval_I hlo hhi).2; omega
  · exact le_of_lt (rudinShapiroS_le_on_interval_J hik hlo hhi).2
  · exact le_of_lt (rudinShapiroS_sq_lt_six_mul_maxArg k)

/-- Brillhart–Morton upper bound $s(n) \le \sqrt{6n}$ for every $n \ge 1$. -/
theorem rudinShapiroS_le_sqrt_six_mul {n : ℕ} (hn : 1 ≤ n) :
    (rudinShapiroS n : ℝ) ≤ Real.sqrt (6 * (n : ℝ)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h : ((rudinShapiroS n : ℤ) : ℝ) ^ 2 ≤ ((6 * (n : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast rudinShapiroS_sq_le_six_mul hn
  simpa using h

/-! ### Pseudo-Square Bound for `t(n)`, Brillhart–Morton Bounds, and `ω` Bounds -/

/-- Base-$4$ regular expression $(0 \cup 11^*0)^* 3^*$ over `Fin 4` characterizing the indices $n$
at which $m(t(n)) = n + 1$. -/
def rudinShapiroMTRegex : RegularExpression (Fin 4) :=
  (RegularExpression.char (0 : Fin 4) +
    RegularExpression.char 1 * (RegularExpression.char 1).star * RegularExpression.char 0).star *
    (RegularExpression.char 3).star

/-- Unfolded definition of `rudinShapiroMTRegex`. -/
theorem rudinShapiroMTRegex_def :
    rudinShapiroMTRegex =
      (RegularExpression.char (0 : Fin 4) +
        RegularExpression.char 1 * (RegularExpression.char 1).star *
          RegularExpression.char 0).star *
        (RegularExpression.char 3).star := by
  rfl

private lemma msdDigits_four_single (d : Fin 4) (hd : d.val ≠ 0) : msdDigits 4 d.val = [d] := by
  simpa using msdDigits_mul_add (b := 4) (q := 0) (by decide) d.isLt (Or.inr hd)

private lemma mem_char_star_iff (d : Fin 4) (x : List (Fin 4)) :
    x ∈ ((RegularExpression.char d).star).matches' ↔ ∀ c ∈ x, c = d := by
  rw [RegularExpression.matches'_star, RegularExpression.matches'_char, Language.mem_kstar]
  refine ⟨fun ⟨L, hflat, hL⟩ c hc ↦ ?_, ?_⟩
  · subst hflat; obtain ⟨y, hyL, hcy⟩ := List.mem_flatten.mp hc
    rw [show y = [d] from hL y hyL] at hcy; simpa using hcy
  · induction x with
    | nil => intro _; exact ⟨[], rfl, by simp⟩
    | cons c xs ih =>
      intro h; obtain ⟨L, rfl, hL⟩ := ih fun a ha ↦ h a (List.mem_cons_of_mem c ha)
      rw [h c List.mem_cons_self]
      exact ⟨[d] :: L, rfl, fun y hy ↦ (List.mem_cons.mp hy).elim id (hL y)⟩

private def mtPrefixBlock : RegularExpression (Fin 4) :=
  RegularExpression.char (0 : Fin 4) +
    RegularExpression.char 1 * (RegularExpression.char 1).star * RegularExpression.char 0

private lemma mem_mtPrefixBlock_iff (y : List (Fin 4)) :
    y ∈ mtPrefixBlock.matches' ↔
      y = [0] ∨ ∃ u : List (Fin 4), (∀ c ∈ u, c = 1) ∧ y = [1] ++ u ++ [0] := by
  rw [mtPrefixBlock, RegularExpression.matches'_add, RegularExpression.matches'_mul,
    RegularExpression.matches'_mul, RegularExpression.matches'_char,
    RegularExpression.matches'_char, Language.mem_add]
  refine or_congr Iff.rfl (Language.mem_mul.trans ⟨?_, ?_⟩)
  · rintro ⟨ab, hab, z, hz, rfl⟩; rw [show z = [0] from hz]
    obtain ⟨a, ha, u, hu, rfl⟩ := Language.mem_mul.mp hab; rw [show a = [1] from ha]
    exact ⟨u, (mem_char_star_iff 1 u).mp hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨[1] ++ u, Language.append_mem_mul rfl ((mem_char_star_iff 1 u).mpr hu), [0], rfl, rfl⟩

private lemma append_mem_star {α : Type*} {P : RegularExpression α} {a y : List α}
    (ha : a ∈ (P.star).matches') (hy : y ∈ P.matches') : a ++ y ∈ (P.star).matches' := by
  rw [RegularExpression.matches'_star, Language.mem_kstar] at ha ⊢
  obtain ⟨L, rfl, hL⟩ := ha
  refine ⟨L ++ [y], by simp, fun z hz ↦ ?_⟩
  rcases List.mem_append.mp hz with h | h
  · exact hL z h
  · rwa [List.mem_singleton.mp h]

private lemma mtPrefixStar_of_zero_one (x : List (Fin 4)) (hx : ∀ c ∈ x, c = 0 ∨ c = 1) :
    x ∈ (mtPrefixBlock.star).matches' ∨
      ∃ a u : List (Fin 4), a ∈ (mtPrefixBlock.star).matches' ∧
        (∀ c ∈ u, c = 1) ∧ x = a ++ [1] ++ u := by
  induction x using List.reverseRecOn with
  | nil => rw [RegularExpression.matches'_star]; exact Or.inl (Language.nil_mem_kstar _)
  | append_singleton xs d ih =>
    rcases ih (fun c hc ↦ hx c (List.mem_append_left [d] hc)) with hxs | ⟨a, u, ha, hu, rfl⟩
    · rcases hx d (by simp) with rfl | rfl
      · exact Or.inl (append_mem_star hxs ((mem_mtPrefixBlock_iff [0]).mpr (Or.inl rfl)))
      · exact Or.inr ⟨xs, [], hxs, by simp, by simp⟩
    · rcases hx d (by simp) with rfl | rfl
      · rw [show a ++ [1] ++ u ++ [0] = a ++ ([1] ++ u ++ [0]) by simp [List.append_assoc]]
        exact Or.inl (append_mem_star ha ((mem_mtPrefixBlock_iff _).mpr (Or.inr ⟨u, hu, rfl⟩)))
      · refine Or.inr ⟨a, u ++ [1], ha, fun c hc ↦ ?_, by simp [List.append_assoc]⟩
        rcases List.mem_append.mp hc with hcu | hc1
        · exact hu c hcu
        · exact List.mem_singleton.mp hc1

private lemma mtPrefixStar_props {w : List (Fin 4)} (hw : w ∈ (mtPrefixBlock.star).matches') :
    (∀ c ∈ w, c = 0 ∨ c = 1) ∧ (w = [] ∨ ∃ v : List (Fin 4), w = v ++ [0]) := by
  rw [RegularExpression.matches'_star, Language.mem_kstar] at hw; obtain ⟨L, rfl, hL⟩ := hw
  have hblock : ∀ y ∈ L, (∀ c ∈ y, c = 0 ∨ c = 1) ∧ ∃ v, y = v ++ [0] := fun y hy ↦ by
    rcases (mem_mtPrefixBlock_iff y).mp (hL y hy) with rfl | ⟨u, hu, rfl⟩
    · exact ⟨by simp, [], rfl⟩
    · refine ⟨fun c hc ↦ ?_, [1] ++ u, rfl⟩
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with (rfl | hcu) | rfl
      · exact Or.inr rfl
      · exact Or.inr (hu c hcu)
      · exact Or.inl rfl
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · obtain ⟨y, hyL, hcy⟩ := List.mem_flatten.mp hc; exact (hblock y hyL).1 c hcy
  · cases L using List.reverseRecOn with
    | nil => exact Or.inl rfl
    | append_singleton init last =>
      obtain ⟨v, rfl⟩ := (hblock last (by simp)).2
      exact Or.inr ⟨init.flatten ++ v, by simp [List.append_assoc]⟩

private lemma mem_rudinShapiroMTRegex_decomp (x : List (Fin 4)) :
    x ∈ rudinShapiroMTRegex.matches' ↔
      ∃ a b : List (Fin 4), a ∈ (mtPrefixBlock.star).matches' ∧
        (∀ c ∈ b, c = 3) ∧ a ++ b = x := by
  rw [rudinShapiroMTRegex_def, ← mtPrefixBlock, RegularExpression.matches'_mul, Language.mem_mul]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ha, (mem_char_star_iff 3 b).mp hb, h⟩,
    fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, ha, b, (mem_char_star_iff 3 b).mpr hb, h⟩⟩

private lemma rudinShapiroMTRegex_step_zero (x : List (Fin 4)) :
    x ++ [0] ∈ rudinShapiroMTRegex.matches' ↔ ∀ c ∈ x, c = 0 ∨ c = 1 := by
  rw [mem_rudinShapiroMTRegex_decomp]; refine ⟨?_, fun hx ↦ ⟨x ++ [0], [], ?_, by simp, by simp⟩⟩
  · rintro ⟨a, b, ha, hb3, hab⟩
    cases b using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at hab; subst hab
      exact fun c hc ↦ (mtPrefixStar_props ha).1 c (List.mem_append_left [0] hc)
    | append_singleton bs d =>
      rw [← List.append_assoc] at hab
      have hd0 : d = 0 := by simpa using congrArg List.getLast? hab
      have hd3 := hb3 d (by simp); rw [hd0] at hd3; exact absurd hd3 (by decide)
  · rcases mtPrefixStar_of_zero_one x hx with hxs | ⟨a, u, ha, hu, rfl⟩
    · exact append_mem_star hxs ((mem_mtPrefixBlock_iff [0]).mpr (Or.inl rfl))
    · rw [show a ++ [1] ++ u ++ [0] = a ++ ([1] ++ u ++ [0]) by simp [List.append_assoc]]
      exact append_mem_star ha ((mem_mtPrefixBlock_iff _).mpr (Or.inr ⟨u, hu, rfl⟩))

private lemma rudinShapiroMTRegex_step_one_two (x : List (Fin 4)) {d : Fin 4}
    (hd : d = 1 ∨ d = 2) : x ++ [d] ∉ rudinShapiroMTRegex.matches' := by
  rw [mem_rudinShapiroMTRegex_decomp]; rintro ⟨a, b, ha, hb3, hab⟩
  cases b using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at hab; subst hab
    rcases (mtPrefixStar_props ha).2 with hnil | ⟨v, hv⟩
    · simp at hnil
    · have hd0 : d = 0 := by simpa using congrArg List.getLast? hv
      rcases hd with rfl | rfl <;> exact absurd hd0 (by decide)
  | append_singleton bs c =>
    rw [← List.append_assoc] at hab
    have hcd : c = d := by simpa using congrArg List.getLast? hab
    have hc3 := hb3 c (by simp); rw [hcd] at hc3
    rcases hd with rfl | rfl <;> exact absurd hc3 (by decide)

private lemma rudinShapiroMTRegex_step_three (x : List (Fin 4)) :
    x ++ [3] ∈ rudinShapiroMTRegex.matches' ↔ x ∈ rudinShapiroMTRegex.matches' := by
  simp only [mem_rudinShapiroMTRegex_decomp]; refine ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, hb3, hab⟩
    cases b using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at hab; subst hab
      rcases (mtPrefixStar_props ha).1 3 (by simp) with h | h <;> exact absurd h (by decide)
    | append_singleton bs c =>
      rw [← List.append_assoc] at hab
      exact ⟨a, bs, ha, fun u hu ↦ hb3 u (List.mem_append_left [c] hu),
        List.append_inj_left' hab rfl⟩
  · rintro ⟨a, b, ha, hb3, rfl⟩
    refine ⟨a, b ++ [3], ha, fun u hu ↦ ?_, by simp [List.append_assoc]⟩
    rcases List.mem_append.mp hu with hub | hu3
    · exact hb3 u hub
    · exact List.mem_singleton.mp hu3

private lemma rudinShapiroT_two_val : rudinShapiroT 2 = 1 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, rudinShapiroT_succ, rudinShapiroT_one, rudinShapiroSign_two_val]
  norm_num

private lemma pseudoSquare_rudinShapiroT_step_zero {q : ℕ} (hq : 1 ≤ q) :
    (TauCeti.rudinShapiroSign q = 1 →
      pseudoSquare (rudinShapiroT (4 * q)).toNat =
        4 * pseudoSquare (rudinShapiroT (q - 1)).toNat + 1) ∧
    (TauCeti.rudinShapiroSign q = -1 →
      pseudoSquare (rudinShapiroT (4 * q)).toNat + 3 ≤
        4 * pseudoSquare (rudinShapiroT (q - 1)).toNat) := by
  have ht_nn := rudinShapiroT_nonneg (q - 1); have h4q_nn := rudinShapiroT_nonneg (4 * q)
  have hrec := rudinShapiroT_four_mul hq; refine ⟨fun haq ↦ ?_, fun haq ↦ ?_⟩
  · rw [show (rudinShapiroT (4 * q)).toNat = 2 * (rudinShapiroT (q - 1)).toNat + 1 by omega,
      pseudoSquare_two_mul_add_one]
  · have hm1 := pseudoSquare_two_mul_sub_one_le (x := (rudinShapiroT (q - 1)).toNat) (by omega)
    rw [show (rudinShapiroT (4 * q)).toNat = 2 * (rudinShapiroT (q - 1)).toNat - 1 by omega]; omega

private lemma pseudoSquare_rudinShapiroT_step_one {q : ℕ} (hq : 1 ≤ q) :
    pseudoSquare (rudinShapiroT (4 * q + 1)).toNat =
      4 * pseudoSquare (rudinShapiroT (q - 1)).toNat := by
  have := rudinShapiroT_nonneg (q - 1); rw [rudinShapiroT_four_mul_add_one hq,
    show (2 * rudinShapiroT (q - 1)).toNat = 2 * (rudinShapiroT (q - 1)).toNat by omega,
    pseudoSquare_two_mul]

private lemma pseudoSquare_rudinShapiroT_step_two {q : ℕ} (hq : 1 ≤ q) :
    pseudoSquare (rudinShapiroT (4 * q + 2)).toNat ≤
      4 * pseudoSquare (rudinShapiroT (q - 1)).toNat + 1 := by
  have ht_nn := rudinShapiroT_nonneg (q - 1); have ht4_nn := rudinShapiroT_nonneg (4 * q + 2)
  have hstep := rudinShapiroT_succ (q - 1); rw [show q - 1 + 1 = q by omega] at hstep
  have hrec := rudinShapiroT_four_mul_add_two hq
  rcases parSign_eq_one_or_neg_one q with hpq | hpq
  · rw [show (rudinShapiroT (4 * q + 2)).toNat =
      2 * (rudinShapiroT (q - 1)).toNat + 1 by omega, pseudoSquare_two_mul_add_one]
  · have hm1 := pseudoSquare_two_mul_sub_one_le (x := (rudinShapiroT (q - 1)).toNat) (by omega)
    rw [show (rudinShapiroT (4 * q + 2)).toNat =
      2 * (rudinShapiroT (q - 1)).toNat - 1 by omega]; omega

private lemma pseudoSquare_rudinShapiroT_step_three (q : ℕ) :
    pseudoSquare (rudinShapiroT (4 * q + 3)).toNat = 4 * pseudoSquare (rudinShapiroT q).toNat := by
  have := rudinShapiroT_nonneg q; rw [rudinShapiroT_four_mul_add_three,
    show (2 * rudinShapiroT q).toNat = 2 * (rudinShapiroT q).toNat by omega, pseudoSquare_two_mul]

private lemma pseudoSquare_rudinShapiroT_le (n : ℕ) :
    pseudoSquare (rudinShapiroT n).toNat ≤ n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n
      · simp
      · simp
      · simp [rudinShapiroT_two_val]
      · rw [show (3 : ℕ) = 4 * 0 + 3 by rfl, pseudoSquare_rudinShapiroT_step_three]; simp
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hq1 : 1 ≤ q := by omega
      have hih_qm1 := ih (q - 1) (by omega); have hih_q := ih q (by omega)
      interval_cases r
      · rw [add_zero]; obtain ⟨h1, h2⟩ := pseudoSquare_rudinShapiroT_step_zero hq1
        rcases rudinShapiroSign_eq_one_or_neg_one q with haq | haq
        · have := h1 haq; omega
        · have := h2 haq; omega
      · rw [pseudoSquare_rudinShapiroT_step_one hq1]; omega
      · have := pseudoSquare_rudinShapiroT_step_two hq1; omega
      · rw [pseudoSquare_rudinShapiroT_step_three]; omega

private lemma pseudoSquare_rudinShapiroT_four_mul_eq_iff {q : ℕ} (hq : 1 ≤ q) :
    pseudoSquare (rudinShapiroT (4 * q)).toNat = 4 * q + 1 ↔
      pseudoSquare (rudinShapiroT (q - 1)).toNat = q ∧ TauCeti.rudinShapiroSign q = 1 := by
  have hih := pseudoSquare_rudinShapiroT_le (q - 1)
  obtain ⟨h1, h2⟩ := pseudoSquare_rudinShapiroT_step_zero hq
  rcases rudinShapiroSign_eq_one_or_neg_one q with haq | haq
  · rw [h1 haq, haq]; omega
  · have := h2 haq; rw [haq]; exact ⟨fun h ↦ by omega, fun ⟨_, h⟩ ↦ absurd h (by decide)⟩

private lemma pseudoSquare_rudinShapiroT_four_mul_add_one_lt (q : ℕ) :
    pseudoSquare (rudinShapiroT (4 * q + 1)).toNat ≤ 4 * q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · rw [pseudoSquare_rudinShapiroT_step_one (by omega)]
    have := pseudoSquare_rudinShapiroT_le (q - 1); omega

private lemma pseudoSquare_rudinShapiroT_four_mul_add_two_lt (q : ℕ) :
    pseudoSquare (rudinShapiroT (4 * q + 2)).toNat ≤ 4 * q + 1 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [rudinShapiroT_two_val]
  · have := pseudoSquare_rudinShapiroT_step_two (q := q) (by omega)
    have := pseudoSquare_rudinShapiroT_le (q - 1); omega

private lemma pred_eq_and_sign_iff_digits_zero_one :
    ∀ q : ℕ, 1 ≤ q →
      ((pseudoSquare (rudinShapiroT (q - 1)).toNat = q ∧ TauCeti.rudinShapiroSign q = 1) ↔
        ∀ c ∈ msdDigits 4 q, c = 0 ∨ c = 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq1; rcases lt_or_ge q 4 with hq4 | hq4
    · interval_cases q
      · have h := msdDigits_four_single 1 (by decide); change msdDigits 4 1 = [1] at h; simp [h]
      · have h := msdDigits_four_single 2 (by decide); change msdDigits 4 2 = [2] at h; simp [h]
      · have h := msdDigits_four_single 3 (by decide); change msdDigits 4 3 = [3] at h
        simp [h, rudinShapiroT_two_val]
    · obtain ⟨u, v, hv, rfl⟩ : ∃ u v, v < 4 ∧ q = 4 * u + v := ⟨q / 4, q % 4, by omega, by omega⟩
      have hu1 : 1 ≤ u := by omega
      interval_cases v
      · rw [show msdDigits 4 (4 * u + 0) = msdDigits 4 u ++ [0] from
            msdDigits_four_snoc 0 (Or.inl (by omega)),
          add_zero, sign_four_mul, show 4 * u - 1 = 4 * (u - 1) + 3 by omega,
          pseudoSquare_rudinShapiroT_step_three,
          show (4 * pseudoSquare (rudinShapiroT (u - 1)).toNat = 4 * u) ↔
            pseudoSquare (rudinShapiroT (u - 1)).toNat = u by omega,
          ih u (by omega) hu1]
        simp only [List.mem_append, List.mem_singleton]
        exact ⟨fun h c hc ↦ hc.elim (h c) Or.inl, fun h c hcu ↦ h c (Or.inl hcu)⟩
      · rw [show msdDigits 4 (4 * u + 1) = msdDigits 4 u ++ [1] from
            msdDigits_four_snoc 1 (Or.inl (by omega)),
          sign_four_mul_add_one, show 4 * u + 1 - 1 = 4 * u by omega,
          pseudoSquare_rudinShapiroT_four_mul_eq_iff hu1]
        refine Iff.trans ⟨fun ⟨h, _⟩ ↦ h, fun ⟨h1, ha⟩ ↦ ⟨⟨h1, ha⟩, ha⟩⟩ ?_
        rw [ih u (by omega) hu1]; simp only [List.mem_append, List.mem_singleton]
        exact ⟨fun h c hc ↦ hc.elim (h c) Or.inr, fun h c hcu ↦ h c (Or.inl hcu)⟩
      · rw [show msdDigits 4 (4 * u + 2) = msdDigits 4 u ++ [2] from
            msdDigits_four_snoc 2 (Or.inl (by omega)), show 4 * u + 2 - 1 = 4 * u + 1 by omega]
        have := pseudoSquare_rudinShapiroT_four_mul_add_one_lt u
        refine ⟨fun ⟨h, _⟩ ↦ by omega, fun h ↦ ?_⟩
        rcases h 2 (by simp) with h0 | h1 <;> [exact absurd h0 (by decide);
          exact absurd h1 (by decide)]
      · rw [show msdDigits 4 (4 * u + 3) = msdDigits 4 u ++ [3] from
            msdDigits_four_snoc 3 (Or.inl (by omega)), show 4 * u + 3 - 1 = 4 * u + 2 by omega]
        have := pseudoSquare_rudinShapiroT_four_mul_add_two_lt u
        refine ⟨fun ⟨h, _⟩ ↦ by omega, fun h ↦ ?_⟩
        rcases h 3 (by simp) with h0 | h1 <;> [exact absurd h0 (by decide);
          exact absurd h1 (by decide)]

/-- For every $n \in \mathbb{N}$, $m(t(n)) \le n + 1$, with equality if and only if the canonical
base-$4$ expansion $(n)_4$ matches $(0 \cup 11^*0)^* 3^*$. -/
theorem pseudoSquare_rudinShapiroT_le_and_eq_iff (n : ℕ) :
    pseudoSquare (rudinShapiroT n).toNat ≤ n + 1 ∧
      (pseudoSquare (rudinShapiroT n).toNat = n + 1 ↔
        msdDigits 4 n ∈ rudinShapiroMTRegex.matches') := by
  refine ⟨pseudoSquare_rudinShapiroT_le n, ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [rudinShapiroT_zero, Int.toNat_one, pseudoSquare_one, zero_add, msdDigits_zero,
        true_iff]
      refine (mem_rudinShapiroMTRegex_decomp []).mpr ⟨[], [], ?_, by simp, rfl⟩
      rw [RegularExpression.matches'_star]; exact Language.nil_mem_kstar _
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      interval_cases r
      · rw [show msdDigits 4 (4 * q + 0) = msdDigits 4 q ++ [0] from
            msdDigits_four_snoc 0 (Or.inl (by omega)),
          add_zero, pseudoSquare_rudinShapiroT_four_mul_eq_iff (by omega),
          pred_eq_and_sign_iff_digits_zero_one q (by omega), rudinShapiroMTRegex_step_zero]
      · rw [show msdDigits 4 (4 * q + 1) = msdDigits 4 q ++ [1] from
            msdDigits_four_snoc 1 (Or.inr (by decide))]
        have := pseudoSquare_rudinShapiroT_four_mul_add_one_lt q
        exact ⟨fun h ↦ by omega, fun h ↦ absurd h (rudinShapiroMTRegex_step_one_two _ (Or.inl rfl))⟩
      · rw [show msdDigits 4 (4 * q + 2) = msdDigits 4 q ++ [2] from
            msdDigits_four_snoc 2 (Or.inr (by decide))]
        have := pseudoSquare_rudinShapiroT_four_mul_add_two_lt q
        exact ⟨fun h ↦ by omega, fun h ↦ absurd h (rudinShapiroMTRegex_step_one_two _ (Or.inr rfl))⟩
      · rw [show msdDigits 4 (4 * q + 3) = msdDigits 4 q ++ [3] from
            msdDigits_four_snoc 3 (Or.inr (by decide)),
          pseudoSquare_rudinShapiroT_step_three,
          show (4 * pseudoSquare (rudinShapiroT q).toNat = 4 * q + 3 + 1) ↔
            pseudoSquare (rudinShapiroT q).toNat = q + 1 by omega,
          rudinShapiroMTRegex_step_three]
        exact ih q (by omega)

/-- Brillhart–Morton upper bound $t(n) \le \sqrt{3n}$ for every $n \ge 1$. -/
theorem rudinShapiroT_le_sqrt_three_mul {n : ℕ} (hn : 1 ≤ n) :
    (rudinShapiroT n : ℝ) ≤ Real.sqrt (3 * (n : ℝ)) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hle : rudinShapiroT (2 * m) ≤ rudinShapiroS m := by
      rw [rudinShapiroT_two_mul hm]; linarith [rudinShapiroT_nonneg (m - 1)]
    have hle_r : (rudinShapiroT (2 * m) : ℝ) ≤ (rudinShapiroS m : ℝ) := by exact_mod_cast hle
    refine le_trans hle_r ((rudinShapiroS_le_sqrt_six_mul hm).trans_eq ?_)
    congr 1; push_cast; ring
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp [Real.sqrt_nonneg]
    · have hm : 1 ≤ m := by omega
      have hle : rudinShapiroT (2 * m + 1) ≤ rudinShapiroS m := by
        rw [rudinShapiroT_two_mul_add_one]; linarith [rudinShapiroT_nonneg m]
      have hle_r : (rudinShapiroT (2 * m + 1) : ℝ) ≤ (rudinShapiroS m : ℝ) := by exact_mod_cast hle
      refine le_trans hle_r ((rudinShapiroS_le_sqrt_six_mul hm).trans ?_)
      apply Real.sqrt_le_sqrt; push_cast; linarith

/-- Combined Brillhart–Morton bounds $\sqrt{3n / 5} \le s(n) \le \sqrt{6n}$ and
$0 \le t(n) \le \sqrt{3n}$ for every $n \ge 1$. -/
theorem brillhart_morton_bounds {n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt (3 * (n : ℝ) / 5) ≤ (rudinShapiroS n : ℝ) ∧
      (rudinShapiroS n : ℝ) ≤ Real.sqrt (6 * (n : ℝ))) ∧
    (0 ≤ (rudinShapiroT n : ℝ) ∧
      (rudinShapiroT n : ℝ) ≤ Real.sqrt (3 * (n : ℝ))) := by
  refine ⟨⟨?_, rudinShapiroS_le_sqrt_six_mul hn⟩,
    ⟨by exact_mod_cast rudinShapiroT_nonneg n, rudinShapiroT_le_sqrt_three_mul hn⟩⟩
  refine le_trans (Real.sqrt_le_sqrt ?_) (sqrt_three_mul_add_seven_div_five_le_rudinShapiroS hn)
  linarith

/-- Natural-number upper bound $3\omega(k) \le 5 m(k)$ for every $k \in \mathbb{N}$. -/
theorem three_mul_rudinShapiroOmega_le_five_mul_pseudoSquare (k : ℕ) :
    3 * rudinShapiroOmega k ≤ 5 * pseudoSquare k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_ne (rudinShapiroOmega k) 0 with hw0 | hw_pos
    · rw [hw0]; simp
    · have hlo := (pseudoSquare_rudinShapiroS_nat_bounds (n := rudinShapiroOmega k) (by omega)).1
      rw [toNat_rudinShapiroS_eq_iff.mpr (rudinShapiroS_rudinShapiroOmega (by omega))] at hlo
      omega

/-- Real upper bound $\omega(k) \le \frac{5}{3} m(k)$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroOmega_le_five_div_three_pseudoSquare (k : ℕ) :
    (rudinShapiroOmega k : ℝ) ≤ (5 / 3 : ℝ) * (pseudoSquare k : ℝ) := by
  have h : (3 * rudinShapiroOmega k : ℝ) ≤ (5 * pseudoSquare k : ℕ) := by
    exact_mod_cast three_mul_rudinShapiroOmega_le_five_mul_pseudoSquare k
  push_cast at h; linarith

/-- Quadratic upper bound $\omega(k) \le \frac{5}{3} k^2$ for every $k \in \mathbb{N}$. -/
theorem rudinShapiroOmega_le_five_div_three_sq (k : ℕ) :
    (rudinShapiroOmega k : ℝ) ≤ (5 / 3 : ℝ) * (k : ℝ) ^ 2 := by
  have hps : (pseudoSquare k : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact_mod_cast (pseudoSquare_bounds k).2
  linarith [rudinShapiroOmega_le_five_div_three_pseudoSquare k]

end Papers.arxiv_2302_00405
