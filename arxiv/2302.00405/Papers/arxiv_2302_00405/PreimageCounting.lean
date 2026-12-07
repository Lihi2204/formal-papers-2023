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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2302_00405.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preimage Counting for `s(n)` and Initial-Segment Value Counts for `t(n)`

This module formalizes Section 8 (*Counting*) and the first half of Section 9 (*New results*) of
Narad Rampersad and Jeffrey Shallit, *Rudin-Shapiro Sums Via Automata Theory and Logic*
(`arXiv:2302.00405v3`), under standard Lean axioms:

1. **Injectivity and exact range of `(s(n), t(n), a(n))`**: every $n \in \mathbb{N}$ is uniquely
   determined by $(s(n), t(n), a(n))$, characterizing all attained triples $(x, y, \varepsilon)$.
2. **Preimage cardinality of `s`** (`rssums3.tex:1143-1170`, Theorem 23):
   $\{k \in \mathbb{N} \mid s(k) = n\}$ is finite of cardinality $n$.
3. **Preimages and prefix counts of `t`** (`rssums3.tex:1172-1219`, Theorem 24): infinitude of
   $\{n \in \mathbb{N} \mid t(n) = k\}$ for every $k \in \mathbb{N}$, exact value counts on
   $[0, 4^m / 2)$ ($m \ge 1$) and $[0, 4^m)$, and the $m = 0$ counterexample when $m \ge 1$
   (`x > 1` in the `counta1`/`counta2` verification) is omitted in part (a).

## Main declarations

- `Papers.arxiv_2302_00405.rudinShapiroT_le_rudinShapiroS`,
  `Papers.arxiv_2302_00405.rudinShapiroSTA_injective`,
  `Papers.arxiv_2302_00405.exists_rudinShapiroSTA_iff`,
  `Papers.arxiv_2302_00405.existsUnique_rudinShapiroSTA_of_lt`,
  `Papers.arxiv_2302_00405.existsUnique_rudinShapiroST_diag`,
  `Papers.arxiv_2302_00405.existsUnique_rudinShapiroST_zero`.
- `Papers.arxiv_2302_00405.finite_rudinShapiroS_preimage`,
  `Papers.arxiv_2302_00405.ncard_rudinShapiroS_eq`.
- `Papers.arxiv_2302_00405.card_rudinShapiroT_eq_zero_half_four_pow_zero_counterexample`,
  `Papers.arxiv_2302_00405.card_rudinShapiroT_eq_zero_lt_half_four_pow`,
  `Papers.arxiv_2302_00405.card_rudinShapiroT_eq_lt_half_four_pow`,
  `Papers.arxiv_2302_00405.card_rudinShapiroT_eq_zero_lt_four_pow`,
  `Papers.arxiv_2302_00405.card_rudinShapiroT_eq_two_pow_lt_four_pow`,
  `Papers.arxiv_2302_00405.card_rudinShapiroT_eq_lt_four_pow`,
  `Papers.arxiv_2302_00405.infinite_rudinShapiroT_preimage`.

## Source correspondence

- `rssums3.tex:1147-1170` (Section 8, Theorem 23):
  `finite_rudinShapiroS_preimage`, `ncard_rudinShapiroS_eq`.
- `rssums3.tex:1177-1219` (Section 9, Theorem 24): `infinite_rudinShapiroT_preimage`,
  `card_rudinShapiroT_eq_zero_half_four_pow_zero_counterexample`,
  `card_rudinShapiroT_eq_zero_lt_half_four_pow`, `card_rudinShapiroT_eq_lt_half_four_pow`,
  `card_rudinShapiroT_eq_zero_lt_four_pow`, `card_rudinShapiroT_eq_two_pow_lt_four_pow`,
  `card_rudinShapiroT_eq_lt_four_pow`.

## Formalization Notes

- **`rssums3.tex:1190` (`arXiv:2302.00405v3`, Section 9, Theorem 24, part (a) at $m = 0$)**:
  Part (a) states that for $n \in [0, 4^m / 2)$, $0$ appears as a value of $t(n)$ exactly
  $2^{m - 1}$ times, omitting $m \ge 1$ in prose (whereas the accompanying `counta1` and `counta2`
  formulas on lines 1201–1204 explicitly include `x > 1`, i.e., $4^m > 1 \iff m \ge 1$). At
  $m = 0$, the condition $2n < 4^0$ (`n ∈ [0, 1/2)`) holds only at $n = 0$ where $t(0) = 1 \ne 0$,
  giving $0$ occurrences rather than $2^{-1} = 1/2$; see
  `card_rudinShapiroT_eq_zero_half_four_pow_zero_counterexample` and
  `card_rudinShapiroT_eq_zero_lt_half_four_pow`.
-/

public section

namespace Papers.arxiv_2302_00405

open scoped BigOperators Finset

/-! ### Injectivity and Exact Range of `(s(n), t(n), a(n))` -/

/-- Upper bound $t(n) \le s(n)$ for every $n \in \mathbb{N}$. -/
theorem rudinShapiroT_le_rudinShapiroS (n : ℕ) : rudinShapiroT n ≤ rudinShapiroS n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 1 ≤ m := by omega
      have h0 := rudinShapiroT_nonneg (m - 1)
      rw [rudinShapiroS_two_mul hm, rudinShapiroT_two_mul hm]; omega
    · have h0 := rudinShapiroT_nonneg m
      rw [rudinShapiroS_two_mul_add_one, rudinShapiroT_two_mul_add_one]; omega

private lemma neg_one_pow_eq_of_rudinShapiroS_eq {n x : ℕ} (hx : 1 ≤ x)
    (hs : rudinShapiroS n = (x : ℤ)) : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (x - 1) := by
  have hpar := (rudinShapiroS_and_T_parity n).1
  have hmod : n % 2 = (x - 1) % 2 := by omega
  rw [← Nat.mod_add_div n 2, ← Nat.mod_add_div (x - 1) 2, hmod, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private lemma neg_one_pow_congr_of_rudinShapiroS_eq {m₁ m₂ : ℕ}
    (h : rudinShapiroS m₁ = rudinShapiroS m₂) : (-1 : ℤ) ^ m₁ = (-1 : ℤ) ^ m₂ := by
  have hp₁ := (rudinShapiroS_and_T_parity m₁).1; have hp₂ := (rudinShapiroS_and_T_parity m₂).1
  have hmod : m₁ % 2 = m₂ % 2 := by omega
  rw [← Nat.mod_add_div m₁ 2, ← Nat.mod_add_div m₂ 2, hmod, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private lemma eq_zero_of_rudinShapiroS_eq_one_and_T_eq_one {n : ℕ}
    (hs : rudinShapiroS n = 1) (ht : rudinShapiroT n = 1) : n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · exfalso; have hpar := (rudinShapiroS_and_T_parity n).1
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hs2 := rudinShapiroS_two_mul hm1; have ht2 := rudinShapiroT_two_mul hm1
      have hsm : rudinShapiroS m = 1 := by omega
      have htm1 : rudinShapiroT (m - 1) = 0 := by omega
      have hpow : (-1 : ℤ) ^ m = 1 := by
        simpa using neg_one_pow_eq_of_rudinShapiroS_eq (x := 1) le_rfl hsm
      have htsucc := rudinShapiroT_succ (m - 1)
      rw [show m - 1 + 1 = m by omega, htm1, zero_add, hpow, one_mul] at htsucc
      have htm_nonneg := rudinShapiroT_nonneg m
      have htm : rudinShapiroT m = 1 := by
        rcases rudinShapiroSign_eq_one_or_neg_one m with ha | ha <;> omega
      exact absurd (ih m (by omega) hsm htm) (by omega)

/-- The triple map $n \mapsto (s(n), t(n), a(n))$ is injective on $\mathbb{N}$. -/
theorem rudinShapiroSTA_injective :
    Function.Injective
      (fun n : ℕ ↦ (rudinShapiroS n, rudinShapiroT n, TauCeti.rudinShapiroSign n)) := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | ind n₁ ih =>
    intro n₂ h; simp only [Prod.mk.injEq] at h; obtain ⟨hs, ht, ha⟩ := h
    have hp₁ := (rudinShapiroS_and_T_parity n₁).1; have hp₂ := (rudinShapiroS_and_T_parity n₂).1
    rcases Nat.even_or_odd' n₁ with ⟨m₁, rfl | rfl⟩
    · obtain ⟨m₂, rfl⟩ : ∃ m₂, n₂ = 2 * m₂ := ⟨n₂ / 2, by omega⟩
      rcases eq_or_ne m₁ 0 with rfl | hm₁
      · simp only [mul_zero, rudinShapiroS_zero, rudinShapiroT_zero] at hs ht
        exact (eq_zero_of_rudinShapiroS_eq_one_and_T_eq_one hs.symm ht.symm).symm
      · rcases eq_or_ne m₂ 0 with rfl | hm₂
        · simp only [mul_zero, rudinShapiroS_zero, rudinShapiroT_zero] at hs ht
          exact eq_zero_of_rudinShapiroS_eq_one_and_T_eq_one hs ht
        · have hm₁' : 1 ≤ m₁ := by omega
          have hm₂' : 1 ≤ m₂ := by omega
          rw [rudinShapiroS_two_mul hm₁', rudinShapiroS_two_mul hm₂'] at hs
          rw [rudinShapiroT_two_mul hm₁', rudinShapiroT_two_mul hm₂'] at ht
          rw [TauCeti.rudinShapiroSign_two_mul, TauCeti.rudinShapiroSign_two_mul] at ha
          have hsm : rudinShapiroS m₁ = rudinShapiroS m₂ := by omega
          have htm1 : rudinShapiroT (m₁ - 1) = rudinShapiroT (m₂ - 1) := by omega
          have hts₁ := rudinShapiroT_succ (m₁ - 1); have hts₂ := rudinShapiroT_succ (m₂ - 1)
          rw [show m₁ - 1 + 1 = m₁ by omega] at hts₁; rw [show m₂ - 1 + 1 = m₂ by omega] at hts₂
          have htm : rudinShapiroT m₁ = rudinShapiroT m₂ := by
            rw [hts₁, hts₂, htm1, neg_one_pow_congr_of_rudinShapiroS_eq hsm, ha]
          rw [ih m₁ (by omega) (Prod.ext hsm (Prod.ext htm ha))]
    · obtain ⟨m₂, rfl⟩ : ∃ m₂, n₂ = 2 * m₂ + 1 := ⟨n₂ / 2, by omega⟩
      rw [rudinShapiroS_two_mul_add_one, rudinShapiroS_two_mul_add_one] at hs
      rw [rudinShapiroT_two_mul_add_one, rudinShapiroT_two_mul_add_one] at ht
      rw [TauCeti.rudinShapiroSign_two_mul_add_one, TauCeti.rudinShapiroSign_two_mul_add_one] at ha
      have hsm : rudinShapiroS m₁ = rudinShapiroS m₂ := by omega
      have htm : rudinShapiroT m₁ = rudinShapiroT m₂ := by omega
      rw [neg_one_pow_congr_of_rudinShapiroS_eq hsm] at ha
      have ham : TauCeti.rudinShapiroSign m₁ = TauCeti.rudinShapiroSign m₂ := by
        rcases neg_one_pow_eq_or ℤ m₂ with hp | hp <;> rw [hp] at ha <;> linarith
      rw [ih m₁ (by omega) (Prod.ext hsm (Prod.ext htm ham))]

private lemma rudinShapiroSign_boundary (n : ℕ) :
    (rudinShapiroT n = 0 → TauCeti.rudinShapiroSign n = 1) ∧
      (rudinShapiroT n = rudinShapiroS n → TauCeti.rudinShapiroSign n = (-1 : ℤ) ^ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨fun ht0 ↦ ?_, fun hts ↦ ?_⟩
    · have hpar := (rudinShapiroS_and_T_parity n).2.1
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [rudinShapiroT_two_mul_add_one] at ht0
      rw [TauCeti.rudinShapiroSign_two_mul_add_one, (ih k (by omega)).2 (by omega), ← pow_add,
        show k + k = 2 * k by ring, (even_two_mul k).neg_one_pow]
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · have hk1 : 1 ≤ k := by omega
          have hs2 := rudinShapiroS_two_mul hk1; have ht2 := rudinShapiroT_two_mul hk1
          have htk1 : rudinShapiroT (k - 1) = 0 := by omega
          have hpark := (rudinShapiroS_and_T_parity (k - 1)).2.1
          obtain ⟨w, rfl⟩ : ∃ w, k = 2 * w := ⟨k / 2, by omega⟩
          have htsucc := rudinShapiroT_succ (2 * w - 1)
          rw [show 2 * w - 1 + 1 = 2 * w by omega, htk1, zero_add,
            (even_two_mul w).neg_one_pow, one_mul] at htsucc
          have hnonneg := rudinShapiroT_nonneg (2 * w)
          have hak : TauCeti.rudinShapiroSign (2 * w) = 1 := by
            rcases rudinShapiroSign_eq_one_or_neg_one (2 * w) with ha | ha <;> omega
          rw [TauCeti.rudinShapiroSign_two_mul, hak, (even_two_mul (2 * w)).neg_one_pow]
        · have hs2 := rudinShapiroS_two_mul_add_one k; have ht2 := rudinShapiroT_two_mul_add_one k
          have htk : rudinShapiroT k = 0 := by omega
          have hpark := (rudinShapiroS_and_T_parity k).2.1
          obtain ⟨w, rfl⟩ : ∃ w, k = 2 * w + 1 := ⟨k / 2, by omega⟩
          rw [TauCeti.rudinShapiroSign_two_mul_add_one, (ih _ (by omega)).1 htk, mul_one,
            (odd_two_mul_add_one w).neg_one_pow, (odd_two_mul_add_one (2 * w + 1)).neg_one_pow]

private def ValidSTA (x y : ℕ) (ε : ℤ) : Prop :=
  1 ≤ x ∧ y ≤ x ∧ x % 2 = y % 2 ∧ (ε = 1 ∨ ε = -1) ∧
    (y = 0 → ε = 1) ∧ (y = x → ε = (-1 : ℤ) ^ (x - 1))

private lemma validSTA_of_eq {n x y : ℕ} {ε : ℤ}
    (hs : rudinShapiroS n = (x : ℤ)) (ht : rudinShapiroT n = (y : ℤ))
    (ha : TauCeti.rudinShapiroSign n = ε) : ValidSTA x y ε := by
  have hs_pos := one_le_rudinShapiroS n; have ht_le := rudinShapiroT_le_rudinShapiroS n
  have hpar_st := (rudinShapiroS_and_T_parity n).2.2; have hx1 : 1 ≤ x := by omega
  have hbound := rudinShapiroSign_boundary n
  refine ⟨hx1, by omega, by omega, ha ▸ rudinShapiroSign_eq_one_or_neg_one n, ?_, ?_⟩
  · rintro rfl; exact ha.symm.trans (hbound.1 (by simpa using ht))
  · rintro rfl; rw [← ha, hbound.2 (ht.trans hs.symm), neg_one_pow_eq_of_rudinShapiroS_eq hx1 hs]

private lemma exists_of_validSTA :
    ∀ M x y : ℕ, ∀ ε : ℤ, 2 * x + (if y = x then 1 else 0) = M → ValidSTA x y ε →
      ∃ n : ℕ, rudinShapiroS n = (x : ℤ) ∧ rudinShapiroT n = (y : ℤ) ∧
        TauCeti.rudinShapiroSign n = ε := by
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro x y ε hM ⟨hx1, hyx, hpar, hε, hy0_sign, hyx_sign⟩
    rcases Nat.even_or_odd' x with ⟨u, rfl | rfl⟩
    · have hu1 : 1 ≤ u := by omega
      obtain ⟨v, rfl⟩ : ∃ v, y = 2 * v := ⟨y / 2, by omega⟩
      let x' : ℕ := u + v; let y' : ℕ := u - v; let ε' : ℤ := (-1 : ℤ) ^ (x' - 1) * ε
      have hx'1 : 1 ≤ x' := by omega
      have hε' : ε' = 1 ∨ ε' = -1 := by
        rcases neg_one_pow_eq_or ℤ (x' - 1) with hp | hp <;> rcases hε with h1 | h1 <;>
          simp [ε', hp, h1]
      have hval' : ValidSTA x' y' ε' := by
        refine ⟨hx'1, by omega, by omega, hε', fun hy'0 ↦ ?_, fun hy'x' ↦ ?_⟩
        · dsimp only [ε']
          rw [show x' = 2 * u by omega, hyx_sign (by omega), ← pow_add,
            show 2 * u - 1 + (2 * u - 1) = 2 * (2 * u - 1) by omega,
            (even_two_mul (2 * u - 1)).neg_one_pow]
        · simp [ε', hy0_sign (by omega)]
      have hM' : 2 * x' + (if y' = x' then 1 else 0) < M := by
        by_cases hvy : 2 * v = 2 * u <;> by_cases hy'x' : y' = x' <;>
          simp only [hvy, hy'x', ↓reduceIte] at hM ⊢ <;> omega
      obtain ⟨m, hsm, htm, ham⟩ := ih _ hM' x' y' ε' rfl hval'
      refine ⟨2 * m + 1, by rw [rudinShapiroS_two_mul_add_one, hsm, htm]; omega,
        by rw [rudinShapiroT_two_mul_add_one, hsm, htm]; omega, ?_⟩
      rw [TauCeti.rudinShapiroSign_two_mul_add_one, neg_one_pow_eq_of_rudinShapiroS_eq hx'1 hsm,
        ham]; dsimp only [ε']
      rw [← mul_assoc, ← pow_add, show x' - 1 + (x' - 1) = 2 * (x' - 1) by ring,
        (even_two_mul (x' - 1)).neg_one_pow, one_mul]
    · obtain ⟨v, rfl⟩ : ∃ v, y = 2 * v + 1 := ⟨y / 2, by omega⟩
      rcases eq_or_ne u 0 with rfl | hu0
      · obtain rfl : v = 0 := by omega
        exact ⟨0, by simp, by simp, by simp [show ε = 1 by simpa using hyx_sign rfl]⟩
      · let x' : ℕ := u + v + 1; let w : ℕ := u - v; let σ : ℤ := (-1 : ℤ) ^ (x' - 1) * ε
        have hσ_or : σ = 1 ∨ σ = -1 := by
          rcases neg_one_pow_eq_or ℤ (x' - 1) with hp | hp <;> rcases hε with h1 | h1 <;>
            simp [σ, hp, h1]
        have hy'_nonneg : 0 ≤ (w : ℤ) + σ := by
          rcases eq_or_ne w 0 with hw0 | hw0
          · have hε1 : ε = 1 := by simpa [(even_two_mul u).neg_one_pow] using hyx_sign (by omega)
            have hσ1 : σ = 1 := by
              simp [σ, show x' - 1 = 2 * u by omega, hε1, (even_two_mul u).neg_one_pow]
            omega
          · rcases hσ_or with hσ1 | hσ1 <;> omega
        let y' : ℕ := ((w : ℤ) + σ).toNat
        have hy'_cast : (y' : ℤ) = (w : ℤ) + σ := Int.toNat_of_nonneg hy'_nonneg
        have hx'1 : 1 ≤ x' := by omega
        have hval' : ValidSTA x' y' ε := by
          refine ⟨hx'1, by rcases hσ_or with h1 | h1 <;> omega,
            by rcases hσ_or with h1 | h1 <;> omega, hε, fun hy'0 ↦ ?_, fun hy'eq ↦ ?_⟩
          · have hw1 : w = 1 ∧ σ = -1 := by rcases hσ_or with h1 | h1 <;> omega
            have hpow_neg : (-1 : ℤ) ^ (x' - 1) = -1 := by
              rw [show x' - 1 = 2 * (u - 1) + 1 by omega, (odd_two_mul_add_one (u - 1)).neg_one_pow]
            have hσ_eq : (-1 : ℤ) * ε = -1 := by simpa [σ, hpow_neg] using hw1.2
            linarith
          · have hσ1 : σ = 1 := by rcases hσ_or with h1 | h1 <;> omega
            have hmul : (-1 : ℤ) ^ (x' - 1) * σ = (-1 : ℤ) ^ (x' - 1) := by rw [hσ1, mul_one]
            dsimp only [σ] at hmul
            rw [← mul_assoc, ← pow_add, show x' - 1 + (x' - 1) = 2 * (x' - 1) by ring,
              (even_two_mul (x' - 1)).neg_one_pow, one_mul] at hmul
            exact hmul
        have hM' : 2 * x' + (if y' = x' then 1 else 0) < M := by
          by_cases hvy : 2 * v + 1 = 2 * u + 1 <;> by_cases hy'eq : y' = x' <;>
            simp only [hvy, hy'eq, ↓reduceIte] at hM ⊢ <;> (rcases hσ_or with h1 | h1 <;> omega)
        obtain ⟨m, hsm, htm, ham⟩ := ih _ hM' x' y' ε rfl hval'
        have hm1 : 1 ≤ m := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp only [rudinShapiroS_zero] at hsm; omega
          · omega
        have htsucc := rudinShapiroT_succ (m - 1)
        rw [show m - 1 + 1 = m by omega, htm, neg_one_pow_eq_of_rudinShapiroS_eq hx'1 hsm,
          ham] at htsucc
        have htm1 : rudinShapiroT (m - 1) = (w : ℤ) := by linarith [hy'_cast, htsucc]
        exact ⟨2 * m, by rw [rudinShapiroS_two_mul hm1, hsm, htm1]; omega,
          by rw [rudinShapiroT_two_mul hm1, hsm, htm1]; omega,
          by rw [TauCeti.rudinShapiroSign_two_mul, ham]⟩

/-- Exact characterization of all triples $(x, y, \varepsilon) \in \mathbb{N} \times \mathbb{N}
\times \mathbb{Z}$ attained by $(s(n), t(n), a(n))$. -/
theorem exists_rudinShapiroSTA_iff (x y : ℕ) (ε : ℤ) :
    (∃ n : ℕ, rudinShapiroS n = (x : ℤ) ∧ rudinShapiroT n = (y : ℤ) ∧
      TauCeti.rudinShapiroSign n = ε) ↔
      1 ≤ x ∧ y ≤ x ∧ x % 2 = y % 2 ∧ (ε = 1 ∨ ε = -1) ∧
        (y = 0 → ε = 1) ∧ (y = x → ε = (-1 : ℤ) ^ (x - 1)) :=
  ⟨fun ⟨_, hs, ht, ha⟩ ↦ validSTA_of_eq hs ht ha, fun h ↦ exists_of_validSTA _ x y ε rfl h⟩

/-- For every strict interior lattice point $(x, y)$ with $0 < y < x$ and $x \equiv y \pmod 2$,
there is a unique $n \in \mathbb{N}$ with $(s(n), t(n), a(n)) = (x, y, 1)$ and a unique
$n \in \mathbb{N}$ with $(s(n), t(n), a(n)) = (x, y, -1)$. -/
theorem existsUnique_rudinShapiroSTA_of_lt {x y : ℕ} (hy0 : 0 < y) (hyx : y < x)
    (hpar : x % 2 = y % 2) :
    (∃! n : ℕ, rudinShapiroS n = (x : ℤ) ∧ rudinShapiroT n = (y : ℤ) ∧
        TauCeti.rudinShapiroSign n = 1) ∧
      (∃! n : ℕ, rudinShapiroS n = (x : ℤ) ∧ rudinShapiroT n = (y : ℤ) ∧
        TauCeti.rudinShapiroSign n = -1) := by
  have huniq : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      ∃! n : ℕ, rudinShapiroS n = (x : ℤ) ∧ rudinShapiroT n = (y : ℤ) ∧
        TauCeti.rudinShapiroSign n = ε := fun ε hε ↦ by
    obtain ⟨n, hn⟩ := (exists_rudinShapiroSTA_iff x y ε).mpr
      ⟨by omega, by omega, hpar, hε, by omega, by omega⟩
    exact ⟨n, hn, fun m hm ↦ rudinShapiroSTA_injective (Prod.ext (hm.1.trans hn.1.symm)
      (Prod.ext (hm.2.1.trans hn.2.1.symm) (hm.2.2.trans hn.2.2.symm)))⟩
  exact ⟨huniq 1 (Or.inl rfl), huniq (-1) (Or.inr rfl)⟩

/-- For every $x \ge 1$, there is a unique $n \in \mathbb{N}$ with $(s(n), t(n)) = (x, x)$, and it
satisfies $a(n) = (-1)^{x - 1}$. -/
theorem existsUnique_rudinShapiroST_diag {x : ℕ} (hx : 1 ≤ x) :
    (∃! n : ℕ, rudinShapiroS n = (x : ℤ) ∧ rudinShapiroT n = (x : ℤ)) ∧
      ∀ n : ℕ, rudinShapiroS n = (x : ℤ) → rudinShapiroT n = (x : ℤ) →
        TauCeti.rudinShapiroSign n = (-1 : ℤ) ^ (x - 1) := by
  have hsign : ∀ n : ℕ, rudinShapiroS n = (x : ℤ) → rudinShapiroT n = (x : ℤ) →
      TauCeti.rudinShapiroSign n = (-1 : ℤ) ^ (x - 1) :=
    fun n hs ht ↦ (validSTA_of_eq hs ht rfl).2.2.2.2.2 rfl
  obtain ⟨n, hs, ht, _⟩ := (exists_rudinShapiroSTA_iff x x ((-1 : ℤ) ^ (x - 1))).mpr
    ⟨hx, le_rfl, rfl, neg_one_pow_eq_or ℤ (x - 1), by omega, fun _ ↦ rfl⟩
  exact ⟨⟨n, ⟨hs, ht⟩, fun m hm ↦ rudinShapiroSTA_injective (Prod.ext (hm.1.trans hs.symm)
    (Prod.ext (hm.2.trans ht.symm) ((hsign m hm.1 hm.2).trans (hsign n hs ht).symm)))⟩, hsign⟩

/-- For every $u \ge 1$, there is a unique $n \in \mathbb{N}$ with $(s(n), t(n)) = (2u, 0)$, and it
satisfies $a(n) = 1$. -/
theorem existsUnique_rudinShapiroST_zero {u : ℕ} (hu : 1 ≤ u) :
    (∃! n : ℕ, rudinShapiroS n = 2 * (u : ℤ) ∧ rudinShapiroT n = 0) ∧
      ∀ n : ℕ, rudinShapiroS n = 2 * (u : ℤ) → rudinShapiroT n = 0 →
        TauCeti.rudinShapiroSign n = 1 := by
  have hsign : ∀ n : ℕ, rudinShapiroS n = 2 * (u : ℤ) → rudinShapiroT n = 0 →
      TauCeti.rudinShapiroSign n = 1 :=
    fun n hs ht ↦ (validSTA_of_eq (x := 2 * u) (y := 0) (by simpa using hs) (by simpa using ht)
      rfl).2.2.2.2.1 rfl
  obtain ⟨n, hs, ht, _⟩ := (exists_rudinShapiroSTA_iff (2 * u) 0 1).mpr
    ⟨by omega, by omega, by omega, Or.inl rfl, fun _ ↦ rfl, by omega⟩
  have hs' : rudinShapiroS n = 2 * (u : ℤ) := by push_cast at hs; exact hs
  have ht' : rudinShapiroT n = 0 := by simpa using ht
  exact ⟨⟨n, ⟨hs', ht'⟩, fun m hm ↦ rudinShapiroSTA_injective (Prod.ext (hm.1.trans hs'.symm)
    (Prod.ext (hm.2.trans ht'.symm) ((hsign m hm.1 hm.2).trans (hsign n hs' ht').symm)))⟩, hsign⟩

/-! ### Counting `k` with `s(k) = n` -/

private def staIdx (n : ℕ) (p : ℕ × ℤ) : ℕ :=
  if p.2 = 1 then p.1 - n % 2 else p.1 - (1 - n % 2)

private def staInv (n z : ℕ) : ℕ × ℤ :=
  if z % 2 = 0 then (z + n % 2, 1) else (z + (1 - n % 2), -1)

private lemma staInv_staIdx {n : ℕ} {p : ℕ × ℤ} (hp : ValidSTA n p.1 p.2) :
    staInv n (staIdx n p) = p := by
  rcases p with ⟨y, ε⟩; obtain ⟨_, _, hpar, hε, hy0, _⟩ := hp
  rcases hε with rfl | rfl
  · have hmod : (y - n % 2) % 2 = 0 := by omega
    simp only [staIdx, ↓reduceIte, staInv, hmod, Prod.mk.injEq, and_true]; omega
  · have hy_pos : 1 ≤ y := by
      rcases eq_or_ne y 0 with rfl | hy
      · exact absurd (hy0 rfl) (by decide)
      · omega
    have h1 : (-1 : ℤ) ≠ 1 := by decide
    have hmod : ¬ ((y - (1 - n % 2)) % 2 = 0) := by omega
    simp only [staIdx, h1, ↓reduceIte, staInv, hmod, Prod.mk.injEq, and_true]; omega

private lemma validSTA_bijOn_range {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (staIdx n) {p : ℕ × ℤ | ValidSTA n p.1 p.2} (Set.Iio n) := by
  have hf_maps : Set.MapsTo (staIdx n) {p : ℕ × ℤ | ValidSTA n p.1 p.2} (Set.Iio n) := by
    rintro ⟨y, ε⟩ ⟨_, hyx, hpar, hε, _, hy_eq⟩; simp only [Set.mem_Iio, staIdx]
    rcases Nat.even_or_odd' n with ⟨u, rfl | rfl⟩
    · have hpow : (-1 : ℤ) ^ (2 * u - 1) = -1 := by
        rw [show 2 * u - 1 = 2 * (u - 1) + 1 by omega, (odd_two_mul_add_one (u - 1)).neg_one_pow]
      rw [hpow] at hy_eq
      rcases hε with rfl | rfl <;> simp only [↓reduceIte, show (-1 : ℤ) = 1 ↔ False by decide] <;>
        omega
    · have hpow : (-1 : ℤ) ^ (2 * u + 1 - 1) = 1 := by simp [(even_two_mul u).neg_one_pow]
      rw [hpow] at hy_eq
      rcases hε with rfl | rfl <;> simp only [↓reduceIte, show (-1 : ℤ) = 1 ↔ False by decide] <;>
        omega
  refine Set.BijOn.mk hf_maps (fun p₁ hp₁ p₂ hp₂ h ↦ by
      rw [← staInv_staIdx hp₁, ← staInv_staIdx hp₂, h]) fun z hz ↦ ?_
  simp only [Set.mem_Iio] at hz
  refine ⟨staInv n z, ?_, by by_cases hz2 : z % 2 = 0 <;> simp [staIdx, staInv, hz2]⟩
  rcases Nat.even_or_odd' n with ⟨u, rfl | rfl⟩
  · have hpow : (-1 : ℤ) ^ (2 * u - 1) = -1 := by
      rw [show 2 * u - 1 = 2 * (u - 1) + 1 by omega, (odd_two_mul_add_one (u - 1)).neg_one_pow]
    by_cases hz2 : z % 2 = 0 <;> simp [staInv, hz2, ValidSTA, hpow] <;> omega
  · by_cases hz2 : z % 2 = 0 <;> simp [staInv, hz2, ValidSTA] <;> omega

private lemma preimage_rudinShapiroS_bijOn_range {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (fun k : ℕ ↦ staIdx n ((rudinShapiroT k).toNat, TauCeti.rudinShapiroSign k))
      {k : ℕ | rudinShapiroS k = (n : ℤ)} (Set.Iio n) := by
  refine (validSTA_bijOn_range hn).comp ⟨fun k hk ↦ validSTA_of_eq hk
    (Int.toNat_of_nonneg (rudinShapiroT_nonneg k)).symm rfl, fun k₁ hk₁ k₂ hk₂ heq ↦ ?_,
    fun ⟨y, ε⟩ hval ↦ ?_⟩
  · simp only [Prod.mk.injEq] at heq
    have ht₁ := Int.toNat_of_nonneg (rudinShapiroT_nonneg k₁)
    have ht₂ := Int.toNat_of_nonneg (rudinShapiroT_nonneg k₂)
    have htk : rudinShapiroT k₁ = rudinShapiroT k₂ := by rw [← ht₁, ← ht₂, heq.1]
    exact rudinShapiroSTA_injective (Prod.ext (hk₁.trans hk₂.symm) (Prod.ext htk heq.2))
  · obtain ⟨k, hsk, htk, hak⟩ := exists_of_validSTA _ n y ε rfl hval
    exact ⟨k, hsk, by simp [htk, hak]⟩

/-- For every $n \in \mathbb{N}$, the preimage $\{k \in \mathbb{N} \mid s(k) = n\}$ is finite. -/
theorem finite_rudinShapiroS_preimage (n : ℕ) :
    {k : ℕ | rudinShapiroS k = (n : ℤ)}.Finite := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine Set.Finite.subset Set.finite_empty fun k hk ↦ ?_
    have := one_le_rudinShapiroS k; simp only [Set.mem_ofPred_eq, Nat.cast_zero] at hk; omega
  · have hbij := preimage_rudinShapiroS_bijOn_range (n := n) (by omega)
    exact Set.Finite.of_finite_image ((Set.finite_Iio n).subset hbij.mapsTo.image_subset) hbij.injOn

/-- For every $n \in \mathbb{N}$, there are exactly $n$ values of $k \in \mathbb{N}$ such that
$s(k) = n$. -/
theorem ncard_rudinShapiroS_eq (n : ℕ) :
    {k : ℕ | rudinShapiroS k = (n : ℤ)}.ncard = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hemp : {k : ℕ | rudinShapiroS k = (0 : ℤ)} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := one_le_rudinShapiroS k; omega
    simp [hemp]
  · rw [(preimage_rudinShapiroS_bijOn_range (n := n) (by omega)).ncard_eq,
      show (Set.Iio n : Set ℕ) = ↑(Finset.range n) by ext x; simp,
      Set.ncard_coe_finset, Finset.card_range]

/-! ### Dyadic Block Identities and Exact Prefix Counts for `t(n)` -/

private lemma rudinShapiroT_four_pow_pred (m : ℕ) :
    rudinShapiroT (4 ^ m - 1) = (2 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    rw [show 4 ^ (m + 1) - 1 = 4 * (4 ^ m - 1) + 3 by omega, rudinShapiroT_four_mul_add_three, ih,
      pow_succ']

private lemma rudinShapiroT_two_mul_four_pow_pred (m : ℕ) :
    rudinShapiroT (2 * 4 ^ m - 1) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    rw [show 2 * 4 ^ (m + 1) - 1 = 4 * (2 * 4 ^ m - 1) + 3 by omega,
      rudinShapiroT_four_mul_add_three, ih, mul_zero]

private lemma rudinShapiroT_shift_add {N r : ℕ} (hN : 1 ≤ N) (hpar : N % 2 = 0) :
    rudinShapiroT (N + r) = rudinShapiroT (N - 1) +
      ∑ j ∈ Finset.Iic r, (-1 : ℤ) ^ j * TauCeti.rudinShapiroSign (N + j) := by
  rw [rudinShapiroT_eq_rudinShapiroAltSum_succ, rudinShapiroT_eq_rudinShapiroAltSum_succ,
    show N - 1 + 1 = N by omega, show N + r + 1 = N + (r + 1) by omega,
    TauCeti.rudinShapiroAltSum_def, TauCeti.rudinShapiroAltSum_def, Finset.sum_range_add,
    ← Nat.range_succ_eq_Iic]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨w, rfl⟩ : ∃ w, N = 2 * w := ⟨N / 2, by omega⟩
  rw [pow_add, (even_two_mul w).neg_one_pow, one_mul]

private lemma rudinShapiroT_two_pow_succ_add {K r : ℕ} (hr : r < 2 ^ K) :
    rudinShapiroT (2 ^ (K + 1) + r) = rudinShapiroT (2 ^ (K + 1) - 1) + rudinShapiroT r := by
  have hpos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
  rw [rudinShapiroT_shift_add (N := 2 ^ (K + 1)) (by rw [pow_succ']; omega)
    (by rw [pow_succ']; omega), rudinShapiroT_def r]
  refine congrArg (rudinShapiroT (2 ^ (K + 1) - 1) + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  simp only [Finset.mem_Iic] at hj; rw [TauCeti.rudinShapiroSign_two_pow_succ_add (by omega)]

private lemma rudinShapiroT_two_pow_succ_add_two_pow_add {K r : ℕ} (hK : 1 ≤ K) (hr : r < 2 ^ K) :
    rudinShapiroT (2 ^ (K + 1) + 2 ^ K + r) =
      rudinShapiroT (2 ^ (K + 1) + 2 ^ K - 1) + rudinShapiroT (2 ^ K - 1) -
        rudinShapiroT (2 ^ K + r) := by
  have hpos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
  have heven : 2 ^ K % 2 = 0 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hK; rw [pow_succ']; omega
  rw [rudinShapiroT_shift_add (N := 2 ^ (K + 1) + 2 ^ K) (by omega) (by rw [pow_succ']; omega),
    rudinShapiroT_shift_add (N := 2 ^ K) hpos heven]
  have hneg : ∑ j ∈ Finset.Iic r, (-1 : ℤ) ^ j * TauCeti.rudinShapiroSign (2 ^ (K + 1) + 2 ^ K + j)
      = -∑ j ∈ Finset.Iic r, (-1 : ℤ) ^ j * TauCeti.rudinShapiroSign (2 ^ K + j) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Iic] at hj
    rw [TauCeti.rudinShapiroSign_two_pow_succ_add_two_pow_add (by omega)]; ring
  rw [hneg]; ring

private def expectedHalfZ (m : ℕ) (k : ℤ) : ℤ :=
  if k = 0 then (2 : ℤ) ^ (m - 1) else if 1 ≤ k ∧ k < (2 : ℤ) ^ m then (2 : ℤ) ^ m - k else 0

private def expectedFullZ (m : ℕ) (k : ℤ) : ℤ :=
  if k = 0 then (2 : ℤ) ^ m - 1 else if k = (2 : ℤ) ^ m then 1
  else if 1 ≤ k ∧ k < (2 : ℤ) ^ m then 2 * ((2 : ℤ) ^ m - k) else 0

private lemma card_filter_Ico_add_shift {a len : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    #{n ∈ Finset.Ico a (a + len) | P n} = #{r ∈ Finset.range len | P (a + r)} := by
  refine Finset.card_bij (fun n _ ↦ n - a) ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
    exact ⟨by omega, by simpa [Nat.add_sub_cancel' hn.1.1] using hn.2⟩
  · intro n₁ hn₁ n₂ hn₂ _; simp only [Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂; omega
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨a + r, by simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩,
      hr.2⟩, by omega⟩

private lemma card_filter_range_split {a b : ℕ} (hab : a ≤ b) (P : ℕ → Prop) [DecidablePred P] :
    #{n ∈ Finset.range b | P n} = #{n ∈ Finset.range a | P n} + #{n ∈ Finset.Ico a b | P n} := by
  have hunion : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    simp only [Finset.mem_range, Finset.mem_Ico] at hx₁ hx₂; omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private lemma card_Ico_eq_of_add {a len : ℕ} {c k : ℤ}
    (h : ∀ r < len, rudinShapiroT (a + r) = c + rudinShapiroT r) :
    (#{n ∈ Finset.Ico a (a + len) | rudinShapiroT n = k} : ℤ) =
      (#{r ∈ Finset.range len | rudinShapiroT r = k - c} : ℤ) := by
  rw [card_filter_Ico_add_shift]; congr 2; ext r
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]; intro hr; rw [h r hr]; omega

private lemma card_Ico_add_range_eq_of_sub {a len : ℕ} {c k : ℤ}
    (h : ∀ r < len, rudinShapiroT (a + r) = c - rudinShapiroT (len + r)) :
    (#{n ∈ Finset.Ico a (a + len) | rudinShapiroT n = k} : ℤ) +
      (#{n ∈ Finset.range len | rudinShapiroT n = c - k} : ℤ) =
      (#{n ∈ Finset.range (len + len) | rudinShapiroT n = c - k} : ℤ) := by
  have hmatch : #{n ∈ Finset.Ico a (a + len) | rudinShapiroT n = k} =
      #{n ∈ Finset.Ico len (len + len) | rudinShapiroT n = c - k} := by
    rw [card_filter_Ico_add_shift, card_filter_Ico_add_shift]; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro hr; rw [h r hr]; omega
  have hsub := card_filter_range_split (a := len) (b := len + len) (by omega)
    (fun n ↦ rudinShapiroT n = c - k)
  exact_mod_cast (by omega : #{n ∈ Finset.Ico a (a + len) | rudinShapiroT n = k} +
    #{n ∈ Finset.range len | rudinShapiroT n = c - k} =
    #{n ∈ Finset.range (len + len) | rudinShapiroT n = c - k})

private lemma prefix_counts_rudinShapiroTZ :
    ∀ m : ℕ,
      (∀ k : ℤ, (#{n ∈ Finset.range (4 ^ m) | rudinShapiroT n = k} : ℤ) = expectedFullZ m k) ∧
        (1 ≤ m → ∀ k : ℤ,
          (#{n ∈ Finset.range (4 ^ m / 2) | rudinShapiroT n = k} : ℤ) = expectedHalfZ m k) := by
  intro m; induction m with
  | zero =>
    refine ⟨fun k ↦ ?_, by omega⟩
    rw [show Finset.range (4 ^ 0) = {0} by decide, Finset.filter_singleton, expectedFullZ,
      rudinShapiroT_zero, pow_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp
      · simp [hk0, hk1, show ¬ (1 ≤ k ∧ k < 1) by omega, Ne.symm hk1]
  | succ m ih =>
    have ih_full := ih.1
    have hhalf_step : ∀ k : ℤ,
        (#{n ∈ Finset.range (4 ^ (m + 1) / 2) | rudinShapiroT n = k} : ℤ) =
          expectedHalfZ (m + 1) k := by
      rcases eq_or_ne m 0 with rfl | hm0
      · intro k
        rw [show (4 ^ 1 / 2 : ℕ) = 2 by decide, card_filter_range_split (a := 1) (b := 2)
          (by decide), show Finset.range 1 = {0} by decide, show Finset.Ico 1 2 = {1} by decide,
          Finset.filter_singleton, Finset.filter_singleton, rudinShapiroT_zero, rudinShapiroT_one,
          Nat.cast_add, expectedHalfZ]; norm_num
        by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hk1 : k = 1
          · subst hk1; simp
          · simp [hk0, show ¬ (1 ≤ k ∧ k < 2) by omega, Ne.symm hk0, Ne.symm hk1]
      · have hm1 : 1 ≤ m := by omega
        have ih_half := ih.2 hm1; intro k
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hm1
        have hpos_u : 1 ≤ 4 ^ u := Nat.one_le_pow u 4 (by decide)
        have h2K : 2 ^ (2 * u + 1) = 2 * 4 ^ u := by
          rw [pow_succ', show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
        have h2K1 : 2 ^ (2 * u + 2) = 4 ^ (u + 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]; rfl
        have hhalf_m : 4 ^ (u + 1) / 2 = 2 * 4 ^ u := by rw [pow_succ']; omega
        have hhalf_succ : 4 ^ (u + 2) / 2 = 4 ^ (u + 1) + 2 * 4 ^ u + 2 * 4 ^ u := by
          rw [pow_succ', pow_succ']; omega
        have hsplit1 := card_filter_range_split (a := 4 ^ (u + 1))
          (b := 4 ^ (u + 1) + 2 * 4 ^ u) (by omega) (fun n ↦ rudinShapiroT n = k)
        have hsplit2 := card_filter_range_split (a := 4 ^ (u + 1) + 2 * 4 ^ u)
          (b := 4 ^ (u + 1) + 2 * 4 ^ u + 2 * 4 ^ u) (by omega) (fun n ↦ rudinShapiroT n = k)
        have hq1 : (#{n ∈ Finset.Ico (4 ^ (u + 1)) (4 ^ (u + 1) + 2 * 4 ^ u) |
            rudinShapiroT n = k} : ℤ) = expectedHalfZ (u + 1) (k - (2 : ℤ) ^ (u + 1)) := by
          rw [card_Ico_eq_of_add (c := (2 : ℤ) ^ (u + 1)), ← hhalf_m, ih_half]; intro r hr
          rw [← h2K1, rudinShapiroT_two_pow_succ_add (K := 2 * u + 1) (by omega), h2K1,
            rudinShapiroT_four_pow_pred]
        have hq2_aux :
            (#{n ∈ Finset.Ico (4 ^ (u + 1) + 2 * 4 ^ u) (4 ^ (u + 1) + 2 * 4 ^ u + 2 * 4 ^ u) |
              rudinShapiroT n = k} : ℤ) + expectedHalfZ (u + 1) ((2 : ℤ) ^ (u + 1) - k) =
              expectedFullZ (u + 1) ((2 : ℤ) ^ (u + 1) - k) := by
          have hsub := card_Ico_add_range_eq_of_sub (a := 4 ^ (u + 1) + 2 * 4 ^ u)
            (len := 2 * 4 ^ u) (c := (2 : ℤ) ^ (u + 1)) (k := k) fun r hr ↦ by
              have hprev : rudinShapiroT (2 ^ (2 * u + 2) + 2 ^ (2 * u + 1) - 1) =
                  (2 : ℤ) ^ (u + 1) := by
                rw [show 2 ^ (2 * u + 2) + 2 ^ (2 * u + 1) - 1 =
                  2 ^ (2 * u + 2) + (2 * 4 ^ u - 1) by omega,
                  rudinShapiroT_two_pow_succ_add (K := 2 * u + 1) (by omega), h2K1,
                  rudinShapiroT_four_pow_pred, rudinShapiroT_two_mul_four_pow_pred, add_zero]
              rw [← h2K1, ← h2K, rudinShapiroT_two_pow_succ_add_two_pow_add (K := 2 * u + 1)
                (by omega) (by omega), hprev, h2K, rudinShapiroT_two_mul_four_pow_pred, add_zero]
          have ih_half' : ∀ k' : ℤ,
              (#{n ∈ Finset.range (2 * 4 ^ u) | rudinShapiroT n = k'} : ℤ) =
                expectedHalfZ (u + 1) k' := by rwa [← hhalf_m]
          rwa [ih_half', show 2 * 4 ^ u + 2 * 4 ^ u = 4 ^ (u + 1) by
            rw [pow_succ']; ring, ih_full] at hsub
        rw [hhalf_succ, hsplit2, hsplit1, Nat.cast_add, Nat.cast_add, ih_full k, hq1]
        have h2pos : (1 : ℤ) ≤ (2 : ℤ) ^ u := one_le_pow₀ (by norm_num)
        have h2u1 : (2 : ℤ) ^ (u + 1) = 2 * (2 : ℤ) ^ u := pow_succ' 2 u
        have h2u2 : (2 : ℤ) ^ (u + 2) = 2 * (2 : ℤ) ^ (u + 1) := pow_succ' 2 (u + 1)
        dsimp only [expectedFullZ, expectedHalfZ] at hq2_aux ⊢
        simp only [Nat.add_sub_cancel] at hq2_aux ⊢; split_ifs at hq2_aux ⊢ <;> omega
    refine ⟨fun k ↦ ?_, fun _ ↦ hhalf_step⟩
    have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    have h2K : 2 ^ (2 * m) = 4 ^ m := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    have h2K1 : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ', h2K]
    have hhalf_eq : 4 ^ (m + 1) / 2 = 2 * 4 ^ m := by rw [pow_succ']; omega
    have hsplit1 := card_filter_range_split (a := 2 * 4 ^ m) (b := 2 * 4 ^ m + 4 ^ m) (by omega)
      (fun n ↦ rudinShapiroT n = k)
    have hsplit2 := card_filter_range_split (a := 2 * 4 ^ m + 4 ^ m)
      (b := 2 * 4 ^ m + 4 ^ m + 4 ^ m) (by omega) (fun n ↦ rudinShapiroT n = k)
    have hq2 : (#{n ∈ Finset.Ico (2 * 4 ^ m) (2 * 4 ^ m + 4 ^ m) | rudinShapiroT n = k} : ℤ) =
        expectedFullZ m k := by
      rw [card_Ico_eq_of_add (c := 0), sub_zero, ih_full]; intro r hr
      rw [← h2K1, rudinShapiroT_two_pow_succ_add (K := 2 * m) (by omega), h2K1,
        rudinShapiroT_two_mul_four_pow_pred]
    have hq3_aux :
        (#{n ∈ Finset.Ico (2 * 4 ^ m + 4 ^ m) (2 * 4 ^ m + 4 ^ m + 4 ^ m) |
          rudinShapiroT n = k} : ℤ) + expectedFullZ m ((2 : ℤ) ^ (m + 1) - k) =
          expectedHalfZ (m + 1) ((2 : ℤ) ^ (m + 1) - k) := by
      have hsub := card_Ico_add_range_eq_of_sub (a := 2 * 4 ^ m + 4 ^ m) (len := 4 ^ m)
        (c := (2 : ℤ) ^ (m + 1)) (k := k) fun r hr ↦ by
          rcases eq_or_ne m 0 with rfl | hm0
          · obtain rfl : r = 0 := by omega
            rw [show 2 * 4 ^ 0 + 4 ^ 0 + 0 = 4 * 0 + 3 by rfl, rudinShapiroT_four_mul_add_three]
            simp
          · have hprev : rudinShapiroT (2 ^ (2 * m + 1) + 2 ^ (2 * m) - 1) = (2 : ℤ) ^ m := by
              rw [show 2 ^ (2 * m + 1) + 2 ^ (2 * m) - 1 = 2 ^ (2 * m + 1) + (4 ^ m - 1) by omega,
                rudinShapiroT_two_pow_succ_add (K := 2 * m) (by omega), h2K1,
                rudinShapiroT_two_mul_four_pow_pred, zero_add, rudinShapiroT_four_pow_pred]
            rw [← h2K1, ← h2K, rudinShapiroT_two_pow_succ_add_two_pow_add (K := 2 * m) (by omega)
              (by omega), hprev, h2K, rudinShapiroT_four_pow_pred, pow_succ']; ring
      rwa [ih_full, show 4 ^ m + 4 ^ m = 4 ^ (m + 1) / 2 by omega, hhalf_step] at hsub
    have hhalf_k : (#{n ∈ Finset.range (2 * 4 ^ m) | rudinShapiroT n = k} : ℤ) =
        expectedHalfZ (m + 1) k := by rw [← hhalf_eq]; exact hhalf_step k
    rw [show 4 ^ (m + 1) = 2 * 4 ^ m + 4 ^ m + 4 ^ m by rw [pow_succ']; ring,
      hsplit2, hsplit1, Nat.cast_add, Nat.cast_add, hhalf_k, hq2]
    have h2pos : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by norm_num)
    have h2succ : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := pow_succ' 2 m
    dsimp only [expectedFullZ, expectedHalfZ] at hq3_aux ⊢
    simp only [Nat.add_sub_cancel] at hq3_aux ⊢; split_ifs at hq3_aux ⊢ <;> omega

/-- Counterexample at $m = 0$ when $m \ge 1$ is omitted: on $\{n \in \mathbb{N} \mid 2n < 4^0\} =
\{0\}$ (where $t(0) = 1$), the value $0$ appears $0$ times, which does not equal $2^{0 - 1} = 1/2$.
-/
theorem card_rudinShapiroT_eq_zero_half_four_pow_zero_counterexample :
    #{n ∈ Finset.range 1 | rudinShapiroT n = 0} = 0 ∧
      (#{n ∈ Finset.range 1 | rudinShapiroT n = 0} : ℚ) ≠ (2 : ℚ) ^ ((0 : ℤ) - 1) := by
  have h0 : #{n ∈ Finset.range 1 | rudinShapiroT n = 0} = 0 := by simp
  exact ⟨h0, by rw [h0]; norm_num⟩

/-- For $m \ge 1$, the value $0$ appears as $t(n)$ for $n \in [0, 4^m / 2)$ exactly $2^{m - 1}$
times. -/
theorem card_rudinShapiroT_eq_zero_lt_half_four_pow {m : ℕ} (hm : 1 ≤ m) :
    #{n ∈ Finset.range (4 ^ m / 2) | rudinShapiroT n = 0} = 2 ^ (m - 1) := by
  have h := (prefix_counts_rudinShapiroTZ m).2 hm 0
  simp only [expectedHalfZ, ↓reduceIte] at h; exact_mod_cast h

/-- For $1 \le k < 2^m$, the value $k$ appears as $t(n)$ for $n \in [0, 4^m / 2)$ exactly
$2^m - k$ times. -/
theorem card_rudinShapiroT_eq_lt_half_four_pow {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ m) :
    #{n ∈ Finset.range (4 ^ m / 2) | rudinShapiroT n = (k : ℤ)} = 2 ^ m - k := by
  have hm : 1 ≤ m := by
    rcases m with _ | m
    · simp at hk2; omega
    · omega
  have h := (prefix_counts_rudinShapiroTZ m).2 hm (k : ℤ)
  have hk0 : ¬ ((k : ℤ) = 0) := by omega
  have hkr : 1 ≤ (k : ℤ) ∧ (k : ℤ) < (2 : ℤ) ^ m := ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
  simp only [expectedHalfZ, hk0, hkr, ↓reduceIte] at h
  have hrhs : (2 : ℤ) ^ m - (k : ℤ) = ((2 ^ m - k : ℕ) : ℤ) := by
    rw [Nat.cast_sub hk2.le, Nat.cast_pow, Nat.cast_ofNat]
  exact_mod_cast h.trans hrhs

/-- For every $m \in \mathbb{N}$, the value $0$ appears as $t(n)$ for $n \in [0, 4^m)$ exactly
$2^m - 1$ times. -/
theorem card_rudinShapiroT_eq_zero_lt_four_pow (m : ℕ) :
    #{n ∈ Finset.range (4 ^ m) | rudinShapiroT n = 0} = 2 ^ m - 1 := by
  have h := (prefix_counts_rudinShapiroTZ m).1 0; simp only [expectedFullZ, ↓reduceIte] at h
  have hrhs : (2 : ℤ) ^ m - 1 = ((2 ^ m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow m 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact_mod_cast h.trans hrhs

/-- For every $m \in \mathbb{N}$, the value $2^m$ appears as $t(n)$ for $n \in [0, 4^m)$ exactly
once. -/
theorem card_rudinShapiroT_eq_two_pow_lt_four_pow (m : ℕ) :
    #{n ∈ Finset.range (4 ^ m) | rudinShapiroT n = (2 : ℤ) ^ m} = 1 := by
  have h := (prefix_counts_rudinShapiroTZ m).1 ((2 : ℤ) ^ m)
  have hnz : ¬ ((2 : ℤ) ^ m = 0) := by positivity
  simp only [expectedFullZ, hnz, ↓reduceIte] at h; exact_mod_cast h

/-- For every $m \in \mathbb{N}$ and $1 \le k < 2^m$, the value $k$ appears as $t(n)$ for
$n \in [0, 4^m)$ exactly $2(2^m - k)$ times. -/
theorem card_rudinShapiroT_eq_lt_four_pow {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ m) :
    #{n ∈ Finset.range (4 ^ m) | rudinShapiroT n = (k : ℤ)} = 2 * (2 ^ m - k) := by
  have h := (prefix_counts_rudinShapiroTZ m).1 (k : ℤ)
  have hk0 : ¬ ((k : ℤ) = 0) := by omega
  have hkne : ¬ ((k : ℤ) = (2 : ℤ) ^ m) := by exact_mod_cast hk2.ne
  have hkr : 1 ≤ (k : ℤ) ∧ (k : ℤ) < (2 : ℤ) ^ m := ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
  simp only [expectedFullZ, hk0, hkne, hkr, ↓reduceIte] at h
  have hrhs : 2 * ((2 : ℤ) ^ m - (k : ℤ)) = ((2 * (2 ^ m - k) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hk2.le, Nat.cast_pow, Nat.cast_ofNat]
  exact_mod_cast h.trans hrhs

/-- Every natural number $k \in \mathbb{N}$ appears infinitely often as a value of the alternating
Rudin–Shapiro sum $t(n)$. -/
theorem infinite_rudinShapiroT_preimage (k : ℕ) :
    {n : ℕ | rudinShapiroT n = (k : ℤ)}.Infinite := fun hfin ↦ by
  let M : ℕ := hfin.toFinset.card + k + 2
  have hpow : M < 2 ^ M := Nat.lt_two_pow_self
  have hle : #{n ∈ Finset.range (4 ^ M) | rudinShapiroT n = (k : ℤ)} ≤ hfin.toFinset.card :=
    Finset.card_le_card fun n hn ↦ by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn ⊢; exact hn.2
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, card_rudinShapiroT_eq_zero_lt_four_pow] at hle; omega
  · rw [card_rudinShapiroT_eq_lt_four_pow (by omega) (by omega)] at hle; omega

end Papers.arxiv_2302_00405
