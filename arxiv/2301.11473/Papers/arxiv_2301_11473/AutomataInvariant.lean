module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Proof of a conjecture of
   Krawchuk and Rampersad", arXiv:2301.11473v1, https://arxiv.org/abs/2301.11473v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_11473.Defs

import Mathlib.Tactic

/-!
# Closed Automaton Invariant and Recurrence Identities

This module establishes step equations for `pRec`, `dRec`, `seEoRec`, `cRec`, `isPow4Mul6`, and
`isPow4Mul3` from `Papers.«arxiv-2301.11473».Defs`, verifies the closed 16-tuple invariant
`stateTupleAt n ∈ closedTupleList` for `n ≥ 4`, derives closed formulas for `seEoRec`, and proves
the three DFAO identities and bounds for `a₀`, `a₁`, `a₃` on `cRec`, plus `a₁_eq_zero_iff`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.11473».pRec_even`, `pRec_odd`, `pRec_le_succ`
* `Papers.«arxiv-2301.11473».dRec_even`, `dRec_odd`, `dRec_le_pRec_succ`
* `Papers.«arxiv-2301.11473».seEoRec_even`, `seEoRec_odd`, `seRec_eq`, `eoRec_eq`
* `Papers.«arxiv-2301.11473».cRec_even`, `cRec_odd`
* `Papers.«arxiv-2301.11473».isPow4Mul6_eq_true_iff`, `isPow4Mul3_eq_true_iff`,
  `isPow4Mul3_two_mul_add_one`
* `Papers.«arxiv-2301.11473».pRec_diff_two_mul`, `stateTupleAt_mem_closedTupleList`
* `Papers.«arxiv-2301.11473».dRec_sub_cRec_eq_a0`, `cRec_le_dRec_add_two`
* `Papers.«arxiv-2301.11473».cRec_eq0`, `cRec_eq1`, `cRec_eq3`
* `Papers.«arxiv-2301.11473».a₀_ge_two`, `a₀_le_six`, `a₁_nonneg`, `a₁_le_ten`,
  `a₃_ge_neg_one`, `a₃_le_three`, `a₁_eq_zero_iff`

## Source correspondence

Corresponds to the recurrence invariant and automaton identities for
`kraw4.tex` (`arXiv:2301.11473`):
* Lemma 2 (`kraw4.tex:195-215`): `cRec_eq0`, `cRec_eq1`, `cRec_eq3`, `a₀_ge_two`, `a₀_le_six`,
  `a₁_nonneg`, `a₁_le_ten`, `a₃_ge_neg_one`, `a₃_le_three`
* Lemma 6(iii) helper (`kraw4.tex:521-522`): `a₁_eq_zero_iff`
-/

public section

namespace Papers.arxiv_2301_11473

private lemma nat_add_one_one (n : ℕ) : n + 1 + 1 = n + 2 := rfl

private lemma nat_add_one_two (n : ℕ) : n + 1 + 2 = n + 3 := rfl

/-! ### Step equations for recursive definitions -/

private lemma pRecAux_congr :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → pRecAux (f + 1) n = pRecAux (g + 1) n
  | 0, g, n, hf, _ => by have : n = 0 := (by omega); subst this; cases g <;> rfl
  | _ + 1, 0, n, _, hg => by have : n = 0 := (by omega); subst this; rfl
  | f + 1, g + 1, n, hf, hg => by
    rcases n with _ | _ | _ | _ | n <;> first
      | rfl
      | (simp only [pRecAux]; split_ifs <;> simp only [
          pRecAux_congr (show (n + 4) / 2 ≤ f by omega) (show (n + 4) / 2 ≤ g by omega),
          pRecAux_congr (show (n + 4) / 2 + 1 ≤ f by omega) (show (n + 4) / 2 + 1 ≤ g by omega)])

private lemma pRec_step {n : ℕ} (hn : 4 ≤ n) :
    pRec n = if n % 2 = 0 then pRec (n / 2) + pRec (n / 2 + 1) else 2 * pRec (n / 2 + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [pRec, pRecAux]
  split_ifs
  · congr 1 <;> exact pRecAux_congr (by omega) le_rfl
  · congr 1; exact pRecAux_congr (by omega) le_rfl

/-- Even-step recurrence for `pRec`. -/
theorem pRec_even {m : ℕ} (hm : 2 ≤ m) : pRec (2 * m) = pRec m + pRec (m + 1) := by
  rw [pRec_step (by omega)]; simp [show (2 * m) % 2 = 0 by omega]

/-- Odd-step recurrence for `pRec`. -/
theorem pRec_odd {m : ℕ} (hm : 2 ≤ m) : pRec (2 * m + 1) = 2 * pRec (m + 1) := by
  rw [pRec_step (by omega)]; simp [show (2 * m + 1) / 2 = m by omega]

/-- Monotonicity of `pRec`. -/
theorem pRec_le_succ (n : ℕ) : pRec n ≤ pRec (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn | hn
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 2 ≤ m := by omega
        rw [pRec_even hm, pRec_odd hm]; have := ih m (by omega); omega
      · have hm : 2 ≤ m := by omega
        rw [pRec_odd hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pRec_even (by omega)]
        have := ih (m + 1) (by omega); omega

private lemma dRecAux_congr :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → dRecAux (f + 1) n = dRecAux (g + 1) n
  | 0, g, n, hf, _ => by have : n = 0 := (by omega); subst this; cases g <;> rfl
  | _ + 1, 0, n, _, hg => by have : n = 0 := (by omega); subst this; rfl
  | f + 1, g + 1, n, hf, hg => by
    rcases n with _ | _ | _ | _ | n <;> first
      | rfl
      | (simp only [dRecAux]; split_ifs <;> simp only [
          dRecAux_congr (show (n + 4) / 2 ≤ f by omega) (show (n + 4) / 2 ≤ g by omega),
          dRecAux_congr (show (n + 4) / 2 + 1 ≤ f by omega) (show (n + 4) / 2 + 1 ≤ g by omega)])

private lemma dRec_step {n : ℕ} (hn : 4 ≤ n) :
    dRec n =
      if n % 2 = 0 then 2 * dRec (n / 2)
      else pRec (n / 2 + 1) + pRec (n / 2 + 2) - dRec (n / 2) - dRec (n / 2 + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [dRec, dRecAux]
  split_ifs
  · congr 1; exact dRecAux_congr (by omega) le_rfl
  · rw [dRecAux_congr (f := k + 3) (g := (k + 4) / 2) (by omega) le_rfl,
      dRecAux_congr (f := k + 3) (g := (k + 4) / 2 + 1) (by omega) le_rfl]

/-- Even-step recurrence for `dRec`. -/
theorem dRec_even {m : ℕ} (hm : 2 ≤ m) : dRec (2 * m) = 2 * dRec m := by
  rw [dRec_step (by omega)]; simp [show (2 * m) % 2 = 0 by omega]

private lemma dRec_odd_raw {m : ℕ} (hm : 2 ≤ m) :
    dRec (2 * m + 1) = pRec (m + 1) + pRec (m + 2) - dRec m - dRec (m + 1) := by
  rw [dRec_step (by omega)]; simp [show (2 * m + 1) / 2 = m by omega]

/-- Upper bound `dRec n ≤ pRec (n + 1)` for all `n`. -/
theorem dRec_le_pRec_succ (n : ℕ) : dRec n ≤ pRec (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn | hn
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 2 ≤ m := by omega
        rw [dRec_even hm, pRec_odd hm]; have := ih m (by omega); omega
      · have hm : 2 ≤ m := by omega
        rw [dRec_odd_raw hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pRec_even (by omega),
          nat_add_one_one]
        omega

/-- Odd-step recurrence for `dRec`. -/
theorem dRec_odd {m : ℕ} (hm : 2 ≤ m) :
    dRec (2 * m + 1) = (pRec (m + 1) - dRec m) + (pRec (m + 2) - dRec (m + 1)) := by
  rw [dRec_odd_raw hm]
  have h1 := dRec_le_pRec_succ m
  have h2 := dRec_le_pRec_succ (m + 1)
  rw [nat_add_one_one] at h2; omega

private lemma seEoRecAux_congr :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → seEoRecAux (f + 1) n = seEoRecAux (g + 1) n
  | 0, g, n, hf, _ => by have : n = 0 := (by omega); subst this; cases g <;> rfl
  | _ + 1, 0, n, _, hg => by have : n = 0 := (by omega); subst this; rfl
  | f + 1, g + 1, n, hf, hg => by
    rcases n with _ | _ | _ | _ | n <;> first
      | rfl
      | (simp only [seEoRecAux]; split_ifs
         · rw [seEoRecAux_congr (show (n + 4) / 2 ≤ f by omega) (show (n + 4) / 2 ≤ g by omega)]
         · rfl)

private lemma seEoRec_step {n : ℕ} (hn : 4 ≤ n) :
    seEoRec n =
      if n % 2 = 0 then
        ((seEoRec (n / 2)).2 + dRec (n / 2), (seEoRec (n / 2)).1 + pRec (n / 2 + 1) - dRec (n / 2))
      else
        (2 * (pRec (n / 2 + 2) - dRec (n / 2 + 1)), 2 * dRec (n / 2 + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [seEoRec, seEoRecAux]
  split_ifs
  · rw [seEoRecAux_congr (f := k + 3) (g := (k + 4) / 2) (by omega) le_rfl]
  · rfl

/-- Even-step recurrence for `seEoRec`. -/
theorem seEoRec_even {m : ℕ} (hm : 2 ≤ m) :
    seEoRec (2 * m) = ((seEoRec m).2 + dRec m, (seEoRec m).1 + pRec (m + 1) - dRec m) := by
  rw [seEoRec_step (by omega)]; simp [show (2 * m) % 2 = 0 by omega]

/-- Odd-step recurrence for `seEoRec`. -/
theorem seEoRec_odd {m : ℕ} (hm : 2 ≤ m) :
    seEoRec (2 * m + 1) = (2 * (pRec (m + 2) - dRec (m + 1)), 2 * dRec (m + 1)) := by
  rw [seEoRec_step (by omega)]; simp [show (2 * m + 1) / 2 = m by omega]

private lemma cRecAux_congr :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → cRecAux (f + 1) n = cRecAux (g + 1) n
  | 0, g, n, hf, _ => by have : n = 0 := (by omega); subst this; cases g <;> rfl
  | _ + 1, 0, n, _, hg => by have : n = 0 := (by omega); subst this; rfl
  | f + 1, g + 1, n, hf, hg => by
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> first
      | rfl
      | (simp only [cRecAux]; split_ifs
         · rw [cRecAux_congr (show (n + 8) / 2 ≤ f by omega) (show (n + 8) / 2 ≤ g by omega)]
         · rfl)

private lemma cRec_step {n : ℕ} (hn : 8 ≤ n) :
    cRec n =
      if n % 2 = 0 then cRec (n / 2) + dRec (n / 2)
      else 2 * pRec (n / 2 + 1) - (seEoRec (n / 2)).2 - dRec (n / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  simp only [cRec, cRecAux]
  split_ifs
  · rw [cRecAux_congr (f := k + 7) (g := (k + 8) / 2) (by omega) le_rfl]
  · rfl

/-- Even-step recurrence for `cRec`. -/
theorem cRec_even {m : ℕ} (hm : 4 ≤ m) : cRec (2 * m) = cRec m + dRec m := by
  rw [cRec_step (by omega)]; simp [show (2 * m) % 2 = 0 by omega]

/-- Odd-step recurrence for `cRec`. -/
theorem cRec_odd {m : ℕ} (hm : 4 ≤ m) :
    cRec (2 * m + 1) = 2 * pRec (m + 1) - (seEoRec m).2 - dRec m := by
  rw [cRec_step (by omega)]; simp [show (2 * m + 1) / 2 = m by omega]

/-! ### Step equations and characterizations for `isPow4Mul6` and `isPow4Mul3` -/

private lemma isPow4Mul6Aux_congr :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → isPow4Mul6Aux (f + 1) n = isPow4Mul6Aux (g + 1) n
  | 0, g, n, hf, _ => by have : n = 0 := (by omega); subst this; cases g <;> rfl
  | _ + 1, 0, n, _, hg => by have : n = 0 := (by omega); subst this; rfl
  | f + 1, g + 1, n, hf, hg => by
    by_cases hn : n = 0
    · subst hn; rfl
    · conv_lhs => rw [isPow4Mul6Aux.eq_2]
      conv_rhs => rw [isPow4Mul6Aux.eq_2]
      simp only [hn, ↓reduceIte]
      split_ifs with h4
      · exact isPow4Mul6Aux_congr (by omega) (by omega)
      · rfl

private lemma isPow4Mul3Aux_congr :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → isPow4Mul3Aux (f + 1) n = isPow4Mul3Aux (g + 1) n
  | 0, g, n, hf, _ => by have : n = 0 := (by omega); subst this; cases g <;> rfl
  | _ + 1, 0, n, _, hg => by have : n = 0 := (by omega); subst this; rfl
  | f + 1, g + 1, n, hf, hg => by
    by_cases hn : n = 0
    · subst hn; rfl
    · conv_lhs => rw [isPow4Mul3Aux.eq_2]
      conv_rhs => rw [isPow4Mul3Aux.eq_2]
      simp only [hn, ↓reduceIte]
      split_ifs with h4
      · exact isPow4Mul3Aux_congr (by omega) (by omega)
      · rfl

/-- One-step unfolding equation for `isPow4Mul6`. -/
theorem isPow4Mul6_step (n : ℕ) :
    isPow4Mul6 n =
      if n = 0 then false else if n % 4 = 0 then isPow4Mul6 (n / 4) else n == 6 := by
  by_cases hn : n = 0
  · subst hn; decide
  · rw [isPow4Mul6, isPow4Mul6Aux.eq_2]
    simp only [hn, ↓reduceIte]
    split_ifs with h4
    · rw [show n = (n - 1) + 1 by omega]; exact isPow4Mul6Aux_congr (by omega) le_rfl
    · rfl

/-- One-step unfolding equation for `isPow4Mul3`. -/
theorem isPow4Mul3_step (n : ℕ) :
    isPow4Mul3 n =
      if n = 0 then false else if n % 4 = 0 then isPow4Mul3 (n / 4) else n == 3 := by
  by_cases hn : n = 0
  · subst hn; decide
  · rw [isPow4Mul3, isPow4Mul3Aux.eq_2]
    simp only [hn, ↓reduceIte]
    split_ifs with h4
    · rw [show n = (n - 1) + 1 by omega]; exact isPow4Mul3Aux_congr (by omega) le_rfl
    · rfl

/-- Odd indices never satisfy `isPow4Mul6`. -/
theorem isPow4Mul6_two_mul_add_one (n : ℕ) : isPow4Mul6 (2 * n + 1) = false := by
  rw [isPow4Mul6_step]
  simp [show (2 * n + 1) % 4 ≠ 0 by omega, beq_false_of_ne (show 2 * n + 1 ≠ 6 by omega)]

private lemma isPow4Mul3_two_mul_add_one_eq (n : ℕ) :
    isPow4Mul3 (2 * n + 1) = decide (n = 1) := by
  rw [isPow4Mul3_step]
  simp only [show 2 * n + 1 ≠ 0 by omega, ↓reduceIte, show (2 * n + 1) % 4 ≠ 0 by omega]
  by_cases hn : n = 1 <;> simp [hn]

/-- Odd indices `2 * n + 1` with `n ≥ 2` never satisfy `isPow4Mul3`. -/
theorem isPow4Mul3_two_mul_add_one {n : ℕ} (hn : 2 ≤ n) : isPow4Mul3 (2 * n + 1) = false := by
  rw [isPow4Mul3_two_mul_add_one_eq]; simp [show n ≠ 1 by omega]

/-- `isPow4Mul6 (2 * n) = isPow4Mul3 n` for all `n`. -/
theorem isPow4Mul6_two_mul (n : ℕ) : isPow4Mul6 (2 * n) = isPow4Mul3 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · decide
    · rw [isPow4Mul6_step, isPow4Mul3_step]
      simp only [show 2 * n ≠ 0 by omega, hn, ↓reduceIte]
      by_cases h4 : n % 4 = 0
      · simp only [h4, show (2 * n) % 4 = 0 by omega, ↓reduceIte,
          show (2 * n) / 4 = 2 * (n / 4) by omega]
        exact ih (n / 4) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      · by_cases h2 : n % 4 = 2
        · simp only [show (2 * n) % 4 = 0 by omega, h4, ↓reduceIte,
            show (2 * n) / 4 = 2 * (n / 4) + 1 by omega, isPow4Mul6_two_mul_add_one]
          exact (beq_false_of_ne (by omega)).symm
        · simp only [show (2 * n) % 4 ≠ 0 by omega, h4, ↓reduceIte]
          rcases eq_or_ne n 3 with rfl | hne
          · decide
          · simp [beq_false_of_ne hne, beq_false_of_ne (show 2 * n ≠ 6 by omega)]

/-- `isPow4Mul3 (2 * n) = isPow4Mul6 n` for all `n`. -/
theorem isPow4Mul3_two_mul (n : ℕ) : isPow4Mul3 (2 * n) = isPow4Mul6 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · decide
    · rw [isPow4Mul3_step, isPow4Mul6_step]
      simp only [show 2 * n ≠ 0 by omega, hn, ↓reduceIte]
      by_cases h4 : n % 4 = 0
      · simp only [h4, show (2 * n) % 4 = 0 by omega, ↓reduceIte,
          show (2 * n) / 4 = 2 * (n / 4) by omega]
        exact ih (n / 4) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      · by_cases h2 : n % 4 = 2
        · simp only [show (2 * n) % 4 = 0 by omega, h4, ↓reduceIte,
            show (2 * n) / 4 = 2 * (n / 4) + 1 by omega, isPow4Mul3_two_mul_add_one_eq]
          rcases eq_or_ne n 6 with rfl | hne
          · decide
          · simp [show n / 4 ≠ 1 by omega, beq_false_of_ne hne]
        · simp only [show (2 * n) % 4 ≠ 0 by omega, h4, ↓reduceIte]
          simp [beq_false_of_ne (show 2 * n ≠ 3 by omega), beq_false_of_ne (show n ≠ 6 by omega)]

/-- Characterization `isPow4Mul3 n = true ↔ ∃ k, n = 3 * 4 ^ k`. -/
theorem isPow4Mul3_eq_true_iff {n : ℕ} : isPow4Mul3 n = true ↔ ∃ k, n = 3 * 4 ^ k := by
  constructor
  · intro h
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [isPow4Mul3_step] at h
      by_cases hn : n = 0
      · simp [hn] at h
      · by_cases h4 : n % 4 = 0
        · simp only [hn, h4, ↓reduceIte] at h
          obtain ⟨k, hk⟩ := ih (n / 4) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) h
          exact ⟨k + 1, by rw [pow_succ]; omega⟩
        · simp only [hn, h4, ↓reduceIte, beq_iff_eq] at h; exact ⟨0, by simp [h]⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => decide
    | succ k ih =>
      rw [isPow4Mul3_step]
      have hne : 3 * 4 ^ (k + 1) ≠ 0 := by positivity
      simp [hne, show (3 * 4 ^ (k + 1)) % 4 = 0 by rw [pow_succ]; omega,
        show (3 * 4 ^ (k + 1)) / 4 = 3 * 4 ^ k by rw [pow_succ]; omega, ih]

/-- Characterization `isPow4Mul6 n = true ↔ ∃ k, n = 6 * 4 ^ k`. -/
theorem isPow4Mul6_eq_true_iff {n : ℕ} : isPow4Mul6 n = true ↔ ∃ k, n = 6 * 4 ^ k := by
  constructor
  · intro h
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [isPow4Mul6_two_mul, isPow4Mul3_eq_true_iff] at h
      obtain ⟨k, rfl⟩ := h; exact ⟨k, by ring⟩
    · rw [isPow4Mul6_two_mul_add_one] at h; simp at h
  · rintro ⟨k, rfl⟩
    rw [show 6 * 4 ^ k = 2 * (3 * 4 ^ k) by ring, isPow4Mul6_two_mul, isPow4Mul3_eq_true_iff]
    exact ⟨k, rfl⟩

/-! ### Closed formulas for `seEoRec` -/

private lemma seEoRec_eq_aux :
    ∀ n : ℕ, 4 ≤ n →
      (seEoRec n).1 = pRec (n + 2) - dRec (n + 1) + (if isPow4Mul3 n then 4 else 0) ∧
        (seEoRec n).2 = dRec (n + 1) + deltaRec n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases lt_or_ge n 8 with hn8 | hn8
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 4 ≤ m := by omega
        obtain ⟨ih1, ih2⟩ := ih m (by omega) hm
        have h1 := dRec_le_pRec_succ m
        have h2 := dRec_le_pRec_succ (m + 1)
        rw [nat_add_one_one] at h2
        rw [seEoRec_even (by omega)]
        constructor
        · dsimp only
          rw [ih2, show 2 * m + 2 = 2 * (m + 1) by omega, pRec_even (by omega),
            dRec_odd (by omega), isPow4Mul3_two_mul, nat_add_one_one]
          simp only [deltaRec]; omega
        · dsimp only
          rw [ih1, dRec_odd (by omega)]
          simp only [deltaRec, isPow4Mul6_two_mul]; omega
      · have hm : 4 ≤ m := by omega
        rw [seEoRec_odd (by omega)]
        constructor
        · dsimp only
          rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega,
            show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pRec_odd (by omega),
            dRec_even (by omega), isPow4Mul3_two_mul_add_one (by omega), nat_add_one_one]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        · dsimp only
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, dRec_even (by omega)]
          simp [deltaRec, isPow4Mul6_two_mul_add_one]

/-- Closed formula for the first component `se(n) = (seEoRec n).1` for `n ≥ 4`. -/
theorem seRec_eq {n : ℕ} (hn : 4 ≤ n) :
    (seEoRec n).1 = pRec (n + 2) - dRec (n + 1) + (if isPow4Mul3 n then 4 else 0) :=
  (seEoRec_eq_aux n hn).1

/-- Closed formula for the second component `eo(n) = (seEoRec n).2` for `n ≥ 4`. -/
theorem eoRec_eq {n : ℕ} (hn : 4 ≤ n) : (seEoRec n).2 = dRec (n + 1) + deltaRec n :=
  (seEoRec_eq_aux n hn).2

/-! ### Closed 16-tuple invariant -/

/-- Step identity for `pRec (2 * n + 1) - pRec (2 * n)` (`n ≥ 2`). -/
theorem pRec_diff_two_mul {n : ℕ} (hn : 2 ≤ n) :
    pRec (2 * n + 1) - pRec (2 * n) = pRec (n + 1) - pRec n := by
  rw [pRec_odd hn, pRec_even hn]; have := pRec_le_succ n; omega

/-- Step identity for `pRec (2 * n + 2) - pRec (2 * n + 1)` (`n ≥ 2`). -/
theorem pRec_diff_two_mul_add_one {n : ℕ} (hn : 2 ≤ n) :
    pRec (2 * n + 2) - pRec (2 * n + 1) = pRec (n + 2) - pRec (n + 1) := by
  rw [show 2 * n + 2 = 2 * (n + 1) by omega, pRec_even (by omega), pRec_odd hn, nat_add_one_one]
  have h := pRec_le_succ (n + 1); rw [nat_add_one_one] at h; omega

/-- Step identity for `pRec (2 * n + 3) - pRec (2 * n + 2)` (`n ≥ 2`). -/
theorem pRec_diff_two_mul_add_two {n : ℕ} (hn : 2 ≤ n) :
    pRec (2 * n + 3) - pRec (2 * n + 2) = pRec (n + 2) - pRec (n + 1) := by
  rw [show 2 * n + 3 = 2 * (n + 1) + 1 by omega, show 2 * n + 2 = 2 * (n + 1) by omega,
    pRec_odd (by omega), pRec_even (by omega), nat_add_one_one]
  have h := pRec_le_succ (n + 1); rw [nat_add_one_one] at h; omega

/-- Even-step transition for `stateTupleAt`. -/
theorem stateTupleAt_two_mul {n : ℕ} (hn : 2 ≤ n) :
    stateTupleAt (2 * n) = evenTupleStep (stateTupleAt n) := by
  simp only [stateTupleAt, evenTupleStep, st0_two_mul, st0_two_mul_add_one,
    pRec_diff_two_mul hn, pRec_diff_two_mul_add_one hn, isPow4Mul6_two_mul, isPow4Mul3_two_mul,
    isPow4Mul6_two_mul_add_one, isPow4Mul3_two_mul_add_one hn, st1_two_mul, st3_two_mul]
  rw [show 2 * n + 2 = 2 * (n + 1) by omega, st0_two_mul]

/-- Odd-step transition for `stateTupleAt`. -/
theorem stateTupleAt_two_mul_add_one {n : ℕ} (hn : 2 ≤ n) :
    stateTupleAt (2 * n + 1) = oddTupleStep (stateTupleAt n) := by
  simp only [stateTupleAt, oddTupleStep, st0_two_mul_add_one, pRec_diff_two_mul_add_one hn,
    pRec_diff_two_mul_add_two hn, isPow4Mul6_two_mul_add_one, isPow4Mul3_two_mul_add_one hn,
    st1_two_mul_add_one, st3_two_mul_add_one]
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega,
    st0_two_mul, st0_two_mul_add_one, isPow4Mul6_two_mul, isPow4Mul3_two_mul]

private lemma stateTupleAt_base_mem :
    ∀ i ∈ List.range 12, stateTupleAt (i + 4) ∈ closedTupleList := by
  decide

private lemma closedTupleList_all_closed :
    closedTupleList.all (fun t ↦
      closedTupleList.contains (evenTupleStep t) &&
        closedTupleList.contains (oddTupleStep t)) = true := by
  decide

private lemma closedTupleList_closed {t : StateTuple} (ht : t ∈ closedTupleList) :
    evenTupleStep t ∈ closedTupleList ∧ oddTupleStep t ∈ closedTupleList := by
  simpa [Bool.and_eq_true, List.contains_iff_mem] using
    List.all_eq_true.mp closedTupleList_all_closed t ht

/-- Membership invariant `stateTupleAt n ∈ closedTupleList` for all `n ≥ 4`. -/
theorem stateTupleAt_mem_closedTupleList {n : ℕ} (hn : 4 ≤ n) :
    stateTupleAt n ∈ closedTupleList := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 16 with hn16 | hn16
    · have hk : n - 4 ∈ List.range 12 := List.mem_range.mpr (by omega)
      simpa [show n - 4 + 4 = n by omega] using stateTupleAt_base_mem (n - 4) hk
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [stateTupleAt_two_mul (by omega)]
        exact (closedTupleList_closed (ih m (by omega) (by omega))).1
      · rw [stateTupleAt_two_mul_add_one (by omega)]
        exact (closedTupleList_closed (ih m (by omega) (by omega))).2

/-! ### Automaton equations and bounds on `cRec`, `a₀`, `a₁`, `a₃` -/

private def twoOut3 (s : Fin 16) : ℤ :=
  match s.1 with
  | 0 => -5 | 1 => -1 | 2 => 0 | 3 => 2 | 4 => -2 | 5 => 6 | 6 => 2 | 7 => 2
  | 8 => 0 | 9 => 2 | 10 => 0 | 11 => 4 | 12 => 2 | 13 => 4 | 14 => 0 | 15 => 4 | _ => 0

private lemma two_mul_out3 (s : Fin 16) : 2 * out3 s = (twoOut3 s : ℚ) := by
  fin_cases s <;> simp [out3, twoOut3] <;> norm_num

private lemma closedTupleList_out_prop :
    ∀ t ∈ closedTupleList,
      let (s0, s1, s2, _, d1, i60, i30, i61, _, s1a, s3a) := t
      out0 (step0 s0 false) = out0 s0 ∧
      out0 (step0 s0 true) = (d1 : ℤ) + (if i60 then 4 else 0) ∧
      out1 s1a = 2 * out0 s1 - (d1 : ℤ) - (if i30 then 4 else 0) + (if i60 then 4 else 0) ∧
      twoOut3 s3a = -2 * (d1 : ℤ) + out0 s0 + out0 s2 + 2 * (if i61 then 4 else 0) := by
  decide

private lemma pRec_diff_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ pRec (n + 1) - pRec n ∧ pRec (n + 1) - pRec n ≤ 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [pRec_diff_two_mul (by omega)]; exact ih m (by omega) (by omega)
      · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, pRec_diff_two_mul_add_one (by omega)]
        exact ih (m + 1) (by omega) (by omega)

private lemma dRec_bounds {n : ℕ} (hn : 2 ≤ n) : 4 ≤ dRec n ∧ dRec n ≤ pRec n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · obtain ⟨hlo, hhi⟩ := ih m (by omega) (by omega)
        have := pRec_le_succ m
        rw [dRec_even (by omega), pRec_even (by omega)]; omega
      · obtain ⟨hlo1, hhi1⟩ := ih m (by omega) (by omega)
        obtain ⟨hlo2, hhi2⟩ := ih (m + 1) (by omega) (by omega)
        obtain ⟨hdp1, _⟩ := pRec_diff_bounds (by omega : 2 ≤ m)
        obtain ⟨hdp2, hdp2_hi⟩ := pRec_diff_bounds (by omega : 2 ≤ m + 1)
        rw [nat_add_one_one] at hdp2 hdp2_hi
        rw [dRec_odd (by omega), pRec_odd (by omega)]; omega

private lemma dRec_add_two_le_pRec {n : ℕ} (hn : 3 ≤ n) : dRec n + 2 ≤ pRec n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 6 with hn6 | hn6
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have := ih m (by omega) (by omega)
        have := pRec_le_succ m
        rw [dRec_even (by omega), pRec_even (by omega)]; omega
      · obtain ⟨hlo1, _⟩ := dRec_bounds (by omega : 2 ≤ m)
        obtain ⟨hlo2, _⟩ := dRec_bounds (by omega : 2 ≤ m + 1)
        obtain ⟨_, hdp2_hi⟩ := pRec_diff_bounds (by omega : 2 ≤ m + 1)
        rw [nat_add_one_one] at hdp2_hi
        rw [dRec_odd (by omega), pRec_odd (by omega)]; omega

private lemma eoRec_add_dRec_le {m : ℕ} (hm : 4 ≤ m) :
    (seEoRec m).2 + dRec m ≤ 2 * pRec (m + 1) := by
  rw [eoRec_eq hm]
  have := dRec_add_two_le_pRec (by omega : 3 ≤ m)
  have := dRec_add_two_le_pRec (by omega : 3 ≤ m + 1)
  have := pRec_le_succ m
  have : deltaRec m ≤ 4 := by simp only [deltaRec]; split_ifs <;> omega
  omega

/-- Exact relation `(dRec n : ℤ) - (cRec n : ℤ) = a₀ n` for all `n ≥ 4`. -/
theorem dRec_sub_cRec_eq_a0 {n : ℕ} (hn : 4 ≤ n) : (dRec n : ℤ) - (cRec n : ℤ) = a₀ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 8 with hn8 | hn8
    · rw [a₀_eq_out0]; interval_cases n <;> decide
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 4 ≤ m := by omega
        have hprop := (closedTupleList_out_prop _ (stateTupleAt_mem_closedTupleList hm)).1
        rw [a₀_eq_out0, st0_two_mul, hprop, ← a₀_eq_out0, ← ih m (by omega) hm,
          dRec_even (by omega), cRec_even hm]
        push_cast; ring
      · have hm : 4 ≤ m := by omega
        have hprop := (closedTupleList_out_prop _ (stateTupleAt_mem_closedTupleList hm)).2.1
        have hle1 := dRec_le_pRec_succ m
        have hle2 := dRec_le_pRec_succ (m + 1)
        have hle3 := eoRec_add_dRec_le hm
        have hpmono := pRec_le_succ (m + 1)
        rw [nat_add_one_one] at hle2 hpmono
        rw [eoRec_eq hm] at hle3
        rw [a₀_eq_out0, st0_two_mul_add_one, hprop, dRec_odd (by omega), cRec_odd hm, eoRec_eq hm]
        simp only [deltaRec] at hle3 ⊢
        by_cases h6 : isPow4Mul6 m
        · simp only [h6, ↓reduceIte] at hle3 hprop ⊢; omega
        · simp only [h6, Bool.false_eq_true, ↓reduceIte, add_zero] at hle3 hprop ⊢; omega

/-- Bound `(cRec n : ℤ) ≤ dRec n + 2` for all `n`. -/
theorem cRec_le_dRec_add_two (n : ℕ) : (cRec n : ℤ) ≤ dRec n + 2 := by
  rcases lt_or_ge n 4 with hn | hn
  · interval_cases n <;> decide
  · have hsub := dRec_sub_cRec_eq_a0 hn
    have hlo : ∀ t ∈ closedTupleList, 2 ≤ out0 t.1 := by decide
    have ha := hlo _ (stateTupleAt_mem_closedTupleList hn)
    dsimp only [stateTupleAt] at ha; rw [← a₀_eq_out0] at ha; omega

/-- First recurrence identity `cRec (2 * i) = 2 * cRec i + a₀ i` on `cRec`. -/
theorem cRec_eq0 (i : ℕ) : (cRec (2 * i) : ℤ) = 2 * cRec i + a₀ i := by
  rcases lt_or_ge i 4 with hi | hi
  · rw [a₀_eq_out0]; interval_cases i <;> decide
  · have hsub := dRec_sub_cRec_eq_a0 hi; rw [cRec_even hi]; push_cast; omega

/-- Second recurrence identity `cRec (4 * i + 1) = 2 * cRec (i + 1) + cRec (2 * i + 1) + a₁ i`. -/
theorem cRec_eq1 (i : ℕ) :
    (cRec (4 * i + 1) : ℤ) = 2 * cRec (i + 1) + cRec (2 * i + 1) + a₁ i := by
  rcases lt_or_ge i 4 with hi | hi
  · rw [a₁_eq_out1]; interval_cases i <;> decide
  · have hm : 4 ≤ 2 * i := by omega
    have hle1 := eoRec_add_dRec_le hm
    have hle2 := dRec_le_pRec_succ i
    have hle3 := dRec_le_pRec_succ (i + 1)
    have hpm1 := pRec_le_succ (i + 1)
    have hsub1 := dRec_sub_cRec_eq_a0 (by omega : 4 ≤ i + 1)
    have hsub2 := dRec_sub_cRec_eq_a0 (by omega : 4 ≤ 2 * i + 1)
    obtain ⟨hprop2, hprop3, _⟩ :=
      (closedTupleList_out_prop _ (stateTupleAt_mem_closedTupleList hi)).2
    rw [nat_add_one_one] at hle3 hpm1
    rw [a₁_eq_out1]; rw [a₀_eq_out0] at hsub1 hsub2; rw [st0_two_mul_add_one] at hsub2
    rw [show 4 * i + 1 = 2 * (2 * i) + 1 by omega, cRec_odd hm, eoRec_eq hm,
      pRec_odd (by omega), dRec_even (by omega), dRec_odd (by omega)] at *
    simp only [deltaRec] at hle1 ⊢; rw [isPow4Mul6_two_mul] at hle1 ⊢
    by_cases h6 : isPow4Mul6 i <;> by_cases h3 : isPow4Mul3 i <;>
      simp [h6, h3] at hprop2 hprop3 hle1 ⊢ <;> omega

/-- Third recurrence identity on `cRec` over `ℚ`. -/
theorem cRec_eq3 (i : ℕ) :
    (cRec (4 * i + 3) : ℚ) =
      (1 / 2) * cRec (2 * i) + cRec (2 * i + 3) + (1 / 2) * cRec (2 * i + 4) + a₃ i := by
  rcases lt_or_ge i 4 with hi | hi
  · rw [a₃_eq_out3]
    have h2z : (2 : ℤ) * cRec (4 * i + 3) =
        cRec (2 * i) + 2 * cRec (2 * i + 3) + cRec (2 * i + 4) + twoOut3 (st3 i) := by
      interval_cases i <;> decide
    have h2q : (2 : ℚ) * (cRec (4 * i + 3) : ℚ) =
        (cRec (2 * i) : ℚ) + 2 * (cRec (2 * i + 3) : ℚ) + (cRec (2 * i + 4) : ℚ) +
          2 * out3 (st3 i) := by
      rw [two_mul_out3]; exact_mod_cast h2z
    linarith
  · have hm : 4 ≤ 2 * i + 1 := by omega
    have hle_eo := eoRec_add_dRec_le hm
    have hle_i := dRec_le_pRec_succ i
    have hle_i1 := dRec_le_pRec_succ (i + 1)
    have hle_i2 := dRec_le_pRec_succ (i + 2)
    have hpm1 := pRec_le_succ (i + 1)
    have hpm2 := pRec_le_succ (i + 2)
    have hc43 : (cRec (4 * i + 3) : ℤ) =
        (pRec (i + 1) : ℤ) + pRec (i + 2) + dRec i - dRec (i + 1) := by
      rw [show 4 * i + 3 = 2 * (2 * i + 1) + 1 by omega, cRec_odd hm, seEoRec_odd (by omega),
        show 2 * i + 1 + 1 = 2 * (i + 1) by omega, pRec_even (by omega), dRec_odd (by omega)]
      simp only [nat_add_one_one] at hle_i1 hpm1 ⊢; omega
    have hsub_2i := dRec_sub_cRec_eq_a0 (by omega : 4 ≤ 2 * i)
    have hsub_2i3 := dRec_sub_cRec_eq_a0 (by omega : 4 ≤ 2 * i + 3)
    have hsub_2i4 := dRec_sub_cRec_eq_a0 (by omega : 4 ≤ 2 * i + 4)
    have hp1_i := (closedTupleList_out_prop _ (stateTupleAt_mem_closedTupleList hi)).1
    have hp2_i1 :=
      (closedTupleList_out_prop _ (stateTupleAt_mem_closedTupleList (by omega : 4 ≤ i + 1))).2.1
    have hp1_i2 :=
      (closedTupleList_out_prop _ (stateTupleAt_mem_closedTupleList (by omega : 4 ≤ i + 2))).1
    have hp4_i := (closedTupleList_out_prop _ (stateTupleAt_mem_closedTupleList hi)).2.2.2
    rw [a₀_eq_out0] at hsub_2i hsub_2i3 hsub_2i4
    rw [st0_two_mul] at hsub_2i
    rw [show 2 * i + 3 = 2 * (i + 1) + 1 by omega, st0_two_mul_add_one] at hsub_2i3
    rw [show 2 * i + 4 = 2 * (i + 2) by omega, st0_two_mul] at hsub_2i4
    rw [dRec_even (by omega)] at hsub_2i; rw [dRec_odd (by omega)] at hsub_2i3
    rw [dRec_even (by omega)] at hsub_2i4
    rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega] at hsub_2i3
    rw [show 2 * (i + 2) = 2 * i + 4 by omega] at hsub_2i4
    simp only [nat_add_one_one, nat_add_one_two] at *
    have h2z : 2 * (cRec (4 * i + 3) : ℤ) =
        (cRec (2 * i) : ℤ) + 2 * cRec (2 * i + 3) + cRec (2 * i + 4) + twoOut3 (st3 i) := by
      by_cases h6 : isPow4Mul6 (i + 1) <;> simp [h6] at hp2_i1 hp4_i <;> omega
    have h2q : (2 : ℚ) * (cRec (4 * i + 3) : ℚ) =
        (cRec (2 * i) : ℚ) + 2 * (cRec (2 * i + 3) : ℚ) + (cRec (2 * i + 4) : ℚ) + 2 * a₃ i := by
      rw [a₃_eq_out3, two_mul_out3]; exact_mod_cast h2z
    linarith

private lemma st_inv {σ : Type} (f : ℕ → σ) (step : σ → Bool → σ) (P : σ → Prop) (k : ℕ)
    (hk : 1 ≤ k) (heven : ∀ n, f (2 * n) = step (f n) false)
    (hodd : ∀ n, f (2 * n + 1) = step (f n) true) (hbase : ∀ i, k ≤ i → i < 2 * k → P (f i))
    (hstep : ∀ s b, P s → P (step s b)) {i : ℕ} (hi : k ≤ i) : P (f i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge i (2 * k) with hik | hik
    · exact hbase i hi hik
    · rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
      · rw [heven]; exact hstep _ _ (ih m (by omega) (by omega))
      · rw [hodd]; exact hstep _ _ (ih m (by omega) (by omega))

private lemma st0_ge_three {i : ℕ} (hi : 3 ≤ i) : 3 ≤ (st0 i).1 :=
  st_inv st0 step0 (fun s ↦ 3 ≤ s.1) 3 (by decide) st0_two_mul st0_two_mul_add_one
    (fun i h1 h2 ↦ by interval_cases i <;> decide)
    (fun s b hs ↦ (by decide : ∀ s : Fin 8, ∀ b : Bool, 3 ≤ s.1 → 3 ≤ (step0 s b).1) s b hs) hi

/-- Lower bound `2 ≤ a₀ i` for `i ≥ 3`. -/
theorem a₀_ge_two {i : ℕ} (hi : 3 ≤ i) : 2 ≤ a₀ i := by
  rw [a₀_eq_out0]
  exact (by decide : ∀ s : Fin 8, 3 ≤ s.1 → 2 ≤ out0 s) _ (st0_ge_three hi)

/-- Upper bound `a₀ i ≤ 6` for `i ≥ 3`. -/
theorem a₀_le_six {i : ℕ} (hi : 3 ≤ i) : a₀ i ≤ 6 := by
  rw [a₀_eq_out0]
  exact (by decide : ∀ s : Fin 8, 3 ≤ s.1 → out0 s ≤ 6) _ (st0_ge_three hi)

private lemma st1_ge_two {i : ℕ} (hi : 2 ≤ i) : 2 ≤ (st1 i).1 :=
  st_inv st1 step1 (fun s ↦ 2 ≤ s.1) 2 (by decide) st1_two_mul st1_two_mul_add_one
    (fun i h1 h2 ↦ by interval_cases i <;> decide)
    (fun s b hs ↦ (by decide : ∀ s : Fin 10, ∀ b : Bool, 2 ≤ s.1 → 2 ≤ (step1 s b).1) s b hs) hi

/-- Lower bound `0 ≤ a₁ i` for `i ≥ 2`. -/
theorem a₁_nonneg {i : ℕ} (hi : 2 ≤ i) : 0 ≤ a₁ i := by
  rw [a₁_eq_out1]
  exact (by decide : ∀ s : Fin 10, 2 ≤ s.1 → 0 ≤ out1 s) _ (st1_ge_two hi)

/-- Upper bound `a₁ i ≤ 10` for `i ≥ 2`. -/
theorem a₁_le_ten {i : ℕ} (hi : 2 ≤ i) : a₁ i ≤ 10 := by
  rw [a₁_eq_out1]
  exact (by decide : ∀ s : Fin 10, 2 ≤ s.1 → out1 s ≤ 10) _ (st1_ge_two hi)

private lemma st3_ge_one {i : ℕ} (hi : 1 ≤ i) : 1 ≤ (st3 i).1 :=
  st_inv st3 step3 (fun s ↦ 1 ≤ s.1) 1 (by decide) st3_two_mul st3_two_mul_add_one
    (fun i h1 h2 ↦ by interval_cases i; decide)
    (fun s b hs ↦ (by decide : ∀ s : Fin 16, ∀ b : Bool, 1 ≤ s.1 → 1 ≤ (step3 s b).1) s b hs) hi

private lemma out3_bounds (s : Fin 16) (hs : 1 ≤ s.1) : -1 ≤ out3 s ∧ out3 s ≤ 3 := by
  fin_cases s <;> first | exact absurd hs (by decide) | (dsimp [out3]; norm_num)

/-- Lower bound `-1 ≤ a₃ i` for `i ≥ 1`. -/
theorem a₃_ge_neg_one {i : ℕ} (hi : 1 ≤ i) : -1 ≤ a₃ i := by
  rw [a₃_eq_out3]; exact (out3_bounds _ (st3_ge_one hi)).1

/-- Upper bound `a₃ i ≤ 3` for `i ≥ 1`. -/
theorem a₃_le_three {i : ℕ} (hi : 1 ≤ i) : a₃ i ≤ 3 := by
  rw [a₃_eq_out3]; exact (out3_bounds _ (st3_ge_one hi)).2

private lemma st1_eq_one_iff (n : ℕ) : st1 n = 1 ↔ n = 1 := by
  constructor
  · intro h
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n
      · exact absurd h (by decide)
      · rfl
    · have := st1_ge_two hn; omega
  · rintro rfl; decide

private lemma st1_eq_two_iff (m : ℕ) : st1 m = 2 ↔ ∃ k : ℕ, m = 3 * 2 ^ k - 1 := by
  constructor
  · intro hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hne
      · exact absurd hm (by decide)
      · have hstep : ∀ s : Fin 10, ∀ b : Bool,
            step1 s b = 2 ↔ (s = 1 ∧ b = false) ∨ (s = 2 ∧ b = true) := by decide
        rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
        · rw [st1_two_mul, hstep] at hm
          rcases hm with ⟨hq, _⟩ | ⟨_, hfalse⟩
          · rw [st1_eq_one_iff] at hq; subst hq; exact ⟨0, by decide⟩
          · cases hfalse
        · rw [st1_two_mul_add_one, hstep] at hm
          rcases hm with ⟨_, htrue⟩ | ⟨hq, _⟩
          · cases htrue
          · obtain ⟨k, hk⟩ := ih q (by omega) hq
            have := Nat.one_le_pow k 2 (by decide)
            exact ⟨k + 1, by rw [pow_succ]; omega⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => decide
    | succ k ih =>
      have := Nat.one_le_pow k 2 (by decide)
      rw [show 3 * 2 ^ (k + 1) - 1 = 2 * (3 * 2 ^ k - 1) + 1 by rw [pow_succ]; omega,
        st1_two_mul_add_one, ih]
      decide

/-- Exact characterization `a₁ m = 0 ↔ ∃ k, m = 3 * 2 ^ k - 1`. -/
theorem a₁_eq_zero_iff (m : ℕ) : a₁ m = 0 ↔ ∃ k : ℕ, m = 3 * 2 ^ k - 1 := by
  have hout : ∀ s : Fin 10, out1 s = 0 ↔ s = 2 := by decide
  rw [a₁_eq_out1, hout, st1_eq_two_iff]

end Papers.arxiv_2301_11473
