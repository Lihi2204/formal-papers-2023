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

/-!
# Decidable Membership Checkers for Exceptional Index Sets

This module provides computable, kernel-reducible Boolean decision procedures for the exceptional
index sets `powTwoSet` (`P₂`), `setA` (`A`), `setB` (`B`), `setD` (`D`), and `setJ` (`J`) defined
in `Papers.arxiv-2301.11473.Defs`, together with verified correctness equivalences.

## Main declarations

* `Papers.«arxiv-2301.11473».isPow2B`, `isPow2B_eq_true_iff`
* `Papers.«arxiv-2301.11473».isInAB`, `isInAB_eq_true_iff`
* `Papers.«arxiv-2301.11473».isInBB`, `isInBB_eq_true_iff`
* `Papers.«arxiv-2301.11473».isInDB`, `isInDB_eq_true_iff`
* `Papers.«arxiv-2301.11473».isOddPow2Ge8B`, `isOddPow2Ge8B_eq_true_iff`
* `Papers.«arxiv-2301.11473».stripTwos`
* `Papers.«arxiv-2301.11473».isInJB`, `isInJB_eq_true_iff`

## Source correspondence

Supports finite case checks (`n ≤ 44` in Section 3, `n < 191` and `n < 47` in Section 4) for
`kraw4.tex` (`arXiv:2301.11473`).
-/

public section

namespace Papers.arxiv_2301_11473

/-- Structural-fuel helper for `isPow2B`. -/
@[expose] def isPow2BAux : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | _ + 1, 1 => true
  | f + 1, n + 2 =>
    let k := n + 2
    if k % 2 = 0 then isPow2BAux f (k / 2) else false

private lemma isPow2BAux_congr :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → isPow2BAux (f + 1) n = isPow2BAux (g + 1) n
  | 0, _, n, hf, _ => by
    have : n = 0 := by omega
    subst this; cases ‹_› <;> rfl
  | f + 1, 0, n, _, hg => by
    have : n = 0 := by omega
    subst this; rfl
  | f + 1, g + 1, n, hf, hg => by
    rcases n with _ | _ | n
    · rfl
    · rfl
    · conv_lhs => rw [isPow2BAux.eq_4]
      conv_rhs => rw [isPow2BAux.eq_4]
      split_ifs with hev
      · exact isPow2BAux_congr (by omega) (by omega)
      · rfl

/-- Computable test deciding whether `n` is a power of `2`. -/
@[expose] def isPow2B (n : ℕ) : Bool :=
  isPow2BAux (n + 1) n

private lemma isPow2B_step {n : ℕ} (hn : 2 ≤ n) :
    isPow2B n = if n % 2 = 0 then isPow2B (n / 2) else false := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + m = m + 2 by omega]
  have hcon : isPow2B (m + 2) = isPow2BAux (m + 3) (m + 2) :=
    isPow2BAux_congr le_rfl (by omega)
  rw [hcon]
  conv_lhs => rw [isPow2BAux.eq_4]
  split_ifs with hev
  · exact isPow2BAux_congr (by omega) le_rfl
  · rfl

/-- `isPow2B n = true ↔ n ∈ powTwoSet`. -/
theorem isPow2B_eq_true_iff {n : ℕ} : isPow2B n = true ↔ n ∈ powTwoSet := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp only [isPow2B, isPow2BAux, mem_powTwoSet_iff, Bool.false_eq_true, false_iff,
        not_exists]
      intro i hi
      have : 0 < 2 ^ i := Nat.two_pow_pos i
      omega
    · simp only [isPow2B, isPow2BAux, mem_powTwoSet_iff, true_iff]
      exact ⟨0, by decide⟩
    · set k := n + 2
      have hdiv_lt : k / 2 < k := Nat.div_lt_self (by omega) (by decide)
      rw [isPow2B_step (by omega)]
      by_cases hev : k % 2 = 0
      · have hmod : 2 * (k / 2) = k := by omega
        simp only [hev, ↓reduceIte, ih _ hdiv_lt, mem_powTwoSet_iff]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i + 1, by rw [← hmod, hi, pow_succ']⟩
        · rintro ⟨i, hi⟩
          rcases i with _ | i
          · omega
          · rw [pow_succ'] at hi
            exact ⟨i, by omega⟩
      · simp only [hev, ↓reduceIte, Bool.false_eq_true, false_iff, mem_powTwoSet_iff, not_exists]
        intro i hi
        rcases i with _ | i
        · omega
        · rw [pow_succ'] at hi
          omega

/-- Computable test for `n ∈ setA`. -/
@[expose] def isInAB (n : ℕ) : Bool :=
  decide (1 ≤ n) && isPow2B (n + 1)

/-- `isInAB n = true ↔ n ∈ setA`. -/
theorem isInAB_eq_true_iff {n : ℕ} : isInAB n = true ↔ n ∈ setA := by
  simp only [isInAB, Bool.and_eq_true, decide_eq_true_eq, isPow2B_eq_true_iff, mem_powTwoSet_iff,
    mem_setA_iff]
  constructor
  · rintro ⟨hn, k, hk⟩
    rcases k with _ | k
    · omega
    · exact ⟨k + 1, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    have hpow : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      simpa using this
    exact ⟨by omega, k, by omega⟩

/-- Computable test for `n ∈ setB`. -/
@[expose] def isInBB (n : ℕ) : Bool :=
  decide (5 ≤ n) && isPow2B (n - 1)

/-- `isInBB n = true ↔ n ∈ setB`. -/
theorem isInBB_eq_true_iff {n : ℕ} : isInBB n = true ↔ n ∈ setB := by
  simp only [isInBB, Bool.and_eq_true, decide_eq_true_eq, isPow2B_eq_true_iff, mem_powTwoSet_iff,
    mem_setB_iff]
  constructor
  · rintro ⟨hn, k, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k ≤ 1 := by omega
      have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
      omega
    exact ⟨k, hk2, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    have hpow : 4 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      simpa using this
    exact ⟨by omega, k, by omega⟩

/-- Computable test for `n ∈ setD`. -/
@[expose] def isInDB (n : ℕ) : Bool :=
  decide (9 ≤ n) && decide ((n + 3) % 12 = 0) && isPow2B ((n + 3) / 12)

/-- `isInDB n = true ↔ n ∈ setD`. -/
theorem isInDB_eq_true_iff {n : ℕ} : isInDB n = true ↔ n ∈ setD := by
  simp only [isInDB, Bool.and_eq_true, decide_eq_true_eq, isPow2B_eq_true_iff, mem_powTwoSet_iff,
    mem_setD_iff]
  constructor
  · rintro ⟨⟨hn, hmod⟩, k, hk⟩
    have hdiv : 12 * ((n + 3) / 12) = n + 3 := by omega
    rw [hk, mul_comm] at hdiv
    exact ⟨k, by omega⟩
  · rintro ⟨k, rfl⟩
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    refine ⟨⟨by omega, by omega⟩, k, by omega⟩

/-- Structural-fuel helper for `isOddPow2Ge8B`. -/
@[expose] def isOddPow2Ge8BAux : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, m =>
    if m < 8 then false
    else if m = 8 then true
    else if m % 4 = 0 then isOddPow2Ge8BAux f (m / 4) else false

private lemma isOddPow2Ge8BAux_congr :
    ∀ {f g m : ℕ}, m ≤ f → m ≤ g → isOddPow2Ge8BAux (f + 1) m = isOddPow2Ge8BAux (g + 1) m
  | 0, _, m, hf, _ => by
    have : m = 0 := by omega
    subst this; cases ‹_› <;> rfl
  | f + 1, 0, m, _, hg => by
    have : m = 0 := by omega
    subst this; rfl
  | f + 1, g + 1, m, hf, hg => by
    conv_lhs => rw [isOddPow2Ge8BAux.eq_2]
    conv_rhs => rw [isOddPow2Ge8BAux.eq_2]
    split_ifs with hlt hm8 hmod
    · rfl
    · rfl
    · exact isOddPow2Ge8BAux_congr (by omega) (by omega)
    · rfl

/-- Computable test deciding whether `m = 2 ^ (2 * i + 1)` for some `i ≥ 1`. -/
@[expose] def isOddPow2Ge8B (m : ℕ) : Bool :=
  isOddPow2Ge8BAux (m + 1) m

private lemma isOddPow2Ge8B_step (m : ℕ) :
    isOddPow2Ge8B m =
      if m < 8 then false
      else if m = 8 then true
      else if m % 4 = 0 then isOddPow2Ge8B (m / 4) else false := by
  have hcon : isOddPow2Ge8B m = isOddPow2Ge8BAux (m + 2) m :=
    isOddPow2Ge8BAux_congr le_rfl (by omega)
  rw [hcon]
  conv_lhs => rw [isOddPow2Ge8BAux.eq_2]
  split_ifs with hlt hm8 hmod
  · rfl
  · rfl
  · exact isOddPow2Ge8BAux_congr (by omega) le_rfl
  · rfl

/-- `isOddPow2Ge8B m = true ↔ ∃ i ≥ 1, m = 2 ^ (2 * i + 1)`. -/
theorem isOddPow2Ge8B_eq_true_iff {m : ℕ} :
    isOddPow2Ge8B m = true ↔ ∃ i : ℕ, 1 ≤ i ∧ m = 2 ^ (2 * i + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [isOddPow2Ge8B_step m]
    by_cases hlt : m < 8
    · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro i hi heqm
      have : 8 ≤ 2 ^ (2 * i + 1) := by
        have h3 : 2 ^ 3 ≤ 2 ^ (2 * i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using h3
      omega
    · simp only [hlt, ↓reduceIte]
      by_cases hm8 : m = 8
      · subst hm8
        simp only [↓reduceIte, true_iff]
        exact ⟨1, le_rfl, by decide⟩
      · simp only [hm8, ↓reduceIte]
        by_cases hmod : m % 4 = 0
        · have hdiv_lt : m / 4 < m := Nat.div_lt_self (by omega) (by decide)
          simp only [hmod, ↓reduceIte, ih _ hdiv_lt]
          constructor
          · rintro ⟨i, hi, hdiv⟩
            refine ⟨i + 1, by omega, ?_⟩
            have : 4 * (m / 4) = m := by omega
            rw [← this, hdiv]
            ring
          · rintro ⟨i, hi, rfl⟩
            rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
            · omega
            · contradiction
            · refine ⟨i - 1, by omega, ?_⟩
              have hexp : 2 ^ (2 * i + 1) = 4 * 2 ^ (2 * (i - 1) + 1) := by
                have hsplit : 2 * i + 1 = (2 * (i - 1) + 1) + 2 := by omega
                rw [hsplit, pow_add]
                ring
              rw [hexp, Nat.mul_div_right _ (by decide)]
        · simp only [hmod, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
          rintro i hi rfl
          have h4 : 4 ∣ 2 ^ (2 * i + 1) := by
            have hsplit : 2 * i + 1 = (2 * i - 1) + 2 := by omega
            rw [hsplit, pow_add]
            exact dvd_mul_left _ _
          omega

/-- Structural-fuel helper for `stripTwos`. -/
@[expose] def stripTwosAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n =>
    if n = 0 then 0
    else if n % 2 = 0 then stripTwosAux f (n / 2) else n

private lemma stripTwosAux_congr :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → stripTwosAux (f + 1) n = stripTwosAux (g + 1) n
  | 0, _, n, hf, _ => by
    have : n = 0 := by omega
    subst this; cases ‹_› <;> rfl
  | f + 1, 0, n, _, hg => by
    have : n = 0 := by omega
    subst this; rfl
  | f + 1, g + 1, n, hf, hg => by
    conv_lhs => rw [stripTwosAux.eq_2]
    conv_rhs => rw [stripTwosAux.eq_2]
    split_ifs with hn hev
    · rfl
    · exact stripTwosAux_congr (by omega) (by omega)
    · rfl

/-- Odd part of a positive natural number, obtained by dividing out all factors of `2`. -/
@[expose] def stripTwos (n : ℕ) : ℕ :=
  stripTwosAux (n + 1) n

private lemma stripTwos_step (n : ℕ) :
    stripTwos n =
      if n = 0 then 0 else if n % 2 = 0 then stripTwos (n / 2) else n := by
  have hcon : stripTwos n = stripTwosAux (n + 2) n := stripTwosAux_congr le_rfl (by omega)
  rw [hcon]
  conv_lhs => rw [stripTwosAux.eq_2]
  split_ifs with hn hev
  · rfl
  · exact stripTwosAux_congr (by omega) le_rfl
  · rfl

private lemma stripTwos_spec {n : ℕ} (hn : n ≠ 0) :
    (stripTwos n) % 2 = 1 ∧ ∃ j : ℕ, n = stripTwos n * 2 ^ j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [stripTwos_step n]
    simp only [hn, ↓reduceIte]
    by_cases hev : n % 2 = 0
    · have hdiv_pos : n / 2 ≠ 0 := by omega
      have hdiv_lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      obtain ⟨hodd, j, hj⟩ := ih (n / 2) hdiv_lt hdiv_pos
      simp only [hev, ↓reduceIte]
      refine ⟨hodd, j + 1, ?_⟩
      calc
        n = (n / 2) * 2 := by omega
        _ = (stripTwos (n / 2) * 2 ^ j) * 2 := by nth_rw 1 [hj]
        _ = stripTwos (n / 2) * 2 ^ (j + 1) := by rw [pow_succ, mul_assoc]
    · simp only [hev, ↓reduceIte]
      exact ⟨by omega, 0, by simp⟩

/-- Computable test for `n ∈ setJ`. -/
@[expose] def isInJB (n : ℕ) : Bool :=
  decide (9 ≤ n) && isOddPow2Ge8B (stripTwos n - 1)

/-- `isInJB n = true ↔ n ∈ setJ`. -/
theorem isInJB_eq_true_iff {n : ℕ} : isInJB n = true ↔ n ∈ setJ := by
  simp only [isInJB, Bool.and_eq_true, decide_eq_true_eq, isOddPow2Ge8B_eq_true_iff, mem_setJ_iff]
  constructor
  · rintro ⟨hn, i, hi, hstrip⟩
    obtain ⟨_, j, hj⟩ := stripTwos_spec (Nat.ne_of_gt (by omega : 0 < n))
    have hpow : 1 ≤ stripTwos n := by
      have : 8 ≤ 2 ^ (2 * i + 1) := by
        have h3 : 2 ^ 3 ≤ 2 ^ (2 * i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using h3
      omega
    refine ⟨i, j, hi, ?_⟩
    rw [hj, show stripTwos n = 2 ^ (2 * i + 1) + 1 by omega]
  · rintro ⟨i, j, hi, rfl⟩
    have hpow : 8 ≤ 2 ^ (2 * i + 1) := by
      have h3 : 2 ^ 3 ≤ 2 ^ (2 * i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h3
    have hpowj : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    have hn9 : 9 ≤ (2 ^ (2 * i + 1) + 1) * 2 ^ j := by nlinarith
    refine ⟨hn9, i, hi, ?_⟩
    have hst : ∀ m : ℕ, stripTwos ((2 ^ (2 * i + 1) + 1) * 2 ^ m) = 2 ^ (2 * i + 1) + 1 := by
      intro m
      induction m with
      | zero =>
        simp only [pow_zero, mul_one]
        have hne : 2 ^ (2 * i + 1) + 1 ≠ 0 := by omega
        have hodd : (2 ^ (2 * i + 1) + 1) % 2 ≠ 0 := by
          have h2 : 2 ∣ 2 ^ (2 * i + 1) := dvd_pow_self 2 (by omega)
          omega
        rw [stripTwos_step]
        simp only [hne, hodd, ↓reduceIte]
      | succ m ihm =>
        set x := (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1)
        have hxpos : 0 < x := by positivity
        have hev : x % 2 = 0 := by
          dsimp [x]
          rw [pow_succ 2 m, ← mul_assoc]
          exact Nat.mul_mod_left _ 2
        have hdiv : x / 2 = (2 ^ (2 * i + 1) + 1) * 2 ^ m := by
          dsimp [x]
          rw [pow_succ 2 m, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
        rw [stripTwos_step]
        simp only [hxpos.ne', hev, ↓reduceIte, hdiv]
        exact ihm
    rw [hst j]
    omega

end Papers.arxiv_2301_11473
