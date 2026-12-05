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
public import «Papers».arxiv_2301_11473.AutomataInvariant

import Mathlib.Tactic

/-!
# Closed Forms for `cRec` (Proposition 1 and Lemma 6 (iv)–(vii))

This module derives all closed-form identities on the computable 2-step recurrence `cRec` from
Proposition 1 and Lemma 6 (iv)–(vii) of Shallit's paper, using the DFAO recurrence identities
`cRec_eq0`, `cRec_eq1`, `cRec_eq3`, and `a₁_eq_zero_iff` from `AutomataInvariant` together with
a generic sink-state lemma for `stAux`. It also records counterexamples to Eq. `(2km7)` at
`k = 3` and `k = 4`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.11473».cRec_two_pow`, `cRec_two_pow_add_one`, `cRec_two_pow_add_three`,
  `cRec_two_pow_sub_one`, `cRec_two_pow_sub_three`, `cRec_two_pow_sub_five`,
  `cRec_two_pow_sub_seven`
* `Papers.«arxiv-2301.11473».cRec_two_pow_sub_seven_counterexample_three`,
  `cRec_two_pow_sub_seven_counterexample_four`
* `Papers.«arxiv-2301.11473».cRec_three_mul_two_pow`, `cRec_three_mul_two_pow_sub_one`,
  `cRec_twelve_mul_two_pow_sub_three`, `cRec_two_pow_add_five`
* `Papers.«arxiv-2301.11473».cRec_setJ`, `cRec_setJ_add_one`, `cRec_setJ_sub_one`,
  `cRec_two_setJ_add_three`, `cRec_four_setJ_add_three`, `cRec_two_setJ_sub_five`

## Source correspondence

Corresponds to Proposition 1 (`kraw4.tex:162-185`) and Lemma 6 (iv)–(vii) (`kraw4.tex:496-511`)
in `kraw4.tex` (`arXiv:2301.11473`).
-/

public section

namespace Papers.arxiv_2301_11473

/-! ### Sink-state and automaton evaluation lemmas for `a₀`, `a₁`, `a₃` -/

private lemma two_pow_split {a b : ℕ} (hab : a ≤ b) : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by
  rw [← pow_add, add_tsub_cancel_of_le hab]

private lemma two_pow_eq_two_mul {k : ℕ} (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  rw [two_pow_split hk]; norm_num

private lemma two_pow_eq_four_mul {k : ℕ} (hk : 2 ≤ k) : 2 ^ k = 4 * 2 ^ (k - 2) := by
  rw [two_pow_split hk]; norm_num

private lemma two_pow_eq_eight_mul {k : ℕ} (hk : 3 ≤ k) : 2 ^ k = 8 * 2 ^ (k - 3) := by
  rw [two_pow_split hk]; norm_num

private lemma neg_one_pow_add_shift {k m : ℕ} (hm : m ≤ k) :
    (-1 : ℚ) ^ k = (-1 : ℚ) ^ (k - m) * (-1 : ℚ) ^ m := by
  conv_lhs => rw [show k = (k - m) + m by omega, pow_add]

private lemma two_pow_rat_split {a b : ℕ} (hab : a ≤ b) :
    (2 : ℚ) ^ b = (2 : ℚ) ^ a * (2 : ℚ) ^ (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by omega, pow_add]

private lemma stAux_congr {σ : Type*} (init : σ) (step : σ → Bool → σ) :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → stAux init step (f + 1) n = stAux init step (g + 1) n
  | 0, _, n, hf, _ => by
    have : n = 0 := by omega
    subst this; cases ‹_› <;> rfl
  | _ + 1, 0, n, _, hg => by
    have : n = 0 := by omega
    subst this; rfl
  | f + 1, g + 1, n, hf, hg => by
    by_cases hn : n = 0
    · subst hn; rfl
    · simp only [stAux, hn, ↓reduceIte]
      exact congrArg (fun x ↦ step x (n % 2 == 1))
        (stAux_congr init step (by omega) (by omega))

private lemma stAux_step {σ : Type*} (init : σ) (step : σ → Bool → σ) {n : ℕ} (hn : n ≠ 0) :
    stAux init step (n + 1) n =
      step (stAux init step (n / 2 + 1) (n / 2)) (n % 2 == 1) := by
  rw [stAux_congr init step (f := n) (g := n + 1) (n := n) le_rfl (by omega)]
  simp only [stAux, hn, ↓reduceIte]
  exact congrArg (fun x ↦ step x (n % 2 == 1)) (stAux_congr init step (by omega) le_rfl)

private lemma stAux_sink {σ : Type*} (init : σ) (step : σ → Bool → σ) (s₀ : σ)
    (hf : step s₀ false = s₀) (ht : step s₀ true = s₀) {q : ℕ} (hq0 : q ≠ 0)
    (hq : stAux init step (q + 1) q = s₀) :
    ∀ (m r : ℕ), r < 2 ^ m → stAux init step (q * 2 ^ m + r + 1) (q * 2 ^ m + r) = s₀
  | 0, r, hr => by
    have : r = 0 := by simp at hr; omega
    subst this; simpa using hq
  | m + 1, r, hr => by
    have hmul : q * 2 ^ (m + 1) = 2 * (q * 2 ^ m) := by rw [pow_succ]; ring
    have hne : q * 2 ^ (m + 1) + r ≠ 0 := by
      have : 1 ≤ q * 2 ^ (m + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hq0) (by positivity)
      omega
    have hdiv : (q * 2 ^ (m + 1) + r) / 2 = q * 2 ^ m + r / 2 := by
      rw [hmul]; omega
    have hr' : r / 2 < 2 ^ m := by rw [pow_succ'] at hr; omega
    rw [stAux_step init step hne, hdiv, stAux_sink init step s₀ hf ht hq0 hq m (r / 2) hr']
    cases ((q * 2 ^ (m + 1) + r) % 2 == 1) <;> assumption

private lemma stAux_range {σ : Type*} (init : σ) (step : σ → Bool → σ) (s₀ : σ)
    (hf : step s₀ false = s₀) (ht : step s₀ true = s₀) {q m n : ℕ} (hq0 : q ≠ 0)
    (hq : stAux init step (q + 1) q = s₀) (hlo : q * 2 ^ m ≤ n) (hhi : n < (q + 1) * 2 ^ m) :
    stAux init step (n + 1) n = s₀ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlo
  have hq1 : (q + 1) * 2 ^ m = q * 2 ^ m + 2 ^ m := by ring
  exact stAux_sink init step s₀ hf ht hq0 hq m r (by omega)

private lemma a₀_eq_four_of_range {m n : ℕ} (hlo : 4 * 2 ^ m ≤ n) (hhi : n < 6 * 2 ^ m) :
    a₀ n = 4 := by
  rw [a₀_eq_out0]
  have hs : st0 n = 4 := by
    by_cases hn : n < 5 * 2 ^ m
    · exact stAux_range 0 step0 4 (by decide) (by decide) (by decide) (by decide) hlo hn
    · exact stAux_range 0 step0 4 (by decide) (by decide) (by decide) (by decide)
        (by omega) hhi
  rw [hs]; decide

private lemma a₀_eq_two_of_range {m n : ℕ} (hlo : 7 * 2 ^ m ≤ n) (hhi : n < 8 * 2 ^ m) :
    a₀ n = 2 := by
  rw [a₀_eq_out0]
  have hs : st0 n = 6 :=
    stAux_range 0 step0 6 (by decide) (by decide) (by decide) (by decide) hlo hhi
  rw [hs]; decide

private lemma a₁_eq_four_of_range {m n : ℕ} (hlo : 4 * 2 ^ m ≤ n) (hhi : n < 5 * 2 ^ m) :
    a₁ n = 4 := by
  rw [a₁_eq_out1]
  have hs : st1 n = 4 :=
    stAux_range 0 step1 4 (by decide) (by decide) (by decide) (by decide) hlo hhi
  rw [hs]; decide

private lemma a₃_eq_zero_of_range {m n : ℕ} (hlo : 8 * 2 ^ m ≤ n) (hhi : n < 10 * 2 ^ m) :
    a₃ n = 0 := by
  rw [a₃_eq_out3]
  have hs : st3 n = 8 := by
    by_cases hn : n < 9 * 2 ^ m
    · exact stAux_range 0 step3 8 (by decide) (by decide) (by decide) (by decide) hlo hn
    · exact stAux_range 0 step3 8 (by decide) (by decide) (by decide) (by decide)
        (by omega) hhi
  rw [hs]; decide

private lemma a₀_two_pow {k : ℕ} (hk : 2 ≤ k) : a₀ (2 ^ k) = 4 := by
  rw [two_pow_eq_four_mul hk]
  have h := Nat.two_pow_pos (k - 2)
  exact a₀_eq_four_of_range (m := k - 2) (by omega) (by omega)

private lemma a₀_two_pow_add_one {k : ℕ} (hk : 2 ≤ k) : a₀ (2 ^ k + 1) = 4 := by
  rw [two_pow_eq_four_mul hk]
  have h := Nat.two_pow_pos (k - 2)
  exact a₀_eq_four_of_range (m := k - 2) (by omega) (by omega)

private lemma a₀_two_pow_add_two {k : ℕ} (hk : 3 ≤ k) : a₀ (2 ^ k + 2) = 4 := by
  rw [two_pow_eq_four_mul (by omega : 2 ≤ k)]
  have h : 2 ≤ 2 ^ (k - 2) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k - 2)
  exact a₀_eq_four_of_range (m := k - 2) (by omega) (by omega)

private lemma a₀_two_pow_add_three {k : ℕ} (hk : 3 ≤ k) : a₀ (2 ^ k + 3) = 4 := by
  rw [two_pow_eq_four_mul (by omega : 2 ≤ k)]
  have h : 2 ≤ 2 ^ (k - 2) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k - 2)
  exact a₀_eq_four_of_range (m := k - 2) (by omega) (by omega)

private lemma a₀_two_pow_sub_one {k : ℕ} (hk : 2 ≤ k) : a₀ (2 ^ k - 1) = 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [a₀_eq_out0]; decide
  · rw [two_pow_eq_eight_mul hk3]
    have h := Nat.two_pow_pos (k - 3)
    exact a₀_eq_two_of_range (m := k - 3) (by omega) (by omega)

private lemma a₀_two_pow_sub_two {k : ℕ} (hk : 4 ≤ k) : a₀ (2 ^ k - 2) = 2 := by
  rw [two_pow_eq_eight_mul (by omega : 3 ≤ k)]
  have h : 2 ≤ 2 ^ (k - 3) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k - 3)
  exact a₀_eq_two_of_range (m := k - 3) (by omega) (by omega)

private lemma st0_three_mul_two_pow :
    ∀ k : ℕ, (st0 (3 * 2 ^ k) = 3 ∨ st0 (3 * 2 ^ k) = 5) ∧
      (k % 2 = 0 → st0 (3 * 2 ^ k) = 3) ∧ (k % 2 = 1 → st0 (3 * 2 ^ k) = 5)
  | 0 => by decide
  | k + 1 => by
    obtain ⟨_, he, ho⟩ := st0_three_mul_two_pow k
    have hm : 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_succ]; ring
    rw [hm, st0_two_mul]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have h1 := he hk0
      refine ⟨Or.inr (by rw [h1]; decide), fun h ↦ by omega, fun _ ↦ by rw [h1]; decide⟩
    · have h1 := ho hk1
      refine ⟨Or.inl (by rw [h1]; decide), fun _ ↦ by rw [h1]; decide, fun h ↦ by omega⟩

private lemma a₀_three_mul_two_pow (k : ℕ) : a₀ (3 * 2 ^ k) = 2 := by
  rw [a₀_eq_out0]
  rcases (st0_three_mul_two_pow k).1 with h | h <;> rw [h] <;> decide

private lemma a₀_three_mul_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) : a₀ (3 * 2 ^ k - 1) = 4 := by
  rw [two_pow_eq_two_mul hk]
  have h := Nat.two_pow_pos (k - 1)
  exact a₀_eq_four_of_range (m := k - 1) (by omega) (by omega)

private lemma a₁_two_pow {k : ℕ} (hk : 2 ≤ k) : a₁ (2 ^ k) = 4 := by
  rw [two_pow_eq_four_mul hk]
  have h := Nat.two_pow_pos (k - 2)
  exact a₁_eq_four_of_range (m := k - 2) (by omega) (by omega)

private lemma a₁_two_pow_add_one {k : ℕ} (hk : 3 ≤ k) : a₁ (2 ^ k + 1) = 4 := by
  rw [two_pow_eq_four_mul (by omega : 2 ≤ k)]
  have h : 2 ≤ 2 ^ (k - 2) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k - 2)
  exact a₁_eq_four_of_range (m := k - 2) (by omega) (by omega)

private lemma st1_two_pow_sub_one : ∀ {k : ℕ}, 3 ≤ k → st1 (2 ^ k - 1) = 6
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, _ => by decide
  | k + 4, _ => by
    have ih := st1_two_pow_sub_one (k := k + 3) (by omega)
    have hpow := Nat.two_pow_pos (k + 3)
    rw [show 2 ^ (k + 4) - 1 = 2 * (2 ^ (k + 3) - 1) + 1 by rw [pow_succ']; omega,
      st1_two_mul_add_one, ih]
    decide

private lemma a₁_two_pow_sub_one {k : ℕ} (hk : 3 ≤ k) : a₁ (2 ^ k - 1) = 6 := by
  rw [a₁_eq_out1, st1_two_pow_sub_one hk]; decide

private lemma a₁_two_pow_sub_two {k : ℕ} (hk : 4 ≤ k) : a₁ (2 ^ k - 2) = 2 := by
  rw [a₁_eq_out1, two_pow_eq_two_mul (by omega : 1 ≤ k)]
  have hpow := Nat.two_pow_pos (k - 1)
  rw [show 2 * 2 ^ (k - 1) - 2 = 2 * (2 ^ (k - 1) - 1) by omega, st1_two_mul,
    st1_two_pow_sub_one (by omega)]
  decide

private lemma a₁_three_mul_two_pow {k : ℕ} (hk : 1 ≤ k) : a₁ (3 * 2 ^ k) = 6 := by
  rw [a₁_eq_out1]
  have hst : ∀ m : ℕ, 1 ≤ m → st1 (3 * 2 ^ m) = 5 ∨ st1 (3 * 2 ^ m) = 7 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h1 | h1
      · obtain rfl : m = 0 := by omega
        decide
      · rw [show 3 * 2 ^ (m + 1) = 2 * (3 * 2 ^ m) by rw [pow_succ]; ring, st1_two_mul]
        rcases ih (by omega) with h | h <;> rw [h] <;> decide
  rcases hst k hk with h | h <;> rw [h] <;> decide

private lemma a₃_two_pow {k : ℕ} (hk : 3 ≤ k) : a₃ (2 ^ k) = 0 := by
  rw [two_pow_eq_eight_mul hk]
  have h := Nat.two_pow_pos (k - 3)
  exact a₃_eq_zero_of_range (m := k - 3) (by omega) (by omega)

private lemma st3_two_pow_sub_one : ∀ {k : ℕ}, 3 ≤ k → st3 (2 ^ k - 1) = 7
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, _ => by decide
  | k + 4, _ => by
    have ih := st3_two_pow_sub_one (k := k + 3) (by omega)
    have hpow := Nat.two_pow_pos (k + 3)
    rw [show 2 ^ (k + 4) - 1 = 2 * (2 ^ (k + 3) - 1) + 1 by rw [pow_succ']; omega,
      st3_two_mul_add_one, ih]
    decide

private lemma a₃_two_pow_sub_one {k : ℕ} (hk : 2 ≤ k) : a₃ (2 ^ k - 1) = 1 := by
  rw [a₃_eq_out3]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · decide
  · rw [st3_two_pow_sub_one hk3]; decide

private lemma a₃_two_pow_sub_two {k : ℕ} (hk : 3 ≤ k) : a₃ (2 ^ k - 2) = 1 := by
  rw [a₃_eq_out3]
  rcases eq_or_lt_of_le hk with rfl | hk4
  · decide
  · rw [two_pow_split (by omega : 1 ≤ k), pow_one]
    have hpow := Nat.two_pow_pos (k - 1)
    rw [show 2 * 2 ^ (k - 1) - 2 = 2 * (2 ^ (k - 1) - 1) by omega, st3_two_mul,
      st3_two_pow_sub_one (by omega)]
    decide

private lemma setJ_pow_rel (i j : ℕ) (hi : 1 ≤ i) :
    2 ^ (2 * i + 1) * 2 ^ j = 4 * 2 ^ (2 * i + j - 1) ∧
      2 ^ (2 * i + j) = 2 * 2 ^ (2 * i + j - 1) := by
  refine ⟨?_, ?_⟩
  · rw [← pow_add, two_pow_split (show 2 ≤ 2 * i + 1 + j by omega),
      show 2 * i + 1 + j - 2 = 2 * i + j - 1 by omega]
    norm_num
  · rw [two_pow_split (show 1 ≤ 2 * i + j by omega), pow_one]

private lemma a₀_setJ_add {i j c : ℕ} (hi : 1 ≤ i) (hc : 2 ^ j + c < 2 ^ (2 * i + j)) :
    a₀ ((2 ^ (2 * i + 1) + 1) * 2 ^ j + c) = 4 := by
  obtain ⟨h1, h2⟩ := setJ_pow_rel i j hi
  refine a₀_eq_four_of_range (m := 2 * i + j - 1) ?_ ?_
  · rw [add_mul, one_mul, h1, add_assoc]; exact Nat.le_add_right _ _
  · rw [add_mul, one_mul, h1, show 6 * 2 ^ (2 * i + j - 1) = 4 * 2 ^ (2 * i + j - 1) +
      2 ^ (2 * i + j) by rw [h2]; ring, add_assoc]
    exact Nat.add_lt_add_left hc _

private lemma a₀_setJ {i j : ℕ} (hi : 1 ≤ i) :
    a₀ ((2 ^ (2 * i + 1) + 1) * 2 ^ j) = 4 := by
  have hlt : 2 ^ j + 0 < 2 ^ (2 * i + j) := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : j < 2 * i + j)
  simpa using a₀_setJ_add (i := i) (j := j) (c := 0) hi hlt

private lemma a₀_setJ_sub {i j c : ℕ} (hi : 1 ≤ i) (hc : c ≤ 2 ^ j) :
    a₀ ((2 ^ (2 * i + 1) + 1) * 2 ^ j - c) = 4 := by
  obtain ⟨h1, h2⟩ := setJ_pow_rel i j hi
  refine a₀_eq_four_of_range (m := 2 * i + j - 1) ?_ ?_
  · rw [add_mul, one_mul, h1]; omega
  · rw [add_mul, one_mul, h1, show 6 * 2 ^ (2 * i + j - 1) = 4 * 2 ^ (2 * i + j - 1) +
      2 ^ (2 * i + j) by rw [h2]; ring]
    have hlt : 2 ^ j < 2 ^ (2 * i + j) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

private lemma a₁_setJ {i j : ℕ} (hi : 1 ≤ i) :
    a₁ ((2 ^ (2 * i + 1) + 1) * 2 ^ j) = 4 := by
  obtain ⟨h1, _⟩ := setJ_pow_rel i j hi
  refine a₁_eq_four_of_range (m := 2 * i + j - 1) ?_ ?_
  · rw [add_mul, one_mul, h1]; exact Nat.le_add_right _ _
  · rw [add_mul, one_mul, h1, show 5 * 2 ^ (2 * i + j - 1) = 4 * 2 ^ (2 * i + j - 1) +
      2 ^ (2 * i + j - 1) by ring]
    have hlt : 2 ^ j < 2 ^ (2 * i + j - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.add_lt_add_left hlt _

private lemma setJ_pow_rel3 (i j : ℕ) (hi : 1 ≤ i) :
    2 ^ (2 * i + 1) * 2 ^ j = 8 * 2 ^ (2 * i + j - 2) ∧
      2 ^ (2 * i + j - 1) = 2 * 2 ^ (2 * i + j - 2) := by
  refine ⟨?_, ?_⟩
  · rw [← pow_add, two_pow_split (show 3 ≤ 2 * i + 1 + j by omega),
      show 2 * i + 1 + j - 3 = 2 * i + j - 2 by omega]
    norm_num
  · rw [two_pow_split (show 1 ≤ 2 * i + j - 1 by omega), pow_one,
      show 2 * i + j - 1 - 1 = 2 * i + j - 2 by omega]

private lemma a₃_setJ {i j : ℕ} (hi : 1 ≤ i) :
    a₃ ((2 ^ (2 * i + 1) + 1) * 2 ^ j) = 0 := by
  obtain ⟨h1, h2⟩ := setJ_pow_rel3 i j hi
  refine a₃_eq_zero_of_range (m := 2 * i + j - 2) ?_ ?_
  · rw [add_mul, one_mul, h1]; exact Nat.le_add_right _ _
  · rw [add_mul, one_mul, h1, show 10 * 2 ^ (2 * i + j - 2) = 8 * 2 ^ (2 * i + j - 2) +
      2 ^ (2 * i + j - 1) by rw [h2]; ring]
    have hlt : 2 ^ j < 2 ^ (2 * i + j - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.add_lt_add_left hlt _

private lemma a₃_setJ_sub_one {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    a₃ ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 1) = 0 := by
  obtain ⟨h1, h2⟩ := setJ_pow_rel3 i j hi
  have hj1 := Nat.two_pow_pos j
  refine a₃_eq_zero_of_range (m := 2 * i + j - 2) ?_ ?_
  · rw [add_mul, one_mul, h1]; omega
  · rw [add_mul, one_mul, h1, show 10 * 2 ^ (2 * i + j - 2) = 8 * 2 ^ (2 * i + j - 2) +
      2 ^ (2 * i + j - 1) by rw [h2]; ring]
    have hlt : 2 ^ j < 2 ^ (2 * i + j - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

private lemma a₃_setJ_sub_two {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    a₃ ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 2) = 0 := by
  obtain ⟨h1, h2⟩ := setJ_pow_rel3 i j hi
  have hj2 : 2 ≤ 2 ^ j := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj
  refine a₃_eq_zero_of_range (m := 2 * i + j - 2) ?_ ?_
  · rw [add_mul, one_mul, h1]; omega
  · rw [add_mul, one_mul, h1, show 10 * 2 ^ (2 * i + j - 2) = 8 * 2 ^ (2 * i + j - 2) +
      2 ^ (2 * i + j - 1) by rw [h2]; ring]
    have hlt : 2 ^ j < 2 ^ (2 * i + j - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

/-! ### Proposition 1 closed forms on `cRec` -/

/-- Closed form `cRec (2 ^ k) = 2 ^ (k + 1) - 4` for `k ≥ 2` (Eq. `(2k)`). -/
theorem cRec_two_pow : ∀ {k : ℕ}, 2 ≤ k → cRec (2 ^ k) = 2 ^ (k + 1) - 4
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := cRec_two_pow (k := k + 2) (by omega)
    have ha := a₀_two_pow (k := k + 2) (by omega)
    have hpow : 4 ≤ 2 ^ (k + 3) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ k + 3)
    have hpow2 : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by rw [pow_succ']
    have heq := cRec_eq0 (2 ^ (k + 2))
    rw [← pow_succ', ha, ih, show k + 2 + 1 = k + 3 by omega] at heq
    rw [hpow2]
    zify [hpow, show 4 ≤ 2 * 2 ^ (k + 3) by omega] at heq ⊢
    omega

/-- Closed form `cRec (3 * 2 ^ k) = 2 ^ (k + 2) - 2` for all `k : ℕ`. -/
theorem cRec_three_mul_two_pow : ∀ k : ℕ, cRec (3 * 2 ^ k) = 2 ^ (k + 2) - 2
  | 0 => by decide
  | k + 1 => by
    have ih := cRec_three_mul_two_pow k
    have ha := a₀_three_mul_two_pow k
    have hpow : 2 ≤ 2 ^ (k + 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k + 2)
    have hpow2 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ']
    have heq := cRec_eq0 (3 * 2 ^ k)
    rw [show 2 * (3 * 2 ^ k) = 3 * 2 ^ (k + 1) by rw [pow_succ]; ring, ha, ih] at heq
    rw [show k + 1 + 2 = k + 3 by omega, hpow2]
    zify [hpow, show 2 ≤ 2 * 2 ^ (k + 2) by omega] at heq ⊢
    omega

/-- Closed form for `cRec (2 ^ k + 1)` (`k ≥ 2`, Eq. `(2k1)`). -/
theorem cRec_two_pow_add_one :
    ∀ {k : ℕ}, 2 ≤ k →
      (cRec (2 ^ k + 1) : ℚ) = (4 / 3) * (2 : ℚ) ^ k + (2 / 3) * (-1 : ℚ) ^ k - 2
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by rw [show cRec (2 ^ 2 + 1) = 4 by decide]; norm_num
  | 3, _ => by rw [show cRec (2 ^ 3 + 1) = 8 by decide]; norm_num
  | k + 4, _ => by
    have ih0 := cRec_two_pow_add_one (k := k + 2) (by omega)
    have ih1 := cRec_two_pow_add_one (k := k + 3) (by omega)
    have ha := a₁_two_pow (k := k + 2) (by omega)
    have hq : (cRec (2 ^ (k + 4) + 1) : ℚ) =
        2 * (cRec (2 ^ (k + 2) + 1) : ℚ) + (cRec (2 ^ (k + 3) + 1) : ℚ) +
          (a₁ (2 ^ (k + 2)) : ℚ) := by
      have heq := cRec_eq1 (2 ^ (k + 2))
      rw [show 4 * 2 ^ (k + 2) + 1 = 2 ^ (k + 4) + 1 by rw [pow_add]; ring,
        show 2 * 2 ^ (k + 2) + 1 = 2 ^ (k + 3) + 1 by rw [pow_succ']; ring] at heq
      exact_mod_cast heq
    rw [hq, ih0, ih1, ha]
    push_cast
    ring

/-- Closed form for `cRec (2 ^ k + 3)` (`k ≥ 2`, Eq. `(2k3)`). -/
theorem cRec_two_pow_add_three :
    ∀ {k : ℕ}, 2 ≤ k →
      (cRec (2 ^ k + 3) : ℚ) = (5 / 3) * (2 : ℚ) ^ k - (2 / 3) * (-1 : ℚ) ^ k + 2
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by rw [show cRec (2 ^ 2 + 3) = 8 by decide]; norm_num
  | 3, _ => by rw [show cRec (2 ^ 3 + 3) = 16 by decide]; norm_num
  | 4, _ => by rw [show cRec (2 ^ 4 + 3) = 28 by decide]; norm_num
  | k + 5, _ => by
    have ih := cRec_two_pow_add_three (k := k + 4) (by omega)
    have h2p : (cRec (2 ^ (k + 4)) : ℚ) = (2 : ℚ) ^ (k + 5) - 4 := by
      have hnat := cRec_two_pow (k := k + 4) (by omega)
      have h4 : 4 ≤ 2 ^ (k + 5) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ k + 5)
      rw [hnat]; zify [h4]
    have hev1 : (cRec (2 * (2 ^ (k + 3) + 2)) : ℚ) =
        2 * (cRec (2 ^ (k + 3) + 2) : ℚ) + 4 := by
      have heq := cRec_eq0 (2 ^ (k + 3) + 2)
      rw [a₀_two_pow_add_two (by omega)] at heq
      exact_mod_cast heq
    have hev2 : (cRec (2 * (2 ^ (k + 2) + 1)) : ℚ) =
        2 * (cRec (2 ^ (k + 2) + 1) : ℚ) + 4 := by
      have heq := cRec_eq0 (2 ^ (k + 2) + 1)
      rw [a₀_two_pow_add_one (by omega)] at heq
      exact_mod_cast heq
    have hrec := cRec_eq3 (2 ^ (k + 3))
    rw [show 4 * 2 ^ (k + 3) + 3 = 2 ^ (k + 5) + 3 by rw [pow_add]; ring,
      show 2 * 2 ^ (k + 3) = 2 ^ (k + 4) by rw [pow_succ']; ring,
      show 2 ^ (k + 4) + 4 = 2 * (2 ^ (k + 3) + 2) by rw [pow_succ']; ring,
      a₃_two_pow (by omega)] at hrec
    rw [hrec, h2p, ih, hev1,
      show 2 ^ (k + 3) + 2 = 2 * (2 ^ (k + 2) + 1) by rw [pow_succ']; ring,
      hev2, cRec_two_pow_add_one (by omega)]
    ring

/-- Closed form for `cRec (2 ^ k - 1)` (`k ≥ 2`, Eq. `(2km1)`). -/
theorem cRec_two_pow_sub_one :
    ∀ {k : ℕ}, 2 ≤ k →
      (cRec (2 ^ k - 1) : ℚ) = (4 / 3) * (2 : ℚ) ^ k - (1 / 3) * (-1 : ℚ) ^ k - 3
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by rw [show cRec (2 ^ 2 - 1) = 2 by decide]; norm_num
  | 3, _ => by rw [show cRec (2 ^ 3 - 1) = 8 by decide]; norm_num
  | k + 4, _ => by
    have ih := cRec_two_pow_sub_one (k := k + 2) (by omega)
    have hpow := Nat.two_pow_pos (k + 2)
    have hpow4 : 2 ^ (k + 4) = 4 * 2 ^ (k + 2) := by rw [pow_add]; ring
    have hpow3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ']
    have hev1 : (cRec (2 * (2 ^ (k + 2) - 1)) : ℚ) =
        2 * (cRec (2 ^ (k + 2) - 1) : ℚ) + 2 := by
      have heq := cRec_eq0 (2 ^ (k + 2) - 1)
      rw [a₀_two_pow_sub_one (by omega)] at heq
      exact_mod_cast heq
    have hev2 : (cRec (2 * (2 ^ (k + 2) + 1)) : ℚ) =
        2 * (cRec (2 ^ (k + 2) + 1) : ℚ) + 4 := by
      have heq := cRec_eq0 (2 ^ (k + 2) + 1)
      rw [a₀_two_pow_add_one (by omega)] at heq
      exact_mod_cast heq
    have hrec := cRec_eq3 (2 ^ (k + 2) - 1)
    rw [show 4 * (2 ^ (k + 2) - 1) + 3 = 2 ^ (k + 4) - 1 by rw [hpow4]; omega,
      show 2 * (2 ^ (k + 2) - 1) + 3 = 2 ^ (k + 3) + 1 by rw [hpow3]; omega,
      show 2 * (2 ^ (k + 2) - 1) + 4 = 2 * (2 ^ (k + 2) + 1) by omega,
      a₃_two_pow_sub_one (by omega)] at hrec
    rw [hrec, hev1, hev2, ih, cRec_two_pow_add_one (k := k + 3) (by omega),
      cRec_two_pow_add_one (k := k + 2) (by omega)]
    ring

/-- Closed form for `cRec (2 ^ k - 3)` (`k ≥ 5`, Eq. `(2km3)`). -/
theorem cRec_two_pow_sub_three {k : ℕ} (hk : 5 ≤ k) :
    (cRec (2 ^ k - 3) : ℚ) = (5 / 3) * (2 : ℚ) ^ k + (1 / 3) * (-1 : ℚ) ^ k - 5 := by
  have hpow : 4 ≤ 2 ^ (k - 2) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ k - 2)
  have h2k := two_pow_eq_four_mul (by omega : 2 ≤ k)
  have h2km1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [two_pow_eq_two_mul (by omega : 1 ≤ k - 1), show k - 1 - 1 = k - 2 by omega]
  have hrec : (cRec (2 ^ k - 3) : ℚ) =
      2 * (cRec (2 ^ (k - 2)) : ℚ) + (cRec (2 ^ (k - 1) - 1) : ℚ) +
        (a₁ (2 ^ (k - 2) - 1) : ℚ) := by
    have heq := cRec_eq1 (2 ^ (k - 2) - 1)
    rw [show 4 * (2 ^ (k - 2) - 1) + 1 = 2 ^ k - 3 by rw [h2k]; omega,
      show 2 ^ (k - 2) - 1 + 1 = 2 ^ (k - 2) by omega,
      show 2 * (2 ^ (k - 2) - 1) + 1 = 2 ^ (k - 1) - 1 by rw [h2km1]; omega] at heq
    exact_mod_cast heq
  have h2p : (cRec (2 ^ (k - 2)) : ℚ) = (2 : ℚ) ^ (k - 1) - 4 := by
    have hnat := cRec_two_pow (k := k - 2) (by omega)
    have h4 : 4 ≤ 2 ^ (k - 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ k - 1)
    rw [hnat, show k - 2 + 1 = k - 1 by omega]
    zify [h4]
  rw [hrec, h2p, cRec_two_pow_sub_one (by omega), a₁_two_pow_sub_one (by omega),
    two_pow_rat_split (by omega : 1 ≤ k), neg_one_pow_add_shift (by omega : 1 ≤ k)]
  norm_num
  ring

/-- Closed form for `cRec (2 ^ k - 5)` (`k ≥ 5`, Eq. `(2km5)`). -/
theorem cRec_two_pow_sub_five {k : ℕ} (hk : 5 ≤ k) :
    (cRec (2 ^ k - 5) : ℚ) = (3 / 2) * (2 : ℚ) ^ k + (-1 : ℚ) ^ k - 7 := by
  rcases eq_or_lt_of_le hk with rfl | hk6
  · rw [show cRec (2 ^ 5 - 5) = 40 by decide]; norm_num
  · have hpow3 : 8 ≤ 2 ^ (k - 3) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ k - 3)
    have h2km2 : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
      rw [two_pow_eq_two_mul (by omega : 1 ≤ k - 2), show k - 2 - 1 = k - 3 by omega]
    have h2km1 : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
      rw [two_pow_eq_four_mul (by omega : 2 ≤ k - 1), show k - 1 - 2 = k - 3 by omega]
    have h2k := two_pow_eq_eight_mul (by omega : 3 ≤ k)
    have hev1 : (cRec (2 * (2 ^ (k - 2) - 2)) : ℚ) =
        2 * (cRec (2 ^ (k - 2) - 2) : ℚ) + 2 := by
      have heq := cRec_eq0 (2 ^ (k - 2) - 2)
      rw [a₀_two_pow_sub_two (by omega)] at heq
      exact_mod_cast heq
    have hev2 : (cRec (2 * (2 ^ (k - 3) - 1)) : ℚ) =
        2 * (cRec (2 ^ (k - 3) - 1) : ℚ) + 2 := by
      have heq := cRec_eq0 (2 ^ (k - 3) - 1)
      rw [a₀_two_pow_sub_one (by omega)] at heq
      exact_mod_cast heq
    have h2p : (cRec (2 ^ (k - 1)) : ℚ) = (2 : ℚ) ^ k - 4 := by
      have hnat := cRec_two_pow (k := k - 1) (by omega)
      have h4 : 4 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ k)
      rw [hnat, show k - 1 + 1 = k by omega]
      zify [h4]
    have hrec := cRec_eq3 (2 ^ (k - 2) - 2)
    rw [show 4 * (2 ^ (k - 2) - 2) + 3 = 2 ^ k - 5 by rw [h2k, h2km2]; omega,
      show 2 * (2 ^ (k - 2) - 2) + 3 = 2 ^ (k - 1) - 1 by rw [h2km1, h2km2]; omega,
      show 2 * (2 ^ (k - 2) - 2) + 4 = 2 ^ (k - 1) by rw [h2km1, h2km2]; omega,
      a₃_two_pow_sub_two (by omega)] at hrec
    rw [hrec, hev1, show 2 ^ (k - 2) - 2 = 2 * (2 ^ (k - 3) - 1) by rw [h2km2]; omega, hev2,
      cRec_two_pow_sub_one (by omega), cRec_two_pow_sub_one (k := k - 1) (by omega), h2p,
      two_pow_rat_split (by omega : 3 ≤ k), two_pow_rat_split (by omega : 2 ≤ k - 1),
      show k - 1 - 2 = k - 3 by omega, neg_one_pow_add_shift (by omega : 2 ≤ k - 1),
      show k - 1 - 2 = k - 3 by omega, neg_one_pow_add_shift (by omega : 3 ≤ k)]
    norm_num
    ring

/-- Closed form for `cRec (2 ^ k - 7)` (`k ≥ 5`, sharp domain for Eq. `(2km7)`). -/
theorem cRec_two_pow_sub_seven {k : ℕ} (hk : 5 ≤ k) :
    (cRec (2 ^ k - 7) : ℚ) = (3 / 2) * (2 : ℚ) ^ k - (-1 : ℚ) ^ k - 9 := by
  rcases eq_or_lt_of_le hk with rfl | hk6
  · rw [show cRec (2 ^ 5 - 7) = 40 by decide]; norm_num
  · have hpow : 4 ≤ 2 ^ (k - 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ k - 2)
    have h2km1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [two_pow_eq_two_mul (by omega : 1 ≤ k - 1), show k - 1 - 1 = k - 2 by omega]
    have h2k := two_pow_eq_four_mul (by omega : 2 ≤ k)
    have hrec : (cRec (2 ^ k - 7) : ℚ) =
        2 * (cRec (2 ^ (k - 2) - 1) : ℚ) + (cRec (2 ^ (k - 1) - 3) : ℚ) +
          (a₁ (2 ^ (k - 2) - 2) : ℚ) := by
      have heq := cRec_eq1 (2 ^ (k - 2) - 2)
      rw [show 4 * (2 ^ (k - 2) - 2) + 1 = 2 ^ k - 7 by rw [h2k]; omega,
        show 2 ^ (k - 2) - 2 + 1 = 2 ^ (k - 2) - 1 by omega,
        show 2 * (2 ^ (k - 2) - 2) + 1 = 2 ^ (k - 1) - 3 by rw [h2km1]; omega] at heq
      exact_mod_cast heq
    rw [hrec, cRec_two_pow_sub_one (by omega), cRec_two_pow_sub_three (by omega),
      a₁_two_pow_sub_two (by omega), two_pow_rat_split (by omega : 2 ≤ k),
      two_pow_rat_split (by omega : 1 ≤ k - 1), show k - 1 - 1 = k - 2 by omega,
      neg_one_pow_add_shift (by omega : 1 ≤ k - 1), show k - 1 - 1 = k - 2 by omega,
      neg_one_pow_add_shift (by omega : 2 ≤ k)]
    norm_num
    ring

/-- Counterexample to Eq. `(2km7)` at `k = 3`: `cRec (2 ^ 3 - 7) = 2`, while the formula yields
`4`. -/
theorem cRec_two_pow_sub_seven_counterexample_three :
    cRec (2 ^ 3 - 7) = 2 ∧
      (cRec (2 ^ 3 - 7) : ℚ) ≠ (3 / 2) * (2 : ℚ) ^ 3 - (-1 : ℚ) ^ 3 - 9 := by
  refine ⟨by decide, ?_⟩
  rw [show cRec (2 ^ 3 - 7) = 2 by decide]
  norm_num

/-- Counterexample to Eq. `(2km7)` at `k = 4`: `cRec (2 ^ 4 - 7) = 8`, while the formula yields
`14`. -/
theorem cRec_two_pow_sub_seven_counterexample_four :
    cRec (2 ^ 4 - 7) = 8 ∧
      (cRec (2 ^ 4 - 7) : ℚ) ≠ (3 / 2) * (2 : ℚ) ^ 4 - (-1 : ℚ) ^ 4 - 9 := by
  refine ⟨by decide, ?_⟩
  rw [show cRec (2 ^ 4 - 7) = 8 by decide]
  norm_num

private lemma cRec_three_mul_two_pow_add_one :
    ∀ {k : ℕ}, 1 ≤ k →
      (cRec (3 * 2 ^ k + 1) : ℚ) = (16 / 3) * (2 : ℚ) ^ k - (1 / 3) * (-1 : ℚ) ^ k - 3
  | 0, hk => by omega
  | 1, _ => by rw [show cRec (3 * 2 ^ 1 + 1) = 8 by decide]; norm_num
  | 2, _ => by rw [show cRec (3 * 2 ^ 2 + 1) = 18 by decide]; norm_num
  | k + 3, _ => by
    have ih0 := cRec_three_mul_two_pow_add_one (k := k + 1) (by omega)
    have ih1 := cRec_three_mul_two_pow_add_one (k := k + 2) (by omega)
    have hrec : (cRec (3 * 2 ^ (k + 3) + 1) : ℚ) =
        2 * (cRec (3 * 2 ^ (k + 1) + 1) : ℚ) + (cRec (3 * 2 ^ (k + 2) + 1) : ℚ) +
          (a₁ (3 * 2 ^ (k + 1)) : ℚ) := by
      have heq := cRec_eq1 (3 * 2 ^ (k + 1))
      rw [show 4 * (3 * 2 ^ (k + 1)) + 1 = 3 * 2 ^ (k + 3) + 1 by rw [pow_add]; ring,
        show 2 * (3 * 2 ^ (k + 1)) + 1 = 3 * 2 ^ (k + 2) + 1 by rw [pow_succ]; ring] at heq
      exact_mod_cast heq
    rw [hrec, ih0, ih1, a₁_three_mul_two_pow (by omega)]
    push_cast
    ring

private lemma st3_three_mul_two_pow_sub_one :
    ∀ {m : ℕ}, 1 ≤ m →
      (m % 2 = 1 → st3 (3 * 2 ^ m - 1) = 5) ∧ (m % 2 = 0 → st3 (3 * 2 ^ m - 1) = 9)
  | 0, hm => by omega
  | 1, _ => ⟨fun _ ↦ by decide, fun h ↦ by omega⟩
  | m + 2, _ => by
    have ih := st3_three_mul_two_pow_sub_one (m := m + 1) (by omega)
    have hpow := Nat.two_pow_pos (m + 1)
    have hm2 : 3 * 2 ^ (m + 2) = 2 * (3 * 2 ^ (m + 1)) := by rw [pow_succ]; ring
    have hstep : 3 * 2 ^ (m + 2) - 1 = 2 * (3 * 2 ^ (m + 1) - 1) + 1 := by omega
    rw [hstep, st3_two_mul_add_one]
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with h0 | h1
    · have hs := ih.2 h0
      refine ⟨fun _ ↦ by rw [hs]; decide, fun h ↦ by omega⟩
    · have hs := ih.1 h1
      refine ⟨fun h ↦ by omega, fun _ ↦ by rw [hs]; decide⟩

private lemma a₀_half_add_a₃_three_mul {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℚ) * (a₀ (3 * 2 ^ m + 1) : ℚ) + a₃ (3 * 2 ^ m - 1) = 4 := by
  have h2m : 3 * 2 ^ m + 1 = 2 * (3 * 2 ^ (m - 1)) + 1 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring
  rw [a₀_eq_out0, h2m, st0_two_mul_add_one, a₃_eq_out3]
  have hs0 := st0_three_mul_two_pow (m - 1)
  have hs3 := st3_three_mul_two_pow_sub_one hm
  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · have hm' : (m - 1) % 2 = 1 := by omega
    rw [hs0.2.2 hm', hs3.2 hm0]
    have : out0 (step0 5 true) = 6 := by decide
    have : out3 9 = 1 := by decide
    simp_all; norm_num
  · have hm' : (m - 1) % 2 = 0 := by omega
    rw [hs0.2.1 hm', hs3.1 hm1]
    have : out0 (step0 3 true) = 2 := by decide
    have : out3 5 = 3 := by decide
    simp_all; norm_num

/-- Closed form for `cRec (3 * 2 ^ k - 1)` (`k ≥ 1`). -/
theorem cRec_three_mul_two_pow_sub_one :
    ∀ {k : ℕ}, 1 ≤ k →
      (cRec (3 * 2 ^ k - 1) : ℚ) = (16 / 3) * (2 : ℚ) ^ k + (2 / 3) * (-1 : ℚ) ^ k - 6
  | 0, hk => by omega
  | 1, _ => by rw [show cRec (3 * 2 ^ 1 - 1) = 4 by decide]; norm_num
  | 2, _ => by rw [show cRec (3 * 2 ^ 2 - 1) = 16 by decide]; norm_num
  | k + 3, _ => by
    have ih := cRec_three_mul_two_pow_sub_one (k := k + 1) (by omega)
    have hpow := Nat.two_pow_pos (k + 1)
    have h32 : 3 * 2 ^ (k + 2) = 2 * (3 * 2 ^ (k + 1)) := by rw [pow_succ]; ring
    have h33 : 3 * 2 ^ (k + 3) = 4 * (3 * 2 ^ (k + 1)) := by rw [pow_add]; ring
    have hev1 : (cRec (2 * (3 * 2 ^ (k + 1) - 1)) : ℚ) =
        2 * (cRec (3 * 2 ^ (k + 1) - 1) : ℚ) + 4 := by
      have heq := cRec_eq0 (3 * 2 ^ (k + 1) - 1)
      rw [a₀_three_mul_two_pow_sub_one (by omega)] at heq
      exact_mod_cast heq
    have hev2 : (cRec (2 * (3 * 2 ^ (k + 1) + 1)) : ℚ) =
        2 * (cRec (3 * 2 ^ (k + 1) + 1) : ℚ) + (a₀ (3 * 2 ^ (k + 1) + 1) : ℚ) := by
      exact_mod_cast cRec_eq0 (3 * 2 ^ (k + 1) + 1)
    have hrec := cRec_eq3 (3 * 2 ^ (k + 1) - 1)
    rw [show 4 * (3 * 2 ^ (k + 1) - 1) + 3 = 3 * 2 ^ (k + 3) - 1 by omega,
      show 2 * (3 * 2 ^ (k + 1) - 1) + 3 = 3 * 2 ^ (k + 2) + 1 by omega,
      show 2 * (3 * 2 ^ (k + 1) - 1) + 4 = 2 * (3 * 2 ^ (k + 1) + 1) by omega] at hrec
    rw [hrec, hev1, hev2, ih, cRec_three_mul_two_pow_add_one (k := k + 2) (by omega),
      cRec_three_mul_two_pow_add_one (k := k + 1) (by omega)]
    have hsum := a₀_half_add_a₃_three_mul (m := k + 1) (by omega)
    linarith [show (16 / 3 : ℚ) * (2 : ℚ) ^ (k + 3) + (2 / 3) * (-1 : ℚ) ^ (k + 3) - 6 =
        (1 / 2) * (2 * ((16 / 3) * (2 : ℚ) ^ (k + 1) + (2 / 3) * (-1 : ℚ) ^ (k + 1) - 6) + 4) +
          ((16 / 3) * (2 : ℚ) ^ (k + 2) - (1 / 3) * (-1 : ℚ) ^ (k + 2) - 3) +
          (1 / 2) * (2 * ((16 / 3) * (2 : ℚ) ^ (k + 1) - (1 / 3) * (-1 : ℚ) ^ (k + 1) - 3)) + 4
        by ring]

/-- Closed form for `cRec (12 * 2 ^ k - 3)` (`k ≥ 0`, Eq. `(12km3)`). -/
theorem cRec_twelve_mul_two_pow_sub_three (k : ℕ) :
    (cRec (12 * 2 ^ k - 3) : ℚ) = (56 / 3) * (2 : ℚ) ^ k - (2 / 3) * (-1 : ℚ) ^ k - 10 := by
  have hpow := Nat.two_pow_pos k
  have hk1 : 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_succ]; ring
  have ha : a₁ (3 * 2 ^ k - 1) = 0 := (a₁_eq_zero_iff (3 * 2 ^ k - 1)).mpr ⟨k, rfl⟩
  have hrec : (cRec (12 * 2 ^ k - 3) : ℚ) =
      2 * (cRec (3 * 2 ^ k) : ℚ) + (cRec (3 * 2 ^ (k + 1) - 1) : ℚ) := by
    have heq := cRec_eq1 (3 * 2 ^ k - 1)
    rw [show 4 * (3 * 2 ^ k - 1) + 1 = 12 * 2 ^ k - 3 by omega,
      show 3 * 2 ^ k - 1 + 1 = 3 * 2 ^ k by omega,
      show 2 * (3 * 2 ^ k - 1) + 1 = 3 * 2 ^ (k + 1) - 1 by omega, ha] at heq
    exact_mod_cast heq
  have h3p : (cRec (3 * 2 ^ k) : ℚ) = (2 : ℚ) ^ (k + 2) - 2 := by
    have hnat := cRec_three_mul_two_pow k
    have h2 : 2 ≤ 2 ^ (k + 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k + 2)
    rw [hnat]; zify [h2]
  rw [hrec, h3p, cRec_three_mul_two_pow_sub_one (k := k + 1) (by omega)]
  ring

/-- Closed form for `cRec (2 ^ k + 5)` (`k ≥ 4`). -/
theorem cRec_two_pow_add_five {k : ℕ} (hk : 4 ≤ k) :
    (cRec (2 ^ k + 5) : ℚ) = 3 * (2 : ℚ) ^ (k - 1) + 6 - 2 * (-1 : ℚ) ^ k := by
  rcases eq_or_lt_of_le hk with rfl | hk5
  · rw [show cRec (2 ^ 4 + 5) = 28 by decide]; norm_num
  · have h2km2 : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
      rw [two_pow_eq_two_mul (by omega : 1 ≤ k - 2), show k - 2 - 1 = k - 3 by omega]
    have h2km1 : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
      rw [two_pow_eq_four_mul (by omega : 2 ≤ k - 1), show k - 1 - 2 = k - 3 by omega]
    have h2k := two_pow_eq_eight_mul (by omega : 3 ≤ k)
    have hev : (cRec (2 * (2 ^ (k - 3) + 1)) : ℚ) =
        2 * (cRec (2 ^ (k - 3) + 1) : ℚ) + 4 := by
      have heq := cRec_eq0 (2 ^ (k - 3) + 1)
      rw [a₀_two_pow_add_one (by omega)] at heq
      exact_mod_cast heq
    have hrec : (cRec (2 ^ k + 5) : ℚ) =
        2 * (cRec (2 ^ (k - 2) + 2) : ℚ) + (cRec (2 ^ (k - 1) + 3) : ℚ) +
          (a₁ (2 ^ (k - 2) + 1) : ℚ) := by
      have heq := cRec_eq1 (2 ^ (k - 2) + 1)
      rw [show 4 * (2 ^ (k - 2) + 1) + 1 = 2 ^ k + 5 by rw [h2k, h2km2]; omega,
        show 2 ^ (k - 2) + 1 + 1 = 2 ^ (k - 2) + 2 by omega,
        show 2 * (2 ^ (k - 2) + 1) + 1 = 2 ^ (k - 1) + 3 by rw [h2km1, h2km2]; omega] at heq
      exact_mod_cast heq
    rw [hrec, show 2 ^ (k - 2) + 2 = 2 * (2 ^ (k - 3) + 1) by rw [h2km2]; omega, hev,
      cRec_two_pow_add_one (by omega), cRec_two_pow_add_three (by omega),
      a₁_two_pow_add_one (by omega), two_pow_rat_split (by omega : 2 ≤ k - 1),
      show k - 1 - 2 = k - 3 by omega, neg_one_pow_add_shift (by omega : 2 ≤ k - 1),
      show k - 1 - 2 = k - 3 by omega, neg_one_pow_add_shift (by omega : 3 ≤ k)]
    norm_num
    ring

/-! ### Lemma 6 (iv)–(vii) closed forms on `cRec` -/

private lemma neg_one_pow_two_mul (k : ℕ) : (-1 : ℚ) ^ (2 * k) = 1 := by
  rw [pow_mul]; norm_num

private lemma neg_one_pow_two_mul_add_one (k : ℕ) : (-1 : ℚ) ^ (2 * k + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul]; norm_num

private lemma neg_one_pow_two_mul_add_two (k : ℕ) : (-1 : ℚ) ^ (2 * k + 2) = 1 := by
  rw [pow_add, neg_one_pow_two_mul]; norm_num

private lemma a₃_setJ_sub_one_all {i j : ℕ} (hi : 1 ≤ i) :
    a₃ ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 1) = 0 := by
  rcases j with _ | j
  · simpa using a₃_two_pow (k := 2 * i + 1) (by omega)
  · exact a₃_setJ_sub_one hi (by omega)

/-- Closed form for `cRec` on `setJ` (`i ≥ 1`, `j ≥ 0`, Lemma 6 (iv)). -/
theorem cRec_setJ {i j : ℕ} (hi : 1 ≤ i) :
    (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ j) : ℚ) =
      (8 / 3) * (2 : ℚ) ^ (2 * i + j) + (4 / 3) * (2 : ℚ) ^ j - 4 := by
  induction j with
  | zero =>
    rw [pow_zero, mul_one, cRec_two_pow_add_one (by omega : 2 ≤ 2 * i + 1),
      neg_one_pow_two_mul_add_one, add_zero]
    rw [pow_succ]; ring
  | succ j ih =>
    have hrec : (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1)) : ℚ) =
        2 * (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ j) : ℚ) +
          (a₀ ((2 ^ (2 * i + 1) + 1) * 2 ^ j) : ℚ) := by
      have heq := cRec_eq0 ((2 ^ (2 * i + 1) + 1) * 2 ^ j)
      rw [show 2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ j) =
          (2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) by rw [pow_succ]; ring] at heq
      exact_mod_cast heq
    rw [hrec, ih, a₀_setJ hi]
    rw [show 2 * i + (j + 1) = (2 * i + j) + 1 by omega, pow_succ, pow_succ]
    ring

/-- Closed form for `cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ j + 1)` (`i ≥ 1`, `j ≥ 0`). -/
theorem cRec_setJ_add_one {i j : ℕ} (hi : 1 ≤ i) :
    (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ j + 1) : ℚ) =
      (28 * (2 : ℚ) ^ (2 * i + j) + 20 * (2 : ℚ) ^ j -
        4 * (2 : ℚ) ^ (2 * i) * (-1 : ℚ) ^ j + 10 * (-1 : ℚ) ^ j - 18) / 9 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | j
    · have heq := cRec_eq0 (2 ^ (2 * i) + 1)
      rw [show 2 * (2 ^ (2 * i) + 1) = (2 ^ (2 * i + 1) + 1) * 2 ^ 0 + 1 by
          rw [pow_succ]; ring, a₀_two_pow_add_one (by omega)] at heq
      have hq : (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ 0 + 1) : ℚ) =
          2 * (cRec (2 ^ (2 * i) + 1) : ℚ) + 4 := by exact_mod_cast heq
      rw [hq, cRec_two_pow_add_one (by omega), neg_one_pow_two_mul]
      simp; ring
    · have heq : (2 ^ (2 * i + 1) + 1) * 2 ^ 1 + 1 = 2 ^ (2 * i + 2) + 3 := by
        rw [pow_succ]; ring
      rw [heq, cRec_two_pow_add_three (by omega), neg_one_pow_two_mul_add_two]
      rw [show 2 * i + 2 = (2 * i + 1) + 1 by omega, pow_succ]
      simp; ring
    · have hrec : (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 1) : ℚ) =
          2 * (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ j + 1) : ℚ) +
            (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) + 1) : ℚ) +
            (a₁ ((2 ^ (2 * i + 1) + 1) * 2 ^ j) : ℚ) := by
        have heq := cRec_eq1 ((2 ^ (2 * i + 1) + 1) * 2 ^ j)
        rw [show 4 * ((2 ^ (2 * i + 1) + 1) * 2 ^ j) + 1 =
            (2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 1 by rw [pow_add]; ring,
          show 2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ j) + 1 =
            (2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) + 1 by rw [pow_succ]; ring] at heq
        exact_mod_cast heq
      rw [hrec, ih j (by omega), ih (j + 1) (by omega), a₁_setJ hi]
      rw [show 2 * i + (j + 2) = (2 * i + j) + 2 by omega,
        show 2 * i + (j + 1) = (2 * i + j) + 1 by omega, pow_add, pow_succ, pow_add, pow_succ]
      norm_num; ring

/-- Closed form for `cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 1)` (`i ≥ 1`, `j ≥ 0`). -/
theorem cRec_setJ_sub_one {i j : ℕ} (hi : 1 ≤ i) :
    (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 1) : ℚ) =
      (28 * (2 : ℚ) ^ (2 * i + j) + 20 * (2 : ℚ) ^ j +
        8 * (2 : ℚ) ^ (2 * i) * (-1 : ℚ) ^ j - 2 * (-1 : ℚ) ^ j - 54) / 9 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | j
    · have h4 : 4 ≤ 2 ^ (2 * i + 2) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 2 * i + 2)
      have hnat := cRec_two_pow (k := 2 * i + 1) (by omega)
      rw [show (2 ^ (2 * i + 1) + 1) * 2 ^ 0 - 1 = 2 ^ (2 * i + 1) by simp, hnat,
        show 2 * i + 1 + 1 = 2 * i + 2 by omega]
      zify [h4]
      rw [show 2 * i + 2 = 2 * i + 2 by rfl, pow_add, add_zero, pow_zero]
      norm_num; ring
    · have h1 : (2 ^ (2 * i + 1) + 1) * 2 ^ 1 - 1 = 2 ^ (2 * i + 2) + 1 := by
        rw [pow_one, show 2 ^ (2 * i + 2) = 2 * 2 ^ (2 * i + 1) by rw [pow_succ']]
        have := Nat.two_pow_pos (2 * i + 1); omega
      rw [h1, cRec_two_pow_add_one (by omega), neg_one_pow_two_mul_add_two]
      rw [show 2 * i + 2 = (2 * i + 1) + 1 by omega, pow_succ]
      simp; ring
    · have hpow := Nat.two_pow_pos j
      have hm_pos : 1 ≤ (2 ^ (2 * i + 1) + 1) * 2 ^ j := by nlinarith [Nat.two_pow_pos (2 * i + 1)]
      have hlt : 2 ^ j + 1 < 2 ^ (2 * i + j) := by
        have h4 : 4 * 2 ^ j ≤ 2 ^ (2 * i + j) := by
          rw [pow_add]
          exact Nat.mul_le_mul_right _
            (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 2 * i))
        omega
      have hev1 : (cRec (2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 1)) : ℚ) =
          2 * (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 1) : ℚ) + 4 := by
        have heq := cRec_eq0 ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 1)
        rw [a₀_setJ_sub (c := 1) hi hpow] at heq
        exact_mod_cast heq
      have hev2 : (cRec (2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ j + 1)) : ℚ) =
          2 * (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ j + 1) : ℚ) + 4 := by
        have heq := cRec_eq0 ((2 ^ (2 * i + 1) + 1) * 2 ^ j + 1)
        rw [a₀_setJ_add (c := 1) hi hlt] at heq
        exact_mod_cast heq
      have hrec := cRec_eq3 ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 1)
      have h2j1 : (2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) =
          2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ j) := by rw [pow_succ]; ring
      have h2j2 : (2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) =
          4 * ((2 ^ (2 * i + 1) + 1) * 2 ^ j) := by rw [pow_add]; ring
      rw [show 4 * ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 1) + 3 =
          (2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) - 1 by omega,
        show 2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 1) + 3 =
          (2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) + 1 by omega,
        show 2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ j - 1) + 4 =
          2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ j + 1) by omega,
        a₃_setJ_sub_one_all hi] at hrec
      rw [hrec, hev1, hev2, ih j (by omega), cRec_setJ_add_one (j := j + 1) hi,
        cRec_setJ_add_one (j := j) hi]
      rw [show 2 * i + (j + 2) = (2 * i + j) + 2 by omega,
        show 2 * i + (j + 1) = (2 * i + j) + 1 by omega, pow_add, pow_succ, pow_add, pow_succ]
      norm_num; ring

/-- Closed form for `cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) + 3)`
(`i ≥ 1`, `j ≥ 1`, Lemma 6 (vi)). -/
theorem cRec_two_setJ_add_three {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) + 3) : ℚ) =
      (52 * (2 : ℚ) ^ (2 * i + j) + 32 * (2 : ℚ) ^ j -
        4 * (2 : ℚ) ^ (2 * i) * (-1 : ℚ) ^ j + 10 * (-1 : ℚ) ^ j + 18) / 9 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | m
    · omega
    · have hev : (cRec (2 * (2 ^ (2 * i + 1) + 3)) : ℚ) =
          2 * (cRec (2 ^ (2 * i + 1) + 3) : ℚ) + 4 := by
        have heq := cRec_eq0 (2 ^ (2 * i + 1) + 3)
        rw [a₀_two_pow_add_three (by omega)] at heq
        exact_mod_cast heq
      have hrec := cRec_eq3 ((2 ^ (2 * i + 1) + 1) * 2 ^ 0)
      rw [show 4 * ((2 ^ (2 * i + 1) + 1) * 2 ^ 0) + 3 =
          (2 ^ (2 * i + 1) + 1) * 2 ^ (1 + 1) + 3 by ring,
        show 2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ 0) =
          (2 ^ (2 * i + 1) + 1) * 2 ^ 1 by ring,
        show (2 ^ (2 * i + 1) + 1) * 2 ^ 1 + 3 = 2 ^ (2 * i + 2) + 5 by rw [pow_succ]; ring,
        show (2 ^ (2 * i + 1) + 1) * 2 ^ 1 + 4 = 2 * (2 ^ (2 * i + 1) + 3) by ring,
        a₃_setJ hi] at hrec
      rw [hrec, cRec_setJ (j := 1) hi, cRec_two_pow_add_five (by omega : 4 ≤ 2 * i + 2), hev,
        cRec_two_pow_add_three (by omega), neg_one_pow_two_mul_add_two,
        neg_one_pow_two_mul_add_one]
      rw [show 2 * i + 2 - 1 = 2 * i + 1 by omega, pow_succ]
      simp; ring
    · have hlt2 : 2 ^ (m + 1) + 2 < 2 ^ (2 * i + (m + 1)) := by
        have h4 : 4 * 2 ^ (m + 1) ≤ 2 ^ (2 * i + (m + 1)) := by
          conv_rhs => rw [pow_add]
          exact Nat.mul_le_mul_right _
            (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 2 * i))
        have h2 : 2 ≤ 2 ^ (m + 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1)
        omega
      have hlt1 : 2 ^ m + 1 < 2 ^ (2 * i + m) := by
        have h4 : 4 * 2 ^ m ≤ 2 ^ (2 * i + m) := by
          rw [pow_add]
          exact Nat.mul_le_mul_right _
            (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 2 * i))
        have h1 := Nat.two_pow_pos m
        omega
      have hev1 : (cRec (2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) + 2)) : ℚ) =
          2 * (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) + 2) : ℚ) + 4 := by
        have heq := cRec_eq0 ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) + 2)
        rw [a₀_setJ_add (c := 2) hi hlt2] at heq
        exact_mod_cast heq
      have hev2 : (cRec (2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ m + 1)) : ℚ) =
          2 * (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ m + 1) : ℚ) + 4 := by
        have heq := cRec_eq0 ((2 ^ (2 * i + 1) + 1) * 2 ^ m + 1)
        rw [a₀_setJ_add (c := 1) hi hlt1] at heq
        exact_mod_cast heq
      have hrec := cRec_eq3 ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1))
      rw [show 4 * ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1)) + 3 =
          (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 2 + 1) + 3 by rw [pow_add]; ring,
        show 2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1)) =
          (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 2) by rw [pow_succ]; ring,
        show (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 2) + 3 =
          (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1 + 1) + 3 by rfl,
        show (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 2) + 4 =
          2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) + 2) by rw [pow_succ]; ring,
        a₃_setJ hi] at hrec
      rw [hrec, cRec_setJ (j := m + 2) hi, ih (m + 1) (by omega) (by omega), hev1,
        show (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) + 2 =
          2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ m + 1) by rw [pow_succ]; ring,
        hev2, cRec_setJ_add_one (j := m) hi]
      rw [show 2 * i + (m + 2) = (2 * i + m) + 2 by omega,
        show 2 * i + (m + 1) = (2 * i + m) + 1 by omega, pow_add, pow_succ, pow_add, pow_succ]
      norm_num; ring

/-- Closed form for `cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 3)`
(`i ≥ 1`, `j ≥ 0`, Lemma 6 (v)). -/
theorem cRec_four_setJ_add_three {i j : ℕ} (hi : 1 ≤ i) :
    (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 2) + 3) : ℚ) =
      (104 * (2 : ℚ) ^ (2 * i + j) + 64 * (2 : ℚ) ^ j +
        4 * (2 : ℚ) ^ (2 * i) * (-1 : ℚ) ^ j - 10 * (-1 : ℚ) ^ j + 18) / 9 := by
  rw [show j + 2 = (j + 1) + 1 by omega, cRec_two_setJ_add_three hi (by omega),
    show 2 * i + (j + 1) = (2 * i + j) + 1 by omega, pow_succ, pow_succ, pow_succ]
  ring

/-- Closed form for `cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) - 5)`
(`i ≥ 1`, `j ≥ 2`, Lemma 6 (vii)). -/
theorem cRec_two_setJ_sub_five {i j : ℕ} (hi : 1 ≤ i) (hj : 2 ≤ j) :
    (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (j + 1) - 5) : ℚ) =
      6 * (2 : ℚ) ^ (2 * i + j) + 4 * (2 : ℚ) ^ j +
        (8 / 3) * (2 : ℚ) ^ (2 * i) * (-1 : ℚ) ^ j - (2 / 3) * (-1 : ℚ) ^ j - 14 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  have hm1 := Nat.two_pow_pos m
  have hm2 : 2 ≤ 2 ^ (m + 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1)
  have hM1 : 2 ≤ (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) := by nlinarith [Nat.two_pow_pos (2 * i + 1)]
  have hM0 : 1 ≤ (2 ^ (2 * i + 1) + 1) * 2 ^ m := by nlinarith [Nat.two_pow_pos (2 * i + 1)]
  have hev1 : (cRec (2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) - 2)) : ℚ) =
      2 * (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) - 2) : ℚ) + 4 := by
    have heq := cRec_eq0 ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) - 2)
    rw [a₀_setJ_sub (c := 2) hi hm2] at heq
    exact_mod_cast heq
  have hev2 : (cRec (2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ m - 1)) : ℚ) =
      2 * (cRec ((2 ^ (2 * i + 1) + 1) * 2 ^ m - 1) : ℚ) + 4 := by
    have heq := cRec_eq0 ((2 ^ (2 * i + 1) + 1) * 2 ^ m - 1)
    rw [a₀_setJ_sub (c := 1) hi hm1] at heq
    exact_mod_cast heq
  have hrec := cRec_eq3 ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) - 2)
  have h2m1 : (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) =
      2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ m) := by rw [pow_succ]; ring
  have h2m2 : (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 2) =
      2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1)) := by rw [pow_succ]; ring
  have h2m3 : (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 2 + 1) =
      4 * ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1)) := by rw [pow_add]; ring
  rw [show 4 * ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) - 2) + 3 =
      (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 2 + 1) - 5 by omega,
    show 2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) - 2) + 3 =
      (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 2) - 1 by omega,
    show 2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) - 2) + 4 =
      (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 2) by omega,
    a₃_setJ_sub_two hi (by omega)] at hrec
  rw [hrec, hev1,
    show (2 ^ (2 * i + 1) + 1) * 2 ^ (m + 1) - 2 =
      2 * ((2 ^ (2 * i + 1) + 1) * 2 ^ m - 1) by omega,
    hev2, cRec_setJ_sub_one (j := m) hi, cRec_setJ_sub_one (j := m + 2) hi,
    cRec_setJ (j := m + 2) hi]
  rw [show 2 * i + (m + 2) = (2 * i + m) + 2 by omega, pow_add, pow_add, pow_add]
  norm_num; ring

end Papers.arxiv_2301_11473
