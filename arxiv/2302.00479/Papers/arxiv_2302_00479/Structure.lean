module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satvik Saha, Sohom Gupta, Sayan Dutta,
   Sourin Chatterjee, "Characterising Solutions of Anomalous Cancellation", arXiv:2302.00479
   (v1), https://arxiv.org/abs/2302.00479v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2302_00479.UnevenBlocks

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Digit Structure of `P*_k` Solutions and Prime-vs-Composite Characterization

This module formalizes the complete digit structure of non-trivial anomalous cancellation
solutions (`P*_k`), the closed-form expressions for blocks `a` and `c` in terms of `(b, c_k)`,
the `gcd` divisibility constraints, the prime-vs-composite existence criterion, the even-base
maximal solution, and the composite divisor lower bound.

## Main declarations

- `last_block_digits`: for any `P*_k` solution, `c_k < b` and `c_i = b` for all `i < k - 1`.
- `blocks_closed_form`, `blocks_closed_form_rat`: closed-form formulas for `a` and `c` in terms
  of `b`, `c_k = c % B`, and `M = (B ^ k - B) / (B - 1)`.
- `gcds_of_hasPropPStar`: `1 < Nat.gcd (c % B) B` and `a_k ≠ b → 1 < Int.gcd ((a_k : ℤ) - b) B`.
- `structure_theorem`: the four-part characterization of digits of any `P*_k` solution.
- `composite_witness_hasPropPStar`, `exists_solution_iff_composite`: `solutionsPStar B k` is
  nonempty if and only if `B` is composite (`¬ B.Prime`).
- `even_base_max_solution`, `card_nontrivial_divisors_le_card_solutionsPStar`: largest solution
  for even bases (`4999998` for `B = 10, k = 3`) and divisor lower bound on solution counts.

## Source correspondence

Formalizes `sn-article.tex` (`arXiv:2302.00479v1`):
- Lemma  (`sn-article.tex:668-719`) — `last_block_digits`
- Corollary  (`sn-article.tex:721-748`) —
  `blocks_closed_form`, `blocks_closed_form_rat`
- Lemma  (`sn-article.tex:754-809`) — `gcds_of_hasPropPStar`
- Theorem  (`sn-article.tex:261-287`) — `structure_theorem`
- Even-base maximal solution (`sn-article.tex:289-293`) — `even_base_max_solution`,
  `even_base_two_solutions_empty`, `mem_4999998_solutionsPStar`
- Theorem  (`sn-article.tex:297-307`) & divisor lower bound
  (`sn-article.tex:400-404`) — `composite_witness_hasPropPStar`, `exists_solution_iff_composite`,
  `card_nontrivial_divisors_le_card_solutionsPStar`

## Formalization Notes

In `sn-article.tex:289-292`, the prose observation that an even base `B` has largest `P*_k`
solution `(a, b, c) = (B ^ k / 2 - 1, B - 1, B ^ k - 2)` requires a composite even base
`B = 2 * m` with `2 ≤ m` (`even_base_max_solution`), since `B = 2` (`m = 1`) is prime and has
`solutionsPStar 2 k = ∅` (`even_base_two_solutions_empty`).
-/

public section

namespace Papers.arxiv_2302_00479

private lemma list_append_singleton_eq_cons' {L : List ℕ} {b x : ℕ}
    (h : L ++ [b] = x :: L) : L = List.replicate L.length x ∧ b = x := by
  induction L with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, and_true] at h
    exact ⟨rfl, h⟩
  | cons y L' ih =>
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    rcases ih htail with ⟨hL', hb⟩
    refine ⟨?_, hb⟩
    rw [List.length_cons, List.replicate_succ, ← hL']

private lemma ofDigits_digitsAppend_add_one' {B k c x : ℕ} (hB : 2 ≤ B) (hc : c < B ^ k) :
    Nat.ofDigits B (x :: Nat.digitsAppend B k c) = c * B + x := by
  rw [Nat.ofDigits_cons, (Nat.setInvOn_digitsAppend_ofDigits hB k).2 hc]
  ring

private lemma ofDigits_digitsAppend_append_singleton' {B k c b : ℕ} (hB : 2 ≤ B) (hc : c < B ^ k) :
    Nat.ofDigits B (Nat.digitsAppend B k c ++ [b]) = b * B ^ k + c := by
  rw [Nat.ofDigits_append, Nat.length_digitsAppend hB k hc,
    (Nat.setInvOn_digitsAppend_ofDigits hB k).2 hc, Nat.ofDigits_singleton]
  ring

private lemma impossible_carry_ratio {B m a b c d' : ℕ} (hB : 2 ≤ B) (hm : 1 ≤ m)
    (hb0 : 0 < b) (hb : b < B) (hd' : d' < B) (ha_ge : B ^ m ≤ a)
    (hc_eq : c = b * (B * Nat.repunit B m) - B + d')
    (had : a * (b * B + (B - 1) * (B - d')) = b * c) : False := by
  have hrep : (B - 1) * Nat.repunit B m = B ^ m - 1 := Nat.sub_one_mul_repunit B m
  have hpow_ge : 1 ≤ B ^ m := Nat.one_le_pow m B (by omega)
  have hB1 : 1 ≤ B := by omega
  have hle_c : B ≤ b * (B * Nat.repunit B m) := by
    have h1 : 1 ≤ Nat.repunit B m := Nat.repunit_pos B hm
    have h2 : 1 ≤ B * Nat.repunit B m := Nat.mul_pos (by omega) h1
    nlinarith
  have hcz : (c : ℤ) = (b : ℤ) * ((B : ℤ) * Nat.repunit B m) - B + d' := by
    zify [hle_c] at hc_eq
    exact hc_eq
  have hrz : ((B : ℤ) - 1) * Nat.repunit B m = (B : ℤ) ^ m - 1 := by
    zify [hB1, hpow_ge] at hrep
    exact hrep
  set D : ℕ := b * B + (B - 1) * (B - d')
  have hDz : (D : ℤ) = (b : ℤ) * B + ((B : ℤ) - 1) * ((B : ℤ) - d') := by
    dsimp [D]
    zify [hB1, hd'.le]
  have hadz : (a : ℤ) * D = (b : ℤ) * c := by exact_mod_cast had
  have haz_ge : (B : ℤ) ^ m ≤ a := by exact_mod_cast ha_ge
  have hDz_pos : (0 : ℤ) < D := by
    dsimp [D]
    have : 0 < b * B := Nat.mul_pos hb0 (by omega)
    omega
  have hBz_pos : (0 : ℤ) < (B : ℤ) - 1 := by
    have : (2 : ℤ) ≤ B := by exact_mod_cast hB
    linarith
  have hdiff :
      ((B : ℤ) - 1) * ((D : ℤ) * (B : ℤ) ^ m - (b : ℤ) * c) =
        (b : ℤ) * (B : ℤ) ^ (m + 1) * (((B : ℤ) - 1) - b) +
          ((B : ℤ) - 1) ^ 2 * ((B : ℤ) - d') * (B : ℤ) ^ m +
          (b : ℤ) ^ 2 * B + (b : ℤ) * ((B : ℤ) - 1) * ((B : ℤ) - d') := by
    have hBm : ((B : ℤ) - 1) * ((B : ℤ) * Nat.repunit B m) = (B : ℤ) * ((B : ℤ) ^ m - 1) := by
      calc ((B : ℤ) - 1) * ((B : ℤ) * Nat.repunit B m)
          = (B : ℤ) * (((B : ℤ) - 1) * Nat.repunit B m) := by ring
        _ = (B : ℤ) * ((B : ℤ) ^ m - 1) := by rw [hrz]
    rw [hDz, hcz, pow_succ]
    calc ((B : ℤ) - 1) * (((b : ℤ) * B + ((B : ℤ) - 1) * ((B : ℤ) - d')) * (B : ℤ) ^ m -
            (b : ℤ) * ((b : ℤ) * ((B : ℤ) * Nat.repunit B m) - B + d'))
        = ((B : ℤ) - 1) * ((b : ℤ) * B + ((B : ℤ) - 1) * ((B : ℤ) - d')) * (B : ℤ) ^ m -
            (b : ℤ) ^ 2 * (((B : ℤ) - 1) * ((B : ℤ) * Nat.repunit B m)) +
            (b : ℤ) * ((B : ℤ) - 1) * ((B : ℤ) - d') := by ring
      _ = ((B : ℤ) - 1) * ((b : ℤ) * B + ((B : ℤ) - 1) * ((B : ℤ) - d')) * (B : ℤ) ^ m -
            (b : ℤ) ^ 2 * ((B : ℤ) * ((B : ℤ) ^ m - 1)) +
            (b : ℤ) * ((B : ℤ) - 1) * ((B : ℤ) - d') := by rw [hBm]
      _ = (b : ℤ) * ((B : ℤ) ^ m * B) * (((B : ℤ) - 1) - b) +
            ((B : ℤ) - 1) ^ 2 * ((B : ℤ) - d') * (B : ℤ) ^ m +
            (b : ℤ) ^ 2 * B + (b : ℤ) * ((B : ℤ) - 1) * ((B : ℤ) - d') := by ring
  have hterm1 : (0 : ℤ) ≤ (b : ℤ) * (B : ℤ) ^ (m + 1) * (((B : ℤ) - 1) - b) := by
    have hb_le : (b : ℤ) ≤ (B : ℤ) - 1 := by
      have h1 : (b : ℤ) + 1 ≤ B := by exact_mod_cast hb
      linarith
    positivity
  have hterm2 : (0 : ℤ) < ((B : ℤ) - 1) ^ 2 * ((B : ℤ) - d') * (B : ℤ) ^ m := by
    have hd'_lt : (d' : ℤ) < B := by exact_mod_cast hd'
    have h1 : (0 : ℤ) < (B : ℤ) - d' := by linarith
    positivity
  have hterm3 : (0 : ℤ) ≤ (b : ℤ) ^ 2 * B := by positivity
  have hterm4 : (0 : ℤ) ≤ (b : ℤ) * ((B : ℤ) - 1) * ((B : ℤ) - d') := by
    have hd'_lt : (d' : ℤ) < B := by exact_mod_cast hd'
    have h1 : (0 : ℤ) ≤ (B : ℤ) - d' := by linarith
    positivity
  have hstrict : (b : ℤ) * c < (D : ℤ) * (B : ℤ) ^ m := by
    have hprod_pos : (0 : ℤ) < ((B : ℤ) - 1) * ((D : ℤ) * (B : ℤ) ^ m - (b : ℤ) * c) := by
      linarith
    have hsub_pos : (0 : ℤ) < (D : ℤ) * (B : ℤ) ^ m - (b : ℤ) * c :=
      pos_of_mul_pos_right hprod_pos hBz_pos.le
    linarith
  nlinarith

-- In the carry case `d' + q ≥ B`, equating digits of `b * B ^ m + (c' + 1)` and
-- `(c' + 1) * B + (r + 1)` yields `c' + 1 = b * Nat.repunit B m`, contradicting `B ^ m ≤ a`.
private lemma last_block_carry_contradiction {B m a b c c' q d' : ℕ} (hB : 2 ≤ B) (hm1 : 1 ≤ m)
    (hb0 : 0 < b) (hb : b < B) (hq_lt : q < B) (hd'_lt : d' < B)
    (ha_ge : B ^ m ≤ a) (hc_decomp : c = c' * B + d') (hc'_lt : c' < B ^ m)
    (had : a * (q * B + d') = b * c) (hsum' : b * B ^ m + c' = c' * B + (d' + q))
    (hnocarry : ¬ d' + q < B) : False := by
  set r := (d' + q) - B
  have hdq_eq : d' + q = B + r := by omega
  have hr_lt : r < B - 1 := by omega
  have hpow_ge : 1 ≤ B ^ m := Nat.one_le_pow m B (by omega)
  have hc'1_lt : c' + 1 < B ^ m := by
    have hne : c' ≠ B ^ m - 1 := by
      intro hbad
      obtain ⟨u, hu⟩ := dvd_pow_self B (by omega : m ≠ 0)
      have hupos : 1 ≤ u := by nlinarith
      have hBu : 1 ≤ B * u := Nat.mul_pos (by omega) hupos
      have hc'_mod : c' % B = B - 1 := by
        rw [hbad, hu, show B * u - 1 = (B - 1) + B * (u - 1) by
          zify [hupos, hBu, show 1 ≤ B by omega]; ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      have hmod_eq := congrArg (· % B) hsum'
      have hlhs : (b * B ^ m + c') % B = c' % B := by
        obtain ⟨v, hv⟩ := dvd_pow_self B (by omega : m ≠ 0)
        rw [hv, show b * (B * v) + c' = c' + B * (b * v) by ring, Nat.add_mul_mod_self_left]
      have hrhs : (c' * B + (d' + q)) % B = r := by
        rw [hdq_eq, show c' * B + (B + r) = r + B * (c' + 1) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hlhs, hrhs] at hmod_eq
      omega
    omega
  have hsum1 : b * B ^ m + (c' + 1) = (c' + 1) * B + (r + 1) := by linarith
  have hlen1 : (Nat.digitsAppend B m (c' + 1) ++ [b]).length = m + 1 := by
    rw [List.length_append, Nat.length_digitsAppend hB m hc'1_lt, List.length_singleton]
  have hlen2 : ((r + 1) :: Nat.digitsAppend B m (c' + 1)).length = m + 1 := by
    rw [List.length_cons, Nat.length_digitsAppend hB m hc'1_lt]
  have hw1 : ∀ x ∈ Nat.digitsAppend B m (c' + 1) ++ [b], x < B := by
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Nat.lt_of_mem_digitsAppend hB m x hx
    · exact hb
  have hw2 : ∀ x ∈ (r + 1) :: Nat.digitsAppend B m (c' + 1), x < B := by
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact Nat.lt_of_mem_digitsAppend hB m x hx
  have hlist :
      Nat.digitsAppend B m (c' + 1) ++ [b] = (r + 1) :: Nat.digitsAppend B m (c' + 1) := by
    apply Nat.ofDigits_inj_of_len_eq (by omega) (hlen1.trans hlen2.symm) hw1 hw2
    rw [ofDigits_digitsAppend_append_singleton' hB hc'1_lt,
      ofDigits_digitsAppend_add_one' hB hc'1_lt, hsum1]
  rcases list_append_singleton_eq_cons' hlist with ⟨hL, hbr⟩
  have hc'1_rep : c' + 1 = b * Nat.repunit B m := by
    have hof := congrArg (Nat.ofDigits B) hL
    rw [(Nat.setInvOn_digitsAppend_ofDigits hB m).2 hc'1_lt,
      Nat.length_digitsAppend hB m hc'1_lt, Nat.ofDigits_replicate, ← hbr] at hof
    exact hof
  have hc_form : c = b * (B * Nat.repunit B m) - B + d' := by
    have hle_b : B ≤ b * (B * Nat.repunit B m) := by
      have h1 : 1 ≤ Nat.repunit B m := Nat.repunit_pos B hm1
      have h2 : 1 ≤ B * Nat.repunit B m := Nat.mul_pos (by omega) h1
      nlinarith
    zify [hle_b]
    have hz1 : (c' : ℤ) + 1 = (b : ℤ) * Nat.repunit B m := by exact_mod_cast hc'1_rep
    have hcz : (c : ℤ) = (c' : ℤ) * B + d' := by exact_mod_cast hc_decomp
    nlinarith
  have hd_form : q * B + d' = b * B + (B - 1) * (B - d') := by
    have hB1 : 1 ≤ B := by omega
    zify [hB1, hd'_lt.le]
    have hdqz : (d' : ℤ) + q = B + r := by exact_mod_cast hdq_eq
    have hbrz : (b : ℤ) = (r : ℤ) + 1 := by exact_mod_cast hbr
    calc (q : ℤ) * B + d'
        = ((d' : ℤ) + q) * B - ((B : ℤ) - 1) * d' := by ring
      _ = ((B : ℤ) + r) * B - ((B : ℤ) - 1) * d' := by rw [hdqz]
      _ = ((B : ℤ) + ((b : ℤ) - 1)) * B - ((B : ℤ) - 1) * d' := by
          have : (r : ℤ) = (b : ℤ) - 1 := by linarith [hbrz]
          rw [this]
      _ = (b : ℤ) * B + ((B : ℤ) - 1) * ((B : ℤ) - d') := by ring
  rw [hd_form] at had
  exact impossible_carry_ratio hB hm1 hb0 hb hd'_lt ha_ge hc_form had

private lemma last_block_step_analysis {B m a b c q d' : ℕ} (hB : 2 ≤ B) (hm1 : 1 ≤ m)
    (hb0 : 0 < b) (hb : b < B) (hq_pos : 1 ≤ q) (hq_lt : q < B) (hd'_lt : d' < B)
    (ha_ge : B ^ m ≤ a) (hc_lt : c < B ^ (m + 1)) (hck_eq : c % B = d')
    (had : a * (q * B + d') = b * c)
    (hsum : b * B ^ (m + 1) + c = c * B + (q * B + d')) :
    d' < b ∧ c / B = b * Nat.repunit B m := by
  set c' := c / B
  have hc_decomp : c = c' * B + d' := by
    rw [← hck_eq, Nat.mul_comm]
    exact (Nat.div_add_mod c B).symm
  have hc'_lt : c' < B ^ m := by
    rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
    exact hc_lt
  have hsum' : b * B ^ m + c' = c' * B + (d' + q) := by
    have hmul : (b * B ^ m + c') * B + d' = (c' * B + (d' + q)) * B + d' := by
      calc (b * B ^ m + c') * B + d'
          = b * (B ^ m * B) + (c' * B + d') := by ring
        _ = b * B ^ (m + 1) + c := by rw [← pow_succ, ← hc_decomp]
        _ = c * B + (q * B + d') := hsum
        _ = (c' * B + d') * B + (q * B + d') := by rw [hc_decomp]
        _ = (c' * B + (d' + q)) * B + d' := by ring
    have hmul' : (b * B ^ m + c') * B = (c' * B + (d' + q)) * B := by omega
    exact Nat.mul_right_cancel (by omega : 0 < B) hmul'
  by_cases hcarry : d' + q < B
  · have hlen1 : (Nat.digitsAppend B m c' ++ [b]).length = m + 1 := by
      rw [List.length_append, Nat.length_digitsAppend hB m hc'_lt, List.length_singleton]
    have hlen2 : ((d' + q) :: Nat.digitsAppend B m c').length = m + 1 := by
      rw [List.length_cons, Nat.length_digitsAppend hB m hc'_lt]
    have hw1 : ∀ x ∈ Nat.digitsAppend B m c' ++ [b], x < B := by
      intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Nat.lt_of_mem_digitsAppend hB m x hx
      · exact hb
    have hw2 : ∀ x ∈ (d' + q) :: Nat.digitsAppend B m c', x < B := by
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hcarry
      · exact Nat.lt_of_mem_digitsAppend hB m x hx
    have hlist :
        Nat.digitsAppend B m c' ++ [b] = (d' + q) :: Nat.digitsAppend B m c' := by
      apply Nat.ofDigits_inj_of_len_eq (by omega) (hlen1.trans hlen2.symm) hw1 hw2
      rw [ofDigits_digitsAppend_append_singleton' hB hc'_lt,
        ofDigits_digitsAppend_add_one' hB hc'_lt, hsum']
    rcases list_append_singleton_eq_cons' hlist with ⟨hL, hbd⟩
    have hc'_rep : c' = b * Nat.repunit B m := by
      have hof := congrArg (Nat.ofDigits B) hL
      rw [(Nat.setInvOn_digitsAppend_ofDigits hB m).2 hc'_lt,
        Nat.length_digitsAppend hB m hc'_lt, Nat.ofDigits_replicate, ← hbd] at hof
      exact hof
    exact ⟨by linarith [hbd, hq_pos], hc'_rep⟩
  · exact False.elim (last_block_carry_contradiction hB hm1 hb0 hb hq_lt hd'_lt ha_ge
      hc_decomp hc'_lt had hsum' hcarry)

/-- For every diagonal `HasPropPStar B k k a b c` solution, the trailing block `c` satisfies
`c % B < b` and `blockDigit B k c i = b` for all `i.val ≠ k - 1`. -/
theorem last_block_digits {B k a b c : ℕ} (h : HasPropPStar B k k a b c) :
    c % B < b ∧ ∀ i : Fin k, i.val ≠ k - 1 → blockDigit B k c i = b := by
  have hB : 2 ≤ B := h.two_le_base
  have hk1 : 1 ≤ k := h.one_le_k
  obtain ⟨hdvd, hd_ge, hd_sub⟩ := trivial_ratio_ge_base h
  set d := (b * c) / a
  have had : a * d = b * c := Nat.mul_div_cancel' hdvd
  have hd_lt_sq : d < B ^ 2 := by
    have hpowk : B ^ k = B * B ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
    have hmul : d * B ^ (k - 1) < B ^ 2 * B ^ (k - 1) := by
      calc d * B ^ (k - 1) ≤ d * a := Nat.mul_le_mul_left d h.base_pow_le_a
        _ = a * d := Nat.mul_comm d a
        _ = b * c := had
        _ < B * c := Nat.mul_lt_mul_of_pos_right h.b_lt h.c_pos
        _ < B * B ^ k := Nat.mul_lt_mul_of_pos_left h.c_lt (by omega)
        _ = B ^ 2 * B ^ (k - 1) := by rw [hpowk, sq, mul_assoc]
    exact Nat.lt_of_mul_lt_mul_right hmul
  set q := d / B
  set d' := d % B
  have hd_decomp : d = q * B + d' := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod d B).symm
  have hq_pos : 1 ≤ q := Nat.div_pos hd_ge (by omega)
  have hq_lt : q < B := by
    rw [Nat.div_lt_iff_lt_mul (by omega), ← sq]
    exact hd_lt_sq
  have hd'_lt : d' < B := Nat.mod_lt d (by omega)
  have hBc_le : B * c ≤ b * B ^ k + c := by
    have hmul : a * (B * c) ≤ a * (b * B ^ k + c) := by
      have : 0 ≤ b * c := Nat.zero_le _
      nlinarith [h.eqn]
    exact Nat.le_of_mul_le_mul_left hmul h.a_pos
  have hsum : b * B ^ k + c = c * B + (q * B + d') := by
    zify [hBc_le] at hd_sub
    linarith
  have hck_eq : c % B = d' := by
    have hmod := congrArg (· % B) hsum
    have hpow_dvd : B ∣ B ^ k := dvd_pow_self B (by omega : k ≠ 0)
    have hlhs : (b * B ^ k + c) % B = c % B := by
      obtain ⟨u, hu⟩ := hpow_dvd
      rw [hu, show b * (B * u) + c = c + B * (b * u) by ring, Nat.add_mul_mod_self_left]
    have hrhs : (c * B + (q * B + d')) % B = d' := by
      rw [show c * B + (q * B + d') = d' + B * (c + q) by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hd'_lt]
    rw [hlhs, hrhs] at hmod
    exact hmod
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hc_lt : c < B := by simpa using h.c_lt
    have hc_eq_d' : c = d' := by rw [← Nat.mod_eq_of_lt hc_lt, hck_eq]
    have hb_eq : b = d' + q := by
      simp only [pow_one] at hsum
      rw [hc_eq_d'] at hsum
      have : b * B = (d' + q) * B := by linarith
      exact Nat.mul_right_cancel (by omega : 0 < B) this
    refine ⟨by omega, fun i hi ↦ ?_⟩
    exfalso
    exact hi (by omega)
  · set m := k - 1
    have hm1 : 1 ≤ m := by omega
    have hk_eq : k = m + 1 := by omega
    have ha_ge : B ^ m ≤ a := by
      have h1 := h.base_pow_le_a
      rwa [hk_eq, Nat.add_sub_cancel] at h1
    have hc_lt : c < B ^ (m + 1) := by simpa [hk_eq] using h.c_lt
    have had' : a * (q * B + d') = b * c := by rwa [← hd_decomp]
    have hsum' : b * B ^ (m + 1) + c = c * B + (q * B + d') := by simpa [hk_eq] using hsum
    obtain ⟨hd'_lt_b, hc'_rep⟩ :=
      last_block_step_analysis hB hm1 h.b_pos h.b_lt hq_pos hq_lt hd'_lt ha_ge hc_lt hck_eq
        had' hsum'
    refine ⟨by omega, fun i hi ↦ ?_⟩
    have hi_lt : i.val < m := by omega
    have hdig := blockDigit_div_base (B := B) (m := m) (x := c) ⟨i.val, hi_lt⟩
    have hcast : blockDigit B (m + 1) c ⟨i.val, Nat.lt_succ_of_lt hi_lt⟩ =
        blockDigit B k c i := by
      simp [blockDigit_def, hk_eq]
    rw [← hcast, ← hdig]
    change blockDigit B m (c / B) ⟨i.val, hi_lt⟩ = b
    rw [hc'_rep]
    exact blockDigit_mul_repunit hB h.b_lt ⟨i.val, hi_lt⟩

/-- Digit-indexed version of `last_block_digits`: `c_k < b` and `c_i = b` for `i < k - 1`. -/
theorem last_block_blockDigits {B k a b c : ℕ} (h : HasPropPStar B k k a b c) :
    blockDigit B k c ⟨k - 1, Nat.sub_lt h.one_le_k Nat.one_pos⟩ < b ∧
      ∀ i : Fin k, i.val ≠ k - 1 → blockDigit B k c i = b := by
  rw [blockDigit_last h.one_le_k]
  exact last_block_digits h

/-- Closed-form expressions for `a` and `c` of any `HasPropPStar B k k a b c` solution in terms of
`M = (B ^ k - B) / (B - 1)`, `ck = c % B`, and `D = b * B - (B - 1) * ck`. -/
theorem blocks_closed_form {B k a b c : ℕ} (h : HasPropPStar B k k a b c) :
    let M := (B ^ k - B) / (B - 1)
    let ck := c % B
    let D := b * B - (B - 1) * ck
    0 < D ∧
    c = b * M + ck ∧
    D ∣ b * ck * B ^ (k - 1) ∧
    a = b * Nat.repunit B (k - 1) + (b * ck * B ^ (k - 1)) / D := by
  have hB : 2 ≤ B := h.two_le_base
  have hk1 : 1 ≤ k := h.one_le_k
  have hB1 : 1 ≤ B := by omega
  have hB_sub_pos : 0 < B - 1 := by omega
  set M := (B ^ k - B) / (B - 1)
  set ck := c % B
  set D := b * B - (B - 1) * ck
  obtain ⟨hck_lt, hdigits⟩ := last_block_digits h
  have hD_pos : 0 < D := by
    dsimp [D]
    have hmul : (B - 1) * ck < b * B := by
      calc (B - 1) * ck < (B - 1) * b := Nat.mul_lt_mul_of_pos_left hck_lt hB_sub_pos
        _ ≤ B * b := Nat.mul_le_mul_right b (Nat.sub_le _ _)
        _ = b * B := Nat.mul_comm _ _
    omega
  have hpow : B ^ k = B * B ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
  have hpow_ge : 1 ≤ B ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have hpowz : (B : ℤ) ^ k = (B : ℤ) * (B : ℤ) ^ (k - 1) := by exact_mod_cast hpow
  have hrep : (B - 1) * Nat.repunit B (k - 1) = B ^ (k - 1) - 1 :=
    Nat.sub_one_mul_repunit B (k - 1)
  have hrz : ((B : ℤ) - 1) * Nat.repunit B (k - 1) = (B : ℤ) ^ (k - 1) - 1 := by
    zify [hB1, hpow_ge] at hrep
    exact hrep
  have hM_eq : M = B * Nat.repunit B (k - 1) := by
    dsimp [M]
    have hnum : B ^ k - B = (B * Nat.repunit B (k - 1)) * (B - 1) := by
      zify [hB1, show B ≤ B ^ k by rw [hpow]; exact Nat.le_mul_of_pos_right B hpow_ge]
      rw [hpowz]
      calc (B : ℤ) * (B : ℤ) ^ (k - 1) - B
          = (B : ℤ) * ((B : ℤ) ^ (k - 1) - 1) := by ring
        _ = (B : ℤ) * (((B : ℤ) - 1) * Nat.repunit B (k - 1)) := by rw [← hrz]
        _ = (B : ℤ) * Nat.repunit B (k - 1) * ((B : ℤ) - 1) := by ring
    rw [hnum, Nat.mul_div_cancel _ hB_sub_pos]
  have hc_eq : c = b * M + ck := by
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hc_lt : c < B := by simpa using h.c_lt
      simp [hM_eq, ck, Nat.mod_eq_of_lt hc_lt]
    · set m := k - 1
      have hk_eq : k = m + 1 := by omega
      have hc'_lt : c / B < B ^ m := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ, ← hk_eq]
        exact h.c_lt
      have hc'_eq : c / B = b * Nat.repunit B m := by
        rw [eq_mul_repunit_iff_forall_blockDigit hB hc'_lt h.b_lt]
        intro j
        have hdig := blockDigit_div_base (B := B) (m := m) (x := c) j
        have hcast : blockDigit B (m + 1) c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ =
            blockDigit B k c ⟨j.val, by omega⟩ := by
          simp [blockDigit_def, hk_eq]
        rw [hdig, hcast]
        exact hdigits ⟨j.val, by omega⟩ (by dsimp; omega)
      calc c = B * (c / B) + c % B := (Nat.div_add_mod c B).symm
        _ = (c / B) * B + ck := by ring
        _ = (b * Nat.repunit B m) * B + ck := by rw [hc'_eq]
        _ = b * M + ck := by rw [hM_eq]; ring
  have hle_D : (B - 1) * ck ≤ b * B := by
    have : (B - 1) * ck ≤ B * b := Nat.mul_le_mul (Nat.sub_le _ _) hck_lt.le
    linarith
  have hDz : (D : ℤ) = (b : ℤ) * B - ((B : ℤ) - 1) * ck := by
    dsimp [D]; zify [hB1, hle_D]
  have hcz : (c : ℤ) = (b : ℤ) * ((B : ℤ) * Nat.repunit B (k - 1)) + ck := by
    rw [hc_eq, hM_eq]; push_cast; ring
  have hden_eq : b * B ^ k - (B - 1) * c = D := by
    have hle_c : (B - 1) * c ≤ b * B ^ k := by
      zify [hB1]
      rw [hcz, hpowz]
      have h1 : ((B : ℤ) - 1) * ((b : ℤ) * ((B : ℤ) * Nat.repunit B (k - 1)) + ck) =
          (b : ℤ) * (B : ℤ) * (((B : ℤ) - 1) * Nat.repunit B (k - 1)) +
            ((B : ℤ) - 1) * ck := by ring
      rw [h1, hrz]
      have h2 : ((B : ℤ) - 1) * ck ≤ (b : ℤ) * B := by exact_mod_cast hle_D
      linarith [show (0 : ℤ) ≤ b * ck by positivity]
    zify [hB1, hle_c]
    rw [hDz, hcz, hpowz]
    have h1 : ((B : ℤ) - 1) * ((b : ℤ) * ((B : ℤ) * Nat.repunit B (k - 1)) + ck) =
        (b : ℤ) * (B : ℤ) * (((B : ℤ) - 1) * Nat.repunit B (k - 1)) +
          ((B : ℤ) - 1) * ck := by ring
    rw [h1, hrz]
    ring
  have haD : a * D = b * c := by
    rw [← hden_eq]
    have hle_c : (B - 1) * c ≤ b * B ^ k := by
      have hmul : a * ((B - 1) * c) ≤ a * (b * B ^ k) := by
        have h1 : a * B * c + b * c = a * b * B ^ k + a * c := by linarith [h.eqn]
        have h2 : a * ((B - 1) * c) + a * c = a * (B * c) := by
          zify [hB1]; ring
        nlinarith [Nat.zero_le (b * c)]
      exact Nat.le_of_mul_le_mul_left hmul h.a_pos
    zify [hB1, hle_c]
    have heqn : ((a : ℤ) * B + b) * c = a * (b * (B : ℤ) ^ k + c) := by exact_mod_cast h.eqn
    linarith
  have had_split : a * D = (b * Nat.repunit B (k - 1)) * D + b * ck * B ^ (k - 1) := by
    zify at haD ⊢
    rw [haD, hDz, hcz]
    calc (b : ℤ) * ((b : ℤ) * ((B : ℤ) * Nat.repunit B (k - 1)) + ck)
        = (b : ℤ) * Nat.repunit B (k - 1) * ((b : ℤ) * B - ((B : ℤ) - 1) * ck) +
            (b : ℤ) * ck * (((B : ℤ) - 1) * Nat.repunit B (k - 1) + 1) := by ring
      _ = (b : ℤ) * Nat.repunit B (k - 1) * ((b : ℤ) * B - ((B : ℤ) - 1) * ck) +
            (b : ℤ) * ck * (B : ℤ) ^ (k - 1) := by rw [hrz]; ring
  have hdvd_D : D ∣ b * ck * B ^ (k - 1) := by
    have hsub : b * ck * B ^ (k - 1) = D * (a - b * Nat.repunit B (k - 1)) := by
      have hle_a : (b * Nat.repunit B (k - 1)) * D ≤ a * D := by omega
      have hle_a' : b * Nat.repunit B (k - 1) ≤ a := Nat.le_of_mul_le_mul_right hle_a hD_pos
      zify [hle_a']
      linarith
    exact ⟨a - b * Nat.repunit B (k - 1), hsub⟩
  have ha_eq : a = b * Nat.repunit B (k - 1) + (b * ck * B ^ (k - 1)) / D := by
    have hmul : a * D = (b * Nat.repunit B (k - 1) + (b * ck * B ^ (k - 1)) / D) * D := by
      rw [Nat.add_mul, Nat.div_mul_cancel hdvd_D]
      exact had_split
    exact Nat.mul_right_cancel hD_pos hmul
  exact ⟨hD_pos, hc_eq, hdvd_D, ha_eq⟩

/-- Rational closed-form expressions for `a` and `c` of any `HasPropPStar B k k a b c` solution:
`a = b * M / B + b * ck * B ^ (k - 1) / (b * B - (B - 1) * ck)` and `c = b * M + ck`. -/
theorem blocks_closed_form_rat {B k a b c : ℕ} (h : HasPropPStar B k k a b c) :
    let M : ℚ := ((B : ℚ) ^ k - B) / (B - 1)
    let ck : ℚ := (c % B : ℕ)
    (a : ℚ) = (b : ℚ) * M / B + (b * ck * (B : ℚ) ^ (k - 1)) / (b * B - (B - 1) * ck) ∧
    (c : ℚ) = (b : ℚ) * M + ck := by
  have hB : 2 ≤ B := h.two_le_base
  have hk1 : 1 ≤ k := h.one_le_k
  have hB1 : 1 ≤ B := by omega
  obtain ⟨hD_pos, hc_eq, hdvd_D, ha_eq⟩ := blocks_closed_form h
  set ckN := c % B
  set DN := b * B - (B - 1) * ckN
  have hpow : B ^ k = B * B ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
  have hpow_ge : 1 ≤ B ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have hpowz : (B : ℤ) ^ k = (B : ℤ) * (B : ℤ) ^ (k - 1) := by exact_mod_cast hpow
  have hpowq : (B : ℚ) ^ k = (B : ℚ) * (B : ℚ) ^ (k - 1) := by exact_mod_cast hpow
  have hrep : (B - 1) * Nat.repunit B (k - 1) = B ^ (k - 1) - 1 :=
    Nat.sub_one_mul_repunit B (k - 1)
  have hrz : ((B : ℤ) - 1) * Nat.repunit B (k - 1) = (B : ℤ) ^ (k - 1) - 1 := by
    zify [hB1, hpow_ge] at hrep
    exact hrep
  have hrq : ((B : ℚ) - 1) * Nat.repunit B (k - 1) = (B : ℚ) ^ (k - 1) - 1 := by
    exact_mod_cast hrz
  have hB_ne : (B : ℚ) ≠ 0 := by positivity
  have hBm1_ne : (B : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ B := by exact_mod_cast hB
    linarith
  have hle_D : (B - 1) * ckN ≤ b * B := by
    obtain ⟨hck_lt, _⟩ := last_block_digits h
    have : (B - 1) * ckN ≤ B * b := Nat.mul_le_mul (Nat.sub_le _ _) hck_lt.le
    linarith
  have hDzZ : (DN : ℤ) = (b : ℤ) * B - ((B : ℤ) - 1) * ckN := by
    dsimp [DN]; zify [hB1, hle_D]
  have hDz : (DN : ℚ) = (b : ℚ) * B - ((B : ℚ) - 1) * ckN := by exact_mod_cast hDzZ
  have hD_ne : (b : ℚ) * B - ((B : ℚ) - 1) * ckN ≠ 0 := by
    rw [← hDz]
    exact Nat.cast_ne_zero.mpr hD_pos.ne'
  have hM_val : (((B ^ k - B) / (B - 1) : ℕ) : ℚ) = ((B : ℚ) ^ k - B) / (B - 1) := by
    have hnum : B ^ k - B = (B * Nat.repunit B (k - 1)) * (B - 1) := by
      zify [hB1, show B ≤ B ^ k by rw [hpow]; exact Nat.le_mul_of_pos_right B hpow_ge]
      rw [hpowz]
      calc (B : ℤ) * (B : ℤ) ^ (k - 1) - B
          = (B : ℤ) * ((B : ℤ) ^ (k - 1) - 1) := by ring
        _ = (B : ℤ) * (((B : ℤ) - 1) * Nat.repunit B (k - 1)) := by rw [← hrz]
        _ = (B : ℤ) * Nat.repunit B (k - 1) * ((B : ℤ) - 1) := by ring
    rw [hnum, Nat.mul_div_cancel _ (by omega : 0 < B - 1)]
    push_cast
    rw [eq_div_iff hBm1_ne, hpowq]
    calc (B : ℚ) * Nat.repunit B (k - 1) * ((B : ℚ) - 1)
        = (B : ℚ) * (((B : ℚ) - 1) * Nat.repunit B (k - 1)) := by ring
      _ = (B : ℚ) * ((B : ℚ) ^ (k - 1) - 1) := by rw [hrq]
      _ = (B : ℚ) * (B : ℚ) ^ (k - 1) - B := by ring
  change (a : ℚ) = (b : ℚ) * (((B : ℚ) ^ k - B) / (B - 1)) / B +
      (b * (ckN : ℚ) * (B : ℚ) ^ (k - 1)) / (b * B - (B - 1) * (ckN : ℚ)) ∧
    (c : ℚ) = (b : ℚ) * (((B : ℚ) ^ k - B) / (B - 1)) + (ckN : ℚ)
  refine ⟨?_, ?_⟩
  · have ha_q : (a : ℚ) = (b : ℚ) * Nat.repunit B (k - 1) +
        ((b : ℚ) * ckN * (B : ℚ) ^ (k - 1)) / (DN : ℚ) := by
      have hdiv : (((b * ckN * B ^ (k - 1)) / DN : ℕ) : ℚ) =
          ((b * ckN * B ^ (k - 1) : ℕ) : ℚ) / (DN : ℚ) := by
        rw [eq_div_iff (Nat.cast_ne_zero.mpr hD_pos.ne'), ← Nat.cast_mul,
          Nat.div_mul_cancel hdvd_D]
      rw [ha_eq, Nat.cast_add, Nat.cast_mul, hdiv]
      push_cast; ring
    rw [ha_q, hDz]
    field_simp
    rw [hpowq]
    calc (b : ℚ) * B * ((B : ℚ) - 1) *
          ((Nat.repunit B (k - 1) : ℚ) + (ckN : ℚ) * (B : ℚ) ^ (k - 1) /
            ((b : ℚ) * B - (ckN : ℚ) * ((B : ℚ) - 1)))
        = (b : ℚ) * B * (((B : ℚ) - 1) * Nat.repunit B (k - 1)) +
            (b : ℚ) * ((ckN : ℚ) * (B : ℚ) ^ (k - 1) * B * ((B : ℚ) - 1) /
              ((b : ℚ) * B - (ckN : ℚ) * ((B : ℚ) - 1))) := by ring
      _ = (b : ℚ) * B * ((B : ℚ) ^ (k - 1) - 1) +
            (b : ℚ) * ((ckN : ℚ) * (B : ℚ) ^ (k - 1) * B * ((B : ℚ) - 1) /
              ((b : ℚ) * B - (ckN : ℚ) * ((B : ℚ) - 1))) := by rw [hrq]
      _ = (b : ℚ) * ((B : ℚ) * (B : ℚ) ^ (k - 1) - B +
            (ckN : ℚ) * (B : ℚ) ^ (k - 1) * B * ((B : ℚ) - 1) /
              ((b : ℚ) * B - (ckN : ℚ) * ((B : ℚ) - 1))) := by ring
  · rw [← hM_val]
    exact_mod_cast hc_eq

private lemma base_dvd_last_digits_prod {B k a b c : ℕ} (h : HasPropPStar B k k a b c) :
    (B : ℤ) ∣ ((a % B : ℕ) - (b : ℤ)) * (c % B : ℕ) := by
  have hk1 : 1 ≤ k := h.one_le_k
  have heqn : ((a : ℤ) * B + b) * c = a * (b * (B : ℤ) ^ k + c) := by exact_mod_cast h.eqn
  have hpow : (B : ℤ) ^ k = (B : ℤ) ^ (k - 1) * B := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  have hdvd1 : (B : ℤ) ∣ ((a : ℤ) - b) * c := by
    refine ⟨(a : ℤ) * c - a * b * (B : ℤ) ^ (k - 1), ?_⟩
    rw [hpow] at heqn
    linarith
  have ha : (a : ℤ) = B * (a / B) + (a % B : ℕ) := by exact_mod_cast (Nat.div_add_mod a B).symm
  have hc : (c : ℤ) = B * (c / B) + (c % B : ℕ) := by exact_mod_cast (Nat.div_add_mod c B).symm
  have hdiff :
      ((a : ℤ) - b) * c - ((a % B : ℕ) - (b : ℤ)) * (c % B : ℕ) =
        (B : ℤ) * ((a / B) * c + ((a % B : ℕ) - b) * (c / B)) := by
    calc ((a : ℤ) - b) * c - ((a % B : ℕ) - (b : ℤ)) * (c % B : ℕ)
        = ((B * (a / B) + (a % B : ℕ) : ℤ) - b) * (B * (c / B) + (c % B : ℕ)) -
            ((a % B : ℕ) - (b : ℤ)) * (c % B : ℕ) := by
          conv_lhs => lhs; rw [ha, hc]
      _ = (B : ℤ) * ((a / B) * (B * (c / B) + (c % B : ℕ)) +
            ((a % B : ℕ) - b) * (c / B)) := by ring
      _ = (B : ℤ) * ((a / B) * c + ((a % B : ℕ) - b) * (c / B)) := by rw [← hc]
  obtain ⟨u, hu⟩ := hdvd1
  refine ⟨u - ((a / B) * c + ((a % B : ℕ) - b) * (c / B)), ?_⟩
  linarith

/-- For any diagonal `HasPropPStar B k k a b c` solution, `1 < Nat.gcd (c % B) B`, and if
`a % B ≠ b`, then `1 < Int.gcd ((a % B : ℤ) - b) B`. -/
theorem gcds_of_hasPropPStar {B k a b c : ℕ} (h : HasPropPStar B k k a b c) :
    1 < Nat.gcd (c % B) B ∧ (a % B ≠ b → 1 < Int.gcd ((a % B : ℤ) - b) B) := by
  have hB : 2 ≤ B := h.two_le_base
  have hB0 : B ≠ 0 := by omega
  have hpart2 : ∀ {k' a' c' : ℕ}, HasPropPStar B k' k' a' b c' → a' % B ≠ b →
      1 < Int.gcd ((a' % B : ℤ) - b) B := by
    intro k' a' c' h' _
    have hdvdZ := base_dvd_last_digits_prod h'
    have hdvdN : B ∣ ((a' % B : ℕ) - (b : ℤ)).natAbs * (c' % B) := by
      have h1 : (B : ℤ) ∣ (((a' % B : ℕ) - (b : ℤ)) * (c' % B : ℕ)).natAbs :=
        Int.dvd_natAbs.mpr hdvdZ
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact Int.ofNat_dvd.mp h1
    have hck_pos : 0 < c' % B := Nat.pos_of_ne_zero (last_digit_ne_zero h')
    have hck_lt : c' % B < B := Nat.mod_lt c' (by omega)
    have hnot_dvd : ¬ B ∣ c' % B := Nat.not_dvd_of_pos_of_lt hck_pos hck_lt
    have hnot_cop : ¬ Nat.Coprime B ((a' % B : ℕ) - (b : ℤ)).natAbs := by
      intro hcop
      exact hnot_dvd (hcop.dvd_of_dvd_mul_left hdvdN)
    have hgcd_ne1 : Nat.gcd ((a' % B : ℕ) - (b : ℤ)).natAbs B ≠ 1 := by
      intro h1
      exact hnot_cop (Nat.coprime_comm.mp h1)
    have hgcd_ne0 : Nat.gcd ((a' % B : ℕ) - (b : ℤ)).natAbs B ≠ 0 :=
      mt Nat.gcd_eq_zero_iff.mp (by omega)
    change 1 < Nat.gcd ((a' % B : ℕ) - (b : ℤ)).natAbs B
    omega
  refine ⟨?_, hpart2 h⟩
  have hk1 : 1 ≤ k := h.one_le_k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
  have hm_eq : 1 + m = m + 1 := Nat.add_comm 1 m
  rw [hm_eq] at h
  induction m generalizing a c with
  | zero =>
    simp only [Nat.zero_add] at h
    have ha_lt : a < B := by simpa using h.a_lt
    have hc_lt : c < B := by simpa using h.c_lt
    have ha_mod : a % B = a := Nat.mod_eq_of_lt ha_lt
    have hc_mod : c % B = c := Nat.mod_eq_of_lt hc_lt
    rw [hc_mod]
    have hgcd_ne0 : Nat.gcd c B ≠ 0 := mt Nat.gcd_eq_zero_iff.mp (by omega)
    by_contra hle1
    have hcop : Nat.Coprime B c := Nat.coprime_comm.mp (by omega)
    have hdvdZ := base_dvd_last_digits_prod h
    rw [ha_mod, hc_mod] at hdvdZ
    have hdvdN : B ∣ ((a : ℤ) - b).natAbs * c := by
      have h1 : (B : ℤ) ∣ (((a : ℤ) - b) * (c : ℤ)).natAbs := Int.dvd_natAbs.mpr hdvdZ
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact Int.ofNat_dvd.mp h1
    have hdvd_diff : B ∣ ((a : ℤ) - b).natAbs := hcop.dvd_of_dvd_mul_right hdvdN
    have hdiff_lt : ((a : ℤ) - b).natAbs < B := by
      have ha_z : (a : ℤ) < B := by exact_mod_cast ha_lt
      have hb_z : (b : ℤ) < B := by exact_mod_cast h.b_lt
      omega
    have hdiff0 : ((a : ℤ) - b).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
    have hab : a = b := by omega
    have ha_all : ∀ i : Fin 1, blockDigit B 1 a i = b :=
      Fin.forall_fin_one.mpr (by
        rw [show (0 : Fin 1) = ⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ from rfl,
          blockDigit_last Nat.one_pos, ha_mod, hab])
    exact trivial_of_eq_or_const_of_hasPropP h.hasPropP (Or.inr (Or.inl ha_all)) h
  | succ m ih =>
    have hgcd_ne0 : Nat.gcd (c % B) B ≠ 0 := mt Nat.gcd_eq_zero_iff.mp (by omega)
    by_contra hle1
    have hcop : Nat.Coprime B (c % B) := Nat.coprime_comm.mp (by omega)
    have hdvdZ := base_dvd_last_digits_prod h
    have hdvdN : B ∣ ((a % B : ℕ) - (b : ℤ)).natAbs * (c % B) := by
      have h1 : (B : ℤ) ∣ (((a % B : ℕ) - (b : ℤ)) * (c % B : ℕ)).natAbs :=
        Int.dvd_natAbs.mpr hdvdZ
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact Int.ofNat_dvd.mp h1
    have hdvd_diff : B ∣ ((a % B : ℕ) - (b : ℤ)).natAbs := hcop.dvd_of_dvd_mul_right hdvdN
    have hdiff_lt : ((a % B : ℕ) - (b : ℤ)).natAbs < B := by
      have ha_z : ((a % B : ℕ) : ℤ) < B := by exact_mod_cast Nat.mod_lt a (by omega)
      have hb_z : (b : ℤ) < B := by exact_mod_cast h.b_lt
      omega
    have hdiff0 : ((a % B : ℕ) - (b : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
    have ha_mod : a % B = b := by omega
    have ha_decomp : a = extendLeft B (a / B) b := by
      rw [extendLeft_def, ← ha_mod, Nat.mul_comm]
      exact (Nat.div_add_mod a B).symm
    obtain ⟨_, hcdigits⟩ := last_block_digits h
    have hc_lead : blockDigit B (m + 1 + 1) c ⟨0, Nat.succ_pos _⟩ = b :=
      hcdigits ⟨0, Nat.succ_pos _⟩ (by dsimp; omega)
    have hc_div : c / B ^ (m + 1) = b := by
      rw [blockDigit_def, Nat.sub_zero, Nat.add_sub_cancel] at hc_lead
      have hdiv_lt : c / B ^ (m + 1) < B := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), ← pow_succ']
        exact h.c_lt
      rwa [Nat.mod_eq_of_lt hdiv_lt] at hc_lead
    have hc_decomp : c = extendRight B (m + 1) b (c % B ^ (m + 1)) := by
      rw [extendRight_def, ← hc_div, Nat.mul_comm]
      exact (Nat.div_add_mod c (B ^ (m + 1))).symm
    have ha'_lt : a / B < B ^ (m + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact h.a_lt
    have hc'_lt : c % B ^ (m + 1) < B ^ (m + 1) := Nat.mod_lt c (pow_pos (by omega) _)
    have h_ext : HasPropPStar B ((m + 1) + 1) ((m + 1) + 1)
        (extendLeft B (a / B) b) b (extendRight B (m + 1) b (c % B ^ (m + 1))) := by
      rwa [← ha_decomp, ← hc_decomp]
    have h_prev : HasPropPStar B (m + 1) (m + 1) (a / B) b (c % B ^ (m + 1)) :=
      (hasPropPStar_extend_iff hB (Nat.succ_pos m) (Nat.succ_pos m) ha'_lt h.b_lt hc'_lt).mpr h_ext
    have hmod_eq : (c % B ^ (m + 1)) % B = c % B := by
      have hdvdB : B ∣ B ^ (m + 1) := dvd_pow_self B (Nat.succ_ne_zero m)
      exact Nat.mod_mod_of_dvd c hdvdB
    have hih := ih h_prev
    rw [hmod_eq] at hih
    omega

/-- Digit characterization of diagonal `HasPropPStar B k k a b c` solutions:
1. `2 * a_1 < B`;
2. `b = c_1 = ... = c_{k - 1} > c_k > 1`;
3. `1 < Nat.gcd c_k B`;
4. `a_k ≠ b → 1 < Int.gcd ((a_k : ℤ) - b) B`. -/
theorem structure_theorem {B k a b c : ℕ} (h : HasPropPStar B k k a b c) :
    2 * blockDigit B k a ⟨0, h.one_le_k⟩ < B ∧
    (∀ i : Fin k, i.val ≠ k - 1 → blockDigit B k c i = b) ∧
    blockDigit B k c ⟨k - 1, Nat.sub_lt h.one_le_k Nat.one_pos⟩ < b ∧
    1 < blockDigit B k c ⟨k - 1, Nat.sub_lt h.one_le_k Nat.one_pos⟩ ∧
    1 < Nat.gcd (blockDigit B k c ⟨k - 1, Nat.sub_lt h.one_le_k Nat.one_pos⟩) B ∧
    (blockDigit B k a ⟨k - 1, Nat.sub_lt h.one_le_k Nat.one_pos⟩ ≠ b →
      1 < Int.gcd ((blockDigit B k a ⟨k - 1, Nat.sub_lt h.one_le_k Nat.one_pos⟩ : ℤ) - b) B) := by
  have ha1 := leading_digit_lt_half h
  obtain ⟨hck_lt, hci_eq⟩ := last_block_digits h
  obtain ⟨hgcd_c, hgcd_a⟩ := gcds_of_hasPropPStar h
  have hck_gt1 : 1 < c % B := by
    by_contra hle1
    have hck_le1 : c % B ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hck_le1 with h0 | h1
    · exact last_digit_ne_zero h h0
    · rw [h1, Nat.gcd_one_left] at hgcd_c
      omega
  rw [blockDigit_last h.one_le_k, blockDigit_last h.one_le_k]
  exact ⟨ha1, hci_eq, hck_lt, hck_gt1, hgcd_c, hgcd_a⟩

/-! ### Composite Base Constructions, Even-Base Maximum, and Prime-vs-Composite Criterion -/

/-- Explicit solution `(a, b, c) = (m * B ^ (k - 1) - 1, B - 1, B ^ k - n)` for any composite
factorization `B = m * n` with `2 ≤ m` and `2 ≤ n`. -/
theorem composite_witness_hasPropPStar {B m n k : ℕ} (hB : B = m * n) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) :
    HasPropPStar B k k (m * B ^ (k - 1) - 1) (B - 1) (B ^ k - n) := by
  have hB_ge4 : 4 ≤ B := by nlinarith
  have hB1 : 1 ≤ B := by omega
  have hpow_ge : 1 ≤ B ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have hpowk_ge : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
  have ha_pos : 1 ≤ m * B ^ (k - 1) := by nlinarith
  have hpow_k : B ^ k = B * B ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hn_lt_Bk : n < B ^ k := by
    have h1 : n < B := by nlinarith
    have h2 : B ≤ B ^ k := by rw [hpow_k]; exact Nat.le_mul_of_pos_right B hpow_ge
    linarith
  have hn_le_Bk : n ≤ B ^ k := hn_lt_Bk.le
  rw [hasPropPStar_diag_iff, hasPropP_iff]
  refine ⟨⟨by omega, hk, hk, ?_, by omega, by omega, ?_⟩, ?_, by omega, by omega, ?_⟩
  · have h1 : m * B ^ (k - 1) ≤ B * B ^ (k - 1) := Nat.mul_le_mul_right _ (by nlinarith)
    omega
  · zify [hB1, ha_pos, hn_le_Bk]
    have hBz : (B : ℤ) = (m : ℤ) * n := by exact_mod_cast hB
    have hpowz : (B : ℤ) ^ k = (B : ℤ) * (B : ℤ) ^ (k - 1) := by exact_mod_cast hpow_k
    rw [hpowz, hBz]
    ring
  · have : 2 * B ^ (k - 1) ≤ m * B ^ (k - 1) := Nat.mul_le_mul_right _ hm
    omega
  · intro heq
    have hz : ((m * B ^ (k - 1) - 1 : ℕ) : ℤ) = ((B ^ k - n : ℕ) : ℤ) := by exact_mod_cast heq
    zify [ha_pos, hn_le_Bk] at hz
    have hBz : (B : ℤ) = (m : ℤ) * n := by exact_mod_cast hB
    have hpowz : (B : ℤ) ^ k = (B : ℤ) * (B : ℤ) ^ (k - 1) := by exact_mod_cast hpow_k
    rw [hpowz, hBz] at hz
    have hm1 : (2 : ℤ) ≤ m := by exact_mod_cast hm
    have hn1 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hp1 : (1 : ℤ) ≤ ((m : ℤ) * n) ^ (k - 1) := by
      rw [← hBz]
      exact_mod_cast hpow_ge
    have h1 : (2 : ℤ) * ((n : ℤ) - 1) ≤ (m : ℤ) * ((n : ℤ) - 1) := by nlinarith
    have h2 :
        ((m : ℤ) * ((n : ℤ) - 1)) * 1 ≤
          ((m : ℤ) * ((n : ℤ) - 1)) * ((m : ℤ) * n) ^ (k - 1) :=
      mul_le_mul_of_nonneg_left hp1 (by nlinarith)
    linarith

/-- For `2 ≤ B` and `1 ≤ k`, `HasPropPStar B k k a b c` admits a solution `(a, b, c)` if and only
if `B` is composite (`¬ B.Prime`). -/
theorem exists_hasPropPStar_iff_composite {B k : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k) :
    (∃ a b c, HasPropPStar B k k a b c) ↔ ¬ B.Prime := by
  constructor
  · rintro ⟨a, b, c, h⟩ hp
    obtain ⟨_, _, _, _, hgcd, _⟩ := structure_theorem h
    set ck := blockDigit B k c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    have hck_lt : ck < B := blockDigit_lt (by omega) k c _
    have hcop : Nat.Coprime B ck :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hck_lt)
    rw [Nat.coprime_comm] at hcop
    rw [hcop] at hgcd
    omega
  · intro hnot_prime
    rw [Nat.prime_def_lt] at hnot_prime
    push Not at hnot_prime
    obtain ⟨m, hm_lt, hm_dvd, hm_ne1⟩ := hnot_prime hB
    obtain ⟨n, hB_eq⟩ := hm_dvd
    have hm2 : 2 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hB_eq; omega
      · omega
    have hn2 : 2 ≤ n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp at hB_eq; omega
      · rcases eq_or_ne n 1 with rfl | hn1
        · simp at hB_eq; omega
        · omega
    exact ⟨_, _, _, composite_witness_hasPropPStar hB_eq hm2 hn2 hk⟩

/-- For `2 ≤ B` and `1 ≤ k`, `solutionsPStar B k` is nonempty if and only if `B` is composite
(`¬ B.Prime`). -/
theorem exists_solution_iff_composite {B k : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k) :
    (∃ N, N ∈ solutionsPStar B k) ↔ ¬ B.Prime := by
  rw [← exists_hasPropPStar_iff_composite hB hk]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨_, _, _, (mem_solutionsPStar_iff.mp hN).2⟩
  · rintro ⟨a, b, c, h⟩
    exact ⟨concatBlocks B k a b c,
      (concatBlocks_mem_solutionsPStar_iff h.b_lt h.c_lt).mpr h⟩

/-- For any composite even base `B = 2 * m` (`2 ≤ m`) and `1 ≤ k`,
`Nmax = concatBlocks B k (m * B ^ (k - 1) - 1) (B - 1) (B ^ k - 2)` belongs to `solutionsPStar B k`
and bounds every `N ∈ solutionsPStar B k` from above. -/
theorem even_base_max_solution {B m k : ℕ} (hB : B = 2 * m) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    let Nmax := concatBlocks B k (m * B ^ (k - 1) - 1) (B - 1) (B ^ k - 2)
    Nmax ∈ solutionsPStar B k ∧ ∀ N ∈ solutionsPStar B k, N ≤ Nmax := by
  have hB' : B = m * 2 := by linarith
  have hw := composite_witness_hasPropPStar hB' hm (by decide : 2 ≤ 2) hk
  have hB2 : 2 ≤ B := by omega
  have hpow : B ^ k = B * B ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hmem : concatBlocks B k (m * B ^ (k - 1) - 1) (B - 1) (B ^ k - 2) ∈ solutionsPStar B k :=
    (concatBlocks_mem_solutionsPStar_iff hw.b_lt hw.c_lt).mpr hw
  refine ⟨hmem, fun N hN ↦ ?_⟩
  have hp := (mem_solutionsPStar_iff.mp hN).2
  have hN_eq := eq_concatBlocks_of_mem_solutionsPStar hN
  set a := N / B ^ (k + 1)
  set b := (N / B ^ k) % B
  set c := N % B ^ k
  have ha_le : a ≤ m * B ^ (k - 1) - 1 := by
    have h2a := leading_block_lt_half hp
    rw [hpow, hB] at h2a
    have : a < m * (2 * m) ^ (k - 1) := by linarith
    rw [← hB] at this
    omega
  have hb_le : b ≤ B - 1 := by have := hp.b_lt; omega
  have hc_le : c ≤ B ^ k - 2 := by
    have hck_ne0 : c % B ≠ 0 := last_digit_ne_zero hp
    have hc_ne_sub1 : c ≠ B ^ k - 1 := by
      intro hbad
      have hpow_dvd : B ∣ B ^ k := dvd_pow_self B (by omega : k ≠ 0)
      obtain ⟨u, hu⟩ := hpow_dvd
      have hupos : 1 ≤ u := by
        have : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
        nlinarith
      have hsub_eq : B * u - 1 = (B - 1) + B * (u - 1) := by
        have h1 : 1 ≤ B * u := Nat.mul_pos (by omega) hupos
        zify [hupos, h1, show 1 ≤ B by omega]
        ring
      have hc_mod : c % B = B - 1 := by
        rw [hbad, hu, hsub_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hck_lt := (last_block_digits hp).1
      have := hp.b_lt
      omega
    have := hp.c_lt
    omega
  rw [hN_eq, concatBlocks_def, concatBlocks_def]
  gcongr

/-- Boundary check for the prime even base `B = 2` (`m = 1`): `solutionsPStar 2 k = ∅` for every
`k`, so the even-base maximal formula requires `2 ≤ m`. -/
theorem even_base_two_solutions_empty (k : ℕ) :
    solutionsPStar 2 k = ∅ ∧
      concatBlocks 2 k (1 * 2 ^ (k - 1) - 1) (2 - 1) (2 ^ k - 2) ∉ solutionsPStar 2 k := by
  have hemp : solutionsPStar 2 k = ∅ := by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact solutionsPStar_zero 2
    · ext N
      simp only [Finset.notMem_empty, iff_false]
      intro hN
      exact (exists_solution_iff_composite (le_refl 2) (Nat.pos_of_ne_zero hk0)).mp ⟨N, hN⟩
        Nat.prime_two
  rw [hemp]
  exact ⟨rfl, Finset.notMem_empty _⟩

/-- Concrete even-base benchmark: `4999998 ∈ solutionsPStar 10 3`, and every solution in
`solutionsPStar 10 3` is at most `4999998`. -/
theorem mem_4999998_solutionsPStar :
    4999998 ∈ solutionsPStar 10 3 ∧ ∀ N ∈ solutionsPStar 10 3, N ≤ 4999998 := by
  have heq : (4999998 : ℕ) = concatBlocks 10 3 (5 * 10 ^ (3 - 1) - 1) (10 - 1) (10 ^ 3 - 2) := by
    norm_num [concatBlocks_def]
  rw [heq]
  exact even_base_max_solution (B := 10) (m := 5) (k := 3) rfl (by decide) (by decide)

/-- For `2 ≤ B` and `1 ≤ k`, `solutionsPStar B k` has at least as many elements as non-trivial
divisors `m ∈ [2, B - 1]` of `B`. -/
theorem card_nontrivial_divisors_le_card_solutionsPStar {B k : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k) :
    ((Finset.Icc 2 (B - 1)).filter (· ∣ B)).card ≤ (solutionsPStar B k).card := by
  let f : ℕ → ℕ := fun m ↦ concatBlocks B k (m * B ^ (k - 1) - 1) (B - 1) (B ^ k - B / m)
  apply Finset.card_le_card_of_injOn f
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm2, hmB⟩, hm_dvd⟩
    obtain ⟨q, hB_eq⟩ := hm_dvd
    have hdiv_eq : B / m = q := by
      rw [hB_eq]
      exact Nat.mul_div_cancel_left q (by omega)
    have hn2 : 2 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hn0
      · simp at hB_eq; omega
      · rcases eq_or_ne q 1 with rfl | hn1
        · simp at hB_eq; omega
        · omega
    have hw := composite_witness_hasPropPStar hB_eq hm2 hn2 hk
    dsimp [f]
    rw [hdiv_eq]
    exact (concatBlocks_mem_solutionsPStar_iff hw.b_lt hw.c_lt).mpr hw
  · intro m₁ hm₁ m₂ hm₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    have hc₁ : B ^ k - B / m₁ < B ^ k := by
      have : 1 ≤ B / m₁ := Nat.div_pos (by omega) (by omega)
      have : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
      omega
    have hc₂ : B ^ k - B / m₂ < B ^ k := by
      have : 1 ≤ B / m₂ := Nat.div_pos (by omega) (by omega)
      have : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
      omega
    obtain ⟨ha_eq, _, _⟩ := concatBlocks_inj (by omega) hc₁ (by omega) hc₂ hEq
    have hpow_ge : 1 ≤ B ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    have hp₁ : 1 ≤ m₁ * B ^ (k - 1) := by nlinarith [hm₁.1.1]
    have hp₂ : 1 ≤ m₂ * B ^ (k - 1) := by nlinarith [hm₂.1.1]
    have hmul : m₁ * B ^ (k - 1) = m₂ * B ^ (k - 1) := by omega
    exact Nat.mul_right_cancel hpow_ge hmul

end Papers.arxiv_2302_00479
