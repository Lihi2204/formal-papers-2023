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

public import Papers.arxiv_2302_00479.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uneven Block Bounds, Nonzero Trailing Digit, and Leading-Digit Bound

This module formalizes the uneven-block reductions and leading-block/leading-digit bounds for
anomalous cancellation in arbitrary base `B ≥ 2`.

## Main declarations

- `reduce_right_of_last_digit_zero`, `reduce_right_of_blockDigit_last_zero`: dropping a trailing
  zero digit `c_k = 0` from a `P_{l; k}` solution (`k ≥ 2`) preserves `P_{l; k - 1}`.
- `trivial_ratio_ge_base`: for any `P*_{l; k}` solution, `a ∣ b * c` and the integer ratio
  `d = b * c / a` satisfies `B ≤ d` and `b * B ^ k + c - B * c = d`.
- `block_size_le`: any `P*_{l; k}` solution satisfies `l ≤ k`.
- `last_digit_ne_zero`, `blockDigit_last_ne_zero`: any `P*_k` solution has `c_k ≠ 0`.
- `leading_block_lt_half`, `leading_digit_lt_half`: any `P*_k` solution satisfies `a < B ^ k / 2`
  (`2 * a < B ^ k`) and `a_1 < B / 2` (`2 * a_1 < B`).

## Source correspondence

Formalizes `sn-article.tex` (`arXiv:2302.00479v1`):
- Lemma  (`sn-article.tex:558-572`) —
  `reduce_right_of_last_digit_zero`, `reduce_right_of_blockDigit_last_zero`
- Lemma  (`sn-article.tex:574-597`) — `block_size_le`
- Corollary  (`sn-article.tex:599-610`) —
  `last_digit_ne_zero`, `blockDigit_last_ne_zero`
- Corollary  (`sn-article.tex:612-614`) — `trivial_ratio_ge_base`
- Lemma  (`sn-article.tex:619-660`) —
  `leading_block_lt_half`, `leading_digit_lt_half`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00479

private lemma list_append_singleton_eq_cons {L : List ℕ} {b x : ℕ}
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

private lemma ofDigits_digitsAppend_add_one {B k c x : ℕ} (hB : 2 ≤ B) (hc : c < B ^ k) :
    Nat.ofDigits B (x :: Nat.digitsAppend B k c) = c * B + x := by
  rw [Nat.ofDigits_cons, (Nat.setInvOn_digitsAppend_ofDigits hB k).2 hc]
  ring

private lemma ofDigits_digitsAppend_append_singleton {B k c b : ℕ} (hB : 2 ≤ B) (hc : c < B ^ k) :
    Nat.ofDigits B (Nat.digitsAppend B k c ++ [b]) = b * B ^ k + c := by
  rw [Nat.ofDigits_append, Nat.length_digitsAppend hB k hc,
    (Nat.setInvOn_digitsAppend_ofDigits hB k).2 hc, Nat.ofDigits_singleton]
  ring

/-- If `N_{l; k}` (`2 ≤ k`) satisfies `HasPropP B l k a b c` and its last digit `c % B = 0`, then
`N^- = [a_1 ... a_l b c_1 ... c_{k - 1}]` satisfies `HasPropP B l (k - 1) a b (c / B)`. -/
theorem reduce_right_of_last_digit_zero {B l k a b c : ℕ} (h : HasPropP B l k a b c)
    (hk : 2 ≤ k) (hck : c % B = 0) : HasPropP B l (k - 1) a b (c / B) := by
  have hB : 2 ≤ B := h.two_le_base
  have hB0 : 0 < B := by omega
  have hdiv : B ∣ c := Nat.dvd_of_mod_eq_zero hck
  have hc_eq : (c / B) * B = c := Nat.div_mul_cancel hdiv
  have hc_lt : c / B < B ^ (k - 1) := by
    rw [Nat.div_lt_iff_lt_mul hB0, ← pow_succ, Nat.sub_add_cancel (by omega)]
    exact h.c_lt
  rw [hasPropP_iff]
  refine ⟨hB, h.one_le_l, by omega, h.a_lt, h.b_lt, hc_lt, ?_⟩
  have heqn := h.eqn
  have hpow : B ^ k = B ^ (k - 1) * B := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hmul : (a * B + b) * (c / B) * B = a * (b * B ^ (k - 1) + c / B) * B := by
    calc (a * B + b) * (c / B) * B
        = (a * B + b) * ((c / B) * B) := by ring
      _ = (a * B + b) * c := by rw [hc_eq]
      _ = a * (b * B ^ k + c) := heqn
      _ = a * (b * (B ^ (k - 1) * B) + (c / B) * B) := by rw [hpow, hc_eq]
      _ = a * (b * B ^ (k - 1) + c / B) * B := by ring
  exact Nat.mul_right_cancel hB0 hmul

/-- Digit-indexed version of `reduce_right_of_last_digit_zero`. -/
theorem reduce_right_of_blockDigit_last_zero {B l k a b c : ℕ} (h : HasPropP B l k a b c)
    (hk : 2 ≤ k) (hck : blockDigit B k c ⟨k - 1, Nat.sub_lt h.one_le_k Nat.one_pos⟩ = 0) :
    HasPropP B l (k - 1) a b (c / B) := by
  rw [blockDigit_last h.one_le_k] at hck
  exact reduce_right_of_last_digit_zero h hk hck

/-- If `N_{l; k}` satisfies `HasPropPStar B l k a b c`, then `a ∣ b * c`,
`b * B ^ k + c - B * c = (b * c) / a`, and `B ≤ (b * c) / a`. -/
theorem trivial_ratio_ge_base {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    a ∣ b * c ∧ B ≤ (b * c) / a ∧ b * B ^ k + c - B * c = (b * c) / a := by
  have hB : 2 ≤ B := h.two_le_base
  have ha0 : 0 < a := h.a_pos
  have hb0 : 0 < b := h.b_pos
  have hc0 : 0 < c := h.c_pos
  have hdvd : a ∣ b * c := (divisibility_of_hasPropP h.hasPropP).1
  set d := (b * c) / a
  have had : a * d = b * c := Nat.mul_div_cancel' hdvd
  have heqn := h.eqn
  have hBc_lt : B * c < b * B ^ k + c := by
    have hmul : a * (B * c) < a * (b * B ^ k + c) := by
      have hbc_pos : 0 < b * c := Nat.mul_pos hb0 hc0
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hd_sub : b * B ^ k + c - B * c = d := by
    have hmul : a * (b * B ^ k + c - B * c) = a * d := by
      zify [hBc_lt.le] at heqn had ⊢
      linarith
    exact Nat.mul_left_cancel ha0 hmul
  refine ⟨hdvd, ?_, hd_sub⟩
  by_contra hlt
  have hd_lt : d < B := by omega
  have hsum : b * B ^ k + c = c * B + d := by
    zify [hBc_lt.le] at hd_sub
    linarith
  have hlen1 : (Nat.digitsAppend B k c ++ [b]).length = k + 1 := by
    rw [List.length_append, Nat.length_digitsAppend hB k h.c_lt, List.length_singleton]
  have hlen2 : (d :: Nat.digitsAppend B k c).length = k + 1 := by
    rw [List.length_cons, Nat.length_digitsAppend hB k h.c_lt]
  have hw1 : ∀ x ∈ Nat.digitsAppend B k c ++ [b], x < B := by
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Nat.lt_of_mem_digitsAppend hB k x hx
    · exact h.b_lt
  have hw2 : ∀ x ∈ d :: Nat.digitsAppend B k c, x < B := by
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hd_lt
    · exact Nat.lt_of_mem_digitsAppend hB k x hx
  have hlist : Nat.digitsAppend B k c ++ [b] = d :: Nat.digitsAppend B k c := by
    apply Nat.ofDigits_inj_of_len_eq (by omega) (hlen1.trans hlen2.symm) hw1 hw2
    rw [ofDigits_digitsAppend_append_singleton hB h.c_lt, ofDigits_digitsAppend_add_one hB h.c_lt,
      hsum]
  rcases list_append_singleton_eq_cons hlist with ⟨hL, hbd⟩
  have hc_rep : c = b * Nat.repunit B k := by
    have hof := congrArg (Nat.ofDigits B) hL
    rw [(Nat.setInvOn_digitsAppend_ofDigits hB k).2 h.c_lt,
      Nat.length_digitsAppend hB k h.c_lt, Nat.ofDigits_replicate, ← hbd] at hof
    exact hof
  have hd_pos : 0 < d := by
    have : 0 < a * d := by rw [had]; exact Nat.mul_pos hb0 hc0
    exact Nat.pos_of_mul_pos_left this
  have hac : a = c := by
    have h1 : a * d = c * d := by rw [had, ← hbd, Nat.mul_comm]
    exact Nat.mul_right_cancel hd_pos h1
  have hrep_ge : B ^ (k - 1) ≤ Nat.repunit B k := by
    have hk_eq : k = (k - 1) + 1 := by have := h.one_le_k; omega
    nth_rw 2 [hk_eq]
    rw [Nat.repunit_succ]
    omega
  have hc_ge : B ^ (k - 1) ≤ c := by
    calc B ^ (k - 1) ≤ Nat.repunit B k := hrep_ge
      _ ≤ b * Nat.repunit B k := Nat.le_mul_of_pos_left _ hb0
      _ = c := hc_rep.symm
  have hkl : k ≤ l := by
    have hlt_pow : B ^ (k - 1) < B ^ l := lt_of_le_of_lt hc_ge (hac ▸ h.a_lt)
    have hexp : k - 1 < l := (Nat.pow_lt_pow_iff_right (by omega : 1 < B)).mp hlt_pow
    omega
  have hlk : l ≤ k := by
    have hlt_pow : B ^ (l - 1) < B ^ k := lt_of_le_of_lt h.base_pow_le_a (hac ▸ h.c_lt)
    have hexp : l - 1 < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < B)).mp hlt_pow
    omega
  have hlk_eq : l = k := le_antisymm hlk hkl
  exact h.not_all_digits_eq ⟨hlk_eq ▸ hac ▸ hc_rep, hc_rep⟩

/-- Every `HasPropPStar B l k a b c` solution satisfies `l ≤ k`. -/
theorem block_size_le {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) : l ≤ k := by
  have hB : 2 ≤ B := h.two_le_base
  obtain ⟨hdvd, hd_ge, _⟩ := trivial_ratio_ge_base h
  set d := (b * c) / a
  have had : a * d = b * c := Nat.mul_div_cancel' hdvd
  have hpow_lt : B * B ^ (l - 1) < B * B ^ k := by
    calc B * B ^ (l - 1) ≤ d * a := Nat.mul_le_mul hd_ge h.base_pow_le_a
      _ = b * c := by rw [Nat.mul_comm, had]
      _ < B * c := Nat.mul_lt_mul_of_pos_right h.b_lt h.c_pos
      _ < B * B ^ k := Nat.mul_lt_mul_of_pos_left h.c_lt (by omega)
  have hpow_lt' : B ^ (l - 1) < B ^ k := Nat.lt_of_mul_lt_mul_left hpow_lt
  have hexp : l - 1 < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < B)).mp hpow_lt'
  omega

/-- Every diagonal `HasPropPStar B k k a b c` solution has nonzero last digit `c % B ≠ 0`. -/
theorem last_digit_ne_zero {B k a b c : ℕ} (h : HasPropPStar B k k a b c) : c % B ≠ 0 := by
  intro hmod
  have hB : 2 ≤ B := h.two_le_base
  have hk1 : 1 ≤ k := h.one_le_k
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hc_lt : c < B := by simpa using h.c_lt
    rw [Nat.mod_eq_of_lt hc_lt] at hmod
    exact h.c_pos.ne' hmod
  · have hP_red := reduce_right_of_last_digit_zero h.hasPropP hk2 hmod
    have hc_div : B ∣ c := Nat.dvd_of_mod_eq_zero hmod
    have hc'_ne : c / B ≠ 0 := by
      intro h0
      have hc0 : c = 0 := by rw [← Nat.mul_div_cancel' hc_div, h0, Nat.mul_zero]
      exact h.c_pos.ne' hc0
    have hnot_rep : ¬ (a = b * Nat.repunit B k ∧ c / B = b * Nat.repunit B (k - 1)) := by
      rintro ⟨ha_rep, hc'_rep⟩
      have hheq := hP_red.eqn
      rw [ha_rep, hc'_rep] at hheq
      have hr1 : (B - 1) * Nat.repunit B k = B ^ k - 1 := Nat.sub_one_mul_repunit B k
      have hr2 : (B - 1) * Nat.repunit B (k - 1) = B ^ (k - 1) - 1 :=
        Nat.sub_one_mul_repunit B (k - 1)
      have hr3 : (B - 1) * Nat.repunit B (k + 1) = B ^ (k + 1) - 1 :=
        Nat.sub_one_mul_repunit B (k + 1)
      have heq_rep : Nat.repunit B (k + 1) * Nat.repunit B (k - 1) =
          Nat.repunit B k * Nat.repunit B k := by
        have hmul : b * b * (Nat.repunit B (k + 1) * Nat.repunit B (k - 1)) =
            b * b * (Nat.repunit B k * Nat.repunit B k) := by
          calc b * b * (Nat.repunit B (k + 1) * Nat.repunit B (k - 1))
              = (b * Nat.repunit B (k + 1)) * (b * Nat.repunit B (k - 1)) := by ring
            _ = (b * Nat.repunit B k * B + b) * (b * Nat.repunit B (k - 1)) := by
                rw [Nat.repunit_succ']; ring
            _ = (b * Nat.repunit B k) * (b * B ^ (k - 1) + b * Nat.repunit B (k - 1)) := hheq
            _ = (b * Nat.repunit B k) * (b * Nat.repunit B k) := by
                have hrep_step : B ^ (k - 1) + Nat.repunit B (k - 1) = Nat.repunit B k := by
                  have h1 := Nat.repunit_succ B (k - 1)
                  rw [show k - 1 + 1 = k by omega] at h1
                  exact h1.symm
                rw [← Nat.mul_add, hrep_step]
            _ = b * b * (Nat.repunit B k * Nat.repunit B k) := by ring
        exact Nat.mul_left_cancel (Nat.mul_pos h.b_pos h.b_pos) hmul
      have hpow_eq : (B ^ (k + 1) - 1) * (B ^ (k - 1) - 1) = (B ^ k - 1) * (B ^ k - 1) := by
        calc (B ^ (k + 1) - 1) * (B ^ (k - 1) - 1)
            = ((B - 1) * Nat.repunit B (k + 1)) * ((B - 1) * Nat.repunit B (k - 1)) := by
              rw [hr3, hr2]
          _ = (B - 1) * (B - 1) * (Nat.repunit B (k + 1) * Nat.repunit B (k - 1)) := by ring
          _ = (B - 1) * (B - 1) * (Nat.repunit B k * Nat.repunit B k) := by rw [heq_rep]
          _ = ((B - 1) * Nat.repunit B k) * ((B - 1) * Nat.repunit B k) := by ring
          _ = (B ^ k - 1) * (B ^ k - 1) := by rw [hr1]
      have h1 : 1 ≤ B ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ B ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      have h3 : 1 ≤ B ^ k := Nat.one_le_pow _ _ (by omega)
      have hz : (((B : ℤ) ^ (k + 1) - 1) * ((B : ℤ) ^ (k - 1) - 1)) =
          ((B : ℤ) ^ k - 1) * ((B : ℤ) ^ k - 1) := by
        zify [h1, h2, h3] at hpow_eq
        exact hpow_eq
      have hpow1 : (B : ℤ) ^ (k + 1) = (B : ℤ) ^ (k - 1) * B ^ 2 := by
        rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
      have hpow2 : (B : ℤ) ^ k = (B : ℤ) ^ (k - 1) * B := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [hpow1, hpow2] at hz
      have hdiff : (B : ℤ) ^ (k - 1) * ((B : ℤ) - 1) ^ 2 = 0 := by linarith
      have hpos1 : (0 : ℤ) < (B : ℤ) ^ (k - 1) := by positivity
      have hpos2 : (0 : ℤ) < ((B : ℤ) - 1) ^ 2 := by
        nlinarith [show (2 : ℤ) ≤ B by exact_mod_cast hB]
      nlinarith
    have hs_red : HasPropPStar B k (k - 1) a b (c / B) :=
      hasPropPStar_iff.mpr ⟨hP_red, h.base_pow_le_a, h.b_pos.ne', hc'_ne, hnot_rep⟩
    have hle := block_size_le hs_red
    omega

/-- Digit-indexed version of `last_digit_ne_zero`: `c_k ≠ 0`. -/
theorem blockDigit_last_ne_zero {B k a b c : ℕ} (h : HasPropPStar B k k a b c) :
    blockDigit B k c ⟨k - 1, Nat.sub_lt h.one_le_k Nat.one_pos⟩ ≠ 0 := by
  rw [blockDigit_last h.one_le_k]
  exact last_digit_ne_zero h

/-- Every diagonal `HasPropPStar B k k a b c` solution satisfies `2 * a < B ^ k`. -/
theorem leading_block_lt_half {B k a b c : ℕ} (h : HasPropPStar B k k a b c) : 2 * a < B ^ k := by
  have hB : 2 ≤ B := h.two_le_base
  have hk1 : 1 ≤ k := h.one_le_k
  obtain ⟨hdvd, hd_ge, hd_sub⟩ := trivial_ratio_ge_base h
  set d := (b * c) / a
  have had : a * d = b * c := Nat.mul_div_cancel' hdvd
  by_cases hd_big : 2 * B - 2 ≤ d
  · have hmul : 2 * (B - 1) * a ≤ (B - 1) * (B ^ k - 1) := by
      have h1 : 2 * (B - 1) * a = a * (2 * B - 2) := by
        zify [show 1 ≤ B by omega, show 2 ≤ 2 * B by omega]
        ring
      have h2 : a * (2 * B - 2) ≤ a * d := Nat.mul_le_mul_left a hd_big
      have h3 : b * c ≤ (B - 1) * (B ^ k - 1) :=
        Nat.mul_le_mul (by have := h.b_lt; omega) (by have := h.c_lt; omega)
      linarith
    have h2a : 2 * a ≤ B ^ k - 1 := by
      have hmul' : (B - 1) * (2 * a) ≤ (B - 1) * (B ^ k - 1) := by linarith
      exact Nat.le_of_mul_le_mul_left hmul' (by omega)
    have hpow : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
    omega
  · have hd_lt : d < 2 * B - 2 := by omega
    set d' := d - B
    have hd_eq : d = B + d' := by omega
    have hd'_lt : d' < B - 2 := by omega
    have hBc_le : B * c ≤ b * B ^ k + c := by
      have hmul : a * (B * c) ≤ a * (b * B ^ k + c) := by
        have : 0 ≤ b * c := Nat.zero_le _
        nlinarith [h.eqn]
      exact Nat.le_of_mul_le_mul_left hmul h.a_pos
    have hsum : b * B ^ k + c = c * B + (B + d') := by
      zify [hBc_le] at hd_sub
      zify [show B ≤ d by omega] at hd_eq
      linarith
    have hck_eq : c % B = d' := by
      have hmod := congrArg (· % B) hsum
      have hpow_dvd : B ∣ B ^ k := dvd_pow_self B (by omega : k ≠ 0)
      have hlhs : (b * B ^ k + c) % B = c % B := by
        obtain ⟨q, hq⟩ := hpow_dvd
        rw [hq, show b * (B * q) + c = c + B * (b * q) by ring, Nat.add_mul_mod_self_left]
      have hrhs : (c * B + (B + d')) % B = d' := by
        rw [show c * B + (B + d') = d' + B * (c + 1) by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [hlhs, hrhs] at hmod
      exact hmod
    have hc1_lt : c + 1 < B ^ k := by
      have hne : c ≠ B ^ k - 1 := by
        intro hbad
        have hpow_dvd : B ∣ B ^ k := dvd_pow_self B (by omega : k ≠ 0)
        obtain ⟨q, hq⟩ := hpow_dvd
        have hqpos : 1 ≤ q := by
          have : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
          nlinarith
        have hBq : 1 ≤ B * q := Nat.mul_pos (by omega) hqpos
        have hc_mod : c % B = B - 1 := by
          rw [hbad, hq, show B * q - 1 = (B - 1) + B * (q - 1) by
            zify [hqpos, hBq, show 1 ≤ B by omega]; ring, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)]
        omega
      have := h.c_lt
      omega
    have hsum1 : b * B ^ k + (c + 1) = (c + 1) * B + (d' + 1) := by linarith
    have hlen1 : (Nat.digitsAppend B k (c + 1) ++ [b]).length = k + 1 := by
      rw [List.length_append, Nat.length_digitsAppend hB k hc1_lt, List.length_singleton]
    have hlen2 : ((d' + 1) :: Nat.digitsAppend B k (c + 1)).length = k + 1 := by
      rw [List.length_cons, Nat.length_digitsAppend hB k hc1_lt]
    have hw1 : ∀ x ∈ Nat.digitsAppend B k (c + 1) ++ [b], x < B := by
      intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Nat.lt_of_mem_digitsAppend hB k x hx
      · exact h.b_lt
    have hw2 : ∀ x ∈ (d' + 1) :: Nat.digitsAppend B k (c + 1), x < B := by
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact Nat.lt_of_mem_digitsAppend hB k x hx
    have hlist :
        Nat.digitsAppend B k (c + 1) ++ [b] = (d' + 1) :: Nat.digitsAppend B k (c + 1) := by
      apply Nat.ofDigits_inj_of_len_eq (by omega) (hlen1.trans hlen2.symm) hw1 hw2
      rw [ofDigits_digitsAppend_append_singleton hB hc1_lt,
        ofDigits_digitsAppend_add_one hB hc1_lt, hsum1]
    rcases list_append_singleton_eq_cons hlist with ⟨_, hbd⟩
    have had_lt : 2 * a * (B + d') < (B + d') * B ^ k := by
      calc 2 * a * (B + d') = 2 * (a * d) := by rw [hd_eq]; ring
        _ = 2 * (b * c) := by rw [had]
        _ = (2 * (d' + 1)) * c := by rw [hbd]; ring
        _ < (B + d') * c := Nat.mul_lt_mul_of_pos_right (by omega) h.c_pos
        _ < (B + d') * B ^ k := by
          have h1 : c < B ^ k := h.c_lt
          exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
    have hmul_comm : (B + d') * (2 * a) < (B + d') * B ^ k := by linarith
    exact Nat.lt_of_mul_lt_mul_left hmul_comm

/-- Rational-division statement of `leading_block_lt_half`: `(a : ℚ) < (B : ℚ) ^ k / 2`. -/
theorem leading_block_lt_half_rat {B k a b c : ℕ} (h : HasPropPStar B k k a b c) :
    (a : ℚ) < (B : ℚ) ^ k / 2 := by
  have h2 : 2 * a < B ^ k := leading_block_lt_half h
  have hq : (2 : ℚ) * a < (B : ℚ) ^ k := by exact_mod_cast h2
  linarith

/-- Every diagonal `HasPropPStar B k k a b c` solution has leading digit `2 * a_1 < B`. -/
theorem leading_digit_lt_half {B k a b c : ℕ} (h : HasPropPStar B k k a b c) :
    2 * blockDigit B k a ⟨0, h.one_le_k⟩ < B := by
  have hB : 2 ≤ B := h.two_le_base
  have hk1 : 1 ≤ k := h.one_le_k
  have h2a : 2 * a < B ^ k := leading_block_lt_half h
  have hpow : B ^ k = B * B ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk1]
  have hdiv_lt : a / B ^ (k - 1) < B := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), ← hpow]
    linarith
  have hdig : blockDigit B k a ⟨0, hk1⟩ = a / B ^ (k - 1) := by
    rw [blockDigit_def, Nat.sub_zero, Nat.mod_eq_of_lt hdiv_lt]
  rw [hdig]
  have hmul : 2 * (a / B ^ (k - 1)) * B ^ (k - 1) ≤ 2 * a := by
    have : (a / B ^ (k - 1)) * B ^ (k - 1) ≤ a := Nat.div_mul_le_self a (B ^ (k - 1))
    linarith
  have hlt : (2 * (a / B ^ (k - 1))) * B ^ (k - 1) < B * B ^ (k - 1) := by
    calc (2 * (a / B ^ (k - 1))) * B ^ (k - 1) ≤ 2 * a := hmul
      _ < B ^ k := h2a
      _ = B * B ^ (k - 1) := hpow
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Rational-division statement of `leading_digit_lt_half`:
`(blockDigit B k a ⟨0, h.one_le_k⟩ : ℚ) < (B : ℚ) / 2`. -/
theorem leading_digit_lt_half_rat {B k a b c : ℕ} (h : HasPropPStar B k k a b c) :
    (blockDigit B k a ⟨0, h.one_le_k⟩ : ℚ) < (B : ℚ) / 2 := by
  have h2 : 2 * blockDigit B k a ⟨0, h.one_le_k⟩ < B := leading_digit_lt_half h
  have hq : (2 : ℚ) * blockDigit B k a ⟨0, h.one_le_k⟩ < B := by exact_mod_cast h2
  linarith

end Papers.arxiv_2302_00479
