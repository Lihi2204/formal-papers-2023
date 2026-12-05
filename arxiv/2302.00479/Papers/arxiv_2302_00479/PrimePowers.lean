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
public import Papers.arxiv_2302_00479.Structure

import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime-Power Bases and Complete Base-`9` Classification

This module formalizes anomalous cancellation in prime-power bases `B = p ^ n` (`p` prime,
`2 ≤ n`), proving that every non-trivial `P*_k` solution in base `p ^ n` has constant non-leading
left digits `a_i = b` (`i ≠ 0`), constant non-trailing right digits `c_i = b` (`i ≠ k - 1`),
`p ∣ c % B`, and arises by iterating the middle-digit extension `k - 1` times from a `P*_1`
solution `[a_1 b c_k]`. Consequently, `solutionsPStar (p ^ n) k` saturates immediately at
`k = 1`. As a concrete application, we classify all `P*_k` solutions in base `B = 3 ^ 2 = 9`:
they are precisely the base-`9` families `14...43` and `28...86`.

## Main declarations

- `pn_extension_digits`, `pn_extension_leading_digit`: prime-power digit rigidity
  (`a_{i ≠ 1} = b = c_{i ≠ k}` and `p ∣ c_k`) and reduction to a `P*_1` solution.
- `solutionsPStar_prime_pow_eq_image`, `base_pn_all_extensions`,
  `base_pn_all_extensions_of_one_le`, `base_pn_all_extensions_of_eq_pow`: every `P*_k` solution
  in base `p ^ n` is the `(k - 1)`-fold extension of a `P*_1` solution, and
  `(solutionsPStar (p ^ n) k).card = (solutionsPStar (p ^ n) 1).card`.
- `mem_base9_143_solutionsPStar`, `mem_base9_286_solutionsPStar`,
  `mem_base9_14443_solutionsPStar`, `mem_base9_28886_solutionsPStar`,
  `solutionsPStar_nine_one`, `base9_solution_family`, `mem_solutionsPStar_nine_iff`,
  `card_solutionsPStar_nine`: complete classification of `P*_k` solutions in base `9 = 3 ^ 2`.

## Source correspondence

Formalizes `sn-article.tex` (`arXiv:2302.00479v1`):
- Lemma  (`sn-article.tex:957-1005`) —
  `pn_extension_digits`, `pn_extension_leading_digit`
- Theorem  (`sn-article.tex:372-382`) —
  `solutionsPStar_prime_pow_eq_image`, `base_pn_all_extensions`,
  `base_pn_all_extensions_of_one_le`
- Base-`3 ^ 2` solution family (`sn-article.tex:384-386`) —
  `mem_base9_143_solutionsPStar`, `mem_base9_286_solutionsPStar`,
  `mem_base9_14443_solutionsPStar`, `mem_base9_28886_solutionsPStar`,
  `solutionsPStar_nine_one`, `base9_solution_family`, `mem_solutionsPStar_nine_iff`,
  `card_solutionsPStar_nine`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00479

/-! ### Iterated Extension Digit Representation -/

private lemma mul_base_repunit_add_lt_pow {B b ck m : ℕ} (hB : 2 ≤ B) (hb : b < B)
    (hck : ck < B) :
    b * (B * Nat.repunit B m) + ck < B ^ (1 + m) := by
  have hrep : (B - 1) * Nat.repunit B m = B ^ m - 1 := Nat.sub_one_mul_repunit B m
  have hpow_ge : 1 ≤ B ^ m := Nat.one_le_pow m B (by omega)
  have hb_le : b * Nat.repunit B m ≤ B ^ m - 1 := by
    calc b * Nat.repunit B m ≤ (B - 1) * Nat.repunit B m :=
          Nat.mul_le_mul_right _ (by omega)
      _ = B ^ m - 1 := hrep
  have hmul_le : B * (b * Nat.repunit B m) ≤ B * (B ^ m - 1) :=
    Nat.mul_le_mul_left B hb_le
  have hpow_succ : B ^ (1 + m) = B * B ^ m := by
    rw [Nat.add_comm 1 m, pow_succ']
  rw [hpow_succ]
  have hB_expand : B * (B ^ m - 1) + B = B * B ^ m := by
    zify [hpow_ge]
    ring
  calc b * (B * Nat.repunit B m) + ck
      = B * (b * Nat.repunit B m) + ck := by ring
    _ < B * (B ^ m - 1) + B := by omega
    _ = B * B ^ m := hB_expand

private lemma extendNumberIter_concatBlocks_one {B a₀ b ck : ℕ} (hB : 2 ≤ B) (hb : b < B)
    (hck : ck < B) (m : ℕ) :
    extendNumberIter B 1 m (concatBlocks B 1 a₀ b ck) =
      concatBlocks B (1 + m) (b * Nat.repunit B m + a₀ * B ^ m) b
        (b * (B * Nat.repunit B m) + ck) := by
  induction m with
  | zero =>
    simp [Nat.repunit_zero]
  | succ m ih =>
    rw [extendNumberIter_succ, ih]
    have hc_lt : b * (B * Nat.repunit B m) + ck < B ^ (1 + m) :=
      mul_base_repunit_add_lt_pow hB hb hck
    rw [extendNumber_concatBlocks hb hc_lt]
    have hleft : extendLeft B (b * Nat.repunit B m + a₀ * B ^ m) b =
        b * Nat.repunit B (m + 1) + a₀ * B ^ (m + 1) := by
      rw [extendLeft_def, Nat.repunit_succ', pow_succ]
      ring
    have hright : extendRight B (1 + m) b (b * (B * Nat.repunit B m) + ck) =
        b * (B * Nat.repunit B (m + 1)) + ck := by
      rw [extendRight_def, show B ^ (1 + m) = B * B ^ m by rw [Nat.add_comm 1 m, pow_succ'],
        Nat.repunit_succ]
      ring
    rw [← Nat.add_assoc, hleft, hright]

private lemma concatBlocks_repunit_eq_ofDigits (B a₀ b ck m : ℕ) :
    concatBlocks B (1 + m) (b * Nat.repunit B m + a₀ * B ^ m) b
        (b * (B * Nat.repunit B m) + ck) =
      Nat.ofDigits B (ck :: List.replicate (2 * m + 1) b ++ [a₀]) := by
  simp only [List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_append, List.length_replicate,
    Nat.ofDigits_replicate, concatBlocks_def]
  have hrep : Nat.repunit B (2 * m + 1) =
      Nat.repunit B m + B ^ m + B ^ (m + 1) * Nat.repunit B m := by
    have h1 : 2 * m + 1 = (m + 1) + m := by omega
    rw [h1, Nat.repunit_add B (m + 1) m, Nat.repunit_succ B m]
    ring
  have hpow1 : B ^ (1 + m + 1) = B * B ^ (m + 1) := by
    rw [show 1 + m + 1 = (m + 1) + 1 by omega, pow_succ']
  have hpow2 : B ^ (1 + m) = B * B ^ m := by
    rw [Nat.add_comm 1 m, pow_succ']
  have hpow3 : B ^ m * (B * B ^ (m + 1)) = B * B ^ (2 * m + 1) := by
    calc B ^ m * (B * B ^ (m + 1))
        = B * (B ^ m * B ^ (m + 1)) := by ring
      _ = B * B ^ (m + (m + 1)) := by rw [← pow_add]
      _ = B * B ^ (2 * m + 1) := by rw [show m + (m + 1) = 2 * m + 1 by omega]
  rw [hrep, hpow1, hpow2]
  calc (b * Nat.repunit B m + a₀ * B ^ m) * (B * B ^ (m + 1)) + b * (B * B ^ m) +
          (b * (B * Nat.repunit B m) + ck)
      = ck + B * (b * (Nat.repunit B m + B ^ m + B ^ (m + 1) * Nat.repunit B m)) +
          a₀ * (B ^ m * (B * B ^ (m + 1))) := by ring
    _ = ck + B * (b * (Nat.repunit B m + B ^ m + B ^ (m + 1) * Nat.repunit B m)) +
          a₀ * (B * B ^ (2 * m + 1)) := by rw [hpow3]
    _ = ck + B * (b * (Nat.repunit B m + B ^ m + B ^ (m + 1) * Nat.repunit B m) +
          B ^ (2 * m + 1) * a₀) := by ring

/-! ### Prime-Power Digit Rigidity and Reduction to `P*_1` -/

private lemma prime_dvd_of_one_lt_gcd_pow {p n x : ℕ} (hp : p.Prime)
    (hgcd : 1 < Nat.gcd x (p ^ n)) : p ∣ x := by
  by_contra hndvd
  have hcop : Nat.Coprime p x := hp.coprime_iff_not_dvd.mpr hndvd
  have hcop_pow : Nat.Coprime (p ^ n) x := hcop.pow_left n
  rw [Nat.coprime_comm] at hcop_pow
  change Nat.gcd x (p ^ n) = 1 at hcop_pow
  omega

private lemma pow_dvd_quotient_of_prime_pow {B p n k b ck D : ℕ} (hp : p.Prime)
    (hB : B = p ^ n) (hck_pos : 0 < ck) (hck_lt_b : ck < b) (hb_lt : b < B)
    (hD_eq : D = b * B - (B - 1) * ck) (hdvd_D : D ∣ b * ck * B ^ (k - 1)) :
    B ^ (k - 1) ∣ (b * ck * B ^ (k - 1)) / D := by
  set q := (b * ck * B ^ (k - 1)) / D
  have hqD : q * D = b * ck * B ^ (k - 1) := Nat.div_mul_cancel hdvd_D
  set r := padicValNat p ck
  set ck' := Nat.divMaxPow ck p
  have hck_fact : ck' * p ^ r = ck := Nat.divMaxPow_mul_pow_padicValNat p ck
  have hndvd_ck' : ¬ p ∣ ck' := Nat.not_dvd_divMaxPow hp.one_lt hck_pos.ne'
  have hck_lt_pn : ck < p ^ n := by linarith [hb_lt, hB]
  have hr_lt_n : r < n := by
    have hpr_le : p ^ r ≤ ck := by
      rw [← hck_fact]
      have hck'_pos : 0 < ck' := by
        by_contra h0
        have : ck' = 0 := by omega
        rw [this, zero_mul] at hck_fact
        omega
      exact Nat.le_mul_of_pos_left _ hck'_pos
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hpr_le hck_lt_pn)
  have hB1 : 1 ≤ B := by
    have : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
    omega
  have hle_D : (B - 1) * ck ≤ b * B := by
    have : (B - 1) * ck ≤ B * b := Nat.mul_le_mul (Nat.sub_le _ _) hck_lt_b.le
    linarith
  have hD_split : D = (b - ck) * p ^ n + ck := by
    rw [hD_eq]
    zify [hB1, hle_D, hck_lt_b.le]
    rw [hB]
    push_cast
    ring
  have hpn_split : p ^ n = p ^ (n - r) * p ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr_lt_n.le]
  set D' := (b - ck) * p ^ (n - r) + ck'
  have hD_fact : D = D' * p ^ r := by
    rw [hD_split, hpn_split]
    nth_rw 2 [← hck_fact]
    dsimp [D']
    ring
  have hndvd_D' : ¬ p ∣ D' := by
    intro hdvd_sum
    have hdvd_first : p ∣ (b - ck) * p ^ (n - r) :=
      dvd_mul_of_dvd_right (dvd_pow_self p (by omega : n - r ≠ 0)) _
    exact hndvd_ck' ((Nat.dvd_add_right hdvd_first).mp hdvd_sum)
  have hB_pow : B ^ (k - 1) = p ^ (n * (k - 1)) := by
    rw [hB, ← pow_mul]
  have hqD' : q * D' = b * ck' * p ^ (n * (k - 1)) := by
    have hmul : (q * D') * p ^ r = (b * ck' * p ^ (n * (k - 1))) * p ^ r := by
      calc (q * D') * p ^ r = q * (D' * p ^ r) := by ring
        _ = q * D := by rw [← hD_fact]
        _ = b * ck * B ^ (k - 1) := hqD
        _ = b * (ck' * p ^ r) * p ^ (n * (k - 1)) := by rw [← hck_fact, hB_pow]
        _ = (b * ck' * p ^ (n * (k - 1))) * p ^ r := by ring
    exact Nat.mul_right_cancel (pow_pos hp.pos r) hmul
  have hcop_D' : Nat.Coprime (p ^ (n * (k - 1))) D' :=
    (hp.coprime_iff_not_dvd.mpr hndvd_D').pow_left (n * (k - 1))
  have hdvd_prod : p ^ (n * (k - 1)) ∣ D' * q :=
    ⟨b * ck', by linarith [hqD']⟩
  rw [hB_pow]
  exact hcop_D'.dvd_of_dvd_mul_left hdvd_prod

private lemma hasPropPStar_one_of_quotient {B a₀ b ck D : ℕ} (hB : 2 ≤ B) (hck_pos : 0 < ck)
    (hck_lt_b : ck < b) (hb_lt : b < B) (hD_eq : D = b * B - (B - 1) * ck)
    (ha₀D : a₀ * D = b * ck) :
    a₀ < ck ∧ HasPropPStar B 1 1 a₀ b ck := by
  have hB1 : 1 ≤ B := by omega
  have hb_pos : 0 < b := lt_trans hck_pos hck_lt_b
  have ha₀_pos : 0 < a₀ := by
    by_contra h0
    have : a₀ = 0 := by omega
    rw [this, zero_mul] at ha₀D
    exact (Nat.mul_pos hb_pos hck_pos).ne' ha₀D.symm
  have hle_D : (B - 1) * ck ≤ b * B := by
    have : (B - 1) * ck ≤ B * b := Nat.mul_le_mul (Nat.sub_le _ _) hck_lt_b.le
    linarith
  have hb_lt_D : b < D := by
    rw [hD_eq]
    have hstrict : (B - 1) * ck < (B - 1) * b :=
      Nat.mul_lt_mul_of_pos_left hck_lt_b (by omega)
    have hident : b * B - (B - 1) * b = b := by
      zify [hB1, show (B - 1) * b ≤ b * B by
        calc (B - 1) * b ≤ B * b := Nat.mul_le_mul_right b (Nat.sub_le _ _)
          _ = b * B := Nat.mul_comm _ _]
      ring
    omega
  have ha₀_lt_ck : a₀ < ck := by
    have hmul : a₀ * b < ck * b := by
      calc a₀ * b < a₀ * D := Nat.mul_lt_mul_of_pos_left hb_lt_D ha₀_pos
        _ = b * ck := ha₀D
        _ = ck * b := Nat.mul_comm b ck
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hck_lt_B : ck < B := lt_trans hck_lt_b hb_lt
  have heqn : (a₀ * B + b) * ck = a₀ * (b * B ^ 1 + ck) := by
    have hz : (a₀ : ℤ) * ((b : ℤ) * B - ((B : ℤ) - 1) * ck) = (b : ℤ) * ck := by
      have hDz : (D : ℤ) = (b : ℤ) * B - ((B : ℤ) - 1) * ck := by
        rw [hD_eq]
        zify [hB1, hle_D]
      rw [← hDz]
      exact_mod_cast ha₀D
    have hgoal : ((a₀ : ℤ) * B + b) * ck = a₀ * (b * (B : ℤ) ^ 1 + ck) := by
      rw [pow_one]
      linarith
    exact_mod_cast hgoal
  refine ⟨ha₀_lt_ck, ?_⟩
  rw [hasPropPStar_diag_iff, hasPropP_iff]
  refine ⟨⟨hB, le_rfl, le_rfl, ?_, hb_lt, ?_, heqn⟩, ?_, hb_pos.ne', hck_pos.ne', ha₀_lt_ck.ne⟩
  · simpa using lt_trans ha₀_lt_ck hck_lt_B
  · simpa using hck_lt_B
  · simp only [Nat.sub_self, pow_zero]; omega

/-- For prime-power bases `B = p ^ n` (`p` prime, `2 ≤ n`) and `1 ≤ k`, every `P*_k` solution
`[a b c]` satisfies `a_i = b` for all `i ≠ 0`, `c_i = b` for all `i ≠ k - 1`, `p ∣ c % B`,
and is the `(k - 1)`-fold middle-digit extension of a `P*_1` solution `[a₀ b (c % B)]`. -/
theorem pn_extension_digits {B p n k a b c : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hB : B = p ^ n)
    (hk : 1 ≤ k) (h : HasPropPStar B k k a b c) :
    (∀ i : Fin k, i.val ≠ 0 → blockDigit B k a i = b) ∧
    (∀ i : Fin k, i.val ≠ k - 1 → blockDigit B k c i = b) ∧
    p ∣ c % B ∧
    ∃ a₀ : ℕ, a₀ < B ∧ HasPropPStar B 1 1 a₀ b (c % B) ∧
      concatBlocks B k a b c =
        extendNumberIter B 1 (k - 1) (concatBlocks B 1 a₀ b (c % B)) := by
  have hB4 : 4 ≤ B := by
    rw [hB]
    calc 4 = 2 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have hB2 : 2 ≤ B := by omega
  obtain ⟨hck_lt_b, hc_digits⟩ := last_block_digits h
  obtain ⟨hgcd_ck, _⟩ := gcds_of_hasPropPStar h
  have hp_dvd_ck : p ∣ c % B := by
    have hgcd' : 1 < Nat.gcd (c % B) (p ^ n) := by rwa [← hB]
    exact prime_dvd_of_one_lt_gcd_pow hp hgcd'
  have hck_pos : 0 < c % B := Nat.pos_of_ne_zero (last_digit_ne_zero h)
  obtain ⟨_, hc_eq, hdvd_D, ha_eq⟩ := blocks_closed_form h
  set ck := c % B
  set D := b * B - (B - 1) * ck
  set q := (b * ck * B ^ (k - 1)) / D
  have hpow_dvd_q : B ^ (k - 1) ∣ q :=
    pow_dvd_quotient_of_prime_pow hp hB hck_pos hck_lt_b h.b_lt rfl hdvd_D
  set a₀ := q / B ^ (k - 1)
  have hq_eq : q = a₀ * B ^ (k - 1) := (Nat.div_mul_cancel hpow_dvd_q).symm
  have ha₀D : a₀ * D = b * ck := by
    have hqD : q * D = b * ck * B ^ (k - 1) := Nat.div_mul_cancel hdvd_D
    have hmul : (a₀ * D) * B ^ (k - 1) = (b * ck) * B ^ (k - 1) := by
      calc (a₀ * D) * B ^ (k - 1) = (a₀ * B ^ (k - 1)) * D := by ring
        _ = q * D := by rw [← hq_eq]
        _ = b * ck * B ^ (k - 1) := hqD
    exact Nat.mul_right_cancel (pow_pos (by omega : 0 < B) (k - 1)) hmul
  obtain ⟨ha₀_lt_ck, hP1⟩ :=
    hasPropPStar_one_of_quotient hB2 hck_pos hck_lt_b h.b_lt rfl ha₀D
  have hck_lt_B : ck < B := lt_trans hck_lt_b h.b_lt
  have ha₀_lt_B : a₀ < B := lt_trans ha₀_lt_ck hck_lt_B
  have ha_form : a = b * Nat.repunit B (k - 1) + a₀ * B ^ (k - 1) := by
    rw [ha_eq, hq_eq]
  have hM_eq : (B ^ k - B) / (B - 1) = B * Nat.repunit B (k - 1) := by
    have hB1 : 1 ≤ B := by omega
    have hpow : B ^ k = B * B ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have hpow_ge : 1 ≤ B ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    have hrep : (B - 1) * Nat.repunit B (k - 1) = B ^ (k - 1) - 1 :=
      Nat.sub_one_mul_repunit B (k - 1)
    have hnum : B ^ k - B = (B * Nat.repunit B (k - 1)) * (B - 1) := by
      zify [hB1, show B ≤ B ^ k by rw [hpow]; exact Nat.le_mul_of_pos_right B hpow_ge]
      have hrz : ((B : ℤ) - 1) * Nat.repunit B (k - 1) = (B : ℤ) ^ (k - 1) - 1 := by
        zify [hB1, hpow_ge] at hrep
        exact hrep
      have hpowz : (B : ℤ) ^ k = (B : ℤ) * (B : ℤ) ^ (k - 1) := by exact_mod_cast hpow
      rw [hpowz]
      calc (B : ℤ) * (B : ℤ) ^ (k - 1) - B
          = (B : ℤ) * ((B : ℤ) ^ (k - 1) - 1) := by ring
        _ = (B : ℤ) * (((B : ℤ) - 1) * Nat.repunit B (k - 1)) := by rw [← hrz]
        _ = (B : ℤ) * Nat.repunit B (k - 1) * ((B : ℤ) - 1) := by ring
    rw [hnum, Nat.mul_div_cancel _ (by omega : 0 < B - 1)]
  have hc_form : c = b * (B * Nat.repunit B (k - 1)) + ck := by
    rwa [hM_eq] at hc_eq
  have ha_digits : ∀ i : Fin k, i.val ≠ 0 → blockDigit B k a i = b := by
    intro i hi0
    set m := k - 1
    have hj_lt : i.val - 1 < m := by omega
    let j : Fin m := ⟨i.val - 1, hj_lt⟩
    have hcast : blockDigit B k a i = blockDigit B (m + 1) a j.succ := by
      rw [blockDigit_def, blockDigit_def]
      have hexp : k - 1 - i.val = m + 1 - 1 - j.succ.val := by
        simp only [Fin.val_succ, j]
        omega
      rw [hexp]
    rw [hcast, ha_form, show b * Nat.repunit B m + a₀ * B ^ m =
      a₀ * B ^ m + b * Nat.repunit B m by ring]
    rw [blockDigit_extendRight_succ hB2 j]
    exact blockDigit_mul_repunit hB2 h.b_lt j
  have hconcat_eq :
      concatBlocks B k a b c =
        extendNumberIter B 1 (k - 1) (concatBlocks B 1 a₀ b ck) := by
    rw [extendNumberIter_concatBlocks_one hB2 h.b_lt hck_lt_B (k - 1),
      show 1 + (k - 1) = k by omega, ← ha_form, ← hc_form]
  exact ⟨ha_digits, hc_digits, hp_dvd_ck, a₀, ha₀_lt_B, hP1, hconcat_eq⟩

/-- Explicit leading-digit refinement of `pn_extension_digits`: the `P*_1` seed `[a_1 b c_k]`
has leading digit `a_1 = blockDigit B k a ⟨0, hk⟩`. -/
theorem pn_extension_leading_digit {B p n k a b c : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hB : B = p ^ n) (hk : 1 ≤ k) (h : HasPropPStar B k k a b c) :
    HasPropPStar B 1 1 (blockDigit B k a ⟨0, hk⟩) b (c % B) ∧
      concatBlocks B k a b c =
        extendNumberIter B 1 (k - 1)
          (concatBlocks B 1 (blockDigit B k a ⟨0, hk⟩) b (c % B)) := by
  obtain ⟨_, _, _, a₀, ha₀_lt_B, hP1, hconcat⟩ := pn_extension_digits hp hn hB hk h
  have hB2 : 2 ≤ B := h.two_le_base
  have hck_lt_B : c % B < B := Nat.mod_lt c (by omega)
  have hiter := extendNumberIter_concatBlocks_one (a₀ := a₀) hB2 h.b_lt hck_lt_B (k - 1)
  rw [show 1 + (k - 1) = k by omega] at hiter
  have hc_ext_lt : b * (B * Nat.repunit B (k - 1)) + c % B < B ^ k := by
    simpa [show 1 + (k - 1) = k by omega] using
      mul_base_repunit_add_lt_pow (m := k - 1) hB2 h.b_lt hck_lt_B
  obtain ⟨ha_eq, _, _⟩ :=
    concatBlocks_inj h.b_lt h.c_lt h.b_lt hc_ext_lt (hconcat.trans hiter)
  have hrep_lt : b * Nat.repunit B (k - 1) < B ^ (k - 1) := by
    have hpow_ge : 1 ≤ B ^ (k - 1) := Nat.one_le_pow _ B (by omega)
    calc b * Nat.repunit B (k - 1)
        ≤ (B - 1) * Nat.repunit B (k - 1) := Nat.mul_le_mul_right _ (by have := h.b_lt; omega)
      _ = B ^ (k - 1) - 1 := Nat.sub_one_mul_repunit B (k - 1)
      _ < B ^ (k - 1) := by omega
  have ha₀_eq : blockDigit B k a ⟨0, hk⟩ = a₀ := by
    set m := k - 1
    have hk_eq : k = m + 1 := by omega
    have hcast : blockDigit B k a ⟨0, hk⟩ = blockDigit B (m + 1) a ⟨0, Nat.succ_pos m⟩ := by
      simp [blockDigit_def, hk_eq]
    rw [hcast, ha_eq, show b * Nat.repunit B m + a₀ * B ^ m =
      a₀ * B ^ m + b * Nat.repunit B m by ring]
    exact blockDigit_extendRight_zero ha₀_lt_B hrep_lt
  rw [ha₀_eq]
  exact ⟨hP1, hconcat⟩

/-! ### Prime-Power Saturation at `k = 1` -/

/-- For every prime `p`, exponent `2 ≤ n`, and block width `1 ≤ k`, `solutionsPStar (p ^ n) k` is
the image of `solutionsPStar (p ^ n) 1` under `(k - 1)`-fold middle-digit extension. -/
theorem solutionsPStar_prime_pow_eq_image {p n k : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    solutionsPStar (p ^ n) k =
      (solutionsPStar (p ^ n) 1).image (extendNumberIter (p ^ n) 1 (k - 1)) := by
  set B := p ^ n
  ext N
  rw [Finset.mem_image]
  constructor
  · intro hN
    have hP := (mem_solutionsPStar_iff.mp hN).2
    have hN_eq := eq_concatBlocks_of_mem_solutionsPStar hN
    obtain ⟨_, _, _, a₀, _, hP1, hconcat⟩ := pn_extension_digits hp hn rfl hk hP
    refine ⟨concatBlocks B 1 a₀ ((N / B ^ k) % B) ((N % B ^ k) % B), ?_, ?_⟩
    · exact (concatBlocks_mem_solutionsPStar_iff hP1.b_lt hP1.c_lt).mpr hP1
    · exact (hN_eq.trans hconcat).symm
  · rintro ⟨N₀, hN₀, rfl⟩
    have hmem := extendNumberIter_mem_solutionsPStar (m := k - 1) le_rfl hN₀
    rwa [show 1 + (k - 1) = k by omega] at hmem

/-- For prime-power bases `B = p ^ n` (`p` prime, `2 ≤ n`) and `1 ≤ k`, every `P*_k` solution
is a `(k - 1)`-fold extension of a `P*_1` solution, and `solutionsPStar (p ^ n) k` has the same
cardinality as `solutionsPStar (p ^ n) 1`. -/
theorem base_pn_all_extensions {p n k : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (∀ N ∈ solutionsPStar (p ^ n) k,
      ∃ N₀ ∈ solutionsPStar (p ^ n) 1, N = extendNumberIter (p ^ n) 1 (k - 1) N₀) ∧
    (solutionsPStar (p ^ n) k).card = (solutionsPStar (p ^ n) 1).card := by
  have himg := solutionsPStar_prime_pow_eq_image hp hn hk
  refine ⟨?_, ?_⟩
  · intro N hN
    rw [himg, Finset.mem_image] at hN
    rcases hN with ⟨N₀, hN₀, rfl⟩
    exact ⟨N₀, hN₀, rfl⟩
  · rw [himg]
    exact Finset.card_image_of_injOn (extendNumberIter_injOn_solutionsPStar (p ^ n) 1 (k - 1)
      le_rfl)

/-- Extension characterization for all positive prime powers `B = p ^ n` (`1 ≤ n`), covering the
prime case `n = 1` (`solutionsPStar p k = ∅`) alongside `2 ≤ n`. -/
theorem base_pn_all_extensions_of_one_le {p n k : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (∀ N ∈ solutionsPStar (p ^ n) k,
      ∃ N₀ ∈ solutionsPStar (p ^ n) 1, N = extendNumberIter (p ^ n) 1 (k - 1) N₀) ∧
    (solutionsPStar (p ^ n) k).card = (solutionsPStar (p ^ n) 1).card := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hemp : ∀ m, 1 ≤ m → solutionsPStar (p ^ 1) m = ∅ := by
      intro m hm
      rw [pow_one]
      ext N
      simp only [Finset.notMem_empty, iff_false]
      intro hN
      exact (exists_solution_iff_composite hp.two_le hm).mp ⟨N, hN⟩ hp
    rw [hemp k hk, hemp 1 le_rfl]
    simp
  · exact base_pn_all_extensions hp hn2 hk

/-- Prime-power extension characterization stated directly on an integer base `2 ≤ B` with
`B = p ^ n` (`p` prime): every `P*_k` solution (`1 ≤ k`) is a `(k - 1)`-fold middle-digit
extension of a `P*_1` solution, and `(solutionsPStar B k).card = (solutionsPStar B 1).card`. -/
theorem base_pn_all_extensions_of_eq_pow {B p n k : ℕ} (hp : p.Prime) (hB2 : 2 ≤ B)
    (hB : B = p ^ n) (hk : 1 ≤ k) :
    (∀ N ∈ solutionsPStar B k,
      ∃ N₀ ∈ solutionsPStar B 1, N = extendNumberIter B 1 (k - 1) N₀) ∧
    (solutionsPStar B k).card = (solutionsPStar B 1).card := by
  have hn : 1 ≤ n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hB; omega
    · omega
  subst hB
  exact base_pn_all_extensions_of_one_le hp hn hk

/-! ### Complete Base-`9` (`B = 3 ^ 2`) Solution Family -/

/-- The base-`9` numeral `143_9` (`= 120`) belongs to `solutionsPStar 9 1`. -/
theorem mem_base9_143_solutionsPStar : Nat.ofDigits 9 [3, 4, 1] ∈ solutionsPStar 9 1 := by
  have heq : Nat.ofDigits 9 [3, 4, 1] = concatBlocks 9 1 1 4 3 := by
    simp [Nat.ofDigits_cons, Nat.ofDigits_nil, concatBlocks_def]
  rw [heq, concatBlocks_mem_solutionsPStar_iff (by decide) (by decide),
    hasPropPStar_diag_iff, hasPropP_iff]
  decide

/-- The base-`9` numeral `286_9` (`= 240`) belongs to `solutionsPStar 9 1`. -/
theorem mem_base9_286_solutionsPStar : Nat.ofDigits 9 [6, 8, 2] ∈ solutionsPStar 9 1 := by
  have heq : Nat.ofDigits 9 [6, 8, 2] = concatBlocks 9 1 2 8 6 := by
    simp [Nat.ofDigits_cons, Nat.ofDigits_nil, concatBlocks_def]
  rw [heq, concatBlocks_mem_solutionsPStar_iff (by decide) (by decide),
    hasPropPStar_diag_iff, hasPropP_iff]
  decide

/-- The base-`9` numeral `14443_9` (`= 9840`) belongs to `solutionsPStar 9 2`. -/
theorem mem_base9_14443_solutionsPStar : Nat.ofDigits 9 [3, 4, 4, 4, 1] ∈ solutionsPStar 9 2 := by
  have heq : Nat.ofDigits 9 [3, 4, 4, 4, 1] = concatBlocks 9 2 13 4 39 := by
    simp [Nat.ofDigits_cons, Nat.ofDigits_nil, concatBlocks_def]
  rw [heq, concatBlocks_mem_solutionsPStar_iff (by decide) (by decide),
    hasPropPStar_diag_iff, hasPropP_iff]
  decide

/-- The base-`9` numeral `28886_9` (`= 19680`) belongs to `solutionsPStar 9 2`. -/
theorem mem_base9_28886_solutionsPStar : Nat.ofDigits 9 [6, 8, 8, 8, 2] ∈ solutionsPStar 9 2 := by
  have heq : Nat.ofDigits 9 [6, 8, 8, 8, 2] = concatBlocks 9 2 26 8 78 := by
    simp [Nat.ofDigits_cons, Nat.ofDigits_nil, concatBlocks_def]
  rw [heq, concatBlocks_mem_solutionsPStar_iff (by decide) (by decide),
    hasPropPStar_diag_iff, hasPropP_iff]
  decide

/-- In base `9 = 3 ^ 2`, the `P*_1` solutions are precisely `143_9` (`= 120`) and `286_9`
(`= 240`). -/
theorem solutionsPStar_nine_one :
    solutionsPStar 9 1 = {Nat.ofDigits 9 [3, 4, 1], Nat.ofDigits 9 [6, 8, 2]} := by
  ext N
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hN
    have hP := (mem_solutionsPStar_iff.mp hN).2
    have hN_eq := eq_concatBlocks_of_mem_solutionsPStar hN
    set a := N / 9 ^ (1 + 1)
    set b := (N / 9 ^ 1) % 9
    set c := N % 9 ^ 1
    have hc_lt : c < 9 := by simpa using hP.c_lt
    have hc_mod : c % 9 = c := Nat.mod_eq_of_lt hc_lt
    have hb_lt : b < 9 := hP.b_lt
    obtain ⟨hc_lt_b, _⟩ := last_block_digits hP
    rw [hc_mod] at hc_lt_b
    obtain ⟨_, _, h3_dvd, _⟩ :=
      pn_extension_digits Nat.prime_three (by decide : 2 ≤ 2) (by decide : 9 = 3 ^ 2) le_rfl hP
    rw [hc_mod] at h3_dvd
    have hc_pos : 0 < c := hP.c_pos
    obtain ⟨_, _, hdvd_D, ha_eq⟩ := blocks_closed_form hP
    simp only [hc_mod, Nat.sub_self, Nat.repunit_zero, Nat.mul_zero, Nat.zero_add, pow_zero,
      Nat.mul_one] at hdvd_D ha_eq
    obtain ⟨u, hc_u⟩ := h3_dvd
    have hc_cases : c = 3 ∨ c = 6 := by omega
    rcases hc_cases with hc_val | hc_val
    · have hb_cases : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
      rcases hb_cases with hb | hb | hb | hb | hb
      · left
        rw [hN_eq, ha_eq, hb, hc_val]
        simp [Nat.ofDigits_cons, Nat.ofDigits_nil, concatBlocks_def]
      · rw [hb, hc_val] at hdvd_D; exfalso; revert hdvd_D; decide
      · rw [hb, hc_val] at hdvd_D; exfalso; revert hdvd_D; decide
      · rw [hb, hc_val] at hdvd_D; exfalso; revert hdvd_D; decide
      · rw [hb, hc_val] at hdvd_D; exfalso; revert hdvd_D; decide
    · have hb_cases : b = 7 ∨ b = 8 := by omega
      rcases hb_cases with hb | hb
      · rw [hb, hc_val] at hdvd_D; exfalso; revert hdvd_D; decide
      · right
        rw [hN_eq, ha_eq, hb, hc_val]
        simp [Nat.ofDigits_cons, Nat.ofDigits_nil, concatBlocks_def]
  · rintro (rfl | rfl)
    · exact mem_base9_143_solutionsPStar
    · exact mem_base9_286_solutionsPStar

/-- Every `P*_k` solution (`1 ≤ k`) in base `9 = 3 ^ 2` is the `(k - 1)`-fold middle-digit
extension of `143_9` or `286_9`. -/
theorem base9_solution_family {k : ℕ} (hk : 1 ≤ k) {N : ℕ} (hN : N ∈ solutionsPStar 9 k) :
    N = extendNumberIter 9 1 (k - 1) (Nat.ofDigits 9 [3, 4, 1]) ∨
      N = extendNumberIter 9 1 (k - 1) (Nat.ofDigits 9 [6, 8, 2]) := by
  have h9 : (9 : ℕ) = 3 ^ 2 := by decide
  rw [h9] at hN
  obtain ⟨hsurj, _⟩ := base_pn_all_extensions Nat.prime_three (by decide : 2 ≤ 2) hk
  obtain ⟨N₀, hN₀, rfl⟩ := hsurj N hN
  rw [← h9, solutionsPStar_nine_one, Finset.mem_insert, Finset.mem_singleton] at hN₀
  rcases hN₀ with rfl | rfl
  · left; rw [← h9]
  · right; rw [← h9]

/-- Complete base-`9` digit classification: for `1 ≤ k`, `N ∈ solutionsPStar 9 k` if and only if
its base-`9` digits have the form `14...43` or `28...86`. -/
theorem mem_solutionsPStar_nine_iff {k N : ℕ} (hk : 1 ≤ k) :
    N ∈ solutionsPStar 9 k ↔
      N = Nat.ofDigits 9 (3 :: List.replicate (2 * k - 1) 4 ++ [1]) ∨
        N = Nat.ofDigits 9 (6 :: List.replicate (2 * k - 1) 8 ++ [2]) := by
  have h143 : extendNumberIter 9 1 (k - 1) (Nat.ofDigits 9 [3, 4, 1]) =
      Nat.ofDigits 9 (3 :: List.replicate (2 * k - 1) 4 ++ [1]) := by
    have hc1 : Nat.ofDigits 9 [3, 4, 1] = concatBlocks 9 1 1 4 3 := by
      simp [Nat.ofDigits_cons, Nat.ofDigits_nil, concatBlocks_def]
    rw [hc1, extendNumberIter_concatBlocks_one (by decide) (by decide) (by decide) (k - 1),
      concatBlocks_repunit_eq_ofDigits, show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
  have h286 : extendNumberIter 9 1 (k - 1) (Nat.ofDigits 9 [6, 8, 2]) =
      Nat.ofDigits 9 (6 :: List.replicate (2 * k - 1) 8 ++ [2]) := by
    have hc2 : Nat.ofDigits 9 [6, 8, 2] = concatBlocks 9 1 2 8 6 := by
      simp [Nat.ofDigits_cons, Nat.ofDigits_nil, concatBlocks_def]
    rw [hc2, extendNumberIter_concatBlocks_one (by decide) (by decide) (by decide) (k - 1),
      concatBlocks_repunit_eq_ofDigits, show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
  rw [← h143, ← h286]
  constructor
  · exact base9_solution_family hk
  · rintro (rfl | rfl)
    · have hmem := extendNumberIter_mem_solutionsPStar (m := k - 1) le_rfl
        mem_base9_143_solutionsPStar
      rwa [show 1 + (k - 1) = k by omega] at hmem
    · have hmem := extendNumberIter_mem_solutionsPStar (m := k - 1) le_rfl
        mem_base9_286_solutionsPStar
      rwa [show 1 + (k - 1) = k by omega] at hmem

/-- For every `1 ≤ k`, base `9 = 3 ^ 2` has exactly `2` solutions of `P*_k`. -/
theorem card_solutionsPStar_nine {k : ℕ} (hk : 1 ≤ k) :
    (solutionsPStar 9 k).card = 2 := by
  have h9 : (9 : ℕ) = 3 ^ 2 := by decide
  rw [h9, (base_pn_all_extensions Nat.prime_three (by decide : 2 ≤ 2) hk).2, ← h9,
    solutionsPStar_nine_one]
  refine Finset.card_pair ?_
  simp [Nat.ofDigits_cons, Nat.ofDigits_nil]

end Papers.arxiv_2302_00479
