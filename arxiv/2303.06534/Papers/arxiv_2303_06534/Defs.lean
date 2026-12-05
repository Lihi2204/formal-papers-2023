module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Harrington, Matthew Litman, Tony W.
   H. Wong, "Every arithmetic progression contains infinitely many $b$-Niven numbers",
   arXiv:2303.06534 (v1), https://arxiv.org/abs/2303.06534v1, DOI:
   https://doi.org/10.1017/S0004972723000758. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Defs

import PaperLib.Data.Nat.RadixCarry
import PaperLib.NumberTheory.Diophantine.FrobeniusThreshold

/-!
# Base-`b` Niven Numbers, Positive Arithmetic Progressions, and Elementary Lemmas

This module establishes the foundational definitions and elementary number-theoretic lemmas for
formalizing the infinitude of `b`-Niven numbers in arbitrary arithmetic progressions:

1. **`b`-Niven numbers** (`Papers.arxiv_2303_06534.IsNiven`): positive integers divisible by the
   sum of their base-`b` digits for a base `b ≥ 2`, together with the equivalence between Mathlib's
   `Nat.digits b n` and the positional floor-log expansion
   `∑ i ∈ Finset.Icc 0 ⌊Real.logb b n⌋₊, n / b ^ i % b`.
2. **Positive arithmetic progressions** (`Papers.arxiv_2303_06534.arithProgPos`): sets
   `{m * x + r | 0 < x}` with divisibility and shift monotonicity.
3. **Signed Frobenius coin lemma** (`Papers.arxiv_2303_06534.exists_nat_add_mul_eq_of_same_sign`,
   `Papers.arxiv_2303_06534.exists_add_mul_eq_of_coprime`): representing any same-sign integer `w`
   with `(|u| - 1) * (|v| - 1) ≤ |w|` as `g * u + h * v` for `g, h : ℕ` when `u * v ≥ 0` and
   `Int.gcd u v = 1`.
4. **Digit-sum modular and upper-bound lemmas**: divisibility invariance for `d ∣ b - 1`
   (`Papers.arxiv_2303_06534.dvd_iff_dvd_sum_digits_of_dvd_sub_one`), the ceiling-log bound
   (`Papers.arxiv_2303_06534.sum_digits_le_mul_ceil_logb`), and the carry identity for products
   (`Papers.arxiv_2303_06534.exists_int_sum_digits_mul_eq`).
5. **Carry-free block digit-sum evaluations** (`Papers.arxiv_2303_06534.sum_digits_mul_pow`,
   `Papers.arxiv_2303_06534.sum_digits_add_mul_pow_of_lt`,
   `Papers.arxiv_2303_06534.sum_digits_add_sum_mul_pow`,
   `Papers.arxiv_2303_06534.digits_repeatBlock_length_and_sum`).

## Main declarations

* `Papers.arxiv_2303_06534.IsNiven`, `Papers.arxiv_2303_06534.isNiven_def`,
  `Papers.arxiv_2303_06534.isNiven_iff`, `Papers.arxiv_2303_06534.instDecidableIsNiven`,
  `Papers.arxiv_2303_06534.IsNiven.two_le`, `Papers.arxiv_2303_06534.IsNiven.pos`,
  `Papers.arxiv_2303_06534.IsNiven.dvd`
* `Papers.arxiv_2303_06534.sum_digits_eq_sum_Icc_natFloor_logb`,
  `Papers.arxiv_2303_06534.eq_sum_Icc_natFloor_logb_digit`
* `Papers.arxiv_2303_06534.isNiven_ten_eighteen`,
  `Papers.arxiv_2303_06534.not_isNiven_ten_eleven`,
  `Papers.arxiv_2303_06534.not_isNiven_ten_zero`, `Papers.arxiv_2303_06534.not_isNiven_one_five`
* `Papers.arxiv_2303_06534.arithProgPos`, `Papers.arxiv_2303_06534.arithProgPos_def`,
  `Papers.arxiv_2303_06534.mem_arithProgPos_iff`,
  `Papers.arxiv_2303_06534.arithProgPos_subset_arithProgPos_of_dvd`,
  `Papers.arxiv_2303_06534.arithProgPos_shift_subset`
* `Papers.arxiv_2303_06534.same_sign_iff_of_mul_nonneg`,
  `Papers.arxiv_2303_06534.exists_nat_add_mul_eq_of_same_sign`,
  `Papers.arxiv_2303_06534.exists_add_mul_eq_of_coprime`
* `Papers.arxiv_2303_06534.dvd_iff_dvd_sum_digits_of_dvd_sub_one`,
  `Papers.arxiv_2303_06534.sum_digits_le_mul_clog_of_one_le`,
  `Papers.arxiv_2303_06534.sum_digits_le_mul_ceil_logb`,
  `Papers.arxiv_2303_06534.exists_int_sum_digits_mul_eq`
* `Papers.arxiv_2303_06534.sum_digits_pos`, `Papers.arxiv_2303_06534.sum_digits_mul_pow`,
  `Papers.arxiv_2303_06534.sum_digits_add_mul_pow_of_lt`,
  `Papers.arxiv_2303_06534.sum_digits_add_sum_mul_pow`,
  `Papers.arxiv_2303_06534.digits_repeatBlock_length_and_sum`

## Source correspondence

* `main.tex` (`arXiv:2303.06534v1`):
  * Section 1: `Papers.arxiv_2303_06534.IsNiven`,
    `Papers.arxiv_2303_06534.sum_digits_eq_sum_Icc_natFloor_logb`,
    `Papers.arxiv_2303_06534.eq_sum_Icc_natFloor_logb_digit`
  * : `Papers.arxiv_2303_06534.exists_nat_add_mul_eq_of_same_sign`
  * : `Papers.arxiv_2303_06534.dvd_iff_dvd_sum_digits_of_dvd_sub_one`
  * : `Papers.arxiv_2303_06534.sum_digits_le_mul_ceil_logb`
  * Section 2 ($\mathcal{S}_{m,r}$): `Papers.arxiv_2303_06534.arithProgPos`
  * : `Papers.arxiv_2303_06534.exists_int_sum_digits_mul_eq`
-/

public section

namespace Papers.arxiv_2303_06534

/-! ### `b`-Niven Numbers and Base-`b` Digit Expansions -/

/-- A positive natural number `n` is a **`b`-Niven number** (for base `b ≥ 2`) if the sum of its
base-`b` digits divides `n`. -/
@[expose] def IsNiven (b n : ℕ) : Prop :=
  2 ≤ b ∧ 0 < n ∧ (Nat.digits b n).sum ∣ n

/-- Definitional expansion of `Papers.arxiv_2303_06534.IsNiven`. -/
theorem isNiven_def (b n : ℕ) :
    IsNiven b n = (2 ≤ b ∧ 0 < n ∧ (Nat.digits b n).sum ∣ n) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2303_06534.IsNiven`. -/
@[simp, grind =]
theorem isNiven_iff {b n : ℕ} :
    IsNiven b n ↔ 2 ≤ b ∧ 0 < n ∧ (Nat.digits b n).sum ∣ n :=
  Iff.rfl

/-- Computable decidability of `Papers.arxiv_2303_06534.IsNiven`. -/
instance instDecidableIsNiven (b n : ℕ) : Decidable (IsNiven b n) :=
  inferInstanceAs (Decidable (2 ≤ b ∧ 0 < n ∧ (Nat.digits b n).sum ∣ n))

/-- Extraction of the base bound `2 ≤ b` from `Papers.arxiv_2303_06534.IsNiven b n`. -/
theorem IsNiven.two_le {b n : ℕ} (h : IsNiven b n) : 2 ≤ b :=
  h.1

/-- Extraction of positivity `0 < n` from `Papers.arxiv_2303_06534.IsNiven b n`. -/
theorem IsNiven.pos {b n : ℕ} (h : IsNiven b n) : 0 < n :=
  h.2.1

/-- Extraction of digit-sum divisibility `(Nat.digits b n).sum ∣ n` from
`Papers.arxiv_2303_06534.IsNiven b n`. -/
theorem IsNiven.dvd {b n : ℕ} (h : IsNiven b n) : (Nat.digits b n).sum ∣ n :=
  h.2.2

private lemma list_sum_eq_sum_range_getD (l : List ℕ) :
    l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [Nat.add_comm]

private lemma list_mapIdx_sum_eq_sum_range_getD (l : List ℕ) (f : ℕ → ℕ → ℕ) :
    (l.mapIdx f).sum = ∑ i ∈ Finset.range l.length, f i (l.getD i 0) := by
  induction l generalizing f with
  | nil => simp
  | cons hd tl ih =>
    rw [List.mapIdx_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [Nat.add_comm]

private lemma range_add_one_eq_Icc_zero (k : ℕ) : Finset.range (k + 1) = Finset.Icc 0 k := by
  ext i
  simp only [Finset.mem_range, Finset.mem_Icc]
  omega

/-- For `2 ≤ b` and `0 < n`, the sum of `Nat.digits b n` equals the sum of the base-`b` digits
`n / b ^ i % b` over `0 ≤ i ≤ ⌊Real.logb b n⌋₊`. -/
theorem sum_digits_eq_sum_Icc_natFloor_logb {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    (Nat.digits b n).sum =
      ∑ i ∈ Finset.Icc 0 ⌊Real.logb (b : ℝ) (n : ℝ)⌋₊, n / b ^ i % b := by
  rw [list_sum_eq_sum_range_getD, Nat.length_digits b n (by omega) hn.ne',
    Real.natFloor_logb_natCast, range_add_one_eq_Icc_zero]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.getD_digits n i hb

/-- For `2 ≤ b` and `0 < n`, `n` equals
`∑ i ∈ Finset.Icc 0 ⌊Real.logb b n⌋₊, (n / b ^ i % b) * b ^ i`. -/
theorem eq_sum_Icc_natFloor_logb_digit {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    n = ∑ i ∈ Finset.Icc 0 ⌊Real.logb (b : ℝ) (n : ℝ)⌋₊, (n / b ^ i % b) * b ^ i := by
  conv_lhs => rw [← Nat.eq_mapIdx_digits_sum b n]
  rw [list_mapIdx_sum_eq_sum_range_getD, Nat.length_digits b n (by omega) hn.ne',
    Real.natFloor_logb_natCast, range_add_one_eq_Icc_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.getD_digits n i hb]

/-- Positive benchmark: `18` is a `10`-Niven number (`1 + 8 = 9` divides `18`). -/
theorem isNiven_ten_eighteen : IsNiven 10 18 := by
  decide

/-- Negative benchmark: `11` is not a `10`-Niven number (`2 ∤ 11`). -/
theorem not_isNiven_ten_eleven : ¬ IsNiven 10 11 := by
  decide

/-- Negative benchmark: `0` is not a `10`-Niven number (must be strictly positive). -/
theorem not_isNiven_ten_zero : ¬ IsNiven 10 0 := by
  decide

/-- Negative benchmark: unary base `b = 1` does not satisfy `IsNiven 1 5` (`2 ≤ b` fails). -/
theorem not_isNiven_one_five : ¬ IsNiven 1 5 := by
  decide

/-! ### Positive Arithmetic Progressions -/

/-- The positive arithmetic progression `{m * x + r : x ∈ ℕ, 0 < x}`. -/
@[expose] def arithProgPos (m r : ℕ) : Set ℕ :=
  {n : ℕ | ∃ x : ℕ, 0 < x ∧ n = m * x + r}

/-- Definitional expansion of `Papers.arxiv_2303_06534.arithProgPos`. -/
theorem arithProgPos_def (m r : ℕ) :
    arithProgPos m r = {n : ℕ | ∃ x : ℕ, 0 < x ∧ n = m * x + r} :=
  rfl

/-- Membership characterization of `Papers.arxiv_2303_06534.arithProgPos`. -/
@[simp, grind =]
theorem mem_arithProgPos_iff {m r n : ℕ} :
    n ∈ arithProgPos m r ↔ ∃ x : ℕ, 0 < x ∧ n = m * x + r :=
  Iff.rfl

/-- Passing to a positive multiple `m₂` of `m₁` yields a sub-progression of `arithProgPos m₁ r`. -/
theorem arithProgPos_subset_arithProgPos_of_dvd {m₁ m₂ r : ℕ} (hm : m₁ ∣ m₂) (hm₂ : 0 < m₂) :
    arithProgPos m₂ r ⊆ arithProgPos m₁ r := by
  rintro n ⟨x, hx, rfl⟩
  obtain ⟨k, rfl⟩ := hm
  have hk : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    simp [this] at hm₂
  refine ⟨k * x, Nat.mul_pos hk hx, ?_⟩
  ring

/-- Shifting the starting offset forward by a multiple `s * m` preserves membership in
`arithProgPos m r`. -/
theorem arithProgPos_shift_subset (m r s : ℕ) :
    arithProgPos m (s * m + r) ⊆ arithProgPos m r := by
  rintro n ⟨x, hx, rfl⟩
  refine ⟨x + s, by omega, ?_⟩
  ring

/-! ### Signed Frobenius Coin Lemma -/

/-- When `0 ≤ u * v` and `Int.gcd u v = 1`, sharing the sign of both `u` and `v` (`0 ≤ u * w` and
`0 ≤ v * w`) is equivalent to having `(u, v, w)` all nonnegative or all nonpositive. -/
theorem same_sign_iff_of_mul_nonneg {u v w : ℤ} (huv : 0 ≤ u * v) (hgcd : Int.gcd u v = 1) :
    (0 ≤ u * w ∧ 0 ≤ v * w) ↔ ((0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w) ∨ (u ≤ 0 ∧ v ≤ 0 ∧ w ≤ 0)) := by
  constructor
  · rintro ⟨huw, hvw⟩
    have huv_cases : (0 ≤ u ∧ 0 ≤ v) ∨ (u ≤ 0 ∧ v ≤ 0) := by
      rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
      · right
        refine ⟨hu_neg.le, ?_⟩
        nlinarith
      · rcases le_total 0 v with hv | hv
        · exact Or.inl ⟨le_rfl, hv⟩
        · exact Or.inr ⟨le_rfl, hv⟩
      · left
        refine ⟨hu_pos.le, ?_⟩
        nlinarith
    rcases huv_cases with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩
    · left
      refine ⟨hu0, hv0, ?_⟩
      rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · have hv_abs : v.natAbs = 1 := by simpa using hgcd
        have hv1 : v = 1 := by omega
        subst hv1
        linarith
      · nlinarith
    · right
      refine ⟨hu0, hv0, ?_⟩
      rcases eq_or_lt_of_le hu0 with rfl | hu_neg
      · have hv_abs : v.natAbs = 1 := by simpa using hgcd
        have hv1 : v = -1 := by omega
        subst hv1
        linarith
      · nlinarith
  · rintro (⟨hu0, hv0, hw0⟩ | ⟨hu0, hv0, hw0⟩)
    · exact ⟨mul_nonneg hu0 hw0, mul_nonneg hv0 hw0⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos hu0 hw0, mul_nonneg_of_nonpos_of_nonpos hv0 hw0⟩

private lemma exists_nat_add_mul_eq_of_nonneg {u v w : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw0 : 0 ≤ w) (hgcd : Int.gcd u v = 1) (hw : (|u| - 1) * (|v| - 1) ≤ |w|) :
    ∃ g h : ℕ, w = g * u + h * v := by
  lift u to ℕ using hu
  lift v to ℕ using hv
  lift w to ℕ using hw0
  have hgcd' : Nat.Coprime u v := by simpa [Nat.Coprime] using hgcd
  have hle : u.pred * v.pred ≤ w := by
    have hpred : (u.pred * v.pred : ℤ) = (|(u : ℤ)| - 1) * (|(v : ℤ)| - 1) := by
      rcases eq_or_ne u 0 with rfl | hu0
      · rw [Nat.coprime_zero_left] at hgcd'
        subst hgcd'
        norm_num
      · rcases eq_or_ne v 0 with rfl | hv0
        · rw [Nat.coprime_zero_right] at hgcd'
          subst hgcd'
          norm_num
        · rw [abs_of_nonneg (Int.natCast_nonneg u), abs_of_nonneg (Int.natCast_nonneg v)]
          have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
          have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv0
          rw [Nat.pred_eq_sub_one, Nat.pred_eq_sub_one, Int.natCast_sub hu1,
            Int.natCast_sub hv1, Nat.cast_one]
    have hle' : (|(u : ℤ)| - 1) * (|(v : ℤ)| - 1) ≤ (w : ℤ) := by
      simpa [abs_of_nonneg (Int.natCast_nonneg w)] using hw
    omega
  obtain ⟨g, h, hgh⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le u v w
    (by simp [hgcd'.gcd_eq_one]) hle
  refine ⟨g, h, ?_⟩
  exact_mod_cast hgh.symm

/-- **Signed Frobenius coin theorem**: if `u, v : ℤ` satisfy `0 ≤ u * v` and `Int.gcd u v = 1`,
then every `w : ℤ` sharing the sign of `u` and `v` (`0 ≤ u * w` and `0 ≤ v * w`) with
`(|u| - 1) * (|v| - 1) ≤ |w|` can be written as `w = g * u + h * v` with `g, h : ℕ`. -/
theorem exists_nat_add_mul_eq_of_same_sign {u v w : ℤ} (huv : 0 ≤ u * v)
    (hgcd : Int.gcd u v = 1) (huw : 0 ≤ u * w) (hvw : 0 ≤ v * w)
    (hw : (|u| - 1) * (|v| - 1) ≤ |w|) :
    ∃ g h : ℕ, w = g * u + h * v := by
  rcases (same_sign_iff_of_mul_nonneg huv hgcd).mp ⟨huw, hvw⟩ with
    ⟨hu0, hv0, hw0⟩ | ⟨hu0, hv0, hw0⟩
  · exact exists_nat_add_mul_eq_of_nonneg hu0 hv0 hw0 hgcd hw
  · have hw_neg : (|-u| - 1) * (|-v| - 1) ≤ |-w| := by simpa only [abs_neg] using hw
    have hgcd_neg : Int.gcd (-u) (-v) = 1 := by
      rw [Int.gcd, Int.natAbs_neg, Int.natAbs_neg]
      exact hgcd
    obtain ⟨g, h, hgh⟩ :=
      exists_nat_add_mul_eq_of_nonneg (neg_nonneg.mpr hu0) (neg_nonneg.mpr hv0)
        (neg_nonneg.mpr hw0) hgcd_neg hw_neg
    refine ⟨g, h, ?_⟩
    linarith

/-- Natural-number Frobenius coin representation for coprime `u, v : ℕ` above
`(u - 1) * (v - 1)`. -/
theorem exists_add_mul_eq_of_coprime {u v w : ℕ} (hgcd : Nat.Coprime u v)
    (hw : (u - 1) * (v - 1) ≤ w) :
    ∃ g h : ℕ, w = g * u + h * v := by
  obtain ⟨g, h, hgh⟩ :=
    Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le u v w (by simp [hgcd.gcd_eq_one]) hw
  exact ⟨g, h, hgh.symm⟩

/-! ### Digit-Sum Modular, Ceiling-Log, and Carry Lemmas -/

/-- If `d ∣ b - 1`, then `d ∣ u ↔ d ∣ (Nat.digits b u).sum` for every `u : ℕ`. -/
theorem dvd_iff_dvd_sum_digits_of_dvd_sub_one {b d u : ℕ} (hd : d ∣ b - 1) :
    d ∣ u ↔ d ∣ (Nat.digits b u).sum := by
  have hdiff : b - 1 ∣ u - (Nat.digits b u).sum :=
    ⟨∑ i ∈ Finset.range (Nat.log b u).succ, u / b ^ i.succ,
      (Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits u).symm⟩
  have hd_sub : d ∣ u - (Nat.digits b u).sum := _root_.dvd_trans hd hdiff
  have hsum : u - (Nat.digits b u).sum + (Nat.digits b u).sum = u :=
    Nat.sub_add_cancel (Nat.digit_sum_le b u)
  exact ⟨fun hu ↦ (Nat.dvd_add_right hd_sub).mp (hsum.symm ▸ hu),
    fun hs ↦ hsum ▸ Nat.dvd_add hd_sub hs⟩

private lemma sum_digits_le_mul_length {b n' : ℕ} (hb : 2 ≤ b) :
    (Nat.digits b n').sum ≤ (b - 1) * (Nat.digits b n').length := by
  induction n' using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [Nat.digits_def' (by omega : 1 < b) (Nat.pos_of_ne_zero hn0), List.sum_cons,
        List.length_cons, Nat.mul_add, Nat.mul_one]
      have hmod : n % b ≤ b - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt n (by omega))
      have ih_div := ih (n / b) (Nat.div_lt_self hn0.bot_lt (by omega : 1 < b))
      omega

private lemma sum_digits_pow_eq_one {b k : ℕ} (hb : 2 ≤ b) :
    (Nat.digits b (b ^ k)).sum = 1 := by
  rw [← Nat.mul_one (b ^ k), Nat.digits_base_pow_mul (by omega : 1 < b) Nat.one_pos,
    Nat.digits_of_lt b 1 Nat.one_ne_zero (by omega : 1 < b)]
  simp

/-- Sharp ceiling-logarithm upper bound allowing `n' = 1` whenever `2 ≤ n`:
`(Nat.digits b n').sum ≤ (b - 1) * Nat.clog b n`. -/
theorem sum_digits_le_mul_clog_of_one_le {b n' n : ℕ} (hb : 2 ≤ b) (hn' : 1 ≤ n')
    (hnn' : n' ≤ n) (hn : 2 ≤ n) :
    (Nat.digits b n').sum ≤ (b - 1) * Nat.clog b n := by
  set k := Nat.clog b n
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have hn_le : n ≤ b ^ 0 := hk_eq ▸ Nat.le_pow_clog (by omega : 1 < b) n
    simp at hn_le
    omega
  have hn_le_pow : n ≤ b ^ k := Nat.le_pow_clog (by omega : 1 < b) n
  have hn'_le_pow : n' ≤ b ^ k := hnn'.trans hn_le_pow
  rcases eq_or_lt_of_le hn'_le_pow with rfl | hlt
  · rw [sum_digits_pow_eq_one hb]
    exact _root_.le_trans (by omega : 1 ≤ b - 1) (Nat.le_mul_of_pos_right (b - 1) hk_pos)
  · have hlen : (Nat.digits b n').length ≤ k := (Nat.digits_length_le_iff (by omega) n').mpr hlt
    exact (sum_digits_le_mul_length hb).trans (Nat.mul_le_mul_left (b - 1) hlen)

/-- For `2 ≤ b` and `2 ≤ n' ≤ n`, `(Nat.digits b n').sum ≤ (b - 1) * ⌈Real.logb b n⌉₊`. -/
theorem sum_digits_le_mul_ceil_logb {b n' n : ℕ} (hb : 2 ≤ b) (hn' : 2 ≤ n') (hn : n' ≤ n) :
    (Nat.digits b n').sum ≤ (b - 1) * ⌈Real.logb (b : ℝ) (n : ℝ)⌉₊ := by
  rw [Real.natCeil_logb_natCast]
  exact sum_digits_le_mul_clog_of_one_le hb (by omega) hn (by omega)

/-- For every `b, n, y : ℕ`, there exists `z : ℤ` such that
`(Nat.digits b (y * n)).sum = y * (Nat.digits b n).sum + z * (b - 1)`. -/
theorem exists_int_sum_digits_mul_eq (b n y : ℕ) :
    ∃ z : ℤ, ((Nat.digits b (y * n)).sum : ℤ) = y * (Nat.digits b n).sum + z * ((b : ℤ) - 1) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · refine ⟨0, ?_⟩
    have h0 : ∀ u : ℕ, (Nat.digits 0 u).sum = u := by
      intro u
      rcases u with _ | u <;> simp [Nat.digits_zero_succ]
    simp [h0]
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hdvd_b : ∀ u : ℕ, ∃ t : ℤ, ((Nat.digits b u).sum : ℤ) - (u : ℤ) = t * ((b : ℤ) - 1) := by
      intro u
      set q : ℕ := ∑ i ∈ Finset.range (Nat.log b u).succ, u / b ^ i.succ
      have hnat : (b - 1) * q = u - (Nat.digits b u).sum :=
        Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits u
      have hle : (Nat.digits b u).sum ≤ u := Nat.digit_sum_le b u
      refine ⟨-(q : ℤ), ?_⟩
      have hsub : ((u - (Nat.digits b u).sum : ℕ) : ℤ) = (u : ℤ) - ((Nat.digits b u).sum : ℤ) :=
        Int.natCast_sub hle
      have hbsub : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.natCast_sub hb1
      have hmul : (((b - 1) * q : ℕ) : ℤ) = ((b : ℤ) - 1) * (q : ℤ) := by
        rw [Nat.cast_mul, hbsub]
      have hz := congrArg (Nat.cast (R := ℤ)) hnat
      rw [hmul, hsub] at hz
      linarith
    obtain ⟨t₁, ht₁⟩ := hdvd_b (y * n)
    obtain ⟨t₂, ht₂⟩ := hdvd_b n
    rw [Nat.cast_mul] at ht₁
    refine ⟨t₁ - (y : ℤ) * t₂, ?_⟩
    linear_combination ht₁ - (y : ℤ) * ht₂

/-! ### Carry-Free Block Digit-Sum Identities -/

/-- Every positive natural number `n` has strictly positive base-`b` digit sum. -/
theorem sum_digits_pos {b n : ℕ} (hn : 0 < n) : 0 < (Nat.digits b n).sum := by
  have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hlast : 0 < (Nat.digits b n).getLast hne :=
    Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero b hn.ne')
  exact lt_of_lt_of_le hlast (List.le_sum_of_mem (List.getLast_mem hne))

/-- Shifting by `b ^ k` preserves the base-`b` digit sum when `2 ≤ b`. -/
theorem sum_digits_mul_pow {b : ℕ} (hb : 2 ≤ b) (m k : ℕ) :
    (Nat.digits b (m * b ^ k)).sum = (Nat.digits b m).sum := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [Nat.mul_comm, Nat.digits_base_pow_mul (by omega : 1 < b) (Nat.pos_of_ne_zero hm0)]
    simp

/-- Adding `r < b ^ k` to `m * b ^ k` is carry-free, so the digit sum splits additively. -/
theorem sum_digits_add_mul_pow_of_lt {b k r m : ℕ} (hb : 2 ≤ b) (hr : r < b ^ k) :
    (Nat.digits b (r + m * b ^ k)).sum = (Nat.digits b r).sum + (Nat.digits b m).sum := by
  rw [← sum_digits_mul_pow hb m k, ← (Nat.isCarryFree_iff_sum_digits_add_eq hb).mp]
  rw [Nat.isCarryFree_iff_forall_digit_add_lt hb]
  intro i
  rcases lt_or_ge i k with hik | hki
  · have hzero : (m * b ^ k) / b ^ i % b = 0 := by
      have hbi_pos : 0 < b ^ i := Nat.pow_pos (by omega)
      obtain ⟨j, hj⟩ : ∃ j, k = i + (j + 1) := ⟨k - i - 1, by omega⟩
      have hpow : b ^ k = b ^ i * (b ^ j * b) := by rw [hj, Nat.pow_add, Nat.pow_succ]
      rw [hpow, show m * (b ^ i * (b ^ j * b)) = (m * b ^ j * b) * b ^ i by ring,
        Nat.mul_div_cancel _ hbi_pos, Nat.mul_mod_left]
    rw [hzero, Nat.add_zero]
    exact Nat.mod_lt _ (by omega)
  · have hr_lt : r < b ^ i := hr.trans_le (Nat.pow_le_pow_right (by omega) hki)
    rw [Nat.div_eq_of_lt hr_lt, Nat.zero_mod, Nat.zero_add]
    exact Nat.mod_lt _ (by omega)

/-- For `2 ≤ b` and block width `ω` with `r < b ^ ω`, `m < b ^ ω`, all exponents `e ∈ S`
satisfying `ω ≤ e`, and pairwise separation `ω ≤ |e₁ - e₂|`, the digit sum of
`r + ∑ e ∈ S, m * b ^ e` equals `(digits b r).sum + S.card * (digits b m).sum`. -/
theorem sum_digits_add_sum_mul_pow {b ω r m : ℕ} (hb : 2 ≤ b) (hr : r < b ^ ω)
    (hm : m < b ^ ω) (S : Finset ℕ) (hω : ∀ e ∈ S, ω ≤ e)
    (hsep : Set.Pairwise (S : Set ℕ) fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂)) :
    (Nat.digits b (r + ∑ e ∈ S, m * b ^ e)).sum =
      (Nat.digits b r).sum + S.card * (Nat.digits b m).sum := by
  have hmain :
      (Nat.digits b (r + ∑ e ∈ S, m * b ^ e)).sum =
        (Nat.digits b r).sum + S.card * (Nat.digits b m).sum ∧
        ∀ M : ℕ, ω ≤ M → (∀ e ∈ S, e + ω ≤ M) → r + ∑ e ∈ S, m * b ^ e < b ^ M := by
    induction S using Finset.induction_on_max with
    | empty =>
      refine ⟨by simp, fun M hωM _ ↦ hr.trans_le (Nat.pow_le_pow_right (by omega) hωM)⟩
    | insert E S' hmax ih =>
      have hnotmem : E ∉ S' := fun h ↦ lt_irrefl E (hmax E h)
      have hω' : ∀ e ∈ S', ω ≤ e := fun e he ↦ hω e (Finset.mem_insert_of_mem he)
      have hsep' : Set.Pairwise (S' : Set ℕ) fun e₁ e₂ ↦ ω ≤ Int.natAbs ((e₁ : ℤ) - e₂) :=
        hsep.mono (Finset.coe_subset.mpr (Finset.subset_insert E S'))
      obtain ⟨ih_sum, ih_lt⟩ := ih hω' hsep'
      have hE_ge : ω ≤ E := hω E (Finset.mem_insert_self E S')
      have hS'_sep : ∀ e ∈ S', e + ω ≤ E := by
        intro e he
        have hlt : e < E := hmax e he
        have hgap := hsep (Finset.mem_coe.mpr (Finset.mem_insert_of_mem he))
          (Finset.mem_coe.mpr (Finset.mem_insert_self E S')) hlt.ne
        omega
      have hltE : r + ∑ e ∈ S', m * b ^ e < b ^ E := ih_lt E hE_ge hS'_sep
      rw [Finset.sum_insert hnotmem, Finset.card_insert_of_notMem hnotmem,
        show r + (m * b ^ E + ∑ e ∈ S', m * b ^ e) = (r + ∑ e ∈ S', m * b ^ e) + m * b ^ E by
          ring]
      refine ⟨?_, ?_⟩
      · rw [sum_digits_add_mul_pow_of_lt hb hltE, ih_sum, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      · intro M _ hM_all
        have hEM : E + ω ≤ M := hM_all E (Finset.mem_insert_self E S')
        calc (r + ∑ e ∈ S', m * b ^ e) + m * b ^ E
            < b ^ E + m * b ^ E := Nat.add_lt_add_right hltE _
          _ = (m + 1) * b ^ E := by ring
          _ ≤ b ^ ω * b ^ E := Nat.mul_le_mul_right _ hm
          _ = b ^ (E + ω) := by rw [← Nat.pow_add, Nat.add_comm]
          _ ≤ b ^ M := Nat.pow_le_pow_right (by omega) hEM
  exact hmain.1

/-- For `2 ≤ b`, repeating `c` adjacent base-`b` digit blocks of `X` (each of width
`(Nat.digits b X).length`) yields digit length `c * (Nat.digits b X).length` and digit sum
`c * (Nat.digits b X).sum`. -/
theorem digits_repeatBlock_length_and_sum {b : ℕ} (hb : 2 ≤ b) (X c : ℕ) :
    (Nat.digits b (∑ ι ∈ Finset.range c, X * b ^ (ι * (Nat.digits b X).length))).length =
        c * (Nat.digits b X).length ∧
      (Nat.digits b (∑ ι ∈ Finset.range c, X * b ^ (ι * (Nat.digits b X).length))).sum =
        c * (Nat.digits b X).sum := by
  set L := (Nat.digits b X).length
  induction c with
  | zero => simp
  | succ c ih =>
    have hrew :
        (∑ ι ∈ Finset.range (c + 1), X * b ^ (ι * L)) =
          X + b ^ L * ∑ ι ∈ Finset.range c, X * b ^ (ι * L) := by
      rw [Finset.sum_range_succ', Nat.zero_mul, Nat.pow_zero, Nat.mul_one, Nat.add_comm,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
      ring
    rw [hrew, ← Nat.digits_append_digits (by omega : 0 < b), List.length_append,
      List.sum_append, ih.1, ih.2]
    exact ⟨by simp [L, Nat.add_mul, Nat.add_comm], by ring⟩

end Papers.arxiv_2303_06534
