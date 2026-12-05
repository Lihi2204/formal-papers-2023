module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter A. Kehowski, "Fibonacci Cycles and
   Fixed Points", arXiv:2310.04439 (v1), https://arxiv.org/abs/2310.04439. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2310_04439.Defs

import PaperLib.NumberTheory.ClassFieldHecke.ExtremalTheta
import PaperLib.NumberTheory.ClassFieldHecke.ExtremalTwoSquares
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2: Summary of Beardon

This module formalizes Section 2 of `arXiv:2310.04439v1`, covering Beardon's dynamical and
number-theoretic results on the sum-of-squares-of-digits map `sumSqDigits b` for `2 ≤ b`:

* Digit-length contraction for `≥ 4` digits and invariance of `≤ 3` digits (`main.tex:175, 179`).
* Eventual entry into a fixed point or cycle for every positive integer (`main.tex:183`).
* Two-digit characterization of nontrivial fixed points and equality
  `fixedPoints b = ↑(fixedPointsFinset b)` (`main.tex:190`).
* Sum-of-two-squares characterization `(2x - b)^2 + (2y - 1)^2 = 1 + b^2` (`thm:fixedpoints`,
  `eqn:fixedpoints`) and `(u, v)` parameterization (`eqn:fixedpointsuv`).
* Exact fixed-point count `(fixedPointsFinset b).card = (1 + b ^ 2).divisors.card - 1`
  (`thm:numberoffixedpoints`), proved via Jacobi's two-squares generating series identity
  `TauCeti.svTheta3Series_sq_eq`.
* Prime criterion `fixedPoints b = {1} ↔ (1 + b ^ 2).Prime` (`main.tex:210`).
* Upper bound `1 ≤ n ∧ n ≤ 2 * b ^ 2 - 1` for positive periodic points and cycle elements
  (`main.tex:223`).
* Complete verification of the fixed points `{1, 29, 125}` (`exm:fixedpoints`) and all four
  cycles in base `b = 12` (`main.tex:233`).

## Source correspondence

Corresponds to Section 2 (`\label{s:beardon}`, lines 171–241) of `arXiv:2310.04439v1`.

## Formalization notes

In `eqn:fixedpointsuv` (`main.tex:214`), the upper bound on `v` is written `0 < v < b`, whereas
`v = b` occurs at `b = 3` (where `(u, v) = (-1, 3)` corresponds to the fixed point `5 = 1.2|_3`);
`fixedPointUVFinset` uses the sharp bound `1 ≤ v ∧ v ≤ b`.
-/

namespace Papers.arxiv_2310_04439

open scoped PowerSeries

public section

/-! ### Digit-length bounds and eventual periodicity -/

private theorem mul_sq_sub_one_lt_pow {b d : ℕ} (hb : 2 ≤ b) (hd : 4 ≤ d) :
    d * (b - 1) ^ 2 < b ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base =>
    change 4 * (b - 1) ^ 2 < b ^ 3
    have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hsub : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    have hZ : (4 : ℤ) * ((b : ℤ) - 1) ^ 2 < (b : ℤ) ^ 3 := by
      have hid : (b : ℤ) ^ 3 - 4 * ((b : ℤ) - 1) ^ 2 =
          ((b : ℤ) - 2) * (((b : ℤ) - 1) ^ 2 + 3) + 4 := by ring
      have h1 : 0 ≤ (b : ℤ) - 2 := by omega
      have h2 : 0 ≤ ((b : ℤ) - 1) ^ 2 + 3 := by positivity
      have hprod : 0 ≤ ((b : ℤ) - 2) * (((b : ℤ) - 1) ^ 2 + 3) := mul_nonneg h1 h2
      linarith
    zify
    rw [hsub]
    exact hZ
  | succ d hd ih =>
    have h1 : d + 1 ≤ 2 * d := by omega
    have hsq_pos : 0 < (b - 1) ^ 2 := Nat.pow_pos (by omega)
    calc
      (d + 1) * (b - 1) ^ 2 ≤ (2 * d) * (b - 1) ^ 2 := Nat.mul_le_mul_right _ h1
      _ = 2 * (d * (b - 1) ^ 2) := by ring
      _ < 2 * b ^ (d - 1) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ b * b ^ (d - 1) := Nat.mul_le_mul_right _ hb
      _ = b ^ (d - 1 + 1) := (pow_succ' b (d - 1)).symm
      _ = b ^ (d + 1 - 1) := by congr 1; omega

private theorem pow_digits_length_sub_one_le {b n : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0) :
    b ^ ((Nat.digits b n).length - 1) ≤ n := by
  have h1 := Nat.base_pow_length_digits_le b n (by omega) hn
  have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlen : 1 ≤ (Nat.digits b n).length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne)
  have h2 : b * b ^ ((Nat.digits b n).length - 1) ≤ b * n := by
    calc
      b * b ^ ((Nat.digits b n).length - 1)
          = b ^ ((Nat.digits b n).length - 1 + 1) := (pow_succ' b _).symm
      _ = b ^ (Nat.digits b n).length := by congr 1; omega
      _ ≤ b * n := h1
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

private theorem digits_length_le_of_lt_pow {b m k : ℕ} (hb : 2 ≤ b) (hm : m < b ^ k) :
    (Nat.digits b m).length ≤ k := by
  by_contra hgt
  push Not at hgt
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    simp at hgt
  have hle1 : b ^ k ≤ b ^ ((Nat.digits b m).length - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hle2 : b ^ ((Nat.digits b m).length - 1) ≤ m :=
    pow_digits_length_sub_one_le hb hm0
  omega

/-- Section 2, Lemma (`main.tex:175`): if `n` has at least four digits in base `b`, then
`sumSqDigits b n < n`. -/
theorem sumSqDigits_lt_of_four_le_digits_length {b n : ℕ} (hb : 2 ≤ b)
    (hlen : 4 ≤ (Nat.digits b n).length) :
    sumSqDigits b n < n := by
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hlen
  calc
    sumSqDigits b n ≤ (Nat.digits b n).length * (b - 1) ^ 2 := sumSqDigits_le_len_mul hb
    _ < b ^ ((Nat.digits b n).length - 1) := mul_sq_sub_one_lt_pow hb hlen
    _ ≤ n := pow_digits_length_sub_one_le hb hn0

/-- Section 2, Lemma (`main.tex:175`): if `n` has at least four digits in base `b`, then
`sumSqDigits b n` has strictly fewer digits than `n`. -/
theorem digits_length_sumSqDigits_lt {b n : ℕ} (hb : 2 ≤ b)
    (hlen : 4 ≤ (Nat.digits b n).length) :
    (Nat.digits b (sumSqDigits b n)).length < (Nat.digits b n).length := by
  have hlt : sumSqDigits b n < b ^ ((Nat.digits b n).length - 1) :=
    lt_of_le_of_lt (sumSqDigits_le_len_mul hb) (mul_sq_sub_one_lt_pow hb hlen)
  have hle : (Nat.digits b (sumSqDigits b n)).length ≤ (Nat.digits b n).length - 1 :=
    digits_length_le_of_lt_pow hb hlt
  omega

/-- If `n` has at most three digits in base `b`, then `sumSqDigits b n < b ^ 3`. -/
theorem sumSqDigits_lt_cube_of_digits_length_le_three {b n : ℕ} (hb : 2 ≤ b)
    (hlen : (Nat.digits b n).length ≤ 3) :
    sumSqDigits b n < b ^ 3 := by
  have h1 : sumSqDigits b n ≤ 3 * (b - 1) ^ 2 :=
    (sumSqDigits_le_len_mul hb).trans (Nat.mul_le_mul_right _ hlen)
  have h2 : 3 * (b - 1) ^ 2 < 4 * (b - 1) ^ 2 := by
    have hsq : 0 < (b - 1) ^ 2 := Nat.pow_pos (by omega)
    omega
  have h3 : 4 * (b - 1) ^ 2 < b ^ (4 - 1) := mul_sq_sub_one_lt_pow hb le_rfl
  exact lt_of_le_of_lt h1 (lt_trans h2 h3)

/-- Section 2, Lemma (`main.tex:179`): if `n` has at most three digits in base `b`, then so does
`sumSqDigits b n`. -/
theorem digits_length_sumSqDigits_le_three {b n : ℕ} (hb : 2 ≤ b)
    (hlen : (Nat.digits b n).length ≤ 3) :
    (Nat.digits b (sumSqDigits b n)).length ≤ 3 :=
  digits_length_le_of_lt_pow hb (sumSqDigits_lt_cube_of_digits_length_le_three hb hlen)

/-- Every natural number reaches an iterate with at most three base-`b` digits. -/
theorem exists_iterate_digits_length_le_three {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∃ k, (Nat.digits b ((sumSqDigits b)^[k] n)).length ≤ 3 := by
  induction hd : (Nat.digits b n).length using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases hle : d ≤ 3
    · exact ⟨0, by simpa [hd] using hle⟩
    · have h4 : 4 ≤ (Nat.digits b n).length := by omega
      have hlt : (Nat.digits b (sumSqDigits b n)).length < d := by
        rw [← hd]
        exact digits_length_sumSqDigits_lt hb h4
      obtain ⟨k, hk⟩ := ih _ hlt (sumSqDigits b n) rfl
      refine ⟨k + 1, ?_⟩
      rwa [Function.iterate_succ_apply]

/-- Section 2, Theorem (`main.tex:183`): for any positive integer `n`, some iterate of
`sumSqDigits b` is a periodic point of `sumSqDigits b`. -/
theorem exists_iterate_mem_periodicPts {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    ∃ k, (sumSqDigits b)^[k] n ∈ Function.periodicPts (sumSqDigits b) := by
  obtain ⟨k₀, hk₀⟩ := exists_iterate_digits_length_le_three hb n
  set m₀ := (sumSqDigits b)^[k₀] n
  have hpos_iter : ∀ j, 0 < (sumSqDigits b)^[j] n := by
    intro j
    induction j with
    | zero => simpa using hn
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact sumSqDigits_pos_of_pos ih
  have hm₀_pos_iter : ∀ j, 0 < (sumSqDigits b)^[j] m₀ := by
    intro j
    rw [← Function.iterate_add_apply]
    exact hpos_iter (j + k₀)
  have hm₀_len : ∀ j, (Nat.digits b ((sumSqDigits b)^[j] m₀)).length ≤ 3 := by
    intro j
    induction j with
    | zero => simpa [m₀] using hk₀
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact digits_length_sumSqDigits_le_three hb ih
  have hm₀_lt : ∀ j, (sumSqDigits b)^[j] m₀ < b ^ 3 := fun j ↦ by
    have h := Nat.lt_base_pow_length_digits (b := b) (m := (sumSqDigits b)^[j] m₀) (by omega)
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (hm₀_len j))
  have hmaps : ∀ j ∈ Finset.range (b ^ 3 + 1),
      (sumSqDigits b)^[j] m₀ ∈ Finset.Ioo 0 (b ^ 3) := fun j _ ↦
    Finset.mem_Ioo.mpr ⟨hm₀_pos_iter j, hm₀_lt j⟩
  have hcard : (Finset.Ioo 0 (b ^ 3)).card < (Finset.range (b ^ 3 + 1)).card := by
    rw [Nat.card_Ioo, Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hfrom_lt : ∀ a b_idx, a < b_idx → (sumSqDigits b)^[a] m₀ = (sumSqDigits b)^[b_idx] m₀ →
      ∃ k, (sumSqDigits b)^[k] n ∈ Function.periodicPts (sumSqDigits b) := by
    intro a b_idx hlt hab
    refine ⟨k₀ + a, b_idx - a, by omega, ?_⟩
    change (sumSqDigits b)^[b_idx - a] ((sumSqDigits b)^[k₀ + a] n) = (sumSqDigits b)^[k₀ + a] n
    have hshift : (sumSqDigits b)^[k₀ + a] n = (sumSqDigits b)^[a] m₀ := by
      rw [add_comm, Function.iterate_add_apply]
    rw [hshift, ← Function.iterate_add_apply, show b_idx - a + a = b_idx by omega, hab]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hfrom_lt i j hlt heq
  · exact hfrom_lt j i hgt heq.symm

/-- Section 2, Theorem (`main.tex:183`): for any positive integer `n`, the successive images of
`sumSqDigits b` either terminate in a fixed point or enter a cycle. -/
theorem exists_iterate_isFixedPt_or_isCycle {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    ∃ k, Function.IsFixedPt (sumSqDigits b) ((sumSqDigits b)^[k] n) ∨
      IsCycle (sumSqDigits b) ((sumSqDigits b)^[k] n) := by
  obtain ⟨k, hk⟩ := exists_iterate_mem_periodicPts hb hn
  refine ⟨k, ?_⟩
  have hmp_pos : 0 < Function.minimalPeriod (sumSqDigits b) ((sumSqDigits b)^[k] n) :=
    Function.minimalPeriod_pos_of_mem_periodicPts hk
  by_cases h1 : Function.minimalPeriod (sumSqDigits b) ((sumSqDigits b)^[k] n) = 1
  · exact Or.inl (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
  · rw [isCycle_iff]
    omega

/-! ### Characterization of fixed points -/

private theorem eq_three_digits_decomp (b n : ℕ) :
    n = (n / b ^ 2) * b ^ 2 + ((n / b) % b) * b + n % b := by
  have h1 : n = b ^ 2 * (n / b ^ 2) + n % b ^ 2 := (Nat.div_add_mod n (b ^ 2)).symm
  have h2 : n % b ^ 2 = b * ((n % b ^ 2) / b) + (n % b ^ 2) % b :=
    (Nat.div_add_mod (n % b ^ 2) b).symm
  have hmod1 : (n % b ^ 2) / b = (n / b) % b := by
    rw [sq, Nat.mod_mul_right_div_self]
  have hmod2 : (n % b ^ 2) % b = n % b := by
    rw [sq]
    exact Nat.mod_mul_left_mod n b b
  rw [hmod1, hmod2] at h2
  linarith

private theorem three_digits_sumSq_lt {b c a d : ℕ} (hb : 2 ≤ b)
    (hc1 : 1 ≤ c) (hcb : c < b) (hab : a < b) (hdb : d < b) :
    c ^ 2 + a ^ 2 + d ^ 2 < c * b ^ 2 + a * b + d := by
  have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hc1Z : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc1
  have hcbZ : (c : ℤ) ≤ (b : ℤ) - 1 := by omega
  have ha0Z : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
  have habZ : (a : ℤ) ≤ (b : ℤ) - 1 := by omega
  have hd0Z : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
  have hdbZ : (d : ℤ) ≤ (b : ℤ) - 1 := by omega
  have hb2 : 2 * (b : ℤ) ≤ (b : ℤ) ^ 2 := by nlinarith
  have hc_term : (b : ℤ) ^ 2 - 1 ≤ (c : ℤ) * (b : ℤ) ^ 2 - (c : ℤ) ^ 2 := by
    have hfac : (c : ℤ) * (b : ℤ) ^ 2 - (c : ℤ) ^ 2 = (c : ℤ) * ((b : ℤ) ^ 2 - (c : ℤ)) := by ring
    have hrem : 0 ≤ ((c : ℤ) - 1) * ((b : ℤ) ^ 2 - (c : ℤ) - 1) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have ha_term : (a : ℤ) ^ 2 ≤ (a : ℤ) * (b : ℤ) := by nlinarith
  have hd_term : (d : ℤ) ^ 2 < (d : ℤ) + ((b : ℤ) ^ 2 - 1) := by nlinarith
  zify
  linarith

/-- Section 2, Theorem (`main.tex:190`): any nontrivial fixed point `1 < n` of `sumSqDigits b`
has exactly two digits in base `b`. -/
theorem digits_length_eq_two_of_isFixedPt {b n : ℕ} (hb : 2 ≤ b) (hn : 1 < n)
    (hfix : Function.IsFixedPt (sumSqDigits b) n) :
    (Nat.digits b n).length = 2 := by
  have hfix' : sumSqDigits b n = n := hfix
  have hn0 : n ≠ 0 := by omega
  have hne0 : (Nat.digits b n).length ≠ 0 := by
    intro h0
    exact hn0 (Nat.digits_eq_nil_iff_eq_zero.mp (List.length_eq_zero_iff.mp h0))
  have hne1 : (Nat.digits b n).length ≠ 1 := by
    intro h1
    have hltb : n < b := by
      have h := Nat.lt_base_pow_length_digits (b := b) (m := n) (by omega)
      rw [h1, pow_one] at h
      exact h
    rw [sumSqDigits_of_lt hltb] at hfix'
    nlinarith
  have hne3 : (Nat.digits b n).length ≠ 3 := by
    intro h3
    have hge : b ^ 2 ≤ n := by
      have h := pow_digits_length_sub_one_le hb hn0
      rw [h3] at h
      simpa using h
    have hlt : n < b ^ 3 := by
      have h := Nat.lt_base_pow_length_digits (b := b) (m := n) (by omega)
      rwa [h3] at h
    set c := n / b ^ 2
    set a := (n / b) % b
    set d := n % b
    have hb2_pos : 0 < b ^ 2 := Nat.pow_pos (by omega)
    have hc1 : 1 ≤ c := Nat.div_pos hge hb2_pos
    have hcb : c < b := Nat.div_lt_of_lt_mul (by linarith [show b ^ 2 * b = b ^ 3 by ring])
    have hab : a < b := Nat.mod_lt _ (by omega)
    have hdb : d < b := Nat.mod_lt _ (by omega)
    have hdecomp : n = c * b ^ 2 + a * b + d := eq_three_digits_decomp b n
    rw [hdecomp, sumSqDigits_three_digits hb hcb hab hdb] at hfix'
    have hlt_sq := three_digits_sumSq_lt hb hc1 hcb hab hdb
    omega
  have hlt4 : (Nat.digits b n).length < 4 := by
    by_contra h4
    push Not at h4
    have hlt := sumSqDigits_lt_of_four_le_digits_length hb h4
    omega
  omega

/-- Every positive fixed point of `sumSqDigits b` lies strictly below `b ^ 2`. -/
theorem lt_sq_of_mem_fixedPoints {b n : ℕ} (hb : 2 ≤ b) (hn : n ∈ fixedPoints b) :
    n < b ^ 2 := by
  rw [mem_fixedPoints] at hn
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn.1) with h1 | hgt
  · rw [← h1]
    exact Nat.one_lt_pow two_ne_zero (by omega)
  · have hlen := digits_length_eq_two_of_isFixedPt hb hgt hn.2
    have h := Nat.lt_base_pow_length_digits (b := b) (m := n) (by omega)
    rwa [hlen] at h

/-- For `2 ≤ b`, `fixedPoints b` coincides with the coercion of `fixedPointsFinset b`. -/
theorem fixedPoints_eq_coe_fixedPointsFinset {b : ℕ} (hb : 2 ≤ b) :
    fixedPoints b = (fixedPointsFinset b : Set ℕ) := by
  ext n
  rw [Finset.mem_coe, mem_fixedPoints, mem_fixedPointsFinset]
  constructor
  · rintro ⟨hpos, hfix⟩
    exact ⟨hpos, lt_sq_of_mem_fixedPoints hb (mem_fixedPoints.mpr ⟨hpos, hfix⟩), hfix⟩
  · rintro ⟨hpos, _, hfix⟩
    exact ⟨hpos, hfix⟩

/-- Section 2, Theorem `thm:fixedpoints` (`main.tex:194`, `eqn:fixedpoints`): for `0 ≤ x < b`
and `1 ≤ y < b`, `x * b + y` is a fixed point of `sumSqDigits b` if and only if
`(2x - b)^2 + (2y - 1)^2 = 1 + b^2`. -/
theorem isFixedPt_two_digits_iff {b x y : ℕ} (hb : 2 ≤ b) (hx : x < b) (hy1 : 1 ≤ y) (hy : y < b) :
    Function.IsFixedPt (sumSqDigits b) (x * b + y) ↔
      (2 * (x : ℤ) - b) ^ 2 + (2 * (y : ℤ) - 1) ^ 2 = 1 + (b : ℤ) ^ 2 := by
  have _ := hy1
  change sumSqDigits b (x * b + y) = x * b + y ↔ _
  rw [sumSqDigits_two_digits hb hx hy]
  constructor
  · intro h
    have hZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (x : ℤ) * (b : ℤ) + (y : ℤ) := by exact_mod_cast h
    linear_combination 4 * hZ
  · intro h
    have hQ : (2 * (x : ℚ) - (b : ℚ)) ^ 2 + (2 * (y : ℚ) - 1) ^ 2 = 1 + (b : ℚ) ^ 2 := by
      exact_mod_cast h
    have hZ : (x : ℚ) ^ 2 + (y : ℚ) ^ 2 = (x : ℚ) * (b : ℚ) + (y : ℚ) := by
      linear_combination (1 / 4 : ℚ) * hQ
    exact_mod_cast hZ

/-- The finite set of `(u, v) : ℤ × ℤ` satisfying `u ^ 2 + v ^ 2 = 1 + b ^ 2`,
`-b ≤ u ≤ b - 1`, `1 ≤ v ≤ b`, `u ≡ b [ZMOD 2]`, and `Odd v` (`eqn:fixedpointsuv`). -/
def fixedPointUVFinset (b : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(b : ℤ)) (b - 1) ×ˢ Finset.Icc 1 (b : ℤ)).filter fun p ↦
    p.1 ^ 2 + p.2 ^ 2 = 1 + (b : ℤ) ^ 2 ∧ p.1 ≡ (b : ℤ) [ZMOD 2] ∧ Odd p.2

@[simp]
theorem mem_fixedPointUVFinset {b : ℕ} {p : ℤ × ℤ} :
    p ∈ fixedPointUVFinset b ↔
      (-(b : ℤ) ≤ p.1 ∧ p.1 ≤ b - 1) ∧ (1 ≤ p.2 ∧ p.2 ≤ b) ∧
        p.1 ^ 2 + p.2 ^ 2 = 1 + (b : ℤ) ^ 2 ∧ p.1 ≡ (b : ℤ) [ZMOD 2] ∧ Odd p.2 := by
  simp [fixedPointUVFinset, and_assoc]

/-- Section 2, `eqn:fixedpointsuv` (`main.tex:214`): bijection between `fixedPointsFinset b`
and `fixedPointUVFinset b` via `(u, v) = (2x - b, 2y - 1)` for `n = x * b + y`. -/
theorem card_fixedPointsFinset_eq_card_fixedPointUVFinset {b : ℕ} (hb : 2 ≤ b) :
    (fixedPointsFinset b).card = (fixedPointUVFinset b).card := by
  refine Finset.card_bij
    (fun n _ ↦ (2 * ((n / b : ℕ) : ℤ) - b, 2 * ((n % b : ℕ) : ℤ) - 1)) ?_ ?_ ?_
  · intro n hn
    rw [mem_fixedPointsFinset] at hn
    obtain ⟨hpos, hlt, hfix⟩ := hn
    rw [mem_fixedPointUVFinset]
    set x := n / b
    set y := n % b
    have hx : x < b := Nat.div_lt_of_lt_mul (by linarith [sq b])
    have hy : y < b := Nat.mod_lt n (by omega)
    have hxy : x * b + y = n := by
      dsimp only [x, y]
      linarith [Nat.div_add_mod n b]
    clear_value x y
    have hy1 : 1 ≤ y := by
      by_contra hy0
      have hyz : y = 0 := by omega
      have hfix0 : sumSqDigits b (x * b + 0) = x * b + 0 := by
        rw [hyz] at hxy
        rw [hxy]
        exact hfix
      rw [sumSqDigits_two_digits hb hx (by omega)] at hfix0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hfix0
      have hx0 : x = 0 := by
        rcases Nat.eq_zero_or_pos x with rfl | hxpos
        · rfl
        · have : 2 * x ≤ b * x := Nat.mul_le_mul_right x hb
          have hxsq : x * x = b * x := by
            calc
              x * x = x ^ 2 := (sq x).symm
              _ = x * b := hfix0
              _ = b * x := mul_comm x b
          nlinarith
      subst hx0
      omega
    have heq :=
      (isFixedPt_two_digits_iff hb hx hy1 hy).mp
        (by change sumSqDigits b _ = _; rw [hxy]; exact hfix)
    have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hyZ : (1 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy1
    have hybZ : (y : ℤ) < (b : ℤ) := by exact_mod_cast hy
    have hsq_le : (2 * (y : ℤ) - 1) ^ 2 ≤ (b : ℤ) ^ 2 := by
      have hu_ne : 2 * (x : ℤ) - (b : ℤ) ≠ 0 := by
        intro hu0
        have h0 : (2 * (x : ℤ) - (b : ℤ)) ^ 2 = 0 := by rw [hu0]; ring
        have hsqy : (2 * (y : ℤ) - 1) ^ 2 = 1 + (b : ℤ) ^ 2 := by linarith
        have hb2x : (b : ℤ) = 2 * (x : ℤ) := by omega
        have hyx : (y : ℤ) * ((y : ℤ) - 1) = (x : ℤ) ^ 2 := by
          have hexp : (2 * (y : ℤ) - 1) ^ 2 = 4 * ((y : ℤ) * ((y : ℤ) - 1)) + 1 := by ring
          rw [hexp, hb2x] at hsqy
          linarith
        rcases le_or_gt (x : ℤ) ((y : ℤ) - 1) with hle | hgt <;> nlinarith
      have hu_sq : 1 ≤ (2 * (x : ℤ) - (b : ℤ)) ^ 2 := by
        have : 1 ≤ |2 * (x : ℤ) - (b : ℤ)| := Int.one_le_abs hu_ne
        nlinarith [sq_abs (2 * (x : ℤ) - (b : ℤ))]
      linarith
    have hy_nonneg : 0 ≤ 2 * (y : ℤ) - 1 := by omega
    have hv_le : 2 * (y : ℤ) - 1 ≤ (b : ℤ) := by nlinarith
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, hv_le⟩, heq, ?_, ⟨(y : ℤ) - 1, by ring⟩⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨(b : ℤ) - (x : ℤ), by ring⟩
  · intro n₁ hn₁ n₂ hn₂ hEq
    rw [mem_fixedPointsFinset] at hn₁ hn₂
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    dsimp only at h1 h2
    have hx_eq : n₁ / b = n₂ / b := by omega
    have hy_eq : n₁ % b = n₂ % b := by omega
    have hdm1 := Nat.div_add_mod n₁ b
    have hdm2 := Nat.div_add_mod n₂ b
    rw [hx_eq, hy_eq] at hdm1
    linarith
  · intro p hp
    rw [mem_fixedPointUVFinset] at hp
    rcases p with ⟨u, v⟩
    obtain ⟨⟨hu_lo, hu_hi⟩, ⟨hv_lo, hv_hi⟩, hsq, hpar, ⟨k, hk⟩⟩ := hp
    rw [Int.modEq_iff_dvd] at hpar
    obtain ⟨m, hm⟩ := hpar
    have hub_even : Even (u + (b : ℤ)) := ⟨(b : ℤ) - m, by omega⟩
    obtain ⟨xZ, hxZ⟩ := hub_even
    have hx_nonneg : 0 ≤ xZ := by omega
    have hx_lt : xZ < (b : ℤ) := by omega
    have hy_pos : 1 ≤ k + 1 := by omega
    have hy_lt : k + 1 < (b : ℤ) := by
      by_contra hge
      have hkb : (b : ℤ) ≤ k + 1 := by omega
      have hv_ge : 2 * (b : ℤ) - 1 ≤ v := by omega
      have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
      have hu_nn : 0 ≤ u ^ 2 := sq_nonneg u
      nlinarith
    set x := xZ.toNat
    set y := (k + 1).toNat
    have hx_cast : (x : ℤ) = xZ := Int.toNat_of_nonneg hx_nonneg
    have hy_cast : (y : ℤ) = k + 1 := Int.toNat_of_nonneg (by omega)
    have hx : x < b := by omega
    have hy1 : 1 ≤ y := by omega
    have hy : y < b := by omega
    have hu_eq : 2 * (x : ℤ) - (b : ℤ) = u := by omega
    have hv_eq : 2 * (y : ℤ) - 1 = v := by omega
    have hfix_xy : Function.IsFixedPt (sumSqDigits b) (x * b + y) :=
      (isFixedPt_two_digits_iff hb hx hy1 hy).mpr (by rw [hu_eq, hv_eq]; exact hsq)
    have hdiv : (x * b + y) / b = x := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hy, add_zero]
    have hmod : (x * b + y) % b = y := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
    refine ⟨x * b + y, ?_, ?_⟩
    · rw [mem_fixedPointsFinset]
      have hlt_b2 : x * b + y < b ^ 2 := by
        calc
          x * b + y < x * b + b := Nat.add_lt_add_left hy _
          _ = (x + 1) * b := by ring
          _ ≤ b * b := Nat.mul_le_mul_right b (by omega)
          _ = b ^ 2 := (sq b).symm
      refine ⟨by omega, hlt_b2, hfix_xy⟩
    · ext
      · dsimp only
        rw [hdiv]
        exact hu_eq
      · dsimp only
        rw [hmod]
        exact hv_eq

/-! ### Exact count of fixed points via Jacobi's two-squares theorem -/

private noncomputable def allSqPairs (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter fun p ↦
    p.1 ^ 2 + p.2 ^ 2 = (N : ℤ)

private theorem mem_allSqPairs {N : ℕ} {p : ℤ × ℤ} :
    p ∈ allSqPairs N ↔
      (-(N : ℤ) ≤ p.1 ∧ p.1 ≤ N) ∧ (-(N : ℤ) ≤ p.2 ∧ p.2 ≤ N) ∧
        p.1 ^ 2 + p.2 ^ 2 = (N : ℤ) := by
  simp [allSqPairs, and_assoc]

private theorem coeff_svTheta3Series_eq_card_Icc {N i : ℕ} (hi : i ≤ N) :
    TauCeti.svTheta3Series.coeff i =
      (((Finset.Icc (-(N : ℤ)) N).filter fun x : ℤ ↦ x ^ 2 = (i : ℤ)).card : ℤ) := by
  rw [TauCeti.svTheta3Series_def, TauCeti.coeff_svNegX, TauCeti.coeff_svTheta4Series]
  split_ifs with hsq h0
  · subst h0
    have hset : (Finset.Icc (-(N : ℤ)) N).filter (fun x : ℤ ↦ x ^ 2 = 0) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hx⟩; exact sq_eq_zero_iff.mp hx
      · rintro rfl; simp
    simp only [Nat.cast_zero]
    rw [hset]
    simp
  · have hpar : (-1 : ℤ) ^ i * (-1 : ℤ) ^ Nat.sqrt i = 1 := by
      set s := Nat.sqrt i
      have hss : s * s = i := hsq
      rw [← pow_add, ← hss]
      exact Even.neg_one_pow (by
        rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
        · exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩)
    have hval : (-1 : ℤ) ^ i * (2 * (-1 : ℤ) ^ Nat.sqrt i) = 2 := by
      calc (-1 : ℤ) ^ i * (2 * (-1 : ℤ) ^ Nat.sqrt i)
          = 2 * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ Nat.sqrt i) := by ring
        _ = 2 := by rw [hpar, mul_one]
    rw [hval]
    set s : ℤ := (Nat.sqrt i : ℤ)
    have hs_pos : 0 < s := by
      have : 0 < Nat.sqrt i := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero h0)
      dsimp only [s]
      exact_mod_cast this
    have hs_sq : s ^ 2 = (i : ℤ) := by
      dsimp only [s]; rw [sq]; exact_mod_cast hsq
    have hs_le : s ≤ (N : ℤ) := by
      have hiN : (i : ℤ) ≤ (N : ℤ) := by exact_mod_cast hi
      nlinarith
    have hset : (Finset.Icc (-(N : ℤ)) N).filter (fun x : ℤ ↦ x ^ 2 = (i : ℤ)) = {s, -s} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hx⟩
        have : (x - s) * (x + s) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · left; omega
        · right; omega
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, hs_le⟩, hs_sq⟩
        · exact ⟨⟨by omega, by omega⟩, by rw [neg_sq]; exact hs_sq⟩
    rw [hset, Finset.card_pair (by omega : s ≠ -s)]
    norm_num
  · simp only [mul_zero]
    symm
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_filter] at hx
    have hnat : x.natAbs * x.natAbs = i := by
      have : ((x.natAbs : ℤ) ^ 2) = (i : ℤ) := by rw [Int.natAbs_sq]; exact hx.2
      exact_mod_cast (show (x.natAbs * x.natAbs : ℤ) = (i : ℤ) by nlinarith)
    have hsqrt : Nat.sqrt i = x.natAbs := by
      rw [← hnat, Nat.sqrt_eq]
    rw [hsqrt] at hsq
    exact hsq hnat

private theorem coeff_svTheta3Series_sq_eq_card_allSqPairs (N : ℕ) :
    (TauCeti.svTheta3Series ^ 2).coeff N = ((allSqPairs N).card : ℤ) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ i ∈ Finset.range (N + 1),
      TauCeti.svTheta3Series.coeff i * TauCeti.svTheta3Series.coeff (N - i) =
        (((allSqPairs N).filter fun p ↦ p.1 ^ 2 = (i : ℤ)).card : ℤ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [coeff_svTheta3Series_eq_card_Icc (by omega : i ≤ N),
      coeff_svTheta3Series_eq_card_Icc (by omega : N - i ≤ N),
      ← Nat.cast_mul, ← Finset.card_product]
    congr 1
    refine Finset.card_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_filter, mem_allSqPairs]
      have hi_sub : ((N - i : ℕ) : ℤ) = (N : ℤ) - (i : ℤ) := Int.ofNat_sub (by omega)
      refine ⟨⟨hp.1.1, hp.2.1, ?_⟩, hp.1.2⟩
      linarith [hp.1.2, hp.2.2]
    · intro p hp
      rw [Finset.mem_filter, mem_allSqPairs] at hp
      refine ⟨p, ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
      have hi_sub : ((N - i : ℕ) : ℤ) = (N : ℤ) - (i : ℤ) := Int.ofNat_sub (by omega)
      exact ⟨⟨hp.1.1, hp.2⟩, ⟨hp.1.2.1, by linarith [hp.1.2.2, hp.2]⟩⟩
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
  congr 1
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hp, _⟩
      exact hp
    · intro hp
      have hsq := ((mem_allSqPairs.mp hp).2).2
      have hx_le : p.1 ^ 2 ≤ (N : ℤ) := by nlinarith [sq_nonneg p.2]
      have hnat : p.1.natAbs ^ 2 ≤ N := by
        have : ((p.1.natAbs ^ 2 : ℕ) : ℤ) = p.1 ^ 2 := by push_cast; exact sq_abs p.1
        omega
      refine ⟨p.1.natAbs ^ 2, by omega, hp, ?_⟩
      push_cast
      exact (sq_abs p.1).symm
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (by exact_mod_cast h1.2.symm.trans h2.2)

private theorem no_divisor_mod_four_eq_three {b d : ℕ} (hd : d ∈ (1 + b ^ 2).divisors) :
    d % 4 ≠ 3 := by
  have hd_dvd : d ∣ 1 + b ^ 2 := (Nat.mem_divisors.mp hd).1
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro h3
    have hd_gt1 : 1 < d := by omega
    set p := d.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_d : p ∣ d := Nat.minFac_dvd d
    have hp_dvd_N : p ∣ 1 + b ^ 2 := dvd_trans hp_dvd_d hd_dvd
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      obtain ⟨q, hq⟩ := hp_dvd_d
      rw [hp2] at hq
      omega
    have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp_prime.eq_two_or_odd with hp2 | hodd
      · exact absurd hp2 hp_ne2
      · omega
    rcases hp_mod with hp1 | hp3
    · obtain ⟨d', hd'⟩ := hp_dvd_d
      have hd'_pos : 0 < d' := by
        by_contra h0
        have : d' = 0 := by omega
        subst this
        simp at hd'
        omega
      have hd'_lt : d' < d := by
        have : 1 * d' < p * d' := Nat.mul_lt_mul_of_pos_right hp_prime.one_lt hd'_pos
        omega
      have hd'_dvd : d' ∣ 1 + b ^ 2 := dvd_trans ⟨p, by rw [hd', mul_comm]⟩ hd_dvd
      have hd'_mod : d' % 4 = 3 := by
        have hmul : (p * d') % 4 = (p % 4 * (d' % 4)) % 4 := Nat.mul_mod p d' 4
        rw [← hd', hp1] at hmul
        omega
      exact ih d' hd'_lt (Nat.mem_divisors.mpr ⟨hd'_dvd, by omega⟩) hd'_dvd hd'_mod
    · have : Fact p.Prime := ⟨hp_prime⟩
      have hsq_neg1 : IsSquare (-1 : ZMod p) := by
        refine ⟨(b : ZMod p), ?_⟩
        have h0 : ((1 + b ^ 2 : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff (1 + b ^ 2) p).mpr hp_dvd_N
        push_cast at h0
        linear_combination -h0
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsq_neg1
      omega

private theorem card_divisors_two_mul_of_odd {M : ℕ} (hM : M % 2 = 1) :
    (2 * M).divisors.card = 2 * M.divisors.card := by
  have hM0 : M ≠ 0 := by omega
  have h2M0 : 2 * M ≠ 0 := by omega
  have hsplit : (2 * M).divisors = M.divisors ∪ M.divisors.image (2 * ·) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq]
    constructor
    · rintro ⟨hdvd, _⟩
      by_cases h2 : 2 ∣ d
      · right
        obtain ⟨q, rfl⟩ := h2
        refine ⟨q, ⟨?_, hM0⟩, rfl⟩
        exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hdvd
      · left
        have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
        exact ⟨hcop.dvd_of_dvd_mul_left hdvd, hM0⟩
    · rintro (⟨hdvd, _⟩ | ⟨q, ⟨hdvd, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hdvd 2, h2M0⟩
      · exact ⟨Nat.mul_dvd_mul_left 2 hdvd, h2M0⟩
  have hdisj : Disjoint M.divisors (M.divisors.image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rcases Finset.mem_image.mp hd2 with ⟨q, _, rfl⟩
    obtain ⟨r, hr⟩ := (Nat.mem_divisors.mp hd1).1
    have hmod : M % 2 = (2 * q * r) % 2 := by rw [hr]
    simp [hM, Nat.mul_mod] at hmod
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h ↦ by omega)]
  ring

private theorem card_allSqPairs_one_add_sq {b : ℕ} (hb : 2 ≤ b) :
    (allSqPairs (1 + b ^ 2)).card =
      if Even b then 4 * (1 + b ^ 2).divisors.card else 2 * (1 + b ^ 2).divisors.card := by
  have _ := hb
  set N := 1 + b ^ 2
  have hN0 : N ≠ 0 := by positivity
  have hcoeff := congrArg (fun f : ℤ⟦X⟧ ↦ f.coeff N) TauCeti.svTheta3Series_sq_eq
  rw [coeff_svTheta3Series_sq_eq_card_allSqPairs, map_add, PowerSeries.coeff_one,
    show (4 : ℤ⟦X⟧) = PowerSeries.C 4 from rfl,
    PowerSeries.coeff_C_mul, TauCeti.coeff_svChi4Lambert] at hcoeff
  simp only [hN0, ↓reduceIte, zero_add] at hcoeff
  have hchi : ∀ d ∈ N.divisors, TauCeti.chi4 d = if d % 2 = 1 then 1 else 0 := by
    intro d hd
    have hne3 := no_divisor_mod_four_eq_three hd
    rw [TauCeti.chi4_def]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hchi] at hcoeff
  split_ifs with hb_even
  · have hsum : (∑ d ∈ N.divisors, if d % 2 = 1 then (1 : ℤ) else 0) =
        (N.divisors.card : ℤ) := by
      have hall_odd : ∀ d ∈ N.divisors, d % 2 = 1 := by
        intro d hd
        by_contra hnot
        have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨k, hk⟩ := hb_even
        have h2N : 2 ∣ 1 + (k + k) ^ 2 :=
          dvd_trans h2d (by simpa [N, hk] using (Nat.mem_divisors.mp hd).1)
        obtain ⟨q, hq⟩ := h2N
        have hexp : 1 + (k + k) ^ 2 = 2 * (2 * k ^ 2) + 1 := by ring
        omega
      have hfilt : N.divisors.filter (fun d ↦ d % 2 = 1) = N.divisors :=
        Finset.filter_true_of_mem hall_odd
      rw [Finset.sum_boole, hfilt]
    rw [hsum] at hcoeff
    exact_mod_cast hcoeff
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hb_even
    set M := 2 * k ^ 2 + 2 * k + 1
    have hNM : N = 2 * M := by
      dsimp only [N, M]
      rw [hk]
      ring
    have hM_odd : M % 2 = 1 := by dsimp only [M]; omega
    have hdiv_card : N.divisors.card = 2 * M.divisors.card := by
      rw [hNM, card_divisors_two_mul_of_odd hM_odd]
    have hsum : (∑ d ∈ N.divisors, if d % 2 = 1 then (1 : ℤ) else 0) =
        (M.divisors.card : ℤ) := by
      have hfilt : N.divisors.filter (fun d ↦ d % 2 = 1) = M.divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hodd⟩
          rw [hNM] at hdvd
          have hcop_d2 : Nat.Coprime d 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)
          exact ⟨hcop_d2.dvd_of_dvd_mul_left hdvd, by omega⟩
        · rintro ⟨hdvd, _⟩
          have hd_odd : d % 2 = 1 := by
            by_contra hnot
            have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
            obtain ⟨q, hq⟩ := dvd_trans h2d hdvd
            omega
          exact ⟨⟨by rw [hNM]; exact dvd_mul_of_dvd_right hdvd 2, hN0⟩, hd_odd⟩
      rw [Finset.sum_boole, hfilt]
    rw [hsum] at hcoeff
    have hcardZ : ((allSqPairs N).card : ℤ) = 2 * (N.divisors.card : ℤ) := by
      have hdivZ : (N.divisors.card : ℤ) = 2 * (M.divisors.card : ℤ) := by exact_mod_cast hdiv_card
      linarith
    exact_mod_cast hcardZ

private theorem sq_ne_one_add_sq {b : ℕ} (hb : 2 ≤ b) (u : ℤ) :
    u ^ 2 ≠ 1 + (b : ℤ) ^ 2 := by
  intro hsq
  have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have habs := abs_nonneg u
  rcases le_or_gt |u| (b : ℤ) with hle | hgt <;> nlinarith [sq_abs u]

private theorem card_allSqPairs_eq_of_even_base {b : ℕ} (hb : 2 ≤ b) (hb_even : Even b) :
    (allSqPairs (1 + b ^ 2)).card = 4 * ((fixedPointUVFinset b).card + 1) := by
  set N := 1 + b ^ 2
  set E := (allSqPairs N).filter fun p : ℤ × ℤ ↦ Even p.1
  set O := (allSqPairs N).filter fun p : ℤ × ℤ ↦ ¬ Even p.1
  have hEO : O.card = E.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, mem_allSqPairs] at hp
      rw [Finset.mem_filter, mem_allSqPairs]
      obtain ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hsq⟩ := hp.1
      have huv_sq : p.2 ^ 2 + p.1 ^ 2 = (N : ℤ) := by linarith
      refine ⟨⟨⟨hv1, hv2⟩, ⟨hu1, hu2⟩, huv_sq⟩, ?_⟩
      dsimp only
      rcases Int.even_or_odd p.2 with hev | ⟨s, hs⟩
      · exact hev
      · exfalso
        obtain ⟨k, hk⟩ := hb_even
        obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp hp.2
        have hN : (N : ℤ) = 1 + (2 * (k : ℤ)) ^ 2 := by
          dsimp only [N]; push_cast [hk]; ring
        have hk2 : (2 * (k : ℤ)) ^ 2 = 4 * (k : ℤ) ^ 2 := by ring
        have hexp : p.2 ^ 2 + p.1 ^ 2 =
            2 * (2 * s ^ 2 + 2 * s + 2 * r ^ 2 + 2 * r + 1) := by
          rw [hr, hs]; ring
        rw [hN, hk2] at huv_sq
        omega
    · intro p₁ _ p₂ _ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      exact Prod.ext h2 h1
    · intro p hp
      rw [Finset.mem_filter, mem_allSqPairs] at hp
      obtain ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hsq⟩ := hp.1
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      rw [Finset.mem_filter, mem_allSqPairs]
      refine ⟨⟨⟨hv1, hv2⟩, ⟨hu1, hu2⟩, by linarith⟩, ?_⟩
      rintro ⟨s, hs⟩
      dsimp only at hs
      obtain ⟨k, hk⟩ := hb_even
      obtain ⟨r, hr⟩ := hp.2
      have hN : (N : ℤ) = 1 + (2 * (k : ℤ)) ^ 2 := by
        dsimp only [N]; push_cast [hk]; ring
      have hk2 : (2 * (k : ℤ)) ^ 2 = 4 * (k : ℤ) ^ 2 := by ring
      have hexp : (r + r) ^ 2 + (s + s) ^ 2 = 4 * (r ^ 2 + s ^ 2) := by ring
      rw [hr, hs, hN, hk2, hexp] at hsq
      omega
  have hall_EO : (allSqPairs N).card = 2 * E.card := by
    have h := Finset.card_filter_add_card_filter_not (s := allSqPairs N)
      (p := fun p : ℤ × ℤ ↦ Even p.1)
    change E.card + O.card = (allSqPairs N).card at h
    omega
  set Epos := E.filter fun p : ℤ × ℤ ↦ 0 < p.2
  set Eneg := E.filter fun p : ℤ × ℤ ↦ ¬ (0 < p.2)
  have hEpn : Eneg.card = Epos.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, -p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, mem_allSqPairs] at hp
      rw [Finset.mem_filter, Finset.mem_filter, mem_allSqPairs]
      obtain ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hsq⟩, hev⟩ := hp.1
      have hv_ne : p.2 ≠ 0 := fun hv0 ↦ sq_ne_one_add_sq hb p.1 (by
        have hN : (N : ℤ) = 1 + (b : ℤ) ^ 2 := by dsimp only [N]; push_cast; ring
        rw [hv0, hN] at hsq; linarith)
      refine ⟨⟨⟨⟨hu1, hu2⟩, ⟨by omega, by omega⟩, by simpa using hsq⟩, hev⟩, ?_⟩
      dsimp only
      omega
    · intro p₁ _ p₂ _ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      exact Prod.ext h1 (neg_inj.mp h2)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, mem_allSqPairs] at hp
      obtain ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hsq⟩, hev⟩ := hp.1
      have hv_ne : p.2 ≠ 0 := fun hv0 ↦ sq_ne_one_add_sq hb p.1 (by
        have hN : (N : ℤ) = 1 + (b : ℤ) ^ 2 := by dsimp only [N]; push_cast; ring
        rw [hv0, hN] at hsq; linarith)
      refine ⟨(p.1, -p.2), ?_, Prod.ext rfl (neg_neg p.2)⟩
      rw [Finset.mem_filter, Finset.mem_filter, mem_allSqPairs]
      refine ⟨⟨⟨⟨hu1, hu2⟩, ⟨by omega, by omega⟩, by simpa using hsq⟩, hev⟩, ?_⟩
      dsimp only
      omega
  have hE_pn : E.card = 2 * Epos.card := by
    have h := Finset.card_filter_add_card_filter_not (s := E)
      (p := fun p : ℤ × ℤ ↦ 0 < p.2)
    change Epos.card + Eneg.card = E.card at h
    omega
  have hEpos_eq : Epos = insert ((b : ℤ), 1) (fixedPointUVFinset b) := by
    ext ⟨u, v⟩
    simp only [Epos, E, Finset.mem_filter, mem_allSqPairs, Finset.mem_insert,
      mem_fixedPointUVFinset, Prod.mk.injEq]
    have hN : (N : ℤ) = 1 + (b : ℤ) ^ 2 := by dsimp only [N]; push_cast; ring
    have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    constructor
    · rintro ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩, hsq⟩, hev⟩, hv_pos⟩
      rw [hN] at hsq
      have hu_bounds : -(b : ℤ) ≤ u ∧ u ≤ (b : ℤ) := ⟨by nlinarith, by nlinarith⟩
      have hv_bounds : 1 ≤ v ∧ v ≤ (b : ℤ) := ⟨by omega, by nlinarith⟩
      by_cases hub : u = (b : ℤ)
      · left
        subst hub
        have hv1 : v = 1 := by nlinarith
        exact ⟨rfl, hv1⟩
      · right
        obtain ⟨k, hk⟩ := hb_even
        obtain ⟨r, hr⟩ := hev
        have hpar : u ≡ (b : ℤ) [ZMOD 2] := by
          rw [Int.modEq_iff_dvd]
          exact ⟨(k : ℤ) - r, by omega⟩
        have hv_odd : Odd v := by
          rcases Int.even_or_odd v with ⟨s, hs⟩ | hodd
          · exfalso
            have hexp : u ^ 2 + v ^ 2 = 2 * (2 * r ^ 2 + 2 * s ^ 2) := by rw [hr, hs]; ring
            have hN' : 1 + (b : ℤ) ^ 2 = 2 * (2 * (k : ℤ) ^ 2) + 1 := by
              push_cast [hk]; ring
            omega
          · exact hodd
        exact ⟨⟨hu_bounds.1, by omega⟩, hv_bounds, hsq, hpar, hv_odd⟩
    · rintro (⟨rfl, rfl⟩ | ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hsq, _, ⟨s, hs⟩⟩)
      · refine ⟨⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ?_⟩, ?_⟩, by omega⟩
        · linarith
        · obtain ⟨k, hk⟩ := hb_even
          exact ⟨(k : ℤ), by push_cast [hk]; ring⟩
      · obtain ⟨k, hk⟩ := hb_even
        have hu_even : Even u := by
          rcases Int.even_or_odd u with hev | ⟨r, hr⟩
          · exact hev
          · exfalso
            have hexp : u ^ 2 = 4 * (r ^ 2 + r) + 1 := by rw [hr]; ring
            have hvexp : v ^ 2 = 4 * (s ^ 2 + s) + 1 := by rw [hs]; ring
            have hN' : 1 + (b : ℤ) ^ 2 = 4 * (k : ℤ) ^ 2 + 1 := by
              push_cast [hk]; ring
            rw [hexp, hvexp, hN'] at hsq
            omega
        refine ⟨⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ?_⟩, hu_even⟩,
          by omega⟩
        linarith
  have hnot_mem : ((b : ℤ), 1) ∉ fixedPointUVFinset b := by
    rw [mem_fixedPointUVFinset]
    omega
  rw [hall_EO, hE_pn, hEpos_eq, Finset.card_insert_of_notMem hnot_mem]
  ring

private theorem card_allSqPairs_eq_of_odd_base {b : ℕ} (hb : 2 ≤ b) (hb_odd : Odd b) :
    (allSqPairs (1 + b ^ 2)).card = 2 * ((fixedPointUVFinset b).card + 1) := by
  set N := 1 + b ^ 2
  set Ppos := (allSqPairs N).filter fun p : ℤ × ℤ ↦ 0 < p.2
  set Pneg := (allSqPairs N).filter fun p : ℤ × ℤ ↦ ¬ (0 < p.2)
  have hPpn : Pneg.card = Ppos.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, -p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, mem_allSqPairs] at hp
      rw [Finset.mem_filter, mem_allSqPairs]
      obtain ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hsq⟩ := hp.1
      have hv_ne : p.2 ≠ 0 := fun hv0 ↦ sq_ne_one_add_sq hb p.1 (by
        have hN : (N : ℤ) = 1 + (b : ℤ) ^ 2 := by dsimp only [N]; push_cast; ring
        rw [hv0, hN] at hsq; linarith)
      refine ⟨⟨⟨hu1, hu2⟩, ⟨by omega, by omega⟩, by simpa using hsq⟩, ?_⟩
      dsimp only
      omega
    · intro p₁ _ p₂ _ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      exact Prod.ext h1 (neg_inj.mp h2)
    · intro p hp
      rw [Finset.mem_filter, mem_allSqPairs] at hp
      obtain ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hsq⟩ := hp.1
      have hv_ne : p.2 ≠ 0 := fun hv0 ↦ sq_ne_one_add_sq hb p.1 (by
        have hN : (N : ℤ) = 1 + (b : ℤ) ^ 2 := by dsimp only [N]; push_cast; ring
        rw [hv0, hN] at hsq; linarith)
      refine ⟨(p.1, -p.2), ?_, Prod.ext rfl (neg_neg p.2)⟩
      rw [Finset.mem_filter, mem_allSqPairs]
      refine ⟨⟨⟨hu1, hu2⟩, ⟨by omega, by omega⟩, by simpa using hsq⟩, ?_⟩
      dsimp only
      omega
  have hall_pn : (allSqPairs N).card = 2 * Ppos.card := by
    have h := Finset.card_filter_add_card_filter_not (s := allSqPairs N)
      (p := fun p : ℤ × ℤ ↦ 0 < p.2)
    change Ppos.card + Pneg.card = (allSqPairs N).card at h
    omega
  have hPpos_eq : Ppos = insert ((b : ℤ), 1) (fixedPointUVFinset b) := by
    ext ⟨u, v⟩
    simp only [Ppos, Finset.mem_filter, mem_allSqPairs, Finset.mem_insert,
      mem_fixedPointUVFinset, Prod.mk.injEq]
    have hN : (N : ℤ) = 1 + (b : ℤ) ^ 2 := by dsimp only [N]; push_cast; ring
    have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    obtain ⟨k, hk⟩ := hb_odd
    have hN_mod4 : (N : ℤ) = 4 * ((k : ℤ) ^ 2 + (k : ℤ)) + 2 := by
      dsimp only [N]; push_cast [hk]; ring
    constructor
    · rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩, hsq⟩, hv_pos⟩
      rw [hN] at hsq
      have hu_bounds : -(b : ℤ) ≤ u ∧ u ≤ (b : ℤ) := ⟨by nlinarith, by nlinarith⟩
      have hv_bounds : 1 ≤ v ∧ v ≤ (b : ℤ) := ⟨by omega, by nlinarith⟩
      by_cases hub : u = (b : ℤ)
      · left
        subst hub
        exact ⟨rfl, by nlinarith⟩
      · right
        have huv_odd : Odd u ∧ Odd v := by
          rcases Int.even_or_odd u with ⟨r, hr⟩ | huo <;>
            rcases Int.even_or_odd v with ⟨s, hs⟩ | hvo
          · exfalso
            have hsq4 : u ^ 2 + v ^ 2 = 4 * (r ^ 2 + s ^ 2) := by rw [hr, hs]; ring
            omega
          · exfalso
            obtain ⟨s, hs⟩ := hvo
            have hsq2 : u ^ 2 + v ^ 2 = 2 * (2 * r ^ 2 + 2 * s ^ 2 + 2 * s) + 1 := by
              rw [hr, hs]; ring
            omega
          · exfalso
            obtain ⟨r, hr⟩ := huo
            have hsq2 : u ^ 2 + v ^ 2 = 2 * (2 * r ^ 2 + 2 * r + 2 * s ^ 2) + 1 := by
              rw [hr, hs]; ring
            omega
          · exact ⟨huo, hvo⟩
        obtain ⟨r, hr⟩ := huv_odd.1
        have hpar : u ≡ (b : ℤ) [ZMOD 2] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨(k : ℤ) - r, ?_⟩
          have hbZ' : (b : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
          linarith
        exact ⟨⟨hu_bounds.1, by omega⟩, hv_bounds, hsq, hpar, huv_odd.2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hsq, _, _⟩)
      · refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ?_⟩, by omega⟩
        linarith
      · refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ?_⟩, by omega⟩
        linarith
  have hnot_mem : ((b : ℤ), 1) ∉ fixedPointUVFinset b := by
    rw [mem_fixedPointUVFinset]
    omega
  rw [hall_pn, hPpos_eq, Finset.card_insert_of_notMem hnot_mem]

/-- Section 2, Theorem `thm:numberoffixedpoints` (`main.tex:206`): for every base `2 ≤ b`,
the number of positive fixed points of `sumSqDigits b` equals `d(1 + b^2) - 1`. -/
theorem card_fixedPointsFinset {b : ℕ} (hb : 2 ≤ b) :
    (fixedPointsFinset b).card = (1 + b ^ 2).divisors.card - 1 := by
  have hall := card_allSqPairs_one_add_sq hb
  rw [card_fixedPointsFinset_eq_card_fixedPointUVFinset hb]
  rcases Nat.even_or_odd b with hev | hodd
  · simp only [hev, ↓reduceIte] at hall
    have h4 := card_allSqPairs_eq_of_even_base hb hev
    omega
  · have hnot : ¬ Even b := Nat.not_even_iff_odd.mpr hodd
    simp only [hnot, ↓reduceIte] at hall
    have h2 := card_allSqPairs_eq_of_odd_base hb hodd
    omega

private theorem prime_iff_divisors_card_eq_two {m : ℕ} (hm : 2 ≤ m) :
    m.Prime ↔ m.divisors.card = 2 := by
  constructor
  · intro hp
    rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  · intro hcard
    rw [Nat.prime_def_lt]
    refine ⟨hm, fun d hlt hdvd ↦ ?_⟩
    by_contra hd1
    have hsub : ({1, d, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
      · exact Nat.mem_divisors_self x (by omega)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hcard3 : ({1, d, m} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair (by omega : d ≠ m)]
    have hle := Finset.card_le_card hsub
    omega

/-- Section 2, Corollary (`main.tex:210`): `sumSqDigits b` has only the trivial fixed point `1`
if and only if `1 + b ^ 2` is prime. -/
theorem fixedPointsFinset_eq_singleton_one_iff_prime {b : ℕ} (hb : 2 ≤ b) :
    fixedPointsFinset b = {1} ↔ (1 + b ^ 2).Prime := by
  have h1_mem : 1 ∈ fixedPointsFinset b := by
    rw [mem_fixedPointsFinset]
    exact ⟨Nat.one_pos, Nat.one_lt_pow two_ne_zero (by omega), sumSqDigits_one hb⟩
  have hge5 : 5 ≤ 1 + b ^ 2 := by nlinarith
  have hdiv_ge2 : 2 ≤ (1 + b ^ 2).divisors.card := by
    have hsub : ({1, 1 + b ^ 2} : Finset ℕ) ⊆ (1 + b ^ 2).divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors_self (1 + b ^ 2) (by omega)
    have hpair : ({1, 1 + b ^ 2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    linarith [Finset.card_le_card hsub]
  rw [prime_iff_divisors_card_eq_two (by nlinarith : 2 ≤ 1 + b ^ 2)]
  constructor
  · intro hset
    have hcard : (fixedPointsFinset b).card = 1 := by rw [hset, Finset.card_singleton]
    rw [card_fixedPointsFinset hb] at hcard
    omega
  · intro hcard2
    have hcard1 : (fixedPointsFinset b).card = 1 := by
      rw [card_fixedPointsFinset hb, hcard2]
    rw [Finset.card_eq_one] at hcard1
    obtain ⟨a, ha⟩ := hcard1
    have ha1 : a = 1 := by
      have h := h1_mem
      rw [ha, Finset.mem_singleton] at h
      exact h.symm
    rwa [ha1] at ha

/-- Section 2, Corollary (`main.tex:210`): `fixedPoints b = {1}` if and only if `1 + b ^ 2` is
prime. -/
theorem fixedPoints_eq_singleton_one_iff_prime {b : ℕ} (hb : 2 ≤ b) :
    fixedPoints b = {1} ↔ (1 + b ^ 2).Prime := by
  rw [fixedPoints_eq_coe_fixedPointsFinset hb, ← Finset.coe_singleton, Finset.coe_inj]
  exact fixedPointsFinset_eq_singleton_one_iff_prime hb

/-! ### Upper bound `2 * b ^ 2 - 1` on periodic points and cycles -/

/-- For `2 ≤ b`, the interval `[0, 2 * b ^ 2 - 1]` is invariant under `sumSqDigits b`. -/
theorem sumSqDigits_le_two_mul_sq_sub_one {b n : ℕ} (hb : 2 ≤ b) (hn : n ≤ 2 * b ^ 2 - 1) :
    sumSqDigits b n ≤ 2 * b ^ 2 - 1 := by
  have hb2_pos : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
  by_cases hlt_b2 : n < b ^ 2
  · have hlen : (Nat.digits b n).length ≤ 2 := digits_length_le_of_lt_pow hb hlt_b2
    have h1 : sumSqDigits b n ≤ 2 * (b - 1) ^ 2 :=
      (sumSqDigits_le_len_mul hb).trans (Nat.mul_le_mul_right _ hlen)
    have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hsub : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    have h2 : 2 * (b - 1) ^ 2 ≤ 2 * b ^ 2 - 1 := by
      zify [show 1 ≤ 2 * b ^ 2 by omega]
      rw [hsub]
      nlinarith
    exact h1.trans h2
  · have hge_b2 : b ^ 2 ≤ n := by omega
    set a := (n / b) % b
    set d := n % b
    have hab : a < b := Nat.mod_lt _ (by omega)
    have hdb : d < b := Nat.mod_lt _ (by omega)
    have hc_eq : n / b ^ 2 = 1 := by
      apply Nat.le_antisymm
      · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      · exact Nat.div_pos hge_b2 hb2_pos
    have hdecomp : n = 1 * b ^ 2 + a * b + d := by
      have h := eq_three_digits_decomp b n
      dsimp only [a, d]
      rwa [hc_eq] at h
    rw [hdecomp, sumSqDigits_three_digits hb (by omega : 1 < b) hab hdb]
    have ha_le : a ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hd_le : d ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hsub : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    have hbound : 1 ^ 2 + (b - 1) ^ 2 + (b - 1) ^ 2 ≤ 2 * b ^ 2 - 1 := by
      zify [show 1 ≤ 2 * b ^ 2 by omega]
      rw [hsub]
      nlinarith
    omega

private theorem sumSqDigits_lt_of_two_mul_sq_le {b n : ℕ} (hb : 2 ≤ b) (hn : 2 * b ^ 2 ≤ n) :
    sumSqDigits b n < n := by
  by_cases h4 : 4 ≤ (Nat.digits b n).length
  · exact sumSqDigits_lt_of_four_le_digits_length hb h4
  · have hlen3 : (Nat.digits b n).length ≤ 3 := by omega
    have hlt_b3 : n < b ^ 3 := by
      have h := Nat.lt_base_pow_length_digits (b := b) (m := n) (by omega)
      exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hlen3)
    set c := n / b ^ 2
    set a := (n / b) % b
    set d := n % b
    have hb2_pos : 0 < b ^ 2 := Nat.pow_pos (by omega)
    have hc2 : 2 ≤ c := Nat.le_div_iff_mul_le hb2_pos |>.mpr (by linarith)
    have hcb : c < b := Nat.div_lt_of_lt_mul (by linarith [show b ^ 2 * b = b ^ 3 by ring])
    have hab : a < b := Nat.mod_lt _ (by omega)
    have hdb : d < b := Nat.mod_lt _ (by omega)
    have hdecomp : n = c * b ^ 2 + a * b + d := eq_three_digits_decomp b n
    rw [hdecomp, sumSqDigits_three_digits hb hcb hab hdb]
    have ha_le : a ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hd_le : d ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hc2Z : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc2
    have hcbZ : (c : ℤ) ≤ (b : ℤ) - 1 := by omega
    have hsub : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    have hb2 : 2 * (b : ℤ) ≤ (b : ℤ) ^ 2 := by nlinarith
    have hc_gap : 2 * ((b : ℤ) - 1) ^ 2 < (c : ℤ) * (b : ℤ) ^ 2 - (c : ℤ) ^ 2 := by
      have hfac : (c : ℤ) * (b : ℤ) ^ 2 - (c : ℤ) ^ 2 = (c : ℤ) * ((b : ℤ) ^ 2 - (c : ℤ)) := by ring
      have hrem : 0 ≤ ((c : ℤ) - 2) * ((b : ℤ) ^ 2 - (c : ℤ) - ((b : ℤ) - 1)) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
    have hc_gap_nat : c ^ 2 + 2 * (b - 1) ^ 2 < c * b ^ 2 := by
      zify
      rw [hsub]
      linarith
    omega

/-- Every natural number reaches an iterate in `[0, 2 * b ^ 2 - 1]`. -/
theorem exists_iterate_le_two_mul_sq_sub_one {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∃ k, (sumSqDigits b)^[k] n ≤ 2 * b ^ 2 - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ 2 * b ^ 2 - 1
    · exact ⟨0, by simpa using hle⟩
    · have hb2_pos : 1 ≤ 2 * b ^ 2 := by nlinarith
      have hge : 2 * b ^ 2 ≤ n := by omega
      have hlt := sumSqDigits_lt_of_two_mul_sq_le hb hge
      obtain ⟨k, hk⟩ := ih (sumSqDigits b n) hlt
      refine ⟨k + 1, ?_⟩
      rwa [Function.iterate_succ_apply]

private theorem iterate_mul_eq_of_iterate_eq {α : Type*} {f : α → α} {p : ℕ} {x : α}
    (hp : f^[p] x = x) (k : ℕ) : f^[k * p] x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * p = p + k * p by ring, Function.iterate_add_apply, ih, hp]

/-- Section 2, Theorem (`main.tex:223`): every positive periodic point of `sumSqDigits b` lies in
`{1, ..., 2 * b ^ 2 - 1}`. -/
theorem mem_Icc_one_two_mul_sq_sub_one_of_mem_periodicPts {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (hper : n ∈ Function.periodicPts (sumSqDigits b)) :
    1 ≤ n ∧ n ≤ 2 * b ^ 2 - 1 := by
  refine ⟨hn, ?_⟩
  obtain ⟨p, hp_pos, hp_eq⟩ := hper
  obtain ⟨k, hk⟩ := exists_iterate_le_two_mul_sq_sub_one hb n
  have hinv : ∀ j, (sumSqDigits b)^[j] ((sumSqDigits b)^[k] n) ≤ 2 * b ^ 2 - 1 := by
    intro j
    induction j with
    | zero => simpa using hk
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact sumSqDigits_le_two_mul_sq_sub_one hb ih
  have hkp : k ≤ k * p := Nat.le_mul_of_pos_right k hp_pos
  have hiter_kp : (sumSqDigits b)^[k * p] n = n := iterate_mul_eq_of_iterate_eq hp_eq k
  have hsplit : (sumSqDigits b)^[k * p] n =
      (sumSqDigits b)^[k * p - k] ((sumSqDigits b)^[k] n) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkp]
  rw [← hiter_kp, hsplit]
  exact hinv (k * p - k)

/-- Section 2, Theorem (`main.tex:223`): every element in the periodic orbit of a cycle of
`sumSqDigits b` lies in `{1, ..., 2 * b ^ 2 - 1}`. -/
theorem mem_Icc_one_two_mul_sq_sub_one_of_mem_periodicOrbit_of_isCycle {b a x : ℕ} (hb : 2 ≤ b)
    (ha : 0 < a) (hcyc : IsCycle (sumSqDigits b) a)
    (hx : x ∈ Function.periodicOrbit (sumSqDigits b) a) :
    1 ≤ x ∧ x ≤ 2 * b ^ 2 - 1 := by
  have ha_per : a ∈ Function.periodicPts (sumSqDigits b) := by
    rw [← Function.minimalPeriod_pos_iff_mem_periodicPts]
    rw [isCycle_iff] at hcyc
    omega
  obtain ⟨k, rfl⟩ := Function.mem_periodicOrbit_iff ha_per |>.mp hx
  clear hx
  have hx_pos : 0 < (sumSqDigits b)^[k] a := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact sumSqDigits_pos_of_pos ih
  obtain ⟨p, hp_pos, hp_eq⟩ := ha_per
  have hper_k : (sumSqDigits b)^[k] a ∈ Function.periodicPts (sumSqDigits b) := by
    refine ⟨p, hp_pos, ?_⟩
    change (sumSqDigits b)^[p] ((sumSqDigits b)^[k] a) = (sumSqDigits b)^[k] a
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hp_eq]
  exact mem_Icc_one_two_mul_sq_sub_one_of_mem_periodicPts hb hx_pos hper_k

/-! ### Base-12 examples (`exm:fixedpoints` and `main.tex:233`) -/

private def sumSqDigits12Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else (n % 12) ^ 2 + sumSqDigits12Fuel f (n / 12)

private def sumSqDigits12 (n : ℕ) : ℕ :=
  sumSqDigits12Fuel 4 n

private theorem sumSqDigits_twelve_eq_fuel :
    ∀ (f n : ℕ), n < 12 ^ f → sumSqDigits 12 n = sumSqDigits12Fuel f n
  | 0, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    rw [sumSqDigits_zero, sumSqDigits12Fuel]
  | f + 1, n, hn => by
    by_cases hn0 : n = 0
    · subst hn0
      simp [sumSqDigits_zero, sumSqDigits12Fuel]
    · have hdecomp : n = (n / 12) * 12 + n % 12 := by linarith [Nat.div_add_mod n 12]
      have hmod : n % 12 < 12 := Nat.mod_lt n (by omega)
      have hdiv_lt : n / 12 < 12 ^ f := by
        rw [pow_succ'] at hn
        exact Nat.div_lt_of_lt_mul hn
      calc
        sumSqDigits 12 n = sumSqDigits 12 ((n / 12) * 12 + n % 12) := by
          conv_lhs => rw [hdecomp]
        _ = (n % 12) ^ 2 + sumSqDigits 12 (n / 12) :=
          sumSqDigits_add_mul (by omega : 2 ≤ 12) hmod
        _ = (n % 12) ^ 2 + sumSqDigits12Fuel f (n / 12) := by
          rw [sumSqDigits_twelve_eq_fuel f (n / 12) hdiv_lt]
        _ = sumSqDigits12Fuel (f + 1) n := by
          simp [sumSqDigits12Fuel, hn0]

private theorem sumSqDigits_twelve_eq_of_lt {n : ℕ} (hn : n < 20736) :
    sumSqDigits 12 n = sumSqDigits12 n :=
  sumSqDigits_twelve_eq_fuel 4 n (by omega)

private def fixedPointsFinset12Aux : Finset ℕ :=
  (Finset.Ioo 0 144).filter fun n ↦ sumSqDigits12 n = n

private theorem fixedPointsFinset_twelve_eq_aux :
    fixedPointsFinset 12 = fixedPointsFinset12Aux := by
  ext n
  simp only [mem_fixedPointsFinset, fixedPointsFinset12Aux, Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨hpos, hlt, hfix⟩
    exact ⟨⟨hpos, hlt⟩, by rw [← sumSqDigits_twelve_eq_of_lt (by omega)]; exact hfix⟩
  · rintro ⟨⟨hpos, hlt⟩, hfix⟩
    exact ⟨hpos, hlt, by rw [sumSqDigits_twelve_eq_of_lt (by omega)]; exact hfix⟩

/-- Section 2, Example `exm:fixedpoints` (`main.tex:219`): in base `b = 12`, the finset of
positive fixed points is `{1, 29, 125}`. -/
theorem fixedPointsFinset_twelve : fixedPointsFinset 12 = {1, 29, 125} := by
  rw [fixedPointsFinset_twelve_eq_aux]
  decide

/-- Section 2, Example `exm:fixedpoints` (`main.tex:219`): in base `b = 12`,
`fixedPoints 12 = {1, 29, 125}`. -/
theorem fixedPoints_twelve : fixedPoints 12 = {1, 29, 125} := by
  rw [fixedPoints_eq_coe_fixedPointsFinset (by decide : 2 ≤ 12), fixedPointsFinset_twelve]
  simp only [Finset.coe_insert, Finset.coe_singleton]

/-- Section 2, Example `exm:fixedpoints` (`main.tex:219`): `(fixedPointsFinset 12).card = 3`. -/
theorem card_fixedPointsFinset_twelve : (fixedPointsFinset 12).card = 3 := by
  rw [fixedPointsFinset_twelve]
  decide

private theorem isCycleWithTerminal_of_iterate_eq {α : Type*} {f : α → α}
    {p : ℕ} (hp : 2 ≤ p) {a z : α} (hper : f^[p] a = a) (hterm : f^[p - 1] a = z)
    (hmin : ∀ k ∈ Finset.Ico 1 p, f^[k] a ≠ a) :
    IsCycleWithTerminal f a z ∧ Function.minimalPeriod f a = p := by
  have hp_pos : 0 < p := by omega
  have hper_pt : Function.IsPeriodicPt f p a := hper
  have hdvd : Function.minimalPeriod f a ∣ p := hper_pt.minimalPeriod_dvd
  have hmp_pos : 0 < Function.minimalPeriod f a :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨p, hp_pos, hper⟩
  have hmp_le : Function.minimalPeriod f a ≤ p := Nat.le_of_dvd hp_pos hdvd
  have hmp_eq : Function.minimalPeriod f a = p := by
    by_contra hne
    have hmem : Function.minimalPeriod f a ∈ Finset.Ico 1 p :=
      Finset.mem_Ico.mpr ⟨hmp_pos, by omega⟩
    exact hmin _ hmem Function.iterate_minimalPeriod
  refine ⟨?_, hmp_eq⟩
  rw [isCycleWithTerminal_iff, hmp_eq]
  exact ⟨hp, hterm⟩

private theorem iterate_sumSqDigits_twelve_eq_of_lt {a : ℕ} (ha : a < 288) :
    ∀ k, (sumSqDigits 12)^[k] a = sumSqDigits12^[k] a
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_sumSqDigits_twelve_eq_of_lt ha k]
    have hle : sumSqDigits12^[k] a ≤ 287 := by
      have h1 : (sumSqDigits 12)^[k] a ≤ 2 * 12 ^ 2 - 1 := by
        induction k with
        | zero => simpa using (show a ≤ 2 * 12 ^ 2 - 1 by omega)
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact sumSqDigits_le_two_mul_sq_sub_one (by decide : 2 ≤ 12) ih
      rw [iterate_sumSqDigits_twelve_eq_of_lt ha k] at h1
      omega
    exact sumSqDigits_twelve_eq_of_lt (by omega)

/-- Section 2, Example (`main.tex:233`), Cycle 1 in base `b = 12`: `{5, 25}` has minimal period `2`
and terminal element `25`. -/
theorem cycle_twelve_5 :
    IsCycleWithTerminal (sumSqDigits 12) 5 25 ∧
      Function.minimalPeriod (sumSqDigits 12) 5 = 2 ∧
      (List.range 2).map (fun k ↦ (sumSqDigits 12)^[k] 5) = [5, 25] := by
  have haux : sumSqDigits12^[2] 5 = 5 ∧ sumSqDigits12^[1] 5 = 25 ∧
      (∀ k ∈ Finset.Ico 1 2, sumSqDigits12^[k] 5 ≠ 5) ∧
      (List.range 2).map (fun k ↦ sumSqDigits12^[k] 5) = [5, 25] := by decide
  have hit := iterate_sumSqDigits_twelve_eq_of_lt (by decide : 5 < 288)
  obtain ⟨hc, hm⟩ :=
    isCycleWithTerminal_of_iterate_eq (f := sumSqDigits 12) (z := 25) (by decide : 2 ≤ 2)
      (by rw [hit 2]; exact haux.1) (by rw [hit 1]; exact haux.2.1)
      (fun k hk ↦ by rw [hit k]; exact haux.2.2.1 k hk)
  refine ⟨hc, hm, ?_⟩
  simp_rw [hit]
  exact haux.2.2.2

/-- Section 2, Example (`main.tex:233`), Cycle 2 in base `b = 12`:
`{8, 64, 41, 34, 104, 128, 164, 66, 61, 26}` has minimal period `10` and terminal element `26`. -/
theorem cycle_twelve_8 :
    IsCycleWithTerminal (sumSqDigits 12) 8 26 ∧
      Function.minimalPeriod (sumSqDigits 12) 8 = 10 ∧
      (List.range 10).map (fun k ↦ (sumSqDigits 12)^[k] 8) =
        [8, 64, 41, 34, 104, 128, 164, 66, 61, 26] := by
  have haux : sumSqDigits12^[10] 8 = 8 ∧ sumSqDigits12^[9] 8 = 26 ∧
      (∀ k ∈ Finset.Ico 1 10, sumSqDigits12^[k] 8 ≠ 8) ∧
      (List.range 10).map (fun k ↦ sumSqDigits12^[k] 8) =
        [8, 64, 41, 34, 104, 128, 164, 66, 61, 26] := by decide
  have hit := iterate_sumSqDigits_twelve_eq_of_lt (by decide : 8 < 288)
  obtain ⟨hc, hm⟩ :=
    isCycleWithTerminal_of_iterate_eq (f := sumSqDigits 12) (z := 26) (by decide : 2 ≤ 10)
      (by rw [hit 10]; exact haux.1) (by rw [hit 9]; exact haux.2.1)
      (fun k hk ↦ by rw [hit k]; exact haux.2.2.1 k hk)
  refine ⟨hc, hm, ?_⟩
  simp_rw [hit]
  exact haux.2.2.2

/-- Section 2, Example (`main.tex:233`), Cycle 3 in base `b = 12`: `{20, 65, 50}` has minimal
period `3` and terminal element `50`. -/
theorem cycle_twelve_20 :
    IsCycleWithTerminal (sumSqDigits 12) 20 50 ∧
      Function.minimalPeriod (sumSqDigits 12) 20 = 3 ∧
      (List.range 3).map (fun k ↦ (sumSqDigits 12)^[k] 20) = [20, 65, 50] := by
  have haux : sumSqDigits12^[3] 20 = 20 ∧ sumSqDigits12^[2] 20 = 50 ∧
      (∀ k ∈ Finset.Ico 1 3, sumSqDigits12^[k] 20 ≠ 20) ∧
      (List.range 3).map (fun k ↦ sumSqDigits12^[k] 20) = [20, 65, 50] := by decide
  have hit := iterate_sumSqDigits_twelve_eq_of_lt (by decide : 20 < 288)
  obtain ⟨hc, hm⟩ :=
    isCycleWithTerminal_of_iterate_eq (f := sumSqDigits 12) (z := 50) (by decide : 2 ≤ 3)
      (by rw [hit 3]; exact haux.1) (by rw [hit 2]; exact haux.2.1)
      (fun k hk ↦ by rw [hit k]; exact haux.2.2.1 k hk)
  refine ⟨hc, hm, ?_⟩
  simp_rw [hit]
  exact haux.2.2.2

/-- Section 2, Example (`main.tex:233`), Cycle 4 in base `b = 12`: `{80, 100}` has minimal
period `2` and terminal element `100`. -/
theorem cycle_twelve_80 :
    IsCycleWithTerminal (sumSqDigits 12) 80 100 ∧
      Function.minimalPeriod (sumSqDigits 12) 80 = 2 ∧
      (List.range 2).map (fun k ↦ (sumSqDigits 12)^[k] 80) = [80, 100] := by
  have haux : sumSqDigits12^[2] 80 = 80 ∧ sumSqDigits12^[1] 80 = 100 ∧
      (∀ k ∈ Finset.Ico 1 2, sumSqDigits12^[k] 80 ≠ 80) ∧
      (List.range 2).map (fun k ↦ sumSqDigits12^[k] 80) = [80, 100] := by decide
  have hit := iterate_sumSqDigits_twelve_eq_of_lt (by decide : 80 < 288)
  obtain ⟨hc, hm⟩ :=
    isCycleWithTerminal_of_iterate_eq (f := sumSqDigits 12) (z := 100) (by decide : 2 ≤ 2)
      (by rw [hit 2]; exact haux.1) (by rw [hit 1]; exact haux.2.1)
      (fun k hk ↦ by rw [hit k]; exact haux.2.2.1 k hk)
  refine ⟨hc, hm, ?_⟩
  simp_rw [hit]
  exact haux.2.2.2

private def orbitTwelveList : List ℕ :=
  [0, 1, 29, 125, 5, 25, 8, 64, 41, 34, 104, 128, 164, 66, 61, 26, 20, 65, 50, 80, 100]

private theorem sumSqDigits12_iter_16_mem {m : ℕ} (hm : m < 288) :
    sumSqDigits12^[16] m ∈ orbitTwelveList := by
  have hlo : ∀ q < 12, ∀ r < 12, sumSqDigits12^[16] (12 * q + r) ∈ orbitTwelveList := by decide
  have hhi : ∀ q ∈ Finset.Ico 12 24, ∀ r < 12,
      sumSqDigits12^[16] (12 * q + r) ∈ orbitTwelveList := by decide
  rw [← Nat.div_add_mod m 12]
  by_cases hq : m / 12 < 12
  · exact hlo (m / 12) hq (m % 12) (Nat.mod_lt m (by omega))
  · exact hhi (m / 12) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (m % 12) (Nat.mod_lt m (by omega))

/-- Section 2, Example (`main.tex:233`): every positive periodic point of `sumSqDigits 12` is
either one of the fixed points `{1, 29, 125}` or lies on one of the four cycles `{5, 25}`,
`{8, 64, 41, 34, 104, 128, 164, 66, 61, 26}`, `{20, 65, 50}`, `{80, 100}`. -/
theorem periodicPts_twelve_subset {n : ℕ} (hn : 0 < n)
    (hper : n ∈ Function.periodicPts (sumSqDigits 12)) :
    n ∈ ({1, 29, 125, 5, 25, 8, 64, 41, 34, 104, 128, 164, 66, 61, 26, 20, 65, 50, 80, 100} :
      Finset ℕ) := by
  have hb : 2 ≤ 12 := by decide
  have hbounds := mem_Icc_one_two_mul_sq_sub_one_of_mem_periodicPts hb hn hper
  have hlt288 : n < 288 := by omega
  have hit : ∀ k, (sumSqDigits 12)^[k] n = sumSqDigits12^[k] n :=
    iterate_sumSqDigits_twelve_eq_of_lt hlt288
  obtain ⟨p, hp_pos, hp_eq⟩ := hper
  have hiter : (sumSqDigits 12)^[16 * p] n = n := iterate_mul_eq_of_iterate_eq hp_eq 16
  have h16_le : 16 ≤ 16 * p := Nat.le_mul_of_pos_right 16 hp_pos
  have hsplit : (sumSqDigits 12)^[16 * p] n =
      (sumSqDigits 12)^[16 * p - 16] ((sumSqDigits 12)^[16] n) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h16_le]
  have hclosed : ∀ k : ℕ, ∀ m ∈ orbitTwelveList, sumSqDigits12^[k] m ∈ orbitTwelveList := by
    intro k
    induction k with
    | zero => intro m hm; simpa using hm
    | succ k ihk =>
      intro m hm
      rw [Function.iterate_succ_apply]
      have h1 : ∀ x ∈ orbitTwelveList, sumSqDigits12 x ∈ orbitTwelveList := by decide
      exact ihk _ (h1 m hm)
  have hrew : (sumSqDigits 12)^[16 * p - 16] ((sumSqDigits 12)^[16] n) =
      sumSqDigits12^[16 * p - 16] (sumSqDigits12^[16] n) := by
    rw [← Function.iterate_add_apply, hit (16 * p - 16 + 16), Function.iterate_add_apply]
  have horbit : n ∈ orbitTwelveList := by
    rw [← hiter, hsplit, hrew]
    exact hclosed (16 * p - 16) (sumSqDigits12^[16] n) (sumSqDigits12_iter_16_mem hlt288)
  have hne0 : n ≠ 0 := by omega
  simp only [orbitTwelveList, List.mem_cons, List.not_mem_nil, or_false] at horbit
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases horbit with rfl | hrest
  · exact absurd rfl hne0
  · exact hrest

end

end Papers.arxiv_2310_04439
