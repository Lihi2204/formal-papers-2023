module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Elizabeth Thomas, K Vishnu
   Namboothiri, "On an exponential power sum", arXiv:2303.10853,
   https://arxiv.org/abs/2303.10853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2303_10853.ExponentialPowerSum

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Odd Power Sums, Faulhaber's Formula, and Bernoulli Number Retrieval

This module formalizes the power-sum and Bernoulli-number results of Sections 1–2 of
*On an exponential power sum* (`arXiv:2303.10853`):

1. **Power sums and Faulhaber polynomials**: `natPowerSum p k = ∑ s ∈ Finset.Icc 1 k, (s : ℚ) ^ p`,
   `faulhaberPoly b p : Polynomial ℚ`, and `natPowerSum_eq_faulhaberPoly_bernoulli`, matching
   Eq. (2) with `B_1 = -1/2` (Mathlib's `bernoulli`).
2. **Odd-exponent recurrence and even-exponent cancellation** (Corollary 2.5 and line 236):
   `natPowerSum_odd_rec_sub`, `natPowerSum_odd_rec`, and `natPowerSum_even_cancellation`.
3. **Explicit power-sum evaluations**: `natPowerSum_one`, `natPowerSum_two`, `natPowerSum_three`,
   `natPowerSum_four`, `natPowerSum_five`.
4. **Bernoulli number retrieval from equating Faulhaber's formula and the odd-power recurrence**:
   `oddPowerSumRecPoly`, `faulhaberPoly_eq_oddPowerSumRecPoly`, `faulhaberPoly_coeff_unique`,
   `bernoulli_eq_from_oddPowerSumRecPoly`, `bernoulli_one_from_faulhaber_eq`,
   `bernoulli_two_from_faulhaber_eq`, concrete instantiations at `p = 1, 3, 5`, and
   `bernoulli_odd_ge_three_eq_zero`.
5. **Formalization note witness**: `erratum_faulhaber_p3_coeff_B3` (line 257 of `main.tex`),
   together with the repaired `p = 3` identity `faulhaberPoly_three`.

## Main declarations

- `Papers.arxiv_2303_10853.natPowerSum`, `Papers.arxiv_2303_10853.natPowerSum_def`,
  `Papers.arxiv_2303_10853.natPowerSum_eq_sum_Ico_succ`.
- `Papers.arxiv_2303_10853.faulhaberPoly`, `Papers.arxiv_2303_10853.faulhaberPoly_def`,
  `Papers.arxiv_2303_10853.eval_faulhaberPoly`,
  `Papers.arxiv_2303_10853.natPowerSum_eq_faulhaberPoly_bernoulli`.
- `Papers.arxiv_2303_10853.natPowerSum_odd_rec_sub`,
  `Papers.arxiv_2303_10853.natPowerSum_odd_rec`,
  `Papers.arxiv_2303_10853.natPowerSum_even_cancellation`.
- `Papers.arxiv_2303_10853.natPowerSum_one`, `Papers.arxiv_2303_10853.natPowerSum_two`,
  `Papers.arxiv_2303_10853.natPowerSum_three`, `Papers.arxiv_2303_10853.natPowerSum_four`,
  `Papers.arxiv_2303_10853.natPowerSum_five`.
- `Papers.arxiv_2303_10853.oddPowerSumRecPoly`,
  `Papers.arxiv_2303_10853.faulhaberPoly_eq_oddPowerSumRecPoly`,
  `Papers.arxiv_2303_10853.coeff_faulhaberPoly`,
  `Papers.arxiv_2303_10853.faulhaberPoly_coeff_unique`,
  `Papers.arxiv_2303_10853.bernoulli_eq_from_oddPowerSumRecPoly`,
  `Papers.arxiv_2303_10853.bernoulli_one_from_faulhaber_eq`,
  `Papers.arxiv_2303_10853.bernoulli_two_from_faulhaber_eq`,
  `Papers.arxiv_2303_10853.bernoulli_two_from_printed_faulhaber_eq`,
  `Papers.arxiv_2303_10853.bernoulli_one_via_oddPowerSumRecPoly`,
  `Papers.arxiv_2303_10853.bernoulli_two_via_oddPowerSumRecPoly`,
  `Papers.arxiv_2303_10853.bernoulli_four_via_oddPowerSumRecPoly`,
  `Papers.arxiv_2303_10853.bernoulli_odd_ge_three_eq_zero`.
- `Papers.arxiv_2303_10853.faulhaberPoly_three`,
  `Papers.arxiv_2303_10853.erratum_faulhaber_p3_coeff_B3`.

## Source correspondence

Source file: `main.tex` (Sections 1–2):

- Eq. (2) (lines 98–101): `faulhaberPoly`,
  `natPowerSum_eq_faulhaberPoly_bernoulli`.
- Unnumbered display and Corollary 2.5 (Eq. (7), lines 221–236):
  `natPowerSum_odd_rec_sub`, `natPowerSum_odd_rec`, `natPowerSum_even_cancellation`.
- Lines 238–247: `natPowerSum_one` through `natPowerSum_five`.
- Lines 249–260: `oddPowerSumRecPoly`, `faulhaberPoly_eq_oddPowerSumRecPoly`,
  `faulhaberPoly_coeff_unique`, `bernoulli_eq_from_oddPowerSumRecPoly`,
  `bernoulli_one_from_faulhaber_eq`, `bernoulli_two_from_faulhaber_eq`,
  `bernoulli_two_from_printed_faulhaber_eq`,
  `bernoulli_one_via_oddPowerSumRecPoly`, `bernoulli_two_via_oddPowerSumRecPoly`,
  `bernoulli_four_via_oddPowerSumRecPoly`, `bernoulli_odd_ge_three_eq_zero`.
- Line 257: substituting $p = 3$ into Faulhaber's formula Eq. (2) prints the linear term as
  $-4 B_3 k$ instead of $-B_3 k$ (since $\frac{1}{4}(-1)^3\binom{4}{3} = -1$).
  `faulhaberPoly_three` proves the exact $p = 3$ expansion, and `erratum_faulhaber_p3_coeff_B3`
  certifies the discrepancy for any sequence $b$ with $b_3 \ne 0$. Because the third Bernoulli
  number satisfies $B_3 = 0$, the displayed polynomial equation at $p = 3$ remains numerically
  valid and the derived value $B_2 = 1/6$ is unaffected.
-/

public section

open scoped Finset Nat Polynomial

namespace Papers.arxiv_2303_10853

/-- Sum of `p`-th powers of the first `k` positive integers:
`h(p, k) = ∑ s ∈ Finset.Icc 1 k, (s : ℚ) ^ p`. -/
def natPowerSum (p k : ℕ) : ℚ :=
  ∑ s ∈ Finset.Icc 1 k, (s : ℚ) ^ p

/-- Definitional unfolding of `natPowerSum`. -/
theorem natPowerSum_def (p k : ℕ) :
    natPowerSum p k = ∑ s ∈ Finset.Icc 1 k, (s : ℚ) ^ p := by
  rfl

/-- At `k = 0`, `natPowerSum p 0 = 0`. -/
@[simp]
theorem natPowerSum_zero_right (p : ℕ) : natPowerSum p 0 = 0 := by
  simp [natPowerSum]

/-- At `p = 0`, `natPowerSum 0 k = k`. -/
@[simp]
theorem natPowerSum_zero_left (k : ℕ) : natPowerSum 0 k = k := by
  simp [natPowerSum]

private theorem ico_succ_right_eq_icc (a b : ℕ) : Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- Relation between `natPowerSum p k` and the `Finset.Ico 1 (k + 1)` integer power sum. -/
theorem natPowerSum_eq_sum_Ico_succ (p k : ℕ) :
    natPowerSum p k = ((∑ s ∈ Finset.Ico 1 (k + 1), (s : ℤ) ^ p : ℤ) : ℚ) := by
  rw [natPowerSum, ico_succ_right_eq_icc]
  push_cast
  rfl

/-- Faulhaber polynomial parameterized by a rational sequence `b : ℕ → ℚ`: `1 / (p + 1)` times
`X ^ (p + 1) + ∑ j ∈ Icc 1 p, (-1) ^ j * (p + 1).choose j * b j * X ^ (p - j + 1)`. -/
noncomputable def faulhaberPoly (b : ℕ → ℚ) (p : ℕ) : Polynomial ℚ :=
  Polynomial.C ((p + 1 : ℚ)⁻¹) *
    (Polynomial.X ^ (p + 1) +
      ∑ j ∈ Finset.Icc 1 p,
        Polynomial.C ((-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) * b j) *
          Polynomial.X ^ (p - j + 1))

/-- Definitional unfolding of `faulhaberPoly`. -/
theorem faulhaberPoly_def (b : ℕ → ℚ) (p : ℕ) :
    faulhaberPoly b p =
      Polynomial.C ((p + 1 : ℚ)⁻¹) *
        (Polynomial.X ^ (p + 1) +
          ∑ j ∈ Finset.Icc 1 p,
            Polynomial.C ((-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) * b j) *
              Polynomial.X ^ (p - j + 1)) := by
  rfl

/-- Evaluation of `faulhaberPoly b p` at a rational `x`. -/
@[simp]
theorem eval_faulhaberPoly (b : ℕ → ℚ) (p : ℕ) (x : ℚ) :
    (faulhaberPoly b p).eval x =
      (1 / (p + 1 : ℚ)) *
        (x ^ (p + 1) +
          ∑ j ∈ Finset.Icc 1 p, (-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) * b j * x ^ (p - j + 1)) := by
  rw [faulhaberPoly, one_div]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_finsetSum]

private theorem sum_faulhaber_bernoulli_eq_sum_range_succ (p k : ℕ) :
    (faulhaberPoly bernoulli p).eval (k : ℚ) =
      ∑ i ∈ Finset.range (p + 1),
        bernoulli' i * ((p + 1).choose i : ℚ) * (k : ℚ) ^ (p + 1 - i) / (p + 1) := by
  have hterm :
      ∑ j ∈ Finset.Icc 1 p,
          (-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) * bernoulli j * (k : ℚ) ^ (p - j + 1) =
        ∑ j ∈ Finset.Icc 1 p,
          bernoulli' j * ((p + 1).choose j : ℚ) * (k : ℚ) ^ (p + 1 - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjp : j ≤ p := (Finset.mem_Icc.mp hj).2
    rw [bernoulli'_eq_bernoulli j, show p + 1 - j = p - j + 1 by omega]
    ring
  rw [eval_faulhaberPoly, hterm, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p), Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one, bernoulli'_zero, one_mul, ico_succ_right_eq_icc,
    ← Finset.sum_div, one_div, mul_comm ((p + 1 : ℚ)⁻¹), ← div_eq_mul_inv, add_div]

private theorem sum_range_pow_eq_bernoulli'_sum (k p : ℕ) (hp : 1 ≤ p) :
    (∑ s ∈ Finset.range (k + 1), (s : ℚ) ^ p) =
      ∑ i ∈ Finset.range (p + 1),
        bernoulli' i * ((p + 1).choose i : ℚ) * (k : ℚ) ^ (p + 1 - i) / (p + 1) := by
  have h1 := sum_range_pow k p
  have hdiff : (∑ s ∈ Finset.range (k + 1), (s : ℚ) ^ p) =
      (∑ s ∈ Finset.range k, (s : ℚ) ^ p) + (k : ℚ) ^ p :=
    Finset.sum_range_succ _ k
  rw [hdiff, h1]
  have hsep : ∀ i ∈ Finset.range (p + 1),
      bernoulli' i * ((p + 1).choose i : ℚ) * (k : ℚ) ^ (p + 1 - i) / (p + 1) -
        bernoulli i * ((p + 1).choose i : ℚ) * (k : ℚ) ^ (p + 1 - i) / (p + 1) =
        if i = 1 then (k : ℚ) ^ p else 0 := by
    intro i _
    split_ifs with hi
    · subst hi
      simp only [bernoulli'_one, bernoulli_one, Nat.choose_one_right, Nat.add_sub_cancel]
      have hp1 : (p + 1 : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp [hp1]
      ring
    · rw [bernoulli_eq_bernoulli'_of_ne_one hi, sub_self]
  have hsub :
      (∑ i ∈ Finset.range (p + 1),
          bernoulli' i * ((p + 1).choose i : ℚ) * (k : ℚ) ^ (p + 1 - i) / (p + 1)) -
        (∑ i ∈ Finset.range (p + 1),
          bernoulli i * ((p + 1).choose i : ℚ) * (k : ℚ) ^ (p + 1 - i) / (p + 1)) =
        (k : ℚ) ^ p := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hsep, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr (by omega))]
  linarith

/-- Faulhaber's formula for all `p k : ℕ`:
`natPowerSum p k = (faulhaberPoly bernoulli p).eval (k : ℚ)`. -/
theorem natPowerSum_eq_faulhaberPoly_bernoulli (p k : ℕ) :
    natPowerSum p k = (faulhaberPoly bernoulli p).eval (k : ℚ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [eval_faulhaberPoly]
  · have hsum : natPowerSum p k = ∑ s ∈ Finset.range (k + 1), (s : ℚ) ^ p := by
      rw [natPowerSum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k),
        Nat.cast_zero, zero_pow (by omega), zero_add, ico_succ_right_eq_icc]
    rw [hsum, sum_range_pow_eq_bernoulli'_sum k p hp, ← sum_faulhaber_bernoulli_eq_sum_range_succ]

/-- Odd power sum recurrence indexed by `a ∈ Finset.Ico 1 p`:
for odd `p` and any `k : ℕ`, `natPowerSum p k` equals `(1 / 2)` times
`(k + 1) ^ p * k + ∑ a ∈ Ico 1 p, (-1) ^ (p - a) * (p.choose a) * (k + 1) ^ a *`
`natPowerSum (p - a) k`. -/
theorem natPowerSum_odd_rec_sub {p : ℕ} (hp : Odd p) (k : ℕ) :
    natPowerSum p k =
      (1 / 2 : ℚ) *
        (((k : ℚ) + 1) ^ p * (k : ℚ) +
          ∑ a ∈ Finset.Ico 1 p, (-1 : ℚ) ^ (p - a) * (p.choose a : ℚ) *
            ((k : ℚ) + 1) ^ a * natPowerSum (p - a) k) := by
  have hp1 : 1 ≤ p := Nat.succ_le_of_lt hp.pos
  have hbase := natPowerSum_sub_eq_sum hp1 (Nat.succ_pos k)
  have hQ := congrArg (Int.cast (R := ℚ)) hbase
  push_cast at hQ
  have hIco : ∀ q : ℕ, ((∑ s ∈ Finset.Ico 1 (k + 1), (s : ℚ) ^ q)) = natPowerSum q k := by
    intro q
    rw [natPowerSum, ico_succ_right_eq_icc]
  have hQ' :
      natPowerSum p k =
        ((k : ℚ) + 1) ^ p * (k : ℚ) +
          ∑ a ∈ Finset.range p, (-1 : ℚ) ^ (p - a) * (p.choose a : ℚ) *
            ((k : ℚ) + 1) ^ a * natPowerSum (p - a) k := by
    simpa [hIco] using hQ
  rw [Finset.sum_range_eq_add_Ico _ hp1, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, pow_zero, mul_one, hp.neg_one_pow] at hQ'
  linarith

/-- Odd power sum recurrence indexed by `j ∈ Finset.Ico 1 p`:
for odd `p` and any `k : ℕ`, `natPowerSum p k` equals `(1 / 2)` times
`(k + 1) ^ p * k + ∑ j ∈ Ico 1 p, (-1) ^ j * (p.choose j) * (k + 1) ^ (p - j) * natPowerSum j k`.
-/
theorem natPowerSum_odd_rec {p : ℕ} (hp : Odd p) (k : ℕ) :
    natPowerSum p k =
      (1 / 2 : ℚ) *
        (((k : ℚ) + 1) ^ p * (k : ℚ) +
          ∑ j ∈ Finset.Ico 1 p, (-1 : ℚ) ^ j * (p.choose j : ℚ) *
            ((k : ℚ) + 1) ^ (p - j) * natPowerSum j k) := by
  rw [natPowerSum_odd_rec_sub hp k]
  congr 2
  refine Finset.sum_bij (fun a _ ↦ p - a)
    (fun a ha ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega))
    (fun a₁ ha₁ a₂ ha₂ h ↦ by rw [Finset.mem_Ico] at ha₁ ha₂; omega)
    (fun j hj ↦ ⟨p - j, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega), by
      rw [Finset.mem_Ico] at hj; omega⟩)
    (fun a ha ↦ ?_)
  have hap : a ≤ p := (Finset.mem_Ico.mp ha).2.le
  rw [Nat.sub_sub_self hap, Nat.choose_symm hap]

/-- Even-exponent cancellation: when `p` is even and positive, the `a = 0` term
`(-1) ^ p * natPowerSum p k` equals `+natPowerSum p k` and cancels the left-hand side of
`natPowerSum_sub_eq_sum`, yielding a linear relation among lower power sums instead of a formula
for `natPowerSum p k`. -/
theorem natPowerSum_even_cancellation {p : ℕ} (hp : Even p) (hp1 : 1 ≤ p) (k : ℕ) :
    ((k : ℚ) + 1) ^ p * (k : ℚ) +
        ∑ a ∈ Finset.Ico 1 p, (-1 : ℚ) ^ (p - a) * (p.choose a : ℚ) *
          ((k : ℚ) + 1) ^ a * natPowerSum (p - a) k = 0 := by
  have hbase := natPowerSum_sub_eq_sum hp1 (Nat.succ_pos k)
  have hQ := congrArg (Int.cast (R := ℚ)) hbase
  push_cast at hQ
  have hIco : ∀ q : ℕ, ((∑ s ∈ Finset.Ico 1 (k + 1), (s : ℚ) ^ q)) = natPowerSum q k := by
    intro q
    rw [natPowerSum, ico_succ_right_eq_icc]
  have hQ' :
      natPowerSum p k =
        ((k : ℚ) + 1) ^ p * (k : ℚ) +
          ∑ a ∈ Finset.range p, (-1 : ℚ) ^ (p - a) * (p.choose a : ℚ) *
            ((k : ℚ) + 1) ^ a * natPowerSum (p - a) k := by
    simpa [hIco] using hQ
  rw [Finset.sum_range_eq_add_Ico _ hp1, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, pow_zero, mul_one, hp.neg_one_pow, one_mul] at hQ'
  linarith

/-- Explicit closed form for `natPowerSum 1 k = k * (k + 1) / 2`. -/
theorem natPowerSum_one (k : ℕ) :
    natPowerSum 1 k = (k : ℚ) * ((k : ℚ) + 1) / 2 := by
  have h := natPowerSum_odd_rec odd_one k
  rw [Finset.Ico_self, Finset.sum_empty, add_zero] at h
  linarith

/-- Explicit closed form for `natPowerSum 2 k = k * (k + 1) * (2 * k + 1) / 6`. -/
theorem natPowerSum_two (k : ℕ) :
    natPowerSum 2 k = (k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1) / 6 := by
  rw [natPowerSum_eq_faulhaberPoly_bernoulli 2 k, eval_faulhaberPoly,
    show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
  norm_num [bernoulli_one, bernoulli_two]
  ring

/-- Explicit closed form for `natPowerSum 3 k = (k * (k + 1) / 2) ^ 2`. -/
theorem natPowerSum_three (k : ℕ) :
    natPowerSum 3 k = ((k : ℚ) * ((k : ℚ) + 1) / 2) ^ 2 := by
  have h := natPowerSum_odd_rec (by decide : Odd 3) k
  rw [show Finset.Ico 1 3 = {1, 2} from by decide, Finset.sum_pair (by decide)] at h
  rw [natPowerSum_one, natPowerSum_two] at h
  norm_num at h
  linarith

/-- Explicit closed form for
`natPowerSum 4 k = k * (k + 1) * (2 * k + 1) * (3 * k ^ 2 + 3 * k - 1) / 30`. -/
theorem natPowerSum_four (k : ℕ) :
    natPowerSum 4 k =
      (k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1) *
        (3 * (k : ℚ) ^ 2 + 3 * (k : ℚ) - 1) / 30 := by
  rw [natPowerSum_eq_faulhaberPoly_bernoulli 4 k, eval_faulhaberPoly,
    show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  norm_num [bernoulli_one, bernoulli_two, hb3, hb4, Nat.choose]
  ring

/-- Explicit closed form for
`natPowerSum 5 k = k ^ 2 * (k + 1) ^ 2 * (2 * k ^ 2 + 2 * k - 1) / 12`. -/
theorem natPowerSum_five (k : ℕ) :
    natPowerSum 5 k =
      (k : ℚ) ^ 2 * ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) ^ 2 + 2 * (k : ℚ) - 1) / 12 := by
  have h := natPowerSum_odd_rec (by decide : Odd 5) k
  rw [show Finset.Ico 1 5 = {1, 2, 3, 4} from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton] at h
  rw [natPowerSum_one, natPowerSum_two, natPowerSum_three, natPowerSum_four] at h
  norm_num [Nat.choose] at h
  linarith

/-! ### Odd-power recurrence polynomial and Bernoulli number retrieval -/

/-- Polynomial on the right-hand side of the odd-exponent power-sum recurrence given lower-degree
power-sum polynomials `P j` (`1 ≤ j < p`):
`(1 / 2) * ((X + 1) ^ p * X + ∑ j ∈ Ico 1 p, (-1) ^ j * (p.choose j) * (X + 1) ^ (p - j) * P j)`.
-/
noncomputable def oddPowerSumRecPoly (P : ℕ → Polynomial ℚ) (p : ℕ) : Polynomial ℚ :=
  Polynomial.C (1 / 2 : ℚ) *
    ((Polynomial.X + 1) ^ p * Polynomial.X +
      ∑ j ∈ Finset.Ico 1 p,
        Polynomial.C ((-1 : ℚ) ^ j * (p.choose j : ℚ)) * (Polynomial.X + 1) ^ (p - j) * P j)

/-- Definitional unfolding of `oddPowerSumRecPoly`. -/
theorem oddPowerSumRecPoly_def (P : ℕ → Polynomial ℚ) (p : ℕ) :
    oddPowerSumRecPoly P p =
      Polynomial.C (1 / 2 : ℚ) *
        ((Polynomial.X + 1) ^ p * Polynomial.X +
          ∑ j ∈ Finset.Ico 1 p,
            Polynomial.C ((-1 : ℚ) ^ j * (p.choose j : ℚ)) *
              (Polynomial.X + 1) ^ (p - j) * P j) := by
  rfl

/-- Evaluation of `oddPowerSumRecPoly P p` at a rational `x`. -/
@[simp]
theorem eval_oddPowerSumRecPoly (P : ℕ → Polynomial ℚ) (p : ℕ) (x : ℚ) :
    (oddPowerSumRecPoly P p).eval x =
      (1 / 2 : ℚ) *
        ((x + 1) ^ p * x +
          ∑ j ∈ Finset.Ico 1 p,
            (-1 : ℚ) ^ j * (p.choose j : ℚ) * (x + 1) ^ (p - j) * (P j).eval x) := by
  rw [oddPowerSumRecPoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_finsetSum]

/-- When `p` is odd and each `P j` (`1 ≤ j < p`) evaluates to `natPowerSum j k`,
`oddPowerSumRecPoly P p` evaluates to `natPowerSum p k`. -/
theorem eval_oddPowerSumRecPoly_eq_natPowerSum {P : ℕ → Polynomial ℚ} {p : ℕ} (hp : Odd p)
    (k : ℕ) (hP : ∀ j ∈ Finset.Ico 1 p, (P j).eval (k : ℚ) = natPowerSum j k) :
    (oddPowerSumRecPoly P p).eval (k : ℚ) = natPowerSum p k := by
  rw [eval_oddPowerSumRecPoly, natPowerSum_odd_rec hp k]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hP j hj]

/-- Any polynomial `P : Polynomial ℚ` evaluating to `natPowerSum p k` for every `k : ℕ` equals
`faulhaberPoly bernoulli p`. -/
theorem natPowerSum_eq_eval_iff_poly_eq (p : ℕ) (P : Polynomial ℚ)
    (hP : ∀ k : ℕ, P.eval (k : ℚ) = natPowerSum p k) :
    P = faulhaberPoly bernoulli p := by
  apply Polynomial.eq_of_infinite_eval_eq P (faulhaberPoly bernoulli p)
  refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℚ)) ?_
    (Set.infinite_range_of_injective Nat.cast_injective)
  rintro x ⟨k, rfl⟩
  rw [Set.mem_ofPred_eq, hP k, natPowerSum_eq_faulhaberPoly_bernoulli p k]

/-- Polynomial equality between Faulhaber's formula and the odd-exponent recurrence polynomial:
for odd `p` and polynomials `P j` evaluating to `natPowerSum j k` for `1 ≤ j < p`,
`faulhaberPoly bernoulli p = oddPowerSumRecPoly P p`. -/
theorem faulhaberPoly_eq_oddPowerSumRecPoly {P : ℕ → Polynomial ℚ} {p : ℕ} (hp : Odd p)
    (hP : ∀ j ∈ Finset.Ico 1 p, ∀ k : ℕ, (P j).eval (k : ℚ) = natPowerSum j k) :
    faulhaberPoly bernoulli p = oddPowerSumRecPoly P p := by
  symm
  refine natPowerSum_eq_eval_iff_poly_eq p (oddPowerSumRecPoly P p) fun k ↦ ?_
  exact eval_oddPowerSumRecPoly_eq_natPowerSum hp k fun j hj ↦ hP j hj k

/-- Coefficient of `X ^ (p - j + 1)` in `faulhaberPoly b p` for `1 ≤ j ≤ p`:
`(faulhaberPoly b p).coeff (p - j + 1) = (-1) ^ j * ((p + 1).choose j) * b j / (p + 1)`. -/
theorem coeff_faulhaberPoly {b : ℕ → ℚ} {p j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) :
    (faulhaberPoly b p).coeff (p - j + 1) =
      (-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) * b j / (p + 1 : ℚ) := by
  rw [faulhaberPoly, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have hne : p - j + 1 ≠ p + 1 := by omega
  rw [ite_eq_right hne, zero_add]
  have hsum_coeff :
      (∑ i ∈ Finset.Icc 1 p,
          Polynomial.C ((-1 : ℚ) ^ i * ((p + 1).choose i : ℚ) * b i) *
            Polynomial.X ^ (p - i + 1)).coeff (p - j + 1) =
        ∑ i ∈ Finset.Icc 1 p,
          (Polynomial.C ((-1 : ℚ) ^ i * ((p + 1).choose i : ℚ) * b i) *
            Polynomial.X ^ (p - i + 1)).coeff (p - j + 1) := by
    simp
  rw [hsum_coeff]
  have hterm : ∀ i ∈ Finset.Icc 1 p,
      (Polynomial.C ((-1 : ℚ) ^ i * ((p + 1).choose i : ℚ) * b i) *
          Polynomial.X ^ (p - i + 1)).coeff (p - j + 1) =
        if i = j then (-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) * b j else 0 := by
    intro i hi
    have hip : i ≤ p := (Finset.mem_Icc.mp hi).2
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne' : p - j ≠ p - i := by omega
      simp [hij, hne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_Icc.mpr ⟨hj1, hjp⟩), div_eq_inv_mul]

/-- General Bernoulli number uniqueness: for any `p : ℕ`, if a sequence `b : ℕ → ℚ` satisfies
`faulhaberPoly b p = P` where `P` evaluates to `natPowerSum p k` for every `k : ℕ`, then
`b j = bernoulli j` for every `1 ≤ j ≤ p`. -/
theorem faulhaberPoly_coeff_unique {p : ℕ} {b : ℕ → ℚ} {P : Polynomial ℚ}
    (hP : ∀ k : ℕ, P.eval (k : ℚ) = natPowerSum p k)
    (heq : faulhaberPoly b p = P) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) :
    b j = bernoulli j := by
  have hpoly : faulhaberPoly b p = faulhaberPoly bernoulli p :=
    heq.trans (natPowerSum_eq_eval_iff_poly_eq p P hP)
  have hcoeff := congrArg (fun Q : Polynomial ℚ ↦ Q.coeff (p - j + 1)) hpoly
  rw [coeff_faulhaberPoly hj1 hjp, coeff_faulhaberPoly hj1 hjp] at hcoeff
  have hden : (p + 1 : ℚ) ≠ 0 := by positivity
  have hch : ((p + 1).choose j : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hpow : (-1 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  exact mul_right_cancel₀ (div_ne_zero (mul_ne_zero hpow hch) hden)
    (by
      calc
        b j * ((-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) / (p + 1 : ℚ))
          = (-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) * b j / (p + 1 : ℚ) := by ring
        _ = (-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) * bernoulli j / (p + 1 : ℚ) := hcoeff
        _ = bernoulli j * ((-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) / (p + 1 : ℚ)) := by ring)

/-- Explicit Bernoulli number retrieval from the odd-power recurrence polynomial:
for odd `p`, lower power-sum polynomials `P j` (`1 ≤ j < p`), and `1 ≤ j ≤ p`, `bernoulli j` is
determined by the degree-`(p - j + 1)` coefficient of `oddPowerSumRecPoly P p`. -/
theorem bernoulli_eq_from_oddPowerSumRecPoly {P : ℕ → Polynomial ℚ} {p : ℕ} (hp : Odd p)
    (hP : ∀ j ∈ Finset.Ico 1 p, ∀ k : ℕ, (P j).eval (k : ℚ) = natPowerSum j k)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) :
    bernoulli j =
      (-1 : ℚ) ^ j * (p + 1 : ℚ) / ((p + 1).choose j : ℚ) *
        (oddPowerSumRecPoly P p).coeff (p - j + 1) := by
  have hpoly := faulhaberPoly_eq_oddPowerSumRecPoly hp hP
  have hcoeff : (oddPowerSumRecPoly P p).coeff (p - j + 1) =
      (-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) * bernoulli j / (p + 1 : ℚ) := by
    rw [← hpoly, coeff_faulhaberPoly hj1 hjp]
  rw [hcoeff]
  have hden : (p + 1 : ℚ) ≠ 0 := by positivity
  have hch : ((p + 1).choose j : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hsq : ((-1 : ℚ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  field_simp [hden, hch]
  rw [hsq, mul_one]

/-- Retrieval of `B₁ = -1/2` by comparing the linear (`X ^ 1`) coefficients of the degree-`2`
Faulhaber polynomial and `(1/2) * X * (X + 1)`. -/
theorem bernoulli_one_from_faulhaber_eq (B₁ : ℚ)
    (h : Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1) =
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.X ^ 2 - Polynomial.C (2 * B₁) * Polynomial.X)) :
    B₁ = -1 / 2 := by
  have hexp :
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1) =
        Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X := by
    ring
  have hexp2 :
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.X ^ 2 - Polynomial.C (2 * B₁) * Polynomial.X) =
        Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 -
          (Polynomial.C (1 / 2 : ℚ) * Polynomial.C (2 * B₁)) * Polynomial.X := by
    ring
  rw [hexp, hexp2, ← Polynomial.C_mul] at h
  have h1 := congrArg (fun Q : Polynomial ℚ ↦ Q.coeff 1) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X] at h1
  norm_num at h1
  linarith

/-- Retrieval of `B₂ = 1/6` by comparing the quadratic (`X ^ 2`) coefficients of the degree-`4`
Faulhaber polynomial and the `p = 3` odd-power recurrence polynomial. -/
theorem bernoulli_two_from_faulhaber_eq (B₁ B₂ B₃ : ℚ)
    (h : Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 4 -
        Polynomial.C B₁ * Polynomial.X ^ 3 +
        Polynomial.C (3 / 2 * B₂) * Polynomial.X ^ 2 -
        Polynomial.C B₃ * Polynomial.X =
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1) ^ 3 * Polynomial.X -
        Polynomial.C (3 / 2 : ℚ) * (Polynomial.X + 1) ^ 2 *
          (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1)) +
        Polynomial.C (3 / 2 : ℚ) * (Polynomial.X + 1) *
          (Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) *
            (2 * Polynomial.X + 1))) :
    B₂ = 1 / 6 := by
  have hRHS :
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1) ^ 3 * Polynomial.X -
          Polynomial.C (3 / 2 : ℚ) * (Polynomial.X + 1) ^ 2 *
            (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1)) +
          Polynomial.C (3 / 2 : ℚ) * (Polynomial.X + 1) *
            (Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) *
              (2 * Polynomial.X + 1)) =
        Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 4 +
          Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3 +
          Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 2 := by
    have h34 : Polynomial.C (3 / 2 : ℚ) * Polynomial.C (1 / 2 : ℚ) = Polynomial.C (3 / 4 : ℚ) := by
      rw [← Polynomial.C_mul]; norm_num
    have h14 : Polynomial.C (3 / 2 : ℚ) * Polynomial.C (1 / 6 : ℚ) = Polynomial.C (1 / 4 : ℚ) := by
      rw [← Polynomial.C_mul]; norm_num
    have h24 : Polynomial.C (1 / 2 : ℚ) = Polynomial.C (1 / 4 : ℚ) * 2 := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← Polynomial.C_mul]; norm_num
    have h34' : Polynomial.C (3 / 4 : ℚ) = Polynomial.C (1 / 4 : ℚ) * 3 := by
      rw [show (3 : Polynomial ℚ) = Polynomial.C 3 from rfl, ← Polynomial.C_mul]; norm_num
    calc
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1) ^ 3 * Polynomial.X -
          Polynomial.C (3 / 2 : ℚ) * (Polynomial.X + 1) ^ 2 *
            (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1)) +
          Polynomial.C (3 / 2 : ℚ) * (Polynomial.X + 1) *
            (Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) *
              (2 * Polynomial.X + 1))
        = Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1) ^ 3 * Polynomial.X -
            (Polynomial.C (3 / 2 : ℚ) * Polynomial.C (1 / 2 : ℚ)) *
              (Polynomial.X + 1) ^ 3 * Polynomial.X +
            (Polynomial.C (3 / 2 : ℚ) * Polynomial.C (1 / 6 : ℚ)) *
              (Polynomial.X + 1) ^ 2 * Polynomial.X * (2 * Polynomial.X + 1) := by ring
      _ = Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 4 +
            Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3 +
            Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 2 := by
            rw [h34, h14, h24, h34']
            ring
  rw [hRHS] at h
  have h2 := congrArg (fun Q : Polynomial ℚ ↦ Q.coeff 2) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X] at h2
  norm_num at h2
  linarith

/-- Comparing `X ^ 2` coefficients also retrieves `B₂ = 1/6` (and `X ^ 1` gives `B₃ = 0`) from the
printed `p = 3` polynomial equation with linear term `-4 * B₃ * X`. -/
theorem bernoulli_two_from_printed_faulhaber_eq (B₁ B₂ B₃ : ℚ)
    (h : Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 4 -
        Polynomial.C B₁ * Polynomial.X ^ 3 +
        Polynomial.C (3 / 2 * B₂) * Polynomial.X ^ 2 -
        Polynomial.C (4 * B₃) * Polynomial.X =
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1) ^ 3 * Polynomial.X -
        Polynomial.C (3 / 2 : ℚ) * (Polynomial.X + 1) ^ 2 *
          (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1)) +
        Polynomial.C (3 / 2 : ℚ) * (Polynomial.X + 1) *
          (Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) *
            (2 * Polynomial.X + 1))) :
    B₂ = 1 / 6 :=
  bernoulli_two_from_faulhaber_eq B₁ B₂ (4 * B₃) h

/-- Exact Faulhaber polynomial at `p = 3`:
`faulhaberPoly b 3 = (1/4) X^4 - (b 1) X^3 + (3/2)(b 2) X^2 - (b 3) X`.
Notice the linear coefficient is `-b 3`, not `-4 * b 3`. -/
theorem faulhaberPoly_three (b : ℕ → ℚ) :
    faulhaberPoly b 3 =
      Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 4 -
        Polynomial.C (b 1) * Polynomial.X ^ 3 +
        Polynomial.C (3 / 2 * b 2) * Polynomial.X ^ 2 -
        Polynomial.C (b 3) * Polynomial.X := by
  rw [faulhaberPoly, show Finset.Icc 1 3 = {1, 2, 3} from by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  have h1 : ((-1 : ℚ) ^ 1 * ((3 + 1).choose 1 : ℚ) * b 1) = (-4 : ℚ) * b 1 := by
    norm_num [Nat.choose]
  have h2 : ((-1 : ℚ) ^ 2 * ((3 + 1).choose 2 : ℚ) * b 2) = (6 : ℚ) * b 2 := by
    norm_num [Nat.choose]
  have h3 : ((-1 : ℚ) ^ 3 * ((3 + 1).choose 3 : ℚ) * b 3) = (-4 : ℚ) * b 3 := by
    norm_num [Nat.choose]
  have h4 : ((((3 : ℕ) : ℚ) + 1)⁻¹) = (1 / 4 : ℚ) := by norm_num
  have h5 : (3 / 2 * b 2 : ℚ) = (3 / 2 : ℚ) * b 2 := rfl
  rw [h1, h2, h3, h4, h5]
  simp only [Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat]
  have h32 : Polynomial.C (3 / 2 : ℚ) = Polynomial.C (1 / 4 : ℚ) * Polynomial.C (6 : ℚ) := by
    rw [← Polynomial.C_mul]; norm_num
  have h14 : Polynomial.C (1 / 4 : ℚ) * Polynomial.C (4 : ℚ) = 1 := by
    rw [← Polynomial.C_mul]; norm_num
  rw [h32]
  calc
    Polynomial.C (1 / 4 : ℚ) *
        (Polynomial.X ^ (3 + 1) +
          (-(Polynomial.C (4 : ℚ)) * Polynomial.C (b 1) * Polynomial.X ^ (3 - 1 + 1) +
            (Polynomial.C (6 : ℚ) * Polynomial.C (b 2) * Polynomial.X ^ (3 - 2 + 1) +
              -(Polynomial.C (4 : ℚ)) * Polynomial.C (b 3) * Polynomial.X ^ (3 - 3 + 1))))
      = Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 4 -
          (Polynomial.C (1 / 4 : ℚ) * Polynomial.C (4 : ℚ)) * Polynomial.C (b 1) *
            Polynomial.X ^ 3 +
          Polynomial.C (1 / 4 : ℚ) * Polynomial.C (6 : ℚ) * Polynomial.C (b 2) *
            Polynomial.X ^ 2 -
          (Polynomial.C (1 / 4 : ℚ) * Polynomial.C (4 : ℚ)) * Polynomial.C (b 3) *
            Polynomial.X := by ring
    _ = Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 4 -
          Polynomial.C (b 1) * Polynomial.X ^ 3 +
          Polynomial.C (1 / 4 : ℚ) * Polynomial.C (6 : ℚ) * Polynomial.C (b 2) *
            Polynomial.X ^ 2 -
          Polynomial.C (b 3) * Polynomial.X := by rw [h14, one_mul, one_mul]

/-- Instantiation of `bernoulli_one_from_faulhaber_eq` from `faulhaberPoly_eq_oddPowerSumRecPoly`
at `p = 1`, retrieving `bernoulli 1 = -1 / 2`. -/
theorem bernoulli_one_via_oddPowerSumRecPoly : bernoulli 1 = -1 / 2 := by
  have hpoly : faulhaberPoly bernoulli 1 = oddPowerSumRecPoly (fun _ ↦ 0) 1 :=
    faulhaberPoly_eq_oddPowerSumRecPoly odd_one fun j hj ↦ by
      simp at hj
  have hLHS : faulhaberPoly bernoulli 1 =
      Polynomial.C (1 / 2 : ℚ) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * bernoulli 1) * Polynomial.X) := by
    rw [faulhaberPoly, show Finset.Icc 1 1 = {1} from by decide, Finset.sum_singleton]
    have hc1 : ((-1 : ℚ) ^ 1 * ((1 + 1).choose 1 : ℚ) * bernoulli 1) = -(2 * bernoulli 1) := by
      norm_num [Nat.choose]
    have hc2 : ((((1 : ℕ) : ℚ) + 1)⁻¹) = (1 / 2 : ℚ) := by norm_num
    rw [hc1, hc2, Polynomial.C_neg]
    ring
  have hRHS : oddPowerSumRecPoly (fun _ ↦ 0) 1 =
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1) := by
    rw [oddPowerSumRecPoly, Finset.Ico_self, Finset.sum_empty, add_zero]
    ring
  rw [hLHS, hRHS] at hpoly
  exact bernoulli_one_from_faulhaber_eq (bernoulli 1) hpoly.symm

/-- Instantiation of `bernoulli_two_from_faulhaber_eq` from `faulhaberPoly_eq_oddPowerSumRecPoly`
at `p = 3`, retrieving `bernoulli 2 = 1 / 6`. -/
theorem bernoulli_two_via_oddPowerSumRecPoly : bernoulli 2 = 1 / 6 := by
  let P : ℕ → Polynomial ℚ := fun j ↦
    if j = 1 then Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1)
    else Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1)
  have hP : ∀ j ∈ Finset.Ico 1 3, ∀ k : ℕ, (P j).eval (k : ℚ) = natPowerSum j k := by
    intro j hj k
    have hj12 : j = 1 ∨ j = 2 := by
      rw [Finset.mem_Ico] at hj
      omega
    rcases hj12 with rfl | rfl
    · simp only [P, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_one, natPowerSum_one]
      ring
    · simp only [P, OfNat.ofNat_ne_one, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat,
        natPowerSum_two]
      ring
  have hpoly := faulhaberPoly_eq_oddPowerSumRecPoly (by decide : Odd 3) hP
  rw [faulhaberPoly_three] at hpoly
  have hRHS : oddPowerSumRecPoly P 3 =
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1) ^ 3 * Polynomial.X -
        Polynomial.C (3 / 2 : ℚ) * (Polynomial.X + 1) ^ 2 *
          (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1)) +
        Polynomial.C (3 / 2 : ℚ) * (Polynomial.X + 1) *
          (Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) *
            (2 * Polynomial.X + 1)) := by
    rw [oddPowerSumRecPoly, show Finset.Ico 1 3 = {1, 2} from by decide,
      Finset.sum_pair (by decide)]
    have hc1 : ((-1 : ℚ) ^ 1 * ((3 : ℕ).choose 1 : ℚ)) = (-3 : ℚ) := by
      norm_num [Nat.choose]
    have hc2 : ((-1 : ℚ) ^ 2 * ((3 : ℕ).choose 2 : ℚ)) = (3 : ℚ) := by
      norm_num [Nat.choose]
    have h32 : Polynomial.C (3 / 2 : ℚ) = Polynomial.C (1 / 2 : ℚ) * Polynomial.C (3 : ℚ) := by
      rw [← Polynomial.C_mul]; norm_num
    rw [hc1, hc2, Polynomial.C_neg, h32]
    dsimp only [P]
    simp only [↓reduceIte, OfNat.ofNat_ne_one]
    ring
  rw [hRHS] at hpoly
  exact bernoulli_two_from_faulhaber_eq (bernoulli 1) (bernoulli 2) (bernoulli 3) hpoly

/-- Retrieval of `bernoulli 4 = -1 / 30` from `bernoulli_eq_from_oddPowerSumRecPoly` at `p = 5`. -/
theorem bernoulli_four_via_oddPowerSumRecPoly : bernoulli 4 = -1 / 30 := by
  let P : ℕ → Polynomial ℚ := fun j ↦
    match j with
    | 1 => Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1)
    | 2 => Polynomial.C (1 / 6 : ℚ) * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1)
    | 3 => (Polynomial.C (1 / 2 : ℚ) * Polynomial.X * (Polynomial.X + 1)) ^ 2
    | _ => Polynomial.C (1 / 30 : ℚ) * Polynomial.X * (Polynomial.X + 1) *
        (2 * Polynomial.X + 1) * (3 * Polynomial.X ^ 2 + 3 * Polynomial.X - 1)
  have hP : ∀ j ∈ Finset.Ico 1 5, ∀ k : ℕ, (P j).eval (k : ℚ) = natPowerSum j k := by
    intro j hj k
    rw [Finset.mem_Ico] at hj
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_one, natPowerSum_one]
      ring
    · simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_ofNat, natPowerSum_two]
      ring
    · simp only [P, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_one, natPowerSum_three]
      ring
    · simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_ofNat,
        natPowerSum_four]
      ring
  have h := bernoulli_eq_from_oddPowerSumRecPoly (by decide : Odd 5) hP
    (by decide : 1 ≤ 4) (by decide : 4 ≤ 5)
  have hpoly : oddPowerSumRecPoly P 5 =
      Polynomial.C (1 / 12 : ℚ) * Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 *
        (2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℚ)) ?_
      (Set.infinite_range_of_injective Nat.cast_injective)
    rintro x ⟨k, rfl⟩
    rw [Set.mem_ofPred_eq, eval_oddPowerSumRecPoly_eq_natPowerSum (by decide : Odd 5) k
      (fun j hj ↦ hP j hj k), natPowerSum_five]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_ofNat]
    ring
  rw [hpoly] at h
  have hcoeff :
      (Polynomial.C (1 / 12 : ℚ) * Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 *
          (2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1)).coeff 2 = -1 / 12 := by
    have hexpand :
        Polynomial.C (1 / 12 : ℚ) * Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 *
            (2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1) =
          Polynomial.C (1 / 6 : ℚ) * Polynomial.X ^ 6 +
            Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 5 +
            Polynomial.C (5 / 12 : ℚ) * Polynomial.X ^ 4 -
            Polynomial.C (1 / 12 : ℚ) * Polynomial.X ^ 2 := by
      have h16 : Polynomial.C (1 / 6 : ℚ) = Polynomial.C (1 / 12 : ℚ) * 2 := by
        rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← Polynomial.C_mul]; norm_num
      have h12 : Polynomial.C (1 / 2 : ℚ) = Polynomial.C (1 / 12 : ℚ) * 6 := by
        rw [show (6 : Polynomial ℚ) = Polynomial.C 6 from rfl, ← Polynomial.C_mul]; norm_num
      have h512 : Polynomial.C (5 / 12 : ℚ) = Polynomial.C (1 / 12 : ℚ) * 5 := by
        rw [show (5 : Polynomial ℚ) = Polynomial.C 5 from rfl, ← Polynomial.C_mul]; norm_num
      rw [h16, h12, h512]
      ring
    rw [hexpand]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    norm_num
  norm_num [Nat.choose, hcoeff] at h
  linarith

/-- Vanishing of all odd-indexed Bernoulli numbers `B_{2n - 1}` for `n ≥ 2`. -/
theorem bernoulli_odd_ge_three_eq_zero {n : ℕ} (hn : 2 ≤ n) : bernoulli (2 * n - 1) = 0 := by
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  exact bernoulli_eq_zero_of_odd hodd (by omega)

/-- Counterexample showing that replacing the linear term `-b 3 * X` of `faulhaberPoly b 3` with
`-4 * b 3 * X` fails as a polynomial identity whenever `b 3 ≠ 0`. -/
theorem erratum_faulhaber_p3_coeff_B3 (b : ℕ → ℚ) (hb3 : b 3 ≠ 0) :
    faulhaberPoly b 3 ≠
      Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 4 -
        Polynomial.C (b 1) * Polynomial.X ^ 3 +
        Polynomial.C (3 / 2 * b 2) * Polynomial.X ^ 2 -
        Polynomial.C (4 * b 3) * Polynomial.X := by
  rw [faulhaberPoly_three]
  intro h
  have h1 := congrArg (fun Q : Polynomial ℚ ↦ Q.coeff 1) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X] at h1
  norm_num at h1
  exact hb3 (by linarith)

end Papers.arxiv_2303_10853
