module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shraddha Rajkhowa, Nipen Saikia, "Some
   Identities of Ramanujan's q-Continued Fractions of Order Fourteen and Twenty-Eight, and
   Vanishing Coefficients", arXiv:2305.14988, https://arxiv.org/abs/2305.14988. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.ContinuedFraction
public import Papers.arxiv_2305_14988.ThetaDefs

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Ramanujan's Entry 12 General $q$-Continued Fraction

This module formalizes Ramanujan's general continued fraction identity (Berndt, *Ramanujan's
Notebooks, Part III*, p. 24, Entry 12), cited as equation `(1.9)` (`\eqref{gc}`) in Shraddha
Rajkhowa and Nipen Saikia, *"Some Identities of Ramanujan's q-Continued Fractions of Order Fourteen
and Twenty-Eight, and Vanishing Coefficients"* (`arXiv:2305.14988`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_14988.entry12Den`, `entry12Num`: partial denominator and partial numerator
  sequences of Entry 12 over any commutative ring.
* `Papers.arxiv_2305_14988.cfConv_eq_cfNum_div_cfDen`, `inv_cfConv_eq_cfDen_div_cfNum`:
  field-level relation between `PowerSeries.cfConv` and continuant quotients `cfNum / cfDen`.
* `Papers.arxiv_2305_14988.entry12_tendsto_cfDen_div_cfNum`, `entry12_tendsto_inv_cfConv`,
  `entry12_tendsto_inv_cfConv_of_pos`: analytic convergent limit of Entry 12 for
  $\lVert a b \rVert < 1$ and $\lVert q \rVert < 1$.

The terminating case $a = b q^{2m + 1}$ (`entry12_terminating_cfDen_div_cfNum`,
`entry12_terminating_cfDen_div_cfNum_int`) and the counterexample to the misprinted prose
condition $a = b^{2m + 1}$ (`entry12_prose_typo_counterexample`) are proved in
`Papers.arxiv_2305_14988.Entry12Terminating`.

## Source correspondence

* `main.tex` (`arXiv:2305.14988v1`), Section 1 (lines 165--169):
  * Equation `(1.9)` (`\eqref{gc}`): `entry12Den`, `entry12Num`,
    `entry12_tendsto_cfDen_div_cfNum`, `entry12_tendsto_inv_cfConv`,
    `entry12_tendsto_inv_cfConv_of_pos`.
-/

public section

namespace Papers.arxiv_2305_14988

/-! ### Part 1: Partial Sequences, Continuant Algebra, and Polynomial Recurrences -/

section Entry12Algebra

variable {R : Type*} [CommRing R]

/-- Partial denominator sequence of Ramanujan's Entry 12 continued fraction:
`entry12Den a b q 0 = 1 - a * b` and
`entry12Den a b q (k + 1) = (1 - a * b) * (q ^ (2 * (k + 1)) + 1)`. -/
def entry12Den (a b q : R) : ℕ → R
  | 0 => 1 - a * b
  | k + 1 => (1 - a * b) * (q ^ (2 * (k + 1)) + 1)

/-- Explicit match definition of `entry12Den`. -/
theorem entry12Den_def (a b q : R) (k : ℕ) :
    entry12Den a b q k =
      match k with
      | 0 => 1 - a * b
      | m + 1 => (1 - a * b) * (q ^ (2 * (m + 1)) + 1) := by rfl

/-- Zero-index value `entry12Den a b q 0 = 1 - a * b`. -/
@[simp, grind =]
theorem entry12Den_zero (a b q : R) : entry12Den a b q 0 = 1 - a * b := by rfl

/-- Successor-index value `entry12Den a b q (k + 1) = (1 - a * b) * (q ^ (2 * (k + 1)) + 1)`. -/
@[simp, grind =]
theorem entry12Den_succ (a b q : R) (k : ℕ) :
    entry12Den a b q (k + 1) = (1 - a * b) * (q ^ (2 * (k + 1)) + 1) := by rfl

/-- Symmetry of `entry12Den` in `a` and `b`. -/
theorem entry12Den_comm (a b q : R) (k : ℕ) : entry12Den a b q k = entry12Den b a q k := by
  cases k with
  | zero => simp [mul_comm]
  | succ k => simp [mul_comm]

/-- Partial numerator sequence of Ramanujan's Entry 12 continued fraction:
`entry12Num a b q k = (a - b * q ^ (2 * k + 1)) * (b - a * q ^ (2 * k + 1))`. -/
def entry12Num (a b q : R) (k : ℕ) : R :=
  (a - b * q ^ (2 * k + 1)) * (b - a * q ^ (2 * k + 1))

/-- Explicit formula for `entry12Num`. -/
@[simp, grind =]
theorem entry12Num_def (a b q : R) (k : ℕ) :
    entry12Num a b q k = (a - b * q ^ (2 * k + 1)) * (b - a * q ^ (2 * k + 1)) := by rfl

/-- Symmetry of `entry12Num` in `a` and `b`. -/
theorem entry12Num_comm (a b q : R) (k : ℕ) : entry12Num a b q k = entry12Num b a q k := by
  simp only [entry12Num_def]; ring

/-- Over any field, if every intermediate shifted continuant denominator
`cfDen (d ∘ (j + ·)) (n ∘ (j + ·)) (m - j)` for `j < m` is nonzero, then the finite convergent
`PowerSeries.cfConv d n m` equals `cfNum d n m / cfDen d n m`. -/
theorem cfConv_eq_cfNum_div_cfDen {F : Type*} [Field F] (d n : ℕ → F) (m : ℕ)
    (hden : ∀ j < m, PowerSeries.cfDen (fun r ↦ d (j + r)) (fun r ↦ n (j + r)) (m - j) ≠ 0) :
    PowerSeries.cfConv d n m = PowerSeries.cfNum d n m / PowerSeries.cfDen d n m := by
  induction m generalizing d n with
  | zero => simp
  | succ m ih =>
    let d' : ℕ → F := fun r ↦ d (r + 1); let n' : ℕ → F := fun r ↦ n (r + 1)
    have hden' : ∀ j < m,
        PowerSeries.cfDen (fun r ↦ d' (j + r)) (fun r ↦ n' (j + r)) (m - j) ≠ 0 := fun j hj ↦ by
      have h := hden (j + 1) (Nat.succ_lt_succ hj)
      rw [Nat.succ_sub_succ_eq_sub] at h
      refine Eq.mp ?_ h; congr 1; congr 1
      · funext r; dsimp only [d']; congr 1; omega
      · funext r; dsimp only [n']; congr 1; omega
    have hD1 : PowerSeries.cfDen d n (m + 1) ≠ 0 := by simpa using hden 0 (Nat.zero_lt_succ m)
    have hN' : PowerSeries.cfNum d' n' m ≠ 0 := by rwa [← PowerSeries.cfDen_succ_eq_cfNum_shift]
    rw [PowerSeries.cfConv_succ, ih d' n' hden', Ring.inverse_eq_inv', inv_div,
      PowerSeries.cfNum_succ_eq_shift, PowerSeries.cfDen_succ_eq_cfNum_shift]
    change d 0 + n 0 * (PowerSeries.cfDen d' n' m / PowerSeries.cfNum d' n' m) =
      (d 0 * PowerSeries.cfNum d' n' m + n 0 * PowerSeries.cfDen d' n' m) /
        PowerSeries.cfNum d' n' m
    field_simp [hN']

/-- Over a field, under the same intermediate nonvanishing hypothesis, the reciprocal of `cfConv`
equals `cfDen / cfNum`. -/
theorem inv_cfConv_eq_cfDen_div_cfNum {F : Type*} [Field F] (d n : ℕ → F) (m : ℕ)
    (hden : ∀ j < m, PowerSeries.cfDen (fun r ↦ d (j + r)) (fun r ↦ n (j + r)) (m - j) ≠ 0) :
    (PowerSeries.cfConv d n m)⁻¹ = PowerSeries.cfDen d n m / PowerSeries.cfNum d n m := by
  rw [cfConv_eq_cfNum_div_cfDen d n m hden, inv_div]

private lemma cfNum_pos_of_pos_nonneg {d n : ℕ → ℝ} (hd : ∀ k, 0 < d k) (hn : ∀ k, 0 ≤ n k)
    (m : ℕ) : 0 < PowerSeries.cfNum d n m := by
  induction m using Nat.twoStepInduction with
  | zero => exact hd 0
  | one => rw [PowerSeries.cfNum_one]; exact add_pos_of_pos_of_nonneg (mul_pos (hd 0) (hd 1)) (hn 0)
  | more m ih0 ih1 =>
    rw [PowerSeries.cfNum_succ_succ]
    exact add_pos_of_pos_of_nonneg (mul_pos (hd (m + 2)) ih1) (mul_nonneg (hn (m + 1)) ih0.le)

private lemma cfDen_pos_of_pos_nonneg {d n : ℕ → ℝ} (hd : ∀ k, 0 < d k) (hn : ∀ k, 0 ≤ n k)
    (m : ℕ) : 0 < PowerSeries.cfDen d n m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [PowerSeries.cfDen_succ_eq_cfNum_shift]
    exact cfNum_pos_of_pos_nonneg (fun k ↦ hd (k + 1)) (fun k ↦ hn (k + 1)) m

private def entry12V (a b q : R) : ℕ → R
  | 0 => 1
  | 1 => (1 - a * b) - (a ^ 2 + b ^ 2) * q
  | m + 2 =>
    ((1 - a * b) - (a ^ 2 + b ^ 2) * q ^ (2 * m + 3)) * entry12V a b q (m + 1) +
      a * b * (1 - q ^ (2 * m + 2)) * (1 + a * b * q ^ (2 * m + 2)) * entry12V a b q m

private def entry12W (a b q : R) (n : ℕ) : R := q ^ (n * (n - 1)) * entry12V a b q n

private lemma entry12W_zero (a b q : R) : entry12W a b q 0 = 1 := by simp [entry12W, entry12V]

private lemma entry12W_one (a b q : R) : entry12W a b q 1 = (1 - a * b) - (a ^ 2 + b ^ 2) * q := by
  simp [entry12W, entry12V]

private lemma entry12W_succ_succ (a b q : R) (m : ℕ) :
    entry12W a b q (m + 2) =
      ((1 - a * b) * q ^ (2 * m + 2) - (a ^ 2 + b ^ 2) * q ^ (4 * m + 5)) *
        entry12W a b q (m + 1) +
      a * b * q ^ (4 * m + 2) * (1 - q ^ (2 * m + 2)) * (1 + a * b * q ^ (2 * m + 2)) *
        entry12W a b q m := by
  have he1 : (m + 2) * (m + 2 - 1) = (2 * m + 2) + (m + 1) * (m + 1 - 1) := by
    rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]; ring
  have he2 : (m + 2) * (m + 2 - 1) = (4 * m + 2) + m * (m - 1) := by
    cases m with
    | zero => rfl
    | succ m => rw [show m + 1 + 2 - 1 = m + 2 by omega, Nat.add_sub_cancel]; ring
  simp only [entry12W]; conv_lhs => rw [entry12V]
  rw [mul_add]; conv_lhs => arg 1; rw [he1, pow_add q (2 * m + 2)]
  conv_lhs => arg 2; rw [he2, pow_add q (4 * m + 2)]
  rw [show 4 * m + 5 = (2 * m + 2) + (2 * m + 3) by omega, pow_add q (2 * m + 2)]; ring

private lemma entry12V_comm (a b q : R) (n : ℕ) : entry12V a b q n = entry12V b a q n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp only [entry12V]; ring
  | more m ih0 ih1 => simp only [entry12V, ih0, ih1]; ring

private lemma entry12W_comm (a b q : R) (n : ℕ) : entry12W a b q n = entry12W b a q n := by
  simp only [entry12W, entry12V_comm]

private lemma entry12V_zero_zero (q : R) (n : ℕ) : entry12V (0 : R) 0 q n = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl | one => simp [entry12V] | more m _ ih1 => simp [entry12V, ih1]

private lemma entry12W_zero_zero (q : R) (n : ℕ) : entry12W (0 : R) 0 q n = q ^ (n * (n - 1)) := by
  rw [entry12W, entry12V_zero_zero, mul_one]

private def entry12Utilde (a b q : R) : ℕ → R
  | 0 => a * (b + a * q)
  | m + 1 =>
    a * (b + a * q) * q ^ (2 * (m + 1)) * entry12V a b q (m + 1) +
      a ^ 2 * q ^ 3 * (1 - q ^ (2 * (m + 1))) * entry12Utilde a b q m

private def entry12U (a b q : R) (n : ℕ) : R := q ^ (n * (n - 1)) * entry12Utilde a b q n

private lemma entry12U_zero (a b q : R) : entry12U a b q 0 = a * (b + a * q) := by
  simp [entry12U, entry12Utilde]

private lemma entry12U_succ (a b q : R) (m : ℕ) :
    entry12U a b q (m + 1) =
      a * (b + a * q) * q ^ (2 * (m + 1)) * entry12W a b q (m + 1) +
        a ^ 2 * q ^ (2 * (m + 1) + 1) * (1 - q ^ (2 * (m + 1))) * entry12U a b q m := by
  have he : (m + 1) * (m + 1 - 1) + 3 = 2 * (m + 1) + 1 + m * (m - 1) := by
    cases m with | zero => rfl | succ m => simp only [Nat.add_sub_cancel]; ring
  simp only [entry12U, entry12W]; conv_lhs => rw [entry12Utilde]
  rw [mul_add, show q ^ ((m + 1) * (m + 1 - 1)) *
      (a ^ 2 * q ^ 3 * (1 - q ^ (2 * (m + 1))) * entry12Utilde a b q m) =
    a ^ 2 * (q ^ ((m + 1) * (m + 1 - 1)) * q ^ 3) * (1 - q ^ (2 * (m + 1))) *
      entry12Utilde a b q m by ring,
    ← pow_add, he, pow_add q (2 * (m + 1) + 1)]; ring

private lemma entry12W_invariant (a b q : R) (m : ℕ) :
    entry12W a b q (m + 2) +
        q ^ (2 * (m + 1)) * (-1 + a * b + a ^ 2 * q + b ^ 2 * q ^ (2 * (m + 1) + 1)) *
          entry12W a b q (m + 1) -
        q ^ (2 * (m + 1)) * (1 - a ^ 2 * q) * (1 - q ^ (2 * (m + 1))) * entry12U a b q m =
      0 := by
  induction m with
  | zero =>
    rw [entry12W_succ_succ, entry12W_one, entry12W_zero, entry12U_zero]
    ring
  | succ m ih =>
    have hstep :
        entry12W a b q (m + 3) +
            q ^ (2 * (m + 2)) * (-1 + a * b + a ^ 2 * q + b ^ 2 * q ^ (2 * (m + 2) + 1)) *
              entry12W a b q (m + 2) -
            q ^ (2 * (m + 2)) * (1 - a ^ 2 * q) * (1 - q ^ (2 * (m + 2))) *
              entry12U a b q (m + 1) =
          a ^ 2 * q ^ (2 * m + 5) * (1 - q ^ (2 * m + 4)) *
            (entry12W a b q (m + 2) +
              q ^ (2 * (m + 1)) * (-1 + a * b + a ^ 2 * q + b ^ 2 * q ^ (2 * (m + 1) + 1)) *
                entry12W a b q (m + 1) -
              q ^ (2 * (m + 1)) * (1 - a ^ 2 * q) * (1 - q ^ (2 * (m + 1))) *
                entry12U a b q m) := by
      rw [entry12W_succ_succ a b q (m + 1), entry12U_succ]
      simp only [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * (m + 2) = 2 * m + 4 by omega,
        show 4 * (m + 1) + 5 = 4 * m + 9 by omega, show 4 * (m + 1) + 2 = 4 * m + 6 by omega]
      simp only [pow_add, pow_mul, pow_one]
      ring
    rw [hstep, ih, mul_zero]

private lemma entry12W_shift_a (a b q : R) (m : ℕ) :
    (1 - a ^ 2 * q ^ 3) * entry12W (a * q ^ 2) b q (m + 1) =
      (1 - a ^ 2 * q ^ (2 * (m + 1) + 3)) * entry12W a b q (m + 1) +
        (1 - q ^ (2 * (m + 1))) *
          (1 + a * b * q ^ (2 * (m + 1) + 2) - a ^ 2 * q ^ (2 * (m + 1) + 3)) *
          entry12U a b q m := by
  let Z : ℕ → R := fun k ↦
    (1 - a ^ 2 * q ^ 3) * entry12W (a * q ^ 2) b q (k + 1) -
      (1 - a ^ 2 * q ^ (2 * (k + 1) + 3)) * entry12W a b q (k + 1) -
      (1 - q ^ (2 * (k + 1))) *
        (1 + a * b * q ^ (2 * (k + 1) + 2) - a ^ 2 * q ^ (2 * (k + 1) + 3)) *
        entry12U a b q k
  suffices hZ : Z m = 0 by dsimp only [Z] at hZ; linear_combination hZ
  induction m using Nat.twoStepInduction with
  | zero => dsimp only [Z]; rw [entry12W_one, entry12W_one, entry12U_zero]; ring
  | one =>
    dsimp only [Z]
    rw [entry12W_succ_succ (a * q ^ 2) b q 0, entry12W_succ_succ a b q 0, entry12U_succ,
      entry12W_one, entry12W_one, entry12W_zero, entry12W_zero, entry12U_zero]; ring
  | more m ih0 ih1 =>
    have hinv := entry12W_invariant a b q m
    let c1 : R := (1 - a * q ^ 2 * b) * q ^ (2 * m + 4) -
      ((a * q ^ 2) ^ 2 + b ^ 2) * q ^ (4 * m + 9)
    let c2 : R := a * q ^ 2 * b * q ^ (4 * m + 6) * (1 - q ^ (2 * m + 4)) *
      (1 + a * q ^ 2 * b * q ^ (2 * m + 4))
    let c3 : R := (1 - q ^ (2 * m + 4)) * a * q ^ (2 * m + 5) *
      (a + b * q + a * b ^ 2 * q ^ (2 * m + 7) - a ^ 3 * q ^ (2 * m + 9))
    have hcomb : Z (m + 2) - c1 * Z (m + 1) - c2 * Z m =
        -c3 * (entry12W a b q (m + 2) +
          q ^ (2 * (m + 1)) * (-1 + a * b + a ^ 2 * q + b ^ 2 * q ^ (2 * (m + 1) + 1)) *
            entry12W a b q (m + 1) -
          q ^ (2 * (m + 1)) * (1 - a ^ 2 * q) * (1 - q ^ (2 * (m + 1))) *
            entry12U a b q m) := by
      dsimp only [Z, c1, c2, c3]
      rw [entry12W_succ_succ (a * q ^ 2) b q (m + 1), entry12W_succ_succ a b q (m + 1),
        entry12U_succ a b q (m + 1), entry12U_succ a b q m]
      simp only [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * (m + 2) = 2 * m + 4 by omega,
        show 2 * (m + 3) = 2 * m + 6 by omega, show 4 * (m + 1) + 5 = 4 * m + 9 by omega,
        show 4 * (m + 1) + 2 = 4 * m + 6 by omega]
      simp only [pow_add, pow_mul, pow_one]; ring
    linear_combination hcomb + c1 * ih1 + c2 * ih0 - c3 * hinv

private lemma entry12W_mul_q (a b q : R) (m : ℕ) :
    entry12W (a * q) (b * q) q (m + 1) =
      q ^ (2 * (m + 1)) * entry12W a b q (m + 1) +
        q ^ (2 * m) * (1 - q ^ (2 * (m + 1))) * entry12W (a * q) (b * q) q m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [entry12W_one, entry12W_one, entry12W_zero]; ring
  | one =>
    rw [entry12W_succ_succ (a * q) (b * q) q 0, entry12W_succ_succ a b q 0, entry12W_one,
      entry12W_one, entry12W_zero, entry12W_zero]; ring
  | more m ih0 ih1 =>
    rw [entry12W_succ_succ (a * q) (b * q) q (m + 1), entry12W_succ_succ a b q (m + 1),
      entry12W_succ_succ (a * q) (b * q) q m]
    have h0 := ih0; have h1 := ih1
    rw [entry12W_succ_succ (a * q) (b * q) q m] at h1
    simp only [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * (m + 2) = 2 * m + 4 by omega,
      show 2 * (m + 3) = 2 * m + 6 by omega, show 4 * (m + 1) + 5 = 4 * m + 9 by omega,
      show 4 * (m + 1) + 2 = 4 * m + 6 by omega, pow_add, pow_mul] at h0 h1 ⊢
    linear_combination
      (q ^ 2 * ((1 - a * b) * (q ^ 2) ^ m * q ^ 4 - (a ^ 2 + b ^ 2) * (q ^ 4) ^ m * q ^ 9)) * h1 +
      (q ^ 4 * a * b * (q ^ 4) ^ m * q ^ 6 * (1 - (q ^ 2) ^ m * q ^ 4) *
        (1 + a * b * (q ^ 2) ^ m * q ^ 4)) * h0

private lemma continuant_relation_of_three_term (d n g : ℕ → R)
    (hg : ∀ k, g k = d k * g (k + 1) + n k * g (k + 2)) (k : ℕ) :
    g 0 = PowerSeries.cfNumInt d n (k : ℤ) * g (k + 1) +
        n k * PowerSeries.cfNumInt d n ((k : ℤ) - 1) * g (k + 2) ∧
      g 1 = PowerSeries.cfDenInt d n (k : ℤ) * g (k + 1) +
        n k * PowerSeries.cfDenInt d n ((k : ℤ) - 1) * g (k + 2) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, PowerSeries.cfNumInt_zero, PowerSeries.cfNumInt_neg_one,
      PowerSeries.cfDenInt_zero, PowerSeries.cfDenInt_neg_one, mul_one, mul_zero, zero_mul,
      add_zero]
    exact ⟨hg 0, by simp⟩
  | succ k ih =>
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [PowerSeries.cfNumInt_succ, PowerSeries.cfDenInt_succ, hsub]
    rcases ih with ⟨ihN, ihD⟩
    rw [hg (k + 1)] at ihN ihD
    exact ⟨by linear_combination ihN, by linear_combination ihD⟩

end Entry12Algebra

/-! ### Part 2: Analytic Functional Equation, Terminating Case, and Convergent Limit -/

section Entry12Analytic

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_pos {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private noncomputable def entry12T (a b q : 𝕜) (n : ℕ) : 𝕜 :=
  entry12W a b q n /
    (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer (-a * b * q ^ 2) (q ^ 2) n)

private noncomputable def entry12P (x a b q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, entry12T a b q n * x ^ n

private noncomputable def entry12G (a b q : 𝕜) : ℕ → 𝕜
  | 0 => entry12P 1 a b q - (1 - a * b) * entry12P (q ^ 2) a b q
  | k + 1 => entry12P (q ^ (2 * (k + 1))) a b q

omit [CompleteSpace 𝕜] in
private lemma norm_entry12V_le {a b q : 𝕜} (hq : ‖q‖ ≤ 1) (n : ℕ) :
    ‖entry12V a b q n‖ ≤
      (1 + ‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ + 2 * ‖a * b‖ * (1 + ‖a * b‖)) ^ n := by
  let M : ℝ := 1 + ‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ + 2 * ‖a * b‖ * (1 + ‖a * b‖)
  have hterm : 0 ≤ 2 * ‖a * b‖ * (1 + ‖a * b‖) := by positivity
  have hM1 : 1 ≤ M := by
    dsimp only [M]; linarith [norm_nonneg (1 - a * b), norm_nonneg (a ^ 2 + b ^ 2)]
  change ‖entry12V a b q n‖ ≤ M ^ n
  induction n using Nat.twoStepInduction with
  | zero => simp [entry12V]
  | one =>
    simp only [entry12V, pow_one]
    have h1 : ‖(1 - a * b) - (a ^ 2 + b ^ 2) * q‖ ≤ ‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ :=
      (norm_sub_le _ _).trans <| by
        rw [norm_mul]; linarith [mul_le_of_le_one_right (norm_nonneg (a ^ 2 + b ^ 2)) hq]
    dsimp only [M] at hM1 ⊢; linarith
  | more m ih0 ih1 =>
    simp only [entry12V]
    have hqpow : ∀ j : ℕ, ‖q ^ j‖ ≤ 1 := fun j ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq
    have hc1 : ‖(1 - a * b) - (a ^ 2 + b ^ 2) * q ^ (2 * m + 3)‖ ≤
        ‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ :=
      (norm_sub_le _ _).trans <| by
        rw [norm_mul]
        linarith [mul_le_of_le_one_right (norm_nonneg (a ^ 2 + b ^ 2)) (hqpow (2 * m + 3))]
    have hc2 : ‖a * b * (1 - q ^ (2 * m + 2)) * (1 + a * b * q ^ (2 * m + 2))‖ ≤
        2 * ‖a * b‖ * (1 + ‖a * b‖) := by
      have h1 : ‖1 - q ^ (2 * m + 2)‖ ≤ 2 :=
        (norm_sub_le (1 : 𝕜) _).trans (by rw [norm_one]; linarith [hqpow (2 * m + 2)])
      have h2 : ‖1 + a * b * q ^ (2 * m + 2)‖ ≤ 1 + ‖a * b‖ :=
        (norm_add_le (1 : 𝕜) _).trans <| by
          rw [norm_one, norm_mul]
          linarith [mul_le_of_le_one_right (norm_nonneg (a * b)) (hqpow (2 * m + 2))]
      rw [norm_mul, norm_mul]
      calc ‖a * b‖ * ‖1 - q ^ (2 * m + 2)‖ * ‖1 + a * b * q ^ (2 * m + 2)‖
          ≤ ‖a * b‖ * 2 * (1 + ‖a * b‖) := by gcongr
        _ = 2 * ‖a * b‖ * (1 + ‖a * b‖) := by ring
    have hm_le : M ^ m ≤ M ^ (m + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hM1
    have hsum_le : ‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ + 2 * ‖a * b‖ * (1 + ‖a * b‖) ≤ M := by
      dsimp only [M]; linarith
    calc ‖((1 - a * b) - (a ^ 2 + b ^ 2) * q ^ (2 * m + 3)) * entry12V a b q (m + 1) +
            a * b * (1 - q ^ (2 * m + 2)) * (1 + a * b * q ^ (2 * m + 2)) * entry12V a b q m‖
        ≤ (‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖) * M ^ (m + 1) +
            (2 * ‖a * b‖ * (1 + ‖a * b‖)) * M ^ (m + 1) :=
          (norm_add_le _ _).trans <| by
            rw [norm_mul, norm_mul]
            exact add_le_add (mul_le_mul hc1 ih1 (norm_nonneg _) (by positivity))
              (mul_le_mul hc2 (ih0.trans hm_le) (norm_nonneg _) (by positivity))
      _ = (‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ + 2 * ‖a * b‖ * (1 + ‖a * b‖)) * M ^ (m + 1) := by ring
      _ ≤ M * M ^ (m + 1) := by gcongr
      _ = M ^ (m + 2) := by ring

omit [CompleteSpace 𝕜] in
private lemma norm_entry12Utilde_le {a b q : 𝕜} (hq : ‖q‖ ≤ 1) (n : ℕ) :
    ‖entry12Utilde a b q n‖ ≤
      (1 + ‖a * (b + a * q)‖ + 2 * ‖a‖ ^ 2 + ‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ +
        2 * ‖a * b‖ * (1 + ‖a * b‖)) ^ (n + 1) := by
  let B : ℝ := 1 + ‖a * (b + a * q)‖ + 2 * ‖a‖ ^ 2 + ‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ +
    2 * ‖a * b‖ * (1 + ‖a * b‖)
  have hterm : 0 ≤ 2 * ‖a * b‖ * (1 + ‖a * b‖) := by positivity
  have hMB : 1 + ‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ + 2 * ‖a * b‖ * (1 + ‖a * b‖) ≤ B := by
    dsimp only [B]; linarith [norm_nonneg (a * (b + a * q)), sq_nonneg ‖a‖]
  change ‖entry12Utilde a b q n‖ ≤ B ^ (n + 1)
  induction n with
  | zero =>
    simp only [entry12Utilde, zero_add, pow_one]; dsimp only [B]
    linarith [sq_nonneg ‖a‖, norm_nonneg (1 - a * b), norm_nonneg (a ^ 2 + b ^ 2)]
  | succ m ih =>
    simp only [entry12Utilde]
    have hV : ‖entry12V a b q (m + 1)‖ ≤ B ^ (m + 1) :=
      (norm_entry12V_le hq (m + 1)).trans (pow_le_pow_left₀ (by positivity) hMB _)
    have hq1 : ‖q ^ (2 * (m + 1))‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq
    have hq3 : ‖q ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq
    have h1q : ‖1 - q ^ (2 * (m + 1))‖ ≤ 2 :=
      (norm_sub_le (1 : 𝕜) _).trans (by rw [norm_one]; linarith)
    have hAB : ‖a * (b + a * q)‖ + 2 * ‖a‖ ^ 2 ≤ B := by
      dsimp only [B]; linarith [norm_nonneg (1 - a * b), norm_nonneg (a ^ 2 + b ^ 2)]
    calc ‖a * (b + a * q) * q ^ (2 * (m + 1)) * entry12V a b q (m + 1) +
            a ^ 2 * q ^ 3 * (1 - q ^ (2 * (m + 1))) * entry12Utilde a b q m‖
        ≤ ‖a * (b + a * q)‖ * ‖q ^ (2 * (m + 1))‖ * ‖entry12V a b q (m + 1)‖ +
            ‖a‖ ^ 2 * ‖q ^ 3‖ * ‖1 - q ^ (2 * (m + 1))‖ * ‖entry12Utilde a b q m‖ :=
          (norm_add_le _ _).trans <| by simp only [norm_mul, norm_pow]; rfl
      _ ≤ ‖a * (b + a * q)‖ * 1 * B ^ (m + 1) + ‖a‖ ^ 2 * 1 * 2 * B ^ (m + 1) := by gcongr
      _ = (‖a * (b + a * q)‖ + 2 * ‖a‖ ^ 2) * B ^ (m + 1) := by ring
      _ ≤ B * B ^ (m + 1) := by gcongr
      _ = B ^ (m + 2) := by ring

private lemma exists_bound_inv_qPochhammer' {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ‖(TauCeti.qPochhammer a q n)⁻¹‖ ≤ C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((TauCeti.tendsto_qPochhammer hq a).inv₀ ha).eventually
      (Metric.ball_mem_nhds (TauCeti.qPochhammerInf a q)⁻¹ one_pos))
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun n ↦ ‖(TauCeti.qPochhammer a q n)⁻¹‖
  refine ⟨max M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1) + 1, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · linarith [Finset.le_sup' (f := fun j ↦ ‖(TauCeti.qPochhammer a q j)⁻¹‖)
      (Finset.mem_range.mpr hn), le_max_left M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1)]
  · have hball := hN n (by omega); rw [dist_eq_norm] at hball
    linarith [norm_le_norm_sub_add (TauCeti.qPochhammer a q n)⁻¹ (TauCeti.qPochhammerInf a q)⁻¹,
      le_max_right M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1)]

private lemma qPochhammer_ne_zero_of_inf {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (n : ℕ) : TauCeti.qPochhammer a q n ≠ 0 := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n] at ha; exact left_ne_zero_of_mul ha

private lemma qPochhammer_factor_ne_zero {a q : 𝕜} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (n : ℕ) : 1 - a * q ^ n ≠ 0 := by
  have h := qPochhammer_ne_zero_of_inf hq ha (n + 1)
  rw [TauCeti.qPochhammer_succ] at h; exact right_ne_zero_of_mul h

private lemma summable_pow_mul_pred_mul_pow {r R_val : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hR : 0 ≤ R_val) : Summable fun n : ℕ ↦ r ^ (n * (n - 1)) * R_val ^ n := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    (div_pos (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < R_val + 1)) hr
  have hK_le : r ^ K * R_val ≤ 1 / 2 := by
    have h1 : r ^ K * (R_val + 1) < 1 / 2 := (lt_div_iff₀ (by positivity)).mp hK
    nlinarith [pow_nonneg hr0 K]
  rw [← summable_nat_add_iff (K + 1)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (summable_geometric_two.comp_injective (add_left_injective (K + 1)))
  set n := m + (K + 1)
  have hnK : n * K ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  calc r ^ (n * (n - 1)) * R_val ^ n
      ≤ r ^ (n * K) * R_val ^ n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr.le hnK) (pow_nonneg hR n)
    _ = (r ^ K * R_val) ^ n := by rw [mul_comm n K, pow_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hK_le n

private lemma summable_norm_entry12T_mul_pow (x : 𝕜) {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0) :
    Summable fun n : ℕ ↦ ‖entry12T a b q n * x ^ n‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  obtain ⟨C1, _, hC1⟩ := exists_bound_inv_qPochhammer' hq2
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
  obtain ⟨C2, _, hC2⟩ := exists_bound_inv_qPochhammer' hq2 hden
  let M : ℝ := 1 + ‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ + 2 * ‖a * b‖ * (1 + ‖a * b‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_pow_mul_pred_mul_pow (norm_nonneg q) hq
      (mul_nonneg (by positivity : 0 ≤ M) (norm_nonneg x))).mul_left (C1 * C2))
  dsimp only [entry12T, entry12W]
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have hV := norm_entry12V_le (a := a) (b := b) hq.le n
  have h1 := hC1 n; have h2 := hC2 n
  calc ‖q‖ ^ (n * (n - 1)) * ‖entry12V a b q n‖ *
        (‖(TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹‖ *
          ‖(TauCeti.qPochhammer (-a * b * q ^ 2) (q ^ 2) n)⁻¹‖) * ‖x‖ ^ n
      ≤ ‖q‖ ^ (n * (n - 1)) * M ^ n * (C1 * C2) * ‖x‖ ^ n := by gcongr
    _ = C1 * C2 * (‖q‖ ^ (n * (n - 1)) * (M * ‖x‖) ^ n) := by rw [mul_pow]; ring

omit [CompleteSpace 𝕜] in
private lemma tsum_eq_zero_one_add {f : ℕ → 𝕜} (hf : Summable f) :
    (∑' n : ℕ, f n) = f 0 + f 1 + ∑' m : ℕ, f (m + 2) := by
  rw [hf.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hf).tsum_eq_zero_add, add_assoc]

private lemma entry12P_func_eq (x : 𝕜) {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0) :
    entry12P x a b q =
      (1 - a * b) * (1 + x) * entry12P (q ^ 2 * x) a b q +
        (a - b * q * x) * (b - a * q * x) * entry12P (q ^ 4 * x) a b q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hq2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hs0 := (summable_norm_entry12T_mul_pow x hq hden).of_norm
  have hs2 := (summable_norm_entry12T_mul_pow (q ^ 2 * x) hq hden).of_norm
  have hs4 := (summable_norm_entry12T_mul_pow (q ^ 4 * x) hq hden).of_norm
  dsimp only [entry12P]
  rw [tsum_eq_zero_one_add hs0, tsum_eq_zero_one_add hs2, tsum_eq_zero_one_add hs4]
  have hlin :
      (1 - a * b) * (1 + x) *
          (entry12T a b q 0 * (q ^ 2 * x) ^ 0 + entry12T a b q 1 * (q ^ 2 * x) ^ 1 +
            ∑' m : ℕ, entry12T a b q (m + 2) * (q ^ 2 * x) ^ (m + 2)) +
        (a - b * q * x) * (b - a * q * x) *
          (entry12T a b q 0 * (q ^ 4 * x) ^ 0 + entry12T a b q 1 * (q ^ 4 * x) ^ 1 +
            ∑' m : ℕ, entry12T a b q (m + 2) * (q ^ 4 * x) ^ (m + 2)) =
      ((1 - a * b) * entry12T a b q 0 + a * b * entry12T a b q 0) +
        ((1 - a * b) * entry12T a b q 1 * q ^ 2 * x + (1 - a * b) * entry12T a b q 0 * x +
          a * b * entry12T a b q 1 * q ^ 4 * x - (a ^ 2 + b ^ 2) * q * entry12T a b q 0 * x) +
        ((1 - a * b) * (∑' m : ℕ, entry12T a b q (m + 2) * (q ^ 2 * x) ^ (m + 2)) +
          (1 - a * b) * x * (∑' m : ℕ, entry12T a b q (m + 1) * (q ^ 2 * x) ^ (m + 1)) +
          a * b * (∑' m : ℕ, entry12T a b q (m + 2) * (q ^ 4 * x) ^ (m + 2)) -
          (a ^ 2 + b ^ 2) * q * x * (∑' m : ℕ, entry12T a b q (m + 1) * (q ^ 4 * x) ^ (m + 1)) +
          a * b * q ^ 2 * x ^ 2 * (∑' m : ℕ, entry12T a b q m * (q ^ 4 * x) ^ m)) := by
    rw [((summable_nat_add_iff 1).mpr hs2).tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hs4).tsum_eq_zero_add, tsum_eq_zero_one_add hs4]; ring
  rw [hlin]
  congr 1
  · have hq1_ne : 1 - q ^ 2 ≠ 0 := by simpa using qPochhammer_ne_zero_of_inf hq2 hq2_inf 1
    have hab1_ne : 1 - -a * b * q ^ 2 ≠ 0 := by simpa using qPochhammer_ne_zero_of_inf hq2 hden 1
    dsimp only [entry12T]
    simp only [entry12W_zero, entry12W_one, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one]
    set Dq := 1 - q ^ 2; set Da := 1 - -a * b * q ^ 2
    field_simp [hq1_ne, hab1_ne]; dsimp only [Dq, Da]; ring
  · have ha1 := ((summable_nat_add_iff 2).mpr hs2).mul_left (1 - a * b)
    have ha2 := ((summable_nat_add_iff 1).mpr hs2).mul_left ((1 - a * b) * x)
    have ha3 := ((summable_nat_add_iff 2).mpr hs4).mul_left (a * b)
    have ha4 := ((summable_nat_add_iff 1).mpr hs4).mul_left ((a ^ 2 + b ^ 2) * q * x)
    have ha5 := hs4.mul_left (a * b * q ^ 2 * x ^ 2)
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ha1.tsum_add ha2, ← (ha1.add ha2).tsum_add ha3,
      ← ((ha1.add ha2).add ha3).tsum_sub ha4, ← (((ha1.add ha2).add ha3).sub ha4).tsum_add ha5]
    refine tsum_congr fun m ↦ ?_
    have hqm := qPochhammer_ne_zero_of_inf hq2 hq2_inf m
    have habm := qPochhammer_ne_zero_of_inf hq2 hden m
    have h1q_m := qPochhammer_factor_ne_zero hq2 hq2_inf m
    have h1ab_m := qPochhammer_factor_ne_zero hq2 hden m
    have h1q_m1 := qPochhammer_factor_ne_zero hq2 hq2_inf (m + 1)
    have h1ab_m1 := qPochhammer_factor_ne_zero hq2 hden (m + 1)
    dsimp only [entry12T]
    rw [entry12W_succ_succ a b q m, TauCeti.qPochhammer_succ (q ^ 2) (q ^ 2) (m + 1),
      TauCeti.qPochhammer_succ (-a * b * q ^ 2) (q ^ 2) (m + 1),
      TauCeti.qPochhammer_succ (q ^ 2) (q ^ 2) m,
      TauCeti.qPochhammer_succ (-a * b * q ^ 2) (q ^ 2) m]
    set Pq := TauCeti.qPochhammer (q ^ 2) (q ^ 2) m
    set Pab := TauCeti.qPochhammer (-a * b * q ^ 2) (q ^ 2) m
    set Dq0 := 1 - q ^ 2 * (q ^ 2) ^ m; set Dq1 := 1 - q ^ 2 * (q ^ 2) ^ (m + 1)
    set Da0 := 1 - -a * b * q ^ 2 * (q ^ 2) ^ m
    set Da1 := 1 - -a * b * q ^ 2 * (q ^ 2) ^ (m + 1)
    field_simp [hqm, habm, h1q_m, h1ab_m, h1q_m1, h1ab_m1]; dsimp only [Dq0, Dq1, Da0, Da1]
    simp only [mul_pow, ← pow_mul, show 2 * (m + 2) = 2 * m + 4 by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega, show 4 * (m + 2) = 4 * m + 8 by omega,
      show 4 * (m + 1) = 4 * m + 4 by omega]
    simp only [pow_add, pow_mul, pow_one]; ring

private lemma entry12G_three_term {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0) (k : ℕ) :
    entry12G a b q k =
      entry12Den a b q k * entry12G a b q (k + 1) +
        entry12Num a b q k * entry12G a b q (k + 2) := by
  cases k with
  | zero =>
    simp only [entry12G, entry12Den_zero, entry12Num_def, Nat.mul_zero, zero_add, pow_one]
    have hfe := entry12P_func_eq 1 hq hden
    simp only [mul_one] at hfe; linear_combination hfe
  | succ k =>
    simp only [entry12G, entry12Den_succ, entry12Num_def]
    have hfe := entry12P_func_eq (q ^ (2 * (k + 1))) hq hden
    rw [show q ^ 2 * q ^ (2 * (k + 1)) = q ^ (2 * (k + 2)) by rw [← pow_add]; congr 1; omega,
      show q ^ 4 * q ^ (2 * (k + 1)) = q ^ (2 * (k + 3)) by rw [← pow_add]; congr 1; omega,
      show b * q * q ^ (2 * (k + 1)) = b * q ^ (2 * (k + 1) + 1) by rw [mul_assoc, ← pow_succ'],
      show a * q * q ^ (2 * (k + 1)) = a * q ^ (2 * (k + 1) + 1) by rw [mul_assoc, ← pow_succ']]
      at hfe
    linear_combination hfe

private lemma qPochhammerInf_shift_q4 {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0) :
    TauCeti.qPochhammerInf (-a * b * q ^ 4) (q ^ 2) ≠ 0 := by
  have hs := TauCeti.qPochhammerInf_eq_mul_shift (norm_pow_lt_one_pos hq two_pos) (-a * b * q ^ 2)
  rw [show -a * b * q ^ 2 * q ^ 2 = -a * b * q ^ 4 by ring] at hs
  exact right_ne_zero_of_mul (hs ▸ hden)

omit [CompleteSpace 𝕜] in
private lemma qPochhammer_neg_ab_q2_succ (a b q : 𝕜) (m : ℕ) :
    TauCeti.qPochhammer (-a * b * q ^ 2) (q ^ 2) (m + 1) =
      (1 + a * b * q ^ 2) * TauCeti.qPochhammer (-a * b * q ^ 4) (q ^ 2) m := by
  have h := TauCeti.qPochhammer_succ_left (-a * b * q ^ 2) (q ^ 2) m
  rwa [show 1 - -a * b * q ^ 2 = 1 + a * b * q ^ 2 by ring,
    show -a * b * q ^ 2 * q ^ 2 = -a * b * q ^ 4 by ring] at h

private lemma entry12P_shift_partial_sum {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0) (M : ℕ) :
    (∑ n ∈ Finset.range (M + 1),
        ((1 + a * b * q ^ 2) * entry12T a b q n -
          (1 - a ^ 2 * q ^ 3) * entry12T (a * q ^ 2) b q n) * q ^ (2 * n)) =
      q ^ (2 * M + 2) * entry12U a b q M /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
          TauCeti.qPochhammer (-a * b * q ^ 4) (q ^ 2) M) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hq2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hshift_inf := qPochhammerInf_shift_q4 hq hden
  induction M with
  | zero =>
    rw [zero_add, Finset.sum_range_one]
    simp only [entry12T, entry12W_zero, TauCeti.qPochhammer_zero, mul_one, div_one, Nat.mul_zero,
      pow_zero, zero_add, entry12U_zero]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hqm := qPochhammer_ne_zero_of_inf hq2 hq2_inf m
    have h1q := qPochhammer_factor_ne_zero hq2 hq2_inf m
    have hab4m := qPochhammer_ne_zero_of_inf hq2 hshift_inf m
    have h1ab4 := qPochhammer_factor_ne_zero hq2 hshift_inf m
    have hab_rel := qPochhammer_neg_ab_q2_succ a b q m
    have h1ab2 : 1 + a * b * q ^ 2 ≠ 0 :=
      left_ne_zero_of_mul (hab_rel ▸ qPochhammer_ne_zero_of_inf hq2 hden (m + 1))
    dsimp only [entry12T]
    rw [show -(a * q ^ 2) * b * q ^ 2 = -a * b * q ^ 4 by ring, hab_rel,
      TauCeti.qPochhammer_succ (q ^ 2) (q ^ 2) m,
      TauCeti.qPochhammer_succ (-a * b * q ^ 4) (q ^ 2) m, entry12U_succ]
    have hW := entry12W_shift_a a b q m
    set W0 := entry12W a b q (m + 1); set W1 := entry12W (a * q ^ 2) b q (m + 1)
    set U0 := entry12U a b q m; set Pq := TauCeti.qPochhammer (q ^ 2) (q ^ 2) m
    set Pab := TauCeti.qPochhammer (-a * b * q ^ 4) (q ^ 2) m
    set D1q := 1 - q ^ 2 * (q ^ 2) ^ m; set D1ab4 := 1 - -a * b * q ^ 4 * (q ^ 2) ^ m
    field_simp [hqm, hab4m, h1q, h1ab4, h1ab2]; dsimp only [D1q, D1ab4]
    simp only [← pow_mul, show 2 * (m + 1) = 2 * m + 2 by omega]
    simp only [pow_add, pow_mul, pow_one]; linear_combination -q ^ (2 * m + 2) * hW

private lemma entry12P_shift_a {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0) :
    (1 + a * b * q ^ 2) * entry12P (q ^ 2) a b q =
      (1 - a ^ 2 * q ^ 3) * entry12P (q ^ 2) (a * q ^ 2) b q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hshift_inf' := qPochhammerInf_shift_q4 hq hden
  have hshift_inf : TauCeti.qPochhammerInf (-(a * q ^ 2) * b * q ^ 2) (q ^ 2) ≠ 0 := by
    rwa [show -(a * q ^ 2) * b * q ^ 2 = -a * b * q ^ 4 by ring]
  have hs1 := (summable_norm_entry12T_mul_pow (q ^ 2) hq hden).of_norm.hasSum.mul_left
    (1 + a * b * q ^ 2)
  have hs2 := (summable_norm_entry12T_mul_pow (q ^ 2) hq hshift_inf).of_norm.hasSum.mul_left
    (1 - a ^ 2 * q ^ 3)
  have hdiff_hasSum : HasSum
      (fun n : ℕ ↦ ((1 + a * b * q ^ 2) * entry12T a b q n -
        (1 - a ^ 2 * q ^ 3) * entry12T (a * q ^ 2) b q n) * q ^ (2 * n))
      ((1 + a * b * q ^ 2) * entry12P (q ^ 2) a b q -
        (1 - a ^ 2 * q ^ 3) * entry12P (q ^ 2) (a * q ^ 2) b q) :=
    (hs1.sub hs2).congr_fun fun n ↦ by rw [← pow_mul]; ring
  have hrem_sum : Summable fun M : ℕ ↦
      ‖q ^ (2 * M + 2) * entry12U a b q M /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
          TauCeti.qPochhammer (-a * b * q ^ 4) (q ^ 2) M)‖ := by
    obtain ⟨C1, _, hC1⟩ := exists_bound_inv_qPochhammer' hq2
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
    obtain ⟨C2, _, hC2⟩ := exists_bound_inv_qPochhammer' hq2 hshift_inf'
    let B : ℝ := 1 + ‖a * (b + a * q)‖ + 2 * ‖a‖ ^ 2 + ‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ +
      2 * ‖a * b‖ * (1 + ‖a * b‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
      ((summable_pow_mul_pred_mul_pow (norm_nonneg q) hq (by positivity : 0 ≤ B)).mul_left
        (C1 * C2 * B))
    dsimp only [entry12U]
    rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have hq2M : ‖q ^ (2 * M + 2)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have hU := norm_entry12Utilde_le (a := a) (b := b) hq.le M
    have h1 := hC1 M; have h2 := hC2 M
    calc ‖q‖ ^ (2 * M + 2) * (‖q‖ ^ (M * (M - 1)) * ‖entry12Utilde a b q M‖) *
          (‖(TauCeti.qPochhammer (q ^ 2) (q ^ 2) M)⁻¹‖ *
            ‖(TauCeti.qPochhammer (-a * b * q ^ 4) (q ^ 2) M)⁻¹‖)
        ≤ 1 * (‖q‖ ^ (M * (M - 1)) * B ^ (M + 1)) * (C1 * C2) := by rw [← norm_pow]; gcongr
      _ = C1 * C2 * B * (‖q‖ ^ (M * (M - 1)) * B ^ M) := by rw [pow_succ]; ring
  have hlim0 : Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1),
        ((1 + a * b * q ^ 2) * entry12T a b q n -
          (1 - a ^ 2 * q ^ 3) * entry12T (a * q ^ 2) b q n) * q ^ (2 * n))
      Filter.atTop (nhds 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mpr hrem_sum.tendsto_atTop_zero).congr fun M ↦
      (entry12P_shift_partial_sum hq hden M).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (hdiff_hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)) hlim0)

private lemma entry12P_sq_zero_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    entry12P (q ^ 2) 0 0 q = TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  rw [← QCalculus.tsum_euler_qPochhammerInf hq2 (-q ^ 2)]
  dsimp only [entry12P, entry12T]
  refine tsum_congr fun n ↦ ?_
  have h2c : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rw [entry12W_zero_zero, show -(0 : 𝕜) * 0 * q ^ 2 = 0 by ring, TauCeti.qPochhammer_zero_left,
    mul_one, ← pow_mul q 2 (n.choose 2), h2c, show (-q ^ 2) ^ n = (-1 : 𝕜) ^ n * (q ^ 2) ^ n by
      rw [← neg_one_mul (q ^ 2), mul_pow]]
  have h1 : (-1 : 𝕜) ^ n * ((-1 : 𝕜) ^ n * (q ^ 2) ^ n) = (q ^ 2) ^ n := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [mul_assoc ((-1 : 𝕜) ^ n), mul_comm (q ^ (n * (n - 1))), ← mul_assoc ((-1 : 𝕜) ^ n), h1,
    mul_comm ((q ^ 2) ^ n), div_mul_eq_mul_div]

private lemma entry12P_sq_iter_a {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0) (K : ℕ) :
    TauCeti.qPochhammer (-a * b * q ^ 2) (q ^ 2) K * entry12P (q ^ 2) a b q =
      TauCeti.qPochhammer (a ^ 2 * q ^ 3) (q ^ 4) K *
        entry12P (q ^ 2) (a * q ^ (2 * K)) b q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  induction K with
  | zero => simp
  | succ K ih =>
    have hdenK : TauCeti.qPochhammerInf (-(a * q ^ (2 * K)) * b * q ^ 2) (q ^ 2) ≠ 0 := by
      have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-a * b * q ^ 2) K
      rw [show -a * b * q ^ 2 * (q ^ 2) ^ K = -(a * q ^ (2 * K)) * b * q ^ 2 by
        rw [← pow_mul]; ring] at hfac
      exact right_ne_zero_of_mul (hfac ▸ hden)
    have hstep := entry12P_shift_a hq hdenK
    rw [TauCeti.qPochhammer_succ (-a * b * q ^ 2) (q ^ 2) K,
      TauCeti.qPochhammer_succ (a ^ 2 * q ^ 3) (q ^ 4) K]
    have h1 : (1 - -a * b * q ^ 2 * (q ^ 2) ^ K) =
        1 + a * q ^ (2 * K) * b * q ^ 2 := by rw [← pow_mul]; ring
    have h2 : (1 - a ^ 2 * q ^ 3 * (q ^ 4) ^ K) =
        1 - (a * q ^ (2 * K)) ^ 2 * q ^ 3 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * K * 2 = 4 * K by omega]; ring
    have h3 : a * q ^ (2 * K) * q ^ 2 = a * q ^ (2 * (K + 1)) := by
      rw [mul_assoc, ← pow_add, show 2 * K + 2 = 2 * (K + 1) by omega]
    rw [h1, h2, ← h3, mul_right_comm, ih, mul_assoc,
      mul_comm (entry12P (q ^ 2) (a * q ^ (2 * K)) b q), hstep, ← mul_assoc]

omit [CompleteSpace 𝕜] in
private lemma continuous_entry12V_left (b q : 𝕜) (n : ℕ) :
    Continuous fun x : 𝕜 ↦ entry12V x b q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [entry12V]; exact continuous_const
  | one => simp only [entry12V]; fun_prop
  | more m ih0 ih1 => simp only [entry12V]; fun_prop

omit [CompleteSpace 𝕜] in
private lemma norm_qPochhammer_ge_half_pow {w q : 𝕜} (hw : ‖w‖ ≤ 1 / 2) (hq : ‖q‖ ≤ 1) (n : ℕ) :
    (1 / 2 : ℝ) ^ n ≤ ‖TauCeti.qPochhammer w q n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, TauCeti.qPochhammer_succ, norm_mul]
    have hj : ‖w * q ^ n‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ (norm_nonneg q) hq)).trans hw
    have htri := norm_le_norm_sub_add (1 : 𝕜) (w * q ^ n)
    rw [norm_one] at htri
    exact mul_le_mul ih (by linarith) (by positivity) (norm_nonneg _)

private lemma tendsto_entry12P_shift_a {a b q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun K : ℕ ↦ entry12P (q ^ 2) (a * q ^ (2 * K)) b q)
      Filter.atTop (nhds (entry12P (q ^ 2) 0 b q)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one
    (div_pos (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < ‖a * b * q ^ 2‖ + 1)) hq2
  have hnorm_K0 : ∀ K ≥ K0, ‖-(a * q ^ (2 * K)) * b * q ^ 2‖ ≤ 1 / 2 := fun K hK ↦ by
    have hlt : ‖q ^ 2‖ ^ K0 * (‖a * b * q ^ 2‖ + 1) < 1 / 2 := (lt_div_iff₀ (by positivity)).mp hK0
    have hle : ‖q ^ 2‖ ^ K ≤ ‖q ^ 2‖ ^ K0 := pow_le_pow_of_le_one (norm_nonneg _) hq2.le hK
    calc ‖-(a * q ^ (2 * K)) * b * q ^ 2‖ = ‖q ^ 2‖ ^ K * ‖a * b * q ^ 2‖ := by
          rw [show -(a * q ^ (2 * K)) * b * q ^ 2 = -((q ^ 2) ^ K * (a * b * q ^ 2)) by
            rw [← pow_mul]; ring, norm_neg, norm_mul, norm_pow]
      _ ≤ ‖q ^ 2‖ ^ K0 * ‖a * b * q ^ 2‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ ≤ 1 / 2 := by nlinarith [pow_nonneg (norm_nonneg (q ^ 2)) K0]
  obtain ⟨C1, _, hC1⟩ := exists_bound_inv_qPochhammer' hq2
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
  let M_dom : ℝ := 1 + (1 + ‖a * b‖) + (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * ‖a * b‖ * (1 + ‖a * b‖)
  refine tendsto_tsum_of_dominated_convergence
    ((summable_pow_mul_pred_mul_pow (norm_nonneg q) hq
      (by positivity : 0 ≤ 2 * M_dom * ‖q ^ 2‖)).mul_left C1)
    (fun n ↦ ?_) (Filter.eventually_atTop.mpr ⟨K0, fun K hK n ↦ ?_⟩)
  · have haK : Filter.Tendsto (fun K : ℕ ↦ a * q ^ (2 * K)) Filter.atTop (nhds 0) := by
      simpa only [mul_zero, pow_mul] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2)
    have hWK : Filter.Tendsto (fun K : ℕ ↦ entry12W (a * q ^ (2 * K)) b q n)
        Filter.atTop (nhds (entry12W 0 b q n)) :=
      tendsto_const_nhds.mul (((continuous_entry12V_left b q n).tendsto 0).comp haK)
    have hdenK : Filter.Tendsto
        (fun K : ℕ ↦ TauCeti.qPochhammer (-(a * q ^ (2 * K)) * b * q ^ 2) (q ^ 2) n)
        Filter.atTop (nhds 1) := by
      have hcont : Continuous fun x : 𝕜 ↦ TauCeti.qPochhammer (-x * b * q ^ 2) (q ^ 2) n := by
        simp only [TauCeti.qPochhammer_def]; fun_prop
      simpa [Function.comp_def] using (hcont.tendsto 0).comp haK
    dsimp only [entry12T]
    have h0_den : TauCeti.qPochhammer (-(0 : 𝕜) * b * q ^ 2) (q ^ 2) n = 1 := by simp
    have hq_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * 1 ≠ 0 := by
      rw [mul_one]
      exact qPochhammer_ne_zero_of_inf hq2
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2) n
    rw [h0_den]
    exact (hWK.div (tendsto_const_nhds.mul hdenK) hq_ne).mul tendsto_const_nhds
  · dsimp only [entry12T, entry12W]
    rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have hq2K : ‖q ^ (2 * K)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have hM_le : 1 + ‖1 - a * q ^ (2 * K) * b‖ + ‖(a * q ^ (2 * K)) ^ 2 + b ^ 2‖ +
        2 * ‖a * q ^ (2 * K) * b‖ * (1 + ‖a * q ^ (2 * K) * b‖) ≤ M_dom := by
      have habK : ‖a * q ^ (2 * K) * b‖ ≤ ‖a * b‖ := by
        rw [show a * q ^ (2 * K) * b = (a * b) * q ^ (2 * K) by ring, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hq2K
      have h1ab : ‖1 - a * q ^ (2 * K) * b‖ ≤ 1 + ‖a * b‖ :=
        (norm_sub_le (1 : 𝕜) _).trans (by rw [norm_one]; linarith)
      have ha2b2 : ‖(a * q ^ (2 * K)) ^ 2 + b ^ 2‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_; rw [norm_pow, norm_pow, norm_mul]
        have : ‖a‖ * ‖q ^ (2 * K)‖ ≤ ‖a‖ := mul_le_of_le_one_right (norm_nonneg a) hq2K
        gcongr
      have hprod : 2 * ‖a * q ^ (2 * K) * b‖ * (1 + ‖a * q ^ (2 * K) * b‖) ≤
          2 * ‖a * b‖ * (1 + ‖a * b‖) := by gcongr
      dsimp only [M_dom]; linarith
    have hV : ‖entry12V (a * q ^ (2 * K)) b q n‖ ≤ M_dom ^ n :=
      (norm_entry12V_le hq.le n).trans (pow_le_pow_left₀ (by positivity) hM_le n)
    have hinv_den :
        ‖(TauCeti.qPochhammer (-(a * q ^ (2 * K)) * b * q ^ 2) (q ^ 2) n)⁻¹‖ ≤ 2 ^ n := by
      rw [norm_inv]
      have hge := norm_qPochhammer_ge_half_pow (hnorm_K0 K hK) hq2.le n
      rw [one_div, inv_pow] at hge
      exact (inv_le_comm₀ (by positivity) (lt_of_lt_of_le (by positivity) hge)).mp hge
    have h1 := hC1 n
    calc ‖q‖ ^ (n * (n - 1)) * ‖entry12V (a * q ^ (2 * K)) b q n‖ *
          (‖(TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹‖ *
            ‖(TauCeti.qPochhammer (-(a * q ^ (2 * K)) * b * q ^ 2) (q ^ 2) n)⁻¹‖) *
          ‖q ^ 2‖ ^ n
        ≤ ‖q‖ ^ (n * (n - 1)) * M_dom ^ n * (C1 * 2 ^ n) * ‖q ^ 2‖ ^ n := by gcongr
      _ = C1 * (‖q‖ ^ (n * (n - 1)) * (2 * M_dom * ‖q ^ 2‖) ^ n) := by rw [mul_pow, mul_pow]; ring

private lemma entry12P_sq_eq {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0) :
    entry12P (q ^ 2) a b q =
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) /
          TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2)) *
        TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
        TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hstep_lim : ∀ x y : 𝕜, TauCeti.qPochhammerInf (-x * y * q ^ 2) (q ^ 2) ≠ 0 →
      TauCeti.qPochhammerInf (-x * y * q ^ 2) (q ^ 2) * entry12P (q ^ 2) x y q =
        TauCeti.qPochhammerInf (x ^ 2 * q ^ 3) (q ^ 4) * entry12P (q ^ 2) 0 y q := fun x y hxy ↦
    tendsto_nhds_unique
      ((TauCeti.tendsto_qPochhammer hq2 (-x * y * q ^ 2)).mul tendsto_const_nhds)
      (((TauCeti.tendsto_qPochhammer hq4 (x ^ 2 * q ^ 3)).mul
        (tendsto_entry12P_shift_a (a := x) (b := y) hq)).congr fun K ↦
          (entry12P_sq_iter_a hq hxy K).symm)
  have hcomm0 : entry12P (q ^ 2) 0 b q = entry12P (q ^ 2) b 0 q := by
    dsimp only [entry12P, entry12T]
    exact tsum_congr fun n ↦ by
      rw [entry12W_comm 0 b q n, show -(0 : 𝕜) * b * q ^ 2 = -b * 0 * q ^ 2 by ring]
  have hb0 : entry12P (q ^ 2) b 0 q =
      TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    simpa [entry12P_sq_zero_zero hq] using hstep_lim b 0 (by simp)
  have ha := hstep_lim a b hden
  rw [hcomm0, hb0] at ha
  refine mul_left_cancel₀ hden ?_
  rw [ha]; set D := TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2); field_simp [hden]

private lemma entry12G_zero_mul_q_partial_sum {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0) (M : ℕ) :
    (∑ n ∈ Finset.range (M + 1),
        ((1 - (1 - a * b * q ^ 2) * q ^ (2 * n)) * entry12T (a * q) (b * q) q n -
          (1 + a * b * q ^ 2) * entry12T a b q n * q ^ (2 * n))) =
      -q ^ (2 * M) * entry12T (a * q) (b * q) q M := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hq2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hshift_inf := qPochhammerInf_shift_q4 hq hden
  induction M with
  | zero =>
    rw [zero_add, Finset.sum_range_one]
    simp only [entry12T, entry12W_zero, TauCeti.qPochhammer_zero, mul_one, div_one, Nat.mul_zero,
      pow_zero]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hqm := qPochhammer_ne_zero_of_inf hq2 hq2_inf m
    have h1q := qPochhammer_factor_ne_zero hq2 hq2_inf m
    have hab4m := qPochhammer_ne_zero_of_inf hq2 hshift_inf m
    have h1ab4 := qPochhammer_factor_ne_zero hq2 hshift_inf m
    have hab_rel := qPochhammer_neg_ab_q2_succ a b q m
    have h1ab2 : 1 + a * b * q ^ 2 ≠ 0 :=
      left_ne_zero_of_mul (hab_rel ▸ qPochhammer_ne_zero_of_inf hq2 hden (m + 1))
    dsimp only [entry12T]
    rw [show -(a * q) * (b * q) * q ^ 2 = -a * b * q ^ 4 by ring, hab_rel,
      TauCeti.qPochhammer_succ (q ^ 2) (q ^ 2) m,
      TauCeti.qPochhammer_succ (-a * b * q ^ 4) (q ^ 2) m]
    have hW := entry12W_mul_q a b q m
    set Wq1 := entry12W (a * q) (b * q) q (m + 1); set Wq0 := entry12W (a * q) (b * q) q m
    set W1 := entry12W a b q (m + 1); set Pq := TauCeti.qPochhammer (q ^ 2) (q ^ 2) m
    set Pab := TauCeti.qPochhammer (-a * b * q ^ 4) (q ^ 2) m
    set D1q := 1 - q ^ 2 * (q ^ 2) ^ m; set D1ab4 := 1 - -a * b * q ^ 4 * (q ^ 2) ^ m
    field_simp [hqm, hab4m, h1q, h1ab4, h1ab2]; dsimp only [D1q, D1ab4]
    simp only [← pow_mul, show 2 * (m + 1) = 2 * m + 2 by omega]
    simp only [pow_add, pow_mul]; linear_combination (1 + a * b * q ^ 4 * (q ^ 2) ^ m) * hW

private lemma entry12G_zero_mul_q {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0) :
    entry12G (a * q) (b * q) q 0 = (1 + a * b * q ^ 2) * entry12P (q ^ 2) a b q := by
  have hshift_inf : TauCeti.qPochhammerInf (-(a * q) * (b * q) * q ^ 2) (q ^ 2) ≠ 0 := by
    rw [show -(a * q) * (b * q) * q ^ 2 = -a * b * q ^ 4 by ring]
    exact qPochhammerInf_shift_q4 hq hden
  have hs_1 := (summable_norm_entry12T_mul_pow 1 hq hshift_inf).of_norm.hasSum
  have hs_q2 := (summable_norm_entry12T_mul_pow (q ^ 2) hq hshift_inf).of_norm.hasSum.mul_left
    (1 - a * b * q ^ 2)
  have hs_P := (summable_norm_entry12T_mul_pow (q ^ 2) hq hden).of_norm.hasSum.mul_left
    (1 + a * b * q ^ 2)
  have hG0 : HasSum
      (fun n : ℕ ↦ (1 - (1 - a * b * q ^ 2) * q ^ (2 * n)) * entry12T (a * q) (b * q) q n)
      (entry12G (a * q) (b * q) q 0) := by
    simp only [entry12G, show a * q * (b * q) = a * b * q ^ 2 by ring]
    exact (hs_1.sub hs_q2).congr_fun fun n ↦ by rw [one_pow, mul_one, ← pow_mul]; ring
  have hdiff : HasSum
      (fun n : ℕ ↦ (1 - (1 - a * b * q ^ 2) * q ^ (2 * n)) * entry12T (a * q) (b * q) q n -
        (1 + a * b * q ^ 2) * entry12T a b q n * q ^ (2 * n))
      (entry12G (a * q) (b * q) q 0 - (1 + a * b * q ^ 2) * entry12P (q ^ 2) a b q) :=
    (hG0.sub hs_P).congr_fun fun n ↦ by rw [← pow_mul]; ring
  have hrem : Filter.Tendsto (fun M : ℕ ↦ -q ^ (2 * M) * entry12T (a * q) (b * q) q M)
      Filter.atTop (nhds 0) := by
    have h0 := (summable_norm_entry12T_mul_pow (q ^ 2) hq hshift_inf).of_norm.tendsto_atTop_zero
    simpa using h0.neg.congr fun M ↦ by rw [← pow_mul]; ring
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (hdiff.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
    (hrem.congr fun M ↦ (entry12G_zero_mul_q_partial_sum hq hden M).symm))

omit [CompleteSpace 𝕜] in
private lemma entry12P_at_zero_q (x a b : 𝕜) : entry12P x a b 0 = 1 + (1 - a * b) * x := by
  dsimp only [entry12P]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair (by decide)]; dsimp only [entry12T]
    simp only [entry12W_zero, entry12W_one, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one,
      zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, mul_one, div_one, pow_zero, pow_one]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    dsimp only [entry12T, entry12W]
    have hne : (m + 2) * (m + 2 - 1) ≠ 0 := by rw [show m + 2 - 1 = m + 1 by omega]; positivity
    rw [zero_pow hne, zero_mul, zero_div, zero_mul]

private lemma entry12G_zero_eq {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hab_inf : TauCeti.qPochhammerInf (-a * b) (q ^ 2) ≠ 0) :
    entry12G a b q 0 =
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) /
          TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2)) *
        TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
        TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) := by
  by_cases hq0 : q = 0
  · subst hq0; dsimp only [entry12G]
    rw [zero_pow (by decide : 2 ≠ 0), entry12P_at_zero_q 1 a b, entry12P_at_zero_q 0 a b]
    simp only [mul_zero, neg_zero, zero_pow (by decide : 4 ≠ 0), TauCeti.qPochhammerInf_zero_left]
    ring
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-a * b)
    rw [show 1 - -a * b = 1 + a * b by ring] at hshift
    have h1ab : 1 + a * b ≠ 0 := left_ne_zero_of_mul (hshift ▸ hab_inf)
    have hden2 : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0 :=
      right_ne_zero_of_mul (hshift ▸ hab_inf)
    have hden_div : TauCeti.qPochhammerInf (-(a / q) * (b / q) * q ^ 2) (q ^ 2) ≠ 0 := by
      rwa [show -(a / q) * (b / q) * q ^ 2 = -a * b by field_simp [hq0]]
    have hG := entry12G_zero_mul_q hq hden_div
    rw [div_mul_cancel₀ a hq0, div_mul_cancel₀ b hq0,
      show (a / q) * (b / q) * q ^ 2 = a * b by field_simp [hq0], entry12P_sq_eq hq hden_div,
      show -(a / q) * (b / q) * q ^ 2 = -a * b by field_simp [hq0],
      show (a / q) ^ 2 * q ^ 3 = a ^ 2 * q by field_simp [hq0],
      show (b / q) ^ 2 * q ^ 3 = b ^ 2 * q by field_simp [hq0], hshift] at hG
    rw [hG]; field_simp [h1ab, hden2]

private lemma entry12G_zero_ne_zero_and_div {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hab_inf : TauCeti.qPochhammerInf (-a * b) (q ^ 2) ≠ 0)
    (hden : TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0) :
    entry12G a b q 0 ≠ 0 ∧
      entry12G a b q 1 / entry12G a b q 0 =
        (TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
            TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
          (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
            TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hden2 : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0 :=
    right_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_mul_shift hq2 (-a * b) ▸ hab_inf)
  have hfac_ne : TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) /
      TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0 :=
    div_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg])) hden2
  have hG0 := entry12G_zero_eq hq hab_inf
  have hG1 : entry12G a b q 1 =
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2)) *
        TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
        TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4) := by
    simpa [entry12G] using entry12P_sq_eq hq hden2
  refine ⟨by rw [hG0, mul_assoc]; exact mul_ne_zero hfac_ne hden, ?_⟩
  rw [hG1, hG0, mul_assoc (_ / _), mul_assoc (_ / _), mul_div_mul_left _ _ hfac_ne]

private lemma entry12_recurrence_tendsto {a b q : 𝕜} (hab : ‖a * b‖ < 1) (hq : ‖q‖ < 1)
    {X : ℕ → 𝕜}
    (hX : ∀ k, X (k + 2) = entry12Den a b q (k + 2) * X (k + 1) + entry12Num a b q (k + 1) * X k) :
    ∃ L : 𝕜, Filter.Tendsto X Filter.atTop (nhds L) := by
  have h1ab_ne : (1 : 𝕜) + a * b ≠ 0 := fun h0 ↦ by
    have : ‖a * b‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith
  have h1ab_pos : 0 < ‖(1 : 𝕜) + a * b‖ := norm_pos_iff.mpr h1ab_ne
  let u : ℕ → 𝕜 := fun k ↦ X (k + 1) + a * b * X k
  let w : ℕ → 𝕜 := fun k ↦ X (k + 1) - X k
  let ε : ℕ → 𝕜 := fun k ↦
    (1 - a * b) * q ^ (2 * (k + 2)) * X (k + 1) + (entry12Num a b q (k + 1) - a * b) * X k
  have hu_step : ∀ k, u (k + 1) = u k + ε k := fun k ↦ by
    dsimp only [u, ε]; rw [hX k, entry12Den_succ]; ring
  have hw_step : ∀ k, w (k + 1) = (-a * b) * w k + ε k := fun k ↦ by
    dsimp only [w, ε]; rw [hX k, entry12Den_succ]; ring
  have hX_succ : ∀ k, X (k + 1) = (u k + a * b * w k) / (1 + a * b) := fun k ↦ by
    dsimp only [u, w]; field_simp [h1ab_ne]; ring
  have hX_curr : ∀ k, X k = (u k - w k) / (1 + a * b) := fun k ↦ by
    dsimp only [u, w]; field_simp [h1ab_ne]; ring
  let C : ℝ := (‖1 - a * b‖ + ‖a ^ 2 + b ^ 2‖ + ‖a * b‖) / ‖(1 : 𝕜) + a * b‖
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  let S : ℕ → ℝ := fun k ↦ ‖u k‖ + ‖w k‖
  have hS0 : ∀ k, 0 ≤ S k := fun k ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hq2_lt : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hε_le : ∀ k, ‖ε k‖ ≤ C * (‖q‖ ^ 2) ^ k * S k := fun k ↦ by
    have hX1 : ‖X (k + 1)‖ ≤ S k / ‖(1 : 𝕜) + a * b‖ := by
      rw [hX_succ k, norm_div]
      refine div_le_div_of_nonneg_right ?_ h1ab_pos.le
      calc ‖u k + a * b * w k‖ ≤ ‖u k‖ + ‖a * b‖ * ‖w k‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ ‖u k‖ + 1 * ‖w k‖ := by gcongr
        _ = S k := by dsimp only [S]; ring
    have hX0 : ‖X k‖ ≤ S k / ‖(1 : 𝕜) + a * b‖ := by
      rw [hX_curr k, norm_div]; exact div_le_div_of_nonneg_right (norm_sub_le _ _) h1ab_pos.le
    have hc1 : ‖(1 - a * b) * q ^ (2 * (k + 2))‖ ≤ ‖1 - a * b‖ * (‖q‖ ^ 2) ^ k := by
      rw [norm_mul, norm_pow, show 2 * (k + 2) = 2 * k + 4 by omega, pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)) (norm_nonneg _)
    have hc2 : ‖entry12Num a b q (k + 1) - a * b‖ ≤
        (‖a ^ 2 + b ^ 2‖ + ‖a * b‖) * (‖q‖ ^ 2) ^ k := by
      rw [show entry12Num a b q (k + 1) - a * b =
          q ^ (2 * (k + 1) + 1) * (-(a ^ 2 + b ^ 2) + a * b * q ^ (2 * (k + 1) + 1)) by
        simp only [entry12Num_def]; ring, norm_mul, norm_pow]
      have hq3 : ‖q‖ ^ (2 * (k + 1) + 1) ≤ (‖q‖ ^ 2) ^ k := by
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, pow_add, pow_mul]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
      have hmid : ‖-(a ^ 2 + b ^ 2) + a * b * q ^ (2 * (k + 1) + 1)‖ ≤
          ‖a ^ 2 + b ^ 2‖ + ‖a * b‖ :=
        (norm_add_le _ _).trans <| by
          rw [norm_neg, norm_mul, norm_pow]
          linarith [mul_le_of_le_one_right (norm_nonneg (a * b))
            (pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * (k + 1) + 1))]
      simpa only [mul_comm ((‖q‖ ^ 2) ^ k)] using
        mul_le_mul hq3 hmid (norm_nonneg _) (by positivity)
    dsimp only [ε]
    calc ‖(1 - a * b) * q ^ (2 * (k + 2)) * X (k + 1) +
            (entry12Num a b q (k + 1) - a * b) * X k‖
        ≤ ‖(1 - a * b) * q ^ (2 * (k + 2))‖ * ‖X (k + 1)‖ +
            ‖entry12Num a b q (k + 1) - a * b‖ * ‖X k‖ := by
          simpa only [← norm_mul] using norm_add_le _ _
      _ ≤ (‖1 - a * b‖ * (‖q‖ ^ 2) ^ k) * (S k / ‖(1 : 𝕜) + a * b‖) +
            ((‖a ^ 2 + b ^ 2‖ + ‖a * b‖) * (‖q‖ ^ 2) ^ k) * (S k / ‖(1 : 𝕜) + a * b‖) :=
          add_le_add (mul_le_mul hc1 hX1 (norm_nonneg _) (by positivity))
            (mul_le_mul hc2 hX0 (norm_nonneg _) (by positivity))
      _ = C * (‖q‖ ^ 2) ^ k * S k := by dsimp only [C]; ring
  have hS_step : ∀ k, S (k + 1) ≤ (1 + 2 * C * (‖q‖ ^ 2) ^ k) * S k := fun k ↦ by
    have hu1 : ‖u (k + 1)‖ ≤ ‖u k‖ + ‖ε k‖ := by rw [hu_step k]; exact norm_add_le _ _
    have hw1 : ‖w (k + 1)‖ ≤ ‖w k‖ + ‖ε k‖ := by
      rw [hw_step k]
      have h1 : ‖(-a * b) * w k‖ ≤ ‖w k‖ := by
        rw [norm_mul, neg_mul, norm_neg]; exact mul_le_of_le_one_left (norm_nonneg _) hab.le
      exact (norm_add_le _ _).trans (by linarith)
    have hε := hε_le k; dsimp only [S] at hε ⊢; linarith
  have hS_exp : ∀ k, S k ≤ S 0 * Real.exp (2 * C * ∑ j ∈ Finset.range k, (‖q‖ ^ 2) ^ j) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, Real.exp_add]
      have hexp : 1 + 2 * C * (‖q‖ ^ 2) ^ k ≤ Real.exp (2 * C * (‖q‖ ^ 2) ^ k) := by
        linarith [Real.add_one_le_exp (2 * C * (‖q‖ ^ 2) ^ k)]
      calc S (k + 1) ≤ (1 + 2 * C * (‖q‖ ^ 2) ^ k) * S k := hS_step k
        _ ≤ Real.exp (2 * C * (‖q‖ ^ 2) ^ k) *
              (S 0 * Real.exp (2 * C * ∑ j ∈ Finset.range k, (‖q‖ ^ 2) ^ j)) :=
            mul_le_mul hexp ih (hS0 k) (Real.exp_pos _).le
        _ = _ := by ring
  let M : ℝ := S 0 * Real.exp (2 * C / (1 - ‖q‖ ^ 2))
  have hM0 : 0 ≤ M := mul_nonneg (hS0 0) (Real.exp_pos _).le
  have hS_bdd : ∀ k, S k ≤ M := fun k ↦ (hS_exp k).trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← tsum_geometric_of_lt_one (by positivity) hq2_lt]
      exact (summable_geometric_of_lt_one (by positivity) hq2_lt).sum_le_tsum _
        fun _ _ ↦ by positivity) (hS0 0)
  have hε_geom : ∀ k, ‖ε k‖ ≤ (C * M) * (‖q‖ ^ 2) ^ k := fun k ↦
    calc ‖ε k‖ ≤ C * (‖q‖ ^ 2) ^ k * S k := hε_le k
      _ ≤ C * (‖q‖ ^ 2) ^ k * M := mul_le_mul_of_nonneg_left (hS_bdd k) (by positivity)
      _ = (C * M) * (‖q‖ ^ 2) ^ k := by ring
  have hε_sum : Summable ε := Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hε_geom
      ((summable_geometric_of_lt_one (by positivity) hq2_lt).mul_left (C * M))
  have hu_eq : ∀ k, u k = u 0 + ∑ j ∈ Finset.range k, ε j := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [hu_step k, ih, Finset.sum_range_succ, add_assoc]
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds (u 0 + ∑' j, ε j)) :=
    (tendsto_const_nhds.add hε_sum.hasSum.tendsto_sum_nat).congr fun k ↦ (hu_eq k).symm
  let r : ℝ := max ‖a * b‖ (‖q‖ ^ 2)
  have hr0 : 0 ≤ r := le_max_of_le_left (norm_nonneg _)
  have hr1 : r < 1 := max_lt hab hq2_lt
  have hw_mul : ∀ k, ‖(-a * b) * w k‖ ≤ r * ‖w k‖ := fun k ↦ by
    rw [norm_mul, neg_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hw_bound : ∀ k, ‖w (k + 1)‖ ≤ ‖w 0‖ * r ^ (k + 1) + (C * M) * ((k + 1 : ℕ) : ℝ) * r ^ k := by
    intro k; induction k with
    | zero =>
      rw [hw_step 0]
      have h2 : ‖ε 0‖ ≤ C * M := by simpa using hε_geom 0
      calc ‖(-a * b) * w 0 + ε 0‖ ≤ r * ‖w 0‖ + C * M :=
            (norm_add_le _ _).trans (add_le_add (hw_mul 0) h2)
        _ = ‖w 0‖ * r ^ 1 + (C * M) * ((1 : ℕ) : ℝ) * r ^ 0 := by simp; ring
    | succ k ih =>
      rw [hw_step (k + 1)]
      have h2 : ‖ε (k + 1)‖ ≤ (C * M) * r ^ (k + 1) :=
        (hε_geom (k + 1)).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (mul_nonneg hC0 hM0)
      calc ‖(-a * b) * w (k + 1) + ε (k + 1)‖
          ≤ r * (‖w 0‖ * r ^ (k + 1) + (C * M) * ((k + 1 : ℕ) : ℝ) * r ^ k) +
              (C * M) * r ^ (k + 1) :=
            (norm_add_le _ _).trans (add_le_add ((hw_mul _).trans
              (mul_le_mul_of_nonneg_left ih hr0)) h2)
        _ = ‖w 0‖ * r ^ (k + 2) + (C * M) * ((k + 2 : ℕ) : ℝ) * r ^ (k + 1) := by
            push_cast; rw [pow_succ' r (k + 1), pow_succ' r k]; ring
  have hw_lim : Filter.Tendsto w Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1, tendsto_zero_iff_norm_tendsto_zero]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have hterm1 : Filter.Tendsto (fun k : ℕ ↦ ‖w 0‖ * r ^ (k + 1)) Filter.atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := ‖w 0‖)).mul (hpow.comp (Filter.tendsto_add_atTop_nat 1))
    have hkr : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ k) Filter.atTop (nhds 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
        (by rw [abs_of_nonneg hr0]; exact hr1)
    have hterm2 : Filter.Tendsto (fun k : ℕ ↦ (C * M) * ((k + 1 : ℕ) : ℝ) * r ^ k)
        Filter.atTop (nhds 0) :=
      (show Filter.Tendsto (fun k : ℕ ↦ (C * M) * ((k : ℝ) * r ^ k + r ^ k)) Filter.atTop (nhds 0)
        by simpa only [add_zero, mul_zero] using
          (tendsto_const_nhds (x := C * M)).mul (hkr.add hpow)).congr fun k ↦ by push_cast; ring
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hw_bound
      (by simpa only [add_zero] using hterm1.add hterm2)
  refine ⟨(u 0 + ∑' j, ε j) / (1 + a * b), ?_⟩
  have hlim := (hu_lim.sub hw_lim).div_const (1 + a * b)
  rw [sub_zero] at hlim; exact hlim.congr fun k ↦ (hX_curr k).symm

private lemma tendsto_entry12G_atTop {a b q : 𝕜} (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0) :
    Filter.Tendsto (entry12G a b q) Filter.atTop (nhds 1) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1,
    show (1 : 𝕜) = ∑' n : ℕ, (if n = 0 then (1 : 𝕜) else 0) by rw [tsum_eq_single 0] <;> simp]
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  refine tendsto_tsum_of_dominated_convergence (summable_norm_entry12T_mul_pow 1 hq hden)
    (fun n ↦ ?_) (Filter.Eventually.of_forall fun k n ↦ ?_)
  · cases n with
    | zero =>
      simp only [pow_zero, mul_one, ↓reduceIte, entry12T, entry12W_zero,
        TauCeti.qPochhammer_zero, div_one]; exact tendsto_const_nhds
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hbase : Filter.Tendsto (fun k : ℕ ↦ q ^ (2 * (k + 1))) Filter.atTop (nhds 0) :=
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2).comp
          (Filter.tendsto_add_atTop_nat 1)).congr fun k ↦ by rw [Function.comp_apply, ← pow_mul]
      simpa only [mul_zero, zero_pow (Nat.succ_ne_zero n)] using
        tendsto_const_nhds.mul (hbase.pow (n + 1))
  · simp only [one_pow, mul_one, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le))

/-- **Ramanujan's Entry 12 (analytic convergent limit)**: for any complete normed field `𝕜` and
`a, b, q : 𝕜` with $\lVert a b \rVert < 1$, $\lVert q \rVert < 1$, and
$(a^2 q; q^4)_\infty (b^2 q; q^4)_\infty \ne 0$, the continuant quotients $D_k / N_k$ converge to
the infinite-product quotient
$\frac{(a^2 q^3; q^4)_\infty (b^2 q^3; q^4)_\infty}{(a^2 q; q^4)_\infty (b^2 q; q^4)_\infty}$. -/
theorem entry12_tendsto_cfDen_div_cfNum {a b q : 𝕜} (hab : ‖a * b‖ < 1) (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0) :
    Filter.Tendsto
      (fun k ↦ PowerSeries.cfDen (entry12Den a b q) (entry12Num a b q) k /
        PowerSeries.cfNum (entry12Den a b q) (entry12Num a b q) k)
      Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)))) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hab_inf : TauCeti.qPochhammerInf (-a * b) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [neg_mul, norm_neg])
  have hden2 : TauCeti.qPochhammerInf (-a * b * q ^ 2) (q ^ 2) ≠ 0 :=
    right_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_mul_shift hq2 (-a * b) ▸ hab_inf)
  obtain ⟨LN, hLN⟩ := entry12_recurrence_tendsto hab hq fun k ↦
    PowerSeries.cfNum_succ_succ (entry12Den a b q) (entry12Num a b q) k
  obtain ⟨LD, hLD⟩ := entry12_recurrence_tendsto hab hq fun k ↦
    PowerSeries.cfDen_succ_succ (entry12Den a b q) (entry12Num a b q) k
  have hG_lim := tendsto_entry12G_atTop hq hden2
  have hnum_lim : Filter.Tendsto (entry12Num a b q) Filter.atTop (nhds (a * b)) := by
    have hqodd : Filter.Tendsto (fun k : ℕ ↦ q ^ (2 * k + 1)) Filter.atTop (nhds 0) :=
      (show Filter.Tendsto (fun k : ℕ ↦ (q ^ 2) ^ k * q) Filter.atTop (nhds 0) by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2).mul (tendsto_const_nhds (x := q))).congr
        fun k ↦ by rw [← pow_mul, ← pow_succ]
    refine (show Filter.Tendsto
        (fun k : ℕ ↦ (a - b * q ^ (2 * k + 1)) * (b - a * q ^ (2 * k + 1))) Filter.atTop
        (nhds (a * b)) by
      simpa only [mul_zero, sub_zero] using
        ((tendsto_const_nhds (x := a)).sub ((tendsto_const_nhds (x := b)).mul hqodd)).mul
          ((tendsto_const_nhds (x := b)).sub ((tendsto_const_nhds (x := a)).mul hqodd))).congr
      fun k ↦ (entry12Num_def a b q k).symm
  have hlim_rel : ∀ (c L : 𝕜) (X : ℕ → 𝕜), Filter.Tendsto X Filter.atTop (nhds L) →
      (∀ k : ℕ, c = X (k + 1) * entry12G a b q (k + 2) +
        entry12Num a b q (k + 1) * X k * entry12G a b q (k + 3)) → c = (1 + a * b) * L :=
    fun c L X hX hce ↦ by
      have hrhs := ((hX.comp (Filter.tendsto_add_atTop_nat 1)).mul
          (hG_lim.comp (Filter.tendsto_add_atTop_nat 2))).add
        (((hnum_lim.comp (Filter.tendsto_add_atTop_nat 1)).mul hX).mul
          (hG_lim.comp (Filter.tendsto_add_atTop_nat 3)))
      linear_combination tendsto_nhds_unique (tendsto_const_nhds (x := c))
        (hrhs.congr fun k ↦ (hce k).symm)
  have hrel := fun k : ℕ ↦ continuant_relation_of_three_term (entry12Den a b q) (entry12Num a b q)
    (entry12G a b q) (entry12G_three_term hq hden2) (k + 1)
  have hG0_eq : entry12G a b q 0 = (1 + a * b) * LN := hlim_rel _ LN _ hLN fun k ↦ by
    have hk := (hrel k).1
    rwa [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, PowerSeries.cfNumInt_natCast,
      PowerSeries.cfNumInt_natCast] at hk
  have hG1_eq : entry12G a b q 1 = (1 + a * b) * LD := hlim_rel _ LD _ hLD fun k ↦ by
    have hk := (hrel k).2
    rwa [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, PowerSeries.cfDenInt_natCast,
      PowerSeries.cfDenInt_natCast] at hk
  obtain ⟨hG0_ne, hdiv⟩ := entry12G_zero_ne_zero_and_div hq hab_inf hden
  have h1ab_ne : (1 : 𝕜) + a * b ≠ 0 := left_ne_zero_of_mul (hG0_eq ▸ hG0_ne)
  have hLN_ne : LN ≠ 0 := right_ne_zero_of_mul (hG0_eq ▸ hG0_ne)
  rw [← (calc LD / LN = ((1 + a * b) * LD) / ((1 + a * b) * LN) :=
          (mul_div_mul_left _ _ h1ab_ne).symm
        _ = entry12G a b q 1 / entry12G a b q 0 := by rw [← hG1_eq, ← hG0_eq]
        _ = _ := hdiv)]
  exact hLD.div hLN hLN_ne

/-- **Ramanujan's Entry 12 (analytic `cfConv` reciprocal limit)**: whenever all intermediate
shifted continuant denominators of `cfConv` are eventually nonzero, `(cfConv k)⁻¹` converges to
the infinite-product quotient. -/
theorem entry12_tendsto_inv_cfConv {a b q : 𝕜} (hab : ‖a * b‖ < 1) (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0)
    (hcf : ∀ᶠ m in Filter.atTop, ∀ j < m,
      PowerSeries.cfDen (fun r ↦ entry12Den a b q (j + r))
        (fun r ↦ entry12Num a b q (j + r)) (m - j) ≠ 0) :
    Filter.Tendsto
      (fun k ↦ (PowerSeries.cfConv (entry12Den a b q) (entry12Num a b q) k)⁻¹)
      Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)))) := by
  refine (entry12_tendsto_cfDen_div_cfNum hab hq hden).congr' ?_
  filter_upwards [hcf] with m hm
  exact (inv_cfConv_eq_cfDen_div_cfNum _ _ m hm).symm

/-- **Ramanujan's Entry 12 (real positive-entry `cfConv` reciprocal limit)**: over `ℝ`, when
$|a b| < 1$, $|q| < 1$, $(a^2 q; q^4)_\infty (b^2 q; q^4)_\infty \ne 0$, and every partial
denominator is positive while every partial numerator is nonnegative, all shifted continuants stay
strictly positive and `(cfConv k)⁻¹` converges directly to the infinite-product quotient. -/
theorem entry12_tendsto_inv_cfConv_of_pos {a b q : ℝ} (hab : ‖a * b‖ < 1) (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0)
    (hd : ∀ k, 0 < entry12Den a b q k) (hn : ∀ k, 0 ≤ entry12Num a b q k) :
    Filter.Tendsto
      (fun k ↦ (PowerSeries.cfConv (entry12Den a b q) (entry12Num a b q) k)⁻¹)
      Filter.atTop
      (nhds ((TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)))) :=
  entry12_tendsto_inv_cfConv hab hq hden <| Filter.Eventually.of_forall fun m j _ ↦
    (cfDen_pos_of_pos_nonneg (fun r ↦ hd (j + r)) (fun r ↦ hn (j + r)) (m - j)).ne'

end Entry12Analytic

end Papers.arxiv_2305_14988
