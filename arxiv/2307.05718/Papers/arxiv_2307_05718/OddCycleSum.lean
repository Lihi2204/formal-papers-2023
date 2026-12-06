module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Ramakrishnan K O, Biju K,
   "Distance Matrices for Conjugate Skew Gain Graphs", arXiv:2307.05718,
   https://arxiv.org/abs/2307.05718v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Odd-Cycle Trigonometric Sums and Unit-Gain Simplification

This module establishes the finite arithmetico-geometric cosine summation identity, its
unit-modulus specialization to sines at half-angles, angle nonvanishing estimates for
unbalanced complex arguments, and the associated discrete Fourier orthogonality relation.

To avoid truncated natural-number subtraction at `p = 0` in `oddCycleSumNum`, the final
cosine term is written as `Real.cos (((p : ℝ) - 1) * θ)`, matching `((p - 1 : ℕ) : ℝ) * θ`
whenever `1 ≤ p` (`oddCycleSumNum_of_one_le`) while vanishing identically at `p = 0`.
The division-free identity `oddCycleSumDen_mul_sum_cos` holds unconditionally for all `p : ℕ`
and `k θ : ℝ`, and yields the quotient identity `sum_mul_pow_mul_cos_eq` whenever
`oddCycleSumDen k θ ≠ 0`.

## Main declarations

* `Papers.arxiv_2307_05718.oddCycleSumNum`, `Papers.arxiv_2307_05718.oddCycleSumNum_def`,
  `Papers.arxiv_2307_05718.oddCycleSumNum_zero`,
  `Papers.arxiv_2307_05718.oddCycleSumNum_of_one_le`:
  numerator of the finite arithmetico-geometric cosine sum.
* `Papers.arxiv_2307_05718.oddCycleSumDen`, `Papers.arxiv_2307_05718.oddCycleSumDen_def`,
  `Papers.arxiv_2307_05718.oddCycleSumDen_nonneg`,
  `Papers.arxiv_2307_05718.oddCycleSumDen_eq_zero_iff`,
  `Papers.arxiv_2307_05718.oddCycleSumDen_one`: denominator
  `(1 - 2 * k * Real.cos θ + k ^ 2) ^ 2` and its zero-locus and unit-gain characterizations.
* `Papers.arxiv_2307_05718.oddCycleSumDen_mul_sum_cos`,
  `Papers.arxiv_2307_05718.sum_mul_pow_mul_cos_eq`,
  `Papers.arxiv_2307_05718.sum_mul_pow_mul_cos_ne_div_at_one_zero`:
  unconditional division-free identity, exact quotient identity, and zero-denominator witness for
  `∑ r ∈ Finset.Icc 1 p, (r : ℝ) * k ^ r * Real.cos ((r : ℝ) * θ)`.
* `Papers.arxiv_2307_05718.oddCycleUnitNum`, `Papers.arxiv_2307_05718.oddCycleUnitNum_def`,
  `Papers.arxiv_2307_05718.oddCycleSumNum_one_eq_two_mul_sin_mul_oddCycleUnitNum`,
  `Papers.arxiv_2307_05718.two_mul_oddCycleSumNum_div_oddCycleSumDen_one`: unit-gain numerator and
  sine-ratio simplification for `n = 2 * p + 1` with `1 ≤ p`.
* `Papers.arxiv_2307_05718.oddCycleAngle`, `Papers.arxiv_2307_05718.oddCycleAngle_def`,
  `Papers.arxiv_2307_05718.sin_half_oddCycleAngle_ne_zero`,
  `Papers.arxiv_2307_05718.cos_oddCycleAngle_ne_one`,
  `Papers.arxiv_2307_05718.sin_half_oddCycleAngle_arg_ne_zero`,
  `Papers.arxiv_2307_05718.one_sub_two_mul_cos_oddCycleAngle_arg_add_sq_ne_zero`,
  `Papers.arxiv_2307_05718.oddCycleSumDen_oddCycleAngle_arg_ne_zero`: shifted root-of-unity
  angles `(2 * Real.pi * j + θ) / n` and denominator nonvanishing for `z ≠ (‖z‖ : ℂ)`.
* `Papers.arxiv_2307_05718.sum_conj_pow_mul_pow_oddCycleAngle`: discrete Hermitian orthogonality
  for powers of `Complex.exp ((oddCycleAngle n θ m : ℂ) * Complex.I)` over `Fin n`.

## Source correspondence

* `arXiv:2307.05718v1`, Section 5, Lemma 5.1 (`main.tex:303`):
  `Papers.arxiv_2307_05718.oddCycleSumNum`, `Papers.arxiv_2307_05718.oddCycleSumDen`,
  `Papers.arxiv_2307_05718.oddCycleSumDen_mul_sum_cos`,
  `Papers.arxiv_2307_05718.sum_mul_pow_mul_cos_eq`.
* `arXiv:2307.05718v1`, Section 5, Theorem 5.2 (eigenvector orthogonality and shifted angles):
  `Papers.arxiv_2307_05718.oddCycleAngle`,
  `Papers.arxiv_2307_05718.oddCycleSumDen_oddCycleAngle_arg_ne_zero`,
  `Papers.arxiv_2307_05718.sum_conj_pow_mul_pow_oddCycleAngle`.
* `arXiv:2307.05718v1`, Section 5, Corollary 5.3 (unit-gain reduction):
  `Papers.arxiv_2307_05718.oddCycleUnitNum`, `Papers.arxiv_2307_05718.oddCycleSumDen_one`,
  `Papers.arxiv_2307_05718.two_mul_oddCycleSumNum_div_oddCycleSumDen_one`,
  `Papers.arxiv_2307_05718.sin_half_oddCycleAngle_arg_ne_zero`.

## Formalization Notes

* Line 304 (Lemma 5.1): states `∑ r, r * k^r * cos (r * θ) = f(θ) / g(θ)` without assuming
  `g(θ) ≠ 0`, whereas `g(0) = 0` at `k = 1` while `∑_{r=1}^p r = p(p+1)/2 ≠ 0`
  (`Papers.arxiv_2307_05718.sum_mul_pow_mul_cos_ne_div_at_one_zero`). The cleared-denominator
  identity `oddCycleSumDen_mul_sum_cos` holds unconditionally, and `sum_mul_pow_mul_cos_eq`
  carries the necessary guard `oddCycleSumDen k θ ≠ 0`.
-/

public section

namespace Papers.arxiv_2307_05718

open scoped Real

/-! ### Arithmetico-geometric cosine sum -/

/-- Numerator of the closed form for `∑ r ∈ Finset.Icc 1 p, (r : ℝ) * k ^ r * Real.cos (r * θ)`.
Uses real subtraction `((p : ℝ) - 1) * θ` in the fourth cosine so the identity vanishes identically
at `p = 0` without natural-number truncation. -/
@[expose] noncomputable def oddCycleSumNum (p : ℕ) (k θ : ℝ) : ℝ :=
  (p : ℝ) * k ^ (p + 2) * Real.cos (((p + 2 : ℕ) : ℝ) * θ) -
    k ^ (p + 1) * ((p : ℝ) * (2 * k ^ 2 + 1) + 1) * Real.cos (((p + 1 : ℕ) : ℝ) * θ) +
    k ^ (p + 2) * ((p : ℝ) * (k ^ 2 + 2) + 2) * Real.cos ((p : ℝ) * θ) -
    ((p : ℝ) + 1) * k ^ (p + 3) * Real.cos (((p : ℝ) - 1) * θ) +
    k * (k ^ 2 + 1) * Real.cos θ - 2 * k ^ 2

/-- Definitional unfolding of `oddCycleSumNum`. -/
lemma oddCycleSumNum_def (p : ℕ) (k θ : ℝ) :
    oddCycleSumNum p k θ =
      (p : ℝ) * k ^ (p + 2) * Real.cos (((p + 2 : ℕ) : ℝ) * θ) -
        k ^ (p + 1) * ((p : ℝ) * (2 * k ^ 2 + 1) + 1) * Real.cos (((p + 1 : ℕ) : ℝ) * θ) +
        k ^ (p + 2) * ((p : ℝ) * (k ^ 2 + 2) + 2) * Real.cos ((p : ℝ) * θ) -
        ((p : ℝ) + 1) * k ^ (p + 3) * Real.cos (((p : ℝ) - 1) * θ) +
        k * (k ^ 2 + 1) * Real.cos θ - 2 * k ^ 2 :=
  rfl

/-- At `p = 0`, `oddCycleSumNum 0 k θ` vanishes identically for all `k` and `θ`. -/
@[simp]
theorem oddCycleSumNum_zero (k θ : ℝ) : oddCycleSumNum 0 k θ = 0 := by
  simp only [oddCycleSumNum_def, Nat.cast_zero, zero_add, zero_mul, Nat.cast_one, one_mul,
    pow_one, Real.cos_zero, mul_one, zero_sub, neg_mul, Real.cos_neg]
  ring

/-- For `1 ≤ p`, the real subtraction `(p : ℝ) - 1` in `oddCycleSumNum` matches the natural-number
subtraction `((p - 1 : ℕ) : ℝ)`. -/
theorem oddCycleSumNum_of_one_le {p : ℕ} (hp : 1 ≤ p) (k θ : ℝ) :
    oddCycleSumNum p k θ =
      (p : ℝ) * k ^ (p + 2) * Real.cos (((p + 2 : ℕ) : ℝ) * θ) -
        k ^ (p + 1) * ((p : ℝ) * (2 * k ^ 2 + 1) + 1) * Real.cos (((p + 1 : ℕ) : ℝ) * θ) +
        k ^ (p + 2) * ((p : ℝ) * (k ^ 2 + 2) + 2) * Real.cos ((p : ℝ) * θ) -
        ((p : ℝ) + 1) * k ^ (p + 3) * Real.cos (((p - 1 : ℕ) : ℝ) * θ) +
        k * (k ^ 2 + 1) * Real.cos θ - 2 * k ^ 2 := by
  rw [oddCycleSumNum_def, Nat.cast_sub hp, Nat.cast_one]

/-- Denominator `(1 - 2 * k * Real.cos θ + k ^ 2) ^ 2` of the arithmetico-geometric cosine sum. -/
@[expose] noncomputable def oddCycleSumDen (k θ : ℝ) : ℝ :=
  (1 - 2 * k * Real.cos θ + k ^ 2) ^ 2

/-- Definitional unfolding of `oddCycleSumDen`. -/
lemma oddCycleSumDen_def (k θ : ℝ) :
    oddCycleSumDen k θ = (1 - 2 * k * Real.cos θ + k ^ 2) ^ 2 :=
  rfl

/-- `oddCycleSumDen k θ` is always nonnegative. -/
theorem oddCycleSumDen_nonneg (k θ : ℝ) : 0 ≤ oddCycleSumDen k θ :=
  sq_nonneg _

private lemma one_sub_two_mul_cos_add_sq_eq (k θ : ℝ) :
    1 - 2 * k * Real.cos θ + k ^ 2 = (k - 1) ^ 2 + 2 * k * (1 - Real.cos θ) := by
  ring

/-- For `0 < k`, `oddCycleSumDen k θ = 0` if and only if `k = 1` and `Real.cos θ = 1`. -/
@[simp, grind =]
theorem oddCycleSumDen_eq_zero_iff {k θ : ℝ} (hk : 0 < k) :
    oddCycleSumDen k θ = 0 ↔ k = 1 ∧ Real.cos θ = 1 := by
  rw [oddCycleSumDen_def, sq_eq_zero_iff, one_sub_two_mul_cos_add_sq_eq]
  have hsq : 0 ≤ (k - 1) ^ 2 := sq_nonneg _
  have hcos : 0 ≤ 2 * k * (1 - Real.cos θ) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ))
  constructor
  · intro hsum
    have h1 : (k - 1) ^ 2 = 0 := le_antisymm (by linarith) hsq
    have h2 : 2 * k * (1 - Real.cos θ) = 0 := le_antisymm (by linarith) hcos
    have hk1 : k = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hc1 : Real.cos θ = 1 := by
      rcases mul_eq_zero.mp h2 with h2k | h1c
      · linarith
      · exact (sub_eq_zero.mp h1c).symm
    exact ⟨hk1, hc1⟩
  · rintro ⟨rfl, hcos1⟩
    simp [hcos1]

private lemma sum_Icc_one_mul_pow_complex (p : ℕ) (z : ℂ) :
    (1 - z) ^ 2 * ∑ r ∈ Finset.Icc 1 p, (r : ℂ) * z ^ r =
      z - ((p + 1 : ℕ) : ℂ) * z ^ (p + 1) + (p : ℂ) * z ^ (p + 2) := by
  induction p with
  | zero =>
    simp
  | succ p ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

private lemma exp_re_ofReal_mul_I (t : ℝ) :
    (Complex.exp ((t : ℂ) * Complex.I)).re = Real.cos t := by
  rw [Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma conj_exp_ofReal_mul_I (t : ℝ) :
    starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp [neg_mul]

/-- Unconditional division-free identity for the finite arithmetico-geometric cosine sum:
`oddCycleSumDen k θ * ∑ r ∈ Finset.Icc 1 p, (r : ℝ) * k ^ r * Real.cos (r * θ)` equals
`oddCycleSumNum p k θ` for all `p : ℕ` and `k θ : ℝ`. -/
theorem oddCycleSumDen_mul_sum_cos (p : ℕ) (k θ : ℝ) :
    oddCycleSumDen k θ *
        (∑ r ∈ Finset.Icc 1 p, (r : ℝ) * k ^ r * Real.cos ((r : ℝ) * θ)) =
      oddCycleSumNum p k θ := by
  let e : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  let z : ℂ := (k : ℂ) * e θ
  have he_add : ∀ a b : ℝ, e a * e b = e (a + b) := fun a b ↦ by
    dsimp [e]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have he_pow : ∀ (m : ℕ) (t : ℝ), e t ^ m = e ((m : ℝ) * t) := fun m t ↦ by
    dsimp [e]
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hstar_z : star z = (k : ℂ) * e (-θ) := by
    dsimp [z, e]
    rw [map_mul, Complex.conj_ofReal, conj_exp_ofReal_mul_I]
  have hz_pow : ∀ m : ℕ, z ^ m = (k : ℂ) ^ m * e ((m : ℝ) * θ) := fun m ↦ by
    dsimp [z]
    rw [mul_pow, he_pow]
  have hden_complex :
      (1 - z) * (1 - star z) = ((1 - 2 * k * Real.cos θ + k ^ 2 : ℝ) : ℂ) := by
    have hsum : z + star z = ((2 * k * Real.cos θ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
      have hz_re : z.re = k * Real.cos θ := by
        dsimp [z, e]
        rw [Complex.re_ofReal_mul, exp_re_ofReal_mul_I]
      rw [hz_re]
      push_cast
      ring
    have hprod : z * star z = ((k ^ 2 : ℝ) : ℂ) := by
      rw [hstar_z]
      dsimp [z]
      calc
        (k : ℂ) * e θ * ((k : ℂ) * e (-θ)) = (k : ℂ) ^ 2 * (e θ * e (-θ)) := by ring
        _ = (k : ℂ) ^ 2 * e (θ + -θ) := by rw [he_add]
        _ = ((k ^ 2 : ℝ) : ℂ) := by simp [e]
    calc
      (1 - z) * (1 - star z) = 1 - (z + star z) + z * star z := by ring
      _ = ((1 - 2 * k * Real.cos θ + k ^ 2 : ℝ) : ℂ) := by
        rw [hsum, hprod]
        push_cast
        ring
  have hmul := congrArg ((1 - star z) ^ 2 * ·) (sum_Icc_one_mul_pow_complex p z)
  have hlhs_c :
      (1 - star z) ^ 2 * ((1 - z) ^ 2 * ∑ r ∈ Finset.Icc 1 p, (r : ℂ) * z ^ r) =
        ((oddCycleSumDen k θ : ℝ) : ℂ) * ∑ r ∈ Finset.Icc 1 p, (r : ℂ) * z ^ r := by
    calc
      (1 - star z) ^ 2 * ((1 - z) ^ 2 * ∑ r ∈ Finset.Icc 1 p, (r : ℂ) * z ^ r) =
          ((1 - z) * (1 - star z)) ^ 2 * ∑ r ∈ Finset.Icc 1 p, (r : ℂ) * z ^ r := by ring
      _ = ((oddCycleSumDen k θ : ℝ) : ℂ) * ∑ r ∈ Finset.Icc 1 p, (r : ℂ) * z ^ r := by
        rw [hden_complex, oddCycleSumDen_def]
        push_cast
        ring
  have hre := congrArg Complex.re (hlhs_c.symm.trans hmul)
  have hlhs_re :
      (((oddCycleSumDen k θ : ℝ) : ℂ) * ∑ r ∈ Finset.Icc 1 p, (r : ℂ) * z ^ r).re =
        oddCycleSumDen k θ *
          (∑ r ∈ Finset.Icc 1 p, (r : ℝ) * k ^ r * Real.cos ((r : ℝ) * θ)) := by
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hz_pow r, ← mul_assoc]
    have hcoeff : ((r : ℂ) * (k : ℂ) ^ r) = (((r : ℝ) * k ^ r : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcoeff, Complex.re_ofReal_mul]
    dsimp [e]
    rw [exp_re_ofReal_mul_I]
  have hrhs_expand :
      (1 - star z) ^ 2 * (z - ((p + 1 : ℕ) : ℂ) * z ^ (p + 1) + (p : ℂ) * z ^ (p + 2)) =
        (k : ℂ) * e θ - 2 * (k : ℂ) ^ 2 + (k : ℂ) ^ 3 * e (-θ) -
          ((p + 1 : ℕ) : ℂ) * (k : ℂ) ^ (p + 1) * e (((p + 1 : ℕ) : ℝ) * θ) +
          2 * ((p + 1 : ℕ) : ℂ) * (k : ℂ) ^ (p + 2) * e ((p : ℝ) * θ) -
          ((p + 1 : ℕ) : ℂ) * (k : ℂ) ^ (p + 3) * e (((p : ℝ) - 1) * θ) +
          (p : ℂ) * (k : ℂ) ^ (p + 2) * e (((p + 2 : ℕ) : ℝ) * θ) -
          2 * (p : ℂ) * (k : ℂ) ^ (p + 3) * e (((p + 1 : ℕ) : ℝ) * θ) +
          (p : ℂ) * (k : ℂ) ^ (p + 4) * e ((p : ℝ) * θ) := by
    rw [hstar_z, hz_pow (p + 1), hz_pow (p + 2)]
    dsimp [z]
    have h1 : e (-θ) * e θ = 1 := by
      rw [he_add, neg_add_cancel]
      simp [e]
    have h2 : e (-θ) * e (-θ) * e θ = e (-θ) := by
      rw [he_add, he_add]
      ring_nf
    have h3 : e (-θ) * e (((p + 1 : ℕ) : ℝ) * θ) = e ((p : ℝ) * θ) := by
      rw [he_add]
      congr 1
      push_cast
      ring
    have h4 : e (-θ) * e (-θ) * e (((p + 1 : ℕ) : ℝ) * θ) = e (((p : ℝ) - 1) * θ) := by
      rw [he_add, he_add]
      congr 1
      push_cast
      ring
    have h5 : e (-θ) * e (((p + 2 : ℕ) : ℝ) * θ) = e (((p + 1 : ℕ) : ℝ) * θ) := by
      rw [he_add]
      congr 1
      push_cast
      ring
    have h6 : e (-θ) * e (-θ) * e (((p + 2 : ℕ) : ℝ) * θ) = e ((p : ℝ) * θ) := by
      rw [he_add, he_add]
      congr 1
      push_cast
      ring
    calc
      (1 - (k : ℂ) * e (-θ)) ^ 2 *
          ((k : ℂ) * e θ - ((p + 1 : ℕ) : ℂ) * ((k : ℂ) ^ (p + 1) * e (((p + 1 : ℕ) : ℝ) * θ)) +
            (p : ℂ) * ((k : ℂ) ^ (p + 2) * e (((p + 2 : ℕ) : ℝ) * θ))) =
          (k : ℂ) * e θ - 2 * (k : ℂ) ^ 2 * (e (-θ) * e θ) +
            (k : ℂ) ^ 3 * (e (-θ) * e (-θ) * e θ) -
            ((p + 1 : ℕ) : ℂ) * (k : ℂ) ^ (p + 1) * e (((p + 1 : ℕ) : ℝ) * θ) +
            2 * ((p + 1 : ℕ) : ℂ) * (k : ℂ) ^ (p + 2) * (e (-θ) * e (((p + 1 : ℕ) : ℝ) * θ)) -
            ((p + 1 : ℕ) : ℂ) * (k : ℂ) ^ (p + 3) *
              (e (-θ) * e (-θ) * e (((p + 1 : ℕ) : ℝ) * θ)) +
            (p : ℂ) * (k : ℂ) ^ (p + 2) * e (((p + 2 : ℕ) : ℝ) * θ) -
            2 * (p : ℂ) * (k : ℂ) ^ (p + 3) * (e (-θ) * e (((p + 2 : ℕ) : ℝ) * θ)) +
            (p : ℂ) * (k : ℂ) ^ (p + 4) *
              (e (-θ) * e (-θ) * e (((p + 2 : ℕ) : ℝ) * θ)) := by ring
      _ = _ := by rw [h1, h2, h3, h4, h5, h6]; ring
  rw [hlhs_re, hrhs_expand] at hre
  have hre_rhs :
      ((k : ℂ) * e θ - 2 * (k : ℂ) ^ 2 + (k : ℂ) ^ 3 * e (-θ) -
          ((p + 1 : ℕ) : ℂ) * (k : ℂ) ^ (p + 1) * e (((p + 1 : ℕ) : ℝ) * θ) +
          2 * ((p + 1 : ℕ) : ℂ) * (k : ℂ) ^ (p + 2) * e ((p : ℝ) * θ) -
          ((p + 1 : ℕ) : ℂ) * (k : ℂ) ^ (p + 3) * e (((p : ℝ) - 1) * θ) +
          (p : ℂ) * (k : ℂ) ^ (p + 2) * e (((p + 2 : ℕ) : ℝ) * θ) -
          2 * (p : ℂ) * (k : ℂ) ^ (p + 3) * e (((p + 1 : ℕ) : ℝ) * θ) +
          (p : ℂ) * (k : ℂ) ^ (p + 4) * e ((p : ℝ) * θ)).re =
        oddCycleSumNum p k θ := by
    have hre_mul : ∀ (c t : ℝ), ((c : ℂ) * e t).re = c * Real.cos t := fun c t ↦ by
      rw [Complex.re_ofReal_mul]
      exact congrArg (c * ·) (exp_re_ofReal_mul_I t)
    simp only [Complex.add_re, Complex.sub_re]
    norm_cast
    simp only [hre_mul, Real.cos_neg]
    rw [oddCycleSumNum_def]
    push_cast
    ring
  exact hre.trans hre_rhs

/-- Exact quotient formula for the finite arithmetico-geometric cosine sum whenever
`oddCycleSumDen k θ ≠ 0`. -/
theorem sum_mul_pow_mul_cos_eq {k θ : ℝ} (p : ℕ) (hg : oddCycleSumDen k θ ≠ 0) :
    ∑ r ∈ Finset.Icc 1 p, (r : ℝ) * k ^ r * Real.cos ((r : ℝ) * θ) =
      oddCycleSumNum p k θ / oddCycleSumDen k θ := by
  rw [← oddCycleSumDen_mul_sum_cos p k θ, mul_div_cancel_left₀ _ hg]

/-- Witness showing the nonzero-denominator guard `oddCycleSumDen k θ ≠ 0` in
`sum_mul_pow_mul_cos_eq` cannot be omitted: at `p = 1`, `k = 1`, `θ = 0`,
`oddCycleSumDen 1 0 = 0`, so totalized division yields `0` whereas the cosine sum equals `1`. -/
theorem sum_mul_pow_mul_cos_ne_div_at_one_zero :
    oddCycleSumDen 1 0 = 0 ∧
      ∑ r ∈ Finset.Icc (1 : ℕ) 1, (r : ℝ) * (1 : ℝ) ^ r * Real.cos ((r : ℝ) * 0) ≠
        oddCycleSumNum 1 1 0 / oddCycleSumDen 1 0 := by
  have hden : oddCycleSumDen 1 0 = 0 := by
    simp [oddCycleSumDen_def]
    norm_num
  refine ⟨hden, ?_⟩
  rw [hden, div_zero]
  simp

/-! ### Unit-gain simplification and shifted-angle nonvanishing -/

/-- Numerator of the simplified distance-spectrum formula for odd unbalanced complex unit gain
cycles of order `n`. -/
@[expose] noncomputable def oddCycleUnitNum (n : ℕ) (θ : ℝ) : ℝ :=
  (n : ℝ) * Real.sin ((n : ℝ) * θ / 2) -
    ((n - 1 : ℕ) : ℝ) / 2 * Real.sin (((n + 2 : ℕ) : ℝ) * θ / 2) -
    ((n + 1 : ℕ) : ℝ) / 2 * Real.sin (((n - 2 : ℕ) : ℝ) * θ / 2) -
    2 * Real.sin (θ / 2)

/-- Definitional unfolding of `oddCycleUnitNum`. -/
lemma oddCycleUnitNum_def (n : ℕ) (θ : ℝ) :
    oddCycleUnitNum n θ =
      (n : ℝ) * Real.sin ((n : ℝ) * θ / 2) -
        ((n - 1 : ℕ) : ℝ) / 2 * Real.sin (((n + 2 : ℕ) : ℝ) * θ / 2) -
        ((n + 1 : ℕ) : ℝ) / 2 * Real.sin (((n - 2 : ℕ) : ℝ) * θ / 2) -
        2 * Real.sin (θ / 2) :=
  rfl

/-- At `k = 1`, `oddCycleSumDen 1 θ` simplifies to `16 * Real.sin (θ / 2) ^ 4`. -/
theorem oddCycleSumDen_one (θ : ℝ) :
    oddCycleSumDen 1 θ = 16 * Real.sin (θ / 2) ^ 4 := by
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [oddCycleSumDen_def]
  calc
    (1 - 2 * 1 * Real.cos θ + 1 ^ 2) ^ 2 = (2 * (1 - Real.cos θ)) ^ 2 := by ring
    _ = (2 * (2 * Real.sin (θ / 2) ^ 2)) ^ 2 := by rw [hcos]
    _ = 16 * Real.sin (θ / 2) ^ 4 := by ring

/-- Division-free unit-gain trigonometric reduction for `n = 2 * p + 1` with `1 ≤ p`:
`oddCycleSumNum p 1 θ = 2 * Real.sin (θ / 2) * oddCycleUnitNum n θ`. -/
theorem oddCycleSumNum_one_eq_two_mul_sin_mul_oddCycleUnitNum {p n : ℕ}
    (hp : 1 ≤ p) (hn : n = 2 * p + 1) (θ : ℝ) :
    oddCycleSumNum p 1 θ = 2 * Real.sin (θ / 2) * oddCycleUnitNum n θ := by
  have hn_ge : 2 ≤ n := by omega
  have h_sub1 : ((n - 1 : ℕ) : ℝ) = 2 * (p : ℝ) := by
    rw [hn, show 2 * p + 1 - 1 = 2 * p by omega]
    push_cast
    ring
  have h_sub2 : ((n - 2 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
    rw [Nat.cast_sub hn_ge, hn]
    push_cast
    ring
  have h_add1 : ((n + 1 : ℕ) : ℝ) = 2 * ((p : ℝ) + 1) := by
    rw [hn]
    push_cast
    ring
  have h_add2 : ((n + 2 : ℕ) : ℝ) = 2 * (p : ℝ) + 3 := by
    rw [hn]
    push_cast
    ring
  have hn_cast : (n : ℝ) = 2 * (p : ℝ) + 1 := by
    rw [hn]
    push_cast
    ring
  have hp1 : 2 * Real.sin (θ / 2) * Real.sin ((n : ℝ) * θ / 2) =
      Real.cos ((p : ℝ) * θ) - Real.cos (((p + 1 : ℕ) : ℝ) * θ) := by
    rw [Real.two_mul_sin_mul_sin, hn_cast]
    have ha : θ / 2 - (2 * (p : ℝ) + 1) * θ / 2 = -((p : ℝ) * θ) := by ring
    have hb : θ / 2 + (2 * (p : ℝ) + 1) * θ / 2 = ((p + 1 : ℕ) : ℝ) * θ := by
      push_cast; ring
    rw [ha, hb, Real.cos_neg]
  have hp2 : 2 * Real.sin (θ / 2) * Real.sin (((n + 2 : ℕ) : ℝ) * θ / 2) =
      Real.cos (((p + 1 : ℕ) : ℝ) * θ) - Real.cos (((p + 2 : ℕ) : ℝ) * θ) := by
    rw [Real.two_mul_sin_mul_sin, h_add2]
    have ha : θ / 2 - (2 * (p : ℝ) + 3) * θ / 2 = -(((p + 1 : ℕ) : ℝ) * θ) := by
      push_cast; ring
    have hb : θ / 2 + (2 * (p : ℝ) + 3) * θ / 2 = ((p + 2 : ℕ) : ℝ) * θ := by
      push_cast; ring
    rw [ha, hb, Real.cos_neg]
  have hp3 : 2 * Real.sin (θ / 2) * Real.sin (((n - 2 : ℕ) : ℝ) * θ / 2) =
      Real.cos (((p - 1 : ℕ) : ℝ) * θ) - Real.cos ((p : ℝ) * θ) := by
    rw [Real.two_mul_sin_mul_sin, h_sub2]
    have ha : θ / 2 - (2 * (p : ℝ) - 1) * θ / 2 = -(((p - 1 : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_sub hp, Nat.cast_one]
      ring
    have hb : θ / 2 + (2 * (p : ℝ) - 1) * θ / 2 = (p : ℝ) * θ := by ring
    rw [ha, hb, Real.cos_neg]
  have hp4 : 2 * Real.sin (θ / 2) * Real.sin (θ / 2) = 1 - Real.cos θ := by
    rw [Real.two_mul_sin_mul_sin, sub_self, Real.cos_zero, show θ / 2 + θ / 2 = θ by ring]
  rw [oddCycleSumNum_of_one_le hp, oddCycleUnitNum_def]
  calc
    (p : ℝ) * 1 ^ (p + 2) * Real.cos (((p + 2 : ℕ) : ℝ) * θ) -
        1 ^ (p + 1) * ((p : ℝ) * (2 * 1 ^ 2 + 1) + 1) * Real.cos (((p + 1 : ℕ) : ℝ) * θ) +
        1 ^ (p + 2) * ((p : ℝ) * (1 ^ 2 + 2) + 2) * Real.cos ((p : ℝ) * θ) -
        ((p : ℝ) + 1) * 1 ^ (p + 3) * Real.cos (((p - 1 : ℕ) : ℝ) * θ) +
        1 * (1 ^ 2 + 1) * Real.cos θ - 2 * 1 ^ 2 =
        (n : ℝ) * (Real.cos ((p : ℝ) * θ) - Real.cos (((p + 1 : ℕ) : ℝ) * θ)) -
          ((n - 1 : ℕ) : ℝ) / 2 *
            (Real.cos (((p + 1 : ℕ) : ℝ) * θ) - Real.cos (((p + 2 : ℕ) : ℝ) * θ)) -
          ((n + 1 : ℕ) : ℝ) / 2 *
            (Real.cos (((p - 1 : ℕ) : ℝ) * θ) - Real.cos ((p : ℝ) * θ)) -
          2 * (1 - Real.cos θ) := by
      rw [hn_cast, h_sub1, h_add1]
      simp only [one_pow, one_mul, mul_one]
      ring
    _ = 2 * Real.sin (θ / 2) *
          ((n : ℝ) * Real.sin ((n : ℝ) * θ / 2) -
            ((n - 1 : ℕ) : ℝ) / 2 * Real.sin (((n + 2 : ℕ) : ℝ) * θ / 2) -
            ((n + 1 : ℕ) : ℝ) / 2 * Real.sin (((n - 2 : ℕ) : ℝ) * θ / 2) -
            2 * Real.sin (θ / 2)) := by
      rw [← hp1, ← hp2, ← hp3, ← hp4]
      ring

/-- Unit-gain simplification: for `1 ≤ p` and `n = 2 * p + 1`, whenever `Real.sin (θ / 2) ≠ 0`,
`2 * oddCycleSumNum p 1 θ / oddCycleSumDen 1 θ` equals
`oddCycleUnitNum n θ / (4 * Real.sin (θ / 2) ^ 3)`. -/
theorem two_mul_oddCycleSumNum_div_oddCycleSumDen_one {p n : ℕ} (hp : 1 ≤ p)
    (hn : n = 2 * p + 1) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    2 * oddCycleSumNum p 1 θ / oddCycleSumDen 1 θ =
      oddCycleUnitNum n θ / (4 * Real.sin (θ / 2) ^ 3) := by
  rw [oddCycleSumNum_one_eq_two_mul_sin_mul_oddCycleUnitNum hp hn θ, oddCycleSumDen_one]
  field_simp
  ring

/-- Shifted root-of-unity angle `(2 * Real.pi * j + θ) / n` associated with the `j`-th
eigenvector of an unbalanced `n`-cycle with cycle gain argument `θ`. -/
@[expose] noncomputable def oddCycleAngle (n : ℕ) (θ : ℝ) (j : Fin n) : ℝ :=
  (2 * Real.pi * (j : ℝ) + θ) / (n : ℝ)

/-- Definitional unfolding of `oddCycleAngle`. -/
lemma oddCycleAngle_def (n : ℕ) (θ : ℝ) (j : Fin n) :
    oddCycleAngle n θ j = (2 * Real.pi * (j : ℝ) + θ) / (n : ℝ) :=
  rfl

/-- For `1 ≤ n` and any nonzero `θ ∈ (-Real.pi, Real.pi]`, `Real.sin (oddCycleAngle n θ j / 2)`
is nonzero for every `j : Fin n`. -/
theorem sin_half_oddCycleAngle_ne_zero {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ_gt : -Real.pi < θ) (hθ_le : θ ≤ Real.pi) (hθ_ne : θ ≠ 0) (j : Fin n) :
    Real.sin (oddCycleAngle n θ j / 2) ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
  · have h_ang : oddCycleAngle n θ j / 2 = θ / (2 * (n : ℝ)) := by
      rw [oddCycleAngle_def, hj0]
      simp
      ring
    rw [h_ang]
    have h_gt : -Real.pi < θ / (2 * (n : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have h_lt : θ / (2 * (n : ℝ)) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    rw [ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt h_gt h_lt]
    exact div_ne_zero hθ_ne (by positivity)
  · have hj_ge : (1 : ℝ) ≤ j.val := by exact_mod_cast hj_pos
    have hj_le : (j.val : ℝ) ≤ (n : ℝ) - 1 := by
      have : j.val + 1 ≤ n := j.isLt
      have : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hnum_pos : 0 < 2 * Real.pi * (j : ℝ) + θ := by
      nlinarith [Real.pi_pos]
    have hnum_lt : 2 * Real.pi * (j : ℝ) + θ < 2 * Real.pi * (n : ℝ) := by
      nlinarith [Real.pi_pos]
    have hhalf_pos : 0 < oddCycleAngle n θ j / 2 := by
      rw [oddCycleAngle_def]
      positivity
    have hhalf_lt : oddCycleAngle n θ j / 2 < Real.pi := by
      rw [oddCycleAngle_def, div_div, div_lt_iff₀ (by positivity)]
      linarith
    exact (Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt).ne'

/-- For `1 ≤ n` and any nonzero `θ ∈ (-Real.pi, Real.pi]`, `Real.cos (oddCycleAngle n θ j) ≠ 1`
for every `j : Fin n`. -/
theorem cos_oddCycleAngle_ne_one {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ_gt : -Real.pi < θ) (hθ_le : θ ≤ Real.pi) (hθ_ne : θ ≠ 0) (j : Fin n) :
    Real.cos (oddCycleAngle n θ j) ≠ 1 := by
  intro hcos
  have hsin := sin_half_oddCycleAngle_ne_zero hn hθ_gt hθ_le hθ_ne j
  have hsq : Real.cos (oddCycleAngle n θ j) =
      1 - 2 * Real.sin (oddCycleAngle n θ j / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (oddCycleAngle n θ j / 2)
    rw [show 2 * (oddCycleAngle n θ j / 2) = oddCycleAngle n θ j by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (oddCycleAngle n θ j / 2)]
  rw [hcos] at hsq
  have hsin_sq : Real.sin (oddCycleAngle n θ j / 2) ^ 2 = 0 := by linarith
  exact hsin (sq_eq_zero_iff.mp hsin_sq)

private lemma arg_ne_zero_of_ne_norm {z : ℂ} (hz : z ≠ (‖z‖ : ℂ)) :
    Complex.arg z ≠ 0 := by
  intro harg
  apply hz
  calc
    z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    _ = (‖z‖ : ℂ) := by simp [harg]

/-- When `1 ≤ n` and `z ≠ (‖z‖ : ℂ)` (which holds in particular for any nonzero unbalanced cycle
gain), `Real.sin (oddCycleAngle n (Complex.arg z) j / 2) ≠ 0` for every `j : Fin n`. -/
theorem sin_half_oddCycleAngle_arg_ne_zero {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ≠ (‖z‖ : ℂ)) (j : Fin n) :
    Real.sin (oddCycleAngle n (Complex.arg z) j / 2) ≠ 0 :=
  sin_half_oddCycleAngle_ne_zero hn (Complex.neg_pi_lt_arg z) (Complex.arg_le_pi z)
    (arg_ne_zero_of_ne_norm hz) j

/-- When `1 ≤ n`, `0 < k`, and `z ≠ (‖z‖ : ℂ)`, the quadratic factor
`1 - 2 * k * Real.cos (oddCycleAngle n (Complex.arg z) j) + k ^ 2` is nonzero for every
`j : Fin n`. -/
theorem one_sub_two_mul_cos_oddCycleAngle_arg_add_sq_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ≠ (‖z‖ : ℂ)) (j : Fin n) :
    1 - 2 * k * Real.cos (oddCycleAngle n (Complex.arg z) j) + k ^ 2 ≠ 0 := by
  intro hzero
  have hden : oddCycleSumDen k (oddCycleAngle n (Complex.arg z) j) = 0 := by
    rw [oddCycleSumDen_def, hzero, sq, mul_zero]
  have hcos := ((oddCycleSumDen_eq_zero_iff hk).mp hden).2
  exact cos_oddCycleAngle_ne_one hn (Complex.neg_pi_lt_arg z) (Complex.arg_le_pi z)
    (arg_ne_zero_of_ne_norm hz) j hcos

/-- When `1 ≤ n`, `0 < k`, and `z ≠ (‖z‖ : ℂ)`,
`oddCycleSumDen k (oddCycleAngle n (Complex.arg z) j)` is nonzero for every `j : Fin n`. -/
theorem oddCycleSumDen_oddCycleAngle_arg_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ≠ (‖z‖ : ℂ)) (j : Fin n) :
    oddCycleSumDen k (oddCycleAngle n (Complex.arg z) j) ≠ 0 := by
  intro hden
  have hcos := ((oddCycleSumDen_eq_zero_iff hk).mp hden).2
  exact cos_oddCycleAngle_ne_one hn (Complex.neg_pi_lt_arg z) (Complex.arg_le_pi z)
    (arg_ne_zero_of_ne_norm hz) j hcos

/-! ### Hermitian Fourier orthogonality -/

/-- Discrete Hermitian Fourier orthogonality on `Fin n`: for `1 ≤ n`, `θ : ℝ`, and `j l : Fin n`,
setting `ρ m = Complex.exp (oddCycleAngle n θ m * Complex.I)`, the inner product
`∑ u : Fin n, star (ρ j ^ (u : ℕ)) * (ρ l ^ (u : ℕ))` equals `(n : ℂ)` if `j = l` and `0`
otherwise. -/
theorem sum_conj_pow_mul_pow_oddCycleAngle {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (j l : Fin n) :
    let ρ : Fin n → ℂ := fun m ↦ Complex.exp ((oddCycleAngle n θ m : ℂ) * Complex.I)
    ∑ u : Fin n, star (ρ j ^ (u : ℕ)) * (ρ l ^ (u : ℕ)) = if j = l then (n : ℂ) else 0 := by
  intro ρ
  let w : ℂ := star (ρ j) * ρ l
  have hw_term : ∀ u : Fin n, star (ρ j ^ (u : ℕ)) * (ρ l ^ (u : ℕ)) = w ^ (u : ℕ) := by
    intro u
    rw [star_pow, ← mul_pow]
  simp_rw [hw_term, Fin.sum_univ_eq_sum_range (fun u ↦ w ^ u)]
  have hstar_j :
      starRingEnd ℂ (ρ j) = Complex.exp (((-oddCycleAngle n θ j : ℝ) : ℂ) * Complex.I) := by
    dsimp [ρ]
    exact conj_exp_ofReal_mul_I (oddCycleAngle n θ j)
  have hw_exp :
      w = Complex.exp
        ((2 * (Real.pi : ℂ) * (((l : ℤ) - (j : ℤ) : ℤ) : ℂ) / (n : ℂ)) * Complex.I) := by
    dsimp [w]
    rw [hstar_j]
    dsimp [ρ]
    rw [← Complex.exp_add, oddCycleAngle_def, oddCycleAngle_def]
    congr 1
    push_cast
    ring
  split_ifs with hjl
  · subst hjl
    have hw_one : w = 1 := by
      rw [hw_exp]
      simp
    simp [hw_one]
  · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hwn : w ^ n = 1 := by
      rw [hw_exp, ← Complex.exp_nat_mul]
      have harg :
          (n : ℂ) * ((2 * (Real.pi : ℂ) * (((l : ℤ) - (j : ℤ) : ℤ) : ℂ) / (n : ℂ)) *
              Complex.I) =
            (((l : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hn_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((l : ℤ) - (j : ℤ))
    have hw_ne_one : w ≠ 1 := by
      intro hw1
      let α : ℝ := 2 * Real.pi * (((l : ℤ) - (j : ℤ) : ℤ) : ℝ) / (n : ℝ)
      have hw_re : w.re = Real.cos α := by
        rw [hw_exp, ← exp_re_ofReal_mul_I α]
        congr 2
        dsimp [α]
        push_cast
        rfl
      have hcos : Real.cos α = 1 := by
        rw [← hw_re, hw1, Complex.one_re]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hj_lt : (j : ℝ) < n := by exact_mod_cast j.isLt
      have hl_lt : (l : ℝ) < n := by exact_mod_cast l.isLt
      have hα_gt : -(2 * Real.pi) < α := by
        dsimp [α]
        rw [lt_div_iff₀ hn_pos]
        push_cast
        nlinarith [Real.pi_pos]
      have hα_lt : α < 2 * Real.pi := by
        dsimp [α]
        rw [div_lt_iff₀ hn_pos]
        push_cast
        nlinarith [Real.pi_pos]
      have hα_zero : α = 0 := (Real.cos_eq_one_iff_of_lt_of_lt hα_gt hα_lt).mp hcos
      have hnum_zero : (((l : ℤ) - (j : ℤ) : ℤ) : ℝ) = 0 := by
        dsimp [α] at hα_zero
        have h1 : 2 * Real.pi * (((l : ℤ) - (j : ℤ) : ℤ) : ℝ) = 0 :=
          (div_eq_zero_iff.mp hα_zero).resolve_right hn_pos.ne'
        exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      have hint : (l : ℤ) - (j : ℤ) = 0 := by exact_mod_cast hnum_zero
      have hj_eq : (j : ℕ) = (l : ℕ) := by omega
      exact hjl (Fin.ext hj_eq)
    have hgeom := geom_sum_mul w n
    rw [hwn, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne_one)

end Papers.arxiv_2307_05718
