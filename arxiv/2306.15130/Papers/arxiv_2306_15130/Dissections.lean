module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, "New Infinite Families of
   Congruences Modulo Powers of 2 for 2--Regular Partitions with Designated Summands",
   arXiv:2306.15130v1 (2023-06-26), https://arxiv.org/abs/2306.15130 (published in INTEGERS 24
   (2024), Article A16). Original paper copyright (c) 2023 James A. Sellers, licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2306_15130.Defs
public import Papers.arxiv_2306_15130.DesignatedPartitionCompat
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

import PaperLib.NumberTheory.QSeries.TwoDissection

/-!
# Generating-Function $2$-Dissections and $4$-Dissections for $2$-Regular Designated Partitions

Formal power-series $2$-dissections and $4$-dissections of the generating series
`Papers.arxiv_2306_15130.kRegularDesignatedSeries R 2` ($\sum_{n \ge 0} PD_2(n) X^n$) over
arbitrary commutative rings `R`, together with nested dissection composition lemmas and modular
coefficient extraction helpers over `ZMod m`.

## Main declarations

* **Nested and quadratic dissection helpers**:
  * `Papers.arxiv_2306_15130.dissect_dissect`,
    `Papers.arxiv_2306_15130.dissect_four_zero_eq`,
    `Papers.arxiv_2306_15130.dissect_four_one_eq`,
    `Papers.arxiv_2306_15130.dissect_four_two_eq`,
    `Papers.arxiv_2306_15130.dissect_four_three_eq`.
  * `Papers.arxiv_2306_15130.dissect_nsmul`,
    `Papers.arxiv_2306_15130.dissect_natCast_mul`,
    `Papers.arxiv_2306_15130.dissect_two_zero_sq`,
    `Papers.arxiv_2306_15130.dissect_two_one_sq`.
* **$2$-dissections of $\sum_{n \ge 0} PD_2(n) X^n$**:
  * `Papers.arxiv_2306_15130.dissect_two_zero_kRegularDesignatedSeries_two`,
    `Papers.arxiv_2306_15130.dissect_two_zero_kRegularDesignatedSeries_two_mul`,
    `Papers.arxiv_2306_15130.dissect_two_one_kRegularDesignatedSeries_two`,
    `Papers.arxiv_2306_15130.dissect_two_one_kRegularDesignatedSeries_two_mul`.
* **$4$-dissections of $\sum_{n \ge 0} PD_2(n) X^n$**:
  * `Papers.arxiv_2306_15130.dissect_two_zero_kRegularDesignatedSeries_two_two_dissection`,
    `Papers.arxiv_2306_15130.dissect_four_zero_kRegularDesignatedSeries_two`,
    `Papers.arxiv_2306_15130.dissect_four_zero_kRegularDesignatedSeries_two_mul`,
    `Papers.arxiv_2306_15130.dissect_four_one_kRegularDesignatedSeries_two`,
    `Papers.arxiv_2306_15130.dissect_four_one_kRegularDesignatedSeries_two_mul`,
    `Papers.arxiv_2306_15130.dissect_four_two_kRegularDesignatedSeries_two`,
    `Papers.arxiv_2306_15130.dissect_four_two_kRegularDesignatedSeries_two_mul`,
    `Papers.arxiv_2306_15130.dissect_four_three_kRegularDesignatedSeries_two`,
    `Papers.arxiv_2306_15130.dissect_four_three_kRegularDesignatedSeries_two_mul`.
* **Modular congruence extraction helpers over `ZMod m`**:
  * `Papers.arxiv_2306_15130.kRegularDesignatedCount_modEq_zero_of_coeff_zmod`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_modEq_of_coeff_zmod`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_modEq_zero_of_dissect_eq_zero`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_modEq_of_dissect_eq`,
    `Papers.arxiv_2306_15130.coeff_dissect_kRegularDesignatedSeries_eq_zero_of_expand`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2306.15130v1`):

* `\label{2-dissections}`: `dissect_two_zero_kRegularDesignatedSeries_two`,
  `dissect_two_zero_kRegularDesignatedSeries_two_mul`,
  `dissect_two_one_kRegularDesignatedSeries_two`,
  `dissect_two_one_kRegularDesignatedSeries_two_mul`.
* Equation `\label{2n_eqn1}`:
  `dissect_two_zero_kRegularDesignatedSeries_two_two_dissection`.
* `\label{4-dissections}`: `dissect_four_zero_kRegularDesignatedSeries_two`,
  `dissect_four_zero_kRegularDesignatedSeries_two_mul`,
  `dissect_four_one_kRegularDesignatedSeries_two`,
  `dissect_four_one_kRegularDesignatedSeries_two_mul`,
  `dissect_four_two_kRegularDesignatedSeries_two`,
  `dissect_four_two_kRegularDesignatedSeries_two_mul`,
  `dissect_four_three_kRegularDesignatedSeries_two`,
  `dissect_four_three_kRegularDesignatedSeries_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open PowerSeries (X dissect expand pentagonalSeries)
open scoped PowerSeries

namespace Papers.arxiv_2306_15130

/-! ### Nested and Quadratic Dissection Helpers -/

section NestedDissections
variable {R : Type*} [Semiring R]

/-- Iterating formal power-series dissections composes moduli and residue classes via
`dissect m₂ r₂ (dissect m₁ r₁ f) = dissect (m₁ * m₂) (m₁ * r₂ + r₁) f`. -/
theorem dissect_dissect (m₁ m₂ r₁ r₂ : ℕ) (f : R⟦X⟧) :
    dissect m₂ r₂ (dissect m₁ r₁ f) = dissect (m₁ * m₂) (m₁ * r₂ + r₁) f := by
  ext n
  simp only [PowerSeries.coeff_dissect]
  exact congrArg (PowerSeries.coeff · f) (by ring)

/-- The `(4, 0)`-dissection of `f` equals the iterated even `2`-dissection
`dissect 2 0 (dissect 2 0 f)`. -/
theorem dissect_four_zero_eq (f : R⟦X⟧) :
    dissect 4 0 f = dissect 2 0 (dissect 2 0 f) :=
  (dissect_dissect 2 2 0 0 f).symm

/-- The `(4, 1)`-dissection of `f` equals `dissect 2 0 (dissect 2 1 f)`. -/
theorem dissect_four_one_eq (f : R⟦X⟧) :
    dissect 4 1 f = dissect 2 0 (dissect 2 1 f) :=
  (dissect_dissect 2 2 1 0 f).symm

/-- The `(4, 2)`-dissection of `f` equals `dissect 2 1 (dissect 2 0 f)`. -/
theorem dissect_four_two_eq (f : R⟦X⟧) :
    dissect 4 2 f = dissect 2 1 (dissect 2 0 f) :=
  (dissect_dissect 2 2 0 1 f).symm

/-- The `(4, 3)`-dissection of `f` equals the iterated odd `2`-dissection
`dissect 2 1 (dissect 2 1 f)`. -/
theorem dissect_four_three_eq (f : R⟦X⟧) :
    dissect 4 3 f = dissect 2 1 (dissect 2 1 f) :=
  (dissect_dissect 2 2 1 1 f).symm

/-- `PowerSeries.dissect` commutes with natural-number scalar multiplication `n • f`. -/
theorem dissect_nsmul (m r n : ℕ) (f : R⟦X⟧) :
    dissect m r (n • f) = n • dissect m r f := by
  ext k
  simp

/-- `PowerSeries.dissect` commutes with left multiplication by a cast natural number
`(n : R⟦X⟧)`. -/
theorem dissect_natCast_mul (m r n : ℕ) (f : R⟦X⟧) :
    dissect m r ((n : R⟦X⟧) * f) = (n : R⟦X⟧) * dissect m r f := by
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, dissect_nsmul]

end NestedDissections

section QuadraticDissections
variable {R : Type*} [CommRing R]

private lemma sq_eq_expand_two_dissect (f : R⟦X⟧) :
    f ^ 2 =
      expand 2 (NeZero.ne 2) (dissect 2 0 f ^ 2 + X * dissect 2 1 f ^ 2) +
        X * expand 2 (NeZero.ne 2) (2 * (dissect 2 0 f * dissect 2 1 f)) := by
  set g := dissect 2 0 f
  set h := dissect 2 1 f
  have hf : f = expand 2 (NeZero.ne 2) g + X * expand 2 (NeZero.ne 2) h :=
    PowerSeries.eq_expand_two_dissect_add f
  calc f ^ 2
      = (expand 2 (NeZero.ne 2) g + X * expand 2 (NeZero.ne 2) h) ^ 2 := by rw [← hf]
    _ = expand 2 (NeZero.ne 2) g ^ 2 + X ^ 2 * expand 2 (NeZero.ne 2) h ^ 2 +
          X * (expand 2 (NeZero.ne 2) 2 *
            expand 2 (NeZero.ne 2) g * expand 2 (NeZero.ne 2) h) := by
          rw [map_ofNat]; ring
    _ = expand 2 (NeZero.ne 2) (g ^ 2 + X * h ^ 2) +
          X * expand 2 (NeZero.ne 2) (2 * (g * h)) := by
          simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]; ring

/-- Even `2`-dissection component of a square `f ^ 2` over any commutative ring `R`:
`dissect 2 0 (f ^ 2) = dissect 2 0 f ^ 2 + X * dissect 2 1 f ^ 2`. -/
theorem dissect_two_zero_sq (f : R⟦X⟧) :
    dissect 2 0 (f ^ 2) = dissect 2 0 f ^ 2 + X * dissect 2 1 f ^ 2 :=
  PowerSeries.dissect_two_zero_of_eq (sq_eq_expand_two_dissect f)

/-- Odd `2`-dissection component of a square `f ^ 2` over any commutative ring `R`:
`dissect 2 1 (f ^ 2) = 2 * (dissect 2 0 f * dissect 2 1 f)`. -/
theorem dissect_two_one_sq (f : R⟦X⟧) :
    dissect 2 1 (f ^ 2) = 2 * (dissect 2 0 f * dissect 2 1 f) :=
  PowerSeries.dissect_two_one_of_eq (sq_eq_expand_two_dissect f)

end QuadraticDissections

/-! ### Private Unit and Expansion Helpers -/

section PrivateHelpers
variable {R : Type*} [CommRing R]

private lemma isUnit_pent_pow (k : ℕ) : IsUnit (pentagonalSeries R ^ k) :=
  (PowerSeries.isUnit_pentagonalSeries R).pow k

private lemma isUnit_expand_pent_pow {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    IsUnit (expand m hm (pentagonalSeries R) ^ k) :=
  (PowerSeries.isUnit_expand_pentagonalSeries R hm).pow k

private lemma expand_expand_eq {m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0)
    (h : m * n = k) (f : R⟦X⟧) :
    expand m hm (expand n hn f) = expand k hk f := by
  subst h
  exact (PowerSeries.expand_mul m hm n hn f).symm

private lemma eq_mul_ringInverse_of_mul_eq {a b u : R⟦X⟧} (hu : IsUnit u) (h : a * u = b) :
    a = b * Ring.inverse u := by
  rw [← h, mul_assoc, Ring.mul_inverse_cancel u hu, mul_one]

private lemma ringInverse_pow_eq {u : R⟦X⟧} (hu : IsUnit u) (k : ℕ) :
    Ring.inverse u ^ k = Ring.inverse (u ^ k) := by
  refine (hu.pow k).mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ (hu.pow k)]
  calc u ^ k * Ring.inverse u ^ k
      = (u * Ring.inverse u) ^ k := (mul_pow u (Ring.inverse u) k).symm
    _ = 1 := by rw [Ring.mul_inverse_cancel u hu, one_pow]

private lemma mul_ringInverse_sq_eq {n d n₂ d₂ : R⟦X⟧} (hd : IsUnit d)
    (hn : n ^ 2 = n₂) (hdd : d ^ 2 = d₂) :
    (n * Ring.inverse d) ^ 2 = n₂ * Ring.inverse d₂ := by
  rw [mul_pow, ringInverse_pow_eq hd 2, hn, hdd]

private lemma mul_ringInverse_mul_ringInverse_eq {a b d₁ d₂ d n c : R⟦X⟧}
    (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂) (hc : IsUnit c)
    (hd : d * c = d₁ * d₂) (hn : a * b = n * c) :
    a * Ring.inverse d₁ * (b * Ring.inverse d₂) * d = n := by
  refine hc.mul_right_cancel ?_
  calc a * Ring.inverse d₁ * (b * Ring.inverse d₂) * d * c
      = a * b * (d * c) * Ring.inverse d₁ * Ring.inverse d₂ := by ring
    _ = n * c * (d₁ * Ring.inverse d₁) * (d₂ * Ring.inverse d₂) := by rw [hd, hn]; ring
    _ = n * c := by rw [Ring.mul_inverse_cancel _ hd₁, Ring.mul_inverse_cancel _ hd₂]; ring

end PrivateHelpers

/-! ### $2$-Dissections of `kRegularDesignatedSeries R 2` -/

section TwoDissections

private lemma kRegularDesignatedSeries_two_eq_expand_two_mul_inv (R : Type*) [CommRing R] :
    kRegularDesignatedSeries R 2 =
      expand 2 (NeZero.ne 2)
          (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R))) *
        Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) := by
  have hu6 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
    PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 6)
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hu6,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl]
  have hu12 : IsUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R)) :=
    PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 12)
  have hu13 : IsUnit (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
    (PowerSeries.isUnit_pentagonalSeries R).mul
      (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 3))
  refine (hu13.mul hu12).mul_right_cancel ?_
  calc kRegularDesignatedSeries R 2 *
          ((pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))
      = kRegularDesignatedSeries R 2 * pentagonalSeries R *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) := by ring
    _ = expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 :=
          kRegularDesignatedSeries_two_mul_pentagonal R
    _ = expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          (Ring.inverse (expand 12 (NeZero.ne 12) (pentagonalSeries R)) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) *
          (Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
            (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R))) := by
          rw [Ring.inverse_mul_cancel _ hu12, Ring.inverse_mul_cancel _ hu13, mul_one, mul_one]
    _ = expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 12 (NeZero.ne 12) (pentagonalSeries R)) *
          Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
          ((pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) := by ring

/-- Denominator-free even `2`-dissection identity for `2`-regular designated partitions over any
commutative ring `R`:
`dissect 2 0 (kRegularDesignatedSeries R 2) * f_1^2 * f_3^2 * f_{12}^2 = f_4^2 * f_6^4`. -/
theorem dissect_two_zero_kRegularDesignatedSeries_two_mul (R : Type*) [CommRing R] :
    dissect 2 0 (kRegularDesignatedSeries R 2) *
        pentagonalSeries R ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 := by
  rw [kRegularDesignatedSeries_two_eq_expand_two_mul_inv R,
    PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    PowerSeries.dissect_two_zero_inv_pentagonalSeries_mul_expand_three]
  simp only [mul_assoc (_ * Ring.inverse _ * (_ * Ring.inverse _))]
  exact mul_ringInverse_mul_ringInverse_eq
    (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 6))
    ((((isUnit_pent_pow 2).mul (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2))).mul
      (isUnit_expand_pent_pow (NeZero.ne 3) 4)).mul (isUnit_expand_pent_pow (NeZero.ne 12) 2))
    (((PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul
      (isUnit_expand_pent_pow (NeZero.ne 3) 2)).mul
      (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 6)))
    (by ring) (by ring)

/-- Even `2`-dissection of the generating series of `2`-regular designated partitions over any
commutative ring `R`:
`∑_{n ≥ 0} PD_2(2n) X^n = f_4^2 f_6^4 * Ring.inverse (f_1^2 f_3^2 f_{12}^2)`. -/
theorem dissect_two_zero_kRegularDesignatedSeries_two (R : Type*) [CommRing R] :
    dissect 2 0 (kRegularDesignatedSeries R 2) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) := by
  have hu : IsUnit (pentagonalSeries R ^ 2 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) :=
    ((isUnit_pent_pow 2).mul (isUnit_expand_pent_pow (NeZero.ne 3) 2)).mul
      (isUnit_expand_pent_pow (NeZero.ne 12) 2)
  refine eq_mul_ringInverse_of_mul_eq hu ?_
  simpa only [mul_assoc] using dissect_two_zero_kRegularDesignatedSeries_two_mul R

/-- Denominator-free odd `2`-dissection identity for `2`-regular designated partitions over any
commutative ring `R`:
`dissect 2 1 (kRegularDesignatedSeries R 2) * f_1^4 * f_4^2 * f_6^2 = f_2^6 * f_{12}^2`. -/
theorem dissect_two_one_kRegularDesignatedSeries_two_mul (R : Type*) [CommRing R] :
    dissect 2 1 (kRegularDesignatedSeries R 2) *
        pentagonalSeries R ^ 4 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 := by
  rw [kRegularDesignatedSeries_two_eq_expand_two_mul_inv R,
    PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    PowerSeries.dissect_two_one_inv_pentagonalSeries_mul_expand_three]
  simp only [mul_assoc (_ * Ring.inverse _ * (_ * Ring.inverse _))]
  exact mul_ringInverse_mul_ringInverse_eq
    (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 6))
    ((((isUnit_pent_pow 4).mul (isUnit_expand_pent_pow (NeZero.ne 3) 2)).mul
      (isUnit_expand_pent_pow (NeZero.ne 4) 2)).mul
      (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 6)))
    (isUnit_expand_pent_pow (NeZero.ne 3) 2)
    (by ring) (by ring)

/-- Odd `2`-dissection of the generating series of `2`-regular designated partitions over any
commutative ring `R`:
`∑_{n ≥ 0} PD_2(2n + 1) X^n = f_2^6 f_{12}^2 * Ring.inverse (f_1^4 f_4^2 f_6^2)`. -/
theorem dissect_two_one_kRegularDesignatedSeries_two (R : Type*) [CommRing R] :
    dissect 2 1 (kRegularDesignatedSeries R 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 4 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) := by
  have hu : IsUnit (pentagonalSeries R ^ 4 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) :=
    ((isUnit_pent_pow 4).mul (isUnit_expand_pent_pow (NeZero.ne 4) 2)).mul
      (isUnit_expand_pent_pow (NeZero.ne 6) 2)
  refine eq_mul_ringInverse_of_mul_eq hu ?_
  simpa only [mul_assoc] using dissect_two_one_kRegularDesignatedSeries_two_mul R

end TwoDissections

/-! ### $4$-Dissections of `kRegularDesignatedSeries R 2` -/

section FourDissections

private lemma dissect_two_zero_eq_kRegularDesignatedSeries_two_sq (R : Type*) [CommRing R] :
    dissect 2 0 (kRegularDesignatedSeries R 2) = kRegularDesignatedSeries R 2 ^ 2 := by
  have hu : IsUnit (pentagonalSeries R ^ 2 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) :=
    ((isUnit_pent_pow 2).mul (isUnit_expand_pent_pow (NeZero.ne 3) 2)).mul
      (isUnit_expand_pent_pow (NeZero.ne 12) 2)
  refine hu.mul_right_cancel ?_
  calc dissect 2 0 (kRegularDesignatedSeries R 2) *
          (pentagonalSeries R ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)
      = dissect 2 0 (kRegularDesignatedSeries R 2) *
          pentagonalSeries R ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 := by ring
    _ = expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 :=
          dissect_two_zero_kRegularDesignatedSeries_two_mul R
    _ = (expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) ^ 2 := by ring
    _ = (kRegularDesignatedSeries R 2 * pentagonalSeries R *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) ^ 2 := by
          rw [kRegularDesignatedSeries_two_mul_pentagonal R]
    _ = kRegularDesignatedSeries R 2 ^ 2 *
          (pentagonalSeries R ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) := by ring

/-- Denominator-free `(4, 0)`-dissection identity for `2`-regular designated partitions over any
commutative ring `R`:
`dissect 4 0 (kRegularDesignatedSeries R 2) * f_1^8 * f_3^4 * f_4^4 * f_6^4 * f_{12}^4 =
  f_1^4 * f_4^8 * f_6^{12} + X * (f_2^{12} * f_3^4 * f_{12}^8)`. -/
theorem dissect_four_zero_kRegularDesignatedSeries_two_mul (R : Type*) [CommRing R] :
    dissect 4 0 (kRegularDesignatedSeries R 2) *
        pentagonalSeries R ^ 8 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 =
      pentagonalSeries R ^ 4 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 8 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 12 +
        X * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 12 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 8) := by
  rw [dissect_four_zero_eq, dissect_two_zero_eq_kRegularDesignatedSeries_two_sq,
    dissect_two_zero_sq]
  have h0 := congrArg (· ^ 2) (dissect_two_zero_kRegularDesignatedSeries_two_mul R)
  have h1 := congrArg (· ^ 2) (dissect_two_one_kRegularDesignatedSeries_two_mul R)
  set g0 := dissect 2 0 (kRegularDesignatedSeries R 2)
  set g1 := dissect 2 1 (kRegularDesignatedSeries R 2)
  calc (g0 ^ 2 + X * g1 ^ 2) *
          pentagonalSeries R ^ 8 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4
      = (g0 * pentagonalSeries R ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) ^ 2 *
          (pentagonalSeries R ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4) +
        X * ((g1 * pentagonalSeries R ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) ^ 2 *
          (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4)) := by ring
    _ = (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4) ^ 2 *
          (pentagonalSeries R ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4) +
        X * ((expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) ^ 2 *
          (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4)) := by rw [h0, h1]
    _ = pentagonalSeries R ^ 4 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 8 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 12 +
        X * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 12 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 8) := by ring

/-- `(4, 0)`-dissection of the generating series of `2`-regular designated partitions over any
commutative ring `R`:
`∑_{n ≥ 0} PD_2(4n) X^n = f_4^4 f_6^8 / (f_1^4 f_3^4 f_{12}^4) +
  X * f_2^{12} f_{12}^4 / (f_1^8 f_4^4 f_6^4)`. -/
theorem dissect_four_zero_kRegularDesignatedSeries_two (R : Type*) [CommRing R] :
    dissect 4 0 (kRegularDesignatedSeries R 2) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 8 *
          Ring.inverse (pentagonalSeries R ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4) +
        X * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 12 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
          Ring.inverse (pentagonalSeries R ^ 8 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4)) := by
  rw [dissect_four_zero_eq, dissect_two_zero_eq_kRegularDesignatedSeries_two_sq,
    dissect_two_zero_sq, dissect_two_zero_kRegularDesignatedSeries_two,
    dissect_two_one_kRegularDesignatedSeries_two]
  congr 1
  · exact mul_ringInverse_sq_eq
      (((isUnit_pent_pow 2).mul (isUnit_expand_pent_pow (NeZero.ne 3) 2)).mul
        (isUnit_expand_pent_pow (NeZero.ne 12) 2))
      (by ring) (by ring)
  · congr 1
    exact mul_ringInverse_sq_eq
      (((isUnit_pent_pow 4).mul (isUnit_expand_pent_pow (NeZero.ne 4) 2)).mul
        (isUnit_expand_pent_pow (NeZero.ne 6) 2))
      (by ring) (by ring)

/-- Denominator-free `(4, 2)`-dissection identity for `2`-regular designated partitions over any
commutative ring `R`:
`dissect 4 2 (kRegularDesignatedSeries R 2) * f_1^6 * f_3^2 = 2 * (f_2^6 * f_6^2)`. -/
theorem dissect_four_two_kRegularDesignatedSeries_two_mul (R : Type*) [CommRing R] :
    dissect 4 2 (kRegularDesignatedSeries R 2) *
        pentagonalSeries R ^ 6 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) := by
  rw [dissect_four_two_eq, dissect_two_zero_eq_kRegularDesignatedSeries_two_sq, dissect_two_one_sq]
  set g0 := dissect 2 0 (kRegularDesignatedSeries R 2)
  set g1 := dissect 2 1 (kRegularDesignatedSeries R 2)
  have huc : IsUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) :=
    ((isUnit_expand_pent_pow (NeZero.ne 4) 2).mul
      (isUnit_expand_pent_pow (NeZero.ne 6) 2)).mul
      (isUnit_expand_pent_pow (NeZero.ne 12) 2)
  refine huc.mul_right_cancel ?_
  calc 2 * (g0 * g1) * pentagonalSeries R ^ 6 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)
      = 2 * ((g0 * pentagonalSeries R ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) *
          (g1 * pentagonalSeries R ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2)) := by ring
    _ = 2 * ((expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)) := by
          rw [dissect_two_zero_kRegularDesignatedSeries_two_mul R,
            dissect_two_one_kRegularDesignatedSeries_two_mul R]
    _ = 2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) *
          (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) := by ring

/-- `(4, 2)`-dissection of the generating series of `2`-regular designated partitions over any
commutative ring `R`:
`∑_{n ≥ 0} PD_2(4n + 2) X^n = 2 * (f_2^6 f_6^2 * Ring.inverse (f_1^6 f_3^2))`. -/
theorem dissect_four_two_kRegularDesignatedSeries_two (R : Type*) [CommRing R] :
    dissect 4 2 (kRegularDesignatedSeries R 2) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 6 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2)) := by
  have hu : IsUnit (pentagonalSeries R ^ 6 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2) :=
    (isUnit_pent_pow 6).mul (isUnit_expand_pent_pow (NeZero.ne 3) 2)
  rw [← mul_assoc 2]
  refine eq_mul_ringInverse_of_mul_eq hu ?_
  simpa only [mul_assoc] using dissect_four_two_kRegularDesignatedSeries_two_mul R

/-- Expanded `2`-dissection of `∑_{n ≥ 0} PD_2(2n) X^n` separating powers of `X^2` and odd powers
of `X` over any commutative ring `R`. -/
theorem dissect_two_zero_kRegularDesignatedSeries_two_two_dissection (R : Type*) [CommRing R] :
    dissect 2 0 (kRegularDesignatedSeries R 2) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 8 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
            expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 4) +
        2 * (X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2))) +
        X ^ 2 * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 12 *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 8 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4)) := by
  have hdecomp := PowerSeries.eq_expand_two_dissect_add (dissect 2 0 (kRegularDesignatedSeries R 2))
  rw [← dissect_four_zero_eq, ← dissect_four_two_eq,
    dissect_four_zero_kRegularDesignatedSeries_two,
    dissect_four_two_kRegularDesignatedSeries_two] at hdecomp
  have hd1 : IsUnit (pentagonalSeries R ^ 4 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4) :=
    ((isUnit_pent_pow 4).mul (isUnit_expand_pent_pow (NeZero.ne 3) 4)).mul
      (isUnit_expand_pent_pow (NeZero.ne 12) 4)
  have hd2 : IsUnit (pentagonalSeries R ^ 8 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4) :=
    ((isUnit_pent_pow 8).mul (isUnit_expand_pent_pow (NeZero.ne 4) 4)).mul
      (isUnit_expand_pent_pow (NeZero.ne 6) 4)
  have hd3 : IsUnit (pentagonalSeries R ^ 6 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2) :=
    (isUnit_pent_pow 6).mul (isUnit_expand_pent_pow (NeZero.ne 3) 2)
  simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hd1,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hd2,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hd3,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl] at hdecomp
  rw [hdecomp]
  ring

private lemma dissect_two_one_kRegularDesignatedSeries_two_eq_expand_two_mul_inv
    (R : Type*) [CommRing R] :
    dissect 2 1 (kRegularDesignatedSeries R 2) =
      expand 2 (NeZero.ne 2)
          (pentagonalSeries R ^ 6 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
              expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2)) *
        Ring.inverse (pentagonalSeries R ^ 4) := by
  have hu23 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2) :=
    (isUnit_expand_pent_pow (NeZero.ne 2) 2).mul (isUnit_expand_pent_pow (NeZero.ne 3) 2)
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hu23,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl]
  have hu46 : IsUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) :=
    (isUnit_expand_pent_pow (NeZero.ne 4) 2).mul (isUnit_expand_pent_pow (NeZero.ne 6) 2)
  have hu1 : IsUnit (pentagonalSeries R ^ 4) := isUnit_pent_pow 4
  refine (hu1.mul hu46).mul_right_cancel ?_
  calc dissect 2 1 (kRegularDesignatedSeries R 2) *
          (pentagonalSeries R ^ 4 *
            (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
              expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2))
      = dissect 2 1 (kRegularDesignatedSeries R 2) *
          pentagonalSeries R ^ 4 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 :=
          dissect_two_one_kRegularDesignatedSeries_two_mul R
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          (Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
              expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) *
            (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
              expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2)) *
          (Ring.inverse (pentagonalSeries R ^ 4) * pentagonalSeries R ^ 4) := by
          rw [Ring.inverse_mul_cancel _ hu46, Ring.inverse_mul_cancel _ hu1, mul_one, mul_one]
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) *
          Ring.inverse (pentagonalSeries R ^ 4) *
          (pentagonalSeries R ^ 4 *
            (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
              expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2)) := by ring

/-- Denominator-free `(4, 1)`-dissection identity for `2`-regular designated partitions over any
commutative ring `R`:
`dissect 4 1 (kRegularDesignatedSeries R 2) * f_1^8 * f_3^2 * f_4^4 = f_2^{12} * f_6^2`. -/
theorem dissect_four_one_kRegularDesignatedSeries_two_mul (R : Type*) [CommRing R] :
    dissect 4 1 (kRegularDesignatedSeries R 2) *
        pentagonalSeries R ^ 8 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 12 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
  rw [dissect_four_one_eq, dissect_two_one_kRegularDesignatedSeries_two_eq_expand_two_mul_inv R,
    PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    PowerSeries.dissect_two_zero_inv_pentagonalSeries_pow_four]
  simp only [mul_assoc (_ * Ring.inverse _ * (_ * Ring.inverse _))]
  exact mul_ringInverse_mul_ringInverse_eq
    ((isUnit_expand_pent_pow (NeZero.ne 2) 2).mul (isUnit_expand_pent_pow (NeZero.ne 3) 2))
    ((isUnit_pent_pow 14).mul (isUnit_expand_pent_pow (NeZero.ne 4) 4))
    ((isUnit_pent_pow 6).mul (isUnit_expand_pent_pow (NeZero.ne 2) 2))
    (by ring) (by ring)

/-- `(4, 1)`-dissection of the generating series of `2`-regular designated partitions over any
commutative ring `R`:
`∑_{n ≥ 0} PD_2(4n + 1) X^n = f_2^{12} f_6^2 * Ring.inverse (f_1^8 f_3^2 f_4^4)`. -/
theorem dissect_four_one_kRegularDesignatedSeries_two (R : Type*) [CommRing R] :
    dissect 4 1 (kRegularDesignatedSeries R 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 12 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 8 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4) := by
  have hu : IsUnit (pentagonalSeries R ^ 8 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4) :=
    ((isUnit_pent_pow 8).mul (isUnit_expand_pent_pow (NeZero.ne 3) 2)).mul
      (isUnit_expand_pent_pow (NeZero.ne 4) 4)
  refine eq_mul_ringInverse_of_mul_eq hu ?_
  simpa only [mul_assoc] using dissect_four_one_kRegularDesignatedSeries_two_mul R

/-- Denominator-free `(4, 3)`-dissection identity for `2`-regular designated partitions over any
commutative ring `R`:
`dissect 4 3 (kRegularDesignatedSeries R 2) * f_1^4 * f_3^2 = 4 * (f_4^4 * f_6^2)`. -/
theorem dissect_four_three_kRegularDesignatedSeries_two_mul (R : Type*) [CommRing R] :
    dissect 4 3 (kRegularDesignatedSeries R 2) *
        pentagonalSeries R ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 =
      4 * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) := by
  rw [dissect_four_three_eq, dissect_two_one_kRegularDesignatedSeries_two_eq_expand_two_mul_inv R,
    PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_four, nsmul_eq_mul, Nat.cast_ofNat,
    ← mul_assoc 4, mul_assoc (_ * Ring.inverse _ * (_ * Ring.inverse _))]
  exact mul_ringInverse_mul_ringInverse_eq
    ((isUnit_expand_pent_pow (NeZero.ne 2) 2).mul (isUnit_expand_pent_pow (NeZero.ne 3) 2))
    (isUnit_pent_pow 10)
    ((isUnit_pent_pow 6).mul (isUnit_expand_pent_pow (NeZero.ne 2) 2))
    (by ring) (by ring)

/-- `(4, 3)`-dissection of the generating series of `2`-regular designated partitions over any
commutative ring `R`:
`∑_{n ≥ 0} PD_2(4n + 3) X^n = 4 * (f_4^4 f_6^2 * Ring.inverse (f_1^4 f_3^2))`. -/
theorem dissect_four_three_kRegularDesignatedSeries_two (R : Type*) [CommRing R] :
    dissect 4 3 (kRegularDesignatedSeries R 2) =
      4 * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2)) := by
  have hu : IsUnit (pentagonalSeries R ^ 4 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2) :=
    (isUnit_pent_pow 4).mul (isUnit_expand_pent_pow (NeZero.ne 3) 2)
  rw [← mul_assoc 4]
  refine eq_mul_ringInverse_of_mul_eq hu ?_
  simpa only [mul_assoc] using dissect_four_three_kRegularDesignatedSeries_two_mul R

end FourDissections

/-! ### Modular Coefficient and Dissection Congruence Helpers -/

section CongruenceHelpers

/-- Vanishing of the `n`-th coefficient of `kRegularDesignatedSeries (ZMod m) k` implies
`PD_k(n) ≡ 0 [MOD m]`. -/
theorem kRegularDesignatedCount_modEq_zero_of_coeff_zmod {k m n : ℕ}
    (h : PowerSeries.coeff n (kRegularDesignatedSeries (ZMod m) k) = 0) :
    kRegularDesignatedCount k n ≡ 0 [MOD m] := by
  rw [coeff_kRegularDesignatedSeries, ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff] at h
  exact h

/-- Equality of the `a`-th and `b`-th coefficients of `kRegularDesignatedSeries (ZMod m) k`
implies `PD_k(a) ≡ PD_k(b) [MOD m]`. -/
theorem kRegularDesignatedCount_modEq_of_coeff_zmod {k m a b : ℕ}
    (h : PowerSeries.coeff a (kRegularDesignatedSeries (ZMod m) k) =
      PowerSeries.coeff b (kRegularDesignatedSeries (ZMod m) k)) :
    kRegularDesignatedCount k a ≡ kRegularDesignatedCount k b [MOD m] := by
  rw [coeff_kRegularDesignatedSeries, coeff_kRegularDesignatedSeries,
    ZMod.natCast_eq_natCast_iff] at h
  exact h

/-- If the `(d, r)`-dissection of `kRegularDesignatedSeries (ZMod m) k` vanishes identically, then
`PD_k(d * n + r) ≡ 0 [MOD m]` for every `n : ℕ`. -/
theorem kRegularDesignatedCount_modEq_zero_of_dissect_eq_zero {k m d r : ℕ}
    (h : dissect d r (kRegularDesignatedSeries (ZMod m) k) = 0) (n : ℕ) :
    kRegularDesignatedCount k (d * n + r) ≡ 0 [MOD m] := by
  apply kRegularDesignatedCount_modEq_zero_of_coeff_zmod
  have hc := congrArg (PowerSeries.coeff n) h
  simpa only [PowerSeries.coeff_dissect, map_zero] using hc

/-- If two dissections `(d₁, r₁)` and `(d₂, r₂)` of `kRegularDesignatedSeries (ZMod m) k` are equal,
then `PD_k(d₁ * n + r₁) ≡ PD_k(d₂ * n + r₂) [MOD m]` for every `n : ℕ`. -/
theorem kRegularDesignatedCount_modEq_of_dissect_eq {k m d₁ r₁ d₂ r₂ : ℕ}
    (h : dissect d₁ r₁ (kRegularDesignatedSeries (ZMod m) k) =
      dissect d₂ r₂ (kRegularDesignatedSeries (ZMod m) k))
    (n : ℕ) :
    kRegularDesignatedCount k (d₁ * n + r₁) ≡
      kRegularDesignatedCount k (d₂ * n + r₂) [MOD m] := by
  apply kRegularDesignatedCount_modEq_of_coeff_zmod
  have hc := congrArg (PowerSeries.coeff n) h
  simpa only [PowerSeries.coeff_dissect] using hc

/-- Whenever the `(d, r)`-dissection of `kRegularDesignatedSeries (ZMod m) k` is an `s`-expansion
`expand s hs g` (`s ≠ 0`), every arithmetic progression `d * (s * n + t) + r` with `0 < t < s`
satisfies `PD_k(d * (s * n + t) + r) ≡ 0 [MOD m]`. -/
theorem coeff_dissect_kRegularDesignatedSeries_eq_zero_of_expand {k m d r s t : ℕ}
    (hs : s ≠ 0) (ht : 0 < t) (hts : t < s) {g : (ZMod m)⟦X⟧}
    (h : dissect d r (kRegularDesignatedSeries (ZMod m) k) = expand s hs g)
    (n : ℕ) :
    kRegularDesignatedCount k (d * (s * n + t) + r) ≡ 0 [MOD m] := by
  apply kRegularDesignatedCount_modEq_zero_of_coeff_zmod
  have hc := congrArg (PowerSeries.coeff (s * n + t)) h
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_expand_of_not_dvd s hs g] at hc
  · exact hc
  · intro hdvd
    have hmod : (s * n + t) % s = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hts] at hmod
    omega

end CongruenceHelpers

end Papers.arxiv_2306_15130
