module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Robson da Silva, James A.
   Sellers, "Elementary Proofs of Arithmetic Properties for Schur-Type Overpartitions Modulo
   Small Powers of 2", arXiv:2308.06425v1, https://arxiv.org/abs/2308.06425. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06425.Dissections

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Internal Congruences Modulo $8$ for Schur-Type Overpartitions

Section 5 of Chern–da Silva–Sellers (`arXiv:2308.06425v1`, `main.tex` lines 551–605), proving
internal congruences modulo $8$ for the Schur-type overpartition counting function $S(n)$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_06425.dissect_sixteen_eleven_schurSeries_zmod8`: generating function of
  $S(16n+11)$ modulo $8$.
* `Papers.arxiv_2308_06425.dissect_sixtyfour_fiftynine_schurSeries_zmod8`: generating function
  of $S(64n+59)$ modulo $8$.
* `Papers.arxiv_2308_06425.dissect_sixtyfour_fortythree_schurSeries_zmod8`: generating function
  of $S(64n+43)$ modulo $8$.
* `Papers.arxiv_2308_06425.dissect_sixteen_fifteen_schurSeries_zmod8`: generating function of
  $S(16n+15)$ modulo $8$.
* `Papers.arxiv_2308_06425.schurCount_internal_mod8_43`:
  $S(64n+43) \equiv S(16n+11) \pmod{8}$.
* `Papers.arxiv_2308_06425.schurCount_internal_mod8_59`:
  $S(64n+59) \equiv S(16n+15) \pmod{8}$.
* `Papers.arxiv_2308_06425.theorem_internal_8`: combined statement of Theorem 12.

## Source correspondence

Section 5 (`arXiv:2308.06425v1`, `main.tex` lines 551–605): Theorem 12 and equations
`\eqref{eq1.6.1}`–`\eqref{eq1.6.4}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06425

open PowerSeries (X dissect expand pentagonalSeries)
open scoped PowerSeries

/-! ### 1. Local Algebraic, Dissection, and Frobenius Helpers -/

section Helpers

private lemma dissect_add {R : Type*} [CommRing R] (m r : ℕ) (a b : R⟦X⟧) :
    dissect m r (a + b) = dissect m r a + dissect m r b := by
  ext n
  simp [PowerSeries.coeff_dissect]

private lemma dissect_neg {R : Type*} [CommRing R] (m r : ℕ) (a : R⟦X⟧) :
    dissect m r (-a) = -dissect m r a := by
  ext n
  simp [PowerSeries.coeff_dissect]

private lemma dissect_nsmul {R : Type*} [CommRing R] (m r k : ℕ) (a : R⟦X⟧) :
    dissect m r (k • a) = k • dissect m r a := by
  ext n
  simp [PowerSeries.coeff_dissect]

private lemma eta_frac_eq {R : Type*} [CommRing R] {n₁ d₁ n₂ d₂ : R⟦X⟧}
    (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂) (h : n₁ * d₂ = n₂ * d₁) :
    n₁ * Ring.inverse d₁ = n₂ * Ring.inverse d₂ := by
  refine (hd₁.mul hd₂).mul_right_cancel ?_
  calc
    n₁ * Ring.inverse d₁ * (d₁ * d₂) = n₁ * (Ring.inverse d₁ * d₁) * d₂ := by ring
    _ = n₁ * d₂ := by rw [Ring.inverse_mul_cancel _ hd₁, mul_one]
    _ = n₂ * d₁ := h
    _ = n₂ * (Ring.inverse d₂ * d₂) * d₁ := by rw [Ring.inverse_mul_cancel _ hd₂, mul_one]
    _ = n₂ * Ring.inverse d₂ * (d₁ * d₂) := by ring

private lemma eta_frac_mul_eq {R : Type*} [CommRing R] {n₁ d₁ n₂ d₂ n d : R⟦X⟧}
    (hd : IsUnit (d₁ * d₂ * d)) (h : n₁ * n₂ * d = n * d₁ * d₂) :
    (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) = n * Ring.inverse d := by
  rcases IsUnit.mul_iff.mp hd with ⟨hd12, hd'⟩
  rcases IsUnit.mul_iff.mp hd12 with ⟨hd₁, hd₂⟩
  rw [show (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) =
      (n₁ * n₂) * Ring.inverse (d₁ * d₂) by
    rw [ringInverse_mul_of_isUnit hd₁ hd₂]; ring]
  exact eta_frac_eq hd12 hd' (by linear_combination h)

private lemma eta_frac_eq_of_mul {R : Type*} [CommRing R] {n₁ d₁ n₂ : R⟦X⟧}
    (hd₁ : IsUnit d₁) (h : n₁ = n₂ * d₁) :
    n₁ * Ring.inverse d₁ = n₂ := by
  rw [h, mul_assoc, Ring.mul_inverse_cancel _ hd₁, mul_one]

private lemma eight_nsmul_zmod8 (g : (ZMod 8)⟦X⟧) : (8 : ℕ) • g = 0 := by
  ext n
  rw [map_nsmul, map_zero, nsmul_eq_mul, show ((8 : ℕ) : ZMod 8) = 0 by decide, zero_mul]

private lemma neg_two_nsmul_zmod8 (g : (ZMod 8)⟦X⟧) : -((2 : ℕ) • g) = (6 : ℕ) • g := by
  ext n
  rw [map_neg, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ← neg_mul]
  congr 1

private lemma expand_two_f2 {R : Type*} [CommRing R] :
    expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl _

private lemma expand_two_f3 {R : Type*} [CommRing R] :
    expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) (pentagonalSeries R)) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl _

private lemma expand_two_f4 {R : Type*} [CommRing R] :
    expand 2 (NeZero.ne 2) (expand 4 (NeZero.ne 4) (pentagonalSeries R)) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl _

private lemma expand_two_f6 {R : Type*} [CommRing R] :
    expand 2 (NeZero.ne 2) (expand 6 (NeZero.ne 6) (pentagonalSeries R)) =
      expand 12 (NeZero.ne 12) (pentagonalSeries R) :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl _

private lemma expand_two_f12 {R : Type*} [CommRing R] :
    expand 2 (NeZero.ne 2) (expand 12 (NeZero.ne 12) (pentagonalSeries R)) =
      expand 24 (NeZero.ne 24) (pentagonalSeries R) :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl _

private lemma f1_pow_eight_zmod8 :
    pentagonalSeries (ZMod 8) ^ 8 = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4 := by
  have h := PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (m := 1) (NeZero.ne 1) 1
  simpa only [PowerSeries.expand_one, AlgHom.id_apply, mul_one] using h

private lemma f2_pow_eight_zmod8 :
    expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 8 =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (m := 2) (NeZero.ne 2) 1

private lemma f3_pow_eight_zmod8 :
    expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 8 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (m := 3) (NeZero.ne 3) 1

private lemma f1_pow_eight_zmod4 :
    pentagonalSeries (ZMod 4) ^ 8 = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 4 := by
  have h := PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (m := 1) (NeZero.ne 1) 2
  simpa only [PowerSeries.expand_one, AlgHom.id_apply, mul_one] using h

private lemma f2_pow_four_zmod4 :
    expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 4 =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (m := 2) (NeZero.ne 2) 1

private lemma f3_pow_eight_zmod4 :
    expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 8 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 4 := by
  simpa only using PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (m := 3) (NeZero.ne 3) 2

private lemma f6_pow_four_zmod4 :
    expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 4 =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (m := 6) (NeZero.ne 6) 1

private lemma f12_pow_four_zmod4 :
    expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 4 =
      expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (m := 12) (NeZero.ne 12) 1

private lemma f1_sq_zmod2 :
    pentagonalSeries (ZMod 2) ^ 2 = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) := by
  have h := PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 1) (NeZero.ne 1) 1
  simpa only [PowerSeries.expand_one, AlgHom.id_apply, mul_one, pow_one] using h

private lemma f2_sq_zmod2 :
    expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2 =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) := by
  simpa only [mul_one, pow_one] using
    PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 2) (NeZero.ne 2) 1

private lemma f3_sq_zmod2 :
    expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 2 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) := by
  simpa only [mul_one, pow_one] using
    PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 3) (NeZero.ne 3) 1

private lemma f6_sq_zmod2 :
    expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2 =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) := by
  simpa only [mul_one, pow_one] using
    PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 6) (NeZero.ne 6) 1

private lemma f12_sq_zmod2 :
    expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 2 =
      expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 2)) := by
  simpa only [mul_one, pow_one] using
    PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 12) (NeZero.ne 12) 1

end Helpers

/-! ### 2. Generating-Function Congruences Modulo $8$ -/

section GeneratingFunctionsMod8

local notation "f₁" => pentagonalSeries (ZMod 8)
local notation "f₂" => expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))
local notation "f₃" => expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))
local notation "f₄" => expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8))
local notation "f₆" => expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8))
local notation "f₈" => expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8))
local notation "f₁₂" => expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8))
local notation "f₂₄" => expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8))

private lemma dissect_eight_three_schurSeries_zmod8 :
    dissect 8 3 (schurSeries (ZMod 8)) =
      expand 2 (NeZero.ne 2) (f₆ ^ 5 * Ring.inverse (f₁ * f₃ * f₁₂ ^ 2)) * (f₁ * f₃) := by
  rw [dissect_eight_three_schurSeries, eight_nsmul_zmod8, add_zero]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_two_f3, expand_two_f6, expand_two_f12]
  rw [show f₁₂ ^ 5 * Ring.inverse (f₂ * f₆ * f₂₄ ^ 2) * (f₁ * f₃) =
      (f₁ * f₃ * f₁₂ ^ 5) * Ring.inverse (f₂ * f₆ * f₂₄ ^ 2) by ring]
  refine eta_frac_eq
    (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
    (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) ?_
  calc
    f₂ ^ 11 * f₆ ^ 3 * f₁₂ ^ 5 * (f₂ * f₆ * f₂₄ ^ 2)
        = f₂ ^ 4 * f₆ ^ 4 * f₂ ^ 8 * f₁₂ ^ 5 * f₂₄ ^ 2 := by ring
    _ = f₁ ^ 8 * f₃ ^ 8 * f₄ ^ 4 * f₁₂ ^ 5 * f₂₄ ^ 2 := by
        rw [f1_pow_eight_zmod8, f2_pow_eight_zmod8, f3_pow_eight_zmod8]
    _ = f₁ * f₃ * f₁₂ ^ 5 * (f₁ ^ 7 * f₃ ^ 7 * f₄ ^ 4 * f₂₄ ^ 2) := by ring

/-- Modulo-$8$ generating-function dissection for $S(16n+11)$:
$$\sum_{n=0}^{\infty} S(16n+11)\, q^n \equiv -\frac{f_2^4 f_6^3}{f_1^2 f_4^2} \pmod{8}.$$ -/
theorem dissect_sixteen_eleven_schurSeries_zmod8 :
    dissect 16 11 (schurSeries (ZMod 8)) =
      -(expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 8) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2)) := by
  rw [show dissect 16 11 (schurSeries (ZMod 8)) =
      dissect 2 1 (dissect 8 3 (schurSeries (ZMod 8))) by rw [dissect_dissect]]
  rw [dissect_eight_three_schurSeries_zmod8, dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_one_pentagonalSeries_mul_expand_three, mul_neg, neg_inj]
  exact eta_frac_mul_eq
    (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
    (by ring)

private lemma dissect_sixteen_eleven_split_zmod8 :
    dissect 16 11 (schurSeries (ZMod 8)) =
      -(expand 2 (NeZero.ne 2) (f₁ ^ 4 * f₃ ^ 3 * Ring.inverse (f₂ ^ 2)) *
        Ring.inverse (f₁ ^ 2)) := by
  rw [dissect_sixteen_eleven_schurSeries_zmod8, neg_inj]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
    PowerSeries.isUnit_expand_pentagonalSeries, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, expand_two_f2, expand_two_f3]
  rw [show f₂ ^ 4 * f₆ ^ 3 * Ring.inverse (f₄ ^ 2) * Ring.inverse (f₁ ^ 2) =
      (f₂ ^ 4 * f₆ ^ 3 * Ring.inverse (f₄ ^ 2)) * (1 * Ring.inverse (f₁ ^ 2)) by ring]
  exact (eta_frac_mul_eq
    (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
    (by ring)).symm

private lemma dissect_thirtytwo_twentyseven_schurSeries_zmod8 :
    dissect 32 27 (schurSeries (ZMod 8)) =
      (6 : ℕ) • (expand 2 (NeZero.ne 2) (f₄ ^ 2 * Ring.inverse f₂) *
        (f₃ ^ 3 * Ring.inverse f₁)) := by
  rw [show dissect 32 27 (schurSeries (ZMod 8)) =
      dissect 2 1 (dissect 16 11 (schurSeries (ZMod 8))) by rw [dissect_dissect]]
  rw [dissect_sixteen_eleven_split_zmod8, dissect_neg, dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_one_inv_pentagonalSeries_sq, mul_smul_comm, neg_two_nsmul_zmod8]
  refine congrArg ((6 : ℕ) • ·) ?_
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
    PowerSeries.isUnit_expand_pentagonalSeries, expand_two_f2, expand_two_f4]
  have h1 :
      (f₁ ^ 4 * f₃ ^ 3 * Ring.inverse (f₂ ^ 2)) *
          (f₂ ^ 2 * f₈ ^ 2 * Ring.inverse (f₁ ^ 5 * f₄)) =
        f₃ ^ 3 * f₈ ^ 2 * Ring.inverse (f₁ * f₄) :=
    eta_frac_mul_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)
  have h2 :
      (f₈ ^ 2 * Ring.inverse f₄) * (f₃ ^ 3 * Ring.inverse f₁) =
        f₃ ^ 3 * f₈ ^ 2 * Ring.inverse (f₁ * f₄) :=
    eta_frac_mul_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)
  rw [h1, h2]

private lemma dissect_thirtytwo_eleven_schurSeries_zmod8 :
    dissect 32 11 (schurSeries (ZMod 8)) =
      -(expand 2 (NeZero.ne 2) (f₂ ^ 5 * Ring.inverse (f₁ ^ 2 * f₄ ^ 2)) *
        (f₃ ^ 3 * Ring.inverse f₁)) := by
  rw [show dissect 32 11 (schurSeries (ZMod 8)) =
      dissect 2 0 (dissect 16 11 (schurSeries (ZMod 8))) by rw [dissect_dissect]]
  rw [dissect_sixteen_eleven_split_zmod8, dissect_neg, dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_zero_inv_pentagonalSeries_sq, neg_inj]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_two_f2, expand_two_f4]
  have h1 :
      (f₁ ^ 4 * f₃ ^ 3 * Ring.inverse (f₂ ^ 2)) * (f₄ ^ 5 * Ring.inverse (f₁ ^ 5 * f₈ ^ 2)) =
        f₃ ^ 3 * f₄ ^ 5 * Ring.inverse (f₁ * f₂ ^ 2 * f₈ ^ 2) :=
    eta_frac_mul_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)
  have h2 :
      (f₄ ^ 5 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2)) * (f₃ ^ 3 * Ring.inverse f₁) =
        f₃ ^ 3 * f₄ ^ 5 * Ring.inverse (f₁ * f₂ ^ 2 * f₈ ^ 2) :=
    eta_frac_mul_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)
  rw [h1, h2]

/-- Modulo-$8$ generating-function dissection for $S(64n+59)$:
$$\sum_{n=0}^{\infty} S(64n+59)\, q^n \equiv 6 f_2^2 f_6^3 \pmod{8}.$$ -/
theorem dissect_sixtyfour_fiftynine_schurSeries_zmod8 :
    dissect 64 59 (schurSeries (ZMod 8)) =
      (6 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 3) := by
  rw [show dissect 64 59 (schurSeries (ZMod 8)) =
      dissect 2 1 (dissect 32 27 (schurSeries (ZMod 8))) by rw [dissect_dissect]]
  rw [dissect_thirtytwo_twentyseven_schurSeries_zmod8, dissect_nsmul,
    dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_one_expand_three_cube_mul_inv_pentagonalSeries]
  have hmul :
      (f₄ ^ 2 * Ring.inverse f₂) * (f₆ ^ 3 * Ring.inverse f₂) =
        f₄ ^ 2 * f₆ ^ 3 * Ring.inverse (f₂ ^ 2) :=
    eta_frac_mul_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  rw [hmul,
    show (6 : ℕ) • (f₄ ^ 2 * f₆ ^ 3 * Ring.inverse (f₂ ^ 2)) =
      (3 : ℕ) • ((2 : ℕ) • (f₄ ^ 2 * f₆ ^ 3 * Ring.inverse (f₂ ^ 2))) by rw [← mul_nsmul],
    show (6 : ℕ) • (f₂ ^ 2 * f₆ ^ 3) =
      (3 : ℕ) • ((2 : ℕ) • (f₂ ^ 2 * f₆ ^ 3)) by rw [← mul_nsmul]]
  refine congrArg ((3 : ℕ) • ·) (PowerSeries.two_nsmul_eq_of_map_zmod4_zmod8 ?_)
  simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit,
    PowerSeries.isUnit_expand_pentagonalSeries, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  refine eta_frac_eq_of_mul (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) ?_
  rw [← f2_pow_four_zmod4]
  ring

/-- Modulo-$8$ generating-function dissection for $S(64n+43)$:
$$\sum_{n=0}^{\infty} S(64n+43)\, q^n \equiv -\frac{f_2^4 f_6^3}{f_1^2 f_4^2} \pmod{8}.$$ -/
theorem dissect_sixtyfour_fortythree_schurSeries_zmod8 :
    dissect 64 43 (schurSeries (ZMod 8)) =
      -(expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 8) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2)) := by
  rw [show dissect 64 43 (schurSeries (ZMod 8)) =
      dissect 2 1 (dissect 32 11 (schurSeries (ZMod 8))) by rw [dissect_dissect]]
  rw [dissect_thirtytwo_eleven_schurSeries_zmod8, dissect_neg,
    dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_one_expand_three_cube_mul_inv_pentagonalSeries, neg_inj]
  exact eta_frac_mul_eq
    (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
    (by ring)

private lemma zmod2_eight_seven_first :
    expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 3 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 5 *
        Ring.inverse (pentagonalSeries (ZMod 2) ^ 3 *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 7 *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 2)) ^ 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 6 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) *
        Ring.inverse (pentagonalSeries (ZMod 2) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2))) := by
  refine eta_frac_eq
    (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
    (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries]) ?_
  set g₁ := pentagonalSeries (ZMod 2)
  set g₂ := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))
  set g₃ := expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2))
  set g₄ := expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2))
  set g₆ := expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2))
  set g₁₂ := expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2))
  set g₂₄ := expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 2))
  have h1 : g₁ ^ 2 = g₂ := f1_sq_zmod2
  have h2 : g₂ ^ 2 = g₄ := f2_sq_zmod2
  have h3 : g₃ ^ 2 = g₆ := f3_sq_zmod2
  have h12 : g₁₂ ^ 2 = g₂₄ := f12_sq_zmod2
  calc
    g₄ ^ 4 * g₆ ^ 3 * g₁₂ ^ 5 * (g₁ * g₃)
        = (g₂ ^ 2) ^ 4 * (g₃ ^ 2) ^ 3 * (g₁₂ * (g₁₂ ^ 2) ^ 2) * (g₁ * g₃) := by
          rw [h2, h3]; ring
    _ = g₁ ^ 2 * g₂ ^ 7 * g₃ ^ 6 * (g₁₂ * g₂₄ ^ 2) * (g₁ * g₃) := by
          rw [h1, h12]; ring
    _ = g₂ ^ 6 * g₁₂ * (g₁ ^ 3 * g₂ * g₃ ^ 7 * g₂₄ ^ 2) := by ring

private lemma zmod4_eight_seven_second :
    expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 11 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 5 *
        expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2 *
        Ring.inverse (pentagonalSeries (ZMod 4) ^ 7 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 7 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4))) =
      pentagonalSeries (ZMod 4) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4))) := by
  refine eta_frac_eq
    (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
    (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) ?_
  set g₁ := pentagonalSeries (ZMod 4)
  set g₂ := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4))
  set g₃ := expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))
  set g₄ := expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4))
  set g₆ := expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4))
  set g₁₂ := expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4))
  set g₂₄ := expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4))
  have h1 : g₁ ^ 8 = g₂ ^ 4 := f1_pow_eight_zmod4
  have h2 : g₂ ^ 4 = g₄ ^ 2 := f2_pow_four_zmod4
  have h3 : g₃ ^ 8 = g₆ ^ 4 := f3_pow_eight_zmod4
  have h12 : g₁₂ ^ 4 = g₂₄ ^ 2 := f12_pow_four_zmod4
  calc
    g₂ ^ 11 * g₆ ^ 5 * g₂₄ ^ 2 * g₂
        = g₂ ^ 4 * (g₂ ^ 4) ^ 2 * g₆ ^ 4 * g₆ * g₂₄ ^ 2 := by ring
    _ = g₁ ^ 8 * (g₄ ^ 2) ^ 2 * g₃ ^ 8 * g₆ * g₁₂ ^ 4 := by rw [h1, h2, h3, h12]
    _ = g₁ * g₃ * g₆ * g₁₂ ^ 3 * (g₁ ^ 7 * g₃ ^ 7 * g₄ ^ 4 * g₁₂) := by ring

private lemma dissect_eight_seven_schurSeries_zmod8 :
    dissect 8 7 (schurSeries (ZMod 8)) =
      (4 : ℕ) • (expand 2 (NeZero.ne 2) (f₁ ^ 6 * f₆) * Ring.inverse (f₁ * f₃)) +
        (2 : ℕ) • (X * (expand 2 (NeZero.ne 2) (f₃ * f₆ ^ 3 * Ring.inverse f₁) * (f₁ * f₃))) := by
  rw [dissect_eight_seven_schurSeries]
  have ht1 :
      (4 : ℕ) • (f₄ ^ 4 * f₆ ^ 3 * f₁₂ ^ 5 * Ring.inverse (f₁ ^ 3 * f₂ * f₃ ^ 7 * f₂₄ ^ 2)) =
        (4 : ℕ) • (expand 2 (NeZero.ne 2) (f₁ ^ 6 * f₆) * Ring.inverse (f₁ * f₃)) := by
    simp only [map_mul, map_pow, expand_two_f6]
    refine PowerSeries.four_nsmul_eq_of_map_zmod2_zmod8 ?_
    simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit,
      PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
      IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
      PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
    exact zmod2_eight_seven_first
  have ht2 :
      (2 : ℕ) • (X * f₂ ^ 11 * f₆ ^ 5 * f₂₄ ^ 2 *
          Ring.inverse (f₁ ^ 7 * f₃ ^ 7 * f₄ ^ 4 * f₁₂)) =
        (2 : ℕ) • (X * (expand 2 (NeZero.ne 2) (f₃ * f₆ ^ 3 * Ring.inverse f₁) * (f₁ * f₃))) := by
    simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
      PowerSeries.isUnit_pentagonalSeries, expand_two_f3, expand_two_f6]
    refine PowerSeries.two_nsmul_eq_of_map_zmod4_zmod8 ?_
    simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_ringInverse_of_isUnit,
      PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
      IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
      PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
    linear_combination X * zmod4_eight_seven_second
  rw [ht1, ht2]

/-- Modulo-$8$ generating-function dissection for $S(16n+15)$:
$$\sum_{n=0}^{\infty} S(16n+15)\, q^n \equiv 6 f_2^2 f_6^3 \pmod{8}.$$ -/
theorem dissect_sixteen_fifteen_schurSeries_zmod8 :
    dissect 16 15 (schurSeries (ZMod 8)) =
      (6 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 3) := by
  rw [show dissect 16 15 (schurSeries (ZMod 8)) =
      dissect 2 1 (dissect 8 7 (schurSeries (ZMod 8))) by rw [dissect_dissect]]
  rw [dissect_eight_seven_schurSeries_zmod8, dissect_add, dissect_nsmul, dissect_nsmul,
    dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_one_inv_pentagonalSeries_mul_expand_three,
    dissect_two_one_X_mul, dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_zero_pentagonalSeries_mul_expand_three]
  have h1 :
      (4 : ℕ) • (f₁ ^ 6 * f₆ *
          (f₂ ^ 5 * f₁₂ ^ 2 * Ring.inverse (f₁ ^ 4 * f₃ ^ 2 * f₄ ^ 2 * f₆))) =
        (4 : ℕ) • (f₂ ^ 2 * f₆ ^ 3) := by
    have hsimp :
        f₁ ^ 6 * f₆ * (f₂ ^ 5 * f₁₂ ^ 2 * Ring.inverse (f₁ ^ 4 * f₃ ^ 2 * f₄ ^ 2 * f₆)) =
          f₁ ^ 2 * f₂ ^ 5 * f₁₂ ^ 2 * Ring.inverse (f₃ ^ 2 * f₄ ^ 2) := by
      rw [show f₁ ^ 6 * f₆ * (f₂ ^ 5 * f₁₂ ^ 2 * Ring.inverse (f₁ ^ 4 * f₃ ^ 2 * f₄ ^ 2 * f₆)) =
          (f₁ ^ 6 * f₆ * f₂ ^ 5 * f₁₂ ^ 2) * Ring.inverse (f₁ ^ 4 * f₃ ^ 2 * f₄ ^ 2 * f₆) by ring]
      exact eta_frac_eq
        (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
        (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
    rw [hsimp]
    refine PowerSeries.four_nsmul_eq_of_map_zmod2_zmod8 ?_
    simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit,
      PowerSeries.isUnit_expand_pentagonalSeries, IsUnit.mul_iff, isUnit_pow_iff, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, and_self, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries]
    refine eta_frac_eq_of_mul (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) ?_
    set g₁ := pentagonalSeries (ZMod 2)
    set g₂ := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))
    set g₃ := expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2))
    set g₄ := expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2))
    set g₆ := expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2))
    set g₁₂ := expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2))
    have e1 : g₁ ^ 2 = g₂ := f1_sq_zmod2
    have e2 : g₂ ^ 2 = g₄ := f2_sq_zmod2
    have e3 : g₃ ^ 2 = g₆ := f3_sq_zmod2
    have e6 : g₆ ^ 2 = g₁₂ := f6_sq_zmod2
    calc
      g₁ ^ 2 * g₂ ^ 5 * g₁₂ ^ 2 = g₂ * g₂ ^ 5 * (g₆ ^ 2) ^ 2 := by rw [e1, e6]
      _ = g₂ ^ 2 * g₆ ^ 3 * (g₆ * (g₂ ^ 2) ^ 2) := by ring
      _ = g₂ ^ 2 * g₆ ^ 3 * (g₃ ^ 2 * g₄ ^ 2) := by rw [e2, e3]
  have h2 :
      (2 : ℕ) • (f₃ * f₆ ^ 3 * Ring.inverse f₁ *
          (f₁ * f₄ ^ 2 * f₆ ^ 4 * Ring.inverse (f₂ ^ 2 * f₃ * f₁₂ ^ 2))) =
        (2 : ℕ) • (f₂ ^ 2 * f₆ ^ 3) := by
    have hsimp :
        (f₃ * f₆ ^ 3 * Ring.inverse f₁) *
            (f₁ * f₄ ^ 2 * f₆ ^ 4 * Ring.inverse (f₂ ^ 2 * f₃ * f₁₂ ^ 2)) =
          f₄ ^ 2 * f₆ ^ 7 * Ring.inverse (f₂ ^ 2 * f₁₂ ^ 2) :=
      eta_frac_mul_eq
        (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
        (by ring)
    rw [hsimp]
    refine PowerSeries.two_nsmul_eq_of_map_zmod4_zmod8 ?_
    simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit,
      PowerSeries.isUnit_expand_pentagonalSeries, IsUnit.mul_iff, isUnit_pow_iff, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, and_self, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries]
    refine eta_frac_eq_of_mul (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) ?_
    set g₂ := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4))
    set g₄ := expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4))
    set g₆ := expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4))
    set g₁₂ := expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4))
    have e2 : g₂ ^ 4 = g₄ ^ 2 := f2_pow_four_zmod4
    have e6 : g₆ ^ 4 = g₁₂ ^ 2 := f6_pow_four_zmod4
    calc
      g₄ ^ 2 * g₆ ^ 7 = g₂ ^ 4 * g₆ ^ 7 := by rw [← e2]
      _ = g₂ ^ 2 * g₆ ^ 3 * (g₂ ^ 2 * g₆ ^ 4) := by ring
      _ = g₂ ^ 2 * g₆ ^ 3 * (g₂ ^ 2 * g₁₂ ^ 2) := by rw [e6]
  rw [h1, h2, ← add_nsmul]

end GeneratingFunctionsMod8

/-! ### 3. Internal Congruences Modulo $8$ -/

section ArithmeticCongruences

/-- Internal congruence modulo $8$ for $S(64n+43)$:
$$S(64n+43) \equiv S(16n+11) \pmod{8}.$$ -/
theorem schurCount_internal_mod8_43 (n : ℕ) :
    schurCount (64 * n + 43) ≡ schurCount (16 * n + 11) [MOD 8] :=
  schurCount_modEq_of_dissect_eq
    (dissect_sixtyfour_fortythree_schurSeries_zmod8.trans
      dissect_sixteen_eleven_schurSeries_zmod8.symm) n

/-- Internal congruence modulo $8$ for $S(64n+59)$:
$$S(64n+59) \equiv S(16n+15) \pmod{8}.$$ -/
theorem schurCount_internal_mod8_59 (n : ℕ) :
    schurCount (64 * n + 59) ≡ schurCount (16 * n + 15) [MOD 8] :=
  schurCount_modEq_of_dissect_eq
    (dissect_sixtyfour_fiftynine_schurSeries_zmod8.trans
      dissect_sixteen_fifteen_schurSeries_zmod8.symm) n

/-- Combined internal congruences modulo $8$: for all $n \ge 0$,
$$S(64n+43) \equiv S(16n+11) \pmod{8} \quad\text{and}\quad
  S(64n+59) \equiv S(16n+15) \pmod{8}.$$ -/
theorem theorem_internal_8 (n : ℕ) :
    schurCount (64 * n + 43) ≡ schurCount (16 * n + 11) [MOD 8] ∧
      schurCount (64 * n + 59) ≡ schurCount (16 * n + 15) [MOD 8] :=
  ⟨schurCount_internal_mod8_43 n, schurCount_internal_mod8_59 n⟩

end ArithmeticCongruences

end Papers.arxiv_2308_06425
