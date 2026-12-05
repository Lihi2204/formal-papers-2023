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

public import Papers.arxiv_2308_06425.AlacaIdentity
public import Papers.arxiv_2308_06425.Mod16Base

/-!
# Internal Congruence and Infinite Family Modulo $16$ for Schur-Type Overpartitions

Formalization of the modulo-$16$ internal congruence
$$S(256n + 171) = S(4(64n + 43) - 1) \equiv S(64n + 43) \pmod{16}$$
and the resulting infinite family of Ramanujan-like congruences modulo $16$ for the Schur-type
overpartition function $S(n)$:
$$S\!\left(2^{5 + 2\alpha} n + \left(2^{5 + 2\alpha} - \frac{2^{2 + 2\alpha} - 1}{3}\right)\right)
  \equiv 0 \pmod{16} \qquad (\alpha \ge 0,\ n \ge 0).$$
All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_06425.dissect_128_43_schurSeries_zmod16`: $128$-dissection of
  `schurSeries (ZMod 16)` at residue $43 \pmod{128}$.
* `Papers.arxiv_2308_06425.dissect_256_171_schurSeries_zmod16`: $256$-dissection of
  `schurSeries (ZMod 16)` at residue $171 \pmod{256}$.
* `Papers.arxiv_2308_06425.theorem_internal_16`,
  `Papers.arxiv_2308_06425.theorem_internal_16_mul_four_sub_one`: the internal congruence
  modulo $16$.
* `Papers.arxiv_2308_06425.three_dvd_two_pow_sub_one`,
  `Papers.arxiv_2308_06425.div_three_le_two_pow`,
  `Papers.arxiv_2308_06425.offset_mod_64_eq_43`: exactness and residue guards for the natural
  number arithmetic in the infinite congruence family.
* `Papers.arxiv_2308_06425.theorem_congs_mod16`: the infinite family of congruences modulo $16$.

## Source correspondence

Section 4 (`arXiv:2308.06425v1`, `main.tex` lines 456–547): Theorem 10 and
Theorem 11.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06425

open PowerSeries (X dissect expand pentagonalSeries)
open scoped PowerSeries

local notation "f₁" => pentagonalSeries (ZMod 16)
local notation "f₂" => expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16))
local notation "f₃" => expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16))
local notation "f₄" => expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16))
local notation "f₆" => expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16))
local notation "f₈" => expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16))
local notation "f₁₂" => expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16))

/-! ### 1. Dissection and Modulo-16 Fraction Helpers -/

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

private lemma eta_frac_mul3_eq {R : Type*} [CommRing R] {n₁ d₁ n₂ d₂ n₃ d₃ n d : R⟦X⟧}
    (hd : IsUnit (d₁ * d₂ * d₃ * d)) (h : n₁ * n₂ * n₃ * d = n * d₁ * d₂ * d₃) :
    (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) * (n₃ * Ring.inverse d₃) =
      n * Ring.inverse d := by
  rcases IsUnit.mul_iff.mp hd with ⟨hd123, hd'⟩
  rcases IsUnit.mul_iff.mp hd123 with ⟨hd12, hd₃⟩
  rcases IsUnit.mul_iff.mp hd12 with ⟨hd₁, hd₂⟩
  rw [show (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) * (n₃ * Ring.inverse d₃) =
      (n₁ * n₂ * n₃) * Ring.inverse (d₁ * d₂ * d₃) by
    rw [ringInverse_mul_of_isUnit hd12 hd₃, ringInverse_mul_of_isUnit hd₁ hd₂]; ring]
  exact eta_frac_eq hd123 hd' (by simpa only [mul_assoc] using h)

private lemma dissect_add {R : Type*} [CommRing R] (m r : ℕ) (a b : R⟦X⟧) :
    dissect m r (a + b) = dissect m r a + dissect m r b := by
  ext n; simp [PowerSeries.coeff_dissect]

private lemma dissect_neg {R : Type*} [CommRing R] (m r : ℕ) (a : R⟦X⟧) :
    dissect m r (-a) = -dissect m r a := by
  ext n; simp [PowerSeries.coeff_dissect]

private lemma dissect_nsmul' {R : Type*} [CommRing R] (m r k : ℕ) (a : R⟦X⟧) :
    dissect m r (k • a) = k • dissect m r a := by
  ext n; simp [PowerSeries.coeff_dissect]

private lemma dissect_two_one_expand_two {R : Type*} [CommRing R] (g : R⟦X⟧) :
    dissect 2 1 (expand 2 (NeZero.ne 2) g) = 0 :=
  PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 2) (by omega) (by omega) g

private lemma dissect_two_zero_X_mul_expand_two {R : Type*} [CommRing R] (g : R⟦X⟧) :
    dissect 2 0 (X * expand 2 (NeZero.ne 2) g) = 0 := by
  rw [dissect_two_zero_X_mul, dissect_two_one_expand_two, mul_zero]

private lemma sixteen_nsmul_zmod16 (g : (ZMod 16)⟦X⟧) : (16 : ℕ) • g = 0 := by
  ext n
  rw [map_nsmul, nsmul_eq_mul, map_zero]
  change (0 : ZMod 16) * _ = 0
  rw [zero_mul]

private lemma zmod16_f3_pow16 : f₃ ^ 16 = f₆ ^ 8 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_sixteen_zmod16 (m := 3) (NeZero.ne 3) 1

private lemma dissect_two_zero_inv_f3_pow4 :
    dissect 2 0 (Ring.inverse (f₃ ^ 4)) = f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4) := by
  rw [← map_pow, ← PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3)
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16) |>.pow 4),
    dissect_two_zero_expand_three, PowerSeries.dissect_two_zero_inv_pentagonalSeries_pow_four]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl]

private lemma dissect_two_one_inv_f3_pow4 :
    dissect 2 1 (Ring.inverse (f₃ ^ 4)) =
      (4 : ℕ) • (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10)) := by
  rw [← map_pow, ← PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3)
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16) |>.pow 4),
    dissect_two_one_expand_three, PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_four]
  simp only [map_nsmul, map_mul, map_pow, mul_smul_comm,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_pentagonalSeries, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl, mul_assoc]

private lemma dissect_two_zero_inv_f1_pow8_zmod16 :
    dissect 2 0 (Ring.inverse (f₁ ^ 8)) = f₂ ^ 28 * Ring.inverse (f₁ ^ 28 * f₄ ^ 8) := by
  rw [PowerSeries.dissect_two_zero_inv_pentagonalSeries_pow_eight, sixteen_nsmul_zmod16, add_zero]

private lemma dissect_two_zero_inv_f3_pow8_zmod16 :
    dissect 2 0 (Ring.inverse (f₃ ^ 8)) = f₆ ^ 28 * Ring.inverse (f₃ ^ 28 * f₁₂ ^ 8) := by
  rw [← map_pow, ← PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3)
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16) |>.pow 8),
    dissect_two_zero_expand_three, dissect_two_zero_inv_f1_pow8_zmod16]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl]

private lemma dissect_two_one_inv_f3_pow8_zmod16 :
    dissect 2 1 (Ring.inverse (f₃ ^ 8)) =
      (8 : ℕ) • (X * f₆ ^ 16 * Ring.inverse (f₃ ^ 24)) := by
  rw [← map_pow, ← PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3)
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16) |>.pow 8),
    dissect_two_one_expand_three, PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_eight]
  simp only [map_nsmul, map_mul, map_pow, mul_smul_comm,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_pentagonalSeries, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl, mul_assoc]

/-! ### 2. $128$- and $256$-Dissections Modulo $16$ -/

/-- $128$-dissection of the Schur-type overpartition generating function at residue $43 \pmod{128}$
modulo $16$:
$$\sum_{n=0}^{\infty} S(128n + 43)\, q^n \equiv
-\frac{f_4^5 f_6^{20}}{f_1 f_2^2 f_3^5 f_8^2 f_{12}^8} \pmod{16}.$$ -/
theorem dissect_128_43_schurSeries_zmod16 :
    dissect 128 43 (schurSeries (ZMod 16)) =
      -(expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 5 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 20 *
        Ring.inverse (pentagonalSeries (ZMod 16) *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 5 *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16)) ^ 8)) := by
  have h64 : dissect 64 43 (schurSeries (ZMod 16)) =
      -(expand 2 (NeZero.ne 2) (f₁ ^ 4 * f₃ ^ 7 * Ring.inverse (f₂ ^ 2)) *
          (Ring.inverse (f₁ ^ 2) * Ring.inverse (f₃ ^ 8))) +
        (8 : ℕ) • (X * expand 2 (NeZero.ne 2) (f₁ ^ 2 * f₃ ^ 6)) := by
    rw [dissect_sixtyfour_fortythree_schurSeries_zmod16]
    simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
      PowerSeries.isUnit_expand_pentagonalSeries, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
    refine congrArg₂ (· + ·) (congrArg (- ·) ?_) (by simp only [nsmul_eq_mul]; ring)
    rw [show f₂ ^ 4 * f₆ ^ 7 * Ring.inverse (f₄ ^ 2) *
          (Ring.inverse (f₁ ^ 2) * Ring.inverse (f₃ ^ 8)) =
        (f₂ ^ 4 * f₆ ^ 7 * Ring.inverse (f₄ ^ 2)) *
        (1 * Ring.inverse (f₁ ^ 2)) * (1 * Ring.inverse (f₃ ^ 8)) by ring]
    refine (eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      ?_).symm
    calc
      _ = (f₂ ^ 4 * f₁ ^ 2 * f₄ ^ 2) * f₆ ^ 8 := by ring
      _ = (f₂ ^ 4 * f₁ ^ 2 * f₄ ^ 2) * f₃ ^ 16 := by rw [zmod16_f3_pow16]
      _ = _ := by ring
  rw [show dissect 128 43 (schurSeries (ZMod 16)) =
        dissect 2 0 (dissect 64 43 (schurSeries (ZMod 16))) by rw [dissect_dissect],
    h64, dissect_add, dissect_neg, dissect_nsmul', dissect_two_zero_X_mul_expand_two, smul_zero,
    add_zero, dissect_two_expand_two_mul (by omega), dissect_two_zero_mul,
    PowerSeries.dissect_two_zero_inv_pentagonalSeries_sq,
    PowerSeries.dissect_two_one_inv_pentagonalSeries_sq,
    dissect_two_zero_inv_f3_pow8_zmod16, dissect_two_one_inv_f3_pow8_zmod16]
  have hodd :
      X * (2 : ℕ) • (f₂ ^ 2 * f₈ ^ 2 * Ring.inverse (f₁ ^ 5 * f₄)) *
          (8 : ℕ) • (X * f₆ ^ 16 * Ring.inverse (f₃ ^ 24)) = 0 := by
    calc
      _ = (16 : ℕ) • (X ^ 2 * (f₂ ^ 2 * f₈ ^ 2 * Ring.inverse (f₁ ^ 5 * f₄)) *
            (f₆ ^ 16 * Ring.inverse (f₃ ^ 24))) := by simp only [nsmul_eq_mul]; ring
      _ = 0 := sixteen_nsmul_zmod16 _
  rw [hodd, add_zero, ← mul_assoc]
  refine congrArg (- ·) ?_
  refine eta_frac_mul3_eq
    (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries]) ?_
  calc
    _ = (f₁ ^ 5 * f₂ ^ 2 * f₃ ^ 12 * f₄ ^ 5 * f₆ ^ 20 * f₈ ^ 2 * f₁₂ ^ 8) * f₆ ^ 8 := by ring
    _ = (f₁ ^ 5 * f₂ ^ 2 * f₃ ^ 12 * f₄ ^ 5 * f₆ ^ 20 * f₈ ^ 2 * f₁₂ ^ 8) * f₃ ^ 16 := by
      rw [zmod16_f3_pow16]
    _ = _ := by ring

/-- $256$-dissection of the Schur-type overpartition generating function at residue $171 \pmod{256}$
modulo $16$:
$$\sum_{n=0}^{\infty} S(256n + 171)\, q^n \equiv
-\frac{f_2^{10} f_3^4 f_6^5}{f_1^6 f_4^4 f_{12}^2} -
4 q \frac{f_2^4 f_3^6 f_{12}^2}{f_1^4 f_6} \pmod{16}.$$ -/
theorem dissect_256_171_schurSeries_zmod16 :
    dissect 256 171 (schurSeries (ZMod 16)) =
      -(expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 10 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 5 *
          Ring.inverse (pentagonalSeries (ZMod 16) ^ 6 *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 4 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16)) ^ 2)) -
        (4 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 6 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16)) ^ 2 *
          Ring.inverse (pentagonalSeries (ZMod 16) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)))) := by
  have h128 : dissect 128 43 (schurSeries (ZMod 16)) =
      -(expand 2 (NeZero.ne 2) (f₂ ^ 5 * f₃ ^ 20 * Ring.inverse (f₁ ^ 2 * f₄ ^ 2 * f₆ ^ 8)) *
          (Ring.inverse (f₁ * f₃) * Ring.inverse (f₃ ^ 4))) := by
    rw [dissect_128_43_schurSeries_zmod16]
    simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
      PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
      IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl]
    refine congrArg (- ·) ?_
    rw [show f₄ ^ 5 * f₆ ^ 20 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2 * f₁₂ ^ 8) *
          (Ring.inverse (f₁ * f₃) * Ring.inverse (f₃ ^ 4)) =
        (f₄ ^ 5 * f₆ ^ 20 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2 * f₁₂ ^ 8)) *
        (1 * Ring.inverse (f₁ * f₃)) * (1 * Ring.inverse (f₃ ^ 4)) by ring]
    exact (eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)).symm
  rw [show dissect 256 171 (schurSeries (ZMod 16)) =
        dissect 2 1 (dissect 128 43 (schurSeries (ZMod 16))) by rw [dissect_dissect],
    h128, dissect_neg, dissect_two_expand_two_mul (by omega), dissect_two_one_mul,
    PowerSeries.dissect_two_zero_inv_pentagonalSeries_mul_expand_three,
    PowerSeries.dissect_two_one_inv_pentagonalSeries_mul_expand_three,
    dissect_two_zero_inv_f3_pow4, dissect_two_one_inv_f3_pow4]
  set P := f₂ ^ 5 * f₃ ^ 20 * Ring.inverse (f₁ ^ 2 * f₄ ^ 2 * f₆ ^ 8)
  have ht1 :
      P * (f₄ ^ 2 * f₆ ^ 5 * Ring.inverse (f₁ ^ 2 * f₂ * f₃ ^ 4 * f₁₂ ^ 2)) *
          (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10)) =
        X * f₂ ^ 4 * f₃ ^ 6 * f₁₂ ^ 2 * Ring.inverse (f₁ ^ 4 * f₆) :=
    eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)
  have ht2 :
      P * (f₂ ^ 5 * f₁₂ ^ 2 * Ring.inverse (f₁ ^ 4 * f₃ ^ 2 * f₄ ^ 2 * f₆)) *
          (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4)) =
        f₂ ^ 10 * f₃ ^ 4 * f₆ ^ 5 * Ring.inverse (f₁ ^ 6 * f₄ ^ 4 * f₁₂ ^ 2) :=
    eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)
  have hcomb :
      -(P * (f₄ ^ 2 * f₆ ^ 5 * Ring.inverse (f₁ ^ 2 * f₂ * f₃ ^ 4 * f₁₂ ^ 2) *
            (4 : ℕ) • (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10)) +
          f₂ ^ 5 * f₁₂ ^ 2 * Ring.inverse (f₁ ^ 4 * f₃ ^ 2 * f₄ ^ 2 * f₆) *
            (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4)))) =
        -(P * (f₂ ^ 5 * f₁₂ ^ 2 * Ring.inverse (f₁ ^ 4 * f₃ ^ 2 * f₄ ^ 2 * f₆)) *
            (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4))) -
          (4 : ℕ) • (P * (f₄ ^ 2 * f₆ ^ 5 * Ring.inverse (f₁ ^ 2 * f₂ * f₃ ^ 4 * f₁₂ ^ 2)) *
            (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10))) := by
    simp only [nsmul_eq_mul]; ring
  rw [hcomb, ht1, ht2]

/-! ### 3. The Internal Congruence Modulo $16$ -/

/-- Internal congruence modulo $16$ for the Schur-type overpartition function: for all $n \ge 0$,
$$S(256n + 171) \equiv S(64n + 43) \pmod{16}.$$ -/
theorem theorem_internal_16 (n : ℕ) :
    schurCount (256 * n + 171) ≡ schurCount (64 * n + 43) [MOD 16] := by
  have hdissect : dissect 256 171 (schurSeries (ZMod 16)) =
      dissect 64 43 (schurSeries (ZMod 16)) :=
    dissect_256_171_schurSeries_zmod16.trans
      (aaw_mod16_series_eq.symm.trans dissect_sixtyfour_fortythree_schurSeries_zmod16.symm)
  exact schurCount_modEq_of_dissect_eq hdissect n

/-- Equivalent $4(64n + 43) - 1$ form of the internal congruence modulo $16$: for all $n \ge 0$,
$$S(4(64n + 43) - 1) \equiv S(64n + 43) \pmod{16}.$$ -/
theorem theorem_internal_16_mul_four_sub_one (n : ℕ) :
    schurCount (4 * (64 * n + 43) - 1) ≡ schurCount (64 * n + 43) [MOD 16] := by
  rw [show 4 * (64 * n + 43) - 1 = 256 * n + 171 by omega]
  exact theorem_internal_16 n

/-! ### 4. Exact Arithmetic Helpers and Infinite Family Modulo $16$ -/

/-- Exact divisibility guard: $3 \mid 2^{2 + 2\alpha} - 1$ for every $\alpha \ge 0$. -/
theorem three_dvd_two_pow_sub_one (α : ℕ) : 3 ∣ 2 ^ (2 + 2 * α) - 1 := by
  induction α with
  | zero => decide
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨4 * m + 1, ?_⟩
    have hpow : 2 ^ (2 + 2 * (k + 1)) = 4 * 2 ^ (2 + 2 * k) := by
      rw [show 2 + 2 * (k + 1) = (2 + 2 * k) + 2 by omega, pow_add]
      ring
    have hge : 1 ≤ 2 ^ (2 + 2 * k) := Nat.one_le_pow _ _ (by omega)
    omega

/-- Non-truncation guard: $(2^{2 + 2\alpha} - 1)/3 \le 2^{5 + 2\alpha}$ for every $\alpha \ge 0$.
-/
theorem div_three_le_two_pow (α : ℕ) : (2 ^ (2 + 2 * α) - 1) / 3 ≤ 2 ^ (5 + 2 * α) := by
  have hpow : 2 ^ (5 + 2 * α) = 8 * 2 ^ (2 + 2 * α) := by
    rw [show 5 + 2 * α = (2 + 2 * α) + 3 by omega, pow_add]
    ring
  omega

/-- Residue guard for the induction step: for all $\alpha \ge 2$ and $n \ge 0$,
$$2^{5 + 2\alpha} n + \left(2^{5 + 2\alpha} - \frac{2^{2 + 2\alpha} - 1}{3}\right) \equiv 43
\pmod{64}.$$ -/
theorem offset_mod_64_eq_43 {α : ℕ} (hα : 2 ≤ α) (n : ℕ) :
    (2 ^ (5 + 2 * α) * n + (2 ^ (5 + 2 * α) - (2 ^ (2 + 2 * α) - 1) / 3)) % 64 = 43 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hα
  set m := (2 ^ (2 + 2 * (k + 2)) - 1) / 3
  have hm3 : 3 * m = 2 ^ (2 + 2 * (k + 2)) - 1 :=
    Nat.mul_div_cancel' (three_dvd_two_pow_sub_one (k + 2))
  have hmle : m ≤ 2 ^ (5 + 2 * (k + 2)) := div_three_le_two_pow (k + 2)
  have ha : 2 ^ (2 + 2 * (k + 2)) = 64 * 2 ^ (2 * k) := by
    rw [show 2 + 2 * (k + 2) = 6 + 2 * k by omega, pow_add]
    ring
  have hb : 2 ^ (5 + 2 * (k + 2)) = 512 * 2 ^ (2 * k) := by
    rw [show 5 + 2 * (k + 2) = 9 + 2 * k by omega, pow_add]
    ring
  have hbn : 2 ^ (5 + 2 * (k + 2)) * n = 512 * (2 ^ (2 * k) * n) := by rw [hb]; ring
  have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Infinite family of Ramanujan-like congruences modulo $16$ for the Schur-type overpartition
function: for all $\alpha \ge 0$ and $n \ge 0$,
$$S\!\left(2^{5 + 2\alpha} n + \left(2^{5 + 2\alpha} - \frac{2^{2 + 2\alpha} - 1}{3}\right)\right)
  \equiv 0 \pmod{16}.$$ -/
theorem theorem_congs_mod16 (α n : ℕ) :
    schurCount (2 ^ (5 + 2 * α) * n + (2 ^ (5 + 2 * α) - (2 ^ (2 + 2 * α) - 1) / 3)) ≡
      0 [MOD 16] := by
  match α with
  | 0 => simpa using schurCount_32n_add_31_mod16 n
  | 1 => simpa using schurCount_128n_add_123_mod16 n
  | k + 2 =>
    induction k generalizing n with
    | zero => simpa using schurCount_512n_add_491_mod16 n
    | succ j ih =>
      set β := j + 2
      set m := 2 ^ (5 + 2 * β) * n + (2 ^ (5 + 2 * β) - (2 ^ (2 + 2 * β) - 1) / 3)
      have hmod : m % 64 = 43 := offset_mod_64_eq_43 (by omega) n
      have hm_eq : m = 64 * (m / 64) + 43 := by omega
      have hd1 : 3 * ((2 ^ (2 + 2 * β) - 1) / 3) = 2 ^ (2 + 2 * β) - 1 :=
        Nat.mul_div_cancel' (three_dvd_two_pow_sub_one β)
      have hd2 : 3 * ((2 ^ (2 + 2 * (β + 1)) - 1) / 3) = 2 ^ (2 + 2 * (β + 1)) - 1 :=
        Nat.mul_div_cancel' (three_dvd_two_pow_sub_one (β + 1))
      have hle1 : (2 ^ (2 + 2 * β) - 1) / 3 ≤ 2 ^ (5 + 2 * β) := div_three_le_two_pow β
      have hle2 : (2 ^ (2 + 2 * (β + 1)) - 1) / 3 ≤ 2 ^ (5 + 2 * (β + 1)) :=
        div_three_le_two_pow (β + 1)
      have hpow2 : 2 ^ (2 + 2 * (β + 1)) = 4 * 2 ^ (2 + 2 * β) := by
        rw [show 2 + 2 * (β + 1) = (2 + 2 * β) + 2 by omega, pow_add]; ring
      have hpow5 : 2 ^ (5 + 2 * (β + 1)) = 4 * 2 ^ (5 + 2 * β) := by
        rw [show 5 + 2 * (β + 1) = (5 + 2 * β) + 2 by omega, pow_add]; ring
      have hmul : 2 ^ (5 + 2 * (β + 1)) * n = 4 * (2 ^ (5 + 2 * β) * n) := by rw [hpow5]; ring
      have hge : 1 ≤ 2 ^ (2 + 2 * β) := Nat.one_le_pow _ _ (by omega)
      have hstep :
          2 ^ (5 + 2 * (j + 1 + 2)) * n +
              (2 ^ (5 + 2 * (j + 1 + 2)) - (2 ^ (2 + 2 * (j + 1 + 2)) - 1) / 3) =
            256 * (m / 64) + 171 := by
        have hβ : j + 1 + 2 = β + 1 := by omega
        rw [hβ]
        omega
      rw [hstep]
      exact (theorem_internal_16 (m / 64)).trans (hm_eq ▸ ih n)

end Papers.arxiv_2308_06425
