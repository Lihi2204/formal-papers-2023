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

public import PaperLib.NumberTheory.QSeries.AlacaParameterization
public import PaperLib.NumberTheory.QSeries.TwoDissection
public import PaperLib.NumberTheory.QSeries.TwoDissectionEta
public import Papers.arxiv_2308_06425.SchurOverpartition

import PaperLib.NumberTheory.QSeries.ThetaDissection
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Preliminaries: $2$-Dissection Identities, Parameterizations, and Congruence Helpers

Section 2 of Chern–da Silva–Sellers (`arXiv:2308.06425v1`, `main.tex` lines 136–228) together with
paper-local $2$-dissection, `Ring.inverse`, and modulo-$8$/$16$ Frobenius rewriting helpers used
throughout Sections 3–5.

## Main declarations

* `Papers.arxiv_2308_06425.lemma_L4_sq`, `Papers.arxiv_2308_06425.lemma_L4_inv_sq`,
  `Papers.arxiv_2308_06425.lemma_L4_inv_pow_four`,
  `Papers.arxiv_2308_06425.lemma_L4_inv_pow_eight`: Lemma 1.
* `Papers.arxiv_2308_06425.lemma_eq3`: Lemma 2.
* `Papers.arxiv_2308_06425.lemma_L2_cube_div`, `Papers.arxiv_2308_06425.lemma_L2_div_cube`:
  Lemma 3.
* `Papers.arxiv_2308_06425.lemma_L3_inv_prod`, `Papers.arxiv_2308_06425.lemma_L3_prod`:
  Lemma 4.
* `Papers.arxiv_2308_06425.lemma_AAW_para`:
  Lemma 5, the Alaca–Alaca–Williams eta parameterization.
* Dissection and inverse algebra helpers (`dissect_dissect`, `dissect_two_zero_mul`,
  `dissect_two_one_mul`, `dissect_two_zero_expand_three`, `dissect_two_one_expand_three`,
  `dissect_two_expand_even_mul`, `dissect_two_expand_two_mul`, `eq_mul_ringInverse_of_mul_eq`).
* Modulo-$8$ and modulo-$16$ Frobenius rewriting helpers and `schurCount` congruence bridges.

## Source correspondence

Section 2 (`arXiv:2308.06425v1`, `main.tex` lines 152–228): Lemmas `\label{L4}`, and
`\label{le:AAW-para}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06425

open PowerSeries (X coeff constantCoeff dissect expand pentagonalSeries ramanujanPhi
  unitRpow aawS aawT)
open scoped PowerSeries

/-! ### 1. Preliminary Eta-Quotient Dissections and Parameterization -/

section Section2Lemmas

variable {R : Type*} [CommRing R]

/-- The $2$-dissection of $f_1^2$:
$$f_1^2 = \frac{f_2 f_8^5}{f_4^2 f_{16}^2} - 2 q \frac{f_2 f_{16}^2}{f_8}.$$ -/
theorem lemma_L4_sq :
    pentagonalSeries R ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) -
        (2 : ℕ) • (X * (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)))) :=
  PowerSeries.pentagonalSeries_sq_two_dissection

/-- The $2$-dissection of $1 / f_1^2$:
$$\frac{1}{f_1^2} = \frac{f_8^5}{f_2^5 f_{16}^2} + 2 q \frac{f_4^2 f_{16}^2}{f_2^5 f_8}.$$ -/
theorem lemma_L4_inv_sq :
    Ring.inverse (pentagonalSeries R ^ 2) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) +
        (2 : ℕ) • (X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R)))) :=
  PowerSeries.inv_pentagonalSeries_sq_two_dissection

/-- The $2$-dissection of $1 / f_1^4$:
$$\frac{1}{f_1^4} = \frac{f_4^{14}}{f_2^{14} f_8^4} + 4 q \frac{f_4^2 f_8^4}{f_2^{10}}.$$ -/
theorem lemma_L4_inv_pow_four :
    Ring.inverse (pentagonalSeries R ^ 4) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 14 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 14 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4) +
        (4 : ℕ) • (X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 10))) :=
  PowerSeries.inv_pentagonalSeries_pow_four_two_dissection

/-- The $2$-dissection of $1 / f_1^8$:
$$\frac{1}{f_1^8} = \frac{f_4^{28}}{f_2^{28} f_8^8} + 8 q \frac{f_4^{16}}{f_2^{24}} +
16 q^2 \frac{f_4^4 f_8^8}{f_2^{20}}.$$ -/
theorem lemma_L4_inv_pow_eight :
    Ring.inverse (pentagonalSeries R ^ 8) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 28 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 28 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 8) +
        (8 : ℕ) • (X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 16 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 24))) +
        (16 : ℕ) • (X ^ 2 * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 8 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 20))) :=
  PowerSeries.inv_pentagonalSeries_pow_eight_two_dissection

/-- The $2$-dissection of $f_3 / f_1$:
$$\frac{f_3}{f_1} = \frac{f_4 f_6 f_{16} f_{24}^2}{f_2^2 f_8 f_{12} f_{48}} +
q \frac{f_6 f_8^2 f_{48}}{f_2^2 f_{16} f_{24}}.$$ -/
theorem lemma_eq3 :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) *
            expand 48 (NeZero.ne 48) (pentagonalSeries R)) +
        X * (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 48 (NeZero.ne 48) (pentagonalSeries R) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) *
            expand 24 (NeZero.ne 24) (pentagonalSeries R))) :=
  PowerSeries.expand_three_mul_inv_pentagonalSeries_two_dissection

/-- The $2$-dissection of $f_3^3 / f_1$:
$$\frac{f_3^3}{f_1} = \frac{f_4^3 f_6^2}{f_2^2 f_{12}} + q \frac{f_{12}^3}{f_4}.$$ -/
theorem lemma_L2_cube_div :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 * Ring.inverse (pentagonalSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) +
        X * (expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R))) :=
  PowerSeries.expand_three_cube_mul_inv_pentagonalSeries_two_dissection

/-- The $2$-dissection of $f_1 / f_3^3$:
$$\frac{f_1}{f_3^3} = \frac{f_2 f_4^2 f_{12}^2}{f_6^7} - q \frac{f_2^3 f_{12}^6}{f_4^2 f_6^9}.$$ -/
theorem lemma_L2_div_cube :
    pentagonalSeries R * Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 7) -
        X * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 6 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9)) :=
  PowerSeries.pentagonalSeries_mul_inv_expand_three_cube_two_dissection

/-- The $2$-dissection of $1 / (f_1 f_3)$:
$$\frac{1}{f_1 f_3} = \frac{f_8^2 f_{12}^5}{f_2^2 f_4 f_6^4 f_{24}^2} +
q \frac{f_4^5 f_{24}^2}{f_2^4 f_6^2 f_8^2 f_{12}}.$$ -/
theorem lemma_L3_inv_prod :
    Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
            expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) +
        X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) :=
  PowerSeries.inv_pentagonalSeries_mul_expand_three_two_dissection

/-- The $2$-dissection of $f_1 f_3$:
$$f_1 f_3 = \frac{f_2 f_8^2 f_{12}^4}{f_4^2 f_6 f_{24}^2} -
q \frac{f_4^4 f_6 f_{24}^2}{f_2 f_8^2 f_{12}^2}.$$ -/
theorem lemma_L3_prod :
    pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) -
        X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)) :=
  PowerSeries.pentagonalSeries_mul_expand_three_two_dissection

/-- Alaca–Alaca–Williams parameterization of $f_1, f_2, f_3, f_4, f_6, f_{12}$ as fractional powers
via `PowerSeries.unitRpow` over any $\mathbb{Q}$-algebra domain `R`. -/
theorem lemma_AAW_para [IsDomain R] [Algebra ℚ R] :
    pentagonalSeries R =
        unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 24) *
          unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 2) *
          unitRpow (1 + X * aawT R) (1 / 8) *
          unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 6) *
          unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 8) ∧
      expand 2 (NeZero.ne 2) (pentagonalSeries R) =
        unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 12) *
          unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 4) *
          unitRpow (1 + X * aawT R) (1 / 4) *
          unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 12) *
          unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 4) ∧
      expand 3 (NeZero.ne 3) (pentagonalSeries R) =
        unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 8) *
          unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 6) *
          unitRpow (1 + X * aawT R) (1 / 24) *
          unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 2) *
          unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 24) ∧
      expand 4 (NeZero.ne 4) (pentagonalSeries R) =
        unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 6) *
          unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 8) *
          unitRpow (1 + X * aawT R) (1 / 2) *
          unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 24) *
          unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 8) ∧
      expand 6 (NeZero.ne 6) (pentagonalSeries R) =
        unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 4) *
          unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 12) *
          unitRpow (1 + X * aawT R) (1 / 12) *
          unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 4) *
          unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 12) ∧
      expand 12 (NeZero.ne 12) (pentagonalSeries R) =
        unitRpow (aawS R) (1 / 2) * unitRpow (aawT R) (1 / 2) *
          unitRpow (1 - (2 : ℕ) • (X * aawT R)) (1 / 24) *
          unitRpow (1 + X * aawT R) (1 / 6) *
          unitRpow (1 + (2 : ℕ) • (X * aawT R)) (1 / 8) *
          unitRpow (1 + (4 : ℕ) • (X * aawT R)) (1 / 24) :=
  ⟨PowerSeries.pentagonalSeries_eq_aaw_unitRpow,
   PowerSeries.expand_two_pentagonalSeries_eq_aaw_unitRpow,
   PowerSeries.expand_three_pentagonalSeries_eq_aaw_unitRpow,
   PowerSeries.expand_four_pentagonalSeries_eq_aaw_unitRpow,
   PowerSeries.expand_six_pentagonalSeries_eq_aaw_unitRpow,
   PowerSeries.expand_twelve_pentagonalSeries_eq_aaw_unitRpow⟩

end Section2Lemmas

/-! ### 2. Dissection Composition and Algebraic Helpers -/

section DissectionHelpers

variable {R : Type*} [CommRing R]

/-- Composition of arithmetic-progression dissections:
`dissect m₁ r₁ (dissect m₂ r₂ f) = dissect (m₂ * m₁) (m₂ * r₁ + r₂) f`. -/
theorem dissect_dissect (m₁ r₁ m₂ r₂ : ℕ) (f : R⟦X⟧) :
    dissect m₁ r₁ (dissect m₂ r₂ f) = dissect (m₂ * m₁) (m₂ * r₁ + r₂) f := by
  ext n
  simp only [PowerSeries.coeff_dissect]
  rw [show m₂ * (m₁ * n + r₁) + r₂ = m₂ * m₁ * n + (m₂ * r₁ + r₂) by ring]

/-- Extracting the even part of a product of two formal power series. -/
theorem dissect_two_zero_mul (a b : R⟦X⟧) :
    dissect 2 0 (a * b) =
      dissect 2 0 a * dissect 2 0 b + X * dissect 2 1 a * dissect 2 1 b := by
  have ha := PowerSeries.eq_expand_two_dissect_add a
  have hb := PowerSeries.eq_expand_two_dissect_add b
  have hab : a * b =
      expand 2 (NeZero.ne 2) (dissect 2 0 a * dissect 2 0 b + X * dissect 2 1 a * dissect 2 1 b) +
        X * expand 2 (NeZero.ne 2)
          (dissect 2 0 a * dissect 2 1 b + dissect 2 1 a * dissect 2 0 b) := by
    conv_lhs => rw [ha, hb]
    simp only [map_add, map_mul, PowerSeries.expand_X]
    ring
  exact PowerSeries.dissect_two_zero_of_eq hab

/-- Extracting the odd part of a product of two formal power series. -/
theorem dissect_two_one_mul (a b : R⟦X⟧) :
    dissect 2 1 (a * b) =
      dissect 2 0 a * dissect 2 1 b + dissect 2 1 a * dissect 2 0 b := by
  have ha := PowerSeries.eq_expand_two_dissect_add a
  have hb := PowerSeries.eq_expand_two_dissect_add b
  have hab : a * b =
      expand 2 (NeZero.ne 2) (dissect 2 0 a * dissect 2 0 b + X * dissect 2 1 a * dissect 2 1 b) +
        X * expand 2 (NeZero.ne 2)
          (dissect 2 0 a * dissect 2 1 b + dissect 2 1 a * dissect 2 0 b) := by
    conv_lhs => rw [ha, hb]
    simp only [map_add, map_mul, PowerSeries.expand_X]
    ring
  exact PowerSeries.dissect_two_one_of_eq hab

/-- Even `2`-dissection of `X * f`. -/
theorem dissect_two_zero_X_mul (f : R⟦X⟧) :
    dissect 2 0 (X * f) = X * dissect 2 1 f := by
  ext n
  rw [PowerSeries.coeff_dissect, add_zero, ← pow_one (X : R⟦X⟧), PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, show 1 ≤ 2 * (k + 1) by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega,
      PowerSeries.coeff_dissect]

/-- Odd `2`-dissection of `X * f`. -/
theorem dissect_two_one_X_mul (f : R⟦X⟧) :
    dissect 2 1 (X * f) = dissect 2 0 f := by
  simpa only [pow_one] using PowerSeries.dissect_X_pow_mul 2 1 f

/-- Even `2`-dissection of `X ^ 2 * f`. -/
theorem dissect_two_zero_X_sq_mul (f : R⟦X⟧) :
    dissect 2 0 (X ^ 2 * f) = X * dissect 2 0 f := by
  rw [sq, mul_assoc, dissect_two_zero_X_mul, dissect_two_one_X_mul]

/-- Odd `2`-dissection of `X ^ 2 * f`. -/
theorem dissect_two_one_X_sq_mul (f : R⟦X⟧) :
    dissect 2 1 (X ^ 2 * f) = X * dissect 2 1 f := by
  rw [sq, mul_assoc, dissect_two_one_X_mul, dissect_two_zero_X_mul]

/-- Even `2`-dissection of `X ^ 3 * f`. -/
theorem dissect_two_zero_X_cube_mul (f : R⟦X⟧) :
    dissect 2 0 (X ^ 3 * f) = X ^ 2 * dissect 2 1 f := by
  rw [show (X : R⟦X⟧) ^ 3 = X ^ 2 * X by ring, mul_assoc, dissect_two_zero_X_sq_mul,
    dissect_two_zero_X_mul, ← mul_assoc, sq]

/-- Odd `2`-dissection of `X ^ 3 * f`. -/
theorem dissect_two_one_X_cube_mul (f : R⟦X⟧) :
    dissect 2 1 (X ^ 3 * f) = X * dissect 2 0 f := by
  rw [show (X : R⟦X⟧) ^ 3 = X ^ 2 * X by ring, mul_assoc, dissect_two_one_X_sq_mul,
    dissect_two_one_X_mul]

/-- Even `2`-dissection of `expand (2 * m) _ f`. -/
theorem dissect_two_zero_expand_even {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (h : 2 * m = k)
    (f : R⟦X⟧) : dissect 2 0 (expand k hk f) = expand m hm f := by
  subst h
  rw [PowerSeries.expand_mul 2 (NeZero.ne 2) m hm, PowerSeries.dissect_expand_zero]

/-- Odd `2`-dissection of `expand (2 * m) _ f` is zero. -/
theorem dissect_two_one_expand_even {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (h : 2 * m = k)
    (f : R⟦X⟧) : dissect 2 1 (expand k hk f) = 0 := by
  subst h
  rw [PowerSeries.expand_mul 2 (NeZero.ne 2) m hm]
  exact PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 2) (by omega) (by omega) _

/-- Even `2`-dissection commutes with `expand 3`. -/
theorem dissect_two_zero_expand_three (f : R⟦X⟧) :
    dissect 2 0 (expand 3 (NeZero.ne 3) f) = expand 3 (NeZero.ne 3) (dissect 2 0 f) := by
  ext n
  rw [PowerSeries.coeff_dissect, add_zero]
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h3
    rw [show 2 * (3 * k) = 3 * (2 * k) by ring, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_expand_mul, PowerSeries.coeff_dissect, add_zero]
  · have h3' : ¬ 3 ∣ 2 * n := fun h ↦ h3 (Nat.Coprime.dvd_of_dvd_mul_left (by decide) h)
    rw [PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ h3',
      PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ h3]

/-- Odd `2`-dissection of `expand 3 f`: `dissect 2 1 (expand 3 f) = X * expand 3 (dissect 2 1 f)`.
-/
theorem dissect_two_one_expand_three (f : R⟦X⟧) :
    dissect 2 1 (expand 3 (NeZero.ne 3) f) = X * expand 3 (NeZero.ne 3) (dissect 2 1 f) := by
  ext n
  rw [PowerSeries.coeff_dissect, ← pow_one (X : R⟦X⟧), PowerSeries.coeff_X_pow_mul']
  by_cases h3 : 3 ∣ 2 * n + 1
  · obtain ⟨m, hm⟩ := h3
    have hm_odd : m % 2 = 1 := by omega
    set k := m / 2
    have hnk : n = 3 * k + 1 := by omega
    have h2n1 : 2 * n + 1 = 3 * (2 * k + 1) := by omega
    rw [h2n1, PowerSeries.coeff_expand_mul, hnk]
    simp only [show 1 ≤ 3 * k + 1 by omega, ↓reduceIte, show 3 * k + 1 - 1 = 3 * k by omega,
      PowerSeries.coeff_expand_mul, PowerSeries.coeff_dissect]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ h3]
    split_ifs with h1
    · have hnd : ¬ 3 ∣ n - 1 := fun ⟨k, hk⟩ ↦ h3 ⟨2 * k + 1, by omega⟩
      exact (PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hnd).symm
    · rfl

/-- Pulling an `expand (2 * m) _ g` factor out of `dissect 2 r`. -/
theorem dissect_two_expand_even_mul {m k r : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (h : 2 * m = k)
    (hr : r < 2) (g f : R⟦X⟧) :
    dissect 2 r (expand k hk g * f) = expand m hm g * dissect 2 r f := by
  subst h
  rw [PowerSeries.expand_mul 2 (NeZero.ne 2) m hm]
  exact PowerSeries.dissect_expand_mul (NeZero.ne 2) hr _ f

/-- Pulling an `expand 2 _ g` factor out of `dissect 2 r`. -/
theorem dissect_two_expand_two_mul {r : ℕ} (hr : r < 2) (g f : R⟦X⟧) :
    dissect 2 r (expand 2 (NeZero.ne 2) g * f) = g * dissect 2 r f :=
  PowerSeries.dissect_expand_mul (NeZero.ne 2) hr g f

/-- `expand m (expand n f) = expand k f` when `m * n = k`. -/
theorem expand_expand_eq {m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) (h : m * n = k)
    (f : R⟦X⟧) : expand m hm (expand n hn f) = expand k hk f := by
  subst h; exact (PowerSeries.expand_mul m hm n hn f).symm

/-- `Ring.inverse` of a product of units. -/
theorem ringInverse_mul_of_isUnit {a b : R⟦X⟧} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse a * Ring.inverse b := by
  refine ((ha.mul hb).mul_left_cancel ?_).symm
  rw [Ring.mul_inverse_cancel _ (ha.mul hb),
    show a * b * (Ring.inverse a * Ring.inverse b) =
      (a * Ring.inverse a) * (b * Ring.inverse b) by ring,
    Ring.mul_inverse_cancel _ ha, Ring.mul_inverse_cancel _ hb, mul_one]

/-- `Ring.inverse` of a power of a unit. -/
theorem ringInverse_pow_of_isUnit {a : R⟦X⟧} (ha : IsUnit a) (n : ℕ) :
    Ring.inverse (a ^ n) = Ring.inverse a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ringInverse_mul_of_isUnit (ha.pow k) ha, ih]

/-- `Ring.inverse` of `Ring.inverse` of a unit. -/
theorem ringInverse_ringInverse_of_isUnit {a : R⟦X⟧} (ha : IsUnit a) :
    Ring.inverse (Ring.inverse a) = a := by
  rcases ha with ⟨u, rfl⟩
  simp

/-- Unit witness for any power of `expand m hm (pentagonalSeries R)`. -/
theorem isUnit_eta_pow {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    IsUnit (expand m hm (pentagonalSeries R) ^ k) :=
  (PowerSeries.isUnit_expand_pentagonalSeries R hm).pow k

/-- Unit witness for `Ring.inverse` of any unit. -/
theorem isUnit_ringInverse_of_isUnit {a : R⟦X⟧} (ha : IsUnit a) : IsUnit (Ring.inverse a) := by
  rcases ha with ⟨u, rfl⟩
  simp

/-- Rewrite `a = b * Ring.inverse u` from `a * u = b` when `u` is a unit. -/
theorem eq_mul_ringInverse_of_mul_eq {a b u : R⟦X⟧} (hu : IsUnit u) (h : a * u = b) :
    a = b * Ring.inverse u := by
  rw [← h, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

end DissectionHelpers

/-! ### 3. Modulo-$8$ and Modulo-$16$ Frobenius Helpers & Congruence Bridges -/

section CongruenceHelpers

/-- Coefficient of `dissect m r (schurSeries R)` is `schurCount (m * n + r)`. -/
theorem coeff_dissect_schurSeries (R : Type*) [CommRing R] (m r n : ℕ) :
    coeff n (dissect m r (schurSeries R)) = (schurCount (m * n + r) : R) := by
  rw [PowerSeries.coeff_dissect, coeff_schurSeries]

/-- Reduction of `dissect m r (schurSeries ℤ)` to `(ZMod d)⟦X⟧`. -/
theorem map_dissect_schurSeries (d m r : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod d)) (dissect m r (schurSeries ℤ)) =
      dissect m r (schurSeries (ZMod d)) := by
  rw [← PowerSeries.dissect_map, map_schurSeries]

/-- If `dissect m r (schurSeries (ZMod d)) = 0`, then `S(m * n + r) ≡ 0 [MOD d]` for all `n`. -/
theorem schurCount_modEq_zero_of_dissect_eq_zero {d m r : ℕ}
    (h : dissect m r (schurSeries (ZMod d)) = 0) (n : ℕ) :
    schurCount (m * n + r) ≡ 0 [MOD d] := by
  have hc := congrArg (coeff n) h
  rw [coeff_dissect_schurSeries, map_zero] at hc
  exact (ZMod.natCast_eq_zero_iff _ _).mp hc |> fun hd ↦ Nat.modEq_zero_iff_dvd.mpr hd

/-- If `dissect m r (schurSeries (ZMod d)) = expand 2 _ g` (a function of $q^2$), then
`S(2 * m * n + (m + r)) ≡ 0 [MOD d]` for all `n`. -/
theorem schurCount_modEq_zero_of_dissect_eq_expand_two {d m r : ℕ} {g : (ZMod d)⟦X⟧}
    (h : dissect m r (schurSeries (ZMod d)) = expand 2 (NeZero.ne 2) g) (n : ℕ) :
    schurCount (2 * m * n + (m + r)) ≡ 0 [MOD d] := by
  have h1 : dissect 2 1 (dissect m r (schurSeries (ZMod d))) = 0 := by
    rw [h]
    exact PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 2) (by omega) (by omega) g
  rw [dissect_dissect, mul_one, mul_comm m 2] at h1
  exact schurCount_modEq_zero_of_dissect_eq_zero h1 n

/-- If two dissections of `schurSeries (ZMod d)` agree, the corresponding `schurCount` sequences
are congruent modulo `d`. -/
theorem schurCount_modEq_of_dissect_eq {d m₁ r₁ m₂ r₂ : ℕ}
    (h : dissect m₁ r₁ (schurSeries (ZMod d)) = dissect m₂ r₂ (schurSeries (ZMod d))) (n : ℕ) :
    schurCount (m₁ * n + r₁) ≡ schurCount (m₂ * n + r₂) [MOD d] := by
  have hc := congrArg (coeff n) h
  rw [coeff_dissect_schurSeries, coeff_dissect_schurSeries] at hc
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hc

/-- Modulo-$16$ Frobenius under a factor of `2`:
$2 f_m^{8k} g = 2 f_{2m}^{4k} g$ in $(\mathbb{Z}/16\mathbb{Z})[[X]]$. -/
theorem two_nsmul_eta_pow_eight_zmod16 {m : ℕ} (hm : m ≠ 0) (k : ℕ) (g : (ZMod 16)⟦X⟧) :
    (2 : ℕ) • (expand m hm (pentagonalSeries (ZMod 16)) ^ (8 * k) * g) =
      (2 : ℕ) • (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 16)) ^ (4 * k) * g) := by
  refine PowerSeries.two_nsmul_eq_of_map_zmod8_zmod16 ?_
  simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 hm k]

/-- Modulo-$16$ inverse Frobenius under a factor of `2`:
$2 f_m^{-8k} g = 2 f_{2m}^{-4k} g$ in $(\mathbb{Z}/16\mathbb{Z})[[X]]$. -/
theorem two_nsmul_inv_eta_pow_eight_zmod16 {m : ℕ} (hm : m ≠ 0) (k : ℕ) (g : (ZMod 16)⟦X⟧) :
    (2 : ℕ) • (Ring.inverse (expand m hm (pentagonalSeries (ZMod 16))) ^ (8 * k) * g) =
      (2 : ℕ) • (Ring.inverse (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 16))) ^ (4 * k) * g) := by
  refine PowerSeries.two_nsmul_eq_of_map_zmod8_zmod16 ?_
  simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit _
    (PowerSeries.isUnit_expand_pentagonalSeries _ _),
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.ringInverse_expand_pentagonalSeries_pow_eight_zmod8 hm k]

/-- Modulo-$16$ Frobenius under a factor of `4`:
$4 f_m^{4k} g = 4 f_{2m}^{2k} g$ in $(\mathbb{Z}/16\mathbb{Z})[[X]]$. -/
theorem four_nsmul_eta_pow_four_zmod16 {m : ℕ} (hm : m ≠ 0) (k : ℕ) (g : (ZMod 16)⟦X⟧) :
    (4 : ℕ) • (expand m hm (pentagonalSeries (ZMod 16)) ^ (4 * k) * g) =
      (4 : ℕ) • (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 16)) ^ (2 * k) * g) := by
  refine PowerSeries.four_nsmul_eq_of_map_zmod4_zmod16 ?_
  simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.expand_pentagonalSeries_pow_four_zmod4 hm k]

/-- Modulo-$16$ inverse Frobenius under a factor of `4`:
$4 f_m^{-4k} g = 4 f_{2m}^{-2k} g$ in $(\mathbb{Z}/16\mathbb{Z})[[X]]$. -/
theorem four_nsmul_inv_eta_pow_four_zmod16 {m : ℕ} (hm : m ≠ 0) (k : ℕ) (g : (ZMod 16)⟦X⟧) :
    (4 : ℕ) • (Ring.inverse (expand m hm (pentagonalSeries (ZMod 16))) ^ (4 * k) * g) =
      (4 : ℕ) • (Ring.inverse (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 16))) ^ (2 * k) * g) := by
  refine PowerSeries.four_nsmul_eq_of_map_zmod4_zmod16 ?_
  simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit _
    (PowerSeries.isUnit_expand_pentagonalSeries _ _),
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.ringInverse_expand_pentagonalSeries_pow_four_zmod4 hm k]

/-- Modulo-$16$ Frobenius under a factor of `8`:
$8 f_m^{2k} g = 8 f_{2m}^k g$ in $(\mathbb{Z}/16\mathbb{Z})[[X]]$. -/
theorem eight_nsmul_eta_pow_two_zmod16 {m : ℕ} (hm : m ≠ 0) (k : ℕ) (g : (ZMod 16)⟦X⟧) :
    (8 : ℕ) • (expand m hm (pentagonalSeries (ZMod 16)) ^ (2 * k) * g) =
      (8 : ℕ) • (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 16)) ^ k * g) := by
  refine PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_
  simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.expand_pentagonalSeries_sq_zmod2 hm k]

/-- Modulo-$16$ inverse Frobenius under a factor of `8`:
$8 f_m^{-2k} g = 8 f_{2m}^{-k} g$ in $(\mathbb{Z}/16\mathbb{Z})[[X]]$. -/
theorem eight_nsmul_inv_eta_pow_two_zmod16 {m : ℕ} (hm : m ≠ 0) (k : ℕ) (g : (ZMod 16)⟦X⟧) :
    (8 : ℕ) • (Ring.inverse (expand m hm (pentagonalSeries (ZMod 16))) ^ (2 * k) * g) =
      (8 : ℕ) • (Ring.inverse (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 16))) ^ k * g) := by
  refine PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_
  simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit _
    (PowerSeries.isUnit_expand_pentagonalSeries _ _),
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.ringInverse_expand_pentagonalSeries_sq_zmod2 hm k]

/-- Modulo-$8$ Frobenius under a factor of `2`:
$2 f_m^{4k} g = 2 f_{2m}^{2k} g$ in $(\mathbb{Z}/8\mathbb{Z})[[X]]$. -/
theorem two_nsmul_eta_pow_four_zmod8 {m : ℕ} (hm : m ≠ 0) (k : ℕ) (g : (ZMod 8)⟦X⟧) :
    (2 : ℕ) • (expand m hm (pentagonalSeries (ZMod 8)) ^ (4 * k) * g) =
      (2 : ℕ) • (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 8)) ^ (2 * k) * g) := by
  refine PowerSeries.two_nsmul_eq_of_map_zmod4_zmod8 ?_
  simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.expand_pentagonalSeries_pow_four_zmod4 hm k]

/-- Modulo-$8$ inverse Frobenius under a factor of `2`:
$2 f_m^{-4k} g = 2 f_{2m}^{-2k} g$ in $(\mathbb{Z}/8\mathbb{Z})[[X]]$. -/
theorem two_nsmul_inv_eta_pow_four_zmod8 {m : ℕ} (hm : m ≠ 0) (k : ℕ) (g : (ZMod 8)⟦X⟧) :
    (2 : ℕ) • (Ring.inverse (expand m hm (pentagonalSeries (ZMod 8))) ^ (4 * k) * g) =
      (2 : ℕ) • (Ring.inverse (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 8))) ^ (2 * k) * g) := by
  refine PowerSeries.two_nsmul_eq_of_map_zmod4_zmod8 ?_
  simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit _
    (PowerSeries.isUnit_expand_pentagonalSeries _ _),
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.ringInverse_expand_pentagonalSeries_pow_four_zmod4 hm k]

/-- Modulo-$8$ Frobenius under a factor of `4`:
$4 f_m^{2k} g = 4 f_{2m}^k g$ in $(\mathbb{Z}/8\mathbb{Z})[[X]]$. -/
theorem four_nsmul_eta_pow_two_zmod8 {m : ℕ} (hm : m ≠ 0) (k : ℕ) (g : (ZMod 8)⟦X⟧) :
    (4 : ℕ) • (expand m hm (pentagonalSeries (ZMod 8)) ^ (2 * k) * g) =
      (4 : ℕ) • (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 8)) ^ k * g) := by
  refine PowerSeries.four_nsmul_eq_of_map_zmod2_zmod8 ?_
  simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.expand_pentagonalSeries_sq_zmod2 hm k]

/-- Modulo-$8$ inverse Frobenius under a factor of `4`:
$4 f_m^{-2k} g = 4 f_{2m}^{-k} g$ in $(\mathbb{Z}/8\mathbb{Z})[[X]]$. -/
theorem four_nsmul_inv_eta_pow_two_zmod8 {m : ℕ} (hm : m ≠ 0) (k : ℕ) (g : (ZMod 8)⟦X⟧) :
    (4 : ℕ) • (Ring.inverse (expand m hm (pentagonalSeries (ZMod 8))) ^ (2 * k) * g) =
      (4 : ℕ) • (Ring.inverse (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 8))) ^ k * g) := by
  refine PowerSeries.four_nsmul_eq_of_map_zmod2_zmod8 ?_
  simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit _
    (PowerSeries.isUnit_expand_pentagonalSeries _ _),
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.ringInverse_expand_pentagonalSeries_sq_zmod2 hm k]

end CongruenceHelpers

end Papers.arxiv_2308_06425
