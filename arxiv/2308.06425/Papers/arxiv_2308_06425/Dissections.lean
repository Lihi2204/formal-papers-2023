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

public import Papers.arxiv_2308_06425.EtaPreliminaries

/-!
# Generating-Function Dissections for Schur-Type Overpartitions

All $2$-, $4$-, and $8$-dissections of the generating function $\sum_{n \ge 0} S(n)\, q^n$ over an
arbitrary commutative ring `R`, derived under standard Lean axioms from the eta-quotient identity
and the preliminary $2$-dissection identities of `Papers.arxiv_2308_06425.EtaPreliminaries`.

## Main declarations

* `Papers.arxiv_2308_06425.dissect_two_zero_schurSeries`,
  `Papers.arxiv_2308_06425.dissect_two_one_schurSeries`: the two $2$-dissections of `schurSeries`.
* `Papers.arxiv_2308_06425.dissect_four_zero_schurSeries`,
  `Papers.arxiv_2308_06425.dissect_four_one_schurSeries`,
  `Papers.arxiv_2308_06425.dissect_four_two_schurSeries`,
  `Papers.arxiv_2308_06425.dissect_four_three_schurSeries`: the four $4$-dissections of
  `schurSeries`.
* `Papers.arxiv_2308_06425.dissect_eight_zero_schurSeries`,
  `Papers.arxiv_2308_06425.dissect_eight_one_schurSeries`,
  `Papers.arxiv_2308_06425.dissect_eight_two_schurSeries`,
  `Papers.arxiv_2308_06425.dissect_eight_three_schurSeries`,
  `Papers.arxiv_2308_06425.dissect_eight_four_schurSeries`,
  `Papers.arxiv_2308_06425.dissect_eight_five_schurSeries`,
  `Papers.arxiv_2308_06425.dissect_eight_six_schurSeries`,
  `Papers.arxiv_2308_06425.dissect_eight_seven_schurSeries`: the eight $8$-dissections of
  `schurSeries`.

## Source correspondence

Section 3 (`arXiv:2308.06425v1`, `main.tex` lines 232–340): Theorem 6, Theorem 7
(`\label{4diss}`–`\label{4diss_3}`), and Theorem 8
(`\label{8diss}`–`\label{8diss_7}`).

## Formalization Notes

In the intermediate display of the proof of `\eqref{8diss}` and `\eqref{8diss_4}` (`main.tex` line
321), the paper prints $f_{24}^6$ in place of $f_{24}^2$ in the odd term of the substituted
$1/(f_1 f_3)$ identity (`lemma_L3_inv_prod`); the subsequent lines and the theorem statements
`\eqref{8diss}` and `\eqref{8diss_4}` themselves use the correct exponent $f_{24}^2$.
-/

public section

namespace Papers.arxiv_2308_06425

open PowerSeries (X dissect expand pentagonalSeries)
open scoped PowerSeries

variable {R : Type*} [CommRing R]

local notation "f₁" => pentagonalSeries R
local notation "f₂" => expand 2 (NeZero.ne 2) (pentagonalSeries R)
local notation "f₃" => expand 3 (NeZero.ne 3) (pentagonalSeries R)
local notation "f₄" => expand 4 (NeZero.ne 4) (pentagonalSeries R)
local notation "f₆" => expand 6 (NeZero.ne 6) (pentagonalSeries R)
local notation "f₈" => expand 8 (NeZero.ne 8) (pentagonalSeries R)
local notation "f₁₂" => expand 12 (NeZero.ne 12) (pentagonalSeries R)
local notation "f₁₆" => expand 16 (NeZero.ne 16) (pentagonalSeries R)
local notation "f₂₄" => expand 24 (NeZero.ne 24) (pentagonalSeries R)
local notation "f₄₈" => expand 48 (NeZero.ne 48) (pentagonalSeries R)

/-! ### 1. Algebraic Fraction and Expansion Helpers -/

private lemma eta_frac_eq {n₁ d₁ n₂ d₂ : R⟦X⟧} (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂)
    (h : n₁ * d₂ = n₂ * d₁) :
    n₁ * Ring.inverse d₁ = n₂ * Ring.inverse d₂ := by
  refine (hd₁.mul hd₂).mul_right_cancel ?_
  calc
    n₁ * Ring.inverse d₁ * (d₁ * d₂) = n₁ * (Ring.inverse d₁ * d₁) * d₂ := by ring
    _ = n₁ * d₂ := by rw [Ring.inverse_mul_cancel _ hd₁, mul_one]
    _ = n₂ * d₁ := h
    _ = n₂ * (Ring.inverse d₂ * d₂) * d₁ := by rw [Ring.inverse_mul_cancel _ hd₂, mul_one]
    _ = n₂ * Ring.inverse d₂ * (d₁ * d₂) := by ring

private lemma eta_frac_mul_eq {n₁ d₁ n₂ d₂ n d : R⟦X⟧}
    (hd : IsUnit (d₁ * d₂ * d)) (h : n₁ * n₂ * d = n * d₁ * d₂) :
    (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) = n * Ring.inverse d := by
  rcases IsUnit.mul_iff.mp hd with ⟨hd12, hd'⟩
  rcases IsUnit.mul_iff.mp hd12 with ⟨hd₁, hd₂⟩
  rw [show (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) =
      (n₁ * n₂) * Ring.inverse (d₁ * d₂) by
    rw [ringInverse_mul_of_isUnit hd₁ hd₂]; ring]
  exact eta_frac_eq hd12 hd' (by linear_combination h)

private lemma eta_frac_mul3_eq {n₁ d₁ n₂ d₂ n₃ d₃ n d : R⟦X⟧}
    (hd : IsUnit (d₁ * d₂ * d₃ * d)) (h : n₁ * n₂ * n₃ * d = n * d₁ * d₂ * d₃) :
    (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) * (n₃ * Ring.inverse d₃) =
      n * Ring.inverse d := by
  rcases IsUnit.mul_iff.mp hd with ⟨hd123, hd'⟩
  rcases IsUnit.mul_iff.mp hd123 with ⟨hd12, hd₃⟩
  rcases IsUnit.mul_iff.mp hd12 with ⟨hd₁, hd₂⟩
  rw [show (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) * (n₃ * Ring.inverse d₃) =
      (n₁ * n₂ * n₃) * Ring.inverse (d₁ * d₂ * d₃) by
    rw [ringInverse_mul_of_isUnit hd12 hd₃, ringInverse_mul_of_isUnit hd₁ hd₂]; ring]
  exact eta_frac_eq hd123 hd' (by linear_combination h)

private lemma expand_two_f2 : expand 2 (NeZero.ne 2) f₂ = f₄ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl _

private lemma expand_two_f3 : expand 2 (NeZero.ne 2) f₃ = f₆ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl _

private lemma expand_two_f4 : expand 2 (NeZero.ne 2) f₄ = f₈ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl _

private lemma expand_two_f6 : expand 2 (NeZero.ne 2) f₆ = f₁₂ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl _

private lemma expand_two_f8 : expand 2 (NeZero.ne 2) f₈ = f₁₆ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl _

private lemma expand_two_f12 : expand 2 (NeZero.ne 2) f₁₂ = f₂₄ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl _

private lemma expand_two_f24 : expand 2 (NeZero.ne 2) f₂₄ = f₄₈ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 24) (NeZero.ne 48) rfl _

private lemma expand_three_inv_sq :
    Ring.inverse (f₃ ^ 2) =
      f₂₄ ^ 5 * Ring.inverse (f₆ ^ 5 * f₄₈ ^ 2) +
        (2 : ℕ) • (X ^ 3 * (f₁₂ ^ 2 * f₄₈ ^ 2 * Ring.inverse (f₆ ^ 5 * f₂₄))) := by
  have h := congrArg (expand 3 (NeZero.ne 3)) (lemma_L4_inv_sq (R := R))
  simp only [map_add, map_nsmul, map_mul, map_pow, PowerSeries.expand_X,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 16) (NeZero.ne 48) rfl] at h
  exact h

private lemma expand_three_inv_pow_four :
    Ring.inverse (f₃ ^ 4) =
      f₁₂ ^ 14 * Ring.inverse (f₆ ^ 14 * f₂₄ ^ 4) +
        (4 : ℕ) • (X ^ 3 * (f₁₂ ^ 2 * f₂₄ ^ 4 * Ring.inverse (f₆ ^ 10))) := by
  have h := congrArg (expand 3 (NeZero.ne 3)) (lemma_L4_inv_pow_four (R := R))
  simp only [map_add, map_nsmul, map_mul, map_pow, PowerSeries.expand_X,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl] at h
  exact h

private lemma mul_two_dissect_1_3 {P A₀ A₁ B₀ B₁ : R⟦X⟧} :
    P * (A₀ + (2 : ℕ) • (X * A₁)) * (B₀ + (4 : ℕ) • (X ^ 3 * B₁)) =
      (P * A₀ * B₀ + (8 : ℕ) • (X ^ 4 * (P * A₁ * B₁))) +
        X * ((2 : ℕ) • (P * A₁ * B₀) + (4 : ℕ) • (X ^ 2 * (P * A₀ * B₁))) := by
  simp only [nsmul_eq_mul]; ring

private lemma mul_two_dissect_3_1 {P A₀ A₁ B₀ B₁ : R⟦X⟧} :
    P * (A₀ + (2 : ℕ) • (X ^ 3 * A₁)) * (B₀ + (4 : ℕ) • (X * B₁)) =
      (P * A₀ * B₀ + (8 : ℕ) • (X ^ 4 * (P * A₁ * B₁))) +
        X * ((4 : ℕ) • (P * A₀ * B₁) + (2 : ℕ) • (X ^ 2 * (P * A₁ * B₀))) := by
  simp only [nsmul_eq_mul]; ring

private lemma mul_two_dissect_1_3' {P A₀ A₁ B₀ B₁ : R⟦X⟧} :
    P * (A₀ + X * A₁) * (B₀ + (4 : ℕ) • (X ^ 3 * B₁)) =
      (P * A₀ * B₀ + (4 : ℕ) • (X ^ 4 * (P * A₁ * B₁))) +
        X * (P * A₁ * B₀ + (4 : ℕ) • (X ^ 2 * (P * A₀ * B₁))) := by
  simp only [nsmul_eq_mul]; ring

private lemma mul_two_dissect_sub_add {P A₀ A₁ B₀ B₁ : R⟦X⟧} :
    P * (A₀ - X * A₁) * (B₀ + (4 : ℕ) • (X * B₁)) =
      (P * A₀ * B₀ - (4 : ℕ) • (X ^ 2 * (P * A₁ * B₁))) +
        X * ((4 : ℕ) • (P * A₀ * B₁) - P * A₁ * B₀) := by
  simp only [nsmul_eq_mul]; ring

/-! ### 2. The $2$-Dissections of $S(n)$ -/

private lemma schurSeries_two_dissection :
    schurSeries R =
      expand 2 (NeZero.ne 2) (f₂ * f₈ * f₁₂ ^ 2 * Ring.inverse (f₁ * f₃ * f₄ * f₆ * f₂₄)) +
        X * expand 2 (NeZero.ne 2) (f₄ ^ 2 * f₂₄ * Ring.inverse (f₁ * f₃ * f₈ * f₁₂)) := by
  have hsplit : schurSeries R = (f₂ * Ring.inverse (f₆ ^ 2)) * (f₃ * Ring.inverse f₁) := by
    rw [schurSeries_eq_eta_quotient]
    exact (eta_frac_mul_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)).symm
  rw [hsplit, lemma_eq3, mul_add]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, and_self, expand_two_f2, expand_two_f3, expand_two_f4, expand_two_f6,
    expand_two_f8, expand_two_f12, expand_two_f24]
  have h0 :
      (f₂ * Ring.inverse (f₆ ^ 2)) *
          (f₄ * f₆ * f₁₆ * f₂₄ ^ 2 * Ring.inverse (f₂ ^ 2 * f₈ * f₁₂ * f₄₈)) =
        f₄ * f₁₆ * f₂₄ ^ 2 * Ring.inverse (f₂ * f₆ * f₈ * f₁₂ * f₄₈) :=
    eta_frac_mul_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have h1 :
      (f₂ * Ring.inverse (f₆ ^ 2)) *
          (f₆ * f₈ ^ 2 * f₄₈ * Ring.inverse (f₂ ^ 2 * f₁₆ * f₂₄)) =
        f₈ ^ 2 * f₄₈ * Ring.inverse (f₂ * f₆ * f₁₆ * f₂₄) :=
    eta_frac_mul_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  rw [h0, mul_left_comm _ X, h1]

/-- Even $2$-dissection of the Schur-type overpartition generating function:
$$\sum_{n=0}^{\infty} S(2n)\, q^n = \frac{f_2 f_8 f_{12}^2}{f_1 f_3 f_4 f_6 f_{24}}.$$ -/
theorem dissect_two_zero_schurSeries :
    dissect 2 0 (schurSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R)) :=
  PowerSeries.dissect_two_zero_of_eq schurSeries_two_dissection

/-- Odd $2$-dissection of the Schur-type overpartition generating function:
$$\sum_{n=0}^{\infty} S(2n+1)\, q^n = \frac{f_4^2 f_{24}}{f_1 f_3 f_8 f_{12}}.$$ -/
theorem dissect_two_one_schurSeries :
    dissect 2 1 (schurSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 24 (NeZero.ne 24) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) :=
  PowerSeries.dissect_two_one_of_eq schurSeries_two_dissection

/-! ### 3. The $4$-Dissections of $S(n)$ -/

private lemma dissect_two_one_two_dissection :
    dissect 2 1 (schurSeries R) =
      expand 2 (NeZero.ne 2) (f₂ * f₄ * f₆ ^ 4 * Ring.inverse (f₁ ^ 2 * f₃ ^ 4 * f₁₂)) +
        X * expand 2 (NeZero.ne 2)
          (f₂ ^ 7 * f₁₂ ^ 3 * Ring.inverse (f₁ ^ 4 * f₃ ^ 2 * f₄ ^ 3 * f₆ ^ 2)) := by
  have hsplit : dissect 2 1 (schurSeries R) =
      (f₄ ^ 2 * f₂₄ * Ring.inverse (f₈ * f₁₂)) * (1 * Ring.inverse (f₁ * f₃)) := by
    rw [dissect_two_one_schurSeries]
    exact (eta_frac_mul_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)).symm
  rw [hsplit, one_mul, lemma_L3_inv_prod, mul_add]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_two_f2, expand_two_f3, expand_two_f4, expand_two_f6, expand_two_f12]
  have h0 :
      (f₄ ^ 2 * f₂₄ * Ring.inverse (f₈ * f₁₂)) *
          (f₈ ^ 2 * f₁₂ ^ 5 * Ring.inverse (f₂ ^ 2 * f₄ * f₆ ^ 4 * f₂₄ ^ 2)) =
        f₄ * f₈ * f₁₂ ^ 4 * Ring.inverse (f₂ ^ 2 * f₆ ^ 4 * f₂₄) :=
    eta_frac_mul_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have h1 :
      (f₄ ^ 2 * f₂₄ * Ring.inverse (f₈ * f₁₂)) *
          (f₄ ^ 5 * f₂₄ ^ 2 * Ring.inverse (f₂ ^ 4 * f₆ ^ 2 * f₈ ^ 2 * f₁₂)) =
        f₄ ^ 7 * f₂₄ ^ 3 * Ring.inverse (f₂ ^ 4 * f₆ ^ 2 * f₈ ^ 3 * f₁₂ ^ 2) :=
    eta_frac_mul_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  rw [h0, mul_left_comm _ X, h1]

private lemma dissect_two_zero_two_dissection :
    dissect 2 0 (schurSeries R) =
      expand 2 (NeZero.ne 2)
          (f₄ ^ 3 * f₆ ^ 7 * Ring.inverse (f₁ * f₂ ^ 2 * f₃ ^ 5 * f₁₂ ^ 3)) +
        X * expand 2 (NeZero.ne 2)
          (f₂ ^ 4 * f₆ * f₁₂ * Ring.inverse (f₁ ^ 3 * f₃ ^ 3 * f₄)) := by
  have hsplit : dissect 2 0 (schurSeries R) =
      (f₂ * f₈ * f₁₂ ^ 2 * Ring.inverse (f₄ * f₆ * f₂₄)) * (1 * Ring.inverse (f₁ * f₃)) := by
    rw [dissect_two_zero_schurSeries]
    exact (eta_frac_mul_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)).symm
  rw [hsplit, one_mul, lemma_L3_inv_prod, mul_add]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_two_f2, expand_two_f3, expand_two_f4, expand_two_f6, expand_two_f12]
  have h0 :
      (f₂ * f₈ * f₁₂ ^ 2 * Ring.inverse (f₄ * f₆ * f₂₄)) *
          (f₈ ^ 2 * f₁₂ ^ 5 * Ring.inverse (f₂ ^ 2 * f₄ * f₆ ^ 4 * f₂₄ ^ 2)) =
        f₈ ^ 3 * f₁₂ ^ 7 * Ring.inverse (f₂ * f₄ ^ 2 * f₆ ^ 5 * f₂₄ ^ 3) :=
    eta_frac_mul_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have h1 :
      (f₂ * f₈ * f₁₂ ^ 2 * Ring.inverse (f₄ * f₆ * f₂₄)) *
          (f₄ ^ 5 * f₂₄ ^ 2 * Ring.inverse (f₂ ^ 4 * f₆ ^ 2 * f₈ ^ 2 * f₁₂)) =
        f₄ ^ 4 * f₁₂ * f₂₄ * Ring.inverse (f₂ ^ 3 * f₆ ^ 3 * f₈) :=
    eta_frac_mul_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  rw [h0, mul_left_comm _ X, h1]

/-- $4$-dissection of `schurSeries` at residue $0 \pmod 4$:
$$\sum_{n=0}^{\infty} S(4n)\, q^n = \frac{f_4^3 f_6^7}{f_1 f_2^2 f_3^5 f_{12}^3}.$$ -/
theorem dissect_four_zero_schurSeries :
    dissect 4 0 (schurSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 7 *
        Ring.inverse (pentagonalSeries R *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 5 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3) := by
  rw [show dissect 4 0 (schurSeries R) = dissect 2 0 (dissect 2 0 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_zero_of_eq dissect_two_zero_two_dissection

/-- $4$-dissection of `schurSeries` at residue $1 \pmod 4$:
$$\sum_{n=0}^{\infty} S(4n+1)\, q^n = \frac{f_2 f_4 f_6^4}{f_1^2 f_3^4 f_{12}}.$$ -/
theorem dissect_four_one_schurSeries :
    dissect 4 1 (schurSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) := by
  rw [show dissect 4 1 (schurSeries R) = dissect 2 0 (dissect 2 1 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_zero_of_eq dissect_two_one_two_dissection

/-- $4$-dissection of `schurSeries` at residue $2 \pmod 4$:
$$\sum_{n=0}^{\infty} S(4n+2)\, q^n = \frac{f_2^4 f_6 f_{12}}{f_1^3 f_3^3 f_4}.$$ -/
theorem dissect_four_two_schurSeries :
    dissect 4 2 (schurSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 3 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
  rw [show dissect 4 2 (schurSeries R) = dissect 2 1 (dissect 2 0 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_one_of_eq dissect_two_zero_two_dissection

/-- $4$-dissection of `schurSeries` at residue $3 \pmod 4$:
$$\sum_{n=0}^{\infty} S(4n+3)\, q^n = \frac{f_2^7 f_{12}^3}{f_1^4 f_3^2 f_4^3 f_6^2}.$$ -/
theorem dissect_four_three_schurSeries :
    dissect 4 3 (schurSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 7 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
        Ring.inverse (pentagonalSeries R ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) := by
  rw [show dissect 4 3 (schurSeries R) = dissect 2 1 (dissect 2 1 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_one_of_eq dissect_two_one_two_dissection

/-! ### 4. The $8$-Dissections of $S(n)$ -/

private lemma dissect_four_one_two_dissection :
    dissect 4 1 (schurSeries R) =
      expand 2 (NeZero.ne 2)
          (f₂ * f₄ ^ 5 * f₆ ^ 13 * Ring.inverse (f₁ ^ 4 * f₃ ^ 10 * f₈ ^ 2 * f₁₂ ^ 4) +
            (8 : ℕ) • (X ^ 2 * f₂ ^ 3 * f₆ * f₈ ^ 2 * f₁₂ ^ 4 *
              Ring.inverse (f₁ ^ 4 * f₃ ^ 6 * f₄))) +
        X * expand 2 (NeZero.ne 2)
          ((2 : ℕ) • (f₂ ^ 3 * f₆ ^ 13 * f₈ ^ 2 *
              Ring.inverse (f₁ ^ 4 * f₃ ^ 10 * f₄ * f₁₂ ^ 4)) +
            (4 : ℕ) • (X * f₂ * f₄ ^ 5 * f₆ * f₁₂ ^ 4 *
              Ring.inverse (f₁ ^ 4 * f₃ ^ 6 * f₈ ^ 2))) := by
  have hsplit : dissect 4 1 (schurSeries R) =
      (f₂ * f₄ * f₆ ^ 4 * Ring.inverse f₁₂) *
        (1 * Ring.inverse (f₁ ^ 2)) * (1 * Ring.inverse (f₃ ^ 4)) := by
    rw [dissect_four_one_schurSeries]
    exact (eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)).symm
  rw [hsplit, one_mul, one_mul, lemma_L4_inv_sq, expand_three_inv_pow_four, mul_two_dissect_1_3]
  simp only [map_add, map_nsmul, map_mul, map_pow, PowerSeries.expand_X,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_two_f2, expand_two_f3, expand_two_f4, expand_two_f6, expand_two_f8, expand_two_f12]
  have ht1 :
      (f₂ * f₄ * f₆ ^ 4 * Ring.inverse f₁₂) *
          (f₈ ^ 5 * Ring.inverse (f₂ ^ 5 * f₁₆ ^ 2)) *
          (f₁₂ ^ 14 * Ring.inverse (f₆ ^ 14 * f₂₄ ^ 4)) =
        f₄ * f₈ ^ 5 * f₁₂ ^ 13 * Ring.inverse (f₂ ^ 4 * f₆ ^ 10 * f₁₆ ^ 2 * f₂₄ ^ 4) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht2 :
      (f₂ * f₄ * f₆ ^ 4 * Ring.inverse f₁₂) *
          (f₄ ^ 2 * f₁₆ ^ 2 * Ring.inverse (f₂ ^ 5 * f₈)) *
          (f₁₂ ^ 2 * f₂₄ ^ 4 * Ring.inverse (f₆ ^ 10)) =
        f₄ ^ 3 * f₁₂ * f₁₆ ^ 2 * f₂₄ ^ 4 * Ring.inverse (f₂ ^ 4 * f₆ ^ 6 * f₈) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht3 :
      (f₂ * f₄ * f₆ ^ 4 * Ring.inverse f₁₂) *
          (f₄ ^ 2 * f₁₆ ^ 2 * Ring.inverse (f₂ ^ 5 * f₈)) *
          (f₁₂ ^ 14 * Ring.inverse (f₆ ^ 14 * f₂₄ ^ 4)) =
        f₄ ^ 3 * f₁₂ ^ 13 * f₁₆ ^ 2 * Ring.inverse (f₂ ^ 4 * f₆ ^ 10 * f₈ * f₂₄ ^ 4) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht4 :
      (f₂ * f₄ * f₆ ^ 4 * Ring.inverse f₁₂) *
          (f₈ ^ 5 * Ring.inverse (f₂ ^ 5 * f₁₆ ^ 2)) *
          (f₁₂ ^ 2 * f₂₄ ^ 4 * Ring.inverse (f₆ ^ 10)) =
        f₄ * f₈ ^ 5 * f₁₂ * f₂₄ ^ 4 * Ring.inverse (f₂ ^ 4 * f₆ ^ 6 * f₁₆ ^ 2) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  rw [ht1, ht2, ht3, ht4]
  simp only [nsmul_eq_mul]; ring

private lemma dissect_four_three_two_dissection :
    dissect 4 3 (schurSeries R) =
      expand 2 (NeZero.ne 2)
          (f₂ ^ 11 * f₆ ^ 3 * f₁₂ ^ 5 * Ring.inverse (f₁ ^ 7 * f₃ ^ 7 * f₄ ^ 4 * f₂₄ ^ 2) +
            (8 : ℕ) • (X ^ 2 * f₄ ^ 4 * f₆ ^ 5 * f₂₄ ^ 2 *
              Ring.inverse (f₁ ^ 3 * f₂ * f₃ ^ 7 * f₁₂))) +
        X * expand 2 (NeZero.ne 2)
          ((4 : ℕ) • (f₄ ^ 4 * f₆ ^ 3 * f₁₂ ^ 5 *
              Ring.inverse (f₁ ^ 3 * f₂ * f₃ ^ 7 * f₂₄ ^ 2)) +
            (2 : ℕ) • (X * f₂ ^ 11 * f₆ ^ 5 * f₂₄ ^ 2 *
              Ring.inverse (f₁ ^ 7 * f₃ ^ 7 * f₄ ^ 4 * f₁₂))) := by
  have hsplit : dissect 4 3 (schurSeries R) =
      (f₂ ^ 7 * f₁₂ ^ 3 * Ring.inverse (f₄ ^ 3 * f₆ ^ 2)) *
        (1 * Ring.inverse (f₃ ^ 2)) * (1 * Ring.inverse (f₁ ^ 4)) := by
    rw [dissect_four_three_schurSeries]
    exact (eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)).symm
  rw [hsplit, one_mul, one_mul, expand_three_inv_sq, lemma_L4_inv_pow_four, mul_two_dissect_3_1]
  simp only [map_add, map_nsmul, map_mul, map_pow, PowerSeries.expand_X,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_two_f2, expand_two_f3, expand_two_f4, expand_two_f6, expand_two_f12, expand_two_f24]
  have ht1 :
      (f₂ ^ 7 * f₁₂ ^ 3 * Ring.inverse (f₄ ^ 3 * f₆ ^ 2)) *
          (f₂₄ ^ 5 * Ring.inverse (f₆ ^ 5 * f₄₈ ^ 2)) *
          (f₄ ^ 14 * Ring.inverse (f₂ ^ 14 * f₈ ^ 4)) =
        f₄ ^ 11 * f₁₂ ^ 3 * f₂₄ ^ 5 * Ring.inverse (f₂ ^ 7 * f₆ ^ 7 * f₈ ^ 4 * f₄₈ ^ 2) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht2 :
      (f₂ ^ 7 * f₁₂ ^ 3 * Ring.inverse (f₄ ^ 3 * f₆ ^ 2)) *
          (f₁₂ ^ 2 * f₄₈ ^ 2 * Ring.inverse (f₆ ^ 5 * f₂₄)) *
          (f₄ ^ 2 * f₈ ^ 4 * Ring.inverse (f₂ ^ 10)) =
        f₈ ^ 4 * f₁₂ ^ 5 * f₄₈ ^ 2 * Ring.inverse (f₂ ^ 3 * f₄ * f₆ ^ 7 * f₂₄) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht3 :
      (f₂ ^ 7 * f₁₂ ^ 3 * Ring.inverse (f₄ ^ 3 * f₆ ^ 2)) *
          (f₂₄ ^ 5 * Ring.inverse (f₆ ^ 5 * f₄₈ ^ 2)) *
          (f₄ ^ 2 * f₈ ^ 4 * Ring.inverse (f₂ ^ 10)) =
        f₈ ^ 4 * f₁₂ ^ 3 * f₂₄ ^ 5 * Ring.inverse (f₂ ^ 3 * f₄ * f₆ ^ 7 * f₄₈ ^ 2) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht4 :
      (f₂ ^ 7 * f₁₂ ^ 3 * Ring.inverse (f₄ ^ 3 * f₆ ^ 2)) *
          (f₁₂ ^ 2 * f₄₈ ^ 2 * Ring.inverse (f₆ ^ 5 * f₂₄)) *
          (f₄ ^ 14 * Ring.inverse (f₂ ^ 14 * f₈ ^ 4)) =
        f₄ ^ 11 * f₁₂ ^ 5 * f₄₈ ^ 2 * Ring.inverse (f₂ ^ 7 * f₆ ^ 7 * f₈ ^ 4 * f₂₄) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  rw [ht1, ht2, ht3, ht4]
  simp only [nsmul_eq_mul]; ring

private lemma dissect_four_zero_two_dissection :
    dissect 4 0 (schurSeries R) =
      expand 2 (NeZero.ne 2)
          (f₂ ^ 2 * f₄ ^ 2 * f₆ ^ 16 * Ring.inverse (f₁ ^ 4 * f₃ ^ 11 * f₁₂ ^ 6) +
            (4 : ℕ) • (X ^ 2 * f₂ ^ 8 * f₁₂ ^ 6 *
              Ring.inverse (f₁ ^ 6 * f₃ ^ 5 * f₄ ^ 2 * f₆ ^ 2))) +
        X * expand 2 (NeZero.ne 2)
          (f₂ ^ 8 * f₆ ^ 10 * Ring.inverse (f₁ ^ 6 * f₃ ^ 9 * f₄ ^ 2 * f₁₂ ^ 2) +
            (4 : ℕ) • (X * f₂ ^ 2 * f₄ ^ 2 * f₆ ^ 4 * f₁₂ ^ 2 *
              Ring.inverse (f₁ ^ 4 * f₃ ^ 7))) := by
  have hsplit : dissect 4 0 (schurSeries R) =
      (f₄ ^ 3 * f₆ ^ 7 * Ring.inverse (f₂ ^ 2 * f₁₂ ^ 3)) *
        (1 * Ring.inverse (f₁ * f₃)) * (1 * Ring.inverse (f₃ ^ 4)) := by
    rw [dissect_four_zero_schurSeries]
    exact (eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)).symm
  rw [hsplit, one_mul, one_mul, lemma_L3_inv_prod, expand_three_inv_pow_four,
    mul_two_dissect_1_3']
  simp only [map_add, map_nsmul, map_mul, map_pow, PowerSeries.expand_X,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_two_f2, expand_two_f3, expand_two_f4, expand_two_f6, expand_two_f12]
  have ht1 :
      (f₄ ^ 3 * f₆ ^ 7 * Ring.inverse (f₂ ^ 2 * f₁₂ ^ 3)) *
          (f₈ ^ 2 * f₁₂ ^ 5 * Ring.inverse (f₂ ^ 2 * f₄ * f₆ ^ 4 * f₂₄ ^ 2)) *
          (f₁₂ ^ 14 * Ring.inverse (f₆ ^ 14 * f₂₄ ^ 4)) =
        f₄ ^ 2 * f₈ ^ 2 * f₁₂ ^ 16 * Ring.inverse (f₂ ^ 4 * f₆ ^ 11 * f₂₄ ^ 6) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht2 :
      (f₄ ^ 3 * f₆ ^ 7 * Ring.inverse (f₂ ^ 2 * f₁₂ ^ 3)) *
          (f₄ ^ 5 * f₂₄ ^ 2 * Ring.inverse (f₂ ^ 4 * f₆ ^ 2 * f₈ ^ 2 * f₁₂)) *
          (f₁₂ ^ 2 * f₂₄ ^ 4 * Ring.inverse (f₆ ^ 10)) =
        f₄ ^ 8 * f₂₄ ^ 6 * Ring.inverse (f₂ ^ 6 * f₆ ^ 5 * f₈ ^ 2 * f₁₂ ^ 2) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht3 :
      (f₄ ^ 3 * f₆ ^ 7 * Ring.inverse (f₂ ^ 2 * f₁₂ ^ 3)) *
          (f₄ ^ 5 * f₂₄ ^ 2 * Ring.inverse (f₂ ^ 4 * f₆ ^ 2 * f₈ ^ 2 * f₁₂)) *
          (f₁₂ ^ 14 * Ring.inverse (f₆ ^ 14 * f₂₄ ^ 4)) =
        f₄ ^ 8 * f₁₂ ^ 10 * Ring.inverse (f₂ ^ 6 * f₆ ^ 9 * f₈ ^ 2 * f₂₄ ^ 2) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht4 :
      (f₄ ^ 3 * f₆ ^ 7 * Ring.inverse (f₂ ^ 2 * f₁₂ ^ 3)) *
          (f₈ ^ 2 * f₁₂ ^ 5 * Ring.inverse (f₂ ^ 2 * f₄ * f₆ ^ 4 * f₂₄ ^ 2)) *
          (f₁₂ ^ 2 * f₂₄ ^ 4 * Ring.inverse (f₆ ^ 10)) =
        f₄ ^ 2 * f₈ ^ 2 * f₁₂ ^ 4 * f₂₄ ^ 2 * Ring.inverse (f₂ ^ 4 * f₆ ^ 7) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  rw [ht1, ht2, ht3, ht4]
  simp only [nsmul_eq_mul]; ring

private lemma dissect_four_two_two_dissection :
    dissect 4 2 (schurSeries R) =
      expand 2 (NeZero.ne 2)
          (f₂ ^ 15 * f₆ ^ 3 * Ring.inverse (f₁ ^ 9 * f₃ ^ 6 * f₄ ^ 4) -
            (4 : ℕ) • (X * f₄ ^ 4 * f₆ ^ 7 * Ring.inverse (f₁ ^ 3 * f₂ * f₃ ^ 8))) +
        X * expand 2 (NeZero.ne 2)
          ((4 : ℕ) • (f₂ ^ 3 * f₄ ^ 4 * f₆ ^ 3 * Ring.inverse (f₁ ^ 5 * f₃ ^ 6)) -
            f₂ ^ 11 * f₆ ^ 7 * Ring.inverse (f₁ ^ 7 * f₃ ^ 8 * f₄ ^ 4)) := by
  have hsplit : dissect 4 2 (schurSeries R) =
      (f₂ ^ 4 * f₆ * f₁₂ * Ring.inverse f₄) *
        (f₁ * Ring.inverse (f₃ ^ 3)) * (1 * Ring.inverse (f₁ ^ 4)) := by
    rw [dissect_four_two_schurSeries]
    exact (eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)).symm
  rw [hsplit, one_mul, lemma_L2_div_cube, lemma_L4_inv_pow_four, mul_two_dissect_sub_add]
  simp only [map_sub, map_nsmul, map_mul, map_pow, PowerSeries.expand_X,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_two_f2, expand_two_f3, expand_two_f4, expand_two_f6]
  have ht1 :
      (f₂ ^ 4 * f₆ * f₁₂ * Ring.inverse f₄) *
          (f₂ * f₄ ^ 2 * f₁₂ ^ 2 * Ring.inverse (f₆ ^ 7)) *
          (f₄ ^ 14 * Ring.inverse (f₂ ^ 14 * f₈ ^ 4)) =
        f₄ ^ 15 * f₁₂ ^ 3 * Ring.inverse (f₂ ^ 9 * f₆ ^ 6 * f₈ ^ 4) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht2 :
      (f₂ ^ 4 * f₆ * f₁₂ * Ring.inverse f₄) *
          (f₂ ^ 3 * f₁₂ ^ 6 * Ring.inverse (f₄ ^ 2 * f₆ ^ 9)) *
          (f₄ ^ 2 * f₈ ^ 4 * Ring.inverse (f₂ ^ 10)) =
        f₈ ^ 4 * f₁₂ ^ 7 * Ring.inverse (f₂ ^ 3 * f₄ * f₆ ^ 8) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht3 :
      (f₂ ^ 4 * f₆ * f₁₂ * Ring.inverse f₄) *
          (f₂ * f₄ ^ 2 * f₁₂ ^ 2 * Ring.inverse (f₆ ^ 7)) *
          (f₄ ^ 2 * f₈ ^ 4 * Ring.inverse (f₂ ^ 10)) =
        f₄ ^ 3 * f₈ ^ 4 * f₁₂ ^ 3 * Ring.inverse (f₂ ^ 5 * f₆ ^ 6) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  have ht4 :
      (f₂ ^ 4 * f₆ * f₁₂ * Ring.inverse f₄) *
          (f₂ ^ 3 * f₁₂ ^ 6 * Ring.inverse (f₄ ^ 2 * f₆ ^ 9)) *
          (f₄ ^ 14 * Ring.inverse (f₂ ^ 14 * f₈ ^ 4)) =
        f₄ ^ 11 * f₁₂ ^ 7 * Ring.inverse (f₂ ^ 7 * f₆ ^ 8 * f₈ ^ 4) :=
    eta_frac_mul3_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  rw [ht1, ht2, ht3, ht4]
  simp only [nsmul_eq_mul]; ring

/-- $8$-dissection of `schurSeries` at residue $0 \pmod 8$:
$$\sum_{n=0}^{\infty} S(8n)\, q^n = \frac{f_2^2 f_4^2 f_6^{16}}{f_1^4 f_3^{11} f_{12}^6} +
4 q^2 \frac{f_2^8 f_{12}^6}{f_1^6 f_3^5 f_4^2 f_6^2}.$$ -/
theorem dissect_eight_zero_schurSeries :
    dissect 8 0 (schurSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 16 *
          Ring.inverse (pentagonalSeries R ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 11 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 6) +
        (4 : ℕ) • (X ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 8 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 6 *
          Ring.inverse (pentagonalSeries R ^ 6 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 5 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2)) := by
  rw [show dissect 8 0 (schurSeries R) = dissect 2 0 (dissect 4 0 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_zero_of_eq dissect_four_zero_two_dissection

/-- $8$-dissection of `schurSeries` at residue $1 \pmod 8$:
$$\sum_{n=0}^{\infty} S(8n+1)\, q^n = \frac{f_2 f_4^5 f_6^{13}}{f_1^4 f_3^{10} f_8^2 f_{12}^4} +
8 q^2 \frac{f_2^3 f_6 f_8^2 f_{12}^4}{f_1^4 f_3^6 f_4}.$$ -/
theorem dissect_eight_one_schurSeries :
    dissect 8 1 (schurSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 13 *
          Ring.inverse (pentagonalSeries R ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 10 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4) +
        (8 : ℕ) • (X ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
          Ring.inverse (pentagonalSeries R ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R))) := by
  rw [show dissect 8 1 (schurSeries R) = dissect 2 0 (dissect 4 1 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_zero_of_eq dissect_four_one_two_dissection

/-- $8$-dissection of `schurSeries` at residue $2 \pmod 8$:
$$\sum_{n=0}^{\infty} S(8n+2)\, q^n = \frac{f_2^{15} f_6^3}{f_1^9 f_3^6 f_4^4} -
4 q \frac{f_4^4 f_6^7}{f_1^3 f_2 f_3^8}.$$ -/
theorem dissect_eight_two_schurSeries :
    dissect 8 2 (schurSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 15 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          Ring.inverse (pentagonalSeries R ^ 9 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4) -
        (4 : ℕ) • (X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 7 *
          Ring.inverse (pentagonalSeries R ^ 3 *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8)) := by
  rw [show dissect 8 2 (schurSeries R) = dissect 2 0 (dissect 4 2 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_zero_of_eq dissect_four_two_two_dissection

/-- $8$-dissection of `schurSeries` at residue $3 \pmod 8$:
$$\sum_{n=0}^{\infty} S(8n+3)\, q^n = \frac{f_2^{11} f_6^3 f_{12}^5}{f_1^7 f_3^7 f_4^4 f_{24}^2} +
8 q^2 \frac{f_4^4 f_6^5 f_{24}^2}{f_1^3 f_2 f_3^7 f_{12}}.$$ -/
theorem dissect_eight_three_schurSeries :
    dissect 8 3 (schurSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 11 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 5 *
          Ring.inverse (pentagonalSeries R ^ 7 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
            expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) +
        (8 : ℕ) • (X ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (pentagonalSeries R ^ 3 *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) := by
  rw [show dissect 8 3 (schurSeries R) = dissect 2 0 (dissect 4 3 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_zero_of_eq dissect_four_three_two_dissection

/-- $8$-dissection of `schurSeries` at residue $4 \pmod 8$:
$$\sum_{n=0}^{\infty} S(8n+4)\, q^n = \frac{f_2^8 f_6^{10}}{f_1^6 f_3^9 f_4^2 f_{12}^2} +
4 q \frac{f_2^2 f_4^2 f_6^4 f_{12}^2}{f_1^4 f_3^7}.$$ -/
theorem dissect_eight_four_schurSeries :
    dissect 8 4 (schurSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 8 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 10 *
          Ring.inverse (pentagonalSeries R ^ 6 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 9 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) +
        (4 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          Ring.inverse (pentagonalSeries R ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7)) := by
  rw [show dissect 8 4 (schurSeries R) = dissect 2 1 (dissect 4 0 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_one_of_eq dissect_four_zero_two_dissection

/-- $8$-dissection of `schurSeries` at residue $5 \pmod 8$:
$$\sum_{n=0}^{\infty} S(8n+5)\, q^n = 2 \frac{f_2^3 f_6^{13} f_8^2}{f_1^4 f_3^{10} f_4 f_{12}^4} +
4 q \frac{f_2 f_4^5 f_6 f_{12}^4}{f_1^4 f_3^6 f_8^2}.$$ -/
theorem dissect_eight_five_schurSeries :
    dissect 8 5 (schurSeries R) =
      (2 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 13 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          Ring.inverse (pentagonalSeries R ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 10 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4)) +
        (4 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
          Ring.inverse (pentagonalSeries R ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2)) := by
  rw [show dissect 8 5 (schurSeries R) = dissect 2 1 (dissect 4 1 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_one_of_eq dissect_four_one_two_dissection

/-- $8$-dissection of `schurSeries` at residue $6 \pmod 8$:
$$\sum_{n=0}^{\infty} S(8n+6)\, q^n = 4 \frac{f_2^3 f_4^4 f_6^3}{f_1^5 f_3^6} -
\frac{f_2^{11} f_6^7}{f_1^7 f_3^8 f_4^4}.$$ -/
theorem dissect_eight_six_schurSeries :
    dissect 8 6 (schurSeries R) =
      (4 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          Ring.inverse (pentagonalSeries R ^ 5 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6)) -
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 11 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 7 *
          Ring.inverse (pentagonalSeries R ^ 7 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4) := by
  rw [show dissect 8 6 (schurSeries R) = dissect 2 1 (dissect 4 2 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_one_of_eq dissect_four_two_two_dissection

/-- $8$-dissection of `schurSeries` at residue $7 \pmod 8$:
$$\sum_{n=0}^{\infty} S(8n+7)\, q^n = 4 \frac{f_4^4 f_6^3 f_{12}^5}{f_1^3 f_2 f_3^7 f_{24}^2} +
2 q \frac{f_2^{11} f_6^5 f_{24}^2}{f_1^7 f_3^7 f_4^4 f_{12}}.$$ -/
theorem dissect_eight_seven_schurSeries :
    dissect 8 7 (schurSeries R) =
      (4 : ℕ) • (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 5 *
          Ring.inverse (pentagonalSeries R ^ 3 *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7 *
            expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2)) +
        (2 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 11 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (pentagonalSeries R ^ 7 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) := by
  rw [show dissect 8 7 (schurSeries R) = dissect 2 1 (dissect 4 3 (schurSeries R)) by
    rw [dissect_dissect]]
  exact PowerSeries.dissect_two_one_of_eq dissect_four_three_two_dissection

end Papers.arxiv_2308_06425
