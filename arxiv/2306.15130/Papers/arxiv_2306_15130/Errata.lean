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

public import Papers.arxiv_2306_15130.Dissections

import PaperLib.NumberTheory.QSeries.TwoDissection

/-!
# Counterexamples and Repairs for Intermediate Proof Displays in `arXiv:2306.15130v1`

Formal disproofs (counterexamples on the paper's actual power-series carriers over `ZMod 8` and
`ZMod 4`) and repaired identities for the three intermediate proof-display discrepancies in
`main.tex` (`arXiv:2306.15130v1`, strictly prior to `\end{document}`
at line 831). Every theorem, lemma, and corollary statement in the paper holds as stated; these
three discrepancies occur only in intermediate display equations inside proofs (see
`README.md#formalization-notes`).

## Main declarations

* **Section 4, lines 667–669 (proof of `\label{64n56_mod8}`)**:
  * `Papers.arxiv_2306_15130.line667_oddShift_ne_rhs_zmod8`: counterexample showing the unadjusted
    LHS `X * expand 2 _ (dissect 32 24 (kRegularDesignatedSeries (ZMod 8) 2))` does not equal
    `4 * (f_6^2 * f_8 * Ring.inverse f_2)` in `(ZMod 8)⟦X⟧`.
  * Repaired dissection:
`Papers.arxiv_2306_15130.dissect_thirtyTwo_twentyFour_kRegularDesignatedSeries_two_zmod8_repaired`
    giving `dissect 32 24 (kRegularDesignatedSeries (ZMod 8) 2) =
    4 * (f_6^2 * f_8 * Ring.inverse f_2)` in `(ZMod 8)⟦X⟧`.
  * `Papers.arxiv_2306_15130.line667_lhs_mod_eight_repaired`: repaired identity keeping the
    unshifted LHS
    `X * expand 2 _ (dissect 32 24 ...) = 4 * (X * (f_{12}^2 * f_{16} * Ring.inverse f_4))`.
* **Section 5, lines 738–740 (proof of $PD_2(48n+26) \equiv 0 \pmod{4}$)**:
  * `Papers.arxiv_2306_15130.line738_spurious_square_ne_zmod4`,
    `Papers.arxiv_2306_15130.line738_spurious_square_folded_ne_zmod4`: counterexamples at
    coefficient `X^2` showing the spurious outer square on the $f_1^2$ dissection in line 738
    falsifies the equality with `2 * (f_1^3 * f_3)` in `(ZMod 4)⟦X⟧`.
  * `Papers.arxiv_2306_15130.line740_spurious_square_ne_zmod4`,
    `Papers.arxiv_2306_15130.line740_spurious_square_folded_ne_zmod4`: counterexamples at
    coefficient `X^2` showing the spurious outer square on the even $2$-dissection part of $f_1^2$
    in line 740 falsifies the congruence modulo `4`.
  * `Papers.arxiv_2306_15130.line738_repaired_zmod4`,
    `Papers.arxiv_2306_15130.line738_repaired_folded_zmod4`,
    `Papers.arxiv_2306_15130.line740_repaired_zmod4`,
    `Papers.arxiv_2306_15130.line740_repaired_folded_zmod4`:
    repaired identities obtained by removing the spurious outer square.
* **Section 5, line 742 (same proof)**:
  * `Papers.arxiv_2306_15130.line742_missing_f16_sq_ne_zmod4`: counterexample at coefficient
    `X^32` showing that omitting $f_{16}^2$ from the denominator of the first term in line 742
    falsifies the congruence in `(ZMod 4)⟦X⟧`.
  * `Papers.arxiv_2306_15130.line742_repaired_zmod4`: repaired congruence in `(ZMod 4)⟦X⟧`
    restoring $f_{16}^2$ to the denominator of the first term.

## Source correspondence

* `main.tex` (`arXiv:2306.15130v1`), Section 4, lines 667–669
  (proof of `\label{64n56_mod8}`).
* `main.tex` (`arXiv:2306.15130v1`), Section 5, lines 738–740 and
  line 742 (proof of $PD_2(48n+26) \equiv 0 \pmod{4}$).

## Formalization Notes

See `README.md#formalization-notes` for details of the three intermediate proof-display
discrepancies above.
-/

@[expose] public section

namespace Papers.arxiv_2306_15130

open PowerSeries (X dissect expand pentagonalSeries)
open scoped PowerSeries

/-! ### Private Algebraic and Coefficient Helpers -/

section PrivateHelpers

private lemma isUnit_pent (R : Type*) [CommRing R] : IsUnit (pentagonalSeries R) :=
  PowerSeries.isUnit_pentagonalSeries R

private lemma isUnit_pent_pow (R : Type*) [CommRing R] (k : ℕ) :
    IsUnit (pentagonalSeries R ^ k) :=
  (PowerSeries.isUnit_pentagonalSeries R).pow k

private lemma isUnit_expand_pent (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    IsUnit (expand m hm (pentagonalSeries R)) :=
  PowerSeries.isUnit_expand_pentagonalSeries R hm

private lemma isUnit_expand_pent_pow (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    IsUnit (expand m hm (pentagonalSeries R) ^ k) :=
  (PowerSeries.isUnit_expand_pentagonalSeries R hm).pow k

private lemma pent_sq_zmod2 :
    pentagonalSeries (ZMod 2) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) := by
  conv_lhs => rw [← PowerSeries.expand_one_apply (pentagonalSeries (ZMod 2))]
  exact (PowerSeries.expand_pentagonalSeries_sq_zmod2 one_ne_zero 1).trans (pow_one _)

private lemma pent_pow_four_zmod4 (k : ℕ) :
    pentagonalSeries (ZMod 4) ^ (4 * k) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ (2 * k) := by
  conv_lhs => rw [← PowerSeries.expand_one_apply (pentagonalSeries (ZMod 4))]
  exact PowerSeries.expand_pentagonalSeries_pow_four_zmod4 one_ne_zero k

private lemma pent_pow_eight_zmod8 (k : ℕ) :
    pentagonalSeries (ZMod 8) ^ (8 * k) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ (4 * k) := by
  conv_lhs => rw [← PowerSeries.expand_one_apply (pentagonalSeries (ZMod 8))]
  exact PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 one_ne_zero k

private lemma six_mul_eq_two_nsmul (x : (ZMod 8)⟦X⟧) : 6 * x = (2 : ℕ) • (3 * x) := by
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma natCast_eq_zero_powerSeries {m n : ℕ} (h : (n : ZMod m) = 0) :
    (n : (ZMod m)⟦X⟧) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ZMod m)), h, map_zero]

private lemma natCast_eq_natCast_powerSeries {m a b : ℕ}
    (h : (a : ZMod m) = (b : ZMod m)) :
    (a : (ZMod m)⟦X⟧) = (b : (ZMod m)⟦X⟧) := by
  rw [← map_natCast (PowerSeries.C (R := ZMod m)) a,
    ← map_natCast (PowerSeries.C (R := ZMod m)) b, h]

section CommRingHelpers
variable {R : Type*} [CommRing R]

private lemma expand_expand_eq {m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0)
    (h : m * n = k) (f : R⟦X⟧) :
    expand m hm (expand n hn f) = expand k hk f := by
  subst h
  exact (PowerSeries.expand_mul m hm n hn f).symm

private lemma constantCoeff_ringInverse_of_eq_one {u : R⟦X⟧}
    (h : PowerSeries.constantCoeff u = 1) :
    PowerSeries.constantCoeff (Ring.inverse u) = 1 := by
  have hu : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff, h]
    exact isUnit_one
  have hmul := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one, h, one_mul] at hmul
  exact hmul

private lemma constantCoeff_expand_pent {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.constantCoeff (expand m hm (pentagonalSeries R)) = 1 := by
  rw [PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]

private lemma constantCoeff_expand_pent_pow {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    PowerSeries.constantCoeff (expand m hm (pentagonalSeries R) ^ k) = 1 := by
  rw [map_pow, constantCoeff_expand_pent hm, one_pow]

private lemma frac_mul_frac {a b d₁ d₂ : R} (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂) :
    (a * Ring.inverse d₁) * (b * Ring.inverse d₂) = (a * b) * Ring.inverse (d₁ * d₂) := by
  refine (hd₁.mul hd₂).mul_right_cancel ?_
  calc (a * Ring.inverse d₁) * (b * Ring.inverse d₂) * (d₁ * d₂)
      = a * (Ring.inverse d₁ * d₁) * (b * (Ring.inverse d₂ * d₂)) := by ring
    _ = a * b := by
          rw [Ring.inverse_mul_cancel _ hd₁, Ring.inverse_mul_cancel _ hd₂, mul_one, mul_one]
    _ = (a * b) * (Ring.inverse (d₁ * d₂) * (d₁ * d₂)) := by
          rw [Ring.inverse_mul_cancel _ (hd₁.mul hd₂), mul_one]
    _ = (a * b) * Ring.inverse (d₁ * d₂) * (d₁ * d₂) := by ring

private lemma frac_pow {a d : R} (hd : IsUnit d) (k : ℕ) :
    (a * Ring.inverse d) ^ k = a ^ k * Ring.inverse (d ^ k) := by
  refine (hd.pow k).mul_right_cancel ?_
  calc (a * Ring.inverse d) ^ k * d ^ k
      = a ^ k * (Ring.inverse d * d) ^ k := by rw [mul_pow, mul_assoc, ← mul_pow]
    _ = a ^ k := by rw [Ring.inverse_mul_cancel _ hd, one_pow, mul_one]
    _ = a ^ k * (Ring.inverse (d ^ k) * d ^ k) := by
          rw [Ring.inverse_mul_cancel _ (hd.pow k), mul_one]
    _ = a ^ k * Ring.inverse (d ^ k) * d ^ k := by ring

private lemma frac_eq_of_mul_eq {a b d₁ d₂ : R} (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂)
    (h : a * d₂ = b * d₁) :
    a * Ring.inverse d₁ = b * Ring.inverse d₂ := by
  refine (hd₁.mul hd₂).mul_right_cancel ?_
  calc a * Ring.inverse d₁ * (d₁ * d₂)
      = a * (Ring.inverse d₁ * d₁) * d₂ := by ring
    _ = a * d₂ := by rw [Ring.inverse_mul_cancel _ hd₁, mul_one]
    _ = b * d₁ := h
    _ = b * (Ring.inverse d₂ * d₂) * d₁ := by rw [Ring.inverse_mul_cancel _ hd₂, mul_one]
    _ = b * Ring.inverse d₂ * (d₁ * d₂) := by ring

private lemma coeff_zero_mul (f g : R⟦X⟧) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  simp [PowerSeries.coeff_mul]

private lemma coeff_one_mul (f g : R⟦X⟧) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
    Finset.sum_pair (by decide)]

private lemma coeff_two_mul (f g : R⟦X⟧) :
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

private lemma coeff_zero_pentagonal : PowerSeries.coeff 0 (pentagonalSeries R) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.constantCoeff_pentagonalSeries R

private lemma coeff_one_pentagonal : PowerSeries.coeff 1 (pentagonalSeries R) = -1 := by
  rw [show (1 : ℕ) = pentagonal 1 by simp [pentagonal_def],
    PowerSeries.coeff_pentagonalSeries_pentagonal]
  simp

private lemma coeff_two_pentagonal : PowerSeries.coeff 2 (pentagonalSeries R) = -1 := by
  rw [show (2 : ℕ) = pentagonal (-1) by simp [pentagonal_def],
    PowerSeries.coeff_pentagonalSeries_pentagonal]
  simp

end CommRingHelpers

end PrivateHelpers

/-! ### Discrepancy 1: Section 4, Lines 667–669 (Proof of `\label{64n56_mod8}`) -/

section Line667

/-- Counterexample falsifying the intermediate display in `main.tex`
(Section 4, lines 667–669): keeping the unshifted LHS `∑_{n ≥ 0} PD_2(32n + 24) X^{2n + 1}` after
replacing `q^2` by `q` and dividing by `q` on the RHS fails in `(ZMod 8)⟦X⟧` at constant
coefficient (`0 ≠ 4`). -/
theorem line667_oddShift_ne_rhs_zmod8 :
    X * expand 2 (NeZero.ne 2) (dissect 32 24 (kRegularDesignatedSeries (ZMod 8) 2)) ≠
      4 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)))) := by
  intro heq
  have hc := congrArg (PowerSeries.coeff 0) heq
  have hl : PowerSeries.coeff 0
      (X * expand 2 (NeZero.ne 2) (dissect 32 24 (kRegularDesignatedSeries (ZMod 8) 2))) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
      zero_mul]
  have hr : PowerSeries.coeff 0
      (4 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))))) = (4 : ZMod 8) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_ofNat, map_mul, map_mul,
      constantCoeff_expand_pent_pow (NeZero.ne 6) 2,
      constantCoeff_expand_pent (NeZero.ne 8),
      constantCoeff_ringInverse_of_eq_one (constantCoeff_expand_pent (NeZero.ne 2)),
      mul_one, mul_one, mul_one]
  rw [hl, hr] at hc
  exact absurd hc (by decide)

private lemma diss40_alg {R : Type*} [CommRing R] (f1 f2 f3 f4 f6 f12 q : R)
    (hu1 : IsUnit f1) (hu3 : IsUnit f3) (hu4 : IsUnit f4) (hu6 : IsUnit f6) (hu12 : IsUnit f12)
    (hf1 : f1 ^ 8 = f2 ^ 4) (hf2 : f2 ^ 8 = f4 ^ 4) (hf6 : f6 ^ 8 = f12 ^ 4) :
    f4 ^ 4 * f6 ^ 8 * Ring.inverse (f1 ^ 4 * f3 ^ 4 * f12 ^ 4) +
        q * (f2 ^ 12 * f12 ^ 4 * Ring.inverse (f1 ^ 8 * f4 ^ 4 * f6 ^ 4)) =
      (f4 * Ring.inverse (f1 * f3)) ^ 4 + q * f6 ^ 4 := by
  have h1 : f4 ^ 4 * f6 ^ 8 * Ring.inverse (f1 ^ 4 * f3 ^ 4 * f12 ^ 4) =
      (f4 * Ring.inverse (f1 * f3)) ^ 4 := by
    rw [frac_pow (hu1.mul hu3) 4, mul_pow]
    refine frac_eq_of_mul_eq (((hu1.pow 4).mul (hu3.pow 4)).mul (hu12.pow 4))
      ((hu1.pow 4).mul (hu3.pow 4)) ?_
    rw [hf6]; ring
  have h2 : f2 ^ 12 * f12 ^ 4 * Ring.inverse (f1 ^ 8 * f4 ^ 4 * f6 ^ 4) = f6 ^ 4 := by
    have hf := frac_eq_of_mul_eq (((hu1.pow 8).mul (hu4.pow 4)).mul (hu6.pow 4)) isUnit_one
      (a := f2 ^ 12 * f12 ^ 4) (b := f6 ^ 4) (by
        calc f2 ^ 12 * f12 ^ 4 * 1
            = f2 ^ 8 * f2 ^ 4 * f6 ^ 8 := by rw [← hf6]; ring
          _ = f6 ^ 4 * (f1 ^ 8 * f4 ^ 4 * f6 ^ 4) := by rw [hf1, hf2]; ring)
    simpa only [Ring.inverse_one, mul_one] using hf
  rw [h1, h2]

private lemma dissect_four_zero_kRegularDesignatedSeries_two_zmod8 :
    dissect 4 0 (kRegularDesignatedSeries (ZMod 8) 2) =
      (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) *
        Ring.inverse (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)))) ^ 4 +
        X * expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4 := by
  rw [dissect_four_zero_kRegularDesignatedSeries_two (ZMod 8)]
  exact diss40_alg _ _ _ _ _ _ X
    (isUnit_pent (ZMod 8))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 3))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 4))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 6))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 12))
    (pent_pow_eight_zmod8 1)
    (PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 2) 1)
    (PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 6) 1)

private lemma diss80_a_alg {R : Type*} [CommRing R] (f1 f2 f3 f4 f6 f8 f12 : R)
    (hu1 : IsUnit f1) (hu2 : IsUnit f2) (hu3 : IsUnit f3) (hu6 : IsUnit f6) (hu12 : IsUnit f12)
    (hf1 : f1 ^ 8 = f2 ^ 4) (hf3 : f3 ^ 16 = f6 ^ 8)
    (hf4 : f4 ^ 8 = f8 ^ 4) (hf6 : f6 ^ 16 = f12 ^ 8) :
    (f2 * (f4 ^ 2 * f6 ^ 5 * Ring.inverse (f1 ^ 2 * f2 * f3 ^ 4 * f12 ^ 2))) ^ 4 =
      f8 ^ 4 * Ring.inverse (f2 ^ 4 * f6 ^ 4) := by
  have hdu0 : IsUnit (f1 ^ 2 * f2 * f3 ^ 4 * f12 ^ 2) :=
    (((hu1.pow 2).mul hu2).mul (hu3.pow 4)).mul (hu12.pow 2)
  rw [← mul_assoc f2, frac_pow hdu0 4]
  refine frac_eq_of_mul_eq (hdu0.pow 4) ((hu2.pow 4).mul (hu6.pow 4)) ?_
  have h12 : f2 ^ 8 = f1 ^ 8 * f2 ^ 4 := by rw [hf1]; ring
  calc (f2 * (f4 ^ 2 * f6 ^ 5)) ^ 4 * (f2 ^ 4 * f6 ^ 4)
      = f2 ^ 8 * f4 ^ 8 * (f6 ^ 16 * f6 ^ 8) := by ring
    _ = (f1 ^ 8 * f2 ^ 4) * f8 ^ 4 * (f12 ^ 8 * f3 ^ 16) := by rw [h12, hf4, hf6, ← hf3]
    _ = f8 ^ 4 * (f1 ^ 2 * f2 * f3 ^ 4 * f12 ^ 2) ^ 4 := by ring

private lemma dissect_80_a_pow4_zmod8 :
    (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) ^ 4 =
      expand 2 (NeZero.ne 2)
        (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4 *
          Ring.inverse (pentagonalSeries (ZMod 8) ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 4)) := by
  have hdf13 : IsUnit (pentagonalSeries (ZMod 8) ^ 4 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 4) :=
    (isUnit_pent_pow (ZMod 8) 4).mul (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 3) 4)
  rw [PowerSeries.dissect_two_zero_inv_pentagonalSeries_mul_expand_three,
    map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hdf13,
    map_mul, map_pow, map_pow,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
  exact diss80_a_alg _ _ _ _ _ _ _
    (isUnit_pent (ZMod 8))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 2))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 3))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 6))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 12))
    (pent_pow_eight_zmod8 1)
    (PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 3) 2)
    (PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 4) 1)
    (PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 6) 2)

private lemma diss80_b_alg {R : Type*} [CommRing R] (f1 f2 f3 f4 f6 f12 f24 : R)
    (hu1 : IsUnit f1) (hu3 : IsUnit f3) (hu4 : IsUnit f4) (hu6 : IsUnit f6) (hu12 : IsUnit f12)
    (hf1 : f1 ^ 16 = f2 ^ 8) (hf2 : f2 ^ 16 = f4 ^ 8) (hf3 : f3 ^ 8 = f6 ^ 4)
    (hf6 : f6 ^ 8 = f12 ^ 4) (hf12 : f12 ^ 8 = f24 ^ 4) :
    (f2 * (f2 ^ 5 * f12 ^ 2 * Ring.inverse (f1 ^ 4 * f3 ^ 2 * f4 ^ 2 * f6))) ^ 4 =
      f24 ^ 4 * Ring.inverse (f12 ^ 4) := by
  have hdu1 : IsUnit (f1 ^ 4 * f3 ^ 2 * f4 ^ 2 * f6) :=
    (((hu1.pow 4).mul (hu3.pow 2)).mul (hu4.pow 2)).mul hu6
  rw [← mul_assoc f2, frac_pow hdu1 4]
  refine frac_eq_of_mul_eq (hdu1.pow 4) (hu12.pow 4) ?_
  have h36 : f6 ^ 8 = f3 ^ 8 * f6 ^ 4 := by rw [hf3]; ring
  calc (f2 * (f2 ^ 5 * f12 ^ 2)) ^ 4 * f12 ^ 4
      = f2 ^ 16 * f2 ^ 8 * f12 ^ 8 * f12 ^ 4 := by ring
    _ = f4 ^ 8 * f1 ^ 16 * f24 ^ 4 * (f3 ^ 8 * f6 ^ 4) := by rw [hf2, ← hf1, hf12, ← hf6, h36]
    _ = f24 ^ 4 * (f1 ^ 4 * f3 ^ 2 * f4 ^ 2 * f6) ^ 4 := by ring

private lemma dissect_80_b_pow4_zmod8 :
    (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        dissect 2 1 (Ring.inverse (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) ^ 4 =
      expand 2 (NeZero.ne 2)
        (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4)) := by
  have hdf6 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4) :=
    isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 6) 4
  rw [PowerSeries.dissect_two_one_inv_pentagonalSeries_mul_expand_three,
    map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hdf6, map_pow,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl]
  exact diss80_b_alg _ _ _ _ _ _ _
    (isUnit_pent (ZMod 8))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 3))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 4))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 6))
    (isUnit_expand_pent (ZMod 8) (NeZero.ne 12))
    (pent_pow_eight_zmod8 2)
    (PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 2) 2)
    (PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 3) 1)
    (PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 6) 1)
    (PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 12) 1)

private lemma diss80_mid_alg {R : Type*} [CommRing R] (g1 g2 g3 g4 g6 g12 : R)
    (hu1 : IsUnit g1) (hu2 : IsUnit g2) (hu3 : IsUnit g3)
    (hu4 : IsUnit g4) (hu6 : IsUnit g6) (hu12 : IsUnit g12)
    (hg1 : g1 ^ 12 = g2 ^ 6) (hg3 : g3 ^ 12 = g6 ^ 6) :
    3 * ((g2 * (g4 ^ 2 * g6 ^ 5 * Ring.inverse (g1 ^ 2 * g2 * g3 ^ 4 * g12 ^ 2))) ^ 2 *
        (g2 * (g2 ^ 5 * g12 ^ 2 * Ring.inverse (g1 ^ 4 * g3 ^ 2 * g4 ^ 2 * g6))) ^ 2) =
      3 * (g2 ^ 6 * g6 ^ 2) := by
  have hdg0 : IsUnit (g1 ^ 2 * g2 * g3 ^ 4 * g12 ^ 2) :=
    (((hu1.pow 2).mul hu2).mul (hu3.pow 4)).mul (hu12.pow 2)
  have hdg1 : IsUnit (g1 ^ 4 * g3 ^ 2 * g4 ^ 2 * g6) :=
    (((hu1.pow 4).mul (hu3.pow 2)).mul (hu4.pow 2)).mul hu6
  rw [show g2 * (g4 ^ 2 * g6 ^ 5 * Ring.inverse (g1 ^ 2 * g2 * g3 ^ 4 * g12 ^ 2)) =
        (g2 * g4 ^ 2 * g6 ^ 5) * Ring.inverse (g1 ^ 2 * g2 * g3 ^ 4 * g12 ^ 2) by ring,
    show g2 * (g2 ^ 5 * g12 ^ 2 * Ring.inverse (g1 ^ 4 * g3 ^ 2 * g4 ^ 2 * g6)) =
        (g2 ^ 6 * g12 ^ 2) * Ring.inverse (g1 ^ 4 * g3 ^ 2 * g4 ^ 2 * g6) by ring,
    frac_pow hdg0 2, frac_pow hdg1 2, frac_mul_frac (hdg0.pow 2) (hdg1.pow 2)]
  congr 1
  have hfrac := frac_eq_of_mul_eq ((hdg0.pow 2).mul (hdg1.pow 2)) isUnit_one
    (a := (g2 * g4 ^ 2 * g6 ^ 5) ^ 2 * (g2 ^ 6 * g12 ^ 2) ^ 2)
    (b := g2 ^ 6 * g6 ^ 2) (by
      calc ((g2 * g4 ^ 2 * g6 ^ 5) ^ 2 * (g2 ^ 6 * g12 ^ 2) ^ 2) * 1
          = (g2 ^ 6 * g6 ^ 2) * (g2 ^ 6 * g2 ^ 2 * g6 ^ 6 * g4 ^ 4 * g6 ^ 2 * g12 ^ 4) := by ring
        _ = (g2 ^ 6 * g6 ^ 2) * ((g1 ^ 2 * g2 * g3 ^ 4 * g12 ^ 2) ^ 2 *
              (g1 ^ 4 * g3 ^ 2 * g4 ^ 2 * g6) ^ 2) := by rw [← hg1, ← hg3]; ring)
  simpa only [Ring.inverse_one, mul_one] using hfrac

private lemma dissect_80_six_a2b2_zmod8 :
    6 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
          dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) ^ 2 *
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
          dissect 2 1 (Ring.inverse (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) ^ 2 =
      expand 2 (NeZero.ne 2) (6 * (pentagonalSeries (ZMod 8) ^ 6 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2)) := by
  rw [mul_assoc 6, map_mul, map_ofNat, map_mul, map_pow, map_pow,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    six_mul_eq_two_nsmul, six_mul_eq_two_nsmul]
  refine PowerSeries.two_nsmul_eq_of_map_zmod4_zmod8 ?_
  have hu13 : IsUnit (pentagonalSeries (ZMod 8) *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) :=
    (isUnit_pent (ZMod 8)).mul (isUnit_expand_pent (ZMod 8) (NeZero.ne 3))
  simp only [map_mul, map_pow, map_ofNat, ← PowerSeries.dissect_map,
    PowerSeries.map_ringInverse_of_isUnit _ hu13,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.dissect_two_zero_inv_pentagonalSeries_mul_expand_three,
    PowerSeries.dissect_two_one_inv_pentagonalSeries_mul_expand_three]
  exact diss80_mid_alg _ _ _ _ _ _
    (isUnit_pent (ZMod 4))
    (isUnit_expand_pent (ZMod 4) (NeZero.ne 2))
    (isUnit_expand_pent (ZMod 4) (NeZero.ne 3))
    (isUnit_expand_pent (ZMod 4) (NeZero.ne 4))
    (isUnit_expand_pent (ZMod 4) (NeZero.ne 6))
    (isUnit_expand_pent (ZMod 4) (NeZero.ne 12))
    (pent_pow_four_zmod4 3)
    (PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 3) 3)

private lemma dissect_two_zero_fourth_pow_add {R : Type*} [CommRing R] {g u f3 : R⟦X⟧} :
    dissect 2 0 ((expand 2 (NeZero.ne 2) g * u) ^ 4 + X * expand 2 (NeZero.ne 2) f3 ^ 4) =
      (g * dissect 2 0 u) ^ 4 +
        X * (6 * (g * dissect 2 0 u) ^ 2 * (g * dissect 2 1 u) ^ 2) +
        X ^ 2 * (g * dissect 2 1 u) ^ 4 := by
  set a := g * dissect 2 0 u
  set b := g * dissect 2 1 u
  refine PowerSeries.dissect_two_zero_of_eq (h := 4 * a ^ 3 * b + 4 * X * a * b ^ 3 + f3 ^ 4) ?_
  have hu : expand 2 (NeZero.ne 2) g * u =
      expand 2 (NeZero.ne 2) a + X * expand 2 (NeZero.ne 2) b := by
    conv_lhs => rw [PowerSeries.eq_expand_two_dissect_add u]
    simp only [a, b, map_mul]
    ring
  rw [hu]
  simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]
  ring

private lemma dissect_eight_zero_kRegularDesignatedSeries_two_zmod8 :
    dissect 8 0 (kRegularDesignatedSeries (ZMod 8) 2) =
      expand 2 (NeZero.ne 2)
          (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4 *
              Ring.inverse (pentagonalSeries (ZMod 8) ^ 4 *
                expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 4) +
            X * (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4 *
              Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4))) +
        X * expand 2 (NeZero.ne 2) (6 * (pentagonalSeries (ZMod 8) ^ 6 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2)) := by
  conv_lhs =>
    rw [show dissect 8 0 (kRegularDesignatedSeries (ZMod 8) 2) =
        dissect 2 0 (dissect 4 0 (kRegularDesignatedSeries (ZMod 8) 2)) from
          (dissect_dissect 4 2 0 0 _).symm,
      dissect_four_zero_kRegularDesignatedSeries_two_zmod8,
      ← expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      ← expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
      dissect_two_zero_fourth_pow_add, dissect_80_a_pow4_zmod8, dissect_80_b_pow4_zmod8,
      dissect_80_six_a2b2_zmod8]
  simp only [map_add, map_mul, PowerSeries.expand_X]
  ring

private lemma dissect_sixteen_eight_kRegularDesignatedSeries_two_zmod8 :
    dissect 16 8 (kRegularDesignatedSeries (ZMod 8) 2) =
      6 * (pentagonalSeries (ZMod 8) ^ 6 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2) := by
  have h168 : dissect 16 8 (kRegularDesignatedSeries (ZMod 8) 2) =
      dissect 2 1 (dissect 8 0 (kRegularDesignatedSeries (ZMod 8) 2)) :=
    (dissect_dissect 8 2 0 1 (kRegularDesignatedSeries (ZMod 8) 2)).symm
  rw [h168, dissect_eight_zero_kRegularDesignatedSeries_two_zmod8]
  exact PowerSeries.dissect_two_one_of_eq rfl

private lemma diss3224_zmod2_alg {R : Type*} [CommRing R] (g1 g2 g3 g4 g6 g8 g12 : R)
    (hu1 : IsUnit g1) (hu2 : IsUnit g2) (hu3 : IsUnit g3)
    (hu4 : IsUnit g4) (hu6 : IsUnit g6) (hu12 : IsUnit g12)
    (hneg : (-1 : R) = 1) (hg1 : g1 ^ 2 = g2) (hg2 : g2 ^ 4 = g8) :
    g1 ^ 2 * (g1 * g4 ^ 2 * g6 ^ 4 * Ring.inverse (g2 ^ 2 * g3 * g12 ^ 2)) *
        (-(g2 ^ 4 * g3 * g12 ^ 2 * Ring.inverse (g1 * g4 ^ 2 * g6 ^ 2))) =
      g6 ^ 2 * g8 * Ring.inverse g2 := by
  have hdg_c0 : IsUnit (g2 ^ 2 * g3 * g12 ^ 2) := ((hu2.pow 2).mul hu3).mul (hu12.pow 2)
  have hdg_c1 : IsUnit (g1 * g4 ^ 2 * g6 ^ 2) := (hu1.mul (hu4.pow 2)).mul (hu6.pow 2)
  rw [← neg_one_mul (g2 ^ 4 * g3 * g12 ^ 2 * _), hneg, one_mul,
    show g1 ^ 2 * (g1 * g4 ^ 2 * g6 ^ 4 * Ring.inverse (g2 ^ 2 * g3 * g12 ^ 2)) =
      (g1 ^ 3 * g4 ^ 2 * g6 ^ 4) * Ring.inverse (g2 ^ 2 * g3 * g12 ^ 2) by ring,
    frac_mul_frac hdg_c0 hdg_c1]
  refine frac_eq_of_mul_eq (hdg_c0.mul hdg_c1) hu2 ?_
  have h26 : g2 ^ 6 = g2 ^ 2 * g8 := by rw [← hg2]; ring
  calc (g1 ^ 3 * g4 ^ 2 * g6 ^ 4 * (g2 ^ 4 * g3 * g12 ^ 2)) * g2
      = g1 ^ 2 * g2 ^ 5 * g1 * g3 * g4 ^ 2 * g6 ^ 4 * g12 ^ 2 := by ring
    _ = g2 ^ 6 * g1 * g3 * g4 ^ 2 * g6 ^ 4 * g12 ^ 2 := by rw [hg1]; ring
    _ = (g2 ^ 2 * g8) * g1 * g3 * g4 ^ 2 * g6 ^ 4 * g12 ^ 2 := by rw [h26]
    _ = g6 ^ 2 * g8 * (g2 ^ 2 * g3 * g12 ^ 2 * (g1 * g4 ^ 2 * g6 ^ 2)) := by ring

/-- Repaired dissection identity for `main.tex` (Section 4,
lines 667–669): replacing `q^{2n + 1}` by `q^n` yields
`∑_{n ≥ 0} PD_2(32n + 24) X^n = 4 * (f_6^2 * f_8 * Ring.inverse f_2)` in `(ZMod 8)⟦X⟧`. -/
theorem dissect_thirtyTwo_twentyFour_kRegularDesignatedSeries_two_zmod8_repaired :
    dissect 32 24 (kRegularDesignatedSeries (ZMod 8) 2) =
      4 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)))) := by
  have h6 : 6 * (pentagonalSeries (ZMod 8) ^ 6 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2) =
      ((6 : ℕ) : (ZMod 8)⟦X⟧) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8) ^ 2) *
          (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) ^ 2) := by
    rw [Nat.cast_ofNat, map_pow, six_mul_eq_two_nsmul, six_mul_eq_two_nsmul]
    refine PowerSeries.two_nsmul_eq_of_map_zmod4_zmod8 ?_
    simp only [map_mul, map_pow, map_ofNat, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries]
    have hg1 : pentagonalSeries (ZMod 4) ^ 4 =
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2 := pent_pow_four_zmod4 1
    calc 3 * (pentagonalSeries (ZMod 4) ^ 6 *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2)
        = 3 * (pentagonalSeries (ZMod 4) ^ 4 *
            (pentagonalSeries (ZMod 4) *
              expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) ^ 2) := by ring
      _ = 3 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2 *
            (pentagonalSeries (ZMod 4) *
              expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) ^ 2) := by rw [hg1]
  have h12 : (12 : (ZMod 8)⟦X⟧) = 4 :=
    natCast_eq_natCast_powerSeries (by decide : (12 : ZMod 8) = (4 : ZMod 8))
  rw [show dissect 32 24 (kRegularDesignatedSeries (ZMod 8) 2) =
      dissect 2 1 (dissect 16 8 (kRegularDesignatedSeries (ZMod 8) 2)) from
        (dissect_dissect 16 2 8 1 _).symm,
    dissect_sixteen_eight_kRegularDesignatedSeries_two_zmod8, h6,
    dissect_natCast_mul, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_one_sq, Nat.cast_ofNat,
    show ∀ a b c : (ZMod 8)⟦X⟧, 6 * (a * (2 * (b * c))) = (4 : ℕ) • (a * b * c) from
      fun a b c ↦ by
        calc 6 * (a * (2 * (b * c))) = 12 * (a * b * c) := by ring
          _ = 4 * (a * b * c) := by rw [h12]
          _ = (4 : ℕ) • (a * b * c) := by rw [nsmul_eq_mul, Nat.cast_ofNat],
    show ∀ x : (ZMod 8)⟦X⟧, 4 * x = (4 : ℕ) • x from
      fun x ↦ by rw [nsmul_eq_mul, Nat.cast_ofNat]]
  refine PowerSeries.four_nsmul_eq_of_map_zmod2_zmod8 ?_
  have hdf2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) :=
    isUnit_expand_pent (ZMod 8) (NeZero.ne 2)
  simp only [map_mul, map_pow, ← PowerSeries.dissect_map,
    PowerSeries.map_ringInverse_of_isUnit _ hdf2,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [PowerSeries.dissect_two_zero_pentagonalSeries_mul_expand_three,
    PowerSeries.dissect_two_one_pentagonalSeries_mul_expand_three]
  have hneg : (-1 : (ZMod 2)⟦X⟧) = 1 := by
    rw [← map_one (PowerSeries.C (R := ZMod 2)), ← map_neg (PowerSeries.C (R := ZMod 2)),
      show (-1 : ZMod 2) = 1 by decide]
  have hg28 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 4 =
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2)) :=
    (PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 2) 2).trans
      ((PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 4) 1).trans (pow_one _))
  exact diss3224_zmod2_alg _ _ _ _ _ _ _
    (isUnit_pent (ZMod 2))
    (isUnit_expand_pent (ZMod 2) (NeZero.ne 2))
    (isUnit_expand_pent (ZMod 2) (NeZero.ne 3))
    (isUnit_expand_pent (ZMod 2) (NeZero.ne 4))
    (isUnit_expand_pent (ZMod 2) (NeZero.ne 6))
    (isUnit_expand_pent (ZMod 2) (NeZero.ne 12))
    hneg pent_sq_zmod2 hg28

/-- Repaired unshifted identity for `main.tex` (Section 4,
lines 664–669): keeping `X * expand 2 _ (dissect 32 24 ...)` on the LHS gives
`4 * (X * (f_{12}^2 * f_{16} * Ring.inverse f_4))` in `(ZMod 8)⟦X⟧`. -/
theorem line667_lhs_mod_eight_repaired :
    X * expand 2 (NeZero.ne 2) (dissect 32 24 (kRegularDesignatedSeries (ZMod 8) 2)) =
      4 * (X * (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 8)) *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8))))) := by
  have h := congrArg (fun f ↦ X * expand 2 (NeZero.ne 2) f)
    dissect_thirtyTwo_twentyFour_kRegularDesignatedSeries_two_zmod8_repaired
  have hu2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) :=
    PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 2)
  simp only [map_mul, map_pow, map_ofNat,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hu2,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl] at h
  rw [h]
  ring

end Line667

/-! ### Discrepancy 2: Section 5, Lines 738–740 (Proof of `PD_2(48n + 26) ≡ 0 [MOD 4]`) -/

section Lines738To740

private lemma coeff_two_two_mul_pent_pow_three_mul_expand_three :
    PowerSeries.coeff 2
      (2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)))) = (0 : ZMod 4) := by
  set P := pentagonalSeries (ZMod 4)
  set Q := expand 3 (NeZero.ne 3) P
  have hp0 : PowerSeries.coeff 0 P = 1 := coeff_zero_pentagonal
  have hp1 : PowerSeries.coeff 1 P = -1 := coeff_one_pentagonal
  have hp2 : PowerSeries.coeff 2 P = -1 := coeff_two_pentagonal
  have hq0 : PowerSeries.coeff 0 Q = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_expand_pent (NeZero.ne 3)
  have hq1 : PowerSeries.coeff 1 Q = 0 := PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) P
    (by decide)
  have hq2 : PowerSeries.coeff 2 Q = 0 := PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) P
    (by decide)
  have h20 : PowerSeries.coeff 0 (P ^ 2) = 1 := by rw [sq, coeff_zero_mul, hp0, mul_one]
  have h21 : PowerSeries.coeff 1 (P ^ 2) = -2 := by rw [sq, coeff_one_mul, hp0, hp1]; ring
  have h22 : PowerSeries.coeff 2 (P ^ 2) = -1 := by rw [sq, coeff_two_mul, hp0, hp1, hp2]; ring
  have h32 : PowerSeries.coeff 2 (P ^ 3) = 0 := by
    rw [show P ^ 3 = P ^ 2 * P by ring, coeff_two_mul, h20, h21, h22, hp0, hp1, hp2]
    decide
  rw [← map_ofNat (PowerSeries.C (R := ZMod 4)) 2, PowerSeries.coeff_C_mul,
    coeff_two_mul, h32, hq0, hq1, hq2, mul_zero, mul_zero, zero_mul, add_zero, add_zero, mul_zero]

private lemma coeff_two_two_mul_pent_pow_five_mul_expand_three :
    PowerSeries.coeff 2
      (2 * ((pentagonalSeries (ZMod 4) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) *
        (pentagonalSeries (ZMod 4) ^ 2) ^ 2)) = (2 : ZMod 4) := by
  set P := pentagonalSeries (ZMod 4)
  set Q := expand 3 (NeZero.ne 3) P
  have hp0 : PowerSeries.coeff 0 P = 1 := coeff_zero_pentagonal
  have hp1 : PowerSeries.coeff 1 P = -1 := coeff_one_pentagonal
  have hp2 : PowerSeries.coeff 2 P = -1 := coeff_two_pentagonal
  have hq0 : PowerSeries.coeff 0 Q = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_expand_pent (NeZero.ne 3)
  have hq1 : PowerSeries.coeff 1 Q = 0 := PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) P
    (by decide)
  have hq2 : PowerSeries.coeff 2 Q = 0 := PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) P
    (by decide)
  have h20 : PowerSeries.coeff 0 (P ^ 2) = 1 := by rw [sq, coeff_zero_mul, hp0, mul_one]
  have h21 : PowerSeries.coeff 1 (P ^ 2) = -2 := by rw [sq, coeff_one_mul, hp0, hp1]; ring
  have h22 : PowerSeries.coeff 2 (P ^ 2) = -1 := by rw [sq, coeff_two_mul, hp0, hp1, hp2]; ring
  have h40 : PowerSeries.coeff 0 (P ^ 4) = 1 := by
    rw [show P ^ 4 = P ^ 2 * P ^ 2 by ring, coeff_zero_mul, h20, mul_one]
  have h41 : PowerSeries.coeff 1 (P ^ 4) = 0 := by
    rw [show P ^ 4 = P ^ 2 * P ^ 2 by ring, coeff_one_mul, h20, h21]; decide
  have h42 : PowerSeries.coeff 2 (P ^ 4) = 2 := by
    rw [show P ^ 4 = P ^ 2 * P ^ 2 by ring, coeff_two_mul, h20, h21, h22]; decide
  have h52 : PowerSeries.coeff 2 (P ^ 5) = 1 := by
    rw [show P ^ 5 = P * P ^ 4 by ring, coeff_two_mul, hp0, hp1, hp2, h40, h41, h42]; decide
  rw [show (P * Q) * (P ^ 2) ^ 2 = P ^ 5 * Q by ring,
    ← map_ofNat (PowerSeries.C (R := ZMod 4)) 2, PowerSeries.coeff_C_mul,
    coeff_two_mul, h52, hq0, hq1, hq2]
  decide

/-- Factored counterexample for `main.tex` (Section 5, line 738):
in `(ZMod 4)⟦X⟧`, squaring `f_1^2` gives `2 * (f_1 * f_3) * (f_1^2)^2 ≠ 2 * (f_1^3 * f_3)`
(comparing `X^2` coefficients: `2 ≠ 0`). -/
theorem line738_spurious_square_folded_ne_zmod4 :
    2 * (pentagonalSeries (ZMod 4) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) *
        (pentagonalSeries (ZMod 4) ^ 2) ^ 2 ≠
      2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by
  intro heq
  have hc := congrArg (PowerSeries.coeff 2) heq
  rw [mul_assoc 2, coeff_two_two_mul_pent_pow_five_mul_expand_three,
    coeff_two_two_mul_pent_pow_three_mul_expand_three] at hc
  exact absurd hc (by decide)

/-- Counterexample falsifying the literal display in `main.tex`
(Section 5, line 738): placing a spurious outer square on the $2$-dissection of $f_1^2$ fails in
`(ZMod 4)⟦X⟧` at coefficient `X^2`. -/
theorem line738_spurious_square_ne_zmod4 :
    2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
            expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2) -
        X * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
            expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2))) *
      (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2) -
        2 * (X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2 *
          Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)))))) ^ 2 ≠
      2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by
  have h13 := (PowerSeries.pentagonalSeries_mul_expand_three_two_dissection (R := ZMod 4)).symm
  have h12 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
        expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2) -
      2 * (X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
        expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4))))) =
      pentagonalSeries (ZMod 4) ^ 2 := by
    rw [PowerSeries.pentagonalSeries_sq_two_dissection (R := ZMod 4), nsmul_eq_mul, Nat.cast_ofNat]
  rw [h13, h12]
  exact line738_spurious_square_folded_ne_zmod4

private lemma evenPart_pentagonal_sq_sq_eq_zmod4 :
    (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
      Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
        expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2)) ^ 2 =
      (pentagonalSeries (ZMod 4) ^ 2) ^ 2 := by
  set b0 := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
    expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
    Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
      expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2)
  set b1 := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
    expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2 *
    Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)))
  have h12 : pentagonalSeries (ZMod 4) ^ 2 = b0 - 2 * (X * b1) := by
    simpa [b0, b1, nsmul_eq_mul, Nat.cast_ofNat] using
      PowerSeries.pentagonalSeries_sq_two_dissection (R := ZMod 4)
  have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := natCast_eq_zero_powerSeries (by decide : (4 : ZMod 4) = 0)
  rw [h12]
  calc b0 ^ 2
      = b0 ^ 2 - 4 * (X * b0 * b1) + 4 * (X ^ 2 * b1 ^ 2) := by rw [h4]; ring
    _ = (b0 - 2 * (X * b1)) ^ 2 := by ring

/-- Factored counterexample for `main.tex` (Section 5, line 740):
in `(ZMod 4)⟦X⟧`, squaring the even part `b₀` of `f_1^2` leaves `2 * (f_1 * f_3) * b₀^2 ≠
2 * (f_1^3 * f_3)`. -/
theorem line740_spurious_square_folded_ne_zmod4 :
    2 * (pentagonalSeries (ZMod 4) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2)) ^ 2 ≠
      2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by
  rw [evenPart_pentagonal_sq_sq_eq_zmod4]
  exact line738_spurious_square_folded_ne_zmod4

/-- Counterexample falsifying the literal congruence in `main.tex`
(Section 5, line 740): keeping the spurious outer square on `f_2 f_8^5 / (f_4^2 f_{16}^2)` fails in
`(ZMod 4)⟦X⟧` at coefficient `X^2`. -/
theorem line740_spurious_square_ne_zmod4 :
    2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
            expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2) -
        X * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
            expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2))) *
      (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
        expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2)) ^ 2 ≠
      2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by
  rw [← PowerSeries.pentagonalSeries_mul_expand_three_two_dissection (R := ZMod 4)]
  exact line740_spurious_square_folded_ne_zmod4

/-- Repaired factored identity for `main.tex` (Section 5, line 738):
dropping the spurious outer square gives `2 * (f_1 * f_3) * (b₀ - 2 * X * b₁) = 2 * (f_1^3 * f_3)`
in `(ZMod 4)⟦X⟧`. -/
theorem line738_repaired_folded_zmod4 :
    2 * (pentagonalSeries (ZMod 4) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
            expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
            Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
              expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2) -
          2 * (X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
            expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2 *
            Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)))))) =
      2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by
  have h12 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
        expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2) -
      2 * (X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
        expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4))))) =
      pentagonalSeries (ZMod 4) ^ 2 := by
    rw [PowerSeries.pentagonalSeries_sq_two_dissection (R := ZMod 4), nsmul_eq_mul, Nat.cast_ofNat]
  rw [h12]
  ring

/-- Repaired literal identity for `main.tex` (Section 5, line 738):
dropping the spurious outer square on the $2$-dissection of $f_1^2$ gives an exact equality in
`(ZMod 4)⟦X⟧`. -/
theorem line738_repaired_zmod4 :
    2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
            expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2) -
        X * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
            expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2))) *
      (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2) -
        2 * (X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2 *
          Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)))))) =
      2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by
  rw [← PowerSeries.pentagonalSeries_mul_expand_three_two_dissection (R := ZMod 4)]
  exact line738_repaired_folded_zmod4

/-- Repaired factored congruence for `main.tex` (Section 5,
line 740): dropping the spurious outer square gives `2 * (f_1 * f_3) * b₀ = 2 * (f_1^3 * f_3)` in
`(ZMod 4)⟦X⟧`. -/
theorem line740_repaired_folded_zmod4 :
    2 * (pentagonalSeries (ZMod 4) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2)) =
      2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by
  set b0 := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
    expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
    Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
      expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2)
  set b1 := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
    expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2 *
    Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)))
  have h12 : 2 * b0 = 2 * pentagonalSeries (ZMod 4) ^ 2 := by
    have hs : pentagonalSeries (ZMod 4) ^ 2 = b0 - 2 * (X * b1) := by
      simpa [b0, b1, nsmul_eq_mul, Nat.cast_ofNat] using
        PowerSeries.pentagonalSeries_sq_two_dissection (R := ZMod 4)
    have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := natCast_eq_zero_powerSeries (by decide : (4 : ZMod 4) = 0)
    calc 2 * b0 = 2 * b0 - 4 * (X * b1) := by rw [h4]; ring
      _ = 2 * (b0 - 2 * (X * b1)) := by ring
      _ = 2 * pentagonalSeries (ZMod 4) ^ 2 := by rw [← hs]
  calc 2 * (pentagonalSeries (ZMod 4) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) * b0
      = (pentagonalSeries (ZMod 4) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) *
          (2 * b0) := by ring
    _ = (pentagonalSeries (ZMod 4) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) *
          (2 * pentagonalSeries (ZMod 4) ^ 2) := by rw [h12]
    _ = 2 * (pentagonalSeries (ZMod 4) ^ 3 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by ring

/-- Repaired literal congruence for `main.tex` (Section 5, line 740):
removing the spurious outer square on `f_2 f_8^5 / (f_4^2 f_{16}^2)` holds identically in
`(ZMod 4)⟦X⟧`. -/
theorem line740_repaired_zmod4 :
    2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
            expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2) -
        X * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
            expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2))) *
      (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
        expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2)) =
      2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by
  rw [← PowerSeries.pentagonalSeries_mul_expand_three_two_dissection (R := ZMod 4)]
  exact line740_repaired_folded_zmod4

end Lines738To740

/-! ### Discrepancy 3: Section 5, Line 742 (Omitted `f_{16}^2` Denominator Factor) -/

section Line742

private lemma line742_algebra {R : Type*} [CommRing R]
    (f2 f4 f6 f8 f12 f16 f24 q : R)
    (hdc0 : IsUnit (f4 ^ 2 * f6 * f24 ^ 2))
    (hdc1 : IsUnit (f2 * f8 ^ 2 * f12 ^ 2))
    (hdb0 : IsUnit (f4 ^ 2 * f16 ^ 2)) :
    2 * (f2 ^ 2 * f8 ^ 7 * f12 ^ 4 * Ring.inverse (f4 ^ 4 * f6 * f16 ^ 2 * f24 ^ 2)) -
      2 * (q * (f2 * f4 ^ 4 * f6 * f8 ^ 5 * f24 ^ 2 *
        Ring.inverse (f2 * f4 ^ 2 * f8 ^ 2 * f12 ^ 2 * f16 ^ 2))) =
      2 * (f2 * f8 ^ 2 * f12 ^ 4 * Ring.inverse (f4 ^ 2 * f6 * f24 ^ 2) -
        q * (f4 ^ 4 * f6 * f24 ^ 2 * Ring.inverse (f2 * f8 ^ 2 * f12 ^ 2))) *
        (f2 * f8 ^ 5 * Ring.inverse (f4 ^ 2 * f16 ^ 2)) := by
  have h0 : (f2 * f8 ^ 2 * f12 ^ 4 * Ring.inverse (f4 ^ 2 * f6 * f24 ^ 2)) *
      (f2 * f8 ^ 5 * Ring.inverse (f4 ^ 2 * f16 ^ 2)) =
      f2 ^ 2 * f8 ^ 7 * f12 ^ 4 * Ring.inverse (f4 ^ 4 * f6 * f16 ^ 2 * f24 ^ 2) := by
    rw [frac_mul_frac hdc0 hdb0]
    congr 1
    · ring
    · exact congrArg Ring.inverse (by ring)
  have h1 : (f4 ^ 4 * f6 * f24 ^ 2 * Ring.inverse (f2 * f8 ^ 2 * f12 ^ 2)) *
      (f2 * f8 ^ 5 * Ring.inverse (f4 ^ 2 * f16 ^ 2)) =
      f2 * f4 ^ 4 * f6 * f8 ^ 5 * f24 ^ 2 *
        Ring.inverse (f2 * f4 ^ 2 * f8 ^ 2 * f12 ^ 2 * f16 ^ 2) := by
    rw [frac_mul_frac hdc1 hdb0]
    congr 1
    · ring
    · exact congrArg Ring.inverse (by ring)
  rw [← h0, ← h1]
  ring

/-- Repaired congruence for `main.tex` (Section 5, line 742):
restoring the omitted `f_{16}^2` factor to the denominator of the first term makes the identity
hold in `(ZMod 4)⟦X⟧`. -/
theorem line742_repaired_zmod4 :
    2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 7 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
            expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2)) -
        2 * (X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2))) =
      2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by
  have hdc0 : IsUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
      expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2) :=
    ((isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 4) 2).mul
      (isUnit_expand_pent (ZMod 4) (NeZero.ne 6))).mul
      (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 24) 2)
  have hdc1 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 2 *
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2) :=
    ((isUnit_expand_pent (ZMod 4) (NeZero.ne 2)).mul
      (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 8) 2)).mul
      (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 12) 2)
  have hdb0 : IsUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
      expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2) :=
    (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 4) 2).mul
      (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 16) 2)
  rw [line742_algebra _ _ _ _ _ _ _ X hdc0 hdc1 hdb0]
  exact line740_repaired_zmod4

/-- Counterexample falsifying the literal display in `main.tex`
(Section 5, line 742): omitting `f_{16}^2` from the denominator of the first term fails in
`(ZMod 4)⟦X⟧` at coefficient `X^{32}` (`2 ≠ 0`). -/
theorem line742_missing_f16_sq_ne_zmod4 :
    2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 7 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
            expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2)) -
        2 * (X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 5 *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4)) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 4)) ^ 2))) ≠
      2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by
  intro heq
  set f1 := pentagonalSeries (ZMod 4)
  set f2 := expand 2 (NeZero.ne 2) f1
  set f4 := expand 4 (NeZero.ne 4) f1
  set f6 := expand 6 (NeZero.ne 6) f1
  set f8 := expand 8 (NeZero.ne 8) f1
  set f12 := expand 12 (NeZero.ne 12) f1
  set f16 := expand 16 (NeZero.ne 16) f1
  set f24 := expand 24 (NeZero.ne 24) f1
  set f32 := expand 32 (NeZero.ne 32) f1
  set num := f2 ^ 2 * f8 ^ 7 * f12 ^ 4
  set den := f4 ^ 4 * f6 * f24 ^ 2
  set evenLit := num * Ring.inverse den
  set evenTrue := num * Ring.inverse (f4 ^ 4 * f6 * f16 ^ 2 * f24 ^ 2)
  set oddTerm := X * (f2 * f4 ^ 4 * f6 * f8 ^ 5 * f24 ^ 2 *
    Ring.inverse (f2 * f4 ^ 2 * f8 ^ 2 * f12 ^ 2 * f16 ^ 2))
  have hsub : 2 * evenLit - 2 * oddTerm = 2 * evenTrue - 2 * oddTerm :=
    heq.trans line742_repaired_zmod4.symm
  have hdiff : 2 * (evenLit - evenTrue) = 0 := by
    have h0 : (2 * evenLit - 2 * oddTerm) - (2 * evenTrue - 2 * oddTerm) = 0 :=
      sub_eq_zero.mpr hsub
    rw [← h0]
    ring
  have hrel : evenLit = evenTrue * f16 ^ 2 := by
    dsimp only [evenLit, evenTrue, den]
    rw [mul_right_comm num _ (f16 ^ 2)]
    have ha : IsUnit (f4 ^ 4 * f6 * f24 ^ 2) :=
      ((isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 4) 4).mul
        (isUnit_expand_pent (ZMod 4) (NeZero.ne 6))).mul
        (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 24) 2)
    have hb : IsUnit (f4 ^ 4 * f6 * f16 ^ 2 * f24 ^ 2) :=
      (((isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 4) 4).mul
        (isUnit_expand_pent (ZMod 4) (NeZero.ne 6))).mul
        (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 16) 2)).mul
        (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 24) 2)
    exact frac_eq_of_mul_eq ha hb (by ring)
  have hsq2 : 2 * (f16 ^ 2 - 1) = 2 * (f32 - 1) := by
    have hmap : PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (f16 ^ 2 - 1) =
        PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (f32 - 1) := by
      simp only [f16, f32, f1, map_sub, map_pow, map_one, PowerSeries.map_expand,
        PowerSeries.map_pentagonalSeries]
      congr 1
      exact (PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 16) 1).trans (pow_one _)
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using
      PowerSeries.two_nsmul_eq_of_map_zmod2_zmod4 hmap
  have hzero : 2 * (evenTrue * (f32 - 1)) = 0 := by
    calc 2 * (evenTrue * (f32 - 1))
        = evenTrue * (2 * (f32 - 1)) := by ring
      _ = evenTrue * (2 * (f16 ^ 2 - 1)) := by rw [hsq2]
      _ = 2 * (evenTrue * f16 ^ 2 - evenTrue) := by ring
      _ = 2 * (evenLit - evenTrue) := by rw [← hrel]
      _ = 0 := hdiff
  have hc0_even : PowerSeries.coeff 0 evenTrue = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    have hnum : PowerSeries.constantCoeff num = 1 := by
      simp only [num, f2, f8, f12, f1, map_mul, map_pow, constantCoeff_expand_pent, one_pow,
        mul_one]
    have hden : PowerSeries.constantCoeff (f4 ^ 4 * f6 * f16 ^ 2 * f24 ^ 2) = 1 := by
      simp only [f4, f6, f16, f24, f1, map_mul, map_pow, constantCoeff_expand_pent, one_pow,
        mul_one]
    rw [hnum, constantCoeff_ringInverse_of_eq_one hden, mul_one]
  have hf32_cc : PowerSeries.constantCoeff f32 = 1 := constantCoeff_expand_pent (NeZero.ne 32)
  have hlt : ∀ k : ℕ, k < 32 → PowerSeries.coeff k (f32 - 1) = 0 := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_one, hf32_cc, sub_self]
    · have hnd : ¬ 32 ∣ k := fun ⟨m, hm⟩ ↦ by
        rcases eq_or_ne m 0 with rfl | hm0
        · exact hk0 (by omega)
        · have : 32 ≤ 32 * m := Nat.le_mul_of_pos_right 32 (Nat.pos_of_ne_zero hm0)
          omega
      rw [map_sub, PowerSeries.coeff_expand_of_not_dvd 32 (NeZero.ne 32) f1 hnd,
        PowerSeries.coeff_one]
      simp [hk0]
  have hc32_f32 : PowerSeries.coeff 32 (f32 - 1) = -1 := by
    rw [map_sub, show (32 : ℕ) = 32 * 1 by norm_num, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_one]
    simpa [f1] using coeff_one_pentagonal (R := ZMod 4)
  have hc32_prod : PowerSeries.coeff 32 (evenTrue * (f32 - 1)) = -1 := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, 32)]
    · rw [hc0_even, hc32_f32, mul_neg_one]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      have hlt32 : x.2 < 32 := by
        by_contra hge
        have hx2 : x.2 = 32 := by omega
        have hx1 : x.1 = 0 := by omega
        exact hne (Prod.ext hx1 hx2)
      rw [hlt x.2 hlt32, mul_zero]
    · intro hnot
      exact absurd (by simp : (0, 32) ∈ Finset.antidiagonal 32) hnot
  have hc := congrArg (PowerSeries.coeff 32) hzero
  rw [← map_ofNat (PowerSeries.C (R := ZMod 4)) 2, PowerSeries.coeff_C_mul,
    hc32_prod, map_zero] at hc
  exact absurd hc (by decide)

end Line742

end Papers.arxiv_2306_15130
