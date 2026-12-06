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

public import Papers.arxiv_2306_15130.DesignatedPartitionCompat
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Papers.arxiv_2306_15130.Defs

import PaperLib.NumberTheory.QSeries.TwoDissection
import Papers.arxiv_2306_15130.Dissections

/-!
# Congruences Modulo $4$ for $2$-Regular Partitions with Designated Summands

Formalization of the modulo-$4$ generating-function dissections, internal congruence, infinite
Ramanujan-type congruence families, and the closing modulo-$4$ congruence for $PD_2(n)$
(equivalently $PDO(n)$) over `ZMod 4`.

In particular, the generating-series congruence
$\sum_{n \ge 0} PD_2(n) X^n \equiv (f_2^3 / f_6)^2 + X f_{12}^2 \pmod{4}$ is proved directly from
the elementary $2$-dissection and Frobenius identity $f_1^4 \equiv f_2^2 \pmod{4}$ in `(ZMod 4)⟦X⟧`,
without external assumptions.

## Main declarations

* **$2$-dissections modulo $4$ and immediate congruences**:
  * `Papers.arxiv_2306_15130.dissect_two_zero_kRegularDesignatedSeries_two_zmod4`,
    `Papers.arxiv_2306_15130.dissect_two_one_kRegularDesignatedSeries_two_zmod4`.
  * `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_four_mul_add_three_mod_four`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_six_mul_add_three_mod_four`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_six_mul_add_five_mod_four`.
* **$4$- and $8$-dissections modulo $4$ and corollaries**:
  * `Papers.arxiv_2306_15130.dissect_four_zero_kRegularDesignatedSeries_two_zmod4`,
    `Papers.arxiv_2306_15130.dissect_four_two_kRegularDesignatedSeries_two_zmod4`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_eight_mul_add_six_mod_four`.
  * `Papers.arxiv_2306_15130.dissect_eight_zero_kRegularDesignatedSeries_two_zmod4`,
    `Papers.arxiv_2306_15130.dissect_eight_four_kRegularDesignatedSeries_two_zmod4`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_sixteen_mul_add_twelve_mod_four`.
* **Internal congruence and infinite families modulo $4$**:
  * `Papers.arxiv_2306_15130.kRegularDesignatedSeries_two_zmod4`,
    `Papers.arxiv_2306_15130.dissect_four_zero_eq_self_kRegularDesignatedSeries_two_zmod4`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_four_mul_modEq`.
  * `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_two_pow_mul_four_mul_add_three_mod_four`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_four_pow_mul_six_mul_add_five_mod_four`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_twentyFour_mul_add_twenty_mod_four`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_thirtyTwo_mul_add_twentyFour_mod_four`.
* **Closing modulo-$4$ congruence ($48n + 26$) and Herden et al. reduction**:
  * `Papers.arxiv_2306_15130.dissect_eight_two_kRegularDesignatedSeries_two_zmod4`,
    `Papers.arxiv_2306_15130.dissect_sixteen_ten_kRegularDesignatedSeries_two_zmod4`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_fortyEight_mul_add_twentySix_mod_four`,
    `Papers.arxiv_2306_15130.HerdenConjecture`,
    `Papers.arxiv_2306_15130.herdenConjecture_iff_mod25`.
* **Concrete sanity and non-vacuity checks**:
  * `Papers.arxiv_2306_15130.oddDesignatedCount_three_mod_four`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_four_not_mod_four`,
    `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_sixteen_mod_four`.

## Source correspondence

Corresponds to Sections 1, 3, and 5 of `main.tex`
(`arXiv:2306.15130v1`):

* Theorem 3.1: `dissect_two_zero_kRegularDesignatedSeries_two_zmod4`,
  `dissect_two_one_kRegularDesignatedSeries_two_zmod4`.
* Corollary 3.2: `kRegularDesignatedCount_two_four_mul_add_three_mod_four`,
  `kRegularDesignatedCount_two_six_mul_add_three_mod_four`,
  `kRegularDesignatedCount_two_six_mul_add_five_mod_four`.
* Theorem 3.3 (including Eq. (3)): `dissect_four_zero_kRegularDesignatedSeries_two_zmod4`,
  `dissect_four_two_kRegularDesignatedSeries_two_zmod4`.
* Corollary 3.4: `kRegularDesignatedCount_two_eight_mul_add_six_mod_four`.
* Corollary 3.5: `dissect_eight_zero_kRegularDesignatedSeries_two_zmod4`,
  `dissect_eight_four_kRegularDesignatedSeries_two_zmod4`.
* Corollary 3.6: `kRegularDesignatedCount_two_sixteen_mul_add_twelve_mod_four`.
* Theorem 3.7: `kRegularDesignatedSeries_two_zmod4`,
  `dissect_four_zero_eq_self_kRegularDesignatedSeries_two_zmod4`,
  `kRegularDesignatedCount_two_four_mul_modEq`.
* Theorem 1.2:
  `kRegularDesignatedCount_two_two_pow_mul_four_mul_add_three_mod_four`.
* Theorem 3.8:
  `kRegularDesignatedCount_two_four_pow_mul_six_mul_add_five_mod_four`.
* Conjecture 1.1 (proved items `16n+12`, `24n+20`, `32n+24`, `48n+26` and reduction
  to `25n+5`): `HerdenConjecture`, `herdenConjecture_iff_mod25`,
  `kRegularDesignatedCount_two_sixteen_mul_add_twelve_mod_four`,
  `kRegularDesignatedCount_two_twentyFour_mul_add_twenty_mod_four`,
  `kRegularDesignatedCount_two_thirtyTwo_mul_add_twentyFour_mod_four`,
  `kRegularDesignatedCount_two_fortyEight_mul_add_twentySix_mod_four`.
* Section 5, Theorem 5.1 (`PD_2(48n + 26) \equiv 0 \pmod{4}`):
  `dissect_eight_two_kRegularDesignatedSeries_two_zmod4`,
  `dissect_sixteen_ten_kRegularDesignatedSeries_two_zmod4`,
  `kRegularDesignatedCount_two_fortyEight_mul_add_twentySix_mod_four`.

## Formalization notes

In Section 5 of `main.tex` (`arXiv:2306.15130v1`, proof of Theorem 5.1,
`PD_2(48n + 26) \equiv 0 \pmod{4}`, lines 738–742), the intermediate display for `2 f_1^3 f_3`
carries a superfluous outer square on the `f_1^2` factor and omits `f_{16}^2` in the denominator
of its even part; the odd part modulo `4` and the theorem `PD_2(48n + 26) \equiv 0 \pmod{4}` hold
as stated (see `README.md#formalization-notes` and `Papers/arxiv_2306_15130/Errata.lean`).
-/

public section

namespace Papers.arxiv_2306_15130

open PowerSeries (X dissect expand pentagonalSeries)
open scoped PowerSeries

/-! ### Private Helpers -/

section PrivateHelpers

private lemma isUnit_pent_pow (R : Type*) [CommRing R] (k : ℕ) :
    IsUnit (pentagonalSeries R ^ k) :=
  (PowerSeries.isUnit_pentagonalSeries R).pow k

private lemma isUnit_expand_pent_pow (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    IsUnit (expand m hm (pentagonalSeries R) ^ k) :=
  (PowerSeries.isUnit_expand_pentagonalSeries R hm).pow k

private lemma eq_mul_ringInverse_of_mul_eq {R : Type*} [CommRing R] {a b u : R⟦X⟧}
    (hu : IsUnit u) (h : a * u = b) : a = b * Ring.inverse u := by
  rw [← h, mul_assoc, Ring.mul_inverse_cancel u hu, mul_one]

private lemma expand_expand_eq {R : Type*} [CommRing R] {m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hk : k ≠ 0) (h : m * n = k) (f : R⟦X⟧) :
    expand m hm (expand n hn f) = expand k hk f := by
  subst h
  exact (PowerSeries.expand_mul m hm n hn f).symm

private lemma pent_pow_four_zmod4 (k : ℕ) :
    pentagonalSeries (ZMod 4) ^ (4 * k) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ (2 * k) := by
  simpa using PowerSeries.expand_pentagonalSeries_pow_four_zmod4 one_ne_zero k

private lemma pent_sq_zmod2 (k : ℕ) :
    pentagonalSeries (ZMod 2) ^ (2 * k) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ k := by
  simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 one_ne_zero k

end PrivateHelpers

/-! ### $2$-Dissections Modulo $4$ and Immediate Congruences -/

section TwoDissectionsMod4

/-- Even $2$-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $4$:
`∑_{n ≥ 0} PD_2(2n) X^n = f_4^2 * Ring.inverse (f_1^2 f_3^2)` in `(ZMod 4)⟦X⟧`. -/
theorem dissect_two_zero_kRegularDesignatedSeries_two_zmod4 :
    dissect 2 0 (kRegularDesignatedSeries (ZMod 4) 2) =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
        Ring.inverse (pentagonalSeries (ZMod 4) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2) := by
  have hu13 : IsUnit (pentagonalSeries (ZMod 4) ^ 2 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2) :=
    (isUnit_pent_pow (ZMod 4) 2).mul (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 3) 2)
  have hu12 : IsUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2) :=
    isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 12) 2
  refine eq_mul_ringInverse_of_mul_eq hu13 ?_
  refine hu12.mul_right_cancel ?_
  have hmul := dissect_two_zero_kRegularDesignatedSeries_two_mul (ZMod 4)
  have h6 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 4 =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 6) 1
  calc dissect 2 0 (kRegularDesignatedSeries (ZMod 4) 2) *
          (pentagonalSeries (ZMod 4) ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2) *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2
      = dissect 2 0 (kRegularDesignatedSeries (ZMod 4) 2) *
          pentagonalSeries (ZMod 4) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2 := by ring
    _ = expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 4 := hmul
    _ = expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2 := by rw [h6]

/-- Odd $2$-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $4$:
`∑_{n ≥ 0} PD_2(2n + 1) X^n = f_6^2` in `(ZMod 4)⟦X⟧`. -/
theorem dissect_two_one_kRegularDesignatedSeries_two_zmod4 :
    dissect 2 1 (kRegularDesignatedSeries (ZMod 4) 2) =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2 := by
  have hu : IsUnit (pentagonalSeries (ZMod 4) ^ 4 *
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2) :=
    ((isUnit_pent_pow (ZMod 4) 4).mul (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 4) 2)).mul
      (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 6) 2)
  refine hu.mul_right_cancel ?_
  have hmul := dissect_two_one_kRegularDesignatedSeries_two_mul (ZMod 4)
  have h1 : pentagonalSeries (ZMod 4) ^ 4 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2 := by
    simpa using pent_pow_four_zmod4 1
  have h2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 4 =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 2) 1
  have h6 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 4 =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 6) 1
  calc dissect 2 1 (kRegularDesignatedSeries (ZMod 4) 2) *
          (pentagonalSeries (ZMod 4) ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2)
      = dissect 2 1 (kRegularDesignatedSeries (ZMod 4) 2) *
          pentagonalSeries (ZMod 4) ^ 4 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2 := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 6 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2 := hmul
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 4 := by
          rw [← h6]; ring
    _ = expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2 *
          (pentagonalSeries (ZMod 4) ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2) := by
          rw [← h1, h2]; ring

/-- For all `n : ℕ`, `PD_2(4n + 3) ≡ 0 [MOD 4]`. -/
theorem kRegularDesignatedCount_two_four_mul_add_three_mod_four (n : ℕ) :
    kRegularDesignatedCount 2 (4 * n + 3) ≡ 0 [MOD 4] := by
  have hdis : dissect 2 1 (kRegularDesignatedSeries (ZMod 4) 2) =
      expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2) := by
    rw [dissect_two_one_kRegularDesignatedSeries_two_zmod4,
      ← expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl, map_pow]
  rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by ring]
  exact coeff_dissect_kRegularDesignatedSeries_eq_zero_of_expand
    (NeZero.ne 2) (by decide) (by decide) hdis n

private lemma dissect_two_one_eq_expand_three_zmod4 :
    dissect 2 1 (kRegularDesignatedSeries (ZMod 4) 2) =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2) := by
  rw [dissect_two_one_kRegularDesignatedSeries_two_zmod4,
    ← expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl, map_pow]

/-- For all `n : ℕ`, `PD_2(6n + 3) ≡ 0 [MOD 4]`. -/
theorem kRegularDesignatedCount_two_six_mul_add_three_mod_four (n : ℕ) :
    kRegularDesignatedCount 2 (6 * n + 3) ≡ 0 [MOD 4] := by
  rw [show 6 * n + 3 = 2 * (3 * n + 1) + 1 by ring]
  exact coeff_dissect_kRegularDesignatedSeries_eq_zero_of_expand
    (NeZero.ne 3) (by decide) (by decide) dissect_two_one_eq_expand_three_zmod4 n

/-- For all `n : ℕ`, `PD_2(6n + 5) ≡ 0 [MOD 4]`. -/
theorem kRegularDesignatedCount_two_six_mul_add_five_mod_four (n : ℕ) :
    kRegularDesignatedCount 2 (6 * n + 5) ≡ 0 [MOD 4] := by
  rw [show 6 * n + 5 = 2 * (3 * n + 2) + 1 by ring]
  exact coeff_dissect_kRegularDesignatedSeries_eq_zero_of_expand
    (NeZero.ne 3) (by decide) (by decide) dissect_two_one_eq_expand_three_zmod4 n

end TwoDissectionsMod4

/-! ### $4$- and $8$-Dissections Modulo $4$ and Corollaries -/

section FourDissectionsMod4

/-- `(4, 0)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $4$:
`∑_{n ≥ 0} PD_2(4n) X^n = f_2^6 * Ring.inverse (f_6^2) + X * f_{12}^2` in `(ZMod 4)⟦X⟧`. -/
theorem dissect_four_zero_kRegularDesignatedSeries_two_zmod4 :
    dissect 4 0 (kRegularDesignatedSeries (ZMod 4) 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 6 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2) +
        X * expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2 := by
  set f1 := pentagonalSeries (ZMod 4)
  set f2 := expand 2 (NeZero.ne 2) f1
  set f3 := expand 3 (NeZero.ne 3) f1
  set f4 := expand 4 (NeZero.ne 4) f1
  set f6 := expand 6 (NeZero.ne 6) f1
  set f12 := expand 12 (NeZero.ne 12) f1
  have hu6 : IsUnit (f6 ^ 2) := isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 6) 2
  have hu412 : IsUnit (f4 ^ 6 * f12 ^ 6) :=
    (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 4) 6).mul
      (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 12) 6)
  have h1_4 : f1 ^ 4 = f2 ^ 2 := by simpa using pent_pow_four_zmod4 1
  have h2_4 : f2 ^ 4 = f4 ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 2) 1
  have h1_8 : f1 ^ 8 = f4 ^ 2 := by
    calc f1 ^ 8 = (f1 ^ 4) ^ 2 := by ring
      _ = (f2 ^ 2) ^ 2 := by rw [h1_4]
      _ = f2 ^ 4 := by ring
      _ = f4 ^ 2 := h2_4
  have h3_4 : f3 ^ 4 = f6 ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 3) 1
  have h6_4 : f6 ^ 4 = f12 ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 6) 1
  have hmul : dissect 4 0 (kRegularDesignatedSeries (ZMod 4) 2) * f6 ^ 2 =
      f2 ^ 6 + X * f12 ^ 2 * f6 ^ 2 := by
    refine hu412.mul_right_cancel ?_
    calc dissect 4 0 (kRegularDesignatedSeries (ZMod 4) 2) * f6 ^ 2 * (f4 ^ 6 * f12 ^ 6)
        = dissect 4 0 (kRegularDesignatedSeries (ZMod 4) 2) *
            (f4 ^ 2 * f6 ^ 2) * f4 ^ 4 * f12 ^ 2 * f12 ^ 4 := by ring
      _ = dissect 4 0 (kRegularDesignatedSeries (ZMod 4) 2) *
            f1 ^ 8 * f3 ^ 4 * f4 ^ 4 * f6 ^ 4 * f12 ^ 4 := by
            rw [← h1_8, ← h3_4, ← h6_4]; ring
      _ = f1 ^ 4 * f4 ^ 8 * f6 ^ 12 + X * (f2 ^ 12 * f3 ^ 4 * f12 ^ 8) :=
            dissect_four_zero_kRegularDesignatedSeries_two_mul (ZMod 4)
      _ = f2 ^ 2 * (f4 ^ 2 * f4 ^ 6) * (f6 ^ 4) ^ 3 +
            X * ((f2 ^ 4) ^ 3 * f3 ^ 4 * f12 ^ 8) := by rw [h1_4]; ring
      _ = f2 ^ 2 * (f2 ^ 4 * f4 ^ 6) * (f12 ^ 2) ^ 3 +
            X * ((f4 ^ 2) ^ 3 * f6 ^ 2 * f12 ^ 8) := by rw [h2_4, h6_4, h3_4]
      _ = (f2 ^ 6 + X * f12 ^ 2 * f6 ^ 2) * (f4 ^ 6 * f12 ^ 6) := by ring
  calc dissect 4 0 (kRegularDesignatedSeries (ZMod 4) 2)
      = (f2 ^ 6 + X * f12 ^ 2 * f6 ^ 2) * Ring.inverse (f6 ^ 2) :=
          eq_mul_ringInverse_of_mul_eq hu6 hmul
    _ = f2 ^ 6 * Ring.inverse (f6 ^ 2) + X * f12 ^ 2 * (f6 ^ 2 * Ring.inverse (f6 ^ 2)) := by
          ring
    _ = f2 ^ 6 * Ring.inverse (f6 ^ 2) + X * f12 ^ 2 := by
          rw [Ring.mul_inverse_cancel _ hu6, mul_one]

/-- `(4, 2)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $4$:
`∑_{n ≥ 0} PD_2(4n + 2) X^n = 2 * (f_2^3 f_6)` in `(ZMod 4)⟦X⟧`. -/
theorem dissect_four_two_kRegularDesignatedSeries_two_zmod4 :
    dissect 4 2 (kRegularDesignatedSeries (ZMod 4) 2) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4))) := by
  rw [dissect_four_two_kRegularDesignatedSeries_two (ZMod 4),
    show (2 : (ZMod 4)⟦X⟧) = ((2 : ℕ) : (ZMod 4)⟦X⟧) by norm_num,
    ← nsmul_eq_mul, ← nsmul_eq_mul]
  refine PowerSeries.two_nsmul_eq_of_map_zmod2_zmod4 ?_
  set g1 := pentagonalSeries (ZMod 2)
  set g2 := expand 2 (NeZero.ne 2) g1
  set g3 := expand 3 (NeZero.ne 3) g1
  set g6 := expand 6 (NeZero.ne 6) g1
  have hu : IsUnit (pentagonalSeries (ZMod 4) ^ 6 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2) :=
    (isUnit_pent_pow (ZMod 4) 6).mul (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 3) 2)
  have hu2 : IsUnit (g2 ^ 3 * g6) :=
    (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 2) 3).mul
      (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 6))
  have h1_6 : g1 ^ 6 = g2 ^ 3 := by simpa using pent_sq_zmod2 3
  have h3_2 : g3 ^ 2 = g6 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 3) 1
  simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit _ hu,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  change g2 ^ 6 * g6 ^ 2 * Ring.inverse (g1 ^ 6 * g3 ^ 2) = g2 ^ 3 * g6
  rw [h1_6, h3_2]
  calc g2 ^ 6 * g6 ^ 2 * Ring.inverse (g2 ^ 3 * g6)
      = (g2 ^ 3 * g6) * ((g2 ^ 3 * g6) * Ring.inverse (g2 ^ 3 * g6)) := by ring
    _ = g2 ^ 3 * g6 := by rw [Ring.mul_inverse_cancel _ hu2, mul_one]

/-- For all `n : ℕ`, `PD_2(8n + 6) ≡ 0 [MOD 4]`. -/
theorem kRegularDesignatedCount_two_eight_mul_add_six_mod_four (n : ℕ) :
    kRegularDesignatedCount 2 (8 * n + 6) ≡ 0 [MOD 4] := by
  have hdis : dissect 4 2 (kRegularDesignatedSeries (ZMod 4) 2) =
      expand 2 (NeZero.ne 2) (2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)))) := by
    rw [dissect_four_two_kRegularDesignatedSeries_two_zmod4, map_mul, map_ofNat, map_mul, map_pow,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
  rw [show 8 * n + 6 = 4 * (2 * n + 1) + 2 by ring]
  exact coeff_dissect_kRegularDesignatedSeries_eq_zero_of_expand
    (NeZero.ne 2) (by decide) (by decide) hdis n

private lemma dissect_four_zero_kRegularDesignatedSeries_two_zmod4_eq_expand_two :
    dissect 4 0 (kRegularDesignatedSeries (ZMod 4) 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4) ^ 6 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2)) +
        X * expand 2 (NeZero.ne 2) (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2) := by
  have hu3 : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2) :=
    isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 3) 2
  rw [dissect_four_zero_kRegularDesignatedSeries_two_zmod4]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hu3,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl]

/-- `(8, 0)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $4$:
`∑_{n ≥ 0} PD_2(8n) X^n = f_1^6 * Ring.inverse (f_3^2)` in `(ZMod 4)⟦X⟧`. -/
theorem dissect_eight_zero_kRegularDesignatedSeries_two_zmod4 :
    dissect 8 0 (kRegularDesignatedSeries (ZMod 4) 2) =
      pentagonalSeries (ZMod 4) ^ 6 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2) := by
  rw [show dissect 8 0 (kRegularDesignatedSeries (ZMod 4) 2) =
      dissect (4 * 2) (4 * 0 + 0) (kRegularDesignatedSeries (ZMod 4) 2) from rfl,
    ← dissect_dissect]
  exact PowerSeries.dissect_two_zero_of_eq
    dissect_four_zero_kRegularDesignatedSeries_two_zmod4_eq_expand_two

/-- `(8, 4)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $4$:
`∑_{n ≥ 0} PD_2(8n + 4) X^n = f_6^2` in `(ZMod 4)⟦X⟧`. -/
theorem dissect_eight_four_kRegularDesignatedSeries_two_zmod4 :
    dissect 8 4 (kRegularDesignatedSeries (ZMod 4) 2) =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2 := by
  rw [show dissect 8 4 (kRegularDesignatedSeries (ZMod 4) 2) =
      dissect (4 * 2) (4 * 1 + 0) (kRegularDesignatedSeries (ZMod 4) 2) from rfl,
    ← dissect_dissect]
  exact PowerSeries.dissect_two_one_of_eq
    dissect_four_zero_kRegularDesignatedSeries_two_zmod4_eq_expand_two

/-- For all `n : ℕ`, `PD_2(16n + 12) ≡ 0 [MOD 4]`. -/
theorem kRegularDesignatedCount_two_sixteen_mul_add_twelve_mod_four (n : ℕ) :
    kRegularDesignatedCount 2 (16 * n + 12) ≡ 0 [MOD 4] := by
  have hdis : dissect 8 4 (kRegularDesignatedSeries (ZMod 4) 2) =
      expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2) := by
    rw [dissect_eight_four_kRegularDesignatedSeries_two_zmod4,
      ← expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl, map_pow]
  rw [show 16 * n + 12 = 8 * (2 * n + 1) + 4 by ring]
  exact coeff_dissect_kRegularDesignatedSeries_eq_zero_of_expand
    (NeZero.ne 2) (by decide) (by decide) hdis n

end FourDissectionsMod4

/-! ### Internal Congruence and Infinite Families Modulo $4$ -/

section InternalCongruenceAndInfiniteFamiliesMod4

/-- Generating-series congruence modulo $4$:
`∑_{n ≥ 0} PD_2(n) X^n = f_2^6 * Ring.inverse (f_6^2) + X * f_{12}^2` in `(ZMod 4)⟦X⟧`. -/
theorem kRegularDesignatedSeries_two_zmod4 :
    kRegularDesignatedSeries (ZMod 4) 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 6 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2) +
        X * expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2 := by
  set f1 := pentagonalSeries (ZMod 4)
  set f2 := expand 2 (NeZero.ne 2) f1
  set f3 := expand 3 (NeZero.ne 3) f1
  set f4 := expand 4 (NeZero.ne 4) f1
  have hu13 : IsUnit (f1 ^ 2 * f3 ^ 2) :=
    (isUnit_pent_pow (ZMod 4) 2).mul (isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 3) 2)
  have hu3 : IsUnit (f3 ^ 2) := isUnit_expand_pent_pow (ZMod 4) (NeZero.ne 3) 2
  have h1_4 : f1 ^ 4 = f2 ^ 2 := by simpa using pent_pow_four_zmod4 1
  have h2_4 : f2 ^ 4 = f4 ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 2) 1
  have h4_2 : f4 ^ 2 = f1 ^ 8 := by
    calc f4 ^ 2 = f2 ^ 4 := h2_4.symm
      _ = (f2 ^ 2) ^ 2 := by ring
      _ = (f1 ^ 4) ^ 2 := by rw [← h1_4]
      _ = f1 ^ 8 := by ring
  have heven : dissect 2 0 (kRegularDesignatedSeries (ZMod 4) 2) =
      f1 ^ 6 * Ring.inverse (f3 ^ 2) := by
    rw [dissect_two_zero_kRegularDesignatedSeries_two_zmod4]
    refine hu13.mul_right_cancel ?_
    calc f4 ^ 2 * Ring.inverse (f1 ^ 2 * f3 ^ 2) * (f1 ^ 2 * f3 ^ 2)
        = f4 ^ 2 := by rw [mul_assoc, Ring.inverse_mul_cancel _ hu13, mul_one]
      _ = f1 ^ 8 := h4_2
      _ = f1 ^ 6 * f1 ^ 2 * (Ring.inverse (f3 ^ 2) * f3 ^ 2) := by
            rw [Ring.inverse_mul_cancel _ hu3]; ring
      _ = f1 ^ 6 * Ring.inverse (f3 ^ 2) * (f1 ^ 2 * f3 ^ 2) := by ring
  conv_lhs => rw [PowerSeries.eq_expand_two_dissect_add (kRegularDesignatedSeries (ZMod 4) 2)]
  rw [heven, dissect_two_one_kRegularDesignatedSeries_two_zmod4]
  dsimp only [f1, f2, f3] at hu3 ⊢
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hu3,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl]

/-- Fixed-point property of the `(4, 0)`-dissection modulo $4$:
`dissect 4 0 (kRegularDesignatedSeries (ZMod 4) 2) = kRegularDesignatedSeries (ZMod 4) 2`. -/
theorem dissect_four_zero_eq_self_kRegularDesignatedSeries_two_zmod4 :
    dissect 4 0 (kRegularDesignatedSeries (ZMod 4) 2) =
      kRegularDesignatedSeries (ZMod 4) 2 := by
  rw [dissect_four_zero_kRegularDesignatedSeries_two_zmod4, ← kRegularDesignatedSeries_two_zmod4]

/-- Internal congruence modulo $4$: for all `n : ℕ`, `PD_2(4n) ≡ PD_2(n) [MOD 4]`. -/
theorem kRegularDesignatedCount_two_four_mul_modEq (n : ℕ) :
    kRegularDesignatedCount 2 (4 * n) ≡ kRegularDesignatedCount 2 n [MOD 4] := by
  apply kRegularDesignatedCount_modEq_of_coeff_zmod
  have hc := congrArg (PowerSeries.coeff n)
    dissect_four_zero_eq_self_kRegularDesignatedSeries_two_zmod4
  simpa only [PowerSeries.coeff_dissect, add_zero] using hc

/-- Infinite family of congruences modulo $4$: for all `α n : ℕ`,
`PD_2(2 ^ α * (4 * n + 3)) ≡ 0 [MOD 4]`. -/
theorem kRegularDesignatedCount_two_two_pow_mul_four_mul_add_three_mod_four (α n : ℕ) :
    kRegularDesignatedCount 2 (2 ^ α * (4 * n + 3)) ≡ 0 [MOD 4] := by
  induction α using Nat.strong_induction_on with
  | ind α ih =>
    rcases α with _ | _ | α
    · rw [show 2 ^ 0 * (4 * n + 3) = 4 * n + 3 by ring]
      exact kRegularDesignatedCount_two_four_mul_add_three_mod_four n
    · rw [show 2 ^ 1 * (4 * n + 3) = 8 * n + 6 by ring]
      exact kRegularDesignatedCount_two_eight_mul_add_six_mod_four n
    · rw [show 2 ^ (α + 2) * (4 * n + 3) = 4 * (2 ^ α * (4 * n + 3)) by ring]
      exact (kRegularDesignatedCount_two_four_mul_modEq _).trans (ih α (by omega))

/-- Second infinite family of congruences modulo $4$: for all `α n : ℕ`,
`PD_2(4 ^ α * (6 * n + 5)) ≡ 0 [MOD 4]`. -/
theorem kRegularDesignatedCount_two_four_pow_mul_six_mul_add_five_mod_four (α n : ℕ) :
    kRegularDesignatedCount 2 (4 ^ α * (6 * n + 5)) ≡ 0 [MOD 4] := by
  induction α with
  | zero =>
    rw [show 4 ^ 0 * (6 * n + 5) = 6 * n + 5 by ring]
    exact kRegularDesignatedCount_two_six_mul_add_five_mod_four n
  | succ α ih =>
    rw [show 4 ^ (α + 1) * (6 * n + 5) = 4 * (4 ^ α * (6 * n + 5)) by ring]
    exact (kRegularDesignatedCount_two_four_mul_modEq _).trans ih

/-- For all `n : ℕ`, `PD_2(24n + 20) ≡ 0 [MOD 4]`. -/
theorem kRegularDesignatedCount_two_twentyFour_mul_add_twenty_mod_four (n : ℕ) :
    kRegularDesignatedCount 2 (24 * n + 20) ≡ 0 [MOD 4] := by
  rw [show 24 * n + 20 = 4 ^ 1 * (6 * n + 5) by ring]
  exact kRegularDesignatedCount_two_four_pow_mul_six_mul_add_five_mod_four 1 n

/-- For all `n : ℕ`, `PD_2(32n + 24) ≡ 0 [MOD 4]`. -/
theorem kRegularDesignatedCount_two_thirtyTwo_mul_add_twentyFour_mod_four (n : ℕ) :
    kRegularDesignatedCount 2 (32 * n + 24) ≡ 0 [MOD 4] := by
  rw [show 32 * n + 24 = 2 ^ 3 * (4 * n + 3) by ring]
  exact kRegularDesignatedCount_two_two_pow_mul_four_mul_add_three_mod_four 3 n

end InternalCongruenceAndInfiniteFamiliesMod4

/-! ### Closing Congruence Modulo $4$: $PD_2(48n + 26) \equiv 0 \pmod{4}$ -/

section ClosingCongruenceMod4

/-- `(8, 2)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $4$:
`∑_{n ≥ 0} PD_2(8n + 2) X^n = 2 * (f_1^3 f_3)` in `(ZMod 4)⟦X⟧`. -/
theorem dissect_eight_two_kRegularDesignatedSeries_two_zmod4 :
    dissect 8 2 (kRegularDesignatedSeries (ZMod 4) 2) =
      2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))) := by
  have h42 : dissect 4 2 (kRegularDesignatedSeries (ZMod 4) 2) =
      expand 2 (NeZero.ne 2) (2 * (pentagonalSeries (ZMod 4) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)))) := by
    rw [dissect_four_two_kRegularDesignatedSeries_two_zmod4, map_mul, map_ofNat, map_mul, map_pow,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
  rw [show dissect 8 2 (kRegularDesignatedSeries (ZMod 4) 2) =
      dissect (4 * 2) (4 * 0 + 2) (kRegularDesignatedSeries (ZMod 4) 2) from rfl,
    ← dissect_dissect, h42, PowerSeries.dissect_expand_zero]

/-- `(16, 10)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $4$:
`∑_{n ≥ 0} PD_2(16n + 10) X^n = 2 * (f_3 f_6^2)` in `(ZMod 4)⟦X⟧`. -/
theorem dissect_sixteen_ten_kRegularDesignatedSeries_two_zmod4 :
    dissect 16 10 (kRegularDesignatedSeries (ZMod 4) 2) =
      2 * (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2) := by
  rw [show dissect 16 10 (kRegularDesignatedSeries (ZMod 4) 2) =
      dissect (8 * 2) (8 * 1 + 2) (kRegularDesignatedSeries (ZMod 4) 2) from rfl,
    ← dissect_dissect, dissect_eight_two_kRegularDesignatedSeries_two_zmod4,
    show (2 : (ZMod 4)⟦X⟧) = ((2 : ℕ) : (ZMod 4)⟦X⟧) by norm_num,
    dissect_natCast_mul, ← nsmul_eq_mul, ← nsmul_eq_mul]
  refine PowerSeries.two_nsmul_eq_of_map_zmod2_zmod4 ?_
  let red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  set g1 := pentagonalSeries (ZMod 2)
  set g2 := expand 2 (NeZero.ne 2) g1
  set g3 := expand 3 (NeZero.ne 3) g1
  set g4 := expand 4 (NeZero.ne 4) g1
  set g6 := expand 6 (NeZero.ne 6) g1
  set g12 := expand 12 (NeZero.ne 12) g1
  have hneg : ∀ x : (ZMod 2)⟦X⟧, -x = x := fun x ↦ by
    have h1 : (-1 : ZMod 2) = 1 := by decide
    calc -x = (-1 : (ZMod 2)⟦X⟧) * x := by rw [neg_one_mul]
      _ = PowerSeries.C (-1 : ZMod 2) * x := by rw [map_neg, map_one]
      _ = 1 * x := by rw [h1, map_one]
      _ = x := one_mul x
  have hu : IsUnit (g1 * g4 ^ 2 * g6 ^ 2) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).mul
      (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 4) 2)).mul
      (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 6) 2)
  have h2_4 : g2 ^ 4 = g4 ^ 2 := by
    calc g2 ^ 4 = (g2 ^ 2) ^ 2 := by ring
      _ = g4 ^ 2 := by
            rw [show g2 ^ 2 = g4 from by
              simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 2) 1]
  have h6_2 : g6 ^ 2 = g12 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 6) 1
  rw [← PowerSeries.dissect_map red, map_mul, map_pow, PowerSeries.map_expand,
    PowerSeries.map_pentagonalSeries, map_mul, map_pow, PowerSeries.map_expand,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  change dissect 2 1 (g1 ^ 3 * g3) = g3 * g6 ^ 2
  rw [show g1 ^ 3 * g3 = expand 2 (NeZero.ne 2) g1 * (g1 * g3) by
      rw [← PowerSeries.pentagonalSeries_pow_prime_zmod Nat.prime_two]; ring,
    PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    PowerSeries.dissect_two_one_pentagonalSeries_mul_expand_three, hneg]
  change g1 * (g2 ^ 4 * g3 * g12 ^ 2 * Ring.inverse (g1 * g4 ^ 2 * g6 ^ 2)) = g3 * g6 ^ 2
  rw [h2_4, ← h6_2]
  calc g1 * (g4 ^ 2 * g3 * (g6 ^ 2) ^ 2 * Ring.inverse (g1 * g4 ^ 2 * g6 ^ 2))
      = (g3 * g6 ^ 2) * ((g1 * g4 ^ 2 * g6 ^ 2) * Ring.inverse (g1 * g4 ^ 2 * g6 ^ 2)) := by
          ring
    _ = g3 * g6 ^ 2 := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

/-- For all `n : ℕ`, `PD_2(48n + 26) ≡ 0 [MOD 4]`. -/
theorem kRegularDesignatedCount_two_fortyEight_mul_add_twentySix_mod_four (n : ℕ) :
    kRegularDesignatedCount 2 (48 * n + 26) ≡ 0 [MOD 4] := by
  have hdis : dissect 16 10 (kRegularDesignatedSeries (ZMod 4) 2) =
      expand 3 (NeZero.ne 3) (2 * (pentagonalSeries (ZMod 4) *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2)) := by
    rw [dissect_sixteen_ten_kRegularDesignatedSeries_two_zmod4, map_mul, map_ofNat, map_mul,
      map_pow, expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl]
  rw [show 48 * n + 26 = 16 * (3 * n + 1) + 10 by ring]
  exact coeff_dissect_kRegularDesignatedSeries_eq_zero_of_expand
    (NeZero.ne 3) (by decide) (by decide) hdis n

/-- Herden et al.'s five-progression modulo-`4` conjecture (Conjecture 1.1,
`Nat.Partition.HerdenConjecture`). -/
abbrev HerdenConjecture : Prop := Nat.Partition.HerdenConjecture

/-- Having proved the `16n + 12`, `24n + 20`, `32n + 24`, and `48n + 26` congruences modulo `4`,
Herden et al.'s Conjecture (Conjecture 1.1) reduces to the single remaining
progression `PD_2(25n + 5) ≡ 0 [MOD 4]`. -/
theorem herdenConjecture_iff_mod25 :
    HerdenConjecture ↔ ∀ n : ℕ, kRegularDesignatedCount 2 (25 * n + 5) ≡ 0 [MOD 4] :=
  ⟨fun h ↦ Nat.Partition.herdenConjecture_mod25 h,
    fun h25 ↦ Nat.Partition.herdenConjecture_of_parts
      kRegularDesignatedCount_two_sixteen_mul_add_twelve_mod_four
      kRegularDesignatedCount_two_twentyFour_mul_add_twenty_mod_four
      h25
      kRegularDesignatedCount_two_thirtyTwo_mul_add_twentyFour_mod_four
      kRegularDesignatedCount_two_fortyEight_mul_add_twentySix_mod_four⟩

end ClosingCongruenceMod4

/-! ### Concrete Sanity and Non-Vacuity Checks -/

section ConcreteChecks

/-- Concrete base-case check for odd designated partitions: `PDO(3) ≡ 0 [MOD 4]`. -/
theorem oddDesignatedCount_three_mod_four : oddDesignatedCount 3 ≡ 0 [MOD 4] := by
  rw [oddDesignatedCount_eq_kRegularDesignatedCount_two]
  exact kRegularDesignatedCount_two_four_mul_add_three_mod_four 0

/-- Non-vacuity check: not every `PD_2(n)` vanishes modulo `4` (`PD_2(4) = 5 ≢ 0 [MOD 4]`). -/
theorem kRegularDesignatedCount_two_four_not_mod_four :
    ¬ (kRegularDesignatedCount 2 4 ≡ 0 [MOD 4]) := by
  rw [kRegularDesignatedCount_two_four]
  decide

/-- Concrete internal-congruence witness: `PD_2(16) ≡ 1 [MOD 4]`. -/
theorem kRegularDesignatedCount_two_sixteen_mod_four :
    kRegularDesignatedCount 2 16 ≡ 1 [MOD 4] := by
  have h1 := kRegularDesignatedCount_two_four_mul_modEq 4
  have h2 := kRegularDesignatedCount_two_four_mul_modEq 1
  rw [mul_one, ← oddDesignatedCount_eq_kRegularDesignatedCount_two 1, oddDesignatedCount_one] at h2
  exact h1.trans h2

end ConcreteChecks

end Papers.arxiv_2306_15130
