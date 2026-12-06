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
import Papers.arxiv_2306_15130.Dissections

/-!
# Congruences Modulo $8$ for $2$-Regular Partitions with Designated Summands

Formalization of the modulo-$8$ generating-function dissections, base congruences, internal
congruence, and main infinite family of congruences modulo $8$ for $PD_2(n)$ (equivalently
$PDO(n)$) over `ZMod 8`.

## Main declarations

* **Base case $\alpha = 0$ ($8n + 7$)**:
  `Papers.arxiv_2306_15130.dissect_four_three_kRegularDesignatedSeries_two_zmod8`,
  `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_eight_mul_add_seven_mod_eight`.
* **Base case $\alpha = 1$ ($16n + 14$)**:
  `Papers.arxiv_2306_15130.dissect_eight_six_kRegularDesignatedSeries_two_zmod8`,
  `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_sixteen_mul_add_fourteen_mod_eight`.
* **Base case $\alpha = 2$ ($32n + 28$)**:
  `Papers.arxiv_2306_15130.dissect_four_zero_kRegularDesignatedSeries_two_zmod8`,
  `Papers.arxiv_2306_15130.dissect_eight_four_kRegularDesignatedSeries_two_zmod8`,
  `Papers.arxiv_2306_15130.dissect_sixteen_twelve_kRegularDesignatedSeries_two_zmod8`,
  `Papers.arxiv_2306_15130.dissect_thirtyTwo_twentyEight_kRegularDesignatedSeries_two_zmod8`,
  `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_thirtyTwo_mul_add_twentyEight_mod_eight`.
* **Base case $\alpha = 3$ ($64n + 56$)**:
  `Papers.arxiv_2306_15130.dissect_eight_zero_kRegularDesignatedSeries_two_zmod8`,
  `Papers.arxiv_2306_15130.dissect_sixteen_eight_kRegularDesignatedSeries_two_zmod8`,
  `Papers.arxiv_2306_15130.dissect_thirtyTwo_twentyFour_kRegularDesignatedSeries_two_zmod8`,
  `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_sixtyFour_mul_add_fiftySix_mod_eight`.
* **Internal congruence and main infinite family modulo $8$**:
  `Papers.arxiv_2306_15130.dissect_sixteen_zero_eq_four_zero_kRegularDesignatedSeries_two_zmod8`,
  `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_sixteen_mul_modEq_four_mul`,
  `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_two_pow_mul_eight_mul_add_seven_mod_eight`.
* **Concrete sanity and non-vacuity checks**:
  `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_seven_mod_eight`,
  `Papers.arxiv_2306_15130.oddDesignatedCount_seven_mod_eight`,
  `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_four_not_mod_eight`,
  `Papers.arxiv_2306_15130.kRegularDesignatedCount_two_sixteen_mod_eight`.

## Source correspondence

Corresponds to Sections 1 and 4 of `main.tex`
(`arXiv:2306.15130v1`):

* `\label{8n7_mod8}`: `dissect_four_three_kRegularDesignatedSeries_two_zmod8`,
  `kRegularDesignatedCount_two_eight_mul_add_seven_mod_eight`.
* `\label{16n14_mod8}`: `dissect_eight_six_kRegularDesignatedSeries_two_zmod8`,
  `kRegularDesignatedCount_two_sixteen_mul_add_fourteen_mod_eight`.
* `\label{4n_mod8_overall}`, `\label{4n_mod8}`:
  `dissect_four_zero_kRegularDesignatedSeries_two_zmod8`.
* `\label{32n28_mod8}`: `dissect_eight_four_kRegularDesignatedSeries_two_zmod8`,
  `dissect_sixteen_twelve_kRegularDesignatedSeries_two_zmod8`,
  `dissect_thirtyTwo_twentyEight_kRegularDesignatedSeries_two_zmod8`,
  `kRegularDesignatedCount_two_thirtyTwo_mul_add_twentyEight_mod_eight`.
* `\label{8n_mod8}`: `dissect_eight_zero_kRegularDesignatedSeries_two_zmod8`.
* `\label{64n56_mod8}`: `dissect_sixteen_eight_kRegularDesignatedSeries_two_zmod8`,
  `dissect_thirtyTwo_twentyFour_kRegularDesignatedSeries_two_zmod8`,
  `kRegularDesignatedCount_two_sixtyFour_mul_add_fiftySix_mod_eight`.
* `\label{internal_cong_mod8}`:
  `dissect_sixteen_zero_eq_four_zero_kRegularDesignatedSeries_two_zmod8`,
  `kRegularDesignatedCount_two_sixteen_mul_modEq_four_mul`.
* `\label{infinite_family_mod8}`:
  `kRegularDesignatedCount_two_two_pow_mul_eight_mul_add_seven_mod_eight`.

## Formalization Notes

In Section 4 of `main.tex` (`arXiv:2306.15130v1`, closing display of
the proof of `PD_2(64n + 56) \equiv 0 \pmod{8}`, lines 667–669), the left-hand side of
`4 \frac{f_6^2 f_8}{f_2}` retains `q^{2n+1}` from the preceding line instead of `q^n` after
dividing by `q` and replacing `q^2` by `q`. The mathematical identity holds for `dissect 32 24`,
and the theorem `PD_2(64n + 56) \equiv 0 \pmod{8}` holds as stated (see
`README.md#formalization-notes` and `Papers/arxiv_2306_15130/Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2306_15130

open PowerSeries (X dissect expand pentagonalSeries)
open scoped PowerSeries

/-! ### Private Algebraic and Modular Reduction Helpers -/

section PrivateHelpers

private lemma isUnit_pent_pow (R : Type*) [CommRing R] (k : ℕ) :
    IsUnit (pentagonalSeries R ^ k) :=
  (PowerSeries.isUnit_pentagonalSeries R).pow k

private lemma isUnit_expand_pent_pow (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    IsUnit (expand m hm (pentagonalSeries R) ^ k) :=
  (PowerSeries.isUnit_expand_pentagonalSeries R hm).pow k

private lemma expand_expand_eq {R : Type*} [CommRing R] {m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hk : k ≠ 0) (h : m * n = k) (f : R⟦X⟧) :
    expand m hm (expand n hn f) = expand k hk f := by
  subst h
  exact (PowerSeries.expand_mul m hm n hn f).symm

private lemma frac_mul_frac {R : Type*} [CommRing R] {a b d₁ d₂ : R}
    (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂) :
    (a * Ring.inverse d₁) * (b * Ring.inverse d₂) = (a * b) * Ring.inverse (d₁ * d₂) := by
  refine (hd₁.mul hd₂).mul_right_cancel ?_
  calc (a * Ring.inverse d₁) * (b * Ring.inverse d₂) * (d₁ * d₂)
      = a * (Ring.inverse d₁ * d₁) * (b * (Ring.inverse d₂ * d₂)) := by ring
    _ = a * b := by
          rw [Ring.inverse_mul_cancel _ hd₁, Ring.inverse_mul_cancel _ hd₂, mul_one, mul_one]
    _ = (a * b) * (Ring.inverse (d₁ * d₂) * (d₁ * d₂)) := by
          rw [Ring.inverse_mul_cancel _ (hd₁.mul hd₂), mul_one]
    _ = (a * b) * Ring.inverse (d₁ * d₂) * (d₁ * d₂) := by ring

private lemma frac_pow {R : Type*} [CommRing R] {a d : R} (hd : IsUnit d) (k : ℕ) :
    (a * Ring.inverse d) ^ k = a ^ k * Ring.inverse (d ^ k) := by
  refine (hd.pow k).mul_right_cancel ?_
  calc (a * Ring.inverse d) ^ k * d ^ k
      = a ^ k * (Ring.inverse d * d) ^ k := by rw [mul_pow, mul_assoc, ← mul_pow]
    _ = a ^ k := by rw [Ring.inverse_mul_cancel _ hd, one_pow, mul_one]
    _ = a ^ k * (Ring.inverse (d ^ k) * d ^ k) := by
          rw [Ring.inverse_mul_cancel _ (hd.pow k), mul_one]
    _ = a ^ k * Ring.inverse (d ^ k) * d ^ k := by ring

private lemma frac_eq_of_mul_eq {R : Type*} [CommRing R] {a b d₁ d₂ : R}
    (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂) (h : a * d₂ = b * d₁) :
    a * Ring.inverse d₁ = b * Ring.inverse d₂ := by
  refine (hd₁.mul hd₂).mul_right_cancel ?_
  calc a * Ring.inverse d₁ * (d₁ * d₂)
      = a * (Ring.inverse d₁ * d₁) * d₂ := by ring
    _ = a * d₂ := by rw [Ring.inverse_mul_cancel _ hd₁, mul_one]
    _ = b * d₁ := h
    _ = b * (Ring.inverse d₂ * d₂) * d₁ := by rw [Ring.inverse_mul_cancel _ hd₂, mul_one]
    _ = b * Ring.inverse d₂ * (d₁ * d₂) := by ring

private lemma frac_eq_of_eq_mul {R : Type*} [CommRing R] {a b d : R}
    (hd : IsUnit d) (h : a = b * d) :
    a * Ring.inverse d = b := by
  rw [h, mul_assoc, Ring.mul_inverse_cancel d hd, mul_one]

private lemma dissect_add {R : Type*} [Semiring R] (m r : ℕ) (f g : R⟦X⟧) :
    dissect m r (f + g) = dissect m r f + dissect m r g := by
  ext n
  simp

private lemma pow_four_eq_expand_two_dissect {R : Type*} [CommRing R] (f : R⟦X⟧) :
    f ^ 4 =
      expand 2 (NeZero.ne 2) (dissect 2 0 f ^ 4 +
          6 * (X * (dissect 2 0 f ^ 2 * dissect 2 1 f ^ 2)) +
          X ^ 2 * dissect 2 1 f ^ 4) +
        X * expand 2 (NeZero.ne 2) (4 * (dissect 2 0 f ^ 3 * dissect 2 1 f) +
          4 * (X * (dissect 2 0 f * dissect 2 1 f ^ 3))) := by
  conv_lhs => rw [PowerSeries.eq_expand_two_dissect_add f]
  simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]
  ring

private lemma dissect_two_zero_pow_four {R : Type*} [CommRing R] (f : R⟦X⟧) :
    dissect 2 0 (f ^ 4) =
      dissect 2 0 f ^ 4 + 6 * (X * (dissect 2 0 f ^ 2 * dissect 2 1 f ^ 2)) +
        X ^ 2 * dissect 2 1 f ^ 4 :=
  PowerSeries.dissect_two_zero_of_eq (pow_four_eq_expand_two_dissect f)

private lemma dissect_two_one_pow_four {R : Type*} [CommRing R] (f : R⟦X⟧) :
    dissect 2 1 (f ^ 4) =
      4 * (dissect 2 0 f ^ 3 * dissect 2 1 f) +
        4 * (X * (dissect 2 0 f * dissect 2 1 f ^ 3)) :=
  PowerSeries.dissect_two_one_of_eq (pow_four_eq_expand_two_dissect f)

private lemma natCast_eq_zero_powerSeries {m n : ℕ} (h : (n : ZMod m) = 0) :
    (n : (ZMod m)⟦X⟧) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ZMod m)), h, map_zero]

private lemma natCast_eq_natCast_powerSeries {m a b : ℕ}
    (h : (a : ZMod m) = (b : ZMod m)) :
    (a : (ZMod m)⟦X⟧) = (b : (ZMod m)⟦X⟧) := by
  rw [← map_natCast (PowerSeries.C (R := ZMod m)) a,
    ← map_natCast (PowerSeries.C (R := ZMod m)) b, h]

private lemma neg_eq_self_zmod2 (x : (ZMod 2)⟦X⟧) : -x = x := by
  have h1 : (-1 : (ZMod 2)⟦X⟧) = 1 := by
    rw [← map_one (PowerSeries.C (R := ZMod 2)), ← map_neg (PowerSeries.C (R := ZMod 2)),
      show (-1 : ZMod 2) = 1 by decide]
  rw [← neg_one_mul, h1, one_mul]

private lemma add_self_zmod2 (x : (ZMod 2)⟦X⟧) : x + x = 0 := by
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
    simpa using natCast_eq_zero_powerSeries (m := 2) (n := 2) (by decide)
  calc x + x = 2 * x := (two_mul x).symm
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private def red28 : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)

private def red48 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)

private lemma four_mul_eq_of_map_zmod2 {f g : (ZMod 8)⟦X⟧}
    (h : PowerSeries.map red28 f = PowerSeries.map red28 g) :
    4 * f = 4 * g := by
  have h4 := PowerSeries.four_nsmul_eq_of_map_zmod2_zmod8 h
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h4

private lemma six_mul_eq_of_map_zmod4 {f g : (ZMod 8)⟦X⟧}
    (h : PowerSeries.map red48 f = PowerSeries.map red48 g) :
    6 * f = 6 * g := by
  have h2 := PowerSeries.two_nsmul_eq_of_map_zmod4_zmod8 h
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h2
  calc 6 * f = 3 * (2 * f) := by ring
    _ = 3 * (2 * g) := by rw [h2]
    _ = 6 * g := by ring

private lemma isUnit_denom_inv13_even (R : Type*) [CommRing R] :
    IsUnit (pentagonalSeries R ^ 2 *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) :=
  (((isUnit_pent_pow R 2).mul
    (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2))).mul
    (isUnit_expand_pent_pow R (NeZero.ne 3) 4)).mul
    (isUnit_expand_pent_pow R (NeZero.ne 12) 2)

private lemma isUnit_denom_inv13_odd (R : Type*) [CommRing R] :
    IsUnit (pentagonalSeries R ^ 4 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
  (((isUnit_pent_pow R 4).mul
    (isUnit_expand_pent_pow R (NeZero.ne 3) 2)).mul
    (isUnit_expand_pent_pow R (NeZero.ne 4) 2)).mul
    (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 6))

private lemma map_red28_dissect_two_zero_inv_pent_mul_three :
    PowerSeries.map red28 (dissect 2 0 (Ring.inverse
        (pentagonalSeries (ZMod 8) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2 *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2))) := by
  rw [PowerSeries.dissect_two_zero_inv_pentagonalSeries_mul_expand_three]
  simp only [map_mul, map_pow,
    PowerSeries.map_ringInverse_of_isUnit red28 (isUnit_denom_inv13_even (ZMod 8)),
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  refine frac_eq_of_mul_eq (isUnit_denom_inv13_even (ZMod 2))
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 6)) ?_
  have h1 : pentagonalSeries (ZMod 2) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 one_ne_zero 1
  have h2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 4 =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 2) 2
  have h3 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 4 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 3) 2
  have h6 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 4 =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 6) 2
  rw [h1, ← h2, h3, ← h6]
  ring

private lemma map_red28_dissect_two_one_inv_pent_mul_three :
    PowerSeries.map red28 (dissect 2 1 (Ring.inverse
        (pentagonalSeries (ZMod 8) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))) := by
  rw [PowerSeries.dissect_two_one_inv_pentagonalSeries_mul_expand_three]
  simp only [map_mul, map_pow,
    PowerSeries.map_ringInverse_of_isUnit red28 (isUnit_denom_inv13_odd (ZMod 8)),
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  refine frac_eq_of_mul_eq (isUnit_denom_inv13_odd (ZMod 2))
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)) ?_
  have h1 : pentagonalSeries (ZMod 2) ^ 4 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 one_ne_zero 2
  have h2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 4 =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 2) 2
  have h3 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 2 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 3) 1
  have h6 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 4 =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 6) 2
  rw [h1, ← h2, h3, ← h6]
  ring

end PrivateHelpers

/-! ### Base Case $\alpha = 0$: $PD_2(8n + 7) \equiv 0 \pmod{8}$ -/

section BaseCaseAlphaZero

/-- `(4, 3)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $8$:
`∑_{n ≥ 0} PD_2(4n + 3) X^n = 4 * (f_4^4 f_6 * Ring.inverse (f_2^2))` in `(ZMod 8)⟦X⟧`. -/
theorem dissect_four_three_kRegularDesignatedSeries_two_zmod8 :
    dissect 4 3 (kRegularDesignatedSeries (ZMod 8) 2) =
      4 * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2)) := by
  rw [dissect_four_three_kRegularDesignatedSeries_two (ZMod 8)]
  refine four_mul_eq_of_map_zmod2 ?_
  have hu13 : IsUnit (pentagonalSeries (ZMod 8) ^ 4 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2) :=
    (isUnit_pent_pow (ZMod 8) 4).mul (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 3) 2)
  have hu2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2) :=
    isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 2) 2
  simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit red28 hu13,
    PowerSeries.map_ringInverse_of_isUnit red28 hu2,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  refine frac_eq_of_mul_eq
    ((isUnit_pent_pow (ZMod 2) 4).mul (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 3) 2))
    (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 2) 2) ?_
  have h1 : pentagonalSeries (ZMod 2) ^ 4 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 one_ne_zero 2
  have h3 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 2 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 3) 1
  rw [h1, h3]
  ring

/-- Base case $\alpha = 0$ modulo $8$: for all `n : ℕ`, `PD_2(8n + 7) ≡ 0 [MOD 8]`. -/
theorem kRegularDesignatedCount_two_eight_mul_add_seven_mod_eight (n : ℕ) :
    kRegularDesignatedCount 2 (8 * n + 7) ≡ 0 [MOD 8] := by
  have hdis : dissect 4 3 (kRegularDesignatedSeries (ZMod 8) 2) =
      expand 2 (NeZero.ne 2) (4 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) *
        Ring.inverse (pentagonalSeries (ZMod 8) ^ 2))) := by
    rw [dissect_four_three_kRegularDesignatedSeries_two_zmod8]
    simp only [map_mul, map_ofNat, map_pow,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) (isUnit_pent_pow (ZMod 8) 2),
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
  rw [show 8 * n + 7 = 4 * (2 * n + 1) + 3 by ring]
  exact coeff_dissect_kRegularDesignatedSeries_eq_zero_of_expand
    (NeZero.ne 2) (by decide) (by decide) hdis n

end BaseCaseAlphaZero

/-! ### Base Case $\alpha = 1$: $PD_2(16n + 14) \equiv 0 \pmod{8}$ -/

section BaseCaseAlphaOne

private lemma two_mul_inv_pent_pow_four_zmod8 :
    2 * Ring.inverse (pentagonalSeries (ZMod 8) ^ 4) =
      expand 2 (NeZero.ne 2)
        (2 * dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) ^ 4))) := by
  conv_lhs =>
    rw [PowerSeries.eq_expand_two_dissect_add (Ring.inverse (pentagonalSeries (ZMod 8) ^ 4))]
  rw [PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_four, map_nsmul, nsmul_eq_mul,
    Nat.cast_ofNat]
  have h8 : (8 : (ZMod 8)⟦X⟧) = 0 := by
    simpa using natCast_eq_zero_powerSeries (m := 8) (n := 8) (by decide)
  set t := expand 2 (NeZero.ne 2)
    (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4 *
      Ring.inverse (pentagonalSeries (ZMod 8) ^ 10))
  have hkill : (2 : (ZMod 8)⟦X⟧) * (X * (4 * t)) = 0 := by
    calc (2 : (ZMod 8)⟦X⟧) * (X * (4 * t))
        = (8 : (ZMod 8)⟦X⟧) * (X * t) := by ring
      _ = 0 := by rw [h8, zero_mul]
  rw [mul_add, hkill, add_zero, map_mul, map_ofNat]

/-- `(8, 6)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $8$:
`∑_{n ≥ 0} PD_2(8n + 6) X^n = 4 * (f_2^{11} f_6^2 * Ring.inverse (f_4^4))` in `(ZMod 8)⟦X⟧`. -/
theorem dissect_eight_six_kRegularDesignatedSeries_two_zmod8 :
    dissect 8 6 (kRegularDesignatedSeries (ZMod 8) 2) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 11 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4)) := by
  have hinv_split : Ring.inverse (pentagonalSeries (ZMod 8) ^ 6 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2) =
      Ring.inverse (pentagonalSeries (ZMod 8) ^ 4) *
        Ring.inverse (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) ^ 2 := by
    rw [show pentagonalSeries (ZMod 8) ^ 6 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2 =
        pentagonalSeries (ZMod 8) ^ 4 *
          (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) ^ 2 by ring,
      Ring.inverse_mul (Or.inl (isUnit_pent_pow (ZMod 8) 4)), mul_comm, Ring.inverse_pow]
  have h42_eq : dissect 4 2 (kRegularDesignatedSeries (ZMod 8) 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8) ^ 6 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2 *
          (2 * dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) ^ 4)))) *
        Ring.inverse (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) ^ 2 := by
    rw [dissect_four_two_kRegularDesignatedSeries_two (ZMod 8), hinv_split,
      show 2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 6 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
          (Ring.inverse (pentagonalSeries (ZMod 8) ^ 4) *
            Ring.inverse (pentagonalSeries (ZMod 8) *
              expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) ^ 2)) =
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 6 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
          (2 * Ring.inverse (pentagonalSeries (ZMod 8) ^ 4)) *
          Ring.inverse (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) ^ 2 by ring,
      two_mul_inv_pent_pow_four_zmod8]
    simp only [map_mul, map_pow,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
  rw [show dissect 8 6 (kRegularDesignatedSeries (ZMod 8) 2) =
      dissect (4 * 2) (4 * 1 + 2) (kRegularDesignatedSeries (ZMod 8) 2) from rfl,
    ← dissect_dissect, h42_eq, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_two_one_sq]
  have hfour : pentagonalSeries (ZMod 8) ^ 6 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2 *
      (2 * dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) ^ 4))) *
      (2 * (dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)))) *
        dissect 2 1 (Ring.inverse (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)))))) =
      4 * (pentagonalSeries (ZMod 8) ^ 6 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2 *
        dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) ^ 4)) *
        dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)))) *
        dissect 2 1 (Ring.inverse (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) := by ring
  rw [hfour]
  refine four_mul_eq_of_map_zmod2 ?_
  have hua4 : IsUnit (pentagonalSeries (ZMod 8) ^ 14 *
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4) :=
    (isUnit_pent_pow (ZMod 8) 14).mul (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 4) 4)
  have hu4 : IsUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4) :=
    isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 4) 4
  simp only [map_mul, map_pow, map_red28_dissect_two_zero_inv_pent_mul_three,
    map_red28_dissect_two_one_inv_pent_mul_three]
  rw [PowerSeries.dissect_two_zero_inv_pentagonalSeries_pow_four]
  simp only [map_mul, map_pow, PowerSeries.map_ringInverse_of_isUnit red28 hua4,
    PowerSeries.map_ringInverse_of_isUnit red28 hu4,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  have hug_a4 : IsUnit (pentagonalSeries (ZMod 2) ^ 14 *
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 4) :=
    (isUnit_pent_pow (ZMod 2) 14).mul (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 4) 4)
  have hug6 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2))) :=
    PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 6)
  have hug2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))) :=
    PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)
  rw [show pentagonalSeries (ZMod 2) ^ 6 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 2 *
      (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 14 *
        Ring.inverse (pentagonalSeries (ZMod 2) ^ 14 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 4)) =
      (pentagonalSeries (ZMod 2) ^ 6 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 14) *
        Ring.inverse (pentagonalSeries (ZMod 2) ^ 14 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 4) by ring,
    frac_mul_frac hug_a4 hug6, frac_mul_frac (hug_a4.mul hug6) hug2]
  refine frac_eq_of_mul_eq ((hug_a4.mul hug6).mul hug2)
    (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 4) 4) ?_
  have h1_6 : pentagonalSeries (ZMod 2) ^ 6 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 3 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 one_ne_zero 3
  have h1_14 : pentagonalSeries (ZMod 2) ^ 14 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 7 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 one_ne_zero 7
  have h3_2 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 2 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 3) 1
  rw [h1_6, h1_14, h3_2]
  ring

/-- Base case $\alpha = 1$ modulo $8$: for all `n : ℕ`, `PD_2(16n + 14) ≡ 0 [MOD 8]`. -/
theorem kRegularDesignatedCount_two_sixteen_mul_add_fourteen_mod_eight (n : ℕ) :
    kRegularDesignatedCount 2 (16 * n + 14) ≡ 0 [MOD 8] := by
  have hu2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4) :=
    isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 2) 4
  have hdis : dissect 8 6 (kRegularDesignatedSeries (ZMod 8) 2) =
      expand 2 (NeZero.ne 2) (4 * (pentagonalSeries (ZMod 8) ^ 11 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4))) := by
    rw [dissect_eight_six_kRegularDesignatedSeries_two_zmod8]
    simp only [map_mul, map_ofNat, map_pow,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hu2,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl]
  rw [show 16 * n + 14 = 8 * (2 * n + 1) + 6 by ring]
  exact coeff_dissect_kRegularDesignatedSeries_eq_zero_of_expand
    (NeZero.ne 2) (by decide) (by decide) hdis n

end BaseCaseAlphaOne

/-! ### Base Case $\alpha = 2$: $PD_2(32n + 28) \equiv 0 \pmod{8}$ -/

section BaseCaseAlphaTwo

/-- `(4, 0)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $8$:
`∑_{n ≥ 0} PD_2(4n) X^n = (f_4 / (f_1 f_3))^4 + X * (f_{12} / f_6)^4` in `(ZMod 8)⟦X⟧`. -/
theorem dissect_four_zero_kRegularDesignatedSeries_two_zmod8 :
    dissect 4 0 (kRegularDesignatedSeries (ZMod 8) 2) =
      (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) *
          Ring.inverse (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)))) ^ 4 +
        X * (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)))) ^ 4 := by
  rw [dissect_four_zero_kRegularDesignatedSeries_two (ZMod 8)]
  refine congrArg₂ (· + ·) ?_ (congrArg (X * ·) ?_)
  · have hu13 : IsUnit (pentagonalSeries (ZMod 8) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) :=
      (PowerSeries.isUnit_pentagonalSeries (ZMod 8)).mul
        (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 3))
    rw [frac_pow hu13 4, mul_pow]
    refine frac_eq_of_mul_eq
      (((isUnit_pent_pow (ZMod 8) 4).mul (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 3) 4)).mul
        (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 12) 4))
      ((isUnit_pent_pow (ZMod 8) 4).mul (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 3) 4)) ?_
    have hf6 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 8 =
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4 := by
      simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 6) 1
    rw [hf6]
    ring
  · have hu6 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8))) :=
      PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 6)
    rw [frac_pow hu6 4]
    refine frac_eq_of_mul_eq
      (((isUnit_pent_pow (ZMod 8) 8).mul (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 4) 4)).mul
        (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 6) 4))
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 6) 4) ?_
    have hf1 : pentagonalSeries (ZMod 8) ^ 8 =
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4 := by
      simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 one_ne_zero 1
    have hf2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 8 =
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4 := by
      simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 2) 1
    rw [hf1, ← hf2]
    ring

private lemma dissect_84_term1_zmod8 :
    4 * ((expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
          dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) ^ 3 *
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
          dissect 2 1 (Ring.inverse (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)))))) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 9 *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)))) := by
  refine four_mul_eq_of_map_zmod2 ?_
  have hu6 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8))) :=
    PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 6)
  simp only [map_mul, map_pow, map_red28_dissect_two_zero_inv_pent_mul_three,
    map_red28_dissect_two_one_inv_pent_mul_three,
    PowerSeries.map_ringInverse_of_isUnit red28 hu6,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  have hug6 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2))) :=
    PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 6)
  have hug2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))) :=
    PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)
  rw [← mul_assoc (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))), frac_pow hug6 3,
    ← mul_assoc (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))),
    frac_mul_frac (hug6.pow 3) hug2]
  refine frac_eq_of_mul_eq ((hug6.pow 3).mul hug2) hug6 ?_
  ring

private lemma dissect_84_term2_zmod8 :
    4 * (X * ((expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
          dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
          dissect 2 1 (Ring.inverse (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) ^ 3)) =
      4 * (X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 5)) := by
  refine four_mul_eq_of_map_zmod2 ?_
  simp only [map_mul, map_pow, PowerSeries.map_X,
    map_red28_dissect_two_zero_inv_pent_mul_three,
    map_red28_dissect_two_one_inv_pent_mul_three,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  refine congrArg (X * ·) ?_
  have hug6 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2))) :=
    PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 6)
  have hug2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))) :=
    PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)
  rw [← mul_assoc _ _ (Ring.inverse _), ← mul_assoc _ _ (Ring.inverse _),
    frac_pow hug2 3, frac_mul_frac hug6 (hug2.pow 3)]
  exact frac_eq_of_eq_mul (hug6.mul (hug2.pow 3)) (by ring)

private lemma inv_expand_three_pow_four_zmod8 :
    Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 4) =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 14 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 14 *
            expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 4) +
        4 * (X ^ 3 * (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2 *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 4 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 10))) := by
  have h := congrArg (expand 3 (NeZero.ne 3))
    (PowerSeries.inv_pentagonalSeries_pow_four_two_dissection (R := ZMod 8))
  rw [nsmul_eq_mul, Nat.cast_ofNat] at h
  have hd1 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 14 *
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) ^ 4) :=
    (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 2) 14).mul
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 8) 4)
  have hd2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 10) :=
    isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 2) 10
  simp only [PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_pent_pow (ZMod 8) 4),
    map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3) hd1,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3) hd2,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl] at h
  exact h

/-- `(8, 4)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $8$:
`∑_{n ≥ 0} PD_2(8n + 4) X^n = 4 * (f_2^9 / f_6) + 4 X f_2^3 f_6^5 +
  f_6^4 * (f_{12}^{14} / (f_6^{14} f_{24}^4) + 4 X^3 f_{12}^2 f_{24}^4 / f_6^{10})`
in `(ZMod 8)⟦X⟧`. -/
theorem dissect_eight_four_kRegularDesignatedSeries_two_zmod8 :
    dissect 8 4 (kRegularDesignatedSeries (ZMod 8) 2) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 9 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)))) +
        4 * (X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 5)) +
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4 *
          (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 14 *
              Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 14 *
                expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 4) +
            4 * (X ^ 3 * (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2 *
              expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 4 *
              Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 10)))) := by
  have h12_6 : X * (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) *
      Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)))) ^ 4 =
      expand 2 (NeZero.ne 2) 0 +
        X * expand 2 (NeZero.ne 2)
          ((expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) *
            Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)))) ^ 4) := by
    have hu3 : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) :=
      PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 3)
    simp only [map_zero, zero_add, map_pow, map_mul,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hu3,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
  have hf4 : expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) :=
    (expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl _).symm
  rw [show dissect 8 4 (kRegularDesignatedSeries (ZMod 8) 2) =
      dissect (4 * 2) (4 * 1 + 0) (kRegularDesignatedSeries (ZMod 8) 2) from rfl,
    ← dissect_dissect, dissect_four_zero_kRegularDesignatedSeries_two_zmod8,
    dissect_add, PowerSeries.dissect_two_one_of_eq h12_6, dissect_two_one_pow_four,
    hf4, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_84_term1_zmod8, dissect_84_term2_zmod8,
    frac_pow (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 3)) 4,
    inv_expand_three_pow_four_zmod8]

private lemma four_mul_pent_cubed_mul_three_pow_five_zmod8 :
    4 * (pentagonalSeries (ZMod 8) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 5) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2 *
            expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 2)) +
        4 * (X * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 3 *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 2 *
          Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2))) := by
  rw [← mul_add 4]
  refine four_mul_eq_of_map_zmod2 ?_
  have hd1 : IsUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2 *
      expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 2) :=
    (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 4) 2).mul
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 24) 2)
  have hd2 : IsUnit (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) ^ 2 *
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2) :=
    (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 8) 2).mul
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 12) 2)
  simp only [map_add, map_mul, map_pow, PowerSeries.map_X,
    PowerSeries.map_ringInverse_of_isUnit red28 hd1,
    PowerSeries.map_ringInverse_of_isUnit red28 hd2,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  have h1 : pentagonalSeries (ZMod 2) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 one_ne_zero 1
  have h3 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 4 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 3) 2
  rw [show pentagonalSeries (ZMod 2) ^ 3 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 5 =
      pentagonalSeries (ZMod 2) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 4 *
        (pentagonalSeries (ZMod 2) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2))) by ring,
    h1, h3, PowerSeries.pentagonalSeries_mul_expand_three_two_dissection,
    sub_eq_add_neg, neg_eq_self_zmod2, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [show expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2 *
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) *
            expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 2)) ^ 2)) =
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 4) *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) *
            expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 2)) ^ 2) by ring]
    exact frac_eq_of_mul_eq
      (((isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 4) 2).mul
        (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 6))).mul
        (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 24) 2))
      ((isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 4) 2).mul
        (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 24) 2))
      (by ring)
  · rw [show expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2 *
        (X * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 2)) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) *
            expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 2))) =
        X * ((expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 3 *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 2)) ^ 2) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) *
            expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 2)) by ring]
    refine congrArg (X * ·) ?_
    exact frac_eq_of_mul_eq
      (((PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)).mul
        (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 8) 2)).mul
        (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 12) 2))
      ((isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 8) 2).mul
        (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 12) 2))
      (by ring)

private lemma four_mul_tail_sixteen_twelve_zmod8 :
    4 * (X * (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 10))) =
      4 * (X * expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 7) := by
  refine four_mul_eq_of_map_zmod2 ?_
  have hu3 : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 10) :=
    isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 3) 10
  simp only [map_mul, map_pow, PowerSeries.map_X,
    PowerSeries.map_ringInverse_of_isUnit red28 hu3,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  refine congrArg (X * ·) ?_
  refine frac_eq_of_eq_mul (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 3) 10) ?_
  have h3_4 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 4 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 3) 2
  have h3_10 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 10 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 5 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 3) 5
  have h6_8 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 8 =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 4 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 6) 4
  rw [h3_4, h3_10, ← h6_8]
  ring

/-- `(16, 12)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $8$:
`∑_{n ≥ 0} PD_2(16n + 12) X^n = 4 * (f_2^2 f_6 f_8^2 f_{12}^4 / (f_4^2 f_{24}^2)) +
  4 X * (f_4^4 f_6^3 f_{24}^2 / (f_8^2 f_{12}^2)) + 4 X f_6^7` in `(ZMod 8)⟦X⟧`. -/
theorem dissect_sixteen_twelve_kRegularDesignatedSeries_two_zmod8 :
    dissect 16 12 (kRegularDesignatedSeries (ZMod 8) 2) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2 *
            expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 2)) +
        4 * (X * (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 3 *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 2 *
          Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2))) +
        4 * (X * expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 7) := by
  have hu3 : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) :=
    PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 3)
  have hu3_10 : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 10) :=
    isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 3) 10
  have hu312 : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 14 *
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4) :=
    (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 3) 14).mul
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 12) 4)
  have h84_decomp : dissect 8 4 (kRegularDesignatedSeries (ZMod 8) 2) =
      expand 2 (NeZero.ne 2)
          (4 * (pentagonalSeries (ZMod 8) ^ 9 *
              Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)))) +
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 4 *
              expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 14 *
              Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 14 *
                expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4)) +
        X * expand 2 (NeZero.ne 2)
          (4 * (pentagonalSeries (ZMod 8) ^ 3 *
              expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 5) +
            4 * (X * (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 4 *
              expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
              expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4 *
              Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 10)))) := by
    rw [dissect_eight_four_kRegularDesignatedSeries_two_zmod8]
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hu3,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hu312,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hu3_10,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl]
    ring
  rw [show dissect 16 12 (kRegularDesignatedSeries (ZMod 8) 2) =
      dissect (8 * 2) (8 * 1 + 4) (kRegularDesignatedSeries (ZMod 8) 2) from rfl,
    ← dissect_dissect, PowerSeries.dissect_two_one_of_eq h84_decomp,
    four_mul_pent_cubed_mul_three_pow_five_zmod8, four_mul_tail_sixteen_twelve_zmod8]

/-- `(32, 28)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $8$:
`∑_{n ≥ 0} PD_2(32n + 28) X^n = 0` in `(ZMod 8)⟦X⟧`. -/
theorem dissect_thirtyTwo_twentyEight_kRegularDesignatedSeries_two_zmod8 :
    dissect 32 28 (kRegularDesignatedSeries (ZMod 8) 2) = 0 := by
  have hd1 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2) :=
    (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 2) 2).mul
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 12) 2)
  have hd2 : IsUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2) :=
    (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 4) 2).mul
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 6) 2)
  have h16_12_decomp : dissect 16 12 (kRegularDesignatedSeries (ZMod 8) 2) =
      expand 2 (NeZero.ne 2)
          (4 * (pentagonalSeries (ZMod 8) ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4 *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
              expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2))) +
        X * expand 2 (NeZero.ne 2)
          (4 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4 *
              expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 3 *
              expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2 *
              Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2 *
                expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2) +
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 7)) := by
    rw [dissect_sixteen_twelve_kRegularDesignatedSeries_two_zmod8]
    simp only [map_add, map_mul, map_pow, map_ofNat,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hd1,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hd2,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl]
    ring
  rw [show dissect 32 28 (kRegularDesignatedSeries (ZMod 8) 2) =
      dissect (16 * 2) (16 * 1 + 12) (kRegularDesignatedSeries (ZMod 8) 2) from rfl,
    ← dissect_dissect, PowerSeries.dissect_two_one_of_eq h16_12_decomp,
    show (0 : (ZMod 8)⟦X⟧) = 4 * 0 by rw [mul_zero]]
  refine four_mul_eq_of_map_zmod2 ?_
  simp only [map_add, map_mul, map_pow, map_zero,
    PowerSeries.map_ringInverse_of_isUnit red28 hd2,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  have hcancel : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 4 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 3 *
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 2 *
      Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2) =
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 7 := by
    refine frac_eq_of_eq_mul
      ((isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 4) 2).mul
        (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 6) 2)) ?_
    have h2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 4 =
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 2 := by
      simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 2) 2
    have h3_4 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 4 =
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2 := by
      simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 3) 2
    have h3_8 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 8 =
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 2 := by
      calc expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 8
          = (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 4) ^ 2 := by ring
        _ = expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 4 := by rw [h3_4]; ring
        _ = expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 2 := by
              simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 6) 2
    rw [h2, ← h3_4, ← h3_8]
    ring
  rw [hcancel, add_self_zmod2]

/-- Base case $\alpha = 2$ modulo $8$: for all `n : ℕ`, `PD_2(32n + 28) ≡ 0 [MOD 8]`. -/
theorem kRegularDesignatedCount_two_thirtyTwo_mul_add_twentyEight_mod_eight (n : ℕ) :
    kRegularDesignatedCount 2 (32 * n + 28) ≡ 0 [MOD 8] :=
  kRegularDesignatedCount_modEq_zero_of_dissect_eq_zero
    dissect_thirtyTwo_twentyEight_kRegularDesignatedSeries_two_zmod8 n

end BaseCaseAlphaTwo

/-! ### Base Case $\alpha = 3$: $PD_2(64n + 56) \equiv 0 \pmod{8}$ -/

section BaseCaseAlphaThree

private lemma dissect_80_term1_zmod8 :
    (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) ^ 4 =
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) ^ 4 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4) := by
  rw [PowerSeries.dissect_two_zero_inv_pentagonalSeries_mul_expand_three,
    ← mul_assoc _ _ (Ring.inverse _), frac_pow (isUnit_denom_inv13_even (ZMod 8)) 4]
  refine frac_eq_of_mul_eq ((isUnit_denom_inv13_even (ZMod 8)).pow 4)
    ((isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 2) 4).mul
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 6) 4)) ?_
  have hf1 : pentagonalSeries (ZMod 8) ^ 8 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 one_ne_zero 1
  have hf3 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 16 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 8 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 3) 2
  have hf4 : expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 8 =
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) ^ 4 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 4) 1
  have hf6 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 16 =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 8 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 6) 2
  rw [show (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 5)) ^ 4 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4 *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 8 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 20 by ring,
    show (pentagonalSeries (ZMod 8) ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 4 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2) ^ 4 =
      pentagonalSeries (ZMod 8) ^ 8 *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 16 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 8 by ring,
    hf1, hf3, hf4, ← hf6]
  ring

private lemma dissect_80_term2_zmod8 :
    6 * (X * ((expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
          dissect 2 0 (Ring.inverse (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) ^ 2 *
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
          dissect 2 1 (Ring.inverse (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) ^ 2)) =
      6 * (X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 6 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2)) := by
  refine six_mul_eq_of_map_zmod4 ?_
  rw [PowerSeries.dissect_two_zero_inv_pentagonalSeries_mul_expand_three,
    PowerSeries.dissect_two_one_inv_pentagonalSeries_mul_expand_three]
  simp only [map_mul, map_pow, PowerSeries.map_X,
    PowerSeries.map_ringInverse_of_isUnit red48 (isUnit_denom_inv13_even (ZMod 8)),
    PowerSeries.map_ringInverse_of_isUnit red48 (isUnit_denom_inv13_odd (ZMod 8)),
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  refine congrArg (X * ·) ?_
  have hdg0 := isUnit_denom_inv13_even (ZMod 4)
  have hdg1 := isUnit_denom_inv13_odd (ZMod 4)
  rw [← mul_assoc _ _ (Ring.inverse _), ← mul_assoc _ _ (Ring.inverse _),
    frac_pow hdg0 2, frac_pow hdg1 2, frac_mul_frac (hdg0.pow 2) (hdg1.pow 2)]
  refine frac_eq_of_eq_mul ((hdg0.pow 2).mul (hdg1.pow 2)) ?_
  have hg1 : pentagonalSeries (ZMod 4) ^ 12 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 6 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_four_zmod4 one_ne_zero 3
  have hg3 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 12 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 6 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 3) 3
  rw [show (pentagonalSeries (ZMod 4) ^ 2 *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 2) ^ 2 *
        (pentagonalSeries (ZMod 4) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4))) ^ 2 =
      pentagonalSeries (ZMod 4) ^ 12 *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 12 *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4)) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4)) ^ 4 by ring,
    hg1, hg3]
  ring

private lemma dissect_80_term3_zmod8 :
    (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        dissect 2 1 (Ring.inverse (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) ^ 4 =
      expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 4 *
        Ring.inverse (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4) := by
  rw [PowerSeries.dissect_two_one_inv_pentagonalSeries_mul_expand_three,
    ← mul_assoc _ _ (Ring.inverse _), frac_pow (isUnit_denom_inv13_odd (ZMod 8)) 4]
  refine frac_eq_of_mul_eq ((isUnit_denom_inv13_odd (ZMod 8)).pow 4)
    (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 12) 4) ?_
  have hf1 : pentagonalSeries (ZMod 8) ^ 16 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 8 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 one_ne_zero 2
  have hf2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 16 =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 8 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 2) 2
  have hf3 : expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 8 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 3) 1
  have hf6 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 8 =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 6) 1
  have hf12 : expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 8 =
      expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 4 := by
    simpa using PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 12) 1
  rw [show (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 5 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2)) ^ 4 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 16 *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 8 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 8 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4 by ring,
    show (pentagonalSeries (ZMod 8) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8))) ^ 4 =
      pentagonalSeries (ZMod 8) ^ 16 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 8 *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 8 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4 by ring,
    hf1, hf2, hf3, hf12, ← hf6]
  ring

/-- `(8, 0)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $8$:
`∑_{n ≥ 0} PD_2(8n) X^n = f_8^4 / (f_2^4 f_6^4) + 6 X f_2^6 f_6^2 + X^2 f_{24}^4 / f_{12}^4`
in `(ZMod 8)⟦X⟧`. -/
theorem dissect_eight_zero_kRegularDesignatedSeries_two_zmod8 :
    dissect 8 0 (kRegularDesignatedSeries (ZMod 8) 2) =
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) ^ 4 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4) +
        6 * (X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 6 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2)) +
        X ^ 2 * (expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8)) ^ 4 *
          Ring.inverse (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4)) := by
  have h12_6 : X * (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) *
      Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)))) ^ 4 =
      expand 2 (NeZero.ne 2) 0 +
        X * expand 2 (NeZero.ne 2)
          ((expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) *
            Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)))) ^ 4) := by
    have hu3 : IsUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) :=
      PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 3)
    simp only [map_zero, zero_add, map_pow, map_mul,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hu3,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
  have hf4 : expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) :=
    (expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl _).symm
  rw [show dissect 8 0 (kRegularDesignatedSeries (ZMod 8) 2) =
      dissect (4 * 2) (4 * 0 + 0) (kRegularDesignatedSeries (ZMod 8) 2) from rfl,
    ← dissect_dissect, dissect_four_zero_kRegularDesignatedSeries_two_zmod8,
    dissect_add, PowerSeries.dissect_two_zero_of_eq h12_6, add_zero, dissect_two_zero_pow_four,
    hf4, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_80_term1_zmod8, dissect_80_term2_zmod8, dissect_80_term3_zmod8]

private lemma dissect_eight_zero_eq_expand_two_zmod8 :
    dissect 8 0 (kRegularDesignatedSeries (ZMod 8) 2) =
      expand 2 (NeZero.ne 2)
          (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 4 *
              Ring.inverse (pentagonalSeries (ZMod 8) ^ 4 *
                expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 4) +
            X * (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 4 *
              Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4))) +
        X * expand 2 (NeZero.ne 2)
          (6 * (pentagonalSeries (ZMod 8) ^ 6 *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2)) := by
  have hd13 : IsUnit (pentagonalSeries (ZMod 8) ^ 4 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 4) :=
    (isUnit_pent_pow (ZMod 8) 4).mul (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 3) 4)
  have hd6 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 4) :=
    isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 6) 4
  rw [dissect_eight_zero_kRegularDesignatedSeries_two_zmod8]
  simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hd13,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hd6,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl]
  ring

/-- `(16, 8)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $8$:
`∑_{n ≥ 0} PD_2(16n + 8) X^n = 6 * (f_1^6 f_3^2)` in `(ZMod 8)⟦X⟧`. -/
theorem dissect_sixteen_eight_kRegularDesignatedSeries_two_zmod8 :
    dissect 16 8 (kRegularDesignatedSeries (ZMod 8) 2) =
      6 * (pentagonalSeries (ZMod 8) ^ 6 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2) := by
  rw [show dissect 16 8 (kRegularDesignatedSeries (ZMod 8) 2) =
      dissect (8 * 2) (8 * 1 + 0) (kRegularDesignatedSeries (ZMod 8) 2) from rfl,
    ← dissect_dissect]
  exact PowerSeries.dissect_two_one_of_eq dissect_eight_zero_eq_expand_two_zmod8

private lemma six_mul_pent_sq_sq_zmod8 :
    6 * (pentagonalSeries (ZMod 8) ^ 2) ^ 2 =
      expand 2 (NeZero.ne 2) (6 * dissect 2 0 (pentagonalSeries (ZMod 8) ^ 2) ^ 2) := by
  conv_lhs => rw [PowerSeries.eq_expand_two_dissect_add (pentagonalSeries (ZMod 8) ^ 2)]
  rw [PowerSeries.dissect_two_one_pentagonalSeries_sq, map_neg, map_nsmul, nsmul_eq_mul,
    Nat.cast_ofNat]
  have h24 : (24 : (ZMod 8)⟦X⟧) = 0 := by
    simpa using natCast_eq_zero_powerSeries (m := 8) (n := 24) (by decide)
  set A := expand 2 (NeZero.ne 2) (dissect 2 0 (pentagonalSeries (ZMod 8) ^ 2))
  set B := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8) *
    expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) ^ 2 *
    Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8))))
  calc 6 * (A + X * -(2 * B)) ^ 2
      = 6 * A ^ 2 - 24 * (X * A * B) + 24 * (X ^ 2 * B ^ 2) := by ring
    _ = 6 * A ^ 2 := by rw [h24]; ring
    _ = _ := by rw [map_mul, map_ofNat, map_pow]

/-- `(32, 24)`-dissection of `∑_{n ≥ 0} PD_2(n) X^n` modulo $8$:
`∑_{n ≥ 0} PD_2(32n + 24) X^n = 4 * (f_6^2 f_8 * Ring.inverse f_2)` in `(ZMod 8)⟦X⟧`. -/
theorem dissect_thirtyTwo_twentyFour_kRegularDesignatedSeries_two_zmod8 :
    dissect 32 24 (kRegularDesignatedSeries (ZMod 8) 2) =
      4 * (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)))) := by
  have h168 : dissect 16 8 (kRegularDesignatedSeries (ZMod 8) 2) =
      6 * (pentagonalSeries (ZMod 8) ^ 2) ^ 2 *
        (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) ^ 2 := by
    rw [dissect_sixteen_eight_kRegularDesignatedSeries_two_zmod8]
    ring
  rw [show dissect 32 24 (kRegularDesignatedSeries (ZMod 8) 2) =
      dissect (16 * 2) (16 * 1 + 8) (kRegularDesignatedSeries (ZMod 8) 2) from rfl,
    ← dissect_dissect, h168, six_mul_pent_sq_sq_zmod8,
    PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), dissect_two_one_sq]
  have h12 : (12 : (ZMod 8)⟦X⟧) = 4 := by
    simpa using natCast_eq_natCast_powerSeries (m := 8) (a := 12) (b := 4) (by decide)
  have hfour : 6 * dissect 2 0 (pentagonalSeries (ZMod 8) ^ 2) ^ 2 *
      (2 * (dissect 2 0 (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) *
        dissect 2 1 (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))))) =
      4 * (dissect 2 0 (pentagonalSeries (ZMod 8) ^ 2) ^ 2 *
        dissect 2 0 (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) *
        dissect 2 1 (pentagonalSeries (ZMod 8) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)))) := by
    calc _ = 12 * (dissect 2 0 (pentagonalSeries (ZMod 8) ^ 2) ^ 2 *
          dissect 2 0 (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) *
          dissect 2 1 (pentagonalSeries (ZMod 8) *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)))) := by ring
      _ = _ := by rw [h12]
  rw [hfour]
  refine four_mul_eq_of_map_zmod2 ?_
  rw [PowerSeries.dissect_two_zero_pentagonalSeries_sq,
    PowerSeries.dissect_two_zero_pentagonalSeries_mul_expand_three,
    PowerSeries.dissect_two_one_pentagonalSeries_mul_expand_three]
  have hde0 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8)) ^ 2) :=
    (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 2) 2).mul
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 8) 2)
  have hdc0 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 2 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) *
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2) :=
    ((isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 2) 2).mul
      (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 3))).mul
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 12) 2)
  have hdc1 : IsUnit (pentagonalSeries (ZMod 8) *
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 8)).mul
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 4) 2)).mul
      (isUnit_expand_pent_pow (ZMod 8) (NeZero.ne 6) 2)
  have hdf2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) :=
    PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 2)
  simp only [map_neg, map_mul, map_pow,
    PowerSeries.map_ringInverse_of_isUnit red28 hde0,
    PowerSeries.map_ringInverse_of_isUnit red28 hdc0,
    PowerSeries.map_ringInverse_of_isUnit red28 hdc1,
    PowerSeries.map_ringInverse_of_isUnit red28 hdf2,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [neg_eq_self_zmod2]
  have hdg_e0 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2 *
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2)) ^ 2) :=
    (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 2) 2).mul
      (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 8) 2)
  have hdg_c0 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) *
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 2) :=
    ((isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 2) 2).mul
      (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 3))).mul
      (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 12) 2)
  have hdg_c1 : IsUnit (pentagonalSeries (ZMod 2) *
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).mul
      (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 4) 2)).mul
      (isUnit_expand_pent_pow (ZMod 2) (NeZero.ne 6) 2)
  rw [frac_pow hdg_e0 2, frac_mul_frac (hdg_e0.pow 2) hdg_c0,
    frac_mul_frac ((hdg_e0.pow 2).mul hdg_c0) hdg_c1]
  refine frac_eq_of_mul_eq (((hdg_e0.pow 2).mul hdg_c0).mul hdg_c1)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)) ?_
  have hg1 : pentagonalSeries (ZMod 2) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 one_ne_zero 1
  have hg4 : expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 10 =
      expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2)) ^ 5 := by
    simpa using PowerSeries.expand_pentagonalSeries_sq_zmod2 (NeZero.ne 4) 5
  calc (pentagonalSeries (ZMod 2) *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 5) ^ 2 *
          (pentagonalSeries (ZMod 2) *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 4) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 2) *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))
      = pentagonalSeries (ZMod 2) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 10 *
          pentagonalSeries (ZMod 2) *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 5 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) ^ 2 := by ring
    _ = _ := by rw [hg1, hg4]; ring

/-- Base case $\alpha = 3$ modulo $8$: for all `n : ℕ`, `PD_2(64n + 56) ≡ 0 [MOD 8]`. -/
theorem kRegularDesignatedCount_two_sixtyFour_mul_add_fiftySix_mod_eight (n : ℕ) :
    kRegularDesignatedCount 2 (64 * n + 56) ≡ 0 [MOD 8] := by
  have hdis : dissect 32 24 (kRegularDesignatedSeries (ZMod 8) 2) =
      expand 2 (NeZero.ne 2) (4 * (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) *
        Ring.inverse (pentagonalSeries (ZMod 8)))) := by
    rw [dissect_thirtyTwo_twentyFour_kRegularDesignatedSeries_two_zmod8]
    simp only [map_mul, map_ofNat, map_pow,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2)
        (PowerSeries.isUnit_pentagonalSeries (ZMod 8)),
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl]
  rw [show 64 * n + 56 = 32 * (2 * n + 1) + 24 by ring]
  exact coeff_dissect_kRegularDesignatedSeries_eq_zero_of_expand
    (NeZero.ne 2) (by decide) (by decide) hdis n

end BaseCaseAlphaThree

/-! ### Internal Congruence and Main Infinite Family Modulo $8$ -/

section InternalCongruenceAndInfiniteFamilyMod8

/-- Generating-series internal congruence modulo $8$:
`dissect 16 0 (kRegularDesignatedSeries (ZMod 8) 2) =
  dissect 4 0 (kRegularDesignatedSeries (ZMod 8) 2)`. -/
theorem dissect_sixteen_zero_eq_four_zero_kRegularDesignatedSeries_two_zmod8 :
    dissect 16 0 (kRegularDesignatedSeries (ZMod 8) 2) =
      dissect 4 0 (kRegularDesignatedSeries (ZMod 8) 2) := by
  have hu13 : IsUnit (pentagonalSeries (ZMod 8) *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))) :=
    (PowerSeries.isUnit_pentagonalSeries (ZMod 8)).mul
      (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 3))
  have hu6 : IsUnit (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8))) :=
    PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 6)
  rw [show dissect 16 0 (kRegularDesignatedSeries (ZMod 8) 2) =
      dissect (8 * 2) (8 * 0 + 0) (kRegularDesignatedSeries (ZMod 8) 2) from rfl,
    ← dissect_dissect,
    PowerSeries.dissect_two_zero_of_eq dissect_eight_zero_eq_expand_two_zmod8,
    dissect_four_zero_kRegularDesignatedSeries_two_zmod8,
    frac_pow hu13 4, mul_pow, frac_pow hu6 4]

/-- Internal congruence modulo $8$: for all `n : ℕ`,
`PD_2(16 * n) ≡ PD_2(4 * n) [MOD 8]`. -/
theorem kRegularDesignatedCount_two_sixteen_mul_modEq_four_mul (n : ℕ) :
    kRegularDesignatedCount 2 (16 * n) ≡ kRegularDesignatedCount 2 (4 * n) [MOD 8] := by
  simpa only [add_zero] using
    kRegularDesignatedCount_modEq_of_dissect_eq
      dissect_sixteen_zero_eq_four_zero_kRegularDesignatedSeries_two_zmod8 n

/-- Main infinite family of congruences modulo $8$: for all `α n : ℕ`,
`PD_2(2 ^ α * (8 * n + 7)) ≡ 0 [MOD 8]`. -/
theorem kRegularDesignatedCount_two_two_pow_mul_eight_mul_add_seven_mod_eight (α n : ℕ) :
    kRegularDesignatedCount 2 (2 ^ α * (8 * n + 7)) ≡ 0 [MOD 8] := by
  induction α using Nat.strong_induction_on with
  | ind α ih =>
    rcases α with _ | _ | _ | _ | α
    · rw [show 2 ^ 0 * (8 * n + 7) = 8 * n + 7 by ring]
      exact kRegularDesignatedCount_two_eight_mul_add_seven_mod_eight n
    · rw [show 2 ^ 1 * (8 * n + 7) = 16 * n + 14 by ring]
      exact kRegularDesignatedCount_two_sixteen_mul_add_fourteen_mod_eight n
    · rw [show 2 ^ 2 * (8 * n + 7) = 32 * n + 28 by ring]
      exact kRegularDesignatedCount_two_thirtyTwo_mul_add_twentyEight_mod_eight n
    · rw [show 2 ^ 3 * (8 * n + 7) = 64 * n + 56 by ring]
      exact kRegularDesignatedCount_two_sixtyFour_mul_add_fiftySix_mod_eight n
    · rw [show 2 ^ (α + 4) * (8 * n + 7) = 16 * (2 ^ α * (8 * n + 7)) by ring]
      refine (kRegularDesignatedCount_two_sixteen_mul_modEq_four_mul _).trans ?_
      rw [show 4 * (2 ^ α * (8 * n + 7)) = 2 ^ (α + 2) * (8 * n + 7) by ring]
      exact ih (α + 2) (by omega)

end InternalCongruenceAndInfiniteFamilyMod8

/-! ### Concrete Sanity and Non-Vacuity Checks -/

section ConcreteChecks

/-- Concrete base-case check at `n = 0`: `PD_2(7) ≡ 0 [MOD 8]`. -/
theorem kRegularDesignatedCount_two_seven_mod_eight :
    kRegularDesignatedCount 2 7 ≡ 0 [MOD 8] :=
  kRegularDesignatedCount_two_eight_mul_add_seven_mod_eight 0

/-- Concrete base-case check for odd designated partitions: `PDO(7) ≡ 0 [MOD 8]`. -/
theorem oddDesignatedCount_seven_mod_eight : oddDesignatedCount 7 ≡ 0 [MOD 8] := by
  rw [oddDesignatedCount_eq_kRegularDesignatedCount_two]
  exact kRegularDesignatedCount_two_seven_mod_eight

/-- Non-vacuity check: not every `PD_2(n)` vanishes modulo `8` (`PD_2(4) = 5 ≢ 0 [MOD 8]`). -/
theorem kRegularDesignatedCount_two_four_not_mod_eight :
    ¬ (kRegularDesignatedCount 2 4 ≡ 0 [MOD 8]) := by
  rw [kRegularDesignatedCount_two_four]
  decide

/-- Concrete internal-congruence witness: `PD_2(16) ≡ 5 [MOD 8]` (via `PD_2(16) ≡ PD_2(4) = 5`). -/
theorem kRegularDesignatedCount_two_sixteen_mod_eight :
    kRegularDesignatedCount 2 16 ≡ 5 [MOD 8] := by
  have h := kRegularDesignatedCount_two_sixteen_mul_modEq_four_mul 1
  rw [mul_one, mul_one, kRegularDesignatedCount_two_four] at h
  exact h

end ConcreteChecks

end Papers.arxiv_2306_15130
