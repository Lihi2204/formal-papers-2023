module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yudhisthira Jamudulia, "Congruence
   properties on the parity of the numbers of $(a,b,m)$-copartitions of $n$", arXiv:2303.13376,
   https://arxiv.org/abs/2303.13376. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2303_13376.Dissection

import Mathlib.FieldTheory.Finite.Basic

/-!
# $p$-Dissection Extractions and Quadratic-Form Obstructions

This module proves the $p$- and $p^2$-dissection extraction identities for $f(-q)^5 \pmod{2}$
(when $p \ge 5$ is prime with $p \equiv 3 \pmod{4}$) and for $f(-q) f(-q^3) \pmod{2}$
(when $p \ge 5$ is prime with $p \equiv 2 \pmod{3}$), together with Legendre non-residue and
inert-prime quadratic-form vanishing criteria used in Section 1 and Section 3 of
`arXiv:2303.13376v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13376.dissect_p_pentagonalSeries_pow_five`,
  `Papers.arxiv_2303_13376.dissect_p_sq_pentagonalSeries_pow_five`:
  $(p, 5(p^2-1)/24)$- and $(p^2, 5(p^2-1)/24)$-dissections of $f(-q)^5$ in
  $(\mathbb{Z}/2\mathbb{Z})\llbracket X \rrbracket$ for prime $p \ge 5$ with $p \equiv 3 \pmod{4}$.
* `Papers.arxiv_2303_13376.dissect_p_f1_mul_f3`,
  `Papers.arxiv_2303_13376.dissect_p_sq_f1_mul_f3`:
  $(p, 4(p^2-1)/24)$- and $(p^2, 4(p^2-1)/24)$-dissections of $f(-q) f(-q^3)$ in
  $(\mathbb{Z}/2\mathbb{Z})\llbracket X \rrbracket$ for prime $p \ge 5$ with $p \equiv 2 \pmod{3}$.
* `Papers.arxiv_2303_13376.coeff_pentagonalSeries_eq_zero_of_jacobiSym_eq_neg_one`:
  vanishing of $[X^{pn+j}] f(-X)$ when $\left(\frac{24j+1}{p}\right) = -1$.
* `Papers.arxiv_2303_13376.coeff_pentagonalSeries_pow_five_eq_zero_of_inert_prime`,
  `Papers.arxiv_2303_13376.coeff_f1_mul_f3_eq_zero_of_inert_prime`:
  inert-prime valuation obstructions showing $[X^m] f(-X)^5 = 0$ in `ZMod 2` whenever a prime
  $\ell \equiv 3 \pmod{4}$ divides $24m + 5$ without $\ell^2 \mid 24m + 5$, and
  $[X^m] (f(-X) f(-X^3)) = 0$ in `ZMod 2` whenever an odd prime $\ell \equiv 2 \pmod{3}$ divides
  $24m + 4$ without $\ell^2 \mid 24m + 4$.

## Source correspondence

Source file: `main.tex` (`arXiv:2303.13376v1`):

* `\label{c4}`, `\label{c9}` (lines `213-228`):
  `dissect_p_pentagonalSeries_pow_five`, `dissect_p_sq_pentagonalSeries_pow_five`.
* `\label{c18}`, `\label{c20}` (lines `282-297`, modulo $2$ repair):
  `dissect_p_f1_mul_f3`, `dissect_p_sq_f1_mul_f3`.
* `\label{c26}`, `\label{c24x}` (lines `119-167`, `240-250`,
  `310-320`): `coeff_pentagonalSeries_eq_zero_of_jacobiSym_eq_neg_one`,
  `coeff_pentagonalSeries_pow_five_eq_zero_of_inert_prime`,
  `coeff_f1_mul_f3_eq_zero_of_inert_prime`.

## Formalization Notes

In Section 3, the unique-pivot extraction steps require
$\left(\frac{-1}{p}\right) = -1$ (i.e. $p \equiv 3 \pmod{4}$) for $f(-q)^5 \pmod{2}$ and
$\left(\frac{-3}{p}\right) = -1$ (i.e. $p \equiv 2 \pmod{3}$) for $f(-q) f(-q^3) \pmod{2}$; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2303_13376

open PowerSeries

section DissectionSteps

private noncomputable def cuiGuBranch (R : Type*) [CommRing R] (p : ℕ) (hp : p.Prime)
    (k : ℤ) : R⟦X⟧ :=
  if k = cuiGuPivot p then
    fSeries R p hp.ne_zero
  else
    ramanujanTheta
      (-(X ^ (((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat / p)))
      (-(X ^ (((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat / p)))

private lemma cui_gu_dissection_sum (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) :
    PowerSeries.pentagonalSeries R =
      ∑ k ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ),
        PowerSeries.C (Int.negOnePow k : R) * X ^ pentagonal (-k) *
          PowerSeries.expand p hp.ne_zero (cuiGuBranch R p hp k) := by
  classical
  let I : Finset ℤ := Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ)
  rw [cui_gu_dissection R hp hp5, ← Finset.sum_erase_add I _ (cuiGuPivot_mem_Icc hp hp5)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hne, hkI⟩ := Finset.mem_erase.mp hk
    obtain ⟨⟨qu, hqu⟩, hu_pos, ⟨qv, hqv⟩, hv_pos⟩ := cuiGu_exponents_dvd_and_pos hp hp5 hkI
    have hqu' : ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat / p = qu := by
      rw [hqu, Nat.mul_div_cancel_left _ hp.pos]
    have hqv' : ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat / p = qv := by
      rw [hqv, Nat.mul_div_cancel_left _ hp.pos]
    have hqu_pos : 0 < qu := by
      rcases Nat.eq_zero_or_pos qu with h0 | hpos
      · rw [h0, mul_zero] at hqu; omega
      · exact hpos
    have hqv_pos : 0 < qv := by
      rcases Nat.eq_zero_or_pos qv with h0 | hpos
      · rw [h0, mul_zero] at hqv; omega
      · exact hpos
    have ha0 : PowerSeries.constantCoeff (-(X ^ qu : R⟦X⟧)) = 0 := by
      rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt hqu_pos), neg_zero]
    have hb0 : PowerSeries.constantCoeff (-(X ^ qv : R⟦X⟧)) = 0 := by
      rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt hqv_pos), neg_zero]
    have hth : PowerSeries.expand p hp.ne_zero (cuiGuBranch R p hp k) =
        ramanujanTheta (-(X ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat))
          (-(X ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)) := by
      simp only [cuiGuBranch, hne, ↓reduceIte, hqu', hqv']
      rw [expand_ramanujanTheta p hp.ne_zero ha0 hb0]
      simp [← pow_mul, hqu, hqv]
    have hC : PowerSeries.C (Int.negOnePow k : R) = (Int.negOnePow k : R⟦X⟧) := by
      rw [Int.coe_negOnePow, Int.coe_negOnePow, map_pow, map_neg, map_one]
    rw [hth, hC]
  · simp only [cuiGuBranch, ↓reduceIte]
    have hexp : PowerSeries.expand p hp.ne_zero (fSeries R p hp.ne_zero) =
        fSeries R (p ^ 2) (by positivity) := by
      rw [expand_fSeries, fSeries_congr_nat R (sq p).symm (mul_ne_zero hp.ne_zero hp.ne_zero)
        (by positivity)]
    have hC : PowerSeries.C (Int.negOnePow (cuiGuPivot p) : R) =
        (Int.negOnePow (cuiGuPivot p) : R⟦X⟧) := by
      rw [Int.coe_negOnePow, Int.coe_negOnePow, map_pow, map_neg, map_one]
    rw [hexp, hC, pentagonal_neg_cuiGuPivot hp hp5]

private lemma dissect_C_mul_X_pow_mul_expand {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0)
    (r s : ℕ) (hns : ¬ ((s : ℤ) ≡ (r : ℤ) [ZMOD p])) (c : R) (g : R⟦X⟧) :
    PowerSeries.dissect p r (PowerSeries.C c * X ^ s * PowerSeries.expand p hp g) = 0 := by
  ext n
  rw [PowerSeries.coeff_dissect, map_zero, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · have hndvd : ¬ p ∣ (p * n + r - s) := by
      intro hdvd
      apply hns
      rw [Int.modEq_iff_dvd]
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(q : ℤ) - (n : ℤ), ?_⟩
      have hq' : (p : ℤ) * n + r - s = (p : ℤ) * q := by
        have h1 : ((p * n + r - s : ℕ) : ℤ) = ((p * q : ℕ) : ℤ) := congrArg Nat.cast hq
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h1
        exact h1
      have hmul : (p : ℤ) * ((q : ℤ) - (n : ℤ)) = (p : ℤ) * q - (p : ℤ) * n := mul_sub _ _ _
      linarith
    rw [PowerSeries.coeff_expand_of_not_dvd p hp g hndvd, mul_zero]
  · rw [mul_zero]

/-- Composition rule `dissect (p ^ 2) r f = dissect p 0 (dissect p r f)`. -/
lemma dissect_p_sq_eq_dissect_p_zero {R : Type*} [Semiring R] (p r : ℕ) (f : R⟦X⟧) :
    PowerSeries.dissect (p ^ 2) r f = PowerSeries.dissect p 0 (PowerSeries.dissect p r f) := by
  ext n
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, add_zero,
    sq, mul_assoc]

private lemma jacobiSym_neg_three_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) : jacobiSym (-3) p = -1 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hsq : ((-1 : ℤ) ^ (p / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  rw [jacobiSym.neg 3 hp_odd, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
    jacobiSym.quadratic_reciprocity (by decide : Odd 3) hp_odd,
    show 3 / 2 = 1 from rfl, one_mul, ← mul_assoc,
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hp_odd), ← sq, hsq, one_mul,
    jacobiSym.mod_left p 3, ← Int.natCast_mod, hp3, show ((2 : ℕ) : ℤ) = 2 from rfl,
    jacobiSym.at_two (by decide : Odd 3)]
  decide

private lemma four_mul_pentagonal_add_pentagonal_not_modEq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp4 : p % 4 = 3) {k₁ k₂ : ℤ}
    (hk₁ : k₁ ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ))
    (hk₂ : k₂ ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ))
    (hne : (k₁, k₂) ≠ (cuiGuPivot p, cuiGuPivot p)) :
    ¬ (((4 * pentagonal (-k₁) + pentagonal (-k₂) : ℕ) : ℤ) ≡
      ((5 * ((p ^ 2 - 1) / 24) : ℕ) : ℤ) [ZMOD p]) := by
  intro hmod
  rw [← pentagonal_neg_cuiGuPivot hp hp5] at hmod
  have h24 : (p : ℤ) ∣
      24 * (((5 * pentagonal (-cuiGuPivot p) : ℕ) : ℤ) -
        ((4 * pentagonal (-k₁) + pentagonal (-k₂) : ℕ) : ℤ)) :=
    dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hmod) 24
  push_cast at h24
  rw [show 24 * (5 * (pentagonal (-cuiGuPivot p) : ℤ) -
        (4 * (pentagonal (-k₁) : ℤ) + (pentagonal (-k₂) : ℤ))) =
      5 * (24 * (pentagonal (-cuiGuPivot p) : ℤ)) - 4 * (24 * (pentagonal (-k₁) : ℤ)) -
        24 * (pentagonal (-k₂) : ℤ) by ring,
    twentyFour_mul_pentagonal_neg_eq, twentyFour_mul_pentagonal_neg_eq,
    twentyFour_mul_pentagonal_neg_eq, six_mul_cuiGuPivot_add_one_sq hp hp5] at h24
  have hsum : (p : ℤ) ∣ (6 * k₂ + 1) ^ 2 - (-1) * (2 * (6 * k₁ + 1)) ^ 2 := by
    have h := dvd_sub (dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) two_ne_zero) 5) h24
    convert h using 1
    ring
  have hFact : Fact p.Prime := ⟨hp⟩
  have hj : jacobiSym (-1) p = -1 := by
    rw [jacobiSym.at_neg_one (hp.odd_of_ne_two (by omega)), ZMod.χ₄_nat_three_mod_four hp4]
  obtain ⟨hd2, hd1_mul⟩ := jacobiSym.prime_dvd_of_eq_neg_one hj hsum
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd1 : (p : ℤ) ∣ 6 * k₁ + 1 := by
    rcases hp_int.dvd_or_dvd hd1_mul with h2 | hd
    · exfalso
      have hle : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) h2)
      omega
    · exact hd
  exact hne (Prod.ext (eq_cuiGuPivot_of_dvd_six_mul_add_one hp hp5 hk₁ hd1)
    (eq_cuiGuPivot_of_dvd_six_mul_add_one hp hp5 hk₂ hd2))

private lemma three_mul_pentagonal_add_pentagonal_not_modEq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) {k₁ k₂ : ℤ}
    (hk₁ : k₁ ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ))
    (hk₂ : k₂ ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ))
    (hne : (k₁, k₂) ≠ (cuiGuPivot p, cuiGuPivot p)) :
    ¬ (((3 * pentagonal (-k₁) + pentagonal (-k₂) : ℕ) : ℤ) ≡
      ((4 * ((p ^ 2 - 1) / 24) : ℕ) : ℤ) [ZMOD p]) := by
  intro hmod
  rw [← pentagonal_neg_cuiGuPivot hp hp5] at hmod
  have h24 : (p : ℤ) ∣
      24 * (((4 * pentagonal (-cuiGuPivot p) : ℕ) : ℤ) -
        ((3 * pentagonal (-k₁) + pentagonal (-k₂) : ℕ) : ℤ)) :=
    dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hmod) 24
  push_cast at h24
  rw [show 24 * (4 * (pentagonal (-cuiGuPivot p) : ℤ) -
        (3 * (pentagonal (-k₁) : ℤ) + (pentagonal (-k₂) : ℤ))) =
      4 * (24 * (pentagonal (-cuiGuPivot p) : ℤ)) - 3 * (24 * (pentagonal (-k₁) : ℤ)) -
        24 * (pentagonal (-k₂) : ℤ) by ring,
    twentyFour_mul_pentagonal_neg_eq, twentyFour_mul_pentagonal_neg_eq,
    twentyFour_mul_pentagonal_neg_eq, six_mul_cuiGuPivot_add_one_sq hp hp5] at h24
  have hsum : (p : ℤ) ∣ (6 * k₂ + 1) ^ 2 - (-3) * (6 * k₁ + 1) ^ 2 := by
    have h := dvd_sub (dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) two_ne_zero) 4) h24
    convert h using 1
    ring
  have hFact : Fact p.Prime := ⟨hp⟩
  have hj : jacobiSym (-3) p = -1 := jacobiSym_neg_three_of_mod_three_eq_two hp (by omega) hp3
  obtain ⟨hd2, hd1⟩ := jacobiSym.prime_dvd_of_eq_neg_one hj hsum
  exact hne (Prod.ext (eq_cuiGuPivot_of_dvd_six_mul_add_one hp hp5 hk₁ hd1)
    (eq_cuiGuPivot_of_dvd_six_mul_add_one hp hp5 hk₂ hd2))

/-- In $(\mathbb{Z}/2\mathbb{Z})\llbracket X \rrbracket$, $f(-q)^5 = f(-q^4) f(-q)$. -/
theorem pentagonalSeries_pow_five_zmod2 :
    (PowerSeries.pentagonalSeries (ZMod 2)) ^ 5 =
      PowerSeries.expand 4 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) *
        PowerSeries.pentagonalSeries (ZMod 2) := by
  let f1 := PowerSeries.pentagonalSeries (ZMod 2)
  have h2 : f1 ^ 2 = PowerSeries.expand 2 (by decide) f1 :=
    (expand_eq_pow_zmod Nat.prime_two f1).symm
  have hf4 : f1 ^ 4 = PowerSeries.expand 4 (by decide) f1 := by
    calc f1 ^ 4 = (f1 ^ 2) ^ 2 := by ring
      _ = PowerSeries.expand 2 (by decide) (PowerSeries.expand 2 (by decide) f1) := by
          rw [h2, ← expand_eq_pow_zmod Nat.prime_two]
      _ = PowerSeries.expand 4 (by decide) f1 := by
          rw [← PowerSeries.expand_mul]
  rw [show 5 = 4 + 1 from rfl, pow_succ, hf4]

/-- For any prime $p \ge 5$ with $p \equiv 3 \pmod{4}$, the $(p, 5(p^2-1)/24)$-dissection of
$f(-q)^5$ in $(\mathbb{Z}/2\mathbb{Z})\llbracket X \rrbracket$ equals $f(-q^p)^5$. -/
theorem dissect_p_pentagonalSeries_pow_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp4 : p % 4 = 3) :
    PowerSeries.dissect p (5 * ((p ^ 2 - 1) / 24))
        ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 5) =
      PowerSeries.expand p hp.ne_zero ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 5) := by
  classical
  let f1 := PowerSeries.pentagonalSeries (ZMod 2)
  change PowerSeries.dissect p (5 * ((p ^ 2 - 1) / 24)) (f1 ^ 5) =
    PowerSeries.expand p hp.ne_zero (f1 ^ 5)
  let I : Finset ℤ := Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ)
  have hf5 : f1 ^ 5 = PowerSeries.expand 4 (by decide) f1 * f1 := pentagonalSeries_pow_five_zmod2
  have hsum1 : f1 = ∑ k ∈ I, PowerSeries.C (Int.negOnePow k : ZMod 2) * X ^ pentagonal (-k) *
      PowerSeries.expand p hp.ne_zero (cuiGuBranch (ZMod 2) p hp k) :=
    cui_gu_dissection_sum (ZMod 2) hp hp5
  have hsum4 : PowerSeries.expand 4 (by decide) f1 =
      ∑ k ∈ I, PowerSeries.C (Int.negOnePow k : ZMod 2) * X ^ (4 * pentagonal (-k)) *
        PowerSeries.expand p hp.ne_zero (PowerSeries.expand 4 (by decide)
          (cuiGuBranch (ZMod 2) p hp k)) := by
    conv_lhs => rw [hsum1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, PowerSeries.expand_C, PowerSeries.expand_X, ← pow_mul,
      expand_comm_nat 4 p (by decide) hp.ne_zero]
  have hprod : f1 ^ 5 =
      ∑ q ∈ I ×ˢ I,
        PowerSeries.C ((Int.negOnePow q.1 : ZMod 2) * (Int.negOnePow q.2 : ZMod 2)) *
          X ^ (4 * pentagonal (-q.1) + pentagonal (-q.2)) *
          PowerSeries.expand p hp.ne_zero
            (PowerSeries.expand 4 (by decide) (cuiGuBranch (ZMod 2) p hp q.1) *
              cuiGuBranch (ZMod 2) p hp q.2) := by
    rw [hf5, hsum4]
    conv_lhs => arg 2; rw [hsum1]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_mul, pow_add, map_mul]
    ring
  conv_lhs => rw [hprod]
  let disHom : (ZMod 2)⟦X⟧ →+ (ZMod 2)⟦X⟧ :=
    ⟨⟨PowerSeries.dissect p (5 * ((p ^ 2 - 1) / 24)), PowerSeries.dissect_zero _ _⟩,
      PowerSeries.dissect_add _ _⟩
  change disHom (∑ q ∈ I ×ˢ I, _) = PowerSeries.expand p hp.ne_zero (f1 ^ 5)
  rw [map_sum, Finset.sum_eq_single (cuiGuPivot p, cuiGuPivot p)]
  · dsimp only [disHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hsign : (Int.negOnePow (cuiGuPivot p) : ZMod 2) *
        (Int.negOnePow (cuiGuPivot p) : ZMod 2) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hexp_eq : 4 * pentagonal (-cuiGuPivot p) + pentagonal (-cuiGuPivot p) =
        5 * ((p ^ 2 - 1) / 24) := by
      rw [pentagonal_neg_cuiGuPivot hp hp5]; ring
    have hbranch : PowerSeries.expand 4 (by decide)
          (cuiGuBranch (ZMod 2) p hp (cuiGuPivot p)) *
        cuiGuBranch (ZMod 2) p hp (cuiGuPivot p) =
        PowerSeries.expand p hp.ne_zero (f1 ^ 5) := by
      simp only [cuiGuBranch, ↓reduceIte, fSeries_def]
      change PowerSeries.expand 4 (by decide) (PowerSeries.expand p hp.ne_zero f1) *
        PowerSeries.expand p hp.ne_zero f1 = PowerSeries.expand p hp.ne_zero (f1 ^ 5)
      rw [expand_comm_nat 4 p (by decide) hp.ne_zero, ← map_mul, ← hf5]
    rw [hsign, map_one, one_mul, hexp_eq, hbranch, PowerSeries.dissect_X_pow_mul,
      PowerSeries.dissect_expand_zero]
  · intro q hq hne
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_product.mp hq
    exact dissect_C_mul_X_pow_mul_expand hp.ne_zero _ _
      (four_mul_pentagonal_add_pentagonal_not_modEq hp hp5 hp4 hk₁ hk₂ hne) _ _
  · intro hnot
    exact absurd (Finset.mem_product.mpr ⟨cuiGuPivot_mem_Icc hp hp5, cuiGuPivot_mem_Icc hp hp5⟩)
      hnot

/-- For any prime $p \ge 5$ with $p \equiv 3 \pmod{4}$, the $(p^2, 5(p^2-1)/24)$-dissection of
$f(-q)^5$ in $(\mathbb{Z}/2\mathbb{Z})\llbracket X \rrbracket$ equals $f(-q)^5$. -/
theorem dissect_p_sq_pentagonalSeries_pow_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp4 : p % 4 = 3) :
    PowerSeries.dissect (p ^ 2) (5 * ((p ^ 2 - 1) / 24))
        ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 5) =
      (PowerSeries.pentagonalSeries (ZMod 2)) ^ 5 := by
  rw [dissect_p_sq_eq_dissect_p_zero, dissect_p_pentagonalSeries_pow_five hp hp5 hp4,
    PowerSeries.dissect_expand_zero]

/-- For any prime $p \ge 5$ with $p \equiv 2 \pmod{3}$, the $(p, 4(p^2-1)/24)$-dissection of
$f(-q) f(-q^3)$ in $(\mathbb{Z}/2\mathbb{Z})\llbracket X \rrbracket$ equals
$f(-q^p) f(-q^{3p})$. -/
theorem dissect_p_f1_mul_f3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) :
    PowerSeries.dissect p (4 * ((p ^ 2 - 1) / 24))
        (PowerSeries.pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by positivity)) =
      PowerSeries.expand p hp.ne_zero
        (PowerSeries.pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by positivity)) := by
  classical
  let f1 := PowerSeries.pentagonalSeries (ZMod 2)
  change PowerSeries.dissect p (4 * ((p ^ 2 - 1) / 24))
      (f1 * fSeries (ZMod 2) 3 (by positivity)) =
    PowerSeries.expand p hp.ne_zero (f1 * fSeries (ZMod 2) 3 (by positivity))
  let I : Finset ℤ := Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ)
  have hsum1 : f1 = ∑ k ∈ I, PowerSeries.C (Int.negOnePow k : ZMod 2) * X ^ pentagonal (-k) *
      PowerSeries.expand p hp.ne_zero (cuiGuBranch (ZMod 2) p hp k) :=
    cui_gu_dissection_sum (ZMod 2) hp hp5
  have hsum3 : fSeries (ZMod 2) 3 (by positivity) =
      ∑ k ∈ I, PowerSeries.C (Int.negOnePow k : ZMod 2) * X ^ (3 * pentagonal (-k)) *
        PowerSeries.expand p hp.ne_zero (PowerSeries.expand 3 (by decide)
          (cuiGuBranch (ZMod 2) p hp k)) := by
    rw [fSeries_def]
    change PowerSeries.expand 3 (by decide) f1 = _
    conv_lhs => rw [hsum1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, PowerSeries.expand_C, PowerSeries.expand_X, ← pow_mul,
      expand_comm_nat 3 p (by decide) hp.ne_zero]
  have hprod : f1 * fSeries (ZMod 2) 3 (by positivity) =
      ∑ q ∈ I ×ˢ I,
        PowerSeries.C ((Int.negOnePow q.1 : ZMod 2) * (Int.negOnePow q.2 : ZMod 2)) *
          X ^ (3 * pentagonal (-q.1) + pentagonal (-q.2)) *
          PowerSeries.expand p hp.ne_zero
            (PowerSeries.expand 3 (by decide) (cuiGuBranch (ZMod 2) p hp q.1) *
              cuiGuBranch (ZMod 2) p hp q.2) := by
    rw [mul_comm, hsum3]
    conv_lhs => arg 2; rw [hsum1]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_mul, pow_add, map_mul]
    ring
  conv_lhs => rw [hprod]
  let disHom : (ZMod 2)⟦X⟧ →+ (ZMod 2)⟦X⟧ :=
    ⟨⟨PowerSeries.dissect p (4 * ((p ^ 2 - 1) / 24)), PowerSeries.dissect_zero _ _⟩,
      PowerSeries.dissect_add _ _⟩
  change disHom (∑ q ∈ I ×ˢ I, _) =
    PowerSeries.expand p hp.ne_zero (f1 * fSeries (ZMod 2) 3 (by positivity))
  rw [map_sum, Finset.sum_eq_single (cuiGuPivot p, cuiGuPivot p)]
  · dsimp only [disHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hsign : (Int.negOnePow (cuiGuPivot p) : ZMod 2) *
        (Int.negOnePow (cuiGuPivot p) : ZMod 2) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hexp_eq : 3 * pentagonal (-cuiGuPivot p) + pentagonal (-cuiGuPivot p) =
        4 * ((p ^ 2 - 1) / 24) := by
      rw [pentagonal_neg_cuiGuPivot hp hp5]; ring
    have hbranch : PowerSeries.expand 3 (by decide)
          (cuiGuBranch (ZMod 2) p hp (cuiGuPivot p)) *
        cuiGuBranch (ZMod 2) p hp (cuiGuPivot p) =
        PowerSeries.expand p hp.ne_zero (f1 * fSeries (ZMod 2) 3 (by positivity)) := by
      simp only [cuiGuBranch, ↓reduceIte, fSeries_def]
      change PowerSeries.expand 3 (by decide) (PowerSeries.expand p hp.ne_zero f1) *
        PowerSeries.expand p hp.ne_zero f1 =
        PowerSeries.expand p hp.ne_zero (f1 * PowerSeries.expand 3 (by decide) f1)
      rw [expand_comm_nat 3 p (by decide) hp.ne_zero, ← map_mul, mul_comm]
    rw [hsign, map_one, one_mul, hexp_eq, hbranch, PowerSeries.dissect_X_pow_mul,
      PowerSeries.dissect_expand_zero]
  · intro q hq hne
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_product.mp hq
    exact dissect_C_mul_X_pow_mul_expand hp.ne_zero _ _
      (three_mul_pentagonal_add_pentagonal_not_modEq hp hp5 hp3 hk₁ hk₂ hne) _ _
  · intro hnot
    exact absurd (Finset.mem_product.mpr ⟨cuiGuPivot_mem_Icc hp hp5, cuiGuPivot_mem_Icc hp hp5⟩)
      hnot

/-- For any prime $p \ge 5$ with $p \equiv 2 \pmod{3}$, the $(p^2, 4(p^2-1)/24)$-dissection of
$f(-q) f(-q^3)$ in $(\mathbb{Z}/2\mathbb{Z})\llbracket X \rrbracket$ equals $f(-q) f(-q^3)$. -/
theorem dissect_p_sq_f1_mul_f3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) :
    PowerSeries.dissect (p ^ 2) (4 * ((p ^ 2 - 1) / 24))
        (PowerSeries.pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by positivity)) =
      PowerSeries.pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by positivity) := by
  rw [dissect_p_sq_eq_dissect_p_zero, dissect_p_f1_mul_f3 hp hp5 hp3,
    PowerSeries.dissect_expand_zero]

/-- Legendre non-residue criterion for pentagonal coefficients: if $p \ge 5$ is prime and
$\left(\frac{24j + 1}{p}\right) = -1$, then the coefficient of $X^{pn + j}$ in
`PowerSeries.pentagonalSeries ℤ` vanishes for all $n \in \mathbb{N}$. -/
theorem coeff_pentagonalSeries_eq_zero_of_jacobiSym_eq_neg_one {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (j n : ℕ) (hj : jacobiSym (24 * (j : ℤ) + 1) p = -1) :
    PowerSeries.coeff (p * n + j) (PowerSeries.pentagonalSeries ℤ) = 0 := by
  rw [cui_gu_dissection_sum ℤ hp hp5, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · by_cases hdvd : p ∣ (p * n + j - pentagonal (-k))
    · exfalso
      obtain ⟨q, hq⟩ := hdvd
      have hq' : (p : ℤ) * n + j - (pentagonal (-k) : ℤ) = (p : ℤ) * q := by
        have h1 : ((p * n + j - pentagonal (-k) : ℕ) : ℤ) = ((p * q : ℕ) : ℤ) :=
          congrArg Nat.cast hq
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h1
        exact h1
      have h24 := twentyFour_mul_pentagonal_neg_eq k
      have hcast : ((24 * (j : ℤ) + 1 : ℤ) : ZMod p) =
          ((6 * k + 1 : ℤ) : ZMod p) * ((6 * k + 1 : ℤ) : ZMod p) := by
        rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub]
        refine ⟨24 * ((n : ℤ) - (q : ℤ)), ?_⟩
        linarith
      exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hj ⟨((6 * k + 1 : ℤ) : ZMod p), hcast⟩
    · rw [PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hdvd, mul_zero]
  · rw [mul_zero]

private lemma exists_pentagonal_neg_of_coeff_ne_zero {R : Type*} [CommRing R] {m : ℕ}
    (hne : PowerSeries.coeff m (PowerSeries.pentagonalSeries R) ≠ 0) :
    ∃ k : ℤ, m = pentagonal (-k) := by
  by_contra hnot
  have hnot_range : m ∉ Set.range pentagonal := by
    rintro ⟨k, rfl⟩
    exact hnot ⟨-k, by simp⟩
  exact hne (PowerSeries.coeff_pentagonalSeries_eq_zero R hnot_range)

/-- Inert-prime valuation obstruction for $f(-q)^5 \pmod{2}$: if a prime $\ell \equiv 3 \pmod{4}$
divides $24m + 5$ without $\ell^2 \mid 24m + 5$, then the coefficient of $X^m$ in
`(PowerSeries.pentagonalSeries (ZMod 2)) ^ 5` vanishes. -/
theorem coeff_pentagonalSeries_pow_five_eq_zero_of_inert_prime {ℓ m : ℕ} (hℓ : ℓ.Prime)
    (hℓ4 : ℓ % 4 = 3) (hdvd : (ℓ : ℤ) ∣ 24 * (m : ℤ) + 5)
    (hndvd : ¬ ((ℓ : ℤ) ^ 2 ∣ 24 * (m : ℤ) + 5)) :
    PowerSeries.coeff m ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 5) = 0 := by
  rw [pentagonalSeries_pow_five_zmod2, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  by_contra hterm
  have ha_ne : PowerSeries.coeff ab.1
      (PowerSeries.expand 4 (by decide) (PowerSeries.pentagonalSeries (ZMod 2))) ≠ 0 :=
    left_ne_zero_of_mul hterm
  have hb_ne : PowerSeries.coeff ab.2 (PowerSeries.pentagonalSeries (ZMod 2)) ≠ 0 :=
    right_ne_zero_of_mul hterm
  rw [PowerSeries.coeff_expand 4 (by decide)] at ha_ne
  have h4dvd : 4 ∣ ab.1 := by by_contra hnd; simp [hnd] at ha_ne
  simp only [h4dvd, ↓reduceIte] at ha_ne
  obtain ⟨k₁, hk₁⟩ := exists_pentagonal_neg_of_coeff_ne_zero ha_ne
  obtain ⟨k₂, hk₂⟩ := exists_pentagonal_neg_of_coeff_ne_zero hb_ne
  have ha_eq : ab.1 = 4 * pentagonal (-k₁) := by
    rw [← hk₁, Nat.mul_div_cancel' h4dvd]
  have hm_eq : m = 4 * pentagonal (-k₁) + pentagonal (-k₂) := by
    rw [← Finset.mem_antidiagonal.mp hab, ha_eq, hk₂]
  have hsum_eq : 24 * (m : ℤ) + 5 = (6 * k₂ + 1) ^ 2 - (-1) * (2 * (6 * k₁ + 1)) ^ 2 := by
    rw [hm_eq]; push_cast
    have h1 := twentyFour_mul_pentagonal_neg_eq k₁
    have h2 := twentyFour_mul_pentagonal_neg_eq k₂
    linarith [show 4 * (24 * (pentagonal (-k₁) : ℤ)) = 96 * (pentagonal (-k₁) : ℤ) by ring,
      show (6 * k₂ + 1) ^ 2 - (-1) * (2 * (6 * k₁ + 1)) ^ 2 =
        4 * ((6 * k₁ + 1) ^ 2 - 1) + ((6 * k₂ + 1) ^ 2 - 1) + 5 by ring]
  have hsum : (ℓ : ℤ) ∣ (6 * k₂ + 1) ^ 2 - (-1) * (2 * (6 * k₁ + 1)) ^ 2 :=
    hsum_eq ▸ hdvd
  have hFact : Fact ℓ.Prime := ⟨hℓ⟩
  have hj : jacobiSym (-1) ℓ = -1 := by
    rw [jacobiSym.at_neg_one (hℓ.odd_of_ne_two (by omega)), ZMod.χ₄_nat_three_mod_four hℓ4]
  obtain ⟨hd2, hd1⟩ := jacobiSym.prime_dvd_of_eq_neg_one hj hsum
  apply hndvd
  rw [hsum_eq]
  have hsq2 : (ℓ : ℤ) ^ 2 ∣ (6 * k₂ + 1) ^ 2 := pow_dvd_pow_of_dvd hd2 2
  have hsq1 : (ℓ : ℤ) ^ 2 ∣ (2 * (6 * k₁ + 1)) ^ 2 := pow_dvd_pow_of_dvd hd1 2
  have hadd := dvd_add hsq2 hsq1
  convert hadd using 1
  ring

/-- Inert-prime valuation obstruction for $f(-q) f(-q^3) \pmod{2}$: if an odd prime
$\ell \equiv 2 \pmod{3}$ divides $24m + 4$ without $\ell^2 \mid 24m + 4$, then the coefficient of
$X^m$ in `PowerSeries.pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 _` vanishes. -/
theorem coeff_f1_mul_f3_eq_zero_of_inert_prime {ℓ m : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓ3 : ℓ % 3 = 2) (hdvd : (ℓ : ℤ) ∣ 24 * (m : ℤ) + 4)
    (hndvd : ¬ ((ℓ : ℤ) ^ 2 ∣ 24 * (m : ℤ) + 4)) :
    PowerSeries.coeff m
        (PowerSeries.pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by positivity)) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  by_contra hterm
  have hb_ne : PowerSeries.coeff ab.1 (PowerSeries.pentagonalSeries (ZMod 2)) ≠ 0 :=
    left_ne_zero_of_mul hterm
  have ha_ne : PowerSeries.coeff ab.2 (fSeries (ZMod 2) 3 (by positivity)) ≠ 0 :=
    right_ne_zero_of_mul hterm
  rw [coeff_fSeries] at ha_ne
  have h3dvd : 3 ∣ ab.2 := by by_contra hnd; simp [hnd] at ha_ne
  simp only [h3dvd, ↓reduceIte] at ha_ne
  obtain ⟨k₁, hk₁⟩ := exists_pentagonal_neg_of_coeff_ne_zero ha_ne
  obtain ⟨k₂, hk₂⟩ := exists_pentagonal_neg_of_coeff_ne_zero hb_ne
  have ha_eq : ab.2 = 3 * pentagonal (-k₁) := by
    rw [← hk₁, Nat.mul_div_cancel' h3dvd]
  have hm_eq : m = pentagonal (-k₂) + 3 * pentagonal (-k₁) := by
    rw [← Finset.mem_antidiagonal.mp hab, hk₂, ha_eq]
  have hsum_eq : 24 * (m : ℤ) + 4 = (6 * k₂ + 1) ^ 2 - (-3) * (6 * k₁ + 1) ^ 2 := by
    rw [hm_eq]; push_cast
    have h1 := twentyFour_mul_pentagonal_neg_eq k₁
    have h2 := twentyFour_mul_pentagonal_neg_eq k₂
    linarith [show 3 * (24 * (pentagonal (-k₁) : ℤ)) = 72 * (pentagonal (-k₁) : ℤ) by ring,
      show (6 * k₂ + 1) ^ 2 - (-3) * (6 * k₁ + 1) ^ 2 =
        ((6 * k₂ + 1) ^ 2 - 1) + 3 * ((6 * k₁ + 1) ^ 2 - 1) + 4 by ring]
  have hsum : (ℓ : ℤ) ∣ (6 * k₂ + 1) ^ 2 - (-3) * (6 * k₁ + 1) ^ 2 :=
    hsum_eq ▸ hdvd
  have hFact : Fact ℓ.Prime := ⟨hℓ⟩
  have hj : jacobiSym (-3) ℓ = -1 := jacobiSym_neg_three_of_mod_three_eq_two hℓ hℓ2 hℓ3
  obtain ⟨hd2, hd1⟩ := jacobiSym.prime_dvd_of_eq_neg_one hj hsum
  apply hndvd
  rw [hsum_eq]
  have hsq2 : (ℓ : ℤ) ^ 2 ∣ (6 * k₂ + 1) ^ 2 := pow_dvd_pow_of_dvd hd2 2
  have hsq1 : (ℓ : ℤ) ^ 2 ∣ 3 * (6 * k₁ + 1) ^ 2 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd1 2) 3
  have hadd := dvd_add hsq2 hsq1
  convert hadd using 1
  ring

end DissectionSteps

end Papers.arxiv_2303_13376
