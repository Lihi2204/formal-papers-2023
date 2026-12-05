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

public import Papers.arxiv_2303_13376.DissectionExtractions
public import Papers.arxiv_2303_13376.GenFun

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Tactic.Ring

/-!
# Parity Congruences for $(3, 1, 4)$-Copartitions

Formalization of the univariate generating function, modulo-$2$ reductions, $p$-dissection towers,
and arithmetic-progression parity congruences for $cp_{3,1,4}(n)$ from Section 1 (lines `119-142`)
and Section 3 (lines `195-264`) of Yudhisthira Jamudulia, *"Congruence properties on the parity of
the numbers of $(a,b,m)$-copartitions of $n$"* (`arXiv:2303.13376v1`), under standard Lean axioms.

## Main declarations and source correspondence (`main.tex`)

* `\label{c1}`, `\label{c3}` (lines `202-212`): `cpSeries_3_1_4_mul_fSeries_one`,
  `cpSeries_3_1_4_eq_mul_invOfUnit`, `cpSeries_3_1_4_eq_div`, `cpSeries_3_1_4_zmod2`,
  `coeff_cp_3_1_4_zmod2`, `cp_3_1_4_modEq_coeff_pentagonalSeries_pow_five`.
* `\label{c26}` and Corollaries 1.1–1.3 (lines `119-142`): `cp_3_1_4_mod_two_of_prime_mod_four`,
  `cp_3_1_4_modEq_zero_of_prime_mod_four`, `cp_3_1_4_prime_sq_add_mod_two`,
  `cp_3_1_4_forty_nine_add`, `cp_3_1_4_96_mod_two`, `counterexample_corollary_1_3_forty_nine`,
  `cp_3_1_4_one_twenty_one_add`.
* `\label{c10}`, `\label{c9}` (Theorem 3.1, lines `195-229`):
  `counterexample_thm_3_1_without_mod_four`, `not_twentyFour_dvd_pow_two_mul_add_one_sub_one`,
  `counterexample_eq_c8_literal_shift`, `twentyFour_dvd_pow_two_mul_sub_one`,
  `dissect_pow_two_mul_cpSeries_3_1_4_zmod2`, `cp_3_1_4_pow_two_mul_modEq`,
  `dissect_pow_two_mul_add_one_cpSeries_3_1_4_zmod2`, `cp_3_1_4_pow_two_mul_add_one_modEq`.
* `\label{c12}` (Corollary 3.1, lines `230-239`): `counterexample_corollary_3_1_without_mod_four`,
  `twentyFour_dvd_cor_3_1_num`, `cp_3_1_4_cor_3_1_mod_two`, `cp_3_1_4_cor_3_1_modEq`,
  `dissect_cor_3_1_cpSeries_3_1_4_zmod2`.
* `\label{c13}` (Corollary 3.2, lines `240-250`): `counterexample_corollary_3_2_jacobiSym`,
  `twentyFour_dvd_cor_3_2_num`, `cp_3_1_4_cor_3_2_mod_two`, `cp_3_1_4_cor_3_2_modEq`,
  `cp_3_1_4_two_prime_progression_mod_two`.
* `\label{c14}`, `\label{c15}` (Theorem 3.2, lines `251-264`):
  `counterexample_thm_3_2_missing_n_nil`, `counterexample_thm_3_2_missing_n`,
  `counterexample_thm_3_2_without_mod_four`, `twentyFour_dvd_prod_sq_sub_one`,
  `dissect_prod_sq_cpSeries_3_1_4_zmod2`, `cp_3_1_4_prod_sq_modEq`.

## Formalization Notes

Documented in `README.md#formalization-notes` for `arXiv:2303.13376v1`: Corollary 1.3 (line
`139`) prints $49k + r$ instead of $121k + r$ ($cp_{3,1,4}(96)$ is odd); Theorem 3.1, Corollary
3.1, and Theorem 3.2 omit $p \equiv 3 \pmod{4}$ ($p = 5$ counterexamples); `\label{c8}` (line
`221`) writes $5(p^{2\alpha+1}-1)/24$ instead of $5(p^{2\alpha+2}-1)/24$; `\label{c14}` (line
`254`) omits $n$ multiplying $\prod p_s^2$; and Corollary 3.2 states
$\left(\frac{24j+5}{p}\right) = -1$ (counterexample $p = 7$, $j = 4$, $cp_{3,1,4}(4) = 1$) rather
than odd-valuation divisibility of $24(pn+j)+5$ by a prime $\ell \equiv 3 \pmod{4}$.
-/

public section

namespace Papers.arxiv_2303_13376

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Generating Function and Modulo-$2$ Reduction -/

/-- Univariate product relation $(\sum_{n \ge 0} cp_{3,1,4}(n) X^n) f_1 = f_4 f_2$ in `R⟦X⟧`. -/
theorem cpSeries_3_1_4_mul_fSeries_one (R : Type*) [CommRing R] :
    cpSeries R 3 1 4 * fSeries R 1 one_ne_zero =
      fSeries R 4 (by decide) * fSeries R 2 (by decide) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hcp := cpSeries_mul_tprod R (a := 3) (b := 1) (m := 4) (by decide) (by decide) (by decide)
  have hf1 : (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (1 + 4 * k))) =
      ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (4 * k + 1)) := by congr 1; funext k; rw [add_comm]
  have hf3 : (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (3 + 4 * k))) =
      ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (4 * k + 3)) := by congr 1; funext k; rw [add_comm]
  have hf4 : (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (3 + 1 + 4 * k))) = fSeries R 4 (by decide) := by
    rw [fSeries_eq_tprod R 4 (by decide)]; congr 1; funext k; congr 2; ring
  rw [hf1, hf3, PowerSeries.tprod_one_sub_four_add_one_mul_three, hf4] at hcp
  rw [fSeries_one R, ← PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R), ← fSeries_def,
    ← mul_assoc, hcp]

/-- Unit-inverse generating function formula `cpSeries R 3 1 4 = f_4 * f_2 * f_1⁻¹` in `R⟦X⟧`. -/
theorem cpSeries_3_1_4_eq_mul_invOfUnit (R : Type*) [CommRing R] :
    cpSeries R 3 1 4 = fSeries R 4 (by decide) * fSeries R 2 (by decide) *
        PowerSeries.invOfUnit (fSeries R 1 one_ne_zero) 1 := by
  rw [← cpSeries_3_1_4_mul_fSeries_one R, mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_fSeries R 1 one_ne_zero), mul_one]

/-- Quotient identity $\sum_{n \ge 0} cp_{3,1,4}(n) X^n = f_4 f_2 / f_1$ over a domain `R`. -/
theorem cpSeries_3_1_4_eq_div (R : Type*) [CommRing R] [IsDomain R] :
    algebraMap R⟦X⟧ (FractionRing R⟦X⟧) (cpSeries R 3 1 4) =
      (algebraMap R⟦X⟧ (FractionRing R⟦X⟧) (fSeries R 4 (by decide)) *
        algebraMap R⟦X⟧ (FractionRing R⟦X⟧) (fSeries R 2 (by decide))) /
      algebraMap R⟦X⟧ (FractionRing R⟦X⟧) (fSeries R 1 one_ne_zero) := by
  have hne : algebraMap R⟦X⟧ (FractionRing R⟦X⟧) (fSeries R 1 one_ne_zero) ≠ 0 :=
    ((isUnit_fSeries R 1 one_ne_zero).map (algebraMap R⟦X⟧ (FractionRing R⟦X⟧))).ne_zero
  rw [eq_div_iff hne, ← map_mul, ← map_mul, cpSeries_3_1_4_mul_fSeries_one]

/-- Modulo-$2$ reduction $\sum_{n \ge 0} cp_{3,1,4}(n) X^n = f(-X)^5$ in `(ZMod 2)⟦X⟧`. -/
theorem cpSeries_3_1_4_zmod2 :
    cpSeries (ZMod 2) 3 1 4 = (PowerSeries.pentagonalSeries (ZMod 2)) ^ 5 := by
  refine (isUnit_fSeries (ZMod 2) 1 one_ne_zero).mul_right_cancel ?_
  have hf2 : fSeries (ZMod 2) 2 (by decide) = (PowerSeries.pentagonalSeries (ZMod 2)) ^ 2 := by
    simpa [fSeries_one (ZMod 2)] using fSeries_two_mul_pow_zmod (k := 1) one_ne_zero 1
  have hf4 : fSeries (ZMod 2) 4 (by decide) = (PowerSeries.pentagonalSeries (ZMod 2)) ^ 4 := by
    have h := fSeries_two_mul_pow_zmod (k := 2) (by decide) 1
    simp only [Nat.reduceMul, pow_one] at h; rw [h, hf2, ← pow_mul]
  rw [cpSeries_3_1_4_mul_fSeries_one (ZMod 2), hf4, hf2, fSeries_one (ZMod 2)]; ring

/-- Coefficientwise equality `(cp 3 1 4 n : ZMod 2) = [X^n] f(-X)^5` in `ZMod 2`. -/
theorem coeff_cp_3_1_4_zmod2 (n : ℕ) :
    (cp 3 1 4 n : ZMod 2) = PowerSeries.coeff n ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 5) := by
  rw [← coeff_cpSeries, cpSeries_3_1_4_zmod2]

private lemma cast_zmod2_coeff_pentagonalSeries_pow_five (n : ℕ) :
    ((PowerSeries.coeff n ((PowerSeries.pentagonalSeries ℤ) ^ 5) : ℤ) : ZMod 2) =
      PowerSeries.coeff n ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 5) := by
  change (Int.castRingHom (ZMod 2)) (PowerSeries.coeff n ((PowerSeries.pentagonalSeries ℤ) ^ 5)) = _
  rw [← PowerSeries.coeff_map, (PowerSeries.map (Int.castRingHom (ZMod 2))).map_pow,
    map_pentagonalSeries]

/-- Coefficientwise integer congruence $cp_{3,1,4}(n) \equiv [X^n] f(-X)^5 \pmod{2}$. -/
theorem cp_3_1_4_modEq_coeff_pentagonalSeries_pow_five (n : ℕ) :
    (cp 3 1 4 n : ℤ) ≡ PowerSeries.coeff n ((PowerSeries.pentagonalSeries ℤ) ^ 5) [ZMOD 2] :=
  (ZMod.intCast_eq_intCast_iff _ _ 2).mp <| by
    rw [Int.cast_natCast, coeff_cp_3_1_4_zmod2, cast_zmod2_coeff_pentagonalSeries_pow_five]

private lemma mod_two_eq_zero_of_zmod2_eq_zero {x : ℕ} (h : (x : ZMod 2) = 0) : x % 2 = 0 := by
  have hv := ZMod.val_natCast (n := 2) x; rw [h, ZMod.val_zero] at hv; exact hv.symm
private lemma mod_two_eq_one_of_zmod2_eq_one {x : ℕ} (h : (x : ZMod 2) = 1) : x % 2 = 1 := by
  have hv := ZMod.val_natCast (n := 2) x; rw [h, ZMod.val_one] at hv; exact hv.symm
private lemma int_modEq_two_zero_of_mod_two {x : ℕ} (h : x % 2 = 0) : (x : ℤ) ≡ 0 [ZMOD 2] :=
  Int.modEq_zero_iff_dvd.mpr (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h))

/-! ### Prime Modulo-$4$ Progressions and Specializations at $p = 7$ and $p = 11$ -/

private lemma not_prime_dvd_twentyFour_of_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ¬ (p ∣ 24) := fun hdvd ↦ by
  rcases hp.dvd_mul.mp (show p ∣ 2 ^ 3 * 3 from hdvd) with h2 | h3
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by decide) h3; omega

/-- For prime $p > 3$ with $p \equiv 3 \pmod{4}$, $24\delta \equiv 1 \pmod{p^2}$,
$1 \le t \le p - 1$, and $n = p^2 k + p t - 5\delta$, $cp_{3,1,4}(n)$ is even. -/
theorem cp_3_1_4_mod_two_of_prime_mod_four {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hp4 : p % 4 = 3) {δ : ℤ} (hδ : 24 * δ ≡ 1 [ZMOD (p : ℤ) ^ 2]) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ p - 1) (k n : ℕ) (hn : (n : ℤ) = (p : ℤ) ^ 2 * k + (p : ℤ) * t - 5 * δ) :
    cp 3 1 4 n % 2 = 0 := by
  obtain ⟨q, hq⟩ : (p : ℤ) ^ 2 ∣ 24 * δ - 1 := Int.modEq_iff_dvd.mp hδ.symm
  have h24n : 24 * (n : ℤ) + 5 = (p : ℤ) ^ 2 * (24 * (k : ℤ) - 5 * q) + 24 * (p : ℤ) * t := by
    have hsub : 24 * δ = (p : ℤ) ^ 2 * q + 1 := by linarith
    rw [hn]; linear_combination -5 * hsub
  have hdvd : (p : ℤ) ∣ 24 * (n : ℤ) + 5 :=
    ⟨(p : ℤ) * (24 * (k : ℤ) - 5 * q) + 24 * (t : ℤ), by rw [h24n]; ring⟩
  have hndvd : ¬ ((p : ℤ) ^ 2 ∣ 24 * (n : ℤ) + 5) := fun hd2 ↦ by
    have hpt : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) * (24 * (t : ℤ)) := by
      have hsub := dvd_sub hd2 (dvd_mul_right ((p : ℤ) ^ 2) (24 * (k : ℤ) - 5 * q))
      rw [h24n, add_sub_cancel_left] at hsub; simpa [sq, mul_assoc, mul_left_comm] using hsub
    have hd_nat : p ∣ 24 * t :=
      Int.ofNat_dvd.mp ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hpt)
    rcases hp.dvd_mul.mp hd_nat with h24 | ht
    · exact not_prime_dvd_twentyFour_of_gt_three hp hp3 h24
    · have := Nat.le_of_dvd (by omega) ht; omega
  refine mod_two_eq_zero_of_zmod2_eq_zero ?_
  rw [coeff_cp_3_1_4_zmod2]
  exact coeff_pentagonalSeries_pow_five_eq_zero_of_inert_prime hp hp4 hdvd hndvd

/-- Integer `[ZMOD 2]` form of `cp_3_1_4_mod_two_of_prime_mod_four`. -/
theorem cp_3_1_4_modEq_zero_of_prime_mod_four {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hp4 : p % 4 = 3) {δ : ℤ} (hδ : 24 * δ ≡ 1 [ZMOD (p : ℤ) ^ 2]) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ p - 1) (k n : ℕ) (hn : (n : ℤ) = (p : ℤ) ^ 2 * k + (p : ℤ) * t - 5 * δ) :
    (cp 3 1 4 n : ℤ) ≡ 0 [ZMOD 2] :=
  int_modEq_two_zero_of_mod_two (cp_3_1_4_mod_two_of_prime_mod_four hp hp3 hp4 hδ ht1 ht2 k n hn)

/-- Canonical natural-number specialization ($\delta = -(p^2 - 1)/24$): for prime $p > 3$ with
$p \equiv 3 \pmod{4}$ and $1 \le t \le p - 1$, $cp_{3,1,4}(p^2 k + p t + 5(p^2 - 1)/24)$ is even. -/
theorem cp_3_1_4_prime_sq_add_mod_two {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hp4 : p % 4 = 3)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ p - 1) (k : ℕ) :
    cp 3 1 4 (p ^ 2 * k + p * t + 5 * ((p ^ 2 - 1) / 24)) % 2 = 0 := by
  have hp5 : 5 ≤ p := by
    by_contra hlt; have hp4_eq : p = 4 := by omega
    subst hp4_eq; exact absurd hp (by decide)
  have hmul : 24 * ((p ^ 2 - 1) / 24) = p ^ 2 - 1 :=
    Nat.mul_div_cancel' (twentyFour_dvd_sq_sub_one hp hp5)
  have hδ : 24 * (-(((p ^ 2 - 1) / 24 : ℕ) : ℤ)) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
    rw [Int.modEq_iff_dvd]; have h1 : 1 ≤ p ^ 2 := by nlinarith
    have hz : 24 * (((p ^ 2 - 1) / 24 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      exact_mod_cast (by rw [hmul] : 24 * ((p ^ 2 - 1) / 24) = p ^ 2 - 1)
    exact ⟨1, by linarith⟩
  exact cp_3_1_4_mod_two_of_prime_mod_four hp hp3 hp4 hδ ht1 ht2 k _ (by push_cast; ring)

/-- For $r \in \{3, 17, 24, 31, 38, 45\}$ and $k \in \mathbb{N}$, $cp_{3,1,4}(49k + r)$ is even. -/
theorem cp_3_1_4_forty_nine_add {r : ℕ} (hr : r ∈ ({3, 17, 24, 31, 38, 45} : Finset ℕ))
    (k : ℕ) : cp 3 1 4 (49 * k + r) % 2 = 0 := by
  have hp7 : Nat.Prime 7 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | hr
  · exact cp_3_1_4_mod_two_of_prime_mod_four hp7 (by decide) (by decide) (δ := 47) (by decide)
      (t := 6) (by decide) (by decide) (k + 4) (49 * k + 3) (by push_cast; ring)
  · set t := (r - 10) / 7
    obtain ⟨ht1, ht2, hrt⟩ : 1 ≤ t ∧ t ≤ 7 - 1 ∧ 7 * t + 10 = r := by
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    exact cp_3_1_4_mod_two_of_prime_mod_four hp7 (by decide) (by decide) (δ := -2) (by decide)
      ht1 ht2 k (49 * k + r) (by rw [← hrt]; push_cast; ring)

/-- Integer `[ZMOD 2]` form of `cp_3_1_4_forty_nine_add`. -/
theorem cp_3_1_4_forty_nine_add_modEq {r : ℕ} (hr : r ∈ ({3, 17, 24, 31, 38, 45} : Finset ℕ))
    (k : ℕ) : (cp 3 1 4 (49 * k + r) : ℤ) ≡ 0 [ZMOD 2] :=
  int_modEq_two_zero_of_mod_two (cp_3_1_4_forty_nine_add hr k)

private def pentVal (k : ℤ) : ℕ := (k * (3 * k - 1) / 2).toNat

private lemma coeff_pentagonalSeries_zmod2_of_le_96 {n : ℕ} (hn : n ≤ 96) :
    PowerSeries.coeff n (PowerSeries.pentagonalSeries (ZMod 2)) =
      if n ∈ (Finset.Icc (-8 : ℤ) 8).image pentVal then 1 else 0 := by
  split_ifs with hmem
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
    rw [show pentVal k = pentagonal k from (pentagonal_def k).symm,
      PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow,
      show (-1 : ZMod 2) = 1 by decide, one_pow]
  · refine PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 2) fun ⟨k, hk⟩ ↦ hmem ?_
    subst hk; refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ?_, (pentagonal_def k).symm⟩
    have h2 := two_mul_natCast_pentagonal k
    have hn' : (pentagonal k : ℤ) ≤ 96 := by exact_mod_cast hn
    constructor <;> nlinarith

/-- Exact parity $cp_{3,1,4}(96) \bmod 2 = 1$ at $96 = 49 \cdot 1 + 47$. -/
theorem cp_3_1_4_96_mod_two : cp 3 1 4 96 % 2 = 1 := by
  refine mod_two_eq_one_of_zmod2_eq_one ?_
  rw [coeff_cp_3_1_4_zmod2, pentagonalSeries_pow_five_zmod2]
  have hd := congrArg (PowerSeries.coeff 24)
    (PowerSeries.dissect_expand_mul (m := 4) (r := 0) (by decide) (by decide)
      (PowerSeries.pentagonalSeries (ZMod 2)) (PowerSeries.pentagonalSeries (ZMod 2)))
  rw [PowerSeries.coeff_dissect] at hd; change PowerSeries.coeff (4 * 24 + 0) _ = 1
  rw [hd, PowerSeries.coeff_mul]
  have hsum : (∑ p ∈ Finset.antidiagonal 24,
      PowerSeries.coeff p.1 (PowerSeries.pentagonalSeries (ZMod 2)) *
        PowerSeries.coeff p.2 (PowerSeries.dissect 4 0 (PowerSeries.pentagonalSeries (ZMod 2)))) =
      ∑ p ∈ Finset.antidiagonal 24,
        (if p.1 ∈ (Finset.Icc (-8 : ℤ) 8).image pentVal then (1 : ZMod 2) else 0) *
          (if 4 * p.2 ∈ (Finset.Icc (-8 : ℤ) 8).image pentVal then 1 else 0) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = 24 := Finset.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_dissect, add_zero, coeff_pentagonalSeries_zmod2_of_le_96 (by omega),
      coeff_pentagonalSeries_zmod2_of_le_96 (by omega)]
  rw [hsum]; decide

/-- Counterexample showing $49k + r$ fails at $r = 47$, $k = 1$ ($49 + 47 = 96$). -/
theorem counterexample_corollary_1_3_forty_nine :
    ∃ r ∈ ({3, 14, 36, 47, 58, 69, 80, 91, 102, 113} : Finset ℕ),
      ∃ k : ℕ, cp 3 1 4 (49 * k + r) % 2 ≠ 0 :=
  ⟨47, by decide, 1, by simpa using cp_3_1_4_96_mod_two⟩

/-- Sharp $p = 11$ ($121k + r$) congruence: for
$r \in \{3, 14, 36, 47, 58, 69, 80, 91, 102, 113\}$ and $k \in \mathbb{N}$,
$cp_{3,1,4}(121k + r)$ is even. -/
theorem cp_3_1_4_one_twenty_one_add
    {r : ℕ} (hr : r ∈ ({3, 14, 36, 47, 58, 69, 80, 91, 102, 113} : Finset ℕ)) (k : ℕ) :
    cp 3 1 4 (121 * k + r) % 2 = 0 := by
  have hp11 : Nat.Prime 11 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | hr
  · exact cp_3_1_4_mod_two_of_prime_mod_four hp11 (by decide) (by decide) (δ := 116) (by decide)
      (t := 9) (by decide) (by decide) (k + 4) (121 * k + 3) (by push_cast; ring)
  · exact cp_3_1_4_mod_two_of_prime_mod_four hp11 (by decide) (by decide) (δ := 116) (by decide)
      (t := 10) (by decide) (by decide) (k + 4) (121 * k + 14) (by push_cast; ring)
  · set t := (r - 25) / 11
    obtain ⟨ht1, ht2, hrt⟩ : 1 ≤ t ∧ t ≤ 11 - 1 ∧ 11 * t + 25 = r := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact cp_3_1_4_mod_two_of_prime_mod_four hp11 (by decide) (by decide) (δ := -5) (by decide)
      ht1 ht2 k (121 * k + r) (by rw [← hrt]; push_cast; ring)

/-- Integer `[ZMOD 2]` form of `cp_3_1_4_one_twenty_one_add`. -/
theorem cp_3_1_4_one_twenty_one_add_modEq
    {r : ℕ} (hr : r ∈ ({3, 14, 36, 47, 58, 69, 80, 91, 102, 113} : Finset ℕ)) (k : ℕ) :
    (cp 3 1 4 (121 * k + r) : ℤ) ≡ 0 [ZMOD 2] :=
  int_modEq_two_zero_of_mod_two (cp_3_1_4_one_twenty_one_add hr k)

/-! ### Iterated $p^{2\alpha}$-Dissections and Parity Corollaries -/

private lemma dissect_comp {R : Type*} [Semiring R] (m₁ r₁ m₂ r₂ : ℕ) (f : R⟦X⟧) :
    PowerSeries.dissect m₂ r₂ (PowerSeries.dissect m₁ r₁ f) =
      PowerSeries.dissect (m₁ * m₂) (m₁ * r₂ + r₁) f := by
  ext n; rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, PowerSeries.coeff_dissect,
    show m₁ * (m₂ * n + r₂) + r₁ = m₁ * m₂ * n + (m₁ * r₂ + r₁) by ring]
private lemma coeff_zero_pentagonalSeries_pow_five :
    PowerSeries.coeff 0 ((PowerSeries.pentagonalSeries ℤ) ^ 5) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, PowerSeries.constantCoeff_pentagonalSeries,
    one_pow]
private lemma mul_sub_one_eq_twentyFour {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha : 24 ∣ a - 1)
    (hb : 24 ∣ b - 1) : a * b - 1 = 24 * (a * ((b - 1) / 24) + (a - 1) / 24) := by
  have hle : a ≤ a * b := Nat.le_mul_of_pos_right a hb1
  have h1 : a * (b - 1) + (a - 1) = a * b - 1 := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
  calc a * b - 1 = a * (24 * ((b - 1) / 24)) + 24 * ((a - 1) / 24) := by
        rw [Nat.mul_div_cancel' hb, Nat.mul_div_cancel' ha, h1]
    _ = 24 * (a * ((b - 1) / 24) + (a - 1) / 24) := by ring
private lemma shift_five_succ_eq {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha : 24 ∣ a - 1)
    (hb : 24 ∣ b - 1) :
    a * (5 * ((b - 1) / 24)) + 5 * ((a - 1) / 24) = 5 * ((a * b - 1) / 24) := by
  rw [mul_sub_one_eq_twentyFour ha1 hb1 ha hb, Nat.mul_div_cancel_left _ (by decide)]; ring

/-- Counterexample without $p \equiv 3 \pmod{4}$: at prime $p = 5$, $\alpha = 1$, $n = 0$,
$cp_{3,1,4}(5) = 2 \not\equiv 1 = [X^0] f(-X)^5 \pmod{2}$. -/
theorem counterexample_thm_3_1_without_mod_four :
    Nat.Prime 5 ∧ 5 ≤ 5 ∧
      ¬ ((cp 3 1 4 (5 ^ (2 * 1) * 0 + 5 * ((5 ^ (2 * 1) - 1) / 24)) : ℤ) ≡
        PowerSeries.coeff 0 ((PowerSeries.pentagonalSeries ℤ) ^ 5) [ZMOD 2]) ∧
      PowerSeries.dissect (5 ^ (2 * 1)) (5 * ((5 ^ (2 * 1) - 1) / 24)) (cpSeries (ZMod 2) 3 1 4) ≠
        (PowerSeries.pentagonalSeries (ZMod 2)) ^ 5 := by
  have hidx : 5 ^ (2 * 1) * 0 + 5 * ((5 ^ (2 * 1) - 1) / 24) = 5 := by decide
  refine ⟨by decide, by decide, ?_, fun heq ↦ ?_⟩
  · rw [hidx, cp_3_1_4_5, coeff_zero_pentagonalSeries_pow_five]; decide
  · have hc := congrArg (PowerSeries.coeff 0) heq
    rw [PowerSeries.coeff_dissect, coeff_cpSeries, hidx, cp_3_1_4_5,
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      PowerSeries.constantCoeff_pentagonalSeries, one_pow] at hc
    exact absurd hc (by decide)

/-- Exact divisibility $24 \mid p^{2\alpha} - 1$ for prime $p \ge 5$ and $\alpha \in \mathbb{N}$. -/
theorem twentyFour_dvd_pow_two_mul_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (α : ℕ) :
    24 ∣ p ^ (2 * α) - 1 := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [show 2 * (α + 1) = 2 * α + 2 by omega, pow_add]
    exact ⟨_, mul_sub_one_eq_twentyFour (Nat.one_le_pow _ _ hp.pos) (Nat.one_le_pow _ _ hp.pos)
      ih (twentyFour_dvd_sq_sub_one hp hp5)⟩

/-- For $p \equiv 3 \pmod{4}$ and $\alpha \in \mathbb{N}$, $24 \nmid p^{2\alpha + 1} - 1$. -/
theorem not_twentyFour_dvd_pow_two_mul_add_one_sub_one {p : ℕ} (hp4 : p % 4 = 3) (α : ℕ) :
    ¬ (24 ∣ p ^ (2 * α + 1) - 1) := fun hdvd ↦ by
  have hmod : (p ^ (2 * α) * p) % 4 = 3 := by
    have heven : (p ^ 2) % 4 = 1 := by rw [sq, Nat.mul_mod, hp4]
    have hpow : (p ^ (2 * α)) % 4 = 1 := by rw [pow_mul, Nat.pow_mod, heven, one_pow]; decide
    rw [Nat.mul_mod, hpow, hp4]
  have hp_pos : 1 ≤ p ^ (2 * α + 1) := Nat.one_le_pow _ _ (by omega)
  have hdiv := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4 ∣ 24) hdvd)
  rw [pow_succ] at hp_pos hdiv; omega

/-- Counterexample to the unshifted exponent $5(p^{2\alpha + 1} - 1)/24$ at $p = 7$, $\alpha = 0$,
$n = 1$: $cp_{3,1,4}(7) \bmod 2 = 1 \ne 0 = [X^1] f(-X^7)^5$. -/
theorem counterexample_eq_c8_literal_shift :
    Nat.Prime 7 ∧ 5 ≤ 7 ∧ 7 % 4 = 3 ∧
      cp 3 1 4 (7 ^ (2 * 0 + 1) * 1 + 5 * ((7 ^ (2 * 0 + 1) - 1) / 24)) % 2 = 1 ∧
      PowerSeries.coeff 1
        (PowerSeries.expand 7 (by decide) ((PowerSeries.pentagonalSeries ℤ) ^ 5)) = 0 := by
  have hidx : 7 ^ (2 * 0 + 1) * 1 + 5 * ((7 ^ (2 * 0 + 1) - 1) / 24) = 7 := by decide
  exact ⟨by decide, by decide, by decide,
    by rw [hidx, cp_eq_copartitionCount 3 1 4 7 (by omega)]; decide,
    PowerSeries.coeff_expand_of_not_dvd 7 (by decide) _ (by decide)⟩

/-- Sharp $p^{2\alpha}$-dissection identity: for prime $p \ge 5$ with $p \equiv 3 \pmod{4}$ and
$\alpha \in \mathbb{N}$, $\mathrm{dissect}_{p^{2\alpha}, 5(p^{2\alpha}-1)/24}(cp_{3,1,4}) = f_1^5$
in `(ZMod 2)⟦X⟧`. -/
theorem dissect_pow_two_mul_cpSeries_3_1_4_zmod2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp4 : p % 4 = 3) (α : ℕ) :
    PowerSeries.dissect (p ^ (2 * α)) (5 * ((p ^ (2 * α) - 1) / 24)) (cpSeries (ZMod 2) 3 1 4) =
      (PowerSeries.pentagonalSeries (ZMod 2)) ^ 5 := by
  induction α with
  | zero => ext n; simp [coeff_cp_3_1_4_zmod2]
  | succ α ih =>
    have hcomp := congrArg (PowerSeries.dissect (p ^ 2) (5 * ((p ^ 2 - 1) / 24))) ih
    rw [dissect_comp, dissect_p_sq_pentagonalSeries_pow_five hp hp5 hp4,
      shift_five_succ_eq (Nat.one_le_pow _ _ hp.pos) (Nat.one_le_pow _ _ hp.pos)
        (twentyFour_dvd_pow_two_mul_sub_one hp hp5 α) (twentyFour_dvd_sq_sub_one hp hp5),
      ← pow_add, show 2 * α + 2 = 2 * (α + 1) by omega] at hcomp
    exact hcomp

/-- Coefficientwise congruence $cp_{3,1,4}(p^{2\alpha} n + 5(p^{2\alpha}-1)/24) \equiv [X^n] f_1^5
\pmod{2}$ for prime $p \ge 5$ with $p \equiv 3 \pmod{4}$. -/
theorem cp_3_1_4_pow_two_mul_modEq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp4 : p % 4 = 3)
    (α n : ℕ) :
    (cp 3 1 4 (p ^ (2 * α) * n + 5 * ((p ^ (2 * α) - 1) / 24)) : ℤ) ≡
      PowerSeries.coeff n ((PowerSeries.pentagonalSeries ℤ) ^ 5) [ZMOD 2] := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 2).mp ?_
  have hc := congrArg (PowerSeries.coeff n) (dissect_pow_two_mul_cpSeries_3_1_4_zmod2 hp hp5 hp4 α)
  rw [PowerSeries.coeff_dissect, coeff_cpSeries] at hc
  rw [Int.cast_natCast, hc, cast_zmod2_coeff_pentagonalSeries_pow_five]

/-- Repaired odd-power $p^{2\alpha + 1}$-dissection with shift $5(p^{2\alpha + 2} - 1)/24$ in
`(ZMod 2)⟦X⟧`. -/
theorem dissect_pow_two_mul_add_one_cpSeries_3_1_4_zmod2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp4 : p % 4 = 3) (α : ℕ) :
    PowerSeries.dissect (p ^ (2 * α + 1)) (5 * ((p ^ (2 * α + 2) - 1) / 24))
        (cpSeries (ZMod 2) 3 1 4) =
      PowerSeries.expand p hp.ne_zero ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 5) := by
  have hcomp := congrArg (PowerSeries.dissect p (5 * ((p ^ 2 - 1) / 24)))
    (dissect_pow_two_mul_cpSeries_3_1_4_zmod2 hp hp5 hp4 α)
  rw [dissect_comp, dissect_p_pentagonalSeries_pow_five hp hp5 hp4,
    shift_five_succ_eq (Nat.one_le_pow _ _ hp.pos) (Nat.one_le_pow _ _ hp.pos)
      (twentyFour_dvd_pow_two_mul_sub_one hp hp5 α) (twentyFour_dvd_sq_sub_one hp hp5),
    ← pow_succ, ← pow_add] at hcomp
  exact hcomp

/-- Coefficientwise integer congruence for the repaired odd-power $p^{2\alpha+1}$-dissection. -/
theorem cp_3_1_4_pow_two_mul_add_one_modEq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp4 : p % 4 = 3)
    (α n : ℕ) :
    (cp 3 1 4 (p ^ (2 * α + 1) * n + 5 * ((p ^ (2 * α + 2) - 1) / 24)) : ℤ) ≡
      PowerSeries.coeff n
        (PowerSeries.expand p hp.ne_zero ((PowerSeries.pentagonalSeries ℤ) ^ 5)) [ZMOD 2] := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 2).mp ?_
  have hc := congrArg (PowerSeries.coeff n)
    (dissect_pow_two_mul_add_one_cpSeries_3_1_4_zmod2 hp hp5 hp4 α)
  rw [PowerSeries.coeff_dissect, coeff_cpSeries] at hc; rw [Int.cast_natCast, hc]
  change _ = (Int.castRingHom (ZMod 2))
    (PowerSeries.coeff n (PowerSeries.expand p hp.ne_zero ((PowerSeries.pentagonalSeries ℤ) ^ 5)))
  rw [← PowerSeries.coeff_map, PowerSeries.map_expand,
    (PowerSeries.map (Int.castRingHom (ZMod 2))).map_pow, map_pentagonalSeries]

/-- Counterexample without $p \equiv 3 \pmod{4}$: at $p = 5$, $\alpha = 1$, $j = 1$, $n = 0$,
$cp_{3,1,4}(10) = 5$ is odd. -/
theorem counterexample_corollary_3_1_without_mod_four :
    Nat.Prime 5 ∧ 5 ≤ 5 ∧ 1 ≤ 1 ∧ 1 ≤ 5 - 1 ∧
      cp 3 1 4 (5 ^ (2 * 1) * 0 + ((24 * 1 + 5 * 5) * 5 ^ (2 * 1 - 1) - 5) / 24) % 2 ≠ 0 := by
  have hidx : 5 ^ (2 * 1) * 0 + ((24 * 1 + 5 * 5) * 5 ^ (2 * 1 - 1) - 5) / 24 = 10 := by decide
  exact ⟨by decide, by decide, by decide, by decide, by rw [hidx, cp_3_1_4_10]; decide⟩

private lemma cor_3_1_num_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {α : ℕ} (hα : 1 ≤ α) (j : ℕ) :
    (24 * j + 5 * p) * p ^ (2 * α - 1) - 5 =
      24 * (p ^ (2 * α - 1) * j + 5 * ((p ^ (2 * α) - 1) / 24)) := by
  have hq := Nat.mul_div_cancel' (twentyFour_dvd_pow_two_mul_sub_one hp hp5 α)
  have hp_pow : p * p ^ (2 * α - 1) = p ^ (2 * α) := by
    rw [← pow_succ', show 2 * α - 1 + 1 = 2 * α by omega]
  have hp_ge : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ hp.pos
  have hm : (24 * j + 5 * p) * p ^ (2 * α - 1) =
      24 * (p ^ (2 * α - 1) * j) + 5 * p ^ (2 * α) := by
    calc (24 * j + 5 * p) * p ^ (2 * α - 1)
        = 24 * (p ^ (2 * α - 1) * j) + 5 * (p * p ^ (2 * α - 1)) := by ring
      _ = 24 * (p ^ (2 * α - 1) * j) + 5 * p ^ (2 * α) := by rw [hp_pow]
  omega

/-- Divisibility $24 \mid (24j + 5p) p^{2\alpha - 1} - 5$ for prime $p \ge 5$ and $1 \le \alpha$. -/
theorem twentyFour_dvd_cor_3_1_num {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {α : ℕ} (hα : 1 ≤ α)
    (j : ℕ) : 24 ∣ (24 * j + 5 * p) * p ^ (2 * α - 1) - 5 :=
  ⟨_, cor_3_1_num_eq hp hp5 hα j⟩

/-- Sharp parity congruence for $cp_{3,1,4}(p^{2\alpha} n + ((24j + 5p) p^{2\alpha - 1} - 5)/24)$
when $p \ge 5$ is prime with $p \equiv 3 \pmod{4}$, $1 \le \alpha$, and $1 \le j \le p - 1$. -/
theorem cp_3_1_4_cor_3_1_mod_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp4 : p % 4 = 3)
    {α : ℕ} (hα : 1 ≤ α) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ p - 1) (n : ℕ) :
    cp 3 1 4 (p ^ (2 * α) * n + ((24 * j + 5 * p) * p ^ (2 * α - 1) - 5) / 24) % 2 = 0 := by
  have hp_pow : p ^ (2 * α - 1) * (p * n) = p ^ (2 * α) * n := by
    rw [← mul_assoc, ← pow_succ, show 2 * α - 1 + 1 = 2 * α by omega]
  have hidx : p ^ (2 * α) * n + ((24 * j + 5 * p) * p ^ (2 * α - 1) - 5) / 24 =
      p ^ (2 * (α - 1) + 1) * (p * n + j) + 5 * ((p ^ (2 * (α - 1) + 2) - 1) / 24) := by
    rw [cor_3_1_num_eq hp hp5 hα j, Nat.mul_div_cancel_left _ (by decide),
      show 2 * (α - 1) + 1 = 2 * α - 1 by omega, show 2 * (α - 1) + 2 = 2 * α by omega,
      mul_add, hp_pow, add_assoc]
  rw [hidx]; refine mod_two_eq_zero_of_zmod2_eq_zero ?_
  have hc := congrArg (PowerSeries.coeff (p * n + j))
    (dissect_pow_two_mul_add_one_cpSeries_3_1_4_zmod2 hp hp5 hp4 (α - 1))
  rw [PowerSeries.coeff_dissect, coeff_cpSeries] at hc; rw [hc]
  refine PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ fun hdvd ↦ ?_
  have hmod := Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- Integer `[ZMOD 2]` form of `cp_3_1_4_cor_3_1_mod_two`. -/
theorem cp_3_1_4_cor_3_1_modEq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp4 : p % 4 = 3)
    {α : ℕ} (hα : 1 ≤ α) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ p - 1) (n : ℕ) :
    (cp 3 1 4 (p ^ (2 * α) * n + ((24 * j + 5 * p) * p ^ (2 * α - 1) - 5) / 24) : ℤ) ≡
      0 [ZMOD 2] :=
  int_modEq_two_zero_of_mod_two (cp_3_1_4_cor_3_1_mod_two hp hp5 hp4 hα hj1 hj2 n)

/-- Power-series dissection form of `cp_3_1_4_cor_3_1_mod_two` in `(ZMod 2)⟦X⟧`. -/
theorem dissect_cor_3_1_cpSeries_3_1_4_zmod2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp4 : p % 4 = 3)
    {α : ℕ} (hα : 1 ≤ α) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ p - 1) :
    PowerSeries.dissect (p ^ (2 * α)) (((24 * j + 5 * p) * p ^ (2 * α - 1) - 5) / 24)
      (cpSeries (ZMod 2) 3 1 4) = 0 := by
  ext n; rw [PowerSeries.coeff_dissect, coeff_cpSeries, map_zero, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero (cp_3_1_4_cor_3_1_mod_two hp hp5 hp4 hα hj1 hj2 n)

private lemma jacobiSym_101_7 : jacobiSym (24 * (4 : ℤ) + 5) 7 = -1 := by
  rw [show (24 * (4 : ℤ) + 5 : ℤ) = 101 by ring, jacobiSym.mod_left 101 7,
    show (101 : ℤ) % ((7 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) by decide,
    jacobiSym.quadratic_reciprocity (by decide : Odd 3) (by decide : Odd 7),
    jacobiSym.mod_left ((7 : ℕ) : ℤ) 3, show ((7 : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 1 by decide,
    jacobiSym.one_left]; decide

/-- Counterexample showing $\left(\frac{24j+5}{p}\right) = -1$ does not force parity vanishing even
for prime $p \ge 5$ with $p \equiv 3 \pmod{4}$: at $p = 7$, $\alpha = 0$, $n = 0$, $j = 4$,
$\left(\frac{101}{7}\right) = -1$ while $cp_{3,1,4}(4) = 1$. -/
theorem counterexample_corollary_3_2_jacobiSym :
    Nat.Prime 7 ∧ 5 ≤ 7 ∧ 7 % 4 = 3 ∧ 1 ≤ 4 ∧ 4 ≤ 7 - 1 ∧
      jacobiSym (24 * (4 : ℤ) + 5) 7 = -1 ∧
      cp 3 1 4 (7 ^ (2 * 0 + 1) * 0 + ((24 * 4 + 5) * 7 ^ (2 * 0) - 5) / 24) % 2 ≠ 0 := by
  have hidx : 7 ^ (2 * 0 + 1) * 0 + ((24 * 4 + 5) * 7 ^ (2 * 0) - 5) / 24 = 4 := by decide
  exact ⟨by decide, by decide, by decide, by decide, by decide, jacobiSym_101_7,
    by rw [hidx, cp_3_1_4_4]; decide⟩

private lemma cor_3_2_num_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (α j : ℕ) :
    (24 * j + 5) * p ^ (2 * α) - 5 = 24 * (p ^ (2 * α) * j + 5 * ((p ^ (2 * α) - 1) / 24)) := by
  have hq := Nat.mul_div_cancel' (twentyFour_dvd_pow_two_mul_sub_one hp hp5 α)
  have hp_ge : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ hp.pos
  have hm : (24 * j + 5) * p ^ (2 * α) = 24 * (p ^ (2 * α) * j) + 5 * p ^ (2 * α) := by ring
  omega

/-- Exact divisibility $24 \mid (24j + 5) p^{2\alpha} - 5$ for prime $p \ge 5$ and $\alpha, j$. -/
theorem twentyFour_dvd_cor_3_2_num {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (α j : ℕ) :
    24 ∣ (24 * j + 5) * p ^ (2 * α) - 5 :=
  ⟨_, cor_3_2_num_eq hp hp5 α j⟩

/-- Sharp inert-prime parity criterion for
$cp_{3,1,4}(p^{2\alpha+1} n + ((24j + 5) p^{2\alpha} - 5)/24)$ when $p \ge 5$ is prime with
$p \equiv 3 \pmod{4}$ and a prime $\ell \equiv 3 \pmod{4}$ divides $24(pn + j) + 5$ without
$\ell^2 \mid 24(pn + j) + 5$. -/
theorem cp_3_1_4_cor_3_2_mod_two {p ℓ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp4 : p % 4 = 3)
    (hℓ : ℓ.Prime) (hℓ4 : ℓ % 4 = 3) (α j n : ℕ)
    (hdvd : (ℓ : ℤ) ∣ 24 * ((p * n + j : ℕ) : ℤ) + 5)
    (hndvd : ¬ ((ℓ : ℤ) ^ 2 ∣ 24 * ((p * n + j : ℕ) : ℤ) + 5)) :
    cp 3 1 4 (p ^ (2 * α + 1) * n + ((24 * j + 5) * p ^ (2 * α) - 5) / 24) % 2 = 0 := by
  have hidx : p ^ (2 * α + 1) * n + ((24 * j + 5) * p ^ (2 * α) - 5) / 24 =
      p ^ (2 * α) * (p * n + j) + 5 * ((p ^ (2 * α) - 1) / 24) := by
    rw [cor_3_2_num_eq hp hp5 α j, Nat.mul_div_cancel_left _ (by decide), pow_succ]; ring
  rw [hidx]; refine mod_two_eq_zero_of_zmod2_eq_zero ?_
  have hc := congrArg (PowerSeries.coeff (p * n + j))
    (dissect_pow_two_mul_cpSeries_3_1_4_zmod2 hp hp5 hp4 α)
  rw [PowerSeries.coeff_dissect, coeff_cpSeries] at hc; rw [hc]
  exact coeff_pentagonalSeries_pow_five_eq_zero_of_inert_prime hℓ hℓ4 hdvd hndvd

/-- Integer `[ZMOD 2]` form of `cp_3_1_4_cor_3_2_mod_two`. -/
theorem cp_3_1_4_cor_3_2_modEq {p ℓ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp4 : p % 4 = 3)
    (hℓ : ℓ.Prime) (hℓ4 : ℓ % 4 = 3) (α j n : ℕ)
    (hdvd : (ℓ : ℤ) ∣ 24 * ((p * n + j : ℕ) : ℤ) + 5)
    (hndvd : ¬ ((ℓ : ℤ) ^ 2 ∣ 24 * ((p * n + j : ℕ) : ℤ) + 5)) :
    (cp 3 1 4 (p ^ (2 * α + 1) * n + ((24 * j + 5) * p ^ (2 * α) - 5) / 24) : ℤ) ≡
      0 [ZMOD 2] :=
  int_modEq_two_zero_of_mod_two (cp_3_1_4_cor_3_2_mod_two hp hp5 hp4 hℓ hℓ4 α j n hdvd hndvd)

/-- Unconditional two-prime progression parity corollary: for primes $p, \ell \ge 5$ with
$p \equiv 3 \pmod{4}$ and $\ell \equiv 3 \pmod{4}$ and $1 \le t \le \ell - 1$,
$cp_{3,1,4}(p^{2\alpha}(\ell^2 k + \ell t + 5(\ell^2 - 1)/24) + 5(p^{2\alpha} - 1)/24)$ is even. -/
theorem cp_3_1_4_two_prime_progression_mod_two {p ℓ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp4 : p % 4 = 3) (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (hℓ4 : ℓ % 4 = 3) (α k : ℕ) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ ℓ - 1) :
    cp 3 1 4 (p ^ (2 * α) * (ℓ ^ 2 * k + ℓ * t + 5 * ((ℓ ^ 2 - 1) / 24)) +
      5 * ((p ^ (2 * α) - 1) / 24)) % 2 = 0 := by
  set m := ℓ ^ 2 * k + ℓ * t + 5 * ((ℓ ^ 2 - 1) / 24)
  refine mod_two_eq_zero_of_zmod2_eq_zero ?_
  have hc := congrArg (PowerSeries.coeff m)
    (dissect_pow_two_mul_cpSeries_3_1_4_zmod2 hp hp5 hp4 α)
  rw [PowerSeries.coeff_dissect, coeff_cpSeries, ← coeff_cp_3_1_4_zmod2] at hc
  rw [hc, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero (cp_3_1_4_prime_sq_add_mod_two hℓ (by omega) hℓ4 ht1 ht2 k)

/-! ### Multi-Prime $\prod_{s=1}^l p_s^2$-Dissection -/

/-- Exact value $cp_{3,1,4}(1) = 1$. -/
theorem cp_3_1_4_1 : cp 3 1 4 1 = 1 := by rw [cp_eq_copartitionCount 3 1 4 1 (by omega)]; decide

/-- Counterexample to the literal $n$-omitted formula at `ps = []` and $n = 3$:
$cp_{3,1,4}(1) = 1$, whereas $[X^3] f(-X)^5 \equiv 0 \pmod{2}$. -/
theorem counterexample_thm_3_2_missing_n_nil :
    (∀ p ∈ ([] : List ℕ), p.Prime ∧ 5 ≤ p ∧ p % 4 = 3) ∧
      ¬ ((cp 3 1 4 ((([] : List ℕ).map (· ^ 2)).prod +
          5 * (((([] : List ℕ).map (· ^ 2)).prod - 1) / 24)) : ℤ) ≡
        PowerSeries.coeff 3 ((PowerSeries.pentagonalSeries ℤ) ^ 5) [ZMOD 2]) := by
  refine ⟨by simp, fun hmod ↦ ?_⟩
  simp only [List.map_nil, List.prod_nil, Nat.sub_self, Nat.zero_div, mul_zero, add_zero] at hmod
  rw [cp_3_1_4_1] at hmod
  have hc3 := (cp_3_1_4_modEq_coeff_pentagonalSeries_pow_five 3).symm.trans
    (cp_3_1_4_forty_nine_add_modEq (r := 3) (by decide) 0)
  exact absurd ((by simpa using hmod : (1 : ℤ) ≡ _ [ZMOD 2]).trans hc3) (by decide)

/-- Counterexample showing that for any list `ps : List ℕ`, omitting $n$ in $\prod p_s^2 \cdot n$
cannot match $[X^n] f(-X)^5 \pmod{2}$ across $n \in \{0, 3\}$. -/
theorem counterexample_thm_3_2_missing_n (ps : List ℕ) :
    ¬ (∀ n : ℕ, (cp 3 1 4 ((ps.map (· ^ 2)).prod + 5 * (((ps.map (· ^ 2)).prod - 1) / 24)) : ℤ) ≡
        PowerSeries.coeff n ((PowerSeries.pentagonalSeries ℤ) ^ 5) [ZMOD 2]) := fun hall ↦ by
  have h0 := hall 0; rw [coeff_zero_pentagonalSeries_pow_five] at h0
  have hc3 := (cp_3_1_4_modEq_coeff_pentagonalSeries_pow_five 3).symm.trans
    (cp_3_1_4_forty_nine_add_modEq (r := 3) (by decide) 0)
  exact absurd (h0.symm.trans ((hall 3).trans hc3)) (by decide)

/-- Counterexample with $n$ restored showing $p \equiv 3 \pmod{4}$ is needed on each prime in `ps`:
at `ps = [5]` and $n = 0$, $cp_{3,1,4}(5) = 2 \not\equiv 1 \pmod{2}$. -/
theorem counterexample_thm_3_2_without_mod_four :
    (∀ p ∈ ([5] : List ℕ), p.Prime ∧ 5 ≤ p) ∧
      ¬ ((cp 3 1 4 ((([5] : List ℕ).map (· ^ 2)).prod * 0 +
          5 * (((([5] : List ℕ).map (· ^ 2)).prod - 1) / 24)) : ℤ) ≡
        PowerSeries.coeff 0 ((PowerSeries.pentagonalSeries ℤ) ^ 5) [ZMOD 2]) := by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; decide
  · have hidx : (([5] : List ℕ).map (· ^ 2)).prod * 0 +
        5 * (((([5] : List ℕ).map (· ^ 2)).prod - 1) / 24) = 5 := by decide
    rw [hidx, cp_3_1_4_5, coeff_zero_pentagonalSeries_pow_five]; decide

private lemma prod_sq_pos : ∀ {ps : List ℕ}, (∀ p ∈ ps, p.Prime) → 1 ≤ (ps.map (· ^ 2)).prod
  | [], _ => by simp
  | p :: ps, hps => Nat.mul_pos (pow_pos (hps p List.mem_cons_self).pos 2)
      (prod_sq_pos fun q hq ↦ hps q (List.mem_cons_of_mem p hq))

/-- Exact divisibility $24 \mid \prod_{p \in \mathrm{ps}} p^2 - 1$ for primes $p \ge 5$. -/
theorem twentyFour_dvd_prod_sq_sub_one {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) :
    24 ∣ (ps.map (· ^ 2)).prod - 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hp5⟩ := hps p List.mem_cons_self
    have htail := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    exact ⟨_, mul_sub_one_eq_twentyFour (Nat.one_le_pow _ _ hp.pos)
      (prod_sq_pos fun q hq ↦ (htail q hq).1) (twentyFour_dvd_sq_sub_one hp hp5) (ih htail)⟩

/-- Sharp multi-prime dissection identity in `(ZMod 2)⟦X⟧` for primes $p \ge 5$,
$p \equiv 3 \pmod{4}$. -/
theorem dissect_prod_sq_cpSeries_3_1_4_zmod2 {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p ∧ p % 4 = 3) :
    PowerSeries.dissect (ps.map (· ^ 2)).prod (5 * (((ps.map (· ^ 2)).prod - 1) / 24))
        (cpSeries (ZMod 2) 3 1 4) = (PowerSeries.pentagonalSeries (ZMod 2)) ^ 5 := by
  induction ps with
  | nil => ext n; simp [coeff_cp_3_1_4_zmod2]
  | cons p ps ih =>
    obtain ⟨hp, hp5, hp4⟩ := hps p List.mem_cons_self
    have htail := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    have hpos : 1 ≤ (ps.map (· ^ 2)).prod := prod_sq_pos fun q hq ↦ (htail q hq).1
    have hdvd : 24 ∣ (ps.map (· ^ 2)).prod - 1 :=
      twentyFour_dvd_prod_sq_sub_one fun q hq ↦ ⟨(htail q hq).1, (htail q hq).2.1⟩
    have hcomp := congrArg (PowerSeries.dissect (p ^ 2) (5 * ((p ^ 2 - 1) / 24))) (ih htail)
    rw [dissect_comp, dissect_p_sq_pentagonalSeries_pow_five hp hp5 hp4,
      shift_five_succ_eq hpos (Nat.one_le_pow _ _ hp.pos) hdvd (twentyFour_dvd_sq_sub_one hp hp5),
      mul_comm (ps.map (· ^ 2)).prod (p ^ 2)] at hcomp
    simpa only [List.map_cons, List.prod_cons] using hcomp

/-- Coefficientwise integer congruence for the multi-prime dissection of $cp_{3,1,4}$. -/
theorem cp_3_1_4_prod_sq_modEq {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p ∧ p % 4 = 3)
    (n : ℕ) :
    (cp 3 1 4 ((ps.map (· ^ 2)).prod * n + 5 * (((ps.map (· ^ 2)).prod - 1) / 24)) : ℤ) ≡
      PowerSeries.coeff n ((PowerSeries.pentagonalSeries ℤ) ^ 5) [ZMOD 2] := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 2).mp ?_
  have hc := congrArg (PowerSeries.coeff n) (dissect_prod_sq_cpSeries_3_1_4_zmod2 hps)
  rw [PowerSeries.coeff_dissect, coeff_cpSeries] at hc
  rw [Int.cast_natCast, hc, cast_zmod2_coeff_pentagonalSeries_pow_five]

/-! ### Joint Non-Vacuity on $p = 7$ and $\mathrm{ps} = [7, 11]$ -/

/-- Joint non-vacuity verification on $p = 7$, $(p, \ell) = (7, 11)$, and `ps = [7, 11]`. -/
theorem nonvacuity_congruences_3_1_4 :
    cpSeries ℤ 3 1 4 * fSeries ℤ 1 one_ne_zero = fSeries ℤ 4 (by decide) * fSeries ℤ 2 (by decide) ∧
    cpSeries (ZMod 2) 3 1 4 = (PowerSeries.pentagonalSeries (ZMod 2)) ^ 5 ∧
    (∀ k : ℕ, cp 3 1 4 (49 * k + 17) % 2 = 0) ∧ (∀ k : ℕ, cp 3 1 4 (121 * k + 47) % 2 = 0) ∧
    (∀ α n : ℕ, (cp 3 1 4 (7 ^ (2 * α) * n + 5 * ((7 ^ (2 * α) - 1) / 24)) : ℤ) ≡
        PowerSeries.coeff n ((PowerSeries.pentagonalSeries ℤ) ^ 5) [ZMOD 2]) ∧
    cp 3 1 4 1774 % 2 = 0 ∧
    (∀ n : ℕ, (cp 3 1 4 (5929 * n + 1235) : ℤ) ≡
        PowerSeries.coeff n ((PowerSeries.pentagonalSeries ℤ) ^ 5) [ZMOD 2]) := by
  refine ⟨cpSeries_3_1_4_mul_fSeries_one ℤ, cpSeries_3_1_4_zmod2,
    cp_3_1_4_forty_nine_add (by decide), cp_3_1_4_one_twenty_one_add (by decide),
    cp_3_1_4_pow_two_mul_modEq (by decide) (by decide) (by decide), ?_, fun n ↦ ?_⟩
  · simpa using cp_3_1_4_cor_3_2_mod_two (p := 7) (ℓ := 11) (by decide) (by decide) (by decide)
      (by decide) (by decide) 1 1 5 (by decide) (by decide)
  · have hps : ∀ p ∈ ([7, 11] : List ℕ), p.Prime ∧ 5 ≤ p ∧ p % 4 = 3 := by
      rintro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide
    simpa using cp_3_1_4_prod_sq_modEq hps n

end Papers.arxiv_2303_13376
