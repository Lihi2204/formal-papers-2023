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

/-!
# Congruences for $cp_{5,1,6}(n)$

Formalization of the generating function, parity corollaries, and iterated prime-dissection
congruences for $(5, 1, 6)$-copartitions from Section 1 (lines `144-167`) and Section 3 (lines
`266-335`) of Yudhisthira Jamudulia, *"Congruence properties on the parity of the numbers of
$(a,b,m)$-copartitions of $n$"* (`arXiv:2303.13376v1`), under standard Lean axioms.

## Main declarations and source correspondence (`main.tex`)

* `\label{c27}` and Corollaries 1.4–1.6 (lines `144-167`): `cp_5_1_6_mod_two_of_prime_mod_three`,
  `cp_5_1_6_modEq_two_of_prime_mod_three`, `cp_5_1_6_sq_add_mod_two`, `cp_5_1_6_twenty_five_add`,
  `cp_5_1_6_twenty_five_add_modEq`, `cp_5_1_6_one_twenty_one_add`,
  `cp_5_1_6_one_twenty_one_add_modEq`.
* `\label{c17}`, `\label{c22}` (lines `273-281`): `cpSeries_5_1_6_mul_fSeries_one`,
  `cpSeries_5_1_6_eq_mul_invOfUnit`, `cpSeries_5_1_6_eq_mul_inv`, `cpSeries_5_1_6_eq_div`,
  `coeff_one_pentagonalSeries_pow_four`, `not_cp_5_1_6_modEq_pentagonalSeries_pow_four`,
  `cpSeries_5_1_6_zmod2`, `cp_5_1_6_modEq_two`, `cpSeries_5_1_6_zmod3`, `cp_5_1_6_modEq_three`,
  `cp_5_1_6_modEq_six`, `cpSeries_5_1_6_zmod6`.
* `\label{c16}`, `\label{c20}` (Theorem 3.3, lines `266-298`):
  `not_thm_3_3_mod_six`, `not_thm_3_3_mod_two_without_mod_three`,
  `not_c19_unrepaired_shift_mod_two`, `twentyFour_dvd_thm_3_3_pow_sub_one`,
  `dissect_cpSeries_5_1_6_even`, `cp_5_1_6_even_pow_modEq_two`, `dissect_cpSeries_5_1_6_odd`,
  `cp_5_1_6_odd_pow_modEq_two`.
* `\label{c23}` (Corollary 3.3, lines `300-309`): `not_cor_3_3_mod_six_and_three`,
  `not_cor_3_3_mod_two_without_mod_three`, `twentyFour_dvd_cor_3_3_num`,
  `cp_5_1_6_even_pow_progression_mod_two`, `cp_5_1_6_even_pow_progression_modEq_two`,
  `dissect_cor_3_3_cpSeries_5_1_6_zmod2`.
* `\label{c24x}` (Corollary 3.4, lines `310-320`): `not_cor_3_4_jacobiSym`,
  `twentyFour_dvd_cor_3_4_num`, `cp_5_1_6_odd_pow_progression_mod_two`,
  `cp_5_1_6_odd_pow_progression_modEq_two`, `cp_5_1_6_even_pow_inert_progression_mod_two`.
* `\label{c24}` (Theorem 3.4, lines `322-335`): `not_thm_3_4_missing_n`,
  `not_thm_3_4_without_n_and_unrestricted`, `twentyFour_dvd_thm_3_4_prod_sq_sub_one`,
  `dissect_cpSeries_5_1_6_prod_primes`, `cp_5_1_6_prod_primes_modEq_two`.

## Formalization Notes

In Section 3 of `arXiv:2303.13376v1`, equation `\label{c22}` combines $f_2 \equiv f_1^2 \pmod{2}$
and $f_3 \equiv f_1^3 \pmod{3}$ in $f_2 f_3 / f_1$ to write $f_1^4 \pmod{6}$, whereas $cp_{5,1,6}(1)
= 1$ and $[q^1] f_1^4 = -4$; the separate reductions are $f_1 f_3 \pmod{2}$, $f_1^2 f_2 \pmod{3}$,
and $3 f_1 f_3 + 4 f_1^2 f_2 \pmod{6}$. Theorem 3.3, Corollary 3.3, and Theorem 3.4 hold modulo $2$
against $f_1 f_3$ for primes $p \ge 5$ with $p \equiv 2 \pmod{3}$ (using shift
$4(p^{2\alpha+2}-1)/24$ in `\label{c19}` and restoring $n$ in `\label{c24}`), while Corollary 3.4
requires an inert-prime valuation obstruction for $x^2 + 3 y^2$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_13376

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Exact Small Values, Generating Function, and Base Modular Reductions -/

private lemma cp_5_1_6_of_count {n v : ℕ} (h : copartitionCount 5 1 6 n = v) : cp 5 1 6 n = v :=
  (cp_eq_copartitionCount 5 1 6 n (by decide)).trans h

/-- Exact value $cp_{5,1,6}(5) = 2$. -/
theorem cp_5_1_6_5 : cp 5 1 6 5 = 2 := cp_5_1_6_of_count (by decide)
/-- Exact value $cp_{5,1,6}(8) = 2$. -/
theorem cp_5_1_6_8 : cp 5 1 6 8 = 2 := cp_5_1_6_of_count (by decide)
/-- Exact value $cp_{5,1,6}(10) = 3$. -/
theorem cp_5_1_6_10 : cp 5 1 6 10 = 3 := cp_5_1_6_of_count (by decide)

private lemma dvd_one_sub_X_pow_sub_one {R : Type*} [CommRing R] {e : ℕ → ℕ}
    (he : ∀ i, i + 1 ≤ e i) :
    ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ e i) - 1 := fun d ↦
  ⟨d, fun i hi ↦ by
    rw [show (1 - (X : R⟦X⟧) ^ e i) - 1 = -((X : R⟦X⟧) ^ e i) by ring]
    exact dvd_neg.mpr (pow_dvd_pow X (le_trans (Nat.add_le_add_right hi 1) (he i)))⟩

/-- Univariate generating-function identity $\left(\sum_{n=0}^{\infty} cp_{5,1,6}(n) X^n\right)
f_1 = f_2 f_3$ in `R⟦X⟧` over any commutative ring `R`. -/
theorem cpSeries_5_1_6_mul_fSeries_one (R : Type*) [CommRing R] :
    cpSeries R 5 1 6 * fSeries R 1 one_ne_zero =
      fSeries R 2 (by decide) * fSeries R 3 (by decide) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  set Xr : R⟦X⟧ := X
  have hcp := cpSeries_mul_tprod R (a := 5) (b := 1) (m := 6) (by decide) (by decide) (by decide)
  have hodd : (∏' i : ℕ, (1 - Xr ^ (2 * i + 1))) = (∏' k : ℕ, (1 - Xr ^ (1 + 6 * k))) *
      (∏' k : ℕ, (1 - Xr ^ (3 + 6 * k))) * (∏' k : ℕ, (1 - Xr ^ (5 + 6 * k))) := by
    rw [tprod_eq_prod_range_tprod_mul_add (m := 3) (by decide)
      (dvd_one_sub_X_pow_sub_one fun i ↦ by omega)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (tprod_congr fun k ↦ by rw [show 2 * (3 * k + 0) + 1 = 1 + 6 * k by omega])
      (tprod_congr fun k ↦ by rw [show 2 * (3 * k + 1) + 1 = 3 + 6 * k by omega]))
      (tprod_congr fun k ↦ by rw [show 2 * (3 * k + 2) + 1 = 5 + 6 * k by omega])
  have hf3 : fSeries R 3 (by decide) =
      (∏' k : ℕ, (1 - Xr ^ (3 + 6 * k))) * (∏' k : ℕ, (1 - Xr ^ (5 + 1 + 6 * k))) := by
    rw [fSeries_eq_tprod R 3 (by decide), tprod_eq_prod_range_tprod_mul_add (m := 2) (by decide)
      (dvd_one_sub_X_pow_sub_one fun i ↦ by omega)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    exact congrArg₂ (· * ·)
      (tprod_congr fun k ↦ by rw [show 3 * (2 * k + 0 + 1) = 3 + 6 * k by omega])
      (tprod_congr fun k ↦ by rw [show 3 * (2 * k + 1 + 1) = 5 + 1 + 6 * k by omega])
  have hf1 : (∏' i : ℕ, (1 - Xr ^ (2 * i + 1))) * fSeries R 2 (by decide) =
      fSeries R 1 one_ne_zero := by
    rw [fSeries_def R 2, fSeries_one R]; exact tprod_one_sub_odd_mul_expand_two
  calc cpSeries R 5 1 6 * fSeries R 1 one_ne_zero
      = cpSeries R 5 1 6 * ((∏' i : ℕ, (1 - Xr ^ (2 * i + 1))) * fSeries R 2 (by decide)) := by
          rw [hf1]
    _ = (cpSeries R 5 1 6 * ((∏' k : ℕ, (1 - Xr ^ (1 + 6 * k))) *
          (∏' k : ℕ, (1 - Xr ^ (5 + 6 * k))))) *
          (∏' k : ℕ, (1 - Xr ^ (3 + 6 * k))) * fSeries R 2 (by decide) := by rw [hodd]; ring
    _ = fSeries R 2 (by decide) * ((∏' k : ℕ, (1 - Xr ^ (3 + 6 * k))) *
          (∏' k : ℕ, (1 - Xr ^ (5 + 1 + 6 * k)))) := by rw [hcp]; ring
    _ = fSeries R 2 (by decide) * fSeries R 3 (by decide) := by rw [← hf3]

/-- Unit-inverse representation `cpSeries R 5 1 6 = f_2 * f_3 * invOfUnit f_1 1` in `R⟦X⟧`. -/
theorem cpSeries_5_1_6_eq_mul_invOfUnit (R : Type*) [CommRing R] :
    cpSeries R 5 1 6 = fSeries R 2 (by decide) * fSeries R 3 (by decide) *
      invOfUnit (fSeries R 1 one_ne_zero) 1 := by
  rw [← cpSeries_5_1_6_mul_fSeries_one R, mul_assoc,
    mul_invOfUnit _ 1 (by simp [Units.val_one]), mul_one]

/-- Over a field `K`, `cpSeries K 5 1 6 = f_2 * f_3 * f_1⁻¹` in `K⟦X⟧`. -/
theorem cpSeries_5_1_6_eq_mul_inv (K : Type*) [Field K] :
    cpSeries K 5 1 6 = fSeries K 2 (by decide) * fSeries K 3 (by decide) *
      (fSeries K 1 one_ne_zero)⁻¹ :=
  (eq_mul_inv_iff_mul_eq (by simp)).mpr (cpSeries_5_1_6_mul_fSeries_one K)

/-- Quotient form $\sum_{n=0}^{\infty} cp_{5,1,6}(n) X^n = \frac{f_2 f_3}{f_1}$ over a domain. -/
theorem cpSeries_5_1_6_eq_div (R : Type*) [CommRing R] [IsDomain R] :
    algebraMap R⟦X⟧ (FractionRing R⟦X⟧) (cpSeries R 5 1 6) =
      (algebraMap R⟦X⟧ (FractionRing R⟦X⟧) (fSeries R 2 (by decide)) *
        algebraMap R⟦X⟧ (FractionRing R⟦X⟧) (fSeries R 3 (by decide))) /
      algebraMap R⟦X⟧ (FractionRing R⟦X⟧) (fSeries R 1 one_ne_zero) := by
  have hne : algebraMap R⟦X⟧ (FractionRing R⟦X⟧) (fSeries R 1 one_ne_zero) ≠ 0 :=
    ((isUnit_fSeries R 1 one_ne_zero).map (algebraMap R⟦X⟧ (FractionRing R⟦X⟧))).ne_zero
  rw [eq_div_iff hne, ← map_mul, ← map_mul, cpSeries_5_1_6_mul_fSeries_one R]

private lemma coeff_zero_f1_mul_f3 :
    coeff 0 (pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) = 1 := by
  rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_pentagonalSeries, constantCoeff_fSeries,
    mul_one]

/-- The coefficient of $X$ in `pentagonalSeries R ^ 4` equals $-4$. -/
theorem coeff_one_pentagonalSeries_pow_four (R : Type*) [CommRing R] :
    coeff 1 ((pentagonalSeries R) ^ 4) = -4 := by
  let f := pentagonalSeries R
  have hc0 : coeff 0 f = 1 := by rw [coeff_zero_eq_constantCoeff, constantCoeff_pentagonalSeries]
  have hc1 : coeff 1 f = -1 := by
    have h1 : pentagonal (1 : ℤ) = 1 := by rw [pentagonal_def]; decide
    simpa [f, h1] using coeff_pentagonalSeries_pentagonal R 1
  have hmul : ∀ g h : R⟦X⟧, coeff 1 (g * h) = coeff 0 g * coeff 1 h + coeff 1 g * coeff 0 h :=
    fun g h ↦ by rw [coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]; simp
  change coeff 1 (f ^ 4) = -4
  rw [show f ^ 4 = (f * f) * (f * f) by ring, hmul, hmul, coeff_zero_eq_constantCoeff, map_mul,
    ← coeff_zero_eq_constantCoeff, hc0, hc1]; ring

/-- Counterexample refuting $\sum_{n \ge 0} cp_{5,1,6}(n) q^n \equiv f_1^4$ modulo $6$, $3$, and
$2$ at $n = 1$ ($cp_{5,1,6}(1) = 1$ vs $[X^1] f_1^4 = -4$). -/
theorem not_cp_5_1_6_modEq_pentagonalSeries_pow_four :
    ¬ (∀ n : ℕ, (cp 5 1 6 n : ℤ) ≡ coeff n ((pentagonalSeries ℤ) ^ 4) [ZMOD 6]) ∧
    ¬ (∀ n : ℕ, (cp 5 1 6 n : ℤ) ≡ coeff n ((pentagonalSeries ℤ) ^ 4) [ZMOD 3]) ∧
    ¬ (∀ n : ℕ, (cp 5 1 6 n : ℤ) ≡ coeff n ((pentagonalSeries ℤ) ^ 4) [ZMOD 2]) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have h1 := h 1; rw [cp_5_1_6_1, coeff_one_pentagonalSeries_pow_four ℤ] at h1; revert h1; decide

private lemma coeff_modEq_of_map_eq {d : ℕ} {f g : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod d)) f =
      PowerSeries.map (Int.castRingHom (ZMod d)) g) (n : ℕ) : coeff n f ≡ coeff n g [ZMOD d] :=
  (ZMod.intCast_eq_intCast_iff _ _ d).mp (by simpa using congrArg (coeff n) h)

/-- Sharp modulo-$2$ identity `cpSeries (ZMod 2) 5 1 6 = f_1 * f_3` in `(ZMod 2)⟦X⟧`. -/
theorem cpSeries_5_1_6_zmod2 :
    cpSeries (ZMod 2) 5 1 6 = pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by decide) := by
  apply (isUnit_fSeries (ZMod 2) 1 one_ne_zero).mul_right_cancel
  have hf2 : fSeries (ZMod 2) 2 (by decide) = (pentagonalSeries (ZMod 2)) ^ 2 := by
    simpa [fSeries_one (ZMod 2)] using fSeries_two_mul_pow_zmod (k := 1) one_ne_zero 1
  rw [cpSeries_5_1_6_mul_fSeries_one, hf2, fSeries_one (ZMod 2)]; ring

/-- Coefficientwise modulo-$2$ congruence $cp_{5,1,6}(n) \equiv [X^n](f_1 f_3) \pmod{2}$. -/
theorem cp_5_1_6_modEq_two (n : ℕ) :
    (cp 5 1 6 n : ℤ) ≡ coeff n (pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) [ZMOD 2] := by
  simpa using coeff_modEq_of_map_eq (d := 2) (f := cpSeries ℤ 5 1 6) (by
    rw [map_cpSeries, cpSeries_5_1_6_zmod2, map_mul, map_pentagonalSeries, map_fSeries]) n

/-- Sharp modulo-$3$ identity `cpSeries (ZMod 3) 5 1 6 = f_1 ^ 2 * f_2` in `(ZMod 3)⟦X⟧`. -/
theorem cpSeries_5_1_6_zmod3 :
    cpSeries (ZMod 3) 5 1 6 = (pentagonalSeries (ZMod 3)) ^ 2 * fSeries (ZMod 3) 2 (by decide) := by
  apply (isUnit_fSeries (ZMod 3) 1 one_ne_zero).mul_right_cancel
  have hf3 : fSeries (ZMod 3) 3 (by decide) = (pentagonalSeries (ZMod 3)) ^ 3 := by
    simpa [fSeries_one (ZMod 3)] using fSeries_three_mul_pow_zmod (k := 1) one_ne_zero 1
  rw [cpSeries_5_1_6_mul_fSeries_one, hf3, fSeries_one (ZMod 3)]; ring

/-- Coefficientwise modulo-$3$ congruence $cp_{5,1,6}(n) \equiv [X^n](f_1^2 f_2) \pmod{3}$. -/
theorem cp_5_1_6_modEq_three (n : ℕ) :
    (cp 5 1 6 n : ℤ) ≡ coeff n ((pentagonalSeries ℤ) ^ 2 * fSeries ℤ 2 (by decide)) [ZMOD 3] := by
  simpa using coeff_modEq_of_map_eq (d := 3) (f := cpSeries ℤ 5 1 6) (by
    rw [map_cpSeries, cpSeries_5_1_6_zmod3, map_mul, map_pow, map_pentagonalSeries, map_fSeries]) n

/-- Sharp modulo-$6$ CRT congruence
$cp_{5,1,6}(n) \equiv [X^n](3 f_1 f_3 + 4 f_1^2 f_2) \pmod{6}$. -/
theorem cp_5_1_6_modEq_six (n : ℕ) :
    (cp 5 1 6 n : ℤ) ≡ coeff n (3 * (pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) +
      4 * ((pentagonalSeries ℤ) ^ 2 * fSeries ℤ 2 (by decide))) [ZMOD 6] := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp (cp_5_1_6_modEq_two n)
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp (cp_5_1_6_modEq_three n)
  rw [map_add, show (3 : ℤ⟦X⟧) = C 3 from rfl, show (4 : ℤ⟦X⟧) = C 4 from rfl,
    coeff_C_mul, coeff_C_mul, Int.modEq_iff_dvd]
  exact ⟨(cp 5 1 6 n : ℤ) + u + 2 * v, by linarith⟩

/-- Sharp modulo-$6$ identity `cpSeries (ZMod 6) 5 1 6 = 3 f_1 f_3 + 4 f_1^2 f_2`
in `(ZMod 6)⟦X⟧`. -/
theorem cpSeries_5_1_6_zmod6 :
    cpSeries (ZMod 6) 5 1 6 = 3 * (pentagonalSeries (ZMod 6) * fSeries (ZMod 6) 3 (by decide)) +
      4 * ((pentagonalSeries (ZMod 6)) ^ 2 * fSeries (ZMod 6) 2 (by decide)) := by
  ext n; have h := (ZMod.intCast_eq_intCast_iff _ _ 6).mpr (cp_5_1_6_modEq_six n)
  have hmap : PowerSeries.map (Int.castRingHom (ZMod 6))
      (3 * (pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) +
        4 * ((pentagonalSeries ℤ) ^ 2 * fSeries ℤ 2 (by decide))) =
      3 * (pentagonalSeries (ZMod 6) * fSeries (ZMod 6) 3 (by decide)) +
        4 * ((pentagonalSeries (ZMod 6)) ^ 2 * fSeries (ZMod 6) 2 (by decide)) := by
    simp [map_ofNat, map_pentagonalSeries, map_fSeries]
  rw [coeff_cpSeries, ← hmap, coeff_map]; simpa using h

/-! ### Parity Corollaries Modulo $p^2$ ($p \equiv 2 \pmod{3}$) -/

private lemma five_le_of_prime_gt_two_mod_three {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hp3 : p % 3 = 2) : 5 ≤ p := by
  by_contra hlt; rcases (show p = 3 ∨ p = 4 by omega) with rfl | rfl
  · omega
  · exact absurd hp (by decide)

private lemma int_modEq_two_of_mod_eq_zero {m : ℕ} (h : m % 2 = 0) : (m : ℤ) ≡ 0 [ZMOD 2] := by
  rw [Int.modEq_zero_iff_dvd]; exact_mod_cast Nat.dvd_of_mod_eq_zero h

/-- For prime $p > 2$ with $p \equiv 2 \pmod{3}$, $6\delta \equiv 1 \pmod{p^2}$,
$1 \le t \le p - 1$, and $n = p^2 k + p t - \delta$, $cp_{5,1,6}(n)$ is even. -/
theorem cp_5_1_6_mod_two_of_prime_mod_three {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hp3 : p % 3 = 2) {δ : ℤ} (hδ : 6 * δ ≡ 1 [ZMOD (p : ℤ) ^ 2]) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ p - 1) (k n : ℕ) (hn : (n : ℤ) = (p : ℤ) ^ 2 * k + (p : ℤ) * t - δ) :
    cp 5 1 6 n % 2 = 0 := by
  have hp5 : 5 ≤ p := five_le_of_prime_gt_two_mod_three hp hp2 hp3
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hδ.symm
  have h24 : 24 * (n : ℤ) + 4 = (p : ℤ) ^ 2 * (24 * (k : ℤ) - 4 * c) + 24 * (p : ℤ) * t := by
    linarith
  have hdvd : (p : ℤ) ∣ 24 * (n : ℤ) + 4 :=
    ⟨(p : ℤ) * (24 * (k : ℤ) - 4 * c) + 24 * (t : ℤ), by linarith⟩
  have hndvd : ¬ ((p : ℤ) ^ 2 ∣ 24 * (n : ℤ) + 4) := by
    intro hsq; rw [h24] at hsq
    have hpt := (dvd_add_right (dvd_mul_right ((p : ℤ) ^ 2) _)).mp hsq
    rw [sq, show 24 * (p : ℤ) * (t : ℤ) = (p : ℤ) * (24 * (t : ℤ)) by ring] at hpt
    have hp_nat : p ∣ 24 * t := by
      exact_mod_cast (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hpt
    rcases hp.dvd_mul.mp hp_nat with h24p | htp
    · have := Nat.le_of_dvd (by decide) h24p; interval_cases p <;> omega
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) htp
  have hc0 : (cp 5 1 6 n : ZMod 2) = 0 := by
    rw [← coeff_cpSeries, cpSeries_5_1_6_zmod2]
    exact coeff_f1_mul_f3_eq_zero_of_inert_prime hp (by omega) hp3 hdvd hndvd
  exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff (cp 5 1 6 n) 2).mp hc0)

/-- Integer modular-congruence form of `cp_5_1_6_mod_two_of_prime_mod_three`. -/
theorem cp_5_1_6_modEq_two_of_prime_mod_three {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hp3 : p % 3 = 2) {δ : ℤ} (hδ : 6 * δ ≡ 1 [ZMOD (p : ℤ) ^ 2]) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ p - 1) (k n : ℕ) (hn : (n : ℤ) = (p : ℤ) ^ 2 * k + (p : ℤ) * t - δ) :
    (cp 5 1 6 n : ℤ) ≡ 0 [ZMOD 2] :=
  int_modEq_two_of_mod_eq_zero (cp_5_1_6_mod_two_of_prime_mod_three hp hp2 hp3 hδ ht1 ht2 k n hn)

/-- Canonical specialization using $-\delta = (p^2 - 1)/6$: for prime $p > 2$ with
$p \equiv 2 \pmod{3}$ and $1 \le t \le p - 1$, $cp_{5,1,6}(p^2 k + p t + (p^2 - 1)/6)$ is even. -/
theorem cp_5_1_6_sq_add_mod_two {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp3 : p % 3 = 2)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ p - 1) (k : ℕ) :
    cp 5 1 6 (p ^ 2 * k + p * t + (p ^ 2 - 1) / 6) % 2 = 0 := by
  have hp5 : 5 ≤ p := five_le_of_prime_gt_two_mod_three hp hp2 hp3
  obtain ⟨q, hq⟩ := twentyFour_dvd_sq_sub_one hp hp5
  have hdiv6 : 6 * ((p ^ 2 - 1) / 6) = p ^ 2 - 1 := Nat.mul_div_cancel' ⟨4 * q, by omega⟩
  have h1 : 1 ≤ p ^ 2 := by nlinarith
  have hδ : 6 * (-(((p ^ 2 - 1) / 6 : ℕ) : ℤ)) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
    have hcast : ((6 * ((p ^ 2 - 1) / 6) : ℕ) : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) :=
      congrArg Nat.cast hdiv6
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hcast
    exact Int.modEq_iff_dvd.mpr ⟨1, by linarith⟩
  exact cp_5_1_6_mod_two_of_prime_mod_three hp hp2 hp3 hδ ht1 ht2 k _ (by push_cast; ring)

/-- For $r \in \{9, 14, 19, 24\}$ and every $k \in \mathbb{N}$, $cp_{5,1,6}(25k + r)$ is even. -/
theorem cp_5_1_6_twenty_five_add {r : ℕ} (hr : r ∈ ({9, 14, 19, 24} : Finset ℕ)) (k : ℕ) :
    cp 5 1 6 (25 * k + r) % 2 = 0 := by
  have ht : 1 ≤ (r - 4) / 5 ∧ (r - 4) / 5 ≤ 4 ∧
      25 * k + r = 5 ^ 2 * k + 5 * ((r - 4) / 5) + (5 ^ 2 - 1) / 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> omega
  rw [ht.2.2]
  exact cp_5_1_6_sq_add_mod_two (p := 5) (by decide) (by decide) (by decide) ht.1 ht.2.1 k

/-- Integer modular-congruence form of `cp_5_1_6_twenty_five_add`. -/
theorem cp_5_1_6_twenty_five_add_modEq {r : ℕ} (hr : r ∈ ({9, 14, 19, 24} : Finset ℕ)) (k : ℕ) :
    (cp 5 1 6 (25 * k + r) : ℤ) ≡ 0 [ZMOD 2] :=
  int_modEq_two_of_mod_eq_zero (cp_5_1_6_twenty_five_add hr k)

/-- For $r \in \{9, 31, 42, 53, 64, 75, 86, 97, 108, 119\}$ and $k \in \mathbb{N}$,
$cp_{5,1,6}(121k + r)$ is even. -/
theorem cp_5_1_6_one_twenty_one_add {r : ℕ}
    (hr : r ∈ ({9, 31, 42, 53, 64, 75, 86, 97, 108, 119} : Finset ℕ)) (k : ℕ) :
    cp 5 1 6 (121 * k + r) % 2 = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | hr'
  · exact cp_5_1_6_mod_two_of_prime_mod_three (p := 11) (by decide) (by decide) (by decide)
      (δ := 101) (by decide) (t := 10) (by decide) (by decide) k _ (by push_cast; ring)
  · have ht : 1 ≤ (r - 20) / 11 ∧ (r - 20) / 11 ≤ 10 ∧
        121 * k + r = 11 ^ 2 * k + 11 * ((r - 20) / 11) + (11 ^ 2 - 1) / 6 := by
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [ht.2.2]
    exact cp_5_1_6_sq_add_mod_two (p := 11) (by decide) (by decide) (by decide) ht.1 ht.2.1 k

/-- Integer modular-congruence form of `cp_5_1_6_one_twenty_one_add`. -/
theorem cp_5_1_6_one_twenty_one_add_modEq {r : ℕ}
    (hr : r ∈ ({9, 31, 42, 53, 64, 75, 86, 97, 108, 119} : Finset ℕ)) (k : ℕ) :
    (cp 5 1 6 (121 * k + r) : ℤ) ≡ 0 [ZMOD 2] :=
  int_modEq_two_of_mod_eq_zero (cp_5_1_6_one_twenty_one_add hr k)

/-! ### Iterated Prime-Power Dissections of $cp_{5,1,6}$ -/

private lemma dissect_one_zero {R : Type*} [Semiring R] (f : R⟦X⟧) : dissect 1 0 f = f := by
  ext n; simp [coeff_dissect]

private lemma dissect_comp {R : Type*} [Semiring R] (m₁ r₁ m₂ r₂ : ℕ) (f : R⟦X⟧) :
    dissect m₂ r₂ (dissect m₁ r₁ f) = dissect (m₁ * m₂) (m₁ * r₂ + r₁) f := by
  ext n; simp only [coeff_dissect]
  rw [show m₁ * (m₂ * n + r₂) + r₁ = m₁ * m₂ * n + (m₁ * r₂ + r₁) by ring]

private lemma mul_sub_one_twentyFour {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hd₁ : 24 ∣ M₁ - 1) (hd₂ : 24 ∣ M₂ - 1) :
    (24 ∣ M₁ * M₂ - 1) ∧
      4 * ((M₁ * M₂ - 1) / 24) = M₁ * (4 * ((M₂ - 1) / 24)) + 4 * ((M₁ - 1) / 24) := by
  obtain ⟨q₁, hq₁⟩ := hd₁; obtain ⟨q₂, hq₂⟩ := hd₂
  have heq₁ : M₁ = 24 * q₁ + 1 := by omega
  have heq₂ : M₂ = 24 * q₂ + 1 := by omega
  have hprod : M₁ * M₂ - 1 = 24 * (24 * q₁ * q₂ + q₁ + q₂) := by
    rw [heq₁, heq₂]
    have : (24 * q₁ + 1) * (24 * q₂ + 1) = 24 * (24 * q₁ * q₂ + q₁ + q₂) + 1 := by ring
    omega
  refine ⟨⟨24 * q₁ * q₂ + q₁ + q₂, hprod⟩, ?_⟩
  rw [hprod, hq₁, hq₂, Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide), heq₁]; ring

/-- Counterexample showing modulo-$6$ dissection against $f(-q)^4$ fails at $p = 5, \alpha = 0,
n = 1$. -/
theorem not_thm_3_3_mod_six :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p % 3 = 2 ∧ ∃ α n : ℕ,
      ¬ ((cp 5 1 6 (p ^ (2 * α) * n + 4 * ((p ^ (2 * α) - 1) / 24)) : ℤ) ≡
        coeff n ((pentagonalSeries ℤ) ^ 4) [ZMOD 6]) := by
  refine ⟨5, by decide, by decide, by decide, 0, 1, ?_⟩
  simp only [mul_zero, pow_zero, one_mul, tsub_self, Nat.zero_div, add_zero, cp_5_1_6_1,
    coeff_one_pentagonalSeries_pow_four]; decide

/-- Counterexample showing modulo-$2$ dissection against $f_1 f_3$ fails without
$p \equiv 2 \pmod{3}$ at $p = 7, \alpha = 1, n = 0$ ($cp_{5,1,6}(8) = 2$ vs
$[X^0](f_1 f_3) = 1$). -/
theorem not_thm_3_3_mod_two_without_mod_three :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ ∃ α n : ℕ,
      ¬ ((cp 5 1 6 (p ^ (2 * α) * n + 4 * ((p ^ (2 * α) - 1) / 24)) : ℤ) ≡
        coeff n (pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) [ZMOD 2]) := by
  refine ⟨7, by decide, by decide, 1, 0, ?_⟩
  have h8 : (7 : ℕ) ^ (2 * 1) * 0 + 4 * ((7 ^ (2 * 1) - 1) / 24) = 8 := by decide
  rw [h8, cp_5_1_6_8, coeff_zero_f1_mul_f3]; decide

/-- For prime $p \ge 5$ with $p \equiv 2 \pmod{3}$, $24 \nmid 4(p^{2\alpha+1} - 1)$, and at
$p = 5, \alpha = 0, n = 2$, truncated division gives $cp_{5,1,6}(10) = 3 \not\equiv 0 \pmod{2}$. -/
theorem not_c19_unrepaired_shift_mod_two :
    (∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 2 → ∀ α : ℕ, ¬ (24 ∣ 4 * (p ^ (2 * α + 1) - 1))) ∧
    cp 5 1 6 (5 ^ (2 * 0 + 1) * 2 + 4 * ((5 ^ (2 * 0 + 1) - 1) / 24)) % 2 ≠
      (coeff 2 (expand 5 (by decide)
        (pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by decide)))).val := by
  refine ⟨fun p _ hp5 hp3 α hdvd ↦ ?_, ?_⟩
  · have h3 : 3 ∣ 4 * (p ^ (2 * α + 1) - 1) := dvd_trans (by decide : 3 ∣ 24) hdvd
    have hp3_pow : p ^ (2 * α + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show (p ^ 2) % 3 = 1 by
        rw [sq, Nat.mul_mod, hp3], one_pow]; omega
    have := Nat.one_le_pow (2 * α + 1) p (by omega); omega
  · have hidx : 5 ^ (2 * 0 + 1) * 2 + 4 * ((5 ^ (2 * 0 + 1) - 1) / 24) = 10 := by decide
    rw [hidx, cp_5_1_6_10, coeff_expand_of_not_dvd 5 (by decide) _ (by decide)]; decide

/-- For any prime $p \ge 5$ and $\alpha \in \mathbb{N}$, $24 \mid p^{2\alpha} - 1$. -/
theorem twentyFour_dvd_thm_3_3_pow_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (α : ℕ) :
    24 ∣ p ^ (2 * α) - 1 := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [Nat.mul_succ, pow_add]
    exact (mul_sub_one_twentyFour (Nat.one_le_pow _ _ hp.pos) (Nat.one_le_pow _ _ hp.pos) ih
      (twentyFour_dvd_sq_sub_one hp hp5)).1

/-- Sharp modulo-$2$ repair of the $p^{2\alpha}$-dissection: for prime $p \ge 5$ with
$p \equiv 2 \pmod{3}$, the $(p^{2\alpha}, 4(p^{2\alpha}-1)/24)$-dissection of
`cpSeries (ZMod 2) 5 1 6` equals $f_1 f_3$. -/
theorem dissect_cpSeries_5_1_6_even {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2)
    (α : ℕ) :
    dissect (p ^ (2 * α)) (4 * ((p ^ (2 * α) - 1) / 24)) (cpSeries (ZMod 2) 5 1 6) =
      pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by decide) := by
  induction α with
  | zero => simpa [dissect_one_zero] using cpSeries_5_1_6_zmod2
  | succ α ih =>
    have hshift := (mul_sub_one_twentyFour (Nat.one_le_pow _ _ hp.pos) (Nat.one_le_pow _ _ hp.pos)
      (twentyFour_dvd_thm_3_3_pow_sub_one hp hp5 α) (twentyFour_dvd_sq_sub_one hp hp5)).2
    rw [Nat.mul_succ, pow_add, hshift, ← dissect_comp, ih]; exact dissect_p_sq_f1_mul_f3 hp hp5 hp3

/-- Coefficientwise modulo-$2$ congruence for $cp_{5,1,6}(p^{2\alpha} n + 4(p^{2\alpha}-1)/24)$
when $p \ge 5$ is prime with $p \equiv 2 \pmod{3}$. -/
theorem cp_5_1_6_even_pow_modEq_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2)
    (α n : ℕ) :
    (cp 5 1 6 (p ^ (2 * α) * n + 4 * ((p ^ (2 * α) - 1) / 24)) : ℤ) ≡
      coeff n (pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) [ZMOD 2] := by
  have h := coeff_modEq_of_map_eq (d := 2)
    (f := dissect (p ^ (2 * α)) (4 * ((p ^ (2 * α) - 1) / 24)) (cpSeries ℤ 5 1 6))
    (g := pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) (by
      rw [← dissect_map, map_cpSeries, dissect_cpSeries_5_1_6_even hp hp5 hp3 α, map_mul,
        map_pentagonalSeries, map_fSeries]) n
  rwa [coeff_dissect, coeff_cpSeries] at h

/-- Sharp modulo-$2$ odd-power dissection with repaired shift $4(p^{2\alpha+2}-1)/24$: for prime
$p \ge 5$ with $p \equiv 2 \pmod{3}$, this dissection of `cpSeries (ZMod 2) 5 1 6` equals
$f(-q^p) f(-q^{3p})$. -/
theorem dissect_cpSeries_5_1_6_odd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2)
    (α : ℕ) :
    dissect (p ^ (2 * α + 1)) (4 * ((p ^ (2 * α + 2) - 1) / 24)) (cpSeries (ZMod 2) 5 1 6) =
      expand p hp.ne_zero (pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by decide)) := by
  have hshift := (mul_sub_one_twentyFour (Nat.one_le_pow _ _ hp.pos) (Nat.one_le_pow _ _ hp.pos)
    (twentyFour_dvd_thm_3_3_pow_sub_one hp hp5 α) (twentyFour_dvd_sq_sub_one hp hp5)).2
  rw [pow_add p (2 * α) 1, pow_one, pow_add p (2 * α) 2, hshift, ← dissect_comp,
    dissect_cpSeries_5_1_6_even hp hp5 hp3 α]
  exact dissect_p_f1_mul_f3 hp hp5 hp3

/-- Coefficientwise modulo-$2$ congruence corresponding to `dissect_cpSeries_5_1_6_odd`. -/
theorem cp_5_1_6_odd_pow_modEq_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 3 = 2)
    (α n : ℕ) :
    (cp 5 1 6 (p ^ (2 * α + 1) * n + 4 * ((p ^ (2 * α + 2) - 1) / 24)) : ℤ) ≡
      coeff n (expand p hp.ne_zero (pentagonalSeries ℤ * fSeries ℤ 3 (by decide))) [ZMOD 2] := by
  have h := coeff_modEq_of_map_eq (d := 2)
    (f := dissect (p ^ (2 * α + 1)) (4 * ((p ^ (2 * α + 2) - 1) / 24)) (cpSeries ℤ 5 1 6))
    (g := expand p hp.ne_zero (pentagonalSeries ℤ * fSeries ℤ 3 (by decide))) (by
      rw [← dissect_map, map_cpSeries, dissect_cpSeries_5_1_6_odd hp hp5 hp3 α, map_expand]
      congr 1; rw [map_mul, map_pentagonalSeries, map_fSeries]) n
  rwa [coeff_dissect, coeff_cpSeries] at h

/-! ### Arithmetic-Progression Vanishing Modulo $2$ and Counterexamples -/

/-- Counterexample refuting modulo-$6$ and modulo-$3$ vanishing in the $p^{2\alpha}$ progression at
$p = 5, \alpha = 1, j = 1, n = 0$ ($cp_{5,1,6}(9) = 2$). -/
theorem not_cor_3_3_mod_six_and_three :
    cp 5 1 6 (5 ^ (2 * 1) * 0 + ((24 * 1 + 4 * 5) * 5 ^ (2 * 1 - 1) - 4) / 24) % 6 ≠ 0 ∧
    cp 5 1 6 (5 ^ (2 * 1) * 0 + ((24 * 1 + 4 * 5) * 5 ^ (2 * 1 - 1) - 4) / 24) % 3 ≠ 0 := by
  have h9 : 5 ^ (2 * 1) * 0 + ((24 * 1 + 4 * 5) * 5 ^ (2 * 1 - 1) - 4) / 24 = 9 := by decide
  rw [h9, cp_5_1_6_9]; decide

/-- Counterexample refuting modulo-$2$ vanishing in the $p^{2\alpha}$ progression without
$p \equiv 2 \pmod{3}$ at $p = 7, \alpha = 1, j = 1, n = 0$ ($cp_{5,1,6}(15) = 5$). -/
theorem not_cor_3_3_mod_two_without_mod_three :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ ∃ α j n : ℕ, 1 ≤ α ∧ 1 ≤ j ∧ j ≤ p - 1 ∧
      cp 5 1 6 (p ^ (2 * α) * n + ((24 * j + 4 * p) * p ^ (2 * α - 1) - 4) / 24) % 2 ≠ 0 := by
  refine ⟨7, by decide, by decide, 1, 1, 0, by decide, by decide, by decide, ?_⟩
  have h15 : 7 ^ (2 * 1) * 0 + ((24 * 1 + 4 * 7) * 7 ^ (2 * 1 - 1) - 4) / 24 = 15 := by decide
  rw [h15, cp_5_1_6_15]; decide

/-- Exact divisibility $24 \mid (24j + 4p) p^{2\alpha-1} - 4$ and odd-step index identity for
prime $p \ge 5$, $\alpha \ge 1$, and $j, n \in \mathbb{N}$. -/
theorem twentyFour_dvd_cor_3_3_num {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {α : ℕ} (hα : 1 ≤ α)
    (j n : ℕ) : (24 ∣ (24 * j + 4 * p) * p ^ (2 * α - 1) - 4) ∧
      p ^ (2 * α) * n + ((24 * j + 4 * p) * p ^ (2 * α - 1) - 4) / 24 =
        p ^ (2 * (α - 1) + 1) * (p * n + j) + 4 * ((p ^ (2 * (α - 1) + 2) - 1) / 24) := by
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_le' hα
  obtain ⟨q, hq⟩ := twentyFour_dvd_thm_3_3_pow_sub_one hp hp5 (β + 1)
  have hp_eq : p ^ (2 * (β + 1)) = 24 * q + 1 := by
    have := Nat.one_le_pow (2 * (β + 1)) p hp.pos; omega
  have hp_pow : p * p ^ (2 * β + 1) = p ^ (2 * (β + 1)) := by
    rw [← pow_succ', show 2 * β + 1 + 1 = 2 * (β + 1) by omega]
  have hnum : (24 * j + 4 * p) * p ^ (2 * β + 1) - 4 = 24 * (p ^ (2 * β + 1) * j + 4 * q) := by
    have h1 : (24 * j + 4 * p) * p ^ (2 * β + 1) =
        24 * (p ^ (2 * β + 1) * j) + 4 * (p * p ^ (2 * β + 1)) := by ring
    rw [h1, hp_pow, hp_eq]
    have : 24 * (p ^ (2 * β + 1) * j) + 4 * (24 * q + 1) =
        24 * (p ^ (2 * β + 1) * j + 4 * q) + 4 := by ring
    omega
  rw [show 2 * (β + 1) - 1 = 2 * β + 1 by omega, Nat.add_sub_cancel,
    show 2 * β + 2 = 2 * (β + 1) by omega]
  refine ⟨⟨p ^ (2 * β + 1) * j + 4 * q, hnum⟩, ?_⟩
  rw [hnum, hq, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
    ← hp_pow]; ring

/-- Sharp modulo-$2$ repair of the $p^{2\alpha}$ progression: for prime $p \ge 5$ with
$p \equiv 2 \pmod{3}$, $\alpha \ge 1$, and $1 \le j \le p - 1$,
$cp_{5,1,6}(p^{2\alpha} n + ((24j + 4p) p^{2\alpha-1} - 4)/24)$ is even. -/
theorem cp_5_1_6_even_pow_progression_mod_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) {α : ℕ} (hα : 1 ≤ α) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ p - 1) (n : ℕ) :
    cp 5 1 6 (p ^ (2 * α) * n + ((24 * j + 4 * p) * p ^ (2 * α - 1) - 4) / 24) % 2 = 0 := by
  rw [(twentyFour_dvd_cor_3_3_num hp hp5 hα j n).2]
  have hndvd : ¬ (p ∣ p * n + j) := by
    rw [Nat.dvd_add_right (dvd_mul_right p n)]; exact Nat.not_dvd_of_pos_of_lt hj1 (by omega)
  have h := congrArg (coeff (p * n + j)) (dissect_cpSeries_5_1_6_odd hp hp5 hp3 (α - 1))
  rw [coeff_dissect, coeff_cpSeries, coeff_expand_of_not_dvd p hp.ne_zero _ hndvd] at h
  exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ 2).mp h)

/-- Integer modular-congruence form of `cp_5_1_6_even_pow_progression_mod_two`. -/
theorem cp_5_1_6_even_pow_progression_modEq_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) {α : ℕ} (hα : 1 ≤ α) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ p - 1) (n : ℕ) :
    (cp 5 1 6 (p ^ (2 * α) * n + ((24 * j + 4 * p) * p ^ (2 * α - 1) - 4) / 24) : ℤ) ≡
      0 [ZMOD 2] :=
  int_modEq_two_of_mod_eq_zero (cp_5_1_6_even_pow_progression_mod_two hp hp5 hp3 hα hj1 hj2 n)

/-- Dissection form of `cp_5_1_6_even_pow_progression_mod_two` in `(ZMod 2)⟦X⟧`. -/
theorem dissect_cor_3_3_cpSeries_5_1_6_zmod2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) {α : ℕ} (hα : 1 ≤ α) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ p - 1) :
    dissect (p ^ (2 * α)) (((24 * j + 4 * p) * p ^ (2 * α - 1) - 4) / 24)
      (cpSeries (ZMod 2) 5 1 6) = 0 := by
  ext n; rw [coeff_dissect, coeff_cpSeries, map_zero, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero (cp_5_1_6_even_pow_progression_mod_two hp hp5 hp3 hα hj1 hj2 n)

/-- Counterexample refuting $\left(\frac{24j+4}{p}\right) = -1$ modulo $6$, $3$, and $2$ even at
$p = 5 \equiv 2 \pmod{3}$, $\alpha = 0, n = 0, j = 2$ ($cp_{5,1,6}(2) = 1$). -/
theorem not_cor_3_4_jacobiSym :
    let p : ℕ := 5; let α : ℕ := 0; let n : ℕ := 0; let j : ℕ := 2
    p.Prime ∧ 5 ≤ p ∧ p % 3 = 2 ∧ 1 ≤ j ∧ j ≤ p - 1 ∧ jacobiSym (24 * (j : ℤ) + 4) p = -1 ∧
      cp 5 1 6 (p ^ (2 * α + 1) * n + ((24 * j + 4) * p ^ (2 * α) - 4) / 24) % 6 ≠ 0 ∧
      cp 5 1 6 (p ^ (2 * α + 1) * n + ((24 * j + 4) * p ^ (2 * α) - 4) / 24) % 3 ≠ 0 ∧
      cp 5 1 6 (p ^ (2 * α + 1) * n + ((24 * j + 4) * p ^ (2 * α) - 4) / 24) % 2 ≠ 0 := by
  dsimp only; have h2 : 5 ^ (2 * 0 + 1) * 0 + ((24 * 2 + 4) * 5 ^ (2 * 0) - 4) / 24 = 2 := by decide
  have hj : jacobiSym (24 * ((2 : ℕ) : ℤ) + 4) 5 = -1 := by
    rw [jacobiSym.mod_left, show (24 * ((2 : ℕ) : ℤ) + 4) % (5 : ℕ) = 2 by decide,
      jacobiSym.at_two (by decide : Odd 5)]; decide
  rw [h2, cp_5_1_6_2]
  exact ⟨by decide, by decide, by decide, by decide, by decide, hj, by decide, by decide, by decide⟩

/-- Divisibility $24 \mid (24j + 4) p^{2\alpha} - 4$ and index identity for prime $p \ge 5$. -/
theorem twentyFour_dvd_cor_3_4_num {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (α j n : ℕ) :
    (24 ∣ (24 * j + 4) * p ^ (2 * α) - 4) ∧
      p ^ (2 * α + 1) * n + ((24 * j + 4) * p ^ (2 * α) - 4) / 24 =
        p ^ (2 * α) * (p * n + j) + 4 * ((p ^ (2 * α) - 1) / 24) := by
  obtain ⟨q, hq⟩ := twentyFour_dvd_thm_3_3_pow_sub_one hp hp5 α
  have hp_eq : p ^ (2 * α) = 24 * q + 1 := by have := Nat.one_le_pow (2 * α) p hp.pos; omega
  have hnum : (24 * j + 4) * p ^ (2 * α) - 4 = 24 * (p ^ (2 * α) * j + 4 * q) := by
    have hmul : (24 * j + 4) * p ^ (2 * α) = 24 * (p ^ (2 * α) * j) + 4 * p ^ (2 * α) := by ring
    rw [hmul, hp_eq]
    have : 24 * (p ^ (2 * α) * j) + 4 * (24 * q + 1) =
        24 * (p ^ (2 * α) * j + 4 * q) + 4 := by ring
    omega
  refine ⟨⟨p ^ (2 * α) * j + 4 * q, hnum⟩, ?_⟩
  rw [hnum, hq, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
    pow_succ]; ring

/-- Sharp modulo-$2$ repair of the $p^{2\alpha+1}$ congruence: for prime $p \ge 5$ with
$p \equiv 2 \pmod{3}$, if an odd prime $\ell \equiv 2 \pmod{3}$ divides $24(pn + j) + 4$ without
$\ell^2 \mid 24(pn + j) + 4$, then $cp_{5,1,6}(p^{2\alpha+1} n + ((24j + 4) p^{2\alpha} - 4)/24)$
is even. -/
theorem cp_5_1_6_odd_pow_progression_mod_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (α j n : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ % 3 = 2)
    (hdvd : (ℓ : ℤ) ∣ 24 * ((p * n + j : ℕ) : ℤ) + 4)
    (hndvd : ¬ ((ℓ : ℤ) ^ 2 ∣ 24 * ((p * n + j : ℕ) : ℤ) + 4)) :
    cp 5 1 6 (p ^ (2 * α + 1) * n + ((24 * j + 4) * p ^ (2 * α) - 4) / 24) % 2 = 0 := by
  rw [(twentyFour_dvd_cor_3_4_num hp hp5 α j n).2]
  have h := congrArg (coeff (p * n + j)) (dissect_cpSeries_5_1_6_even hp hp5 hp3 α)
  rw [coeff_dissect, coeff_cpSeries,
    coeff_f1_mul_f3_eq_zero_of_inert_prime hℓ hℓ2 hℓ3 hdvd hndvd] at h
  exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ 2).mp h)

/-- Integer modular-congruence form of `cp_5_1_6_odd_pow_progression_mod_two`. -/
theorem cp_5_1_6_odd_pow_progression_modEq_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (α j n : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ % 3 = 2)
    (hdvd : (ℓ : ℤ) ∣ 24 * ((p * n + j : ℕ) : ℤ) + 4)
    (hndvd : ¬ ((ℓ : ℤ) ^ 2 ∣ 24 * ((p * n + j : ℕ) : ℤ) + 4)) :
    (cp 5 1 6 (p ^ (2 * α + 1) * n + ((24 * j + 4) * p ^ (2 * α) - 4) / 24) : ℤ) ≡ 0 [ZMOD 2] :=
  int_modEq_two_of_mod_eq_zero
    (cp_5_1_6_odd_pow_progression_mod_two hp hp5 hp3 α j n hℓ hℓ2 hℓ3 hdvd hndvd)

/-- Unconditional two-prime progression: for primes $p, \ell \ge 5$ with $p, \ell \equiv 2 \pmod{3}$
and $1 \le t \le \ell - 1$, $cp_{5,1,6}(p^{2\alpha}(\ell^2 k + \ell t + (\ell^2 - 1)/6) +
4(p^{2\alpha}-1)/24)$ is even. -/
theorem cp_5_1_6_even_pow_inert_progression_mod_two {p ℓ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (hℓ3 : ℓ % 3 = 2) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ ℓ - 1) (α k : ℕ) :
    cp 5 1 6 (p ^ (2 * α) * (ℓ ^ 2 * k + ℓ * t + (ℓ ^ 2 - 1) / 6) +
      4 * ((p ^ (2 * α) - 1) / 24)) % 2 = 0 := by
  set m := ℓ ^ 2 * k + ℓ * t + (ℓ ^ 2 - 1) / 6
  have hmod :=
    ((cp_5_1_6_even_pow_modEq_two hp hp5 hp3 α m).trans (cp_5_1_6_modEq_two m).symm).trans
      (int_modEq_two_of_mod_eq_zero (cp_5_1_6_sq_add_mod_two hℓ (by omega) hℓ3 ht1 ht2 k))
  have hdvd : 2 ∣ cp 5 1 6 (p ^ (2 * α) * m + 4 * ((p ^ (2 * α) - 1) / 24)) := by
    exact_mod_cast Int.modEq_zero_iff_dvd.mp hmod
  exact Nat.mod_eq_zero_of_dvd hdvd

/-! ### Multi-Prime Product Dissection and Joint Non-Vacuity -/

/-- For any list `ps : List ℕ`, omitting the factor $n$ in $\prod p_s^2 \cdot n$ cannot match
$[X^n](f_1 f_3) \pmod{2}$ across $n \in \{0, 9\}$. -/
theorem not_thm_3_4_missing_n (ps : List ℕ) :
    ¬ (∀ n : ℕ, (cp 5 1 6 ((ps.map (· ^ 2)).prod + 4 * (((ps.map (· ^ 2)).prod - 1) / 24)) : ℤ) ≡
        coeff n (pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) [ZMOD 2]) := fun hall ↦ by
  have hc9 : coeff 9 (pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) ≡ 0 [ZMOD 2] :=
    (cp_5_1_6_modEq_two 9).symm.trans (by rw [cp_5_1_6_9]; decide)
  have h0 := hall 0; rw [coeff_zero_f1_mul_f3] at h0
  exact absurd (h0.symm.trans ((hall 9).trans hc9)) (by decide)

/-- Counterexamples to the literal multi-prime congruence: without $n$ at `ps = []` ($n = 1$ mod
$6$ and $n = 9$ mod $2$), and with $n$ restored at `ps = [2]` ($n = 2$) and `ps = [7]` ($n = 0$). -/
theorem not_thm_3_4_without_n_and_unrestricted :
    ¬ ((cp 5 1 6 ((([] : List ℕ).map (· ^ 2)).prod +
          4 * (((([] : List ℕ).map (· ^ 2)).prod - 1) / 24)) : ℤ) ≡
        coeff 1 ((pentagonalSeries ℤ) ^ 4) [ZMOD 6]) ∧
    (cp 5 1 6 ((([] : List ℕ).map (· ^ 2)).prod +
          4 * (((([] : List ℕ).map (· ^ 2)).prod - 1) / 24)) : ZMod 2) ≠
      coeff 9 (pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by decide)) ∧
    (cp 5 1 6 ((([2] : List ℕ).map (· ^ 2)).prod * 2 +
          4 * (((([2] : List ℕ).map (· ^ 2)).prod - 1) / 24)) : ZMod 2) ≠
      coeff 2 (pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by decide)) ∧
    (cp 5 1 6 ((([7] : List ℕ).map (· ^ 2)).prod * 0 +
          4 * (((([7] : List ℕ).map (· ^ 2)).prod - 1) / 24)) : ZMod 2) ≠
      coeff 0 (pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by decide)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.map_nil, List.prod_nil, tsub_self, Nat.zero_div, mul_zero, add_zero,
      cp_5_1_6_1, coeff_one_pentagonalSeries_pow_four]; decide
  · rw [← cpSeries_5_1_6_zmod2, coeff_cpSeries]
    simp only [List.map_nil, List.prod_nil, tsub_self, Nat.zero_div, mul_zero, add_zero,
      cp_5_1_6_1, cp_5_1_6_9]; decide
  · rw [← cpSeries_5_1_6_zmod2, coeff_cpSeries]
    have hidx : (([2] : List ℕ).map (· ^ 2)).prod * 2 +
        4 * (((([2] : List ℕ).map (· ^ 2)).prod - 1) / 24) = 8 := by decide
    rw [hidx, cp_5_1_6_8, cp_5_1_6_2]; decide
  · rw [← cpSeries_5_1_6_zmod2, coeff_cpSeries]
    have hidx : (([7] : List ℕ).map (· ^ 2)).prod * 0 +
        4 * (((([7] : List ℕ).map (· ^ 2)).prod - 1) / 24) = 8 := by decide
    have hc0 : cp 5 1 6 0 = 1 := cp_5_1_6_of_count (by decide)
    rw [hidx, cp_5_1_6_8, hc0]; decide

private lemma one_le_prod_sq : ∀ {ps : List ℕ}, (∀ p ∈ ps, p.Prime) → 1 ≤ (ps.map (· ^ 2)).prod
  | [], _ => by simp
  | p :: ps, hps => Nat.mul_pos (pow_pos (hps p List.mem_cons_self).pos 2)
      (one_le_prod_sq fun q hq ↦ hps q (List.mem_cons_of_mem p hq))

/-- For any list `ps` of primes $\ge 5$, $24$ divides $\left(\prod_{p \in ps} p^2\right) - 1$. -/
theorem twentyFour_dvd_thm_3_4_prod_sq_sub_one {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) :
    24 ∣ (ps.map (· ^ 2)).prod - 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.prod_cons] at hps ⊢; rw [mul_comm]
    exact (mul_sub_one_twentyFour (one_le_prod_sq fun q hq ↦ (hps.2 q hq).1)
      (Nat.one_le_pow _ _ hps.1.1.pos) (ih hps.2) (twentyFour_dvd_sq_sub_one hps.1.1 hps.1.2)).1

/-- Sharp modulo-$2$ repair of the multi-prime dissection congruence: for any list `ps` of primes
$p \ge 5$ with $p \equiv 2 \pmod{3}$ and $M = \prod_{p \in ps} p^2$, the $(M, 4(M - 1)/24)$-
dissection of `cpSeries (ZMod 2) 5 1 6` equals $f_1 f_3$. -/
theorem dissect_cpSeries_5_1_6_prod_primes {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p ∧ p % 3 = 2) :
    dissect (ps.map (· ^ 2)).prod (4 * (((ps.map (· ^ 2)).prod - 1) / 24))
        (cpSeries (ZMod 2) 5 1 6) =
      pentagonalSeries (ZMod 2) * fSeries (ZMod 2) 3 (by decide) := by
  induction ps with
  | nil => simpa [dissect_one_zero] using cpSeries_5_1_6_zmod2
  | cons p ps ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.prod_cons] at hps ⊢
    obtain ⟨⟨hp, hp5, hp3⟩, hps'⟩ := hps; let M := (ps.map (· ^ 2)).prod
    have hshift := (mul_sub_one_twentyFour (one_le_prod_sq fun q hq ↦ (hps' q hq).1)
      (Nat.one_le_pow _ _ hp.pos)
      (twentyFour_dvd_thm_3_4_prod_sq_sub_one fun q hq ↦ ⟨(hps' q hq).1, (hps' q hq).2.1⟩)
      (twentyFour_dvd_sq_sub_one hp hp5)).2
    change dissect (p ^ 2 * M) (4 * ((p ^ 2 * M - 1) / 24)) (cpSeries (ZMod 2) 5 1 6) = _
    rw [mul_comm (p ^ 2) M, hshift, ← dissect_comp, ih hps']
    exact dissect_p_sq_f1_mul_f3 hp hp5 hp3

/-- Coefficientwise modulo-$2$ congruence for $cp_{5,1,6}(M n + 4(M - 1)/24)$ where
$M = \prod_{p \in ps} p^2$ for primes $p \ge 5$ with $p \equiv 2 \pmod{3}$. -/
theorem cp_5_1_6_prod_primes_modEq_two {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p ∧ p % 3 = 2) (n : ℕ) :
    (cp 5 1 6 ((ps.map (· ^ 2)).prod * n + 4 * (((ps.map (· ^ 2)).prod - 1) / 24)) : ℤ) ≡
      coeff n (pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) [ZMOD 2] := by
  have h := coeff_modEq_of_map_eq (d := 2)
    (f := dissect (ps.map (· ^ 2)).prod (4 * (((ps.map (· ^ 2)).prod - 1) / 24))
      (cpSeries ℤ 5 1 6))
    (g := pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) (by
      rw [← dissect_map, map_cpSeries, dissect_cpSeries_5_1_6_prod_primes hps, map_mul,
        map_pentagonalSeries, map_fSeries]) n
  rwa [coeff_dissect, coeff_cpSeries] at h

/-- Joint non-vacuity verification instantiating the generating function, CRT modulo-$6$ reduction,
parity corollaries, prime-power dissections, inert-prime progression, and multi-prime dissection on
$p = 5$ and `ps = [5, 11]`. -/
theorem nonvacuity_congruences_5_1_6 :
    cpSeries ℤ 5 1 6 * fSeries ℤ 1 one_ne_zero =
      fSeries ℤ 2 (by decide) * fSeries ℤ 3 (by decide) ∧
    ((cp 5 1 6 9 : ℤ) ≡ coeff 9 (3 * (pentagonalSeries ℤ * fSeries ℤ 3 (by decide)) +
      4 * ((pentagonalSeries ℤ) ^ 2 * fSeries ℤ 2 (by decide))) [ZMOD 6]) ∧
    cp 5 1 6 9 % 2 = 0 ∧ cp 5 1 6 31 % 2 = 0 ∧ cp 5 1 6 42 % 2 = 0 ∧ cp 5 1 6 779 % 2 = 0 ∧
    24 ∣ (([5, 11] : List ℕ).map (· ^ 2)).prod - 1 ∧ ((cp 5 1 6 504 : ℤ) ≡ 1 [ZMOD 2]) := by
  refine ⟨cpSeries_5_1_6_mul_fSeries_one ℤ, cp_5_1_6_modEq_six 9,
    cp_5_1_6_even_pow_progression_mod_two (p := 5) (by decide) (by decide) (by decide)
      (α := 1) (by decide) (j := 1) (by decide) (by decide) 0,
    cp_5_1_6_one_twenty_one_add (r := 31) (by decide) 0,
    cp_5_1_6_odd_pow_progression_mod_two (p := 5) (by decide) (by decide) (by decide)
      0 2 8 (ℓ := 11) (by decide) (by decide) (by decide) (by decide) (by decide),
    cp_5_1_6_even_pow_inert_progression_mod_two (p := 5) (ℓ := 11) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (t := 1) (by decide) (by decide) 1 0,
    twentyFour_dvd_thm_3_4_prod_sq_sub_one (ps := [5, 11]) (by decide), ?_⟩
  have hprod := cp_5_1_6_prod_primes_modEq_two (ps := [5, 11]) (by decide) 0
  have h504 : (([5, 11] : List ℕ).map (· ^ 2)).prod * 0 +
      4 * (((([5, 11] : List ℕ).map (· ^ 2)).prod - 1) / 24) = 504 := by decide
  rwa [h504, coeff_zero_f1_mul_f3] at hprod

end Papers.arxiv_2303_13376
