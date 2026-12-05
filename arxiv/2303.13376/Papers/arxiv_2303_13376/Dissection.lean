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

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.FieldTheory.Finite.Basic

/-!
# Cui–Gu Theta Dissection and Frobenius Power Congruences

Formalization of Section 2 of Yudhisthira Jamudulia, *"Congruence properties on the parity of the
numbers of $(a,b,m)$-copartitions of $n$"* (`arXiv:2303.13376v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13376.fSeries`, `fSeries_one`, `coeff_fSeries`, `isUnit_fSeries`,
  `fSeries_eq_tprod`, `map_fSeries`, `expand_fSeries`:
  Euler's dilated $q$-Pochhammer product $f_k = f(-q^k) = (q^k; q^k)_\infty$.
* `Papers.arxiv_2303_13376.ramanujanTheta`, `ramanujanTheta_eq_tsum`,
  `ramanujanTheta_eq_tprod`, `expand_ramanujanTheta`:
  Ramanujan's two-variable theta series $f(a, b)$ and its Jacobi triple product evaluation.
* `Papers.arxiv_2303_13376.cuiGuPivot`, `cuiGuPivot_mem_Icc`, `six_mul_cuiGuPivot_add_one_sq`,
  `twentyFour_dvd_sq_sub_one`, `pentagonal_neg_cuiGuPivot`, `pentagonal_not_modEq_of_ne`,
  `cui_gu_dissection`:
  the Cui–Gu $p$-dissection of $f(-q)$ for any prime $p \ge 5$.
* `Papers.arxiv_2303_13376.expand_eq_pow_zmod`, `fSeries_two_mul_pow_zmod`,
  `fSeries_three_mul_pow_zmod`, `coeff_fSeries_two_mul_pow_modEq`,
  `coeff_fSeries_three_mul_pow_modEq`:
  characteristic-$p$ Frobenius expansion and power congruences $f_{2k}^m \equiv f_k^{2m} \pmod{2}$
  and $f_{3k}^m \equiv f_k^{3m} \pmod{3}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2303.13376v1`):

* Line `174` ($f_k = f(-q^k) = (q^k; q^k)_\infty$): `fSeries`, `fSeries_eq_tprod`.
* `\label{c6}` (lines `175-182`, Cui–Gu $p$-dissection of $f(-q)$): `cui_gu_dissection`,
  `pentagonal_not_modEq_of_ne`.
* `\label{c2}` and `\label{c21}` (lines `184-190`, congruences mod $2$ and mod $3$):
  `fSeries_two_mul_pow_zmod`, `coeff_fSeries_two_mul_pow_modEq`,
  `fSeries_three_mul_pow_zmod`, `coeff_fSeries_three_mul_pow_modEq`.

## Formalization Notes

None in Section 2; all statements in this module hold unconditionally as stated.
-/

@[expose] public section

namespace Papers.arxiv_2303_13376

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Euler Product Series $f_k$ and Ramanujan's Two-Variable Theta Series -/

section EulerAndTheta

/-- Euler's $q$-Pochhammer product series $f_k = f(-q^k) = \prod_{n=1}^{\infty} (1 - q^{nk})$
in `R⟦X⟧` for $k \neq 0$. -/
noncomputable def fSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) : R⟦X⟧ :=
  PowerSeries.expand k hk (PowerSeries.pentagonalSeries R)

/-- Definitional unfolding of `fSeries`. -/
lemma fSeries_def (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    fSeries R k hk = PowerSeries.expand k hk (PowerSeries.pentagonalSeries R) := rfl

/-- At $k = 1$, `fSeries R 1 hk` equals `PowerSeries.pentagonalSeries R`. -/
@[simp, grind =] lemma fSeries_one (R : Type*) [CommRing R] {hk : (1 : ℕ) ≠ 0} :
    fSeries R 1 hk = PowerSeries.pentagonalSeries R := by
  rw [fSeries_def, PowerSeries.expand_one_apply]

/-- Coefficient formula for `fSeries R k hk`. -/
lemma coeff_fSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (fSeries R k hk) =
      if k ∣ n then PowerSeries.coeff (n / k) (PowerSeries.pentagonalSeries R) else 0 :=
  PowerSeries.coeff_expand k hk (PowerSeries.pentagonalSeries R)

@[simp] lemma constantCoeff_fSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    PowerSeries.constantCoeff (fSeries R k hk) = 1 := by
  rw [fSeries_def, PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff]
  simp

/-- For every $k \neq 0$, `fSeries R k hk` is a unit in `R⟦X⟧`. -/
theorem isUnit_fSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    IsUnit (fSeries R k hk) :=
  PowerSeries.isUnit_expand_pentagonalSeries R hk

/-- Infinite product representation $f_k = \prod_{n=0}^{\infty} (1 - X^{k(n+1)})$ in `R⟦X⟧`. -/
theorem fSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (k : ℕ) (hk : k ≠ 0) :
    fSeries R k hk = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (k * (n + 1))) :=
  PowerSeries.expand_pentagonalSeries_eq_tprod hk

/-- Ring homomorphisms commute with `PowerSeries.pentagonalSeries`. -/
theorem map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.pentagonalSeries R) = PowerSeries.pentagonalSeries S := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [Int.coe_negOnePow]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]

/-- Ring homomorphisms commute with `fSeries`. -/
theorem map_fSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) (hk : k ≠ 0) :
    PowerSeries.map φ (fSeries R k hk) = fSeries S k hk := by
  rw [fSeries_def, fSeries_def, PowerSeries.map_expand, map_pentagonalSeries]

/-- Expanding `fSeries R k hk` by `m` yields `fSeries R (m * k) _`. -/
theorem expand_fSeries (R : Type*) [CommRing R] {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    PowerSeries.expand m hm (fSeries R k hk) = fSeries R (m * k) (mul_ne_zero hm hk) := by
  rw [fSeries_def, fSeries_def, PowerSeries.expand_mul]

/-- Congruence of `fSeries` in the dilation index. -/
lemma fSeries_congr_nat (R : Type*) [CommRing R] {m n : ℕ} (h : m = n) (hm : m ≠ 0)
    (hn : n ≠ 0) : fSeries R m hm = fSeries R n hn := by
  subst h; rfl

/-- Ramanujan's two-variable theta series
$f(a, b) = \sum_{k=-\infty}^{\infty} a^{k(k+1)/2} b^{k(k-1)/2}$, defined coefficientwise over any
commutative ring `R` without topological assumptions. -/
noncomputable def ramanujanTheta {R : Type*} [CommRing R] (a b : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    PowerSeries.coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, QAnalogue.jacobiTerm a b k)

/-- Definitional unfolding of `ramanujanTheta`. -/
lemma ramanujanTheta_def {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    ramanujanTheta a b = PowerSeries.mk fun n ↦
      PowerSeries.coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, QAnalogue.jacobiTerm a b k) := rfl

/-- Coefficient extraction for `ramanujanTheta`. -/
lemma coeff_ramanujanTheta {R : Type*} [CommRing R] (a b : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (ramanujanTheta a b) =
      PowerSeries.coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, QAnalogue.jacobiTerm a b k) :=
  PowerSeries.coeff_mk n _

/-- Bilateral series convergence `HasSum (QAnalogue.jacobiTerm a b) (ramanujanTheta a b)` when `a`
and `b` have zero constant coefficient. -/
theorem hasSum_ramanujanTheta {R : Type*} [CommRing R] [TopologicalSpace R] {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    HasSum (QAnalogue.jacobiTerm a b) (ramanujanTheta a b) :=
  PowerSeries.hasSum_jacobiTerm ha hb

/-- Bilateral `tsum` expansion `ramanujanTheta a b = ∑' k : ℤ, QAnalogue.jacobiTerm a b k`. -/
theorem ramanujanTheta_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    ramanujanTheta a b = ∑' k : ℤ, QAnalogue.jacobiTerm a b k := by
  ext n
  rw [coeff_ramanujanTheta, PowerSeries.coeff_tsum_jacobiTerm ha hb]

/-- Jacobi triple product representation of `ramanujanTheta a b` when `a` and `b` have zero
constant term: $f(a, b) = (ab; ab)_\infty (-a; ab)_\infty (-b; ab)_\infty$. -/
theorem ramanujanTheta_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    ramanujanTheta a b =
      (∏' n : ℕ, (1 - (a * b) ^ (n + 1))) *
        (∏' n : ℕ, (1 + a * (a * b) ^ n)) *
        (∏' n : ℕ, (1 + b * (a * b) ^ n)) := by
  rw [ramanujanTheta_eq_tsum ha hb, ← PowerSeries.jacobi_triple_product ha hb]

/-- Compatibility of `ramanujanTheta` with `PowerSeries.expand` when `a` and `b` have zero
constant coefficient. -/
theorem expand_ramanujanTheta {R : Type*} [CommRing R] (m : ℕ) (hm : m ≠ 0) {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    PowerSeries.expand m hm (ramanujanTheta a b) =
      ramanujanTheta (PowerSeries.expand m hm a) (PowerSeries.expand m hm b) := by
  let instTop : TopologicalSpace R := ⊥
  have instDisc : DiscreteTopology R := ⟨rfl⟩
  have ha' : PowerSeries.constantCoeff (PowerSeries.expand m hm a) = 0 := by
    rw [PowerSeries.constantCoeff_expand, ha]
  have hb' : PowerSeries.constantCoeff (PowerSeries.expand m hm b) = 0 := by
    rw [PowerSeries.constantCoeff_expand, hb]
  rw [ramanujanTheta_eq_tsum ha hb, ramanujanTheta_eq_tsum ha' hb',
    PowerSeries.expand_tsum (PowerSeries.summable_jacobiTerm ha hb) m hm]
  congr 1; funext k
  exact QAnalogue.map_jacobiTerm (PowerSeries.expand m hm).toRingHom a b k

end EulerAndTheta

/-! ### The Cui–Gu $p$-Dissection of $f(-q)$ -/

section CuiGuDissection

/-- The unique pivot index $k \in [-(p-1)/2, (p-1)/2]$ satisfying $6k + 1 \equiv 0 \pmod{p}$
for a prime $p \ge 5$, given by $(\pm p - 1)/6$. -/
def cuiGuPivot (p : ℕ) : ℤ :=
  if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6

/-- Definitional unfolding of `cuiGuPivot`. -/
lemma cuiGuPivot_def (p : ℕ) :
    cuiGuPivot p = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6 := rfl

private lemma prime_ge_five_mod_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have h3 : p = 3 := (hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  omega

private lemma six_mul_cuiGuPivot_add_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    6 * cuiGuPivot p + 1 = if p % 6 = 1 then (p : ℤ) else -(p : ℤ) := by
  rcases prime_ge_five_mod_six hp hp5 with h1 | h5
  · simp only [cuiGuPivot_def, h1, ↓reduceIte]; omega
  · have hne : p % 6 ≠ 1 := by omega
    simp only [cuiGuPivot_def, hne, ↓reduceIte]; omega

/-- For any prime $p \ge 5$, `cuiGuPivot p` lies in $[-(p-1)/2, (p-1)/2]$. -/
lemma cuiGuPivot_mem_Icc {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    cuiGuPivot p ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ) := by
  rw [Finset.mem_Icc]
  rcases prime_ge_five_mod_six hp hp5 with h1 | h5
  · simp only [cuiGuPivot_def, h1, ↓reduceIte]; omega
  · have hne : p % 6 ≠ 1 := by omega
    simp only [cuiGuPivot_def, hne, ↓reduceIte]; omega

/-- For any prime $p \ge 5$, $(6 \cdot \mathrm{cuiGuPivot}(p) + 1)^2 = p^2$. -/
lemma six_mul_cuiGuPivot_add_one_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (6 * cuiGuPivot p + 1) ^ 2 = (p : ℤ) ^ 2 := by
  rw [six_mul_cuiGuPivot_add_one hp hp5]
  split_ifs <;> ring

/-- Algebraic identity $24 \cdot k(3k+1)/2 = (6k + 1)^2 - 1$. -/
lemma twentyFour_mul_pentagonal_neg_eq (k : ℤ) :
    24 * (pentagonal (-k) : ℤ) = (6 * k + 1) ^ 2 - 1 := by
  have h := two_mul_natCast_pentagonal_neg k
  linarith [show 12 * (k * (3 * k + 1)) = (6 * k + 1) ^ 2 - 1 by ring]

/-- For any prime $p \ge 5$, $24 \mid p^2 - 1$. -/
lemma twentyFour_dvd_sq_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : 24 ∣ p ^ 2 - 1 := by
  have h1 : 1 ≤ p ^ 2 := by nlinarith
  have hz : ((p ^ 2 - 1 : ℕ) : ℤ) = 24 * (pentagonal (-cuiGuPivot p) : ℤ) := by
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one,
      twentyFour_mul_pentagonal_neg_eq (cuiGuPivot p), six_mul_cuiGuPivot_add_one_sq hp hp5]
  have hnat : p ^ 2 - 1 = 24 * pentagonal (-cuiGuPivot p) := by exact_mod_cast hz
  exact ⟨pentagonal (-cuiGuPivot p), hnat⟩

/-- At the pivot $k = \mathrm{cuiGuPivot}(p)$, the pentagonal number $k(3k+1)/2$ equals
$(p^2 - 1)/24$. -/
lemma pentagonal_neg_cuiGuPivot {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    pentagonal (-cuiGuPivot p) = (p ^ 2 - 1) / 24 := by
  have h1 : 1 ≤ p ^ 2 := by nlinarith
  have hz : ((p ^ 2 - 1 : ℕ) : ℤ) = 24 * (pentagonal (-cuiGuPivot p) : ℤ) := by
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one,
      twentyFour_mul_pentagonal_neg_eq (cuiGuPivot p), six_mul_cuiGuPivot_add_one_sq hp hp5]
  have hnat : p ^ 2 - 1 = 24 * pentagonal (-cuiGuPivot p) := by exact_mod_cast hz
  rw [hnat, Nat.mul_div_cancel_left _ (by decide)]

/-- Uniqueness of `cuiGuPivot p` in $[-(p-1)/2, (p-1)/2]$ satisfying $p \mid 6k + 1$. -/
lemma eq_cuiGuPivot_of_dvd_six_mul_add_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ))
    (hdvd : (p : ℤ) ∣ 6 * k + 1) : k = cuiGuPivot p := by
  have hpiv : (p : ℤ) ∣ 6 * cuiGuPivot p + 1 := by
    rw [six_mul_cuiGuPivot_add_one hp hp5]
    split_ifs
    · exact dvd_refl _
    · exact dvd_neg.mpr (dvd_refl _)
  have hsub : (p : ℤ) ∣ 6 * (k - cuiGuPivot p) := by
    have h := dvd_sub hdvd hpiv
    rwa [show (6 * k + 1) - (6 * cuiGuPivot p + 1) = 6 * (k - cuiGuPivot p) by ring] at h
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_diff : (p : ℤ) ∣ k - cuiGuPivot p := by
    rcases hp_int.dvd_or_dvd hsub with h6 | hd
    · exfalso
      have hle : p ≤ 6 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) h6)
      rcases prime_ge_five_mod_six hp hp5 with h1 | h5
      · omega
      · have hp_eq5 : p = 5 := by omega
        subst hp_eq5
        norm_num at h6
    · exact hd
  obtain ⟨m, hm⟩ := hdvd_diff
  have hpiv_mem := Finset.mem_Icc.mp (cuiGuPivot_mem_Icc hp hp5)
  have hk_mem := Finset.mem_Icc.mp hk
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp_eq : (p : ℤ) = 2 * (((p - 1) / 2 : ℕ) : ℤ) + 1 := by omega
  have hbound : -((p : ℤ) - 1) ≤ (p : ℤ) * m ∧ (p : ℤ) * m ≤ (p : ℤ) - 1 := by
    rw [← hm]; constructor <;> linarith
  have hm0 : m = 0 := by nlinarith
  rw [hm0, mul_zero, sub_eq_zero] at hm
  exact hm

/-- For any prime $p \ge 5$ and $k \in [-(p-1)/2, (p-1)/2]$ with $k \neq \mathrm{cuiGuPivot}(p)$,
$k(3k+1)/2 \not\equiv (p^2 - 1)/24 \pmod{p}$. -/
lemma pentagonal_not_modEq_of_ne {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ))
    (hne : k ≠ cuiGuPivot p) :
    ¬ ((pentagonal (-k) : ℤ) ≡ (((p ^ 2 - 1) / 24 : ℕ) : ℤ) [ZMOD p]) := by
  intro hmod
  rw [← pentagonal_neg_cuiGuPivot hp hp5, Int.modEq_iff_dvd] at hmod
  have h24 : (p : ℤ) ∣ 24 * ((pentagonal (-cuiGuPivot p) : ℤ) - (pentagonal (-k) : ℤ)) :=
    dvd_mul_of_dvd_right hmod 24
  rw [mul_sub, twentyFour_mul_pentagonal_neg_eq, twentyFour_mul_pentagonal_neg_eq,
    six_mul_cuiGuPivot_add_one_sq hp hp5] at h24
  have hsq : (p : ℤ) ∣ (6 * k + 1) ^ 2 := by
    have h := dvd_sub (dvd_pow_self (p : ℤ) two_ne_zero) h24
    rwa [show (p : ℤ) ^ 2 - ((p : ℤ) ^ 2 - 1 - ((6 * k + 1) ^ 2 - 1)) = (6 * k + 1) ^ 2 by ring]
      at h
  have hdvd : (p : ℤ) ∣ 6 * k + 1 :=
    (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hsq
  exact hne (eq_cuiGuPivot_of_dvd_six_mul_add_one hp hp5 hk hdvd)

private lemma cuiGu_exponents_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ)) :
    let h : ℤ := ((p - 1) / 2 : ℕ)
    ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat = p * (3 * h - 3 * k + 1).toNat ∧
    ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat = p * (3 * h + 3 * k + 2).toNat ∧
    0 < 3 * h - 3 * k + 1 ∧ 0 < 3 * h + 3 * k + 2 := by
  intro h
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp_eq : (p : ℤ) = 2 * h + 1 := by omega
  have hk_mem := Finset.mem_Icc.mp hk
  have hpos1 : 0 < 3 * h - 3 * k + 1 := by omega
  have hpos2 : 0 < 3 * h + 3 * k + 2 := by omega
  have heq1 : (3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2 =
      ((p * (3 * h - 3 * k + 1).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg (le_of_lt hpos1)]
    have hid : 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p = 2 * ((p : ℤ) * (3 * h - 3 * k + 1)) := by
      rw [hp_eq]; ring
    rw [hid, Int.mul_ediv_cancel_left _ (by decide)]
  have heq2 : (3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2 =
      ((p * (3 * h + 3 * k + 2).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg (le_of_lt hpos2)]
    have hid : 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p = 2 * ((p : ℤ) * (3 * h + 3 * k + 2)) := by
      rw [hp_eq]; ring
    rw [hid, Int.mul_ediv_cancel_left _ (by decide)]
  exact ⟨by rw [heq1, Int.toNat_natCast], by rw [heq2, Int.toNat_natCast], hpos1, hpos2⟩

/-- Divisibility by $p$ and positivity of the two Ramanujan theta exponents in the Cui–Gu
$p$-dissection for $k \in [-(p-1)/2, (p-1)/2]$. -/
lemma cuiGu_exponents_dvd_and_pos {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ)) :
    let u := ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat
    let v := ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat
    p ∣ u ∧ 0 < u ∧ p ∣ v ∧ 0 < v := by
  obtain ⟨hu, hv, hp1, hp2⟩ := cuiGu_exponents_eq hp hp5 hk
  refine ⟨⟨_, hu⟩, ?_, ⟨_, hv⟩, ?_⟩
  · rw [hu]; exact Nat.mul_pos hp.pos (Int.pos_iff_toNat_pos.mp hp1)
  · rw [hv]; exact Nat.mul_pos hp.pos (Int.pos_iff_toNat_pos.mp hp2)

private lemma jacobiTerm_neg_X_pow_neg {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ)) (m : ℤ) :
    (Int.negOnePow ((p : ℤ) * m + k) : R⟦X⟧) * X ^ pentagonal (-((p : ℤ) * m + k)) =
      (Int.negOnePow k : R⟦X⟧) * X ^ pentagonal (-k) *
        QAnalogue.jacobiTerm
          (-(X ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat : R⟦X⟧))
          (-(X ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)) (-m) := by
  symm
  set u := ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat
  set v := ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp_eq : (p : ℤ) = 2 * (((p - 1) / 2 : ℕ) : ℤ) + 1 := by omega
  have hk_mem := Finset.mem_Icc.mp hk
  have hu2 : 2 * (u : ℤ) = 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p := by
    have hnonneg : 0 ≤ 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p := by
      have hid : 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p =
          2 * ((p : ℤ) * (3 * (((p - 1) / 2 : ℕ) : ℤ) - 3 * k + 1)) := by rw [hp_eq]; ring
      nlinarith
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnonneg (by decide))]
    exact Int.mul_ediv_cancel' ⟨(p : ℤ) * (3 * (((p - 1) / 2 : ℕ) : ℤ) - 3 * k + 1), by
      rw [hp_eq]; ring⟩
  have hv2 : 2 * (v : ℤ) = 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p := by
    have hnonneg : 0 ≤ 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p := by
      have hid : 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p =
          2 * ((p : ℤ) * (3 * (((p - 1) / 2 : ℕ) : ℤ) + 3 * k + 2)) := by rw [hp_eq]; ring
      nlinarith
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnonneg (by decide))]
    exact Int.mul_ediv_cancel' ⟨(p : ℤ) * (3 * (((p - 1) / 2 : ℕ) : ℤ) + 3 * k + 2), by
      rw [hp_eq]; ring⟩
  have hsign : (Int.negOnePow k : R⟦X⟧) * (-1 : R⟦X⟧) ^ (-m).natAbs =
      (Int.negOnePow ((p : ℤ) * m + k) : R⟦X⟧) := by
    rw [← Int.coe_negOnePow, Int.negOnePow_neg, ← Int.cast_mul, ← Units.val_mul,
      ← Int.negOnePow_add]
    congr 2
    rw [Int.negOnePow_eq_iff]
    refine ⟨-((p - 1) / 2 : ℕ) * m, ?_⟩
    rw [hp_eq]; ring
  rw [QAnalogue.jacobiTerm_neg_neg, QAnalogue.jacobiTerm_neg]
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hsign ⊢
    rw [QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_mul, ← pow_add]
    have hexp : pentagonal (-k) + (v * (n * (n + 1) / 2) + u * (n * (n - 1) / 2)) =
        pentagonal (-((p : ℤ) * (n : ℤ) + k)) := by
      apply Nat.cast_injective (R := ℤ)
      apply Int.eq_of_mul_eq_mul_left (by decide : (4 : ℤ) ≠ 0)
      have ht1 : 2 * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have ht2 : 2 * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        rcases n with _ | r
        · simp
        · rw [Nat.add_sub_cancel, Nat.mul_comm (r + 1) r]
          have h1 : 2 * ((r * (r + 1) / 2 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) + 1) := by
            exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
          rw [h1]; push_cast; ring
      have hp1 := two_mul_natCast_pentagonal_neg k
      have hp2 := two_mul_natCast_pentagonal_neg ((p : ℤ) * (n : ℤ) + k)
      simp only [Nat.cast_add, Nat.cast_mul]
      calc
        (4 : ℤ) * ((pentagonal (-k) : ℤ) +
            ((v : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) + (u : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ)))
          = 2 * (2 * (pentagonal (-k) : ℤ)) +
              (2 * (v : ℤ)) * (2 * ((n * (n + 1) / 2 : ℕ) : ℤ)) +
              (2 * (u : ℤ)) * (2 * ((n * (n - 1) / 2 : ℕ) : ℤ)) := by ring
        _ = 2 * (2 * (pentagonal (-((p : ℤ) * (n : ℤ) + k)) : ℤ)) := by
            rw [hp1, ht1, ht2, hu2, hv2, hp2]; ring
        _ = 4 * (pentagonal (-((p : ℤ) * (n : ℤ) + k)) : ℤ) := by ring
    calc
      (Int.negOnePow k : R⟦X⟧) * X ^ pentagonal (-k) *
          ((-1 : R⟦X⟧) ^ (-(n : ℤ)).natAbs * X ^ (v * (n * (n + 1) / 2) + u * (n * (n - 1) / 2)))
        = ((Int.negOnePow k : R⟦X⟧) * (-1 : R⟦X⟧) ^ (-(n : ℤ)).natAbs) *
            (X ^ pentagonal (-k) * X ^ (v * (n * (n + 1) / 2) + u * (n * (n - 1) / 2))) := by
            ring
      _ = _ := by rw [hsign, ← pow_add, hexp]
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_mul, ← pow_add]
    have hexp : pentagonal (-k) + (v * (n * (n + 1) / 2) + u * ((n + 1) * (n + 2) / 2)) =
        pentagonal (-((p : ℤ) * Int.negSucc n + k)) := by
      apply Nat.cast_injective (R := ℤ)
      apply Int.eq_of_mul_eq_mul_left (by decide : (4 : ℤ) ≠ 0)
      have ht1 : 2 * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have ht2 : 2 * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) = ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
        exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
      have hp1 := two_mul_natCast_pentagonal_neg k
      have hp2 := two_mul_natCast_pentagonal_neg ((p : ℤ) * Int.negSucc n + k)
      rw [Int.negSucc_eq] at hp2 ⊢
      simp only [Nat.cast_add, Nat.cast_mul]
      calc
        (4 : ℤ) * ((pentagonal (-k) : ℤ) +
            ((v : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) +
              (u : ℤ) * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ)))
          = 2 * (2 * (pentagonal (-k) : ℤ)) +
              (2 * (v : ℤ)) * (2 * ((n * (n + 1) / 2 : ℕ) : ℤ)) +
              (2 * (u : ℤ)) * (2 * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ)) := by ring
        _ = 2 * (2 * (pentagonal (-((p : ℤ) * -((n : ℤ) + 1) + k)) : ℤ)) := by
            rw [hp1, ht1, ht2, hu2, hv2, hp2]; ring
        _ = 4 * (pentagonal (-((p : ℤ) * -((n : ℤ) + 1) + k)) : ℤ) := by ring
    calc
      (Int.negOnePow k : R⟦X⟧) * X ^ pentagonal (-k) *
          ((-1 : R⟦X⟧) ^ (-(Int.negSucc n)).natAbs *
            X ^ (v * (n * (n + 1) / 2) + u * ((n + 1) * (n + 2) / 2)))
        = ((Int.negOnePow k : R⟦X⟧) * (-1 : R⟦X⟧) ^ (-(Int.negSucc n)).natAbs) *
            (X ^ pentagonal (-k) *
              X ^ (v * (n * (n + 1) / 2) + u * ((n + 1) * (n + 2) / 2))) := by
            ring
      _ = _ := by rw [hsign, ← pow_add, hexp]

private lemma hasSum_cuiGu_pivot {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    HasSum
      (fun m : ℤ ↦ (Int.negOnePow ((p : ℤ) * m + cuiGuPivot p) : R⟦X⟧) *
        X ^ pentagonal (-((p : ℤ) * m + cuiGuPivot p)))
      ((Int.negOnePow (cuiGuPivot p) : R⟦X⟧) * X ^ ((p ^ 2 - 1) / 24) *
        fSeries R (p ^ 2) (by positivity)) := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp_eq : (p : ℤ) = 2 * (((p - 1) / 2 : ℕ) : ℤ) + 1 := by omega
  have hpent : HasSum (fun m : ℤ ↦ (Int.negOnePow m : R⟦X⟧) * X ^ pentagonal (-m))
      (PowerSeries.pentagonalSeries R) := by
    refine ((Equiv.neg ℤ).hasSum_iff.mpr
      (PowerSeries.WithPiTopology.hasSum_pentagonalSeries R)).congr_fun fun m ↦ ?_
    simp
  have hexp : HasSum
      (fun m : ℤ ↦ (Int.negOnePow m : R⟦X⟧) * X ^ (p ^ 2 * pentagonal (-m)))
      (fSeries R (p ^ 2) (by positivity)) := by
    refine (PowerSeries.hasSum_expand hpent (p ^ 2) (by positivity)).congr_fun fun m ↦ ?_
    simp [Int.coe_negOnePow, pow_mul]
  have hpiv_eq := pentagonal_neg_cuiGuPivot hp hp5
  have h6 := six_mul_cuiGuPivot_add_one hp hp5
  rcases prime_ge_five_mod_six hp hp5 with h1 | h5
  · refine (hexp.mul_left ((Int.negOnePow (cuiGuPivot p) : R⟦X⟧) *
      X ^ ((p ^ 2 - 1) / 24))).congr_fun fun m ↦ ?_
    have hsign : (Int.negOnePow (cuiGuPivot p) : R⟦X⟧) * (Int.negOnePow m : R⟦X⟧) =
        (Int.negOnePow ((p : ℤ) * m + cuiGuPivot p) : R⟦X⟧) := by
      rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, add_comm]
      congr 2; rw [Int.negOnePow_eq_iff]
      refine ⟨-((p - 1) / 2 : ℕ) * m, ?_⟩; rw [hp_eq]; ring
    have he : (p ^ 2 - 1) / 24 + p ^ 2 * pentagonal (-m) =
        pentagonal (-((p : ℤ) * m + cuiGuPivot p)) := by
      rw [← hpiv_eq]
      apply Nat.cast_injective (R := ℤ)
      apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
      have hp1 := two_mul_natCast_pentagonal_neg (cuiGuPivot p)
      have hp2 := two_mul_natCast_pentagonal_neg m
      have hp3 := two_mul_natCast_pentagonal_neg ((p : ℤ) * m + cuiGuPivot p)
      have h6' : 6 * cuiGuPivot p + 1 = p := by simpa [h1] using h6
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      calc
        (2 : ℤ) * ((pentagonal (-cuiGuPivot p) : ℤ) + (p : ℤ) ^ 2 * (pentagonal (-m) : ℤ))
          = 2 * (pentagonal (-cuiGuPivot p) : ℤ) + (p : ℤ) ^ 2 * (2 * (pentagonal (-m) : ℤ)) := by
              ring
        _ = 2 * (pentagonal (-((p : ℤ) * m + cuiGuPivot p)) : ℤ) := by
            rw [hp1, hp2, hp3, ← h6']; ring
    symm
    calc
      (Int.negOnePow (cuiGuPivot p) : R⟦X⟧) * X ^ ((p ^ 2 - 1) / 24) *
          ((Int.negOnePow m : R⟦X⟧) * X ^ (p ^ 2 * pentagonal (-m)))
        = ((Int.negOnePow (cuiGuPivot p) : R⟦X⟧) * (Int.negOnePow m : R⟦X⟧)) *
            (X ^ ((p ^ 2 - 1) / 24) * X ^ (p ^ 2 * pentagonal (-m))) := by ring
      _ = _ := by rw [hsign, ← pow_add, he]
  · have hne : p % 6 ≠ 1 := by omega
    have hexp' : HasSum
        (fun m : ℤ ↦ (Int.negOnePow m : R⟦X⟧) * X ^ (p ^ 2 * pentagonal m))
        (fSeries R (p ^ 2) (by positivity)) := by
      refine ((Equiv.neg ℤ).hasSum_iff.mpr hexp).congr_fun fun m ↦ ?_
      simp
    refine (hexp'.mul_left ((Int.negOnePow (cuiGuPivot p) : R⟦X⟧) *
      X ^ ((p ^ 2 - 1) / 24))).congr_fun fun m ↦ ?_
    have hsign : (Int.negOnePow (cuiGuPivot p) : R⟦X⟧) * (Int.negOnePow m : R⟦X⟧) =
        (Int.negOnePow ((p : ℤ) * m + cuiGuPivot p) : R⟦X⟧) := by
      rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, add_comm]
      congr 2; rw [Int.negOnePow_eq_iff]
      refine ⟨-((p - 1) / 2 : ℕ) * m, ?_⟩; rw [hp_eq]; ring
    have he : (p ^ 2 - 1) / 24 + p ^ 2 * pentagonal m =
        pentagonal (-((p : ℤ) * m + cuiGuPivot p)) := by
      rw [← hpiv_eq]
      apply Nat.cast_injective (R := ℤ)
      apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
      have hp1 := two_mul_natCast_pentagonal_neg (cuiGuPivot p)
      have hp2 := two_mul_natCast_pentagonal m
      have hp3 := two_mul_natCast_pentagonal_neg ((p : ℤ) * m + cuiGuPivot p)
      have h6' : 6 * cuiGuPivot p + 1 = -(p : ℤ) := by simpa [hne] using h6
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      calc
        (2 : ℤ) * ((pentagonal (-cuiGuPivot p) : ℤ) + (p : ℤ) ^ 2 * (pentagonal m : ℤ))
          = 2 * (pentagonal (-cuiGuPivot p) : ℤ) + (p : ℤ) ^ 2 * (2 * (pentagonal m : ℤ)) := by
              ring
        _ = 2 * (pentagonal (-((p : ℤ) * m + cuiGuPivot p)) : ℤ) := by
            rw [hp1, hp2, hp3]; linear_combination -m * (p : ℤ) * h6'
    symm
    calc
      (Int.negOnePow (cuiGuPivot p) : R⟦X⟧) * X ^ ((p ^ 2 - 1) / 24) *
          ((Int.negOnePow m : R⟦X⟧) * X ^ (p ^ 2 * pentagonal m))
        = ((Int.negOnePow (cuiGuPivot p) : R⟦X⟧) * (Int.negOnePow m : R⟦X⟧)) *
            (X ^ ((p ^ 2 - 1) / 24) * X ^ (p ^ 2 * pentagonal m)) := by ring
      _ = _ := by rw [hsign, ← pow_add, he]

private def cuiGuEquiv {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ)) × ℤ ≃ ℤ where
  toFun q := (p : ℤ) * q.2 + q.1.1
  invFun n :=
    let h : ℤ := (((p - 1) / 2 : ℕ) : ℤ)
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hp_pos : (0 : ℤ) < p := by omega
    have hrem_nn : 0 ≤ (n + h) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
    have hrem_lt : (n + h) % (p : ℤ) < p := Int.emod_lt_of_pos _ hp_pos
    (⟨(n + h) % (p : ℤ) - h, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, (n + h) / (p : ℤ))
  left_inv q := by
    rcases q with ⟨⟨k, hk⟩, m⟩
    dsimp only
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hp_pos : (0 : ℤ) < p := by omega
    have hk_mem := Finset.mem_Icc.mp hk
    set h : ℤ := (((p - 1) / 2 : ℕ) : ℤ)
    have hkh_nn : 0 ≤ k + h := by omega
    have hkh_lt : k + h < p := by omega
    have hsum : (p : ℤ) * m + k + h = k + h + (p : ℤ) * m := by ring
    ext
    · dsimp only
      rw [hsum, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hkh_nn hkh_lt]
      ring
    · dsimp only
      rw [hsum, Int.add_mul_ediv_left _ _ (ne_of_gt hp_pos),
        Int.ediv_eq_zero_of_lt hkh_nn hkh_lt, zero_add]
  right_inv n := by
    dsimp only
    set h : ℤ := (((p - 1) / 2 : ℕ) : ℤ)
    have heq := Int.mul_ediv_add_emod (n + h) (p : ℤ)
    omega

/-- **Cui–Gu $p$-dissection of $f(-q)$**: for any prime $p \ge 5$, $f(-q)$ decomposes into its
$p$ arithmetic progressions modulo $p$, with $p - 1$ two-variable Ramanujan theta series and one
dilated Euler product $(-1)^{k_0} q^{(p^2-1)/24} f(-q^{p^2})$ at $k_0 = (\pm p - 1)/6$. -/
theorem cui_gu_dissection (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PowerSeries.pentagonalSeries R =
      (∑ k ∈ (Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ)).erase (cuiGuPivot p),
        (Int.negOnePow k : R⟦X⟧) * X ^ pentagonal (-k) *
          ramanujanTheta (-(X ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat))
            (-(X ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)))
      + (Int.negOnePow (cuiGuPivot p) : R⟦X⟧) * X ^ ((p ^ 2 - 1) / 24) *
          fSeries R (p ^ 2) (by positivity) := by
  classical
  let instTop : TopologicalSpace R := ⊥
  have instDisc : DiscreteTopology R := ⟨rfl⟩
  let I : Finset ℤ := Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ)
  let term : ℤ → R⟦X⟧ := fun k ↦
    if k = cuiGuPivot p then
      (Int.negOnePow (cuiGuPivot p) : R⟦X⟧) * X ^ ((p ^ 2 - 1) / 24) *
        fSeries R (p ^ 2) (by positivity)
    else
      (Int.negOnePow k : R⟦X⟧) * X ^ pentagonal (-k) *
        ramanujanTheta (-(X ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat))
          (-(X ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat))
  have hpent : HasSum (fun n : ℤ ↦ (Int.negOnePow n : R⟦X⟧) * X ^ pentagonal (-n))
      (PowerSeries.pentagonalSeries R) := by
    refine ((Equiv.neg ℤ).hasSum_iff.mpr
      (PowerSeries.WithPiTopology.hasSum_pentagonalSeries R)).congr_fun fun n ↦ ?_
    simp
  have hprod : HasSum
      (fun q : I × ℤ ↦ (Int.negOnePow ((p : ℤ) * q.2 + q.1.1) : R⟦X⟧) *
        X ^ pentagonal (-((p : ℤ) * q.2 + q.1.1)))
      (PowerSeries.pentagonalSeries R) :=
    (cuiGuEquiv hp hp5).hasSum_iff.mpr hpent
  have hfiber : ∀ k : I, HasSum
      (fun m : ℤ ↦ (Int.negOnePow ((p : ℤ) * m + k.1) : R⟦X⟧) *
        X ^ pentagonal (-((p : ℤ) * m + k.1)))
      (term k.1) := by
    rintro ⟨k, hk⟩
    dsimp only [term]
    by_cases hkp : k = cuiGuPivot p
    · subst hkp
      simpa only [↓reduceIte] using hasSum_cuiGu_pivot (R := R) hp hp5
    · simp only [hkp, ↓reduceIte]
      obtain ⟨_, hu_pos, _, hv_pos⟩ := cuiGu_exponents_dvd_and_pos hp hp5 hk
      have ha0 : PowerSeries.constantCoeff
          (-(X ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat : R⟦X⟧)) = 0 := by
        rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt hu_pos), neg_zero]
      have hb0 : PowerSeries.constantCoeff
          (-(X ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat : R⟦X⟧)) = 0 := by
        rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt hv_pos), neg_zero]
      have hth : HasSum
          (fun m : ℤ ↦ QAnalogue.jacobiTerm
            (-(X ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat : R⟦X⟧))
            (-(X ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)) (-m))
          (ramanujanTheta (-(X ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat))
            (-(X ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat))) :=
        (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_ramanujanTheta ha0 hb0)
      refine (hth.mul_left ((Int.negOnePow k : R⟦X⟧) * X ^ pentagonal (-k))).congr_fun fun m ↦ ?_
      exact jacobiTerm_neg_X_pow_neg hp hp5 hk m
  have hsum_I : ∑ k ∈ I, term k = PowerSeries.pentagonalSeries R := by
    rw [← Finset.sum_coe_sort I term]
    exact (hasSum_fintype _).unique (HasSum.prod_fiberwise hprod hfiber)
  rw [← hsum_I, ← Finset.sum_erase_add I term (cuiGuPivot_mem_Icc hp hp5)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ cuiGuPivot p := (Finset.mem_erase.mp hk).1
    simp only [term, hne, ↓reduceIte]
  · simp only [term, ↓reduceIte]

end CuiGuDissection

/-! ### Freshman's Dream and Frobenius Power Congruences -/

section FrobeniusCongruences

/-- Congruence of `PowerSeries.expand` in the dilation exponent. -/
lemma expand_congr_nat {R : Type*} [CommRing R] {m n : ℕ} (h : m = n) (hm : m ≠ 0)
    (hn : n ≠ 0) (g : R⟦X⟧) : PowerSeries.expand m hm g = PowerSeries.expand n hn g := by
  subst h; rfl

/-- Commutativity of `PowerSeries.expand` with respect to two nonzero dilation factors. -/
lemma expand_comm_nat {R : Type*} [CommRing R] (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (g : R⟦X⟧) :
    PowerSeries.expand a ha (PowerSeries.expand b hb g) =
      PowerSeries.expand b hb (PowerSeries.expand a ha g) := by
  rw [← PowerSeries.expand_mul,
    expand_congr_nat (mul_comm a b) (mul_ne_zero ha hb) (mul_ne_zero hb ha) g,
    PowerSeries.expand_mul]

/-- Over `ZMod p` for prime $p$, $p$-fold dilation equals the $p$-th Frobenius power:
$g(X^p) = g(X)^p$. -/
theorem expand_eq_pow_zmod {p : ℕ} (hp : p.Prime) (g : (ZMod p)⟦X⟧) :
    PowerSeries.expand p hp.ne_zero g = g ^ p := by
  have hFact : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [← expand_congr_nat hcard Fintype.card_ne_zero hp.ne_zero g,
    FiniteField.PowerSeries.expand_card g, hcard]

/-- In $(\mathbb{Z}/2\mathbb{Z})\llbracket X \rrbracket$, $f_{2k}^m = f_k^{2m}$ for $k \neq 0$. -/
theorem fSeries_two_mul_pow_zmod {k : ℕ} (hk : k ≠ 0) (m : ℕ) :
    (fSeries (ZMod 2) (2 * k) (by positivity)) ^ m = (fSeries (ZMod 2) k hk) ^ (2 * m) := by
  have h2 : fSeries (ZMod 2) (2 * k) (by positivity) = (fSeries (ZMod 2) k hk) ^ 2 := by
    rw [← expand_fSeries (ZMod 2) (by decide) hk, expand_eq_pow_zmod Nat.prime_two]
  rw [h2, ← pow_mul]

/-- In $(\mathbb{Z}/3\mathbb{Z})\llbracket X \rrbracket$, $f_{3k}^m = f_k^{3m}$ for $k \neq 0$. -/
theorem fSeries_three_mul_pow_zmod {k : ℕ} (hk : k ≠ 0) (m : ℕ) :
    (fSeries (ZMod 3) (3 * k) (by positivity)) ^ m = (fSeries (ZMod 3) k hk) ^ (3 * m) := by
  have h3 : fSeries (ZMod 3) (3 * k) (by positivity) = (fSeries (ZMod 3) k hk) ^ 3 := by
    rw [← expand_fSeries (ZMod 3) (by decide) hk, expand_eq_pow_zmod Nat.prime_three]
  rw [h3, ← pow_mul]

/-- Coefficientwise congruence $f_{2k}^m \equiv f_k^{2m} \pmod{2}$ in
$\mathbb{Z}\llbracket X \rrbracket$ for $k \neq 0$. -/
theorem coeff_fSeries_two_mul_pow_modEq {k : ℕ} (hk : k ≠ 0) (m n : ℕ) :
    PowerSeries.coeff n ((fSeries ℤ (2 * k) (by positivity)) ^ m) ≡
      PowerSeries.coeff n ((fSeries ℤ k hk) ^ (2 * m)) [ZMOD 2] := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 2).mp ?_
  change (Int.castRingHom (ZMod 2))
      (PowerSeries.coeff n ((fSeries ℤ (2 * k) (by positivity)) ^ m)) =
    (Int.castRingHom (ZMod 2)) (PowerSeries.coeff n ((fSeries ℤ k hk) ^ (2 * m)))
  rw [← PowerSeries.coeff_map (Int.castRingHom (ZMod 2)),
    ← PowerSeries.coeff_map (Int.castRingHom (ZMod 2)),
    (PowerSeries.map (Int.castRingHom (ZMod 2))).map_pow,
    (PowerSeries.map (Int.castRingHom (ZMod 2))).map_pow,
    map_fSeries, map_fSeries, fSeries_two_mul_pow_zmod hk m]

/-- Coefficientwise congruence $f_{3k}^m \equiv f_k^{3m} \pmod{3}$ in
$\mathbb{Z}\llbracket X \rrbracket$ for $k \neq 0$. -/
theorem coeff_fSeries_three_mul_pow_modEq {k : ℕ} (hk : k ≠ 0) (m n : ℕ) :
    PowerSeries.coeff n ((fSeries ℤ (3 * k) (by positivity)) ^ m) ≡
      PowerSeries.coeff n ((fSeries ℤ k hk) ^ (3 * m)) [ZMOD 3] := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 3).mp ?_
  change (Int.castRingHom (ZMod 3))
      (PowerSeries.coeff n ((fSeries ℤ (3 * k) (by positivity)) ^ m)) =
    (Int.castRingHom (ZMod 3)) (PowerSeries.coeff n ((fSeries ℤ k hk) ^ (3 * m)))
  rw [← PowerSeries.coeff_map (Int.castRingHom (ZMod 3)),
    ← PowerSeries.coeff_map (Int.castRingHom (ZMod 3)),
    (PowerSeries.map (Int.castRingHom (ZMod 3))).map_pow,
    (PowerSeries.map (Int.castRingHom (ZMod 3))).map_pow,
    map_fSeries, map_fSeries, fSeries_three_mul_pow_zmod hk m]

end FrobeniusCongruences

end Papers.arxiv_2303_13376
