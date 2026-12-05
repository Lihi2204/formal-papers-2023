module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjil P. Saikia, Abhishek Sarma, James A.
   Sellers, "Arithmetic properties modulo powers of $2$ for overpartition $k$-tuples with odd
   parts", arXiv:2312.12011, https://arxiv.org/abs/2312.12011. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_12011/README.md.
-/

public import Papers.arxiv_2312_12011.Preliminaries
public import PaperLib.NumberTheory.QSeries.PrimeDissections

/-!
# Theta Dissections and Modular Extraction Helpers

Section 3 Ramanujan theta factorizations and $2$-, $3$-, and prime-$p$ Euler-product dissections
(Baruah--Das, Cui--Gu, and Ahmed--Baruah), together with power-series dissection composition,
modular coefficient-extraction bridges, and $2$-adic Euler-product reductions in `ZMod 4`,
`ZMod 8`, and `ZMod 16` for Manjil P. Saikia, Abhishek Sarma, and James A. Sellers,
*Arithmetic properties modulo powers of $2$ for overpartition $k$-tuples with odd parts*
(`arXiv:2312.12011v1`, `main.tex`, Section 3).

## Main declarations

- **Section 3 theta products and $2$-, $3$-, and prime-$p$ dissections**:
  - `Papers.arxiv_2312_12011.ramanujanPhi_two_dissect`,
    `Papers.arxiv_2312_12011.oddOverpartitionSeries_hirschhorn_sellers_hasProd`,
    `Papers.arxiv_2312_12011.oddOverpartitionSeries_hirschhorn_sellers_tprod`.
  - `Papers.arxiv_2312_12011.bar_das_dissect_f1_sq`,
    `Papers.arxiv_2312_12011.bar_das_dissect_inv_f1_sq`,
    `Papers.arxiv_2312_12011.bar_das_dissect_f1_pow_four`,
    `Papers.arxiv_2312_12011.bar_das_dissect_inv_f1_pow_four`,
    `Papers.arxiv_2312_12011.bar_das_dissect_f1_f2`,
    `Papers.arxiv_2312_12011.bar_das_dissect_f1_cube`.
  - `Papers.arxiv_2312_12011.cuiGu_pentagonal_dissect`,
    `Papers.arxiv_2312_12011.cuiGu_pentagonal_non_cong`,
    `Papers.arxiv_2312_12011.ahmedBaruah_cube_dissect`,
    `Papers.arxiv_2312_12011.ahmedBaruah_tri_non_cong`.
- **Shared dissection composition, modular extraction, and $2$-adic Euler reductions**:
  - `Papers.arxiv_2312_12011.dissect_comp`,
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_modEq_of_dissect_zmod_eq_zero`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq_zero`,
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_modEq_of_dissect_zmod_eq`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq`.
  - `Papers.arxiv_2312_12011.zmod_four_f_pow_four`,
    `Papers.arxiv_2312_12011.zmod_four_inv_f_pow_four`,
    `Papers.arxiv_2312_12011.zmod_four_two_mul_f_sq`,
    `Papers.arxiv_2312_12011.zmod_four_two_mul_inv_f_sq`,
    `Papers.arxiv_2312_12011.zmod_eight_f_pow_eight`,
    `Papers.arxiv_2312_12011.zmod_eight_inv_f_pow_eight`,
    `Papers.arxiv_2312_12011.zmod_eight_two_mul_f_pow_four`,
    `Papers.arxiv_2312_12011.zmod_eight_two_mul_inv_f_pow_four`,
    `Papers.arxiv_2312_12011.zmod_eight_four_mul_f_sq`,
    `Papers.arxiv_2312_12011.zmod_eight_four_mul_inv_f_sq`,
    `Papers.arxiv_2312_12011.zmod_sixteen_f_pow_sixteen`,
    `Papers.arxiv_2312_12011.zmod_sixteen_inv_f_pow_sixteen`,
    `Papers.arxiv_2312_12011.zmod_sixteen_two_mul_f_pow_eight`,
    `Papers.arxiv_2312_12011.zmod_sixteen_two_mul_inv_f_pow_eight`,
    `Papers.arxiv_2312_12011.zmod_sixteen_four_mul_f_pow_four`,
    `Papers.arxiv_2312_12011.zmod_sixteen_four_mul_inv_f_pow_four`,
    `Papers.arxiv_2312_12011.zmod_sixteen_eight_mul_f_sq`,
    `Papers.arxiv_2312_12011.zmod_sixteen_eight_mul_inv_f_sq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12011v1`, Section 3
`\label{sec:prelim}`, `lines 362–436`):
- `\label{lem3}`, `\label{phi-2-dissect}` (`lines 377–382`):
  `Papers.arxiv_2312_12011.ramanujanPhi_two_dissect`.
- `\label{hs-1}` (`lines 384–389`):
  `Papers.arxiv_2312_12011.oddOverpartitionSeries_hirschhorn_sellers_hasProd`,
  `Papers.arxiv_2312_12011.oddOverpartitionSeries_hirschhorn_sellers_tprod`.
- `\label{lem-diss}` (`\label{disf1^2}`, `lines 394–404`):
  `Papers.arxiv_2312_12011.bar_das_dissect_f1_sq`,
  `Papers.arxiv_2312_12011.bar_das_dissect_inv_f1_sq`,
  `Papers.arxiv_2312_12011.bar_das_dissect_f1_pow_four`,
  `Papers.arxiv_2312_12011.bar_das_dissect_inv_f1_pow_four`,
  `Papers.arxiv_2312_12011.bar_das_dissect_f1_f2`,
  `Papers.arxiv_2312_12011.bar_das_dissect_f1_cube`.
- `\label{pdis}` (`lines 407–424`):
  `Papers.arxiv_2312_12011.cuiGu_pentagonal_dissect`,
  `Papers.arxiv_2312_12011.cuiGu_pentagonal_non_cong`.
- `\label{f13dis}` (`lines 426–435`):
  `Papers.arxiv_2312_12011.ahmedBaruah_cube_dissect`,
  `Papers.arxiv_2312_12011.ahmedBaruah_tri_non_cong`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_12011

open Nat.Partition
open PowerSeries (X expand pentagonalSeries ramanujanPhi ramanujanPsi ramanujanTheta)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

private lemma pow_mul_ringInverse_pow' {R : Type*} [CommRing R] {u : R⟦X⟧} (hu : IsUnit u)
    (m : ℕ) : u ^ m * Ring.inverse u ^ m = 1 := by
  rw [← mul_pow, Ring.mul_inverse_cancel u hu, one_pow]

private lemma map_pentagonalSeries_eq {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) :
    PowerSeries.map g (pentagonalSeries R) = pentagonalSeries S := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range _root_.pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma coeff_natCast_mul_powerSeries {R : Type*} [Semiring R] (c : ℕ) (f : R⟦X⟧) (n : ℕ) :
    ((c : R⟦X⟧) * f).coeff n = (c : R) * f.coeff n := by
  rw [← map_natCast (PowerSeries.C : R →+* R⟦X⟧), PowerSeries.coeff_C_mul]

private lemma zmod_natCast_mul_expand_pentagonalSeries_pow {c r M k : ℕ} (hk : k ≠ 0)
    (hr : 1 ≤ r) (hM : c * 2 ^ r = M) :
    (c : (ZMod M)⟦X⟧) * expand k hk (pentagonalSeries (ZMod M)) ^ (2 ^ r) =
      (c : (ZMod M)⟦X⟧) *
        expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk)
          (pentagonalSeries (ZMod M)) ^ (2 ^ (r - 1)) := by
  subst hM
  set U : ℤ⟦X⟧ := expand k hk (pentagonalSeries ℤ) ^ (2 ^ r)
  set V : ℤ⟦X⟧ :=
    expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries ℤ) ^ (2 ^ (r - 1))
  have hL : expand k hk (pentagonalSeries (ZMod (c * 2 ^ r))) ^ (2 ^ r) =
      PowerSeries.map (Int.castRingHom (ZMod (c * 2 ^ r))) U := by
    simp only [U, map_pow, PowerSeries.map_expand, map_pentagonalSeries_eq]
  have hR : expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk)
        (pentagonalSeries (ZMod (c * 2 ^ r))) ^ (2 ^ (r - 1)) =
      PowerSeries.map (Int.castRingHom (ZMod (c * 2 ^ r))) V := by
    simp only [V, map_pow, PowerSeries.map_expand, map_pentagonalSeries_eq]
  rw [hL, hR]
  ext n
  rw [coeff_natCast_mul_powerSeries, coeff_natCast_mul_powerSeries, PowerSeries.coeff_map,
    PowerSeries.coeff_map, eq_intCast, eq_intCast]
  have hmod := PowerSeries.pentagonalSeries_expand_pow_prime_pow_modEq Nat.prime_two hk hr n
  have hdvd : ((c * 2 ^ r : ℕ) : ℤ) ∣ (c : ℤ) * U.coeff n - (c : ℤ) * V.coeff n := by
    rw [← mul_sub, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_dvd_mul_left (c : ℤ) (Int.modEq_iff_dvd.mp hmod.symm)
  have hz : (((c : ℤ) * U.coeff n : ℤ) : ZMod (c * 2 ^ r)) =
      (((c : ℤ) * V.coeff n : ℤ) : ZMod (c * 2 ^ r)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.modEq_iff_dvd.mpr (by
      simpa only [neg_sub] using hdvd.neg_right))
  simpa only [Int.cast_mul, Int.cast_natCast] using hz

private lemma mul_ringInverse_pow_eq_of_mul_pow_eq {R : Type*} [CommRing R] {c u v : R⟦X⟧}
    {a b : ℕ} (hu : IsUnit u) (hv : IsUnit v) (h : c * u ^ a = c * v ^ b) :
    c * Ring.inverse u ^ a = c * Ring.inverse v ^ b := by
  have hu' := pow_mul_ringInverse_pow' hu a
  have hv' := pow_mul_ringInverse_pow' hv b
  calc c * Ring.inverse u ^ a
      = c * (v ^ b * Ring.inverse v ^ b) * Ring.inverse u ^ a := by rw [hv', mul_one]
    _ = (c * v ^ b) * Ring.inverse u ^ a * Ring.inverse v ^ b := by ring
    _ = (c * u ^ a) * Ring.inverse u ^ a * Ring.inverse v ^ b := by rw [h]
    _ = c * (u ^ a * Ring.inverse u ^ a) * Ring.inverse v ^ b := by ring
    _ = c * Ring.inverse v ^ b := by rw [hu', mul_one]

/-! ### Section 3: Theta Factorizations and Dissections of Euler Products -/

/-- Ramanujan's $2$-dissection $\varphi(X) = \varphi(X^4) + 2 X \psi(X^8)$ over any commutative
ring `R`. -/
theorem ramanujanPhi_two_dissect (R : Type*) [CommRing R] :
    ramanujanPhi R =
      expand 4 (NeZero.ne 4) (ramanujanPhi R) +
        2 * X * expand 8 (NeZero.ne 8) (ramanujanPsi R) := by
  nth_rw 1 [PowerSeries.ramanujanPhi_eq_expand_four_add]
  rw [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

/-- Hirschhorn--Sellers infinite theta-product representation of `oddOverpartitionSeries R` in
`PowerSeries.WithPiTopology`. -/
theorem oddOverpartitionSeries_hirschhorn_sellers_hasProd (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦ if i = 0 then ramanujanPhi R
        else expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2)) (ramanujanPhi R) ^ (2 ^ (i - 1)))
      (oddOverpartitionSeries R) :=
  hasProd_oddOverpartitionSeries_ramanujanPhi R

/-- Hirschhorn--Sellers `tprod` factorization
$\sum_{n \ge 0} \overline{p}_o(n) X^n = \varphi(X) \prod_{i \ge 0} \varphi(X^{2^{i+1}})^{2^i}$
over any Hausdorff topological commutative ring `R`. -/
theorem oddOverpartitionSeries_hirschhorn_sellers_tprod (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    oddOverpartitionSeries R = ramanujanPhi R *
        ∏' i : ℕ, expand (2 ^ (i + 1)) (pow_ne_zero (i + 1) (NeZero.ne 2))
          (ramanujanPhi R) ^ (2 ^ i) :=
  oddOverpartitionSeries_eq_ramanujanPhi_mul_tprod R

/-- Baruah--Das $2$-dissection $f_1^2 = f_2 f_8^5 f_4^{-2} f_{16}^{-2} - 2 X f_2 f_{16}^2 f_8^{-1}$
over any commutative ring `R`. -/
theorem bar_das_dissect_f1_sq (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2 *
        Ring.inverse (expand 16 (NeZero.ne 16) (pentagonalSeries R)) ^ 2 -
      2 * X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) :=
  PowerSeries.pentagonalSeries_sq_dissect_two R

/-- Baruah--Das $2$-dissection
$f_1^{-2} = f_8^5 f_2^{-5} f_{16}^{-2} + 2 X f_4^2 f_{16}^2 f_2^{-5} f_8^{-1}$ over any
commutative ring `R`. -/
theorem bar_das_dissect_inv_f1_sq (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R) ^ 2 =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 5 *
        Ring.inverse (expand 16 (NeZero.ne 16) (pentagonalSeries R)) ^ 2 +
      2 * X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 5 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) :=
  PowerSeries.inv_pentagonalSeries_sq_dissect_two R

/-- Baruah--Das $2$-dissection $f_1^4 = f_4^{10} f_2^{-2} f_8^{-4} - 4 X f_2^2 f_8^4 f_4^{-2}$
over any commutative ring `R`. -/
theorem bar_das_dissect_f1_pow_four (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 4 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 10 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) ^ 4 -
      4 * X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2 :=
  PowerSeries.pentagonalSeries_pow_four_dissect_two R

/-- Baruah--Das $2$-dissection
$f_1^{-4} = f_4^{14} f_2^{-14} f_8^{-4} + 4 X f_4^2 f_8^4 f_2^{-10}$ over any commutative ring
`R`. -/
theorem bar_das_dissect_inv_f1_pow_four (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R) ^ 4 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 14 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 14 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) ^ 4 +
      4 * X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 10 :=
  PowerSeries.inv_pentagonalSeries_pow_four_dissect_two R

/-- Baruah--Das $3$-dissection
$f_1 f_2 = f_6 f_9^4 f_3^{-1} f_{18}^{-2} - X f_9 f_{18} - 2 X^2 f_3 f_{18}^4 f_6^{-1} f_9^{-2}$
over any commutative ring `R`. -/
theorem bar_das_dissect_f1_f2 (R : Type*) [CommRing R] :
    pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
        Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) ^ 2 -
      X * expand 9 (NeZero.ne 9) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) -
      2 * X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R)) *
        Ring.inverse (expand 9 (NeZero.ne 9) (pentagonalSeries R)) ^ 2 :=
  PowerSeries.pentagonalSeries_mul_expand_two_dissect_three R

/-- Baruah--Das $3$-dissection
$f_1^3 = f_6 f_9^6 f_3^{-1} f_{18}^{-3} - 3 X f_9^3 + 4 X^3 f_3^2 f_{18}^6 f_6^{-2} f_9^{-3}$
over any commutative ring `R`. -/
theorem bar_das_dissect_f1_cube (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 3 =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
        Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) ^ 3 -
      3 * X * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 +
      4 * X ^ 3 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6 *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R)) ^ 2 *
        Ring.inverse (expand 9 (NeZero.ne 9) (pentagonalSeries R)) ^ 3 :=
  PowerSeries.pentagonalSeries_cube_dissect_three R

/-- Cui--Gu $p$-dissection of $f_1$ for a prime $p > 3$ over any commutative ring `R`, splitting
off the exceptional pivot slice $(-1)^{(\pm p - 1)/6} X^{(p^2 - 1)/24} f_{p^2}$. -/
theorem cuiGu_pentagonal_dissect {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (R : Type*) [CommRing R] :
    pentagonalSeries R =
      (PowerSeries.cuiGuPivot p).negOnePow •
        ((X : R⟦X⟧) ^ ((p ^ 2 - 1) / 24) *
          expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (pentagonalSeries R)) +
      ∑ k ∈ (Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)).erase
          (PowerSeries.cuiGuPivot p),
        k.negOnePow • ((X : R⟦X⟧) ^ _root_.pentagonal (-k) *
          ramanujanTheta (-(X : R⟦X⟧) ^ PowerSeries.cuiGuParamB p k)
            (-(X : R⟦X⟧) ^ PowerSeries.cuiGuParamA p k)) := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp5 : 5 ≤ p := by omega
  nth_rw 1 [PowerSeries.pentagonalSeries_dissect_odd hp_odd hp5 R]
  rw [← Finset.add_sum_erase _ _ (PowerSeries.cuiGuPivot_mem_Icc hp hp3)]
  congr 1
  · rw [PowerSeries.pentagonal_neg_cuiGuPivot_eq hp hp3,
      PowerSeries.cuiGu_ramanujanTheta_exceptional hp5
        (PowerSeries.six_mul_cuiGuPivot_add_one hp hp3) R]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.ramanujanTheta_comm]

/-- Cui--Gu pentagonal non-congruence: for a prime $p > 3$ and any residue
$k \in [-(p - 1)/2, (p - 1)/2]$ distinct from `PowerSeries.cuiGuPivot p`,
$(3k^2 + k)/2 \not\equiv (p^2 - 1)/24 \pmod{p}$. -/
theorem cuiGu_pentagonal_non_cong {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ))
    (hne : k ≠ PowerSeries.cuiGuPivot p) :
    ¬ _root_.pentagonal (-k) ≡ (p ^ 2 - 1) / 24 [MOD p] :=
  PowerSeries.pentagonal_neg_not_modEq_of_ne_pivot hp hp3 hk hne

/-- Ahmed--Baruah $p$-dissection of $f_1^3$ for a prime $p \ge 3$ over any commutative ring `R`,
decomposing $f_1^3$ into $p - 1$ residue slices and $p (-1)^{(p - 1)/2} X^{(p^2 - 1)/8} f_{p^2}^3$.
-/
theorem ahmedBaruah_cube_dissect {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 3 =
      (∑ k ∈ (Finset.range p).erase ((p - 1) / 2),
        ((-1 : R) ^ k) • ((X : R⟦X⟧) ^ (k * (k + 1) / 2) *
          expand p hp.ne_zero (PowerSeries.ahmedBaruahSliceSeries p k R))) +
      ((p : R) * (-1 : R) ^ ((p - 1) / 2)) •
        ((X : R⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
          expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (pentagonalSeries R) ^ 3) :=
  PowerSeries.pentagonalSeries_cube_dissect_odd
    (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hp3 R

/-- Ahmed--Baruah triangular non-congruence: for a prime $p \ge 3$ and $k \le p - 1$ with
$k \ne (p - 1)/2$, $k(k + 1)/2 \not\equiv (p^2 - 1)/8 \pmod{p}$. -/
theorem ahmedBaruah_tri_non_cong {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : k ≤ p - 1)
    (hne : k ≠ (p - 1) / 2) :
    ¬ k * (k + 1) / 2 ≡ (p ^ 2 - 1) / 8 [MOD p] :=
  PowerSeries.ahmedBaruah_tri_not_modEq hp hp3
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩)

/-! ### Shared Power-Series Dissection and `ZMod` Extraction Helpers -/

/-- Iterated dissection composition: extracting the $(m, r)$-dissection of the $(k, s)$-dissection
of $f \in R[\![X]\!]$ yields the $(k m, k r + s)$-dissection of $f$. -/
theorem dissect_comp (R : Type*) [Semiring R] (m r k s : ℕ) (f : R⟦X⟧) :
    PowerSeries.dissect m r (PowerSeries.dissect k s f) =
      PowerSeries.dissect (k * m) (k * r + s) f := by
  ext n
  simp only [PowerSeries.coeff_dissect]
  congr 2
  ring

/-- Vanishing of `PowerSeries.dissect m r (oddOverpartitionMultiSeries (ZMod M) k)` implies
$\overline{OPT}_k(m n + r) \equiv 0 \pmod{M}$ for every $n \in \mathbb{N}$. -/
theorem oddOverpartitionMultiCount_modEq_of_dissect_zmod_eq_zero {M k m r : ℕ}
    (h : PowerSeries.dissect m r (oddOverpartitionMultiSeries (ZMod M) k) = 0) (n : ℕ) :
    oddOverpartitionMultiCount k (m * n + r) ≡ 0 [MOD M] := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_dissect, coeff_oddOverpartitionMultiSeries, map_zero] at hc
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hc)

/-- Vanishing of `PowerSeries.dissect m r (oddOverpartitionTripleSeries (ZMod M))` implies
$\overline{OPT}(m n + r) \equiv 0 \pmod{M}$ for every $n \in \mathbb{N}$. -/
theorem oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq_zero {M m r : ℕ}
    (h : PowerSeries.dissect m r (oddOverpartitionTripleSeries (ZMod M)) = 0) (n : ℕ) :
    oddOverpartitionTripleCount (m * n + r) ≡ 0 [MOD M] := by
  rw [oddOverpartitionTripleSeries_def] at h
  rw [oddOverpartitionTripleCount_def]
  exact oddOverpartitionMultiCount_modEq_of_dissect_zmod_eq_zero h n

/-- Equality of two dissections of `oddOverpartitionMultiSeries (ZMod M)` implies coefficientwise
congruence modulo `M`. -/
theorem oddOverpartitionMultiCount_modEq_of_dissect_zmod_eq {M k₁ k₂ m₁ r₁ m₂ r₂ : ℕ}
    (h : PowerSeries.dissect m₁ r₁ (oddOverpartitionMultiSeries (ZMod M) k₁) =
      PowerSeries.dissect m₂ r₂ (oddOverpartitionMultiSeries (ZMod M) k₂))
    (n : ℕ) :
    oddOverpartitionMultiCount k₁ (m₁ * n + r₁) ≡
      oddOverpartitionMultiCount k₂ (m₂ * n + r₂) [MOD M] := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, coeff_oddOverpartitionMultiSeries,
    coeff_oddOverpartitionMultiSeries] at hc
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hc

/-- Equality of two dissections of `oddOverpartitionTripleSeries (ZMod M)` implies
$\overline{OPT}(m_1 n + r_1) \equiv \overline{OPT}(m_2 n + r_2) \pmod{M}$ for all $n$. -/
theorem oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq {M m₁ r₁ m₂ r₂ : ℕ}
    (h : PowerSeries.dissect m₁ r₁ (oddOverpartitionTripleSeries (ZMod M)) =
      PowerSeries.dissect m₂ r₂ (oddOverpartitionTripleSeries (ZMod M)))
    (n : ℕ) :
    oddOverpartitionTripleCount (m₁ * n + r₁) ≡
      oddOverpartitionTripleCount (m₂ * n + r₂) [MOD M] := by
  rw [oddOverpartitionTripleSeries_def] at h
  rw [oddOverpartitionTripleCount_def, oddOverpartitionTripleCount_def]
  exact oddOverpartitionMultiCount_modEq_of_dissect_zmod_eq h n

/-! ### Power-of-2 Euler-Product Reductions in `ZMod 4`, `ZMod 8`, and `ZMod 16` -/

/-- Modulo-$4$ Euler relation $f_k^4 = f_{2k}^2$ in `(ZMod 4)⟦X⟧`. -/
theorem zmod_four_f_pow_four {k : ℕ} (hk : k ≠ 0) :
    expand k hk (pentagonalSeries (ZMod 4)) ^ 4 =
      expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 4)) ^ 2 :=
  PowerSeries.zmod_four_pentagonalSeries_expand_pow_four hk

/-- Modulo-$4$ inverse Euler relation $f_k^{-4} = f_{2k}^{-2}$ in `(ZMod 4)⟦X⟧`. -/
theorem zmod_four_inv_f_pow_four {k : ℕ} (hk : k ≠ 0) :
    Ring.inverse (expand k hk (pentagonalSeries (ZMod 4))) ^ 4 =
      Ring.inverse
        (expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 4))) ^ 2 := by
  simpa only [one_mul] using mul_ringInverse_pow_eq_of_mul_pow_eq (c := 1)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 4) hk)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 4) (mul_ne_zero (NeZero.ne 2) hk))
    (by simpa only [one_mul] using zmod_four_f_pow_four hk)

/-- Modulo-$4$ scaled Euler relation $2 f_k^2 = 2 f_{2k}$ in `(ZMod 4)⟦X⟧`. -/
theorem zmod_four_two_mul_f_sq {k : ℕ} (hk : k ≠ 0) :
    2 * expand k hk (pentagonalSeries (ZMod 4)) ^ 2 =
      2 * expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 4)) := by
  simpa using zmod_natCast_mul_expand_pentagonalSeries_pow (c := 2) (r := 1) (M := 4) hk
    (by decide) (by decide)

/-- Modulo-$4$ scaled inverse Euler relation $2 f_k^{-2} = 2 f_{2k}^{-1}$ in `(ZMod 4)⟦X⟧`. -/
theorem zmod_four_two_mul_inv_f_sq {k : ℕ} (hk : k ≠ 0) :
    2 * Ring.inverse (expand k hk (pentagonalSeries (ZMod 4))) ^ 2 =
      2 * Ring.inverse
        (expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 4))) := by
  simpa only [pow_one] using mul_ringInverse_pow_eq_of_mul_pow_eq (c := 2) (a := 2) (b := 1)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 4) hk)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 4) (mul_ne_zero (NeZero.ne 2) hk))
    (by simpa only [pow_one] using zmod_four_two_mul_f_sq hk)

/-- Modulo-$8$ Euler relation $f_k^8 = f_{2k}^4$ in `(ZMod 8)⟦X⟧`. -/
theorem zmod_eight_f_pow_eight {k : ℕ} (hk : k ≠ 0) :
    expand k hk (pentagonalSeries (ZMod 8)) ^ 8 =
      expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 8)) ^ 4 :=
  PowerSeries.zmod_eight_pentagonalSeries_expand_pow_eight hk

/-- Modulo-$8$ inverse Euler relation $f_k^{-8} = f_{2k}^{-4}$ in `(ZMod 8)⟦X⟧`. -/
theorem zmod_eight_inv_f_pow_eight {k : ℕ} (hk : k ≠ 0) :
    Ring.inverse (expand k hk (pentagonalSeries (ZMod 8))) ^ 8 =
      Ring.inverse
        (expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 8))) ^ 4 := by
  simpa only [one_mul] using mul_ringInverse_pow_eq_of_mul_pow_eq (c := 1)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) hk)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (mul_ne_zero (NeZero.ne 2) hk))
    (by simpa only [one_mul] using zmod_eight_f_pow_eight hk)

/-- Modulo-$8$ scaled Euler relation $2 f_k^4 = 2 f_{2k}^2$ in `(ZMod 8)⟦X⟧`. -/
theorem zmod_eight_two_mul_f_pow_four {k : ℕ} (hk : k ≠ 0) :
    2 * expand k hk (pentagonalSeries (ZMod 8)) ^ 4 =
      2 * expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 8)) ^ 2 := by
  simpa using zmod_natCast_mul_expand_pentagonalSeries_pow (c := 2) (r := 2) (M := 8) hk
    (by decide) (by decide)

/-- Modulo-$8$ scaled inverse Euler relation $2 f_k^{-4} = 2 f_{2k}^{-2}$ in `(ZMod 8)⟦X⟧`. -/
theorem zmod_eight_two_mul_inv_f_pow_four {k : ℕ} (hk : k ≠ 0) :
    2 * Ring.inverse (expand k hk (pentagonalSeries (ZMod 8))) ^ 4 =
      2 * Ring.inverse
        (expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 8))) ^ 2 :=
  mul_ringInverse_pow_eq_of_mul_pow_eq
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) hk)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (mul_ne_zero (NeZero.ne 2) hk))
    (zmod_eight_two_mul_f_pow_four hk)

/-- Modulo-$8$ scaled Euler relation $4 f_k^2 = 4 f_{2k}$ in `(ZMod 8)⟦X⟧`. -/
theorem zmod_eight_four_mul_f_sq {k : ℕ} (hk : k ≠ 0) :
    4 * expand k hk (pentagonalSeries (ZMod 8)) ^ 2 =
      4 * expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 8)) := by
  simpa using zmod_natCast_mul_expand_pentagonalSeries_pow (c := 4) (r := 1) (M := 8) hk
    (by decide) (by decide)

/-- Modulo-$8$ scaled inverse Euler relation $4 f_k^{-2} = 4 f_{2k}^{-1}$ in `(ZMod 8)⟦X⟧`. -/
theorem zmod_eight_four_mul_inv_f_sq {k : ℕ} (hk : k ≠ 0) :
    4 * Ring.inverse (expand k hk (pentagonalSeries (ZMod 8))) ^ 2 =
      4 * Ring.inverse
        (expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 8))) := by
  simpa only [pow_one] using mul_ringInverse_pow_eq_of_mul_pow_eq (c := 4) (a := 2) (b := 1)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) hk)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 8) (mul_ne_zero (NeZero.ne 2) hk))
    (by simpa only [pow_one] using zmod_eight_four_mul_f_sq hk)

/-- Modulo-$16$ Euler relation $f_k^{16} = f_{2k}^8$ in `(ZMod 16)⟦X⟧`. -/
theorem zmod_sixteen_f_pow_sixteen {k : ℕ} (hk : k ≠ 0) :
    expand k hk (pentagonalSeries (ZMod 16)) ^ 16 =
      expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 16)) ^ 8 :=
  PowerSeries.zmod_sixteen_pentagonalSeries_expand_pow_sixteen hk

/-- Modulo-$16$ inverse Euler relation $f_k^{-16} = f_{2k}^{-8}$ in `(ZMod 16)⟦X⟧`. -/
theorem zmod_sixteen_inv_f_pow_sixteen {k : ℕ} (hk : k ≠ 0) :
    Ring.inverse (expand k hk (pentagonalSeries (ZMod 16))) ^ 16 =
      Ring.inverse
        (expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 16))) ^ 8 := by
  simpa only [one_mul] using mul_ringInverse_pow_eq_of_mul_pow_eq (c := 1)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 16) hk)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 16) (mul_ne_zero (NeZero.ne 2) hk))
    (by simpa only [one_mul] using zmod_sixteen_f_pow_sixteen hk)

/-- Modulo-$16$ scaled Euler relation $2 f_k^8 = 2 f_{2k}^4$ in `(ZMod 16)⟦X⟧`. -/
theorem zmod_sixteen_two_mul_f_pow_eight {k : ℕ} (hk : k ≠ 0) :
    2 * expand k hk (pentagonalSeries (ZMod 16)) ^ 8 =
      2 * expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 16)) ^ 4 := by
  simpa using zmod_natCast_mul_expand_pentagonalSeries_pow (c := 2) (r := 3) (M := 16) hk
    (by decide) (by decide)

/-- Modulo-$16$ scaled inverse Euler relation $2 f_k^{-8} = 2 f_{2k}^{-4}$ in `(ZMod 16)⟦X⟧`. -/
theorem zmod_sixteen_two_mul_inv_f_pow_eight {k : ℕ} (hk : k ≠ 0) :
    2 * Ring.inverse (expand k hk (pentagonalSeries (ZMod 16))) ^ 8 =
      2 * Ring.inverse
        (expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 16))) ^ 4 :=
  mul_ringInverse_pow_eq_of_mul_pow_eq
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 16) hk)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 16) (mul_ne_zero (NeZero.ne 2) hk))
    (zmod_sixteen_two_mul_f_pow_eight hk)

/-- Modulo-$16$ scaled Euler relation $4 f_k^4 = 4 f_{2k}^2$ in `(ZMod 16)⟦X⟧`. -/
theorem zmod_sixteen_four_mul_f_pow_four {k : ℕ} (hk : k ≠ 0) :
    4 * expand k hk (pentagonalSeries (ZMod 16)) ^ 4 =
      4 * expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 16)) ^ 2 := by
  simpa using zmod_natCast_mul_expand_pentagonalSeries_pow (c := 4) (r := 2) (M := 16) hk
    (by decide) (by decide)

/-- Modulo-$16$ scaled inverse Euler relation $4 f_k^{-4} = 4 f_{2k}^{-2}$ in `(ZMod 16)⟦X⟧`. -/
theorem zmod_sixteen_four_mul_inv_f_pow_four {k : ℕ} (hk : k ≠ 0) :
    4 * Ring.inverse (expand k hk (pentagonalSeries (ZMod 16))) ^ 4 =
      4 * Ring.inverse
        (expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 16))) ^ 2 :=
  mul_ringInverse_pow_eq_of_mul_pow_eq
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 16) hk)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 16) (mul_ne_zero (NeZero.ne 2) hk))
    (zmod_sixteen_four_mul_f_pow_four hk)

/-- Modulo-$16$ scaled Euler relation $8 f_k^2 = 8 f_{2k}$ in `(ZMod 16)⟦X⟧`. -/
theorem zmod_sixteen_eight_mul_f_sq {k : ℕ} (hk : k ≠ 0) :
    8 * expand k hk (pentagonalSeries (ZMod 16)) ^ 2 =
      8 * expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 16)) := by
  simpa using zmod_natCast_mul_expand_pentagonalSeries_pow (c := 8) (r := 1) (M := 16) hk
    (by decide) (by decide)

/-- Modulo-$16$ scaled inverse Euler relation $8 f_k^{-2} = 8 f_{2k}^{-1}$ in `(ZMod 16)⟦X⟧`. -/
theorem zmod_sixteen_eight_mul_inv_f_sq {k : ℕ} (hk : k ≠ 0) :
    8 * Ring.inverse (expand k hk (pentagonalSeries (ZMod 16))) ^ 2 =
      8 * Ring.inverse
        (expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 16))) := by
  simpa only [pow_one] using mul_ringInverse_pow_eq_of_mul_pow_eq (c := 8) (a := 2) (b := 1)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 16) hk)
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 16) (mul_ne_zero (NeZero.ne 2) hk))
    (by simpa only [pow_one] using zmod_sixteen_eight_mul_f_sq hk)

end Papers.arxiv_2312_12011
