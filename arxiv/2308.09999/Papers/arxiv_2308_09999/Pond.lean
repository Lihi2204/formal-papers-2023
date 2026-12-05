module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, "Elementary Proofs of
   Congruences for POND and PEND Partitions", arXiv:2308.09999,
   https://arxiv.org/abs/2308.09999. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09999.Defs

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2308_09999.Dissections
import Papers.arxiv_2308_09999.ThetaIdentities

/-!
# Generating Function and Congruences for POND Partitions

Formalizes Section 3 and the POND theorems of Section 1 from Sellers' paper on POND and PEND
partitions: the $q$-Pochhammer generating function for $\mathrm{pond}(n)$, its explicit
$3$-dissection, Ramanujan-type congruences modulo $2$, $3$, and $4$, the internal congruence
modulo $3$, the infinite family of non-nested congruences modulo $3$, and concrete low-weight
evaluations.

## Main declarations

* `Papers.arxiv_2308_09999.pond_genfn`, `Papers.arxiv_2308_09999.coeff_pond_genfn`:
  the generating function $\sum_{n \ge 0} \mathrm{pond}(n) X^n =
  \frac{f_4 f_6^2}{f_2^2 f_3 f_{12}}$ over any commutative ring $R$ and its coefficient bridge.
* `Papers.arxiv_2308_09999.pond_dissect_zero`, `Papers.arxiv_2308_09999.pond_dissect_one`,
  `Papers.arxiv_2308_09999.pond_dissect_two`:
  the $3$-dissection components of `pondSeries R`.
* `Papers.arxiv_2308_09999.pond_dissect_3n2_mod3`,
  `Papers.arxiv_2308_09999.pond_dissect_9n8_mod3`,
  `Papers.arxiv_2308_09999.pond_dissect_27n17_mod3`,
  `Papers.arxiv_2308_09999.f1_pow8_add_two_X_f4_pow8_zmod3`:
  the modulo-$3$ generating-series congruences for $\mathrm{pond}(3n+2)$, $\mathrm{pond}(9n+8)$,
  and $\mathrm{pond}(27n+17)$ together with $f_1^8 + 2 X f_4^8 \equiv f_2^4 \pmod{3}$.
* `Papers.arxiv_2308_09999.pond_mod2`, `Papers.arxiv_2308_09999.pond_mod4`,
  `Papers.arxiv_2308_09999.pond_mod3`, `Papers.arxiv_2308_09999.pond_congs`:
  the arithmetic congruences $\mathrm{pond}(3n+2) \equiv 0 \pmod{2}$,
  $\mathrm{pond}(3n+1) \equiv 0 \pmod{4}$, and $\mathrm{pond}(27n+26) \equiv 0 \pmod{3}$.
* `Papers.arxiv_2308_09999.pond_internal`:
  the internal congruence $\mathrm{pond}(27n+17) \equiv \mathrm{pond}(3n+2) \pmod{3}$.
* `Papers.arxiv_2308_09999.dvd_pond_shift`,
  `Papers.arxiv_2308_09999.pond_infinite_family_congs`:
  the infinite family $\mathrm{pond}(3^{2\alpha+1} n + (23 \cdot 3^{2\alpha} + 1)/8) \equiv 0
  \pmod{3}$ for all $\alpha \ge 1$ and $n \ge 0$.
* `Papers.arxiv_2308_09999.pond_two`, `Papers.arxiv_2308_09999.pond_three`,
  `Papers.arxiv_2308_09999.pond_four`:
  concrete low-weight evaluations $\mathrm{pond}(2) = 2$, $\mathrm{pond}(3) = 1$, and
  $\mathrm{pond}(4) = 4$ (matching OEIS A265256).

## Source correspondence

Corresponds to Section 1 (Theorem 1 `\label{thm:pond_congs}`, Theorem 3 `\label{thm:pond_internal}`,
Theorem 5 `\label{thm:pond_infinite_family_congs}`) and Section 3 (`\label{sec:pond}`:
Theorem 15 `\label{thm:pond_genfn}`, Eqs. (3.1)–(3.3)
`\label{pond3n0_genfn}`–`\label{pond3n2_genfn}`, Eq. (3.4) `\label{3n2_mod3}`, Eq. (3.5)
`\label{27n17_mod3}`, and proofs of Theorems 1, 3, and 5) of `main.tex` (`arXiv:2308.09999`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09999

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Private Helper Lemmas -/

private lemma fSeries_one_eq (R : Type*) [CommRing R] :
    fSeries R 1 = pentagonalSeries R := by
  rw [fSeries_def, expand_one, AlgHom.id_apply]

private lemma fi (R : Type*) [CommRing R] (r : ℕ) (hr : r ≠ 0 := by decide) :
    fSeries R r hr * invFSeries R r hr = 1 :=
  fSeries_mul_invFSeries R r hr

private lemma fSeries_congr (R : Type*) [CommRing R] (a b : ℕ) (h : a = b)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) :
    fSeries R a ha = fSeries R b hb := by
  subst h; rfl

private lemma invFSeries_congr (R : Type*) [CommRing R] (a b : ℕ) (h : a = b)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) :
    invFSeries R a ha = invFSeries R b hb := by
  subst h; rfl

private lemma expand3_fSeries (R : Type*) [CommRing R] (a b : ℕ)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) (h : 3 * a = b := by decide) :
    expand 3 (NeZero.ne 3) (fSeries R a ha) = fSeries R b hb := by
  rw [expand_fSeries R (NeZero.ne 3) ha]
  exact fSeries_congr R (3 * a) b h (mul_ne_zero (NeZero.ne 3) ha) hb

private lemma expand3_invFSeries (R : Type*) [CommRing R] (a b : ℕ)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) (h : 3 * a = b := by decide) :
    expand 3 (NeZero.ne 3) (invFSeries R a ha) = invFSeries R b hb := by
  rw [expand_invFSeries R (NeZero.ne 3) ha]
  exact invFSeries_congr R (3 * a) b h (mul_ne_zero (NeZero.ne 3) ha) hb

private lemma expand2_fSeries (R : Type*) [CommRing R] (a b : ℕ)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) (h : 2 * a = b := by decide) :
    expand 2 (NeZero.ne 2) (fSeries R a ha) = fSeries R b hb := by
  rw [expand_fSeries R (NeZero.ne 2) ha]
  exact fSeries_congr R (2 * a) b h (mul_ne_zero (NeZero.ne 2) ha) hb

private lemma expand2_invFSeries (R : Type*) [CommRing R] (a b : ℕ)
    (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide) (h : 2 * a = b := by decide) :
    expand 2 (NeZero.ne 2) (invFSeries R a ha) = invFSeries R b hb := by
  rw [expand_invFSeries R (NeZero.ne 2) ha]
  exact invFSeries_congr R (2 * a) b h (mul_ne_zero (NeZero.ne 2) ha) hb

private lemma dissect3_X_pow_mul_expand {R : Type*} [CommRing R] (r k : ℕ) (hr : r < 3)
    (g : R⟦X⟧) :
    dissect 3 r ((X : R⟦X⟧) ^ k * expand 3 (NeZero.ne 3) g) =
      if k % 3 = r then (X : R⟦X⟧) ^ (k / 3) * g else 0 := by
  have hk : (X : R⟦X⟧) ^ k * expand 3 (NeZero.ne 3) g =
      (X : R⟦X⟧) ^ (k % 3) * expand 3 (NeZero.ne 3) ((X : R⟦X⟧) ^ (k / 3) * g) := by
    rw [map_mul, map_pow, expand_X, ← pow_mul, ← mul_assoc, ← pow_add, Nat.mod_add_div]
  rw [hk, dissect_mul_expand (NeZero.ne 3) hr]
  have hmod : k % 3 < 3 := Nat.mod_lt k (by decide)
  have hrem : dissect 3 r ((X : R⟦X⟧) ^ (k % 3)) = if k % 3 = r then 1 else 0 := by
    ext n
    rw [coeff_dissect, coeff_X_pow]
    by_cases hkr : k % 3 = r
    · rw [hkr, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), coeff_one]
      by_cases hn : n = 0
      · subst hn; simp
      · have hne : 3 * n + r ≠ r := by omega
        simp [hn]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr), map_zero]
      have hne : 3 * n + r ≠ k % 3 := by omega
      simp [hne]
  rw [hrem]
  split_ifs <;> simp

private lemma dissect3_expand {R : Type*} [CommRing R] (r : ℕ) (hr : r < 3) (g : R⟦X⟧) :
    dissect 3 r (expand 3 (NeZero.ne 3) g) = if r = 0 then g else 0 := by
  have h := dissect3_X_pow_mul_expand r 0 hr g
  simp only [pow_zero, one_mul, Nat.zero_mod, Nat.zero_div, eq_comm (a := (0 : ℕ))] at h
  exact h

private lemma dissect3_X_mul_expand {R : Type*} [CommRing R] (r : ℕ) (hr : r < 3) (g : R⟦X⟧) :
    dissect 3 r ((X : R⟦X⟧) * expand 3 (NeZero.ne 3) g) = if r = 1 then g else 0 := by
  have h := dissect3_X_pow_mul_expand r 1 hr g
  rw [pow_one, show (1 : ℕ) % 3 = 1 by decide, show (1 : ℕ) / 3 = 0 by decide,
    pow_zero, one_mul] at h
  simpa [eq_comm] using h

private lemma eq_of_dissect3 {R : Type*} [CommRing R] {f g0 g1 g2 : R⟦X⟧}
    (h : f = expand 3 (NeZero.ne 3) g0 + (X : R⟦X⟧) * expand 3 (NeZero.ne 3) g1 +
      (X : R⟦X⟧) ^ 2 * expand 3 (NeZero.ne 3) g2) :
    dissect 3 0 f = g0 ∧ dissect 3 1 f = g1 ∧ dissect 3 2 f = g2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [h, dissect_add, dissect_add, dissect3_expand _ (by decide),
      dissect3_X_mul_expand _ (by decide), dissect3_X_pow_mul_expand _ 2 (by decide)]
    simp

/-! ### Generating Function for POND Partitions -/

private lemma summable_X_pow_mul_int {m : ℕ} (hm : m ≠ 0) :
    Summable fun j : ℕ ↦ ((X : ℤ⟦X⟧) ^ m) ^ j :=
  WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp [hm])

private lemma pondFactor_even_mul_int (m : ℕ) :
    (1 + ∑' j : ℕ, (if Odd (2 * (m + 1)) ∧ j + 1 = 1 then (0 : ℤ) else 1) •
        (X : ℤ⟦X⟧) ^ (2 * (m + 1) * (j + 1))) *
      (1 - (X : ℤ⟦X⟧) ^ (2 * (m + 1))) = 1 := by
  have hev : ¬ Odd (2 * (m + 1)) := Nat.not_odd_iff_even.mpr ⟨m + 1, by ring⟩
  have hs : Summable fun j : ℕ ↦ ((X : ℤ⟦X⟧) ^ (2 * (m + 1))) ^ j :=
    summable_X_pow_mul_int (by omega)
  have htsum :
      (1 + ∑' j : ℕ, (if Odd (2 * (m + 1)) ∧ j + 1 = 1 then (0 : ℤ) else 1) •
        (X : ℤ⟦X⟧) ^ (2 * (m + 1) * (j + 1))) =
      ∑' j : ℕ, ((X : ℤ⟦X⟧) ^ (2 * (m + 1))) ^ j := by
    rw [hs.tsum_eq_zero_add, pow_zero]
    congr 1
    refine tsum_congr fun j ↦ ?_
    rw [ite_eq_right_iff.mpr (fun ⟨h, _⟩ ↦ absurd h hev), one_smul, pow_mul]
  rw [htsum]
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

private lemma pondFactor_odd_mul_int (m : ℕ) :
    (1 + ∑' j : ℕ, (if Odd (2 * m + 1) ∧ j + 1 = 1 then (0 : ℤ) else 1) •
        (X : ℤ⟦X⟧) ^ ((2 * m + 1) * (j + 1))) *
      ((1 - (X : ℤ⟦X⟧) ^ (2 * m + 1)) * (1 + (X : ℤ⟦X⟧) ^ (2 * m + 1))) =
      1 + (X : ℤ⟦X⟧) ^ (3 * (2 * m + 1)) := by
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hs : Summable fun j : ℕ ↦ ((X : ℤ⟦X⟧) ^ (2 * m + 1)) ^ j :=
    summable_X_pow_mul_int (by omega)
  have hs1 : Summable fun j : ℕ ↦ ((X : ℤ⟦X⟧) ^ (2 * m + 1)) ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr hs
  have hsplit : ∑' j : ℕ, ((X : ℤ⟦X⟧) ^ (2 * m + 1)) ^ j =
      1 + ((X : ℤ⟦X⟧) ^ (2 * m + 1) +
        ∑' j : ℕ, ((X : ℤ⟦X⟧) ^ (2 * m + 1)) ^ (j + 2)) := by
    rw [hs.tsum_eq_zero_add, pow_zero, hs1.tsum_eq_zero_add, pow_one]
  let w : ℕ → ℕ → ℤ := fun i c ↦ if Odd i ∧ c = 1 then 0 else 1
  have hwsum : Summable fun j : ℕ ↦
      w (2 * m + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((2 * m + 1) * (j + 1)) :=
    Nat.Partition.summable_genFun_term w (2 * m)
  have hwt : ∑' j : ℕ, (if Odd (2 * m + 1) ∧ j + 1 = 1 then (0 : ℤ) else 1) •
      (X : ℤ⟦X⟧) ^ ((2 * m + 1) * (j + 1)) =
      ∑' j : ℕ, ((X : ℤ⟦X⟧) ^ (2 * m + 1)) ^ (j + 2) := by
    change ∑' j : ℕ, w (2 * m + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((2 * m + 1) * (j + 1)) = _
    rw [hwsum.tsum_eq_zero_add]
    dsimp only [w]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hodd, rfl⟩ h), zero_smul, zero_add]
    refine tsum_congr fun j ↦ ?_
    rw [ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ by omega), one_smul, pow_mul]
  have hgeom : (∑' j : ℕ, ((X : ℤ⟦X⟧) ^ (2 * m + 1)) ^ j) *
      (1 - (X : ℤ⟦X⟧) ^ (2 * m + 1)) = 1 :=
    WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  have htsum :
      (1 + ∑' j : ℕ, (if Odd (2 * m + 1) ∧ j + 1 = 1 then (0 : ℤ) else 1) •
        (X : ℤ⟦X⟧) ^ ((2 * m + 1) * (j + 1))) =
      (∑' j : ℕ, ((X : ℤ⟦X⟧) ^ (2 * m + 1)) ^ j) - (X : ℤ⟦X⟧) ^ (2 * m + 1) := by
    rw [hwt, hsplit]; ring
  rw [htsum]
  calc ((∑' j : ℕ, ((X : ℤ⟦X⟧) ^ (2 * m + 1)) ^ j) - (X : ℤ⟦X⟧) ^ (2 * m + 1)) *
        ((1 - (X : ℤ⟦X⟧) ^ (2 * m + 1)) * (1 + (X : ℤ⟦X⟧) ^ (2 * m + 1)))
      = ((∑' j : ℕ, ((X : ℤ⟦X⟧) ^ (2 * m + 1)) ^ j) * (1 - (X : ℤ⟦X⟧) ^ (2 * m + 1)) -
          (X : ℤ⟦X⟧) ^ (2 * m + 1) * (1 - (X : ℤ⟦X⟧) ^ (2 * m + 1))) *
          (1 + (X : ℤ⟦X⟧) ^ (2 * m + 1)) := by ring
    _ = (1 - (X : ℤ⟦X⟧) ^ (2 * m + 1) * (1 - (X : ℤ⟦X⟧) ^ (2 * m + 1))) *
          (1 + (X : ℤ⟦X⟧) ^ (2 * m + 1)) := by rw [hgeom]
    _ = 1 + ((X : ℤ⟦X⟧) ^ (2 * m + 1)) ^ 3 := by ring
    _ = 1 + (X : ℤ⟦X⟧) ^ (3 * (2 * m + 1)) := by rw [← pow_mul, mul_comm]

private lemma pondSeries_mul_denom_int :
    pondSeries ℤ * fSeries ℤ 2 (by decide) ^ 2 * fSeries ℤ 3 (by decide) *
        fSeries ℤ 12 (by decide) =
      fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide) ^ 2 := by
  let w : ℕ → ℕ → ℤ := fun i c ↦ if Odd i ∧ c = 1 then 0 else 1
  have hgen : HasProd (fun i : ℕ ↦ 1 + ∑' j : ℕ, w (i + 1) (j + 1) •
      (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) (pondSeries ℤ) := by
    rw [pondSeries_eq_genFun ℤ]
    exact Nat.Partition.hasProd_genFun w
  let A : ℤ⟦X⟧ := ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))
  let B : ℤ⟦X⟧ := ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))
  have hA_eq : (fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ 2) ^ n) =
      fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * n + 1) := by
    funext n; rw [← pow_mul, ← pow_succ']
  have hB_eq : (fun n : ℕ ↦ 1 + (X : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ 2) ^ n) =
      fun n : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (2 * n + 1) := by
    funext n; rw [← pow_mul, ← pow_succ']
  have hA_mult : Multipliable fun n : ℕ ↦ (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) := by
    have h := multipliable_one_sub_mul_pow (X : ℤ⟦X⟧) (q := (X : ℤ⟦X⟧) ^ 2) (by simp)
    rwa [hA_eq] at h
  have hB_mult : Multipliable fun n : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1)) := by
    have h := multipliable_one_add_mul_pow (X : ℤ⟦X⟧) (q := (X : ℤ⟦X⟧) ^ 2) (by simp)
    rwa [hB_eq] at h
  have hA : HasProd (fun n : ℕ ↦ (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) A := hA_mult.hasProd
  have hB : HasProd (fun n : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))) B := hB_mult.hasProd
  have hF2 : HasProd (fun m : ℕ ↦ (1 - (X : ℤ⟦X⟧) ^ (2 * (m + 1))))
      (fSeries ℤ 2 (by decide)) := by
    rw [fSeries_def]
    exact (PowerSeries.hasProd_expand_comp
      (WithPiTopology.hasProd_one_sub_X_pow ℤ) 2 (NeZero.ne 2)).congr_fun fun m ↦ by
        simp [← pow_mul]
  let fac : ℕ → ℤ⟦X⟧ := fun i ↦
    if Even (i + 1) then (1 - (X : ℤ⟦X⟧) ^ (i + 1))
    else (1 - (X : ℤ⟦X⟧) ^ (i + 1)) * (1 + (X : ℤ⟦X⟧) ^ (i + 1))
  have hfac_even : HasProd (fun m : ℕ ↦ fac (2 * m)) (A * B) := by
    refine (hA.mul hB).congr_fun fun m ↦ ?_
    have hno : ¬ Even (2 * m + 1) := by simp
    simp [fac, hno]
  have hfac_odd : HasProd (fun m : ℕ ↦ fac (2 * m + 1)) (fSeries ℤ 2 (by decide)) := by
    refine hF2.congr_fun fun m ↦ ?_
    simp [fac, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
  have hfac : HasProd fac (A * B * fSeries ℤ 2 (by decide)) :=
    hfac_even.even_mul_odd hfac_odd
  have hC : HasProd (fun m : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (3 * (2 * m + 1))))
      (expand 3 (NeZero.ne 3) B) :=
    (PowerSeries.hasProd_expand_comp hB 3 (NeZero.ne 3)).congr_fun fun m ↦ by
      simp [← pow_mul]
  have hrhs : HasProd (fun i : ℕ ↦
      (1 + ∑' j : ℕ, w (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) * fac i)
      (expand 3 (NeZero.ne 3) B * 1) := by
    refine HasProd.even_mul_odd ?_ ?_
    · refine hC.congr_fun fun m ↦ ?_
      have hno : ¬ Even (2 * m + 1) := by simp
      dsimp only [fac, w]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]
      exact pondFactor_odd_mul_int m
    · refine hasProd_one.congr_fun fun m ↦ ?_
      have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
      have h2m : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      dsimp only [fac, w]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h), h2m]
      exact pondFactor_even_mul_int m
  have hkey : pondSeries ℤ * (A * B * fSeries ℤ 2 (by decide)) = expand 3 (NeZero.ne 3) B := by
    simpa only [mul_one] using (hgen.mul hfac).unique hrhs
  have hAF : A * fSeries ℤ 2 (by decide) = fSeries ℤ 1 := by
    rw [fSeries_def, fSeries_one_eq]
    exact tprod_one_sub_odd_mul_expand_two (R := ℤ)
  have hBAF : B * A * fSeries ℤ 4 (by decide) = fSeries ℤ 2 (by decide) := by
    rw [fSeries_def, fSeries_def, tprod_one_add_odd_mul_tprod_one_sub_odd]
    exact tprod_one_sub_four_add_two_mul_expand_four (R := ℤ)
  have hB14 : B * fSeries ℤ 1 * fSeries ℤ 4 (by decide) = fSeries ℤ 2 (by decide) ^ 2 := by
    calc B * fSeries ℤ 1 * fSeries ℤ 4 (by decide)
        = B * (A * fSeries ℤ 2 (by decide)) * fSeries ℤ 4 (by decide) := by rw [hAF]
      _ = (B * A * fSeries ℤ 4 (by decide)) * fSeries ℤ 2 (by decide) := by ring
      _ = fSeries ℤ 2 (by decide) ^ 2 := by rw [hBAF, sq]
  have hB312 : expand 3 (NeZero.ne 3) B * fSeries ℤ 3 (by decide) *
      fSeries ℤ 12 (by decide) = fSeries ℤ 6 (by decide) ^ 2 := by
    have h3 := congrArg (expand 3 (NeZero.ne 3)) hB14
    simp only [map_mul, map_pow] at h3
    rwa [expand3_fSeries ℤ 1 3, expand3_fSeries ℤ 4 12, expand3_fSeries ℤ 2 6] at h3
  have hsq : fSeries ℤ 2 (by decide) ^ 2 =
      fSeries ℤ 2 (by decide) * (B * A * fSeries ℤ 4 (by decide)) := by
    rw [hBAF, sq]
  calc pondSeries ℤ * fSeries ℤ 2 (by decide) ^ 2 * fSeries ℤ 3 (by decide) *
          fSeries ℤ 12 (by decide)
      = (pondSeries ℤ * (A * B * fSeries ℤ 2 (by decide))) *
          fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide) * fSeries ℤ 4 (by decide) := by
        rw [hsq]; ring
    _ = (expand 3 (NeZero.ne 3) B * fSeries ℤ 3 (by decide) * fSeries ℤ 12 (by decide)) *
          fSeries ℤ 4 (by decide) := by rw [hkey]
    _ = fSeries ℤ 4 (by decide) * fSeries ℤ 6 (by decide) ^ 2 := by rw [hB312]; ring

/-- Generating function for `pond`:
$\sum_{n \ge 0} \mathrm{pond}(n) X^n = \frac{f_4 f_6^2}{f_2^2 f_3 f_{12}}$
over any commutative ring $R$. -/
theorem pond_genfn (R : Type*) [CommRing R] :
    pondSeries R =
      fSeries R 4 (by decide) * fSeries R 6 (by decide) ^ 2 *
        invFSeries R 2 (by decide) ^ 2 * invFSeries R 3 (by decide) *
        invFSeries R 12 (by decide) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) pondSeries_mul_denom_int
  simp only [map_mul, map_pow, map_pondSeries, map_fSeries] at hmap
  set F2 := fSeries R 2 (by decide); set F3 := fSeries R 3 (by decide)
  set F4 := fSeries R 4 (by decide); set F6 := fSeries R 6 (by decide)
  set F12 := fSeries R 12 (by decide)
  set I2 := invFSeries R 2 (by decide); set I3 := invFSeries R 3 (by decide)
  set I12 := invFSeries R 12 (by decide)
  have hi2 : F2 * I2 = 1 := fi R 2
  have hi3 : F3 * I3 = 1 := fi R 3
  have hi12 : F12 * I12 = 1 := fi R 12
  calc pondSeries R
      = pondSeries R * (F2 * I2) ^ 2 * (F3 * I3) * (F12 * I12) := by
        rw [hi2, hi3, hi12, one_pow, mul_one, mul_one, mul_one]
    _ = (pondSeries R * F2 ^ 2 * F3 * F12) * I2 ^ 2 * I3 * I12 := by ring
    _ = F4 * F6 ^ 2 * I2 ^ 2 * I3 * I12 := by rw [hmap]

/-- Coefficient bridge from the combinatorial count `pond n` to the $q$-series quotient
$f_4 f_6^2 / (f_2^2 f_3 f_{12})$. -/
theorem coeff_pond_genfn (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (fSeries R 4 (by decide) * fSeries R 6 (by decide) ^ 2 *
      invFSeries R 2 (by decide) ^ 2 * invFSeries R 3 (by decide) *
      invFSeries R 12 (by decide)) = (pond n : R) := by
  rw [← pond_genfn R, coeff_pondSeries]

/-! ### Three-Dissection of the POND Generating Function -/

private lemma pondSeries_dissect3_eq (R : Type*) [CommRing R] :
    pondSeries R =
      expand 3 (NeZero.ne 3) (fSeries R 4 (by decide) ^ 3 * fSeries R 6 (by decide) ^ 6 *
          invFSeries R 1 * invFSeries R 2 (by decide) ^ 6 * invFSeries R 12 (by decide) ^ 3) +
        (X : R⟦X⟧) * expand 3 (NeZero.ne 3) (4 * (X : R⟦X⟧) * fSeries R 4 (by decide) *
          fSeries R 12 (by decide) ^ 3 * invFSeries R 1 * invFSeries R 2 (by decide) ^ 4) +
        (X : R⟦X⟧) ^ 2 * expand 3 (NeZero.ne 3) (2 * fSeries R 4 (by decide) ^ 2 *
          fSeries R 6 (by decide) ^ 3 * invFSeries R 1 * invFSeries R 2 (by decide) ^ 5) := by
  have h42 := congrArg (expand 2 (NeZero.ne 2)) (f2_over_f1squared R)
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X] at h42
  rw [expand2_fSeries R 2 4, expand2_fSeries R 6 12, expand2_fSeries R 9 18,
    expand2_fSeries R 18 36, expand2_invFSeries R 1 2, expand2_invFSeries R 3 6,
    expand2_invFSeries R 18 36] at h42
  set F3 := fSeries R 3 (by decide); set F4 := fSeries R 4 (by decide)
  set F6 := fSeries R 6 (by decide); set F12 := fSeries R 12 (by decide)
  set F18 := fSeries R 18 (by decide); set F36 := fSeries R 36 (by decide)
  set I2 := invFSeries R 2 (by decide); set I3 := invFSeries R 3 (by decide)
  set I6 := invFSeries R 6 (by decide); set I12 := invFSeries R 12 (by decide)
  set I36 := invFSeries R 36 (by decide)
  have hi6 : F6 * I6 = 1 := fi R 6
  have hi12 : F12 * I12 = 1 := fi R 12
  have hE0 : expand 3 (NeZero.ne 3) (fSeries R 4 (by decide) ^ 3 * fSeries R 6 (by decide) ^ 6 *
      invFSeries R 1 * invFSeries R 2 (by decide) ^ 6 * invFSeries R 12 (by decide) ^ 3) =
      F12 ^ 3 * F18 ^ 6 * I3 * I6 ^ 6 * I36 ^ 3 := by
    simp only [map_mul, map_pow]
    rw [expand3_fSeries R 4 12, expand3_fSeries R 6 18, expand3_invFSeries R 1 3,
      expand3_invFSeries R 2 6, expand3_invFSeries R 12 36]
  have hE1 : expand 3 (NeZero.ne 3) (4 * (X : R⟦X⟧) * fSeries R 4 (by decide) *
      fSeries R 12 (by decide) ^ 3 * invFSeries R 1 * invFSeries R 2 (by decide) ^ 4) =
      4 * (X : R⟦X⟧) ^ 3 * F12 * F36 ^ 3 * I3 * I6 ^ 4 := by
    simp only [map_mul, map_pow, map_ofNat, expand_X]
    rw [expand3_fSeries R 4 12, expand3_fSeries R 12 36, expand3_invFSeries R 1 3,
      expand3_invFSeries R 2 6]
  have hE2 : expand 3 (NeZero.ne 3) (2 * fSeries R 4 (by decide) ^ 2 *
      fSeries R 6 (by decide) ^ 3 * invFSeries R 1 * invFSeries R 2 (by decide) ^ 5) =
      2 * F12 ^ 2 * F18 ^ 3 * I3 * I6 ^ 5 := by
    simp only [map_mul, map_pow, map_ofNat]
    rw [expand3_fSeries R 4 12, expand3_fSeries R 6 18, expand3_invFSeries R 1 3,
      expand3_invFSeries R 2 6]
  rw [hE0, hE1, hE2]
  have hgen : pondSeries R = (F4 * I2 ^ 2) * (F6 ^ 2 * I3 * I12) := by
    rw [pond_genfn R]; ring
  rw [hgen, h42]
  calc (F12 ^ 4 * F18 ^ 6 * I6 ^ 8 * I36 ^ 3 +
          2 * (X : R⟦X⟧) ^ 2 * F12 ^ 3 * F18 ^ 3 * I6 ^ 7 +
          4 * ((X : R⟦X⟧) ^ 2) ^ 2 * F12 ^ 2 * F36 ^ 3 * I6 ^ 6) * (F6 ^ 2 * I3 * I12)
      = (F6 * I6) ^ 2 * (F12 * I12) * (F12 ^ 3 * F18 ^ 6 * I3 * I6 ^ 6 * I36 ^ 3) +
          (X : R⟦X⟧) * ((F6 * I6) ^ 2 * (F12 * I12) *
            (4 * (X : R⟦X⟧) ^ 3 * F12 * F36 ^ 3 * I3 * I6 ^ 4)) +
          (X : R⟦X⟧) ^ 2 * ((F6 * I6) ^ 2 * (F12 * I12) *
            (2 * F12 ^ 2 * F18 ^ 3 * I3 * I6 ^ 5)) := by ring
    _ = _ := by rw [hi6, hi12]; ring

/-- Component $3n$ of the $3$-dissection of `pondSeries R`:
$\sum_{n \ge 0} \mathrm{pond}(3n) X^n = \frac{f_4^3 f_6^6}{f_1 f_2^6 f_{12}^3}$. -/
theorem pond_dissect_zero (R : Type*) [CommRing R] :
    dissect 3 0 (pondSeries R) =
      fSeries R 4 (by decide) ^ 3 * fSeries R 6 (by decide) ^ 6 *
        invFSeries R 1 * invFSeries R 2 (by decide) ^ 6 * invFSeries R 12 (by decide) ^ 3 :=
  (eq_of_dissect3 (pondSeries_dissect3_eq R)).1

/-- Component $3n + 1$ of the $3$-dissection of `pondSeries R`:
$\sum_{n \ge 0} \mathrm{pond}(3n + 1) X^n = 4 X \frac{f_4 f_{12}^3}{f_1 f_2^4}$. -/
theorem pond_dissect_one (R : Type*) [CommRing R] :
    dissect 3 1 (pondSeries R) =
      4 * (X : R⟦X⟧) * fSeries R 4 (by decide) * fSeries R 12 (by decide) ^ 3 *
        invFSeries R 1 * invFSeries R 2 (by decide) ^ 4 :=
  (eq_of_dissect3 (pondSeries_dissect3_eq R)).2.1

/-- Component $3n + 2$ of the $3$-dissection of `pondSeries R`:
$\sum_{n \ge 0} \mathrm{pond}(3n + 2) X^n = 2 \frac{f_4^2 f_6^3}{f_1 f_2^5}$. -/
theorem pond_dissect_two (R : Type*) [CommRing R] :
    dissect 3 2 (pondSeries R) =
      2 * fSeries R 4 (by decide) ^ 2 * fSeries R 6 (by decide) ^ 3 *
        invFSeries R 1 * invFSeries R 2 (by decide) ^ 5 :=
  (eq_of_dissect3 (pondSeries_dissect3_eq R)).2.2

/-! ### Congruences Modulo 2, 3, and 4 and Internal Congruence -/

/-- For all $n$, $\mathrm{pond}(3n + 2) \equiv 0 \pmod{2}$. -/
theorem pond_mod2 (n : ℕ) : pond (3 * n + 2) ≡ 0 [MOD 2] := by
  have h := congrArg (coeff n) (pond_dissect_two (ZMod 2))
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [coeff_dissect, coeff_pondSeries, h2] at h
  simp only [zero_mul, map_zero] at h
  exact (ZMod.natCast_eq_natCast_iff _ 0 2).mp (by simpa using h)

/-- For all $n$, $\mathrm{pond}(3n + 1) \equiv 0 \pmod{4}$. -/
theorem pond_mod4 (n : ℕ) : pond (3 * n + 1) ≡ 0 [MOD 4] := by
  have h := congrArg (coeff n) (pond_dissect_one (ZMod 4))
  have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [← map_ofNat C 4, show (4 : ZMod 4) = 0 by decide, map_zero]
  rw [coeff_dissect, coeff_pondSeries, h4] at h
  simp only [zero_mul, map_zero] at h
  exact (ZMod.natCast_eq_natCast_iff _ 0 4).mp (by simpa using h)

private lemma fSeries_three_zmod3 (a b : ℕ) (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide)
    (h : 3 * a = b := by decide) :
    fSeries (ZMod 3) b hb = fSeries (ZMod 3) a ha ^ 3 := by
  rw [← fSeries_congr (ZMod 3) (3 * a) b h (mul_ne_zero (by decide) ha) hb]
  exact fSeries_three_mul_zmod3 (Nat.pos_of_ne_zero ha)

private lemma invFSeries_three_zmod3 (a b : ℕ) (ha : a ≠ 0 := by decide) (hb : b ≠ 0 := by decide)
    (h : 3 * a = b := by decide) :
    invFSeries (ZMod 3) b hb = invFSeries (ZMod 3) a ha ^ 3 := by
  rw [← invFSeries_congr (ZMod 3) (3 * a) b h (mul_ne_zero (by decide) ha) hb]
  exact invFSeries_three_mul_zmod3 (Nat.pos_of_ne_zero ha)

/-- Equation (3.4):
$\sum_{n \ge 0} \mathrm{pond}(3n + 2) X^n \equiv 2 \frac{f_4^2 f_2^4}{f_1} \pmod{3}$. -/
theorem pond_dissect_3n2_mod3 :
    dissect 3 2 (pondSeries (ZMod 3)) =
      2 * fSeries (ZMod 3) 4 (by decide) ^ 2 * fSeries (ZMod 3) 2 (by decide) ^ 4 *
        invFSeries (ZMod 3) 1 := by
  rw [pond_dissect_two (ZMod 3), fSeries_three_zmod3 2 6]
  set F2 := fSeries (ZMod 3) 2 (by decide); set F4 := fSeries (ZMod 3) 4 (by decide)
  set I1 := invFSeries (ZMod 3) 1; set I2 := invFSeries (ZMod 3) 2 (by decide)
  have hi2 : F2 * I2 = 1 := fi (ZMod 3) 2
  calc 2 * F4 ^ 2 * (F2 ^ 3) ^ 3 * I1 * I2 ^ 5
      = 2 * F4 ^ 2 * F2 ^ 4 * I1 * (F2 * I2) ^ 5 := by ring
    _ = 2 * F4 ^ 2 * F2 ^ 4 * I1 := by rw [hi2, one_pow, mul_one]

/-- Modulo-$3$ generating function for $\mathrm{pond}(9n + 8)$:
$\sum_{n \ge 0} \mathrm{pond}(9n + 8) X^n \equiv 2 \frac{f_4}{f_1} \frac{f_3^2}{f_{12}}
\left(f_6^4 + X^2 \frac{f_{12}^8}{f_6^4}\right) \pmod{3}$. -/
theorem pond_dissect_9n8_mod3 :
    dissect 3 2 (dissect 3 2 (pondSeries (ZMod 3))) =
      2 * (fSeries (ZMod 3) 4 (by decide) * invFSeries (ZMod 3) 1) *
        (fSeries (ZMod 3) 3 (by decide) ^ 2 * invFSeries (ZMod 3) 12 (by decide)) *
        (fSeries (ZMod 3) 6 (by decide) ^ 4 +
          (X : (ZMod 3)⟦X⟧) ^ 2 * fSeries (ZMod 3) 12 (by decide) ^ 8 *
            invFSeries (ZMod 3) 6 (by decide) ^ 4) := by
  set F2 := fSeries (ZMod 3) 2 (by decide); set F3 := fSeries (ZMod 3) 3 (by decide)
  set F4 := fSeries (ZMod 3) 4 (by decide); set F6 := fSeries (ZMod 3) 6 (by decide)
  set F12 := fSeries (ZMod 3) 12 (by decide); set I1 := invFSeries (ZMod 3) 1
  set I2 := invFSeries (ZMod 3) 2 (by decide); set I3 := invFSeries (ZMod 3) 3 (by decide)
  set I4 := invFSeries (ZMod 3) 4 (by decide); set I6 := invFSeries (ZMod 3) 6 (by decide)
  set I12 := invFSeries (ZMod 3) 12 (by decide)
  have hi2 : F2 * I2 = 1 := fi (ZMod 3) 2; have hi4 : F4 * I4 = 1 := fi (ZMod 3) 4
  have hi6 : F6 * I6 = 1 := fi (ZMod 3) 6; have hi12 : F12 * I12 = 1 := fi (ZMod 3) 12
  have hfac : dissect 3 2 (pondSeries (ZMod 3)) =
      2 * (F6 * F12) * (F2 ^ 2 * I1) * (I2 * I4) := by
    rw [pond_dissect_3n2_mod3]
    rw [show F6 = F2 ^ 3 from fSeries_three_zmod3 2 6,
      show F12 = F4 ^ 3 from fSeries_three_zmod3 4 12]
    calc 2 * F4 ^ 2 * F2 ^ 4 * I1
        = 2 * F4 ^ 2 * F2 ^ 4 * I1 * (F2 * I2) * (F4 * I4) := by rw [hi2, hi4, mul_one, mul_one]
      _ = _ := by ring
  have hinv24 := congrArg (expand 2 (NeZero.ne 2)) (one_over_f1f2 (ZMod 3))
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, expand_X] at hinv24
  rw [expand2_invFSeries (ZMod 3) 1 2, expand2_invFSeries (ZMod 3) 2 4,
    expand2_fSeries (ZMod 3) 9 18, expand2_fSeries (ZMod 3) 18 36,
    expand2_invFSeries (ZMod 3) 3 6, expand2_invFSeries (ZMod 3) 6 12,
    expand2_invFSeries (ZMod 3) 9 18, expand2_invFSeries (ZMod 3) 18 36] at hinv24
  have h3zero : (3 : (ZMod 3)⟦X⟧) = 0 := by
    rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  have h4one : (4 : (ZMod 3)⟦X⟧) = 1 := by
    rw [← map_ofNat C 4, show (4 : ZMod 3) = 1 by decide, map_one]
  rw [h3zero, h4one, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, add_zero,
    one_mul] at hinv24
  set a0 := F2 * F3 ^ 2 * I1 * I6; set a1 := F6 ^ 2 * I3
  set b0 := F6 ^ 9 * I2 ^ 6 * I4 ^ 2 * I12 ^ 3; set b2 := F6 ^ 6 * I2 ^ 5 * I4 ^ 3
  set b6 := F12 ^ 6 * I2 ^ 3 * I4 ^ 5; set b8 := F12 ^ 9 * I2 ^ 2 * I4 ^ 6 * I6 ^ 3
  have hprod : dissect 3 2 (pondSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3) (2 * (F2 * F4) * (a0 * b0 + (X : (ZMod 3)⟦X⟧) * (a1 * b2) -
          2 * (X : (ZMod 3)⟦X⟧) ^ 2 * (a0 * b6) + (X : (ZMod 3)⟦X⟧) ^ 3 * (a1 * b8))) +
        (X : (ZMod 3)⟦X⟧) * expand 3 (NeZero.ne 3) (2 * (F2 * F4) *
          (a1 * b0 - 2 * (X : (ZMod 3)⟦X⟧) ^ 2 * (a1 * b6))) +
        (X : (ZMod 3)⟦X⟧) ^ 2 * expand 3 (NeZero.ne 3) (2 * (F2 * F4) *
          (a0 * b2 + (X : (ZMod 3)⟦X⟧) ^ 2 * (a0 * b8))) := by
    rw [hfac, f2squared_over_f1 (ZMod 3), hinv24]
    dsimp only [F2, F3, F4, F6, F12, I1, I2, I3, I4, I6, I12, a0, a1, b0, b2, b6, b8]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, expand_X]
    rw [expand3_fSeries (ZMod 3) 2 6, expand3_fSeries (ZMod 3) 3 9,
      expand3_fSeries (ZMod 3) 4 12, expand3_fSeries (ZMod 3) 6 18,
      expand3_fSeries (ZMod 3) 12 36, expand3_invFSeries (ZMod 3) 1 3,
      expand3_invFSeries (ZMod 3) 2 6, expand3_invFSeries (ZMod 3) 3 9,
      expand3_invFSeries (ZMod 3) 4 12, expand3_invFSeries (ZMod 3) 6 18,
      expand3_invFSeries (ZMod 3) 12 36]
    ring
  rw [(eq_of_dissect3 hprod).2.2]
  have hI6 : I2 ^ 3 = I6 := (invFSeries_three_zmod3 2 6).symm
  have hI12 : I4 ^ 3 = I12 := (invFSeries_three_zmod3 4 12).symm
  dsimp only [a0, b2, b8]
  calc 2 * (F2 * F4) * (F2 * F3 ^ 2 * I1 * I6 * (F6 ^ 6 * I2 ^ 5 * I4 ^ 3) +
          (X : (ZMod 3)⟦X⟧) ^ 2 * (F2 * F3 ^ 2 * I1 * I6 * (F12 ^ 9 * I2 ^ 2 * I4 ^ 6 * I6 ^ 3)))
      = (F2 * I2) ^ 2 * (I2 ^ 3 * F6) * (F6 * I6) *
            (2 * (F4 * I1) * (F3 ^ 2 * I4 ^ 3) * F6 ^ 4) +
          (F2 * I2) ^ 2 * (F12 * I4 ^ 3) *
            (2 * (F4 * I1) * (F3 ^ 2 * I4 ^ 3) * ((X : (ZMod 3)⟦X⟧) ^ 2 * F12 ^ 8 * I6 ^ 4)) := by
        ring
    _ = (F2 * I2) ^ 2 * (F6 * I6) ^ 2 * (2 * (F4 * I1) * (F3 ^ 2 * I12) * F6 ^ 4) +
          (F2 * I2) ^ 2 * (F12 * I12) *
            (2 * (F4 * I1) * (F3 ^ 2 * I12) * ((X : (ZMod 3)⟦X⟧) ^ 2 * F12 ^ 8 * I6 ^ 4)) := by
        rw [hI6, hI12]; ring
    _ = _ := by rw [hi2, hi6, hi12]; ring

private lemma dissect3_2_dissect3_2_pondSeries_zmod3_split :
    dissect 3 2 (dissect 3 2 (pondSeries (ZMod 3))) =
      expand 3 (NeZero.ne 3)
          ((2 * fSeries (ZMod 3) 1 ^ 2 * invFSeries (ZMod 3) 4 (by decide)) *
            ((fSeries (ZMod 3) 4 (by decide) * fSeries (ZMod 3) 6 (by decide) ^ 4 *
                invFSeries (ZMod 3) 1 ^ 3 * invFSeries (ZMod 3) 12 (by decide) ^ 2) *
              fSeries (ZMod 3) 2 (by decide) ^ 4 +
            (X : (ZMod 3)⟦X⟧) *
              (fSeries (ZMod 3) 2 (by decide) ^ 2 * fSeries (ZMod 3) 3 (by decide) ^ 3 *
                fSeries (ZMod 3) 12 (by decide) * invFSeries (ZMod 3) 1 ^ 4 *
                invFSeries (ZMod 3) 6 (by decide) ^ 2) *
              (fSeries (ZMod 3) 4 (by decide) ^ 8 * invFSeries (ZMod 3) 2 (by decide) ^ 4))) +
        (X : (ZMod 3)⟦X⟧) * expand 3 (NeZero.ne 3)
          ((2 * fSeries (ZMod 3) 1 ^ 2 * invFSeries (ZMod 3) 4 (by decide)) *
            ((fSeries (ZMod 3) 2 (by decide) ^ 2 * fSeries (ZMod 3) 3 (by decide) ^ 3 *
                fSeries (ZMod 3) 12 (by decide) * invFSeries (ZMod 3) 1 ^ 4 *
                invFSeries (ZMod 3) 6 (by decide) ^ 2) *
              fSeries (ZMod 3) 2 (by decide) ^ 4 +
            2 * (X : (ZMod 3)⟦X⟧) *
              (fSeries (ZMod 3) 2 (by decide) * fSeries (ZMod 3) 6 (by decide) *
                fSeries (ZMod 3) 12 (by decide) * invFSeries (ZMod 3) 1 ^ 3) *
              (fSeries (ZMod 3) 4 (by decide) ^ 8 * invFSeries (ZMod 3) 2 (by decide) ^ 4))) +
        (X : (ZMod 3)⟦X⟧) ^ 2 * expand 3 (NeZero.ne 3)
          ((2 * fSeries (ZMod 3) 1 ^ 2 * invFSeries (ZMod 3) 4 (by decide)) *
            ((fSeries (ZMod 3) 4 (by decide) * fSeries (ZMod 3) 6 (by decide) ^ 4 *
                invFSeries (ZMod 3) 1 ^ 3 * invFSeries (ZMod 3) 12 (by decide) ^ 2) *
              (fSeries (ZMod 3) 4 (by decide) ^ 8 * invFSeries (ZMod 3) 2 (by decide) ^ 4) +
            2 * (fSeries (ZMod 3) 2 (by decide) * fSeries (ZMod 3) 6 (by decide) *
                fSeries (ZMod 3) 12 (by decide) * invFSeries (ZMod 3) 1 ^ 3) *
              fSeries (ZMod 3) 2 (by decide) ^ 4)) := by
  rw [pond_dissect_9n8_mod3, f4_over_f1 (ZMod 3)]
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X]
  rw [expand3_fSeries (ZMod 3) 1 3, expand3_fSeries (ZMod 3) 2 6,
    expand3_fSeries (ZMod 3) 3 9, expand3_fSeries (ZMod 3) 4 12,
    expand3_fSeries (ZMod 3) 6 18, expand3_fSeries (ZMod 3) 12 36,
    expand3_invFSeries (ZMod 3) 1 3, expand3_invFSeries (ZMod 3) 2 6,
    expand3_invFSeries (ZMod 3) 4 12, expand3_invFSeries (ZMod 3) 6 18,
    expand3_invFSeries (ZMod 3) 12 36]
  ring

private lemma dissect3_2_cubed_pondSeries_zmod3 :
    dissect 3 2 (dissect 3 2 (dissect 3 2 (pondSeries (ZMod 3)))) = 0 := by
  rw [(eq_of_dissect3 dissect3_2_dissect3_2_pondSeries_zmod3_split).2.2]
  set F1 := fSeries (ZMod 3) 1; set F2 := fSeries (ZMod 3) 2 (by decide)
  set F4 := fSeries (ZMod 3) 4 (by decide); set F6 := fSeries (ZMod 3) 6 (by decide)
  set F12 := fSeries (ZMod 3) 12 (by decide)
  set I1 := invFSeries (ZMod 3) 1; set I2 := invFSeries (ZMod 3) 2 (by decide)
  set I4 := invFSeries (ZMod 3) 4 (by decide); set I12 := invFSeries (ZMod 3) 12 (by decide)
  have hi1 : F1 * I1 = 1 := fi (ZMod 3) 1; have hi2 : F2 * I2 = 1 := fi (ZMod 3) 2
  have hi12 : F12 * I12 = 1 := fi (ZMod 3) 12
  have hF6_3 : F6 ^ 3 = F2 ^ 9 := by rw [show F6 = F2 ^ 3 from fSeries_three_zmod3 2 6]; ring
  have hF12 : F4 ^ 3 = F12 := (fSeries_three_zmod3 4 12).symm
  have h6zero : (6 : (ZMod 3)⟦X⟧) = 0 := by
    rw [← map_ofNat C 6, show (6 : ZMod 3) = 0 by decide, map_zero]
  calc (2 * F1 ^ 2 * I4) * ((F4 * F6 ^ 4 * I1 ^ 3 * I12 ^ 2) * (F4 ^ 8 * I2 ^ 4) +
          2 * (F2 * F6 * F12 * I1 ^ 3) * F2 ^ 4)
      = 2 * (F1 * I1) ^ 2 * I1 * I4 * (F4 ^ 3) ^ 3 * F6 * F6 ^ 3 * I2 ^ 4 * I12 ^ 2 +
          4 * (F1 * I1) ^ 2 * (I1 * I4 * F2 ^ 5 * F6 * F12) := by ring
    _ = 2 * (F1 * I1) ^ 2 * (F2 * I2) ^ 4 * (F12 * I12) ^ 2 * (I1 * I4 * F2 ^ 5 * F6 * F12) +
          4 * (F1 * I1) ^ 2 * (I1 * I4 * F2 ^ 5 * F6 * F12) := by
        rw [hF12, hF6_3]; ring
    _ = 6 * (I1 * I4 * F2 ^ 5 * F6 * F12) := by rw [hi1, hi2, hi12]; ring
    _ = 0 := by rw [h6zero]; ring

/-- For all $n$, $\mathrm{pond}(27n + 26) \equiv 0 \pmod{3}$. -/
theorem pond_mod3 (n : ℕ) : pond (27 * n + 26) ≡ 0 [MOD 3] := by
  have h := congrArg (coeff n) dissect3_2_cubed_pondSeries_zmod3
  rw [coeff_dissect, coeff_dissect, coeff_dissect, coeff_pondSeries, map_zero] at h
  have hidx : 3 * (3 * (3 * n + 2) + 2) + 2 = 27 * n + 26 := by omega
  rw [hidx] at h
  exact (ZMod.natCast_eq_natCast_iff _ 0 3).mp (by simpa using h)

/-- Combined Ramanujan-type congruences for $\mathrm{pond}(n)$:
$\mathrm{pond}(3n + 2) \equiv 0 \pmod{2}$, $\mathrm{pond}(27n + 26) \equiv 0 \pmod{3}$, and
$\mathrm{pond}(3n + 1) \equiv 0 \pmod{4}$. -/
theorem pond_congs (n : ℕ) :
    pond (3 * n + 2) ≡ 0 [MOD 2] ∧ pond (27 * n + 26) ≡ 0 [MOD 3] ∧
      pond (3 * n + 1) ≡ 0 [MOD 4] :=
  ⟨pond_mod2 n, pond_mod3 n, pond_mod4 n⟩

/-- Modulo-$3$ consequence of Lemma 13:
$f_1^8 + 2 X f_4^8 \equiv f_2^4 \pmod{3}$ in `(ZMod 3)⟦X⟧`. -/
theorem f1_pow8_add_two_X_f4_pow8_zmod3 :
    fSeries (ZMod 3) 1 ^ 8 + 2 * (X : (ZMod 3)⟦X⟧) * fSeries (ZMod 3) 4 (by decide) ^ 8 =
      fSeries (ZMod 3) 2 (by decide) ^ 4 := by
  have h0 := H_22_7_5 (ZMod 3)
  rw [fSeries_three_zmod3 1 3, fSeries_three_zmod3 4 12, fSeries_three_zmod3 2 6,
    invFSeries_three_zmod3 4 12] at h0
  set F1 := fSeries (ZMod 3) 1; set F2 := fSeries (ZMod 3) 2 (by decide)
  set F4 := fSeries (ZMod 3) 4 (by decide)
  set I1 := invFSeries (ZMod 3) 1; set I2 := invFSeries (ZMod 3) 2 (by decide)
  set I4 := invFSeries (ZMod 3) 4 (by decide)
  have hi1 : F1 * I1 = 1 := fi (ZMod 3) 1
  have hi2 : F2 * I2 = 1 := fi (ZMod 3) 2
  have hi4 : F4 * I4 = 1 := fi (ZMod 3) 4
  have hneg : (-1 : (ZMod 3)⟦X⟧) = 2 := by
    rw [← map_ofNat (C : ZMod 3 →+* (ZMod 3)⟦X⟧) 2,
      ← map_one (C : ZMod 3 →+* (ZMod 3)⟦X⟧), ← map_neg, show (-1 : ZMod 3) = 2 by decide]
  have h0' : F1 ^ 8 * (F1 * I1) + (-1 : (ZMod 3)⟦X⟧) * (X : (ZMod 3)⟦X⟧) * F4 ^ 8 * (F4 * I4) =
      (F4 * I4) ^ 3 * (F2 * I2) ^ 2 * F2 ^ 4 := by
    calc _ = (F1 ^ 3) ^ 3 * I1 - (X : (ZMod 3)⟦X⟧) * (F4 ^ 3) ^ 3 * I4 := by ring
      _ = _ := by rw [h0]; ring
  rw [hi1, hi2, hi4, hneg] at h0'
  simpa only [one_pow, mul_one, one_mul] using h0'

/-- Equation (3.5):
$\sum_{n \ge 0} \mathrm{pond}(27n + 17) X^n \equiv 2 \frac{f_4^2}{f_1}
\left(f_1^8 + 2 X f_4^8\right) \pmod{3}$. -/
theorem pond_dissect_27n17_mod3 :
    dissect 3 1 (dissect 3 2 (dissect 3 2 (pondSeries (ZMod 3)))) =
      2 * fSeries (ZMod 3) 4 (by decide) ^ 2 * invFSeries (ZMod 3) 1 *
        (fSeries (ZMod 3) 1 ^ 8 +
          2 * (X : (ZMod 3)⟦X⟧) * fSeries (ZMod 3) 4 (by decide) ^ 8) := by
  rw [(eq_of_dissect3 dissect3_2_dissect3_2_pondSeries_zmod3_split).2.1]
  set F1 := fSeries (ZMod 3) 1; set F2 := fSeries (ZMod 3) 2 (by decide)
  set F3 := fSeries (ZMod 3) 3 (by decide); set F4 := fSeries (ZMod 3) 4 (by decide)
  set F6 := fSeries (ZMod 3) 6 (by decide); set F12 := fSeries (ZMod 3) 12 (by decide)
  set I1 := invFSeries (ZMod 3) 1; set I2 := invFSeries (ZMod 3) 2 (by decide)
  set I4 := invFSeries (ZMod 3) 4 (by decide); set I6 := invFSeries (ZMod 3) 6 (by decide)
  have hi1 : F1 * I1 = 1 := fi (ZMod 3) 1; have hi2 : F2 * I2 = 1 := fi (ZMod 3) 2
  have hi4 : F4 * I4 = 1 := fi (ZMod 3) 4
  have hF3 : F3 = F1 ^ 3 := fSeries_three_zmod3 1 3
  have hF6 : F6 = F2 ^ 3 := fSeries_three_zmod3 2 6
  have hF12 : F12 = F4 ^ 3 := fSeries_three_zmod3 4 12
  have hI6 : I6 = I2 ^ 3 := invFSeries_three_zmod3 2 6
  calc (2 * F1 ^ 2 * I4) * ((F2 ^ 2 * F3 ^ 3 * F12 * I1 ^ 4 * I6 ^ 2) * F2 ^ 4 +
          2 * (X : (ZMod 3)⟦X⟧) * (F2 * F6 * F12 * I1 ^ 3) * (F4 ^ 8 * I2 ^ 4))
      = (2 * F1 ^ 2 * I4) * ((F2 ^ 2 * (F1 ^ 3) ^ 3 * F4 ^ 3 * I1 ^ 4 * (I2 ^ 3) ^ 2) * F2 ^ 4 +
          2 * (X : (ZMod 3)⟦X⟧) * (F2 * F2 ^ 3 * F4 ^ 3 * I1 ^ 3) * (F4 ^ 8 * I2 ^ 4)) := by
        rw [hF3, hF6, hF12, hI6]
    _ = 2 * F4 ^ 2 * I1 * ((F1 * I1) ^ 3 * (F2 * I2) ^ 6 * (F4 * I4) * F1 ^ 8 +
          (F1 * I1) ^ 2 * (F2 * I2) ^ 4 * (F4 * I4) * (2 * (X : (ZMod 3)⟦X⟧) * F4 ^ 8)) := by
        ring
    _ = 2 * F4 ^ 2 * I1 * (F1 ^ 8 + 2 * (X : (ZMod 3)⟦X⟧) * F4 ^ 8) := by
        rw [hi1, hi2, hi4]; ring

private lemma dissect3_1_dissect3_2_sq_pondSeries_zmod3 :
    dissect 3 1 (dissect 3 2 (dissect 3 2 (pondSeries (ZMod 3)))) =
      dissect 3 2 (pondSeries (ZMod 3)) := by
  rw [pond_dissect_27n17_mod3, f1_pow8_add_two_X_f4_pow8_zmod3, pond_dissect_3n2_mod3]
  ring

/-- Internal congruence modulo $3$: $\mathrm{pond}(27n + 17) \equiv \mathrm{pond}(3n + 2)
\pmod{3}$ for all $n$. -/
theorem pond_internal (n : ℕ) : pond (27 * n + 17) ≡ pond (3 * n + 2) [MOD 3] := by
  have h := congrArg (coeff n) dissect3_1_dissect3_2_sq_pondSeries_zmod3
  rw [coeff_dissect, coeff_dissect, coeff_dissect, coeff_dissect, coeff_pondSeries,
    coeff_pondSeries] at h
  have hidx : 3 * (3 * (3 * n + 1) + 2) + 2 = 27 * n + 17 := by omega
  rw [hidx] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ 3).mp h

/-! ### Infinite Family of Congruences Modulo 3 -/

/-- For every $\alpha \ge 0$, $8 \mid 23 \cdot 3^{2\alpha} + 1$. -/
theorem dvd_pond_shift (α : ℕ) : 8 ∣ 23 * 3 ^ (2 * α) + 1 := by
  induction α with
  | zero => decide
  | succ α ih =>
    have hsplit : 23 * 3 ^ (2 * (α + 1)) + 1 =
        (23 * 3 ^ (2 * α) + 1) + 8 * (23 * 3 ^ (2 * α)) := by
      rw [mul_add, mul_one, pow_add]
      ring
    rw [hsplit]
    exact dvd_add ih (dvd_mul_right 8 _)

private lemma dvd_pond_inner_shift (k : ℕ) : 8 ∣ 23 * 3 ^ (2 * k + 1) - 5 := by
  have hle : 5 ≤ 23 * 3 ^ (2 * k + 1) := by
    have hpow : 1 ≤ 3 ^ (2 * k + 1) := Nat.one_le_pow _ 3 (by decide)
    omega
  have hdvd : 8 ∣ 23 * 3 ^ (2 * (k + 1)) + 1 := dvd_pond_shift (k + 1)
  have hrel : 23 * 3 ^ (2 * (k + 1)) + 1 = 3 * (23 * 3 ^ (2 * k + 1) - 5) + 16 := by
    zify [hle]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
    ring
  rw [hrel] at hdvd
  have h3 : 8 ∣ 3 * (23 * 3 ^ (2 * k + 1) - 5) :=
    (Nat.dvd_add_left ⟨2, rfl⟩).mp hdvd
  exact (by decide : Nat.Coprime 8 3).dvd_of_dvd_mul_left h3

/-- Infinite family of non-nested congruences modulo $3$:
$\mathrm{pond}\!\left(3^{2\alpha + 1} n + \frac{23 \cdot 3^{2\alpha} + 1}{8}\right) \equiv 0
\pmod{3}$ for all $\alpha \ge 1$ and $n \ge 0$. -/
theorem pond_infinite_family_congs {α : ℕ} (hα : 1 ≤ α) (n : ℕ) :
    pond (3 ^ (2 * α + 1) * n + (23 * 3 ^ (2 * α) + 1) / 8) ≡ 0 [MOD 3] := by
  obtain ⟨k, rfl⟩ : ∃ k, α = k + 1 := ⟨α - 1, by omega⟩
  clear hα
  induction k generalizing n with
  | zero =>
    simpa [show (23 * 3 ^ (2 * (0 + 1)) + 1) / 8 = 26 by decide] using pond_mod3 n
  | succ k ih =>
    have hle : 5 ≤ 23 * 3 ^ (2 * k + 1) := by
      have : 1 ≤ 3 ^ (2 * k + 1) := Nat.one_le_pow _ 3 (by decide); omega
    obtain ⟨q, hq⟩ := dvd_pond_inner_shift k
    let m : ℕ := 3 ^ (2 * (k + 1)) * n + q
    have hm_low : 3 * m + 2 =
        3 ^ (2 * (k + 1) + 1) * n + (23 * 3 ^ (2 * (k + 1)) + 1) / 8 := by
      have h2 : 23 * 3 ^ (2 * (k + 1)) + 1 = 8 * (3 * q + 2) := by
        zify [hle] at hq ⊢; rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; linarith
      rw [h2, Nat.mul_div_right _ (by decide)]
      dsimp only [m]; rw [show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by rfl, pow_succ]; ring
    have hm_high : 27 * m + 17 =
        3 ^ (2 * (k + 1 + 1) + 1) * n + (23 * 3 ^ (2 * (k + 1 + 1)) + 1) / 8 := by
      have h2 : 23 * 3 ^ (2 * (k + 1 + 1)) + 1 = 8 * (27 * q + 17) := by
        zify [hle] at hq ⊢
        rw [show 2 * (k + 1 + 1) = (2 * k + 1) + 3 by omega, pow_add]; linarith
      rw [h2, Nat.mul_div_right _ (by decide)]
      dsimp only [m]; rw [show 2 * (k + 1 + 1) + 1 = 2 * (k + 1) + 3 by omega, pow_add]; ring
    rw [← hm_high]
    exact (pond_internal m).trans (hm_low ▸ ih n)

/-! ### Concrete Non-Vacuity Checks -/

private lemma coeff_pentagonalSeries_one : coeff 1 (pentagonalSeries ℤ) = -1 := by
  have hp1 : pentagonal 1 = 1 := by rw [pentagonal_def]; decide
  rw [← hp1, coeff_pentagonalSeries_pentagonal]; decide

private lemma coeff_fSeries_zero (r : ℕ) (hr : r ≠ 0) : coeff 0 (fSeries ℤ r hr) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_fSeries]

private lemma coeff_fSeries_self (r : ℕ) (hr : r ≠ 0) : coeff r (fSeries ℤ r hr) = -1 := by
  rw [fSeries_def]; conv_lhs => arg 1; rw [← mul_one r]
  rw [coeff_expand_mul r hr, coeff_pentagonalSeries_one]

private lemma coeff_fSeries_one {r : ℕ} (hr : 2 ≤ r) :
    coeff 1 (fSeries ℤ r (by omega)) = 0 := by
  rw [fSeries_def]
  exact coeff_expand_of_not_dvd r (by omega) _ (Nat.not_dvd_of_pos_of_lt one_pos hr)

private lemma coeff_fSeries_two {r : ℕ} (hr : 3 ≤ r) :
    coeff 2 (fSeries ℤ r (by omega)) = 0 := by
  rw [fSeries_def]
  exact coeff_expand_of_not_dvd r (by omega) _ (Nat.not_dvd_of_pos_of_lt (by decide) hr)

private lemma coeff_fSeries_three_ne {r : ℕ} (hr : 2 ≤ r) (hne : r ≠ 3) :
    coeff 3 (fSeries ℤ r (by omega)) = 0 := by
  rw [fSeries_def]; refine coeff_expand_of_not_dvd r (by omega) _ ?_
  rintro ⟨q, hq⟩
  rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | hq2 <;> first | omega | nlinarith

private lemma coeff_mul_range {f g : ℤ⟦X⟧} (k : ℕ) :
    coeff k (f * g) = ∑ i ∈ Finset.range (k + 1), coeff i f * coeff (k - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g) k

/-- Non-vacuity check: $\mathrm{pond}(2) = 2$. -/
theorem pond_two : pond 2 = 2 := by
  have hc := congrArg (coeff 2) pondSeries_mul_denom_int
  simp only [mul_assoc, sq] at hc
  simp only [coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_self, Nat.sub_zero, show (2 - 1 : ℕ) = 1 by decide, coeff_pondSeries, pond_zero,
    pond_one, coeff_fSeries_zero, coeff_fSeries_self, coeff_fSeries_one (r := 2) (by decide),
    coeff_fSeries_one (r := 3) (by decide), coeff_fSeries_one (r := 4) (by decide),
    coeff_fSeries_one (r := 6) (by decide), coeff_fSeries_one (r := 12) (by decide),
    coeff_fSeries_two (r := 3) (by decide), coeff_fSeries_two (r := 4) (by decide),
    coeff_fSeries_two (r := 6) (by decide), coeff_fSeries_two (r := 12) (by decide)] at hc
  norm_num at hc; omega

/-- Non-vacuity check: $\mathrm{pond}(3) = 1$. -/
theorem pond_three : pond 3 = 1 := by
  have hc := congrArg (coeff 3) pondSeries_mul_denom_int
  simp only [mul_assoc, sq] at hc
  simp only [coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_self, Nat.sub_zero, show (3 - 1 : ℕ) = 2 by decide,
    show (3 - 2 : ℕ) = 1 by decide, coeff_pondSeries, pond_zero, pond_one, pond_two,
    coeff_fSeries_zero, coeff_fSeries_self, coeff_fSeries_one (r := 2) (by decide),
    coeff_fSeries_one (r := 3) (by decide), coeff_fSeries_one (r := 4) (by decide),
    coeff_fSeries_one (r := 6) (by decide), coeff_fSeries_one (r := 12) (by decide),
    coeff_fSeries_two (r := 3) (by decide), coeff_fSeries_two (r := 4) (by decide),
    coeff_fSeries_two (r := 6) (by decide), coeff_fSeries_two (r := 12) (by decide),
    coeff_fSeries_three_ne (r := 2) (by decide) (by decide),
    coeff_fSeries_three_ne (r := 4) (by decide) (by decide),
    coeff_fSeries_three_ne (r := 6) (by decide) (by decide),
    coeff_fSeries_three_ne (r := 12) (by decide) (by decide)] at hc
  norm_num at hc; omega

private lemma coeff_pentagonalSeries_two : coeff 2 (pentagonalSeries ℤ) = -1 := by
  have hp2 : pentagonal (-1) = 2 := by rw [pentagonal_def]; decide
  rw [← hp2, coeff_pentagonalSeries_pentagonal]; decide

private lemma coeff_fSeries_four_two : coeff 4 (fSeries ℤ 2 (by decide)) = -1 := by
  rw [fSeries_def]; conv_lhs => arg 1; rw [show (4 : ℕ) = 2 * 2 by decide]
  rw [coeff_expand_mul 2 (by decide), coeff_pentagonalSeries_two]

private lemma coeff_fSeries_four_zero {r : ℕ} (hr : r = 3 ∨ 5 ≤ r) :
    coeff 4 (fSeries ℤ r (by omega)) = 0 := by
  rw [fSeries_def]; refine coeff_expand_of_not_dvd r (by omega) _ ?_
  rintro ⟨q, hq⟩
  rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | hq2 <;>
    rcases hr with rfl | hr5 <;> first | omega | nlinarith

/-- Non-vacuity check: $\mathrm{pond}(4) = 4$ ($4$, $2 + 2$, $2 + 1 + 1$, and $1 + 1 + 1 + 1$),
providing a positive witness for $\mathrm{pond}(3n + 1) \equiv 0 \pmod{4}$ at $n = 1$. -/
theorem pond_four : pond 4 = 4 := by
  have hc := congrArg (coeff 4) pondSeries_mul_denom_int
  simp only [mul_assoc, sq] at hc
  simp only [coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_self, Nat.sub_zero, show (4 - 1 : ℕ) = 3 by decide,
    show (4 - 2 : ℕ) = 2 by decide, show (4 - 3 : ℕ) = 1 by decide,
    coeff_pondSeries, pond_zero, pond_one, pond_two, pond_three,
    coeff_fSeries_zero, coeff_fSeries_self, coeff_fSeries_four_two,
    coeff_fSeries_one (r := 2) (by decide), coeff_fSeries_one (r := 3) (by decide),
    coeff_fSeries_one (r := 4) (by decide), coeff_fSeries_one (r := 6) (by decide),
    coeff_fSeries_one (r := 12) (by decide), coeff_fSeries_two (r := 3) (by decide),
    coeff_fSeries_two (r := 4) (by decide), coeff_fSeries_two (r := 6) (by decide),
    coeff_fSeries_two (r := 12) (by decide),
    coeff_fSeries_three_ne (r := 2) (by decide) (by decide),
    coeff_fSeries_three_ne (r := 4) (by decide) (by decide),
    coeff_fSeries_three_ne (r := 6) (by decide) (by decide),
    coeff_fSeries_three_ne (r := 12) (by decide) (by decide),
    coeff_fSeries_four_zero (r := 3) (Or.inl rfl),
    coeff_fSeries_four_zero (r := 6) (Or.inr (by decide)),
    coeff_fSeries_four_zero (r := 12) (Or.inr (by decide))] at hc
  norm_num at hc; omega

end Papers.arxiv_2308_09999
