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

public import Papers.arxiv_2312_12011.Dissections

/-!
# Congruences Modulo $8$ and $16$ for Overpartition Triples with Odd Parts

Formalization of the infinite families modulo $8$ and $16$ for $\overline{OPT}(n)$ from
Manjil P. Saikia, Abhishek Sarma, and James A. Sellers,
*Arithmetic properties modulo powers of $2$ for overpartition $k$-tuples with odd parts*
(`arXiv:2312.12011v1`, `main.tex`, Sections 2 and 4).

## Main declarations

- **Modulo-$8$ dissections and infinite family**:
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_eight_dissect_four_one`
    (`\eqref{4n+18}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_eight_dissect_four_zero`
    (`\eqref{eq:p11}`),
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_eight_mul_mod_eight`
    (`\eqref{eq:sel-23}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_eight_mul_add_five_mod_eight`
    (`\eqref{eq:sel-21}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_sixteen_mul_add_ten_mod_eight`
    (`\eqref{eqn:16n10mod8}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_thirtytwo_mul_add_twenty_mod_eight`
    (`\eqref{eq:sel-22}`),
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_two_pow_mul_eight_mul_add_five_mod_eight`.
- **Modulo-$16$ dissections, infinite family, and Drema--Saikia remark**:
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleSeries_zmod_sixteen_dissect_four_zero`
    (`\eqref{eq:p13}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_eight_mul_mod_sixteen`
    (`\eqref{sel-33}`),
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_eight_mul_add_seven_mod_sixteen`,
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_sixteen_mul_add_fourteen_mod_sixteen`
    (`\eqref{sel-31}`),
  - `\eqref{sel-32}`:
`Papers.arxiv_2312_12011.oddOverpartitionTripleCount_thirtytwo_mul_add_twentyeight_mod_sixteen`,
  - `\label{thm:sellers-3}`:
`Papers.arxiv_2312_12011.oddOverpartitionTripleCount_two_pow_mul_eight_mul_add_seven_mod_sixteen`,
  - `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_sixteen_mul_add_fourteen_mod_eight`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12011v1`):
- Section 2 (`lines 213–232`):
  - `\label{thm:sellers-2}` (`lines 213–218`):
  `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_two_pow_mul_eight_mul_add_five_mod_eight`.
  - `\label{thm:sellers-3}` (`lines 220–225`):
`Papers.arxiv_2312_12011.oddOverpartitionTripleCount_two_pow_mul_eight_mul_add_seven_mod_sixteen`.
  - Remark (`lines 226–232`, Drema--Saikia $\overline{OPT}(16n + 14) \equiv 0 \pmod{8}$):
    `Papers.arxiv_2312_12011.oddOverpartitionTripleCount_sixteen_mul_add_fourteen_mod_eight`.
- Section 4 (`\label{sec:sellers-1}`, `lines 475–638`):
  - `\eqref{4n+18}`–`\eqref{eq:sel-23}` (`lines 476–570`),
    `\eqref{2n16}`–`\eqref{sel-33}` (`lines 572–638`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_12011

open Nat.Partition
open PowerSeries (X expand pentagonalSeries)
open scoped PowerSeries

/-! ### Private Euler-Product Shorthands -/

private noncomputable def fPow (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  expand k (NeZero.ne k) (pentagonalSeries R)

private noncomputable def fInv (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  Ring.inverse (fPow R k)

private lemma fInv_def (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    Ring.inverse (fPow R k) = fInv R k := rfl

private lemma fPow_one (R : Type*) [CommRing R] : fPow R 1 = pentagonalSeries R := by
  simp [fPow]

private lemma pentagonalSeries_eq (R : Type*) [CommRing R] :
    pentagonalSeries R = fPow R 1 := (fPow_one R).symm

private lemma expand_fPow_one (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    expand k (NeZero.ne k) (fPow R 1) = fPow R k := by
  rw [fPow_one, fPow]

private lemma fInv_one (R : Type*) [CommRing R] :
    fInv R 1 = Ring.inverse (pentagonalSeries R) := by
  rw [fInv, fPow_one]

private lemma fPow_double (R : Type*) [CommRing R] (k : ℕ) [NeZero k] [NeZero (2 * k)] :
    fPow R (2 * k) = expand 2 (NeZero.ne 2) (fPow R k) := by
  rw [fPow, fPow, ← PowerSeries.expand_mul 2 (NeZero.ne 2) k (NeZero.ne k)]

private lemma fInv_double (R : Type*) [CommRing R] (k : ℕ) [NeZero k] [NeZero (2 * k)] :
    fInv R (2 * k) = expand 2 (NeZero.ne 2) (fInv R k) := by
  rw [fInv, fPow_double R k, fInv]
  exact ((PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k)).map_ringInverse
    (expand 2 (NeZero.ne 2)).toRingHom.toMonoidHom).symm

private lemma expand_two_fPow_one (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fPow R 1) = fPow R 2 := (fPow_double R 1).symm

private lemma expand_two_fPow_two (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fPow R 2) = fPow R 4 := (fPow_double R 2).symm

private lemma expand_two_fPow_four (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fPow R 4) = fPow R 8 := (fPow_double R 4).symm

private lemma expand_two_fPow_eight (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fPow R 8) = fPow R 16 := (fPow_double R 8).symm

private lemma expand_two_fInv_one (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fInv R 1) = fInv R 2 := (fInv_double R 1).symm

private lemma expand_two_fInv_two (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fInv R 2) = fInv R 4 := (fInv_double R 2).symm

private lemma expand_two_fInv_four (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fInv R 4) = fInv R 8 := (fInv_double R 4).symm

private lemma expand_two_fInv_eight (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (fInv R 8) = fInv R 16 := (fInv_double R 8).symm

private lemma fPow_mul_fInv (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    fPow R k * fInv R k = 1 :=
  Ring.mul_inverse_cancel _ (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k))

private lemma eq_of_mul_fPow_eq {R : Type*} [CommRing R] (k : ℕ) [NeZero k] (m : ℕ)
    {a b : R⟦X⟧} (h : a * fPow R k ^ m = b * fPow R k ^ m) : a = b :=
  ((PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k)).pow m).mul_right_cancel h

private lemma dissect_two_zero_expand {R : Type*} [CommRing R] (g : R⟦X⟧) :
    PowerSeries.dissect 2 0 (expand 2 (NeZero.ne 2) g) = g :=
  PowerSeries.dissect_expand_zero (NeZero.ne 2) g

private lemma dissect_two_one_expand {R : Type*} [CommRing R] (g : R⟦X⟧) :
    PowerSeries.dissect 2 1 (expand 2 (NeZero.ne 2) g) = 0 :=
  PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 2) zero_lt_one (by decide) g

private lemma dissect_two_zero_X_mul_expand {R : Type*} [CommRing R] (g : R⟦X⟧) :
    PowerSeries.dissect 2 0 (X * expand 2 (NeZero.ne 2) g) = 0 := by
  have hx : PowerSeries.dissect 2 0 (X : R⟦X⟧) = 0 := by
    ext n
    rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_X]
    simp
  rw [PowerSeries.dissect_mul_expand (NeZero.ne 2) (by decide), hx, zero_mul]

private lemma dissect_two_one_X_mul_expand {R : Type*} [CommRing R] (g : R⟦X⟧) :
    PowerSeries.dissect 2 1 (X * expand 2 (NeZero.ne 2) g) = g := by
  rw [← pow_one (X : R⟦X⟧), PowerSeries.dissect_X_pow_mul, dissect_two_zero_expand]

private lemma dissect_factor {R : Type*} [Semiring R] {K N : ℕ} (k s m r : ℕ)
    (hK : K = k * m) (hN : N = k * r + s) (f : R⟦X⟧) :
    PowerSeries.dissect K N f = PowerSeries.dissect m r (PowerSeries.dissect k s f) := by
  rw [hK, hN, ← dissect_comp]

private lemma natCast_zmod_eq_zero (M : ℕ) : ((M : ℕ) : (ZMod M)⟦X⟧) = 0 := by
  rw [← map_natCast (PowerSeries.C : ZMod M →+* (ZMod M)⟦X⟧), ZMod.natCast_self, map_zero]

private lemma mul_add_X_mul_eq_zero_sq {R : Type*} [CommRing R] (a b c d k₁ k₂ : R⟦X⟧)
    (h0 : k₁ * k₂ = 0) :
    (a + k₁ * X * b) * (c + k₂ * X * d) =
      a * c + X * (k₂ * (a * d) + k₁ * (b * c)) := by
  calc (a + k₁ * X * b) * (c + k₂ * X * d)
      = a * c + X * (k₂ * (a * d) + k₁ * (b * c)) + (k₁ * k₂) * (X ^ 2 * (b * d)) := by ring
    _ = a * c + X * (k₂ * (a * d) + k₁ * (b * c)) := by rw [h0, zero_mul, add_zero]

private lemma mul_sub_X_mul_eq_zero_sq {R : Type*} [CommRing R] (a b c d k₁ k₂ : R⟦X⟧)
    (h0 : k₁ * k₂ = 0) :
    (a - k₁ * X * b) * (c - k₂ * X * d) =
      a * c - X * (k₂ * (a * d) + k₁ * (b * c)) := by
  calc (a - k₁ * X * b) * (c - k₂ * X * d)
      = a * c - X * (k₂ * (a * d) + k₁ * (b * c)) + (k₁ * k₂) * (X ^ 2 * (b * d)) := by ring
    _ = a * c - X * (k₂ * (a * d) + k₁ * (b * c)) := by rw [h0, zero_mul, add_zero]

private lemma sub_X_mul_sq_eq_zero_sq {R : Type*} [CommRing R] (a b k₁ k₂ : R⟦X⟧)
    (h0 : k₁ * k₁ = 0) (hk : 2 * k₁ = k₂) :
    (a - k₁ * X * b) ^ 2 = a ^ 2 - k₂ * X * (a * b) := by
  subst hk
  calc (a - k₁ * X * b) ^ 2
      = a ^ 2 - (2 * k₁) * X * (a * b) + (k₁ * k₁) * (X ^ 2 * b ^ 2) := by ring
    _ = a ^ 2 - (2 * k₁) * X * (a * b) := by rw [h0, zero_mul, add_zero]

private lemma zmod_eight_fPow_eight {k k2 : ℕ} [NeZero k] [NeZero k2] (hk : 2 * k = k2) :
    fPow (ZMod 8) k ^ 8 = fPow (ZMod 8) k2 ^ 4 := by
  subst hk; exact zmod_eight_f_pow_eight (NeZero.ne k)

private lemma zmod_eight_two_fPow_four {k k2 : ℕ} [NeZero k] [NeZero k2] (hk : 2 * k = k2) :
    2 * fPow (ZMod 8) k ^ 4 = 2 * fPow (ZMod 8) k2 ^ 2 := by
  subst hk; exact zmod_eight_two_mul_f_pow_four (NeZero.ne k)

private lemma zmod_eight_four_fPow_sq {k k2 : ℕ} [NeZero k] [NeZero k2] (hk : 2 * k = k2) :
    4 * fPow (ZMod 8) k ^ 2 = 4 * fPow (ZMod 8) k2 := by
  subst hk; exact zmod_eight_four_mul_f_sq (NeZero.ne k)

private lemma zmod_sixteen_fPow_sixteen {k k2 : ℕ} [NeZero k] [NeZero k2] (hk : 2 * k = k2) :
    fPow (ZMod 16) k ^ 16 = fPow (ZMod 16) k2 ^ 8 := by
  subst hk; exact zmod_sixteen_f_pow_sixteen (NeZero.ne k)

private lemma zmod_sixteen_two_fPow_eight {k k2 : ℕ} [NeZero k] [NeZero k2] (hk : 2 * k = k2) :
    2 * fPow (ZMod 16) k ^ 8 = 2 * fPow (ZMod 16) k2 ^ 4 := by
  subst hk; exact zmod_sixteen_two_mul_f_pow_eight (NeZero.ne k)

private lemma zmod_sixteen_four_fPow_four {k k2 : ℕ} [NeZero k] [NeZero k2] (hk : 2 * k = k2) :
    4 * fPow (ZMod 16) k ^ 4 = 4 * fPow (ZMod 16) k2 ^ 2 := by
  subst hk; exact zmod_sixteen_four_mul_f_pow_four (NeZero.ne k)

private lemma zmod_sixteen_eight_fPow_sq {k k2 : ℕ} [NeZero k] [NeZero k2] (hk : 2 * k = k2) :
    8 * fPow (ZMod 16) k ^ 2 = 8 * fPow (ZMod 16) k2 := by
  subst hk; exact zmod_sixteen_eight_mul_f_sq (NeZero.ne k)

/-! ### Section 4 (Part 1): Congruences Modulo $8$ for $\overline{OPT}(n)$ -/

private lemma zmod_eight_inv_f1_pow_six :
    fInv (ZMod 8) 1 ^ 6 =
      expand 2 (NeZero.ne 2)
        ((fPow (ZMod 8) 2 ^ 14 * fInv (ZMod 8) 1 ^ 14 * fInv (ZMod 8) 4 ^ 4) *
          (fPow (ZMod 8) 4 ^ 5 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 8 ^ 2)) +
      X * expand 2 (NeZero.ne 2)
        (2 * (fPow (ZMod 8) 2 ^ 14 * fInv (ZMod 8) 1 ^ 14 * fInv (ZMod 8) 4 ^ 4) *
            (fPow (ZMod 8) 2 ^ 2 * fPow (ZMod 8) 8 ^ 2 * fInv (ZMod 8) 1 ^ 5 *
              fInv (ZMod 8) 4) +
          4 * (fPow (ZMod 8) 2 ^ 2 * fPow (ZMod 8) 4 ^ 4 * fInv (ZMod 8) 1 ^ 10) *
            (fPow (ZMod 8) 4 ^ 5 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 8 ^ 2)) := by
  have h4 : fInv (ZMod 8) 1 ^ 4 =
      expand 2 (NeZero.ne 2)
          (fPow (ZMod 8) 2 ^ 14 * fInv (ZMod 8) 1 ^ 14 * fInv (ZMod 8) 4 ^ 4) +
        4 * X * expand 2 (NeZero.ne 2)
          (fPow (ZMod 8) 2 ^ 2 * fPow (ZMod 8) 4 ^ 4 * fInv (ZMod 8) 1 ^ 10) := by
    nth_rw 1 [fInv_one]
    rw [bar_das_dissect_inv_f1_pow_four (ZMod 8)]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, expand_two_fPow_two, expand_two_fPow_four,
      expand_two_fInv_one, expand_two_fInv_four]
    ring
  have h2 : fInv (ZMod 8) 1 ^ 2 =
      expand 2 (NeZero.ne 2)
          (fPow (ZMod 8) 4 ^ 5 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 8 ^ 2) +
        2 * X * expand 2 (NeZero.ne 2)
          (fPow (ZMod 8) 2 ^ 2 * fPow (ZMod 8) 8 ^ 2 * fInv (ZMod 8) 1 ^ 5 *
            fInv (ZMod 8) 4) := by
    nth_rw 1 [fInv_one]
    rw [bar_das_dissect_inv_f1_sq (ZMod 8)]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, expand_two_fPow_two, expand_two_fPow_four,
      expand_two_fPow_eight, expand_two_fInv_one, expand_two_fInv_four, expand_two_fInv_eight]
    ring
  rw [show fInv (ZMod 8) 1 ^ 6 = fInv (ZMod 8) 1 ^ 4 * fInv (ZMod 8) 1 ^ 2 by ring, h4, h2]
  have h8 : (4 : (ZMod 8)⟦X⟧) * 2 = 0 := by
    rw [show (4 : (ZMod 8)⟦X⟧) * 2 = (8 : ℕ) by norm_num, natCast_zmod_eq_zero 8]
  rw [mul_add_X_mul_eq_zero_sq _ _ _ _ (4 : (ZMod 8)⟦X⟧) 2 h8]
  simp only [map_add, map_mul, map_ofNat]
  ring

private lemma zmod_eight_dissect_two_one_opt :
    PowerSeries.dissect 2 1 (oddOverpartitionTripleSeries (ZMod 8)) =
      2 * fPow (ZMod 8) 2 * fPow (ZMod 8) 8 ^ 2 * fInv (ZMod 8) 4 * fInv (ZMod 8) 1 ^ 2 +
        4 * fPow (ZMod 8) 4 * fPow (ZMod 8) 8 := by
  have hopt : oddOverpartitionTripleSeries (ZMod 8) =
      expand 2 (NeZero.ne 2) (fPow (ZMod 8) 1 ^ 9 * fInv (ZMod 8) 2 ^ 3) * fInv (ZMod 8) 1 ^ 6 := by
    rw [oddOverpartitionTripleSeries_eq_ringInverse]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fInv_two]
    ring
  rw [hopt, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), zmod_eight_inv_f1_pow_six,
    PowerSeries.dissect_add, dissect_two_one_expand, dissect_two_one_X_mul_expand, zero_add]
  rw [mul_add]
  congr 1
  · refine eq_of_mul_fPow_eq (R := ZMod 8) 1 10 ?_
    refine eq_of_mul_fPow_eq (R := ZMod 8) 4 5 ?_
    have hcL : (fPow (ZMod 8) 1 ^ 9 * fInv (ZMod 8) 2 ^ 3) *
        (2 * (fPow (ZMod 8) 2 ^ 14 * fInv (ZMod 8) 1 ^ 14 * fInv (ZMod 8) 4 ^ 4) *
          (fPow (ZMod 8) 2 ^ 2 * fPow (ZMod 8) 8 ^ 2 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 4)) *
        fPow (ZMod 8) 1 ^ 10 * fPow (ZMod 8) 4 ^ 5 =
        2 * fPow (ZMod 8) 2 ^ 13 * fPow (ZMod 8) 8 ^ 2 := by
      calc _ = 2 * fPow (ZMod 8) 2 ^ 13 * fPow (ZMod 8) 8 ^ 2 *
              (fPow (ZMod 8) 1 * fInv (ZMod 8) 1) ^ 19 *
              (fPow (ZMod 8) 2 * fInv (ZMod 8) 2) ^ 3 *
              (fPow (ZMod 8) 4 * fInv (ZMod 8) 4) ^ 5 := by ring
        _ = 2 * fPow (ZMod 8) 2 ^ 13 * fPow (ZMod 8) 8 ^ 2 := by
              rw [fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv]; ring
    have hcR : (2 * fPow (ZMod 8) 2 * fPow (ZMod 8) 8 ^ 2 * fInv (ZMod 8) 4 *
          fInv (ZMod 8) 1 ^ 2) * fPow (ZMod 8) 1 ^ 10 * fPow (ZMod 8) 4 ^ 5 =
        2 * fPow (ZMod 8) 2 * fPow (ZMod 8) 8 ^ 2 * fPow (ZMod 8) 1 ^ 8 * fPow (ZMod 8) 4 ^ 4 := by
      calc _ = 2 * fPow (ZMod 8) 2 * fPow (ZMod 8) 8 ^ 2 * fPow (ZMod 8) 1 ^ 8 *
              fPow (ZMod 8) 4 ^ 4 * (fPow (ZMod 8) 1 * fInv (ZMod 8) 1) ^ 2 *
              (fPow (ZMod 8) 4 * fInv (ZMod 8) 4) := by ring
        _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv]; ring
    rw [hcL, hcR, zmod_eight_fPow_eight (k := 1) (k2 := 2) rfl,
      ← zmod_eight_fPow_eight (k := 2) (k2 := 4) rfl]
    ring
  · refine eq_of_mul_fPow_eq (R := ZMod 8) 1 6 ?_
    refine eq_of_mul_fPow_eq (R := ZMod 8) 2 1 ?_
    refine eq_of_mul_fPow_eq (R := ZMod 8) 8 2 ?_
    have hcL : (fPow (ZMod 8) 1 ^ 9 * fInv (ZMod 8) 2 ^ 3) *
        (4 * (fPow (ZMod 8) 2 ^ 2 * fPow (ZMod 8) 4 ^ 4 * fInv (ZMod 8) 1 ^ 10) *
          (fPow (ZMod 8) 4 ^ 5 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 8 ^ 2)) *
        fPow (ZMod 8) 1 ^ 6 * fPow (ZMod 8) 2 ^ 1 * fPow (ZMod 8) 8 ^ 2 =
        4 * fPow (ZMod 8) 4 ^ 9 := by
      calc _ = 4 * fPow (ZMod 8) 4 ^ 9 *
              (fPow (ZMod 8) 1 * fInv (ZMod 8) 1) ^ 15 *
              (fPow (ZMod 8) 2 * fInv (ZMod 8) 2) ^ 3 *
              (fPow (ZMod 8) 8 * fInv (ZMod 8) 8) ^ 2 := by ring
        _ = 4 * fPow (ZMod 8) 4 ^ 9 := by
              rw [fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv]; ring
    have hcR : (4 * fPow (ZMod 8) 4 * fPow (ZMod 8) 8) *
        fPow (ZMod 8) 1 ^ 6 * fPow (ZMod 8) 2 ^ 1 * fPow (ZMod 8) 8 ^ 2 =
        (4 * fPow (ZMod 8) 1 ^ 2) * fPow (ZMod 8) 1 ^ 4 * fPow (ZMod 8) 2 *
          fPow (ZMod 8) 4 * fPow (ZMod 8) 8 ^ 3 := by ring
    rw [hcL, hcR, zmod_eight_four_fPow_sq (k := 1) (k2 := 2) rfl]
    have h46 : (4 : (ZMod 8)⟦X⟧) * fPow (ZMod 8) 1 ^ 4 * fPow (ZMod 8) 2 ^ 2 =
        4 * fPow (ZMod 8) 4 ^ 2 := by
      calc (4 : (ZMod 8)⟦X⟧) * fPow (ZMod 8) 1 ^ 4 * fPow (ZMod 8) 2 ^ 2
          = (4 * fPow (ZMod 8) 1 ^ 2) * fPow (ZMod 8) 1 ^ 2 * fPow (ZMod 8) 2 ^ 2 := by ring
        _ = (4 * fPow (ZMod 8) 2) * fPow (ZMod 8) 1 ^ 2 * fPow (ZMod 8) 2 ^ 2 := by
              rw [zmod_eight_four_fPow_sq (k := 1) (k2 := 2) rfl]
        _ = (4 * fPow (ZMod 8) 1 ^ 2) * fPow (ZMod 8) 2 ^ 3 := by ring
        _ = (4 * fPow (ZMod 8) 2) * fPow (ZMod 8) 2 ^ 3 := by
              rw [zmod_eight_four_fPow_sq (k := 1) (k2 := 2) rfl]
        _ = (4 * fPow (ZMod 8) 2 ^ 2) * fPow (ZMod 8) 2 ^ 2 := by ring
        _ = (4 * fPow (ZMod 8) 4) * fPow (ZMod 8) 2 ^ 2 := by
              rw [zmod_eight_four_fPow_sq (k := 2) (k2 := 4) rfl]
        _ = (4 * fPow (ZMod 8) 2 ^ 2) * fPow (ZMod 8) 4 := by ring
        _ = 4 * fPow (ZMod 8) 4 ^ 2 := by
              rw [zmod_eight_four_fPow_sq (k := 2) (k2 := 4) rfl]; ring
    have h83 : (4 : (ZMod 8)⟦X⟧) * fPow (ZMod 8) 8 ^ 3 = 4 * fPow (ZMod 8) 4 ^ 6 := by
      calc (4 : (ZMod 8)⟦X⟧) * fPow (ZMod 8) 8 ^ 3
          = (4 * fPow (ZMod 8) 8) * fPow (ZMod 8) 8 ^ 2 := by ring
        _ = (4 * fPow (ZMod 8) 4 ^ 2) * fPow (ZMod 8) 8 ^ 2 := by
              rw [← zmod_eight_four_fPow_sq (k := 4) (k2 := 8) rfl]
        _ = (4 * fPow (ZMod 8) 8) * fPow (ZMod 8) 8 * fPow (ZMod 8) 4 ^ 2 := by ring
        _ = (4 * fPow (ZMod 8) 4 ^ 2) * fPow (ZMod 8) 8 * fPow (ZMod 8) 4 ^ 2 := by
              rw [← zmod_eight_four_fPow_sq (k := 4) (k2 := 8) rfl]
        _ = (4 * fPow (ZMod 8) 8) * fPow (ZMod 8) 4 ^ 4 := by ring
        _ = 4 * fPow (ZMod 8) 4 ^ 6 := by
              rw [← zmod_eight_four_fPow_sq (k := 4) (k2 := 8) rfl]; ring
    symm
    calc (4 * fPow (ZMod 8) 2) * fPow (ZMod 8) 1 ^ 4 * fPow (ZMod 8) 2 *
          fPow (ZMod 8) 4 * fPow (ZMod 8) 8 ^ 3
        = ((4 : (ZMod 8)⟦X⟧) * fPow (ZMod 8) 1 ^ 4 * fPow (ZMod 8) 2 ^ 2) *
            fPow (ZMod 8) 4 * fPow (ZMod 8) 8 ^ 3 := by ring
      _ = (4 * fPow (ZMod 8) 4 ^ 2) * fPow (ZMod 8) 4 * fPow (ZMod 8) 8 ^ 3 := by rw [h46]
      _ = (4 * fPow (ZMod 8) 8 ^ 3) * fPow (ZMod 8) 4 ^ 3 := by ring
      _ = 4 * fPow (ZMod 8) 4 ^ 9 := by rw [h83]; ring

/-- Modulo-$8$ $(4, 1)$-dissection
$\sum_{n \ge 0} \overline{OPT}(4n + 1) X^n = 2 f_4^7 f_1^{-4} f_2^{-1} f_8^{-2} + 4 f_2 f_4$
in `(ZMod 8)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_eight_dissect_four_one :
    PowerSeries.dissect 4 1 (oddOverpartitionTripleSeries (ZMod 8)) =
      2 * expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 7 *
        Ring.inverse (pentagonalSeries (ZMod 8)) ^ 4 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8))) ^ 2 +
      4 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) := by
  rw [dissect_factor 2 1 2 0 rfl rfl, zmod_eight_dissect_two_one_opt, PowerSeries.dissect_add]
  have h1 : 2 * fPow (ZMod 8) 2 * fPow (ZMod 8) 8 ^ 2 * fInv (ZMod 8) 4 * fInv (ZMod 8) 1 ^ 2 =
      expand 2 (NeZero.ne 2)
        (2 * fPow (ZMod 8) 1 * fPow (ZMod 8) 4 ^ 2 * fInv (ZMod 8) 2) * fInv (ZMod 8) 1 ^ 2 := by
    simp only [map_mul, map_pow, map_ofNat, expand_two_fPow_one, expand_two_fPow_four,
      expand_two_fInv_two]
  have h2 : 4 * fPow (ZMod 8) 4 * fPow (ZMod 8) 8 =
      expand 2 (NeZero.ne 2) (4 * fPow (ZMod 8) 2 * fPow (ZMod 8) 4) := by
    simp only [map_mul, map_ofNat, expand_two_fPow_two, expand_two_fPow_four]
  rw [h1, h2, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), dissect_two_zero_expand,
    fInv_one, (PowerSeries.dissect_two_inv_pentagonalSeries_sq (ZMod 8)).1]
  rw [pentagonalSeries_eq]
  simp only [expand_fPow_one, fInv_def]
  refine congrArg (· + 4 * fPow (ZMod 8) 2 * fPow (ZMod 8) 4) ?_
  refine eq_of_mul_fPow_eq (R := ZMod 8) 1 5 ?_
  calc (2 * fPow (ZMod 8) 1 * fPow (ZMod 8) 4 ^ 2 * fInv (ZMod 8) 2) *
        (fPow (ZMod 8) 4 ^ 5 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 8 ^ 2) *
        fPow (ZMod 8) 1 ^ 5
      = 2 * fPow (ZMod 8) 4 ^ 7 * fInv (ZMod 8) 2 * fInv (ZMod 8) 8 ^ 2 *
          fPow (ZMod 8) 1 * (fPow (ZMod 8) 1 * fInv (ZMod 8) 1) ^ 5 := by ring
    _ = 2 * fPow (ZMod 8) 4 ^ 7 * fInv (ZMod 8) 2 * fInv (ZMod 8) 8 ^ 2 *
          fPow (ZMod 8) 1 := by rw [fPow_mul_fInv, one_pow, mul_one]
    _ = (2 * fPow (ZMod 8) 4 ^ 7 * fInv (ZMod 8) 1 ^ 4 * fInv (ZMod 8) 2 * fInv (ZMod 8) 8 ^ 2) *
          fPow (ZMod 8) 1 ^ 5 := by
          calc _ = 2 * fPow (ZMod 8) 4 ^ 7 * fInv (ZMod 8) 2 * fInv (ZMod 8) 8 ^ 2 *
                  fPow (ZMod 8) 1 * (fPow (ZMod 8) 1 * fInv (ZMod 8) 1) ^ 4 := by
                  rw [fPow_mul_fInv, one_pow, mul_one]
            _ = _ := by ring

/-- Base case $\overline{OPT}(8n + 5) \equiv 0 \pmod{8}$ for all $n \in \mathbb{N}$. -/
theorem oddOverpartitionTripleCount_eight_mul_add_five_mod_eight (n : ℕ) :
    oddOverpartitionTripleCount (8 * n + 5) ≡ 0 [MOD 8] := by
  refine oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq_zero ?_ n
  rw [dissect_factor 4 1 2 1 rfl rfl, oddOverpartitionTripleSeries_zmod_eight_dissect_four_one,
    PowerSeries.dissect_add]
  simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
  have h1 : 2 * fPow (ZMod 8) 4 ^ 7 * fInv (ZMod 8) 1 ^ 4 * fInv (ZMod 8) 2 * fInv (ZMod 8) 8 ^ 2 =
      expand 2 (NeZero.ne 2)
        (2 * fPow (ZMod 8) 2 ^ 7 * fInv (ZMod 8) 1 * fInv (ZMod 8) 4 ^ 2) *
        fInv (ZMod 8) 1 ^ 4 := by
    simp only [map_mul, map_pow, map_ofNat, expand_two_fPow_two, expand_two_fInv_one,
      expand_two_fInv_four]
    ring
  have h2 : 4 * fPow (ZMod 8) 2 * fPow (ZMod 8) 4 =
      expand 2 (NeZero.ne 2) (4 * fPow (ZMod 8) 1 * fPow (ZMod 8) 2) := by
    simp only [map_mul, map_ofNat, expand_two_fPow_one, expand_two_fPow_two]
  rw [h1, h2, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), dissect_two_one_expand,
    add_zero, fInv_one, (PowerSeries.dissect_two_inv_pentagonalSeries_pow_four (ZMod 8)).2]
  simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
  have h8 : (2 : (ZMod 8)⟦X⟧) * 4 = 0 := by
    rw [show (2 : (ZMod 8)⟦X⟧) * 4 = (8 : ℕ) by norm_num, natCast_zmod_eq_zero 8]
  calc (2 * fPow (ZMod 8) 2 ^ 7 * fInv (ZMod 8) 1 * fInv (ZMod 8) 4 ^ 2) *
        (4 * fPow (ZMod 8) 2 ^ 2 * fPow (ZMod 8) 4 ^ 4 * fInv (ZMod 8) 1 ^ 10)
      = (2 * 4) * (fPow (ZMod 8) 2 ^ 7 * fInv (ZMod 8) 1 * fInv (ZMod 8) 4 ^ 2 *
          (fPow (ZMod 8) 2 ^ 2 * fPow (ZMod 8) 4 ^ 4 * fInv (ZMod 8) 1 ^ 10)) := by ring
    _ = 0 := by rw [h8, zero_mul]

private lemma zmod_eight_dissect_two_zero_opt :
    PowerSeries.dissect 2 0 (oddOverpartitionTripleSeries (ZMod 8)) =
      fPow (ZMod 8) 2 ^ 7 * fPow (ZMod 8) 4 * fInv (ZMod 8) 8 ^ 2 * fInv (ZMod 8) 1 ^ 2 := by
  have hopt : oddOverpartitionTripleSeries (ZMod 8) =
      expand 2 (NeZero.ne 2) (fPow (ZMod 8) 1 ^ 9 * fInv (ZMod 8) 2 ^ 3) * fInv (ZMod 8) 1 ^ 6 := by
    rw [oddOverpartitionTripleSeries_eq_ringInverse]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fInv_two]
    ring
  rw [hopt, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), zmod_eight_inv_f1_pow_six,
    PowerSeries.dissect_add, dissect_two_zero_expand, dissect_two_zero_X_mul_expand, add_zero]
  refine eq_of_mul_fPow_eq (R := ZMod 8) 1 10 ?_
  refine eq_of_mul_fPow_eq (R := ZMod 8) 8 2 ?_
  have hcL : (fPow (ZMod 8) 1 ^ 9 * fInv (ZMod 8) 2 ^ 3) *
      ((fPow (ZMod 8) 2 ^ 14 * fInv (ZMod 8) 1 ^ 14 * fInv (ZMod 8) 4 ^ 4) *
        (fPow (ZMod 8) 4 ^ 5 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 8 ^ 2)) *
      fPow (ZMod 8) 1 ^ 10 * fPow (ZMod 8) 8 ^ 2 =
      fPow (ZMod 8) 2 ^ 11 * fPow (ZMod 8) 4 := by
    calc _ = fPow (ZMod 8) 2 ^ 11 * fPow (ZMod 8) 4 *
            (fPow (ZMod 8) 1 * fInv (ZMod 8) 1) ^ 19 *
            (fPow (ZMod 8) 2 * fInv (ZMod 8) 2) ^ 3 *
            (fPow (ZMod 8) 4 * fInv (ZMod 8) 4) ^ 4 *
            (fPow (ZMod 8) 8 * fInv (ZMod 8) 8) ^ 2 := by ring
      _ = fPow (ZMod 8) 2 ^ 11 * fPow (ZMod 8) 4 := by
            rw [fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv]; ring
  have hcR : (fPow (ZMod 8) 2 ^ 7 * fPow (ZMod 8) 4 * fInv (ZMod 8) 8 ^ 2 *
        fInv (ZMod 8) 1 ^ 2) * fPow (ZMod 8) 1 ^ 10 * fPow (ZMod 8) 8 ^ 2 =
      fPow (ZMod 8) 2 ^ 7 * fPow (ZMod 8) 4 * fPow (ZMod 8) 1 ^ 8 := by
    calc _ = fPow (ZMod 8) 2 ^ 7 * fPow (ZMod 8) 4 * fPow (ZMod 8) 1 ^ 8 *
            (fPow (ZMod 8) 1 * fInv (ZMod 8) 1) ^ 2 *
            (fPow (ZMod 8) 8 * fInv (ZMod 8) 8) ^ 2 := by ring
      _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv]; ring
  rw [hcL, hcR, zmod_eight_fPow_eight (k := 1) (k2 := 2) rfl]; ring

/-- Case $\alpha = 1$ modulo $8$: for all $n \in \mathbb{N}$,
$\overline{OPT}(16n + 10) \equiv 0 \pmod{8}$. -/
theorem oddOverpartitionTripleCount_sixteen_mul_add_ten_mod_eight (n : ℕ) :
    oddOverpartitionTripleCount (16 * n + 10) ≡ 0 [MOD 8] := by
  have h42 : PowerSeries.dissect 4 2 (oddOverpartitionTripleSeries (ZMod 8)) =
      2 * fPow (ZMod 8) 2 ^ 3 * fPow (ZMod 8) 8 ^ 2 * fInv (ZMod 8) 4 ^ 3 *
        fPow (ZMod 8) 1 ^ 2 := by
    rw [dissect_factor 2 0 2 1 rfl rfl, zmod_eight_dissect_two_zero_opt]
    have houter : fPow (ZMod 8) 2 ^ 7 * fPow (ZMod 8) 4 * fInv (ZMod 8) 8 ^ 2 =
        expand 2 (NeZero.ne 2)
          (fPow (ZMod 8) 1 ^ 7 * fPow (ZMod 8) 2 * fInv (ZMod 8) 4 ^ 2) := by
      simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fPow_two, expand_two_fInv_four]
    rw [houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), fInv_one,
      (PowerSeries.dissect_two_inv_pentagonalSeries_sq (ZMod 8)).2]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    calc (fPow (ZMod 8) 1 ^ 7 * fPow (ZMod 8) 2 * fInv (ZMod 8) 4 ^ 2) *
          (2 * fPow (ZMod 8) 2 ^ 2 * fPow (ZMod 8) 8 ^ 2 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 4)
        = 2 * fPow (ZMod 8) 2 ^ 3 * fPow (ZMod 8) 8 ^ 2 * fInv (ZMod 8) 4 ^ 3 *
            fPow (ZMod 8) 1 ^ 2 * (fPow (ZMod 8) 1 * fInv (ZMod 8) 1) ^ 5 := by ring
      _ = _ := by rw [fPow_mul_fInv, one_pow, mul_one]
  have h82 : PowerSeries.dissect 8 2 (oddOverpartitionTripleSeries (ZMod 8)) =
      expand 2 (NeZero.ne 2)
        (2 * fPow (ZMod 8) 2 ^ 7 * fInv (ZMod 8) 1 ^ 3 * fInv (ZMod 8) 4 ^ 2) := by
    rw [dissect_factor 4 2 2 0 rfl rfl, h42]
    have houter : 2 * fPow (ZMod 8) 2 ^ 3 * fPow (ZMod 8) 8 ^ 2 * fInv (ZMod 8) 4 ^ 3 =
        expand 2 (NeZero.ne 2)
          (2 * fPow (ZMod 8) 1 ^ 3 * fPow (ZMod 8) 4 ^ 2 * fInv (ZMod 8) 2 ^ 3) := by
      simp only [map_mul, map_pow, map_ofNat, expand_two_fPow_one, expand_two_fPow_four,
        expand_two_fInv_two]
    rw [houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), fPow_one,
      (PowerSeries.dissect_two_pentagonalSeries_sq (ZMod 8)).1]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, map_ofNat, expand_two_fPow_two, expand_two_fInv_one,
      expand_two_fInv_four]
    refine eq_of_mul_fPow_eq (R := ZMod 8) 2 5 ?_
    have hcL : (2 * fPow (ZMod 8) 1 ^ 3 * fPow (ZMod 8) 4 ^ 2 * fInv (ZMod 8) 2 ^ 3) *
        (fPow (ZMod 8) 1 * fPow (ZMod 8) 4 ^ 5 * fInv (ZMod 8) 2 ^ 2 * fInv (ZMod 8) 8 ^ 2) *
        fPow (ZMod 8) 2 ^ 5 =
        (2 * fPow (ZMod 8) 1 ^ 4) * fPow (ZMod 8) 4 ^ 7 * fInv (ZMod 8) 8 ^ 2 := by
      calc _ = (2 * fPow (ZMod 8) 1 ^ 4) * fPow (ZMod 8) 4 ^ 7 * fInv (ZMod 8) 8 ^ 2 *
              (fPow (ZMod 8) 2 * fInv (ZMod 8) 2) ^ 5 := by ring
        _ = _ := by rw [fPow_mul_fInv, one_pow, mul_one]
    have hcR : (2 * fPow (ZMod 8) 4 ^ 7 * fInv (ZMod 8) 2 ^ 3 * fInv (ZMod 8) 8 ^ 2) *
        fPow (ZMod 8) 2 ^ 5 =
        (2 * fPow (ZMod 8) 2 ^ 2) * fPow (ZMod 8) 4 ^ 7 * fInv (ZMod 8) 8 ^ 2 := by
      calc _ = (2 * fPow (ZMod 8) 2 ^ 2) * fPow (ZMod 8) 4 ^ 7 * fInv (ZMod 8) 8 ^ 2 *
              (fPow (ZMod 8) 2 * fInv (ZMod 8) 2) ^ 3 := by ring
        _ = _ := by rw [fPow_mul_fInv, one_pow, mul_one]
    rw [hcL, hcR, zmod_eight_two_fPow_four (k := 1) (k2 := 2) rfl]
  refine oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq_zero ?_ n
  rw [dissect_factor 8 2 2 1 rfl rfl, h82, dissect_two_one_expand]

/-- Modulo-$8$ $(4, 0)$-dissection
$\sum_{n \ge 0} \overline{OPT}(4n) X^n = f_1^2 f_2 f_4^3 f_8^{-2}$ in `(ZMod 8)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_eight_dissect_four_zero :
    PowerSeries.dissect 4 0 (oddOverpartitionTripleSeries (ZMod 8)) =
      pentagonalSeries (ZMod 8) ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 3 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8))) ^ 2 := by
  rw [dissect_factor 2 0 2 0 rfl rfl, zmod_eight_dissect_two_zero_opt]
  have houter : fPow (ZMod 8) 2 ^ 7 * fPow (ZMod 8) 4 * fInv (ZMod 8) 8 ^ 2 =
      expand 2 (NeZero.ne 2) (fPow (ZMod 8) 1 ^ 7 * fPow (ZMod 8) 2 * fInv (ZMod 8) 4 ^ 2) := by
    simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fPow_two, expand_two_fInv_four]
  rw [houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), fInv_one,
    (PowerSeries.dissect_two_inv_pentagonalSeries_sq (ZMod 8)).1]
  simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
  calc (fPow (ZMod 8) 1 ^ 7 * fPow (ZMod 8) 2 * fInv (ZMod 8) 4 ^ 2) *
        (fPow (ZMod 8) 4 ^ 5 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 8 ^ 2)
      = fPow (ZMod 8) 1 ^ 2 * fPow (ZMod 8) 2 * fPow (ZMod 8) 4 ^ 3 * fInv (ZMod 8) 8 ^ 2 *
          (fPow (ZMod 8) 1 * fInv (ZMod 8) 1) ^ 5 *
          (fPow (ZMod 8) 4 * fInv (ZMod 8) 4) ^ 2 := by ring
    _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv, one_pow, one_pow, mul_one, mul_one]

/-- Case $\alpha = 2$ modulo $8$: for all $n \in \mathbb{N}$,
$\overline{OPT}(32n + 20) \equiv 0 \pmod{8}$. -/
theorem oddOverpartitionTripleCount_thirtytwo_mul_add_twenty_mod_eight (n : ℕ) :
    oddOverpartitionTripleCount (32 * n + 20) ≡ 0 [MOD 8] := by
  have h84 : PowerSeries.dissect 8 4 (oddOverpartitionTripleSeries (ZMod 8)) =
      expand 2 (NeZero.ne 2)
        (-2 * fPow (ZMod 8) 1 ^ 3 * fPow (ZMod 8) 4 ^ 2 * fInv (ZMod 8) 2 ^ 3) *
        fPow (ZMod 8) 1 ^ 2 := by
    rw [dissect_factor 4 0 2 1 rfl rfl, oddOverpartitionTripleSeries_zmod_eight_dissect_four_zero]
    have houter : pentagonalSeries (ZMod 8) ^ 2 *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 3 *
          Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8))) ^ 2 =
        expand 2 (NeZero.ne 2) (fPow (ZMod 8) 1 * fPow (ZMod 8) 2 ^ 3 * fInv (ZMod 8) 4 ^ 2) *
          fPow (ZMod 8) 1 ^ 2 := by
      simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
      simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fPow_two,
        expand_two_fInv_four]
      ring
    rw [houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), fPow_one,
      (PowerSeries.dissect_two_pentagonalSeries_sq (ZMod 8)).2]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, map_neg, map_ofNat, expand_two_fPow_one,
      expand_two_fPow_four, expand_two_fInv_two]
    ring
  have h164 : PowerSeries.dissect 16 4 (oddOverpartitionTripleSeries (ZMod 8)) =
      expand 2 (NeZero.ne 2)
        (-2 * fPow (ZMod 8) 2 ^ 7 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 4 ^ 2) *
        fPow (ZMod 8) 1 ^ 4 := by
    rw [dissect_factor 8 4 2 0 rfl rfl, h84,
      PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), fPow_one,
      (PowerSeries.dissect_two_pentagonalSeries_sq (ZMod 8)).1]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, map_neg, map_ofNat, expand_two_fPow_two,
      expand_two_fInv_one, expand_two_fInv_four]
    ring
  refine oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq_zero ?_ n
  rw [dissect_factor 16 4 2 1 rfl rfl, h164,
    PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), fPow_one,
    (PowerSeries.dissect_two_pentagonalSeries_pow_four (ZMod 8)).2]
  simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
  have h8 : (-2 : (ZMod 8)⟦X⟧) * -4 = 0 := by
    rw [show (-2 : (ZMod 8)⟦X⟧) * -4 = (8 : ℕ) by norm_num, natCast_zmod_eq_zero 8]
  calc (-2 * fPow (ZMod 8) 2 ^ 7 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 4 ^ 2) *
        (-4 * fPow (ZMod 8) 1 ^ 2 * fPow (ZMod 8) 4 ^ 4 * fInv (ZMod 8) 2 ^ 2)
      = (-2 * -4) * (fPow (ZMod 8) 2 ^ 7 * fInv (ZMod 8) 1 ^ 5 * fInv (ZMod 8) 4 ^ 2 *
          (fPow (ZMod 8) 1 ^ 2 * fPow (ZMod 8) 4 ^ 4 * fInv (ZMod 8) 2 ^ 2)) := by ring
    _ = 0 := by rw [h8, zero_mul]

/-- Modulo-$8$ scaling invariance $\overline{OPT}(8n) \equiv \overline{OPT}(4n) \pmod{8}$ for
all $n \in \mathbb{N}$. -/
theorem oddOverpartitionTripleCount_eight_mul_mod_eight (n : ℕ) :
    oddOverpartitionTripleCount (8 * n) ≡ oddOverpartitionTripleCount (4 * n) [MOD 8] := by
  rw [← add_zero (8 * n), ← add_zero (4 * n)]
  refine oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq ?_ n
  rw [dissect_factor (K := 8) (N := 0) 4 0 2 0 rfl rfl,
    oddOverpartitionTripleSeries_zmod_eight_dissect_four_zero]
  have houter : pentagonalSeries (ZMod 8) ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 3 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8))) ^ 2 =
      expand 2 (NeZero.ne 2) (fPow (ZMod 8) 1 * fPow (ZMod 8) 2 ^ 3 * fInv (ZMod 8) 4 ^ 2) *
        fPow (ZMod 8) 1 ^ 2 := by
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fPow_two, expand_two_fInv_four]
    ring
  conv_lhs =>
    rw [houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), fPow_one,
      (PowerSeries.dissect_two_pentagonalSeries_sq (ZMod 8)).1]
  simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
  calc (fPow (ZMod 8) 1 * fPow (ZMod 8) 2 ^ 3 * fInv (ZMod 8) 4 ^ 2) *
        (fPow (ZMod 8) 1 * fPow (ZMod 8) 4 ^ 5 * fInv (ZMod 8) 2 ^ 2 * fInv (ZMod 8) 8 ^ 2)
      = fPow (ZMod 8) 1 ^ 2 * fPow (ZMod 8) 2 * fPow (ZMod 8) 4 ^ 3 * fInv (ZMod 8) 8 ^ 2 *
          (fPow (ZMod 8) 2 * fInv (ZMod 8) 2) ^ 2 *
          (fPow (ZMod 8) 4 * fInv (ZMod 8) 4) ^ 2 := by ring
    _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv]; ring

/-- Infinite family modulo $8$: for all $n, \alpha \in \mathbb{N}$,
$\overline{OPT}(2^\alpha (8n + 5)) \equiv 0 \pmod{8}$. -/
theorem oddOverpartitionTripleCount_two_pow_mul_eight_mul_add_five_mod_eight (n α : ℕ) :
    oddOverpartitionTripleCount (2 ^ α * (8 * n + 5)) ≡ 0 [MOD 8] := by
  match α with
  | 0 =>
    simpa only [pow_zero, one_mul] using
      oddOverpartitionTripleCount_eight_mul_add_five_mod_eight n
  | 1 =>
    simpa only [show 2 ^ 1 * (8 * n + 5) = 16 * n + 10 by ring] using
      oddOverpartitionTripleCount_sixteen_mul_add_ten_mod_eight n
  | 2 =>
    simpa only [show 2 ^ 2 * (8 * n + 5) = 32 * n + 20 by ring] using
      oddOverpartitionTripleCount_thirtytwo_mul_add_twenty_mod_eight n
  | α + 3 =>
    have ih := oddOverpartitionTripleCount_two_pow_mul_eight_mul_add_five_mod_eight n (α + 2)
    have hstep := oddOverpartitionTripleCount_eight_mul_mod_eight (2 ^ α * (8 * n + 5))
    rw [show 8 * (2 ^ α * (8 * n + 5)) = 2 ^ (α + 3) * (8 * n + 5) by ring,
      show 4 * (2 ^ α * (8 * n + 5)) = 2 ^ (α + 2) * (8 * n + 5) by ring] at hstep
    exact hstep.trans ih

/-! ### Section 4 (Part 2): Congruences Modulo $16$ for $\overline{OPT}(n)$ -/

private lemma zmod_sixteen_f1_pow_ten :
    fPow (ZMod 16) 1 ^ 10 =
      expand 2 (NeZero.ne 2)
        ((fPow (ZMod 16) 2 ^ 10 * fInv (ZMod 16) 1 ^ 2 * fInv (ZMod 16) 4 ^ 4) ^ 2 *
          (fPow (ZMod 16) 1 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 2 ^ 2 *
            fInv (ZMod 16) 8 ^ 2)) -
      X * expand 2 (NeZero.ne 2)
        (2 * (fPow (ZMod 16) 2 ^ 10 * fInv (ZMod 16) 1 ^ 2 * fInv (ZMod 16) 4 ^ 4) ^ 2 *
            (fPow (ZMod 16) 1 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4) +
          8 * fPow (ZMod 16) 2 ^ 8 *
            (fPow (ZMod 16) 1 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 2 ^ 2 *
              fInv (ZMod 16) 8 ^ 2)) := by
  have h4 : fPow (ZMod 16) 1 ^ 4 =
      expand 2 (NeZero.ne 2)
          (fPow (ZMod 16) 2 ^ 10 * fInv (ZMod 16) 1 ^ 2 * fInv (ZMod 16) 4 ^ 4) -
        4 * X * expand 2 (NeZero.ne 2)
          (fPow (ZMod 16) 1 ^ 2 * fPow (ZMod 16) 4 ^ 4 * fInv (ZMod 16) 2 ^ 2) := by
    nth_rw 1 [fPow_one]
    rw [bar_das_dissect_f1_pow_four (ZMod 16)]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fPow_two, expand_two_fPow_four,
      expand_two_fInv_one, expand_two_fInv_two, expand_two_fInv_four]
    ring
  have h2 : fPow (ZMod 16) 1 ^ 2 =
      expand 2 (NeZero.ne 2)
          (fPow (ZMod 16) 1 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 2 ^ 2 * fInv (ZMod 16) 8 ^ 2) -
        2 * X * expand 2 (NeZero.ne 2)
          (fPow (ZMod 16) 1 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4) := by
    nth_rw 1 [fPow_one]
    rw [bar_das_dissect_f1_sq (ZMod 16)]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fPow_four,
      expand_two_fPow_eight, expand_two_fInv_two, expand_two_fInv_four, expand_two_fInv_eight]
    ring
  have h16_44 : (4 : (ZMod 16)⟦X⟧) * 4 = 0 := by
    rw [show (4 : (ZMod 16)⟦X⟧) * 4 = (16 : ℕ) by norm_num, natCast_zmod_eq_zero 16]
  have h16_82 : (8 : (ZMod 16)⟦X⟧) * 2 = 0 := by
    rw [show (8 : (ZMod 16)⟦X⟧) * 2 = (16 : ℕ) by norm_num, natCast_zmod_eq_zero 16]
  have hcross : (fPow (ZMod 16) 2 ^ 10 * fInv (ZMod 16) 1 ^ 2 * fInv (ZMod 16) 4 ^ 4) *
      (fPow (ZMod 16) 1 ^ 2 * fPow (ZMod 16) 4 ^ 4 * fInv (ZMod 16) 2 ^ 2) =
      fPow (ZMod 16) 2 ^ 8 := by
    calc _ = fPow (ZMod 16) 2 ^ 8 *
            (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 2 *
            (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 2 *
            (fPow (ZMod 16) 4 * fInv (ZMod 16) 4) ^ 4 := by ring
      _ = fPow (ZMod 16) 2 ^ 8 := by
            rw [fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv]; ring
  have h8 : (fPow (ZMod 16) 1 ^ 4) ^ 2 =
      expand 2 (NeZero.ne 2)
          ((fPow (ZMod 16) 2 ^ 10 * fInv (ZMod 16) 1 ^ 2 * fInv (ZMod 16) 4 ^ 4) ^ 2) -
        8 * X * expand 2 (NeZero.ne 2) (fPow (ZMod 16) 2 ^ 8) := by
    rw [h4, sub_X_mul_sq_eq_zero_sq _ _ (4 : (ZMod 16)⟦X⟧) (8 : (ZMod 16)⟦X⟧) h16_44
      (by norm_num), ← map_pow, ← map_mul, hcross]
  rw [show fPow (ZMod 16) 1 ^ 10 = (fPow (ZMod 16) 1 ^ 4) ^ 2 * fPow (ZMod 16) 1 ^ 2 by ring,
    h8, h2, mul_sub_X_mul_eq_zero_sq _ _ _ _ (8 : (ZMod 16)⟦X⟧) 2 h16_82]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma zmod_sixteen_dissect_two_one_opt :
    PowerSeries.dissect 2 1 (oddOverpartitionTripleSeries (ZMod 16)) =
      -2 * fPow (ZMod 16) 2 ^ 17 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4 ^ 9 *
          fInv (ZMod 16) 1 ^ 2 -
        8 * fPow (ZMod 16) 2 ^ 3 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 8 ^ 2 *
          fPow (ZMod 16) 1 ^ 2 := by
  have hopt : oddOverpartitionTripleSeries (ZMod 16) =
      expand 2 (NeZero.ne 2) (fPow (ZMod 16) 1 * fInv (ZMod 16) 2 ^ 3) *
        fPow (ZMod 16) 1 ^ 10 := by
    rw [oddOverpartitionTripleSeries_eq_ringInverse]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fInv_two]
    refine eq_of_mul_fPow_eq (R := ZMod 16) 1 6 ?_
    have hcL : (fPow (ZMod 16) 2 ^ 9 * fInv (ZMod 16) 1 ^ 6 * fInv (ZMod 16) 4 ^ 3) *
        fPow (ZMod 16) 1 ^ 6 = fPow (ZMod 16) 2 ^ 9 * fInv (ZMod 16) 4 ^ 3 := by
      calc _ = fPow (ZMod 16) 2 ^ 9 * fInv (ZMod 16) 4 ^ 3 *
              (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 6 := by ring
        _ = _ := by rw [fPow_mul_fInv, one_pow, mul_one]
    rw [hcL, show (fPow (ZMod 16) 2 * fInv (ZMod 16) 4 ^ 3 * fPow (ZMod 16) 1 ^ 10) *
        fPow (ZMod 16) 1 ^ 6 =
        fPow (ZMod 16) 2 * fInv (ZMod 16) 4 ^ 3 * fPow (ZMod 16) 1 ^ 16 by ring,
      zmod_sixteen_fPow_sixteen (k := 1) (k2 := 2) rfl]
    ring
  rw [hopt, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), zmod_sixteen_f1_pow_ten,
    PowerSeries.dissect_sub, dissect_two_one_expand, dissect_two_one_X_mul_expand, zero_sub]
  have ht1 : (fPow (ZMod 16) 1 * fInv (ZMod 16) 2 ^ 3) *
      (2 * (fPow (ZMod 16) 2 ^ 10 * fInv (ZMod 16) 1 ^ 2 * fInv (ZMod 16) 4 ^ 4) ^ 2 *
        (fPow (ZMod 16) 1 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4)) =
      2 * fPow (ZMod 16) 2 ^ 17 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4 ^ 9 *
        fInv (ZMod 16) 1 ^ 2 := by
    calc _ = 2 * fPow (ZMod 16) 2 ^ 17 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4 ^ 9 *
            fInv (ZMod 16) 1 ^ 2 * (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 2 *
            (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 3 := by ring
      _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv, one_pow, one_pow, mul_one, mul_one]
  have ht2 : (fPow (ZMod 16) 1 * fInv (ZMod 16) 2 ^ 3) *
      (8 * fPow (ZMod 16) 2 ^ 8 *
        (fPow (ZMod 16) 1 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 2 ^ 2 *
          fInv (ZMod 16) 8 ^ 2)) =
      8 * fPow (ZMod 16) 2 ^ 3 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 8 ^ 2 *
        fPow (ZMod 16) 1 ^ 2 := by
    calc _ = 8 * fPow (ZMod 16) 2 ^ 3 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 8 ^ 2 *
            fPow (ZMod 16) 1 ^ 2 * (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 5 := by ring
      _ = _ := by rw [fPow_mul_fInv, one_pow, mul_one]
  rw [mul_neg, mul_add, ht1, ht2]
  ring

/-- Base case $\overline{OPT}(8n + 7) \equiv 0 \pmod{16}$ for all $n \in \mathbb{N}$. -/
theorem oddOverpartitionTripleCount_eight_mul_add_seven_mod_sixteen (n : ℕ) :
    oddOverpartitionTripleCount (8 * n + 7) ≡ 0 [MOD 16] := by
  have h43 : PowerSeries.dissect 4 3 (oddOverpartitionTripleSeries (ZMod 16)) =
      expand 2 (NeZero.ne 2)
        (-4 * fPow (ZMod 16) 2 * fPow (ZMod 16) 4 ^ 2 * fInv (ZMod 16) 1) := by
    rw [dissect_factor 2 1 2 1 rfl rfl, zmod_sixteen_dissect_two_one_opt, PowerSeries.dissect_sub]
    have ha : -2 * fPow (ZMod 16) 2 ^ 17 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4 ^ 9 *
          fInv (ZMod 16) 1 ^ 2 =
        expand 2 (NeZero.ne 2)
          (-2 * fPow (ZMod 16) 1 ^ 17 * fPow (ZMod 16) 4 ^ 2 * fInv (ZMod 16) 2 ^ 9) *
          fInv (ZMod 16) 1 ^ 2 := by
      simp only [map_mul, map_pow, map_neg, map_ofNat, expand_two_fPow_one, expand_two_fPow_four,
        expand_two_fInv_two]
    have hb : 8 * fPow (ZMod 16) 2 ^ 3 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 8 ^ 2 *
          fPow (ZMod 16) 1 ^ 2 =
        expand 2 (NeZero.ne 2)
          (8 * fPow (ZMod 16) 1 ^ 3 * fPow (ZMod 16) 2 ^ 5 * fInv (ZMod 16) 4 ^ 2) *
          fPow (ZMod 16) 1 ^ 2 := by
      simp only [map_mul, map_pow, map_ofNat, expand_two_fPow_one, expand_two_fPow_two,
        expand_two_fInv_four]
    rw [ha, hb, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide),
      PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), fInv_one,
      (PowerSeries.dissect_two_inv_pentagonalSeries_sq (ZMod 16)).2, fPow_one,
      (PowerSeries.dissect_two_pentagonalSeries_sq (ZMod 16)).2]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, map_neg, map_ofNat, expand_two_fPow_two,
      expand_two_fPow_four, expand_two_fInv_one]
    have h16 : (8 : (ZMod 16)⟦X⟧) * -2 = 0 := by
      rw [show (8 : (ZMod 16)⟦X⟧) * -2 = -((16 : ℕ) : (ZMod 16)⟦X⟧) by norm_num,
        natCast_zmod_eq_zero 16, neg_zero]
    have hb0 : (8 * fPow (ZMod 16) 1 ^ 3 * fPow (ZMod 16) 2 ^ 5 * fInv (ZMod 16) 4 ^ 2) *
        (-2 * fPow (ZMod 16) 1 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4) = 0 := by
      calc _ = (8 * -2) * (fPow (ZMod 16) 1 ^ 3 * fPow (ZMod 16) 2 ^ 5 * fInv (ZMod 16) 4 ^ 2 *
              (fPow (ZMod 16) 1 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4)) := by ring
        _ = 0 := by rw [h16, zero_mul]
    rw [hb0, sub_zero]
    refine eq_of_mul_fPow_eq (R := ZMod 16) 2 7 ?_
    have hcL : (-2 * fPow (ZMod 16) 1 ^ 17 * fPow (ZMod 16) 4 ^ 2 * fInv (ZMod 16) 2 ^ 9) *
        (2 * fPow (ZMod 16) 2 ^ 2 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 1 ^ 5 *
          fInv (ZMod 16) 4) * fPow (ZMod 16) 2 ^ 7 =
        -(4 * fPow (ZMod 16) 1 ^ 4) * fPow (ZMod 16) 1 ^ 8 * fPow (ZMod 16) 4 *
          fPow (ZMod 16) 8 ^ 2 := by
      calc _ = -(4 * fPow (ZMod 16) 1 ^ 4) * fPow (ZMod 16) 1 ^ 8 * fPow (ZMod 16) 4 *
              fPow (ZMod 16) 8 ^ 2 *
              (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 5 *
              (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 9 *
              (fPow (ZMod 16) 4 * fInv (ZMod 16) 4) := by ring
        _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv]; ring
    have hcR : (-4 * fPow (ZMod 16) 4 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 2) *
        fPow (ZMod 16) 2 ^ 7 =
        -(4 * fPow (ZMod 16) 2 ^ 2) * fPow (ZMod 16) 2 ^ 4 * fPow (ZMod 16) 4 *
          fPow (ZMod 16) 8 ^ 2 := by
      calc _ = -(4 * fPow (ZMod 16) 2 ^ 2) * fPow (ZMod 16) 2 ^ 4 * fPow (ZMod 16) 4 *
              fPow (ZMod 16) 8 ^ 2 * (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) := by ring
        _ = _ := by rw [fPow_mul_fInv, mul_one]
    rw [hcL, hcR, zmod_sixteen_four_fPow_four (k := 1) (k2 := 2) rfl]
    calc -(4 * fPow (ZMod 16) 2 ^ 2) * fPow (ZMod 16) 1 ^ 8 * fPow (ZMod 16) 4 *
          fPow (ZMod 16) 8 ^ 2
        = -((4 * fPow (ZMod 16) 1 ^ 4) * fPow (ZMod 16) 1 ^ 4) * fPow (ZMod 16) 2 ^ 2 *
            fPow (ZMod 16) 4 * fPow (ZMod 16) 8 ^ 2 := by ring
      _ = -((4 * fPow (ZMod 16) 2 ^ 2) * fPow (ZMod 16) 1 ^ 4) * fPow (ZMod 16) 2 ^ 2 *
            fPow (ZMod 16) 4 * fPow (ZMod 16) 8 ^ 2 := by
            rw [zmod_sixteen_four_fPow_four (k := 1) (k2 := 2) rfl]
      _ = -(4 * fPow (ZMod 16) 1 ^ 4) * fPow (ZMod 16) 2 ^ 4 * fPow (ZMod 16) 4 *
            fPow (ZMod 16) 8 ^ 2 := by ring
      _ = -(4 * fPow (ZMod 16) 2 ^ 2) * fPow (ZMod 16) 2 ^ 4 * fPow (ZMod 16) 4 *
            fPow (ZMod 16) 8 ^ 2 := by
            rw [zmod_sixteen_four_fPow_four (k := 1) (k2 := 2) rfl]
  refine oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq_zero ?_ n
  rw [dissect_factor 4 3 2 1 rfl rfl, h43, dissect_two_one_expand]

private lemma zmod_sixteen_dissect_two_zero_opt :
    PowerSeries.dissect 2 0 (oddOverpartitionTripleSeries (ZMod 16)) =
      fPow (ZMod 16) 2 ^ 15 * fInv (ZMod 16) 4 ^ 3 * fInv (ZMod 16) 8 ^ 2 *
        fInv (ZMod 16) 1 ^ 2 := by
  have hopt : oddOverpartitionTripleSeries (ZMod 16) =
      expand 2 (NeZero.ne 2) (fPow (ZMod 16) 1 * fInv (ZMod 16) 2 ^ 3) *
        fPow (ZMod 16) 1 ^ 10 := by
    rw [oddOverpartitionTripleSeries_eq_ringInverse]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fInv_two]
    refine eq_of_mul_fPow_eq (R := ZMod 16) 1 6 ?_
    have hcL : (fPow (ZMod 16) 2 ^ 9 * fInv (ZMod 16) 1 ^ 6 * fInv (ZMod 16) 4 ^ 3) *
        fPow (ZMod 16) 1 ^ 6 = fPow (ZMod 16) 2 ^ 9 * fInv (ZMod 16) 4 ^ 3 := by
      calc _ = fPow (ZMod 16) 2 ^ 9 * fInv (ZMod 16) 4 ^ 3 *
              (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 6 := by ring
        _ = _ := by rw [fPow_mul_fInv, one_pow, mul_one]
    rw [hcL, show (fPow (ZMod 16) 2 * fInv (ZMod 16) 4 ^ 3 * fPow (ZMod 16) 1 ^ 10) *
        fPow (ZMod 16) 1 ^ 6 =
        fPow (ZMod 16) 2 * fInv (ZMod 16) 4 ^ 3 * fPow (ZMod 16) 1 ^ 16 by ring,
      zmod_sixteen_fPow_sixteen (k := 1) (k2 := 2) rfl]
    ring
  rw [hopt, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), zmod_sixteen_f1_pow_ten,
    PowerSeries.dissect_sub, dissect_two_zero_expand, dissect_two_zero_X_mul_expand, sub_zero]
  calc (fPow (ZMod 16) 1 * fInv (ZMod 16) 2 ^ 3) *
        ((fPow (ZMod 16) 2 ^ 10 * fInv (ZMod 16) 1 ^ 2 * fInv (ZMod 16) 4 ^ 4) ^ 2 *
          (fPow (ZMod 16) 1 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 2 ^ 2 *
            fInv (ZMod 16) 8 ^ 2))
      = fPow (ZMod 16) 2 ^ 15 * fInv (ZMod 16) 4 ^ 3 * fInv (ZMod 16) 8 ^ 2 *
          fInv (ZMod 16) 1 ^ 2 * (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 2 *
          (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 5 *
          (fPow (ZMod 16) 4 * fInv (ZMod 16) 4) ^ 5 := by ring
    _ = _ := by
          rw [fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv]
          ring

/-- Case $\alpha = 1$ modulo $16$: for all $n \in \mathbb{N}$,
$\overline{OPT}(16n + 14) \equiv 0 \pmod{16}$. -/
theorem oddOverpartitionTripleCount_sixteen_mul_add_fourteen_mod_sixteen (n : ℕ) :
    oddOverpartitionTripleCount (16 * n + 14) ≡ 0 [MOD 16] := by
  have h42 : PowerSeries.dissect 4 2 (oddOverpartitionTripleSeries (ZMod 16)) =
      2 * fPow (ZMod 16) 2 ^ 3 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4 ^ 3 *
        fPow (ZMod 16) 1 ^ 2 := by
    rw [dissect_factor 2 0 2 1 rfl rfl, zmod_sixteen_dissect_two_zero_opt]
    have houter : fPow (ZMod 16) 2 ^ 15 * fInv (ZMod 16) 4 ^ 3 * fInv (ZMod 16) 8 ^ 2 =
        expand 2 (NeZero.ne 2)
          (fPow (ZMod 16) 1 ^ 15 * fInv (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 4 ^ 2) := by
      simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fInv_two, expand_two_fInv_four]
    rw [houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), fInv_one,
      (PowerSeries.dissect_two_inv_pentagonalSeries_sq (ZMod 16)).2]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    refine eq_of_mul_fPow_eq (R := ZMod 16) 2 1 ?_
    have hcL : (fPow (ZMod 16) 1 ^ 15 * fInv (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 4 ^ 2) *
        (2 * fPow (ZMod 16) 2 ^ 2 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 1 ^ 5 *
          fInv (ZMod 16) 4) * fPow (ZMod 16) 2 ^ 1 =
        (2 * fPow (ZMod 16) 1 ^ 8) * fPow (ZMod 16) 1 ^ 2 * fPow (ZMod 16) 8 ^ 2 *
          fInv (ZMod 16) 4 ^ 3 := by
      calc _ = (2 * fPow (ZMod 16) 1 ^ 8) * fPow (ZMod 16) 1 ^ 2 * fPow (ZMod 16) 8 ^ 2 *
              fInv (ZMod 16) 4 ^ 3 * (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 5 *
              (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 3 := by ring
        _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv]; ring
    rw [hcL, zmod_sixteen_two_fPow_eight (k := 1) (k2 := 2) rfl]
    ring
  have h86 : PowerSeries.dissect 8 6 (oddOverpartitionTripleSeries (ZMod 16)) =
      expand 2 (NeZero.ne 2)
        (-4 * fPow (ZMod 16) 2 * fPow (ZMod 16) 4 ^ 2 * fInv (ZMod 16) 1) := by
    rw [dissect_factor 4 2 2 1 rfl rfl, h42]
    have houter : 2 * fPow (ZMod 16) 2 ^ 3 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4 ^ 3 =
        expand 2 (NeZero.ne 2)
          (2 * fPow (ZMod 16) 1 ^ 3 * fPow (ZMod 16) 4 ^ 2 * fInv (ZMod 16) 2 ^ 3) := by
      simp only [map_mul, map_pow, map_ofNat, expand_two_fPow_one, expand_two_fPow_four,
        expand_two_fInv_two]
    rw [houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), fPow_one,
      (PowerSeries.dissect_two_pentagonalSeries_sq (ZMod 16)).2]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, map_neg, map_ofNat, expand_two_fPow_two,
      expand_two_fPow_four, expand_two_fInv_one]
    refine eq_of_mul_fPow_eq (R := ZMod 16) 2 3 ?_
    have hcL : (2 * fPow (ZMod 16) 1 ^ 3 * fPow (ZMod 16) 4 ^ 2 * fInv (ZMod 16) 2 ^ 3) *
        (-2 * fPow (ZMod 16) 1 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4) *
        fPow (ZMod 16) 2 ^ 3 =
        -(4 * fPow (ZMod 16) 1 ^ 4) * fPow (ZMod 16) 4 * fPow (ZMod 16) 8 ^ 2 := by
      calc _ = -(4 * fPow (ZMod 16) 1 ^ 4) * fPow (ZMod 16) 4 * fPow (ZMod 16) 8 ^ 2 *
              (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 3 *
              (fPow (ZMod 16) 4 * fInv (ZMod 16) 4) := by ring
        _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv]; ring
    have hcR : (-4 * fPow (ZMod 16) 4 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 2) *
        fPow (ZMod 16) 2 ^ 3 =
        -(4 * fPow (ZMod 16) 2 ^ 2) * fPow (ZMod 16) 4 * fPow (ZMod 16) 8 ^ 2 := by
      calc _ = -(4 * fPow (ZMod 16) 2 ^ 2) * fPow (ZMod 16) 4 * fPow (ZMod 16) 8 ^ 2 *
              (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) := by ring
        _ = _ := by rw [fPow_mul_fInv, mul_one]
    rw [hcL, hcR, zmod_sixteen_four_fPow_four (k := 1) (k2 := 2) rfl]
  refine oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq_zero ?_ n
  rw [dissect_factor 8 6 2 1 rfl rfl, h86, dissect_two_one_expand]

/-- Modulo-$16$ $(4, 0)$-dissection
$\sum_{n \ge 0} \overline{OPT}(4n) X^n = f_1^{10} f_4^3 f_2^{-3} f_8^{-2}$ in `(ZMod 16)⟦X⟧`. -/
theorem oddOverpartitionTripleSeries_zmod_sixteen_dissect_four_zero :
    PowerSeries.dissect 4 0 (oddOverpartitionTripleSeries (ZMod 16)) =
      pentagonalSeries (ZMod 16) ^ 10 *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16))) ^ 3 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16))) ^ 2 := by
  rw [dissect_factor 2 0 2 0 rfl rfl, zmod_sixteen_dissect_two_zero_opt]
  have houter : fPow (ZMod 16) 2 ^ 15 * fInv (ZMod 16) 4 ^ 3 * fInv (ZMod 16) 8 ^ 2 =
      expand 2 (NeZero.ne 2)
        (fPow (ZMod 16) 1 ^ 15 * fInv (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 4 ^ 2) := by
    simp only [map_mul, map_pow, expand_two_fPow_one, expand_two_fInv_two, expand_two_fInv_four]
  rw [houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), fInv_one,
    (PowerSeries.dissect_two_inv_pentagonalSeries_sq (ZMod 16)).1]
  simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
  calc (fPow (ZMod 16) 1 ^ 15 * fInv (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 4 ^ 2) *
        (fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 1 ^ 5 * fInv (ZMod 16) 8 ^ 2)
      = fPow (ZMod 16) 1 ^ 10 * fPow (ZMod 16) 4 ^ 3 * fInv (ZMod 16) 2 ^ 3 *
          fInv (ZMod 16) 8 ^ 2 * (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 5 *
          (fPow (ZMod 16) 4 * fInv (ZMod 16) 4) ^ 2 := by ring
    _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv, one_pow, one_pow, mul_one, mul_one]

/-- Case $\alpha = 2$ modulo $16$: for all $n \in \mathbb{N}$,
$\overline{OPT}(32n + 28) \equiv 0 \pmod{16}$. -/
theorem oddOverpartitionTripleCount_thirtytwo_mul_add_twentyeight_mod_sixteen (n : ℕ) :
    oddOverpartitionTripleCount (32 * n + 28) ≡ 0 [MOD 16] := by
  have h84 : PowerSeries.dissect 8 4 (oddOverpartitionTripleSeries (ZMod 16)) =
      expand 2 (NeZero.ne 2)
        (-2 * fPow (ZMod 16) 1 ^ 19 * fPow (ZMod 16) 4 ^ 2 * fInv (ZMod 16) 2 ^ 11) *
        fPow (ZMod 16) 1 ^ 2 -
      expand 2 (NeZero.ne 2)
        (8 * fPow (ZMod 16) 1 ^ 8 * fPow (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 4 ^ 2) := by
    rw [dissect_factor 4 0 2 1 rfl rfl, oddOverpartitionTripleSeries_zmod_sixteen_dissect_four_zero]
    have houter : pentagonalSeries (ZMod 16) ^ 10 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16))) ^ 3 *
          Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16))) ^ 2 =
        expand 2 (NeZero.ne 2)
          (fPow (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 1 ^ 3 * fInv (ZMod 16) 4 ^ 2) *
          fPow (ZMod 16) 1 ^ 10 := by
      simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
      simp only [map_mul, map_pow, expand_two_fPow_two, expand_two_fInv_one,
        expand_two_fInv_four]
      ring
    rw [houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), zmod_sixteen_f1_pow_ten,
      PowerSeries.dissect_sub, dissect_two_one_expand, dissect_two_one_X_mul_expand, zero_sub]
    simp only [map_mul, map_pow, map_neg, map_ofNat, expand_two_fPow_one, expand_two_fPow_two,
      expand_two_fPow_four, expand_two_fInv_two, expand_two_fInv_four]
    have ha : (fPow (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 1 ^ 3 * fInv (ZMod 16) 4 ^ 2) *
        (2 * (fPow (ZMod 16) 2 ^ 10 * fInv (ZMod 16) 1 ^ 2 * fInv (ZMod 16) 4 ^ 4) ^ 2 *
          (fPow (ZMod 16) 1 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4)) =
        2 * fPow (ZMod 16) 2 ^ 19 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4 ^ 11 *
          fPow (ZMod 16) 1 ^ 2 := by
      refine eq_of_mul_fPow_eq (R := ZMod 16) 1 6 ?_
      have hcL : (fPow (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 1 ^ 3 * fInv (ZMod 16) 4 ^ 2) *
          (2 * (fPow (ZMod 16) 2 ^ 10 * fInv (ZMod 16) 1 ^ 2 * fInv (ZMod 16) 4 ^ 4) ^ 2 *
            (fPow (ZMod 16) 1 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4)) *
          fPow (ZMod 16) 1 ^ 6 =
          2 * fPow (ZMod 16) 2 ^ 23 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4 ^ 11 := by
        calc _ = 2 * fPow (ZMod 16) 2 ^ 23 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4 ^ 11 *
                (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 7 := by ring
          _ = _ := by rw [fPow_mul_fInv, one_pow, mul_one]
      have hcR : (2 * fPow (ZMod 16) 2 ^ 19 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4 ^ 11 *
            fPow (ZMod 16) 1 ^ 2) * fPow (ZMod 16) 1 ^ 6 =
          (2 * fPow (ZMod 16) 1 ^ 8) * fPow (ZMod 16) 2 ^ 19 * fPow (ZMod 16) 8 ^ 2 *
            fInv (ZMod 16) 4 ^ 11 := by ring
      rw [hcL, hcR, zmod_sixteen_two_fPow_eight (k := 1) (k2 := 2) rfl]; ring
    have hb : (fPow (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 1 ^ 3 * fInv (ZMod 16) 4 ^ 2) *
        (8 * fPow (ZMod 16) 2 ^ 8 *
          (fPow (ZMod 16) 1 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 2 ^ 2 *
            fInv (ZMod 16) 8 ^ 2)) =
        8 * fPow (ZMod 16) 2 ^ 8 * fPow (ZMod 16) 4 ^ 3 * fInv (ZMod 16) 8 ^ 2 := by
      refine eq_of_mul_fPow_eq (R := ZMod 16) 1 2 ?_
      have hcL : (fPow (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 1 ^ 3 * fInv (ZMod 16) 4 ^ 2) *
          (8 * fPow (ZMod 16) 2 ^ 8 *
            (fPow (ZMod 16) 1 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 2 ^ 2 *
              fInv (ZMod 16) 8 ^ 2)) * fPow (ZMod 16) 1 ^ 2 =
          8 * fPow (ZMod 16) 2 ^ 9 * fPow (ZMod 16) 4 ^ 3 * fInv (ZMod 16) 8 ^ 2 := by
        calc _ = 8 * fPow (ZMod 16) 2 ^ 9 * fPow (ZMod 16) 4 ^ 3 * fInv (ZMod 16) 8 ^ 2 *
                (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 3 *
                (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 2 *
                (fPow (ZMod 16) 4 * fInv (ZMod 16) 4) ^ 2 := by ring
          _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv]; ring
      rw [hcL, show (8 * fPow (ZMod 16) 2 ^ 8 * fPow (ZMod 16) 4 ^ 3 * fInv (ZMod 16) 8 ^ 2) *
          fPow (ZMod 16) 1 ^ 2 =
          (8 * fPow (ZMod 16) 1 ^ 2) * fPow (ZMod 16) 2 ^ 8 * fPow (ZMod 16) 4 ^ 3 *
            fInv (ZMod 16) 8 ^ 2 by ring, zmod_sixteen_eight_fPow_sq (k := 1) (k2 := 2) rfl]
      ring
    rw [mul_neg, mul_add, ha, hb]
    ring
  have h1612 : PowerSeries.dissect 16 12 (oddOverpartitionTripleSeries (ZMod 16)) =
      expand 2 (NeZero.ne 2) (4 * fPow (ZMod 16) 2 * fPow (ZMod 16) 4 ^ 2 * fInv (ZMod 16) 1) := by
    rw [dissect_factor 8 4 2 1 rfl rfl, h84, PowerSeries.dissect_sub,
      PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), dissect_two_one_expand, sub_zero,
      fPow_one, (PowerSeries.dissect_two_pentagonalSeries_sq (ZMod 16)).2]
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, map_ofNat, expand_two_fPow_two, expand_two_fPow_four,
      expand_two_fInv_one]
    refine eq_of_mul_fPow_eq (R := ZMod 16) 2 11 ?_
    have hcL : (-2 * fPow (ZMod 16) 1 ^ 19 * fPow (ZMod 16) 4 ^ 2 * fInv (ZMod 16) 2 ^ 11) *
        (-2 * fPow (ZMod 16) 1 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 4) *
        fPow (ZMod 16) 2 ^ 11 =
        (4 * fPow (ZMod 16) 1 ^ 4) * fPow (ZMod 16) 1 ^ 16 * fPow (ZMod 16) 4 *
          fPow (ZMod 16) 8 ^ 2 := by
      calc _ = (4 * fPow (ZMod 16) 1 ^ 4) * fPow (ZMod 16) 1 ^ 16 * fPow (ZMod 16) 4 *
              fPow (ZMod 16) 8 ^ 2 *
              (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 11 *
              (fPow (ZMod 16) 4 * fInv (ZMod 16) 4) := by ring
        _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv]; ring
    have hcR : (4 * fPow (ZMod 16) 4 * fPow (ZMod 16) 8 ^ 2 * fInv (ZMod 16) 2) *
        fPow (ZMod 16) 2 ^ 11 =
        (4 * fPow (ZMod 16) 2 ^ 2) * fPow (ZMod 16) 2 ^ 8 * fPow (ZMod 16) 4 *
          fPow (ZMod 16) 8 ^ 2 := by
      calc _ = (4 * fPow (ZMod 16) 2 ^ 2) * fPow (ZMod 16) 2 ^ 8 * fPow (ZMod 16) 4 *
              fPow (ZMod 16) 8 ^ 2 * (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) := by ring
        _ = _ := by rw [fPow_mul_fInv, mul_one]
    rw [hcL, hcR, zmod_sixteen_four_fPow_four (k := 1) (k2 := 2) rfl,
      zmod_sixteen_fPow_sixteen (k := 1) (k2 := 2) rfl]
  refine oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq_zero ?_ n
  rw [dissect_factor 16 12 2 1 rfl rfl, h1612, dissect_two_one_expand]

/-- Modulo-$16$ scaling invariance $\overline{OPT}(8n) \equiv \overline{OPT}(4n) \pmod{16}$ for
all $n \in \mathbb{N}$. -/
theorem oddOverpartitionTripleCount_eight_mul_mod_sixteen (n : ℕ) :
    oddOverpartitionTripleCount (8 * n) ≡ oddOverpartitionTripleCount (4 * n) [MOD 16] := by
  rw [← add_zero (8 * n), ← add_zero (4 * n)]
  refine oddOverpartitionTripleCount_modEq_of_dissect_zmod_eq ?_ n
  rw [dissect_factor (K := 8) (N := 0) 4 0 2 0 rfl rfl,
    oddOverpartitionTripleSeries_zmod_sixteen_dissect_four_zero]
  have houter : pentagonalSeries (ZMod 16) ^ 10 *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16))) ^ 3 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16))) ^ 2 =
      expand 2 (NeZero.ne 2)
        (fPow (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 1 ^ 3 * fInv (ZMod 16) 4 ^ 2) *
        fPow (ZMod 16) 1 ^ 10 := by
    simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
    simp only [map_mul, map_pow, expand_two_fPow_two, expand_two_fInv_one, expand_two_fInv_four]
    ring
  conv_lhs =>
    rw [houter, PowerSeries.dissect_expand_mul (NeZero.ne 2) (by decide), zmod_sixteen_f1_pow_ten,
      PowerSeries.dissect_sub, dissect_two_zero_expand, dissect_two_zero_X_mul_expand, sub_zero]
  simp only [pentagonalSeries_eq, expand_fPow_one, fInv_def]
  refine eq_of_mul_fPow_eq (R := ZMod 16) 1 6 ?_
  refine eq_of_mul_fPow_eq (R := ZMod 16) 2 3 ?_
  refine eq_of_mul_fPow_eq (R := ZMod 16) 4 5 ?_
  refine eq_of_mul_fPow_eq (R := ZMod 16) 8 2 ?_
  have hcL : (fPow (ZMod 16) 2 ^ 3 * fInv (ZMod 16) 1 ^ 3 * fInv (ZMod 16) 4 ^ 2) *
      ((fPow (ZMod 16) 2 ^ 10 * fInv (ZMod 16) 1 ^ 2 * fInv (ZMod 16) 4 ^ 4) ^ 2 *
        (fPow (ZMod 16) 1 * fPow (ZMod 16) 4 ^ 5 * fInv (ZMod 16) 2 ^ 2 *
          fInv (ZMod 16) 8 ^ 2)) *
      fPow (ZMod 16) 1 ^ 6 * fPow (ZMod 16) 2 ^ 3 * fPow (ZMod 16) 4 ^ 5 * fPow (ZMod 16) 8 ^ 2 =
      fPow (ZMod 16) 2 ^ 24 := by
    calc _ = fPow (ZMod 16) 2 ^ 24 *
            (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 7 *
            (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 2 *
            (fPow (ZMod 16) 4 * fInv (ZMod 16) 4) ^ 10 *
            (fPow (ZMod 16) 8 * fInv (ZMod 16) 8) ^ 2 := by ring
      _ = fPow (ZMod 16) 2 ^ 24 := by
            rw [fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv]; ring
  have hcR : (fPow (ZMod 16) 1 ^ 10 * fPow (ZMod 16) 4 ^ 3 * fInv (ZMod 16) 2 ^ 3 *
        fInv (ZMod 16) 8 ^ 2) *
      fPow (ZMod 16) 1 ^ 6 * fPow (ZMod 16) 2 ^ 3 * fPow (ZMod 16) 4 ^ 5 * fPow (ZMod 16) 8 ^ 2 =
      fPow (ZMod 16) 1 ^ 16 * fPow (ZMod 16) 4 ^ 8 := by
    calc _ = fPow (ZMod 16) 1 ^ 16 * fPow (ZMod 16) 4 ^ 8 *
            (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 3 *
            (fPow (ZMod 16) 8 * fInv (ZMod 16) 8) ^ 2 := by ring
      _ = _ := by rw [fPow_mul_fInv, fPow_mul_fInv]; ring
  rw [hcL, hcR, zmod_sixteen_fPow_sixteen (k := 1) (k2 := 2) rfl,
    ← zmod_sixteen_fPow_sixteen (k := 2) (k2 := 4) rfl]
  ring

/-- Infinite family modulo $16$: for all $n, \alpha \in \mathbb{N}$,
$\overline{OPT}(2^\alpha (8n + 7)) \equiv 0 \pmod{16}$. -/
theorem oddOverpartitionTripleCount_two_pow_mul_eight_mul_add_seven_mod_sixteen (n α : ℕ) :
    oddOverpartitionTripleCount (2 ^ α * (8 * n + 7)) ≡ 0 [MOD 16] := by
  match α with
  | 0 =>
    simpa only [pow_zero, one_mul] using
      oddOverpartitionTripleCount_eight_mul_add_seven_mod_sixteen n
  | 1 =>
    simpa only [show 2 ^ 1 * (8 * n + 7) = 16 * n + 14 by ring] using
      oddOverpartitionTripleCount_sixteen_mul_add_fourteen_mod_sixteen n
  | 2 =>
    simpa only [show 2 ^ 2 * (8 * n + 7) = 32 * n + 28 by ring] using
      oddOverpartitionTripleCount_thirtytwo_mul_add_twentyeight_mod_sixteen n
  | α + 3 =>
    have ih := oddOverpartitionTripleCount_two_pow_mul_eight_mul_add_seven_mod_sixteen n (α + 2)
    have hstep := oddOverpartitionTripleCount_eight_mul_mod_sixteen (2 ^ α * (8 * n + 7))
    rw [show 8 * (2 ^ α * (8 * n + 7)) = 2 ^ (α + 3) * (8 * n + 7) by ring,
      show 4 * (2 ^ α * (8 * n + 7)) = 2 ^ (α + 2) * (8 * n + 7) by ring] at hstep
    exact hstep.trans ih

/-- Drema--Saikia corollary (`\alpha = 1` modulo $8$): for all $n \in \mathbb{N}$,
$\overline{OPT}(16n + 14) \equiv 0 \pmod{8}$. -/
theorem oddOverpartitionTripleCount_sixteen_mul_add_fourteen_mod_eight (n : ℕ) :
    oddOverpartitionTripleCount (16 * n + 14) ≡ 0 [MOD 8] :=
  (oddOverpartitionTripleCount_sixteen_mul_add_fourteen_mod_sixteen n).of_dvd (by decide)

end Papers.arxiv_2312_12011
