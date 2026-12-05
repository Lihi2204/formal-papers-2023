module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Robson da Silva, James A.
   Sellers, "Elementary Proofs of Arithmetic Properties for Schur-Type Overpartitions Modulo
   Small Powers of 2", arXiv:2308.06425v1, https://arxiv.org/abs/2308.06425. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06425.EtaPreliminaries

/-!
# Alaca–Alaca–Williams Residual Identity Modulo 16 and Closing Mod-32 Conjecture

Formalization of the residual eta-quotient series $L(q)$ from the proof of the modulo-$16$
internal congruence in Section 4 of Chern–da Silva–Sellers (`arXiv:2308.06425v1`, `main.tex` lines
480–505), its exact factorization via the Alaca–Alaca–Williams parameterization
$$L(q) \cdot \frac{f_4^2 f_6}{f_3^2} = 16 q s^4 t^2 (1 + q t)^3 (1 + 2 q t) (1 + 4 q t)$$
over an arbitrary commutative ring, its consequent vanishing modulo $16$, and the closing
modulo-$32$ internal congruence conjecture from Section 6 (`main.tex` lines 614–623).

## Main declarations

* `Papers.arxiv_2308_06425.internalMod16Residual`,
  `Papers.arxiv_2308_06425.internalMod16Residual_def`,
  `Papers.arxiv_2308_06425.map_internalMod16Residual`: the residual eta-quotient series $L(q)$
  (Eq. (4.6)) and its compatibility with ring homomorphisms.
* `Papers.arxiv_2308_06425.internalMod16Residual_mul_eta_eq_aaw`: the exact identity
  $L(q) \cdot f_4^2 f_6 / f_3^2 = 16 q s^4 t^2 (1 + q t)^3 (1 + 2 q t) (1 + 4 q t)$ over any
  commutative ring `R`.
* `Papers.arxiv_2308_06425.internalMod16Residual_zmod16_eq_zero`: vanishing $L(q) = 0$ in
  $(\mathbb{Z}/16\mathbb{Z})[[q]]$.
* `Papers.arxiv_2308_06425.eight_nsmul_X_mul_eta_zmod16_eq`,
  `Papers.arxiv_2308_06425.aaw_mod16_series_eq`: the modulo-$16$ eta-quotient congruence used in
  the proof of the internal congruence modulo $16$.
* `Papers.arxiv_2308_06425.internalMod32Conjecture`,
  `Papers.arxiv_2308_06425.internalMod32Conjecture_def`: statement of the unproved closing
  conjecture modulo $32$ (Conjecture 1).

## Source correspondence

Section 4 (`arXiv:2308.06425v1`, `main.tex` lines 480–505, Eq. (4.6))
and Section 6 (`main.tex` lines 614–623, Conjecture 1).
-/

public section

namespace Papers.arxiv_2308_06425

open PowerSeries (X coeff constantCoeff expand pentagonalSeries aawS aawT)
open scoped PowerSeries

/-! ### 1. The Residual Series $L(q)$ -/

/-- The residual eta-quotient series
$$L(q) = -\frac{f_2^4 f_3^8}{f_1^2 f_4^2 f_6} + 8q \frac{f_2 f_4 f_6^8}{f_1^2 f_{12}} +
  \frac{f_2^{10} f_3^4 f_6^5}{f_1^6 f_4^4 f_{12}^2} +
  4q \frac{f_2^4 f_3^6 f_{12}^2}{f_1^4 f_6}.$$ -/
noncomputable def internalMod16Residual (R : Type*) [CommRing R] : R⟦X⟧ :=
  -(expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
      Ring.inverse (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R))) +
    (8 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 8 *
      Ring.inverse (pentagonalSeries R ^ 2 * expand 12 (NeZero.ne 12) (pentagonalSeries R))) +
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 10 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
      Ring.inverse (pentagonalSeries R ^ 6 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) +
    (4 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
      Ring.inverse (pentagonalSeries R ^ 4 * expand 6 (NeZero.ne 6) (pentagonalSeries R)))

/-- Unfolding lemma for `internalMod16Residual`. -/
theorem internalMod16Residual_def (R : Type*) [CommRing R] :
    internalMod16Residual R =
      -(expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
          Ring.inverse (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R))) +
        (8 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 8 *
          Ring.inverse (pentagonalSeries R ^ 2 * expand 12 (NeZero.ne 12) (pentagonalSeries R))) +
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 10 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
          Ring.inverse (pentagonalSeries R ^ 6 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) +
        (4 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
          Ring.inverse (pentagonalSeries R ^ 4 * expand 6 (NeZero.ne 6) (pentagonalSeries R))) := by
  rfl

/-- Functoriality of `internalMod16Residual` under ring homomorphisms. -/
theorem map_internalMod16Residual {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (internalMod16Residual R) = internalMod16Residual S := by
  have hu1 : IsUnit (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
    (((PowerSeries.isUnit_pentagonalSeries R).pow 2).mul (isUnit_eta_pow (NeZero.ne 4) 2)).mul
      (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 6))
  have hu2 : IsUnit (pentagonalSeries R ^ 2 * expand 12 (NeZero.ne 12) (pentagonalSeries R)) :=
    ((PowerSeries.isUnit_pentagonalSeries R).pow 2).mul
      (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 12))
  have hu3 : IsUnit (pentagonalSeries R ^ 6 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) :=
    (((PowerSeries.isUnit_pentagonalSeries R).pow 6).mul (isUnit_eta_pow (NeZero.ne 4) 4)).mul
      (isUnit_eta_pow (NeZero.ne 12) 2)
  have hu4 : IsUnit (pentagonalSeries R ^ 4 * expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
    ((PowerSeries.isUnit_pentagonalSeries R).pow 4).mul
      (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 6))
  simp only [internalMod16Residual_def, map_add, map_neg, map_mul, map_pow, map_nsmul,
    PowerSeries.map_X, PowerSeries.map_ringInverse_of_isUnit _ hu1,
    PowerSeries.map_ringInverse_of_isUnit _ hu2, PowerSeries.map_ringInverse_of_isUnit _ hu3,
    PowerSeries.map_ringInverse_of_isUnit _ hu4, PowerSeries.map_expand,
    PowerSeries.map_pentagonalSeries]

/-! ### 2. Exact Alaca–Alaca–Williams Identity for $L(q) \cdot f_4^2 f_6 / f_3^2$ -/

private lemma aaw_eq_mul_ringInverse_of_pow24 {num den rhs : ℤ⟦X⟧}
    (hden_u : IsUnit den) (hnum1 : constantCoeff num = 1) (hden1 : constantCoeff den = 1)
    (hrhs1 : constantCoeff rhs = 1) (h24 : rhs ^ 24 * den ^ 24 = num ^ 24) :
    num * Ring.inverse den = rhs := by
  symm
  refine eq_mul_ringInverse_of_mul_eq hden_u ?_
  refine PowerSeries.eq_of_pow_eq_of_constantCoeff_eq_one (n := 24) (by decide) ?_ hnum1 ?_
  · rw [map_mul, hrhs1, hden1, mul_one]
  · rw [mul_pow, h24]

private lemma aaw_pow24_terms {R : Type*} [CommRing R]
    (f1 f2 f3 f4 f6 f12 s t A B C D : R)
    (h1 : f1 ^ 24 = s ^ 12 * t * A ^ 12 * B ^ 3 * C ^ 4 * D ^ 3)
    (h2 : f2 ^ 24 = s ^ 12 * t ^ 2 * A ^ 6 * B ^ 6 * C ^ 2 * D ^ 6)
    (h3 : f3 ^ 24 = s ^ 12 * t ^ 3 * A ^ 4 * B * C ^ 12 * D)
    (h4 : f4 ^ 24 = s ^ 12 * t ^ 4 * A ^ 3 * B ^ 12 * C * D ^ 3)
    (h6 : f6 ^ 24 = s ^ 12 * t ^ 6 * A ^ 2 * B ^ 2 * C ^ 6 * D ^ 2)
    (h12 : f12 ^ 24 = s ^ 12 * t ^ 12 * A * B ^ 4 * C ^ 3 * D) :
    ((s ^ 4 * t * A * B * C ^ 3 * D) ^ 24 * (f1 ^ 2) ^ 24 = (f2 ^ 4 * f3 ^ 6) ^ 24) ∧
    ((s ^ 4 * t ^ 2 * B ^ 2 * C * D) ^ 24 * (f1 ^ 2 * f3 ^ 2 * f12) ^ 24 =
      (f2 * f4 ^ 3 * f6 ^ 9) ^ 24) ∧
    ((s ^ 4 * t * B * C ^ 2 * D ^ 2) ^ 24 * (f1 ^ 6 * f4 ^ 2 * f12 ^ 2) ^ 24 =
      (f2 ^ 10 * f3 ^ 2 * f6 ^ 6) ^ 24) ∧
    ((s ^ 4 * t ^ 2 * B ^ 2 * C ^ 2 * D) ^ 24 * (f1 ^ 4) ^ 24 =
      (f2 ^ 4 * f3 ^ 4 * f4 ^ 2 * f12 ^ 2) ^ 24) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (s ^ 4 * t * A * B * C ^ 3 * D) ^ 24 * (f1 ^ 2) ^ 24
        = (f1 ^ 24) ^ 2 * (s ^ 4 * t * A * B * C ^ 3 * D) ^ 24 := by ring
      _ = (f2 ^ 24) ^ 4 * (f3 ^ 24) ^ 6 := by rw [h1, h2, h3]; ring
      _ = (f2 ^ 4 * f3 ^ 6) ^ 24 := by ring
  · calc (s ^ 4 * t ^ 2 * B ^ 2 * C * D) ^ 24 * (f1 ^ 2 * f3 ^ 2 * f12) ^ 24
        = (f1 ^ 24) ^ 2 * (f3 ^ 24) ^ 2 * f12 ^ 24 *
            (s ^ 4 * t ^ 2 * B ^ 2 * C * D) ^ 24 := by ring
      _ = f2 ^ 24 * (f4 ^ 24) ^ 3 * (f6 ^ 24) ^ 9 := by rw [h1, h2, h3, h4, h6, h12]; ring
      _ = (f2 * f4 ^ 3 * f6 ^ 9) ^ 24 := by ring
  · calc (s ^ 4 * t * B * C ^ 2 * D ^ 2) ^ 24 * (f1 ^ 6 * f4 ^ 2 * f12 ^ 2) ^ 24
        = (f1 ^ 24) ^ 6 * (f4 ^ 24) ^ 2 * (f12 ^ 24) ^ 2 *
            (s ^ 4 * t * B * C ^ 2 * D ^ 2) ^ 24 := by ring
      _ = (f2 ^ 24) ^ 10 * (f3 ^ 24) ^ 2 * (f6 ^ 24) ^ 6 := by rw [h1, h2, h3, h4, h6, h12]; ring
      _ = (f2 ^ 10 * f3 ^ 2 * f6 ^ 6) ^ 24 := by ring
  · calc (s ^ 4 * t ^ 2 * B ^ 2 * C ^ 2 * D) ^ 24 * (f1 ^ 4) ^ 24
        = (f1 ^ 24) ^ 4 * (s ^ 4 * t ^ 2 * B ^ 2 * C ^ 2 * D) ^ 24 := by ring
      _ = (f2 ^ 24) ^ 4 * (f3 ^ 24) ^ 4 * (f4 ^ 24) ^ 2 * (f12 ^ 24) ^ 2 := by
          rw [h1, h2, h3, h4, h12]; ring
      _ = (f2 ^ 4 * f3 ^ 4 * f4 ^ 2 * f12 ^ 2) ^ 24 := by ring

private lemma aaw_pow24_terms_int :
    ((aawS ℤ ^ 4 * aawT ℤ * (1 - (2 : ℕ) • (X * aawT ℤ)) * (1 + X * aawT ℤ) *
          (1 + (2 : ℕ) • (X * aawT ℤ)) ^ 3 * (1 + (4 : ℕ) • (X * aawT ℤ))) ^ 24 *
        (pentagonalSeries ℤ ^ 2) ^ 24 =
      (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 6) ^ 24) ∧
    ((aawS ℤ ^ 4 * aawT ℤ ^ 2 * (1 + X * aawT ℤ) ^ 2 *
          (1 + (2 : ℕ) • (X * aawT ℤ)) * (1 + (4 : ℕ) • (X * aawT ℤ))) ^ 24 *
        (pentagonalSeries ℤ ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries ℤ)) ^ 24 =
      (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 9) ^ 24) ∧
    ((aawS ℤ ^ 4 * aawT ℤ * (1 + X * aawT ℤ) *
          (1 + (2 : ℕ) • (X * aawT ℤ)) ^ 2 * (1 + (4 : ℕ) • (X * aawT ℤ)) ^ 2) ^ 24 *
        (pentagonalSeries ℤ ^ 6 * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 2) ^ 24 =
      (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 10 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 6) ^ 24) ∧
    ((aawS ℤ ^ 4 * aawT ℤ ^ 2 * (1 + X * aawT ℤ) ^ 2 *
          (1 + (2 : ℕ) • (X * aawT ℤ)) ^ 2 * (1 + (4 : ℕ) • (X * aawT ℤ))) ^ 24 *
        (pentagonalSeries ℤ ^ 4) ^ 24 =
      (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 4 *
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 2) ^ 24) :=
  aaw_pow24_terms
    (pentagonalSeries ℤ)
    (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ))
    (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ))
    (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ))
    (expand 6 (NeZero.ne 6) (pentagonalSeries ℤ))
    (expand 12 (NeZero.ne 12) (pentagonalSeries ℤ))
    (aawS ℤ) (aawT ℤ)
    (1 - (2 : ℕ) • (X * aawT ℤ))
    (1 + X * aawT ℤ)
    (1 + (2 : ℕ) • (X * aawT ℤ))
    (1 + (4 : ℕ) • (X * aawT ℤ))
    PowerSeries.pentagonalSeries_pow_24_aaw
    PowerSeries.expand_two_pentagonalSeries_pow_24_aaw
    PowerSeries.expand_three_pentagonalSeries_pow_24_aaw
    PowerSeries.expand_four_pentagonalSeries_pow_24_aaw
    PowerSeries.expand_six_pentagonalSeries_pow_24_aaw
    PowerSeries.expand_twelve_pentagonalSeries_pow_24_aaw

private lemma aaw_term1_int :
    expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 6 *
        Ring.inverse (pentagonalSeries ℤ ^ 2) =
      aawS ℤ ^ 4 * aawT ℤ * (1 - (2 : ℕ) • (X * aawT ℤ)) * (1 + X * aawT ℤ) *
        (1 + (2 : ℕ) • (X * aawT ℤ)) ^ 3 * (1 + (4 : ℕ) • (X * aawT ℤ)) :=
  aaw_eq_mul_ringInverse_of_pow24 ((PowerSeries.isUnit_pentagonalSeries ℤ).pow 2)
    (by simp) (by simp) (by simp [PowerSeries.constantCoeff_aawS, PowerSeries.constantCoeff_aawT])
    aaw_pow24_terms_int.1

private lemma aaw_term2_int :
    expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 9 *
        Ring.inverse (pentagonalSeries ℤ ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries ℤ)) =
      aawS ℤ ^ 4 * aawT ℤ ^ 2 * (1 + X * aawT ℤ) ^ 2 *
        (1 + (2 : ℕ) • (X * aawT ℤ)) * (1 + (4 : ℕ) • (X * aawT ℤ)) :=
  aaw_eq_mul_ringInverse_of_pow24
    ((((PowerSeries.isUnit_pentagonalSeries ℤ).pow 2).mul (isUnit_eta_pow (NeZero.ne 3) 2)).mul
      (PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 12)))
    (by simp) (by simp) (by simp [PowerSeries.constantCoeff_aawS, PowerSeries.constantCoeff_aawT])
    aaw_pow24_terms_int.2.1

private lemma aaw_term3_int :
    expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 10 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 6 *
        Ring.inverse (pentagonalSeries ℤ ^ 6 *
          expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 2) =
      aawS ℤ ^ 4 * aawT ℤ * (1 + X * aawT ℤ) *
        (1 + (2 : ℕ) • (X * aawT ℤ)) ^ 2 * (1 + (4 : ℕ) • (X * aawT ℤ)) ^ 2 :=
  aaw_eq_mul_ringInverse_of_pow24
    ((((PowerSeries.isUnit_pentagonalSeries ℤ).pow 6).mul (isUnit_eta_pow (NeZero.ne 4) 2)).mul
      (isUnit_eta_pow (NeZero.ne 12) 2))
    (by simp) (by simp) (by simp [PowerSeries.constantCoeff_aawS, PowerSeries.constantCoeff_aawT])
    aaw_pow24_terms_int.2.2.1

private lemma aaw_term4_int :
    expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 4 *
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 2 *
        Ring.inverse (pentagonalSeries ℤ ^ 4) =
      aawS ℤ ^ 4 * aawT ℤ ^ 2 * (1 + X * aawT ℤ) ^ 2 *
        (1 + (2 : ℕ) • (X * aawT ℤ)) ^ 2 * (1 + (4 : ℕ) • (X * aawT ℤ)) :=
  aaw_eq_mul_ringInverse_of_pow24 ((PowerSeries.isUnit_pentagonalSeries ℤ).pow 4)
    (by simp) (by simp) (by simp [PowerSeries.constantCoeff_aawS, PowerSeries.constantCoeff_aawT])
    aaw_pow24_terms_int.2.2.2

private lemma internalMod16Residual_mul_eta_int :
    internalMod16Residual ℤ *
        (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 2)) =
      (16 : ℕ) • (X * aawS ℤ ^ 4 * aawT ℤ ^ 2 *
        (1 + X * aawT ℤ) ^ 3 *
        (1 + (2 : ℕ) • (X * aawT ℤ)) *
        (1 + (4 : ℕ) • (X * aawT ℤ))) := by
  set f1 := pentagonalSeries ℤ
  set f2 := expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)
  set f3 := expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)
  set f4 := expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)
  set f6 := expand 6 (NeZero.ne 6) (pentagonalSeries ℤ)
  set f12 := expand 12 (NeZero.ne 12) (pentagonalSeries ℤ)
  have hu1 : IsUnit f1 := PowerSeries.isUnit_pentagonalSeries ℤ
  have hu3 : IsUnit f3 := PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 3)
  have hu4 : IsUnit f4 := PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 4)
  have hu6 : IsUnit f6 := PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 6)
  have hu12 : IsUnit f12 := PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 12)
  have ht1 :
      f2 ^ 4 * f3 ^ 8 * Ring.inverse (f1 ^ 2 * f4 ^ 2 * f6) *
          (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2)) =
        f2 ^ 4 * f3 ^ 6 * Ring.inverse (f1 ^ 2) := by
    refine eq_mul_ringInverse_of_mul_eq (hu1.pow 2) ?_
    have hc1 : f1 ^ 2 * f4 ^ 2 * f6 * Ring.inverse (f1 ^ 2 * f4 ^ 2 * f6) = 1 :=
      Ring.mul_inverse_cancel _ (((hu1.pow 2).mul (hu4.pow 2)).mul hu6)
    have hc3 : f3 ^ 2 * Ring.inverse (f3 ^ 2) = 1 := Ring.mul_inverse_cancel _ (hu3.pow 2)
    calc f2 ^ 4 * f3 ^ 8 * Ring.inverse (f1 ^ 2 * f4 ^ 2 * f6) *
            (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2)) * f1 ^ 2
        = f2 ^ 4 * f3 ^ 6 * (f1 ^ 2 * f4 ^ 2 * f6 * Ring.inverse (f1 ^ 2 * f4 ^ 2 * f6)) *
            (f3 ^ 2 * Ring.inverse (f3 ^ 2)) := by ring
      _ = f2 ^ 4 * f3 ^ 6 := by rw [hc1, hc3]; ring
  have ht2 :
      X * f2 * f4 * f6 ^ 8 * Ring.inverse (f1 ^ 2 * f12) *
          (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2)) =
        X * (f2 * f4 ^ 3 * f6 ^ 9 * Ring.inverse (f1 ^ 2 * f3 ^ 2 * f12)) := by
    have hinv : Ring.inverse (f1 ^ 2 * f12) * Ring.inverse (f3 ^ 2) =
        Ring.inverse (f1 ^ 2 * f3 ^ 2 * f12) := by
      rw [← ringInverse_mul_of_isUnit ((hu1.pow 2).mul hu12) (hu3.pow 2)]
      congr 1; ring
    calc X * f2 * f4 * f6 ^ 8 * Ring.inverse (f1 ^ 2 * f12) *
            (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2))
        = X * (f2 * f4 ^ 3 * f6 ^ 9 * (Ring.inverse (f1 ^ 2 * f12) * Ring.inverse (f3 ^ 2))) := by
          ring
      _ = X * (f2 * f4 ^ 3 * f6 ^ 9 * Ring.inverse (f1 ^ 2 * f3 ^ 2 * f12)) := by rw [hinv]
  have ht3 :
      f2 ^ 10 * f3 ^ 4 * f6 ^ 5 * Ring.inverse (f1 ^ 6 * f4 ^ 4 * f12 ^ 2) *
          (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2)) =
        f2 ^ 10 * f3 ^ 2 * f6 ^ 6 * Ring.inverse (f1 ^ 6 * f4 ^ 2 * f12 ^ 2) := by
    refine eq_mul_ringInverse_of_mul_eq (((hu1.pow 6).mul (hu4.pow 2)).mul (hu12.pow 2)) ?_
    have hc1 : f1 ^ 6 * f4 ^ 4 * f12 ^ 2 * Ring.inverse (f1 ^ 6 * f4 ^ 4 * f12 ^ 2) = 1 :=
      Ring.mul_inverse_cancel _ (((hu1.pow 6).mul (hu4.pow 4)).mul (hu12.pow 2))
    have hc3 : f3 ^ 2 * Ring.inverse (f3 ^ 2) = 1 := Ring.mul_inverse_cancel _ (hu3.pow 2)
    calc f2 ^ 10 * f3 ^ 4 * f6 ^ 5 * Ring.inverse (f1 ^ 6 * f4 ^ 4 * f12 ^ 2) *
            (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2)) * (f1 ^ 6 * f4 ^ 2 * f12 ^ 2)
        = f2 ^ 10 * f3 ^ 2 * f6 ^ 6 *
            (f1 ^ 6 * f4 ^ 4 * f12 ^ 2 * Ring.inverse (f1 ^ 6 * f4 ^ 4 * f12 ^ 2)) *
            (f3 ^ 2 * Ring.inverse (f3 ^ 2)) := by ring
      _ = f2 ^ 10 * f3 ^ 2 * f6 ^ 6 := by rw [hc1, hc3]; ring
  have ht4 :
      X * f2 ^ 4 * f3 ^ 6 * f12 ^ 2 * Ring.inverse (f1 ^ 4 * f6) *
          (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2)) =
        X * (f2 ^ 4 * f3 ^ 4 * f4 ^ 2 * f12 ^ 2 * Ring.inverse (f1 ^ 4)) := by
    have haux :
        f2 ^ 4 * f3 ^ 6 * f12 ^ 2 * Ring.inverse (f1 ^ 4 * f6) *
            (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2)) =
          f2 ^ 4 * f3 ^ 4 * f4 ^ 2 * f12 ^ 2 * Ring.inverse (f1 ^ 4) := by
      refine eq_mul_ringInverse_of_mul_eq (hu1.pow 4) ?_
      have hc1 : f1 ^ 4 * f6 * Ring.inverse (f1 ^ 4 * f6) = 1 :=
        Ring.mul_inverse_cancel _ ((hu1.pow 4).mul hu6)
      have hc3 : f3 ^ 2 * Ring.inverse (f3 ^ 2) = 1 := Ring.mul_inverse_cancel _ (hu3.pow 2)
      calc f2 ^ 4 * f3 ^ 6 * f12 ^ 2 * Ring.inverse (f1 ^ 4 * f6) *
              (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2)) * f1 ^ 4
          = f2 ^ 4 * f3 ^ 4 * f4 ^ 2 * f12 ^ 2 *
              (f1 ^ 4 * f6 * Ring.inverse (f1 ^ 4 * f6)) *
              (f3 ^ 2 * Ring.inverse (f3 ^ 2)) := by ring
        _ = f2 ^ 4 * f3 ^ 4 * f4 ^ 2 * f12 ^ 2 := by rw [hc1, hc3]; ring
    calc X * f2 ^ 4 * f3 ^ 6 * f12 ^ 2 * Ring.inverse (f1 ^ 4 * f6) *
            (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2))
        = X * (f2 ^ 4 * f3 ^ 6 * f12 ^ 2 * Ring.inverse (f1 ^ 4 * f6) *
            (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2))) := by ring
      _ = X * (f2 ^ 4 * f3 ^ 4 * f4 ^ 2 * f12 ^ 2 * Ring.inverse (f1 ^ 4)) := by rw [haux]
  rw [internalMod16Residual_def]
  change (- (f2 ^ 4 * f3 ^ 8 * Ring.inverse (f1 ^ 2 * f4 ^ 2 * f6)) +
      (8 : ℕ) • (X * f2 * f4 * f6 ^ 8 * Ring.inverse (f1 ^ 2 * f12)) +
      f2 ^ 10 * f3 ^ 4 * f6 ^ 5 * Ring.inverse (f1 ^ 6 * f4 ^ 4 * f12 ^ 2) +
      (4 : ℕ) • (X * f2 ^ 4 * f3 ^ 6 * f12 ^ 2 * Ring.inverse (f1 ^ 4 * f6))) *
      (f4 ^ 2 * f6 * Ring.inverse (f3 ^ 2)) = _
  simp only [add_mul, neg_mul, smul_mul_assoc, ht1, ht2, ht3, ht4]
  rw [aaw_term1_int, aaw_term2_int, aaw_term3_int, aaw_term4_int]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Exact Alaca–Alaca–Williams factorization of the residual series:
$$L(q) \cdot \frac{f_4^2 f_6}{f_3^2} = 16 q s^4 t^2 (1 + q t)^3 (1 + 2 q t) (1 + 4 q t)$$
over an arbitrary commutative ring `R`. -/
theorem internalMod16Residual_mul_eta_eq_aaw {R : Type*} [CommRing R] :
    internalMod16Residual R *
        (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2)) =
      (16 : ℕ) • (X * aawS R ^ 4 * aawT R ^ 2 *
        (1 + X * aawT R) ^ 3 *
        (1 + (2 : ℕ) • (X * aawT R)) *
        (1 + (4 : ℕ) • (X * aawT R))) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) internalMod16Residual_mul_eta_int
  simpa only [map_mul, map_pow, map_add, map_one, map_nsmul, PowerSeries.map_X,
    map_internalMod16Residual,
    PowerSeries.map_ringInverse_of_isUnit _ (isUnit_eta_pow (NeZero.ne 3) 2),
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries, PowerSeries.map_aawS,
    PowerSeries.map_aawT] using hmap

/-! ### 3. Vanishing Modulo 16 and Eta-Quotient Identity in $(\mathbb{Z}/16\mathbb{Z})[[q]]$ -/

/-- Vanishing of the residual series $L(q)$ in $(\mathbb{Z}/16\mathbb{Z})[[q]]$. -/
theorem internalMod16Residual_zmod16_eq_zero : internalMod16Residual (ZMod 16) = 0 := by
  have h := internalMod16Residual_mul_eta_eq_aaw (R := ZMod 16)
  have hzero :
      (16 : ℕ) • (X * aawS (ZMod 16) ^ 4 * aawT (ZMod 16) ^ 2 *
        (1 + X * aawT (ZMod 16)) ^ 3 *
        (1 + (2 : ℕ) • (X * aawT (ZMod 16))) *
        (1 + (4 : ℕ) • (X * aawT (ZMod 16)))) = 0 := by
    rw [nsmul_eq_mul]
    have h16 : ((16 : ℕ) : (ZMod 16)⟦X⟧) = 0 := by
      rw [← map_natCast (PowerSeries.C (R := ZMod 16))]
      have hz : ((16 : ℕ) : ZMod 16) = 0 := by decide
      rw [hz, map_zero]
    rw [h16, zero_mul]
  rw [hzero] at h
  have hu : IsUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) *
      Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 2)) :=
    ((isUnit_eta_pow (NeZero.ne 4) 2).mul
      (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 16) (NeZero.ne 6))).mul
      (isUnit_ringInverse_of_isUnit (isUnit_eta_pow (NeZero.ne 3) 2))
  simpa only [zero_mul] using eq_mul_ringInverse_of_mul_eq hu h

/-- Modulo-$16$ Frobenius identity (using $f_2^2 \equiv f_4 \pmod 2$ and
$f_2 f_6^2 / (f_1^2 f_{12}) \equiv 1 \pmod 2$):
$$8 q f_2^2 f_6^6 \equiv 8 q \frac{f_2 f_4 f_6^8}{f_1^2 f_{12}} \pmod{16}.$$ -/
theorem eight_nsmul_X_mul_eta_zmod16_eq :
    (8 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 6) =
      (8 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 8 *
        Ring.inverse (pentagonalSeries (ZMod 16) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16)))) := by
  have hu : IsUnit (pentagonalSeries (ZMod 16) ^ 2 *
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16))) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 16)).pow 2).mul
      (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 16) (NeZero.ne 12))
  refine PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_
  simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_ringInverse_of_isUnit _ hu,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  have hu2 : IsUnit (pentagonalSeries (ZMod 2) ^ 2 *
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2))) :=
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 2).mul
      (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 12))
  refine eq_mul_ringInverse_of_mul_eq hu2 ?_
  have hf1 : pentagonalSeries (ZMod 2) ^ 2 = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) :=
    PowerSeries.pentagonalSeries_pow_prime_zmod Nat.prime_two
  have hf2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2 =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) := by
    simpa only [mul_one, pow_one] using
      PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 2) (NeZero.ne 2) 1
  have hf6 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) ^ 2 =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) := by
    simpa only [mul_one, pow_one] using
      PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 6) (NeZero.ne 6) 1
  rw [hf1, hf2, ← hf6]
  ring

/-- Modulo-$16$ eta-quotient identity in $(\mathbb{Z}/16\mathbb{Z})[[q]]$:
$$-\frac{f_2^4 f_3^8}{f_1^2 f_4^2 f_6} + 8 q f_2^2 f_6^6 =
  -\frac{f_2^{10} f_3^4 f_6^5}{f_1^6 f_4^4 f_{12}^2} -
  4 q \frac{f_2^4 f_3^6 f_{12}^2}{f_1^4 f_6}.$$ -/
theorem aaw_mod16_series_eq :
    -(expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 8 *
        Ring.inverse (pentagonalSeries (ZMod 16) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)))) +
      (8 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 6) =
    -(expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 10 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 5 *
        Ring.inverse (pentagonalSeries (ZMod 16) ^ 6 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16)) ^ 2)) -
      (4 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 6 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16)) ^ 2 *
        Ring.inverse (pentagonalSeries (ZMod 16) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)))) := by
  have h := internalMod16Residual_zmod16_eq_zero
  rw [internalMod16Residual_def, ← eight_nsmul_X_mul_eta_zmod16_eq] at h
  exact eq_of_sub_eq_zero (by rw [← h]; abel)

/-! ### 4. Closing Open Conjecture Modulo 32 -/

/-- Conjectured modulo-$32$ internal congruences for Schur-type overpartitions: for all $n \ge 0$,
$S(256n + 123) \equiv S(64n + 31) \pmod{32}$,
$S(256n + 171) \equiv S(64n + 43) \pmod{32}$,
$S(256n + 235) \equiv S(64n + 59) \pmod{32}$, and
$S(256n + 251) \equiv S(64n + 63) \pmod{32}$.
This open proposition is stated faithfully for completeness and is not assumed by any theorem. -/
def internalMod32Conjecture : Prop :=
  ∀ n : ℕ,
    schurCount (256 * n + 123) ≡ schurCount (64 * n + 31) [MOD 32] ∧
    schurCount (256 * n + 171) ≡ schurCount (64 * n + 43) [MOD 32] ∧
    schurCount (256 * n + 235) ≡ schurCount (64 * n + 59) [MOD 32] ∧
    schurCount (256 * n + 251) ≡ schurCount (64 * n + 63) [MOD 32]

/-- Unfolding lemma for `internalMod32Conjecture`. -/
theorem internalMod32Conjecture_def :
    internalMod32Conjecture ↔
      ∀ n : ℕ,
        schurCount (256 * n + 123) ≡ schurCount (64 * n + 31) [MOD 32] ∧
        schurCount (256 * n + 171) ≡ schurCount (64 * n + 43) [MOD 32] ∧
        schurCount (256 * n + 235) ≡ schurCount (64 * n + 59) [MOD 32] ∧
        schurCount (256 * n + 251) ≡ schurCount (64 * n + 63) [MOD 32] :=
  Iff.rfl

end Papers.arxiv_2308_06425
