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

public import Papers.arxiv_2308_06425.Dissections

/-!
# Base Congruences Modulo $16$ for Schur-Type Overpartitions

First cases of the infinite family of Ramanujan-like congruences modulo $16$ for the Schur-type
overpartition function $S(n)$: $S(32n + 31) \equiv 0 \pmod{16}$, $S(128n + 123) \equiv 0 \pmod{16}$,
and $S(512n + 491) \equiv 0 \pmod{16}$, together with the intermediate modulo-$16$ generating
function dissections exported for the internal congruence modulo $16$. All proofs use standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2308_06425.dissect_sixteen_fifteen_schurSeries_zmod16`: repaired $16$-dissection
  at residue $15 \pmod{16}$ modulo $16$.
* `Papers.arxiv_2308_06425.schurCount_32n_add_31_mod16`: $S(32n + 31) \equiv 0 \pmod{16}$.
* `Papers.arxiv_2308_06425.dissect_sixteen_eleven_schurSeries_zmod16`: $16$-dissection at
  residue $11 \pmod{16}$ modulo $16$.
* `Papers.arxiv_2308_06425.schurCount_128n_add_123_mod16`: $S(128n + 123) \equiv 0 \pmod{16}$.
* `Papers.arxiv_2308_06425.dissect_thirtytwo_eleven_schurSeries_zmod16`: repaired $32$-dissection
  at residue $11 \pmod{32}$ modulo $16$.
* `Papers.arxiv_2308_06425.dissect_sixtyfour_fortythree_schurSeries_zmod16`: $64$-dissection at
  residue $43 \pmod{64}$ modulo $16$.
* `Papers.arxiv_2308_06425.schurCount_512n_add_491_mod16`: $S(512n + 491) \equiv 0 \pmod{16}$.
* `Papers.arxiv_2308_06425.theorem_c1`: combined base congruences modulo $16$.

## Source correspondence

Section 4 (`arXiv:2308.06425v1`, `main.tex` lines 350–453): Theorem 9, and
`\label{64n43mod16}`.

## Formalization Notes

1. In the proof of `\eqref{eq22.6.1}` (`main.tex` lines 371, 374, 375), the intermediate displays
   for $\sum_{n=0}^{\infty} S(16n + 15)\, q^n \pmod{16}$ include an extraneous factor of $f_{24}$
   (then $f_{12}$) in the second term, printing $-4 f_2^2 f_6^3 f_{12}$ in place of
   $-4 f_2^2 f_6^3$; both expressions are functions of $q^2$, so `\eqref{eq22.6.1}` itself holds as
   stated.
2. In the proof of `\eqref{eq22.6.3}` (`main.tex` line 425), the intermediate display for
   $\sum_{n=0}^{\infty} S(32n + 11)\, q^n \pmod{16}$ prints $8 q^2 f_2 f_6^3 f_{24}^3$ in place of
   $8 q^2 f_2 f_6^3 f_{12}^3$; both expressions are functions of $q^2$ and vanish upon taking the
   odd part, so `\eqref{64n43mod16}` and `\eqref{eq22.6.3}` hold as stated.
-/

public section

namespace Papers.arxiv_2308_06425

open PowerSeries (X dissect expand pentagonalSeries)
open scoped PowerSeries

local notation "f₁" => pentagonalSeries (ZMod 16)
local notation "f₂" => expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16))
local notation "f₃" => expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16))
local notation "f₄" => expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16))
local notation "f₆" => expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16))
local notation "f₈" => expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16))
local notation "f₁₂" => expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16))
local notation "f₁₆" => expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 16))
local notation "f₂₄" => expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 16))
local notation "f₄₈" => expand 48 (NeZero.ne 48) (pentagonalSeries (ZMod 16))

local notation "g₁" => pentagonalSeries (ZMod 4)
local notation "g₂" => expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4))
local notation "g₃" => expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4))
local notation "g₄" => expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4))
local notation "g₆" => expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4))
local notation "g₈" => expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 4))
local notation "g₁₂" => expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 4))
local notation "g₂₄" => expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 4))

local notation "h₁" => pentagonalSeries (ZMod 8)
local notation "h₂" => expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))
local notation "h₃" => expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8))
local notation "h₄" => expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8))
local notation "h₆" => expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8))
local notation "h₈" => expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 8))
local notation "h₁₂" => expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8))
local notation "h₂₄" => expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 8))

/-! ### 1. Algebraic, Dissection, and Modulo-16 Frobenius Helpers -/

private lemma nsmul_eta_frac_eq {R : Type*} [CommRing R] {k : ℕ} {n₁ d₁ n₂ d₂ : R⟦X⟧}
    (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂) (h : k • (n₁ * d₂) = k • (n₂ * d₁)) :
    k • (n₁ * Ring.inverse d₁) = k • (n₂ * Ring.inverse d₂) := by
  refine (hd₁.mul hd₂).mul_right_cancel ?_
  calc
    k • (n₁ * Ring.inverse d₁) * (d₁ * d₂) = k • (n₁ * (Ring.inverse d₁ * d₁) * d₂) := by
      simp only [nsmul_eq_mul]; ring
    _ = k • (n₁ * d₂) := by rw [Ring.inverse_mul_cancel _ hd₁, mul_one]
    _ = k • (n₂ * d₁) := h
    _ = k • (n₂ * (Ring.inverse d₂ * d₂) * d₁) := by rw [Ring.inverse_mul_cancel _ hd₂, mul_one]
    _ = k • (n₂ * Ring.inverse d₂) * (d₁ * d₂) := by simp only [nsmul_eq_mul]; ring

private lemma nsmul_eta_frac_eq_of_mul {R : Type*} [CommRing R] {k : ℕ} {n₁ d₁ n₂ : R⟦X⟧}
    (hd₁ : IsUnit d₁) (h : k • n₁ = k • (n₂ * d₁)) :
    k • (n₁ * Ring.inverse d₁) = k • n₂ := by
  rw [← mul_one n₂, ← Ring.inverse_one (M₀ := R⟦X⟧)]
  exact nsmul_eta_frac_eq hd₁ isUnit_one (by simpa only [mul_one] using h)

private lemma nsmul_eta_frac_mul_eq {R : Type*} [CommRing R] {k : ℕ} {n₁ d₁ n₂ d₂ n d : R⟦X⟧}
    (hd : IsUnit (d₁ * d₂ * d)) (h : k • (n₁ * n₂ * d) = k • (n * d₁ * d₂)) :
    k • ((n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂)) = k • (n * Ring.inverse d) := by
  rcases IsUnit.mul_iff.mp hd with ⟨hd12, hd'⟩
  rcases IsUnit.mul_iff.mp hd12 with ⟨hd₁, hd₂⟩
  rw [show (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) =
      (n₁ * n₂) * Ring.inverse (d₁ * d₂) by rw [ringInverse_mul_of_isUnit hd₁ hd₂]; ring]
  exact nsmul_eta_frac_eq hd12 hd' (by rw [← mul_assoc]; exact h)

private lemma nsmul_eta_frac_mul_eq_of_mul {R : Type*} [CommRing R] {k : ℕ} {n₁ d₁ n₂ d₂ n : R⟦X⟧}
    (hd : IsUnit (d₁ * d₂)) (h : k • (n₁ * n₂) = k • (n * d₁ * d₂)) :
    k • ((n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂)) = k • n := by
  rw [← mul_one n, ← Ring.inverse_one (M₀ := R⟦X⟧)]
  exact nsmul_eta_frac_mul_eq (by rw [mul_one]; exact hd) (by rw [mul_one]; exact h)

private lemma eta_frac_mul_eq {R : Type*} [CommRing R] {n₁ d₁ n₂ d₂ n d : R⟦X⟧}
    (hd : IsUnit (d₁ * d₂ * d)) (h : n₁ * n₂ * d = n * d₁ * d₂) :
    (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) = n * Ring.inverse d := by
  simpa only [one_nsmul] using nsmul_eta_frac_mul_eq (k := 1) hd (by simpa only [one_nsmul] using h)

private lemma nsmul_eta_frac_mul3_eq {R : Type*} [CommRing R] {k : ℕ}
    {n₁ d₁ n₂ d₂ n₃ d₃ n d : R⟦X⟧} (hd : IsUnit (d₁ * d₂ * d₃ * d))
    (h : k • (n₁ * n₂ * n₃ * d) = k • (n * d₁ * d₂ * d₃)) :
    k • ((n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) * (n₃ * Ring.inverse d₃)) =
      k • (n * Ring.inverse d) := by
  rcases IsUnit.mul_iff.mp hd with ⟨hd123, hd'⟩
  rcases IsUnit.mul_iff.mp hd123 with ⟨hd12, hd₃⟩
  rcases IsUnit.mul_iff.mp hd12 with ⟨hd₁, hd₂⟩
  rw [show (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) * (n₃ * Ring.inverse d₃) =
      (n₁ * n₂ * n₃) * Ring.inverse (d₁ * d₂ * d₃) by
    rw [ringInverse_mul_of_isUnit hd12 hd₃, ringInverse_mul_of_isUnit hd₁ hd₂]; ring]
  exact nsmul_eta_frac_eq hd123 hd' (by simpa only [mul_assoc] using h)

private lemma nsmul_eta_frac_mul3_eq_of_mul {R : Type*} [CommRing R] {k : ℕ}
    {n₁ d₁ n₂ d₂ n₃ d₃ n : R⟦X⟧} (hd : IsUnit (d₁ * d₂ * d₃))
    (h : k • (n₁ * n₂ * n₃) = k • (n * d₁ * d₂ * d₃)) :
    k • ((n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) * (n₃ * Ring.inverse d₃)) = k • n := by
  rw [← mul_one n, ← Ring.inverse_one (M₀ := R⟦X⟧)]
  exact nsmul_eta_frac_mul3_eq (by rw [mul_one]; exact hd) (by rw [mul_one]; exact h)

private lemma eta_frac_mul3_eq {R : Type*} [CommRing R] {n₁ d₁ n₂ d₂ n₃ d₃ n d : R⟦X⟧}
    (hd : IsUnit (d₁ * d₂ * d₃ * d)) (h : n₁ * n₂ * n₃ * d = n * d₁ * d₂ * d₃) :
    (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) * (n₃ * Ring.inverse d₃) =
      n * Ring.inverse d := by
  simpa only [one_nsmul] using
    nsmul_eta_frac_mul3_eq (k := 1) hd (by simpa only [one_nsmul] using h)

private lemma nsmul_eta_frac_mul4_eq {R : Type*} [CommRing R] {k : ℕ}
    {n₁ d₁ n₂ d₂ n₃ d₃ n₄ d₄ n d : R⟦X⟧} (hd : IsUnit (d₁ * d₂ * d₃ * d₄ * d))
    (h : k • (n₁ * n₂ * n₃ * n₄ * d) = k • (n * d₁ * d₂ * d₃ * d₄)) :
    k • ((n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) *
      (n₃ * Ring.inverse d₃) * (n₄ * Ring.inverse d₄)) = k • (n * Ring.inverse d) := by
  rcases IsUnit.mul_iff.mp hd with ⟨hd1234, hd'⟩
  rcases IsUnit.mul_iff.mp hd1234 with ⟨hd123, hd₄⟩
  rcases IsUnit.mul_iff.mp hd123 with ⟨hd12, hd₃⟩
  rcases IsUnit.mul_iff.mp hd12 with ⟨hd₁, hd₂⟩
  rw [show (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) *
        (n₃ * Ring.inverse d₃) * (n₄ * Ring.inverse d₄) =
      (n₁ * n₂ * n₃ * n₄) * Ring.inverse (d₁ * d₂ * d₃ * d₄) by
    rw [ringInverse_mul_of_isUnit hd123 hd₄, ringInverse_mul_of_isUnit hd12 hd₃,
      ringInverse_mul_of_isUnit hd₁ hd₂]; ring]
  exact nsmul_eta_frac_eq hd1234 hd' (by simpa only [mul_assoc] using h)

private lemma nsmul_eta_frac_mul4_eq_of_mul {R : Type*} [CommRing R] {k : ℕ}
    {n₁ d₁ n₂ d₂ n₃ d₃ n₄ d₄ n : R⟦X⟧} (hd : IsUnit (d₁ * d₂ * d₃ * d₄))
    (h : k • (n₁ * n₂ * n₃ * n₄) = k • (n * d₁ * d₂ * d₃ * d₄)) :
    k • ((n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) *
      (n₃ * Ring.inverse d₃) * (n₄ * Ring.inverse d₄)) = k • n := by
  rw [← mul_one n, ← Ring.inverse_one (M₀ := R⟦X⟧)]
  exact nsmul_eta_frac_mul4_eq (by rw [mul_one]; exact hd) (by rw [mul_one]; exact h)

private lemma eta_frac_mul4_eq {R : Type*} [CommRing R]
    {n₁ d₁ n₂ d₂ n₃ d₃ n₄ d₄ n d : R⟦X⟧} (hd : IsUnit (d₁ * d₂ * d₃ * d₄ * d))
    (h : n₁ * n₂ * n₃ * n₄ * d = n * d₁ * d₂ * d₃ * d₄) :
    (n₁ * Ring.inverse d₁) * (n₂ * Ring.inverse d₂) *
      (n₃ * Ring.inverse d₃) * (n₄ * Ring.inverse d₄) = n * Ring.inverse d := by
  simpa only [one_nsmul] using
    nsmul_eta_frac_mul4_eq (k := 1) hd (by simpa only [one_nsmul] using h)

private lemma dissect_add {R : Type*} [CommRing R] (m r : ℕ) (a b : R⟦X⟧) :
    dissect m r (a + b) = dissect m r a + dissect m r b := by
  ext n; simp [PowerSeries.coeff_dissect]

private lemma dissect_sub {R : Type*} [CommRing R] (m r : ℕ) (a b : R⟦X⟧) :
    dissect m r (a - b) = dissect m r a - dissect m r b := by
  ext n; simp [PowerSeries.coeff_dissect]

private lemma dissect_neg {R : Type*} [CommRing R] (m r : ℕ) (a : R⟦X⟧) :
    dissect m r (-a) = -dissect m r a := by
  ext n; simp [PowerSeries.coeff_dissect]

private lemma dissect_nsmul' {R : Type*} [CommRing R] (m r k : ℕ) (a : R⟦X⟧) :
    dissect m r (k • a) = k • dissect m r a := by
  ext n; simp [PowerSeries.coeff_dissect]

private lemma dissect_two_one_mul3 {R : Type*} [CommRing R] (a b c : R⟦X⟧) :
    dissect 2 1 (a * b * c) =
      dissect 2 0 a * dissect 2 0 b * dissect 2 1 c +
        dissect 2 0 a * dissect 2 1 b * dissect 2 0 c +
        dissect 2 1 a * dissect 2 0 b * dissect 2 0 c +
        X * dissect 2 1 a * dissect 2 1 b * dissect 2 1 c := by
  rw [dissect_two_one_mul, dissect_two_zero_mul, dissect_two_one_mul]; ring

private lemma dissect_two_one_expand_two {R : Type*} [CommRing R] (g : R⟦X⟧) :
    dissect 2 1 (expand 2 (NeZero.ne 2) g) = 0 :=
  PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 2) (by omega) (by omega) g

private lemma dissect_two_zero_X_mul_expand_two {R : Type*} [CommRing R] (g : R⟦X⟧) :
    dissect 2 0 (X * expand 2 (NeZero.ne 2) g) = 0 := by
  rw [dissect_two_zero_X_mul, dissect_two_one_expand_two, mul_zero]

private lemma sixteen_nsmul_zmod16 (g : (ZMod 16)⟦X⟧) : (16 : ℕ) • g = 0 := by
  ext n
  rw [map_nsmul, nsmul_eq_mul, map_zero]
  change (0 : ZMod 16) * _ = 0
  rw [zero_mul]

private lemma neg_eight_nsmul_zmod16 (g : (ZMod 16)⟦X⟧) : -((8 : ℕ) • g) = (8 : ℕ) • g := by
  rw [neg_eq_iff_add_eq_zero, ← add_nsmul]
  exact sixteen_nsmul_zmod16 g

private lemma zmod2_f2 :
    expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) = pentagonalSeries (ZMod 2) ^ 2 :=
  (PowerSeries.pentagonalSeries_pow_prime_zmod Nat.prime_two).symm

private lemma zmod2_f4 :
    expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) = pentagonalSeries (ZMod 2) ^ 4 := by
  have h := PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 2) (NeZero.ne 2) 1
  simp only [mul_one, pow_one] at h; rw [← h, zmod2_f2]; ring

private lemma zmod2_f8 :
    expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 2)) = pentagonalSeries (ZMod 2) ^ 8 := by
  have h := PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 4) (NeZero.ne 4) 1
  simp only [mul_one, pow_one] at h; rw [← h, zmod2_f4]; ring

private lemma zmod2_f6 :
    expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 2)) =
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 2 := by
  have h := PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 3) (NeZero.ne 3) 1
  simpa only [mul_one, pow_one] using h.symm

private lemma zmod2_f12 :
    expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 2)) =
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 4 := by
  have h := PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 6) (NeZero.ne 6) 1
  simp only [mul_one, pow_one] at h; rw [← h, zmod2_f6]; ring

private lemma zmod2_f24 :
    expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 2)) =
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 2)) ^ 8 := by
  have h := PowerSeries.expand_pentagonalSeries_sq_zmod2 (m := 12) (NeZero.ne 12) 1
  simp only [mul_one, pow_one] at h; rw [← h, zmod2_f12]; ring

private lemma zmod4_f1_pow4 : g₁ ^ 4 = g₂ ^ 2 := by
  simpa only [mul_one, PowerSeries.expand_one, AlgHom.id_apply] using
    PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (m := 1) (NeZero.ne 1) 1

private lemma zmod4_f2_pow4 : g₂ ^ 4 = g₄ ^ 2 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (m := 2) (NeZero.ne 2) 1

private lemma zmod4_f4_pow4 : g₄ ^ 4 = g₈ ^ 2 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (m := 4) (NeZero.ne 4) 1

private lemma zmod4_f3_pow4 : g₃ ^ 4 = g₆ ^ 2 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (m := 3) (NeZero.ne 3) 1

private lemma zmod4_f6_pow4 : g₆ ^ 4 = g₁₂ ^ 2 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (m := 6) (NeZero.ne 6) 1

private lemma zmod4_f12_pow4 : g₁₂ ^ 4 = g₂₄ ^ 2 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_four_zmod4 (m := 12) (NeZero.ne 12) 1

private lemma zmod8_f1_pow8 : h₁ ^ 8 = h₂ ^ 4 := by
  simpa only [mul_one, PowerSeries.expand_one, AlgHom.id_apply] using
    PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (m := 1) (NeZero.ne 1) 1

private lemma zmod8_f3_pow8 : h₃ ^ 8 = h₆ ^ 4 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (m := 3) (NeZero.ne 3) 1

private lemma zmod8_f6_pow8 : h₆ ^ 8 = h₁₂ ^ 4 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_eight_zmod8 (m := 6) (NeZero.ne 6) 1

private lemma zmod16_f1_pow16 : f₁ ^ 16 = f₂ ^ 8 := by
  simpa only [mul_one, PowerSeries.expand_one, AlgHom.id_apply] using
    PowerSeries.expand_pentagonalSeries_pow_sixteen_zmod16 (m := 1) (NeZero.ne 1) 1

private lemma zmod16_f2_pow16 : f₂ ^ 16 = f₄ ^ 8 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_sixteen_zmod16 (m := 2) (NeZero.ne 2) 1

private lemma zmod16_f3_pow16 : f₃ ^ 16 = f₆ ^ 8 := by
  simpa only [mul_one] using
    PowerSeries.expand_pentagonalSeries_pow_sixteen_zmod16 (m := 3) (NeZero.ne 3) 1

private lemma expand2_f2 : expand 2 (NeZero.ne 2) f₂ = f₄ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl _

private lemma expand2_f3 : expand 2 (NeZero.ne 2) f₃ = f₆ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl _

private lemma expand2_f4 : expand 2 (NeZero.ne 2) f₄ = f₈ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl _

private lemma expand2_f6 : expand 2 (NeZero.ne 2) f₆ = f₁₂ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl _

private lemma expand2_f12 : expand 2 (NeZero.ne 2) f₁₂ = f₂₄ :=
  expand_expand_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl _

private lemma expand2_frac {n d : (ZMod 16)⟦X⟧} (hd : IsUnit d) :
    expand 2 (NeZero.ne 2) (n * Ring.inverse d) =
      expand 2 (NeZero.ne 2) n * Ring.inverse (expand 2 (NeZero.ne 2) d) := by
  rw [map_mul, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2) hd]

private lemma dissect_two_zero_f3_sq :
    dissect 2 0 (f₃ ^ 2) = f₃ * f₁₂ ^ 5 * Ring.inverse (f₆ ^ 2 * f₂₄ ^ 2) := by
  rw [← map_pow, dissect_two_zero_expand_three, PowerSeries.dissect_two_zero_pentagonalSeries_sq]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_expand_pentagonalSeries, IsUnit.mul_iff, isUnit_pow_iff, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl]

private lemma dissect_two_one_f3_sq :
    dissect 2 1 (f₃ ^ 2) = -((2 : ℕ) • (X * f₃ * f₂₄ ^ 2 * Ring.inverse f₁₂)) := by
  rw [← map_pow, dissect_two_one_expand_three, PowerSeries.dissect_two_one_pentagonalSeries_sq]
  simp only [map_neg, map_nsmul, map_mul, map_pow, mul_neg, mul_smul_comm,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_expand_pentagonalSeries,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl, mul_assoc]

private lemma dissect_two_zero_inv_f3_pow4 :
    dissect 2 0 (Ring.inverse (f₃ ^ 4)) = f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4) := by
  rw [← map_pow, ← PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3)
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16) |>.pow 4),
    dissect_two_zero_expand_three, PowerSeries.dissect_two_zero_inv_pentagonalSeries_pow_four]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl]

private lemma dissect_two_one_inv_f3_pow4 :
    dissect 2 1 (Ring.inverse (f₃ ^ 4)) =
      (4 : ℕ) • (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10)) := by
  rw [← map_pow, ← PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3)
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16) |>.pow 4),
    dissect_two_one_expand_three, PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_four]
  simp only [map_nsmul, map_mul, map_pow, mul_smul_comm,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_pentagonalSeries, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl, mul_assoc]

private lemma dissect_two_zero_inv_f1_pow8_zmod16 :
    dissect 2 0 (Ring.inverse (f₁ ^ 8)) = f₂ ^ 28 * Ring.inverse (f₁ ^ 28 * f₄ ^ 8) := by
  rw [PowerSeries.dissect_two_zero_inv_pentagonalSeries_pow_eight, sixteen_nsmul_zmod16, add_zero]

private lemma dissect_two_zero_inv_f3_pow8_zmod16 :
    dissect 2 0 (Ring.inverse (f₃ ^ 8)) = f₆ ^ 28 * Ring.inverse (f₃ ^ 28 * f₁₂ ^ 8) := by
  rw [← map_pow, ← PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3)
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16) |>.pow 8),
    dissect_two_zero_expand_three, dissect_two_zero_inv_f1_pow8_zmod16]
  simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl]

private lemma dissect_two_one_inv_f3_pow8_zmod16 :
    dissect 2 1 (Ring.inverse (f₃ ^ 8)) =
      (8 : ℕ) • (X * f₆ ^ 16 * Ring.inverse (f₃ ^ 24)) := by
  rw [← map_pow, ← PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3)
      (PowerSeries.isUnit_pentagonalSeries (ZMod 16) |>.pow 8),
    dissect_two_one_expand_three, PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_eight]
  simp only [map_nsmul, map_mul, map_pow, mul_smul_comm,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_pentagonalSeries, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl, mul_assoc]

/-! ### 2. The Congruence $S(32n + 31) \equiv 0 \pmod{16}$ -/

/-- Repaired $16$-dissection of the Schur-type overpartition generating function at residue
$15 \pmod{16}$ modulo $16$:
$$\sum_{n=0}^{\infty} S(16n + 15)\, q^n \equiv 2 \frac{f_4^2 f_6^3}{f_2^2} - 4 f_2^2 f_6^3
\pmod{16}.$$ -/
theorem dissect_sixteen_fifteen_schurSeries_zmod16 :
    dissect 16 15 (schurSeries (ZMod 16)) =
      (2 : ℕ) • (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2)) -
        (4 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 3) := by
  have h87 : dissect 8 7 (schurSeries (ZMod 16)) =
      (4 : ℕ) • (expand 2 (NeZero.ne 2) (f₂ ^ 4 * f₆ ^ 5 * Ring.inverse (f₁ ^ 3 * f₃ * f₁₂ ^ 2)) *
          (f₁ * f₃)) +
        (2 : ℕ) • (X * (expand 2 (NeZero.ne 2)
          (f₁ ^ 7 * f₃ * f₁₂ ^ 2 * Ring.inverse (f₂ ^ 4 * f₆)) * (f₁ * f₃))) := by
    rw [dissect_eight_seven_schurSeries,
      expand2_frac (by simp [PowerSeries.isUnit_pentagonalSeries,
        PowerSeries.isUnit_expand_pentagonalSeries]),
      expand2_frac (by simp [PowerSeries.isUnit_expand_pentagonalSeries])]
    simp only [map_mul, map_pow, expand2_f2, expand2_f3, expand2_f6, expand2_f12]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [mul_right_comm _ (Ring.inverse _)]
      refine nsmul_eta_frac_eq
        (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
        (by simp [PowerSeries.isUnit_expand_pentagonalSeries])
        (PowerSeries.four_nsmul_eq_of_map_zmod4_zmod16 ?_)
      simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
      calc
        _ = (g₄ ^ 4 * g₁₂ ^ 5 * g₂ * g₂₄ ^ 2) * g₂ ^ 2 * (g₆ ^ 2) ^ 2 := by ring
        _ = (g₄ ^ 4 * g₁₂ ^ 5 * g₂ * g₂₄ ^ 2) * g₁ ^ 4 * (g₃ ^ 4) ^ 2 := by
          rw [← zmod4_f1_pow4, ← zmod4_f3_pow4]
        _ = _ := by ring
    · rw [show X * (f₂ ^ 7 * f₆ * f₂₄ ^ 2 * Ring.inverse (f₄ ^ 4 * f₁₂) * (f₁ * f₃)) =
          (X * f₂ ^ 7 * f₆ * f₂₄ ^ 2 * (f₁ * f₃)) * Ring.inverse (f₄ ^ 4 * f₁₂) by ring]
      refine nsmul_eta_frac_eq
        (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
        (by simp [PowerSeries.isUnit_expand_pentagonalSeries])
        (PowerSeries.two_nsmul_eq_of_map_zmod8_zmod16 ?_)
      simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand,
        PowerSeries.map_pentagonalSeries]
      calc
        _ = (X * h₂ ^ 7 * h₆ * h₂₄ ^ 2 * h₄ ^ 4 * h₁₂) * h₂ ^ 4 * h₆ ^ 4 := by ring
        _ = (X * h₂ ^ 7 * h₆ * h₂₄ ^ 2 * h₄ ^ 4 * h₁₂) * h₁ ^ 8 * h₃ ^ 8 := by
          rw [← zmod8_f1_pow8, ← zmod8_f3_pow8]
        _ = _ := by ring
  rw [show dissect 16 15 (schurSeries (ZMod 16)) = dissect 2 1 (dissect 8 7 (schurSeries (ZMod 16)))
      by rw [dissect_dissect],
    h87, dissect_add, dissect_nsmul', dissect_nsmul',
    dissect_two_expand_two_mul (by omega), dissect_two_one_X_mul,
    dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_one_pentagonalSeries_mul_expand_three,
    PowerSeries.dissect_two_zero_pentagonalSeries_mul_expand_three,
    mul_neg, smul_neg, add_comm, sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ (congrArg (- ·) ?_)
  · refine nsmul_eta_frac_mul_eq
      (by simp [PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.two_nsmul_eq_of_map_zmod8_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
    calc
      _ = (h₃ * h₁₂ ^ 2 * h₄ ^ 2 * h₆ ^ 4 * h₂ ^ 2) * h₁ ^ 8 := by ring
      _ = (h₃ * h₁₂ ^ 2 * h₄ ^ 2 * h₆ ^ 4 * h₂ ^ 2) * h₂ ^ 4 := by rw [zmod8_f1_pow8]
      _ = _ := by ring
  · refine nsmul_eta_frac_mul_eq_of_mul
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.four_nsmul_eq_of_map_zmod4_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
    calc
      _ = (g₃ * g₆ ^ 5 * g₁₂ ^ 2 * g₂ ^ 2) * g₂ ^ 2 * g₂ ^ 4 := by ring
      _ = (g₃ * g₆ ^ 5 * g₁₂ ^ 2 * g₂ ^ 2) * g₁ ^ 4 * g₄ ^ 2 := by
        rw [← zmod4_f1_pow4, zmod4_f2_pow4]
      _ = _ := by ring

/-- For every $n \ge 0$, $S(32n + 31) \equiv 0 \pmod{16}$. -/
theorem schurCount_32n_add_31_mod16 (n : ℕ) :
    schurCount (32 * n + 31) ≡ 0 [MOD 16] := by
  have hexp : dissect 16 15 (schurSeries (ZMod 16)) =
      expand 2 (NeZero.ne 2)
        ((2 : ℕ) • (f₂ ^ 2 * f₃ ^ 3 * Ring.inverse (f₁ ^ 2)) - (4 : ℕ) • (f₁ ^ 2 * f₃ ^ 3)) := by
    rw [dissect_sixteen_fifteen_schurSeries_zmod16]
    simp only [map_sub, map_nsmul, map_mul, map_pow,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
      PowerSeries.isUnit_pentagonalSeries, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
  simpa using schurCount_modEq_zero_of_dissect_eq_expand_two hexp n

/-! ### 3. The $16$-Dissection at $11 \pmod{16}$ and $S(128n + 123) \equiv 0 \pmod{16}$ -/

/-- $16$-dissection of the Schur-type overpartition generating function at residue $11 \pmod{16}$
modulo $16$:
$$\sum_{n=0}^{\infty} S(16n + 11)\, q^n \equiv 8 q f_2^2 f_6^6 + 4 q f_2^2 f_3^2 f_6^5 -
\frac{f_1^2 f_6^{17}}{f_2^2 f_3^4 f_{12}^6} + 8 f_2^8 \pmod{16}.$$ -/
theorem dissect_sixteen_eleven_schurSeries_zmod16 :
    dissect 16 11 (schurSeries (ZMod 16)) =
      (8 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 6) +
        (4 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 5) -
        pentagonalSeries (ZMod 16) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 17 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 4 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16)) ^ 6) +
        (8 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 8) := by
  have h83 : dissect 8 3 (schurSeries (ZMod 16)) =
      expand 2 (NeZero.ne 2) (f₁ ^ 11 * f₃ ^ 3 * f₆ ^ 5 * Ring.inverse (f₂ ^ 4 * f₁₂ ^ 2)) *
          (Ring.inverse (f₁ ^ 8) * (f₁ * Ring.inverse (f₃ ^ 3)) * Ring.inverse (f₃ ^ 4)) +
        (8 : ℕ) • (X ^ 2 * (expand 2 (NeZero.ne 2)
          (f₂ ^ 4 * f₃ ^ 2 * f₆ ^ 3 * Ring.inverse (f₁ ^ 2)) * Ring.inverse (f₁ * f₃))) := by
    rw [dissect_eight_three_schurSeries,
      expand2_frac (by simp [PowerSeries.isUnit_expand_pentagonalSeries]),
      expand2_frac (by simp [PowerSeries.isUnit_pentagonalSeries])]
    simp only [map_mul, map_pow, expand2_f2, expand2_f3, expand2_f6, expand2_f12]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [show f₂ ^ 11 * f₆ ^ 3 * f₁₂ ^ 5 * Ring.inverse (f₄ ^ 4 * f₂₄ ^ 2) *
          (Ring.inverse (f₁ ^ 8) * (f₁ * Ring.inverse (f₃ ^ 3)) * Ring.inverse (f₃ ^ 4)) =
          (f₂ ^ 11 * f₆ ^ 3 * f₁₂ ^ 5 * Ring.inverse (f₄ ^ 4 * f₂₄ ^ 2)) *
          (1 * Ring.inverse (f₁ ^ 8)) * (f₁ * Ring.inverse (f₃ ^ 3)) *
          (1 * Ring.inverse (f₃ ^ 4)) by ring]
      exact (eta_frac_mul4_eq
        (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
        (by ring)).symm
    · rw [show X ^ 2 * (f₄ ^ 4 * f₆ ^ 2 * f₁₂ ^ 3 * Ring.inverse (f₂ ^ 2) *
          Ring.inverse (f₁ * f₃)) =
          (X ^ 2 * f₄ ^ 4 * f₆ ^ 2 * f₁₂ ^ 3 * Ring.inverse (f₂ ^ 2)) *
          (1 * Ring.inverse (f₁ * f₃)) by ring]
      refine (nsmul_eta_frac_mul_eq
        (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
        (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)).symm
      simp only [map_mul, map_pow, map_one, PowerSeries.map_X, PowerSeries.map_expand,
        PowerSeries.map_pentagonalSeries, zmod2_f2, zmod2_f4, zmod2_f6, zmod2_f12, zmod2_f24]
      ring
  rw [show dissect 16 11 (schurSeries (ZMod 16)) =
        dissect 2 1 (dissect 8 3 (schurSeries (ZMod 16))) by rw [dissect_dissect],
    h83, dissect_add, dissect_nsmul', dissect_two_expand_two_mul (by omega),
    dissect_two_one_X_sq_mul, dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_one_inv_pentagonalSeries_mul_expand_three,
    dissect_two_one_mul3, dissect_two_zero_inv_f1_pow8_zmod16,
    PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_eight,
    PowerSeries.dissect_two_zero_pentagonalSeries_mul_inv_expand_three_cube,
    PowerSeries.dissect_two_one_pentagonalSeries_mul_inv_expand_three_cube,
    dissect_two_zero_inv_f3_pow4, dissect_two_one_inv_f3_pow4]
  have hzero : X * (8 : ℕ) • (f₂ ^ 16 * Ring.inverse (f₁ ^ 24)) *
      -(f₁ ^ 3 * f₆ ^ 6 * Ring.inverse (f₂ ^ 2 * f₃ ^ 9)) *
      (4 : ℕ) • (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10)) = 0 := by
    calc
      _ = (16 : ℕ) • ((2 : ℕ) • (-(X ^ 2 * (f₂ ^ 16 * Ring.inverse (f₁ ^ 24)) *
            (f₁ ^ 3 * f₆ ^ 6 * Ring.inverse (f₂ ^ 2 * f₃ ^ 9)) *
            (f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10))))) := by
        simp only [nsmul_eq_mul]; ring
      _ = 0 := sixteen_nsmul_zmod16 _
  rw [hzero, add_zero]
  set P := f₁ ^ 11 * f₃ ^ 3 * f₆ ^ 5 * Ring.inverse (f₂ ^ 4 * f₁₂ ^ 2)
  have ht0 :
      (8 : ℕ) • (X * ((f₂ ^ 4 * f₃ ^ 2 * f₆ ^ 3 * Ring.inverse (f₁ ^ 2)) *
          (f₂ ^ 5 * f₁₂ ^ 2 * Ring.inverse (f₁ ^ 4 * f₃ ^ 2 * f₄ ^ 2 * f₆)))) =
        (8 : ℕ) • (X * f₂ ^ 2 * f₆ ^ 6) := by
    rw [show X * ((f₂ ^ 4 * f₃ ^ 2 * f₆ ^ 3 * Ring.inverse (f₁ ^ 2)) *
        (f₂ ^ 5 * f₁₂ ^ 2 * Ring.inverse (f₁ ^ 4 * f₃ ^ 2 * f₄ ^ 2 * f₆))) =
        (X * f₂ ^ 4 * f₃ ^ 2 * f₆ ^ 3 * Ring.inverse (f₁ ^ 2)) *
        (f₂ ^ 5 * f₁₂ ^ 2 * Ring.inverse (f₁ ^ 4 * f₃ ^ 2 * f₄ ^ 2 * f₆)) by ring]
    refine nsmul_eta_frac_mul_eq_of_mul
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries, zmod2_f2, zmod2_f4, zmod2_f6, zmod2_f12]
    ring
  have ht1 :
      (4 : ℕ) • (P * (f₂ ^ 28 * Ring.inverse (f₁ ^ 28 * f₄ ^ 8)) *
          (f₁ * f₂ ^ 2 * f₆ ^ 2 * Ring.inverse (f₃ ^ 7)) *
          (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10))) =
        (4 : ℕ) • (X * f₂ ^ 2 * f₃ ^ 2 * f₆ ^ 5) := by
    refine nsmul_eta_frac_mul4_eq_of_mul
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.four_nsmul_eq_of_map_zmod4_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries]
    calc
      _ = (X * g₁ ^ 12 * g₂ ^ 6 * g₃ ^ 3 * g₆ ^ 5 * g₁₂ ^ 2) *
            (g₂ ^ 2) ^ 4 * (g₂ ^ 4) ^ 4 * (g₆ ^ 4 * g₁₂ ^ 2) := by ring
      _ = (X * g₁ ^ 12 * g₂ ^ 6 * g₃ ^ 3 * g₆ ^ 5 * g₁₂ ^ 2) *
            (g₁ ^ 4) ^ 4 * (g₄ ^ 2) ^ 4 * (g₆ ^ 2) ^ 4 := by
        rw [← zmod4_f1_pow4, zmod4_f2_pow4, ← zmod4_f6_pow4]; ring
      _ = (X * g₁ ^ 12 * g₂ ^ 6 * g₃ ^ 3 * g₆ ^ 5 * g₁₂ ^ 2) *
            (g₁ ^ 4) ^ 4 * (g₄ ^ 2) ^ 4 * (g₃ ^ 4) ^ 4 := by rw [← zmod4_f3_pow4]
      _ = _ := by ring
  have ht2 :
      P * (f₂ ^ 28 * Ring.inverse (f₁ ^ 28 * f₄ ^ 8)) *
          (f₁ ^ 3 * f₆ ^ 6 * Ring.inverse (f₂ ^ 2 * f₃ ^ 9)) *
          (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4)) =
        f₁ ^ 2 * f₆ ^ 17 * Ring.inverse (f₂ ^ 2 * f₃ ^ 4 * f₁₂ ^ 6) := by
    refine eta_frac_mul4_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries]) ?_
    calc
      _ = (f₁ ^ 14 * f₂ ^ 6 * f₃ ^ 7 * f₆ ^ 17 * f₁₂ ^ 6) * f₂ ^ 8 * f₂ ^ 16 * f₆ ^ 8 := by ring
      _ = (f₁ ^ 14 * f₂ ^ 6 * f₃ ^ 7 * f₆ ^ 17 * f₁₂ ^ 6) * f₁ ^ 16 * f₄ ^ 8 * f₃ ^ 16 := by
        rw [← zmod16_f1_pow16, zmod16_f2_pow16, ← zmod16_f3_pow16]
      _ = _ := by ring
  have ht3 :
      (8 : ℕ) • (P * (f₂ ^ 16 * Ring.inverse (f₁ ^ 24)) *
          (f₁ * f₂ ^ 2 * f₆ ^ 2 * Ring.inverse (f₃ ^ 7)) *
          (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4))) =
        (8 : ℕ) • (f₂ ^ 8) := by
    refine nsmul_eta_frac_mul4_eq_of_mul
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries,
      zmod2_f2, zmod2_f6, zmod2_f12]
    ring
  rw [ht0]
  have hcomb :
      P * (f₂ ^ 28 * Ring.inverse (f₁ ^ 28 * f₄ ^ 8) *
            (f₁ * f₂ ^ 2 * f₆ ^ 2 * Ring.inverse (f₃ ^ 7)) *
            (4 : ℕ) • (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10)) +
          f₂ ^ 28 * Ring.inverse (f₁ ^ 28 * f₄ ^ 8) *
            -(f₁ ^ 3 * f₆ ^ 6 * Ring.inverse (f₂ ^ 2 * f₃ ^ 9)) *
            (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4)) +
          (8 : ℕ) • (f₂ ^ 16 * Ring.inverse (f₁ ^ 24)) *
            (f₁ * f₂ ^ 2 * f₆ ^ 2 * Ring.inverse (f₃ ^ 7)) *
            (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4))) =
        (4 : ℕ) • (P * (f₂ ^ 28 * Ring.inverse (f₁ ^ 28 * f₄ ^ 8)) *
            (f₁ * f₂ ^ 2 * f₆ ^ 2 * Ring.inverse (f₃ ^ 7)) *
            (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10))) -
          P * (f₂ ^ 28 * Ring.inverse (f₁ ^ 28 * f₄ ^ 8)) *
            (f₁ ^ 3 * f₆ ^ 6 * Ring.inverse (f₂ ^ 2 * f₃ ^ 9)) *
            (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4)) +
          (8 : ℕ) • (P * (f₂ ^ 16 * Ring.inverse (f₁ ^ 24)) *
            (f₁ * f₂ ^ 2 * f₆ ^ 2 * Ring.inverse (f₃ ^ 7)) *
            (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4))) := by
    simp only [nsmul_eq_mul]; ring
  rw [hcomb, ht1, ht2, ht3]
  ring

private lemma dissect_sixteen_eleven_factored :
    dissect 16 11 (schurSeries (ZMod 16)) =
      (8 : ℕ) • (X * expand 2 (NeZero.ne 2) (f₁ ^ 2 * f₃ ^ 6)) +
        (4 : ℕ) • (X * (expand 2 (NeZero.ne 2) (f₁ ^ 2 * f₃ ^ 5) * f₃ ^ 2)) -
        expand 2 (NeZero.ne 2) (f₃ ^ 17 * Ring.inverse (f₁ ^ 2 * f₆ ^ 6)) *
          (f₁ ^ 2 * Ring.inverse (f₃ ^ 4)) +
        (8 : ℕ) • expand 2 (NeZero.ne 2) (f₁ ^ 8) := by
  rw [dissect_sixteen_eleven_schurSeries_zmod16,
    expand2_frac (by simp [PowerSeries.isUnit_pentagonalSeries,
      PowerSeries.isUnit_expand_pentagonalSeries])]
  simp only [map_mul, map_pow, expand2_f3, expand2_f6]
  have hmid :
      f₆ ^ 17 * Ring.inverse (f₂ ^ 2 * f₁₂ ^ 6) * (f₁ ^ 2 * Ring.inverse (f₃ ^ 4)) =
        f₁ ^ 2 * f₆ ^ 17 * Ring.inverse (f₂ ^ 2 * f₃ ^ 4 * f₁₂ ^ 6) :=
    eta_frac_mul_eq (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  rw [hmid]; ring

private lemma dissect_thirtytwo_twentyseven_zmod16 :
    dissect 32 27 (schurSeries (ZMod 16)) =
      (8 : ℕ) • (f₂ * f₆ ^ 3) +
        (4 : ℕ) • (f₁ ^ 2 * f₃ ^ 2 * f₁₂) -
        (4 : ℕ) • (X * f₃ ^ 3 * f₄ * f₆ ^ 6 * Ring.inverse (f₁ * f₂ ^ 2)) +
        (2 : ℕ) • (f₃ ^ 3 * f₆ ^ 8 * f₈ ^ 2 * Ring.inverse (f₁ * f₄ * f₁₂ ^ 4)) := by
  rw [show dissect 32 27 (schurSeries (ZMod 16)) =
        dissect 2 1 (dissect 16 11 (schurSeries (ZMod 16))) by rw [dissect_dissect],
    dissect_sixteen_eleven_factored, dissect_add, dissect_sub, dissect_add,
    dissect_nsmul', dissect_nsmul', dissect_nsmul',
    dissect_two_one_expand_two, smul_zero, add_zero,
    dissect_two_one_X_mul, PowerSeries.dissect_expand_zero,
    dissect_two_one_X_mul, dissect_two_expand_two_mul (by omega), dissect_two_zero_f3_sq,
    dissect_two_expand_two_mul (by omega), dissect_two_one_mul,
    PowerSeries.dissect_two_zero_pentagonalSeries_sq,
    PowerSeries.dissect_two_one_pentagonalSeries_sq,
    dissect_two_zero_inv_f3_pow4, dissect_two_one_inv_f3_pow4]
  have ht1 : (8 : ℕ) • (f₁ ^ 2 * f₃ ^ 6) = (8 : ℕ) • (f₂ * f₆ ^ 3) := by
    refine PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_
    simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries,
      zmod2_f2, zmod2_f6]; ring
  have ht2 :
      (4 : ℕ) • (f₁ ^ 2 * f₃ ^ 5 * (f₃ * f₁₂ ^ 5 * Ring.inverse (f₆ ^ 2 * f₂₄ ^ 2))) =
        (4 : ℕ) • (f₁ ^ 2 * f₃ ^ 2 * f₁₂) := by
    rw [show f₁ ^ 2 * f₃ ^ 5 * (f₃ * f₁₂ ^ 5 * Ring.inverse (f₆ ^ 2 * f₂₄ ^ 2)) =
        (f₁ ^ 2 * f₃ ^ 6 * f₁₂ ^ 5) * Ring.inverse (f₆ ^ 2 * f₂₄ ^ 2) by ring]
    refine nsmul_eta_frac_eq_of_mul
      (by simp [PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.four_nsmul_eq_of_map_zmod4_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
    calc
      _ = (g₁ ^ 2 * g₃ ^ 2 * g₁₂) * g₃ ^ 4 * g₁₂ ^ 4 := by ring
      _ = (g₁ ^ 2 * g₃ ^ 2 * g₁₂) * g₆ ^ 2 * g₂₄ ^ 2 := by rw [zmod4_f3_pow4, zmod4_f12_pow4]
      _ = _ := by ring
  have ht3 :
      (4 : ℕ) • ((f₃ ^ 17 * Ring.inverse (f₁ ^ 2 * f₆ ^ 6)) *
          (f₁ * f₄ ^ 5 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2)) *
          (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10))) =
        (4 : ℕ) • (X * f₃ ^ 3 * f₄ * f₆ ^ 6 * Ring.inverse (f₁ * f₂ ^ 2)) := by
    refine nsmul_eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.four_nsmul_eq_of_map_zmod4_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries]
    calc
      _ = (X * g₁ ^ 2 * g₂ ^ 2 * g₃ ^ 13 * g₄ * g₆ ^ 2) * g₃ ^ 4 * g₄ ^ 4 * (g₁₂ ^ 2) ^ 2 := by
        ring
      _ = (X * g₁ ^ 2 * g₂ ^ 2 * g₃ ^ 13 * g₄ * g₆ ^ 2) * g₆ ^ 2 * g₈ ^ 2 * (g₆ ^ 4) ^ 2 := by
        rw [zmod4_f3_pow4, zmod4_f4_pow4, ← zmod4_f6_pow4]
      _ = _ := by ring
  have ht4 :
      (f₃ ^ 17 * Ring.inverse (f₁ ^ 2 * f₆ ^ 6)) *
          (f₁ * f₈ ^ 2 * Ring.inverse f₄) *
          (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4)) =
        f₃ ^ 3 * f₆ ^ 8 * f₈ ^ 2 * Ring.inverse (f₁ * f₄ * f₁₂ ^ 4) :=
    eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)
  have hsub :
      f₃ ^ 17 * Ring.inverse (f₁ ^ 2 * f₆ ^ 6) *
          (f₁ * f₄ ^ 5 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2) *
              (4 : ℕ) • (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10)) +
            -((2 : ℕ) • (f₁ * f₈ ^ 2 * Ring.inverse f₄)) *
              (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4))) =
        (4 : ℕ) • ((f₃ ^ 17 * Ring.inverse (f₁ ^ 2 * f₆ ^ 6)) *
            (f₁ * f₄ ^ 5 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2)) *
            (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10))) -
          (2 : ℕ) • ((f₃ ^ 17 * Ring.inverse (f₁ ^ 2 * f₆ ^ 6)) *
            (f₁ * f₈ ^ 2 * Ring.inverse f₄) *
            (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4))) := by
    simp only [nsmul_eq_mul]; ring
  rw [ht1, ht2, hsub, ht3, ht4]
  ring

private lemma dissect_sixtyfour_fiftynine_zmod16 :
    dissect 64 59 (schurSeries (ZMod 16)) =
      (8 : ℕ) • (X * f₁ * f₃ * f₆ ^ 7) +
        (8 : ℕ) • (f₁ * f₃ * f₂ ^ 6 * f₆) -
        (4 : ℕ) • (f₂ ^ 2 * f₆ ^ 3) +
        (2 : ℕ) • (f₄ ^ 2 * f₆ ^ 3 * Ring.inverse (f₂ ^ 2)) := by
  have h32 : dissect 32 27 (schurSeries (ZMod 16)) =
      (8 : ℕ) • expand 2 (NeZero.ne 2) (f₁ * f₃ ^ 3) +
        (4 : ℕ) • (expand 2 (NeZero.ne 2) f₆ * (f₁ ^ 2 * f₃ ^ 2)) -
        (4 : ℕ) • (X * (expand 2 (NeZero.ne 2) (f₂ * f₃ ^ 6 * Ring.inverse (f₁ ^ 2)) *
          (f₃ ^ 3 * Ring.inverse f₁))) +
        (2 : ℕ) • (expand 2 (NeZero.ne 2) (f₃ ^ 8 * f₄ ^ 2 * Ring.inverse (f₂ * f₆ ^ 4)) *
          (f₃ ^ 3 * Ring.inverse f₁)) := by
    rw [dissect_thirtytwo_twentyseven_zmod16,
      expand2_frac (by simp [PowerSeries.isUnit_pentagonalSeries]),
      expand2_frac (by simp [PowerSeries.isUnit_expand_pentagonalSeries])]
    simp only [map_mul, map_pow, expand2_f2, expand2_f3, expand2_f4, expand2_f6]
    have ha :
        (X * f₄ * f₆ ^ 6 * Ring.inverse (f₂ ^ 2)) * (f₃ ^ 3 * Ring.inverse f₁) =
          X * f₃ ^ 3 * f₄ * f₆ ^ 6 * Ring.inverse (f₁ * f₂ ^ 2) :=
      eta_frac_mul_eq
        (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
        (by ring)
    have hb :
        (f₆ ^ 8 * f₈ ^ 2 * Ring.inverse (f₄ * f₁₂ ^ 4)) * (f₃ ^ 3 * Ring.inverse f₁) =
          f₃ ^ 3 * f₆ ^ 8 * f₈ ^ 2 * Ring.inverse (f₁ * f₄ * f₁₂ ^ 4) :=
      eta_frac_mul_eq
        (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
        (by ring)
    rw [← hb, ← ha]
    simp only [nsmul_eq_mul]; ring
  rw [show dissect 64 59 (schurSeries (ZMod 16)) =
        dissect 2 1 (dissect 32 27 (schurSeries (ZMod 16))) by rw [dissect_dissect],
    h32, dissect_add, dissect_sub, dissect_add, dissect_nsmul', dissect_nsmul', dissect_nsmul',
    dissect_nsmul', dissect_two_one_expand_two, smul_zero, zero_add,
    dissect_two_expand_two_mul (by omega), dissect_two_one_mul,
    PowerSeries.dissect_two_zero_pentagonalSeries_sq,
    PowerSeries.dissect_two_one_pentagonalSeries_sq,
    dissect_two_zero_f3_sq, dissect_two_one_f3_sq,
    dissect_two_one_X_mul, dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_zero_expand_three_cube_mul_inv_pentagonalSeries,
    dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_one_expand_three_cube_mul_inv_pentagonalSeries]
  have ht1 :
      (8 : ℕ) • ((f₆ * Ring.inverse 1) * (f₁ * f₄ ^ 5 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2)) *
          (X * f₃ * f₂₄ ^ 2 * Ring.inverse f₁₂)) =
        (8 : ℕ) • (X * f₁ * f₃ * f₆ ^ 7) := by
    refine nsmul_eta_frac_mul3_eq_of_mul
      (by simp [PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)
    simp only [map_mul, map_pow, map_one, PowerSeries.map_X, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries, zmod2_f2, zmod2_f4, zmod2_f6, zmod2_f8, zmod2_f12,
      zmod2_f24]
    ring
  have ht2 :
      (8 : ℕ) • ((f₆ * Ring.inverse 1) * (f₁ * f₈ ^ 2 * Ring.inverse f₄) *
          (f₃ * f₁₂ ^ 5 * Ring.inverse (f₆ ^ 2 * f₂₄ ^ 2))) =
        (8 : ℕ) • (f₁ * f₃ * f₂ ^ 6 * f₆) := by
    refine nsmul_eta_frac_mul3_eq_of_mul
      (by simp [PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)
    simp only [map_mul, map_pow, map_one, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries, zmod2_f2, zmod2_f4, zmod2_f6, zmod2_f8, zmod2_f12,
      zmod2_f24]
    ring
  have ht3 :
      (4 : ℕ) • ((f₂ * f₃ ^ 6 * Ring.inverse (f₁ ^ 2)) *
          (f₂ ^ 3 * f₃ ^ 2 * Ring.inverse (f₁ ^ 2 * f₆))) =
        (4 : ℕ) • (f₂ ^ 2 * f₆ ^ 3) := by
    refine nsmul_eta_frac_mul_eq_of_mul
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.four_nsmul_eq_of_map_zmod4_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
    calc
      _ = g₂ ^ 2 * g₂ ^ 2 * (g₃ ^ 4) ^ 2 := by ring
      _ = g₂ ^ 2 * g₁ ^ 4 * (g₆ ^ 2) ^ 2 := by rw [← zmod4_f1_pow4, zmod4_f3_pow4]
      _ = _ := by ring
  have ht4 :
      (2 : ℕ) • ((f₃ ^ 8 * f₄ ^ 2 * Ring.inverse (f₂ * f₆ ^ 4)) * (f₆ ^ 3 * Ring.inverse f₂)) =
        (2 : ℕ) • (f₄ ^ 2 * f₆ ^ 3 * Ring.inverse (f₂ ^ 2)) := by
    refine nsmul_eta_frac_mul_eq
      (by simp [PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.two_nsmul_eq_of_map_zmod8_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
    calc
      _ = (h₄ ^ 2 * h₆ ^ 3 * h₂ ^ 2) * h₃ ^ 8 := by ring
      _ = (h₄ ^ 2 * h₆ ^ 3 * h₂ ^ 2) * h₆ ^ 4 := by rw [zmod8_f3_pow8]
      _ = _ := by ring
  have hfirst :
      (4 : ℕ) • (f₆ * (f₁ * f₄ ^ 5 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2) *
            -((2 : ℕ) • (X * f₃ * f₂₄ ^ 2 * Ring.inverse f₁₂)) +
          -((2 : ℕ) • (f₁ * f₈ ^ 2 * Ring.inverse f₄)) *
            (f₃ * f₁₂ ^ 5 * Ring.inverse (f₆ ^ 2 * f₂₄ ^ 2)))) =
        -((8 : ℕ) • ((f₆ * Ring.inverse 1) * (f₁ * f₄ ^ 5 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2)) *
            (X * f₃ * f₂₄ ^ 2 * Ring.inverse f₁₂))) +
          -((8 : ℕ) • ((f₆ * Ring.inverse 1) * (f₁ * f₈ ^ 2 * Ring.inverse f₄) *
            (f₃ * f₁₂ ^ 5 * Ring.inverse (f₆ ^ 2 * f₂₄ ^ 2)))) := by
    simp only [Ring.inverse_one, mul_one, nsmul_eq_mul]; ring
  rw [hfirst, neg_eight_nsmul_zmod16, neg_eight_nsmul_zmod16, ht1, ht2, ht3, ht4]

/-- For every $n \ge 0$, $S(128n + 123) \equiv 0 \pmod{16}$. -/
theorem schurCount_128n_add_123_mod16 (n : ℕ) :
    schurCount (128 * n + 123) ≡ 0 [MOD 16] := by
  have h128 : dissect 128 123 (schurSeries (ZMod 16)) = 0 := by
    have h64 : dissect 64 59 (schurSeries (ZMod 16)) =
        (8 : ℕ) • (X * (expand 2 (NeZero.ne 2) (f₃ ^ 7) * (f₁ * f₃))) +
          (8 : ℕ) • (expand 2 (NeZero.ne 2) (f₁ ^ 6 * f₃) * (f₁ * f₃)) -
          (4 : ℕ) • expand 2 (NeZero.ne 2) (f₁ ^ 2 * f₃ ^ 3) +
          (2 : ℕ) • expand 2 (NeZero.ne 2) (f₂ ^ 2 * f₃ ^ 3 * Ring.inverse (f₁ ^ 2)) := by
      rw [dissect_sixtyfour_fiftynine_zmod16]
      simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
        PowerSeries.isUnit_pentagonalSeries, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true,
        expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
        expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
      simp only [nsmul_eq_mul]; ring
    rw [show dissect 128 123 (schurSeries (ZMod 16)) =
          dissect 2 1 (dissect 64 59 (schurSeries (ZMod 16))) by rw [dissect_dissect],
      h64, dissect_add, dissect_sub, dissect_add, dissect_nsmul', dissect_nsmul', dissect_nsmul',
      dissect_nsmul', dissect_two_one_expand_two, dissect_two_one_expand_two, smul_zero, smul_zero,
      sub_zero, add_zero, dissect_two_one_X_mul, dissect_two_expand_two_mul (by omega),
      dissect_two_expand_two_mul (by omega),
      PowerSeries.dissect_two_zero_pentagonalSeries_mul_expand_three,
      PowerSeries.dissect_two_one_pentagonalSeries_mul_expand_three,
      mul_neg, smul_neg, neg_eight_nsmul_zmod16]
    have ha :
        (8 : ℕ) • (f₃ ^ 7 * (f₁ * f₄ ^ 2 * f₆ ^ 4 * Ring.inverse (f₂ ^ 2 * f₃ * f₁₂ ^ 2))) =
          (8 : ℕ) • (f₁ ^ 5 * f₃ ^ 6) := by
      rw [show f₃ ^ 7 * (f₁ * f₄ ^ 2 * f₆ ^ 4 * Ring.inverse (f₂ ^ 2 * f₃ * f₁₂ ^ 2)) =
          (f₃ ^ 7 * f₁ * f₄ ^ 2 * f₆ ^ 4) * Ring.inverse (f₂ ^ 2 * f₃ * f₁₂ ^ 2) by ring]
      refine nsmul_eta_frac_eq_of_mul
        (by simp [PowerSeries.isUnit_expand_pentagonalSeries])
        (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)
      simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries,
        zmod2_f2, zmod2_f4, zmod2_f6, zmod2_f12]
      ring
    have hb :
        (8 : ℕ) • (f₁ ^ 6 * f₃ * (f₂ ^ 4 * f₃ * f₁₂ ^ 2 * Ring.inverse (f₁ * f₄ ^ 2 * f₆ ^ 2))) =
          (8 : ℕ) • (f₁ ^ 5 * f₃ ^ 6) := by
      rw [show f₁ ^ 6 * f₃ * (f₂ ^ 4 * f₃ * f₁₂ ^ 2 * Ring.inverse (f₁ * f₄ ^ 2 * f₆ ^ 2)) =
          (f₁ ^ 6 * f₃ * f₂ ^ 4 * f₃ * f₁₂ ^ 2) * Ring.inverse (f₁ * f₄ ^ 2 * f₆ ^ 2) by ring]
      refine nsmul_eta_frac_eq_of_mul
        (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
        (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)
      simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries,
        zmod2_f2, zmod2_f4, zmod2_f6, zmod2_f12]
      ring
    rw [ha, hb, ← add_nsmul]
    exact sixteen_nsmul_zmod16 _
  exact schurCount_modEq_zero_of_dissect_eq_zero h128 n

/-! ### 4. The $64$-Dissection at $43 \pmod{64}$ and $S(512n + 491) \equiv 0 \pmod{16}$ -/

/-- Repaired $32$-dissection of the Schur-type overpartition generating function at residue
$11 \pmod{32}$ modulo $16$:
$$\sum_{n=0}^{\infty} S(32n + 11)\, q^n \equiv 8 q^2 f_2 f_6^3 f_{12}^3 + 8 f_2^4 -
\frac{f_3^3 f_4^5 f_6^8}{f_1 f_2^2 f_8^2 f_{12}^4} + 8 q^2 \frac{f_3 f_4^3 f_6^7}{f_1}
\pmod{16}.$$ -/
theorem dissect_thirtytwo_eleven_schurSeries_zmod16 :
    dissect 32 11 (schurSeries (ZMod 16)) =
      (8 : ℕ) • (X ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16)) ^ 3) +
        (8 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 4) -
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 3 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 5 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 8 *
          Ring.inverse (pentagonalSeries (ZMod 16) *
            expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16)) ^ 4) +
        (8 : ℕ) • (X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 7 *
          Ring.inverse (pentagonalSeries (ZMod 16))) := by
  rw [show dissect 32 11 (schurSeries (ZMod 16)) =
        dissect 2 0 (dissect 16 11 (schurSeries (ZMod 16))) by rw [dissect_dissect],
    dissect_sixteen_eleven_factored, dissect_add, dissect_sub, dissect_add,
    dissect_nsmul', dissect_nsmul', dissect_nsmul',
    dissect_two_zero_X_mul_expand_two, smul_zero, zero_add, PowerSeries.dissect_expand_zero,
    dissect_two_zero_X_mul, dissect_two_expand_two_mul (by omega), dissect_two_one_f3_sq,
    dissect_two_expand_two_mul (by omega), dissect_two_zero_mul,
    PowerSeries.dissect_two_zero_pentagonalSeries_sq,
    PowerSeries.dissect_two_one_pentagonalSeries_sq,
    dissect_two_zero_inv_f3_pow4, dissect_two_one_inv_f3_pow4]
  have ht1 :
      (4 : ℕ) • (X * (f₁ ^ 2 * f₃ ^ 5 * -((2 : ℕ) • (X * f₃ * f₂₄ ^ 2 * Ring.inverse f₁₂)))) =
        (8 : ℕ) • (X ^ 2 * f₂ * f₆ ^ 3 * f₁₂ ^ 3) := by
    rw [show (4 : ℕ) • (X * (f₁ ^ 2 * f₃ ^ 5 *
          -((2 : ℕ) • (X * f₃ * f₂₄ ^ 2 * Ring.inverse f₁₂)))) =
        -((8 : ℕ) • ((X ^ 2 * f₁ ^ 2 * f₃ ^ 6 * f₂₄ ^ 2) * Ring.inverse f₁₂)) by
      simp only [nsmul_eq_mul]; ring, neg_eight_nsmul_zmod16]
    refine nsmul_eta_frac_eq_of_mul
      (PowerSeries.isUnit_expand_pentagonalSeries _ _)
      (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries, zmod2_f2, zmod2_f6, zmod2_f12, zmod2_f24]
    ring
  have ht2 : (8 : ℕ) • (f₁ ^ 8) = (8 : ℕ) • (f₂ ^ 4) := by
    refine PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_
    simp only [map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries, zmod2_f2]; ring
  have ht3 :
      (f₃ ^ 17 * Ring.inverse (f₁ ^ 2 * f₆ ^ 6)) *
          (f₁ * f₄ ^ 5 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2)) *
          (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4)) =
        f₃ ^ 3 * f₄ ^ 5 * f₆ ^ 8 * Ring.inverse (f₁ * f₂ ^ 2 * f₈ ^ 2 * f₁₂ ^ 4) :=
    eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)
  have ht4 :
      (8 : ℕ) • ((f₃ ^ 17 * Ring.inverse (f₁ ^ 2 * f₆ ^ 6)) *
          (X * f₁ * f₈ ^ 2 * Ring.inverse f₄) *
          (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10))) =
        (8 : ℕ) • (X ^ 2 * f₃ * f₄ ^ 3 * f₆ ^ 7 * Ring.inverse f₁) := by
    refine nsmul_eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries, zmod2_f4, zmod2_f6, zmod2_f8, zmod2_f12]
    ring
  have hmid :
      f₃ ^ 17 * Ring.inverse (f₁ ^ 2 * f₆ ^ 6) *
          (f₁ * f₄ ^ 5 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2) *
              (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4)) +
            X * -((2 : ℕ) • (f₁ * f₈ ^ 2 * Ring.inverse f₄)) *
              (4 : ℕ) • (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10))) =
        (f₃ ^ 17 * Ring.inverse (f₁ ^ 2 * f₆ ^ 6)) *
            (f₁ * f₄ ^ 5 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2)) *
            (f₆ ^ 14 * Ring.inverse (f₃ ^ 14 * f₁₂ ^ 4)) -
          (8 : ℕ) • ((f₃ ^ 17 * Ring.inverse (f₁ ^ 2 * f₆ ^ 6)) *
            (X * f₁ * f₈ ^ 2 * Ring.inverse f₄) *
            (X * f₆ ^ 2 * f₁₂ ^ 4 * Ring.inverse (f₃ ^ 10))) := by
    simp only [nsmul_eq_mul]; ring
  rw [ht1, ht2, hmid, ht3, ht4]
  ring

/-- $64$-dissection of the Schur-type overpartition generating function at residue $43 \pmod{64}$
modulo $16$:
$$\sum_{n=0}^{\infty} S(64n + 43)\, q^n \equiv -\frac{f_2^4 f_3^8}{f_1^2 f_4^2 f_6} +
8 q f_2^2 f_6^6 \pmod{16}.$$ -/
theorem dissect_sixtyfour_fortythree_schurSeries_zmod16 :
    dissect 64 43 (schurSeries (ZMod 16)) =
      -(expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 8 *
          Ring.inverse (pentagonalSeries (ZMod 16) ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)))) +
        (8 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 6) := by
  have h32 : dissect 32 11 (schurSeries (ZMod 16)) =
      (8 : ℕ) • expand 2 (NeZero.ne 2) (X * f₁ * f₃ ^ 3 * f₆ ^ 3) +
        (8 : ℕ) • expand 2 (NeZero.ne 2) (f₁ ^ 4) -
        expand 2 (NeZero.ne 2) (f₂ ^ 5 * f₃ ^ 8 * Ring.inverse (f₁ ^ 2 * f₄ ^ 2 * f₆ ^ 4)) *
          (f₃ ^ 3 * Ring.inverse f₁) +
        (8 : ℕ) • (X ^ 2 * (expand 2 (NeZero.ne 2) (f₂ ^ 3 * f₃ ^ 7) *
          (f₃ * Ring.inverse f₁))) := by
    rw [dissect_thirtytwo_eleven_schurSeries_zmod16,
      expand2_frac (by simp [PowerSeries.isUnit_pentagonalSeries,
        PowerSeries.isUnit_expand_pentagonalSeries])]
    simp only [map_mul, map_pow, PowerSeries.expand_X,
      expand2_f2, expand2_f3, expand2_f4, expand2_f6]
    have hmid :
        (f₄ ^ 5 * f₆ ^ 8 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2 * f₁₂ ^ 4)) *
            (f₃ ^ 3 * Ring.inverse f₁) =
          f₃ ^ 3 * f₄ ^ 5 * f₆ ^ 8 * Ring.inverse (f₁ * f₂ ^ 2 * f₈ ^ 2 * f₁₂ ^ 4) :=
      eta_frac_mul_eq
        (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
        (by ring)
    rw [hmid]
    simp only [nsmul_eq_mul]; ring
  rw [show dissect 64 43 (schurSeries (ZMod 16)) =
        dissect 2 1 (dissect 32 11 (schurSeries (ZMod 16))) by rw [dissect_dissect],
    h32, dissect_add, dissect_sub, dissect_add, dissect_nsmul', dissect_nsmul', dissect_nsmul',
    dissect_two_one_expand_two, dissect_two_one_expand_two, smul_zero, add_zero, zero_sub,
    dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_one_expand_three_cube_mul_inv_pentagonalSeries,
    dissect_two_one_X_sq_mul, dissect_two_expand_two_mul (by omega),
    PowerSeries.dissect_two_one_expand_three_mul_inv_pentagonalSeries]
  refine congrArg₂ (· + ·) (congrArg (- ·) ?_) ?_
  · exact eta_frac_mul_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (by ring)
  · rw [show X * (f₂ ^ 3 * f₃ ^ 7 *
          (f₃ * f₄ ^ 2 * f₂₄ * Ring.inverse (f₁ ^ 2 * f₈ * f₁₂))) =
        (X * f₂ ^ 3 * f₃ ^ 8 * f₄ ^ 2 * f₂₄) * Ring.inverse (f₁ ^ 2 * f₈ * f₁₂) by ring]
    refine nsmul_eta_frac_eq_of_mul
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries, zmod2_f2, zmod2_f4, zmod2_f6, zmod2_f8, zmod2_f12,
      zmod2_f24]
    ring

private lemma dissect_128_107_zmod16 :
    dissect 128 107 (schurSeries (ZMod 16)) =
      (8 : ℕ) • (X * f₃ ^ 3 * f₆ ^ 6 * Ring.inverse f₁) -
        (2 : ℕ) • (f₃ ^ 3 * f₈ ^ 2 * Ring.inverse (f₁ * f₄)) +
        (8 : ℕ) • (f₂ * f₆ ^ 3) := by
  have h64 : dissect 64 43 (schurSeries (ZMod 16)) =
      -(expand 2 (NeZero.ne 2) (f₁ ^ 4 * f₃ ^ 7 * Ring.inverse (f₂ ^ 2)) *
          (Ring.inverse (f₁ ^ 2) * Ring.inverse (f₃ ^ 8))) +
        (8 : ℕ) • (X * expand 2 (NeZero.ne 2) (f₁ ^ 2 * f₃ ^ 6)) := by
    rw [dissect_sixtyfour_fortythree_schurSeries_zmod16]
    simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
      PowerSeries.isUnit_expand_pentagonalSeries, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
    refine congrArg₂ (· + ·) (congrArg (- ·) ?_) (by simp only [nsmul_eq_mul]; ring)
    rw [show f₂ ^ 4 * f₆ ^ 7 * Ring.inverse (f₄ ^ 2) *
          (Ring.inverse (f₁ ^ 2) * Ring.inverse (f₃ ^ 8)) =
        (f₂ ^ 4 * f₆ ^ 7 * Ring.inverse (f₄ ^ 2)) *
        (1 * Ring.inverse (f₁ ^ 2)) * (1 * Ring.inverse (f₃ ^ 8)) by ring]
    refine (eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      ?_).symm
    calc
      _ = (f₂ ^ 4 * f₁ ^ 2 * f₄ ^ 2) * f₆ ^ 8 := by ring
      _ = (f₂ ^ 4 * f₁ ^ 2 * f₄ ^ 2) * f₃ ^ 16 := by rw [zmod16_f3_pow16]
      _ = _ := by ring
  rw [show dissect 128 107 (schurSeries (ZMod 16)) =
        dissect 2 1 (dissect 64 43 (schurSeries (ZMod 16))) by rw [dissect_dissect],
    h64, dissect_add, dissect_neg, dissect_nsmul',
    dissect_two_expand_two_mul (by omega), dissect_two_one_mul,
    PowerSeries.dissect_two_zero_inv_pentagonalSeries_sq,
    PowerSeries.dissect_two_one_inv_pentagonalSeries_sq,
    dissect_two_zero_inv_f3_pow8_zmod16, dissect_two_one_inv_f3_pow8_zmod16,
    dissect_two_one_X_mul, PowerSeries.dissect_expand_zero]
  have ht1 :
      (8 : ℕ) • ((f₁ ^ 4 * f₃ ^ 7 * Ring.inverse (f₂ ^ 2)) *
          (f₄ ^ 5 * Ring.inverse (f₁ ^ 5 * f₈ ^ 2)) *
          (X * f₆ ^ 16 * Ring.inverse (f₃ ^ 24))) =
        (8 : ℕ) • (X * f₃ ^ 3 * f₆ ^ 6 * Ring.inverse f₁) := by
    refine nsmul_eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand,
      PowerSeries.map_pentagonalSeries, zmod2_f2, zmod2_f4, zmod2_f6, zmod2_f8]
    ring
  have ht2 :
      (2 : ℕ) • ((f₁ ^ 4 * f₃ ^ 7 * Ring.inverse (f₂ ^ 2)) *
          (f₂ ^ 2 * f₈ ^ 2 * Ring.inverse (f₁ ^ 5 * f₄)) *
          (f₆ ^ 28 * Ring.inverse (f₃ ^ 28 * f₁₂ ^ 8))) =
        (2 : ℕ) • (f₃ ^ 3 * f₈ ^ 2 * Ring.inverse (f₁ * f₄)) := by
    refine nsmul_eta_frac_mul3_eq
      (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
      (PowerSeries.two_nsmul_eq_of_map_zmod8_zmod16 ?_)
    simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
    calc
      _ = (h₁ ^ 5 * h₂ ^ 2 * h₃ ^ 7 * h₄ * h₈ ^ 2) * (h₆ ^ 4) ^ 3 * (h₆ ^ 8) ^ 2 := by ring
      _ = (h₁ ^ 5 * h₂ ^ 2 * h₃ ^ 7 * h₄ * h₈ ^ 2) * (h₃ ^ 8) ^ 3 * (h₁₂ ^ 4) ^ 2 := by
        rw [← zmod8_f3_pow8, zmod8_f6_pow8]
      _ = _ := by ring
  have ht3 : (8 : ℕ) • (f₁ ^ 2 * f₃ ^ 6) = (8 : ℕ) • (f₂ * f₆ ^ 3) := by
    refine PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_
    simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries,
      zmod2_f2, zmod2_f6]; ring
  have hneg :
      -(f₁ ^ 4 * f₃ ^ 7 * Ring.inverse (f₂ ^ 2) *
          (f₄ ^ 5 * Ring.inverse (f₁ ^ 5 * f₈ ^ 2) *
              (8 : ℕ) • (X * f₆ ^ 16 * Ring.inverse (f₃ ^ 24)) +
            (2 : ℕ) • (f₂ ^ 2 * f₈ ^ 2 * Ring.inverse (f₁ ^ 5 * f₄)) *
              (f₆ ^ 28 * Ring.inverse (f₃ ^ 28 * f₁₂ ^ 8)))) =
        -((8 : ℕ) • ((f₁ ^ 4 * f₃ ^ 7 * Ring.inverse (f₂ ^ 2)) *
            (f₄ ^ 5 * Ring.inverse (f₁ ^ 5 * f₈ ^ 2)) *
            (X * f₆ ^ 16 * Ring.inverse (f₃ ^ 24)))) -
          (2 : ℕ) • ((f₁ ^ 4 * f₃ ^ 7 * Ring.inverse (f₂ ^ 2)) *
            (f₂ ^ 2 * f₈ ^ 2 * Ring.inverse (f₁ ^ 5 * f₄)) *
            (f₆ ^ 28 * Ring.inverse (f₃ ^ 28 * f₁₂ ^ 8))) := by
    simp only [nsmul_eq_mul]; ring
  rw [hneg, neg_eight_nsmul_zmod16, ht1, ht2, ht3]

/-- For every $n \ge 0$, $S(512n + 491) \equiv 0 \pmod{16}$. -/
theorem schurCount_512n_add_491_mod16 (n : ℕ) :
    schurCount (512 * n + 491) ≡ 0 [MOD 16] := by
  have h256 : dissect 256 235 (schurSeries (ZMod 16)) =
      expand 2 (NeZero.ne 2)
        ((8 : ℕ) • (f₁ ^ 2 * f₃ ^ 3) - (2 : ℕ) • (f₂ ^ 2 * f₃ ^ 3 * Ring.inverse (f₁ ^ 2))) := by
    have h128 : dissect 128 107 (schurSeries (ZMod 16)) =
        (8 : ℕ) • (X * (expand 2 (NeZero.ne 2) (f₃ ^ 6) * (f₃ ^ 3 * Ring.inverse f₁))) -
          (2 : ℕ) • (expand 2 (NeZero.ne 2) (f₄ ^ 2 * Ring.inverse f₂) *
            (f₃ ^ 3 * Ring.inverse f₁)) +
          (8 : ℕ) • expand 2 (NeZero.ne 2) (f₁ * f₃ ^ 3) := by
      rw [dissect_128_107_zmod16]
      simp only [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
        PowerSeries.isUnit_expand_pentagonalSeries,
        expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
        expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
        expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl]
      have hmid :
          (f₈ ^ 2 * Ring.inverse f₄) * (f₃ ^ 3 * Ring.inverse f₁) =
            f₃ ^ 3 * f₈ ^ 2 * Ring.inverse (f₁ * f₄) :=
        eta_frac_mul_eq
          (by simp [PowerSeries.isUnit_pentagonalSeries,
            PowerSeries.isUnit_expand_pentagonalSeries])
          (by ring)
      rw [hmid]
      simp only [nsmul_eq_mul]; ring
    rw [show dissect 256 235 (schurSeries (ZMod 16)) =
          dissect 2 1 (dissect 128 107 (schurSeries (ZMod 16))) by rw [dissect_dissect],
      h128, dissect_add, dissect_sub, dissect_nsmul', dissect_nsmul', dissect_nsmul',
      dissect_two_one_expand_two, smul_zero, add_zero,
      dissect_two_one_X_mul, dissect_two_expand_two_mul (by omega),
      PowerSeries.dissect_two_zero_expand_three_cube_mul_inv_pentagonalSeries,
      dissect_two_expand_two_mul (by omega),
      PowerSeries.dissect_two_one_expand_three_cube_mul_inv_pentagonalSeries]
    simp only [map_sub, map_nsmul, map_mul, map_pow,
      PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 2),
      PowerSeries.isUnit_pentagonalSeries, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
    refine congrArg₂ (· - ·) ?_ (congrArg ((2 : ℕ) • ·) ?_)
    · rw [show f₃ ^ 6 * (f₂ ^ 3 * f₃ ^ 2 * Ring.inverse (f₁ ^ 2 * f₆)) =
          (f₂ ^ 3 * f₃ ^ 8) * Ring.inverse (f₁ ^ 2 * f₆) by ring]
      refine nsmul_eta_frac_eq_of_mul
        (by simp [PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries])
        (PowerSeries.eight_nsmul_eq_of_map_zmod2_zmod16 ?_)
      simp only [map_mul, map_pow, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries,
        zmod2_f2, zmod2_f6]
      ring
    · exact eta_frac_mul_eq
        (by simp [PowerSeries.isUnit_expand_pentagonalSeries]) (by ring)
  simpa using schurCount_modEq_zero_of_dissect_eq_expand_two h256 n

/-! ### 5. Combined Base Congruences Modulo $16$ -/

/-- Base congruences modulo $16$ for the Schur-type overpartition function: for all $n \ge 0$,
$$S(32n + 31) \equiv 0 \pmod{16}, \qquad S(128n + 123) \equiv 0 \pmod{16}, \qquad
S(512n + 491) \equiv 0 \pmod{16}.$$ -/
theorem theorem_c1 (n : ℕ) :
    schurCount (32 * n + 31) ≡ 0 [MOD 16] ∧
      schurCount (128 * n + 123) ≡ 0 [MOD 16] ∧
      schurCount (512 * n + 491) ≡ 0 [MOD 16] :=
  ⟨schurCount_32n_add_31_mod16 n, schurCount_128n_add_123_mod16 n,
    schurCount_512n_add_491_mod16 n⟩

end Papers.arxiv_2308_06425
