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

public import Papers.arxiv_2312_12011.SmallModuli
public import Mathlib.NumberTheory.Divisors

/-!
# Odd-Component Tuples Modulo $8$ and $16$, Infinite Family Modulo $16$, and Conjecture 8.3

Formalization of Sections 6, 7 (first theorem), and 8 of
Manjil P. Saikia, Abhishek Sarma, and James A. Sellers,
*Arithmetic properties modulo powers of $2$ for overpartition $k$-tuples with odd parts*
(`arXiv:2312.12011v1`, `main.tex`, Sections 2, 6, 7, and 8).

## Main declarations

- **Section 6 (`\label{lem:7}` and `\label{thm:10-n}`)**:
  - `Papers.arxiv_2312_12011.ramanujanPhi_mul_expand_two_mul_expand_four_sq_pow_odd`,
  - `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_mul_add_one_eight_mul_add_mod`.
- **Section 7**:
  - `Papers.arxiv_2312_12011.oddOverpartitionMultiSeries_four_zmod_sixteen`,
  - `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_four_two_mul_mod_sixteen`,
  - `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_four_prime_inffam_mod_sixteen`.
- **Section 8 (`\label{conj2i}` and Remark)**:
  - `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_pow_mul_eight_mul_add_one`
    (first congruence of `\label{conj2i}`, Remark),
  - `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_pow_mul_eight_mul_add_five`
    (fifth congruence of `\label{conj2i}`, Remark),
  - `Papers.arxiv_2312_12011.ConjectureConj2iStatement`,
  - `Papers.arxiv_2312_12011.conjectureConj2iStatement_def`,
  - `Papers.arxiv_2312_12011.conjecture_conj2i_nonvacuity`,
  - `Papers.arxiv_2312_12011.not_conjecture_conj2i_fourth`,
  - `Papers.arxiv_2312_12011.not_conjecture_conj2i`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.12011v1`):
- Section 2 (`lines 329–351`) and Section 6 (`\label{sec:thm-10-n}`, `lines 765–849`):
  - `\label{lem:7}` (`lines 768–783`):
    `Papers.arxiv_2312_12011.ramanujanPhi_mul_expand_two_mul_expand_four_sq_pow_odd`.
  - `\label{thm:10-n}` (`lines 329–340`, proof `lines 836–849`):
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_mul_add_one_eight_mul_add_mod`.
- Section 2 (`lines 345–351`) and Section 7 (`\label{sec:inf2}`, `lines 855–885`):
  - `\label{inffammod16}`:
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_four_prime_inffam_mod_sixteen`.
- Section 8 (`\label{sec:conc}`, `lines 906–921`):
  - `\label{conj2i}` (`lines 906–917`): `Papers.arxiv_2312_12011.ConjectureConj2iStatement`,
    refuted at `i = 1, r = 1, n = 0` by `Papers.arxiv_2312_12011.not_conjecture_conj2i`
    (since $\overline{OPT}_2(4) = 32 \not\equiv 0 \pmod{64}$).
  - Remark (`lines 919–921`, first and fifth congruences):
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_pow_mul_eight_mul_add_one` and
    `Papers.arxiv_2312_12011.oddOverpartitionMultiCount_two_pow_mul_eight_mul_add_five`.

## Formalization Notes

The fourth congruence of `\label{conj2i}` (`main.tex:912`) fails at `i = 1, r = 1, n = 0` because
$\overline{OPT}_2(4) = 32 \not\equiv 0 \pmod{64}$; see
`Papers/arxiv_2312_12011/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2312_12011

open Nat.Partition
open PowerSeries (X expand pentagonalSeries ramanujanPhi ramanujanPsi)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Private Helpers -/

private noncomputable def fPow (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  expand k (NeZero.ne k) (pentagonalSeries R)

private noncomputable def fInv (R : Type*) [CommRing R] (k : ℕ) [NeZero k] : R⟦X⟧ :=
  Ring.inverse (fPow R k)

private lemma fPow_eq (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    expand k (NeZero.ne k) (pentagonalSeries R) = fPow R k := rfl

private lemma fInv_eq (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    Ring.inverse (expand k (NeZero.ne k) (pentagonalSeries R)) = fInv R k := rfl

private lemma fPow_one (R : Type*) [CommRing R] : fPow R 1 = pentagonalSeries R := by
  simp [fPow]

private lemma fInv_one (R : Type*) [CommRing R] :
    fInv R 1 = Ring.inverse (pentagonalSeries R) := by
  rw [fInv, fPow_one]

private lemma fPow_mul_fInv (R : Type*) [CommRing R] (k : ℕ) [NeZero k] :
    fPow R k * fInv R k = 1 :=
  Ring.mul_inverse_cancel _ (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k))

private lemma expand_congr_arg {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m = n) (f : R⟦X⟧) : expand m hm f = expand n hn f := by
  subst h; rfl

private lemma expand_comp_expand {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (q * p) (mul_ne_zero hq hp) f := by
  rw [← PowerSeries.expand_mul]
  exact expand_congr_arg _ _ (mul_comm p q) f

private lemma expand_eight_of_dvd {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) (h8 : 8 ∣ m)
    (f : R⟦X⟧) : ∃ g : R⟦X⟧, expand m hm f = expand 8 (NeZero.ne 8) g := by
  obtain ⟨q, hq_eq⟩ := h8
  have hq : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq_eq
    exact hm hq_eq
  refine ⟨expand q hq f, ?_⟩
  rw [expand_comp_expand (NeZero.ne 8) hq]
  exact expand_congr_arg _ _ (by rw [hq_eq, mul_comm]) f

private lemma coeff_X_pow_mul_expand_eight {R : Type*} [CommRing R] (j n : ℕ)
    (g : R⟦X⟧) : (X ^ j * expand 8 (NeZero.ne 8) g).coeff (8 * n + j) = g.coeff n := by
  rw [PowerSeries.coeff_X_pow_mul']
  have hle : j ≤ 8 * n + j := Nat.le_add_left j (8 * n)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), Nat.add_sub_cancel,
    PowerSeries.coeff_expand_mul]

private lemma coeff_X_pow_mul_expand_eight_of_ne {R : Type*} [CommRing R] (r j : ℕ) (hr : r < 8)
    (hj : j < 8) (hne : r ≠ j) (n : ℕ) (g : R⟦X⟧) :
    (X ^ r * expand 8 (NeZero.ne 8) g).coeff (8 * n + j) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · refine PowerSeries.coeff_expand_of_not_dvd 8 (NeZero.ne 8) g ?_
    omega
  · rfl

private lemma zmod_sixteen_sixteen_eq_zero : (16 : (ZMod 16)⟦X⟧) = 0 := by
  rw [← map_ofNat (PowerSeries.C : ZMod 16 →+* (ZMod 16)⟦X⟧),
    show (16 : ZMod 16) = 0 by decide, map_zero]

private lemma modEq_zero_of_zmod_sixteen_eq_mul {x m c : ℕ} {y : ZMod 16} (hm : m ∣ 16)
    (hc : m ∣ c) (hx : (x : ZMod 16) = (c : ZMod 16) * y) : x ≡ 0 [MOD m] := by
  rw [← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] at hx
  have hmod : (c * y.val : ℕ) ≡ x [MOD 16] := hx.symm
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)
  have hm16 : (m : ℤ) ∣ 16 := Int.ofNat_dvd.mpr hm
  have hmc : (m : ℤ) ∣ (c : ℤ) * (y.val : ℤ) :=
    dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hc) _
  have hmx : (m : ℤ) ∣ (x : ℤ) := by
    have hsum : (x : ℤ) = (c : ℤ) * (y.val : ℤ) + 16 * q := by
      push_cast at hq
      linarith
    rw [hsum]
    exact dvd_add hmc (dvd_mul_of_dvd_left hm16 q)
  exact Nat.modEq_zero_iff_dvd.mpr (Int.ofNat_dvd.mp hmx)

/-! ### Section 6: $8$-Dissection Lemma and Congruences -/

private noncomputable def phiTriProd (R : Type*) [CommRing R] : R⟦X⟧ :=
  ramanujanPhi R * expand 2 (NeZero.ne 2) (ramanujanPhi R) *
    expand 4 (NeZero.ne 4) (ramanujanPhi R) ^ 2

private def IsExpandEight (f : (ZMod 16)⟦X⟧) : Prop :=
  ∃ g : (ZMod 16)⟦X⟧, f = expand 8 (NeZero.ne 8) g

private lemma isExpandEight_add {a b : (ZMod 16)⟦X⟧} (ha : IsExpandEight a)
    (hb : IsExpandEight b) : IsExpandEight (a + b) := by
  obtain ⟨g₁, rfl⟩ := ha
  obtain ⟨g₂, rfl⟩ := hb
  exact ⟨g₁ + g₂, by simp⟩

private lemma isExpandEight_mul {a b : (ZMod 16)⟦X⟧} (ha : IsExpandEight a)
    (hb : IsExpandEight b) : IsExpandEight (a * b) := by
  obtain ⟨g₁, rfl⟩ := ha
  obtain ⟨g₂, rfl⟩ := hb
  exact ⟨g₁ * g₂, by simp⟩

private lemma isExpandEight_pow {a : (ZMod 16)⟦X⟧} (ha : IsExpandEight a) (n : ℕ) :
    IsExpandEight (a ^ n) := by
  obtain ⟨g, rfl⟩ := ha
  exact ⟨g ^ n, by simp⟩

private lemma isExpandEight_natCast_mul (c : ℕ) {a : (ZMod 16)⟦X⟧} (ha : IsExpandEight a) :
    IsExpandEight ((c : (ZMod 16)⟦X⟧) * a) := by
  obtain ⟨g, rfl⟩ := ha
  exact ⟨(c : (ZMod 16)⟦X⟧) * g, by simp⟩

private lemma isExpandEight_X_pow_eight : IsExpandEight ((X : (ZMod 16)⟦X⟧) ^ 8) :=
  ⟨X, by simp⟩

private def IsSevenSlice (f : (ZMod 16)⟦X⟧) : Prop :=
  ∃ g₀ g₁ g₂ g₃ g₄ g₅ g₆ : (ZMod 16)⟦X⟧,
    IsExpandEight g₀ ∧ IsExpandEight g₁ ∧ IsExpandEight g₂ ∧ IsExpandEight g₃ ∧
    IsExpandEight g₄ ∧ IsExpandEight g₅ ∧ IsExpandEight g₆ ∧
    f = g₀ + 2 * X * g₁ + 2 * X ^ 2 * g₂ + 4 * X ^ 3 * g₃ +
      2 * X ^ 4 * g₄ + 8 * X ^ 5 * g₅ + 4 * X ^ 6 * g₆

private def IsSevenSliceSq (f : (ZMod 16)⟦X⟧) : Prop :=
  ∃ q₀ q₁ q₂ q₃ q₄ q₅ q₆ : (ZMod 16)⟦X⟧,
    IsExpandEight q₀ ∧ IsExpandEight q₁ ∧ IsExpandEight q₂ ∧ IsExpandEight q₃ ∧
    IsExpandEight q₄ ∧ IsExpandEight q₅ ∧ IsExpandEight q₆ ∧
    f = q₀ + 4 * X * q₁ + 4 * X ^ 2 * q₂ + 8 * X ^ 3 * q₃ +
      4 * X ^ 4 * q₄ + 8 * X ^ 5 * q₅ + 8 * X ^ 6 * q₆

private lemma phiTriProd_zmod_sixteen_isSevenSlice : IsSevenSlice (phiTriProd (ZMod 16)) := by
  have hphi4 : expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 16)) =
      expand 16 (NeZero.ne 16) (ramanujanPhi (ZMod 16)) +
        2 * X ^ 4 * expand 32 (NeZero.ne 32) (ramanujanPsi (ZMod 16)) := by
    have h := congrArg (expand 4 (NeZero.ne 4)) (ramanujanPhi_two_dissect (ZMod 16))
    simp only [map_add, map_mul, map_ofNat, PowerSeries.expand_X, expand_comp_expand] at h
    convert h using 2
  have hphi2 : expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 16)) =
      expand 8 (NeZero.ne 8) (ramanujanPhi (ZMod 16)) +
        2 * X ^ 2 * expand 16 (NeZero.ne 16) (ramanujanPsi (ZMod 16)) := by
    have h := congrArg (expand 2 (NeZero.ne 2)) (ramanujanPhi_two_dissect (ZMod 16))
    simp only [map_add, map_mul, map_ofNat, PowerSeries.expand_X, expand_comp_expand] at h
    convert h using 2
  set A₀ := expand 16 (NeZero.ne 16) (ramanujanPhi (ZMod 16))
  set A₁ := expand 32 (NeZero.ne 32) (ramanujanPsi (ZMod 16))
  set B := expand 8 (NeZero.ne 8) (ramanujanPsi (ZMod 16))
  set C := expand 8 (NeZero.ne 8) (ramanujanPhi (ZMod 16))
  set D := expand 16 (NeZero.ne 16) (ramanujanPsi (ZMod 16))
  have hA₀ : IsExpandEight A₀ := expand_eight_of_dvd (NeZero.ne 16) (by decide) _
  have hA₁ : IsExpandEight A₁ := expand_eight_of_dvd (NeZero.ne 32) (by decide) _
  have hB : IsExpandEight B := ⟨_, rfl⟩
  have hC : IsExpandEight C := ⟨_, rfl⟩
  have hD : IsExpandEight D := expand_eight_of_dvd (NeZero.ne 16) (by decide) _
  have h16 := zmod_sixteen_sixteen_eq_zero
  refine ⟨
    (A₀ ^ 3 + ((12 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * (A₀ * A₁ ^ 2))) * C,
    (A₀ ^ 2 + ((4 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * A₁ ^ 2)) * B * C,
    (A₀ ^ 3 + ((12 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * (A₀ * A₁ ^ 2))) * D,
    (A₀ ^ 2 + ((4 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * A₁ ^ 2)) * B * D,
    (((3 : ℕ) : (ZMod 16)⟦X⟧) * (A₀ ^ 2 * A₁) +
      ((4 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * A₁ ^ 3)) * C,
    A₀ * A₁ * B * C,
    (((3 : ℕ) : (ZMod 16)⟦X⟧) * (A₀ ^ 2 * A₁) +
      ((4 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * A₁ ^ 3)) * D,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isExpandEight_mul (isExpandEight_add (isExpandEight_pow hA₀ 3)
      (isExpandEight_natCast_mul 12 (isExpandEight_mul isExpandEight_X_pow_eight
        (isExpandEight_mul hA₀ (isExpandEight_pow hA₁ 2))))) hC
  · exact isExpandEight_mul (isExpandEight_mul (isExpandEight_add (isExpandEight_pow hA₀ 2)
      (isExpandEight_natCast_mul 4 (isExpandEight_mul isExpandEight_X_pow_eight
        (isExpandEight_pow hA₁ 2)))) hB) hC
  · exact isExpandEight_mul (isExpandEight_add (isExpandEight_pow hA₀ 3)
      (isExpandEight_natCast_mul 12 (isExpandEight_mul isExpandEight_X_pow_eight
        (isExpandEight_mul hA₀ (isExpandEight_pow hA₁ 2))))) hD
  · exact isExpandEight_mul (isExpandEight_mul (isExpandEight_add (isExpandEight_pow hA₀ 2)
      (isExpandEight_natCast_mul 4 (isExpandEight_mul isExpandEight_X_pow_eight
        (isExpandEight_pow hA₁ 2)))) hB) hD
  · exact isExpandEight_mul (isExpandEight_add
      (isExpandEight_natCast_mul 3 (isExpandEight_mul (isExpandEight_pow hA₀ 2) hA₁))
      (isExpandEight_natCast_mul 4 (isExpandEight_mul isExpandEight_X_pow_eight
        (isExpandEight_pow hA₁ 3)))) hC
  · exact isExpandEight_mul (isExpandEight_mul (isExpandEight_mul hA₀ hA₁) hB) hC
  · exact isExpandEight_mul (isExpandEight_add
      (isExpandEight_natCast_mul 3 (isExpandEight_mul (isExpandEight_pow hA₀ 2) hA₁))
      (isExpandEight_natCast_mul 4 (isExpandEight_mul isExpandEight_X_pow_eight
        (isExpandEight_pow hA₁ 3)))) hD
  · rw [phiTriProd]
    nth_rw 1 [ramanujanPhi_two_dissect (ZMod 16)]
    rw [hphi2, hphi4]
    change ((A₀ + 2 * X ^ 4 * A₁) + 2 * X * B) * (C + 2 * X ^ 2 * D) *
      (A₀ + 2 * X ^ 4 * A₁) ^ 2 = _
    have h16_mul : ∀ p : (ZMod 16)⟦X⟧, (16 : (ZMod 16)⟦X⟧) * p = 0 := fun p ↦ by
      rw [h16, zero_mul]
    have hsplit : ((A₀ + 2 * X ^ 4 * A₁) + 2 * X * B) * (C + 2 * X ^ 2 * D) *
          (A₀ + 2 * X ^ 4 * A₁) ^ 2 -
        ((A₀ ^ 3 + ((12 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * (A₀ * A₁ ^ 2))) * C +
          2 * X * ((A₀ ^ 2 + ((4 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * A₁ ^ 2)) * B * C) +
          2 * X ^ 2 * ((A₀ ^ 3 + ((12 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * (A₀ * A₁ ^ 2))) * D) +
          4 * X ^ 3 * ((A₀ ^ 2 + ((4 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * A₁ ^ 2)) * B * D) +
          2 * X ^ 4 * ((((3 : ℕ) : (ZMod 16)⟦X⟧) * (A₀ ^ 2 * A₁) +
            ((4 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * A₁ ^ 3)) * C) +
          8 * X ^ 5 * (A₀ * A₁ * B * C) +
          4 * X ^ 6 * ((((3 : ℕ) : (ZMod 16)⟦X⟧) * (A₀ ^ 2 * A₁) +
            ((4 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * A₁ ^ 3)) * D)) =
        16 * (X ^ 7 * A₀ * A₁ * B * D) := by
      simp only [Nat.cast_ofNat]
      ring
    exact sub_eq_zero.mp (by rw [hsplit, h16_mul])

private lemma isSevenSlice_sq {f : (ZMod 16)⟦X⟧} (hf : IsSevenSlice f) :
    IsSevenSliceSq (f ^ 2) := by
  obtain ⟨g₀, g₁, g₂, g₃, g₄, g₅, g₆, h₀, h₁, h₂, h₃, h₄, h₅, h₆, rfl⟩ := hf
  have h16 := zmod_sixteen_sixteen_eq_zero
  refine ⟨
    g₀ ^ 2 + ((4 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * g₄ ^ 2),
    g₀ * g₁,
    g₀ * g₂ + g₁ ^ 2,
    g₀ * g₃ + g₁ * g₂,
    g₀ * g₄ + g₂ ^ 2,
    g₁ * g₄,
    g₀ * g₆ + g₂ * g₄,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isExpandEight_add (isExpandEight_pow h₀ 2)
      (isExpandEight_natCast_mul 4 (isExpandEight_mul isExpandEight_X_pow_eight
        (isExpandEight_pow h₄ 2)))
  · exact isExpandEight_mul h₀ h₁
  · exact isExpandEight_add (isExpandEight_mul h₀ h₂) (isExpandEight_pow h₁ 2)
  · exact isExpandEight_add (isExpandEight_mul h₀ h₃) (isExpandEight_mul h₁ h₂)
  · exact isExpandEight_add (isExpandEight_mul h₀ h₄) (isExpandEight_pow h₂ 2)
  · exact isExpandEight_mul h₁ h₄
  · exact isExpandEight_add (isExpandEight_mul h₀ h₆) (isExpandEight_mul h₂ h₄)
  · have h16_mul : ∀ p : (ZMod 16)⟦X⟧, (16 : (ZMod 16)⟦X⟧) * p = 0 := fun p ↦ by
      rw [h16, zero_mul]
    have hid : (g₀ + 2 * X * g₁ + 2 * X ^ 2 * g₂ + 4 * X ^ 3 * g₃ +
          2 * X ^ 4 * g₄ + 8 * X ^ 5 * g₅ + 4 * X ^ 6 * g₆) ^ 2 -
        ((g₀ ^ 2 + ((4 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * g₄ ^ 2)) + 4 * X * (g₀ * g₁) +
          4 * X ^ 2 * (g₀ * g₂ + g₁ ^ 2) + 8 * X ^ 3 * (g₀ * g₃ + g₁ * g₂) +
          4 * X ^ 4 * (g₀ * g₄ + g₂ ^ 2) + 8 * X ^ 5 * (g₁ * g₄) +
          8 * X ^ 6 * (g₀ * g₆ + g₂ * g₄)) =
        16 * (X ^ 4 * g₁ * g₃ + X ^ 5 * (g₀ * g₅ + g₂ * g₃) + X ^ 6 * (g₃ ^ 2 + 2 * g₁ * g₅) +
          X ^ 7 * (g₁ * g₆ + 2 * g₂ * g₅ + g₃ * g₄) +
          X ^ 8 * (4 * g₃ * g₅ + g₂ * g₆) +
          X ^ 9 * (2 * g₃ * g₆ + 2 * g₄ * g₅) +
          X ^ 10 * (4 * g₅ ^ 2 + g₄ * g₆) +
          X ^ 11 * (4 * g₅ * g₆) +
          X ^ 12 * g₆ ^ 2) := by
      simp only [Nat.cast_ofNat]
      ring
    exact sub_eq_zero.mp (by rw [hid, h16_mul])

private lemma isSevenSlice_mul_sq {f q : (ZMod 16)⟦X⟧} (hf : IsSevenSlice f)
    (hq : IsSevenSliceSq q) : IsSevenSlice (f * q) := by
  obtain ⟨g₀, g₁, g₂, g₃, g₄, g₅, g₆, hg₀, hg₁, hg₂, hg₃, hg₄, hg₅, hg₆, rfl⟩ := hf
  obtain ⟨q₀, q₁, q₂, q₃, q₄, q₅, q₆, hq₀, hq₁, hq₂, hq₃, hq₄, hq₅, hq₆, rfl⟩ := hq
  have h16 := zmod_sixteen_sixteen_eq_zero
  refine ⟨
    g₀ * q₀ + ((8 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * g₄ * q₄),
    g₁ * q₀ + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₀ * q₁),
    g₂ * q₀ + ((4 : ℕ) : (ZMod 16)⟦X⟧) * (g₁ * q₁) + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₀ * q₂),
    g₃ * q₀ + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₁ * q₂) + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₂ * q₁) +
      ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₀ * q₃),
    g₄ * q₀ + ((4 : ℕ) : (ZMod 16)⟦X⟧) * (g₂ * q₂) + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₀ * q₄),
    g₅ * q₀ + g₁ * q₄ + g₄ * q₁ + g₀ * q₅,
    g₆ * q₀ + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₂ * q₄) + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₄ * q₂) +
      ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₀ * q₆),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isExpandEight_add (isExpandEight_mul hg₀ hq₀)
      (isExpandEight_natCast_mul 8 (isExpandEight_mul
        (isExpandEight_mul isExpandEight_X_pow_eight hg₄) hq₄))
  · exact isExpandEight_add (isExpandEight_mul hg₁ hq₀)
      (isExpandEight_natCast_mul 2 (isExpandEight_mul hg₀ hq₁))
  · exact isExpandEight_add (isExpandEight_add (isExpandEight_mul hg₂ hq₀)
      (isExpandEight_natCast_mul 4 (isExpandEight_mul hg₁ hq₁)))
      (isExpandEight_natCast_mul 2 (isExpandEight_mul hg₀ hq₂))
  · exact isExpandEight_add (isExpandEight_add (isExpandEight_add (isExpandEight_mul hg₃ hq₀)
      (isExpandEight_natCast_mul 2 (isExpandEight_mul hg₁ hq₂)))
      (isExpandEight_natCast_mul 2 (isExpandEight_mul hg₂ hq₁)))
      (isExpandEight_natCast_mul 2 (isExpandEight_mul hg₀ hq₃))
  · exact isExpandEight_add (isExpandEight_add (isExpandEight_mul hg₄ hq₀)
      (isExpandEight_natCast_mul 4 (isExpandEight_mul hg₂ hq₂)))
      (isExpandEight_natCast_mul 2 (isExpandEight_mul hg₀ hq₄))
  · exact isExpandEight_add (isExpandEight_add (isExpandEight_add (isExpandEight_mul hg₅ hq₀)
      (isExpandEight_mul hg₁ hq₄)) (isExpandEight_mul hg₄ hq₁)) (isExpandEight_mul hg₀ hq₅)
  · exact isExpandEight_add (isExpandEight_add (isExpandEight_add (isExpandEight_mul hg₆ hq₀)
      (isExpandEight_natCast_mul 2 (isExpandEight_mul hg₂ hq₄)))
      (isExpandEight_natCast_mul 2 (isExpandEight_mul hg₄ hq₂)))
      (isExpandEight_natCast_mul 2 (isExpandEight_mul hg₀ hq₆))
  · have h16_mul : ∀ p : (ZMod 16)⟦X⟧, (16 : (ZMod 16)⟦X⟧) * p = 0 := fun p ↦ by
      rw [h16, zero_mul]
    have hid : (g₀ + 2 * X * g₁ + 2 * X ^ 2 * g₂ + 4 * X ^ 3 * g₃ +
          2 * X ^ 4 * g₄ + 8 * X ^ 5 * g₅ + 4 * X ^ 6 * g₆) *
        (q₀ + 4 * X * q₁ + 4 * X ^ 2 * q₂ + 8 * X ^ 3 * q₃ +
          4 * X ^ 4 * q₄ + 8 * X ^ 5 * q₅ + 8 * X ^ 6 * q₆) -
        ((g₀ * q₀ + ((8 : ℕ) : (ZMod 16)⟦X⟧) * (X ^ 8 * g₄ * q₄)) +
          2 * X * (g₁ * q₀ + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₀ * q₁)) +
          2 * X ^ 2 * (g₂ * q₀ + ((4 : ℕ) : (ZMod 16)⟦X⟧) * (g₁ * q₁) +
            ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₀ * q₂)) +
          4 * X ^ 3 * (g₃ * q₀ + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₁ * q₂) +
            ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₂ * q₁) + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₀ * q₃)) +
          2 * X ^ 4 * (g₄ * q₀ + ((4 : ℕ) : (ZMod 16)⟦X⟧) * (g₂ * q₂) +
            ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₀ * q₄)) +
          8 * X ^ 5 * (g₅ * q₀ + g₁ * q₄ + g₄ * q₁ + g₀ * q₅) +
          4 * X ^ 6 * (g₆ * q₀ + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₂ * q₄) +
            ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₄ * q₂) + ((2 : ℕ) : (ZMod 16)⟦X⟧) * (g₀ * q₆))) =
        16 * (X ^ 4 * (g₁ * q₃ + g₃ * q₁) +
          X ^ 5 * (g₂ * q₃ + g₃ * q₂) +
          X ^ 6 * (g₁ * q₅ + 2 * g₅ * q₁ + 2 * g₃ * q₃) +
          X ^ 7 * (g₁ * q₆ + g₂ * q₅ + 2 * g₅ * q₂ + g₃ * q₄ + g₄ * q₃ + g₆ * q₁) +
          X ^ 8 * (g₂ * q₆ + 2 * g₃ * q₅ + 4 * g₅ * q₃ + g₆ * q₂) +
          X ^ 9 * (2 * g₃ * q₆ + g₄ * q₅ + 2 * g₅ * q₄ + 2 * g₆ * q₃) +
          X ^ 10 * (g₄ * q₆ + 4 * g₅ * q₅ + g₆ * q₄) +
          X ^ 11 * (2 * g₅ * q₆ + g₆ * q₅) * 2 +
          X ^ 12 * (2 * g₆ * q₆)) := by
      simp only [Nat.cast_ofNat]
      ring
    exact sub_eq_zero.mp (by rw [hid, h16_mul])

private lemma phiTriProd_zmod_sixteen_odd (k : ℕ) :
    IsSevenSlice (phiTriProd (ZMod 16) ^ (2 * k + 1)) := by
  have hbase := phiTriProd_zmod_sixteen_isSevenSlice
  have hsq := isSevenSlice_sq hbase
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
    exact isSevenSlice_mul_sq ih hsq

private noncomputable def liftZModSixteen (g : (ZMod 16)⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((g.coeff n).val : ℤ)

private lemma map_liftZModSixteen (g : (ZMod 16)⟦X⟧) :
    PowerSeries.map (Int.castRingHom (ZMod 16)) (liftZModSixteen g) = g := by
  ext n
  rw [PowerSeries.coeff_map, eq_intCast, liftZModSixteen, PowerSeries.coeff_mk,
    Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma map_ramanujanPhi_int (R : Type*) [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (ramanujanPhi ℤ) = ramanujanPhi R := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : IsSquare n
  · obtain ⟨k, rfl⟩ := hn
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [← pow_two, PowerSeries.coeff_ramanujanPhi_sq (R := ℤ) hk0,
        PowerSeries.coeff_ramanujanPhi_sq (R := R) hk0]
      simp
  · rw [PowerSeries.coeff_ramanujanPhi_eq_zero (R := ℤ) hn,
      PowerSeries.coeff_ramanujanPhi_eq_zero (R := R) hn, map_zero]

/-- **Lemma `\label{lem:7}`**: for every odd natural number $t$,
$(\varphi(X)\varphi(X^2)\varphi(X^4)^2)^t = \sum_{j = 0}^7 a_{t,j} X^j F_{t,j}(X^8)$ in
$\mathbb{Z}[\![X]\!]$
with $2 \mid a_{t,1}$, $2 \mid a_{t,2}$, $4 \mid a_{t,3}$, $2 \mid a_{t,4}$, $8 \mid a_{t,5}$,
$4 \mid a_{t,6}$, and $16 \mid a_{t,7}$. -/
theorem ramanujanPhi_mul_expand_two_mul_expand_four_sq_pow_odd {t : ℕ} (ht : Odd t) :
    ∃ (a : Fin 8 → ℤ) (F : Fin 8 → ℤ⟦X⟧),
      (ramanujanPhi ℤ * expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
          expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) ^ 2) ^ t =
        ∑ j : Fin 8, PowerSeries.C (a j) * X ^ (j : ℕ) * expand 8 (NeZero.ne 8) (F j) ∧
      2 ∣ a 1 ∧ 2 ∣ a 2 ∧ 4 ∣ a 3 ∧ 2 ∣ a 4 ∧ 8 ∣ a 5 ∧ 4 ∣ a 6 ∧ 16 ∣ a 7 := by
  obtain ⟨k, rfl⟩ := ht
  obtain ⟨g₀, g₁, g₂, g₃, g₄, g₅, g₆,
    ⟨h₀, rfl⟩, ⟨h₁, rfl⟩, ⟨h₂, rfl⟩, ⟨h₃, rfl⟩, ⟨h₄, rfl⟩, ⟨h₅, rfl⟩, ⟨h₆, rfl⟩, heq⟩ :=
    phiTriProd_zmod_sixteen_odd k
  let a : Fin 8 → ℤ := ![1, 2, 2, 4, 2, 8, 4, 16]
  let H : Fin 8 → ℤ⟦X⟧ :=
    ![liftZModSixteen h₀, liftZModSixteen h₁, liftZModSixteen h₂, liftZModSixteen h₃,
      liftZModSixteen h₄, liftZModSixteen h₅, liftZModSixteen h₆, 0]
  let L : ℤ⟦X⟧ := (ramanujanPhi ℤ * expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
    expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) ^ 2) ^ (2 * k + 1)
  let R₀ : ℤ⟦X⟧ := ∑ j : Fin 8, PowerSeries.C (a j) * X ^ (j : ℕ) * expand 8 (NeZero.ne 8) (H j)
  have hmapL : PowerSeries.map (Int.castRingHom (ZMod 16)) L =
      phiTriProd (ZMod 16) ^ (2 * k + 1) := by
    simp only [L, phiTriProd, map_pow, map_mul, PowerSeries.map_expand, map_ramanujanPhi_int]
  have hmapR₀ : PowerSeries.map (Int.castRingHom (ZMod 16)) R₀ =
      phiTriProd (ZMod 16) ^ (2 * k + 1) := by
    rw [heq]
    simp only [R₀, a, H, Fin.sum_univ_eight, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
      PowerSeries.map_expand, map_liftZModSixteen, map_zero, mul_zero, add_zero]
    change 1 * X ^ 0 * expand 8 (NeZero.ne 8) h₀ +
        2 * X ^ 1 * expand 8 (NeZero.ne 8) h₁ +
        2 * X ^ 2 * expand 8 (NeZero.ne 8) h₂ +
        4 * X ^ 3 * expand 8 (NeZero.ne 8) h₃ +
        2 * X ^ 4 * expand 8 (NeZero.ne 8) h₄ +
        8 * X ^ 5 * expand 8 (NeZero.ne 8) h₅ +
        4 * X ^ 6 * expand 8 (NeZero.ne 8) h₆ = _
    ring
  have hdvd16 : ∀ m : ℕ, (16 : ℤ) ∣ (L - R₀).coeff m := by
    intro m
    have hc := congrArg (PowerSeries.coeff m) (hmapL.trans hmapR₀.symm)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast, eq_intCast,
      ZMod.intCast_eq_intCast_iff] at hc
    exact Int.modEq_iff_dvd.mp hc.symm
  let D : Fin 8 → ℤ⟦X⟧ := fun j ↦
    PowerSeries.mk fun n ↦ (PowerSeries.dissect 8 (j : ℕ) (L - R₀)).coeff n / 16
  have hD : ∀ j : Fin 8, PowerSeries.dissect 8 (j : ℕ) (L - R₀) = PowerSeries.C 16 * D j := by
    intro j
    ext n
    rw [PowerSeries.coeff_C_mul]
    dsimp only [D]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_dissect]
    exact (Int.mul_ediv_cancel' (hdvd16 (8 * n + (j : ℕ)))).symm
  let c : Fin 8 → ℤ := ![16, 8, 8, 4, 8, 2, 4, 1]
  have hac : ∀ j : Fin 8, a j * c j = 16 := by
    intro j
    fin_cases j <;> decide
  let F : Fin 8 → ℤ⟦X⟧ := fun j ↦ H j + PowerSeries.C (c j) * D j
  refine ⟨a, F, ?_, ?_⟩
  · have hdiff : L - R₀ =
        ∑ j : Fin 8, PowerSeries.C 16 * X ^ (j : ℕ) * expand 8 (NeZero.ne 8) (D j) := by
      nth_rw 1 [PowerSeries.eq_sum_expand_dissect (NeZero.ne 8) (L - R₀)]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hD j, map_mul, PowerSeries.expand_C]
      ring
    have hL : L = R₀ + (L - R₀) := by ring
    change L = _
    rw [hL, hdiff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [F, map_add, map_mul, PowerSeries.expand_C, mul_add]
    have h16j : PowerSeries.C (a j) * X ^ (j : ℕ) *
        (PowerSeries.C (c j) * expand 8 (NeZero.ne 8) (D j)) =
        PowerSeries.C 16 * X ^ (j : ℕ) * expand 8 (NeZero.ne 8) (D j) := by
      calc PowerSeries.C (a j) * X ^ (j : ℕ) * (PowerSeries.C (c j) * expand 8 (NeZero.ne 8) (D j))
          = PowerSeries.C (a j * c j) * X ^ (j : ℕ) * expand 8 (NeZero.ne 8) (D j) := by
              rw [map_mul]; ring
        _ = PowerSeries.C 16 * X ^ (j : ℕ) * expand 8 (NeZero.ne 8) (D j) := by rw [hac j]
    rw [h16j]
  · dsimp only [a]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma oddOverpartitionSeries_zmod_sixteen_factor_tail :
    ∃ U : (ZMod 16)⟦X⟧,
      oddOverpartitionSeries (ZMod 16) =
        phiTriProd (ZMod 16) * expand 8 (NeZero.ne 8) U := by
  let _ : TopologicalSpace (ZMod 16) := ⊥
  have _ : DiscreteTopology (ZMod 16) := ⟨rfl⟩
  let f : ℕ → (ZMod 16)⟦X⟧ := fun i ↦
    if i = 0 then ramanujanPhi (ZMod 16)
    else expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2)) (ramanujanPhi (ZMod 16)) ^ (2 ^ (i - 1))
  let h : ℕ → (ZMod 16)⟦X⟧ := fun j ↦
    expand (2 ^ j) (pow_ne_zero j (NeZero.ne 2)) (ramanujanPhi (ZMod 16)) ^ (2 ^ (j + 2))
  have hf_shift : ∀ j : ℕ, f (j + 3) = expand 8 (NeZero.ne 8) (h j) := by
    intro j
    dsimp only [f, h]
    rw [ite_eq_right_iff.mpr (by omega), show j + 3 - 1 = j + 2 by omega, map_pow,
      expand_comp_expand]
    congr 1
    exact expand_congr_arg _ _ (by ring) _
  have hh_const : ∀ j : ℕ, (h j).constantCoeff = 1 := by
    intro j
    simp only [h, map_pow, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_ramanujanPhi,
      one_pow]
  have hh_coeff : ∀ j d : ℕ, d ≤ j → (h j).coeff d = if d = 0 then 1 else 0 := by
    intro j d hdj
    by_cases hd0 : d = 0
    · subst hd0
      rw [ite_eq_left_iff.mpr (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hh_const j
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)]
      dsimp only [h]
      rw [← map_pow]
      refine PowerSeries.coeff_expand_of_not_dvd (2 ^ j) (pow_ne_zero j (NeZero.ne 2)) _ ?_
      intro hdvd
      have hle : 2 ^ j ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
      have hlt : j < 2 ^ j := Nat.lt_two_pow_self
      omega
  have hprod_step : ∀ (d N : ℕ), d + 1 ≤ N →
      (∏ j ∈ Finset.range N, h j).coeff d = (∏ j ∈ Finset.range (d + 1), h j).coeff d := by
    intro d N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      rw [Finset.prod_range_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (d, 0) ?_ ?_,
        hh_coeff M 0 (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, ih]
      · intro p hp hp0
        rw [Finset.mem_antidiagonal] at hp
        have hp2 : p.2 ≠ 0 := by
          intro h0
          apply hp0
          ext <;> omega
        rw [hh_coeff M p.2 (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hp2), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero d)) hnot
  let U : (ZMod 16)⟦X⟧ := PowerSeries.mk fun d ↦ (∏ j ∈ Finset.range (d + 1), h j).coeff d
  have hU_coeff : ∀ d N : ℕ, d + 1 ≤ N →
      (∏ j ∈ Finset.range N, h j).coeff d = U.coeff d := by
    intro d N hN
    rw [hprod_step d N hN, PowerSeries.coeff_mk]
  have hL_tendsto : Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.range (N + 3), f i) Filter.atTop
      (nhds (oddOverpartitionSeries (ZMod 16))) :=
    (oddOverpartitionSeries_hirschhorn_sellers_hasProd (ZMod 16)).tendsto_prod_nat.comp
      (Filter.tendsto_add_atTop_nat 3)
  have hR_tendsto : Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.range (N + 3), f i) Filter.atTop
      (nhds (phiTriProd (ZMod 16) * expand 8 (NeZero.ne 8) U)) := by
    have heq_fn : (fun N ↦ ∏ i ∈ Finset.range (N + 3), f i) =
        fun N ↦ phiTriProd (ZMod 16) * expand 8 (NeZero.ne 8) (∏ j ∈ Finset.range N, h j) := by
      funext N
      rw [add_comm N 3, Finset.prod_range_add, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_one]
      have h012 : f 0 * f 1 * f 2 = phiTriProd (ZMod 16) := by
        dsimp only [f, phiTriProd]
        simp only [↓reduceIte, one_ne_zero, Nat.reduceEqDiff, Nat.sub_self, pow_zero, pow_one]
        rfl
      rw [h012, map_prod]
      refine congrArg (phiTriProd (ZMod 16) * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      rw [add_comm 3 j]
      exact hf_shift j
    rw [heq_fn, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro m
    refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun N hN ↦ ?_
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    congr 1
    by_cases hp2 : 8 ∣ p.2
    · obtain ⟨r, hr⟩ := hp2
      rw [hr, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
      exact hU_coeff r N (by omega)
    · rw [PowerSeries.coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ hp2,
        PowerSeries.coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ hp2]
  exact ⟨U, tendsto_nhds_unique hL_tendsto hR_tendsto⟩

/-- **Theorem `\label{thm:10-n}`**: for all $n, k \in \mathbb{N}$,
$\overline{OPT}_{2k + 1}(8n + j) \equiv 0 \pmod{m_j}$ for
$(j, m_j) \in \{(1, 2), (2, 2), (3, 4), (4, 2), (5, 8), (6, 4), (7, 16)\}$. -/
theorem oddOverpartitionMultiCount_two_mul_add_one_eight_mul_add_mod (n k : ℕ) :
    oddOverpartitionMultiCount (2 * k + 1) (8 * n + 1) ≡ 0 [MOD 2] ∧
    oddOverpartitionMultiCount (2 * k + 1) (8 * n + 2) ≡ 0 [MOD 2] ∧
    oddOverpartitionMultiCount (2 * k + 1) (8 * n + 3) ≡ 0 [MOD 4] ∧
    oddOverpartitionMultiCount (2 * k + 1) (8 * n + 4) ≡ 0 [MOD 2] ∧
    oddOverpartitionMultiCount (2 * k + 1) (8 * n + 5) ≡ 0 [MOD 8] ∧
    oddOverpartitionMultiCount (2 * k + 1) (8 * n + 6) ≡ 0 [MOD 4] ∧
    oddOverpartitionMultiCount (2 * k + 1) (8 * n + 7) ≡ 0 [MOD 16] := by
  obtain ⟨U, hU⟩ := oddOverpartitionSeries_zmod_sixteen_factor_tail
  obtain ⟨g₀, g₁, g₂, g₃, g₄, g₅, g₆,
    ⟨h₀, rfl⟩, ⟨h₁, rfl⟩, ⟨h₂, rfl⟩, ⟨h₃, rfl⟩, ⟨h₄, rfl⟩, ⟨h₅, rfl⟩, ⟨h₆, rfl⟩, heq⟩ :=
    phiTriProd_zmod_sixteen_odd k
  let Uk := U ^ (2 * k + 1)
  let f₀ := h₀ * Uk
  let f₁ := h₁ * Uk
  let f₂ := h₂ * Uk
  let f₃ := h₃ * Uk
  let f₄ := h₄ * Uk
  let f₅ := h₅ * Uk
  let f₆ := h₆ * Uk
  have hseries : oddOverpartitionMultiSeries (ZMod 16) (2 * k + 1) =
      X ^ 0 * expand 8 (NeZero.ne 8) f₀ +
      2 * (X ^ 1 * expand 8 (NeZero.ne 8) f₁) +
      2 * (X ^ 2 * expand 8 (NeZero.ne 8) f₂) +
      4 * (X ^ 3 * expand 8 (NeZero.ne 8) f₃) +
      2 * (X ^ 4 * expand 8 (NeZero.ne 8) f₄) +
      8 * (X ^ 5 * expand 8 (NeZero.ne 8) f₅) +
      4 * (X ^ 6 * expand 8 (NeZero.ne 8) f₆) := by
    rw [oddOverpartitionMultiSeries_eq_pow, hU, mul_pow, heq, ← map_pow]
    simp only [f₀, f₁, f₂, f₃, f₄, f₅, f₆, Uk, pow_zero, pow_one, one_mul]
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    ring
  have hcoeff : ∀ (j : ℕ),
      (oddOverpartitionMultiCount (2 * k + 1) (8 * n + j) : ZMod 16) =
        (X ^ 0 * expand 8 (NeZero.ne 8) f₀).coeff (8 * n + j) +
        2 * (X ^ 1 * expand 8 (NeZero.ne 8) f₁).coeff (8 * n + j) +
        2 * (X ^ 2 * expand 8 (NeZero.ne 8) f₂).coeff (8 * n + j) +
        4 * (X ^ 3 * expand 8 (NeZero.ne 8) f₃).coeff (8 * n + j) +
        2 * (X ^ 4 * expand 8 (NeZero.ne 8) f₄).coeff (8 * n + j) +
        8 * (X ^ 5 * expand 8 (NeZero.ne 8) f₅).coeff (8 * n + j) +
        4 * (X ^ 6 * expand 8 (NeZero.ne 8) f₆).coeff (8 * n + j) := by
    intro j
    have hc := congrArg (PowerSeries.coeff (8 * n + j)) hseries
    rw [coeff_oddOverpartitionMultiSeries] at hc
    simpa only [map_add, PowerSeries.coeff_ofNat_mul] using hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc := hcoeff 1
    rw [coeff_X_pow_mul_expand_eight_of_ne 0 1 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight 1 n,
      coeff_X_pow_mul_expand_eight_of_ne 2 1 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 3 1 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 4 1 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 5 1 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 6 1 (by decide) (by decide) (by decide)] at hc
    simp only [mul_zero, add_zero, zero_add] at hc
    exact modEq_zero_of_zmod_sixteen_eq_mul (c := 2) (by decide) (by decide)
      (by simpa using hc)
  · have hc := hcoeff 2
    rw [coeff_X_pow_mul_expand_eight_of_ne 0 2 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 1 2 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight 2 n,
      coeff_X_pow_mul_expand_eight_of_ne 3 2 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 4 2 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 5 2 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 6 2 (by decide) (by decide) (by decide)] at hc
    simp only [mul_zero, add_zero, zero_add] at hc
    exact modEq_zero_of_zmod_sixteen_eq_mul (c := 2) (by decide) (by decide)
      (by simpa using hc)
  · have hc := hcoeff 3
    rw [coeff_X_pow_mul_expand_eight_of_ne 0 3 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 1 3 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 2 3 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight 3 n,
      coeff_X_pow_mul_expand_eight_of_ne 4 3 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 5 3 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 6 3 (by decide) (by decide) (by decide)] at hc
    simp only [mul_zero, add_zero, zero_add] at hc
    exact modEq_zero_of_zmod_sixteen_eq_mul (c := 4) (by decide) (by decide)
      (by simpa using hc)
  · have hc := hcoeff 4
    rw [coeff_X_pow_mul_expand_eight_of_ne 0 4 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 1 4 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 2 4 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 3 4 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight 4 n,
      coeff_X_pow_mul_expand_eight_of_ne 5 4 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 6 4 (by decide) (by decide) (by decide)] at hc
    simp only [mul_zero, add_zero, zero_add] at hc
    exact modEq_zero_of_zmod_sixteen_eq_mul (c := 2) (by decide) (by decide)
      (by simpa using hc)
  · have hc := hcoeff 5
    rw [coeff_X_pow_mul_expand_eight_of_ne 0 5 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 1 5 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 2 5 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 3 5 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 4 5 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight 5 n,
      coeff_X_pow_mul_expand_eight_of_ne 6 5 (by decide) (by decide) (by decide)] at hc
    simp only [mul_zero, add_zero, zero_add] at hc
    exact modEq_zero_of_zmod_sixteen_eq_mul (c := 8) (by decide) (by decide)
      (by simpa using hc)
  · have hc := hcoeff 6
    rw [coeff_X_pow_mul_expand_eight_of_ne 0 6 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 1 6 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 2 6 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 3 6 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 4 6 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 5 6 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight 6 n] at hc
    simp only [mul_zero, add_zero, zero_add] at hc
    exact modEq_zero_of_zmod_sixteen_eq_mul (c := 4) (by decide) (by decide)
      (by simpa using hc)
  · have hc := hcoeff 7
    rw [coeff_X_pow_mul_expand_eight_of_ne 0 7 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 1 7 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 2 7 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 3 7 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 4 7 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 5 7 (by decide) (by decide) (by decide),
      coeff_X_pow_mul_expand_eight_of_ne 6 7 (by decide) (by decide) (by decide)] at hc
    simp only [mul_zero, add_zero] at hc
    exact modEq_zero_of_zmod_sixteen_eq_mul (c := 16) (y := 0) (by decide) (by decide)
      (by simpa using hc)

/-! ### Section 7: Prime-Power Infinite Family Modulo $16$ -/

/-- Modulo-$16$ generating-function identity
$\sum_{n \ge 0} \overline{OPT}_4(n) X^n = 1 + 8 X f_8^3$ in `(ZMod 16)⟦X⟧`. -/
theorem oddOverpartitionMultiSeries_four_zmod_sixteen :
    oddOverpartitionMultiSeries (ZMod 16) 4 =
      1 + 8 * X * expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16)) ^ 3 := by
  have h16 := zmod_sixteen_sixteen_eq_zero
  have hf1_16 : fPow (ZMod 16) 1 ^ 16 = fPow (ZMod 16) 2 ^ 8 :=
    zmod_sixteen_f_pow_sixteen (NeZero.ne 1)
  have hf4_16 : fPow (ZMod 16) 4 ^ 16 = fPow (ZMod 16) 8 ^ 8 :=
    zmod_sixteen_f_pow_sixteen (NeZero.ne 4)
  have h8_f2 : 8 * fPow (ZMod 16) 2 ^ 2 = 8 * fPow (ZMod 16) 4 :=
    zmod_sixteen_eight_mul_f_sq (NeZero.ne 2)
  have h8_f4 : 8 * fPow (ZMod 16) 4 ^ 2 = 8 * fPow (ZMod 16) 8 :=
    zmod_sixteen_eight_mul_f_sq (NeZero.ne 4)
  have hstep1 : oddOverpartitionMultiSeries (ZMod 16) 4 =
      fPow (ZMod 16) 2 ^ 4 * (fPow (ZMod 16) 1 ^ 4) ^ 2 * fInv (ZMod 16) 4 ^ 4 := by
    rw [oddOverpartitionMultiSeries_eq_ringInverse (ZMod 16) 4, fPow_eq, ← fInv_one, fInv_eq]
    calc fPow (ZMod 16) 2 ^ 12 * fInv (ZMod 16) 1 ^ 8 * fInv (ZMod 16) 4 ^ 4
        = fPow (ZMod 16) 2 ^ 4 * (fPow (ZMod 16) 2 ^ 8 * fInv (ZMod 16) 1 ^ 8) *
            fInv (ZMod 16) 4 ^ 4 := by ring
      _ = fPow (ZMod 16) 2 ^ 4 * (fPow (ZMod 16) 1 ^ 16 * fInv (ZMod 16) 1 ^ 8) *
            fInv (ZMod 16) 4 ^ 4 := by rw [← hf1_16]
      _ = fPow (ZMod 16) 2 ^ 4 * (fPow (ZMod 16) 1 ^ 4) ^ 2 *
            (fPow (ZMod 16) 1 * fInv (ZMod 16) 1) ^ 8 * fInv (ZMod 16) 4 ^ 4 := by ring
      _ = fPow (ZMod 16) 2 ^ 4 * (fPow (ZMod 16) 1 ^ 4) ^ 2 * fInv (ZMod 16) 4 ^ 4 := by
            rw [fPow_mul_fInv]; ring
  set U := fPow (ZMod 16) 4 ^ 10 * fInv (ZMod 16) 2 ^ 2 * fInv (ZMod 16) 8 ^ 4
  set V := X * fPow (ZMod 16) 2 ^ 2 * fPow (ZMod 16) 8 ^ 4 * fInv (ZMod 16) 4 ^ 2
  have hbd : fPow (ZMod 16) 1 ^ 4 = U - 4 * V := by
    have hraw := bar_das_dissect_f1_pow_four (ZMod 16)
    have hL : pentagonalSeries (ZMod 16) ^ 4 = fPow (ZMod 16) 1 ^ 4 := by rw [fPow_one]
    have hR : expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 10 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16))) ^ 2 *
          Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16))) ^ 4 -
        4 * X * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16)) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16))) ^ 2 =
        U - 4 * V := by
      dsimp only [U, V]
      simp only [fInv, fPow_eq]
      ring
    rw [← hL, ← hR, hraw]
  have hbdsq : (fPow (ZMod 16) 1 ^ 4) ^ 2 =
      fPow (ZMod 16) 4 ^ 20 * fInv (ZMod 16) 2 ^ 4 * fInv (ZMod 16) 8 ^ 8 +
      8 * X * fPow (ZMod 16) 4 ^ 8 := by
    rw [hbd]
    have hsq0 : (U - 4 * V) ^ 2 = U ^ 2 - 8 * (U * V) := by
      have hid : (U - 4 * V) ^ 2 - (U ^ 2 - 8 * (U * V)) = 16 * V ^ 2 := by ring
      exact sub_eq_zero.mp (by rw [hid, h16, zero_mul])
    have hUV : U * V = X * fPow (ZMod 16) 4 ^ 8 := by
      calc U * V
          = X * fPow (ZMod 16) 4 ^ 8 *
              (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 2 *
              (fPow (ZMod 16) 4 * fInv (ZMod 16) 4) ^ 2 *
              (fPow (ZMod 16) 8 * fInv (ZMod 16) 8) ^ 4 := by dsimp only [U, V]; ring
        _ = X * fPow (ZMod 16) 4 ^ 8 := by
              rw [fPow_mul_fInv, fPow_mul_fInv, fPow_mul_fInv]; ring
    have hneg8 : (-8 : (ZMod 16)⟦X⟧) = 8 := by
      have hid : (-8 : (ZMod 16)⟦X⟧) - 8 = -16 := by ring
      exact sub_eq_zero.mp (by rw [hid, neg_eq_zero, h16])
    rw [hsq0, hUV, sub_eq_add_neg,
      show -(8 * (X * fPow (ZMod 16) 4 ^ 8)) = (-8) * (X * fPow (ZMod 16) 4 ^ 8) by ring,
      hneg8]
    dsimp only [U]
    ring
  rw [hstep1, hbdsq, mul_add, add_mul]
  have hterm1 : fPow (ZMod 16) 2 ^ 4 *
      (fPow (ZMod 16) 4 ^ 20 * fInv (ZMod 16) 2 ^ 4 * fInv (ZMod 16) 8 ^ 8) *
      fInv (ZMod 16) 4 ^ 4 = 1 := by
    calc fPow (ZMod 16) 2 ^ 4 *
          (fPow (ZMod 16) 4 ^ 20 * fInv (ZMod 16) 2 ^ 4 * fInv (ZMod 16) 8 ^ 8) *
          fInv (ZMod 16) 4 ^ 4
        = (fPow (ZMod 16) 2 * fInv (ZMod 16) 2) ^ 4 *
            (fPow (ZMod 16) 4 * fInv (ZMod 16) 4) ^ 4 *
            (fPow (ZMod 16) 4 ^ 16 * fInv (ZMod 16) 8 ^ 8) := by ring
      _ = 1 * 1 * (fPow (ZMod 16) 8 * fInv (ZMod 16) 8) ^ 8 := by
            rw [fPow_mul_fInv, fPow_mul_fInv, hf4_16]; ring
      _ = 1 := by rw [fPow_mul_fInv]; ring
  have hterm2 : fPow (ZMod 16) 2 ^ 4 * (8 * X * fPow (ZMod 16) 4 ^ 8) *
      fInv (ZMod 16) 4 ^ 4 = 8 * X * fPow (ZMod 16) 8 ^ 3 := by
    have hreduce : fPow (ZMod 16) 2 ^ 4 * (8 * X * fPow (ZMod 16) 4 ^ 8) *
        fInv (ZMod 16) 4 ^ 4 = (8 * fPow (ZMod 16) 2 ^ 2) * X * fPow (ZMod 16) 2 ^ 2 *
          fPow (ZMod 16) 4 ^ 4 := by
      calc fPow (ZMod 16) 2 ^ 4 * (8 * X * fPow (ZMod 16) 4 ^ 8) * fInv (ZMod 16) 4 ^ 4
          = (8 * fPow (ZMod 16) 2 ^ 2) * X * fPow (ZMod 16) 2 ^ 2 * fPow (ZMod 16) 4 ^ 4 *
              (fPow (ZMod 16) 4 * fInv (ZMod 16) 4) ^ 4 := by ring
        _ = (8 * fPow (ZMod 16) 2 ^ 2) * X * fPow (ZMod 16) 2 ^ 2 * fPow (ZMod 16) 4 ^ 4 := by
              rw [fPow_mul_fInv]; ring
    have ha : (8 * fPow (ZMod 16) 4) * X * fPow (ZMod 16) 2 ^ 2 * fPow (ZMod 16) 4 ^ 4 =
        (8 * fPow (ZMod 16) 2 ^ 2) * (X * fPow (ZMod 16) 4 ^ 5) := by ring
    have hb : (8 * fPow (ZMod 16) 4) * (X * fPow (ZMod 16) 4 ^ 5) =
        (8 * fPow (ZMod 16) 4 ^ 2) * (X * fPow (ZMod 16) 4 ^ 4) := by ring
    have hc : (8 * fPow (ZMod 16) 8) * (X * fPow (ZMod 16) 4 ^ 4) =
        (8 * fPow (ZMod 16) 4 ^ 2) * (X * fPow (ZMod 16) 4 ^ 2 * fPow (ZMod 16) 8) := by ring
    have hd : (8 * fPow (ZMod 16) 8) * (X * fPow (ZMod 16) 4 ^ 2 * fPow (ZMod 16) 8) =
        (8 * fPow (ZMod 16) 4 ^ 2) * (X * fPow (ZMod 16) 8 ^ 2) := by ring
    have he : (8 * fPow (ZMod 16) 8) * (X * fPow (ZMod 16) 8 ^ 2) =
        8 * X * fPow (ZMod 16) 8 ^ 3 := by ring
    rw [hreduce, h8_f2, ha, h8_f2, hb, h8_f4, hc, h8_f4, hd, h8_f4, he]
  rw [hterm1, hterm2, fPow_eq]

/-- For every integer $m \ge 1$, $\overline{OPT}_4(2m) \equiv 0 \pmod{16}$. -/
theorem oddOverpartitionMultiCount_four_two_mul_mod_sixteen {m : ℕ} (hm : 1 ≤ m) :
    oddOverpartitionMultiCount 4 (2 * m) ≡ 0 [MOD 16] := by
  have hc := congrArg (PowerSeries.coeff (2 * m)) oddOverpartitionMultiSeries_four_zmod_sixteen
  have hX : (X * expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16)) ^ 3).coeff (2 * m) = 0 := by
    rw [← pow_one (X : (ZMod 16)⟦X⟧), PowerSeries.coeff_X_pow_mul']
    rw [ite_eq_left_iff.mpr (by omega), ← map_pow]
    exact PowerSeries.coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ (by omega)
  rw [coeff_oddOverpartitionMultiSeries, map_add, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (by omega), zero_add, mul_assoc, PowerSeries.coeff_ofNat_mul,
    hX, mul_zero] at hc
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hc)

/-- **Theorem `\label{inffammod16}`**: for every prime $p \ge 3$, $n, \alpha, \delta \ge 0$,
and $t \in \{1, \dots, p - 1\}$,
$\overline{OPT}_4(8 \cdot 3^{2\alpha} \cdot p^{2\delta + 1}(pn + t) +
2 \cdot 3^{2\alpha} \cdot p^{2(\delta + 1)} + 3^{2\alpha} - 1) \equiv 0 \pmod{16}$. -/
theorem oddOverpartitionMultiCount_four_prime_inffam_mod_sixteen {p : ℕ} (_hp : p.Prime)
    (hp3 : 3 ≤ p) (n α δ t : ℕ) (_ht1 : 1 ≤ t) (_htp : t ≤ p - 1) :
    oddOverpartitionMultiCount 4
      (8 * 3 ^ (2 * α) * p ^ (2 * δ + 1) * (p * n + t) +
        2 * 3 ^ (2 * α) * p ^ (2 * (δ + 1)) + 3 ^ (2 * α) - 1) ≡ 0 [MOD 16] := by
  have h3_pos : 1 ≤ 3 ^ (2 * α) := Nat.one_le_pow (2 * α) 3 (by decide)
  obtain ⟨u, hu⟩ : ∃ u : ℕ, 3 ^ (2 * α) = 2 * u + 1 := by
    have hodd : Odd (3 ^ (2 * α)) := (by decide : Odd 3).pow
    obtain ⟨u, hu⟩ := hodd
    exact ⟨u, hu⟩
  have hp_pos : 1 ≤ p := by omega
  have hp_pow_pos : 1 ≤ p ^ (2 * (δ + 1)) := Nat.one_le_pow _ p hp_pos
  have h3_pow_pos : 1 ≤ 3 ^ (2 * α) * p ^ (2 * (δ + 1)) :=
    Nat.mul_pos h3_pos hp_pow_pos
  set A := 3 ^ (2 * α) * p ^ (2 * δ + 1) * (p * n + t)
  set B := 3 ^ (2 * α) * p ^ (2 * (δ + 1))
  set K := 4 * A + B + u
  have hM_eq : 8 * 3 ^ (2 * α) * p ^ (2 * δ + 1) * (p * n + t) +
      2 * 3 ^ (2 * α) * p ^ (2 * (δ + 1)) + 3 ^ (2 * α) - 1 = 2 * K := by
    have h1 : 8 * 3 ^ (2 * α) * p ^ (2 * δ + 1) * (p * n + t) = 2 * (4 * A) := by
      dsimp only [A]; ring
    have h2 : 2 * 3 ^ (2 * α) * p ^ (2 * (δ + 1)) = 2 * B := by
      dsimp only [B]; ring
    rw [h1, h2, hu]
    dsimp only [K]
    omega
  have hK_pos : 1 ≤ K := by
    have hB : 1 ≤ B := h3_pow_pos
    dsimp only [K]
    omega
  rw [hM_eq]
  exact oddOverpartitionMultiCount_four_two_mul_mod_sixteen hK_pos

/-! ### Section 8: Congruences 1 and 5 and Refutation of `\label{conj2i}` -/

private lemma two_pow_add_two_dvd_choose_mul_two_pow {i j : ℕ} (hj3 : 3 ≤ j) (hji : j ≤ 2 ^ i) :
    2 ^ (i + 2) ∣ (2 ^ i).choose j * 2 ^ j := by
  obtain ⟨v, u, hu, hju⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : j ≠ 0)
  have hu_pos : 0 < u := hu.pos
  have hv_le_j : 2 ^ v ≤ j := by
    rw [hju]
    exact Nat.le_mul_of_pos_right (2 ^ v) hu_pos
  have hvi : v ≤ i := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hv_le_j.trans hji)
  have hi_pos : 1 ≤ 2 ^ i := (by omega : 1 ≤ j).trans hji
  have hbin : j * (2 ^ i).choose j = 2 ^ i * (2 ^ i - 1).choose (j - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (2 ^ i - 1) (j - 1)
    rw [Nat.sub_add_cancel hi_pos, Nat.sub_add_cancel (by omega : 1 ≤ j)] at h1
    linarith
  have hcancel : u * (2 ^ i).choose j = 2 ^ (i - v) * (2 ^ i - 1).choose (j - 1) := by
    have hpow : 2 ^ i = 2 ^ v * 2 ^ (i - v) := by
      rw [← pow_add, Nat.add_sub_of_le hvi]
    refine Nat.mul_left_cancel (Nat.pos_of_ne_zero (pow_ne_zero v (by decide : (2 : ℕ) ≠ 0))) ?_
    calc 2 ^ v * (u * (2 ^ i).choose j)
        = (2 ^ v * u) * (2 ^ i).choose j := by ring
      _ = 2 ^ i * (2 ^ i - 1).choose (j - 1) := by rw [← hju, hbin]
      _ = 2 ^ v * (2 ^ (i - v) * (2 ^ i - 1).choose (j - 1)) := by rw [hpow]; ring
  have hdvd_choose : 2 ^ (i - v) ∣ (2 ^ i).choose j := by
    have hcop : Nat.Coprime (2 ^ (i - v)) u := (Nat.coprime_two_left.mpr hu).pow_left (i - v)
    exact hcop.dvd_of_dvd_mul_left ⟨(2 ^ i - 1).choose (j - 1), hcancel⟩
  have hdvd_prod : 2 ^ (i - v + j) ∣ (2 ^ i).choose j * 2 ^ j := by
    rw [pow_add]
    exact mul_dvd_mul_right hdvd_choose (2 ^ j)
  have hpow_ge : ∀ w : ℕ, 2 ≤ w → w + 2 ≤ 2 ^ w := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base => decide
    | succ w hw ih =>
      rw [pow_succ]
      omega
  have hexp : i + 2 ≤ i - v + j := by
    rcases eq_or_ne v 0 with rfl | hv0
    · omega
    · rcases eq_or_ne v 1 with rfl | hv1
      · have hu3 : 3 ≤ u := by
          rcases hu with ⟨t, rfl⟩
          omega
        omega
      · have := hpow_ge v (by omega)
        omega
  exact (Nat.pow_dvd_pow 2 hexp).trans hdvd_prod

private lemma choose_two_pow_two_mul_four_modEq {i : ℕ} (hi : 1 ≤ i) :
    (2 ^ i).choose 2 * 2 ^ 2 ≡ 2 ^ (i + 1) [MOD 2 ^ (i + 2)] := by
  have h2 : (2 ^ i).choose 2 * 2 = 2 ^ i * (2 ^ i - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (2 ^ i)).two_dvd
  have h4 : (2 ^ i).choose 2 * 2 ^ 2 = 2 ^ (i + 1) * (2 ^ i - 1) := by
    calc (2 ^ i).choose 2 * 2 ^ 2
        = ((2 ^ i).choose 2 * 2) * 2 := by ring
      _ = (2 ^ i * (2 ^ i - 1)) * 2 := by rw [h2]
      _ = 2 ^ (i + 1) * (2 ^ i - 1) := by rw [pow_succ]; ring
  have hdvd2 : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega : i ≠ 0)
  obtain ⟨q, hq⟩ := hdvd2
  have h1_le : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  rw [h4, Nat.modEq_iff_dvd]
  refine ⟨1 - (q : ℤ), ?_⟩
  have hq_cast : ((2 ^ i : ℕ) : ℤ) = 2 * (q : ℤ) := by
    rw [hq]
    push_cast
    rfl
  have hcast_sub : (((2 ^ i - 1 : ℕ) : ℤ)) = 2 * (q : ℤ) - 1 := by
    rw [Nat.cast_sub h1_le, hq_cast, Nat.cast_one]
  push_cast
  rw [hcast_sub, show i + 2 = i + 1 + 1 by ring, pow_succ (2 : ℤ) (i + 1)]
  ring

private lemma coeff_geometric_odd_and_sq {R : Type*} [CommRing R] (m : ℕ) :
    let y : R⟦X⟧ := (X : R⟦X⟧) ^ (2 * m + 1) * Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * m + 1))
    ∀ d : ℕ, d ≠ 0 →
      (y + y ^ 2).coeff d = if (2 * m + 1) ∣ d then ((d / (2 * m + 1) : ℕ) : R) else 0 := by
  intro y d hd0
  set k := 2 * m + 1
  have hk_pos : 1 ≤ k := by omega
  have hu : IsUnit ((1 : R⟦X⟧) - X ^ k) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [k])
  have huy : ((1 : R⟦X⟧) - X ^ k) * y = X ^ k := by
    calc ((1 : R⟦X⟧) - X ^ k) * y
        = (((1 : R⟦X⟧) - X ^ k) * Ring.inverse ((1 : R⟦X⟧) - X ^ k)) * X ^ k := by
            dsimp only [y]; ring
      _ = X ^ k := by rw [Ring.mul_inverse_cancel _ hu, one_mul]
  let s₁ : R⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else if k ∣ n then (1 : R) else 0
  let s₂ : R⟦X⟧ :=
    PowerSeries.mk fun n ↦ if n = 0 then 0 else if k ∣ n then ((n / k - 1 : ℕ) : R) else 0
  have hs₁_eq : y = s₁ := by
    refine hu.mul_left_cancel ?_
    rw [huy]
    ext n
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    dsimp only [s₁]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · have hnot_le : ¬ k ≤ n := by omega
      have hne_k : n ≠ k := by omega
      by_cases hn0 : n = 0
      · subst hn0; simp [hnot_le, hne_k]
      · have hnot : ¬ k ∣ n := fun h ↦ hnot_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
        simp [hnot_le, hne_k, hn0, hnot]
    · simp [show k ≠ 0 by omega]
    · have hn0 : n ≠ 0 := by omega
      have hsub0 : n - k ≠ 0 := by omega
      have hle : k ≤ n := by omega
      have hne : n ≠ k := by omega
      by_cases hdiv : k ∣ n
      · have hdiv' : k ∣ n - k := (Nat.dvd_sub_iff_left hle (dvd_refl k)).mpr hdiv
        simp [hle, hn0, hsub0, hne, hdiv, hdiv']
      · have hdiv' : ¬ k ∣ n - k := fun h ↦ hdiv ((Nat.dvd_sub_iff_left hle (dvd_refl k)).mp h)
        simp [hle, hn0, hsub0, hne, hdiv, hdiv']
  have hs₂_eq : y ^ 2 = s₂ := by
    refine hu.mul_left_cancel ?_
    have huy2 : ((1 : R⟦X⟧) - X ^ k) * y ^ 2 = X ^ k * s₁ := by
      calc ((1 : R⟦X⟧) - X ^ k) * y ^ 2
          = (((1 : R⟦X⟧) - X ^ k) * y) * y := by ring
        _ = X ^ k * s₁ := by rw [huy, hs₁_eq]
    rw [huy2]
    ext n
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow_mul']
    dsimp only [s₁, s₂]
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · have hnot_le : ¬ k ≤ n := by omega
      by_cases hn0 : n = 0
      · subst hn0; simp [hnot_le]
      · have hnot : ¬ k ∣ n := fun h ↦ hnot_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
        simp [hnot_le, hn0, hnot]
    · simp [show k ≠ 0 by omega, Nat.div_self hk_pos]
    · have hn0 : n ≠ 0 := by omega
      have hsub0 : n - k ≠ 0 := by omega
      have hle : k ≤ n := by omega
      by_cases hdiv : k ∣ n
      · have hdiv' : k ∣ n - k := (Nat.dvd_sub_iff_left hle (dvd_refl k)).mpr hdiv
        simp only [PowerSeries.coeff_mk, ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hsub0),
          ite_eq_left_iff.mpr (fun h ↦ absurd hdiv h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hdiv' h)]
        have hdiv_step : n / k = (n - k) / k + 1 := Nat.div_eq_sub_div hk_pos hle
        have hq_pos : 1 ≤ (n - k) / k :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hsub0) hdiv') hk_pos
        rw [hdiv_step, Nat.add_sub_cancel]
        have hcast : (((n - k) / k : ℕ) : R) = (((n - k) / k - 1 + 1 : ℕ) : R) := by
          rw [Nat.sub_add_cancel hq_pos]
        rw [hcast, Nat.cast_add, Nat.cast_one]
        ring
      · have hdiv' : ¬ k ∣ n - k := fun h ↦ hdiv ((Nat.dvd_sub_iff_left hle (dvd_refl k)).mp h)
        simp [hle, hn0, hsub0, hdiv, hdiv']
  rw [map_add, hs₂_eq, hs₁_eq]
  dsimp only [s₁, s₂]
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)]
  by_cases hdiv : k ∣ d
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiv h), ite_eq_left_iff.mpr (fun h ↦ absurd hdiv h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hdiv h)]
    have hq_pos : 1 ≤ d / k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdiv) hk_pos
    have hcast : ((d / k : ℕ) : R) = ((1 + (d / k - 1) : ℕ) : R) := by
      rw [Nat.add_sub_cancel' hq_pos]
    rw [hcast, Nat.cast_add, Nat.cast_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv), add_zero]

private lemma two_dvd_sum_divisors_eight_mul_add_five (n : ℕ) :
    2 ∣ ∑ k ∈ (8 * n + 5).divisors, k := by
  set d := 8 * n + 5
  have hd0 : d ≠ 0 := by omega
  have hd_odd : d % 2 = 1 := by omega
  have hnot_sq : ¬ IsSquare d := by
    rintro ⟨m, hm⟩
    have hm8 : d % 8 = (m * m) % 8 := by rw [hm]
    have hmod8 : (m * m) % 8 ∈ ({0, 1, 4} : Finset ℕ) := by
      have h := Nat.mod_lt m (by decide : 0 < 8)
      interval_cases h8 : m % 8 <;> simp [Nat.mul_mod, h8]
    simp only [d, Finset.mem_insert, Finset.mem_singleton] at hm8 hmod8
    omega
  have hsum_z2 : (∑ k ∈ d.divisors, (k : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun k _ ↦ d / k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk_dvd : k ∣ d := Nat.dvd_of_mem_divisors hk
      have hprod : k * (d / k) = d := Nat.mul_div_cancel' hk_dvd
      have hk_odd : k % 2 = 1 := by
        by_contra h
        rw [← hprod, Nat.mul_mod, show k % 2 = 0 by omega, zero_mul, Nat.zero_mod] at hd_odd
        omega
      have hq_odd : (d / k) % 2 = 1 := by
        by_contra h
        rw [← hprod, Nat.mul_mod, show (d / k) % 2 = 0 by omega, mul_zero, Nat.zero_mod] at hd_odd
        omega
      have hk2 : (k : ZMod 2) = 1 := by
        rw [← Nat.mod_add_div k 2, hk_odd]
        push_cast
        simp [show (2 : ZMod 2) = 0 by decide]
      have hq2 : ((d / k : ℕ) : ZMod 2) = 1 := by
        rw [← Nat.mod_add_div (d / k) 2, hq_odd]
        push_cast
        simp [show (2 : ZMod 2) = 0 by decide]
      rw [hk2, hq2]
      decide
    · intro k hk _ heq
      have hk_dvd : k ∣ d := Nat.dvd_of_mem_divisors hk
      refine hnot_sq ⟨k, ?_⟩
      calc d = k * (d / k) := (Nat.mul_div_cancel' hk_dvd).symm
        _ = k * k := by rw [heq]
    · intro k hk
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), hd0⟩
    · intro k hk
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hk) hd0
  rw [← Nat.cast_sum] at hsum_z2
  exact (ZMod.natCast_eq_zero_iff _ _).mp hsum_z2

/-- **First congruence of `\label{conj2i}` (Section 8, Remark)**: for all $i \ge 1$,
$r \in \mathbb{N}$ (in particular odd $r$), and $n \in \mathbb{N}$,
$\overline{OPT}_{2^i r}(8n + 1) \equiv 0 \pmod{2^{i + 1}}$. -/
theorem oddOverpartitionMultiCount_two_pow_mul_eight_mul_add_one (i r n : ℕ) :
    oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 1) ≡ 0 [MOD 2 ^ (i + 1)] :=
  oddOverpartitionMultiCount_two_pow_mul_modEq_zero i r (8 * n + 1) (by omega)

/-- **Fifth congruence of `\label{conj2i}` (Section 8, Remark)**: for all $i \ge 1$, odd $r$,
and $n \in \mathbb{N}$, $\overline{OPT}_{2^i r}(8n + 5) \equiv 0 \pmod{2^{i + 2}}$. -/
theorem oddOverpartitionMultiCount_two_pow_mul_eight_mul_add_five {i r : ℕ} (hi : 1 ≤ i)
    (hr : Odd r) (n : ℕ) :
    oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 5) ≡ 0 [MOD 2 ^ (i + 2)] := by
  let R := ZMod (2 ^ (i + 2))
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h2_sq : ((2 ^ (i + 1) : R⟦X⟧)) ^ 2 = 0 := by
    have hdvd : 2 ^ (i + 2) ∣ 2 ^ (i + 1) * 2 ^ (i + 1) := by
      rw [← pow_add]
      exact Nat.pow_dvd_pow 2 (by omega)
    have h0 : (((2 ^ (i + 1) * 2 ^ (i + 1) : ℕ)) : R⟦X⟧) = 0 := by
      rw [← map_natCast (PowerSeries.C : R →+* R⟦X⟧), (ZMod.natCast_eq_zero_iff _ _).mpr hdvd,
        map_zero]
    simpa [pow_two] using h0
  let y : ℕ → R⟦X⟧ := fun m ↦
    (X : R⟦X⟧) ^ (2 * m + 1) * Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * m + 1))
  have hterm : ∀ m : ℕ,
      (((1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
        Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * m + 1))) ^ (2 ^ i)) =
      1 + (2 ^ (i + 1) : R⟦X⟧) * (y m + y m ^ 2) := by
    intro m
    have hu : IsUnit ((1 : R⟦X⟧) - X ^ (2 * m + 1)) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    have hsplit : (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
        Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * m + 1)) = 1 + 2 * y m := by
      have h1 : ((1 : R⟦X⟧) - X ^ (2 * m + 1)) *
          Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * m + 1)) = 1 := Ring.mul_inverse_cancel _ hu
      calc (1 + (X : R⟦X⟧) ^ (2 * m + 1)) * Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * m + 1))
          = (((1 : R⟦X⟧) - X ^ (2 * m + 1)) + 2 * X ^ (2 * m + 1)) *
              Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * m + 1)) := by ring
        _ = ((1 : R⟦X⟧) - X ^ (2 * m + 1)) *
              Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * m + 1)) + 2 * y m := by dsimp only [y]; ring
        _ = 1 + 2 * y m := by rw [h1]
    rw [hsplit, add_comm (1 : R⟦X⟧) (2 * y m), add_pow]
    have h2i_ge2 : 2 ≤ 2 ^ i := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hi
    have h2i_ge : 3 ≤ 2 ^ i + 1 := by omega
    have hsum : ∑ j ∈ Finset.range (2 ^ i + 1),
        (2 * y m) ^ j * (1 : R⟦X⟧) ^ (2 ^ i - j) * ((2 ^ i).choose j : R⟦X⟧) =
        ∑ j ∈ Finset.range 3,
          (2 * y m) ^ j * (1 : R⟦X⟧) ^ (2 ^ i - j) * ((2 ^ i).choose j : R⟦X⟧) := by
      refine (Finset.sum_subset (Finset.range_mono h2i_ge) ?_).symm
      intro j hj hnot
      rw [Finset.mem_range] at hj hnot
      have hdvd := two_pow_add_two_dvd_choose_mul_two_pow (by omega) (Nat.lt_succ_iff.mp hj)
      have hcast : (((2 ^ i).choose j * 2 ^ j : ℕ) : R⟦X⟧) = 0 := by
        rw [← map_natCast (PowerSeries.C : R →+* R⟦X⟧), (ZMod.natCast_eq_zero_iff _ _).mpr hdvd,
          map_zero]
      calc (2 * y m) ^ j * (1 : R⟦X⟧) ^ (2 ^ i - j) * ((2 ^ i).choose j : R⟦X⟧)
          = (((2 ^ i).choose j * 2 ^ j : ℕ) : R⟦X⟧) * y m ^ j := by push_cast; ring
        _ = 0 := by rw [hcast, zero_mul]
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    have h2cast : (((2 ^ i).choose 2 * 2 ^ 2 : ℕ) : R⟦X⟧) = (2 ^ (i + 1) : R⟦X⟧) := by
      rw [show (2 ^ (i + 1) : R⟦X⟧) = (((2 ^ (i + 1) : ℕ)) : R⟦X⟧) by push_cast; rfl,
        ← map_natCast (PowerSeries.C : R →+* R⟦X⟧),
        ← map_natCast (PowerSeries.C : R →+* R⟦X⟧),
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (choose_two_pow_two_mul_four_modEq hi)]
    calc (1 : R⟦X⟧) + 2 * y m * ((2 ^ i : ℕ) : R⟦X⟧) +
          (2 * y m) ^ 2 * ((2 ^ i).choose 2 : R⟦X⟧)
        = 1 + ((2 ^ i * 2 : ℕ) : R⟦X⟧) * y m +
            (((2 ^ i).choose 2 * 2 ^ 2 : ℕ) : R⟦X⟧) * y m ^ 2 := by push_cast; ring
      _ = 1 + (2 ^ (i + 1) : R⟦X⟧) * (y m + y m ^ 2) := by
            rw [← pow_succ, h2cast]; push_cast; ring
  have hfin_prod : ∀ N : ℕ,
      (∏ m ∈ Finset.range N, (1 + (2 ^ (i + 1) : R⟦X⟧) * (y m + y m ^ 2))) =
        1 + (2 ^ (i + 1) : R⟦X⟧) * ∑ m ∈ Finset.range N, (y m + y m ^ 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, ih]
      calc (1 + (2 ^ (i + 1) : R⟦X⟧) * ∑ m ∈ Finset.range N, (y m + y m ^ 2)) *
            (1 + (2 ^ (i + 1) : R⟦X⟧) * (y N + y N ^ 2))
          = 1 + (2 ^ (i + 1) : R⟦X⟧) *
              ((∑ m ∈ Finset.range N, (y m + y m ^ 2)) + (y N + y N ^ 2)) +
              ((2 ^ (i + 1) : R⟦X⟧)) ^ 2 *
                ((∑ m ∈ Finset.range N, (y m + y m ^ 2)) * (y N + y N ^ 2)) := by ring
        _ = 1 + (2 ^ (i + 1) : R⟦X⟧) *
              ((∑ m ∈ Finset.range N, (y m + y m ^ 2)) + (y N + y N ^ 2)) := by
              rw [h2_sq, zero_mul, add_zero]
  have hy_zero : ∀ m d : ℕ, d < 2 * m + 1 → (y m + y m ^ 2).coeff d = 0 := by
    intro m d hdm
    rw [map_add]
    have h1 : (y m).coeff d = 0 := by
      dsimp only [y]
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
    have h2 : (y m ^ 2).coeff d = 0 := by
      have hy2 : y m ^ 2 = (X : R⟦X⟧) ^ (2 * (2 * m + 1)) *
          Ring.inverse ((1 : R⟦X⟧) - X ^ (2 * m + 1)) ^ 2 := by
        dsimp only [y]; ring
      rw [hy2, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
    rw [h1, h2, add_zero]
  let Z : R⟦X⟧ := PowerSeries.mk fun d ↦
    (∑ m ∈ Finset.range (d + 1), (y m + y m ^ 2)).coeff d
  have hZ_step : ∀ d N : ℕ, d + 1 ≤ N →
      (∑ m ∈ Finset.range N, (y m + y m ^ 2)).coeff d = Z.coeff d := by
    intro d N hN
    induction N, hN using Nat.le_induction with
    | base =>
      dsimp only [Z]
      rw [PowerSeries.coeff_mk]
    | succ M hM ih =>
      rw [Finset.sum_range_succ, map_add, ih, hy_zero M d (by omega), add_zero]
  have hL_tendsto : Filter.Tendsto
      (fun N ↦ ∏ m ∈ Finset.range N,
        ((1 + (X : R⟦X⟧) ^ (2 * m + 1)) * Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * m + 1))) ^ (2 ^ i))
      Filter.atTop (nhds (oddOverpartitionMultiSeries R (2 ^ i))) :=
    (hasProd_oddOverpartitionMultiSeries R (2 ^ i)).tendsto_prod_nat
  have hR_tendsto : Filter.Tendsto
      (fun N ↦ ∏ m ∈ Finset.range N, (1 + (2 ^ (i + 1) : R⟦X⟧) * (y m + y m ^ 2)))
      Filter.atTop (nhds (1 + (2 ^ (i + 1) : R⟦X⟧) * Z)) := by
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    refine tendsto_atTop_of_eventually_const (i₀ := d + 1) fun N hN ↦ ?_
    have hc2 : (2 ^ (i + 1) : R⟦X⟧) = PowerSeries.C ((2 : R) ^ (i + 1)) := by
      rw [map_pow, map_ofNat]
    rw [hfin_prod, map_add, map_add]
    congr 1
    rw [hc2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hZ_step d N hN]
  have h2i : oddOverpartitionMultiSeries R (2 ^ i) = 1 + (2 ^ (i + 1) : R⟦X⟧) * Z := by
    simp_rw [hterm] at hL_tendsto
    exact tendsto_nhds_unique hL_tendsto hR_tendsto
  set d := 8 * n + 5
  have hd0 : d ≠ 0 := by omega
  have hd_odd : d % 2 = 1 := by omega
  have hZ_d : Z.coeff d = ((∑ k ∈ d.divisors, k : ℕ) : R) := by
    dsimp only [Z]
    rw [PowerSeries.coeff_mk]
    have hcoeff_sum : (∑ m ∈ Finset.range (d + 1), (y m + y m ^ 2)).coeff d =
        ∑ m ∈ Finset.range (d + 1),
          if (2 * m + 1) ∣ d then ((d / (2 * m + 1) : ℕ) : R) else 0 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      exact coeff_geometric_odd_and_sq (R := R) m d hd0
    rw [hcoeff_sum, ← Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_bij (fun m _ ↦ d / (2 * m + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm.2, hd0⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_filter] at hm₁ hm₂
      have h1 := Nat.div_div_self hm₁.2 hd0
      have h2 := Nat.div_div_self hm₂.2 hd0
      rw [heq, h2] at h1
      omega
    · intro k hk
      have hk_dvd : k ∣ d := Nat.dvd_of_mem_divisors hk
      have hq_dvd : (d / k) ∣ d := Nat.div_dvd_of_dvd hk_dvd
      have hprod : (d / k) * k = d := Nat.div_mul_cancel hk_dvd
      obtain ⟨u, hu⟩ : ∃ u : ℕ, d / k = 2 * u + 1 := by
        have hq_odd : (d / k) % 2 = 1 := by
          by_contra h
          rw [← hprod, Nat.mul_mod, show (d / k) % 2 = 0 by omega, zero_mul, Nat.zero_mod] at hd_odd
          omega
        have hq_pos : 1 ≤ d / k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hk_dvd)
          (Nat.pos_of_ne_zero (by rintro rfl; simp [hd0] at hk_dvd))
        exact ⟨(d / k - 1) / 2, by omega⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
      · have hle : d / k ≤ d := Nat.div_le_self d k
        omega
      · rw [← hu]
        exact hq_dvd
      · rw [← hu]
        exact Nat.div_div_self hk_dvd hd0
    · intro m _
      rfl
  have h2_Z : (2 ^ (i + 1) : R) * Z.coeff d = 0 := by
    rw [hZ_d, show (2 ^ (i + 1) : R) = (((2 ^ (i + 1) : ℕ)) : R) by push_cast; rfl,
      ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    obtain ⟨q, hq⟩ := two_dvd_sum_divisors_eight_mul_add_five n
    refine ⟨q, ?_⟩
    rw [hq, ← mul_assoc, ← pow_succ]
  have hr_pow : oddOverpartitionMultiSeries R (2 ^ i * r) =
      1 + (r : R⟦X⟧) * (2 ^ (i + 1) : R⟦X⟧) * Z := by
    rw [oddOverpartitionMultiSeries_eq_pow, pow_mul, ← oddOverpartitionMultiSeries_eq_pow, h2i,
      add_comm (1 : R⟦X⟧), add_pow]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hr2 : 2 ≤ r + 1 := by omega
      have hsum : ∑ j ∈ Finset.range (r + 1),
          ((2 ^ (i + 1) : R⟦X⟧) * Z) ^ j * (1 : R⟦X⟧) ^ (r - j) * (r.choose j : R⟦X⟧) =
          ∑ j ∈ Finset.range 2,
            ((2 ^ (i + 1) : R⟦X⟧) * Z) ^ j * (1 : R⟦X⟧) ^ (r - j) * (r.choose j : R⟦X⟧) := by
        refine (Finset.sum_subset (Finset.range_mono hr2) ?_).symm
        intro j hj hnot
        rw [Finset.mem_range] at hj hnot
        have hj2 : 2 ≤ j := by omega
        have hj_eq : j = 2 + (j - 2) := (Nat.add_sub_of_le hj2).symm
        have hpow_zero : ((2 ^ (i + 1) : R⟦X⟧) * Z) ^ j = 0 := by
          rw [mul_pow, hj_eq, pow_add _ 2 (j - 2), h2_sq, zero_mul, zero_mul]
        rw [hpow_zero, zero_mul, zero_mul]
      rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
        pow_one, Nat.choose_one_right]
      ring
  have hc := congrArg (PowerSeries.coeff d) hr_pow
  have hc2 : (2 ^ (i + 1) : R⟦X⟧) = PowerSeries.C ((2 : R) ^ (i + 1)) := by
    rw [map_pow, map_ofNat]
  rw [coeff_oddOverpartitionMultiSeries, map_add, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), zero_add, mul_assoc, PowerSeries.coeff_natCast_mul,
    hc2, PowerSeries.coeff_C_mul, h2_Z, mul_zero] at hc
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hc)

/-- Statement of Conjecture 8.3 (`\label{conj2i}`, `main.tex:906–917`) for overpartition
$(2^i r)$-tuples with odd parts. -/
def ConjectureConj2iStatement : Prop :=
  ∀ i r n : ℕ, 1 ≤ i → Odd r →
    oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 1) ≡ 0 [MOD 2 ^ (i + 1)] ∧
    oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 2) ≡ 0 [MOD 2 ^ (2 * i + 1)] ∧
    oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 3) ≡ 0 [MOD 2 ^ (i + 3)] ∧
    oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 4) ≡ 0 [MOD 2 ^ (2 * i + 4)] ∧
    oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 5) ≡ 0 [MOD 2 ^ (i + 2)] ∧
    oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 6) ≡ 0 [MOD 2 ^ (2 * i + 3)] ∧
    oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 7) ≡ 0 [MOD 2 ^ (i + 4)]

/-- Definitional unfolding of `Papers.arxiv_2312_12011.ConjectureConj2iStatement`. -/
theorem conjectureConj2iStatement_def :
    ConjectureConj2iStatement =
      ∀ i r n : ℕ, 1 ≤ i → Odd r →
        oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 1) ≡ 0 [MOD 2 ^ (i + 1)] ∧
        oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 2) ≡ 0 [MOD 2 ^ (2 * i + 1)] ∧
        oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 3) ≡ 0 [MOD 2 ^ (i + 3)] ∧
        oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 4) ≡ 0 [MOD 2 ^ (2 * i + 4)] ∧
        oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 5) ≡ 0 [MOD 2 ^ (i + 2)] ∧
        oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 6) ≡ 0 [MOD 2 ^ (2 * i + 3)] ∧
        oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 7) ≡ 0 [MOD 2 ^ (i + 4)] := rfl

/-- Non-vacuity witness showing the hypotheses $1 \le i$ and `Odd r` of `\label{conj2i}` are
jointly satisfiable (`i = 1, r = 1, n = 0`). -/
theorem conjecture_conj2i_nonvacuity : ∃ i r : ℕ, ∃ _ : ℕ, 1 ≤ i ∧ Odd r :=
  ⟨1, 1, 0, le_rfl, odd_one⟩

/-- Refutation of the fourth congruence of `\label{conj2i}` (`main.tex:912`) at
$i = 1, r = 1, n = 0$, where $\overline{OPT}_2(4) = 32 \not\equiv 0 \pmod{64}$. -/
theorem not_conjecture_conj2i_fourth :
    ¬ (∀ i r n : ℕ, 1 ≤ i → Odd r →
      oddOverpartitionMultiCount (2 ^ i * r) (8 * n + 4) ≡ 0 [MOD 2 ^ (2 * i + 4)]) := by
  intro h
  have h1 := h 1 1 0 le_rfl odd_one
  rw [pow_one, mul_one, mul_zero, zero_add, oddOverpartitionMultiCount_two_four] at h1
  exact (by decide : ¬ (32 ≡ 0 [MOD 2 ^ (2 * 1 + 4)])) h1

/-- Disproof of Conjecture 8.3 (`\label{conj2i}`, `main.tex:906–917`) via the counterexample
$i = 1, r = 1, n = 0$. -/
theorem not_conjecture_conj2i : ¬ ConjectureConj2iStatement := by
  intro h
  exact not_conjecture_conj2i_fourth fun i r n hi hr ↦ (h i r n hi hr).2.2.2.1

end Papers.arxiv_2312_12011
