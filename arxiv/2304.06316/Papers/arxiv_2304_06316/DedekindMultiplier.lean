module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2304_06316.Defs

import PaperLib.NumberTheory.GaussSum.DedekindReciprocity
import PaperLib.NumberTheory.GaussSum.HigherDedekindSum
import PaperLib.NumberTheory.GaussSum.JacobiGaussSum
import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity

/-!
# Rademacher–Whiteman–Andrews Jacobi-Symbol Evaluation of the Dedekind Multiplier

This module proves the unified Rademacher–Whiteman–Andrews Jacobi-symbol evaluation of the Dedekind
root of unity `Papers.«arxiv-2304.06316».dedekindOmega` and its $k$-th power (`main.tex:458–465` of
`main.tex`, `arXiv:2304.06316v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».dedekindOmega_eq_jacobiSym_mul_exp`
- `Papers.«arxiv-2304.06316».dedekindOmega_pow_eq_jacobiSym_pow_mul_exp`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Proof of `\label{bound}` (`L456–465`):
    `Papers.«arxiv-2304.06316».dedekindOmega_eq_jacobiSym_mul_exp`,
    `Papers.«arxiv-2304.06316».dedekindOmega_pow_eq_jacobiSym_pow_mul_exp`.

## Formalization notes

See `README.md#formalization-notes` regarding the conjugate sign of $k$ in `\eqref{asym-form-1}`
and `\eqref{asym-form-2}`.
-/

public section

namespace Papers.arxiv_2304_06316

open Complex Finset
open scoped BigOperators Real

/-! ### 1. Rademacher–Whiteman–Andrews Jacobi-Symbol Evaluation of `dedekindOmega` -/

private lemma twentyFour_dvd_sq_sub_one_of_coprime_six {u : ℕ} (hcop : Nat.Coprime u 6) :
    (24 : ℤ) ∣ (u : ℤ) ^ 2 - 1 := by
  have hu2 : u % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp
    (hcop.coprime_dvd_right (by decide : 2 ∣ 6)))
  have hu3 : u % 3 ≠ 0 := fun h0 ↦ by
    have hd3 : 3 ∣ u := Nat.dvd_of_mod_eq_zero h0
    exact absurd (Nat.dvd_gcd hd3 (by decide : 3 ∣ 6)) (by rw [hcop.gcd_eq_one]; decide)
  set q : ℤ := (u : ℤ) / 12
  set r : ℤ := (u : ℤ) % 12
  have hu_eq : (u : ℤ) = 12 * q + r := by omega
  have hr_cases : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 := by omega
  rw [hu_eq]
  rcases hr_cases with hr | hr | hr | hr <;> rw [hr]
  · exact ⟨6 * q ^ 2 + q, by ring⟩
  · exact ⟨6 * q ^ 2 + 5 * q + 1, by ring⟩
  · exact ⟨6 * q ^ 2 + 7 * q + 2, by ring⟩
  · exact ⟨6 * q ^ 2 + 11 * q + 5, by ring⟩

private lemma two_mul_sq_mul_dedekindSum_eq_int {u : ℕ} (hu_odd : Odd u) {p : ℤ}
    (hpu : Nat.Coprime p.natAbs u) :
    ∃ A : ℤ, 2 * (u : ℚ) ^ 2 * GaussSum.dedekindSum p (u : ℤ) = (A : ℚ) := by
  have hu_pos : 0 < u := hu_odd.pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hu_pos) with rfl | hu_gt1
  · exact ⟨0, by simp⟩
  have huQ : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  have huZ : (u : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  let termZ : ℕ → ℤ := fun k ↦ (2 * (k : ℤ) - (u : ℤ)) * (2 * ((p * (k : ℤ)) % (u : ℤ)) - (u : ℤ))
  have hsum : 4 * (u : ℚ) ^ 2 * GaussSum.dedekindSum p (u : ℤ) =
      ((∑ k ∈ Finset.Ico 1 u, termZ k : ℤ) : ℚ) := by
    have hsplit : Finset.range u = insert 0 (Finset.Ico 1 u) := by
      ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [GaussSum.dedekindSum_def, Int.natAbs_natCast, hsplit,
      sum_insert (by simp), Nat.cast_zero, zero_div, mul_zero, zero_div,
      Rat.periodicBernoulli_one_of_fract_eq_zero (by simp), zero_mul, zero_add, mul_sum,
      Int.cast_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_mem := mem_Ico.mp hk
    have hk_div_nn : (0 : ℚ) ≤ (k : ℚ) / (u : ℚ) := by positivity
    have hk_div_lt : (k : ℚ) / (u : ℚ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr hu_pos)).mpr (Nat.cast_lt.mpr hk_mem.2)
    have hfk : Int.fract ((k : ℚ) / (u : ℚ)) = (k : ℚ) / (u : ℚ) :=
      Int.fract_eq_self.mpr ⟨hk_div_nn, hk_div_lt⟩
    have hfk_ne : Int.fract ((k : ℚ) / (u : ℚ)) ≠ 0 := by
      rw [hfk]; exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) huQ
    have hb1 : Rat.periodicBernoulli 1 ((k : ℚ) / (u : ℚ)) = (k : ℚ) / (u : ℚ) - 1 / 2 := by
      rw [Rat.periodicBernoulli_one, ite_eq_right hfk_ne, hfk]
    set rk : ℤ := (p * (k : ℤ)) % (u : ℤ)
    have hrk_nn : 0 ≤ rk := Int.emod_nonneg _ huZ
    have hrk_lt : rk < (u : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hu_pos)
    have hrk_ne0 : rk ≠ 0 := by
      intro h0
      have hdvdZ : (u : ℤ) ∣ p * (k : ℤ) := Int.dvd_of_emod_eq_zero h0
      have hdvdN : u ∣ p.natAbs * k := by
        have h1 := Int.ofNat_dvd_left.mp hdvdZ
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact absurd (Nat.le_of_dvd (by omega) (hpu.symm.dvd_of_dvd_mul_left hdvdN)) (by omega)
    have hpk_eq : (p : ℚ) * (k : ℚ) / (u : ℚ) =
        (rk : ℚ) / (u : ℚ) + (((p * (k : ℤ)) / (u : ℤ) : ℤ) : ℚ) := by
      have hdiv := Int.emod_add_mul_ediv (p * (k : ℤ)) (u : ℤ)
      have hdivQ : (p : ℚ) * (k : ℚ) =
          (rk : ℚ) + (u : ℚ) * (((p * (k : ℤ)) / (u : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast hdiv.symm
      rw [hdivQ]; field_simp
    have hrk_div_nn : (0 : ℚ) ≤ (rk : ℚ) / (u : ℚ) :=
      div_nonneg (by exact_mod_cast hrk_nn) (Nat.cast_nonneg u)
    have hrk_div_lt : (rk : ℚ) / (u : ℚ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr hu_pos)).mpr (by exact_mod_cast hrk_lt)
    have hfrk : Int.fract ((rk : ℚ) / (u : ℚ)) = (rk : ℚ) / (u : ℚ) :=
      Int.fract_eq_self.mpr ⟨hrk_div_nn, hrk_div_lt⟩
    have hfrk_ne : Int.fract ((rk : ℚ) / (u : ℚ)) ≠ 0 := by
      rw [hfrk]; exact div_ne_zero (Int.cast_ne_zero.mpr hrk_ne0) huQ
    have hb2 : Rat.periodicBernoulli 1 ((p : ℚ) * (k : ℚ) / (u : ℚ)) =
        (rk : ℚ) / (u : ℚ) - 1 / 2 := by
      rw [hpk_eq, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_one,
        ite_eq_right hfrk_ne, hfrk]
    rw [hb1, hb2]
    dsimp only [termZ]
    push_cast
    field_simp
    ring
  have heven_sum : (2 : ℤ) ∣ ∑ k ∈ Finset.Ico 1 u, termZ k := by
    have hmod2 : ∀ k ∈ Finset.Ico 1 u, termZ k % 2 = 1 := fun k _ ↦ by
      obtain ⟨m, rfl⟩ := hu_odd
      dsimp only [termZ]
      have h1 : (2 * (k : ℤ) - ((2 * m + 1 : ℕ) : ℤ)) % 2 = 1 := by omega
      have h2 : (2 * ((p * (k : ℤ)) % ((2 * m + 1 : ℕ) : ℤ)) - ((2 * m + 1 : ℕ) : ℤ)) % 2 = 1 := by
        omega
      rw [Int.mul_emod, h1, h2]; rfl
    have hsum_mod : (∑ k ∈ Finset.Ico 1 u, termZ k) % 2 =
        (∑ k ∈ Finset.Ico 1 u, (termZ k % 2)) % 2 := by
      induction (Finset.Ico 1 u) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha]; omega
    rw [Int.dvd_iff_emod_eq_zero, hsum_mod, sum_congr rfl hmod2, sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one]
    obtain ⟨m, rfl⟩ := hu_odd
    omega
  obtain ⟨A, hA⟩ := heven_sum
  refine ⟨A, ?_⟩
  have hAQ : ((∑ k ∈ Finset.Ico 1 u, termZ k : ℤ) : ℚ) = 2 * (A : ℚ) := by exact_mod_cast hA
  linarith

private lemma exists_two_mul_mul_dedekindSum_modEq {u : ℕ} (hcop6 : Nat.Coprime u 6)
    {p d : ℤ} (hpd : p * d ≡ 1 [ZMOD (u : ℤ)]) :
    ∃ Z : ℤ, 2 * (u : ℚ) * GaussSum.dedekindSum p (u : ℤ) = (Z : ℚ) ∧
      6 * Z ≡ p + d [ZMOD (u : ℤ)] := by
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop6; omega
  have hu_odd : Odd u :=
    Nat.coprime_two_right.mp (hcop6.coprime_dvd_right (by decide : 2 ∣ 6))
  have hpu : Nat.Coprime p.natAbs u := by
    obtain ⟨t, ht⟩ := hpd.symm.dvd
    simpa using (Int.isCoprime_iff_nat_coprime (a := p) (b := (u : ℤ))).mp ⟨d, -t, by linarith⟩
  obtain ⟨A, hA⟩ := two_mul_sq_mul_dedekindSum_eq_int hu_odd hpu
  obtain ⟨m, hm⟩ := GaussSum.exists_intCast_eq_twelve_mul_dedekindSum_sub_div hu_pos hpd
  have huQ : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  have hm' : 12 * (u : ℚ) * GaussSum.dedekindSum p (u : ℤ) =
      ((p + d + m * (u : ℤ) : ℤ) : ℚ) := by
    have := congrArg (· * (u : ℚ)) hm
    push_cast at this ⊢
    field_simp at this
    linarith
  obtain ⟨x, y, hxy⟩ : IsCoprime (u : ℤ) 6 := by
    simpa using hcop6.isCoprime
  let Z : ℤ := x * A + y * (p + d + m * (u : ℤ))
  have hZ : 2 * (u : ℚ) * GaussSum.dedekindSum p (u : ℤ) = (Z : ℚ) := by
    have hxyQ : (x : ℚ) * (u : ℚ) + (y : ℚ) * 6 = 1 := by exact_mod_cast hxy
    calc 2 * (u : ℚ) * GaussSum.dedekindSum p (u : ℤ)
        = ((x : ℚ) * (u : ℚ) + (y : ℚ) * 6) *
            (2 * (u : ℚ) * GaussSum.dedekindSum p (u : ℤ)) := by rw [hxyQ, one_mul]
      _ = (x : ℚ) * (2 * (u : ℚ) ^ 2 * GaussSum.dedekindSum p (u : ℤ)) +
            (y : ℚ) * (12 * (u : ℚ) * GaussSum.dedekindSum p (u : ℤ)) := by ring
      _ = (Z : ℚ) := by rw [hA, hm']; dsimp only [Z]; push_cast; ring
  have h6Z : 6 * Z = p + d + m * (u : ℤ) := by
    exact_mod_cast (show ((6 * Z : ℤ) : ℚ) = ((p + d + m * (u : ℤ) : ℤ) : ℚ) by
      have hm'' := hm'; push_cast at hm'' ⊢; linarith [hZ, hm''])
  exact ⟨Z, hZ, Int.modEq_iff_dvd.mpr ⟨-m, by linarith⟩⟩

private lemma oddGaussSign_mul_kronecker_neg_two_neg_four {u : ℕ} (hu : Odd u) :
    GaussSum.oddGaussSign (u : ℤ) * (TauCeti.kroneckerSym (-2) (u : ℤ) : ℂ) *
      (TauCeti.kroneckerSym (-4) (u : ℤ) : ℂ) =
      Complex.exp (-Real.pi * Complex.I * ((u : ℂ) - 1) / 4) := by
  have huZ : Odd (u : ℤ) := by exact_mod_cast hu
  have hu_pos : (0 : ℤ) < (u : ℤ) := Nat.cast_pos.mpr hu.pos
  rw [show (-2 : ℤ) = -1 * 2 by ring, TauCeti.kroneckerSym_mul_left_of_pos hu_pos,
    TauCeti.kroneckerSym_neg_one_left_of_odd huZ, TauCeti.kroneckerSym_two_left_of_odd huZ,
    GaussSum.kroneckerSym_neg_four_left,
    ite_eq_right (even_iff_two_dvd.not.mp (Int.not_even_iff_odd.mpr huZ)),
    ZMod.χ₄_int_eq_if_mod_four, ZMod.χ₈_int_eq_if_mod_eight]
  set q : ℤ := (u : ℤ) / 8
  set r : ℤ := (u : ℤ) % 8
  have hu_eq : (u : ℤ) = 8 * q + r := by omega
  have hr_cases : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    obtain ⟨k, rfl⟩ := hu; omega
  have hexp_shift (c : ℤ) (hc : (u : ℤ) - 1 = 8 * q + c) :
      Complex.exp (-Real.pi * Complex.I * ((u : ℂ) - 1) / 4) =
        Complex.exp (-Real.pi * Complex.I * (c : ℂ) / 4) := by
    have hqC : -Real.pi * Complex.I * ((u : ℂ) - 1) / 4 =
        -Real.pi * Complex.I * (c : ℂ) / 4 + ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hcC : (u : ℂ) - 1 = 8 * (q : ℂ) + (c : ℂ) := by exact_mod_cast hc
      rw [hcC]; push_cast; ring
    rw [hqC, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rcases hr_cases with hr | hr | hr | hr
  · have hm4 : (u : ℤ) % 4 = 1 := by omega
    have hm2 : (u : ℤ) % 2 ≠ 0 := by omega
    rw [GaussSum.oddGaussSign_of_emod_four_eq_one hm4, hexp_shift 0 (by omega)]
    simp [hm2, hm4, hr]
  · have hm4 : (u : ℤ) % 4 = 3 := by omega
    have hm4' : (u : ℤ) % 4 ≠ 1 := by omega
    have hm2 : (u : ℤ) % 2 ≠ 0 := by omega
    rw [GaussSum.oddGaussSign_of_emod_four_eq_three hm4, hexp_shift 2 (by omega),
      show -Real.pi * Complex.I * ((2 : ℤ) : ℂ) / 4 = -(Real.pi / 2 * Complex.I) by
        push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    simp [hm2, hm4', hr]
  · have hm4 : (u : ℤ) % 4 = 1 := by omega
    have hm2 : (u : ℤ) % 2 ≠ 0 := by omega
    rw [GaussSum.oddGaussSign_of_emod_four_eq_one hm4, hexp_shift 4 (by omega),
      show -Real.pi * Complex.I * ((4 : ℤ) : ℂ) / 4 = -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    simp [hm2, hm4, hr]
  · have hm4 : (u : ℤ) % 4 = 3 := by omega
    have hm4' : (u : ℤ) % 4 ≠ 1 := by omega
    have hm2 : (u : ℤ) % 2 ≠ 0 := by omega
    rw [GaussSum.oddGaussSign_of_emod_four_eq_three hm4, hexp_shift 6 (by omega),
      show -Real.pi * Complex.I * ((6 : ℤ) : ℂ) / 4 =
          -(Real.pi * Complex.I) - Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    simp only [hm2, hm4', hr, ↓reduceIte, Int.cast_one, Int.cast_neg, mul_one, mul_neg]
    rw [div_I]; norm_num

private lemma exp_three_pi_mul_dedekindSum_of_odd {u : ℕ} (hu : Odd u) {p d : ℤ}
    (hpd : p * d ≡ 1 [ZMOD (u : ℤ)]) :
    Complex.exp (3 * Real.pi * Complex.I * (GaussSum.dedekindSum p (u : ℤ) : ℂ)) =
      Complex.exp (-Real.pi * Complex.I * ((u : ℂ) - 1) / 4) *
        (TauCeti.kroneckerSym p (u : ℤ) : ℂ) *
        GaussSum.modAddExp (u : ℤ) (((1 - (u : ℤ) ^ 2) / 8) * (p + d)) := by
  have hu_pos : 0 < u := hu.pos
  have huZ_odd : Odd (u : ℤ) := by exact_mod_cast hu
  have huZ_pos : (0 : ℤ) < (u : ℤ) := Nat.cast_pos.mpr hu_pos
  have huZ_ne : (u : ℤ) ≠ 0 := huZ_pos.ne'
  have huC_ne : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  have hsqrt_ne : (Real.sqrt u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  obtain ⟨t_pd, ht_pd⟩ := hpd.symm.dvd
  have hpu : Nat.Coprime p.natAbs u := by
    simpa using (Int.isCoprime_iff_nat_coprime (a := p) (b := (u : ℤ))).mp ⟨d, -t_pd, by linarith⟩
  have hdu : Nat.Coprime (-d).natAbs u := by
    rw [Int.natAbs_neg]
    simpa using (Int.isCoprime_iff_nat_coprime (a := d) (b := (u : ℤ))).mp ⟨p, -t_pd, by linarith⟩
  have hdbar : (-d) * (-p) ≡ 1 [ZMOD (u : ℤ)] := by simpa only [neg_mul_neg, mul_comm d p] using hpd
  let twobar : ℤ := ((u : ℤ) + 1) / 2
  have htwobar_eq : 2 * twobar = (u : ℤ) + 1 := by
    obtain ⟨m, rfl⟩ := hu; dsimp only [twobar]; omega
  have htwobar : 2 * twobar ≡ 1 [ZMOD (u : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-1, by linarith⟩
  obtain ⟨w, hw⟩ := GaussSum.eight_dvd_one_sub_sq_of_odd huZ_odd
  have hw_div : (1 - (u : ℤ) ^ 2) / 8 = w := by
    rw [hw, Int.mul_ediv_cancel_left _ (by decide : (8 : ℤ) ≠ 0)]
  have htw3_w : twobar ^ 3 ≡ w [ZMOD (u : ℤ)] := by
    have h8 : 8 * (twobar ^ 3 - w) =
        (u : ℤ) * ((u : ℤ) ^ 2 + 3 * (u : ℤ) + 3 + (u : ℤ)) := by
      have hcube : (2 * twobar) ^ 3 = ((u : ℤ) + 1) ^ 3 := congrArg (· ^ 3) htwobar_eq
      linear_combination hcube + hw
    have hdvd8 : (u : ℤ) ∣ 8 * (twobar ^ 3 - w) := ⟨_, h8⟩
    have hcop8 : IsCoprime (u : ℤ) 8 := by
      simpa using ((Nat.coprime_two_right.mpr hu).pow_right 3).isCoprime
    exact (Int.modEq_iff_dvd.mpr (hcop8.dvd_of_dvd_mul_left (by simpa using hdvd8))).symm
  have hshift_eval (σ : ℤ) (hσ2 : σ ^ 2 = 1) :
      GaussSum.shiftedGaussSum u (-p) σ =
        GaussSum.oddGaussSign (u : ℤ) * (TauCeti.kroneckerSym (-2 * d) (u : ℤ) : ℂ) *
          GaussSum.modAddExp (u : ℤ) (w * (p + d)) * GaussSum.modAddExp 4 (-σ * (u : ℤ)) := by
    have hg := GaussSum.genQuadGaussSum_odd_part_index_two 0 hu σ hdu hdbar htwobar
    simp only [zero_add, pow_one] at hg
    rw [GaussSum.shiftedGaussSum_def, hg]
    have hcancel : GaussSum.modAddExp (4 * (u : ℤ)) (-σ) / (Real.sqrt u : ℂ) *
        (GaussSum.modAddExp (u : ℤ) (-twobar ^ 3 * (-d) * (-p - σ) ^ 2) *
          GaussSum.oddGaussSign (u : ℤ) * (Real.sqrt u : ℂ) *
          (TauCeti.kroneckerSym (2 * -d) (u : ℤ) : ℂ)) =
        GaussSum.oddGaussSign (u : ℤ) * (TauCeti.kroneckerSym (-2 * d) (u : ℤ) : ℂ) *
          (GaussSum.modAddExp (4 * (u : ℤ)) (-σ) *
            GaussSum.modAddExp (u : ℤ) (twobar ^ 3 * d * (p + σ) ^ 2)) := by
      rw [show 2 * -d = -2 * d by ring,
        show -twobar ^ 3 * (-d) * (-p - σ) ^ 2 = twobar ^ 3 * d * (p + σ) ^ 2 by ring]
      field_simp
    rw [hcancel, mul_assoc (GaussSum.oddGaussSign (u : ℤ) *
      (TauCeti.kroneckerSym (-2 * d) (u : ℤ) : ℂ))]
    congr 1
    have hcong : twobar ^ 3 * d * (p + σ) ^ 2 ≡ w * (p + d + 2 * σ) [ZMOD (u : ℤ)] := by
      calc twobar ^ 3 * d * (p + σ) ^ 2
          = twobar ^ 3 * (d * p ^ 2 + 2 * σ * (d * p) + d * σ ^ 2) := by ring
        _ = twobar ^ 3 * (p * (p * d) + 2 * σ * (p * d) + d) := by rw [hσ2]; ring
        _ ≡ w * (p * 1 + 2 * σ * 1 + d) [ZMOD (u : ℤ)] :=
            htw3_w.mul (((Int.ModEq.mul_left p hpd).add
              (Int.ModEq.mul_left (2 * σ) hpd)).add Int.ModEq.rfl)
        _ = w * (p + d + 2 * σ) := by ring
    rw [GaussSum.modAddExp_congr huZ_ne hcong,
      show w * (p + d + 2 * σ) = w * (p + d) + 2 * w * σ by ring,
      GaussSum.modAddExp_add,
      show GaussSum.modAddExp (4 * (u : ℤ)) (-σ) *
          (GaussSum.modAddExp (u : ℤ) (w * (p + d)) * GaussSum.modAddExp (u : ℤ) (2 * w * σ)) =
        GaussSum.modAddExp (u : ℤ) (w * (p + d)) *
          (GaussSum.modAddExp (4 * (u : ℤ)) (-σ) * GaussSum.modAddExp (u : ℤ) (2 * w * σ)) by ring]
    congr 1
    rw [GaussSum.modAddExp_def, GaussSum.modAddExp_def, GaussSum.modAddExp_def, ← Complex.exp_add]
    congr 1
    have h8w : -σ + 8 * w * σ = -σ * (u : ℤ) ^ 2 := by linear_combination σ * hw.symm
    have h8wC : -(σ : ℂ) + 8 * (w : ℂ) * (σ : ℂ) = -(σ : ℂ) * (u : ℂ) ^ 2 := by exact_mod_cast h8w
    push_cast
    calc 2 * (Real.pi : ℂ) * Complex.I * -(σ : ℂ) / (4 * (u : ℂ)) +
          2 * (Real.pi : ℂ) * Complex.I * (2 * (w : ℂ) * (σ : ℂ)) / (u : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I * (-(σ : ℂ) + 8 * (w : ℂ) * (σ : ℂ)) / (4 * (u : ℂ)) := by
          field_simp; ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * (-(σ : ℂ) * (u : ℂ)) / 4 := by
          rw [h8wC]; field_simp
  have hdiff1 : GaussSum.shiftedGaussDiff u (-p) 1 =
      -2 * Complex.I *
        Complex.exp (3 * Real.pi * Complex.I * (GaussSum.dedekindSum p (u : ℤ) : ℂ)) := by
    rw [GaussSum.shiftedGaussDiff_one_right hu_pos
      (by simpa only [Int.natAbs_neg] using hpu : (-p).natAbs.Coprime u),
      GaussSum.dedekindSum_neg_left, Rat.cast_neg]
    congr 2; ring
  have hdiff2 : GaussSum.shiftedGaussDiff u (-p) 1 =
      GaussSum.oddGaussSign (u : ℤ) * (TauCeti.kroneckerSym (-2 * d) (u : ℤ) : ℂ) *
        GaussSum.modAddExp (u : ℤ) (w * (p + d)) *
        (-2 * Complex.I * (TauCeti.kroneckerSym (-4) (u : ℤ) : ℂ)) := by
    rw [GaussSum.shiftedGaussDiff_def, hshift_eval 1 (by ring), hshift_eval (-1) (by ring),
      show -(-1 : ℤ) * (u : ℤ) = (u : ℤ) by ring, show -(1 : ℤ) * (u : ℤ) = -(u : ℤ) by ring,
      ← mul_sub, ← GaussSum.shiftedGaussDiff_one_left_eq_sub 0 (u : ℤ),
      GaussSum.shiftedGaussDiff_one_left_eq_kroneckerSym]
  have hkr_d : TauCeti.kroneckerSym (-2 * d) (u : ℤ) =
      TauCeti.kroneckerSym (-2) (u : ℤ) * TauCeti.kroneckerSym p (u : ℤ) := by
    rw [TauCeti.kroneckerSym_mul_left_of_pos huZ_pos]
    congr 1
    have hpd_kr : TauCeti.kroneckerSym (p * d) (u : ℤ) = 1 := by
      rw [TauCeti.kroneckerSym_eq_jacobiSym _ hu, jacobiSym.mod_left, hpd.eq,
        ← jacobiSym.mod_left, jacobiSym.one_left]
    have hp_sq : TauCeti.kroneckerSym (p ^ 2) (u : ℤ) = 1 :=
      TauCeti.kroneckerSym_sq_one (by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hpu.gcd_eq_one)
    calc TauCeti.kroneckerSym d (u : ℤ)
        = TauCeti.kroneckerSym (p ^ 2) (u : ℤ) * TauCeti.kroneckerSym d (u : ℤ) := by
            rw [hp_sq, one_mul]
      _ = TauCeti.kroneckerSym (p * (p * d)) (u : ℤ) := by
            rw [← TauCeti.kroneckerSym_mul_left_of_pos huZ_pos]; congr 1; ring
      _ = TauCeti.kroneckerSym p (u : ℤ) * TauCeti.kroneckerSym (p * d) (u : ℤ) :=
            TauCeti.kroneckerSym_mul_left_of_pos huZ_pos _ _
      _ = TauCeti.kroneckerSym p (u : ℤ) := by rw [hpd_kr, mul_one]
  have h2I_ne : (-2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  apply mul_left_cancel₀ h2I_ne
  rw [← hdiff1, hdiff2, hkr_d, hw_div, ← oddGaussSign_mul_kronecker_neg_two_neg_four hu]
  push_cast
  ring

private lemma exp_neg_pi_mul_dedekindSum_of_coprime_six {u : ℕ} (hcop6 : Nat.Coprime u 6)
    {p d : ℤ} (hpd : p * d ≡ 1 [ZMOD (u : ℤ)]) :
    Complex.exp (-Real.pi * Complex.I * (GaussSum.dedekindSum p (u : ℤ) : ℂ)) =
      Complex.exp (-Real.pi * Complex.I * ((u : ℂ) - 1) / 4) *
        (jacobiSym p u : ℂ) *
        GaussSum.modAddExp (u : ℤ) ((((u : ℤ) ^ 2 - 1) / 24) * (p + d)) := by
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop6; omega
  have hu_odd : Odd u :=
    Nat.coprime_two_right.mp (hcop6.coprime_dvd_right (by decide : 2 ∣ 6))
  have huZ_ne : (u : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  have huC_ne : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  obtain ⟨Z, hZ, h6Z⟩ := exists_two_mul_mul_dedekindSum_modEq hcop6 hpd
  obtain ⟨v24, hv24⟩ := twentyFour_dvd_sq_sub_one_of_coprime_six hcop6
  have hv24_div : ((u : ℤ) ^ 2 - 1) / 24 = v24 := by
    rw [hv24, Int.mul_ediv_cancel_left _ (by decide : (24 : ℤ) ≠ 0)]
  have hw_div : (1 - (u : ℤ) ^ 2) / 8 = -3 * v24 := by
    have : 1 - (u : ℤ) ^ 2 = 8 * (-3 * v24) := by linarith
    rw [this, Int.mul_ediv_cancel_left _ (by decide : (8 : ℤ) ≠ 0)]
  have hZ_cong : -Z ≡ 4 * v24 * (p + d) [ZMOD (u : ℤ)] := by
    have h24v : 24 * v24 ≡ -1 [ZMOD (u : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-(u : ℤ), by linarith⟩
    calc -Z = (-1) * Z := by ring
      _ ≡ (24 * v24) * Z [ZMOD (u : ℤ)] := h24v.symm.mul_right Z
      _ = 4 * v24 * (6 * Z) := by ring
      _ ≡ 4 * v24 * (p + d) [ZMOD (u : ℤ)] := h6Z.mul_left (4 * v24)
  have hexp4 : Complex.exp (-4 * Real.pi * Complex.I * (GaussSum.dedekindSum p (u : ℤ) : ℂ)) =
      GaussSum.modAddExp (u : ℤ) (-Z) := by
    have hC : (GaussSum.dedekindSum p (u : ℤ) : ℂ) = (Z : ℂ) / (2 * (u : ℂ)) := by
      have hQ : GaussSum.dedekindSum p (u : ℤ) = (Z : ℚ) / (2 * (u : ℚ)) := by
        rw [eq_div_iff (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hu_pos.ne'))]
        linarith
      simpa using congrArg (Rat.cast : ℚ → ℂ) hQ
    rw [hC, GaussSum.modAddExp_def]
    congr 1; push_cast; field_simp; ring
  have hsplit : Complex.exp (-Real.pi * Complex.I * (GaussSum.dedekindSum p (u : ℤ) : ℂ)) =
      Complex.exp (3 * Real.pi * Complex.I * (GaussSum.dedekindSum p (u : ℤ) : ℂ)) *
        Complex.exp (-4 * Real.pi * Complex.I * (GaussSum.dedekindSum p (u : ℤ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hsplit, exp_three_pi_mul_dedekindSum_of_odd hu_odd hpd, hexp4,
    TauCeti.kroneckerSym_eq_jacobiSym _ hu_odd, hw_div, hv24_div,
    GaussSum.modAddExp_congr huZ_ne hZ_cong, mul_assoc, ← GaussSum.modAddExp_add]
  congr 1
  congr 1
  ring

/-- **Unified Rademacher–Whiteman–Andrews Dedekind root evaluation**: for every $p \ge 1$, every
$u \ge 1$ with $\gcd(u, 24 p) = 1$, and every $u' \in \mathbb{Z}$ satisfying
$u u' \equiv -1 \pmod{24 p}$,
$\omega_{u, p} = \left(\frac{p}{u}\right)
\exp\left(2\pi i \frac{(1 - 3 p) u - (p^2 + 1) u'}{24 p}\right)$. -/
theorem dedekindOmega_eq_jacobiSym_mul_exp {p u : ℕ} (hp : 1 ≤ p)
    (hcop : Nat.Coprime u (24 * p)) {u' : ℤ} (hu' : (u : ℤ) * u' ≡ -1 [ZMOD ((24 * p : ℕ) : ℤ)]) :
    dedekindOmega (u : ℤ) p =
      (jacobiSym (p : ℤ) u : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((1 - 3 * (p : ℤ)) * (u : ℤ) - ((p : ℤ) ^ 2 + 1) * u' : ℤ) : ℂ) /
            ((24 * p : ℕ) : ℂ)) := by
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop; omega
  have hcop6 : Nat.Coprime u 6 :=
    hcop.coprime_dvd_right ⟨4 * p, by ring⟩
  have hcop_up : Nat.Coprime u p :=
    hcop.coprime_dvd_right (dvd_mul_left p 24)
  obtain ⟨Q, hQ⟩ : ((24 * p : ℕ) : ℤ) ∣ (u : ℤ) * u' + 1 := by
    simpa [sub_neg_eq_add] using hu'.symm.dvd
  let d : ℤ := 24 * Q
  have hpd : (p : ℤ) * d ≡ 1 [ZMOD (u : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-u', by dsimp only [d]; push_cast at hQ; linarith⟩
  obtain ⟨v24, hv24⟩ := twentyFour_dvd_sq_sub_one_of_coprime_six hcop6
  have hv24_div : ((u : ℤ) ^ 2 - 1) / 24 = v24 := by
    rw [hv24, Int.mul_ediv_cancel_left _ (by decide : (24 : ℤ) ≠ 0)]
  obtain ⟨w_add, hw_add⟩ : (24 : ℤ) ∣ (u : ℤ) + u' := by
    have h1 : (u : ℤ) * ((u : ℤ) + u') = ((u : ℤ) ^ 2 - 1) + ((u : ℤ) * u' + 1) := by ring
    have hd24 : (24 : ℤ) ∣ (u : ℤ) * ((u : ℤ) + u') := by
      rw [h1, hv24, hQ]; exact ⟨v24 + (p : ℤ) * Q, by push_cast; ring⟩
    have hcop24 : IsCoprime (u : ℤ) 24 := by
      have hc24 : Nat.Coprime u 24 := hcop.coprime_dvd_right (dvd_mul_right 24 p)
      simpa using hc24.isCoprime
    exact hcop24.symm.dvd_of_dvd_mul_left hd24
  have hrec := GaussSum.dedekindSum_reciprocity hu_pos (by omega : 0 < p) hcop_up
  have hrecC : (GaussSum.dedekindSum (u : ℤ) (p : ℤ) : ℂ) =
      -(GaussSum.dedekindSum (p : ℤ) (u : ℤ) : ℂ) - 1 / 4 +
        ((u : ℂ) ^ 2 + (p : ℂ) ^ 2 + 1) / (12 * (u : ℂ) * (p : ℂ)) := by
    have hQrec : GaussSum.dedekindSum (u : ℤ) (p : ℤ) =
        -GaussSum.dedekindSum (p : ℤ) (u : ℤ) - 1 / 4 +
          ((u : ℚ) ^ 2 + (p : ℚ) ^ 2 + 1) / (12 * (u : ℚ) * (p : ℚ)) := by linarith
    simpa using congrArg (Rat.cast : ℚ → ℂ) hQrec
  have huC : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dedekindOmega_def, hrecC,
    show (Real.pi : ℂ) * Complex.I *
        (-(GaussSum.dedekindSum (p : ℤ) (u : ℤ) : ℂ) - 1 / 4 +
          ((u : ℂ) ^ 2 + (p : ℂ) ^ 2 + 1) / (12 * (u : ℂ) * (p : ℂ))) =
      (-Real.pi * Complex.I * (GaussSum.dedekindSum (p : ℤ) (u : ℤ) : ℂ)) +
        (Real.pi * Complex.I * (-1 / 4 + ((u : ℂ) ^ 2 + (p : ℂ) ^ 2 + 1) /
          (12 * (u : ℂ) * (p : ℂ)))) by ring,
    Complex.exp_add, exp_neg_pi_mul_dedekindSum_of_coprime_six hcop6 hpd,
    GaussSum.modAddExp_def, Int.cast_natCast, hv24_div]
  rw [show Complex.exp (-Real.pi * Complex.I * ((u : ℂ) - 1) / 4) *
        (jacobiSym (p : ℤ) u : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((v24 * ((p : ℤ) + d) : ℤ) : ℂ) / (u : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (-1 / 4 + ((u : ℂ) ^ 2 + (p : ℂ) ^ 2 + 1) /
          (12 * (u : ℂ) * (p : ℂ)))) =
      (jacobiSym (p : ℤ) u : ℂ) *
        (Complex.exp (-Real.pi * Complex.I * ((u : ℂ) - 1) / 4) *
          Complex.exp (2 * Real.pi * Complex.I * ((v24 * ((p : ℤ) + d) : ℤ) : ℂ) / (u : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (-1 / 4 + ((u : ℂ) ^ 2 + (p : ℂ) ^ 2 + 1) /
            (12 * (u : ℂ) * (p : ℂ))))) by ring]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add]
  let k_int : ℤ := (u : ℤ) * Q + (p : ℤ) * w_add
  suffices harg :
      -Real.pi * Complex.I * ((u : ℂ) - 1) / 4 +
          2 * Real.pi * Complex.I * ((v24 * ((p : ℤ) + d) : ℤ) : ℂ) / (u : ℂ) +
          Real.pi * Complex.I * (-1 / 4 + ((u : ℂ) ^ 2 + (p : ℂ) ^ 2 + 1) /
            (12 * (u : ℂ) * (p : ℂ))) =
        2 * Real.pi * Complex.I *
          (((1 - 3 * (p : ℤ)) * (u : ℤ) - ((p : ℤ) ^ 2 + 1) * u' : ℤ) : ℂ) /
            ((24 * p : ℕ) : ℂ) +
          (k_int : ℂ) * (2 * Real.pi * Complex.I) by
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hv24C : (v24 : ℂ) = ((u : ℂ) ^ 2 - 1) / 24 := by
    have h : 24 * (v24 : ℂ) = (u : ℂ) ^ 2 - 1 := by exact_mod_cast hv24.symm
    linear_combination h / 24
  have hQC : (Q : ℂ) = ((u : ℂ) * (u' : ℂ) + 1) / (24 * (p : ℂ)) := by
    have h : 24 * (p : ℂ) * (Q : ℂ) = (u : ℂ) * (u' : ℂ) + 1 := by
      push_cast at hQ; exact_mod_cast hQ.symm
    rw [eq_div_iff (mul_ne_zero (by norm_num) hpC)]; linear_combination h
  have hwC : (w_add : ℂ) = ((u : ℂ) + (u' : ℂ)) / 24 := by
    have h : 24 * (w_add : ℂ) = (u : ℂ) + (u' : ℂ) := by exact_mod_cast hw_add.symm
    linear_combination h / 24
  dsimp only [d, k_int]
  push_cast
  rw [hv24C, hQC, hwC]
  field_simp [huC, hpC]
  ring

/-- Power form of the unified Dedekind root evaluation for $\omega_{u, p}^k$. -/
theorem dedekindOmega_pow_eq_jacobiSym_pow_mul_exp {p u : ℕ} (hp : 1 ≤ p)
    (hcop : Nat.Coprime u (24 * p)) {u' : ℤ}
    (hu' : (u : ℤ) * u' ≡ -1 [ZMOD ((24 * p : ℕ) : ℤ)]) (k : ℕ) :
    dedekindOmega (u : ℤ) p ^ k =
      (jacobiSym (p : ℤ) u : ℂ) ^ k *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
          (((1 - 3 * (p : ℤ)) * (u : ℤ) - ((p : ℤ) ^ 2 + 1) * u' : ℤ) : ℂ) /
            ((24 * p : ℕ) : ℂ)) := by
  rw [dedekindOmega_eq_jacobiSym_mul_exp hp hcop hu', mul_pow, ← Complex.exp_nat_mul]
  congr 2; ring


end Papers.arxiv_2304_06316
