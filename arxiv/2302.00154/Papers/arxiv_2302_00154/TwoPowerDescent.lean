module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armengol Gasull, Florian Luca, Juan L.
   Varona, "Three essays on Machin's type formulas", arXiv:2302.00154 (v2),
   https://arxiv.org/abs/2302.00154, DOI: https://doi.org/10.1016/j.indag.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.TwoPowerShift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.IntervalCases

/-!
# Powers-of-Two Machin Descent and Gaussian-Integer Classification

This module formalizes the rational-tangent denominator bound, single-term irrationality, and
Gaussian-integer power extraction in Section 2 (`\label{sec:powers2}`) of Gasull, Luca, and
Varona, *Three essays on Machin's type formulas* (`arXiv:2302.00154v2`), proved under standard
Lean axioms (and re-exporting `PaperLib.NumberTheory.Diophantine.TwoPowerShift` for downstream
Section 2 modules).

## Main declarations

* `IsTwoPowerShiftRat`, `isTwoPowerShiftRat_def`, `isTwoPowerShiftRat_iff`,
  `IsTwoPowerShiftRat.pos`, `isTwoPowerShiftRat_inv_iff`, `isTwoPowerShiftRat_iff_exists_nat`,
  `isTwoPowerShiftRat_iff_num_or_den_two_pow`, `exists_normalized_of_isTwoPowerShiftRat`:
  rational numbers of the form `2 ^ a / b` or `b / 2 ^ a` and their canonical normalization.
* `rat_tan_mul_pi_div_cases`, `rat_mul_pi_denom_cases`, `arctan_rat_ne_rat_mul_pi`:
  rational-tangent denominator restriction `d ∈ {1, 2, 4}` (with `Nat.totient d ≤ 2`,
  `d ∈ {1, 2, 3, 4, 6}`, and `d ∣ 12`) and single-term irrationality of `arctan z / π`.
* `gaussianInt_four_pow_eq_of_arctan_eq`, `gaussianInt_twelve_pow_eq_of_arctan_eq`,
  `gaussianInt_exists_pow_of_coprime_four_mul_pow_eq`: Gaussian-integer fourth/twelfth-power
  reduction and coprime power extraction in `GaussianInt`.
-/

@[expose] public section

namespace Papers.arxiv_2302_00154

open Real

/-! ### 1. Carrier Predicate `IsTwoPowerShiftRat` and Normalization -/

/-- A rational number `z : ℚ` is a powers-of-two shift rational if `z = 2 ^ a / b` or
`z = b / 2 ^ a` for some `a : ℤ` and positive integer `b : ℕ` (`1 ≤ b`). -/
def IsTwoPowerShiftRat (z : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, 1 ≤ b ∧ (z = (2 : ℚ) ^ a / (b : ℚ) ∨ z = (b : ℚ) / (2 : ℚ) ^ a)

/-- Definitional unfolding of `IsTwoPowerShiftRat`. -/
theorem isTwoPowerShiftRat_def (z : ℚ) :
    IsTwoPowerShiftRat z ↔
      ∃ a : ℤ, ∃ b : ℕ, 1 ≤ b ∧ (z = (2 : ℚ) ^ a / (b : ℚ) ∨ z = (b : ℚ) / (2 : ℚ) ^ a) :=
  Iff.rfl

@[simp, grind =]
theorem isTwoPowerShiftRat_iff {z : ℚ} :
    IsTwoPowerShiftRat z ↔
      ∃ a : ℤ, ∃ b : ℕ, 1 ≤ b ∧ (z = (2 : ℚ) ^ a / (b : ℚ) ∨ z = (b : ℚ) / (2 : ℚ) ^ a) :=
  Iff.rfl

/-- Every `IsTwoPowerShiftRat` is strictly positive. -/
theorem IsTwoPowerShiftRat.pos {z : ℚ} (hz : IsTwoPowerShiftRat z) : 0 < z := by
  rcases hz with ⟨a, b, hb, rfl | rfl⟩ <;> positivity

/-- `IsTwoPowerShiftRat` is invariant under multiplicative inversion. -/
theorem isTwoPowerShiftRat_inv_iff {z : ℚ} :
    IsTwoPowerShiftRat z⁻¹ ↔ IsTwoPowerShiftRat z := by
  constructor
  · rintro ⟨a, b, hb, h | h⟩ <;> refine ⟨a, b, hb, ?_⟩
    · right; rw [← inv_inv z, h, inv_div]
    · left; rw [← inv_inv z, h, inv_div]
  · rintro ⟨a, b, hb, h | h⟩ <;> refine ⟨a, b, hb, ?_⟩
    · right; rw [h, inv_div]
    · left; rw [h, inv_div]

/-- For `z < 1`, `IsTwoPowerShiftRat z` is equivalent to the existence of natural numbers
`a b : ℕ` with `1 ≤ b` such that `z = 2 ^ a / b` or `z = b / 2 ^ a`. -/
theorem isTwoPowerShiftRat_iff_exists_nat {z : ℚ} (hz1 : z < 1) :
    IsTwoPowerShiftRat z ↔
      ∃ a b : ℕ, 1 ≤ b ∧ (z = (2 : ℚ) ^ a / (b : ℚ) ∨ z = (b : ℚ) / (2 : ℚ) ^ a) := by
  constructor
  · rintro ⟨a, b, hb, h | h⟩
    · rcases le_or_gt 0 a with ha | ha
      · lift a to ℕ using ha
        exact ⟨a, b, hb, Or.inl (by simpa using h)⟩
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, a = -(k : ℤ) := ⟨(-a).toNat, by omega⟩
        refine ⟨0, b * 2 ^ k, Nat.mul_pos hb (pow_pos (by decide) k), Or.inl ?_⟩
        rw [hk, zpow_neg, zpow_natCast] at h
        rw [pow_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        linarith [show ((2 : ℚ) ^ k)⁻¹ / (b : ℚ) = 1 / ((b : ℚ) * (2 : ℚ) ^ k) by ring]
    · rcases le_or_gt 0 a with ha | ha
      · lift a to ℕ using ha
        exact ⟨a, b, hb, Or.inr (by simpa using h)⟩
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, a = -(k : ℤ) := ⟨(-a).toNat, by omega⟩
        exfalso
        rw [hk, zpow_neg, zpow_natCast, div_inv_eq_mul] at h
        have hge : (1 : ℚ) ≤ (b : ℚ) * (2 : ℚ) ^ k :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast hb) (one_le_pow₀ (by norm_num))
        linarith
  · rintro ⟨a, b, hb, h | h⟩
    · exact ⟨(a : ℤ), b, hb, Or.inl (by simpa using h)⟩
    · exact ⟨(a : ℤ), b, hb, Or.inr (by simpa using h)⟩

private lemma natAbs_num_dvd_and_den_dvd_of_eq_div {z : ℚ} {p q : ℕ}
    (hq : 1 ≤ q) (h : z = (p : ℚ) / (q : ℚ)) :
    z.num.natAbs ∣ p ∧ z.den ∣ q := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hd0 : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
  have hq_rat : (z.num : ℚ) * (q : ℚ) = (p : ℚ) * (z.den : ℚ) := by
    have h1 : (z.num : ℚ) / (z.den : ℚ) = (p : ℚ) / (q : ℚ) := by rwa [Rat.num_div_den]
    exact (div_eq_div_iff hd0 hq0).mp h1
  have hq_int : z.num * (q : ℤ) = (p : ℤ) * (z.den : ℤ) := by exact_mod_cast hq_rat
  have hnat : z.num.natAbs * q = p * z.den := by
    have hZ : (z.num * (q : ℤ)).natAbs = ((p : ℤ) * (z.den : ℤ)).natAbs :=
      congrArg Int.natAbs hq_int
    simpa [Int.natAbs_mul] using hZ
  exact ⟨z.reduced.dvd_of_dvd_mul_right ⟨q, hnat.symm⟩,
    z.reduced.symm.dvd_of_dvd_mul_right ⟨p, by rw [mul_comm, hnat, mul_comm]⟩⟩

/-- A positive rational `z > 0` satisfies `IsTwoPowerShiftRat z` iff either `z.num.natAbs` or
`z.den` is a power of `2`. -/
theorem isTwoPowerShiftRat_iff_num_or_den_two_pow {z : ℚ} (hz : 0 < z) :
    IsTwoPowerShiftRat z ↔ (∃ k : ℕ, z.num.natAbs = 2 ^ k) ∨ (∃ k : ℕ, z.den = 2 ^ k) := by
  constructor
  · rintro ⟨a, b, hb, h | h⟩
    · rcases le_or_gt 0 a with ha | ha
      · lift a to ℕ using ha
        have ha_eq : z = ((2 ^ a : ℕ) : ℚ) / (b : ℚ) := by simpa [Nat.cast_pow] using h
        obtain ⟨hdvd, _⟩ := natAbs_num_dvd_and_den_dvd_of_eq_div hb ha_eq
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
        exact Or.inl ⟨k, hk⟩
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, a = -(k : ℤ) := ⟨(-a).toNat, by omega⟩
        rw [hk, zpow_neg, zpow_natCast] at h
        have h1 : z = ((1 : ℕ) : ℚ) / ((b * 2 ^ k : ℕ) : ℚ) := by
          rw [h, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
        obtain ⟨hdvd, _⟩ := natAbs_num_dvd_and_den_dvd_of_eq_div
          (Nat.mul_pos hb (pow_pos (by decide) k)) h1
        exact Or.inl ⟨0, Nat.eq_one_of_dvd_one hdvd⟩
    · rcases le_or_gt 0 a with ha | ha
      · lift a to ℕ using ha
        have ha_eq : z = (b : ℚ) / ((2 ^ a : ℕ) : ℚ) := by simpa [Nat.cast_pow] using h
        obtain ⟨_, hdvd⟩ := natAbs_num_dvd_and_den_dvd_of_eq_div (Nat.one_le_two_pow) ha_eq
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
        exact Or.inr ⟨k, hk⟩
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, a = -(k : ℤ) := ⟨(-a).toNat, by omega⟩
        rw [hk, zpow_neg, zpow_natCast, div_inv_eq_mul] at h
        have h1 : z = ((b * 2 ^ k : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by
          rw [h, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_one]
        obtain ⟨_, hdvd⟩ := natAbs_num_dvd_and_den_dvd_of_eq_div le_rfl h1
        exact Or.inr ⟨0, Nat.eq_one_of_dvd_one hdvd⟩
  · have hnum_pos : 0 < z.num := Rat.num_pos.mpr hz
    have hnum_eq : (z.num.natAbs : ℚ) = (z.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨(k : ℤ), z.den, z.den_pos, Or.inl ?_⟩
      conv_lhs => rw [← Rat.num_div_den z]
      rw [zpow_natCast, ← hnum_eq, hk, Nat.cast_pow, Nat.cast_ofNat]
    · refine ⟨(k : ℤ), z.num.natAbs, Int.natAbs_pos.mpr hnum_pos.ne', Or.inr ?_⟩
      conv_lhs => rw [← Rat.num_div_den z]
      rw [zpow_natCast, ← hnum_eq, hk, Nat.cast_pow, Nat.cast_ofNat]

/-- Canonical normalization of `z ∈ ℚ ∩ (0, 1)` satisfying `IsTwoPowerShiftRat z` to
`(a, b : ℕ)` with `1 ≤ b`, `a = 0 ∨ Odd b`, `a = 0 → 2 ≤ b`, and either `2 ^ a < b ∧ z = 2 ^ a / b`
or `1 ≤ a ∧ b < 2 ^ a ∧ z = b / 2 ^ a`. -/
theorem exists_normalized_of_isTwoPowerShiftRat {z : ℚ} (hz1 : z < 1)
    (hz : IsTwoPowerShiftRat z) :
    ∃ a b : ℕ, 1 ≤ b ∧ (a = 0 ∨ Odd b) ∧ (a = 0 → 2 ≤ b) ∧
      ((2 ^ a < b ∧ z = (2 : ℚ) ^ a / (b : ℚ)) ∨
        (1 ≤ a ∧ b < 2 ^ a ∧ z = (b : ℚ) / (2 : ℚ) ^ a)) := by
  obtain ⟨a, b, hb, h | h⟩ := (isTwoPowerShiftRat_iff_exists_nat hz1).mp hz
  · obtain ⟨v, b', hb'_odd, hb_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b ≠ 0)
    rcases le_or_gt v a with hva | hav
    · have hz_eq : z = ((2 ^ (a - v) : ℕ) : ℚ) / (b' : ℚ) := by
        rw [h, hb_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        have hpow : (2 : ℚ) ^ a = (2 : ℚ) ^ v * (2 : ℚ) ^ (a - v) := by
          rw [← pow_add, Nat.add_sub_cancel' hva]
        rw [hpow]; field_simp
      have hlt : 2 ^ (a - v) < b' := by
        exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hb'_odd.pos : (0 : ℚ) < b')).mp (hz_eq ▸ hz1)
      refine ⟨a - v, b', hb'_odd.pos, Or.inr hb'_odd, fun h0 ↦ ?_, Or.inl ⟨hlt, ?_⟩⟩
      · simp only [h0, pow_zero] at hlt; omega
      · simpa [Nat.cast_pow] using hz_eq
    · have hz_eq : z = 1 / ((2 ^ (v - a) * b' : ℕ) : ℚ) := by
        rw [h, hb_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        have hpow : (2 : ℚ) ^ v = (2 : ℚ) ^ a * (2 : ℚ) ^ (v - a) := by
          rw [← pow_add, Nat.add_sub_cancel' hav.le]
        rw [hpow]; field_simp
      have h2le : 2 ≤ 2 ^ (v - a) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (v - a) := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : 1 < 2 ^ (v - a) * b' := by nlinarith [hb'_odd.pos]
      refine ⟨0, 2 ^ (v - a) * b', by omega, Or.inl rfl, fun _ ↦ by omega, Or.inl ⟨?_, ?_⟩⟩
      · simpa using hlt
      · simpa using hz_eq
  · obtain ⟨v, b', hb'_odd, hb_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b ≠ 0)
    have hlt_b : b < 2 ^ a := by
      exact_mod_cast (div_lt_one (by positivity : (0 : ℚ) < 2 ^ a)).mp (h ▸ hz1)
    have hva : v < a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_le_of_lt (hb_eq ▸ Nat.le_mul_of_pos_right _ hb'_odd.pos) hlt_b)
    have hlt' : b' < 2 ^ (a - v) := by
      have h2a : 2 ^ a = 2 ^ v * 2 ^ (a - v) := by rw [← pow_add, Nat.add_sub_cancel' hva.le]
      rw [hb_eq, h2a] at hlt_b
      exact Nat.lt_of_mul_lt_mul_left hlt_b
    refine ⟨a - v, b', hb'_odd.pos, Or.inr hb'_odd, fun h0 ↦ by omega,
      Or.inr ⟨by omega, hlt', ?_⟩⟩
    rw [h, hb_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℚ) ^ a = (2 : ℚ) ^ v * (2 : ℚ) ^ (a - v) := by
      rw [← pow_add, Nat.add_sub_cancel' hva.le]
    rw [hpow]; field_simp

/-! ### 2. Rational Tangent Denominator Bound and Single-Term Irrationality -/

private lemma gaussianInt_unit_cases (u : GaussianIntˣ) :
    (u : GaussianInt) = 1 ∨ (u : GaussianInt) = -1 ∨
      (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
  have hn : Zsqrtd.norm (u : GaussianInt) = 1 :=
    (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) (u : GaussianInt)).mpr u.isUnit
  rw [Zsqrtd.norm_def] at hn
  generalize (u : GaussianInt) = w at hn ⊢
  obtain ⟨x, y⟩ := w
  have hsq : x ^ 2 + y ^ 2 = 1 := by simp only at hn; linear_combination hn
  rcases eq_or_ne y 0 with rfl | hy
  · rcases sq_eq_one_iff.mp (by linear_combination hsq : x ^ 2 = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · have hx0 : x = 0 := by nlinarith [sq_abs y, Int.one_le_abs hy, sq_nonneg x]
    subst hx0
    rcases sq_eq_one_iff.mp (by linear_combination hsq : y ^ 2 = 1) with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private lemma gaussianInt_sq_add_sq_odd_prime_not_dvd {A B : ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hcop : IsCoprime A B) (heq : (⟨B, A⟩ : GaussianInt) ^ d = (⟨B, -A⟩ : GaussianInt) ^ d) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ B.natAbs ^ 2 + A.natAbs ^ 2) := by
  intro p hp hp2 hp_dvd
  set α : GaussianInt := ⟨B, A⟩
  have hstar : star α = ⟨B, -A⟩ := rfl
  have hp_dvd_G : (p : GaussianInt) ∣ α * star α := by
    obtain ⟨m, hm⟩ := hp_dvd
    refine ⟨(m : GaussianInt), ?_⟩
    have hmZ : B ^ 2 + A ^ 2 = (p : ℤ) * (m : ℤ) := by
      have hm1 : ((B.natAbs ^ 2 + A.natAbs ^ 2 : ℕ) : ℤ) = ((p * m : ℕ) : ℤ) := by
        exact_mod_cast hm
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq,
        Nat.cast_mul] at hm1
      exact hm1
    have hnorm : α * star α = ⟨B ^ 2 + A ^ 2, 0⟩ := by
      rw [hstar]; ext <;> simp [α] <;> ring
    have hcast : (⟨B ^ 2 + A ^ 2, 0⟩ : GaussianInt) = ((B ^ 2 + A ^ 2 : ℤ) : GaussianInt) := rfl
    rw [hnorm, hcast, hmZ, Int.cast_mul]
    simp
  have hp_not_unit : ¬ IsUnit (p : GaussianInt) := by
    intro hpu
    have hn := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) (p : GaussianInt)).mpr hpu
    have hp_norm : Zsqrtd.norm (p : GaussianInt) = (p : ℤ) ^ 2 := by
      rw [Zsqrtd.norm_def]; simp [sq]
    have hp2_ge : 4 ≤ (p : ℤ) ^ 2 := by nlinarith [hp.two_le]
    linarith
  have hp_ne : (p : GaussianInt) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨q, hq_irr, hq_dvd_p⟩ := WfDvdMonoid.exists_irreducible_factor hp_not_unit hp_ne
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq_dvd_prod : q ∣ α * star α := hq_dvd_p.trans hp_dvd_G
  have hd0 : d ≠ 0 := by omega
  have hq_dvd_both : q ∣ α ∧ q ∣ star α := by
    rcases hq_prime.dvd_or_dvd hq_dvd_prod with hqα | hqs
    · exact ⟨hqα, hq_prime.dvd_of_dvd_pow (heq ▸ hqα.pow hd0)⟩
    · exact ⟨hq_prime.dvd_of_dvd_pow (heq.symm ▸ hqs.pow hd0), hqs⟩
  obtain ⟨x, y, hxy⟩ := hcop
  have htwo_eq : (2 : GaussianInt) =
      (⟨y, 0⟩ : GaussianInt) * (α + star α) - (⟨x, 0⟩ : GaussianInt) * ⟨0, 1⟩ * (α - star α) := by
    rw [hstar]
    ext
    · simp only [α, Zsqrtd.re_ofNat, Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_add,
        Zsqrtd.im_mul, Zsqrtd.im_sub]
      linear_combination -2 * hxy
    · simp [α]
  have hq_dvd_two : q ∣ (2 : GaussianInt) := by
    rw [htwo_eq]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_add hq_dvd_both.1 hq_dvd_both.2) _)
      (dvd_mul_of_dvd_right (dvd_sub hq_dvd_both.1 hq_dvd_both.2) _)
  have hq_norm_dvd_p2 : q.norm.natAbs ∣ p ^ 2 := by
    obtain ⟨r, hr⟩ := hq_dvd_p
    have hnorm : q.norm.natAbs * r.norm.natAbs = p ^ 2 := by
      have hn := congrArg Zsqrtd.norm hr
      rw [Zsqrtd.norm_mul] at hn
      have hpn : Zsqrtd.norm (p : GaussianInt) = (p : ℤ) ^ 2 := by rw [Zsqrtd.norm_def]; simp [sq]
      rw [hpn] at hn
      have hnat : ((q.norm.natAbs * r.norm.natAbs : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm, ← hn]
        push_cast; rfl
      exact_mod_cast hnat
    exact ⟨r.norm.natAbs, hnorm.symm⟩
  have hq_norm_dvd_4 : q.norm.natAbs ∣ 4 := by
    obtain ⟨r, hr⟩ := hq_dvd_two
    have hnorm : q.norm.natAbs * r.norm.natAbs = 4 := by
      have hn := congrArg Zsqrtd.norm hr
      rw [Zsqrtd.norm_mul] at hn
      have h2n : Zsqrtd.norm (2 : GaussianInt) = 4 := by rw [Zsqrtd.norm_def]; norm_num
      rw [h2n] at hn
      have hnat : ((q.norm.natAbs * r.norm.natAbs : ℕ) : ℤ) = ((4 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm, ← hn]
        rfl
      exact_mod_cast hnat
    exact ⟨r.norm.natAbs, hnorm.symm⟩
  have hcop_p4 : Nat.Coprime (p ^ 2) 4 :=
    ((hp.coprime_iff_not_dvd.mpr fun h ↦
      hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)).pow_left 2).pow_right 2
  have hq_norm_one : q.norm.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (hcop_p4.gcd_eq_one ▸ Nat.dvd_gcd hq_norm_dvd_p2 hq_norm_dvd_4)
  exact hq_irr.not_isUnit (Zsqrtd.norm_eq_one_iff.mp hq_norm_one)

private lemma exp_two_I_of_tan_eq_div {θ : ℝ} {A B : ℤ} (hcos : cos θ ≠ 0)
    (hB : (0 : ℝ) < (B : ℝ)) (htan : tan θ = (A : ℝ) / (B : ℝ)) :
    Complex.exp (2 * Complex.I * (θ : ℂ)) =
      ((B : ℂ) + Complex.I * (A : ℂ)) / ((B : ℂ) - Complex.I * (A : ℂ)) ∧
      (B : ℂ) - Complex.I * (A : ℂ) ≠ 0 := by
  have hB_ne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have hcosC : (cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hsc : (B : ℂ) * (sin θ : ℂ) = (A : ℂ) * (cos θ : ℂ) := by
    have hr' : sin θ / cos θ = (A : ℝ) / (B : ℝ) := by rwa [← tan_eq_sin_div_cos]
    exact_mod_cast (by linarith [(div_eq_div_iff hcos hB.ne').mp hr'] :
      (B : ℝ) * sin θ = (A : ℝ) * cos θ)
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) =
      ((cos θ : ℂ) / (B : ℂ)) * ((B : ℂ) + Complex.I * (A : ℂ)) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      div_mul_eq_mul_div, eq_div_iff hB_ne]
    linear_combination Complex.I * hsc
  have hexp_neg : Complex.exp (-Complex.I * (θ : ℂ)) =
      ((cos θ : ℂ) / (B : ℂ)) * ((B : ℂ) - Complex.I * (A : ℂ)) := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg,
      Complex.ofReal_neg, div_mul_eq_mul_div, eq_div_iff hB_ne]
    linear_combination -Complex.I * hsc
  have hBmA_ne : (B : ℂ) - Complex.I * (A : ℂ) ≠ 0 := fun h0 ↦
    hB.ne' (by simpa using congrArg Complex.re h0)
  refine ⟨?_, hBmA_ne⟩
  rw [show 2 * Complex.I * (θ : ℂ) = Complex.I * (θ : ℂ) - (-Complex.I * (θ : ℂ)) by ring,
    Complex.exp_sub, hexp_pos, hexp_neg]
  have hcb : (cos θ : ℂ) / (B : ℂ) ≠ 0 := div_ne_zero hcosC hB_ne
  field_simp [hcb, hBmA_ne]

/-- If `c : ℤ`, `d : ℕ`, `1 ≤ d`, `Nat.Coprime c.natAbs d`, `cos (c * π / d) ≠ 0`, and
`tan (c * π / d) = r` for some `r : ℚ`, then `d ∈ ({1, 2, 4} : Set ℕ)` (moreover `d ∈ {1, 4}`,
`Nat.totient d ≤ 2`, `d ∈ {1, 2, 3, 4, 6}`, `d ∣ 12`) and
`tan (c * π / d) ∈ ({0, 1, -1} : Set ℝ)`. -/
theorem rat_tan_mul_pi_div_cases {c : ℤ} {d : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime c.natAbs d)
    (hcos : cos ((c : ℝ) * π / (d : ℝ)) ≠ 0) (htan : ∃ r : ℚ, tan ((c : ℝ) * π / (d : ℝ)) = r) :
    d ∈ ({1, 2, 4} : Set ℕ) ∧ Nat.totient d ≤ 2 ∧ d ∈ ({1, 2, 3, 4, 6} : Set ℕ) ∧ d ∣ 12 ∧
      tan ((c : ℝ) * π / (d : ℝ)) ∈ ({0, 1, -1} : Set ℝ) := by
  obtain ⟨r, hr⟩ := htan
  set θ : ℝ := (c : ℝ) * π / (d : ℝ)
  set A : ℤ := r.num
  set B : ℤ := (r.den : ℤ)
  have htanAB : tan θ = (A : ℝ) / (B : ℝ) := by
    rw [hr, ← Rat.num_div_den r]; push_cast; rfl
  obtain ⟨hexp_ratio, hBmA_ne⟩ :=
    exp_two_I_of_tan_eq_div hcos (Nat.cast_pos.mpr r.den_pos) htanAB
  have hpow_one :
      (((B : ℂ) + Complex.I * (A : ℂ)) / ((B : ℂ) - Complex.I * (A : ℂ))) ^ d = 1 := by
    rw [← hexp_ratio, ← Complex.exp_nat_mul]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (d : ℂ) * (2 * Complex.I * (θ : ℂ)) = (c : ℂ) * (2 * π * Complex.I) := by
      simp only [θ]; push_cast; field_simp [hd0]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have heqG : (⟨B, A⟩ : GaussianInt) ^ d = (⟨B, -A⟩ : GaussianInt) ^ d := by
    apply GaussianInt.toComplex_injective
    have hp1 : ((⟨B, A⟩ : GaussianInt) : ℂ) = (B : ℂ) + Complex.I * (A : ℂ) := by
      rw [GaussianInt.toComplex_def']; ring
    have hp2 : ((⟨B, -A⟩ : GaussianInt) : ℂ) = (B : ℂ) - Complex.I * (A : ℂ) := by
      rw [GaussianInt.toComplex_def']; push_cast; ring
    rw [map_pow, map_pow, hp1, hp2]
    exact (div_eq_one_iff_eq (pow_ne_zero d hBmA_ne)).mp (by rwa [← div_pow])
  have hno_odd := gaussianInt_sq_add_sq_odd_prime_not_dvd hd
    (Int.isCoprime_iff_nat_coprime.mpr r.reduced) heqG
  set N : ℕ := B.natAbs ^ 2 + A.natAbs ^ 2
  have hN_ne : N ≠ 0 := by have : 1 ≤ B.natAbs := r.den_pos; dsimp [N]; positivity
  obtain ⟨k, m, hm_odd, hNm⟩ := Nat.exists_eq_two_pow_mul_odd hN_ne
  have hm1 : m = 1 := by
    by_contra hm_ne
    exact hno_odd m.minFac (Nat.minFac_prime hm_ne)
      (fun h2 ↦ (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr (h2 ▸ Nat.minFac_dvd m)))
      ((Nat.minFac_dvd m).trans ⟨2 ^ k, by rw [mul_comm, hNm]⟩)
  have hN2k : N = 2 ^ k := by rw [hNm, hm1, mul_one]
  have hr_cases : r = 0 ∨ r = 1 ∨ r = -1 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hBA : B.natAbs = 1 ∧ A.natAbs = 0 := by
        have h1 : B.natAbs ^ 2 + A.natAbs ^ 2 = 1 := hN2k
        have hB1 : 1 ≤ B.natAbs := r.den_pos
        constructor <;> nlinarith
      left; rw [← Rat.num_div_den r, show r.num = 0 from Int.natAbs_eq_zero.mp hBA.2]; simp
    · rcases eq_or_ne k 1 with rfl | hk1
      · have hBA : B.natAbs = 1 ∧ A.natAbs = 1 := by
          have h2 : B.natAbs ^ 2 + A.natAbs ^ 2 = 2 := hN2k
          have hB1 : 1 ≤ B.natAbs := r.den_pos
          have hB_le : B.natAbs ≤ 1 := by nlinarith
          have hA_le : A.natAbs ≤ 1 := by nlinarith
          have hA_ge : 1 ≤ A.natAbs := by
            by_contra hlt; have : A.natAbs = 0 := by omega
            nlinarith
          exact ⟨by omega, by omega⟩
        rcases Int.natAbs_eq_iff.mp hBA.2 with hA1 | hA1
        · right; left; rw [← Rat.num_div_den r, show r.den = 1 from hBA.1, show r.num = 1 from hA1]
          norm_num
        · right; right
          rw [← Rat.num_div_den r, show r.den = 1 from hBA.1, show r.num = -1 from hA1]; norm_num
      · exfalso
        have h4N : 4 ∣ N := hN2k ▸ dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 (by omega))
        have hmod4 : B.natAbs % 2 = 0 ∧ A.natAbs % 2 = 0 := by
          have hmod := Nat.dvd_iff_mod_eq_zero.mp h4N
          have hb_mod : B.natAbs % 4 < 4 := Nat.mod_lt _ (by decide)
          have ha_mod : A.natAbs % 4 < 4 := Nat.mod_lt _ (by decide)
          have hsq_mod : ((B.natAbs % 4) ^ 2 + (A.natAbs % 4) ^ 2) % 4 = 0 := by
            rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, hmod]
          interval_cases hb4 : B.natAbs % 4 <;> interval_cases ha4 : A.natAbs % 4 <;>
            simp_all <;> omega
        have h2_gcd : 2 ∣ Nat.gcd r.num.natAbs r.den :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hmod4.2) (Nat.dvd_of_mod_eq_zero hmod4.1)
        rw [r.reduced.gcd_eq_one] at h2_gcd; omega
  have hd_cases : d ∈ ({1, 2, 4} : Set ℕ) := by
    rcases hr_cases with rfl | hr1
    · obtain ⟨m, hm⟩ := (tan_eq_zero_iff' hcos).mp (by simpa using hr)
      have hc_eq : c = d * m := by
        have hpi : π ≠ 0 := pi_ne_zero
        have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm' : (m : ℝ) * π = (c : ℝ) * π / (d : ℝ) := hm
        exact_mod_cast (show (c : ℝ) = ((d * m : ℤ) : ℝ) by
          push_cast; field_simp [hpi, hdR] at hm' ⊢; linarith)
      have hd_dvd_c : d ∣ c.natAbs := ⟨m.natAbs, by rw [hc_eq, Int.natAbs_mul, Int.natAbs_natCast]⟩
      simp [Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd_dvd_c dvd_rfl)]
    · have htan_sq : tan θ ^ 2 = 1 := by rcases hr1 with rfl | rfl <;> simp [hr]
      have hcos2 : cos (2 * θ) = 0 := by
        have hsc_sq : sin θ ^ 2 = cos θ ^ 2 := by
          rw [tan_eq_sin_div_cos, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hcos)] at htan_sq
          exact htan_sq
        rw [cos_two_mul', hsc_sq, sub_self]
      obtain ⟨n, hn⟩ := cos_eq_zero_iff.mp hcos2
      have hc_eq : 4 * c = d * (2 * n + 1) := by
        have hpi : π ≠ 0 := pi_ne_zero
        have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [θ] at hn
        exact_mod_cast (show (4 * c : ℝ) = (d * (2 * n + 1) : ℝ) by
          field_simp [hpi, hdR] at hn ⊢; linarith)
      have hd_dvd_4c : d ∣ 4 * c.natAbs := by
        refine ⟨(2 * n + 1).natAbs, ?_⟩
        have hnat : ((4 * c : ℤ).natAbs) = (d * (2 * n + 1)).natAbs := congrArg Int.natAbs hc_eq
        simpa [Int.natAbs_mul] using hnat
      have hd4 : d ∣ 4 := hcop.symm.dvd_of_dvd_mul_right hd_dvd_4c
      have hd_le : d ≤ 4 := Nat.le_of_dvd (by decide) hd4
      interval_cases d <;> simp_all
  refine ⟨hd_cases, ?_, ?_, ?_, ?_⟩
  · rcases hd_cases with rfl | rfl | rfl <;> decide
  · rcases hd_cases with rfl | rfl | rfl <;> simp
  · rcases hd_cases with rfl | rfl | rfl <;> decide
  · rw [hr]; rcases hr_cases with rfl | rfl | rfl <;> simp

private lemma denom_cases_of_cos_eq_zero {c : ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hcop : Nat.Coprime c.natAbs d) (hcos0 : cos ((c : ℝ) * π / (d : ℝ)) = 0) :
    d ∈ ({1, 2, 4} : Set ℕ) ∧ d ∣ 4 ∧ d ∣ 12 ∧ Nat.totient d ≤ 2 := by
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp hcos0
  have hc_eq : 2 * c = d * (2 * k + 1) := by
    have hcR : (2 * c : ℝ) = (d * (2 * k + 1) : ℝ) := by
      have hpi : π ≠ 0 := pi_ne_zero
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hpi, hdR] at hk ⊢; linarith
    exact_mod_cast hcR
  have hd_dvd_2c : d ∣ 2 * c.natAbs := by
    refine ⟨(2 * k + 1).natAbs, ?_⟩
    have hnat : ((2 * c : ℤ).natAbs) = (d * (2 * k + 1)).natAbs := congrArg Int.natAbs hc_eq
    simpa [Int.natAbs_mul] using hnat
  have hd2 : d ∣ 2 := hcop.symm.dvd_of_dvd_mul_right hd_dvd_2c
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd2
  interval_cases d <;> exact ⟨by simp, by decide, by decide, by decide⟩

/-- If `c : ℤ`, `d : ℕ`, `1 ≤ d`, `Nat.Coprime c.natAbs d`, and either `cos (c * π / d) = 0`
or `tan (c * π / d) ∈ ℚ`, then `d ∈ {1, 2, 4}` (and `d ∣ 4`, `d ∣ 12`, `Nat.totient d ≤ 2`). -/
theorem rat_mul_pi_denom_cases {c : ℤ} {d : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime c.natAbs d)
    (h : cos ((c : ℝ) * π / (d : ℝ)) = 0 ∨
      ∃ r : ℚ, tan ((c : ℝ) * π / (d : ℝ)) = r) :
    d ∈ ({1, 2, 4} : Set ℕ) ∧ d ∣ 4 ∧ d ∣ 12 ∧ Nat.totient d ≤ 2 := by
  rcases h with hcos0 | htan
  · exact denom_cases_of_cos_eq_zero hd hcop hcos0
  · by_cases hcos0 : cos ((c : ℝ) * π / (d : ℝ)) = 0
    · exact denom_cases_of_cos_eq_zero hd hcop hcos0
    · obtain ⟨hd124, htot, _, hd12, _⟩ := rat_tan_mul_pi_div_cases hd hcop hcos0 htan
      refine ⟨hd124, ?_, hd12, htot⟩
      rcases hd124 with rfl | rfl | rfl <;> decide

/-- Single-term irrationality: for every rational `z ∈ (0, 1)`, `arctan z / π` is irrational. -/
theorem arctan_rat_ne_rat_mul_pi {z : ℚ} (hz0 : 0 < z) (hz1 : z < 1) (q : ℚ) :
    arctan (z : ℝ) ≠ (q : ℝ) * π := by
  intro heq
  have hz0R : (0 : ℝ) < (z : ℝ) := Rat.cast_pos.mpr hz0
  have hz1R : (z : ℝ) < 1 := by exact_mod_cast hz1
  have hq_eq : (q.num : ℝ) * π / (q.den : ℝ) = arctan (z : ℝ) := by
    rw [heq, Rat.cast_def]; ring
  have hcos : cos ((q.num : ℝ) * π / (q.den : ℝ)) ≠ 0 := by
    rw [hq_eq]
    exact (cos_arctan_pos _).ne'
  have htan : ∃ r : ℚ, tan ((q.num : ℝ) * π / (q.den : ℝ)) = r := by
    refine ⟨z, ?_⟩
    rw [hq_eq, tan_arctan]
  obtain ⟨_, _, _, _, hval⟩ := rat_tan_mul_pi_div_cases q.den_pos q.reduced hcos htan
  rw [hq_eq, tan_arctan] at hval
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hval
  rcases hval with h0 | h1 | hneg1 <;> linarith

/-! ### 3. Gaussian-Integer Fourth/Twelfth-Power Reduction and Coprime Power Extraction -/

/-- If `1 ≤ b₁`, `1 ≤ b₂`, and
`(u₁ : ℝ) * arctan (2 ^ a₁ / b₁) + (u₂ : ℝ) * arctan (2 ^ a₂ / b₂) = (q : ℝ) * π` for `q : ℚ`,
then with `sg : ℤ := if 0 ≤ u₂ then 1 else -1`,
`⟨b₁, 2 ^ a₁⟩ ^ (4 * u₁) * ⟨b₂, sg * 2 ^ a₂⟩ ^ (4 * u₂.natAbs)` equals its conjugate in
`GaussianInt`. -/
theorem gaussianInt_four_pow_eq_of_arctan_eq {a₁ b₁ a₂ b₂ u₁ : ℕ} {u₂ : ℤ} {q : ℚ}
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (heq : (u₁ : ℝ) * arctan ((2 : ℝ) ^ a₁ / (b₁ : ℝ)) +
      (u₂ : ℝ) * arctan ((2 : ℝ) ^ a₂ / (b₂ : ℝ)) = (q : ℝ) * π) :
    let sg : ℤ := if 0 ≤ u₂ then 1 else -1
    (⟨(b₁ : ℤ), (2 : ℤ) ^ a₁⟩ : GaussianInt) ^ (4 * u₁) *
      (⟨(b₂ : ℤ), sg * (2 : ℤ) ^ a₂⟩ : GaussianInt) ^ (4 * u₂.natAbs) =
    (⟨(b₁ : ℤ), -((2 : ℤ) ^ a₁)⟩ : GaussianInt) ^ (4 * u₁) *
      (⟨(b₂ : ℤ), -(sg * (2 : ℤ) ^ a₂)⟩ : GaussianInt) ^ (4 * u₂.natAbs) := by
  intro sg
  set A₁ : ℤ := (2 : ℤ) ^ a₁
  set A₂ : ℤ := sg * (2 : ℤ) ^ a₂
  set θ₁ : ℝ := arctan ((A₁ : ℝ) / ((b₁ : ℤ) : ℝ))
  set θ₂ : ℝ := arctan ((A₂ : ℝ) / ((b₂ : ℤ) : ℝ))
  have hu₂_eq : (u₂ : ℝ) * arctan ((2 : ℝ) ^ a₂ / (b₂ : ℝ)) = (u₂.natAbs : ℝ) * θ₂ := by
    simp only [θ₂, A₂, sg]
    split_ifs with h0
    · rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ u₂)]
      push_cast; rw [one_mul]
    · rw [Nat.cast_natAbs, Int.cast_abs,
        abs_of_neg (by exact_mod_cast lt_of_not_ge h0 : (u₂ : ℝ) < 0)]
      push_cast
      rw [show (-1 : ℝ) * (2 : ℝ) ^ a₂ / (b₂ : ℝ) = -((2 : ℝ) ^ a₂ / (b₂ : ℝ)) by ring, arctan_neg]
      ring
  set Θ : ℝ := (u₁ : ℝ) * θ₁ + (u₂.natAbs : ℝ) * θ₂
  have hΘ_eq : Θ = (q.num : ℝ) * π / (q.den : ℝ) := by
    have h1 : Θ = (q : ℝ) * π := by
      simp only [Θ, θ₁, A₁, ← hu₂_eq]; push_cast at heq ⊢; exact heq
    rw [h1, Rat.cast_def]; ring
  set α : GaussianInt := ⟨(b₁ : ℤ), A₁⟩
  set β : GaussianInt := ⟨(b₂ : ℤ), A₂⟩
  set W : GaussianInt := α ^ u₁ * β ^ u₂.natAbs
  set sW : GaussianInt := star W
  have hα_ne : α ≠ 0 := fun h ↦ by have := congrArg Zsqrtd.re h; simp [α] at this; omega
  have hβ_ne : β ≠ 0 := fun h ↦ by have := congrArg Zsqrtd.re h; simp [β] at this; omega
  have hW_ne : W ≠ 0 := mul_ne_zero (pow_ne_zero _ hα_ne) (pow_ne_zero _ hβ_ne)
  have hsW_ne : (sW : ℂ) ≠ 0 := fun h ↦
    hW_ne (star_eq_zero.mp (GaussianInt.toComplex_injective (by simpa [sW] using h)))
  have toC_eq : ∀ x : GaussianInt, (x : ℂ) = (x.re : ℂ) + Complex.I * (x.im : ℂ) := fun x ↦ by
    rw [GaussianInt.toComplex_def']; ring
  obtain ⟨hexp₁, _⟩ := exp_two_I_of_tan_eq_div (A := A₁) (B := (b₁ : ℤ)) (cos_arctan_pos _).ne'
    (by positivity) (tan_arctan _)
  obtain ⟨hexp₂, _⟩ := exp_two_I_of_tan_eq_div (A := A₂) (B := (b₂ : ℤ)) (cos_arctan_pos _).ne'
    (by positivity) (tan_arctan _)
  have hexp₁' :
      Complex.exp (2 * Complex.I * (θ₁ : ℂ)) = (α : ℂ) / ((star α : GaussianInt) : ℂ) := by
    rw [hexp₁, toC_eq α, toC_eq (star α)]; simp [α]; ring
  have hexp₂' :
      Complex.exp (2 * Complex.I * (θ₂ : ℂ)) = (β : ℂ) / ((star β : GaussianInt) : ℂ) := by
    rw [hexp₂, toC_eq β, toC_eq (star β)]; simp [β]; ring
  have hexpΘ : Complex.exp (2 * Complex.I * (Θ : ℂ)) = (W : ℂ) / (sW : ℂ) := by
    have hsplit : 2 * Complex.I * (Θ : ℂ) =
        (u₁ : ℂ) * (2 * Complex.I * (θ₁ : ℂ)) + (u₂.natAbs : ℂ) * (2 * Complex.I * (θ₂ : ℂ)) := by
      simp only [Θ]; push_cast; ring
    have hsW_mul : sW = (star α) ^ u₁ * (star β) ^ u₂.natAbs := by
      simp only [sW, W, star_mul, star_pow, mul_comm]
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, hexp₁', hexp₂',
      div_pow, div_pow, div_mul_div_comm, hsW_mul]
    simp [W]
  have hden_or : cos ((q.num : ℝ) * π / (q.den : ℝ)) = 0 ∨
      ∃ r : ℚ, tan ((q.num : ℝ) * π / (q.den : ℝ)) = r := by
    rw [← hΘ_eq]
    by_cases hcos : cos Θ = 0
    · exact Or.inl hcos
    · right
      have hcross : Complex.exp (Complex.I * (Θ : ℂ)) * (sW : ℂ) =
          Complex.exp (-Complex.I * (Θ : ℂ)) * (W : ℂ) := by
        have hdiv : Complex.exp (2 * Complex.I * (Θ : ℂ)) * (sW : ℂ) = (W : ℂ) :=
          (eq_div_iff hsW_ne).mp hexpΘ
        calc Complex.exp (Complex.I * (Θ : ℂ)) * (sW : ℂ)
            = Complex.exp (-Complex.I * (Θ : ℂ)) *
                (Complex.exp (2 * Complex.I * (Θ : ℂ)) * (sW : ℂ)) := by
              rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
          _ = Complex.exp (-Complex.I * (Θ : ℂ)) * (W : ℂ) := by rw [hdiv]
      have hsc : (W.re : ℝ) * sin Θ = (W.im : ℝ) * cos Θ := by
        have hsW_re : sW.re = W.re := rfl
        have hsW_im : sW.im = -W.im := rfl
        rw [mul_comm Complex.I, Complex.exp_mul_I,
          show -Complex.I * (Θ : ℂ) = ((-Θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, cos_neg, sin_neg, Complex.ofReal_neg, toC_eq W,
          toC_eq sW, hsW_re, hsW_im] at hcross
        have him := congrArg Complex.im hcross
        simp only [Int.cast_neg, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.intCast_re,
          Complex.intCast_im, Complex.neg_re, Complex.neg_im, mul_zero, zero_mul, add_zero,
          zero_add, mul_one] at him
        linarith
      have hre_ne : W.re ≠ 0 := fun hre0 ↦ by
        rw [hre0, Int.cast_zero, zero_mul] at hsc
        have him0 : W.im = 0 := by exact_mod_cast (mul_eq_zero.mp hsc.symm).resolve_right hcos
        exact hW_ne (by ext <;> assumption)
      refine ⟨(W.im : ℚ) / (W.re : ℚ), ?_⟩
      rw [tan_eq_sin_div_cos, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast,
        div_eq_div_iff hcos (Int.cast_ne_zero.mpr hre_ne)]
      linarith
  obtain ⟨_, ⟨m, hm⟩, _, _⟩ := rat_mul_pi_denom_cases q.den_pos q.reduced hden_or
  have hpow4 : ((W : ℂ) / (sW : ℂ)) ^ 4 = 1 := by
    rw [← hexpΘ, ← Complex.exp_nat_mul, Nat.cast_ofNat]
    have hdR : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have harg : (4 : ℂ) * (2 * Complex.I * (Θ : ℂ)) =
        ((q.num * (m : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
      rw [hΘ_eq, show (4 : ℂ) = (q.den : ℂ) * (m : ℂ) by exact_mod_cast hm]
      push_cast; field_simp [hdR]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hW4 : W ^ 4 = sW ^ 4 := GaussianInt.toComplex_injective <| by
    rw [map_pow, map_pow]
    exact (div_eq_one_iff_eq (pow_ne_zero 4 hsW_ne)).mp (by rwa [← div_pow])
  have hsW_mul : sW = (⟨(b₁ : ℤ), -A₁⟩ : GaussianInt) ^ u₁ *
      (⟨(b₂ : ℤ), -A₂⟩ : GaussianInt) ^ u₂.natAbs := by
    simp only [sW, W, star_mul, star_pow, mul_comm]; rfl
  rw [hsW_mul] at hW4
  simpa only [W, α, β, A₁, A₂, mul_pow, ← pow_mul, Nat.mul_comm _ 4] using hW4

/-- Twelfth-power consequence (`\label{eq:u1u2}`, L304–305): under the hypotheses of
`gaussianInt_four_pow_eq_of_arctan_eq`, raising to the `12`-th power also equates the Gaussian
integer product with its conjugate. -/
theorem gaussianInt_twelve_pow_eq_of_arctan_eq {a₁ b₁ a₂ b₂ u₁ : ℕ} {u₂ : ℤ} {q : ℚ}
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (heq : (u₁ : ℝ) * arctan ((2 : ℝ) ^ a₁ / (b₁ : ℝ)) +
      (u₂ : ℝ) * arctan ((2 : ℝ) ^ a₂ / (b₂ : ℝ)) = (q : ℝ) * π) :
    let sg : ℤ := if 0 ≤ u₂ then 1 else -1
    (⟨(b₁ : ℤ), (2 : ℤ) ^ a₁⟩ : GaussianInt) ^ (12 * u₁) *
      (⟨(b₂ : ℤ), sg * (2 : ℤ) ^ a₂⟩ : GaussianInt) ^ (12 * u₂.natAbs) =
    (⟨(b₁ : ℤ), -((2 : ℤ) ^ a₁)⟩ : GaussianInt) ^ (12 * u₁) *
      (⟨(b₂ : ℤ), -(sg * (2 : ℤ) ^ a₂)⟩ : GaussianInt) ^ (12 * u₂.natAbs) := by
  intro sg
  have h4 := congrArg (· ^ 3) (gaussianInt_four_pow_eq_of_arctan_eq hb₁ hb₂ heq)
  simpa only [mul_pow, ← pow_mul, show ∀ n : ℕ, 4 * n * 3 = 12 * n from fun n ↦ by omega] using h4

private lemma associated_extract_step {a b : GaussianInt} {u₁ u₂ : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu₁ : 1 ≤ u₁) (hlt : u₁ < u₂) (hcop : Nat.Coprime u₁ u₂)
    (hassoc : Associated (a ^ u₁) (b ^ u₂))
    (ih : ∀ {a' b' : GaussianInt} {v₁ v₂ : ℕ}, v₁ + v₂ < u₁ + u₂ → a' ≠ 0 → b' ≠ 0 →
      1 ≤ v₁ → 1 ≤ v₂ → Nat.Coprime v₁ v₂ → Associated (a' ^ v₁) (b' ^ v₂) →
      ∃ γ : GaussianInt, Associated a' (γ ^ v₂) ∧ Associated b' (γ ^ v₁)) :
    ∃ γ : GaussianInt, Associated a (γ ^ u₂) ∧ Associated b (γ ^ u₁) := by
  set u₂' : ℕ := u₂ - u₁
  have hu₂_eq : u₂ = u₁ + u₂' := by omega
  obtain ⟨ζ, hζ⟩ := hassoc
  have hbu_dvd : b ^ u₁ ∣ a ^ u₁ := by
    refine ⟨b ^ u₂' * ↑ζ⁻¹, ?_⟩
    calc a ^ u₁ = a ^ u₁ * ↑ζ * ↑ζ⁻¹ := by simp
      _ = b ^ u₁ * b ^ u₂' * ↑ζ⁻¹ := by rw [hζ, hu₂_eq, pow_add]
      _ = b ^ u₁ * (b ^ u₂' * ↑ζ⁻¹) := by ring
  obtain ⟨a', rfl⟩ :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by omega : u₁ ≠ 0)).mp hbu_dvd
  have ha' : a' ≠ 0 := right_ne_zero_of_mul ha
  have hassoc' : Associated (a' ^ u₁) (b ^ u₂') := by
    refine ⟨ζ, mul_left_cancel₀ (pow_ne_zero u₁ hb) ?_⟩
    calc b ^ u₁ * (a' ^ u₁ * ↑ζ) = (b * a') ^ u₁ * ↑ζ := by ring
      _ = b ^ u₁ * b ^ u₂' := by rw [hζ, hu₂_eq, pow_add]
  have hcop' : Nat.Coprime u₁ u₂' := by
    have hcop_add : Nat.Coprime u₁ (u₁ + u₂') := hu₂_eq ▸ hcop
    rwa [Nat.coprime_self_add_right] at hcop_add
  obtain ⟨γ, hγa', hγb⟩ := ih (by omega) ha' hb hu₁ (by omega) hcop' hassoc'
  exact ⟨γ, hu₂_eq ▸ pow_add γ u₁ u₂' ▸ hγb.mul_mul hγa', hγb⟩

private lemma associated_exists_pow_of_coprime :
    ∀ s : ℕ, ∀ {a b : GaussianInt} {u₁ u₂ : ℕ}, u₁ + u₂ = s → a ≠ 0 → b ≠ 0 →
      1 ≤ u₁ → 1 ≤ u₂ → Nat.Coprime u₁ u₂ → Associated (a ^ u₁) (b ^ u₂) →
      ∃ γ : GaussianInt, Associated a (γ ^ u₂) ∧ Associated b (γ ^ u₁) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b u₁ u₂ hs ha hb hu₁ hu₂ hcop hassoc
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · exact associated_extract_step ha hb hu₁ hlt hcop hassoc
        (fun hlt' ↦ ih _ (hs ▸ hlt') rfl)
    · have hu1 : u₁ = 1 := by simpa using hcop.gcd_eq_one
      subst hu1
      exact ⟨a, by simp, by simpa using hassoc.symm⟩
    · obtain ⟨γ, hγb, hγa⟩ := associated_extract_step hb ha hu₂ hgt hcop.symm hassoc.symm
        (fun hlt' ↦ ih _ (by omega) rfl)
      exact ⟨γ, hγa, hγb⟩

/-- Coprime power extraction in `GaussianInt` (L324–330, L401–406): if `IsCoprime α (star α)`,
`IsCoprime β (star β)`, `1 ≤ u₁`, `1 ≤ u₂`, `Nat.Coprime u₁ u₂`, and
`α ^ (4 * u₁) * β ^ (4 * u₂) = (star α) ^ (4 * u₁) * (star β) ^ (4 * u₂)`, then there exist
`γ : GaussianInt` and units `ζ₁ ζ₂ : GaussianIntˣ` with `α = ↑ζ₁ * γ ^ u₂` and
`star β = ↑ζ₂ * γ ^ u₁`. -/
theorem gaussianInt_exists_pow_of_coprime_four_mul_pow_eq {α β : GaussianInt} {u₁ u₂ : ℕ}
    (hα : IsCoprime α (star α)) (hβ : IsCoprime β (star β))
    (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hcop : Nat.Coprime u₁ u₂)
    (heq : α ^ (4 * u₁) * β ^ (4 * u₂) = (star α) ^ (4 * u₁) * (star β) ^ (4 * u₂)) :
    ∃ γ : GaussianInt, ∃ ζ₁ ζ₂ : GaussianIntˣ, α = ↑ζ₁ * γ ^ u₂ ∧ star β = ↑ζ₂ * γ ^ u₁ := by
  have hα_ne : α ≠ 0 := fun h0 ↦ by obtain ⟨x, y, hxy⟩ := hα; simp [h0] at hxy
  have hsβ_ne : star β ≠ 0 := fun h0 ↦ by
    have hb0 : β = 0 := star_eq_zero.mp h0
    obtain ⟨x, y, hxy⟩ := hβ; simp [hb0] at hxy
  have hdvd1 : α ^ (4 * u₁) ∣ (star β) ^ (4 * u₂) :=
    (hα.pow (m := 4 * u₁) (n := 4 * u₁)).dvd_of_dvd_mul_left ⟨β ^ (4 * u₂), heq.symm⟩
  have hdvd2 : (star β) ^ (4 * u₂) ∣ α ^ (4 * u₁) :=
    (hβ.symm.pow (m := 4 * u₂) (n := 4 * u₂)).dvd_of_dvd_mul_left
      ⟨(star α) ^ (4 * u₁), by linear_combination heq⟩
  have hdvd1' : α ^ u₁ ∣ (star β) ^ u₂ :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 4 ≠ 0)).mp
      (by simpa only [← pow_mul, Nat.mul_comm _ 4] using hdvd1)
  have hdvd2' : (star β) ^ u₂ ∣ α ^ u₁ :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 4 ≠ 0)).mp
      (by simpa only [← pow_mul, Nat.mul_comm _ 4] using hdvd2)
  obtain ⟨γ, ⟨ζ₁, hζ₁⟩, ⟨ζ₂, hζ₂⟩⟩ := associated_exists_pow_of_coprime (u₁ + u₂) rfl hα_ne hsβ_ne
    hu₁ hu₂ hcop (associated_of_dvd_dvd hdvd1' hdvd2')
  refine ⟨γ, ζ₁⁻¹, ζ₂⁻¹, ?_, ?_⟩
  · calc α = α * ↑ζ₁ * ↑ζ₁⁻¹ := by simp [mul_assoc]
      _ = ↑ζ₁⁻¹ * γ ^ u₂ := by rw [hζ₁, mul_comm]
  · calc star β = star β * ↑ζ₂ * ↑ζ₂⁻¹ := by simp [mul_assoc]
      _ = ↑ζ₂⁻¹ * γ ^ u₁ := by rw [hζ₂, mul_comm]

end Papers.arxiv_2302_00154
