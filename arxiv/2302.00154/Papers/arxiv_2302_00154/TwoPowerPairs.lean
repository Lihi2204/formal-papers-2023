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

public import Papers.arxiv_2302_00154.TwoPowerDescent

import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
import Mathlib.Tactic.IntervalCases

/-!
# Gaussian-Integer Candidate-Pair Classification for Powers-of-Two Machin Formulas

This module formalizes the canonical dyadic-shift normalization and Gaussian-integer candidate-pair
classification of Section 2 (`\label{sec:powers2}`, `\label{theo:power2}`) of Gasull, Luca, and
Varona, *Three essays on Machin's type formulas* (`arXiv:2302.00154v2`), under standard Lean axioms
together with `LehmerSequence.biluHanrotVoutier_ge_five` (via
`LucasSequence.biluHanrotVoutier_defective` and
`Nat.sq_add_two_pow_two_mul_ne_pow_of_mod_four_eq_three` in
`PaperLib.NumberTheory.Diophantine.TwoPowerShift`).

* `exists_canonical_of_isTwoPowerShiftRat`, `canonical_pair_ne_of_ne`: canonical normalization of
  `z ∈ ℚ ∩ (0, 1)` (`\label{sec:powers2}`, lines 239–242) and pair injectivity.
* `twoPowerSporadicB`, `twoPowerSporadicB_def`, `mem_twoPowerSporadicB`: sporadic set
  `{1, 2, 3, 5, 7, 11, 41, 239}`.
* `two_power_shift_pair_cases`: candidate-pair classification across Subsections 2.2.1 (`a₁ ≥ 1`,
  lines 315–375) and 2.2.2 (`a₁ = 0`, `\label{eq:con}`, lines 377–592, including `a₁ = a₂ = 0`).
-/

public section

namespace Papers.arxiv_2302_00154

open Real

/-! ### 1. Refined Canonical Normalization and Sporadic Parameter Set -/

/-- Refined canonical normalization of `z ∈ ℚ ∩ (0, 1)` satisfying `IsTwoPowerShiftRat z` to
natural parameters `(a, b)` with `1 ≤ b`, `a = 0 ∨ Odd b`, `a = 0 → 3 ≤ b ∧ ∀ k, b ≠ 2 ^ k`, and
either `2 ^ a < b ∧ z = 2 ^ a / b` or `1 ≤ a ∧ b < 2 ^ a ∧ z = b / 2 ^ a`. -/
theorem exists_canonical_of_isTwoPowerShiftRat {z : ℚ} (hz1 : z < 1)
    (hz : IsTwoPowerShiftRat z) :
    ∃ a b : ℕ, 1 ≤ b ∧ (a = 0 ∨ Odd b) ∧ (a = 0 → 3 ≤ b ∧ ∀ k : ℕ, b ≠ 2 ^ k) ∧
      ((2 ^ a < b ∧ z = (2 : ℚ) ^ a / (b : ℚ)) ∨
        (1 ≤ a ∧ b < 2 ^ a ∧ z = (b : ℚ) / (2 : ℚ) ^ a)) := by
  obtain ⟨a₀, b₀, hb₀, hpar₀, h2₀, hrep₀⟩ := exists_normalized_of_isTwoPowerShiftRat hz1 hz
  rcases eq_or_ne a₀ 0 with rfl | ha₀
  · have hb2 : 2 ≤ b₀ := h2₀ rfl
    have hz_eq : z = 1 / (b₀ : ℚ) :=
      hrep₀.elim (fun h ↦ by simpa using h.2) (fun h ↦ by omega)
    obtain ⟨v, b', hb'_odd, hb_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b₀ ≠ 0)
    rcases eq_or_ne b' 1 with rfl | hb'1
    · have hv1 : 1 ≤ v := by
        by_contra hv0; rw [Nat.eq_zero_of_not_pos hv0] at hb_eq; omega
      refine ⟨v, 1, le_rfl, Or.inr odd_one, fun _ ↦ by omega,
        Or.inr ⟨hv1, Nat.one_lt_two_pow (by omega), ?_⟩⟩
      rw [hz_eq, hb_eq, mul_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    · have hb'3 : 3 ≤ b' := by obtain ⟨m, rfl⟩ := hb'_odd; omega
      have hb03 : 3 ≤ b₀ := by rw [hb_eq]; nlinarith [Nat.one_le_two_pow (n := v)]
      refine ⟨0, b₀, hb₀, Or.inl rfl, fun _ ↦ ⟨hb03, fun k hk ↦ ?_⟩, hrep₀⟩
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        ⟨2 ^ v, by rw [← hk, hb_eq, mul_comm]⟩
      rcases eq_or_ne j 0 with rfl | hj0
      · exact hb'1 hj
      · exact (Nat.not_even_iff_odd.mpr hb'_odd)
          (hj ▸ even_iff_two_dvd.mpr (dvd_pow_self 2 hj0))
  · exact ⟨a₀, b₀, hb₀, hpar₀, fun h0 ↦ absurd h0 ha₀, hrep₀⟩

/-- Distinct rationals `z₁ ≠ z₂` represented in canonical dyadic-shift form have distinct parameter
pairs `(a₁, b₁) ≠ (a₂, b₂)`. -/
theorem canonical_pair_ne_of_ne {z₁ z₂ : ℚ} {a₁ b₁ a₂ b₂ : ℕ} (hz : z₁ ≠ z₂)
    (h₁ : (2 ^ a₁ < b₁ ∧ z₁ = (2 : ℚ) ^ a₁ / (b₁ : ℚ)) ∨
      (1 ≤ a₁ ∧ b₁ < 2 ^ a₁ ∧ z₁ = (b₁ : ℚ) / (2 : ℚ) ^ a₁))
    (h₂ : (2 ^ a₂ < b₂ ∧ z₂ = (2 : ℚ) ^ a₂ / (b₂ : ℚ)) ∨
      (1 ≤ a₂ ∧ b₂ < 2 ^ a₂ ∧ z₂ = (b₂ : ℚ) / (2 : ℚ) ^ a₂)) :
    (a₁, b₁) ≠ (a₂, b₂) := by
  rintro hpair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  rcases h₁ with ⟨hlt₁, rfl⟩ | ⟨_, hlt₁, rfl⟩ <;>
    rcases h₂ with ⟨hlt₂, rfl⟩ | ⟨_, hlt₂, rfl⟩ <;> first | exact hz rfl | omega

/-- Finite set of sporadic `b`-parameters `{1, 2, 3, 5, 7, 11, 41, 239}` arising in the
powers-of-two Machin Diophantine descent. -/
@[expose] def twoPowerSporadicB : Finset ℕ := {1, 2, 3, 5, 7, 11, 41, 239}

/-- Explicit finset literal equation for `twoPowerSporadicB`. -/
theorem twoPowerSporadicB_def :
    twoPowerSporadicB = ({1, 2, 3, 5, 7, 11, 41, 239} : Finset ℕ) := rfl

/-- Membership characterization for `twoPowerSporadicB`. -/
@[simp, grind =]
theorem mem_twoPowerSporadicB {b : ℕ} :
    b ∈ twoPowerSporadicB ↔
      b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 11 ∨ b = 41 ∨ b = 239 := by
  rw [twoPowerSporadicB_def]; simp

/-! ### 2. Gaussian-Integer Units, Coprimality, and Odd-Case Quotients -/

private lemma gaussianInt_unit_cases (u : GaussianIntˣ) :
    (u : GaussianInt) = 1 ∨ (u : GaussianInt) = -1 ∨
      (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
  have hn := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) (u : GaussianInt)).mpr u.isUnit
  rw [Zsqrtd.norm_def] at hn
  generalize (u : GaussianInt) = w at hn ⊢
  obtain ⟨x, y⟩ := w
  have hsq : x ^ 2 + y ^ 2 = 1 := by simp only at hn; linear_combination hn
  rcases eq_or_ne y 0 with rfl | hy
  · exact (sq_eq_one_iff.mp (by linear_combination hsq : x ^ 2 = 1)).imp
      (fun h ↦ by subst h; rfl) (fun h ↦ Or.inl (by subst h; rfl))
  · obtain rfl : x = 0 := by nlinarith [sq_abs y, Int.one_le_abs hy, sq_nonneg x]
    exact Or.inr <| Or.inr <| (sq_eq_one_iff.mp (by linear_combination hsq : y ^ 2 = 1)).imp
      (fun h ↦ by subst h; rfl) (fun h ↦ by subst h; rfl)

private lemma re_im_of_eq_unit_mul {x w : GaussianInt} {ζ : GaussianIntˣ} (h : x = ↑ζ * w) :
    (x.re = w.re ∧ x.im = w.im) ∨ (x.re = -w.re ∧ x.im = -w.im) ∨
      (x.re = -w.im ∧ x.im = w.re) ∨ (x.re = w.im ∧ x.im = -w.re) := by
  rcases gaussianInt_unit_cases ζ with hζ | hζ | hζ | hζ
  · rw [h, hζ, one_mul]; exact Or.inl ⟨rfl, rfl⟩
  · rw [h, hζ, neg_one_mul]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [h, hζ]; exact Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩))
  · rw [h, hζ]; exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp⟩))

private lemma natAbs_re_im_of_eq_unit_mul {x w : GaussianInt} {ζ : GaussianIntˣ}
    (h : x = ↑ζ * w) :
    (x.re.natAbs = w.re.natAbs ∧ x.im.natAbs = w.im.natAbs) ∨
      (x.re.natAbs = w.im.natAbs ∧ x.im.natAbs = w.re.natAbs) := by
  rcases re_im_of_eq_unit_mul h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg Int.natAbs h1, congrArg Int.natAbs h2⟩
  · exact Or.inl ⟨by rw [h1, Int.natAbs_neg], by rw [h2, Int.natAbs_neg]⟩
  · exact Or.inr ⟨by rw [h1, Int.natAbs_neg], congrArg Int.natAbs h2⟩
  · exact Or.inr ⟨congrArg Int.natAbs h1, by rw [h2, Int.natAbs_neg]⟩

private lemma natAbs_sg_mul_natCast {sg : ℤ} (hsg : sg = 1 ∨ sg = -1) (n : ℕ) :
    (sg * (n : ℤ)).natAbs = n := by rcases hsg with rfl | rfl <;> simp

private lemma norm_natAbs_dvd_of_dvd {d x : GaussianInt} (h : d ∣ x) :
    d.norm.natAbs ∣ x.norm.natAbs := by
  obtain ⟨r, rfl⟩ := h; exact ⟨r.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩

private lemma norm_natAbs_of_eq_unit_mul_pow {x γ : GaussianInt} {ζ : GaussianIntˣ} {u : ℕ}
    (h : x = ↑ζ * γ ^ u) : x.norm.natAbs = γ.norm.natAbs ^ u := by
  have hu : (ζ : GaussianInt).norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr ζ.isUnit
  rw [h, Zsqrtd.norm_mul, Int.natAbs_mul, hu, one_mul]; clear h
  induction u with
  | zero => simp
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, pow_succ]

private lemma assoc_of_pow_one_one {x y γ : GaussianInt} {ζ₁ ζ₂ : GaussianIntˣ}
    (h₁ : x = ↑ζ₁ * γ ^ 1) (h₂ : y = ↑ζ₂ * γ ^ 1) : x = ↑(ζ₁ * ζ₂⁻¹) * y := by
  rw [pow_one] at h₁ h₂
  have hγ : γ = ↑ζ₂⁻¹ * y := by rw [h₂, ← mul_assoc, Units.inv_mul, one_mul]
  rw [h₁, hγ, ← mul_assoc, Units.val_mul]

private lemma assoc_sq_of_pow_one_two {x y γ : GaussianInt} {ζ₁ ζ₂ : GaussianIntˣ}
    (h₁ : x = ↑ζ₁ * γ ^ 1) (h₂ : y = ↑ζ₂ * γ ^ 2) : y = ↑(ζ₂ * (ζ₁⁻¹) ^ 2) * x ^ 2 := by
  rw [pow_one] at h₁
  have hγ : γ = ↑ζ₁⁻¹ * x := by rw [h₁, ← mul_assoc, Units.inv_mul, one_mul]
  rw [h₂, hγ, mul_pow, ← mul_assoc, ← Units.val_pow_eq_pow_val, Units.val_mul]

private lemma isCoprime_self_star_of_odd_norm {z w₁ w₂ : GaussianInt} {k : ℕ}
    (hodd : Odd z.norm.natAbs) (hlin : (w₁ * z - w₂ * star z).norm.natAbs = 2 ^ k) :
    IsCoprime z (star z) := by
  set d : GaussianInt := EuclideanDomain.gcd z (star z)
  have hd_z : d ∣ z := EuclideanDomain.gcd_dvd_left z (star z)
  have hd_sz : d ∣ star z := EuclideanDomain.gcd_dvd_right z (star z)
  have hd_pow : d.norm.natAbs ∣ 2 ^ k := hlin ▸ norm_natAbs_dvd_of_dvd
    (dvd_sub (dvd_mul_of_dvd_right hd_z w₁) (dvd_mul_of_dvd_right hd_sz w₂))
  have hcop : Nat.Coprime z.norm.natAbs (2 ^ k) := (Nat.coprime_two_right.mpr hodd).pow_right k
  have hd1 : d.norm.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (norm_natAbs_dvd_of_dvd hd_z) hd_pow)
  obtain ⟨u, hu⟩ := Zsqrtd.norm_eq_one_iff.mp hd1
  have hab := EuclideanDomain.gcd_eq_gcd_ab z (star z)
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA z (star z), ↑u⁻¹ * EuclideanDomain.gcdB z (star z), ?_⟩
  calc ↑u⁻¹ * EuclideanDomain.gcdA z (star z) * z +
        ↑u⁻¹ * EuclideanDomain.gcdB z (star z) * star z
      = ↑u⁻¹ * (z * EuclideanDomain.gcdA z (star z) +
          star z * EuclideanDomain.gcdB z (star z)) := by ring
    _ = ↑u⁻¹ * ↑u := by rw [← hab, show EuclideanDomain.gcd z (star z) = ↑u from hu.symm]
    _ = 1 := Units.inv_mul u

private lemma gaussian_shift_norm_natAbs (a b : ℕ) {sg : ℤ} (hsg : sg = 1 ∨ sg = -1) :
    (⟨(b : ℤ), sg * (2 : ℤ) ^ a⟩ : GaussianInt).norm.natAbs = b ^ 2 + 2 ^ (2 * a) := by
  have hnorm : (⟨(b : ℤ), sg * (2 : ℤ) ^ a⟩ : GaussianInt).norm =
      ((b ^ 2 + 2 ^ (2 * a) : ℕ) : ℤ) := by
    rcases hsg with rfl | rfl <;>
      { rw [Zsqrtd.norm_def]; push_cast; rw [mul_comm 2 a, pow_mul]; ring }
  rw [hnorm, Int.natAbs_natCast]

private lemma isCoprime_gaussian_shift {a b : ℕ} {sg : ℤ}
    (hpar : (1 ≤ a ∧ Odd b) ∨ (a = 0 ∧ Even b)) (hsg : sg = 1 ∨ sg = -1) :
    IsCoprime (⟨(b : ℤ), sg * (2 : ℤ) ^ a⟩ : GaussianInt)
      (star (⟨(b : ℤ), sg * (2 : ℤ) ^ a⟩ : GaussianInt)) := by
  set α : GaussianInt := ⟨(b : ℤ), sg * (2 : ℤ) ^ a⟩
  have hodd : Odd α.norm.natAbs := by
    rw [gaussian_shift_norm_natAbs a b hsg]
    rcases hpar with ⟨ha, m, rfl⟩ | ⟨rfl, m, rfl⟩
    · have h2a : 2 ^ (2 * a) = 2 * 2 ^ (2 * a - 1) := by
        conv_lhs => rw [show 2 * a = (2 * a - 1) + 1 by omega, pow_succ']
      exact ⟨2 * m ^ 2 + 2 * m + 2 ^ (2 * a - 1), by rw [h2a]; ring⟩
    · exact ⟨2 * m ^ 2, by ring⟩
  have hsub : (1 : GaussianInt) * α - (1 : GaussianInt) * star α = ⟨0, 2 * sg * (2 : ℤ) ^ a⟩ :=
    Zsqrtd.ext_iff.mpr ⟨by simp [α], by simp [α]; ring⟩
  have hn : (⟨0, 2 * sg * (2 : ℤ) ^ a⟩ : GaussianInt).norm = ((2 ^ (2 * a + 2) : ℕ) : ℤ) := by
    rcases hsg with rfl | rfl <;>
      { rw [Zsqrtd.norm_def]; push_cast; rw [pow_add, mul_comm 2 a, pow_mul]; ring }
  exact isCoprime_self_star_of_odd_norm hodd (by rw [hsub, hn, Int.natAbs_natCast])

private lemma exists_gaussian_odd_quot {b : ℕ} {sg : ℤ} (hb : Odd b) (hsg : sg = 1 ∨ sg = -1) :
    ∃ q : GaussianInt,
      (⟨1, sg⟩ : GaussianInt) * q = ⟨(b : ℤ), sg⟩ ∧
      (⟨1, -sg⟩ : GaussianInt) * star q = ⟨(b : ℤ), -sg⟩ ∧
      b ^ 2 + 1 = 2 * q.norm.natAbs ∧
      IsCoprime q (star q) := by
  obtain ⟨m, rfl⟩ := hb
  set q : GaussianInt := ⟨(m : ℤ) + 1, -sg * (m : ℤ)⟩
  have hmul1 : (⟨1, sg⟩ : GaussianInt) * q = ⟨((2 * m + 1 : ℕ) : ℤ), sg⟩ := by
    rcases hsg with rfl | rfl <;> exact Zsqrtd.ext_iff.mpr ⟨by simp [q]; ring, by simp [q]⟩
  have hmul2 : (⟨1, -sg⟩ : GaussianInt) * star q = ⟨((2 * m + 1 : ℕ) : ℤ), -sg⟩ := by
    rcases hsg with rfl | rfl <;> exact Zsqrtd.ext_iff.mpr ⟨by simp [q]; ring, by simp [q]⟩
  have hqn : q.norm.natAbs = 2 * m ^ 2 + 2 * m + 1 := by
    have hn : q.norm = ((2 * m ^ 2 + 2 * m + 1 : ℕ) : ℤ) := by
      rcases hsg with rfl | rfl <;> { rw [Zsqrtd.norm_def]; simp [q]; ring }
    rw [hn, Int.natAbs_natCast]
  refine ⟨q, hmul1, hmul2, by rw [hqn]; ring,
    isCoprime_self_star_of_odd_norm (w₁ := ⟨1, sg⟩) (w₂ := ⟨1, -sg⟩) (k := 2)
      ⟨m ^ 2 + m, by rw [hqn]; ring⟩ ?_⟩
  have hsub : (⟨((2 * m + 1 : ℕ) : ℤ), sg⟩ : GaussianInt) -
      ⟨((2 * m + 1 : ℕ) : ℤ), -sg⟩ = ⟨0, 2 * sg⟩ :=
    Zsqrtd.ext_iff.mpr ⟨by simp, by simp; ring⟩
  rw [hmul1, hmul2, hsub]; rcases hsg with rfl | rfl <;> decide

private lemma odd_quot_four_pow {b u : ℕ} {sg : ℤ} {q : GaussianInt} (hsg : sg = 1 ∨ sg = -1)
    (hq : (⟨1, sg⟩ : GaussianInt) * q = ⟨(b : ℤ), sg⟩) :
    (⟨(b : ℤ), sg⟩ : GaussianInt) ^ (4 * u) = (⟨-4, 0⟩ : GaussianInt) ^ u * q ^ (4 * u) := by
  have h4 : (⟨1, sg⟩ : GaussianInt) ^ (4 * u) = (⟨-4, 0⟩ : GaussianInt) ^ u := by
    rw [pow_mul]; congr 1; rcases hsg with rfl | rfl <;> decide
  rw [← hq, mul_pow, h4]

private lemma coprime_pos_cases {u₁ v₂ : ℕ} (hu₁ : 1 ≤ u₁) (hv₂ : 1 ≤ v₂)
    (hcop : Nat.Coprime u₁ v₂) :
    (u₁ = 1 ∧ v₂ = 1) ∨ (u₁ = 2 ∧ v₂ = 1) ∨ (u₁ = 1 ∧ v₂ = 2) ∨ (3 ≤ u₁ ∨ 3 ≤ v₂) := by
  by_cases h3 : 3 ≤ u₁ ∨ 3 ≤ v₂
  · exact Or.inr (Or.inr (Or.inr h3))
  · push Not at h3; obtain ⟨hu3, hv3⟩ := h3
    interval_cases u₁ <;> interval_cases v₂
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exfalso; simp at hcop

/-! ### 3. Case Analysis of Gaussian-Integer Descent -/

private def PairOutcome (a₁ b₁ a₂ b₂ : ℕ) : Prop :=
  (a₁ = 0 ∧ 1 ≤ a₂ ∧ b₁ = 2 ^ (a₂ + 1) + 1 ∧ b₂ = 2 ^ a₂ + 1) ∨
  (a₁ = 0 ∧ 1 ≤ a₂ ∧ b₁ = 2 ^ (a₂ + 1) - 1 ∧ b₂ = 2 ^ a₂ - 1) ∨
  (1 ≤ a₁ ∧ b₁ = 1 ∧ a₂ = a₁ + 1 ∧ b₂ = 2 ^ (2 * a₁) - 1) ∨
  (a₁ ∈ ({0, 1, 2} : Finset ℕ) ∧ a₂ ∈ ({0, 1, 2} : Finset ℕ) ∧
    b₁ ∈ twoPowerSporadicB ∧ b₂ ∈ twoPowerSporadicB)

private lemma five_pow_of_odd_norm_three_le {a b y u : ℕ} (hb : 1 ≤ b)
    (hpar : (1 ≤ a ∧ Odd b) ∨ (a = 0 ∧ Even b)) (hu3 : 3 ≤ u)
    (hnorm : b ^ 2 + 2 ^ (2 * a) = y ^ u) :
    b = 11 ∧ a = 1 ∧ y = 5 ∧ u = 3 := by
  rcases hpar with ⟨ha, hodd⟩ | ⟨rfl, _⟩
  · exact (Nat.sq_add_two_pow_two_mul_eq_pow_iff hodd ha hu3).mp hnorm
  · exact absurd (by simpa using hnorm : b ^ 2 + 1 = y ^ u) (Nat.sq_add_one_ne_pow hb (by omega))

private lemma sporadic_of_sq_add_two_pow_eq_five_pow {a b u : ℕ} (hb : 1 ≤ b)
    (hpar : (1 ≤ a ∧ Odd b) ∨ (a = 0 ∧ Even b)) (hu1 : 1 ≤ u) (hu_cop : Nat.Coprime u 3)
    (heq : b ^ 2 + 2 ^ (2 * a) = 5 ^ u) :
    a ∈ ({0, 1, 2} : Finset ℕ) ∧ b ∈ twoPowerSporadicB := by
  by_cases hu3 : 3 ≤ u
  · obtain ⟨_, _, _, rfl⟩ := five_pow_of_odd_norm_three_le hb hpar hu3 heq
    simp at hu_cop
  · interval_cases u
    · have ha1 : a ≤ 1 := by
        by_contra hgt
        have h16 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ 2 * a)
        norm_num at heq h16; nlinarith
      interval_cases a <;> norm_num at heq
      · rcases show b = 2 by nlinarith with rfl; simp
      · rcases show b = 1 by nlinarith with rfl; simp
    · have ha2 : a ≤ 2 := by
        by_contra hgt
        have h64 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 6 ≤ 2 * a)
        norm_num at heq h64; nlinarith
      interval_cases a <;> norm_num at heq
      · exfalso; have : b ≤ 4 := by nlinarith
        interval_cases b <;> omega
      · exfalso; have : b ≤ 4 := by nlinarith
        interval_cases b <;> omega
      · rcases show b = 3 by nlinarith with rfl; simp

private lemma shift_eq_unit_mul_shift_sq {a₁ b₁ a₂ b₂ : ℕ} {s₁ s₂ : ℤ} {ζ : GaussianIntˣ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (hodd₂ : Odd b₂)
    (hrel : (⟨(b₂ : ℤ), s₂ * (2 : ℤ) ^ a₂⟩ : GaussianInt) =
      ↑ζ * (⟨(b₁ : ℤ), s₁ * (2 : ℤ) ^ a₁⟩ : GaussianInt) ^ 2) :
    2 ^ a₂ = 2 ^ (a₁ + 1) * b₁ ∧ b₂ = ((b₁ : ℤ) ^ 2 - (2 : ℤ) ^ (2 * a₁)).natAbs := by
  have hsq : (⟨(b₁ : ℤ), s₁ * (2 : ℤ) ^ a₁⟩ : GaussianInt) ^ 2 =
      ⟨(b₁ : ℤ) ^ 2 - (2 : ℤ) ^ (2 * a₁), s₁ * ((2 ^ (a₁ + 1) * b₁ : ℕ) : ℤ)⟩ := by
    rcases hs₁ with rfl | rfl <;>
      exact Zsqrtd.ext_iff.mpr ⟨by simp [sq, mul_comm 2 a₁, pow_mul]; ring,
        by simp [sq, pow_add]; ring⟩
  rw [hsq] at hrel
  have him_lhs : (s₂ * (2 : ℤ) ^ a₂).natAbs = 2 ^ a₂ := by
    simpa using natAbs_sg_mul_natCast hs₂ (2 ^ a₂)
  have him_rhs := natAbs_sg_mul_natCast hs₁ (2 ^ (a₁ + 1) * b₁)
  rcases natAbs_re_im_of_eq_unit_mul hrel with ⟨h1, h2⟩ | ⟨h1, _⟩
  · simp only [Int.natAbs_natCast] at h1 h2; rw [him_lhs, him_rhs] at h2; exact ⟨h2, h1⟩
  · exfalso; simp only [Int.natAbs_natCast] at h1; rw [him_rhs] at h1
    exact (Nat.not_even_iff_odd.mpr hodd₂)
      (h1 ▸ even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) b₁))

private lemma pair_cases_both_odd_norm {a₁ b₁ a₂ b₂ u₁ v₂ : ℕ} {sg : ℤ}
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (ha : a₁ ≤ a₂) (hne : (a₁, b₁) ≠ (a₂, b₂))
    (hpar₁ : (1 ≤ a₁ ∧ Odd b₁) ∨ (a₁ = 0 ∧ Even b₁))
    (hpar₂ : (1 ≤ a₂ ∧ Odd b₂) ∨ (a₂ = 0 ∧ Even b₂))
    (h0₁ : a₁ = 0 → 3 ≤ b₁ ∧ ∀ k : ℕ, b₁ ≠ 2 ^ k) (h0₂ : a₂ = 0 → 3 ≤ b₂ ∧ ∀ k : ℕ, b₂ ≠ 2 ^ k)
    (hu₁ : 1 ≤ u₁) (hv₂ : 1 ≤ v₂) (hcop : Nat.Coprime u₁ v₂) (hsg : sg = 1 ∨ sg = -1)
    (heq4 : (⟨(b₁ : ℤ), (2 : ℤ) ^ a₁⟩ : GaussianInt) ^ (4 * u₁) *
        (⟨(b₂ : ℤ), sg * (2 : ℤ) ^ a₂⟩ : GaussianInt) ^ (4 * v₂) =
      (⟨(b₁ : ℤ), -((2 : ℤ) ^ a₁)⟩ : GaussianInt) ^ (4 * u₁) *
        (⟨(b₂ : ℤ), -(sg * (2 : ℤ) ^ a₂)⟩ : GaussianInt) ^ (4 * v₂)) :
    PairOutcome a₁ b₁ a₂ b₂ := by
  set α : GaussianInt := ⟨(b₁ : ℤ), 1 * (2 : ℤ) ^ a₁⟩
  set β : GaussianInt := ⟨(b₂ : ℤ), sg * (2 : ℤ) ^ a₂⟩
  have hnsg : -sg = 1 ∨ -sg = -1 := by rcases hsg with rfl | rfl <;> simp
  have hsβ : star β = ⟨(b₂ : ℤ), (-sg) * (2 : ℤ) ^ a₂⟩ := by ext <;> simp [β]
  have heq4' : α ^ (4 * u₁) * β ^ (4 * v₂) = (star α) ^ (4 * u₁) * (star β) ^ (4 * v₂) := by
    rw [show α = ⟨(b₁ : ℤ), (2 : ℤ) ^ a₁⟩ by simp [α]]; exact heq4
  obtain ⟨γ, ζ₁, ζ₂, hγ₁, hγ₂⟩ := gaussianInt_exists_pow_of_coprime_four_mul_pow_eq
    (isCoprime_gaussian_shift hpar₁ (Or.inl rfl)) (isCoprime_gaussian_shift hpar₂ hsg)
    hu₁ hv₂ hcop heq4'
  set y : ℕ := γ.norm.natAbs
  have hnorm₁ : b₁ ^ 2 + 2 ^ (2 * a₁) = y ^ v₂ :=
    (gaussian_shift_norm_natAbs a₁ b₁ (Or.inl rfl)).symm.trans (norm_natAbs_of_eq_unit_mul_pow hγ₁)
  have hnorm₂ : b₂ ^ 2 + 2 ^ (2 * a₂) = y ^ u₁ :=
    (gaussian_shift_norm_natAbs a₂ b₂ hnsg).symm.trans (hsβ ▸ norm_natAbs_of_eq_unit_mul_pow hγ₂)
  rcases coprime_pos_cases hu₁ hv₂ hcop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h3
  · exfalso
    have him_α : α.im.natAbs = 2 ^ a₁ := by simp [α]
    have him_sβ : (star β).im.natAbs = 2 ^ a₂ := by
      rw [hsβ]; simpa using natAbs_sg_mul_natCast hnsg (2 ^ a₂)
    rcases natAbs_re_im_of_eq_unit_mul (assoc_of_pow_one_one hγ₁ hγ₂) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [him_α, him_sβ] at h2
      exact hne (Prod.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) h2)
        (by simpa [α, β] using h1))
    · rw [him_sβ] at h1; rw [him_α] at h2
      have hb1_pow : b₁ = 2 ^ a₂ := by simpa [α] using h1
      have hb2_pow : 2 ^ a₁ = b₂ := by simpa [β] using h2
      rcases hpar₁ with ⟨_, hodd₁⟩ | ⟨rfl, _⟩
      · rcases hpar₂ with ⟨ha₂, _⟩ | ⟨rfl, _⟩
        · exact (Nat.not_even_iff_odd.mpr hodd₁)
            (hb1_pow ▸ even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
        · exact (h0₂ rfl).2 a₁ hb2_pow.symm
      · exact (h0₁ rfl).2 a₂ hb1_pow
  · rcases hpar₂ with ⟨ha₂, hodd₂⟩ | ⟨rfl, _⟩
    · obtain ⟨him_abs, hb2_abs⟩ :=
        shift_eq_unit_mul_shift_sq (Or.inl rfl) hnsg hodd₂ (hsβ ▸ assoc_sq_of_pow_one_two hγ₁ hγ₂)
      rcases hpar₁ with ⟨ha₁, hodd₁⟩ | ⟨rfl, _⟩
      · obtain rfl : b₁ = 1 := by
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
            ⟨2 ^ (a₁ + 1), by rw [him_abs, mul_comm]⟩
          rcases eq_or_ne j 0 with rfl | hj0
          · exact hj
          · exfalso; exact (Nat.not_even_iff_odd.mpr hodd₁)
              (hj ▸ even_iff_two_dvd.mpr (dvd_pow_self 2 hj0))
        rw [mul_one] at him_abs
        have hb2_eq : b₂ = 2 ^ (2 * a₁) - 1 := by
          have h2c : (2 : ℤ) ^ (2 * a₁) = ((2 ^ (2 * a₁) : ℕ) : ℤ) := by push_cast; rfl
          have hge1 : 1 ≤ 2 ^ (2 * a₁) := Nat.one_le_two_pow
          rw [hb2_abs, h2c]; norm_num; omega
        exact Or.inr (Or.inr (Or.inl ⟨ha₁, rfl,
          Nat.pow_right_injective (by decide : 2 ≤ 2) him_abs, hb2_eq⟩))
      · exfalso; rw [zero_add, pow_one] at him_abs
        have hpow : 2 ^ a₂ = 2 * 2 ^ (a₂ - 1) := by
          conv_lhs => rw [show a₂ = (a₂ - 1) + 1 by omega, pow_succ']
        exact (h0₁ rfl).2 (a₂ - 1) (by omega)
    · exact absurd (by simpa using hnorm₂ : b₂ ^ 2 + 1 = y ^ 2)
        (Nat.sq_add_one_ne_pow hb₂ (by decide : 2 ≤ 2))
  · exfalso
    rcases hpar₁ with ⟨ha₁, hodd₁⟩ | ⟨rfl, _⟩
    · obtain ⟨him_abs, _⟩ := shift_eq_unit_mul_shift_sq hnsg (Or.inl rfl) hodd₁
        (hsβ ▸ assoc_sq_of_pow_one_two hγ₂ hγ₁)
      have hle := Nat.le_mul_of_pos_right (2 ^ (a₂ + 1)) hb₂
      have hgt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self a₂)
      have ha_gt : a₂ < a₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      omega
    · exact Nat.sq_add_one_ne_pow hb₁ (by decide : 2 ≤ 2)
        (by simpa using hnorm₁ : b₁ ^ 2 + 1 = y ^ 2)
  · rcases h3 with hu3 | hv3
    · obtain ⟨rfl, rfl, hy, rfl⟩ := five_pow_of_odd_norm_three_le hb₂ hpar₂ hu3 hnorm₂
      obtain ⟨ha₁_m, hb₁_m⟩ :=
        sporadic_of_sq_add_two_pow_eq_five_pow hb₁ hpar₁ hv₂ hcop.symm (hy ▸ hnorm₁)
      exact Or.inr (Or.inr (Or.inr ⟨ha₁_m, by simp, hb₁_m, by simp⟩))
    · obtain ⟨rfl, rfl, hy, rfl⟩ := five_pow_of_odd_norm_three_le hb₁ hpar₁ hv3 hnorm₁
      obtain ⟨ha₂_m, hb₂_m⟩ :=
        sporadic_of_sq_add_two_pow_eq_five_pow hb₂ hpar₂ hu₁ hcop (hy ▸ hnorm₂)
      exact Or.inr (Or.inr (Or.inr ⟨by simp, ha₂_m, by simp, hb₂_m⟩))

private lemma odd_first_one_two_sporadic {b₁ a₂ b₂ : ℕ} {s : ℤ} (ζ : GaussianIntˣ)
    (h0₂ : a₂ = 0 → 3 ≤ b₂ ∧ ∀ k : ℕ, b₂ ≠ 2 ^ k) (hs : s = 1 ∨ s = -1)
    (hrel : (⟨(b₁ : ℤ), 1⟩ : GaussianInt) =
      ↑ζ * ((⟨1, 1⟩ : GaussianInt) * (⟨(b₂ : ℤ), s * (2 : ℤ) ^ a₂⟩ : GaussianInt) ^ 2)) :
    a₂ ∈ ({0, 1, 2} : Finset ℕ) ∧ b₁ ∈ twoPowerSporadicB ∧ b₂ ∈ twoPowerSporadicB := by
  set P : ℤ := ((b₂ : ℤ) - s * (2 : ℤ) ^ a₂) ^ 2 - (2 : ℤ) ^ (2 * a₂ + 1)
  set Q : ℤ := ((b₂ : ℤ) + s * (2 : ℤ) ^ a₂) ^ 2 - (2 : ℤ) ^ (2 * a₂ + 1)
  have hprod : (⟨1, 1⟩ : GaussianInt) * (⟨(b₂ : ℤ), s * (2 : ℤ) ^ a₂⟩ : GaussianInt) ^ 2 =
      ⟨P, Q⟩ := by
    rcases hs with rfl | rfl <;>
      exact Zsqrtd.ext_iff.mpr ⟨by simp [P, sq, pow_add, mul_comm 2 a₂, pow_mul]; ring,
        by simp [Q, sq, pow_add, mul_comm 2 a₂, pow_mul]; ring⟩
  rw [hprod] at hrel
  have hexists_t : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      ((((b₂ : ℤ) + t * (2 : ℤ) ^ a₂) ^ 2 - (2 : ℤ) ^ (2 * a₂ + 1) = 1 ∨
          ((b₂ : ℤ) + t * (2 : ℤ) ^ a₂) ^ 2 - (2 : ℤ) ^ (2 * a₂ + 1) = -1) ∧
        b₁ = (((b₂ : ℤ) - t * (2 : ℤ) ^ a₂) ^ 2 - (2 : ℤ) ^ (2 * a₂ + 1)).natAbs) := by
    have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
    have hP_eq : P = ((b₂ : ℤ) + (-s) * (2 : ℤ) ^ a₂) ^ 2 - (2 : ℤ) ^ (2 * a₂ + 1) := by
      simp [P]; ring
    have hQ_eq : Q = ((b₂ : ℤ) - (-s) * (2 : ℤ) ^ a₂) ^ 2 - (2 : ℤ) ^ (2 * a₂ + 1) := by simp [Q]
    rcases re_im_of_eq_unit_mul hrel with ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre, him⟩ <;>
      dsimp at hre him
    · exact ⟨s, hs, Or.inl him.symm, by rw [← Int.natAbs_natCast b₁, hre]⟩
    · exact ⟨s, hs, Or.inr (by linarith), by rw [← Int.natAbs_natCast b₁, hre, Int.natAbs_neg]⟩
    · exact ⟨-s, hns, Or.inl (by rw [← hP_eq]; linarith),
        by rw [← hQ_eq, ← Int.natAbs_natCast b₁, hre, Int.natAbs_neg]⟩
    · exact ⟨-s, hns, Or.inr (by rw [← hP_eq]; linarith),
        by rw [← hQ_eq, ← Int.natAbs_natCast b₁, hre]⟩
  obtain ⟨t, ht, heq_pm, hb₁_abs⟩ := hexists_t
  set z : ℕ := ((b₂ : ℤ) + t * (2 : ℤ) ^ a₂).natAbs
  rcases heq_pm with heq1 | heqm1
  · have hz_sq : z ^ 2 = 2 ^ (2 * a₂ + 1) + 1 := by
      exact_mod_cast (show ((z ^ 2 : ℕ) : ℤ) = ((2 ^ (2 * a₂ + 1) + 1 : ℕ) : ℤ) by
        rw [Nat.cast_pow, Int.natAbs_sq]; push_cast; linarith)
    have hz2 : 2 ≤ z := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ 2 * a₂ + 1); nlinarith
    obtain ⟨hz3, _, _⟩ := (Nat.pow_sub_one_eq_two_pow_iff hz2 (by decide : 2 ≤ 2)).mp
      (by omega : z ^ 2 - 1 = 2 ^ (2 * a₂ + 1))
    obtain rfl : a₂ = 1 := by omega
    have hz3' : ((b₂ : ℤ) + t * 2).natAbs = 3 := by simpa [z] using hz3
    rcases ht with rfl | rfl
    · rcases show b₂ = 1 by omega with rfl; norm_num at hb₁_abs; subst hb₁_abs; simp
    · rcases show b₂ = 5 by omega with rfl; norm_num at hb₁_abs; subst hb₁_abs; simp
  · exfalso
    have hz_sq : z ^ 2 + 1 = 2 ^ (2 * a₂ + 1) := by
      exact_mod_cast (show ((z ^ 2 + 1 : ℕ) : ℤ) = ((2 ^ (2 * a₂ + 1) : ℕ) : ℤ) by
        rw [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq, Nat.cast_one]; push_cast; linarith)
    rcases le_or_gt 2 z with hz2 | hlt2
    · exact Nat.pow_add_one_ne_two_pow hz2 (by decide : 2 ≤ 2) hz_sq
    · obtain rfl : a₂ = 0 := by
        have hle2 : z ^ 2 + 1 ≤ 2 := by interval_cases z <;> omega
        by_contra ha_ne
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ 2 * a₂ + 1); omega
      have hb2_ge3 : 3 ≤ b₂ := (h0₂ rfl).1
      rcases ht with rfl | rfl <;> { dsimp [z] at hlt2; omega }

private lemma pair_cases_odd_first_odd_norm_second {b₁ a₂ b₂ u₁ v₂ : ℕ} {sg : ℤ}
    (hb₁_odd : Odd b₁) (hb₂ : 1 ≤ b₂) (hpar₂ : (1 ≤ a₂ ∧ Odd b₂) ∨ (a₂ = 0 ∧ Even b₂))
    (h0₁ : 3 ≤ b₁ ∧ ∀ k : ℕ, b₁ ≠ 2 ^ k) (h0₂ : a₂ = 0 → 3 ≤ b₂ ∧ ∀ k : ℕ, b₂ ≠ 2 ^ k)
    (hu₁ : 1 ≤ u₁) (hv₂ : 1 ≤ v₂) (hcop : Nat.Coprime u₁ v₂) (hsg : sg = 1 ∨ sg = -1)
    (heq4 : (⟨(b₁ : ℤ), 1⟩ : GaussianInt) ^ (4 * u₁) *
        (⟨(b₂ : ℤ), sg * (2 : ℤ) ^ a₂⟩ : GaussianInt) ^ (4 * v₂) =
      (⟨(b₁ : ℤ), -1⟩ : GaussianInt) ^ (4 * u₁) *
        (⟨(b₂ : ℤ), -(sg * (2 : ℤ) ^ a₂)⟩ : GaussianInt) ^ (4 * v₂)) :
    PairOutcome 0 b₁ a₂ b₂ := by
  obtain ⟨q₁, hq₁_mul, hsq₁_mul, hq₁_norm, hq₁_cop⟩ := exists_gaussian_odd_quot hb₁_odd (Or.inl rfl)
  set β : GaussianInt := ⟨(b₂ : ℤ), sg * (2 : ℤ) ^ a₂⟩
  have hnsg : -sg = 1 ∨ -sg = -1 := by rcases hsg with rfl | rfl <;> simp
  have hsβ : star β = ⟨(b₂ : ℤ), (-sg) * (2 : ℤ) ^ a₂⟩ := by ext <;> simp [β]
  have heq4' : q₁ ^ (4 * u₁) * β ^ (4 * v₂) = (star q₁) ^ (4 * u₁) * (star β) ^ (4 * v₂) := by
    rw [odd_quot_four_pow (Or.inl rfl) hq₁_mul, odd_quot_four_pow (Or.inr rfl) hsq₁_mul,
      mul_assoc, mul_assoc] at heq4
    exact mul_left_cancel₀ (pow_ne_zero u₁ (by decide : (⟨-4, 0⟩ : GaussianInt) ≠ 0)) heq4
  obtain ⟨γ, ζ₁, ζ₂, hγ₁, hγ₂⟩ := gaussianInt_exists_pow_of_coprime_four_mul_pow_eq
    hq₁_cop (isCoprime_gaussian_shift hpar₂ hsg) hu₁ hv₂ hcop heq4'
  set y : ℕ := γ.norm.natAbs
  have hnorm₁ : b₁ ^ 2 + 1 = 2 * y ^ v₂ :=
    hq₁_norm.trans (by rw [norm_natAbs_of_eq_unit_mul_pow hγ₁])
  have hnorm₂ : b₂ ^ 2 + 2 ^ (2 * a₂) = y ^ u₁ :=
    (gaussian_shift_norm_natAbs a₂ b₂ hnsg).symm.trans (hsβ ▸ norm_natAbs_of_eq_unit_mul_pow hγ₂)
  rcases coprime_pos_cases hu₁ hv₂ hcop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h3
  · have hrel : (⟨(b₁ : ℤ), 1⟩ : GaussianInt) =
        ↑(ζ₁ * ζ₂⁻¹) * ⟨(b₂ : ℤ) + sg * (2 : ℤ) ^ a₂, (b₂ : ℤ) - sg * (2 : ℤ) ^ a₂⟩ := by
      rw [← hq₁_mul, assoc_of_pow_one_one hγ₁ hγ₂, hsβ]
      exact Zsqrtd.ext_iff.mpr ⟨by simp; ring, by simp; ring⟩
    have h2pos : (1 : ℤ) ≤ (2 : ℤ) ^ a₂ := one_le_pow₀ (by norm_num)
    rcases re_im_of_eq_unit_mul hrel with ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre, him⟩ <;>
      dsimp at hre him
    · rcases hsg with rfl | rfl
      · have ha2_ge1 : 1 ≤ a₂ := by
          by_contra h0; obtain rfl : a₂ = 0 := by omega
          have : (3 : ℤ) ≤ (b₂ : ℤ) := by exact_mod_cast (h0₂ rfl).1
          norm_num at him; linarith
        exact Or.inl ⟨rfl, ha2_ge1,
          by exact_mod_cast (by push_cast; rw [pow_succ']; linarith :
            (b₁ : ℤ) = ((2 ^ (a₂ + 1) + 1 : ℕ) : ℤ)),
          by exact_mod_cast (by push_cast; linarith : (b₂ : ℤ) = ((2 ^ a₂ + 1 : ℕ) : ℤ))⟩
      · linarith
    · rcases hsg with rfl | rfl <;> linarith
    · rcases hsg with rfl | rfl <;> linarith
    · rcases hsg with rfl | rfl
      · linarith
      · have ha2_ge1 : 1 ≤ a₂ := by
          by_contra h0; obtain rfl : a₂ = 0 := by omega
          norm_num at him; omega
        exact Or.inr (Or.inl ⟨rfl, ha2_ge1,
          by exact_mod_cast (by
            rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
              pow_succ']; linarith : (b₁ : ℤ) = ((2 ^ (a₂ + 1) - 1 : ℕ) : ℤ)),
          by exact_mod_cast (by
            rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
            linarith : (b₂ : ℤ) = ((2 ^ a₂ - 1 : ℕ) : ℤ))⟩)
  · have hrel : (⟨sg * (2 : ℤ) ^ (a₂ + 1), 2 * (b₂ : ℤ)⟩ : GaussianInt) =
        ↑(ζ₂ * (ζ₁⁻¹) ^ 2) * ⟨(b₁ : ℤ) ^ 2 - 1, 2 * (b₁ : ℤ)⟩ := by
      have hmul2 : (⟨0, 2⟩ : GaussianInt) * star β = ⟨sg * (2 : ℤ) ^ (a₂ + 1), 2 * (b₂ : ℤ)⟩ :=
        Zsqrtd.ext_iff.mpr ⟨by simp [β, pow_succ]; ring, by simp [β]⟩
      have hsq1 : (⟨0, 2⟩ : GaussianInt) * q₁ ^ 2 = ⟨(b₁ : ℤ) ^ 2 - 1, 2 * (b₁ : ℤ)⟩ := by
        calc (⟨0, 2⟩ : GaussianInt) * q₁ ^ 2 = ((⟨1, 1⟩ : GaussianInt) * q₁) ^ 2 := by
              rw [mul_pow]; rfl
          _ = ⟨(b₁ : ℤ) ^ 2 - 1, 2 * (b₁ : ℤ)⟩ := by
              rw [hq₁_mul]; exact Zsqrtd.ext_iff.mpr ⟨by simp [sq]; ring, by simp [sq]; ring⟩
      rw [← hmul2, assoc_sq_of_pow_one_two hγ₁ hγ₂, ← mul_assoc,
        mul_comm (⟨0, 2⟩ : GaussianInt), mul_assoc, hsq1]
    have hlhs1 : (sg * (2 : ℤ) ^ (a₂ + 1)).natAbs = 2 ^ (a₂ + 1) := by
      rcases hsg with rfl | rfl <;> simp
    rcases natAbs_re_im_of_eq_unit_mul hrel with ⟨h1, h2⟩ | ⟨h1, _⟩
    · dsimp at h1 h2; rw [hlhs1] at h1
      have hge : 1 ≤ b₁ ^ 2 := by nlinarith [h0₁.1]
      have hsub_eq : b₁ ^ 2 - 1 = 2 ^ (a₂ + 1) := by
        have hc : (b₁ : ℤ) ^ 2 = ((b₁ ^ 2 : ℕ) : ℤ) := by push_cast; rfl
        rw [hc] at h1; omega
      obtain ⟨hb1_3, _, _⟩ := (Nat.pow_sub_one_eq_two_pow_iff
        (by linarith [h0₁.1] : 2 ≤ b₁) (by decide : 2 ≤ 2)).mp hsub_eq
      obtain rfl : a₂ = 2 := by omega
      obtain rfl : b₂ = b₁ := by omega
      subst hb1_3; exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp, by simp, by simp⟩))
    · exfalso; dsimp at h1; rw [hlhs1, pow_succ'] at h1; exact h0₁.2 a₂ (by omega)
  · have hrel : (⟨(b₁ : ℤ), 1⟩ : GaussianInt) = ↑(ζ₁ * (ζ₂⁻¹) ^ 2) *
        ((⟨1, 1⟩ : GaussianInt) * (⟨(b₂ : ℤ), (-sg) * (2 : ℤ) ^ a₂⟩ : GaussianInt) ^ 2) := by
      rw [← hq₁_mul, assoc_sq_of_pow_one_two hγ₂ hγ₁, hsβ]; ring
    obtain ⟨ha₂_mem, hb₁_mem, hb₂_mem⟩ :=
      odd_first_one_two_sporadic (ζ₁ * (ζ₂⁻¹) ^ 2) h0₂ hnsg hrel
    exact Or.inr (Or.inr (Or.inr ⟨by simp, ha₂_mem, hb₁_mem, hb₂_mem⟩))
  · rcases h3 with hu3 | hv3
    · obtain ⟨rfl, rfl, hy, rfl⟩ := five_pow_of_odd_norm_three_le hb₂ hpar₂ hu3 hnorm₂
      rw [hy] at hnorm₁
      by_cases hv3 : 3 ≤ v₂
      · rcases (Nat.sq_add_one_eq_two_mul_pow_iff hv3).mp hnorm₁ with ⟨_, h51⟩ | ⟨_, h513, _⟩ <;>
          omega
      · interval_cases v₂ <;> norm_num at hnorm₁
        · exact Or.inr <| Or.inr <| Or.inr <| by rcases show b₁ = 3 by nlinarith with rfl; simp
        · exact Or.inr <| Or.inr <| Or.inr <| by rcases show b₁ = 7 by nlinarith with rfl; simp
    · rcases (Nat.sq_add_one_eq_two_mul_pow_iff hv3).mp hnorm₁ with ⟨rfl, _⟩ | ⟨rfl, hy, rfl⟩
      · exfalso; linarith [h0₁.1]
      · rw [hy] at hnorm₂
        by_cases hu3 : 3 ≤ u₁
        · obtain ⟨_, _, h13_5, _⟩ := five_pow_of_odd_norm_three_le hb₂ hpar₂ hu3 hnorm₂; omega
        · obtain rfl : u₁ = 1 := by
            interval_cases u₁ <;> first | rfl | exact absurd hcop (by decide)
          rw [pow_one] at hnorm₂
          have ha₂_le1 : a₂ ≤ 1 := by
            by_contra hgt
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ 2 * a₂); nlinarith
          interval_cases a₂ <;> norm_num at hnorm₂
          · exfalso; have hb3 : b₂ ≤ 3 := by nlinarith
            interval_cases b₂ <;> omega
          · exact Or.inr <| Or.inr <| Or.inr <| by rcases show b₂ = 3 by nlinarith with rfl; simp

private lemma odd_quot_sq_sporadic {b₁ b₂ : ℕ} {sa sb : ℤ} {q₁ w₂ : GaussianInt}
    (ζ : GaussianIntˣ) (hb₂3 : 3 ≤ b₂) (hsa : sa = 1 ∨ sa = -1) (hsb : sb = 1 ∨ sb = -1)
    (hq₁ : (⟨1, sa⟩ : GaussianInt) * q₁ = ⟨(b₁ : ℤ), sa⟩)
    (hw₂ : (⟨1, sb⟩ : GaussianInt) * w₂ = ⟨(b₂ : ℤ), sb⟩) (hrel : q₁ = ↑ζ * w₂ ^ 2) :
    b₁ = 7 ∧ b₂ = 3 := by
  have heq : (⟨-2 * sa * sb, sb * ((2 * b₁ : ℕ) : ℤ)⟩ : GaussianInt) =
      ↑ζ * ⟨(b₂ : ℤ) ^ 2 - 1 - 2 * (sa * sb) * (b₂ : ℤ),
        sa * ((b₂ : ℤ) ^ 2 - 1 + 2 * (sa * sb) * (b₂ : ℤ))⟩ := by
    have h1sq : (⟨1, sb⟩ : GaussianInt) ^ 2 = ⟨0, 2 * sb⟩ := by rcases hsb with rfl | rfl <;> decide
    have hlhs : (⟨0, 2 * sb⟩ : GaussianInt) * ⟨(b₁ : ℤ), sa⟩ =
        ⟨-2 * sa * sb, sb * ((2 * b₁ : ℕ) : ℤ)⟩ :=
      Zsqrtd.ext_iff.mpr ⟨by simp; ring, by simp; ring⟩
    have hrhs : (⟨1, sa⟩ : GaussianInt) * ((⟨1, sb⟩ : GaussianInt) * w₂) ^ 2 =
        ⟨(b₂ : ℤ) ^ 2 - 1 - 2 * (sa * sb) * (b₂ : ℤ),
          sa * ((b₂ : ℤ) ^ 2 - 1 + 2 * (sa * sb) * (b₂ : ℤ))⟩ := by
      rw [hw₂]; rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl <;>
        exact Zsqrtd.ext_iff.mpr ⟨by simp [sq]; ring, by simp [sq]; ring⟩
    rw [← hlhs, ← hq₁, hrel, ← hrhs, mul_pow, h1sq]; ring
  have hexists_t : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      ((b₂ : ℤ) ^ 2 - 1 - 2 * t * (b₂ : ℤ)).natAbs = 2 ∧
      2 * b₁ = ((b₂ : ℤ) ^ 2 - 1 + 2 * t * (b₂ : ℤ)).natAbs := by
    rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl <;>
      rcases natAbs_re_im_of_eq_unit_mul heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp at h1 h2 <;>
      first | exact ⟨1, Or.inl rfl, by omega, by omega⟩
            | exact ⟨-1, Or.inr rfl, by omega, by omega⟩
  obtain ⟨t, rfl | rfl, h2_eq, hb₁_eq⟩ := hexists_t
  · have hval : (b₂ : ℤ) ^ 2 - 1 - 2 * 1 * (b₂ : ℤ) = 2 := by
      have : 0 ≤ (b₂ : ℤ) ^ 2 - 1 - 2 * 1 * (b₂ : ℤ) := by nlinarith
      omega
    have hsq : ((b₂ : ℤ) - 1) ^ 2 = 4 := by linear_combination hval
    obtain rfl : b₂ = 3 := by nlinarith
    norm_num at hb₁_eq; exact ⟨by omega, rfl⟩
  · exfalso; have : 14 ≤ (b₂ : ℤ) ^ 2 - 1 - 2 * (-1) * (b₂ : ℤ) := by nlinarith
    omega

private lemma sq_add_one_two_mul_pow_sporadic {b₁ b₂ y u₁ v₂ : ℕ}
    (hb₁3 : 3 ≤ b₁) (hu₁ : 1 ≤ u₁) (hv3 : 3 ≤ v₂) (hcop : Nat.Coprime u₁ v₂)
    (hnorm₁ : b₁ ^ 2 + 1 = 2 * y ^ v₂) (hnorm₂ : b₂ ^ 2 + 1 = 2 * y ^ u₁) :
    b₁ = 239 ∧ b₂ = 5 := by
  rcases (Nat.sq_add_one_eq_two_mul_pow_iff hv3).mp hnorm₁ with ⟨rfl, _⟩ | ⟨rfl, rfl, rfl⟩
  · exfalso; omega
  · by_cases hu3 : 3 ≤ u₁
    · rcases (Nat.sq_add_one_eq_two_mul_pow_iff hu3).mp hnorm₂ with ⟨_, h13⟩ | ⟨_, _, rfl⟩
      · omega
      · exfalso; simp at hcop
    · obtain rfl : u₁ = 1 := by
        interval_cases u₁ <;> first | rfl | exact absurd hcop (by decide)
      norm_num at hnorm₂; exact ⟨rfl, by nlinarith⟩

private lemma pair_cases_both_zero_odd {b₁ b₂ u₁ v₂ : ℕ} {sg : ℤ}
    (hb₁_odd : Odd b₁) (hb₂_odd : Odd b₂) (hb₁3 : 3 ≤ b₁) (hb₂3 : 3 ≤ b₂)
    (hne : b₁ ≠ b₂) (hu₁ : 1 ≤ u₁) (hv₂ : 1 ≤ v₂) (hcop : Nat.Coprime u₁ v₂)
    (hsg : sg = 1 ∨ sg = -1)
    (heq4 : (⟨(b₁ : ℤ), 1⟩ : GaussianInt) ^ (4 * u₁) * (⟨(b₂ : ℤ), sg⟩ : GaussianInt) ^ (4 * v₂) =
      (⟨(b₁ : ℤ), -1⟩ : GaussianInt) ^ (4 * u₁) * (⟨(b₂ : ℤ), -sg⟩ : GaussianInt) ^ (4 * v₂)) :
    b₁ ∈ twoPowerSporadicB ∧ b₂ ∈ twoPowerSporadicB := by
  obtain ⟨q₁, hq₁_mul, hsq₁_mul, hq₁_norm, hq₁_cop⟩ := exists_gaussian_odd_quot hb₁_odd (Or.inl rfl)
  obtain ⟨q₂, hq₂_mul, hsq₂_mul, hq₂_norm, hq₂_cop⟩ := exists_gaussian_odd_quot hb₂_odd hsg
  have hnsg : -sg = 1 ∨ -sg = -1 := by rcases hsg with rfl | rfl <;> simp
  have heq4' : q₁ ^ (4 * u₁) * q₂ ^ (4 * v₂) = (star q₁) ^ (4 * u₁) * (star q₂) ^ (4 * v₂) := by
    rw [odd_quot_four_pow (Or.inl rfl) hq₁_mul, odd_quot_four_pow hsg hq₂_mul,
      odd_quot_four_pow (Or.inr rfl) hsq₁_mul, odd_quot_four_pow hnsg hsq₂_mul] at heq4
    apply mul_left_cancel₀ (mul_ne_zero
      (pow_ne_zero u₁ (by decide : (⟨-4, 0⟩ : GaussianInt) ≠ 0))
      (pow_ne_zero v₂ (by decide : (⟨-4, 0⟩ : GaussianInt) ≠ 0)))
    linear_combination heq4
  obtain ⟨γ, ζ₁, ζ₂, hγ₁, hγ₂⟩ :=
    gaussianInt_exists_pow_of_coprime_four_mul_pow_eq hq₁_cop hq₂_cop hu₁ hv₂ hcop heq4'
  set y : ℕ := γ.norm.natAbs
  have hnorm₁ : b₁ ^ 2 + 1 = 2 * y ^ v₂ :=
    hq₁_norm.trans (by rw [norm_natAbs_of_eq_unit_mul_pow hγ₁])
  have hnorm₂ : b₂ ^ 2 + 1 = 2 * y ^ u₁ := by
    have hsq₂_norm : (star q₂).norm.natAbs = q₂.norm.natAbs := by simp
    rw [hq₂_norm, ← hsq₂_norm, norm_natAbs_of_eq_unit_mul_pow hγ₂]
  rcases coprime_pos_cases hu₁ hv₂ hcop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h3
  · exfalso; exact hne (by nlinarith)
  · obtain ⟨rfl, rfl⟩ := odd_quot_sq_sporadic (ζ₂ * (ζ₁⁻¹) ^ 2) hb₁3 hnsg (Or.inl rfl)
      hsq₂_mul hq₁_mul (assoc_sq_of_pow_one_two hγ₁ hγ₂); simp
  · obtain ⟨rfl, rfl⟩ := odd_quot_sq_sporadic (ζ₁ * (ζ₂⁻¹) ^ 2) hb₂3 (Or.inl rfl) hnsg
      hq₁_mul hsq₂_mul (assoc_sq_of_pow_one_two hγ₂ hγ₁); simp
  · rcases h3 with hu3 | hv3
    · obtain ⟨rfl, rfl⟩ := sq_add_one_two_mul_pow_sporadic hb₂3 hv₂ hu3 hcop.symm hnorm₂ hnorm₁
      simp
    · obtain ⟨rfl, rfl⟩ := sq_add_one_two_mul_pow_sporadic hb₁3 hu₁ hv3 hcop hnorm₁ hnorm₂; simp

/-! ### 4. Master Candidate-Pair Classification Theorem -/

/-- Master candidate-pair classification for powers-of-two Machin formulas: if `1 ≤ b₁, b₂`,
`a₁ ≤ a₂`, `(a₁, b₁) ≠ (a₂, b₂)`, `a₁ = 0 ∨ Odd b₁`, `a₂ = 0 ∨ Odd b₂`, `a_k = 0` enforces
`3 ≤ b_k` and `∀ m, b_k ≠ 2 ^ m`, `1 ≤ u₁`, `u₂ ≠ 0`, `Nat.Coprime u₁ u₂.natAbs`, and
`u₁ * arctan (2 ^ a₁ / b₁) + u₂ * arctan (2 ^ a₂ / b₂) = q * π` for `q : ℚ`, then `(a₁, b₁, a₂, b₂)`
belongs to one of the three parametric families or the finite sporadic box. -/
theorem two_power_shift_pair_cases {a₁ b₁ a₂ b₂ u₁ : ℕ} {u₂ : ℤ} {q : ℚ}
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (ha : a₁ ≤ a₂) (hne : (a₁, b₁) ≠ (a₂, b₂))
    (hpar₁ : a₁ = 0 ∨ Odd b₁) (hpar₂ : a₂ = 0 ∨ Odd b₂)
    (h0₁ : a₁ = 0 → 3 ≤ b₁ ∧ ∀ k : ℕ, b₁ ≠ 2 ^ k)
    (h0₂ : a₂ = 0 → 3 ≤ b₂ ∧ ∀ k : ℕ, b₂ ≠ 2 ^ k)
    (hu₁ : 1 ≤ u₁) (hu₂ : u₂ ≠ 0) (hcop : Nat.Coprime u₁ u₂.natAbs)
    (heq : (u₁ : ℝ) * arctan ((2 : ℝ) ^ a₁ / (b₁ : ℝ)) +
      (u₂ : ℝ) * arctan ((2 : ℝ) ^ a₂ / (b₂ : ℝ)) = (q : ℝ) * π) :
    (a₁ = 0 ∧ 1 ≤ a₂ ∧ b₁ = 2 ^ (a₂ + 1) + 1 ∧ b₂ = 2 ^ a₂ + 1) ∨
    (a₁ = 0 ∧ 1 ≤ a₂ ∧ b₁ = 2 ^ (a₂ + 1) - 1 ∧ b₂ = 2 ^ a₂ - 1) ∨
    (1 ≤ a₁ ∧ b₁ = 1 ∧ a₂ = a₁ + 1 ∧ b₂ = 2 ^ (2 * a₁) - 1) ∨
    (a₁ ∈ ({0, 1, 2} : Finset ℕ) ∧ a₂ ∈ ({0, 1, 2} : Finset ℕ) ∧
      b₁ ∈ twoPowerSporadicB ∧ b₂ ∈ twoPowerSporadicB) := by
  change PairOutcome a₁ b₁ a₂ b₂
  have hv₂ : 1 ≤ u₂.natAbs := Int.natAbs_pos.mpr hu₂
  set sg : ℤ := if 0 ≤ u₂ then 1 else -1
  have hsg : sg = 1 ∨ sg = -1 := by simp only [sg]; split_ifs <;> simp
  have heq4 : (⟨(b₁ : ℤ), (2 : ℤ) ^ a₁⟩ : GaussianInt) ^ (4 * u₁) *
        (⟨(b₂ : ℤ), sg * (2 : ℤ) ^ a₂⟩ : GaussianInt) ^ (4 * u₂.natAbs) =
      (⟨(b₁ : ℤ), -((2 : ℤ) ^ a₁)⟩ : GaussianInt) ^ (4 * u₁) *
        (⟨(b₂ : ℤ), -(sg * (2 : ℤ) ^ a₂)⟩ : GaussianInt) ^ (4 * u₂.natAbs) :=
    gaussianInt_four_pow_eq_of_arctan_eq hb₁ hb₂ heq
  have hsplit : ∀ {a b : ℕ}, (a = 0 ∨ Odd b) →
      ((1 ≤ a ∧ Odd b) ∨ (a = 0 ∧ Even b)) ∨ (a = 0 ∧ Odd b) := fun {a b} hp ↦ by
    rcases eq_or_ne a 0 with rfl | ha0
    · exact (Nat.even_or_odd b).imp (fun hev ↦ Or.inr ⟨rfl, hev⟩) (fun ho ↦ ⟨rfl, ho⟩)
    · exact Or.inl (Or.inl ⟨by omega, hp.resolve_left ha0⟩)
  rcases hsplit hpar₁ with hp₁ | ⟨rfl, hodd₁⟩
  · rcases hsplit hpar₂ with hp₂ | ⟨rfl, hodd₂⟩
    · exact pair_cases_both_odd_norm hb₁ hb₂ ha hne hp₁ hp₂ h0₁ h0₂ hu₁ hv₂ hcop hsg heq4
    · obtain rfl : a₁ = 0 := by omega
      have heven₁ : Even b₁ := hp₁.resolve_left (by omega) |>.2
      have heq4_swap : (⟨(b₂ : ℤ), 1⟩ : GaussianInt) ^ (4 * u₂.natAbs) *
            (⟨(b₁ : ℤ), sg * (2 : ℤ) ^ 0⟩ : GaussianInt) ^ (4 * u₁) =
          (⟨(b₂ : ℤ), -1⟩ : GaussianInt) ^ (4 * u₂.natAbs) *
            (⟨(b₁ : ℤ), -(sg * (2 : ℤ) ^ 0)⟩ : GaussianInt) ^ (4 * u₁) := by
        rcases hsg with hsg1 | hsgm1
        · rw [hsg1] at heq4 ⊢; simp only [pow_zero, mul_one] at heq4 ⊢; linear_combination heq4
        · rw [hsgm1] at heq4 ⊢; simp only [pow_zero, neg_neg, mul_one] at heq4 ⊢
          linear_combination -heq4
      rcases pair_cases_odd_first_odd_norm_second hodd₂ hb₁ (Or.inr ⟨rfl, heven₁⟩)
          (h0₂ rfl) h0₁ hv₂ hu₁ hcop.symm hsg heq4_swap with
        ⟨_, h10, _, _⟩ | ⟨_, h10, _, _⟩ | ⟨h10, _, _, _⟩ | ⟨_, _, hb₂_s, hb₁_s⟩ <;>
        first | omega | exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp, hb₁_s, hb₂_s⟩))
  · rcases hsplit hpar₂ with hp₂ | ⟨rfl, hodd₂⟩
    · exact pair_cases_odd_first_odd_norm_second hodd₁ hb₂ hp₂ (h0₁ rfl) h0₂ hu₁ hv₂ hcop hsg
        (by simpa only [pow_zero] using heq4)
    · obtain ⟨hb₁_s, hb₂_s⟩ := pair_cases_both_zero_odd hodd₁ hodd₂ (h0₁ rfl).1 (h0₂ rfl).1
        (fun h ↦ hne (congrArg (Prod.mk 0) h)) hu₁ hv₂ hcop hsg
        (by simpa only [pow_zero, mul_one] using heq4)
      exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp, hb₁_s, hb₂_s⟩))

end Papers.arxiv_2302_00154
