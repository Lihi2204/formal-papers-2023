module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Liam Pavlovic, Emanuele
   Viola, "On correlation bounds against polynomials", arXiv:2311.09370,
   https://arxiv.org/abs/2311.09370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09370.BooleanModCorrelation
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Choose
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Sums and Theorem 6 Items 1–2 (`arXiv:2311.09370`, §6.2)

Formalizes Lemma 36, Corollary 37,
and **Theorem 6 Items 1 & 2**.
-/

public section

namespace Papers.arxiv_2311_09370

open Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Lemma 36 & Corollary 37 -/

private lemma neg_one_pow_choose_two_gaussian (w : ℕ) :
    ((-1 : ℂ) ^ (w.choose 2)) =
      ((1 + Complex.I) * (-Complex.I) ^ w + (1 - Complex.I) * Complex.I ^ w) / 2 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ w = 4 * q + r :=
    ⟨w / 4, w % 4, Nat.mod_lt w (by decide), (Nat.div_add_mod w 4).symm⟩
  have hI4 : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I * Complex.I) * (Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; ring
  have hnI4 : (-Complex.I) ^ 4 = 1 := by
    calc
      (-Complex.I) ^ 4 = Complex.I ^ 4 := by ring
      _ = 1 := hI4
  rw [pow_add, pow_mul, hnI4, one_pow, one_mul, pow_add, pow_mul, hI4, one_pow, one_mul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  interval_cases r
  · have hch : Even ((4 * q + 0).choose 2) := by
      rw [add_zero, Nat.choose_two_right]
      rcases q with _ | q
      · simp
      · have h1 : 4 * (q + 1) * (4 * (q + 1) - 1) =
            2 * ((2 * (q + 1)) * (4 * (q + 1) - 1)) := by
          have : 4 * (q + 1) - 1 = 4 * q + 3 := by omega
          rw [this]; ring
        rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        exact ⟨(q + 1) * (4 * (q + 1) - 1), by ring⟩
    rw [hch.neg_one_pow]; simp
  · have hch : Even ((4 * q + 1).choose 2) := by
      rw [Nat.choose_two_right]
      have h1 : (4 * q + 1) * (4 * q + 1 - 1) = 2 * (2 * q * (4 * q + 1)) := by
        have : 4 * q + 1 - 1 = 4 * q := by omega
        rw [this]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ⟨q * (4 * q + 1), by ring⟩
    rw [hch.neg_one_pow]; simp only [pow_one]
    rw [show ((1 + Complex.I) * (-Complex.I) + (1 - Complex.I) * Complex.I) / 2 =
      -(Complex.I * Complex.I) by ring, hI2]; ring
  · have hch : Odd ((4 * q + 2).choose 2) := by
      rw [Nat.choose_two_right]
      have h1 : (4 * q + 2) * (4 * q + 2 - 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by
        have : 4 * q + 2 - 1 = 4 * q + 1 := by omega
        rw [this]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ⟨4 * q ^ 2 + 3 * q, by ring⟩
    rw [hch.neg_one_pow]
    rw [show ((1 + Complex.I) * (-Complex.I) ^ 2 + (1 - Complex.I) * Complex.I ^ 2) / 2 =
      Complex.I * Complex.I by ring, hI2]
  · have hch : Odd ((4 * q + 3).choose 2) := by
      rw [Nat.choose_two_right]
      have h1 : (4 * q + 3) * (4 * q + 3 - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by
        have : 4 * q + 3 - 1 = 4 * q + 2 := by omega
        rw [this]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ⟨4 * q ^ 2 + 5 * q + 1, by ring⟩
    rw [hch.neg_one_pow]
    rw [show ((1 + Complex.I) * (-Complex.I) ^ 3 + (1 - Complex.I) * Complex.I ^ 3) / 2 =
      -((Complex.I * Complex.I) ^ 2) by ring, hI2]; ring

/-- **Lemma 36** (`corr_may17.tex:1803-1810`):
for any angle `θ : ℝ` (and in particular `θ = k * (2π / m)` for `k ∈ {1, ..., m - 1}`), setting
`ζ := exp(i θ)`:
1. `E_θ(e^2) = 2^{-(n+1)} * ((1 + i) * (1 - i ζ)^n + (1 - i) * (1 + i ζ)^n)`,
2. `E_θ(e^2 + e^1) = 2^{-(n+1)} * ((1 - i) * (1 - i ζ)^n + (1 + i) * (1 + i ζ)^n)`. -/
theorem modExp_e2_exact (n : ℕ) (θ : ℝ) :
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    modExp n θ (e2 n) =
      ((1 + Complex.I) * (1 - Complex.I * ζ) ^ n +
        (1 - Complex.I) * (1 + Complex.I * ζ) ^ n) / (2 : ℂ) ^ (n + 1) ∧
    modExp n θ (e2 n + e1 n) =
      ((1 - Complex.I) * (1 - Complex.I * ζ) ^ n +
        (1 + Complex.I) * (1 + Complex.I * ζ) ^ n) / (2 : ℂ) ^ (n + 1) := by
  intro ζ
  have hexp_pow : ∀ u : ℂ,
      (𝔼 x : Cslib.BitString n, u ^ weight x) = ((1 + u) / 2) ^ n := fun u ↦ by
    rw [Fintype.expect_eq_sum_div_card, sum_pow_weight, Fintype.card_fin, card_bitString,
      Nat.cast_pow, Nat.cast_ofNat, div_pow]
  constructor
  · rw [modExp_eq_expect]
    have hpt : ∀ x : Cslib.BitString n,
        ((-1 : ℂ) ^ (e2 n x).val) * modPhase θ x =
          ((1 + Complex.I) / 2) * (-Complex.I * ζ) ^ weight x +
            ((1 - Complex.I) / 2) * (Complex.I * ζ) ^ weight x := fun x ↦ by
      rw [e2_eq_choose, zmod2_neg_one_pow_natCast, neg_one_pow_choose_two_gaussian,
        modPhase_eq_pow]
      change (((1 + Complex.I) * (-Complex.I) ^ weight x +
        (1 - Complex.I) * Complex.I ^ weight x) / 2) * ζ ^ weight x = _
      rw [mul_pow, mul_pow]; ring
    simp_rw [hpt]
    rw [expect_add_distrib, ← mul_expect, ← mul_expect, hexp_pow, hexp_pow, div_pow,
      div_pow, pow_succ]
    have hsub : 1 + -Complex.I * ζ = 1 - Complex.I * ζ := by ring
    rw [hsub]
    field_simp
  · rw [modExp_eq_expect]
    have hpt : ∀ x : Cslib.BitString n,
        ((-1 : ℂ) ^ ((e2 n + e1 n) x).val) * modPhase θ x =
          ((1 - Complex.I) / 2) * (-Complex.I * ζ) ^ weight x +
            ((1 + Complex.I) / 2) * (Complex.I * ζ) ^ weight x := fun x ↦ by
      change ((-1 : ℂ) ^ (e2 n x + e1 n x).val) * modPhase θ x = _
      rw [zmod2_neg_one_pow_add, e2_eq_choose, zmod2_neg_one_pow_natCast,
        neg_one_pow_e1, neg_one_pow_choose_two_gaussian, modPhase_eq_pow]
      change (((1 + Complex.I) * (-Complex.I) ^ weight x +
        (1 - Complex.I) * Complex.I ^ weight x) / 2) * (-1 : ℂ) ^ weight x * ζ ^ weight x = _
      have h1 : (-Complex.I) ^ weight x * (-1 : ℂ) ^ weight x = Complex.I ^ weight x := by
        rw [← mul_pow]; simp
      have h2 : Complex.I ^ weight x * (-1 : ℂ) ^ weight x = (-Complex.I) ^ weight x := by
        rw [← mul_pow]; simp
      rw [mul_pow, mul_pow]
      linear_combination (((1 + Complex.I) / 2) * ζ ^ weight x) * h1 +
        (((1 - Complex.I) / 2) * ζ ^ weight x) * h2
    simp_rw [hpt]
    rw [expect_add_distrib, ← mul_expect, ← mul_expect, hexp_pow, hexp_pow, div_pow,
      div_pow, pow_succ]
    have hsub : 1 + -Complex.I * ζ = 1 - Complex.I * ζ := by ring
    rw [hsub]
    field_simp

/-- Phase angle `χ := +nπ/(4m)` when `m % 4 = 3` (`ℓ₁ = (m+1)/4`) and `-nπ/(4m)` when `m % 4 = 1`
(`ℓ₁ = (m-1)/4`) (`corr_may17.tex:1841`). -/
noncomputable def chiAngle (n m : ℕ) : ℝ :=
  if m % 4 = 3 then (n : ℝ) * Real.pi / (4 * m) else -((n : ℝ) * Real.pi / (4 * m))

/-- Explicit conditional formula for `chiAngle`. -/
theorem chiAngle_eq_ite (n m : ℕ) :
    chiAngle n m =
      if m % 4 = 3 then (n : ℝ) * Real.pi / (4 * m) else -((n : ℝ) * Real.pi / (4 * m)) := by
  rfl

/-- Dominant amplitude `γ := √2 * ‖1 - i ω^{ℓ₁}‖^n` of Corollary 37 (`corr_may17.tex:1842`). -/
noncomputable def gammaAmp (n m : ℕ) : ℝ :=
  Real.sqrt 2 * ‖1 - Complex.I * Complex.exp ((domAngle m : ℂ) * Complex.I)‖ ^ n

/-- Explicit formula for `gammaAmp`. -/
theorem gammaAmp_eq (n m : ℕ) :
    gammaAmp n m =
      Real.sqrt 2 * ‖1 - Complex.I * Complex.exp ((domAngle m : ℂ) * Complex.I)‖ ^ n := by
  rfl

theorem gammaAmp_nonneg (n m : ℕ) : 0 ≤ gammaAmp n m := by
  rw [gammaAmp_eq]
  positivity

/-- Polar factorization of `1 - i ω^{ℓ₁}` and `1 + i ω^{ℓ₁}` for odd `m ≥ 3`. -/
theorem one_sub_I_exp_domAngle {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    let ω_ℓ : ℂ := Complex.exp ((domAngle m : ℂ) * Complex.I)
    let α : ℝ := if m % 4 = 3 then Real.pi / (4 * m) else -(Real.pi / (4 * m))
    ‖1 - Complex.I * ω_ℓ‖ = 2 * Real.cos (Real.pi / (4 * m)) ∧
      1 - Complex.I * ω_ℓ =
        ((2 * Real.cos (Real.pi / (4 * m)) : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∧
      ‖1 + Complex.I * ω_ℓ‖ = 2 * Real.sin (Real.pi / (4 * m)) := by
  intro ω_ℓ α
  have hm_pos : (0 : ℝ) < m := by positivity
  have hcos_pos : 0 < Real.cos (Real.pi / (4 * m)) := by
    have hdiv : 0 < Real.pi / (4 * (m : ℝ)) := by positivity
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (4 * m)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    nlinarith [Real.pi_pos]
  -- Helper: `1 + exp(i (2 β)) = 2 cos β * exp(i β)` and `1 - exp(i (2 β)) = -2 i sin β * exp(i β)`.
  have hhalf_add : ∀ β : ℝ,
      1 + Complex.exp (((2 * β : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.cos β : ℝ) : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := fun β ↦ by
    rw [Complex.ofReal_mul 2 (Real.cos β), Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
      neg_mul]
    have h1 : Complex.exp (-((β : ℂ) * Complex.I)) * Complex.exp ((β : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 : Complex.exp ((β : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I) =
        Complex.exp (((2 * β : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -h1 - h2
  have hhalf_sub : ∀ β : ℝ,
      1 - Complex.exp (((2 * β : ℝ) : ℂ) * Complex.I) =
        (-2 * Complex.I) * (Real.sin β : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := fun β ↦ by
    have hsin : (-2 * Complex.I) * (Real.sin β : ℂ) =
        Complex.exp (-((β : ℂ) * Complex.I)) - Complex.exp ((β : ℂ) * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin, neg_mul (β : ℂ) Complex.I]
      calc
        (-2 * Complex.I) *
            ((Complex.exp (-((β : ℂ) * Complex.I)) - Complex.exp ((β : ℂ) * Complex.I)) *
              Complex.I / 2)
            = -(Complex.I * Complex.I) *
                (Complex.exp (-((β : ℂ) * Complex.I)) - Complex.exp ((β : ℂ) * Complex.I)) := by
              ring
        _ = Complex.exp (-((β : ℂ) * Complex.I)) - Complex.exp ((β : ℂ) * Complex.I) := by
              rw [Complex.I_mul_I]; ring
    rw [hsin, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : -((β : ℂ) * Complex.I) + (β : ℂ) * Complex.I = 0 := by ring
    have h2 : (β : ℂ) * Complex.I + (β : ℂ) * Complex.I = ((2 * β : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h0, h2, Complex.exp_zero]
  -- Note `-Complex.I = exp(-i π / 2)`.
  have hnegI : (-Complex.I : ℂ) = Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  obtain ⟨_, _, hcases⟩ := closestQuarter_spec hm_odd hm3
  rcases hcases with ⟨hm4, h4⟩ | ⟨hm4, h4⟩
  · have hα : α = Real.pi / (4 * m) := by simp [α, hm4]
    have hℓ : (closestQuarter m : ℝ) = ((m : ℝ) + 1) / 4 := by
      have : 4 * (closestQuarter m : ℝ) = (m : ℝ) + 1 := by exact_mod_cast h4
      linarith
    have hdom : domAngle m = Real.pi / 2 + 2 * (Real.pi / (4 * m)) := by
      rw [domAngle_eq, hℓ]; field_simp [hm_pos.ne']; ring
    have hnegI_ω : -Complex.I * ω_ℓ =
        Complex.exp (((2 * (Real.pi / (4 * m)) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω_ℓ]; rw [hnegI, hdom, ← Complex.exp_add]; congr 1; push_cast; ring
    have hsub : 1 - Complex.I * ω_ℓ = 1 + (-Complex.I * ω_ℓ) := by ring
    have hadd : 1 + Complex.I * ω_ℓ = 1 - (-Complex.I * ω_ℓ) := by ring
    have hpol := hsub.trans (hnegI_ω ▸ hhalf_add (Real.pi / (4 * m)))
    have hpol2 := hadd.trans (hnegI_ω ▸ hhalf_sub (Real.pi / (4 * m)))
    refine ⟨?_, ?_, ?_⟩
    · rw [hpol, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · rwa [hα]
    · rw [hpol2, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  · have hno3 : m % 4 ≠ 3 := by omega
    have hα : α = -(Real.pi / (4 * m)) := by simp [α, hno3]
    have hℓ : (closestQuarter m : ℝ) = ((m : ℝ) - 1) / 4 := by
      have hm1 : 1 ≤ m := by omega
      have hc : 4 * (closestQuarter m : ℝ) = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h4
      rw [Nat.cast_sub hm1, Nat.cast_one] at hc; linarith
    have hdom : domAngle m = Real.pi / 2 + 2 * (-(Real.pi / (4 * m))) := by
      rw [domAngle_eq, hℓ]; field_simp [hm_pos.ne']; ring
    have hnegI_ω : -Complex.I * ω_ℓ =
        Complex.exp (((2 * (-(Real.pi / (4 * m))) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω_ℓ]; rw [hnegI, hdom, ← Complex.exp_add]; congr 1; push_cast; ring
    have hsub : 1 - Complex.I * ω_ℓ = 1 + (-Complex.I * ω_ℓ) := by ring
    have hadd : 1 + Complex.I * ω_ℓ = 1 - (-Complex.I * ω_ℓ) := by ring
    have hpol := hsub.trans (hnegI_ω ▸ hhalf_add (-(Real.pi / (4 * m))))
    have hpol2 := hadd.trans (hnegI_ω ▸ hhalf_sub (-(Real.pi / (4 * m))))
    rw [Real.cos_neg] at hpol
    rw [Real.sin_neg] at hpol2
    refine ⟨?_, ?_, ?_⟩
    · rw [hpol, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · rwa [hα]
    · rw [hpol2, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
        mul_one, Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsin_pos, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Quantitative **Corollary 37** (`corr_may17.tex:1840-1849`), giving
explicit `(2 * sin(π / (4m))) ^ n = o(1)` error bounds for all three items! -/
theorem cor_e_phi_bounds_explicit {n m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    let r_err : ℝ := 2 * Real.sin (Real.pi / (4 * m))
    0 < r_err ∧ r_err < 1 ∧
      |(2 : ℝ) ^ (n + 1) * |(modExp n (domAngle m) (e2 n)).re| -
          |Real.cos (chiAngle n m + Real.pi / 4)| * gammaAmp n m| ≤
        Real.sqrt 2 * r_err ^ n ∧
      |(2 : ℝ) ^ (n + 1) * |(modExp n (domAngle m) (e2 n + e1 n)).re| -
          |Real.cos (chiAngle n m - Real.pi / 4)| * gammaAmp n m| ≤
        Real.sqrt 2 * r_err ^ n ∧
      |(2 : ℝ) ^ (n + 1) * Real.sqrt (vPhi n (domAngle m)) - gammaAmp n m| ≤
        Real.sqrt 2 * r_err ^ (2 * n) := by
  intro r_err
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hr_pos : 0 < r_err := by
    dsimp only [r_err]
    refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hr_lt1 : r_err < 1 := by
    dsimp only [r_err]
    have hlt6 : Real.pi / (4 * m) < Real.pi / 6 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    have hdiv_pos : 0 < Real.pi / (4 * (m : ℝ)) := by positivity
    have hsin_lt : Real.sin (Real.pi / (4 * m)) < Real.sin (Real.pi / 6) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hlt6
    rw [Real.sin_pi_div_six] at hsin_lt
    linarith
  obtain ⟨hnorm_sub, hpol_sub, hnorm_add⟩ := one_sub_I_exp_domAngle hm_odd hm3
  set ω_ℓ : ℂ := Complex.exp ((domAngle m : ℂ) * Complex.I)
  set α : ℝ := if m % 4 = 3 then Real.pi / (4 * m) else -(Real.pi / (4 * m))
  have hnα : (n : ℝ) * α = chiAngle n m := by
    dsimp only [α, chiAngle]; split_ifs <;> ring
  have hpow_pol : (1 - Complex.I * ω_ℓ) ^ n =
      ((‖1 - Complex.I * ω_ℓ‖ ^ n : ℝ) : ℂ) * Complex.exp ((chiAngle n m : ℂ) * Complex.I) := by
    have h1 : 1 - Complex.I * ω_ℓ =
        (‖1 - Complex.I * ω_ℓ‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
      rw [hnorm_sub]; exact hpol_sub
    conv_lhs => rw [h1]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 1; rw [← hnα]; congr 1; push_cast; ring
  have hsq2_c : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = 1 := by
    have hr : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_self two_ne_zero]
    exact_mod_cast hr
  have h1_add_I : (1 + Complex.I : ℂ) =
      (Real.sqrt 2 : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    rw [mul_add, ← mul_assoc, hsq2_c, one_mul]
  have h1_sub_I : (1 - Complex.I : ℂ) =
      (Real.sqrt 2 : ℂ) * Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    have hrew : (Real.sqrt 2 : ℂ) *
        ((Real.sqrt 2 : ℂ) / 2 + -((Real.sqrt 2 : ℂ) / 2) * Complex.I) =
        (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) -
          ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2)) * Complex.I := by ring
    rw [hrew, hsq2_c, one_mul]
  have hre_dom1 : ((1 + Complex.I) * (1 - Complex.I * ω_ℓ) ^ n).re =
      gammaAmp n m * Real.cos (chiAngle n m + Real.pi / 4) := by
    rw [h1_add_I, hpow_pol]
    have hrearr : (Real.sqrt 2 : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        (((‖1 - Complex.I * ω_ℓ‖ ^ n : ℝ) : ℂ) *
          Complex.exp ((chiAngle n m : ℂ) * Complex.I)) =
        (gammaAmp n m : ℂ) *
          (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((chiAngle n m : ℂ) * Complex.I)) := by
      rw [gammaAmp_eq]; push_cast; ring
    have hexp_add : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((chiAngle n m : ℂ) * Complex.I) =
        Complex.exp (((chiAngle n m + Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hrearr, hexp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hre_dom2 : ((1 - Complex.I) * (1 - Complex.I * ω_ℓ) ^ n).re =
      gammaAmp n m * Real.cos (chiAngle n m - Real.pi / 4) := by
    rw [h1_sub_I, hpow_pol]
    have hrearr : (Real.sqrt 2 : ℂ) * Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
        (((‖1 - Complex.I * ω_ℓ‖ ^ n : ℝ) : ℂ) *
          Complex.exp ((chiAngle n m : ℂ) * Complex.I)) =
        (gammaAmp n m : ℂ) *
          (Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((chiAngle n m : ℂ) * Complex.I)) := by
      rw [gammaAmp_eq]; push_cast; ring
    have hexp_add : Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((chiAngle n m : ℂ) * Complex.I) =
        Complex.exp (((chiAngle n m - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hrearr, hexp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hnorm_1I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 ∧ ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [h1_add_I, h1_sub_I, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr two_pos), Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨rfl, rfl⟩
  obtain ⟨he2_ex, he21_ex⟩ := modExp_e2_exact n (domAngle m)
  have hγ_nn : 0 ≤ gammaAmp n m := gammaAmp_nonneg n m
  refine ⟨hr_pos, hr_lt1, ?_, ?_, ?_⟩
  · -- Item 1: `e2 n`.
    have h2abs : |(2 : ℝ) ^ (n + 1)| = (2 : ℝ) ^ (n + 1) := abs_of_pos (by positivity)
    have h2re : (2 : ℝ) ^ (n + 1) * |(modExp n (domAngle m) (e2 n)).re| =
        |gammaAmp n m * Real.cos (chiAngle n m + Real.pi / 4) +
          ((1 - Complex.I) * (1 + Complex.I * ω_ℓ) ^ n).re| := by
      rw [he2_ex]
      have hdiv_re : ∀ z : ℂ, (z / (2 : ℂ) ^ (n + 1)).re = z.re / (2 : ℝ) ^ (n + 1) := fun z ↦ by
        rw [div_eq_mul_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
          mul_comm, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]
      rw [hdiv_re, abs_div, h2abs, mul_div_cancel₀ _ (by positivity),
        Complex.add_re, hre_dom1]
    have habs_γ : |Real.cos (chiAngle n m + Real.pi / 4)| * gammaAmp n m =
        |gammaAmp n m * Real.cos (chiAngle n m + Real.pi / 4)| := by
      rw [abs_mul, abs_of_nonneg hγ_nn, mul_comm]
    rw [h2re, habs_γ]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hnorm_1I.2, norm_pow, hnorm_add]
  · -- Item 2: `e2 n + e1 n`.
    have h2abs : |(2 : ℝ) ^ (n + 1)| = (2 : ℝ) ^ (n + 1) := abs_of_pos (by positivity)
    have h2re : (2 : ℝ) ^ (n + 1) * |(modExp n (domAngle m) (e2 n + e1 n)).re| =
        |gammaAmp n m * Real.cos (chiAngle n m - Real.pi / 4) +
          ((1 + Complex.I) * (1 + Complex.I * ω_ℓ) ^ n).re| := by
      rw [he21_ex]
      have hdiv_re : ∀ z : ℂ, (z / (2 : ℂ) ^ (n + 1)).re = z.re / (2 : ℝ) ^ (n + 1) := fun z ↦ by
        rw [div_eq_mul_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
          mul_comm, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]
      rw [hdiv_re, abs_div, h2abs, mul_div_cancel₀ _ (by positivity),
        Complex.add_re, hre_dom2]
    have habs_γ : |Real.cos (chiAngle n m - Real.pi / 4)| * gammaAmp n m =
        |gammaAmp n m * Real.cos (chiAngle n m - Real.pi / 4)| := by
      rw [abs_mul, abs_of_nonneg hγ_nn, mul_comm]
    rw [h2re, habs_γ]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hnorm_1I.1, norm_pow, hnorm_add]
  · -- Item 3: `|2^(n+1) √(v_{domAngle m}) - gammaAmp n m| ≤ √2 * r_err ^ (2n)`.
    -- Double-angle identities: `(2 cos(π/(4m)))^2 = 2 * (1 + sin(domAngle m))` and
    -- `(2 sin(π/(4m)))^2 = 2 * (1 - sin(domAngle m))`!
    have hdouble_cos : (2 * Real.cos (Real.pi / (4 * m))) ^ 2 =
      2 * (1 + Real.sin (domAngle m)) := by
      rw [sin_domAngle hm_odd hm3]
      have harg : Real.pi / (2 * m) = 2 * (Real.pi / (4 * m)) := by ring
      rw [harg, Real.cos_two_mul]
      ring
    have hdouble_sin : r_err ^ 2 = 2 * (1 - Real.sin (domAngle m)) := by
      dsimp only [r_err]
      rw [sin_domAngle hm_odd hm3]
      have harg : Real.pi / (2 * m) = 2 * (Real.pi / (4 * m)) := by ring
      rw [harg, Real.cos_two_mul]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / (4 * m))
      nlinarith
    have hγ_sq : gammaAmp n m ^ 2 = (2 : ℝ) ^ (n + 1) * (1 + Real.sin (domAngle m)) ^ n := by
      unfold gammaAmp
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm_sub, ← pow_mul, mul_comm n 2, pow_mul,
        hdouble_cos, mul_pow, pow_succ]
      ring
    have hv_sq : ((2 : ℝ) ^ (n + 1) * Real.sqrt (vPhi n (domAngle m))) ^ 2 =
        (2 : ℝ) ^ (n + 1) * ((1 + Real.sin (domAngle m)) ^ n +
          (1 - Real.sin (domAngle m)) ^ n) := by
      rw [mul_pow, Real.sq_sqrt (vPhi_pos n _).le, vPhi_eq_div]
      field_simp
    have hdiff_sq : ((2 : ℝ) ^ (n + 1) * Real.sqrt (vPhi n (domAngle m))) ^ 2 - gammaAmp n m ^ 2 =
        2 * r_err ^ (2 * n) := by
      rw [hv_sq, hγ_sq, pow_mul, hdouble_sin, mul_pow, pow_succ]
      ring
    have hγ_ge_rt2 : Real.sqrt 2 ≤ gammaAmp n m := by
      unfold gammaAmp
      rw [hnorm_sub]
      -- Note `cos(π/(4m)) ≥ cos(π/12) > 1/2 = cos(π/3)` so `2 * cos(π/(4m)) > 1`!
      have h2cos_gt1 : 1 ≤ 2 * Real.cos (Real.pi / (4 * m)) := by
        have hlt3 : Real.pi / (4 * m) ≤ Real.pi / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos]
        have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by linarith [Real.pi_pos]) hlt3
        rw [Real.cos_pi_div_three] at hc
        linarith
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h2cos_gt1)
    set A := (2 : ℝ) ^ (n + 1) * Real.sqrt (vPhi n (domAngle m))
    set B := gammaAmp n m
    have hB_le_A : B ≤ A := by
      have hnn : 0 ≤ A ^ 2 - B ^ 2 := by rw [hdiff_sq]; positivity
      have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr hB_le_A)]
    have hAB_pos : 0 < A + B := by linarith [Real.sqrt_pos.mpr (two_pos : (0 : ℝ) < 2)]
    have hAB_ge : Real.sqrt 2 ≤ A + B := by linarith
    have hid : A - B = (A ^ 2 - B ^ 2) / (A + B) := by field_simp [hAB_pos.ne']; ring
    rw [hid, hdiff_sq]
    calc
      2 * r_err ^ (2 * n) / (A + B)
          ≤ 2 * r_err ^ (2 * n) / Real.sqrt 2 :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr two_pos) hAB_ge
      _ = Real.sqrt 2 * r_err ^ (2 * n) := by
            rw [div_eq_iff (by positivity)]
            calc
              2 * r_err ^ (2 * n) = (Real.sqrt 2 * Real.sqrt 2) * r_err ^ (2 * n) := by
                rw [Real.mul_self_sqrt (by norm_num)]
              _ = Real.sqrt 2 * r_err ^ (2 * n) * Real.sqrt 2 := by ring

/-- **Corollary 37 (`\label{cor:e_phi_bounds}`, `o(1)` formulation)** (`corr_may17.tex:1840-1849`).
-/
theorem cor_e_phi_bounds {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      |(2 : ℝ) ^ (n + 1) * |(modExp n (domAngle m) (e2 n)).re| -
          |Real.cos (chiAngle n m + Real.pi / 4)| * gammaAmp n m| ≤ ε ∧
      |(2 : ℝ) ^ (n + 1) * |(modExp n (domAngle m) (e2 n + e1 n)).re| -
          |Real.cos (chiAngle n m - Real.pi / 4)| * gammaAmp n m| ≤ ε ∧
      |(2 : ℝ) ^ (n + 1) * Real.sqrt (vPhi n (domAngle m)) - gammaAmp n m| ≤ ε := by
  let r_err : ℝ := 2 * Real.sin (Real.pi / (4 * m))
  have ⟨hr_pos, hr_lt1, _, _, _⟩ := cor_e_phi_bounds_explicit (n := 0) hm_odd hm3
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / Real.sqrt 2) hr_lt1
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨_, _, h1, h2, h3⟩ := cor_e_phi_bounds_explicit (n := n) hm_odd hm3
  have hr_n : r_err ^ n ≤ ε / Real.sqrt 2 :=
    (pow_le_pow_of_le_one hr_pos.le hr_lt1.le hn).trans hN.le
  have hr_2n : r_err ^ (2 * n) ≤ ε / Real.sqrt 2 :=
    (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega : N ≤ 2 * n)).trans hN.le
  have hmul : ∀ k : ℕ, r_err ^ k ≤ ε / Real.sqrt 2 → Real.sqrt 2 * r_err ^ k ≤ ε := fun k hk ↦ by
    calc Real.sqrt 2 * r_err ^ k ≤ Real.sqrt 2 * (ε / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)
  exact ⟨h1.trans (hmul n hr_n), h2.trans (hmul n hr_n), h3.trans (hmul (2 * n) hr_2n)⟩

/-! ### Theorem 6 (`\label{thm:boolean-theorem-modm}`, `corr_may17.tex:461-481, 1873-2023`) -/

/-- Dominant angle reduction to `(π/4, π/2)` via `π - domAngle m`: `π/2 - π/(2m) ∈ (π/4, π/2)`. -/
theorem domAngle_reduced_bounds {m : ℕ} (hm3 : 3 ≤ m) :
    let φ_red := Real.pi / 2 - Real.pi / (2 * m)
    Real.pi / 4 < φ_red ∧ φ_red < Real.pi / 2 := by
  intro φ_red
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hlt4 : Real.pi / (2 * m) < Real.pi / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  exact ⟨by dsimp only [φ_red]; linarith,
    by dsimp only [φ_red]; linarith [ (by positivity : 0 < Real.pi / (2 * m)) ]⟩

theorem modCorr_domAngle_eq_reduced {n m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (p : BoolPoly n) :
    let φ_red := Real.pi / 2 - Real.pi / (2 * m)
    vPhi n (domAngle m) = vPhi n φ_red ∧
      ((m % 4 = 3 ∧ modCorr n (domAngle m) p = modCorr n φ_red (p + e1 n)) ∨
        (m % 4 = 1 ∧ modCorr n (domAngle m) p = modCorr n φ_red p)) := by
  intro φ_red
  have hm_pos : (0 : ℝ) < m := by positivity
  have hv : vPhi n (domAngle m) = vPhi n φ_red := by
    rw [vPhi_eq_div, vPhi_eq_div, sin_domAngle hm_odd hm3]
    dsimp only [φ_red]
    rw [Real.sin_pi_div_two_sub]
  refine ⟨hv, ?_⟩
  obtain ⟨_, _, hcases⟩ := closestQuarter_spec hm_odd hm3
  rcases hcases with ⟨hm4, h4⟩ | ⟨hm4, h4⟩
  · left; refine ⟨hm4, ?_⟩
    have hℓ : (closestQuarter m : ℝ) = ((m : ℝ) + 1) / 4 := by
      have : 4 * (closestQuarter m : ℝ) = (m : ℝ) + 1 := by exact_mod_cast h4
      linarith
    have hdom : domAngle m = Real.pi - φ_red := by
      rw [domAngle_eq]; dsimp only [φ_red]; rw [hℓ]; field_simp [hm_pos.ne']; ring
    rw [hdom, modCorr_pi_sub]
  · right; refine ⟨hm4, ?_⟩
    have hℓ : (closestQuarter m : ℝ) = ((m : ℝ) - 1) / 4 := by
      have hm1 : 1 ≤ m := by omega
      have hc : 4 * (closestQuarter m : ℝ) = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h4
      rw [Nat.cast_sub hm1, Nat.cast_one] at hc; linarith
    have hdom : domAngle m = φ_red := by
      rw [domAngle_eq]; dsimp only [φ_red]; rw [hℓ]; field_simp [hm_pos.ne']; ring
    rw [hdom]

/-- **Theorem 6, Item 1** (`corr_may17.tex:468-471`):
for any odd `m ≥ 3` and `ε > 0`, for all sufficiently large `n`,
`(1 / √2 - ε) * Ψ ≤ B_m^* ≤ (1 + ε) * Ψ`. -/
theorem boolean_modm_item1 {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (1 / Real.sqrt 2 - ε) * psiBound n m ≤ maxQuadBModCorr n m ∧
        maxQuadBModCorr n m ≤ (1 + ε) * psiBound n m := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  let C_m : ℝ := 2 * (m : ℝ) / ((m : ℝ) - 1)
  have hCm_pos : 0 < C_m := div_pos (by positivity) hm1_pos
  -- Lemma 35 with `ε * C_m / 2`!
  obtain ⟨N₃₅, hN₃₅⟩ := abs_bmodCorr_sub_re_domAngle_le hm_odd hm3 (by positivity : 0 < ε * C_m / 2)
  -- Theorem 5 on `φ_red := π / 2 - π / (2m)`!
  let φ_red := Real.pi / 2 - Real.pi / (2 * m)
  obtain ⟨hred_lo, hred_hi⟩ := domAngle_reduced_bounds hm3
  have hred_nn : 0 ≤ φ_red := by dsimp only [φ_red] at *; linarith [Real.pi_pos]
  obtain ⟨N₅, hN₅⟩ := quadratic_modCorr_main hred_nn hred_hi.le
  -- Bound `(cos φ_red / 2)^n / vPhi n φ_red → 0` for the upper bound, and Corollary 37 error `/
  -- 2^(n+1) √v → 0` for the lower bound!
  let r_err : ℝ := 2 * Real.sin (Real.pi / (4 * m))
  have ⟨hr_pos, hr_lt1, _, _, _⟩ := cor_e_phi_bounds_explicit (n := 0) hm_odd hm3
  obtain ⟨N_r, hN_r⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4) hr_lt1
  let r_odd : ℝ := Real.cos φ_red / (1 + Real.sin φ_red)
  have hcos_red_nn : 0 ≤ Real.cos φ_red :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hred_nn], hred_hi.le⟩
  have hsin_red_pos : 0 < Real.sin φ_red := (sin_cos_bounds_high hred_lo hred_hi.le).2.2.1.trans'
    (by positivity)
  have hro_nn : 0 ≤ r_odd := div_nonneg hcos_red_nn (by linarith)
  have hro_lt1 : r_odd < 1 := (div_lt_one (by linarith)).mpr
    (by linarith [(sin_cos_bounds_high hred_lo hred_hi.le).2.1])
  obtain ⟨N_o, hN_o⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4) hro_lt1
  refine ⟨max (max N₃₅ N₅) (max N_r N_o), fun n hn ↦ ?_⟩
  have hn35 : N₃₅ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn5 : N₅ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnr : N_r ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hno : N_o ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  set v := Real.sqrt (vPhi n (domAngle m))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (vPhi_pos n _)
  have h2v_ge_rt2 : Real.sqrt 2 ≤ (2 : ℝ) ^ (n + 1) * v := by
    have hdouble : (2 * Real.cos (Real.pi / (4 * m))) ^ 2 = 2 * (1 + Real.sin (domAngle m)) := by
      rw [sin_domAngle hm_odd hm3]
      have harg : Real.pi / (2 * m) = 2 * (Real.pi / (4 * m)) := by ring
      rw [harg, Real.cos_two_mul]; ring
    have hsq_ge : (Real.sqrt 2) ^ 2 ≤ ((2 : ℝ) ^ (n + 1) * v) ^ 2 := by
      dsimp only [v]
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (vPhi_pos n _).le, vPhi_eq_div]
      have hc : ((2 : ℝ) ^ (n + 1)) ^ 2 *
          (((1 + Real.sin (domAngle m)) ^ n + (1 - Real.sin (domAngle m)) ^ n) / 2 ^ (n + 1)) =
          2 * (2 * (1 + Real.sin (domAngle m))) ^ n +
            (2 : ℝ) ^ (n + 1) * (1 - Real.sin (domAngle m)) ^ n := by
        have h2pow : ((2 : ℝ) ^ (n + 1)) ^ 2 = (2 * (2 : ℝ) ^ n) * (2 : ℝ) ^ (n + 1) := by
          rw [sq, pow_succ]; ring
        rw [h2pow, mul_assoc, mul_div_cancel₀ _ (by positivity), mul_pow]; ring
      rw [hc]
      have h1_le : 1 ≤ 2 * (1 + Real.sin (domAngle m)) := by
        rw [← hdouble]
        have hlt3 : Real.pi / (4 * m) ≤ Real.pi / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
        have hc3 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by linarith [Real.pi_pos]) hlt3
        rw [Real.cos_pi_div_three] at hc3
        nlinarith
      have hp1 : 1 ≤ (2 * (1 + Real.sin (domAngle m))) ^ n := one_le_pow₀ h1_le
      have hp2 : 0 ≤ (2 : ℝ) ^ (n + 1) * (1 - Real.sin (domAngle m)) ^ n :=
        mul_nonneg (by positivity) (pow_nonneg (by linarith [Real.sin_le_one (domAngle m)]) n)
      linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2),
      ← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ (n + 1) * v)]
    exact Real.sqrt_le_sqrt hsq_ge
  constructor
  · -- Lower bound via `max (bmodCorr n m (e2 n)) (bmodCorr n m (e2 n + e1 n))`!
    have hcos_max : 1 / Real.sqrt 2 ≤
        max |Real.cos (chiAngle n m + Real.pi / 4)|
          |Real.cos (chiAngle n m - Real.pi / 4)| := by
      have hid : Real.cos (chiAngle n m - Real.pi / 4) =
          Real.sin (chiAngle n m + Real.pi / 4) := by
        have hsub : chiAngle n m - Real.pi / 4 = (chiAngle n m + Real.pi / 4) - Real.pi / 2 := by
          ring
        rw [hsub, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      have hsc := Real.sin_sq_add_cos_sq (chiAngle n m + Real.pi / 4)
      rw [← hid] at hsc
      set M_c := max |Real.cos (chiAngle n m + Real.pi / 4)|
        |Real.cos (chiAngle n m - Real.pi / 4)|
      have hM_sq : (1 / Real.sqrt 2) ^ 2 ≤ M_c ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have h1 : |Real.cos (chiAngle n m + Real.pi / 4)| ^ 2 ≤ M_c ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
        have h2 : |Real.cos (chiAngle n m - Real.pi / 4)| ^ 2 ≤ M_c ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
        rw [sq_abs] at h1 h2
        linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt 2),
        ← Real.sqrt_sq (show 0 ≤ M_c from le_max_of_le_left (abs_nonneg _))]
      exact Real.sqrt_le_sqrt hM_sq
    obtain ⟨_, _, hc1, hc2, hc3⟩ := cor_e_phi_bounds_explicit (n := n) hm_odd hm3
    have hr_n : r_err ^ n ≤ ε / 4 :=
      (pow_le_pow_of_le_one hr_pos.le hr_lt1.le hnr).trans hN_r.le
    have hr_2n : r_err ^ (2 * n) ≤ ε / 4 :=
      (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega : N_r ≤ 2 * n)).trans hN_r.le
    have hγ_lb : (1 - ε / 4) * ((2 : ℝ) ^ (n + 1) * v) ≤ gammaAmp n m := by
      have h3_lo := (abs_le.mp hc3).2
      have herr : Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ (2 * n) ≤
          (ε / 4) * ((2 : ℝ) ^ (n + 1) * v) := by
        calc Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ (2 * n)
            ≤ Real.sqrt 2 * (ε / 4) := mul_le_mul_of_nonneg_left hr_2n (by positivity)
          _ ≤ ((2 : ℝ) ^ (n + 1) * v) * (ε / 4) :=
              mul_le_mul_of_nonneg_right h2v_ge_rt2 (by positivity)
          _ = (ε / 4) * ((2 : ℝ) ^ (n + 1) * v) := by ring
      dsimp only [v] at *
      linarith
    have h1sqrt_le1 : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (by positivity), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have herr : Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ n ≤
        (ε / 4) * ((2 : ℝ) ^ (n + 1) * v) := by
      calc Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ n
          ≤ Real.sqrt 2 * (ε / 4) := mul_le_mul_of_nonneg_left hr_n (by positivity)
        _ ≤ ((2 : ℝ) ^ (n + 1) * v) * (ε / 4) :=
            mul_le_mul_of_nonneg_right h2v_ge_rt2 (by positivity)
        _ = (ε / 4) * ((2 : ℝ) ^ (n + 1) * v) := by ring
    have hsub_quarter : (2 : ℝ) ^ (n + 1) * ((1 / Real.sqrt 2 - ε / 2) * v) ≤
        (1 / Real.sqrt 2) * ((1 - ε / 4) * ((2 : ℝ) ^ (n + 1) * v)) -
          (ε / 4) * ((2 : ℝ) ^ (n + 1) * v) := by
      have hmul_le : (1 / Real.sqrt 2) * ((ε / 4) * ((2 : ℝ) ^ (n + 1) * v)) ≤
          1 * ((ε / 4) * ((2 : ℝ) ^ (n + 1) * v)) :=
        mul_le_mul_of_nonneg_right h1sqrt_le1 (by positivity)
      have hid1 : (1 / Real.sqrt 2) * ((1 - ε / 4) * ((2 : ℝ) ^ (n + 1) * v)) =
          (1 / Real.sqrt 2) * ((2 : ℝ) ^ (n + 1) * v) -
            (1 / Real.sqrt 2) * ((ε / 4) * ((2 : ℝ) ^ (n + 1) * v)) := by ring
      have hid2 : (2 : ℝ) ^ (n + 1) * ((1 / Real.sqrt 2 - ε / 2) * v) =
          (1 / Real.sqrt 2) * ((2 : ℝ) ^ (n + 1) * v) -
            2 * ((ε / 4) * ((2 : ℝ) ^ (n + 1) * v)) := by ring
      linarith
    have hex_s : ∃ s : BoolPoly n, IsQuadraticPoly n s ∧
        (1 / Real.sqrt 2 - ε / 2) * v ≤ |(modExp n (domAngle m) s).re| := by
      by_cases hwhich :
          |Real.cos (chiAngle n m - Real.pi / 4)| ≤ |Real.cos (chiAngle n m + Real.pi / 4)|
      · refine ⟨e2 n, isDegreeLE_esymmPoly n 2, ?_⟩
        rw [max_eq_left hwhich] at hcos_max
        have hlo := (abs_le.mp hc1).1
        have hprod : (1 / Real.sqrt 2) * ((1 - ε / 4) * ((2 : ℝ) ^ (n + 1) * v)) ≤
            |Real.cos (chiAngle n m + Real.pi / 4)| * gammaAmp n m := by
          by_cases h14 : 0 ≤ 1 - ε / 4
          · exact mul_le_mul hcos_max hγ_lb
              (mul_nonneg h14 (by positivity)) (abs_nonneg _)
          · exact le_trans
              (mul_nonpos_of_nonneg_of_nonpos (by positivity)
                (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
              (mul_nonneg (abs_nonneg _) (gammaAmp_nonneg n m))
        have h2_le : (2 : ℝ) ^ (n + 1) * ((1 / Real.sqrt 2 - ε / 2) * v) ≤
            (2 : ℝ) ^ (n + 1) * |(modExp n (domAngle m) (e2 n)).re| := by
          linarith
        exact le_of_mul_le_mul_left h2_le (by positivity)
      · push Not at hwhich
        refine ⟨e2 n + e1 n, Submodule.add_mem _ (isDegreeLE_esymmPoly n 2)
          (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1)), ?_⟩
        rw [max_eq_right hwhich.le] at hcos_max
        have hlo := (abs_le.mp hc2).1
        have hprod : (1 / Real.sqrt 2) * ((1 - ε / 4) * ((2 : ℝ) ^ (n + 1) * v)) ≤
            |Real.cos (chiAngle n m - Real.pi / 4)| * gammaAmp n m := by
          by_cases h14 : 0 ≤ 1 - ε / 4
          · exact mul_le_mul hcos_max hγ_lb
              (mul_nonneg h14 (by positivity)) (abs_nonneg _)
          · exact le_trans
              (mul_nonpos_of_nonneg_of_nonpos (by positivity)
                (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
              (mul_nonneg (abs_nonneg _) (gammaAmp_nonneg n m))
        have h2_le : (2 : ℝ) ^ (n + 1) * ((1 / Real.sqrt 2 - ε / 2) * v) ≤
            (2 : ℝ) ^ (n + 1) * |(modExp n (domAngle m) (e2 n + e1 n)).re| := by
          linarith
        exact le_of_mul_le_mul_left h2_le (by positivity)
    obtain ⟨s, hs_quad, hs_lb⟩ := hex_s
    have h35_s := (abs_le.mp (hN₃₅ n hn35 s hs_quad)).1
    rw [psiBound_eq]
    refine le_trans ?_ (bmodCorr_le_maxQuadBModCorr hs_quad)
    have hmul_s := mul_le_mul_of_nonneg_left hs_lb hCm_pos.le
    have halg : (1 / Real.sqrt 2 - ε) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * v) =
        C_m * ((1 / Real.sqrt 2 - ε / 2) * v) - ε * C_m / 2 * v := by
      dsimp only [C_m]; ring
    dsimp only [C_m, v] at *
    linarith
  · -- Upper bound for `maxQuadBModCorr n m`!
    obtain ⟨p, hp_quad, hp_max⟩ := exists_isQuadraticPoly_bmodCorr_eq_maxQuadBModCorr n m
    rw [← hp_max]
    have h35_p := (abs_le.mp (hN₃₅ n hn35 p hp_quad)).2
    obtain ⟨hv_eq, hred_cases⟩ := modCorr_domAngle_eq_reduced hm_odd hm3 p
    let p' : BoolPoly n := if m % 4 = 3 then p + e1 n else p
    have hp'_quad : IsQuadraticPoly n p' := by
      dsimp only [p']; split_ifs
      · exact Submodule.add_mem _ hp_quad (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1))
      · exact hp_quad
    have hcorr_eq : modCorr n (domAngle m) p = modCorr n φ_red p' := by
      dsimp only [p']
      rcases hred_cases with ⟨hm4, heq⟩ | ⟨hm4, heq⟩
      · simp [hm4, heq, φ_red]
      · have hno : m % 4 ≠ 3 := by omega
        simp [hno, heq, φ_red]
    have hp'_sq : modCorr n φ_red p' ^ 2 ≤ vPhi n φ_red + (Real.cos φ_red / 2) ^ n := by
      have hcos_pow_nn : 0 ≤ (Real.cos φ_red / 2) ^ n := pow_nonneg (by positivity) n
      by_cases hshift : ∃ c : ZMod 2,
          p' = e2 n + constPoly n c ∨ p' = e2 n + e1 n + constPoly n c
      · have hmem : modCorr n φ_red p' = modCorr n φ_red (e2 n) ∨
            modCorr n φ_red p' = modCorr n φ_red (e2 n + e1 n) := by
          rcases hshift with ⟨c, hp'c | hp'c⟩
          · left; rw [hp'c]; exact modCorr_add_constPoly n φ_red (e2 n) c
          · right; rw [hp'c]; exact modCorr_add_constPoly n φ_red (e2 n + e1 n) c
        rcases Nat.even_or_odd n with hn_ev | hn_odd
        · rcases hmem with hm_eq | hm_eq
          · rw [hm_eq, (modCorr_e2_of_even hn_ev φ_red).1,
              Real.sq_sqrt (vPhi_pos n φ_red).le]; linarith
          · rw [hm_eq, (modCorr_e2_of_even hn_ev φ_red).2,
              Real.sq_sqrt (vPhi_pos n φ_red).le]; linarith
        · have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by rcases hn_odd with ⟨q, hq⟩; omega
          rcases hmod4 with hm1 | hm3_n
          · rcases hmem with hm_eq | hm_eq
            · rw [hm_eq, (modCorr_e2_of_mod_four_eq_one hm1 φ_red).1,
                Real.sq_sqrt (by linarith [(vPhi_pos n φ_red).le])]
            · rw [hm_eq, (modCorr_e2_of_mod_four_eq_one hm1 φ_red).2]
              by_cases hnn_sub : 0 ≤ vPhi n φ_red - (Real.cos φ_red / 2) ^ n
              · rw [Real.sq_sqrt hnn_sub]; linarith
              · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]; linarith [(vPhi_pos n φ_red).le]
          · rcases hmem with hm_eq | hm_eq
            · rw [hm_eq, (modCorr_e2_of_mod_four_eq_three hm3_n φ_red).1]
              by_cases hnn_sub : 0 ≤ vPhi n φ_red - (Real.cos φ_red / 2) ^ n
              · rw [Real.sq_sqrt hnn_sub]; linarith
              · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]; linarith [(vPhi_pos n φ_red).le]
            · rw [hm_eq, (modCorr_e2_of_mod_four_eq_three hm3_n φ_red).2,
                Real.sq_sqrt (by linarith [(vPhi_pos n φ_red).le])]
      · push Not at hshift
        have hd := ((hN₅ n hn5).2.1 hred_lo).2.2.2 p' hp'_quad hshift
        have hle_v : modCorr n φ_red p' ≤ Real.sqrt (vPhi n φ_red) := by
          refine hd.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_)
          rw [Real.sqrt_le_one]
          dsimp only [φ_red] at *
          linarith [(sin_cos_bounds_high hred_lo hred_hi.le).2.1]
        have hsq := pow_le_pow_left₀ (modCorrelation_nonneg _ _) hle_v 2
        rw [Real.sq_sqrt (vPhi_pos n φ_red).le] at hsq
        linarith
    have hro_pow : r_odd ^ n ≤ ε / 4 :=
      (pow_le_pow_of_le_one hro_nn hro_lt1.le hno).trans hN_o.le
    have hcos_pow_ub : (Real.cos φ_red / 2) ^ n ≤ (ε / 2) * vPhi n φ_red := by
      dsimp only [r_odd] at hro_pow
      rw [div_pow, div_le_iff₀ (pow_pos (by linarith) n)] at hro_pow
      rw [vPhi_eq_div, div_pow, pow_succ]
      have hnn : 0 ≤ (1 - Real.sin φ_red) ^ n :=
        pow_nonneg (by linarith [Real.sin_le_one φ_red]) n
      field_simp
      linarith [mul_nonneg hε.le hnn]
    have hp'_ub : modCorr n φ_red p' ≤ (1 + ε / 2) * v := by
      have hsq : modCorr n φ_red p' ^ 2 ≤ ((1 + ε / 2) * v) ^ 2 := by
        calc
          modCorr n φ_red p' ^ 2 ≤ vPhi n φ_red + (Real.cos φ_red / 2) ^ n := hp'_sq
          _ ≤ (1 + ε / 2) * vPhi n φ_red := by linarith
          _ = (1 + ε / 2) * v ^ 2 := by
            rw [← hv_eq]; dsimp only [v, φ_red]; rw [Real.sq_sqrt (vPhi_pos n _).le]
          _ ≤ (1 + ε / 2) ^ 2 * v ^ 2 :=
                mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg v)
          _ = ((1 + ε / 2) * v) ^ 2 := by ring
      rw [← Real.sqrt_sq (show 0 ≤ modCorr n φ_red p' from modCorrelation_nonneg _ _),
        ← Real.sqrt_sq (by positivity : 0 ≤ (1 + ε / 2) * v)]
      exact Real.sqrt_le_sqrt hsq
    have hre_ub : |(modExp n (domAngle m) p).re| ≤ (1 + ε / 2) * v :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_modExp_eq_modCorr, hcorr_eq]; exact hp'_ub)
    rw [psiBound_eq]
    have hmul := mul_le_mul_of_nonneg_left hre_ub hCm_pos.le
    have halg : C_m * ((1 + ε / 2) * v) + ε * C_m / 2 * v =
        (1 + ε) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * v) := by
      dsimp only [C_m]; ring
    dsimp only [C_m, v] at *
    linarith

theorem abs_cos_int_mul_pi (z : ℤ) : |Real.cos (z * Real.pi)| = 1 := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have : ((k : ℤ) + 1 : ℤ) * Real.pi = (k : ℤ) * Real.pi + Real.pi := by push_cast; ring
    rw [this, Real.cos_add_pi, abs_neg, ih]
  | pred k ih =>
    have hsub : ((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi =
        ((-(k : ℤ) : ℤ) : ℝ) * Real.pi - Real.pi := by
      rw [Int.cast_sub, Int.cast_one]; ring
    rw [hsub, Real.cos_sub_pi, abs_neg, ih]

theorem abs_cos_int_half_pi_pm_quarter (z : ℤ) :
    |Real.cos (z * (Real.pi / 2) + Real.pi / 4)| = 1 / Real.sqrt 2 ∧
      |Real.cos (z * (Real.pi / 2) - Real.pi / 4)| = 1 / Real.sqrt 2 := by
  have h1_rt2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; linear_combination hsq
  have hstep : ∀ θ : ℝ,
      (|Real.cos θ| = 1 / Real.sqrt 2 ∧ |Real.sin θ| = 1 / Real.sqrt 2) →
      (|Real.cos (θ + Real.pi / 2)| = 1 / Real.sqrt 2 ∧
        |Real.sin (θ + Real.pi / 2)| = 1 / Real.sqrt 2) ∧
      (|Real.cos (θ - Real.pi / 2)| = 1 / Real.sqrt 2 ∧
        |Real.sin (θ - Real.pi / 2)| = 1 / Real.sqrt 2) := fun θ ⟨hc, hs⟩ ↦ by
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, abs_neg, abs_neg]
    exact ⟨⟨hs, hc⟩, ⟨hs, hc⟩⟩
  have hind : ∀ (w : ℤ) (δ : ℝ),
      (|Real.cos δ| = 1 / Real.sqrt 2 ∧ |Real.sin δ| = 1 / Real.sqrt 2) →
      |Real.cos (w * (Real.pi / 2) + δ)| = 1 / Real.sqrt 2 ∧
        |Real.sin (w * (Real.pi / 2) + δ)| = 1 / Real.sqrt 2 := by
    intro w δ h0
    induction w using Int.induction_on with
    | zero => simpa using h0
    | succ k ih =>
      have : (((k : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) + δ =
          ((k : ℤ) * (Real.pi / 2) + δ) + Real.pi / 2 := by push_cast; ring
      rw [this]; exact (hstep _ ih).1
    | pred k ih =>
      have : ((-(k : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2) + δ =
          (((-(k : ℤ) : ℤ) : ℝ) * (Real.pi / 2) + δ) - Real.pi / 2 := by
        rw [Int.cast_sub, Int.cast_one]; ring
      rw [this]; exact (hstep _ ih).2
  have hpos4 : |Real.cos (Real.pi / 4)| = 1 / Real.sqrt 2 ∧
      |Real.sin (Real.pi / 4)| = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, h1_rt2,
      abs_of_pos (by positivity)]
    exact ⟨rfl, rfl⟩
  have hneg4 : |Real.cos (-(Real.pi / 4))| = 1 / Real.sqrt 2 ∧
      |Real.sin (-(Real.pi / 4))| = 1 / Real.sqrt 2 := by
    rw [Real.cos_neg, Real.sin_neg, abs_neg]
    exact hpos4
  exact ⟨(hind z (Real.pi / 4) hpos4).1, by
    simpa [sub_eq_add_neg] using (hind z (-(Real.pi / 4)) hneg4).1⟩

/-- **Theorem 6, Item 2** (`corr_may17.tex:472-475`):
for any odd `m ≥ 3` and `ε > 0`, for all sufficiently large `n` satisfying
`n % (4 * m) = m ∨ n % (4 * m) = 3 * m`, the maximum `B_m^*` over all quadratic polynomials is
attained **with exact equality** by `e^2` or `e^2 + e^1`, and equals `(1 ± ε) * Ψ`. -/
theorem boolean_modm_item2 {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (n % (4 * m) = m ∨ n % (4 * m) = 3 * m) →
      maxQuadBModCorr n m = max (bmodCorr n m (e2 n)) (bmodCorr n m (e2 n + e1 n)) ∧
        (1 - ε) * psiBound n m ≤ maxQuadBModCorr n m ∧
        maxQuadBModCorr n m ≤ (1 + ε) * psiBound n m := by
  have hm_pos : (0 : ℝ) < m := by positivity
  let C_m : ℝ := 2 * (m : ℝ) / ((m : ℝ) - 1)
  have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hCm_pos : 0 < C_m := div_pos (by positivity) hm1_pos
  let φ_red := Real.pi / 2 - Real.pi / (2 * m)
  obtain ⟨hred_lo, hred_hi⟩ := domAngle_reduced_bounds hm3
  obtain ⟨hcos_nn, hcos_lt_sin, _, _, hsin_le1⟩ := sin_cos_bounds_high hred_lo hred_hi.le
  let ρ : ℝ := Real.sqrt (1 - (Real.sin φ_red - Real.cos φ_red) / 40)
  have hρ_lt1 : ρ < 1 := by
    calc
      ρ < Real.sqrt 1 := by
        dsimp only [ρ, φ_red]
        exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  let δ := min (ε / 2) ((1 - ρ) / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  obtain ⟨N₁, hN₁⟩ := boolean_modm_item1 hm_odd hm3 hε
  obtain ⟨N₃₅, hN₃₅⟩ := abs_bmodCorr_sub_re_domAngle_le hm_odd hm3 (by positivity : 0 < δ * C_m / 2)
  obtain ⟨N₅, hN₅⟩ := modCorr_quadratic_le_of_high_angle hred_lo hred_hi.le
  let r_err : ℝ := 2 * Real.sin (Real.pi / (4 * m))
  have ⟨hr_pos, hr_lt1, _, _, _⟩ := cor_e_phi_bounds_explicit (n := 0) hm_odd hm3
  obtain ⟨N_r, hN_r⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ / 4) hr_lt1
  refine ⟨max (max N₁ N₃₅) (max N₅ N_r), fun n hn hmod ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn35 : N₃₅ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn5 : N₅ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnr : N_r ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  set v := Real.sqrt (vPhi n (domAngle m))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (vPhi_pos n _)
  -- Step 1: When `n % (4m) ∈ {m, 3m}`, `max |cos(χ + π/4)| |cos(χ - π/4)| = 1`!
  have hcos_eq1 : max |Real.cos (chiAngle n m + Real.pi / 4)|
      |Real.cos (chiAngle n m - Real.pi / 4)| = 1 := by
    refine le_antisymm (max_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)) ?_
    obtain ⟨q, hnq⟩ : ∃ q : ℕ, n = 4 * m * q + n % (4 * m) :=
      ⟨n / (4 * m), (Nat.div_add_mod n (4 * m)).symm⟩
    unfold chiAngle
    rcases hmod with hrem | hrem
    · rw [hrem] at hnq
      have hdiv : (n : ℝ) * Real.pi / (4 * m) = (q : ℝ) * Real.pi + Real.pi / 4 := by
        rw [hnq]; push_cast; field_simp [hm_pos.ne']
      rw [hdiv]
      split_ifs
      · refine le_trans ?_ (le_max_right _ _)
        have : (q : ℝ) * Real.pi + Real.pi / 4 - Real.pi / 4 = ((q : ℤ) : ℝ) * Real.pi := by
          push_cast; ring
        rw [this, abs_cos_int_mul_pi]
      · refine le_trans ?_ (le_max_left _ _)
        have : -((q : ℝ) * Real.pi + Real.pi / 4) + Real.pi / 4 =
            ((-(q : ℤ) : ℤ) : ℝ) * Real.pi := by
          rw [Int.cast_neg, Int.cast_natCast]; ring
        rw [this, abs_cos_int_mul_pi]
    · rw [hrem] at hnq
      have hdiv : (n : ℝ) * Real.pi / (4 * m) = (q : ℝ) * Real.pi + 3 * Real.pi / 4 := by
        rw [hnq]; push_cast; field_simp [hm_pos.ne']
      rw [hdiv]
      split_ifs
      · refine le_trans ?_ (le_max_left _ _)
        have : (q : ℝ) * Real.pi + 3 * Real.pi / 4 + Real.pi / 4 =
            (((q : ℤ) + 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [this, abs_cos_int_mul_pi]
      · refine le_trans ?_ (le_max_right _ _)
        have : -((q : ℝ) * Real.pi + 3 * Real.pi / 4) - Real.pi / 4 =
            ((-(q : ℤ) - 1 : ℤ) : ℝ) * Real.pi := by
          rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]; ring
        rw [this, abs_cos_int_mul_pi]
  -- Step 2: Deduce `max (bmodCorr n m (e2 n)) (bmodCorr n m (e2 n + e1 n)) ≥ (1 - δ) * psiBound n
  -- m`!
  obtain ⟨_, _, hc1, hc2, hc3⟩ := cor_e_phi_bounds_explicit (n := n) hm_odd hm3
  have h2v_ge_rt2 : Real.sqrt 2 ≤ (2 : ℝ) ^ (n + 1) * v := by
    have hnorm_sub := (one_sub_I_exp_domAngle hm_odd hm3).1
    have hγ_ge : Real.sqrt 2 ≤ gammaAmp n m := by
      unfold gammaAmp; rw [hnorm_sub]
      have hlt3 : Real.pi / (4 * m) ≤ Real.pi / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]) hlt3
      rw [Real.cos_pi_div_three] at hc
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    have hγ_le_2v : gammaAmp n m ≤ (2 : ℝ) ^ (n + 1) * v := by
      have hdouble : (2 * Real.cos (Real.pi / (4 * m))) ^ 2 = 2 * (1 + Real.sin (domAngle m)) := by
        rw [sin_domAngle hm_odd hm3]
        have harg : Real.pi / (2 * m) = 2 * (Real.pi / (4 * m)) := by ring
        rw [harg, Real.cos_two_mul]; ring
      have hsq : gammaAmp n m ^ 2 ≤ ((2 : ℝ) ^ (n + 1) * v) ^ 2 := by
        rw [gammaAmp_eq]; dsimp only [v]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (vPhi_pos n _).le,
          hnorm_sub, ← pow_mul, mul_comm n 2, pow_mul, hdouble, vPhi_eq_div]
        have hc : ((2 : ℝ) ^ (n + 1)) ^ 2 *
            (((1 + Real.sin (domAngle m)) ^ n + (1 - Real.sin (domAngle m)) ^ n) /
              2 ^ (n + 1)) =
            2 * (2 * (1 + Real.sin (domAngle m))) ^ n +
              (2 : ℝ) ^ (n + 1) * (1 - Real.sin (domAngle m)) ^ n := by
          have h2pow : ((2 : ℝ) ^ (n + 1)) ^ 2 = (2 * (2 : ℝ) ^ n) * (2 : ℝ) ^ (n + 1) := by
            rw [sq, pow_succ]; ring
          rw [h2pow, mul_assoc, mul_div_cancel₀ _ (by positivity), mul_pow]; ring
        rw [hc]
        exact le_add_of_nonneg_right
          (mul_nonneg (by positivity)
            (pow_nonneg (by linarith [Real.sin_le_one (domAngle m)]) n))
      rw [← Real.sqrt_sq (gammaAmp_nonneg n m),
        ← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ (n + 1) * v)]
      exact Real.sqrt_le_sqrt hsq
    exact hγ_ge.trans hγ_le_2v
  have hr_n : r_err ^ n ≤ δ / 4 :=
    (pow_le_pow_of_le_one hr_pos.le hr_lt1.le hnr).trans hN_r.le
  have hr_2n : r_err ^ (2 * n) ≤ δ / 4 :=
    (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega : N_r ≤ 2 * n)).trans hN_r.le
  have herr_n : Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ n ≤
      (δ / 4) * ((2 : ℝ) ^ (n + 1) * v) := by
    calc Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ n
        ≤ Real.sqrt 2 * (δ / 4) := mul_le_mul_of_nonneg_left hr_n (by positivity)
      _ ≤ ((2 : ℝ) ^ (n + 1) * v) * (δ / 4) := mul_le_mul_of_nonneg_right h2v_ge_rt2 (by positivity)
      _ = (δ / 4) * ((2 : ℝ) ^ (n + 1) * v) := by ring
  have herr_2n : Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ (2 * n) ≤
      (δ / 4) * ((2 : ℝ) ^ (n + 1) * v) := by
    calc Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ (2 * n)
        ≤ Real.sqrt 2 * (δ / 4) := mul_le_mul_of_nonneg_left hr_2n (by positivity)
      _ ≤ ((2 : ℝ) ^ (n + 1) * v) * (δ / 4) := mul_le_mul_of_nonneg_right h2v_ge_rt2 (by positivity)
      _ = (δ / 4) * ((2 : ℝ) ^ (n + 1) * v) := by ring
  have hγ_lb : (1 - δ / 4) * ((2 : ℝ) ^ (n + 1) * v) ≤ gammaAmp n m := by
    have h3 := (abs_le.mp hc3).2
    dsimp only [v] at *
    linarith
  have h2_alg : (2 : ℝ) ^ (n + 1) * ((1 - δ / 2) * v) =
      (1 - δ / 4) * ((2 : ℝ) ^ (n + 1) * v) - (δ / 4) * ((2 : ℝ) ^ (n + 1) * v) := by ring
  have hsym_lb : (1 - δ) * psiBound n m ≤
      max (bmodCorr n m (e2 n)) (bmodCorr n m (e2 n + e1 n)) := by
    by_cases hwhich :
        |Real.cos (chiAngle n m - Real.pi / 4)| ≤ |Real.cos (chiAngle n m + Real.pi / 4)|
    · rw [max_eq_left hwhich] at hcos_eq1
      have hre_lb : (1 - δ / 2) * v ≤ |(modExp n (domAngle m) (e2 n)).re| := by
        have hlo := (abs_le.mp hc1).1
        rw [hcos_eq1, one_mul] at hlo
        have h2 : (2 : ℝ) ^ (n + 1) * ((1 - δ / 2) * v) ≤
            (2 : ℝ) ^ (n + 1) * |(modExp n (domAngle m) (e2 n)).re| := by linarith
        exact le_of_mul_le_mul_left h2 (by positivity)
      have h35_e2 := (abs_le.mp (hN₃₅ n hn35 (e2 n) (isDegreeLE_esymmPoly n 2))).1
      refine le_trans ?_ (le_max_left _ _)
      rw [psiBound_eq]
      have hm1 := mul_le_mul_of_nonneg_left hre_lb hCm_pos.le
      have halg : (1 - δ) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * v) =
          C_m * ((1 - δ / 2) * v) - δ * C_m / 2 * v := by dsimp only [C_m]; ring
      dsimp only [C_m, v] at *
      linarith
    · push Not at hwhich
      rw [max_eq_right hwhich.le] at hcos_eq1
      have hre_lb : (1 - δ / 2) * v ≤ |(modExp n (domAngle m) (e2 n + e1 n)).re| := by
        have hlo := (abs_le.mp hc2).1
        rw [hcos_eq1, one_mul] at hlo
        have h2 : (2 : ℝ) ^ (n + 1) * ((1 - δ / 2) * v) ≤
            (2 : ℝ) ^ (n + 1) * |(modExp n (domAngle m) (e2 n + e1 n)).re| := by linarith
        exact le_of_mul_le_mul_left h2 (by positivity)
      have hq21 : IsQuadraticPoly n (e2 n + e1 n) :=
        Submodule.add_mem _ (isDegreeLE_esymmPoly n 2)
          (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1))
      have h35_e21 := (abs_le.mp (hN₃₅ n hn35 (e2 n + e1 n) hq21)).1
      refine le_trans ?_ (le_max_right _ _)
      rw [psiBound_eq]
      have hm1 := mul_le_mul_of_nonneg_left hre_lb hCm_pos.le
      have halg : (1 - δ) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * v) =
          C_m * ((1 - δ / 2) * v) - δ * C_m / 2 * v := by dsimp only [C_m]; ring
      dsimp only [C_m, v] at *
      linarith
  -- Step 3: Show every quadratic `p` has `bmodCorr n m p ≤ max (bmodCorr n m (e2 n)) (bmodCorr n m
  -- (e2 n + e1 n))`!
  have hmax_eq : maxQuadBModCorr n m = max (bmodCorr n m (e2 n)) (bmodCorr n m (e2 n + e1 n)) := by
    refine le_antisymm ?_ (max_le (bmodCorr_le_maxQuadBModCorr (isDegreeLE_esymmPoly n 2))
      (bmodCorr_le_maxQuadBModCorr (Submodule.add_mem _ (isDegreeLE_esymmPoly n 2)
        (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1)))))
    obtain ⟨p, hp_quad, hp_eq⟩ := exists_isQuadraticPoly_bmodCorr_eq_maxQuadBModCorr n m
    rw [← hp_eq]
    by_cases hshift : ∃ c : ZMod 2,
        p = e2 n + constPoly n c ∨ p = e2 n + e1 n + constPoly n c
    · rcases hshift with ⟨c, rfl | rfl⟩
      · rw [bmodCorr_add_constPoly]; exact le_max_left _ _
      · rw [bmodCorr_add_constPoly]; exact le_max_right _ _
    · push Not at hshift
      obtain ⟨hv_eq, hred_cases⟩ := modCorr_domAngle_eq_reduced hm_odd hm3 p
      let p' : BoolPoly n := if m % 4 = 3 then p + e1 n else p
      have hp'_quad : IsQuadraticPoly n p' := by
        dsimp only [p']; split_ifs
        · exact Submodule.add_mem _ hp_quad (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1))
        · exact hp_quad
      have hp'_not_shift : ∀ c : ZMod 2,
          p' ≠ e2 n + constPoly n c ∧ p' ≠ e2 n + e1 n + constPoly n c := by
        intro c; dsimp only [p']; split_ifs
        · constructor
          · intro heq
            apply (hshift c).2
            funext x
            have hx := congrFun heq x
            simp only [Pi.add_apply] at hx ⊢
            have : ∀ a b d : ZMod 2, a + b = d → a = d + b := by decide
            rw [this _ _ _ hx]; ring
          · intro heq
            apply (hshift c).1
            funext x
            have hx := congrFun heq x
            simp only [Pi.add_apply] at hx ⊢
            have : ∀ a b d f : ZMod 2, a + b = d + b + f → a = d + f := by decide
            exact this _ _ _ _ hx
        · exact hshift c
      have hd := hN₅ n hn5 p' hp'_quad hp'_not_shift
      have hcorr_eq : modCorr n (domAngle m) p = modCorr n φ_red p' := by
        dsimp only [p']
        rcases hred_cases with ⟨hm4, heq⟩ | ⟨hm4, heq⟩
        · simp [hm4, heq, φ_red]
        · have hno : m % 4 ≠ 3 := by omega
          simp [hno, heq, φ_red]
      have hre_ub : |(modExp n (domAngle m) p).re| ≤ ρ * v := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_modExp_eq_modCorr, hcorr_eq]
        simpa [ρ, v, φ_red, hv_eq] using hd
      have h35_p := (abs_le.mp (hN₃₅ n hn35 p hp_quad)).2
      have hδ_rho : δ ≤ (1 - ρ) / 4 := min_le_right _ _
      have hp_ub : bmodCorr n m p ≤ (1 - δ) * psiBound n m := by
        rw [psiBound_eq]
        have hm1 := mul_le_mul_of_nonneg_left hre_ub hCm_pos.le
        have hgap : C_m * (ρ * v) + δ * C_m / 2 * v ≤
            (1 - δ) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * v) := by
          calc
            C_m * (ρ * v) + δ * C_m / 2 * v
                = (ρ + δ / 2) * (C_m * v) := by ring
            _ ≤ (1 - δ) * (C_m * v) :=
                  mul_le_mul_of_nonneg_right (by linarith [hδ_rho]) (by positivity)
            _ = (1 - δ) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * v) := rfl
        dsimp only [C_m, v] at *
        linarith
      exact hp_ub.trans hsym_lb
  refine ⟨hmax_eq, ?_, (hN₁ n hn1).2⟩
  have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
  have hpsi_pos : 0 < psiBound n m := by rw [psiBound_eq]; exact mul_pos hCm_pos hv_pos
  have h1e : (1 - ε) * psiBound n m ≤ (1 - δ) * psiBound n m :=
    mul_le_mul_of_nonneg_right (by linarith) hpsi_pos.le
  exact h1e.trans (hmax_eq ▸ hsym_lb)

end Papers.arxiv_2311_09370
