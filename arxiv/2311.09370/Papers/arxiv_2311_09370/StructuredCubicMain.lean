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

public import Papers.arxiv_2311_09370.StructuredCubic
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 40: Structured Cubic Polynomials Lose to Quadratics (`arXiv:2311.09370`, §8)

This module proves **Theorem 40** (`corr_may17.tex:2083-2089,
2127-2154`) under standard Lean axioms:

* Boundary equality (`e3_modCorr_pi_div_four_eq_max_quad` and
  `not_symm_deg3_part_loses_at_pi_div_four`): at `φ = π / 4` (where
  `|sin φ| = |cos φ| = 1 / √2`), for every `k : ℕ` and `n = 8 * k + 2`,
  `modExp n (π/4) (e3 n) = modExp n (π/4) 0`, so
  `C_{π/4}(e^3) = C_{π/4}(0) = max_{s ∈ {0, e^1, e^2, e^2 + e^1}} C_{π/4}(s) > 0`.
* **Theorem 40 (`\label{thm:symm_deg3_part_loses}`, `symm_deg3_part_loses`)**: for every angle `φ`
  with `|sin φ| ≠ |cos φ|` and all sufficiently large `n`, every structured cubic polynomial
  `t = e^3 + q` (`q` quadratic) satisfies
  `C_φ(e^3 + q) ≤ (3 / 4) * max_{s ∈ {0, e^1, e^2, e^2 + e^1}} C_φ(s)`.
* Modular-angle specialization (`symm_deg3_part_loses_mod_m`): for every odd modulus `m` and every
  `k : ℤ`, `|sin(2π k / m)| ≠ |cos(2π k / m)|` holds automatically, so Theorem 40 applies without
  extra angle assumptions to all odd-modulus exponential sums.
-/

public section

namespace Papers.arxiv_2311_09370

open Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

/-- Maximum correlation `max_{s ∈ {0, e^1, e^2, e^2 + e^1}} C_φ(s)` among the four canonical
symmetric quadratic polynomials (`corr_may17.tex:2087`). -/
noncomputable def maxSymmQuadModCorr (n : ℕ) (φ : ℝ) : ℝ :=
  max (max (modCorr n φ 0) (modCorr n φ (e1 n)))
    (max (modCorr n φ (e2 n)) (modCorr n φ (e2 n + e1 n)))

private lemma maxSymmQuadModCorr_nonneg (n : ℕ) (φ : ℝ) :
    0 ≤ maxSymmQuadModCorr n φ :=
  (modCorrelation_nonneg φ (0 : BoolPoly n)).trans
    ((le_max_left _ _).trans (le_max_left _ _))

/-! ### Boundary equality at `φ = π / 4` (`|sin φ| = |cos φ|`) and `n = 8 * k + 2` -/

private lemma neg_one_pow_choose_three_dft (w : ℕ) :
    ((-1 : ℂ) ^ (w.choose 3)) =
      (1 / 2 : ℂ) - (Complex.I / 2) * Complex.I ^ w +
        (1 / 2 : ℂ) * (-1 : ℂ) ^ w + (Complex.I / 2) * (-Complex.I) ^ w := by
  have hmod2 : w.choose 3 % 2 = (w % 4).choose 3 % 2 :=
    (choose_mod_pow_prime_eq (δ := 2) Nat.prime_two (by decide : 3 < 2 ^ 2) w).symm
  have hsign : ((-1 : ℂ) ^ (w.choose 3)) = ((-1 : ℂ) ^ ((w % 4).choose 3)) := by
    rw [← zmod2_neg_one_pow_natCast (w.choose 3),
      ← zmod2_neg_one_pow_natCast ((w % 4).choose 3)]
    congr 2
    exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hmod2
  rw [hsign]
  obtain ⟨q, r, hr, hwr⟩ : ∃ q r, r < 4 ∧ w = 4 * q + r :=
    ⟨w / 4, w % 4, Nat.mod_lt w (by decide), (Nat.div_add_mod w 4).symm⟩
  have hrem : w % 4 = r := by omega
  rw [hrem, hwr]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI4 : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I * Complex.I) * (Complex.I * Complex.I) := by ring
      _ = 1 := by rw [hI2]; ring
  have hnI4 : (-Complex.I) ^ 4 = 1 := by
    calc
      (-Complex.I) ^ 4 = Complex.I ^ 4 := by ring
      _ = 1 := hI4
  have hn1_4 : (-1 : ℂ) ^ 4 = 1 := by norm_num
  rw [pow_add, pow_mul, hI4, one_pow, one_mul, pow_add, pow_mul, hn1_4, one_pow, one_mul,
    pow_add, pow_mul, hnI4, one_pow, one_mul]
  interval_cases r
  · simp; ring
  · rw [show (1 : ℕ).choose 3 = 0 from rfl, pow_zero]
    rw [show (1 / 2 : ℂ) - (Complex.I / 2) * Complex.I ^ 1 +
      (1 / 2 : ℂ) * (-1 : ℂ) ^ 1 + (Complex.I / 2) * (-Complex.I) ^ 1 =
      -(Complex.I * Complex.I) by ring, hI2]; ring
  · rw [show (2 : ℕ).choose 3 = 0 from rfl, pow_zero]
    ring
  · rw [show (3 : ℕ).choose 3 = 1 from rfl, pow_one]
    rw [show (1 / 2 : ℂ) - (Complex.I / 2) * Complex.I ^ 3 +
      (1 / 2 : ℂ) * (-1 : ℂ) ^ 3 + (Complex.I / 2) * (-Complex.I) ^ 3 =
      -((Complex.I * Complex.I) ^ 2) by ring, hI2]; ring

/-- **Formalization-note boundary theorem for Theorem 40 (`corr_may17.tex:2084-2088, 2138-2148`)**:
at `φ = π / 4` (where `|sin(π/4)| = |cos(π/4)|`), for every `k : ℕ` and `n = 8 * k + 2`,
`modExp n (π/4) (e3 n) = modExp n (π/4) 0`, and hence
`C_{π/4}(e^3) = max_{s ∈ {0, e^1, e^2, e^2 + e^1}} C_{π/4}(s) > 0`. -/
theorem e3_modCorr_pi_div_four_eq_max_quad (k : ℕ) :
    modExp (8 * k + 2) (Real.pi / 4) (e3 (8 * k + 2)) =
      modExp (8 * k + 2) (Real.pi / 4) 0 ∧
    modCorr (8 * k + 2) (Real.pi / 4) (e3 (8 * k + 2)) =
      maxSymmQuadModCorr (8 * k + 2) (Real.pi / 4) ∧
    0 < maxSymmQuadModCorr (8 * k + 2) (Real.pi / 4) := by
  set n := 8 * k + 2
  let ζ : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  have hζ_sq : ζ ^ 2 = Complex.I := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hmul : ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hid1 : Complex.I * (1 - Complex.I * ζ) ^ n = (1 + ζ) ^ n := by
    have hsq : (1 - Complex.I * ζ) ^ 2 = -Complex.I * (1 + ζ) ^ 2 := by
      have hl : (1 - Complex.I * ζ) ^ 2 = 1 - 2 * Complex.I * ζ - Complex.I := by
        calc
          (1 - Complex.I * ζ) ^ 2
              = 1 - 2 * Complex.I * ζ + (Complex.I * Complex.I) * ζ ^ 2 := by ring
          _ = 1 - 2 * Complex.I * ζ - Complex.I := by rw [hI2, hζ_sq]; ring
      have hr : -Complex.I * (1 + ζ) ^ 2 = 1 - 2 * Complex.I * ζ - Complex.I := by
        calc
          -Complex.I * (1 + ζ) ^ 2
              = -Complex.I - 2 * Complex.I * ζ - Complex.I * ζ ^ 2 := by ring
          _ = -Complex.I - 2 * Complex.I * ζ - Complex.I * Complex.I := by rw [hζ_sq]
          _ = 1 - 2 * Complex.I * ζ - Complex.I := by rw [hI2]; ring
      exact hl.trans hr.symm
    have h8 : (1 - Complex.I * ζ) ^ 8 = (1 + ζ) ^ 8 := by
      calc
        (1 - Complex.I * ζ) ^ 8 = (((1 - Complex.I * ζ) ^ 2) ^ 2) ^ 2 := by ring
        _ = ((-Complex.I * (1 + ζ) ^ 2) ^ 2) ^ 2 := by rw [hsq]
        _ = ((Complex.I * Complex.I) ^ 2) * (1 + ζ) ^ 8 := by ring
        _ = (1 + ζ) ^ 8 := by rw [hI2]; ring
    calc
      Complex.I * (1 - Complex.I * ζ) ^ (8 * k + 2)
          = (Complex.I * (1 - Complex.I * ζ) ^ 2) * ((1 - Complex.I * ζ) ^ 8) ^ k := by
            rw [pow_add, pow_mul]; ring
      _ = (Complex.I * (-Complex.I * (1 + ζ) ^ 2)) * ((1 + ζ) ^ 8) ^ k := by rw [hsq, h8]
      _ = -(Complex.I * Complex.I) * (((1 + ζ) ^ 8) ^ k * (1 + ζ) ^ 2) := by ring
      _ = (1 + ζ) ^ (8 * k + 2) := by rw [hI2, ← pow_mul, ← pow_add]; ring
  have hid2 : Complex.I * (1 + Complex.I * ζ) ^ n = (1 - ζ) ^ n := by
    have hsq : (1 + Complex.I * ζ) ^ 2 = -Complex.I * (1 - ζ) ^ 2 := by
      have hl : (1 + Complex.I * ζ) ^ 2 = 1 + 2 * Complex.I * ζ - Complex.I := by
        calc
          (1 + Complex.I * ζ) ^ 2
              = 1 + 2 * Complex.I * ζ + (Complex.I * Complex.I) * ζ ^ 2 := by ring
          _ = 1 + 2 * Complex.I * ζ - Complex.I := by rw [hI2, hζ_sq]; ring
      have hr : -Complex.I * (1 - ζ) ^ 2 = 1 + 2 * Complex.I * ζ - Complex.I := by
        calc
          -Complex.I * (1 - ζ) ^ 2
              = -Complex.I + 2 * Complex.I * ζ - Complex.I * ζ ^ 2 := by ring
          _ = -Complex.I + 2 * Complex.I * ζ - Complex.I * Complex.I := by rw [hζ_sq]
          _ = 1 + 2 * Complex.I * ζ - Complex.I := by rw [hI2]; ring
      exact hl.trans hr.symm
    have h8 : (1 + Complex.I * ζ) ^ 8 = (1 - ζ) ^ 8 := by
      calc
        (1 + Complex.I * ζ) ^ 8 = (((1 + Complex.I * ζ) ^ 2) ^ 2) ^ 2 := by ring
        _ = ((-Complex.I * (1 - ζ) ^ 2) ^ 2) ^ 2 := by rw [hsq]
        _ = ((Complex.I * Complex.I) ^ 2) * (1 - ζ) ^ 8 := by ring
        _ = (1 - ζ) ^ 8 := by rw [hI2]; ring
    calc
      Complex.I * (1 + Complex.I * ζ) ^ (8 * k + 2)
          = (Complex.I * (1 + Complex.I * ζ) ^ 2) * ((1 + Complex.I * ζ) ^ 8) ^ k := by
            rw [pow_add, pow_mul]; ring
      _ = (Complex.I * (-Complex.I * (1 - ζ) ^ 2)) * ((1 - ζ) ^ 8) ^ k := by rw [hsq, h8]
      _ = -(Complex.I * Complex.I) * (((1 - ζ) ^ 8) ^ k * (1 - ζ) ^ 2) := by ring
      _ = (1 - ζ) ^ (8 * k + 2) := by rw [hI2, ← pow_mul, ← pow_add]; ring
  -- Evaluate `modExp n (π/4) (e3 n)` via the 4-point DFT of `(-1)^(w.choose 3)`.
  have hexp_pow : ∀ u : ℂ,
      (𝔼 x : Cslib.BitString n, u ^ weight x) = ((1 + u) / 2) ^ n := fun u ↦ by
    rw [Fintype.expect_eq_sum_div_card, sum_pow_weight, Fintype.card_fin, card_bitString,
      Nat.cast_pow, Nat.cast_ofNat, div_pow]
  have hmodExp_eq : modExp n (Real.pi / 4) (e3 n) = modExp n (Real.pi / 4) 0 := by
    rw [modExp_zero, modExp_eq_expect]
    have hpt : ∀ x : Cslib.BitString n,
        ((-1 : ℂ) ^ (e3 n x).val) * modPhase (Real.pi / 4) x =
          (1 / 2 : ℂ) * ζ ^ weight x -
            (Complex.I / 2) * (Complex.I * ζ) ^ weight x +
            (1 / 2 : ℂ) * (-ζ) ^ weight x +
            (Complex.I / 2) * (-Complex.I * ζ) ^ weight x := fun x ↦ by
      rw [e3_eq_choose, zmod2_neg_one_pow_natCast, neg_one_pow_choose_three_dft,
        modPhase_eq_pow]
      change _ * ζ ^ weight x = _
      have hnζ : (-ζ) ^ weight x = (-1 : ℂ) ^ weight x * ζ ^ weight x := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [mul_pow, hnζ, mul_pow]
      ring
    simp_rw [hpt]
    rw [expect_add_distrib, expect_add_distrib, expect_sub_distrib,
      ← mul_expect, ← mul_expect, ← mul_expect, ← mul_expect,
      hexp_pow, hexp_pow, hexp_pow, hexp_pow]
    change (1 / 2 : ℂ) * ((1 + ζ) / 2) ^ n -
        (Complex.I / 2) * ((1 + Complex.I * ζ) / 2) ^ n +
        (1 / 2 : ℂ) * ((1 + -ζ) / 2) ^ n +
        (Complex.I / 2) * ((1 + -Complex.I * ζ) / 2) ^ n = ((1 + ζ) / 2) ^ n
    have hsub1 : (1 + -ζ : ℂ) = 1 - ζ := by ring
    have hsub2 : (1 + -Complex.I * ζ : ℂ) = 1 - Complex.I * ζ := by ring
    have hid1_div : Complex.I * ((1 - Complex.I * ζ) / 2) ^ n = ((1 + ζ) / 2) ^ n := by
      rw [div_pow, div_pow, mul_div_assoc', hid1]
    have hid2_div : Complex.I * ((1 + Complex.I * ζ) / 2) ^ n = ((1 - ζ) / 2) ^ n := by
      rw [div_pow, div_pow, mul_div_assoc', hid2]
    rw [hsub1, hsub2]
    calc
      (1 / 2 : ℂ) * ((1 + ζ) / 2) ^ n -
          (Complex.I / 2) * ((1 + Complex.I * ζ) / 2) ^ n +
          (1 / 2 : ℂ) * ((1 - ζ) / 2) ^ n +
          (Complex.I / 2) * ((1 - Complex.I * ζ) / 2) ^ n
          = (1 / 2 : ℂ) * ((1 + ζ) / 2) ^ n -
              (1 / 2 : ℂ) * (Complex.I * ((1 + Complex.I * ζ) / 2) ^ n) +
              (1 / 2 : ℂ) * ((1 - ζ) / 2) ^ n +
              (1 / 2 : ℂ) * (Complex.I * ((1 - Complex.I * ζ) / 2) ^ n) := by ring
      _ = ((1 + ζ) / 2) ^ n := by rw [hid1_div, hid2_div]; ring
  -- At `φ = π / 4`, every quadratic `p` has `modCorr n (π/4) p ≤ modCorr n (π/4) 0`.
  have hquad_le : ∀ p : BoolPoly n, IsQuadraticPoly n p →
      modCorr n (Real.pi / 4) p ≤ modCorr n (Real.pi / 4) 0 := by
    intro p hp
    by_cases hc : ∃ c : ZMod 2, p = constPoly n c
    · obtain ⟨c, rfl⟩ := hc
      have h0c : constPoly n c = 0 + constPoly n c := by ext; simp
      rw [h0c, modCorr_add_constPoly]
    · push Not at hc
      have hlo := (modCorr_quadratic_le_of_low_angle
        (by positivity : (0 : ℝ) ≤ Real.pi / 4) le_rfl).2 p hp hc
      have hnn : 0 ≤ modCorr n (Real.pi / 4) 0 := modCorrelation_nonneg _ _
      linarith
  have he1_quad : IsQuadraticPoly n (e1 n) :=
    lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1)
  have he2_quad : IsQuadraticPoly n (e2 n) := isDegreeLE_esymmPoly n 2
  have he21_quad : IsQuadraticPoly n (e2 n + e1 n) := Submodule.add_mem _ he2_quad he1_quad
  have hmax_eq : maxSymmQuadModCorr n (Real.pi / 4) = modCorr n (Real.pi / 4) 0 := by
    unfold maxSymmQuadModCorr
    rw [max_eq_left (hquad_le _ he1_quad),
      max_eq_left ((max_le (hquad_le _ he2_quad) (hquad_le _ he21_quad)))]
  have h0_pos : 0 < modCorr n (Real.pi / 4) 0 := by
    rw [modCorr_zero, Real.cos_pi_div_four]
    exact Real.sqrt_pos.mpr (pow_pos (by positivity) n)
  have hcorr_eq : modCorr n (Real.pi / 4) (e3 n) = modCorr n (Real.pi / 4) 0 := by
    rw [← norm_modExp_eq_modCorr, ← norm_modExp_eq_modCorr, hmodExp_eq]
  exact ⟨hmodExp_eq, hcorr_eq.trans hmax_eq.symm, hmax_eq ▸ h0_pos⟩

/-- **Formalization-note disproof of unguarded Theorem 40 at `φ = π / 4`
(`corr_may17.tex:2084-2088`)**: no constant `c > 0` satisfies
`C_{π/4}(e^3 + q) ≤ (1 - c) * max_{s} C_{π/4}(s)` for all sufficiently large `n`. -/
theorem not_symm_deg3_part_loses_at_pi_div_four :
    ¬ ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ q : BoolPoly n, IsQuadraticPoly n q →
      modCorr n (Real.pi / 4) (e3 n + q) ≤ (1 - c) * maxSymmQuadModCorr n (Real.pi / 4) := by
  rintro ⟨c, hc_pos, N, hN⟩
  have hn_ge : 8 * N + 2 ≥ N := by omega
  have h0_quad : IsQuadraticPoly (8 * N + 2) 0 := Submodule.zero_mem _
  have hspec := hN (8 * N + 2) hn_ge 0 h0_quad
  rw [add_zero] at hspec
  obtain ⟨_, heq, hpos⟩ := e3_modCorr_pi_div_four_eq_max_quad N
  rw [heq] at hspec
  nlinarith

/-! ### Proof of Theorem 40 (`\label{thm:symm_deg3_part_loses}`, `corr_may17.tex:2083-2089`) -/

private lemma norm_contrib_le_one {n : ℕ} (φ : ℝ) (p : BoolPoly n) (y : Cslib.BitString n) :
    ‖contrib n φ p y‖ ≤ 1 := by
  rw [contrib_eq_expect, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  rw [div_le_one (by positivity)]
  calc
    ‖∑ x : Cslib.BitString n, polySignC (polyDeriv p y) x *
        Complex.exp ((φ : ℂ) * Complex.I * ((weight x : ℂ) - (weight (x + y) : ℂ)))‖
        ≤ ∑ x : Cslib.BitString n, ‖polySignC (polyDeriv p y) x *
            Complex.exp ((φ : ℂ) * Complex.I * ((weight x : ℂ) - (weight (x + y) : ℂ)))‖ :=
          norm_sum_le _ _
    _ = ∑ _x : Cslib.BitString n, (1 : ℝ) := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [norm_mul, norm_polySignC, one_mul]
          have harg : (φ : ℂ) * Complex.I * ((weight x : ℂ) - (weight (x + y) : ℂ)) =
              ((φ * ((weight x : ℝ) - (weight (x + y) : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
    _ = (Fintype.card (Cslib.BitString n) : ℝ) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]

private lemma two_rpow_neg_sub_one_div_two {n w : ℕ} (hw : w ≤ n) :
    (2 : ℝ) ^ (-(((n - w : ℕ) : ℝ) - 1) / 2) =
      Real.sqrt 2 * ((1 / Real.sqrt 2) ^ n * (Real.sqrt 2) ^ w) := by
  set k := n - w
  have hexp : -((k : ℝ) - 1) / 2 = (1 / 2 : ℝ) + (-1 / 2 : ℝ) * (k : ℝ) := by ring
  rw [hexp, Real.rpow_add two_pos, ← Real.sqrt_eq_rpow,
    Real.rpow_mul two_pos.le, Real.rpow_natCast]
  have hneg : (2 : ℝ) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    have : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
    rw [this, Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hneg]
  have hk_add : k + w = n := Nat.sub_add_cancel hw
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hpow_split : (1 / Real.sqrt 2) ^ k =
      (1 / Real.sqrt 2) ^ n * (Real.sqrt 2) ^ w := by
    rw [← hk_add, pow_add, mul_assoc, ← mul_pow, one_div_mul_cancel hs2_ne, one_pow, mul_one]
  rw [hpow_split]

private lemma expect_norm_contrib_e3_add_quadratic_le {n : ℕ} (φ : ℝ) {q : BoolPoly n}
    (hq : IsQuadraticPoly n q) :
    (𝔼 y : Cslib.BitString n, ‖contrib n φ (e3 n + q) y‖) ≤
      (1 / 4 : ℝ) * ((1 + |Real.sin φ|) / 2) ^ n +
        (1 / 4 : ℝ) * ((1 - |Real.sin φ|) / 2) ^ n +
        (1 / 4 : ℝ) * ((1 + |Real.cos φ|) / 2) ^ n +
        (1 / 4 : ℝ) * ((1 - |Real.cos φ|) / 2) ^ n +
        (1 / 2 : ℝ) ^ n +
        Real.sqrt 2 * ((1 + 1 / Real.sqrt 2) / 2) ^ n := by
  set σ := |Real.sin φ|
  set γ := |Real.cos φ|
  let allOnes : Cslib.BitString n := fun _ ↦ true
  rw [expect_eq_sum_div_card, card_univ, card_bitString, Nat.cast_pow, Nat.cast_ofNat]
  -- Split `univ` into `evenWeightStrings n` and `oddWeightStrings n`.
  have hpart : (∑ y : Cslib.BitString n, ‖contrib n φ (e3 n + q) y‖) =
      (∑ y ∈ evenWeightStrings n, ‖contrib n φ (e3 n + q) y‖) +
        (∑ y ∈ oddWeightStrings n, ‖contrib n φ (e3 n + q) y‖) := by
    rw [evenWeightStrings_eq_filter, oddWeightStrings_eq_filter,
      ← sum_filter_add_sum_filter_not univ (fun y : Cslib.BitString n ↦ Even (weight y))]
    congr 1
    exact sum_congr (filter_congr fun y _ ↦ Nat.not_even_iff_odd) fun _ _ ↦ rfl
  -- Step 1: Bound the even-weight sum.
  have hev_pt : ∀ y ∈ evenWeightStrings n,
      ‖contrib n φ (e3 n + q) y‖ ≤
        (σ ^ weight y + γ ^ weight y) / 2 + (if y = allOnes then (1 : ℝ) else 0) := by
    intro y hy
    have hev : Even (weight y) := mem_evenWeightStrings.mp hy
    by_cases hlt : weight y < n
    · have hb := (norm_contrib_e3_add_quadratic_le φ hq y).1 hev hlt
      have hite_nn : 0 ≤ (if y = allOnes then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    · have hwy : weight y = n := le_antisymm (weight_le_length y) (not_lt.mp hlt)
      have hy_eq : y = allOnes := by
        funext i
        by_contra hnot
        have hsub : (univ.filter fun j : Fin n ↦ y j = true) ⊆ univ.erase i := fun j hj ↦
          mem_erase.mpr ⟨fun hji ↦ hnot (hji ▸ (mem_filter.mp hj).2), mem_univ j⟩
        have hlt' : weight y < n :=
          (card_le_card hsub).trans_lt ((card_erase_lt_of_mem (mem_univ i)).trans_eq (by simp))
        omega
      rw [ite_eq_left hy_eq]
      have h1 := norm_contrib_le_one φ (e3 n + q) y
      have hnn : 0 ≤ (σ ^ weight y + γ ^ weight y) / 2 := by positivity
      linarith
  have hev_sum : (∑ y ∈ evenWeightStrings n, ‖contrib n φ (e3 n + q) y‖) ≤
      ((1 + σ) ^ n + (1 - σ) ^ n) / 4 + ((1 + γ) ^ n + (1 - γ) ^ n) / 4 + 1 := by
    calc
      (∑ y ∈ evenWeightStrings n, ‖contrib n φ (e3 n + q) y‖)
          ≤ ∑ y ∈ evenWeightStrings n,
              ((σ ^ weight y + γ ^ weight y) / 2 + (if y = allOnes then (1 : ℝ) else 0)) :=
            sum_le_sum hev_pt
      _ = (∑ y ∈ evenWeightStrings n, σ ^ weight y) / 2 +
            (∑ y ∈ evenWeightStrings n, γ ^ weight y) / 2 +
            ∑ y ∈ evenWeightStrings n, (if y = allOnes then (1 : ℝ) else 0) := by
          simp_rw [add_div]
          rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div]
      _ ≤ ((1 + σ) ^ n + (1 - σ) ^ n) / 4 + ((1 + γ) ^ n + (1 - γ) ^ n) / 4 + 1 := by
          rw [sum_evenWeightStrings_pow, sum_evenWeightStrings_pow]
          have hite_le : (∑ y ∈ evenWeightStrings n, (if y = allOnes then (1 : ℝ) else 0)) ≤ 1 := by
            calc
              (∑ y ∈ evenWeightStrings n, (if y = allOnes then (1 : ℝ) else 0))
                  ≤ ∑ y : Cslib.BitString n, (if y = allOnes then (1 : ℝ) else 0) :=
                    sum_le_univ_sum_of_nonneg fun y ↦ by split_ifs <;> norm_num
              _ = 1 := by simp
          linarith
  -- Step 2: Bound the odd-weight sum.
  have hodd_sum : (∑ y ∈ oddWeightStrings n, ‖contrib n φ (e3 n + q) y‖) ≤
      Real.sqrt 2 * (1 + 1 / Real.sqrt 2) ^ n := by
    calc
      (∑ y ∈ oddWeightStrings n, ‖contrib n φ (e3 n + q) y‖)
          ≤ ∑ y ∈ oddWeightStrings n,
              Real.sqrt 2 * ((1 / Real.sqrt 2) ^ n * (Real.sqrt 2) ^ weight y) := by
            refine sum_le_sum fun y hy ↦ ?_
            have hodd : Odd (weight y) := mem_oddWeightStrings.mp hy
            rw [← two_rpow_neg_sub_one_div_two (weight_le_length y)]
            exact (norm_contrib_e3_add_quadratic_le φ hq y).2 hodd
      _ ≤ ∑ y : Cslib.BitString n,
            Real.sqrt 2 * ((1 / Real.sqrt 2) ^ n * (Real.sqrt 2) ^ weight y) :=
          sum_le_univ_sum_of_nonneg fun y ↦ by positivity
      _ = Real.sqrt 2 * (1 / Real.sqrt 2) ^ n * (1 + Real.sqrt 2) ^ n := by
          simp_rw [← mul_assoc]
          rw [← mul_sum, sum_pow_weight, Fintype.card_fin]
      _ = Real.sqrt 2 * (1 + 1 / Real.sqrt 2) ^ n := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hs2_ne]
          ring
  -- Step 3: Divide by `2 ^ n`.
  rw [hpart, add_div]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hev_div : (∑ y ∈ evenWeightStrings n, ‖contrib n φ (e3 n + q) y‖) / (2 : ℝ) ^ n ≤
      (1 / 4 : ℝ) * ((1 + σ) / 2) ^ n + (1 / 4 : ℝ) * ((1 - σ) / 2) ^ n +
        (1 / 4 : ℝ) * ((1 + γ) / 2) ^ n + (1 / 4 : ℝ) * ((1 - γ) / 2) ^ n + (1 / 2 : ℝ) ^ n := by
    rw [div_le_iff₀ h2n_pos]
    calc
      (∑ y ∈ evenWeightStrings n, ‖contrib n φ (e3 n + q) y‖)
          ≤ ((1 + σ) ^ n + (1 - σ) ^ n) / 4 + ((1 + γ) ^ n + (1 - γ) ^ n) / 4 + 1 := hev_sum
      _ = ((1 / 4 : ℝ) * ((1 + σ) / 2) ^ n + (1 / 4 : ℝ) * ((1 - σ) / 2) ^ n +
            (1 / 4 : ℝ) * ((1 + γ) / 2) ^ n + (1 / 4 : ℝ) * ((1 - γ) / 2) ^ n +
            (1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
          simp only [div_pow, one_pow]
          field_simp [h2n_pos.ne']
          ring
  have hodd_div : (∑ y ∈ oddWeightStrings n, ‖contrib n φ (e3 n + q) y‖) / (2 : ℝ) ^ n ≤
      Real.sqrt 2 * ((1 + 1 / Real.sqrt 2) / 2) ^ n := by
    rw [div_le_iff₀ h2n_pos]
    calc
      (∑ y ∈ oddWeightStrings n, ‖contrib n φ (e3 n + q) y‖)
          ≤ Real.sqrt 2 * (1 + 1 / Real.sqrt 2) ^ n := hodd_sum
      _ = Real.sqrt 2 * ((1 + 1 / Real.sqrt 2) / 2) ^ n * (2 : ℝ) ^ n := by
          rw [div_pow]
          field_simp [h2n_pos.ne']
  linarith

private lemma maxSymmQuadModCorr_sq_ge_cos (n : ℕ) (φ : ℝ) :
    ((1 + |Real.cos φ|) / 2) ^ n ≤ maxSymmQuadModCorr n φ ^ 2 := by
  have h0_le : modCorr n φ 0 ≤ maxSymmQuadModCorr n φ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have he1_le : modCorr n φ (e1 n) ≤ maxSymmQuadModCorr n φ :=
    (le_max_right _ _).trans (le_max_left _ _)
  rcases le_or_gt 0 (Real.cos φ) with hcos | hcos
  · rw [abs_of_nonneg hcos, ← modCorr_zero_sq]
    exact pow_le_pow_left₀ (modCorrelation_nonneg _ _) h0_le 2
  · rw [abs_of_neg hcos, ← sub_eq_add_neg, ← modCorr_e1_sq]
    exact pow_le_pow_left₀ (modCorrelation_nonneg _ _) he1_le 2

private lemma maxSymmQuadModCorr_sq_ge_sin (n : ℕ) (φ : ℝ) :
    ((1 + |Real.sin φ|) / 2) ^ n / 2 ≤ maxSymmQuadModCorr n φ ^ 2 := by
  have he2_le : modCorr n φ (e2 n) ^ 2 ≤ maxSymmQuadModCorr n φ ^ 2 :=
    pow_le_pow_left₀ (modCorrelation_nonneg _ _)
      ((le_max_left _ _).trans (le_max_right _ _)) 2
  have he21_le : modCorr n φ (e2 n + e1 n) ^ 2 ≤ maxSymmQuadModCorr n φ ^ 2 :=
    pow_le_pow_left₀ (modCorrelation_nonneg _ _)
      ((le_max_right _ _).trans (le_max_right _ _)) 2
  have hv_le : vPhi n φ ≤ maxSymmQuadModCorr n φ ^ 2 := by
    rcases Nat.even_or_odd n with hn_ev | hn_odd
    · have h := (modCorr_e2_of_even hn_ev φ).1
      have hsq : modCorr n φ (e2 n) ^ 2 = vPhi n φ := by
        rw [h, Real.sq_sqrt (vPhi_pos n φ).le]
      linarith
    · have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by rcases hn_odd with ⟨k, hk⟩; omega
      rcases hmod4 with hm1 | hm3
      · have h1 := (modCorr_e2_of_mod_four_eq_one hm1 φ).1
        have h2 := (modCorr_e2_of_mod_four_eq_one hm1 φ).2
        rcases le_or_gt 0 ((Real.cos φ / 2) ^ n) with hc | hc
        · have hsq : modCorr n φ (e2 n) ^ 2 = vPhi n φ + (Real.cos φ / 2) ^ n := by
            rw [h1, Real.sq_sqrt (by linarith [vPhi_pos n φ])]
          linarith
        · have hsq : modCorr n φ (e2 n + e1 n) ^ 2 = vPhi n φ - (Real.cos φ / 2) ^ n := by
            rw [h2, Real.sq_sqrt (by linarith [vPhi_pos n φ])]
          linarith
      · have h1 := (modCorr_e2_of_mod_four_eq_three hm3 φ).1
        have h2 := (modCorr_e2_of_mod_four_eq_three hm3 φ).2
        rcases le_or_gt 0 ((Real.cos φ / 2) ^ n) with hc | hc
        · have hsq : modCorr n φ (e2 n + e1 n) ^ 2 = vPhi n φ + (Real.cos φ / 2) ^ n := by
            rw [h2, Real.sq_sqrt (by linarith [vPhi_pos n φ])]
          linarith
        · have hsq : modCorr n φ (e2 n) ^ 2 = vPhi n φ - (Real.cos φ / 2) ^ n := by
            rw [h1, Real.sq_sqrt (by linarith [vPhi_pos n φ])]
          linarith
  refine le_trans ?_ hv_le
  rw [vPhi_eq_div]
  have h1_nn : 0 ≤ (1 + Real.sin φ) ^ n := pow_nonneg (by linarith [Real.neg_one_le_sin φ]) n
  have h2_nn : 0 ≤ (1 - Real.sin φ) ^ n := pow_nonneg (by linarith [Real.sin_le_one φ]) n
  have hpow2 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by ring
  rw [div_pow, div_div, hpow2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rcases le_or_gt 0 (Real.sin φ) with hsin | hsin
  · rw [abs_of_nonneg hsin]; linarith
  · rw [abs_of_neg hsin, ← sub_eq_add_neg]; linarith

private lemma exists_const_mul_pow_le {c b B ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hB : b < B)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, c * b ^ n ≤ ε * B ^ n := by
  have hB_pos : 0 < B := hb.trans_lt hB
  let r : ℝ := b / B
  have hr_nn : 0 ≤ r := div_nonneg hb hB_pos.le
  have hr_lt : r < 1 := (div_lt_one hB_pos).mpr hB
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hc) hr_lt
  refine ⟨N, fun n hn ↦ ?_⟩
  have hr_n : r ^ n ≤ ε / c := (pow_le_pow_of_le_one hr_nn hr_lt.le hn).trans hN.le
  have hBn_pos : 0 < B ^ n := pow_pos hB_pos n
  rw [div_pow, div_le_div_iff₀ hBn_pos hc] at hr_n
  nlinarith

/-- **Theorem 40** (`corr_may17.tex:2083-2089, 2127-2154`):
for every angle `φ : ℝ` with `|sin φ| ≠ |cos φ|` and all sufficiently large `n`, every structured
cubic polynomial `e^3 + q` (`q` quadratic) satisfies
`C_φ(e^3 + q) ≤ (3 / 4) * max_{s ∈ {0, e^1, e^2, e^2 + e^1}} C_φ(s)`. -/
theorem symm_deg3_part_loses {φ : ℝ} (hφ : |Real.sin φ| ≠ |Real.cos φ|) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q : BoolPoly n, IsQuadraticPoly n q →
      modCorr n φ (e3 n + q) ≤ (3 / 4 : ℝ) * maxSymmQuadModCorr n φ := by
  set σ := |Real.sin φ|
  set γ := |Real.cos φ|
  have hσ_nn : 0 ≤ σ := abs_nonneg _
  have hγ_nn : 0 ≤ γ := abs_nonneg _
  have hσ_le1 : σ ≤ 1 := Real.abs_sin_le_one φ
  have hγ_le1 : γ ≤ 1 := Real.abs_cos_le_one φ
  have hsq_sum : σ ^ 2 + γ ^ 2 = 1 := by
    dsimp only [σ, γ]
    rw [sq_abs, sq_abs]
    exact Real.sin_sq_add_cos_sq φ
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_s2_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, hs2_sq]
  rcases lt_or_gt_of_ne hφ with hlt | hgt
  · -- Case `σ < γ`: then `γ > 1 / √2` and `maxSymmQuadModCorr n φ ^ 2 ≥ ((1 + γ) / 2) ^ n`.
    have hγ_gt : 1 / Real.sqrt 2 < γ := by
      by_contra hle
      push Not at hle
      have hγ_sq : γ ^ 2 ≤ 1 / 2 := by
        calc
          γ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 :=
            pow_le_pow_left₀ hγ_nn hle 2
          _ = 1 / 2 := hinv_s2_sq
      have hσ_sq : σ ^ 2 < γ ^ 2 := by nlinarith
      linarith
    set B := (1 + γ) / 2
    obtain ⟨N₁, hN₁⟩ := exists_const_mul_pow_le (c := 1 / 4) (b := (1 + σ) / 2) (B := B)
      (ε := 1 / 160) (by norm_num) (by positivity) (by dsimp only [B]; linarith) (by norm_num)
    obtain ⟨N₂, hN₂⟩ := exists_const_mul_pow_le (c := 1 / 4) (b := (1 - σ) / 2) (B := B)
      (ε := 1 / 160) (by norm_num) (by linarith) (by dsimp only [B]; linarith) (by norm_num)
    obtain ⟨N₃, hN₃⟩ := exists_const_mul_pow_le (c := 1 / 4) (b := (1 - γ) / 2) (B := B)
      (ε := 1 / 160) (by norm_num) (by linarith) (by dsimp only [B]; linarith [hs2_pos])
      (by norm_num)
    obtain ⟨N₄, hN₄⟩ := exists_const_mul_pow_le (c := 1) (b := 1 / 2) (B := B)
      (ε := 1 / 160) (by norm_num) (by norm_num) (by dsimp only [B]; linarith [hs2_pos])
      (by norm_num)
    obtain ⟨N₅, hN₅⟩ := exists_const_mul_pow_le (c := Real.sqrt 2)
      (b := (1 + 1 / Real.sqrt 2) / 2) (B := B) (ε := 1 / 160) hs2_pos (by positivity)
      (by dsimp only [B]; linarith) (by norm_num)
    refine ⟨max N₁ (max N₂ (max N₃ (max N₄ N₅))), fun n hn q hq ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn2345 : max N₂ (max N₃ (max N₄ N₅)) ≤ n := (le_max_right _ _).trans hn
    have hn2 : N₂ ≤ n := (le_max_left _ _).trans hn2345
    have hn345 : max N₃ (max N₄ N₅) ≤ n := (le_max_right _ _).trans hn2345
    have hn3 : N₃ ≤ n := (le_max_left _ _).trans hn345
    have hn45 : max N₄ N₅ ≤ n := (le_max_right _ _).trans hn345
    have hn4 : N₄ ≤ n := (le_max_left _ _).trans hn45
    have hn5 : N₅ ≤ n := (le_max_right _ _).trans hn45
    have hsq_le : modCorr n φ (e3 n + q) ^ 2 ≤ ((3 / 4 : ℝ) * maxSymmQuadModCorr n φ) ^ 2 := by
      have hub := (modCorr_sq_le_expect_norm_contrib n φ (e3 n + q)).trans
        (expect_norm_contrib_e3_add_quadratic_le φ hq)
      have hb1 := hN₁ n hn1
      have hb2 := hN₂ n hn2
      have hb3 := hN₃ n hn3
      have hb4 := hN₄ n hn4
      have hb5 := hN₅ n hn5
      have hlb : B ^ n ≤ maxSymmQuadModCorr n φ ^ 2 := maxSymmQuadModCorr_sq_ge_cos n φ
      have hBn_nn : 0 ≤ B ^ n := pow_nonneg (by dsimp only [B]; positivity) n
      calc
        modCorr n φ (e3 n + q) ^ 2 ≤ (9 / 32 : ℝ) * B ^ n := by linarith
        _ ≤ (9 / 16 : ℝ) * maxSymmQuadModCorr n φ ^ 2 := by linarith
        _ = ((3 / 4 : ℝ) * maxSymmQuadModCorr n φ) ^ 2 := by ring
    rw [← Real.sqrt_sq (show 0 ≤ modCorr n φ (e3 n + q) from modCorrelation_nonneg _ _),
      ← Real.sqrt_sq (mul_nonneg (by norm_num) (maxSymmQuadModCorr_nonneg n φ))]
    exact Real.sqrt_le_sqrt hsq_le
  · -- Case `γ < σ`: then `σ > 1 / √2` and `maxSymmQuadModCorr n φ ^ 2 ≥ ((1 + σ) / 2) ^ n / 2`.
    have hσ_gt : 1 / Real.sqrt 2 < σ := by
      by_contra hle
      push Not at hle
      have hσ_sq : σ ^ 2 ≤ 1 / 2 := by
        calc
          σ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 :=
            pow_le_pow_left₀ hσ_nn hle 2
          _ = 1 / 2 := hinv_s2_sq
      have hγ_sq : γ ^ 2 < σ ^ 2 := by nlinarith
      linarith
    set B := (1 + σ) / 2
    obtain ⟨N₁, hN₁⟩ := exists_const_mul_pow_le (c := 1 / 4) (b := (1 - σ) / 2) (B := B)
      (ε := 1 / 160) (by norm_num) (by linarith) (by dsimp only [B]; linarith [hs2_pos])
      (by norm_num)
    obtain ⟨N₂, hN₂⟩ := exists_const_mul_pow_le (c := 1 / 4) (b := (1 + γ) / 2) (B := B)
      (ε := 1 / 160) (by norm_num) (by positivity) (by dsimp only [B]; linarith) (by norm_num)
    obtain ⟨N₃, hN₃⟩ := exists_const_mul_pow_le (c := 1 / 4) (b := (1 - γ) / 2) (B := B)
      (ε := 1 / 160) (by norm_num) (by linarith) (by dsimp only [B]; linarith [hs2_pos])
      (by norm_num)
    obtain ⟨N₄, hN₄⟩ := exists_const_mul_pow_le (c := 1) (b := 1 / 2) (B := B)
      (ε := 1 / 160) (by norm_num) (by norm_num) (by dsimp only [B]; linarith [hs2_pos])
      (by norm_num)
    obtain ⟨N₅, hN₅⟩ := exists_const_mul_pow_le (c := Real.sqrt 2)
      (b := (1 + 1 / Real.sqrt 2) / 2) (B := B) (ε := 1 / 160) hs2_pos (by positivity)
      (by dsimp only [B]; linarith) (by norm_num)
    refine ⟨max N₁ (max N₂ (max N₃ (max N₄ N₅))), fun n hn q hq ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn2345 : max N₂ (max N₃ (max N₄ N₅)) ≤ n := (le_max_right _ _).trans hn
    have hn2 : N₂ ≤ n := (le_max_left _ _).trans hn2345
    have hn345 : max N₃ (max N₄ N₅) ≤ n := (le_max_right _ _).trans hn2345
    have hn3 : N₃ ≤ n := (le_max_left _ _).trans hn345
    have hn45 : max N₄ N₅ ≤ n := (le_max_right _ _).trans hn345
    have hn4 : N₄ ≤ n := (le_max_left _ _).trans hn45
    have hn5 : N₅ ≤ n := (le_max_right _ _).trans hn45
    have hsq_le : modCorr n φ (e3 n + q) ^ 2 ≤ ((3 / 4 : ℝ) * maxSymmQuadModCorr n φ) ^ 2 := by
      have hub := (modCorr_sq_le_expect_norm_contrib n φ (e3 n + q)).trans
        (expect_norm_contrib_e3_add_quadratic_le φ hq)
      have hb1 := hN₁ n hn1
      have hb2 := hN₂ n hn2
      have hb3 := hN₃ n hn3
      have hb4 := hN₄ n hn4
      have hb5 := hN₅ n hn5
      have hlb : B ^ n / 2 ≤ maxSymmQuadModCorr n φ ^ 2 := maxSymmQuadModCorr_sq_ge_sin n φ
      calc
        modCorr n φ (e3 n + q) ^ 2 ≤ (9 / 32 : ℝ) * B ^ n := by linarith
        _ = (9 / 16 : ℝ) * (B ^ n / 2) := by ring
        _ ≤ (9 / 16 : ℝ) * maxSymmQuadModCorr n φ ^ 2 := by linarith
        _ = ((3 / 4 : ℝ) * maxSymmQuadModCorr n φ) ^ 2 := by ring
    rw [← Real.sqrt_sq (show 0 ≤ modCorr n φ (e3 n + q) from modCorrelation_nonneg _ _),
      ← Real.sqrt_sq (mul_nonneg (by norm_num) (maxSymmQuadModCorr_nonneg n φ))]
    exact Real.sqrt_le_sqrt hsq_le

/-- Every odd-modulus character angle `φ = 2π k / m` (`Odd m`, `k : ℤ`) automatically satisfies
`|sin(2π k / m)| ≠ |cos(2π k / m)|`. -/
theorem abs_sin_ne_abs_cos_of_odd_mod {m : ℕ} (hm : Odd m) (k : ℤ) :
    |Real.sin (2 * Real.pi * k / m)| ≠ |Real.cos (2 * Real.pi * k / m)| := by
  intro heq
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (m : ℝ)
  have hm_pos : 0 < m := by rcases hm with ⟨a, rfl⟩; omega
  have hm_ne_C : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hsq_eq : Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
    rw [← sq_abs, ← sq_abs (Real.cos θ), heq]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hsin_sq : Real.sin θ ^ 2 = 1 / 2 := by linarith
  have hcos_sq : Real.cos θ ^ 2 = 1 / 2 := by linarith
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ4 : ζ ^ 4 = -1 := by
    have hζ_eu : ζ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      dsimp only [ζ]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hζ2 : ζ ^ 2 = ((2 * Real.sin θ * Real.cos θ : ℝ) : ℂ) * Complex.I := by
      rw [hζ_eu]
      calc
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ 2
            = ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 * (Complex.I * Complex.I)) +
                2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * Complex.I := by ring
        _ = ((Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ) : ℂ) +
              ((2 * Real.sin θ * Real.cos θ : ℝ) : ℂ) * Complex.I := by
            rw [hI2]; push_cast; ring
        _ = ((2 * Real.sin θ * Real.cos θ : ℝ) : ℂ) * Complex.I := by
            rw [hsq_eq, sub_self, Complex.ofReal_zero, zero_add]
    calc
      ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = (((2 * Real.sin θ * Real.cos θ : ℝ) : ℂ) * Complex.I) ^ 2 := by rw [hζ2]
      _ = ((4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 : ℝ) : ℂ) * (Complex.I * Complex.I) := by
          push_cast; ring
      _ = -1 := by rw [hsin_sq, hcos_sq, hI2]; norm_num
  have hpow_neg1 : (ζ ^ 4) ^ m = -1 := by
    rw [hζ4]
    exact hm.neg_one_pow
  have hpow_one : (ζ ^ 4) ^ m = 1 := by
    dsimp only [ζ]
    rw [← pow_mul, ← Complex.exp_nat_mul]
    have harg : (4 * m : ℕ) * ((θ : ℂ) * Complex.I) =
        ((4 * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [θ]
      push_cast
      field_simp [hm_ne_C]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hcontra : (-1 : ℂ) = 1 := hpow_neg1.symm.trans hpow_one
  norm_num at hcontra

/-- **Modular-angle corollary of Theorem 40 (`corr_may17.tex:2084-2089`)**: for every odd modulus
`m` and integer frequency `k`, structured cubics `e^3 + q` unconditionally lose by a constant
factor `3 / 4` against symmetric quadratics at angle `2π k / m`. -/
theorem symm_deg3_part_loses_mod_m {m : ℕ} (hm : Odd m) (k : ℤ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q : BoolPoly n, IsQuadraticPoly n q →
      modCorr n (2 * Real.pi * k / m) (e3 n + q) ≤
        (3 / 4 : ℝ) * maxSymmQuadModCorr n (2 * Real.pi * k / m) :=
  symm_deg3_part_loses (abs_sin_ne_abs_cos_of_odd_mod hm k)

/-- Non-degenerate joint-hypothesis witness for Theorem 40: at the `Mod_3` angle `φ = 2π / 3` and
for any `n ≥ 3`, `|sin(2π/3)| ≠ |cos(2π/3)|` and `e2 n` is a non-zero quadratic polynomial. -/
theorem symm_deg3_part_loses_witness {n : ℕ} (hn : 3 ≤ n) :
    |Real.sin (2 * Real.pi / 3)| ≠ |Real.cos (2 * Real.pi / 3)| ∧
      IsQuadraticPoly n (e2 n) ∧ e2 n ≠ 0 := by
  refine ⟨?_, isDegreeLE_esymmPoly n 2, ?_⟩
  · simpa using abs_sin_ne_abs_cos_of_odd_mod (m := 3) ⟨1, by ring⟩ 1
  · intro h0
    let x : Cslib.BitString n := fun i ↦ decide (i.1 < 2)
    have hwx : weight x = 2 := by
      rw [weight]
      have hflt : (univ.filter fun i : Fin n ↦ x i = true) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext ⟨i, hi⟩
        simp only [mem_filter, mem_univ, true_and, x, decide_eq_true_eq, mem_insert,
          mem_singleton, Fin.ext_iff]
        omega
      rw [hflt, card_pair (Fin.ne_of_val_ne zero_ne_one)]
    have hx := congrFun h0 x
    rw [Pi.zero_apply, e2_eq_choose, hwx] at hx
    revert hx; decide

end Papers.arxiv_2311_09370
