module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Rosenberg, "A Note on Reproducing
   Kernels for Sobolev Spaces", arXiv:2307.08696, https://arxiv.org/abs/2307.08696. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.Fourier.MaternKernel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Half-Integer Modified Bessel Functions and Watson Cosine Integrals

Closed-form polynomial-exponential evaluation of Macdonald's modified Bessel function
`Real.besselK (m + 1 / 2) x` for all `m : ℕ` and `x > 0`, together with Watson's cosine
integral representation of `Real.besselK ν z` for `ν > 0`, `a > 0`, and `z > 0`.

## Main declarations

* `Papers.arxiv_2307_08696.halfIntegerBesselPoly`: the reverse Bessel polynomial
  `∑ k ∈ Finset.range (m + 1), ((m + k)! / (k ! * (m - k)!)) * (2 * r)⁻¹ ^ k`.
* `Papers.arxiv_2307_08696.halfIntegerBesselDesingPoly`: the desingularized polynomial
  `∑ k ∈ Finset.range (m + 1), ((m + k)! / (k ! * (m - k)!)) * 2⁻¹ ^ k * r ^ (m - k)`,
  extending `r ^ m * halfIntegerBesselPoly m r` continuously to `r = 0`.
* `Papers.arxiv_2307_08696.besselK_nat_add_half`: Watson's half-integer formula
  `Real.besselK (m + 1 / 2) x = √(π / (2 * x)) * Real.exp (-x) * halfIntegerBesselPoly m x`.
* `Papers.arxiv_2307_08696.besselK_eq_cos_integral`: Watson's cosine integral formula
  expressing `Real.besselK ν z` via `∫ t in Ioi 0, cos (a * t) * a^(-2ν) * (t² + (z/a)²)^(-ν-1/2)`.

## Source correspondence

* `dxi.tex` (`arXiv:2307.08696v1`, Remark 2.2): Watson's cosine
  integral representation and half-integer modified Bessel polynomial-exponential formula.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real
open scoped InnerProductSpace Nat Real

namespace Papers.arxiv_2307_08696

private def besselHalfCoeff (m k : ℕ) : ℝ :=
  ((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))

private lemma besselHalfCoeff_zero (m : ℕ) : besselHalfCoeff m 0 = 1 := by
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  simp [besselHalfCoeff, hm]

private lemma besselHalfCoeff_self (m : ℕ) :
    besselHalfCoeff m m = ((2 * m)! : ℝ) / (m ! : ℝ) := by
  simp [besselHalfCoeff, two_mul]

private lemma besselHalfCoeff_add_two_succ (m k : ℕ) (hk : k < m) :
    besselHalfCoeff (m + 2) (k + 1) - besselHalfCoeff m (k + 1) =
      2 * (2 * (m : ℝ) + 3) * besselHalfCoeff (m + 1) k := by
  dsimp only [besselHalfCoeff]
  have hk1 : m + 1 - k = (m - k) + 1 := by omega
  have hk2 : m + 2 - (k + 1) = (m - k) + 1 := by omega
  have hk3 : m - k = (m - (k + 1)) + 1 := by omega
  have hfac1 : (m + 2 + (k + 1))! = (m + k + 3) * (m + k + 2) * (m + k + 1)! := by
    rw [show m + 2 + (k + 1) = (m + k + 2) + 1 by omega, Nat.factorial_succ,
      show m + k + 2 = (m + k + 1) + 1 by omega, Nat.factorial_succ]
    ring
  have hfac3 : (m - k + 1)! = (m - k + 1) * (m - k)! := Nat.factorial_succ (m - k)
  have hfac4 : (k + 1)! = (k + 1) * k ! := Nat.factorial_succ k
  have hfac5 : (m - k)! = (m - k) * (m - (k + 1))! := by
    conv_lhs => rw [hk3, Nat.factorial_succ, ← hk3]
  rw [hk1, hk2, hfac1, show m + (k + 1) = m + k + 1 by omega,
    show m + 1 + k = m + k + 1 by omega, hfac3, hfac4, hfac5]
  have hm_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk.le
  push_cast
  rw [hm_cast]
  have hne1 : ((k ! : ℝ)) ≠ 0 := by positivity
  have hne2 : (((m - (k + 1))! : ℝ)) ≠ 0 := by positivity
  have hne3 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hne4 : ((m : ℝ) - (k : ℝ) + 1) ≠ 0 := by
    have hlt : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hk
    linarith
  have hne5 : ((m : ℝ) - (k : ℝ)) ≠ 0 := by
    have hlt : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hk
    linarith
  field_simp
  ring

/-- The reverse Bessel polynomial
`∑ k ∈ range (m + 1), ((m + k)! / (k ! * (m - k)!)) * (2 * r)⁻¹ ^ k` appearing in the closed
form of `Real.besselK (m + 1 / 2) r`. -/
def halfIntegerBesselPoly (m : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    (((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))) * (2 * r)⁻¹ ^ k

/-- Definitional formula for `halfIntegerBesselPoly`. -/
theorem halfIntegerBesselPoly_def (m : ℕ) (r : ℝ) :
    halfIntegerBesselPoly m r =
      ∑ k ∈ Finset.range (m + 1),
        (((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))) * (2 * r)⁻¹ ^ k := by
  rfl

@[simp]
theorem halfIntegerBesselPoly_zero (r : ℝ) : halfIntegerBesselPoly 0 r = 1 := by
  simp [halfIntegerBesselPoly_def]

@[simp]
theorem halfIntegerBesselPoly_one (r : ℝ) :
    halfIntegerBesselPoly 1 r = 1 + 1 / r := by
  rw [halfIntegerBesselPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial_two]
  ring

/-- The desingularized half-integer Bessel polynomial
`∑ k ∈ range (m + 1), ((m + k)! / (k ! * (m - k)!)) * 2⁻¹ ^ k * r ^ (m - k)`, which agrees with
`r ^ m * halfIntegerBesselPoly m r` for `r ≠ 0` and extends continuously to `r = 0`. -/
def halfIntegerBesselDesingPoly (m : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    (((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))) * (2 : ℝ)⁻¹ ^ k * r ^ (m - k)

/-- Definitional formula for `halfIntegerBesselDesingPoly`. -/
theorem halfIntegerBesselDesingPoly_def (m : ℕ) (r : ℝ) :
    halfIntegerBesselDesingPoly m r =
      ∑ k ∈ Finset.range (m + 1),
        (((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))) * (2 : ℝ)⁻¹ ^ k * r ^ (m - k) := by
  rfl

@[simp]
theorem halfIntegerBesselDesingPoly_zero_order (r : ℝ) :
    halfIntegerBesselDesingPoly 0 r = 1 := by
  simp [halfIntegerBesselDesingPoly_def]

@[simp]
theorem halfIntegerBesselDesingPoly_one_order (r : ℝ) :
    halfIntegerBesselDesingPoly 1 r = r + 1 := by
  rw [halfIntegerBesselDesingPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial_two]

/-- For `r ≠ 0`, `halfIntegerBesselDesingPoly m r = r ^ m * halfIntegerBesselPoly m r`. -/
theorem halfIntegerBesselDesingPoly_eq_pow_mul (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    halfIntegerBesselDesingPoly m r = r ^ m * halfIntegerBesselPoly m r := by
  rw [halfIntegerBesselDesingPoly_def, halfIntegerBesselPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hrpow : r ^ m * r⁻¹ ^ k = r ^ (m - k) := by
    conv_lhs => rw [show m = (m - k) + k by omega, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hr, one_pow, mul_one]
  have hpow : r ^ m * (2 * r)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ k * r ^ (m - k) := by
    rw [mul_inv, mul_pow, mul_comm ((2 : ℝ)⁻¹ ^ k), ← mul_assoc, hrpow, mul_comm]
  calc (((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))) * (2 : ℝ)⁻¹ ^ k * r ^ (m - k)
      = (((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))) * ((2 : ℝ)⁻¹ ^ k * r ^ (m - k)) := by ring
    _ = (((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))) * (r ^ m * (2 * r)⁻¹ ^ k) := by
        rw [← hpow]
    _ = r ^ m * ((((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))) * (2 * r)⁻¹ ^ k) := by ring

/-- At `r = 0`, only the top index `k = m` survives in `halfIntegerBesselDesingPoly m 0`. -/
@[simp]
theorem halfIntegerBesselDesingPoly_at_zero (m : ℕ) :
    halfIntegerBesselDesingPoly m 0 = ((2 * m)! : ℝ) / ((m ! : ℝ) * 2 ^ m) := by
  rw [halfIntegerBesselDesingPoly_def, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range m,
      (((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))) * (2 : ℝ)⁻¹ ^ k * (0 : ℝ) ^ (m - k) =
      0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : m - k ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)
    simp [zero_pow hne]
  rw [hzero, zero_add, Nat.sub_self, pow_zero, mul_one, two_mul, inv_pow, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]
  ring

private lemma halfIntegerBesselPoly_add_two (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    halfIntegerBesselPoly (m + 2) r - halfIntegerBesselPoly m r =
      (2 * (m : ℝ) + 3) / r * halfIntegerBesselPoly (m + 1) r := by
  have hA : halfIntegerBesselPoly (m + 2) r =
      1 + ∑ k ∈ Finset.range (m + 2),
        besselHalfCoeff (m + 2) (k + 1) * (2 * r)⁻¹ ^ (k + 1) := by
    rw [halfIntegerBesselPoly_def, Finset.sum_range_succ']
    change (∑ k ∈ Finset.range (m + 2),
      besselHalfCoeff (m + 2) (k + 1) * (2 * r)⁻¹ ^ (k + 1)) +
      besselHalfCoeff (m + 2) 0 * (2 * r)⁻¹ ^ 0 = _
    rw [besselHalfCoeff_zero, pow_zero, mul_one, add_comm]
  have hB : halfIntegerBesselPoly m r =
      1 + ∑ k ∈ Finset.range m, besselHalfCoeff m (k + 1) * (2 * r)⁻¹ ^ (k + 1) := by
    rw [halfIntegerBesselPoly_def, Finset.sum_range_succ']
    change (∑ k ∈ Finset.range m, besselHalfCoeff m (k + 1) * (2 * r)⁻¹ ^ (k + 1)) +
      besselHalfCoeff m 0 * (2 * r)⁻¹ ^ 0 = _
    rw [besselHalfCoeff_zero, pow_zero, mul_one, add_comm]
  have hsplit :
      ∑ k ∈ Finset.range (m + 2), besselHalfCoeff (m + 2) (k + 1) * (2 * r)⁻¹ ^ (k + 1) =
      (∑ k ∈ Finset.range m, besselHalfCoeff (m + 2) (k + 1) * (2 * r)⁻¹ ^ (k + 1)) +
        besselHalfCoeff (m + 2) (m + 1) * (2 * r)⁻¹ ^ (m + 1) +
        besselHalfCoeff (m + 2) (m + 2) * (2 * r)⁻¹ ^ (m + 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hC : (2 * (m : ℝ) + 3) / r * halfIntegerBesselPoly (m + 1) r =
      (∑ k ∈ Finset.range m,
        2 * (2 * (m : ℝ) + 3) * besselHalfCoeff (m + 1) k * (2 * r)⁻¹ ^ (k + 1)) +
        2 * (2 * (m : ℝ) + 3) * besselHalfCoeff (m + 1) m * (2 * r)⁻¹ ^ (m + 1) +
        2 * (2 * (m : ℝ) + 3) * besselHalfCoeff (m + 1) (m + 1) * (2 * r)⁻¹ ^ (m + 2) := by
    rw [halfIntegerBesselPoly_def, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ]
    have hterm : ∀ j : ℕ,
        (2 * (m : ℝ) + 3) / r * (besselHalfCoeff (m + 1) j * (2 * r)⁻¹ ^ j) =
          2 * (2 * (m : ℝ) + 3) * besselHalfCoeff (m + 1) j * (2 * r)⁻¹ ^ (j + 1) := by
      intro j
      rw [pow_succ]
      field_simp [hr]
    change (∑ x ∈ Finset.range m,
        (2 * (m : ℝ) + 3) / r * (besselHalfCoeff (m + 1) x * (2 * r)⁻¹ ^ x)) +
        (2 * (m : ℝ) + 3) / r * (besselHalfCoeff (m + 1) m * (2 * r)⁻¹ ^ m) +
        (2 * (m : ℝ) + 3) / r * (besselHalfCoeff (m + 1) (m + 1) * (2 * r)⁻¹ ^ (m + 1)) = _
    rw [hterm m, hterm (m + 1)]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  have htop1 : besselHalfCoeff (m + 2) (m + 1) =
      2 * (2 * (m : ℝ) + 3) * besselHalfCoeff (m + 1) m := by
    dsimp only [besselHalfCoeff]
    rw [show m + 2 + (m + 1) = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
      show m + 2 - (m + 1) = 1 by omega, show m + 1 - m = 1 by omega, Nat.factorial_one,
      show m + 1 + m = 2 * m + 1 by omega,
      show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
      Nat.factorial_succ m]
    push_cast
    field_simp
    ring
  have htop2 : besselHalfCoeff (m + 2) (m + 2) =
      2 * (2 * (m : ℝ) + 3) * besselHalfCoeff (m + 1) (m + 1) := by
    rw [besselHalfCoeff_self (m + 2), besselHalfCoeff_self (m + 1)]
    have h1 : (2 * (m + 2))! = (2 * m + 4) * (2 * m + 3) * (2 * (m + 1))! := by
      rw [show 2 * (m + 2) = (2 * m + 3) + 1 by omega, Nat.factorial_succ,
        show 2 * m + 3 = (2 * (m + 1)) + 1 by omega, Nat.factorial_succ]
      ring
    have h2 : (m + 2)! = (m + 2) * (m + 1)! := Nat.factorial_succ (m + 1)
    rw [h1, h2]
    push_cast
    field_simp
    ring
  rw [hA, hB, hsplit, hC]
  have hsum_diff :
      (∑ k ∈ Finset.range m, besselHalfCoeff (m + 2) (k + 1) * (2 * r)⁻¹ ^ (k + 1)) -
        (∑ k ∈ Finset.range m, besselHalfCoeff m (k + 1) * (2 * r)⁻¹ ^ (k + 1)) =
      ∑ k ∈ Finset.range m,
        2 * (2 * (m : ℝ) + 3) * besselHalfCoeff (m + 1) k * (2 * r)⁻¹ ^ (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← sub_mul, besselHalfCoeff_add_two_succ m k (Finset.mem_range.mp hk)]
  linear_combination hsum_diff + (2 * r)⁻¹ ^ (m + 1) * htop1 + (2 * r)⁻¹ ^ (m + 2) * htop2

/-- **Watson's half-integer modified Bessel formula**:
for every `m : ℕ` and `x > 0`,
`K_{m + 1/2}(x) = √(π / (2 * x)) * exp (-x) * halfIntegerBesselPoly m x`. -/
theorem besselK_nat_add_half (m : ℕ) {x : ℝ} (hx : 0 < x) :
    besselK ((m : ℝ) + 1 / 2) x =
      √(π / (2 * x)) * exp (-x) * halfIntegerBesselPoly m x := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, zero_add, besselK_one_half hx, halfIntegerBesselPoly_zero, mul_one]
  | one =>
    rw [Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, besselK_three_halves hx,
      halfIntegerBesselPoly_one]
  | more m ih0 ih1 =>
    have hrec := besselK_add_one_sub_besselK_sub_one ((m : ℝ) + 3 / 2) hx
    have h1 : ((m : ℝ) + 3 / 2) + 1 = ((m + 2 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
    have h2 : ((m : ℝ) + 3 / 2) - 1 = ((m : ℕ) : ℝ) + 1 / 2 := by ring
    have h3 : (m : ℝ) + 3 / 2 = ((m + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
    have h4 : 2 * (((m + 1 : ℕ) : ℝ) + 1 / 2) / x = (2 * (m : ℝ) + 3) / x := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    rw [h1, h2, h3, h4, ih0, ih1] at hrec
    have hpoly := halfIntegerBesselPoly_add_two m hx.ne'
    linear_combination hrec - √(π / (2 * x)) * exp (-x) * hpoly

/-- Half-integer Bessel formula written with real exponent `(2 * x) ^ (-(k : ℝ))`. -/
theorem besselK_nat_add_half_rpow (m : ℕ) {x : ℝ} (hx : 0 < x) :
    besselK ((m : ℝ) + 1 / 2) x =
      √(π / (2 * x)) * exp (-x) *
        ∑ k ∈ Finset.range (m + 1),
          (((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))) * (2 * x) ^ (-(k : ℝ)) := by
  rw [besselK_nat_add_half m hx, halfIntegerBesselPoly_def]
  congr 2
  ext k
  rw [rpow_neg (by positivity), rpow_natCast, inv_pow]

/-- **Watson's cosine integral formula**:
for `ν > 0`, `a > 0`, and `z > 0`,
`K_ν(z) = (Γ(ν + 1/2) * (2 * z)^ν / √π) * ∫ t in Ioi 0, cos (a * t) * a^(-2ν) *`
`(t² + (z/a)²)^(-ν - 1/2)`. -/
theorem besselK_eq_cos_integral {ν a z : ℝ} (hν : 0 < ν) (ha : 0 < a) (hz : 0 < z) :
    besselK ν z =
      Gamma (ν + 1 / 2) * (2 * z) ^ ν / √π *
        ∫ t in Set.Ioi (0 : ℝ),
          cos (a * t) * a ^ (-(2 * ν)) * (t ^ 2 + (z / a) ^ 2) ^ (-ν - 1 / 2) := by
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  have hmp : MeasurePreserving (e.toHomeomorph.toMeasurableEquiv :
      ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1)) volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  have hza : 0 < z / a := div_pos hz ha
  have hinv := integral_cexp_inner_mul_maternSpectralDensity
    (E := EuclideanSpace ℝ (Fin 1)) hν hza (e a)
  have hcorr : maternCorrelation ν (z / a) (e a) =
      (2 ^ (1 - ν) / Gamma ν) * z ^ ν * besselK ν z := by
    have hnorm : ‖e a‖ = a := by rw [e.norm_map, Real.norm_eq_abs, abs_of_pos ha]
    rw [maternCorrelation_of_ne_zero ν (z / a) (by simp [ha.ne']), hnorm,
      div_mul_cancel₀ z ha.ne']
  let G : EuclideanSpace ℝ (Fin 1) → ℂ := fun ω ↦
    Complex.exp ((⟪ω, e a⟫_ℝ : ℂ) * Complex.I) *
      (maternSpectralDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) ν (z / a) ω : ℂ)
  have hGe : ∀ t : ℝ, G (e t) =
      Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
        ((Gamma (ν + 1 / 2) / (√π * Gamma ν) *
          ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2)) : ℝ) : ℂ) := by
    intro t
    have hinner : ⟪e t, e a⟫_ℝ = a * t := by
      rw [e.inner_map_map, RCLike.inner_apply', conj_trivial, mul_comm]
    have hnorm : ‖e t‖ = |t| := by rw [e.norm_map, Real.norm_eq_abs]
    dsimp only [G]
    rw [maternSpectralDensity_def, hinner, hnorm, finrank_euclideanSpace_fin, Nat.cast_one,
      ← sqrt_eq_rpow, sq_abs]
  have hline : (∫ ω : EuclideanSpace ℝ (Fin 1), G ω) =
      ∫ t : ℝ, Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
        ((Gamma (ν + 1 / 2) / (√π * Gamma ν) *
          ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2)) : ℝ) : ℂ) := by
    rw [← hmp.integral_comp' G]
    exact integral_congr_ae (.of_forall hGe)
  change (∫ ω : EuclideanSpace ℝ (Fin 1), G ω) = _ at hinv
  rw [hline, hcorr] at hinv
  have hre := congrArg Complex.re hinv
  rw [Complex.ofReal_re] at hre
  have hintG : Integrable G := by
    have hm := integrable_maternSpectralDensity (E := EuclideanSpace ℝ (Fin 1)) hν hza
    refine hm.mono' ?_ (.of_forall fun ω ↦ ?_)
    · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp
          (continuous_maternSpectralDensity _ ν hza))).aestronglyMeasurable
    · dsimp only [G]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (maternSpectralDensity_pos _ hν hza ω).le]
  have hint_c : Integrable (fun t : ℝ ↦
      Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
        ((Gamma (ν + 1 / 2) / (√π * Gamma ν) *
          ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2)) : ℝ) : ℂ)) := by
    have hcomp : Integrable (G ∘ (e.toHomeomorph.toMeasurableEquiv :
        ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1))) :=
      (hmp.integrable_comp_emb
        (e.toHomeomorph.toMeasurableEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1)).measurableEmbedding).mpr
        hintG
    exact hcomp.congr (.of_forall hGe)
  have hre_comm : (∫ t : ℝ, Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
      ((Gamma (ν + 1 / 2) / (√π * Gamma ν) *
        ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2)) : ℝ) : ℂ)).re =
      ∫ t : ℝ, cos (a * t) * (Gamma (ν + 1 / 2) / (√π * Gamma ν) *
        ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2))) := by
    change Complex.reCLM (∫ t : ℝ, Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
      ((Gamma (ν + 1 / 2) / (√π * Gamma ν) *
        ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2)) : ℝ) : ℂ)) = _
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change (Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
      ((Gamma (ν + 1 / 2) / (√π * Gamma ν) *
        ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2)) : ℝ) : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [hre_comm] at hre
  have habs : (∫ t : ℝ, cos (a * t) * (Gamma (ν + 1 / 2) / (√π * Gamma ν) *
      ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2)))) =
      2 * ∫ t in Set.Ioi (0 : ℝ),
        cos (a * t) * (Gamma (ν + 1 / 2) / (√π * Gamma ν) *
          ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2))) := by
    have hcomp := integral_comp_abs (f := fun t : ℝ ↦ cos (a * t) *
      (Gamma (ν + 1 / 2) / (√π * Gamma ν) *
        ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2))))
    have heven : (fun t : ℝ ↦ cos (a * |t|) * (Gamma (ν + 1 / 2) / (√π * Gamma ν) *
        ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + |t| ^ 2) ^ (ν + 1 / 2)))) =
        fun t : ℝ ↦ cos (a * t) * (Gamma (ν + 1 / 2) / (√π * Gamma ν) *
          ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2))) := by
      ext t
      rcases le_or_gt 0 t with ht | ht <;> [rw [abs_of_nonneg ht]; rw [abs_of_neg ht, mul_neg,
        cos_neg, neg_sq]]
    rwa [heven] at hcomp
  rw [habs] at hre
  have hfactor :
      (∫ t in Set.Ioi (0 : ℝ), cos (a * t) * (Gamma (ν + 1 / 2) / (√π * Gamma ν) *
        ((z / a) ^ (2 * ν) / ((z / a) ^ 2 + t ^ 2) ^ (ν + 1 / 2)))) =
      (Gamma (ν + 1 / 2) * z ^ (2 * ν) / (√π * Gamma ν)) *
        ∫ t in Set.Ioi (0 : ℝ),
          cos (a * t) * a ^ (-(2 * ν)) * (t ^ 2 + (z / a) ^ 2) ^ (-ν - 1 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hden : 0 < t ^ 2 + (z / a) ^ 2 := by positivity
    rw [div_rpow hz.le ha.le, rpow_neg ha.le,
      show -ν - 1 / 2 = -(ν + 1 / 2) by ring, rpow_neg hden.le,
      show (z / a) ^ 2 + t ^ 2 = t ^ 2 + (z / a) ^ 2 by ring]
    ring
  rw [hfactor] at hre
  have hγν : Gamma ν ≠ 0 := (Gamma_pos_of_pos hν).ne'
  have hzν : z ^ ν ≠ 0 := (rpow_pos_of_pos hz ν).ne'
  have h2ν : (2 : ℝ) ^ ν ≠ 0 := (rpow_pos_of_pos two_pos ν).ne'
  have h2pow : (2 : ℝ) ^ (1 - ν) = 2 / (2 : ℝ) ^ ν := by
    rw [rpow_sub two_pos, rpow_one]
  have h2z : (2 : ℝ) ^ ν * z ^ (2 * ν) / z ^ ν = (2 * z) ^ ν := by
    rw [mul_rpow zero_le_two hz.le,
      show z ^ (2 * ν) = z ^ ν * z ^ ν by rw [← rpow_add hz]; congr 1; ring]
    field_simp [hzν]
  rw [h2pow] at hre
  set I : ℝ := ∫ t in Set.Ioi (0 : ℝ),
    cos (a * t) * a ^ (-(2 * ν)) * (t ^ 2 + (z / a) ^ 2) ^ (-ν - 1 / 2)
  have hsolve : besselK ν z = Gamma (ν + 1 / 2) * ((2 : ℝ) ^ ν * z ^ (2 * ν) / z ^ ν) / √π * I := by
    have hre' : 2 * (Gamma (ν + 1 / 2) * z ^ (2 * ν) / (√π * Gamma ν)) * I =
        2 / (2 : ℝ) ^ ν / Gamma ν * z ^ ν * besselK ν z := by
      linarith [hre]
    field_simp [hγν, hzν, h2ν, Real.sqrt_ne_zero'.mpr pi_pos] at hre' ⊢
    linarith [hre']
  rwa [h2z] at hsolve

end Papers.arxiv_2307_08696

end
