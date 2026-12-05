module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16094.AnalyticProductsRightCore

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Nat.Totient
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Right-Hyperpyramid 2D Specializations, Limits, and Symmetric Identities

This module re-exports `AnalyticProductsRightCore` and completes Section 6 of
*Visible Point Vector Partition Identities for Hyperpyramid Lattices* (`arXiv:2309.16094`),
in Lean with standard Lean axioms.

## Main declarations

* `rightAll2D_half_alt_coeffs_1_to_5`, `rightAll2D_half_alt_coeffs_1_to_10`: exact first ten
  Campbell Taylor coefficients at `y = 1/2`.
* `rightPyramidAll2D_two_tprod`, `rightPyramidAll2D_two_rec_tprod`,
  `rightPyramidAll2D_two_alt_tprod`: exact `y = 2` evaluations on `RightPyramidAll 1`.
* `hasProd_one_sub_pow_two_totient_div`, `hasProd_one_add_pow_two_totient_div`,
  `rightPyramidNonzero2D_one_rec_totient_tprod`, `rightPyramidNonzero2D_one_rec_tprod`,
  `rightPyramidAll2D_one_rec_tprod`, `rightPyramidNonzero2D_one_alt_totient_tprod`,
  `rightPyramidNonzero2D_one_alt_tprod`, `rightPyramidAll2D_one_alt_tprod`: Euler totient products
  and `y = 1` limits.
* `tendsto_rightPyramidAll2D_rec_y_one`, `tendsto_rightPyramidNonzero2D_rec_y_one`,
  `tendsto_rightPyramidAll2D_alt_y_one`: `y → 1` punctured-neighborhood limits.
* `rightPyramidNonzero2D_a1_b0_tprod_eq_exp`, `rightPyramidNonzero2D_a1_b0_rec_tprod_eq_exp`,
  `rightPyramidNonzero2D_a1_b0_alt_tprod_eq_exp`, `rightPyramidNonzero2D_a1_b0_real_rpow`:
  symmetric `a = 1, b = 0` identities on `RightPyramidNonzero 1`.

## Source correspondence

* Section 6 (`y = 1/2` Taylor coefficients, `y = 2`, `y → 1` limits,
  `\eqref{21.05r}`–`\eqref{21.09r}`): 2D specializations, limits, and `a = 1, b = 0` forms.

## Formalization Notes

* Section 6 (`y = 2`): the convergence domain is `‖z‖ < 1/2`, not `|z| < 2`.
* Section 6 (`y → 1`, `\eqref{21.05r}`–`\eqref{21.06r}`): the right-pyramid limit of
  `\eqref{21.03r}` is `(1 - z) * exp (2 * z / (z - 1))` (with `2 φ(k)/k` on
  `RightPyramidNonzero 1` and axis factor `(1 - z)` on `RightPyramidAll 1`), and `\eqref{21.06r}`
  includes a stray `z^k` in the exponent.
* Section 6 (`\eqref{21.07r}`–`\eqref{21.09r}`): the source uses the positive-quadrant range
  `1 ≤ j ≤ k` instead of `|j| ≤ k` (`RightPyramidNonzero 1` yields
  `exp ((log(1 - z/y) - log(1 - y*z)) / (1 - z))`).
-/

@[expose] public section

namespace Papers.arxiv_2309_16094

open Finset Filter
open scoped BigOperators Nat Real Topology

/-! ### 1. Section 6 Remainder: Taylor Coefficients, y = 2, y → 1 Limits, and a = 1, b = 0 -/

section Dim2Part2

private lemma rightAllUnitLayerSum_half_1 : rightAllUnitLayerSum (1 / 2 : ℂ) 1 = 7 / 2 := by
  rw [rightAllUnitLayerSum_def,
    show Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} by decide]
  simp; norm_num

private lemma rightAllUnitLayerSum_half_2 : rightAllUnitLayerSum (1 / 2 : ℂ) 2 = 31 / 4 := by
  rw [rightAllUnitLayerSum_def,
    show Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = {-2, -1, 0, 1, 2} by decide]
  simp; norm_num

private lemma rightAllUnitLayerSum_half_3 : rightAllUnitLayerSum (1 / 2 : ℂ) 3 = 127 / 8 := by
  rw [rightAllUnitLayerSum_def,
    show Finset.Icc (-((3 : ℕ) : ℤ)) ((3 : ℕ) : ℤ) = {-3, -2, -1, 0, 1, 2, 3} by decide]
  simp; norm_num

private lemma rightAllUnitLayerSum_half_4 : rightAllUnitLayerSum (1 / 2 : ℂ) 4 = 511 / 16 := by
  rw [rightAllUnitLayerSum_def,
    show Finset.Icc (-((4 : ℕ) : ℤ)) ((4 : ℕ) : ℤ) = {-4, -3, -2, -1, 0, 1, 2, 3, 4} by decide]
  simp; norm_num

private lemma rightAllUnitLayerSum_half_5 : rightAllUnitLayerSum (1 / 2 : ℂ) 5 = 2047 / 32 := by
  rw [rightAllUnitLayerSum_def,
    show Finset.Icc (-((5 : ℕ) : ℤ)) ((5 : ℕ) : ℤ) =
      {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} by decide]
  simp; norm_num

private lemma rightAllUnitLayerSum_quarter_1 :
    rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) 1 = 21 / 4 := by
  rw [rightAllUnitLayerSum_def,
    show Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} by decide]
  simp; norm_num

private lemma rightAllUnitLayerSum_quarter_2 :
    rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) 2 = 341 / 16 := by
  rw [rightAllUnitLayerSum_def,
    show Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = {-2, -1, 0, 1, 2} by decide]
  simp; norm_num

/-- Exact first five Campbell Taylor coefficients `1 + 7z/2 + 19z^2/4 + 61z^3/8 + 117z^4/8 +
423z^5/16 + ...` for `∏ (1 + z^k / 2^j)^{1/k}` on `RightPyramidAll 1`. -/
theorem rightAll2D_half_alt_coeffs_1_to_5 :
    (campbellExpMatrix (rightAll2DAltKernel (1 / 2)) 1).det / ((1 : ℕ)! : ℂ) = 7 / 2 ∧
    (campbellExpMatrix (rightAll2DAltKernel (1 / 2)) 2).det / ((2 : ℕ)! : ℂ) = 19 / 4 ∧
    (campbellExpMatrix (rightAll2DAltKernel (1 / 2)) 3).det / ((3 : ℕ)! : ℂ) = 61 / 8 ∧
    (campbellExpMatrix (rightAll2DAltKernel (1 / 2)) 4).det / ((4 : ℕ)! : ℂ) = 117 / 8 ∧
    (campbellExpMatrix (rightAll2DAltKernel (1 / 2)) 5).det / ((5 : ℕ)! : ℂ) = 423 / 16 := by
  have hg1 : rightAll2DAltKernel (1 / 2) 1 = 7 / 2 := by
    rw [rightAll2DAltKernel_succ,
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((by decide : (0 + 1) % 2 ≠ 0) h))]
    exact rightAllUnitLayerSum_half_1
  have hg2 : rightAll2DAltKernel (1 / 2) 2 = -11 / 4 := by
    rw [rightAll2DAltKernel_succ, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by decide))),
      show (1 + 1 : ℕ) = 2 by rfl, show (2 : ℕ) / 2 = 1 by rfl,
      rightAllUnitLayerSum_half_2, rightAllUnitLayerSum_quarter_1]
    norm_num
  have hg3 : rightAll2DAltKernel (1 / 2) 3 = 127 / 8 := by
    rw [rightAll2DAltKernel_succ,
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((by decide : (2 + 1) % 2 ≠ 0) h))]
    exact rightAllUnitLayerSum_half_3
  have hg4 : rightAll2DAltKernel (1 / 2) 4 = -171 / 16 := by
    rw [rightAll2DAltKernel_succ, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by decide))),
      show (3 + 1 : ℕ) = 4 by rfl, show (4 : ℕ) / 2 = 2 by rfl,
      rightAllUnitLayerSum_half_4, rightAllUnitLayerSum_quarter_2]
    norm_num
  have hg5 : rightAll2DAltKernel (1 / 2) 5 = 2047 / 32 := by
    rw [rightAll2DAltKernel_succ,
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((by decide : (4 + 1) % 2 ≠ 0) h))]
    exact rightAllUnitLayerSum_half_5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [det_campbellExpMatrix_one, hg1]; norm_num
  · rw [det_campbellExpMatrix_two, hg1, hg2]; norm_num
  · rw [det_campbellExpMatrix_three, hg1, hg2, hg3]; norm_num
  · rw [det_campbellExpMatrix_four, hg1, hg2, hg3, hg4]; norm_num
  · rw [det_campbellExpMatrix_five, hg1, hg2, hg3, hg4, hg5]; norm_num

/-- Exact first ten Campbell Taylor coefficients (`main.tex` lines 1472–1475)
`1 + 7z/2 + 19z^2/4 + 61z^3/8 + 117z^4/8 + 423z^5/16 + 4861z^6/96 + 18259z^7/192 +
140867z^8/768 + 538373z^9/1536 + 696379z^10/1024 + ...` for `∏ (1 + z^k / 2^j)^{1/k}` on
`RightPyramidAll 1`. -/
theorem rightAll2D_half_alt_coeffs_1_to_10 :
    let c : Fin 11 → ℂ := ![1, 7 / 2, 19 / 4, 61 / 8, 117 / 8, 423 / 16,
      4861 / 96, 18259 / 192, 140867 / 768, 538373 / 1536, 696379 / 1024]
    ∀ m : Fin 11,
      (campbellExpMatrix (rightAll2DAltKernel (1 / 2)) m.1).det / ((m.1)! : ℂ) = c m := by
  intro c m
  let cN : ℕ → ℂ := fun k ↦ if hk : k < 11 then c ⟨k, hk⟩ else 0
  let gV : Fin 10 → ℂ := ![7 / 2, -11 / 4, 127 / 8, -171 / 16, 2047 / 32, -2731 / 64,
    32767 / 128, -43691 / 256, 524287 / 512, -699051 / 1024]
  have hlayer_half : ∀ k : ℕ,
      rightAllUnitLayerSum (1 / 2 : ℂ) k = ((2 : ℂ) ^ (2 * k + 1) - 1) / (2 : ℂ) ^ k := fun k ↦ by
    rw [rightAllUnitLayerSum_eq_div (by norm_num) (by norm_num) k]
    have h2 : (2 : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h1 : (1 / 2 : ℂ) ^ (2 * k + 1) = ((2 : ℂ) ^ (2 * k + 1))⁻¹ := by
      rw [one_div, inv_pow]
    have h1k : (1 / 2 : ℂ) ^ k = ((2 : ℂ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [h1, h1k]
    field_simp [h2, h2k]
    have hsplit : (2 : ℂ) ^ (2 * k + 1) = (2 : ℂ) ^ k * ((2 : ℂ) ^ k * 2) := by
      rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add, pow_succ]
    rw [hsplit]; ring
  have hlayer_quarter : ∀ k : ℕ,
      rightAllUnitLayerSum ((1 / 2 : ℂ) ^ 2) k =
        ((4 : ℂ) ^ (2 * k + 1) - 1) / (3 * (4 : ℂ) ^ k) := fun k ↦ by
    rw [show ((1 / 2 : ℂ) ^ 2) = (1 / 4 : ℂ) by norm_num,
      rightAllUnitLayerSum_eq_div (by norm_num) (by norm_num) k]
    have h4 : (4 : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h1 : (1 / 4 : ℂ) ^ (2 * k + 1) = ((4 : ℂ) ^ (2 * k + 1))⁻¹ := by
      rw [one_div, inv_pow]
    have h1k : (1 / 4 : ℂ) ^ k = ((4 : ℂ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [h1, h1k]
    field_simp [h4, h4k]
    have hsplit : (4 : ℂ) ^ (2 * k + 1) = (4 : ℂ) ^ k * ((4 : ℂ) ^ k * 4) := by
      rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add, pow_succ]
    rw [hsplit]; ring
  have hg : ∀ k : Fin 10, rightAll2DAltKernel (1 / 2) (k.1 + 1) = gV k := by
    intro k
    fin_cases k <;>
      · rw [rightAll2DAltKernel_succ]
        simp only [hlayer_half, hlayer_quarter]
        dsimp [gV]; norm_num
  have hrec : ∀ (j : ℕ), j < 10 →
      ((j : ℂ) + 1) * cN (j + 1) =
        ∑ i ∈ Finset.range (j + 1), rightAll2DAltKernel (1 / 2) (j - i + 1) * cN i := by
    intro j hj
    have hgf : ∀ k (hk : k < 10), rightAll2DAltKernel (1 / 2) (k + 1) = gV ⟨k, hk⟩ :=
      fun k hk ↦ hg ⟨k, hk⟩
    interval_cases j <;>
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        repeat' rw [hgf _ (by omega)]
        dsimp [cN, c, gV]; norm_num
  have hdet := det_campbellExpMatrix_eq_of_rec_one (g := rightAll2DAltKernel (1 / 2)) (c := cN)
    (n := m.1) (by dsimp [cN, c]) (fun j hj ↦ hrec j (lt_of_lt_of_le hj (by omega)))
  have hfac : ((m.1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hdet, mul_div_cancel_left₀ _ hfac]
  simp [cN, m.2]

/-- **2D `y = 2` evaluation (`RightPyramidAll 1`).** For `‖z‖ < 1/2`,
`∏ (1 / (1 - 2^j z^k))^{1/k} = (1 - z/2) / (1 - 2z)^2`. -/
theorem rightPyramidAll2D_two_tprod {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 / (1 - (2 : ℂ) ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (1 - z / 2) / (1 - 2 * z) ^ 2 := by
  have hyz : ‖(2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have hzy : ‖z / (2 : ℂ)‖ < 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  rw [rightPyramidAll2D_unit_tprod_eq_exp_log (by norm_num) (by norm_num) hyz hzy,
    show ((2 : ℂ) * Complex.log (1 - 2 * z) - Complex.log (1 - z / 2)) / (1 - 2) =
      Complex.log (1 - z / 2) - ((2 : ℕ) : ℂ) * Complex.log (1 - 2 * z) by push_cast; ring,
    Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_log (rightOneSubNeZero hzy),
    Complex.exp_log (rightOneSubNeZero hyz)]

/-- **2D `y = 2` reciprocal evaluation (`RightPyramidAll 1`).** -/
theorem rightPyramidAll2D_two_rec_tprod {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 - (2 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (1 - 2 * z) ^ 2 / (1 - z / 2) := by
  have hyz : ‖(2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have hzy : ‖z / (2 : ℂ)‖ < 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  rw [rightPyramidAll2D_unit_rec_tprod_eq_exp_log (by norm_num) (by norm_num) hyz hzy,
    show (Complex.log (1 - z / 2) - 2 * Complex.log (1 - 2 * z)) / (1 - 2) =
      ((2 : ℕ) : ℂ) * Complex.log (1 - 2 * z) - Complex.log (1 - z / 2) by push_cast; ring,
    Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_log (rightOneSubNeZero hyz),
    Complex.exp_log (rightOneSubNeZero hzy)]

/-- **2D `y = 2` alternating evaluation (`RightPyramidAll 1`).** -/
theorem rightPyramidAll2D_two_alt_tprod {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 + (2 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      ((1 - z / 2) / (1 - 2 * z) ^ 2) *
        ((1 - 4 * z ^ 2) / (1 - z ^ 2 / 4) ^ (1 / 4 : ℂ)) ^ (4 / 3 : ℂ) := by
  have hyz : ‖(2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have hzy : ‖z / (2 : ℂ)‖ < 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have hz24 : ‖z ^ 2 / 4‖ < 1 := by
    rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]; nlinarith [norm_nonneg z]
  have h4z2 : ‖4 * z ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]; nlinarith [norm_nonneg z]
  have him2 : (Complex.log (1 - 4 * z ^ 2) -
      (1 / 4 : ℂ) * Complex.log (1 - z ^ 2 / 4)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    have ha1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (rightOneSubRePos h4z2)))
    have ha2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (rightOneSubRePos hz24)))
    have him : (Complex.log (1 - 4 * z ^ 2) - (1 / 4 : ℂ) * Complex.log (1 - z ^ 2 / 4)).im =
        (1 - 4 * z ^ 2).arg - (1 / 4 : ℝ) * (1 - z ^ 2 / 4).arg := by
      simp [Complex.log_im]
    rw [him]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [rightPyramidAll2D_unit_alt_tprod_eq_exp_log (by norm_num) (by norm_num) (by norm_num) hyz hzy]
  have hf1 : Complex.exp (((2 : ℂ) * Complex.log (1 - 2 * z) - Complex.log (1 - z / 2)) /
      (1 - 2)) = (1 - z / 2) / (1 - 2 * z) ^ 2 := by
    rw [← rightPyramidAll2D_unit_tprod_eq_exp_log (by norm_num) (by norm_num) hyz hzy,
      rightPyramidAll2D_two_tprod hz]
  have hf2 : Complex.exp ((Complex.log (1 - (z / 2) ^ 2) -
      (2 : ℂ) ^ 2 * Complex.log (1 - (2 * z) ^ 2)) / (1 - 2 ^ 2)) =
      ((1 - 4 * z ^ 2) / (1 - z ^ 2 / 4) ^ (1 / 4 : ℂ)) ^ (4 / 3 : ℂ) := by
    have hpow : (1 - 4 * z ^ 2) / (1 - z ^ 2 / 4) ^ (1 / 4 : ℂ) =
        Complex.exp (Complex.log (1 - 4 * z ^ 2) - (1 / 4 : ℂ) * Complex.log (1 - z ^ 2 / 4)) := by
      rw [Complex.cpow_def_of_ne_zero (rightOneSubNeZero hz24), Complex.exp_sub,
        Complex.exp_log (rightOneSubNeZero h4z2), mul_comm (Complex.log _)]
    have hlog := rightExpLogEqCpowOfIm (d := 1 - (1 / 4 : ℂ)) hpow him2
    have harg : (Complex.log (1 - (z / 2) ^ 2) - (2 : ℂ) ^ 2 * Complex.log (1 - (2 * z) ^ 2)) /
        (1 - 2 ^ 2) =
        (Complex.log (1 - 4 * z ^ 2) - (1 / 4 : ℂ) * Complex.log (1 - z ^ 2 / 4)) /
          (1 - (1 / 4 : ℂ)) := by
      rw [show (z / 2) ^ 2 = z ^ 2 / 4 by ring, show (2 * z) ^ 2 = 4 * z ^ 2 by ring]; ring
    rw [harg, hlog, show (1 : ℂ) / (1 - (1 / 4 : ℂ)) = (4 / 3 : ℂ) by norm_num]
  rw [hf1, hf2]

private lemma two_totient_double_summable {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun km : ℕ × ℕ ↦
      (2 * (Nat.totient (km.1 + 1) : ℂ) / (km.1 + 1 : ℂ)) *
        (-(z ^ ((km.1 + 1) * (km.2 + 1)) / (km.2 + 1 : ℂ))) := by
  have hgeo : Summable fun km : ℕ × ℕ ↦ 2 * (‖z‖ * (‖z‖ ^ km.1 * ‖z‖ ^ km.2)) := by
    have hs := summable_geometric_of_lt_one (norm_nonneg z) hz
    exact ((hs.mul_of_nonneg hs (fun n ↦ pow_nonneg (norm_nonneg _) n)
      (fun n ↦ pow_nonneg (norm_nonneg _) n)).mul_left ‖z‖).mul_left 2
  refine Summable.of_norm_bounded hgeo fun km ↦ ?_
  have htot : (Nat.totient (km.1 + 1) : ℝ) ≤ (km.1 + 1 : ℝ) := by
    exact_mod_cast Nat.totient_le (km.1 + 1)
  have hkm_le : km.1 + km.2 + 1 ≤ (km.1 + 1) * (km.2 + 1) := by nlinarith
  have hpow : ‖z‖ ^ ((km.1 + 1) * (km.2 + 1)) ≤ ‖z‖ * (‖z‖ ^ km.1 * ‖z‖ ^ km.2) :=
    (pow_le_pow_of_le_one (norm_nonneg z) hz.le hkm_le).trans_eq (by rw [pow_succ', pow_add])
  have h1 : ‖2 * (Nat.totient (km.1 + 1) : ℂ) / (km.1 + 1 : ℂ)‖ ≤ 2 := by
    rw [norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_natCast,
      ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_succ, mul_div_assoc]
    exact mul_le_of_le_one_right zero_le_two (div_le_one_of_le₀ htot (by positivity))
  have h2 : ‖-(z ^ ((km.1 + 1) * (km.2 + 1)) / (km.2 + 1 : ℂ))‖ ≤
      ‖z‖ ^ ((km.1 + 1) * (km.2 + 1)) := by
    rw [norm_neg, norm_div, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_succ]
    exact div_le_self (pow_nonneg (norm_nonneg _) _) (by linarith [Nat.cast_nonneg (α := ℝ) km.2])
  rw [norm_mul]
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_two).trans
    (mul_le_mul_of_nonneg_left hpow zero_le_two)

/-- Euler-totient exponential identity `∏_{k ≥ 1} (1 - z^k)^{2 φ(k)/k} = exp(2z/(z - 1))`. -/
theorem hasProd_one_sub_pow_two_totient_div {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun k : ℕ+ ↦ (1 - z ^ (k : ℕ)) ^ (2 * (Nat.totient k : ℂ) / (k : ℂ)))
      (Complex.exp (2 * z / (z - 1))) := by
  let f : ℕ × ℕ → ℂ := fun km ↦
    (2 * (Nat.totient (km.1 + 1) : ℂ) / (km.1 + 1 : ℂ)) *
      (-(z ^ ((km.1 + 1) * (km.2 + 1)) / (km.2 + 1 : ℂ)))
  have hfs := two_totient_double_summable hz
  have hrow_k : ∀ k : ℕ, (∑' m : ℕ, f (k, m)) =
      (2 * (Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ)) * Complex.log (1 - z ^ (k + 1)) := fun k ↦ by
    have hzk : ‖z ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (Nat.succ_ne_zero k)
    have hmul := (Complex.hasSum_taylorSeries_neg_log' hzk).neg.mul_left
      (2 * (Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ))
    rw [neg_neg] at hmul
    refine (hmul.congr_fun fun m ↦ ?_).tsum_eq
    simp only [f, pow_mul]
  let g : ℕ × ℕ → ℕ := fun km ↦ (km.1 + 1) * (km.2 + 1) - 1
  have hfib : (∑' km : ℕ × ℕ, f km) = ∑' k : ℕ, -(2 * z ^ (k + 1)) := by
    rw [← (hfs.hasSum.tsum_fiberwise g).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    let s : Finset (↥(g ⁻¹' {k})) :=
      (Nat.divisors (k + 1)).attach.map
        ⟨fun d ↦ ⟨(d.1 - 1, (k + 1) / d.1 - 1), by
          have hd := d.2; have hdp := Nat.pos_of_mem_divisors hd
          have hdd := Nat.dvd_of_mem_divisors hd
          have hqp : 0 < (k + 1) / d.1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hdd) hdp
          simp only [Set.mem_preimage, Set.mem_singleton_iff, g]
          rw [Nat.sub_add_cancel hdp, Nat.sub_add_cancel hqp, Nat.mul_div_cancel' hdd]; omega⟩,
         fun d₁ d₂ h ↦ Subtype.ext (by
          have h1 : d₁.1 - 1 = d₂.1 - 1 := congrArg (fun x ↦ x.1.1) h
          have hp1 : 0 < d₁.1 := Nat.pos_of_mem_divisors d₁.2
          have hp2 : 0 < d₂.1 := Nat.pos_of_mem_divisors d₂.2
          omega)⟩
    rw [tsum_eq_sum (s := s) fun km hkm ↦ False.elim (hkm <| by
      have hkm_eq : (km.1.1 + 1) * (km.1.2 + 1) = k + 1 := by
        have hg := km.2
        change (km.1.1 + 1) * (km.1.2 + 1) - 1 = k at hg
        have hpos : 0 < (km.1.1 + 1) * (km.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      have hmem : km.1.1 + 1 ∈ Nat.divisors (k + 1) :=
        Nat.mem_divisors.mpr ⟨⟨km.1.2 + 1, hkm_eq.symm⟩, Nat.succ_ne_zero k⟩
      refine Finset.mem_map.mpr ⟨⟨km.1.1 + 1, hmem⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
      ext <;> simp [← hkm_eq])]
    rw [Finset.sum_map]
    change (∑ d ∈ (Nat.divisors (k + 1)).attach, f (d.1 - 1, (k + 1) / d.1 - 1)) =
      -(2 * z ^ (k + 1))
    rw [Finset.sum_attach (Nat.divisors (k + 1)) (fun d ↦ f (d - 1, (k + 1) / d - 1))]
    have hfib_sum : (∑ d ∈ Nat.divisors (k + 1), f (d - 1, (k + 1) / d - 1)) =
        -(2 * z ^ (k + 1) / ((k : ℂ) + 1)) * ∑ d ∈ Nat.divisors (k + 1), (Nat.totient d : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdp := Nat.pos_of_mem_divisors hd
      have hdd := Nat.dvd_of_mem_divisors hd
      have hqp : 0 < (k + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hdd) hdp
      have hmn : d * ((k + 1) / d) = k + 1 := Nat.mul_div_cancel' hdd
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdp.ne'
      have hq0 : (((k + 1) / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne'
      have hd_sub : ((d - 1 : ℕ) : ℂ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hdp
      have hq_sub : (((k + 1) / d - 1 : ℕ) : ℂ) + 1 = (((k + 1) / d : ℕ) : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel hqp
      have hnc : (d : ℂ) * (((k + 1) / d : ℕ) : ℂ) = (k : ℂ) + 1 := by exact_mod_cast hmn
      simp only [f]
      rw [Nat.sub_add_cancel hdp, Nat.sub_add_cancel hqp, hmn, hd_sub, hq_sub]
      field_simp [hd0, hq0]
      rw [← hnc]; ring
    rw [hfib_sum, ← Nat.cast_sum, Nat.sum_totient]
    have hk0 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast; field_simp [hk0]
  have hz_sum : HasSum (fun k : ℕ ↦ -(2 * z ^ (k + 1))) (2 * z / (z - 1)) := by
    have hs1 : HasSum (fun n : ℕ ↦ z ^ (n + 1)) (z * (1 - z)⁻¹) := by
      simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hz).mul_left z
    have hs2 := (hs1.mul_left 2).neg
    have hval : -(2 * (z * (1 - z)⁻¹)) = 2 * z / (z - 1) := by
      have h1z : 1 - z ≠ 0 := rightOneSubNeZero hz
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
      field_simp [h1z, hz1]; ring
    rwa [hval] at hs2
  have hs_k : Summable fun k : ℕ ↦
      (2 * (Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ)) * Complex.log (1 - z ^ (k + 1)) :=
    hfs.prod.congr hrow_k
  have hsum_k : HasSum (fun k : ℕ ↦
      (2 * (Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ)) * Complex.log (1 - z ^ (k + 1)))
      (2 * z / (z - 1)) := by
    have hts : (2 * z / (z - 1)) = ∑' k : ℕ,
        (2 * (Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ)) * Complex.log (1 - z ^ (k + 1)) := by
      rw [← hz_sum.tsum_eq, ← hfib, hfs.tsum_prod' (fun k ↦ hfs.prod_factor k)]
      exact tsum_congr hrow_k
    rw [hts]
    exact hs_k.hasSum
  have hprod_k : HasProd (fun k : ℕ ↦
      (1 - z ^ (k + 1)) ^ (2 * (Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ)))
      (Complex.exp (2 * z / (z - 1))) := by
    refine hsum_k.cexp.congr_fun fun k ↦ ?_
    have hzk : ‖z ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (Nat.succ_ne_zero k)
    dsimp only [Function.comp_apply]
    rw [Complex.cpow_def_of_ne_zero (rightOneSubNeZero hzk), mul_comm]
  let e : ℕ ≃ ℕ+ := ⟨fun n ↦ ⟨n + 1, Nat.succ_pos n⟩, fun h ↦ h.1 - 1,
    fun _ ↦ rfl, fun h ↦ PNat.eq (Nat.sub_add_cancel h.2)⟩
  let gPN : ℕ+ → ℂ := fun k ↦ (1 - z ^ (k : ℕ)) ^ (2 * (Nat.totient k : ℂ) / (k : ℂ))
  have he : ∀ k : ℕ, (e k : ℕ) = k + 1 := fun _ ↦ rfl
  change HasProd gPN (Complex.exp (2 * z / (z - 1)))
  refine (e.hasProd_iff (f := gPN)).mp (hprod_k.congr_fun fun k ↦ ?_)
  dsimp only [Function.comp_apply, gPN]
  rw [he]; push_cast; rfl

private lemma rightNonzeroLayerSum_zero_one (k : ℕ) :
    rightNonzeroLayerSum 0 1 (k + 1) = 2 * ((k : ℂ) + 1) := by
  rw [rightNonzeroLayerSum_def]
  have hterm : ∀ j ∈ (Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)).erase 0,
      (1 : ℂ) ^ j / (j : ℂ) ^ (0 : ℂ) = 1 := fun j _ ↦ by
    rw [one_zpow, Complex.cpow_zero, div_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmem : (0 : ℤ) ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.card_erase_of_mem hmem, Int.card_Icc,
    show (((k + 1 : ℕ) : ℤ) + 1 - (-((k + 1 : ℕ) : ℤ))).toNat - 1 = 2 * (k + 1) by omega]
  push_cast; ring

private lemma rightPyramidNonzero2D_one_rec_eq_exp_neg_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 - (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      Complex.exp (-(∑' k : ℕ, rightNonzeroLayerSum 0 1 (k + 1) *
        (z ^ (k + 1) / (k + 1 : ℂ)))) := by
  have h3 := rightPyramidNonzero_vpv_rec_tprod_eq_exp_neg_tsum (x := ![(1 : ℂ)]) (z := z)
    (b := ![0]) (c := 1) (fun i ↦ by fin_cases i; exact one_ne_zero)
    (corner2D_of (by simpa using hz) (by simpa using hz)) (by simp)
  have hcast : (Fin.castSucc 0 : Fin 2) = 0 := rfl
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  simpa only [Fin.prod_univ_one, Matrix.cons_val_zero, hcast, hlast,
    Complex.cpow_zero, one_mul, Complex.cpow_one] using h3

/-- Repaired `\eqref{21.05r}` on `RightPyramidNonzero 1`: evaluates to `exp (2z / (z - 1))`. -/
theorem rightPyramidNonzero2D_one_rec_tprod {z : ℂ} (hz : ‖z‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 - (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      Complex.exp (2 * z / (z - 1)) := by
  rw [rightPyramidNonzero2D_one_rec_eq_exp_neg_tsum hz]
  congr 1
  have hs1 : HasSum (fun n : ℕ ↦ z ^ (n + 1)) (z * (1 - z)⁻¹) := by
    simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hz).mul_left z
  have hs2 := (hs1.mul_left 2).neg
  have hts : -(∑' k : ℕ, rightNonzeroLayerSum 0 1 (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ))) =
      -(∑' k : ℕ, 2 * z ^ (k + 1)) := by
    congr 1; refine tsum_congr fun k ↦ ?_
    have hk0 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [rightNonzeroLayerSum_zero_one k]; field_simp [hk0]
  rw [hts, ← tsum_neg, hs2.tsum_eq]
  have h1z : 1 - z ≠ 0 := rightOneSubNeZero hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
  field_simp [h1z, hz1]; ring

private lemma rightPyramidNonzero2D_one_inv_eq_exp {z : ℂ} (hz : ‖z‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 / (1 - (1 : ℂ) ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      Complex.exp (-(2 * z / (z - 1))) := by
  have h1 := rightPyramidNonzero2D_one_rec_tprod hz
  have h2 := rightPyramidNonzero_vpv_tprod_eq_exp_tsum (x := ![(1 : ℂ)]) (z := z) (b := ![0])
    (c := 1) (fun i ↦ by fin_cases i; exact one_ne_zero)
    (corner2D_of (by simpa using hz) (by simpa using hz)) (by simp)
  have h3 := rightPyramidNonzero2D_one_rec_eq_exp_neg_tsum hz
  have hcast : (Fin.castSucc 0 : Fin 2) = 0 := rfl
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hcast, hlast,
    Complex.cpow_zero, one_mul, Complex.cpow_one] at h2
  rw [h2, ← inv_inv (Complex.exp _), ← Complex.exp_neg, ← h3, h1, Complex.exp_neg]

/-- Repaired `\eqref{21.05r}` (Euler totient product form) on `RightPyramidNonzero 1`:
`∏_{v ∈ RightPyramidNonzero 1} (1 - z^k)^{1/k} = ∏_{k ≥ 1} (1 - z^k)^{2 φ(k) / k}`. -/
theorem rightPyramidNonzero2D_one_rec_totient_tprod {z : ℂ} (hz : ‖z‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 - (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      ∏' k : ℕ+, (1 - z ^ (k : ℕ)) ^ (2 * (Nat.totient k : ℂ) / (k : ℂ)) :=
  (rightPyramidNonzero2D_one_rec_tprod hz).trans
    (hasProd_one_sub_pow_two_totient_div hz).tprod_eq.symm

/-- Repaired `\eqref{21.05r}` on `RightPyramidAll 1`: `(1 - z) * exp (2z / (z - 1))`. -/
theorem rightPyramidAll2D_one_rec_tprod {z : ℂ} (hz : ‖z‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 - (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (1 - z) * Complex.exp (2 * z / (z - 1)) := by
  have hp := hasProd_rightPyramidAll_unit_vpv (x := ![(1 : ℂ)]) (z := z)
    (fun i ↦ by fin_cases i; exact one_ne_zero)
    (corner2D_of (by simpa using hz) (by simpa using hz))
  have hp' : HasProd
      (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v} ↦
        (1 - (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
      (Complex.exp (∑' k : ℕ, (∏ i : Fin 1, rightAllUnitLayerSum (![(1 : ℂ)] i) (k + 1)) *
        (z ^ (k + 1) / (k + 1 : ℂ))))⁻¹ := by
    refine (hp.inv₀ (Complex.exp_ne_zero _)).congr_fun fun v ↦ ?_
    have hlt : ‖(1 : ℂ) ^ v.1 0 * z ^ v.1 1‖ < 1 := by
      simpa [Fin.prod_univ_one] using rightNormMonomialLtOne (x := ![(1 : ℂ)]) (z := z)
        (fun i ↦ by fin_cases i; exact one_ne_zero)
        (corner2D_of (by simpa using hz) (by simpa using hz)) v.2.1
    have hcast : (Fin.castSucc 0 : Fin 2) = 0 := rfl
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hcast, hlast]
    rw [one_div (1 - (1 : ℂ) ^ v.1 0 * z ^ v.1 1),
      Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi (rightOneSubSlitPlane hlt)), inv_inv]
  have hall := rightPyramidAll2D_unit_tprod_eq_mul_nonzero (y := 1) (z := z) one_ne_zero
    (by simpa using hz) (by simpa using hz)
  have hinv_all : ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      (1 - (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 / (1 - (1 : ℂ) ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)))⁻¹ := by
    have hpt := hp'.tprod_eq
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at hpt
    rw [hpt]
    simpa [Fin.prod_univ_one] using congrArg Inv.inv
      (rightPyramidAll_unit_vpv_tprod_eq_exp_tsum (x := ![(1 : ℂ)]) (z := z)
        (fun i ↦ by fin_cases i; exact one_ne_zero)
        (corner2D_of (by simpa using hz) (by simpa using hz))).symm
  rw [hinv_all, hall, mul_inv, one_div, inv_inv, rightPyramidNonzero2D_one_inv_eq_exp hz,
    Complex.exp_neg, inv_inv]

/-- Euler-totient alternating exponential identity
`∏_{k ≥ 1} (1 + z^k)^{2 φ(k)/k} = exp(2z/(1 - z^2))`. -/
theorem hasProd_one_add_pow_two_totient_div {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun k : ℕ+ ↦ (1 + z ^ (k : ℕ)) ^ (2 * (Nat.totient k : ℂ) / (k : ℂ)))
      (Complex.exp (2 * z / (1 - z ^ 2))) := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have hdiv := (hasProd_one_sub_pow_two_totient_div hz2).div₀
    (hasProd_one_sub_pow_two_totient_div hz) (Complex.exp_ne_zero _)
  have hEq : Complex.exp (2 * z ^ 2 / (z ^ 2 - 1)) / Complex.exp (2 * z / (z - 1)) =
      Complex.exp (2 * z / (1 - z ^ 2)) := by
    rw [← Complex.exp_sub]
    apply congrArg Complex.exp
    have h1z2 : 1 - z ^ 2 ≠ 0 := rightOneSubNeZero hz2
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
    have hz1p : z + 1 ≠ 0 := fun h ↦ h1z2 (by linear_combination (1 - z) * h)
    have hfac1 : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
    have hfac2 : 1 - z ^ 2 = -(z - 1) * (z + 1) := by ring
    rw [hfac1, hfac2]; field_simp [hz1, hz1p]; ring
  rw [hEq] at hdiv
  refine hdiv.congr_fun fun k ↦ ?_
  have hzk : ‖z ^ (k : ℕ)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz k.ne_zero
  have hk_slit := Complex.slitPlane_arg_ne_pi (rightOneSubSlitPlane hzk)
  rw [rightOneAddCpowEq hzk, one_div (1 - z ^ (k : ℕ)), Complex.inv_cpow _ _ hk_slit,
    ← pow_mul, mul_comm (k : ℕ) 2, pow_mul, ← div_eq_mul_inv]

/-- Repaired `\eqref{21.06r}` (Euler totient product form) on `RightPyramidNonzero 1`:
`∏ (1 + z^k)^{1/k} = ∏ (1 + z^k)^{2 φ(k) / k}` for `‖z‖ < 1`. -/
theorem rightPyramidNonzero2D_one_alt_totient_tprod {z : ℂ} (hz : ‖z‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 + (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      ∏' k : ℕ+, (1 + z ^ (k : ℕ)) ^ (2 * (Nat.totient k : ℂ) / (k : ℂ)) := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have hp1 := hasProd_rightPyramidNonzero_vpv (x := ![(1 : ℂ)]) (z := z) (b := ![0]) (c := 1)
    (fun i ↦ by fin_cases i; exact one_ne_zero)
    (corner2D_of (by simpa using hz) (by simpa using hz)) (by simp)
  have hp2 := hasProd_rightPyramidNonzero_vpv_rec (x := ![(1 : ℂ)]) (z := z ^ 2) (b := ![0])
    (c := 1) (fun i ↦ by fin_cases i; exact one_ne_zero)
    (corner2D_of (by simpa using hz2) (by simpa using hz2)) (by simp)
  have hmul : ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
      (1 + (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 - (1 : ℂ) ^ v.1 0 * (z ^ 2) ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ))) *
      (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 - (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)))⁻¹ := by
    have hprod : HasProd
        (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v} ↦
          (1 + (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
        (Complex.exp (-(∑' k : ℕ,
            (∏ i : Fin 1, rightNonzeroLayerSum (![0] i) (![(1 : ℂ)] i) (k + 1)) *
              ((z ^ 2) ^ (k + 1) / (k + 1 : ℂ) ^ (1 : ℂ)))) *
          Complex.exp (∑' k : ℕ,
            (∏ i : Fin 1, rightNonzeroLayerSum (![0] i) (![(1 : ℂ)] i) (k + 1)) *
              (z ^ (k + 1) / (k + 1 : ℂ) ^ (1 : ℂ)))) := by
      refine (hp2.mul hp1).congr_fun fun v ↦ ?_
      have hlt : ‖(1 : ℂ) ^ v.1 0 * z ^ v.1 1‖ < 1 := by
        simpa [Fin.prod_univ_one] using rightNormMonomialLtOne (x := ![(1 : ℂ)]) (z := z)
          (fun i ↦ by fin_cases i; exact one_ne_zero)
          (corner2D_of (by simpa using hz) (by simpa using hz))
          ⟨fun i ↦ (v.2.1.1 i).2, v.2.1.2⟩
      have hcast : (Fin.castSucc 0 : Fin 2) = 0 := rfl
      have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hcast, hlast,
        Complex.cpow_zero, one_mul, Complex.cpow_one]
      have hzpow : ((1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ 2 = (1 : ℂ) ^ v.1 0 * (z ^ 2) ^ v.1 1 := by
        simp only [one_zpow, one_mul]
        rw [← zpow_natCast (z ^ v.1 1) 2, ← zpow_mul, mul_comm (v.1 1), zpow_mul, zpow_natCast]
      rw [rightOneAddCpowEq hlt, hzpow]
    have h3 := rightPyramidNonzero2D_one_rec_eq_exp_neg_tsum hz
    have hcast : (Fin.castSucc 0 : Fin 2) = 0 := rfl
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    have hp2t := hp2.tprod_eq
    have hpt := hprod.tprod_eq
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hcast, hlast,
      Complex.cpow_zero, one_mul, Complex.cpow_one] at hp2t hpt
    rw [hpt, hp2t, h3, ← Complex.exp_neg, neg_neg]
  rw [hmul, rightPyramidNonzero2D_one_rec_tprod hz2, rightPyramidNonzero2D_one_rec_tprod hz,
    ← Complex.exp_neg, ← Complex.exp_add, (hasProd_one_add_pow_two_totient_div hz).tprod_eq]
  congr 1
  have h1z2 : 1 - z ^ 2 ≠ 0 := rightOneSubNeZero hz2
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
  have hz1p : z + 1 ≠ 0 := fun h ↦ h1z2 (by linear_combination (1 - z) * h)
  have hz2_1 : z ^ 2 - 1 ≠ 0 := fun h ↦ h1z2 (by linear_combination -h)
  have hfac : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
  rw [show 2 * z ^ 2 / (z ^ 2 - 1) + -(2 * z / (z - 1)) =
      2 * z ^ 2 / ((z - 1) * (z + 1)) - 2 * z / (z - 1) by rw [← hfac]; ring]
  field_simp [hz1, hz1p, h1z2, hz2_1]; ring

/-- Repaired `\eqref{21.06r}` on `RightPyramidNonzero 1`: evaluates to `exp (2z / (1 - z^2))`. -/
theorem rightPyramidNonzero2D_one_alt_tprod {z : ℂ} (hz : ‖z‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 + (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      Complex.exp (2 * z / (1 - z ^ 2)) := by
  rw [rightPyramidNonzero2D_one_alt_totient_tprod hz,
    (hasProd_one_add_pow_two_totient_div hz).tprod_eq]

/-- Repaired `\eqref{21.06r}` on `RightPyramidAll 1`: `(1 + z) * exp (2z / (1 - z^2))`. -/
theorem rightPyramidAll2D_one_alt_tprod {z : ℂ} (hz : ‖z‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 + (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (1 + z) * Complex.exp (2 * z / (1 - z ^ 2)) := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have hp1 := hasProd_rightPyramidAll_unit_vpv (x := ![(1 : ℂ)]) (z := z)
    (fun i ↦ by fin_cases i; exact one_ne_zero)
    (corner2D_of (by simpa using hz) (by simpa using hz))
  have hp2 := hasProd_rightPyramidAll_unit_vpv_rec (x := ![(1 : ℂ)]) (z := z ^ 2)
    (fun i ↦ by fin_cases i; exact one_ne_zero)
    (corner2D_of (by simpa using hz2) (by simpa using hz2))
  have hprod : HasProd
      (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v} ↦
        (1 + (1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
      (Complex.exp (∑' k : ℕ, (∏ i : Fin 1, rightAllUnitLayerSum (![(1 : ℂ)] i) (k + 1)) *
          (z ^ (k + 1) / (k + 1 : ℂ))) *
        Complex.exp (-(∑' k : ℕ, (∏ i : Fin 1, rightAllUnitLayerSum (![(1 : ℂ)] i) (k + 1)) *
          ((z ^ 2) ^ (k + 1) / (k + 1 : ℂ))))) := by
    refine (hp1.mul hp2).congr_fun fun v ↦ ?_
    have hlt : ‖(1 : ℂ) ^ v.1 0 * z ^ v.1 1‖ < 1 := by
      simpa [Fin.prod_univ_one] using rightNormMonomialLtOne (x := ![(1 : ℂ)]) (z := z)
        (fun i ↦ by fin_cases i; exact one_ne_zero)
        (corner2D_of (by simpa using hz) (by simpa using hz)) v.2.1
    have hcast : (Fin.castSucc 0 : Fin 2) = 0 := rfl
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hcast, hlast]
    have hzpow : ((1 : ℂ) ^ v.1 0 * z ^ v.1 1) ^ 2 = (1 : ℂ) ^ v.1 0 * (z ^ 2) ^ v.1 1 := by
      simp only [one_zpow, one_mul]
      rw [← zpow_natCast (z ^ v.1 1) 2, ← zpow_mul, mul_comm (v.1 1), zpow_mul, zpow_natCast]
    rw [rightOneAddCpowEq hlt, hzpow, mul_comm]
  have hrec2 : ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      (1 - (1 : ℂ) ^ v.1 0 * (z ^ 2) ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (1 - z ^ 2) * Complex.exp (2 * z ^ 2 / (z ^ 2 - 1)) := by
    simpa using rightPyramidAll2D_one_rec_tprod hz2
  have hp1t : Complex.exp (∑' k : ℕ, (∏ i : Fin 1, rightAllUnitLayerSum (![(1 : ℂ)] i) (k + 1)) *
        (z ^ (k + 1) / (k + 1 : ℂ))) =
      ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 / (1 - (1 : ℂ) ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)) := by
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    simpa [Fin.prod_univ_one, Matrix.cons_val_zero, hlast] using hp1.tprod_eq.symm
  have hp2t : Complex.exp (-(∑' k : ℕ,
        (∏ i : Fin 1, rightAllUnitLayerSum (![(1 : ℂ)] i) (k + 1)) *
          ((z ^ 2) ^ (k + 1) / (k + 1 : ℂ)))) =
      ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 - (1 : ℂ) ^ v.1 0 * (z ^ 2) ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) := by
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    simpa [Fin.prod_univ_one, Matrix.cons_val_zero, hlast] using hp2.tprod_eq.symm
  rw [hprod.tprod_eq, hp1t, hp2t,
    rightPyramidAll2D_unit_tprod_eq_mul_nonzero one_ne_zero (by simpa using hz)
      (by simpa using hz),
    rightPyramidNonzero2D_one_inv_eq_exp hz, hrec2]
  have h1z : 1 - z ≠ 0 := rightOneSubNeZero hz
  have h1z2 : 1 - z ^ 2 ≠ 0 := rightOneSubNeZero hz2
  have hz1p : z + 1 ≠ 0 := fun h ↦ h1z2 (by linear_combination (1 - z) * h)
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
  have hz2_1 : z ^ 2 - 1 ≠ 0 := fun h ↦ h1z2 (by linear_combination -h)
  have hfac : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
  have hexp_eq : Complex.exp (-(2 * z / (z - 1))) * Complex.exp (2 * z ^ 2 / (z ^ 2 - 1)) =
      Complex.exp (2 * z / (1 - z ^ 2)) := by
    rw [← Complex.exp_add]; congr 1
    rw [show -(2 * z / (z - 1)) + 2 * z ^ 2 / (z ^ 2 - 1) =
        2 * z ^ 2 / ((z - 1) * (z + 1)) - 2 * z / (z - 1) by rw [← hfac]; ring]
    field_simp [hz1, hz1p, h1z2, hz2_1]; ring
  rw [show 1 / (1 - z) * Complex.exp (-(2 * z / (z - 1))) *
        ((1 - z ^ 2) * Complex.exp (2 * z ^ 2 / (z ^ 2 - 1))) =
      ((1 - z ^ 2) / (1 - z)) * (Complex.exp (-(2 * z / (z - 1))) *
        Complex.exp (2 * z ^ 2 / (z ^ 2 - 1))) by ring,
    hexp_eq, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, mul_div_cancel_left₀ _ h1z]

private lemma eventually_ne_zero_nhdsWithin_one : ∀ᶠ y : ℂ in 𝓝[≠] 1, y ≠ 0 :=
  (continuous_id.continuousAt.eventually_ne one_ne_zero).filter_mono nhdsWithin_le_nhds

private lemma eventually_norm_mul_lt_one_nhdsWithin_one {z : ℂ} (hz : ‖z‖ < 1) :
    ∀ᶠ y : ℂ in 𝓝[≠] 1, ‖y * z‖ < 1 :=
  ((continuous_id.mul continuous_const).norm.continuousAt.eventually
    (gt_mem_nhds (by simpa using hz))).filter_mono nhdsWithin_le_nhds

private lemma eventually_norm_div_lt_one_nhdsWithin_one {z : ℂ} (hz : ‖z‖ < 1) :
    ∀ᶠ y : ℂ in 𝓝[≠] 1, ‖z / y‖ < 1 :=
  (((continuousAt_const.div continuousAt_id one_ne_zero).norm).eventually
    (gt_mem_nhds (by simpa using hz))).filter_mono nhdsWithin_le_nhds

/-- Limit `y → 1` of the `2D` right-pyramid reciprocal product `\eqref{21.03r}` on
`RightPyramidAll 1`: tends to `(1 - z) * exp (2z / (z - 1))` for `‖z‖ < 1`. -/
theorem tendsto_rightPyramidAll2D_rec_y_one {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto
      (fun y : ℂ ↦ ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 - y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
      (𝓝[≠] 1) (𝓝 ((1 - z) * Complex.exp (2 * z / (z - 1)))) := by
  have hz1 : 1 - z ≠ 0 := rightOneSubNeZero hz
  have hd1 : HasDerivAt (fun y : ℂ ↦ Complex.log (1 - z / y)) (z / (1 - z)) 1 := by
    have hinv : HasDerivAt (fun y : ℂ ↦ y⁻¹) (-((1 : ℂ) ^ 2)⁻¹) (1 : ℂ) :=
      hasDerivAt_inv one_ne_zero
    have hsub : HasDerivAt (fun y : ℂ ↦ 1 - z * y⁻¹) (-(z * (-((1 : ℂ) ^ 2)⁻¹))) (1 : ℂ) :=
      (hinv.const_mul z).const_sub 1
    have h1eq : (1 - z * (1 : ℂ)⁻¹) = 1 - z := by simp
    have hlog := Complex.hasDerivAt_log (by simpa using rightOneSubSlitPlane hz)
    rw [← h1eq] at hlog
    have hcomp : HasDerivAt (Complex.log ∘ fun y : ℂ ↦ 1 - z * y⁻¹)
        ((1 - z * (1 : ℂ)⁻¹)⁻¹ * -(z * -((1 : ℂ) ^ 2)⁻¹)) 1 :=
      HasDerivAt.comp (1 : ℂ) hlog hsub
    have hd1' : HasDerivAt (fun y : ℂ ↦ Complex.log (1 - z / y))
        ((1 - z * (1 : ℂ)⁻¹)⁻¹ * -(z * -((1 : ℂ) ^ 2)⁻¹)) 1 :=
      hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])
    convert hd1' using 1
    field_simp [hz1]
  have hd2 : HasDerivAt (fun y : ℂ ↦ y * Complex.log (1 - y * z))
      (Complex.log (1 - z) - z / (1 - z)) 1 := by
    have hlin : HasDerivAt (fun y : ℂ ↦ 1 - y * z) (-z) (1 : ℂ) := by
      simpa using ((hasDerivAt_id (1 : ℂ)).mul_const z).const_sub (1 : ℂ)
    have h1eq : (1 - (1 : ℂ) * z) = 1 - z := by simp
    have hlog0 := Complex.hasDerivAt_log (by simpa using rightOneSubSlitPlane hz)
    rw [← h1eq] at hlog0
    have hlog := HasDerivAt.comp (1 : ℂ) hlog0 hlin
    have hmul : HasDerivAt (fun y : ℂ ↦ y * Complex.log (1 - y * z))
        (1 * Complex.log (1 - (1 : ℂ) * z) + 1 * ((1 - (1 : ℂ) * z)⁻¹ * (-z))) (1 : ℂ) :=
      (hasDerivAt_id (1 : ℂ)).mul hlog
    convert hmul using 1
    simp [div_eq_mul_inv, mul_comm]; ring
  let F : ℂ → ℂ := fun y ↦ Complex.log (1 - z / y) - y * Complex.log (1 - y * z)
  have hdF : HasDerivAt F (2 * z / (1 - z) - Complex.log (1 - z)) 1 := by
    convert hd1.sub hd2 using 1; ring
  have hF1 : F 1 = 0 := by simp [F]
  have hslope : Tendsto (fun y : ℂ ↦ F y / (1 - y)) (𝓝[≠] 1)
      (𝓝 (Complex.log (1 - z) + 2 * z / (z - 1))) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp hdF).neg
    have hval : -(2 * z / (1 - z) - Complex.log (1 - z)) =
        Complex.log (1 - z) + 2 * z / (z - 1) := by
      have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
      field_simp [hz1, hz1']; ring
    rw [hval] at ht
    refine ht.congr' (Eventually.of_forall fun y ↦ ?_)
    simp only [slope_def_field, hF1, sub_zero]
    rw [← div_neg]; congr 1; ring
  have hexp_lim : Tendsto (fun y : ℂ ↦ Complex.exp (F y / (1 - y))) (𝓝[≠] 1)
      (𝓝 ((1 - z) * Complex.exp (2 * z / (z - 1)))) := by
    have ht : Tendsto (fun y : ℂ ↦ Complex.exp (F y / (1 - y))) (𝓝[≠] 1)
        (𝓝 (Complex.exp (Complex.log (1 - z) + 2 * z / (z - 1)))) :=
      (Complex.continuous_exp.tendsto _).comp hslope
    rwa [Complex.exp_add, Complex.exp_log hz1] at ht
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ne_zero_nhdsWithin_one, self_mem_nhdsWithin,
    eventually_norm_mul_lt_one_nhdsWithin_one hz,
    eventually_norm_div_lt_one_nhdsWithin_one hz] with y hy0 hy1 hyz hzy
  exact (rightPyramidAll2D_unit_rec_tprod_eq_exp_log hy0 hy1 hyz hzy).symm

/-- Limit `y → 1` of the `2D` right-pyramid reciprocal product on `RightPyramidNonzero 1`:
tends to `exp (2z / (z - 1))` for `‖z‖ < 1`. -/
theorem tendsto_rightPyramidNonzero2D_rec_y_one {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto
      (fun y : ℂ ↦ ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 - y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
      (𝓝[≠] 1) (𝓝 (Complex.exp (2 * z / (z - 1)))) := by
  have hz1 : 1 - z ≠ 0 := rightOneSubNeZero hz
  have hmul := (tendsto_rightPyramidAll2D_rec_y_one hz).mul_const (1 - z)⁻¹
  have hval : (1 - z) * Complex.exp (2 * z / (z - 1)) * (1 - z)⁻¹ =
      Complex.exp (2 * z / (z - 1)) := by
    field_simp [hz1]
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ne_zero_nhdsWithin_one,
    eventually_norm_mul_lt_one_nhdsWithin_one hz,
    eventually_norm_div_lt_one_nhdsWithin_one hz] with y hy0 hyz hzy
  have hall := rightPyramidAll2D_unit_tprod_eq_mul_nonzero hy0 hyz hzy
  have hp_all := (hasProd_rightPyramidAll_unit_vpv (x := ![y]) (z := z)
    (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy)).inv₀ (Complex.exp_ne_zero _)
  have hp_nz := (hasProd_rightPyramidNonzero_vpv (x := ![y]) (z := z) (b := ![0]) (c := 1)
    (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy) (by simp)).inv₀
    (Complex.exp_ne_zero _)
  have hrec_all : ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
      (1 - y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)))⁻¹ := by
    have hcon : HasProd
        (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v} ↦
          (1 - y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
        (Complex.exp (∑' k : ℕ, (∏ i : Fin 1, rightAllUnitLayerSum (![y] i) (k + 1)) *
          (z ^ (k + 1) / (k + 1 : ℂ))))⁻¹ := by
      refine hp_all.congr_fun fun v ↦ ?_
      have hlt : ‖y ^ v.1 0 * z ^ v.1 1‖ < 1 := by
        simpa [Fin.prod_univ_one] using rightNormMonomialLtOne (x := ![y]) (z := z)
          (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy) v.2.1
      have hcast : (Fin.castSucc 0 : Fin 2) = 0 := rfl
      have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hcast, hlast]
      rw [one_div (1 - y ^ v.1 0 * z ^ v.1 1),
        Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi (rightOneSubSlitPlane hlt)), inv_inv]
    rw [hcon.tprod_eq]
    simpa [Fin.prod_univ_one] using congrArg Inv.inv
      (rightPyramidAll2D_unit_tprod_eq_exp_tsum hy0 hyz hzy).symm
  have hrec_nz : ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
      (1 - y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)) =
      (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 1 : ℂ)))⁻¹ := by
    have hcon : HasProd
        (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v} ↦
          (1 - y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
        (Complex.exp (∑' k : ℕ, (∏ i : Fin 1, rightNonzeroLayerSum (![0] i) (![y] i) (k + 1)) *
          (z ^ (k + 1) / (k + 1 : ℂ) ^ (1 : ℂ))))⁻¹ := by
      refine hp_nz.congr_fun fun v ↦ ?_
      have hlt : ‖y ^ v.1 0 * z ^ v.1 1‖ < 1 := by
        simpa [Fin.prod_univ_one] using rightNormMonomialLtOne (x := ![y]) (z := z)
          (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy)
          ⟨fun i ↦ (v.2.1.1 i).2, v.2.1.2⟩
      have hcast : (Fin.castSucc 0 : Fin 2) = 0 := rfl
      have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hcast, hlast,
        Complex.cpow_zero, Complex.cpow_one, one_mul]
      rw [one_div (1 - y ^ v.1 0 * z ^ v.1 1),
        Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi (rightOneSubSlitPlane hlt)), inv_inv]
    have hcon_t := hcon.tprod_eq
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Complex.cpow_one] at hcon_t
    rw [hcon_t]
    have hnz_exp := rightPyramidNonzero2D_tprod_eq_exp_tsum (y := y) (z := z) (a := 0) (b := 1)
      hy0 hyz hzy (by ring)
    simp only [Complex.cpow_zero, one_mul, Complex.cpow_one] at hnz_exp
    rw [hnz_exp]
  rw [hrec_all, hall, mul_inv, one_div, inv_inv, ← hrec_nz, mul_comm (1 - z) _, mul_assoc,
    mul_inv_cancel₀ hz1, mul_one]

/-- Limit `y → 1` of the `2D` right-pyramid alternating product `\eqref{21.04r}` on
`RightPyramidAll 1`: tends to `(1 + z) * exp (2z / (1 - z^2))` for `‖z‖ < 1`. -/
theorem tendsto_rightPyramidAll2D_alt_y_one {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto
      (fun y : ℂ ↦ ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 + y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)))
      (𝓝[≠] 1) (𝓝 ((1 + z) * Complex.exp (2 * z / (1 - z ^ 2)))) := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have h1z : 1 - z ≠ 0 := rightOneSubNeZero hz
  have h1z2 : 1 - z ^ 2 ≠ 0 := rightOneSubNeZero hz2
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
  have hz1p : z + 1 ≠ 0 := fun h ↦ h1z2 (by linear_combination (1 - z) * h)
  have hz2_1 : z ^ 2 - 1 ≠ 0 := fun h ↦ h1z2 (by linear_combination -h)
  have hfac : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
  have hinv_lim : Tendsto
      (fun y : ℂ ↦ (∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidAll 1 ∧ IsVPV v},
        (1 - y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 1 : ℂ)))⁻¹)
      (𝓝[≠] 1) (𝓝 (((1 - z) * Complex.exp (2 * z / (z - 1)))⁻¹)) :=
    (tendsto_rightPyramidAll2D_rec_y_one hz).inv₀ (mul_ne_zero h1z (Complex.exp_ne_zero _))
  have hsq : Tendsto (fun y : ℂ ↦ y ^ 2) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun y : ℂ ↦ y ^ 2 := continuous_pow 2
      simpa using (hcont.continuousAt (x := (1 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    · have hne : ∀ᶠ y : ℂ in 𝓝 (1 : ℂ), y ≠ -1 :=
        continuous_id.continuousAt.eventually_ne (by norm_num : (1 : ℂ) ≠ -1)
      filter_upwards [hne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy_neg hy1 h
      exact (sq_eq_one_iff.mp h).elim hy1 hy_neg
  have hlim2 := (tendsto_rightPyramidAll2D_rec_y_one hz2).comp hsq
  have hcomb := hinv_lim.mul hlim2
  have hlim_eq : ((1 - z) * Complex.exp (2 * z / (z - 1)))⁻¹ *
      ((1 - z ^ 2) * Complex.exp (2 * z ^ 2 / (z ^ 2 - 1))) =
      (1 + z) * Complex.exp (2 * z / (1 - z ^ 2)) := by
    rw [mul_inv, ← Complex.exp_neg]
    have hexp : Complex.exp (-(2 * z / (z - 1))) * Complex.exp (2 * z ^ 2 / (z ^ 2 - 1)) =
        Complex.exp (2 * z / (1 - z ^ 2)) := by
      rw [← Complex.exp_add]; congr 1
      rw [show -(2 * z / (z - 1)) + 2 * z ^ 2 / (z ^ 2 - 1) =
          2 * z ^ 2 / ((z - 1) * (z + 1)) - 2 * z / (z - 1) by rw [← hfac]; ring]
      field_simp [hz1, hz1p, h1z2, hz2_1]; ring
    rw [show (1 - z)⁻¹ * Complex.exp (-(2 * z / (z - 1))) *
          ((1 - z ^ 2) * Complex.exp (2 * z ^ 2 / (z ^ 2 - 1))) =
        ((1 - z ^ 2) / (1 - z)) * (Complex.exp (-(2 * z / (z - 1))) *
          Complex.exp (2 * z ^ 2 / (z ^ 2 - 1))) by ring,
      hexp, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, mul_div_cancel_left₀ _ h1z]
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  have hne_neg1 : ∀ᶠ y : ℂ in 𝓝[≠] 1, y ≠ -1 :=
    (continuous_id.continuousAt.eventually_ne (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_ne_zero_nhdsWithin_one, self_mem_nhdsWithin, hne_neg1,
    eventually_norm_mul_lt_one_nhdsWithin_one hz,
    eventually_norm_div_lt_one_nhdsWithin_one hz] with y hy0 hy1 hy1' hyz hzy
  have hy20 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
  have hy21 : y ^ 2 ≠ 1 := fun h ↦ (sq_eq_one_iff.mp h).elim hy1 hy1'
  have hy2z2 : ‖y ^ 2 * z ^ 2‖ < 1 := by
    simpa [mul_pow, norm_pow] using pow_lt_one₀ (norm_nonneg _) hyz two_ne_zero
  have hz2y2 : ‖z ^ 2 / y ^ 2‖ < 1 := by
    rw [← div_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hzy two_ne_zero
  dsimp only [Function.comp_apply]
  rw [rightPyramidAll2D_unit_alt_tprod_eq_exp_log hy0 hy1 hy1' hyz hzy,
    rightPyramidAll2D_unit_rec_tprod_eq_exp_log hy0 hy1 hyz hzy,
    rightPyramidAll2D_unit_rec_tprod_eq_exp_log hy20 hy21 hy2z2 hz2y2,
    ← Complex.exp_neg]
  congr 1
  · congr 1; ring
  · congr 1; rw [mul_pow, div_pow]

private lemma rightNonzeroLayerSum_a1_eq (y : ℂ) (k : ℕ) :
    rightNonzeroLayerSum 1 y k =
      ∑ j ∈ Finset.Icc 1 k, (y ^ j / (j : ℂ) - y⁻¹ ^ j / (j : ℂ)) := by
  rw [rightNonzeroLayerSum_def]
  have hsplit : (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0 =
      (Finset.Icc (1 : ℕ) k).image (fun j : ℕ ↦ (j : ℤ)) ∪
        (Finset.Icc (1 : ℕ) k).image (fun j : ℕ ↦ -(j : ℤ)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hx0, hxlo, hxhi⟩
      rcases lt_or_gt_of_ne hx0 with hxlt | hxgt
      · exact Or.inr ⟨(-x).toNat, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inl ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨j, ⟨hj1, hjk⟩, rfl⟩ | ⟨j, ⟨hj1, hjk⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
  have hdisj : Disjoint ((Finset.Icc (1 : ℕ) k).image (fun j : ℕ ↦ (j : ℤ)))
      ((Finset.Icc (1 : ℕ) k).image (fun j : ℕ ↦ -(j : ℤ))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨j1, hj1, hx1'⟩ := Finset.mem_image.mp hx1
    obtain ⟨j2, hj2, hx2'⟩ := Finset.mem_image.mp hx2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ Nat.cast_inj.mp h),
    Finset.sum_image (fun a _ b _ h ↦ Nat.cast_inj.mp (neg_inj.mp h)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.cpow_one, Int.cast_natCast, Int.cast_neg, zpow_neg, zpow_natCast,
    inv_pow, div_neg, sub_eq_add_neg]

private lemma tsum_rightNonzero2D_a1_b0 {y z : ℂ} (hy0 : y ≠ 0) (hyz : ‖y * z‖ < 1)
    (hzy : ‖z / y‖ < 1) :
    ∑' k : ℕ, rightNonzeroLayerSum 1 y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ) ^ (0 : ℂ)) =
      (Complex.log (1 - z / y) - Complex.log (1 - y * z)) / (1 - z) := by
  have hz : ‖z‖ < 1 := norm_lt_one_of_mul_and_div hy0 hyz hzy
  have hz1 : 1 - z ≠ 0 := rightOneSubNeZero hz
  let f : ℕ × ℕ → ℂ := fun mp ↦
    (y ^ (mp.1 + 1) - y⁻¹ ^ (mp.1 + 1)) / (mp.1 + 1 : ℂ) * z ^ (mp.1 + 1 + mp.2)
  let ρ : ℝ := max ‖y * z‖ ‖z / y‖
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hρ1 : ρ < 1 := max_lt hyz hzy
  have hfs : Summable f := by
    have hnorm : Summable fun mp : ℕ × ℕ ↦ 2 * (ρ ^ (mp.1 + 1) * ‖z‖ ^ mp.2) := by
      have hs1 := (summable_geometric_of_lt_one hρ0 hρ1).mul_left ρ
      have hs2 := summable_geometric_of_lt_one (norm_nonneg z) hz
      refine (((hs1.mul_of_nonneg hs2 (fun _ ↦ mul_nonneg hρ0 (pow_nonneg hρ0 _))
        (fun _ ↦ pow_nonneg (norm_nonneg _) _)).mul_left 2)).congr fun mp ↦ ?_
      rw [pow_succ']
    refine Summable.of_norm_bounded hnorm fun mp ↦ ?_
    have h1 : ‖y ^ (mp.1 + 1) * z ^ (mp.1 + 1)‖ ≤ ρ ^ (mp.1 + 1) := by
      rw [← mul_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
    have h2 : ‖y⁻¹ ^ (mp.1 + 1) * z ^ (mp.1 + 1)‖ ≤ ρ ^ (mp.1 + 1) := by
      rw [← mul_pow, norm_pow, inv_mul_eq_div, div_eq_mul_inv, ← div_eq_mul_inv]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    have hsub : ‖(y ^ (mp.1 + 1) - y⁻¹ ^ (mp.1 + 1)) * z ^ (mp.1 + 1)‖ ≤ 2 * ρ ^ (mp.1 + 1) := by
      rw [sub_mul]
      exact (norm_sub_le _ _).trans (by linarith)
    have hden : 1 ≤ ((mp.1 : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) mp.1]
    have hnorm_f : ‖f mp‖ =
        ‖(y ^ (mp.1 + 1) - y⁻¹ ^ (mp.1 + 1)) * z ^ (mp.1 + 1)‖ /
          ((mp.1 : ℝ) + 1) * ‖z‖ ^ mp.2 := by
      have hrewrite : f mp =
          ((y ^ (mp.1 + 1) - y⁻¹ ^ (mp.1 + 1)) * z ^ (mp.1 + 1)) /
            ((mp.1 + 1 : ℕ) : ℂ) * z ^ mp.2 := by
        simp only [f, pow_add, Nat.cast_add_one]; ring
      rw [hrewrite, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Nat.cast_add_one]
    calc ‖f mp‖ = ‖(y ^ (mp.1 + 1) - y⁻¹ ^ (mp.1 + 1)) * z ^ (mp.1 + 1)‖ /
            ((mp.1 : ℝ) + 1) * ‖z‖ ^ mp.2 := hnorm_f
      _ ≤ ‖(y ^ (mp.1 + 1) - y⁻¹ ^ (mp.1 + 1)) * z ^ (mp.1 + 1)‖ * ‖z‖ ^ mp.2 := by
          exact mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) hden) (by positivity)
      _ ≤ 2 * (ρ ^ (mp.1 + 1) * ‖z‖ ^ mp.2) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsub (by positivity)
  have h1 : (∑' mp : ℕ × ℕ, f mp) =
      (Complex.log (1 - z / y) - Complex.log (1 - y * z)) / (1 - z) := by
    rw [hfs.tsum_prod' (fun m ↦ hfs.prod_factor m)]
    have hinner : ∀ m : ℕ, (∑' p : ℕ, f (m, p)) =
        (1 - z)⁻¹ * ((y * z) ^ (m + 1) / (m + 1 : ℂ) - (z / y) ^ (m + 1) / (m + 1 : ℂ)) :=
      fun m ↦ by
        have hs := (hasSum_geometric_of_norm_lt_one hz).mul_left
          ((y ^ (m + 1) - y⁻¹ ^ (m + 1)) / (m + 1 : ℂ) * z ^ (m + 1))
        have heq : (∑' p : ℕ, f (m, p)) =
            ((y ^ (m + 1) - y⁻¹ ^ (m + 1)) / (m + 1 : ℂ) * z ^ (m + 1)) * (1 - z)⁻¹ := by
          rw [← hs.tsum_eq]
          exact tsum_congr fun p ↦ by simp only [f, pow_add]; ring
        rw [heq, mul_pow, div_pow]; ring
    simp_rw [hinner, tsum_mul_left]
    have hlog1 := Complex.hasSum_taylorSeries_neg_log' hyz
    have hlog2 := Complex.hasSum_taylorSeries_neg_log' hzy
    rw [(hlog1.sub hlog2).tsum_eq]
    field_simp [hz1]; ring
  have h2 : (∑' mp : ℕ × ℕ, f mp) =
      ∑' k : ℕ, rightNonzeroLayerSum 1 y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ) ^ (0 : ℂ)) := by
    have hfib := hfs.hasSum.tsum_fiberwise (fun mp : ℕ × ℕ ↦ mp.1 + mp.2)
    rw [← hfib.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    let s : Finset (↥((fun mp : ℕ × ℕ ↦ mp.1 + mp.2) ⁻¹' {k})) :=
      (Finset.range (k + 1)).attach.map
        ⟨fun m ↦ ⟨(m.1, k - m.1), by
            have hm := Finset.mem_range.mp m.2
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            omega⟩,
         fun a b h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h)⟩
    rw [tsum_eq_sum (s := s) fun mp hmp ↦ False.elim (hmp <| by
      have hmk : mp.1.1 + mp.1.2 = k := mp.2
      refine Finset.mem_map.mpr ⟨⟨mp.1.1, Finset.mem_range.mpr (by omega)⟩,
        Finset.mem_attach _ _, Subtype.ext ?_⟩
      ext <;> simp [← hmk])]
    rw [Finset.sum_map]
    have hleft : (∑ x ∈ (Finset.range (k + 1)).attach, f (x.1, k - x.1)) =
        (∑ m ∈ Finset.range (k + 1),
          (y ^ (m + 1) - y⁻¹ ^ (m + 1)) / (m + 1 : ℂ)) * z ^ (k + 1) := by
      rw [Finset.sum_attach (Finset.range (k + 1)) (fun m ↦ f (m, k - m)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k + 1 := Finset.mem_range.mp hm
      simp [f, show m + 1 + (k - m) = k + 1 by omega]
    change (∑ x ∈ (Finset.range (k + 1)).attach, f (x.1, k - x.1)) = _
    rw [hleft, rightNonzeroLayerSum_a1_eq y (k + 1), Complex.cpow_zero, div_one]
    congr 1
    refine Finset.sum_bij (fun (m : ℕ) _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Finset.mem_range.mp hm⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun m _ ↦ by rw [Nat.cast_add_one]; ring)
  exact h2.symm.trans h1

/-- **Symmetric `a = 1, b = 0` 2D right-hyperpyramid identity on `RightPyramidNonzero 1`.**
Repairs `\eqref{21.07r}` (`1 ≤ j ≤ k`) to the symmetric range `1 ≤ |j| ≤ k`:
`∏ (1 / (1 - y^j z^k))^{1/j} = exp ((log (1 - z/y) - log (1 - yz)) / (1 - z))`. -/
theorem rightPyramidNonzero2D_a1_b0_tprod_eq_exp {y z : ℂ} (hy0 : y ≠ 0) (hyz : ‖y * z‖ < 1)
    (hzy : ‖z / y‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℂ) / (v.1 0 : ℂ)) =
      Complex.exp ((Complex.log (1 - z / y) - Complex.log (1 - y * z)) / (1 - z)) := by
  have h := rightPyramidNonzero2D_tprod_eq_exp_tsum (y := y) (z := z) (a := 1) (b := 0) hy0 hyz hzy
    (by ring)
  simp only [Complex.cpow_one, Complex.cpow_zero, mul_one] at h
  rw [h, ← tsum_rightNonzero2D_a1_b0 hy0 hyz hzy]
  simp only [Complex.cpow_zero]

/-- **Reciprocal symmetric `a = 1, b = 0` identity on `RightPyramidNonzero 1`.** -/
theorem rightPyramidNonzero2D_a1_b0_rec_tprod_eq_exp {y z : ℂ} (hy0 : y ≠ 0) (hyz : ‖y * z‖ < 1)
    (hzy : ‖z / y‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 - y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 0 : ℂ)) =
      Complex.exp ((Complex.log (1 - y * z) - Complex.log (1 - z / y)) / (1 - z)) := by
  have h := rightPyramidNonzero_vpv_rec_tprod_eq_exp_neg_tsum (x := ![y]) (z := z) (b := ![1])
    (c := 0) (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy) (by simp)
  have hcast : (Fin.castSucc 0 : Fin 2) = 0 := rfl
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hcast, hlast] at h
  rw [tsum_rightNonzero2D_a1_b0 hy0 hyz hzy] at h
  simp only [Complex.cpow_one, Complex.cpow_zero, mul_one] at h
  rw [h]
  congr 1; ring

/-- **Alternating symmetric `a = 1, b = 0` identity on `RightPyramidNonzero 1`.** -/
theorem rightPyramidNonzero2D_a1_b0_alt_tprod_eq_exp {y z : ℂ} (hy0 : y ≠ 0) (hyz : ‖y * z‖ < 1)
    (hzy : ‖z / y‖ < 1) :
    ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 + y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 0 : ℂ)) =
      Complex.exp ((Complex.log (1 - z / y) - Complex.log (1 - y * z)) / (1 - z) +
        (Complex.log (1 - (y * z) ^ 2) - Complex.log (1 - (z / y) ^ 2)) / (1 - z ^ 2)) := by
  have hy20 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
  have hy2z2 : ‖y ^ 2 * z ^ 2‖ < 1 := by
    simpa [mul_pow, norm_pow] using pow_lt_one₀ (norm_nonneg _) hyz two_ne_zero
  have hz2y2 : ‖z ^ 2 / y ^ 2‖ < 1 := by
    rw [← div_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hzy two_ne_zero
  have hp1 := hasProd_rightPyramidNonzero_vpv (x := ![y]) (z := z) (b := ![1]) (c := 0)
    (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy) (by simp)
  have hp2 := hasProd_rightPyramidNonzero_vpv_rec (x := ![y ^ 2]) (z := z ^ 2) (b := ![1]) (c := 0)
    (fun i ↦ by fin_cases i; exact hy20) (corner2D_of hy2z2 hz2y2) (by simp)
  have hprod : HasProd
      (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v} ↦
        (1 + y ^ v.1 0 * z ^ v.1 1) ^ ((1 : ℂ) / (v.1 0 : ℂ)))
      (Complex.exp (∑' k : ℕ, (∏ i : Fin 1, rightNonzeroLayerSum (![1] i) (![y] i) (k + 1)) *
          (z ^ (k + 1) / (k + 1 : ℂ) ^ (0 : ℂ))) *
        Complex.exp (-(∑' k : ℕ,
          (∏ i : Fin 1, rightNonzeroLayerSum (![1] i) (![y ^ 2] i) (k + 1)) *
            ((z ^ 2) ^ (k + 1) / (k + 1 : ℂ) ^ (0 : ℂ))))) := by
    refine (hp1.mul hp2).congr_fun fun v ↦ ?_
    have hlt : ‖y ^ v.1 0 * z ^ v.1 1‖ < 1 := by
      simpa [Fin.prod_univ_one] using rightNormMonomialLtOne (x := ![y]) (z := z)
        (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy)
        ⟨fun i ↦ (v.2.1.1 i).2, v.2.1.2⟩
    have hcast : (Fin.castSucc 0 : Fin 2) = 0 := rfl
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hcast, hlast,
      Complex.cpow_one, Complex.cpow_zero, mul_one]
    rw [rightOneAddCpowEq hlt, mul_comm]
    congr 2
    rw [mul_pow, ← zpow_natCast (y ^ v.1 0) 2, ← zpow_natCast (z ^ v.1 1) 2,
      ← zpow_mul, ← zpow_mul, mul_comm (v.1 0), mul_comm (v.1 1),
      zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  rw [hprod.tprod_eq, ← Complex.exp_add]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
  congr 1; congr 1
  · rw [tsum_rightNonzero2D_a1_b0 hy0 hyz hzy]
  · rw [tsum_rightNonzero2D_a1_b0 hy20 hy2z2 hz2y2,
      show y ^ 2 * z ^ 2 = (y * z) ^ 2 by ring, show z ^ 2 / y ^ 2 = (z / y) ^ 2 by ring]; ring

/-- Real `Real.rpow` closed form for symmetric `a = 1, b = 0` on `RightPyramidNonzero 1`. -/
theorem rightPyramidNonzero2D_a1_b0_real_rpow {y z : ℝ} (hy0 : y ≠ 0) (hyz : |y * z| < 1)
    (hzy : |z / y| < 1) :
    HasProd
      (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v} ↦
        (1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℝ) / (v.1 0 : ℝ)))
      (((1 - z / y) / (1 - y * z)) ^ ((1 : ℝ) / (1 - z))) := by
  have hyzC : ‖(y : ℂ) * (z : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_mul, Complex.norm_real]; exact hyz
  have hzyC : ‖(z : ℂ) / (y : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_div, Complex.norm_real]; exact hzy
  have hy0C : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
  have hyz_pos : 0 < 1 - y * z := by linarith [abs_lt.mp hyz]
  have hzy_pos : 0 < 1 - z / y := by linarith [abs_lt.mp hzy]
  have him : (Complex.log (1 - (z : ℂ) / y) - Complex.log (1 - (y : ℂ) * z)).im ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [show (1 - (z : ℂ) / y) = ((1 - z / y : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (y : ℂ) * z) = ((1 - y * z : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hzy_pos.le, ← Complex.ofReal_log hyz_pos.le,
      ← Complex.ofReal_sub, Complex.ofReal_im]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  have hC := rightPyramidNonzero2D_a1_b0_tprod_eq_exp hy0C hyzC hzyC
  have hexp : ((1 - (z : ℂ) / y) / (1 - (y : ℂ) * z)) ^ ((1 : ℂ) / (1 - z)) =
      Complex.exp ((Complex.log (1 - (z : ℂ) / y) - Complex.log (1 - (y : ℂ) * z)) / (1 - z)) := by
    refine (rightExpLogEqCpowOfIm (d := 1 - z) ?_ him).symm
    rw [Complex.exp_sub, Complex.exp_log (rightOneSubNeZero hzyC),
      Complex.exp_log (rightOneSubNeZero hyzC)]
  have hmC := hasProd_rightPyramidNonzero_vpv (x := ![(y : ℂ)]) (z := (z : ℂ)) (b := ![1]) (c := 0)
    (fun i ↦ by fin_cases i; exact hy0C) (corner2D_of hyzC hzyC) (by simp)
  have hpC : HasProd
      (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v} ↦
        (1 / (1 - (y : ℂ) ^ v.1 0 * (z : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 0 : ℂ)))
      (((1 - (z : ℂ) / y) / (1 - (y : ℂ) * z)) ^ ((1 : ℂ) / (1 - z))) := by
    have ht : ∏' v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
        (1 / (1 - (y : ℂ) ^ v.1 0 * (z : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 0 : ℂ)) =
        ((1 - (z : ℂ) / y) / (1 - (y : ℂ) * z)) ^ ((1 : ℂ) / (1 - z)) := hC.trans hexp.symm
    rw [← ht]
    have hmC' : HasProd
        (fun v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v} ↦
          (1 / (1 - (y : ℂ) ^ v.1 0 * (z : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 0 : ℂ)))
        (Complex.exp (∑' k : ℕ,
          (∏ i : Fin 1, rightNonzeroLayerSum (![1] i) (![(y : ℂ)] i) (k + 1)) *
            ((z : ℂ) ^ (k + 1) / (k + 1 : ℂ) ^ (0 : ℂ)))) := by
      refine hmC.congr_fun fun v ↦ ?_
      have hcast : (Fin.castSucc 0 : Fin 2) = 0 := rfl
      have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hcast, hlast,
        Complex.cpow_one, Complex.cpow_zero, mul_one]
    rw [hmC'.tprod_eq]
    exact hmC'
  have hreal_rhs : (((((1 - z / y) / (1 - y * z)) ^ ((1 : ℝ) / (1 - z)) : ℝ) : ℂ)) =
      ((1 - (z : ℂ) / y) / (1 - (y : ℂ) * z)) ^ ((1 : ℂ) / (1 - z)) := by
    rw [Complex.ofReal_cpow (div_pos hzy_pos hyz_pos).le]; simp
  have hreal_term : ∀ v : {v : Fin 2 → ℤ // v ∈ RightPyramidNonzero 1 ∧ IsVPV v},
      ((((1 / (1 - y ^ v.1 0 * z ^ v.1 1)) ^ ((1 : ℝ) / (v.1 0 : ℝ)) : ℝ) : ℂ)) =
        (1 / (1 - (y : ℂ) ^ v.1 0 * (z : ℂ) ^ v.1 1)) ^ ((1 : ℂ) / (v.1 0 : ℂ)) := by
    intro v
    have hlt : |y ^ v.1 0 * z ^ v.1 1| < 1 := by
      simpa [Fin.prod_univ_one, ← Complex.ofReal_zpow, ← Complex.ofReal_mul,
        Complex.norm_real] using rightNormMonomialLtOne (x := ![(y : ℂ)]) (z := (z : ℂ))
          (fun i ↦ by fin_cases i; exact hy0C) (corner2D_of hyzC hzyC)
          ⟨fun i ↦ (v.2.1.1 i).2, v.2.1.2⟩
    have hpos : 0 < 1 - y ^ v.1 0 * z ^ v.1 1 := by linarith [abs_lt.mp hlt]
    rw [Complex.ofReal_cpow (div_nonneg zero_le_one hpos.le)]; simp
  rw [← hreal_rhs] at hpC
  exact rightRealHasProdOfComplex (hpC.congr_fun fun v ↦ hreal_term v)

end Dim2Part2


end Papers.arxiv_2309_16094
