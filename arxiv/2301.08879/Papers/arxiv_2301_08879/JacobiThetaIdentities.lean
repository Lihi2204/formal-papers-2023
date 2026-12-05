module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemant Masal, Hemant Bhate, Subhash Kendre,
   "Ramanujan Theta Function Identities and Quadratic Numbers", arXiv:2301.08879,
   https://arxiv.org/abs/2301.08879v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jacobi Theta Function Identities

This module formalizes Lemma 4 of Masal, Bhate, and Kendre (`arXiv:2301.08879`), proving the
order-2 and order-3 identities for the two-variable Jacobi theta function `jacobiTheta₂` directly
on `UpperHalfPlane` and complex parameters without branch-cut restrictions, together with the
two-parameter intermediate identity appearing in the paper's proof and a concrete non-vacuity
witness.

## Main declarations

* `Papers.arxiv_2301_08879.jacobiTheta_identity_one_twoVar`: the two-function order-2 Jacobi
  theta identity for `w₁, w₂ : ℂ` with `0 < (w₁ + w₂).im`.
* `Papers.arxiv_2301_08879.jacobiTheta_identity_one_complex`,
  `Papers.arxiv_2301_08879.jacobiTheta_identity_one`: the complex-parameter and
  `UpperHalfPlane → UpperHalfPlane` order-2 Jacobi theta identities.
* `Papers.arxiv_2301_08879.jacobiTheta_identity_two_complex`,
  `Papers.arxiv_2301_08879.jacobiTheta_identity_two`: the complex-parameter and
  `UpperHalfPlane → UpperHalfPlane` order-3 Jacobi theta identities.
* `Papers.arxiv_2301_08879.jacobiTheta_identities_witness`: nontrivial specialization check at
  `τ = UpperHalfPlane.I`, `f := id`, `x = 0`.

## Source correspondence

* Section 4 (`Ramanujan_Theta.tex`): Lemma 4 (items 1 and 2) and the two-function intermediate
  identity in the proof of Lemma 4(1) (`jacobiTheta_identity_one_twoVar`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_08879

private lemma one_add_sqrt_three_ne_zero_j : (1 + (Real.sqrt 3 : ℂ)) ≠ 0 := by
  have hpos : (0 : ℝ) < 1 + Real.sqrt 3 := by positivity
  exact_mod_cast hpos.ne'

private lemma sqrt_three_sq_complex_j : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma exp_two_pi_I_div_three_j :
    Complex.exp (2 * Real.pi * Complex.I / 3) =
      -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  have harg : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

private lemma exp_neg_two_pi_I_div_three_j :
    Complex.exp (-2 * Real.pi * Complex.I / 3) =
      -(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  have hmul :
      Complex.exp (-2 * Real.pi * Complex.I / 3) *
          Complex.exp (2 * Real.pi * Complex.I / 3) = 1 := by
    rw [← Complex.exp_add,
      show -2 * Real.pi * Complex.I / 3 + 2 * Real.pi * Complex.I / 3 = 0 by ring,
      Complex.exp_zero]
  rw [exp_two_pi_I_div_three_j] at hmul
  have hsq :
      (-(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
          (-(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I) =
        1 := by
    calc (-(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
          (-(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I)
        = (1 / 4 : ℂ) - (Real.sqrt 3 : ℂ) ^ 2 / 4 * Complex.I ^ 2 := by ring
      _ = (1 / 4 : ℂ) - 3 / 4 * (-1) := by rw [sqrt_three_sq_complex_j, Complex.I_sq]
      _ = 1 := by norm_num
  have hne : -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact one_ne_zero hmul.symm
  exact mul_right_cancel₀ hne (hmul.trans hsq.symm)

private lemma exp_four_pi_I_div_three_j :
    Complex.exp (4 * Real.pi * Complex.I / 3) =
      -(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  have harg :
      4 * Real.pi * Complex.I / 3 = 2 * Real.pi * Complex.I + (-2 * Real.pi * Complex.I / 3) := by
    ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, exp_neg_two_pi_I_div_three_j]

/-- Two-parameter order-2 Jacobi theta identity (intermediate equation in the proof of Lemma 4(1),
valid for all `w₁, w₂, x : ℂ` with `0 < (w₁ + w₂).im`):
`2 θ((w₁ - w₂) / 8 + x, (w₁ + w₂) / 2) - 2 θ((w₁ - w₂) / 16 + (x + 1) / 2, (w₁ + w₂) / 8) =`
`e^{π i (w₁ / 4 + x)} θ((3 w₁ + w₂) / 8 + x, (w₁ + w₂) / 2) +`
`e^{π i (w₂ / 4 - x)} θ(-(w₁ + 3 w₂) / 8 + x, (w₁ + w₂) / 2)`. -/
theorem jacobiTheta_identity_one_twoVar {w₁ w₂ : ℂ} (hw : 0 < (w₁ + w₂).im) (x : ℂ) :
    2 * jacobiTheta₂ ((w₁ - w₂) / 8 + x) ((w₁ + w₂) / 2) -
        2 * jacobiTheta₂ ((w₁ - w₂) / 16 + (x + 1) / 2) ((w₁ + w₂) / 8) =
      Complex.exp (Real.pi * Complex.I * (w₁ / 4 + x)) *
          jacobiTheta₂ ((3 * w₁ + w₂) / 8 + x) ((w₁ + w₂) / 2) +
        Complex.exp (Real.pi * Complex.I * (w₂ / 4 - x)) *
          jacobiTheta₂ (-(w₁ + 3 * w₂) / 8 + x) ((w₁ + w₂) / 2) := by
  have hτ : 0 < ((w₁ + w₂) / 2).im := by
    rw [show (w₁ + w₂) / 2 = (w₁ + w₂) / ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
    linarith
  have hτ8 : 0 < ((w₁ + w₂) / 8).im := by
    rw [show (w₁ + w₂) / 8 = (w₁ + w₂) / ((8 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
    linarith
  let z' : ℂ := (w₁ - w₂) / 16 + (x + 1) / 2
  let τ' : ℂ := (w₁ + w₂) / 8
  have hs : Summable (jacobiTheta₂_term · z' τ') := (summable_jacobiTheta₂_term_iff _ _).mpr hτ8
  have hsplit := TauCeti.tsum_int_eq_sum_fin_tsum hs 2
  rw [Fin.sum_univ_two] at hsplit
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one] at hsplit
  have hθ_sub :
      jacobiTheta₂ z' τ' =
        (∑' q : ℤ, jacobiTheta₂_term (q * 2) z' τ') +
          (∑' q : ℤ, jacobiTheta₂_term (q * 2 + 1) z' τ') := by
    rw [← (hasSum_jacobiTheta₂_term _ hτ8).tsum_eq]
    simpa using hsplit
  have hS0 :
      (∑' q : ℤ, jacobiTheta₂_term (q * 2) z' τ') =
        jacobiTheta₂ ((w₁ - w₂) / 8 + x) ((w₁ + w₂) / 2) := by
    rw [← (hasSum_jacobiTheta₂_term _ hτ).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp only [jacobiTheta₂_term, z', τ']
    have harg :
        2 * Real.pi * Complex.I * ((q * 2 : ℤ) : ℂ) * ((w₁ - w₂) / 16 + (x + 1) / 2) +
            Real.pi * Complex.I * ((q * 2 : ℤ) : ℂ) ^ 2 * ((w₁ + w₂) / 8) =
          (2 * Real.pi * Complex.I * q * ((w₁ - w₂) / 8 + x) +
              Real.pi * Complex.I * q ^ 2 * ((w₁ + w₂) / 2)) +
            q * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hS1_first :
      Complex.exp (Real.pi * Complex.I * (w₁ / 4 + x)) *
          jacobiTheta₂ ((3 * w₁ + w₂) / 8 + x) ((w₁ + w₂) / 2) =
        -(∑' q : ℤ, jacobiTheta₂_term (q * 2 + 1) z' τ') := by
    rw [← (hasSum_jacobiTheta₂_term _ hτ).tsum_eq, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun q ↦ ?_
    simp only [jacobiTheta₂_term, z', τ']
    rw [← Complex.exp_add]
    have harg :
        Real.pi * Complex.I * (w₁ / 4 + x) +
            (2 * Real.pi * Complex.I * q * ((3 * w₁ + w₂) / 8 + x) +
              Real.pi * Complex.I * q ^ 2 * ((w₁ + w₂) / 2)) =
          Real.pi * Complex.I +
            (2 * Real.pi * Complex.I * ((q * 2 + 1 : ℤ) : ℂ) * ((w₁ - w₂) / 16 + (x + 1) / 2) +
              Real.pi * Complex.I * ((q * 2 + 1 : ℤ) : ℂ) ^ 2 * ((w₁ + w₂) / 8)) +
            ((-q - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, neg_one_mul]
  have hS1_second :
      Complex.exp (Real.pi * Complex.I * (w₂ / 4 - x)) *
          jacobiTheta₂ (-(w₁ + 3 * w₂) / 8 + x) ((w₁ + w₂) / 2) =
        -(∑' q : ℤ, jacobiTheta₂_term (q * 2 + 1) z' τ') := by
    rw [← (hasSum_jacobiTheta₂_term _ hτ).tsum_eq, ← tsum_mul_left, ← tsum_neg]
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq
      (fun q ↦ -jacobiTheta₂_term (q * 2 + 1) z' τ')]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.subRight_apply, jacobiTheta₂_term, z', τ']
    rw [← Complex.exp_add]
    have harg :
        Real.pi * Complex.I * (w₂ / 4 - x) +
            (2 * Real.pi * Complex.I * m * (-(w₁ + 3 * w₂) / 8 + x) +
              Real.pi * Complex.I * m ^ 2 * ((w₁ + w₂) / 2)) =
          Real.pi * Complex.I +
            (2 * Real.pi * Complex.I * (((m - 1 : ℤ) * 2 + 1 : ℤ) : ℂ) *
                ((w₁ - w₂) / 16 + (x + 1) / 2) +
              Real.pi * Complex.I * (((m - 1 : ℤ) * 2 + 1 : ℤ) : ℂ) ^ 2 * ((w₁ + w₂) / 8)) +
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, neg_one_mul]
  change 2 * jacobiTheta₂ ((w₁ - w₂) / 8 + x) ((w₁ + w₂) / 2) - 2 * jacobiTheta₂ z' τ' = _
  rw [hθ_sub, hS0, hS1_first, hS1_second]
  ring

/-- Complex-parameter order-2 Jacobi theta identity (valid for all `w, x : ℂ` and
`τ : UpperHalfPlane`, without branch-cut restrictions):
`2 θ((w - τ) / 4 + x, τ) - 2 θ((w - τ) / 8 + (x + 1) / 2, τ / 4) =`
`e^{π i (w / 4 + x)} θ((w + τ) / 4 + x, τ) +`
`e^{π i ((2 τ - w) / 4 - x)} θ((w - 3 τ) / 4 + x, τ)`. -/
theorem jacobiTheta_identity_one_complex (w : ℂ) (τ : UpperHalfPlane) (x : ℂ) :
    2 * jacobiTheta₂ ((w - τ) / 4 + x) τ -
        2 * jacobiTheta₂ ((w - τ) / 8 + (x + 1) / 2) ((τ : ℂ) / 4) =
      Complex.exp (Real.pi * Complex.I * (w / 4 + x)) * jacobiTheta₂ ((w + τ) / 4 + x) τ +
        Complex.exp (Real.pi * Complex.I * ((2 * τ - w) / 4 - x)) *
          jacobiTheta₂ ((w - 3 * τ) / 4 + x) τ := by
  have hw : 0 < (w + (2 * (τ : ℂ) - w)).im := by
    rw [add_sub_cancel, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
    have hτim : (0 : ℝ) < (τ : ℂ).im := τ.im_pos
    linarith
  have h := jacobiTheta_identity_one_twoVar hw x
  have h1 : (w - (2 * (τ : ℂ) - w)) / 8 + x = (w - τ) / 4 + x := by ring
  have h2 : (w + (2 * (τ : ℂ) - w)) / 2 = τ := by ring
  have h3 : (w - (2 * (τ : ℂ) - w)) / 16 + (x + 1) / 2 = (w - τ) / 8 + (x + 1) / 2 := by ring
  have h4 : (w + (2 * (τ : ℂ) - w)) / 8 = (τ : ℂ) / 4 := by ring
  have h5 : (3 * w + (2 * (τ : ℂ) - w)) / 8 + x = (w + τ) / 4 + x := by ring
  have h6 : -(w + 3 * (2 * (τ : ℂ) - w)) / 8 + x = (w - 3 * τ) / 4 + x := by ring
  rwa [h1, h2, h3, h4, h5, h6] at h

/-- Function-parameter order-2 Jacobi theta identity for any `f : UpperHalfPlane → UpperHalfPlane`.
-/
theorem jacobiTheta_identity_one (f : UpperHalfPlane → UpperHalfPlane) (τ : UpperHalfPlane)
    (x : ℂ) :
    2 * jacobiTheta₂ ((f τ - τ) / 4 + x) τ -
        2 * jacobiTheta₂ ((f τ - τ) / 8 + (x + 1) / 2) ((τ : ℂ) / 4) =
      Complex.exp (Real.pi * Complex.I * (f τ / 4 + x)) * jacobiTheta₂ ((f τ + τ) / 4 + x) τ +
        Complex.exp (Real.pi * Complex.I * ((2 * τ - f τ) / 4 - x)) *
          jacobiTheta₂ ((f τ - 3 * τ) / 4 + x) τ :=
  jacobiTheta_identity_one_complex (f τ) τ x

/-- Complex-parameter order-3 Jacobi theta identity (valid for all `w, x : ℂ` and
`τ : UpperHalfPlane`, without branch-cut restrictions):
`(2 √3 / (1 + √3)) θ((w - τ) / 6 + x, τ) -`
`√3 (e^{(π i / 3) (w / 3 + 2 x)} θ((w + τ) / 6 + x, τ) +`
`e^{(π i / 3) ((2 τ - w) / 3 - 2 x)} θ((w - 3 τ) / 6 + x, τ)) =`
`θ((w - τ) / 18 + (x + 1) / 3, τ / 9) + θ((w - τ) / 18 + (x - 1) / 3, τ / 9) -`
`(2 / (1 + √3)) θ((w - τ) / 18 + x / 3, τ / 9)`. -/
theorem jacobiTheta_identity_two_complex (w : ℂ) (τ : UpperHalfPlane) (x : ℂ) :
    (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) * jacobiTheta₂ ((w - τ) / 6 + x) τ -
        (Real.sqrt 3 : ℂ) *
          (Complex.exp (Real.pi * Complex.I / 3 * (w / 3 + 2 * x)) *
              jacobiTheta₂ ((w + τ) / 6 + x) τ +
            Complex.exp (Real.pi * Complex.I / 3 * ((2 * τ - w) / 3 - 2 * x)) *
              jacobiTheta₂ ((w - 3 * τ) / 6 + x) τ) =
      jacobiTheta₂ ((w - τ) / 18 + (x + 1) / 3) ((τ : ℂ) / 9) +
        jacobiTheta₂ ((w - τ) / 18 + (x - 1) / 3) ((τ : ℂ) / 9) -
        (2 / (1 + Real.sqrt 3) : ℂ) * jacobiTheta₂ ((w - τ) / 18 + x / 3) ((τ : ℂ) / 9) := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have hτ9 : 0 < ((τ : ℂ) / 9).im := by
    rw [show (τ : ℂ) / 9 = (τ : ℂ) / ((9 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
    linarith
  let z₀ : ℂ := (w - τ) / 18 + x / 3
  have hs0 : Summable (jacobiTheta₂_term · z₀ ((τ : ℂ) / 9)) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr hτ9
  have hsp : Summable (jacobiTheta₂_term · ((w - τ) / 18 + (x + 1) / 3) ((τ : ℂ) / 9)) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr hτ9
  have hsm : Summable (jacobiTheta₂_term · ((w - τ) / 18 + (x - 1) / 3) ((τ : ℂ) / 9)) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr hτ9
  let T₀ : ℂ := ∑' q : ℤ, jacobiTheta₂_term (q * 3 + 0) z₀ ((τ : ℂ) / 9)
  let T₁ : ℂ := ∑' q : ℤ, jacobiTheta₂_term (q * 3 + 1) z₀ ((τ : ℂ) / 9)
  let T₂ : ℂ := ∑' q : ℤ, jacobiTheta₂_term (q * 3 + 2) z₀ ((τ : ℂ) / 9)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  let ω' : ℂ := Complex.exp (-2 * Real.pi * Complex.I / 3)
  have hω_val : ω = -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I := exp_two_pi_I_div_three_j
  have hω'_val : ω' = -(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I :=
    exp_neg_two_pi_I_div_three_j
  have hsplit0 : jacobiTheta₂ z₀ ((τ : ℂ) / 9) = T₀ + T₁ + T₂ := by
    rw [← (hasSum_jacobiTheta₂_term _ hτ9).tsum_eq, TauCeti.tsum_int_eq_sum_fin_tsum hs0 3,
      Fin.sum_univ_three]
    dsimp [T₀, T₁, T₂]
  have hterm_p (r : ℕ) (q : ℤ) :
      jacobiTheta₂_term (q * 3 + r) ((w - τ) / 18 + (x + 1) / 3) ((τ : ℂ) / 9) =
        Complex.exp (2 * Real.pi * Complex.I * r / 3) *
          jacobiTheta₂_term (q * 3 + r) z₀ ((τ : ℂ) / 9) := by
    simp only [jacobiTheta₂_term, z₀]
    rw [← Complex.exp_add]
    have harg :
        2 * Real.pi * Complex.I * ((q * 3 + r : ℤ) : ℂ) * ((w - τ) / 18 + (x + 1) / 3) +
            Real.pi * Complex.I * ((q * 3 + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 9) =
          (2 * Real.pi * Complex.I * r / 3 +
            (2 * Real.pi * Complex.I * ((q * 3 + r : ℤ) : ℂ) * ((w - τ) / 18 + x / 3) +
              Real.pi * Complex.I * ((q * 3 + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 9))) +
            q * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hterm_m (r : ℕ) (q : ℤ) :
      jacobiTheta₂_term (q * 3 + r) ((w - τ) / 18 + (x - 1) / 3) ((τ : ℂ) / 9) =
        Complex.exp (-2 * Real.pi * Complex.I * r / 3) *
          jacobiTheta₂_term (q * 3 + r) z₀ ((τ : ℂ) / 9) := by
    simp only [jacobiTheta₂_term, z₀]
    rw [← Complex.exp_add]
    have harg :
        2 * Real.pi * Complex.I * ((q * 3 + r : ℤ) : ℂ) * ((w - τ) / 18 + (x - 1) / 3) +
            Real.pi * Complex.I * ((q * 3 + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 9) =
          (-2 * Real.pi * Complex.I * r / 3 +
            (2 * Real.pi * Complex.I * ((q * 3 + r : ℤ) : ℂ) * ((w - τ) / 18 + x / 3) +
              Real.pi * Complex.I * ((q * 3 + r : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 9))) +
            ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsplit_p :
      jacobiTheta₂ ((w - τ) / 18 + (x + 1) / 3) ((τ : ℂ) / 9) =
        T₀ + ω * T₁ + ω' * T₂ := by
    rw [← (hasSum_jacobiTheta₂_term _ hτ9).tsum_eq, TauCeti.tsum_int_eq_sum_fin_tsum hsp 3,
      Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have hp0 : (∑' q : ℤ, jacobiTheta₂_term (q * 3 + (0 : ℕ)) ((w - τ) / 18 + (x + 1) / 3)
        ((τ : ℂ) / 9)) = T₀ := by
      rw [tsum_congr (hterm_p 0)]
      simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul, T₀]
    have hp1 : (∑' q : ℤ, jacobiTheta₂_term (q * 3 + (1 : ℕ)) ((w - τ) / 18 + (x + 1) / 3)
        ((τ : ℂ) / 9)) = ω * T₁ := by
      rw [tsum_congr (hterm_p 1)]
      simp only [Nat.cast_one, mul_one, tsum_mul_left, ω, T₁]
    have hp2 : (∑' q : ℤ, jacobiTheta₂_term (q * 3 + (2 : ℕ)) ((w - τ) / 18 + (x + 1) / 3)
        ((τ : ℂ) / 9)) = ω' * T₂ := by
      rw [tsum_congr (hterm_p 2)]
      simp only [Nat.cast_ofNat, tsum_mul_left, T₂]
      have h2 : Complex.exp (2 * Real.pi * Complex.I * 2 / 3) = ω' := by
        rw [show (2 * Real.pi * Complex.I * 2 / 3 : ℂ) = 4 * Real.pi * Complex.I / 3 by ring,
          exp_four_pi_I_div_three_j, hω'_val]
      rw [h2]
    dsimp only [Nat.cast_ofNat] at hp0 hp1 hp2 ⊢
    rw [hp0, hp1, hp2]
  have hsplit_m :
      jacobiTheta₂ ((w - τ) / 18 + (x - 1) / 3) ((τ : ℂ) / 9) =
        T₀ + ω' * T₁ + ω * T₂ := by
    rw [← (hasSum_jacobiTheta₂_term _ hτ9).tsum_eq, TauCeti.tsum_int_eq_sum_fin_tsum hsm 3,
      Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have hm0 : (∑' q : ℤ, jacobiTheta₂_term (q * 3 + (0 : ℕ)) ((w - τ) / 18 + (x - 1) / 3)
        ((τ : ℂ) / 9)) = T₀ := by
      rw [tsum_congr (hterm_m 0)]
      simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul, T₀]
    have hm1 : (∑' q : ℤ, jacobiTheta₂_term (q * 3 + (1 : ℕ)) ((w - τ) / 18 + (x - 1) / 3)
        ((τ : ℂ) / 9)) = ω' * T₁ := by
      rw [tsum_congr (hterm_m 1)]
      simp only [Nat.cast_one, mul_one, tsum_mul_left, ω', T₁]
    have hm2 : (∑' q : ℤ, jacobiTheta₂_term (q * 3 + (2 : ℕ)) ((w - τ) / 18 + (x - 1) / 3)
        ((τ : ℂ) / 9)) = ω * T₂ := by
      rw [tsum_congr (hterm_m 2)]
      simp only [Nat.cast_ofNat, tsum_mul_left, T₂]
      have h2 : Complex.exp (-2 * Real.pi * Complex.I * 2 / 3) = ω := by
        rw [show (-2 * Real.pi * Complex.I * 2 / 3 : ℂ) =
            -2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I / 3 by ring,
          Complex.exp_add, show (-2 * Real.pi * Complex.I : ℂ) = -(2 * Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]
      rw [h2]
    dsimp only [Nat.cast_ofNat] at hm0 hm1 hm2 ⊢
    rw [hm0, hm1, hm2]
  have hT0 : T₀ = jacobiTheta₂ ((w - τ) / 6 + x) τ := by
    rw [← (hasSum_jacobiTheta₂_term _ hτ).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp only [jacobiTheta₂_term, z₀]
    congr 1
    push_cast
    ring
  have hT1 :
      T₁ = Complex.exp (Real.pi * Complex.I / 3 * (w / 3 + 2 * x)) *
        jacobiTheta₂ ((w + τ) / 6 + x) τ := by
    rw [← (hasSum_jacobiTheta₂_term _ hτ).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    simp only [jacobiTheta₂_term, z₀]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hT2 :
      T₂ = Complex.exp (Real.pi * Complex.I / 3 * ((2 * τ - w) / 3 - 2 * x)) *
        jacobiTheta₂ ((w - 3 * τ) / 6 + x) τ := by
    rw [← (hasSum_jacobiTheta₂_term _ hτ).tsum_eq, ← tsum_mul_left]
    dsimp [T₂]
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp only [Equiv.subRight_apply, jacobiTheta₂_term, z₀]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hz0_eq : (w - τ) / 18 + x / 3 = z₀ := rfl
  rw [hz0_eq, hsplit0, hsplit_p, hsplit_m, hT0, hT1, hT2]
  have hω_sum : ω + ω' = -1 := by rw [hω_val, hω'_val]; ring
  have hd : (1 + (Real.sqrt 3 : ℂ)) ≠ 0 := one_add_sqrt_three_ne_zero_j
  have h3sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt_three_sq_complex_j
  have hc0 :
      (1 : ℂ) + 1 - (2 / (1 + Real.sqrt 3) : ℂ) = 2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3) := by
    field_simp [hd]
    ring
  have hc1 :
      ω + ω' - (2 / (1 + Real.sqrt 3) : ℂ) = -(Real.sqrt 3 : ℂ) := by
    rw [hω_sum]
    field_simp [hd]
    calc -(1 + (Real.sqrt 3 : ℂ)) - 2
        = -((Real.sqrt 3 : ℂ) ^ 2) - (Real.sqrt 3 : ℂ) := by rw [h3sq]; ring
      _ = -((Real.sqrt 3 : ℂ) * (1 + (Real.sqrt 3 : ℂ))) := by ring
  calc
    (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) * jacobiTheta₂ ((w - τ) / 6 + x) τ -
        (Real.sqrt 3 : ℂ) *
          (Complex.exp (Real.pi * Complex.I / 3 * (w / 3 + 2 * x)) *
              jacobiTheta₂ ((w + τ) / 6 + x) τ +
            Complex.exp (Real.pi * Complex.I / 3 * ((2 * τ - w) / 3 - 2 * x)) *
              jacobiTheta₂ ((w - 3 * τ) / 6 + x) τ)
      = (1 + 1 - (2 / (1 + Real.sqrt 3) : ℂ)) * jacobiTheta₂ ((w - τ) / 6 + x) τ +
          (ω + ω' - (2 / (1 + Real.sqrt 3) : ℂ)) *
            (Complex.exp (Real.pi * Complex.I / 3 * (w / 3 + 2 * x)) *
              jacobiTheta₂ ((w + τ) / 6 + x) τ) +
          (ω + ω' - (2 / (1 + Real.sqrt 3) : ℂ)) *
            (Complex.exp (Real.pi * Complex.I / 3 * ((2 * τ - w) / 3 - 2 * x)) *
              jacobiTheta₂ ((w - 3 * τ) / 6 + x) τ) := by
        rw [hc0, hc1]; ring
    _ = _ := by ring

/-- Function-parameter order-3 Jacobi theta identity for any `f : UpperHalfPlane → UpperHalfPlane`.
-/
theorem jacobiTheta_identity_two (f : UpperHalfPlane → UpperHalfPlane) (τ : UpperHalfPlane)
    (x : ℂ) :
    (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) * jacobiTheta₂ ((f τ - τ) / 6 + x) τ -
        (Real.sqrt 3 : ℂ) *
          (Complex.exp (Real.pi * Complex.I / 3 * (f τ / 3 + 2 * x)) *
              jacobiTheta₂ ((f τ + τ) / 6 + x) τ +
            Complex.exp (Real.pi * Complex.I / 3 * ((2 * τ - f τ) / 3 - 2 * x)) *
              jacobiTheta₂ ((f τ - 3 * τ) / 6 + x) τ) =
      jacobiTheta₂ ((f τ - τ) / 18 + (x + 1) / 3) ((τ : ℂ) / 9) +
        jacobiTheta₂ ((f τ - τ) / 18 + (x - 1) / 3) ((τ : ℂ) / 9) -
        (2 / (1 + Real.sqrt 3) : ℂ) * jacobiTheta₂ ((f τ - τ) / 18 + x / 3) ((τ : ℂ) / 9) :=
  jacobiTheta_identity_two_complex (f τ) τ x

/-- Concrete specialization witness for Lemma 4 at `f := id`, `τ = UpperHalfPlane.I`, `x = 0`,
showing that `jacobiTheta₂ 0 UpperHalfPlane.I ≠ 0` and both identities hold on genuine upper
half-plane points. -/
theorem jacobiTheta_identities_witness :
    2 * jacobiTheta₂ 0 UpperHalfPlane.I -
        2 * jacobiTheta₂ (1 / 2) ((UpperHalfPlane.I : ℂ) / 4) =
      Complex.exp (Real.pi * Complex.I * ((UpperHalfPlane.I : ℂ) / 4)) *
          jacobiTheta₂ ((UpperHalfPlane.I : ℂ) / 2) UpperHalfPlane.I +
        Complex.exp (Real.pi * Complex.I * ((UpperHalfPlane.I : ℂ) / 4)) *
          jacobiTheta₂ (-(UpperHalfPlane.I : ℂ) / 2) UpperHalfPlane.I ∧
      (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) * jacobiTheta₂ 0 UpperHalfPlane.I -
          (Real.sqrt 3 : ℂ) *
            (Complex.exp (Real.pi * Complex.I / 3 * ((UpperHalfPlane.I : ℂ) / 3)) *
                jacobiTheta₂ ((UpperHalfPlane.I : ℂ) / 3) UpperHalfPlane.I +
              Complex.exp (Real.pi * Complex.I / 3 * ((UpperHalfPlane.I : ℂ) / 3)) *
                jacobiTheta₂ (-(UpperHalfPlane.I : ℂ) / 3) UpperHalfPlane.I) =
        jacobiTheta₂ (1 / 3) ((UpperHalfPlane.I : ℂ) / 9) +
          jacobiTheta₂ (-(1 / 3 : ℂ)) ((UpperHalfPlane.I : ℂ) / 9) -
          (2 / (1 + Real.sqrt 3) : ℂ) * jacobiTheta₂ 0 ((UpperHalfPlane.I : ℂ) / 9) := by
  have h1 := jacobiTheta_identity_one id UpperHalfPlane.I 0
  have h2 := jacobiTheta_identity_two id UpperHalfPlane.I 0
  simp only [id_eq, sub_self, zero_div, add_zero, zero_add, sub_zero, mul_zero] at h1 h2
  have ha1 : (2 * (UpperHalfPlane.I : ℂ) - UpperHalfPlane.I) / 4 = (UpperHalfPlane.I : ℂ) / 4 := by
    ring
  have ha2 : ((UpperHalfPlane.I : ℂ) + UpperHalfPlane.I) / 4 = (UpperHalfPlane.I : ℂ) / 2 := by
    ring
  have ha3 : ((UpperHalfPlane.I : ℂ) - 3 * UpperHalfPlane.I) / 4 = -(UpperHalfPlane.I : ℂ) / 2 := by
    ring
  have hb1 : (2 * (UpperHalfPlane.I : ℂ) - UpperHalfPlane.I) / 3 = (UpperHalfPlane.I : ℂ) / 3 := by
    ring
  have hb2 : ((UpperHalfPlane.I : ℂ) + UpperHalfPlane.I) / 6 = (UpperHalfPlane.I : ℂ) / 3 := by
    ring
  have hb3 : ((UpperHalfPlane.I : ℂ) - 3 * UpperHalfPlane.I) / 6 = -(UpperHalfPlane.I : ℂ) / 3 := by
    ring
  have hb4 : ((0 : ℂ) - 1) / 3 = -(1 / 3 : ℂ) := by ring
  rw [ha1, ha2, ha3] at h1
  rw [hb1, hb2, hb3, hb4] at h2
  exact ⟨h1, h2⟩

end Papers.arxiv_2301_08879
