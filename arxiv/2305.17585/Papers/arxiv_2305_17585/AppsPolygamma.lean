module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma

import Papers.arxiv_2305_17585.AppsDieckmann
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8.2 (Part 2): Specializations of the Base-3 Polygamma Power Series

Formalization of the specializations in Section 8.2 (`main.tex:1331–1369`) of C. Vignat and
M. Milgram, *A curious multisection identity by index factorization* (`arXiv:2305.17585`), under
standard Lean axioms.

## Main declarations and source correspondence

- `\eqref{Lk2}` (`main.tex:1331–1335`): `hasSum_polygamma_baseThree_k2`,
  `hasSum_polygamma_baseThree_k2_real`.
- `\eqref{Lk3}` (`main.tex:1338–1342`): `hasSum_polygamma_baseThree_k3`.
- `\eqref{Leven}` (`main.tex:1344–1348`): `hasSum_polygamma_baseThree_even` (repaired with
  `(-1)^(k*p)` and `(-1)^(k+1) * x^(2*k)`), `hasSum_polygamma_baseThree_even_plus` (the
  `\eqref{Ex5b4}` companion for `a(m) = 1 + x^(2*k) / m^(2*k)`), and
  `eq_Leven_literal_counterexample` (refuting literal `\eqref{Leven}` at `k = 2, x = 1/2`).
- `\eqref{Lodd}` (`main.tex:1356–1359`): `hasSum_polygamma_baseThree_odd`.
- `\eqref{Lodd2aR}` (`main.tex:1362–1367`): `hasSum_polygamma_baseThree_sinh`,
  `hasSum_polygamma_baseThree_sinh_real`, and `re_log_neg_I_mul_gamma_eq_half_log_sinh`
  (the `k = 0` real-part specialization matching the RHS of `\eqref{Lodd2aR}`).

## Formalization Notes

In `\eqref{Leven}` (`main.tex:1345–1348`), the sign factors under `x ↦ i x` and `k ↦ 2k` are
written as `(-1)^p` and `+x^{2k}` instead of `(-1)^{kp}` and `(-1)^{k+1} x^{2k}`;
`eq_Leven_literal_counterexample` refutes the literal equality at `k = 2, x = 1/2`, while
`hasSum_polygamma_baseThree_even` proves the repaired identity and
`hasSum_polygamma_baseThree_even_plus` proves the `\eqref{Ex5b4}` companion.
-/

public section

namespace Papers.arxiv_2305_17585

open PaperLib

/-! ### Private Helpers -/

section Helpers

private lemma ofReal_polygamma_pair (n : ℕ) :
    ((Real.polygamma n (2 / 3) + Real.polygamma n (1 / 3) : ℝ) : ℂ) =
      Complex.polygamma n (2 / 3 : ℂ) + Complex.polygamma n (1 / 3 : ℂ) := by
  rw [Complex.ofReal_add, Real.ofReal_polygamma_of_pos n (by norm_num),
    Real.ofReal_polygamma_of_pos n (by norm_num)]; push_cast; rfl

private lemma exp_two_pi_I_div_three :
    Complex.exp (2 * Complex.I * (Real.pi : ℂ) / 3) = -1 / 2 + Complex.I * Real.sqrt 3 / 2 ∧
    Complex.exp (4 * Complex.I * (Real.pi : ℂ) / 3) = -1 / 2 - Complex.I * Real.sqrt 3 / 2 := by
  constructor
  · rw [show 2 * Complex.I * (Real.pi : ℂ) / 3 = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  · rw [show 4 * Complex.I * (Real.pi : ℂ) / 3 = ((Real.pi / 3 + Real.pi : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring

private lemma neg_sq_mul_gamma_neg_mul_gamma {x : ℂ} (hx0 : x ≠ 0) :
    -x ^ 2 * (Complex.Gamma (-x) * Complex.Gamma x) =
      x * (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * x) := by
  have href := Complex.gamma_one_add_mul_gamma_one_sub hx0
  rw [show (1 : ℂ) + x = x + 1 by ring, Complex.Gamma_add_one x hx0,
    show (1 : ℂ) - x = -x + 1 by ring, Complex.Gamma_add_one (-x) (neg_ne_zero.mpr hx0)] at href
  calc -x ^ 2 * (Complex.Gamma (-x) * Complex.Gamma x)
      = (x * Complex.Gamma x) * (-x * Complex.Gamma (-x)) := by ring
    _ = x * (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * x) := by rw [href]; ring

private lemma sq_mul_gamma_neg_I_mul_gamma_I {x : ℂ} (hx0 : x ≠ 0) :
    x ^ 2 * (Complex.Gamma (-Complex.I * x) * Complex.Gamma (Complex.I * x)) =
      x * (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * x) := by
  have hIx0 : Complex.I * x ≠ 0 := mul_ne_zero Complex.I_ne_zero hx0
  have href := Complex.gamma_one_add_I_mul_gamma_one_sub hx0
  rw [show (1 : ℂ) + Complex.I * x = Complex.I * x + 1 by ring, Complex.Gamma_add_one _ hIx0,
    show (1 : ℂ) - Complex.I * x = -Complex.I * x + 1 by ring,
    Complex.Gamma_add_one _ (by rw [neg_mul]; exact neg_ne_zero.mpr hIx0)] at href
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hlhs : x ^ 2 * (Complex.Gamma (-Complex.I * x) * Complex.Gamma (Complex.I * x)) =
      (Complex.I * x * Complex.Gamma (Complex.I * x)) *
        (-Complex.I * x * Complex.Gamma (-Complex.I * x)) := by
    linear_combination x ^ 2 * Complex.Gamma (-Complex.I * x) * Complex.Gamma (Complex.I * x) * hI2
  rw [hlhs, href]; ring

end Helpers

/-! ### Section 8.2 (Part 2): Polygamma Specializations -/

section Sec8_2Part2

/-- Specialization `k = 2` of the base-3 polygamma series (complex form) for `x ≠ 0`, `‖x‖ < 1`. -/
theorem hasSum_polygamma_baseThree_k2 {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    HasSum (fun p : ℕ ↦
      x ^ (2 * (p + 1)) *
        (Complex.polygamma (2 * (p + 1) - 1) (2 / 3 : ℂ) +
          Complex.polygamma (2 * (p + 1) - 1) (1 / 3 : ℂ)) /
        (((3 : ℂ) ^ (2 * (p + 1)) - 1) * Complex.Gamma (((2 * (p + 1) : ℕ) : ℂ) + 1)))
      ((1 / 2 : ℂ) * Complex.log (x * (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * x))) := by
  have h := hasSum_polygamma_baseThree (k := 2) (by decide) hx0 hx
  have hrhs : -x ^ 2 * ∏ j ∈ Finset.range 2,
      Complex.Gamma (-x * Complex.exp
        (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (2 : ℕ))) =
      x * (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * x) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, Nat.cast_one,
      Nat.cast_ofNat]
    rw [show 2 * Complex.I * (Real.pi : ℂ) / 2 = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I, mul_neg_one, neg_neg]
    exact neg_sq_mul_gamma_neg_mul_gamma hx0
  rw [hrhs] at h; simp only [Nat.cast_ofNat] at h
  refine h.congr_fun fun p ↦ ?_
  rw [show (-x) ^ (2 * (p + 1)) = x ^ (2 * (p + 1)) by rw [pow_mul, neg_sq, ← pow_mul], mul_comm]

/-- Specialization `k = 2` of the base-3 polygamma series (real form) for `x : ℝ` with `x ≠ 0`
and `|x| < 1`. -/
theorem hasSum_polygamma_baseThree_k2_real {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum (fun p : ℕ ↦
      x ^ (2 * (p + 1)) *
        (Real.polygamma (2 * (p + 1) - 1) (2 / 3) +
          Real.polygamma (2 * (p + 1) - 1) (1 / 3)) /
        (((3 : ℝ) ^ (2 * (p + 1)) - 1) * Real.Gamma ((2 * (p + 1) : ℝ) + 1)))
      ((1 / 2 : ℝ) * Real.log (x * Real.pi / Real.sin (Real.pi * x))) := by
  have hC := hasSum_polygamma_baseThree_k2 (Complex.ofReal_ne_zero.mpr hx0)
    (by rwa [Complex.norm_real])
  have hpos : 0 < x * Real.pi / Real.sin (Real.pi * x) := by
    rcases lt_or_gt_of_ne hx0 with hneg | hpos'
    · have hsin : Real.sin (Real.pi * x) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (x := -(Real.pi * x)) (by nlinarith [Real.pi_pos])
          (by nlinarith [(abs_lt.mp hx).1, Real.pi_pos])
        rw [Real.sin_neg] at this; linarith
      exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hneg Real.pi_pos) hsin
    · have hsin : 0 < Real.sin (Real.pi * x) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [(abs_lt.mp hx).2, Real.pi_pos])
      exact div_pos (by positivity) hsin
  refine Complex.hasSum_ofReal.mp ?_
  rw [Complex.ofReal_mul, Complex.ofReal_log hpos.le]; push_cast
  refine hC.congr_fun fun p ↦ ?_
  have hgam := Complex.Gamma_ofReal ((2 * (p + 1) : ℝ) + 1)
  push_cast at hgam ⊢
  rw [← Complex.ofReal_add, ofReal_polygamma_pair, ← hgam]

/-- Specialization `k = 3` of the base-3 polygamma series for real `x ≠ 0` with `|x| < 1`. -/
theorem hasSum_polygamma_baseThree_k3 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum (fun p : ℕ ↦
      (Real.polygamma (3 * (p + 1) - 1) (2 / 3) +
        Real.polygamma (3 * (p + 1) - 1) (1 / 3)) * (-1 : ℝ) ^ (p + 1) * x ^ (3 * (p + 1)) /
        (((3 : ℝ) ^ (3 * (p + 1)) - 1) * Real.Gamma ((3 * (p + 1) : ℝ) + 1)))
      ((1 / 3 : ℝ) * Real.log
        (x ^ 2 * ‖Complex.Gamma (-Complex.I * (Real.sqrt 3 : ℂ) * (x : ℂ) / 2 + (x : ℂ) / 2)‖ ^ 2 *
          Real.Gamma (1 - x))) := by
  have hC := hasSum_polygamma_baseThree (k := 3) (by decide)
    (Complex.ofReal_ne_zero.mpr hx0) (by rwa [Complex.norm_real])
  let z : ℂ := -Complex.I * (Real.sqrt 3 : ℂ) * (x : ℂ) / 2 + (x : ℂ) / 2
  have hz_ne_neg_nat : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m h ↦ by
    have him := congrArg Complex.im h
    simp only [z, Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_im,
      neg_zero, mul_zero, add_zero, neg_mul, one_mul, zero_div] at him
    exact (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)) hx0) (by linarith)
  have harg_pos : 0 < x ^ 2 * ‖Complex.Gamma z‖ ^ 2 * Real.Gamma (1 - x) :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hx0)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero hz_ne_neg_nat))))
      (Real.Gamma_pos_of_pos (by linarith [(abs_lt.mp hx).2]))
  have hrhs_eq : -((x : ℂ) ^ 3) * ∏ j ∈ Finset.range 3,
      Complex.Gamma (-(x : ℂ) * Complex.exp
        (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℕ))) =
      ((x ^ 2 * ‖Complex.Gamma z‖ ^ 2 * Real.Gamma (1 - x) : ℝ) : ℂ) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, Nat.cast_one,
      Nat.cast_ofNat]
    have ⟨he1, he2⟩ := exp_two_pi_I_div_three
    rw [show 2 * Complex.I * (Real.pi : ℂ) * 2 / 3 = 4 * Complex.I * (Real.pi : ℂ) / 3 by ring,
      he1, he2, show -(x : ℂ) * (-1 / 2 + Complex.I * (Real.sqrt 3 : ℂ) / 2) = z by dsimp [z]; ring,
      show -(x : ℂ) * (-1 / 2 - Complex.I * (Real.sqrt 3 : ℂ) / 2) = starRingEnd ℂ z by
        dsimp [z]; simp only [map_add, map_div₀, map_mul, map_neg, Complex.conj_I,
          Complex.conj_ofReal, map_ofNat]; ring, Complex.Gamma_conj]
    have hG1x : -(x : ℂ) * Complex.Gamma (-(x : ℂ)) = ((Real.Gamma (1 - x) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_add_one (-(x : ℂ)) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx0)),
        show -(x : ℂ) + 1 = ((1 - x : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
    calc -((x : ℂ) ^ 3) * (Complex.Gamma (-(x : ℂ)) * Complex.Gamma z *
            starRingEnd ℂ (Complex.Gamma z))
        = (x : ℂ) ^ 2 * (Complex.Gamma z * starRingEnd ℂ (Complex.Gamma z)) *
            (-(x : ℂ) * Complex.Gamma (-(x : ℂ))) := by ring
      _ = ((x ^ 2 * ‖Complex.Gamma z‖ ^ 2 * Real.Gamma (1 - x) : ℝ) : ℂ) := by
          rw [Complex.mul_conj', hG1x]; push_cast; rfl
  refine Complex.hasSum_ofReal.mp ?_
  rw [Complex.ofReal_mul, Complex.ofReal_log harg_pos.le, ← hrhs_eq]; push_cast
  refine hC.congr_fun fun p ↦ ?_
  have hgam := Complex.Gamma_ofReal ((3 * (p + 1) : ℝ) + 1)
  have hneg3 : (-(x : ℂ)) ^ (3 * (p + 1)) = (-1 : ℂ) ^ (p + 1) * (x : ℂ) ^ (3 * (p + 1)) := by
    rw [neg_eq_neg_one_mul (x : ℂ), mul_pow, pow_mul]; norm_num
  push_cast at hgam ⊢
  rw [← Complex.ofReal_add, ofReal_polygamma_pair, ← hgam, hneg3]; ring

/-- Even-degree substitution `x ↦ i x` and `k ↦ 2k` in the base-3 polygamma series: for `k ≥ 1`
and `x : ℂ` with `x ≠ 0` and `‖x‖ < 1`, the sign factors are `(-1)^(k * (p + 1))` on the LHS and
`(-1)^(k + 1) * x^(2 * k)` on the RHS. -/
theorem hasSum_polygamma_baseThree_even {k : ℕ} (hk : 1 ≤ k) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ‖x‖ < 1) :
    HasSum (fun p : ℕ ↦
      (-1 : ℂ) ^ (k * (p + 1)) * x ^ (2 * k * (p + 1)) *
        (Complex.polygamma (2 * k * (p + 1) - 1) (2 / 3 : ℂ) +
          Complex.polygamma (2 * k * (p + 1) - 1) (1 / 3 : ℂ)) /
        (Complex.Gamma (((2 * k * (p + 1) : ℕ) : ℂ) + 1) * ((3 : ℂ) ^ (2 * k * (p + 1)) - 1)))
      (Complex.log ((-1 : ℂ) ^ (k + 1) * x ^ (2 * k) *
        ∏ j ∈ Finset.range (2 * k),
          Complex.Gamma (-Complex.I * x * Complex.exp
            (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ)))) / (2 * (k : ℂ))) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := hasSum_polygamma_baseThree (k := 2 * k) (by omega)
    (mul_ne_zero Complex.I_ne_zero hx0) (by rw [norm_mul, Complex.norm_I, one_mul]; exact hx)
  have hrhs : (1 / ((2 * k : ℕ) : ℂ)) * Complex.log (-((Complex.I * x) ^ (2 * k)) *
      ∏ j ∈ Finset.range (2 * k),
        Complex.Gamma (-(Complex.I * x) * Complex.exp
          (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / ((2 * k : ℕ) : ℂ)))) =
      Complex.log ((-1 : ℂ) ^ (k + 1) * x ^ (2 * k) *
        ∏ j ∈ Finset.range (2 * k),
          Complex.Gamma (-Complex.I * x * Complex.exp
            (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ)))) / (2 * (k : ℂ)) := by
    rw [one_div_mul_eq_div, Nat.cast_mul, Nat.cast_ofNat,
      show -((Complex.I * x) ^ (2 * k)) = (-1 : ℂ) ^ (k + 1) * x ^ (2 * k) by
        rw [mul_pow, pow_mul, Complex.I_sq, pow_succ]; ring]
    congr 3; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← neg_mul Complex.I x]; congr 3; field_simp [hk0]
  rw [hrhs] at h
  refine h.congr_fun fun p ↦ ?_
  rw [show (-(Complex.I * x)) ^ (2 * k * (p + 1)) =
      (-1 : ℂ) ^ (k * (p + 1)) * x ^ (2 * k * (p + 1)) by
    rw [show -(Complex.I * x) = (-Complex.I) * x by ring, mul_pow,
      show 2 * k * (p + 1) = 2 * (k * (p + 1)) by ring, pow_mul,
      show (-Complex.I) ^ 2 = (-1 : ℂ) by rw [neg_sq, Complex.I_sq]]]
  ring

/-- Companion identity for `a(m) = 1 + x^(2k) / m^(2k)`: substituting
`x ↦ x * exp(i * π / (2k))` and `k ↦ 2k` into the base-3 polygamma series yields `(-1)^(p + 1)`
and `+x^(2k)` for every `k ≥ 1`, `x ≠ 0`, `‖x‖ < 1`. -/
theorem hasSum_polygamma_baseThree_even_plus {k : ℕ} (hk : 1 ≤ k) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ‖x‖ < 1) :
    HasSum (fun p : ℕ ↦
      (-1 : ℂ) ^ (p + 1) * x ^ (2 * k * (p + 1)) *
        (Complex.polygamma (2 * k * (p + 1) - 1) (2 / 3 : ℂ) +
          Complex.polygamma (2 * k * (p + 1) - 1) (1 / 3 : ℂ)) /
        (Complex.Gamma (((2 * k * (p + 1) : ℕ) : ℂ) + 1) * ((3 : ℂ) ^ (2 * k * (p + 1)) - 1)))
      (Complex.log (x ^ (2 * k) *
        ∏ j ∈ Finset.range (2 * k),
          Complex.Gamma (-x * Complex.exp
            (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (2 * (k : ℂ))))) / (2 * (k : ℂ))) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let y : ℂ := x * Complex.exp (Complex.I * (Real.pi : ℂ) / (2 * (k : ℂ)))
  have hy_norm : ‖y‖ < 1 := by
    dsimp only [y]
    rw [norm_mul, show Complex.I * (Real.pi : ℂ) / (2 * (k : ℂ)) =
        ((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hx
  have h := hasSum_polygamma_baseThree (k := 2 * k) (by omega)
    (mul_ne_zero hx0 (Complex.exp_ne_zero _)) hy_norm
  have hypow2k : y ^ (2 * k) = -x ^ (2 * k) := by
    dsimp only [y]
    rw [mul_pow, ← Complex.exp_nat_mul,
      show ((2 * k : ℕ) : ℂ) * (Complex.I * (Real.pi : ℂ) / (2 * (k : ℂ))) =
        (Real.pi : ℂ) * Complex.I by push_cast; field_simp [hk0], Complex.exp_pi_mul_I]; ring
  have hrhs : (1 / ((2 * k : ℕ) : ℂ)) * Complex.log (-(y ^ (2 * k)) *
      ∏ j ∈ Finset.range (2 * k),
        Complex.Gamma (-y * Complex.exp
          (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / ((2 * k : ℕ) : ℂ)))) =
      Complex.log (x ^ (2 * k) *
        ∏ j ∈ Finset.range (2 * k),
          Complex.Gamma (-x * Complex.exp
            (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (2 * (k : ℂ))))) / (2 * (k : ℂ)) := by
    rw [one_div_mul_eq_div, Nat.cast_mul, Nat.cast_ofNat, hypow2k, neg_neg]
    congr 3; refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; dsimp only [y]; rw [neg_mul, mul_assoc, ← Complex.exp_add, ← neg_mul]
    congr 2; field_simp [hk0]; ring
  rw [hrhs] at h
  refine h.congr_fun fun p ↦ ?_
  rw [show (-y) ^ (2 * k * (p + 1)) = (-1 : ℂ) ^ (p + 1) * x ^ (2 * k * (p + 1)) by
    rw [pow_mul, neg_eq_neg_one_mul y, mul_pow,
      show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul, hypow2k,
      neg_eq_neg_one_mul (x ^ (2 * k)), mul_pow, ← pow_mul]]; ring

/-- Counterexample refuting the literal even-degree polygamma identity at `k = 2, x = 1/2`:
the literal RHS logarithm argument is strictly negative real (so its principal logarithm has
imaginary part `π / 4 ≠ 0` while the literal LHS sum is real). -/
theorem eq_Leven_literal_counterexample :
    let x : ℝ := 1 / 2
    let rhsArg : ℂ := (x : ℂ) ^ 4 *
      ∏ j ∈ Finset.range 4,
        Complex.Gamma (-Complex.I * (x : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / 2))
    let lhs : ℂ := ∑' p : ℕ,
      (-1 : ℂ) ^ (p + 1) * (x : ℂ) ^ (4 * (p + 1)) *
        (Complex.polygamma (4 * (p + 1) - 1) (2 / 3 : ℂ) +
          Complex.polygamma (4 * (p + 1) - 1) (1 / 3 : ℂ)) /
        (Complex.Gamma (((4 * (p + 1) : ℕ) : ℂ) + 1) * ((3 : ℂ) ^ (4 * (p + 1)) - 1))
    (∃ r : ℝ, r < 0 ∧ rhsArg = (r : ℂ)) ∧
    lhs.im = 0 ∧
    (Complex.log rhsArg / 4).im = Real.pi / 4 ∧
    lhs ≠ Complex.log rhsArg / 4 := by
  intro x rhsArg lhs
  have hx_pos : 0 < x := by norm_num [x]
  have hx0c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num [x])
  have harg_eq : rhsArg =
      ((-(x * Real.pi / Real.sinh (Real.pi * x) *
          (x * Real.pi / Real.sin (Real.pi * x))) : ℝ) : ℂ) := by
    dsimp only [rhsArg]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one]
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, Nat.cast_one,
      Nat.cast_ofNat]
    have he1 : Complex.exp (Complex.I * (Real.pi : ℂ) / 2) = Complex.I := by
      rw [show Complex.I * (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have he2 : Complex.exp (Complex.I * (Real.pi : ℂ) * 2 / 2) = -1 := by
      rw [show Complex.I * (Real.pi : ℂ) * 2 / 2 = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I]
    have he3 : Complex.exp (Complex.I * (Real.pi : ℂ) * 3 / 2) = -Complex.I := by
      rw [show Complex.I * (Real.pi : ℂ) * 3 / 2 =
          (Real.pi : ℂ) * Complex.I + Complex.I * (Real.pi : ℂ) / 2 by ring,
        Complex.exp_add, Complex.exp_pi_mul_I, he1]; ring
    rw [he1, he2, he3,
      show -Complex.I * (x : ℂ) * Complex.I = (x : ℂ) by
        linear_combination -(x : ℂ) * Complex.I_sq,
      show -Complex.I * (x : ℂ) * (-1) = Complex.I * (x : ℂ) by ring,
      show -Complex.I * (x : ℂ) * (-Complex.I) = -(x : ℂ) by
        linear_combination (x : ℂ) * Complex.I_sq]
    calc (x : ℂ) ^ 4 * (Complex.Gamma (-Complex.I * (x : ℂ)) * Complex.Gamma (x : ℂ) *
            Complex.Gamma (Complex.I * (x : ℂ)) * Complex.Gamma (-(x : ℂ)))
        = -((x : ℂ) ^ 2 * (Complex.Gamma (-Complex.I * (x : ℂ)) *
              Complex.Gamma (Complex.I * (x : ℂ)))) *
            (-((x : ℂ) ^ 2) * (Complex.Gamma (-(x : ℂ)) * Complex.Gamma (x : ℂ))) := by ring
      _ = _ := by
          rw [sq_mul_gamma_neg_I_mul_gamma_I hx0c, neg_sq_mul_gamma_neg_mul_gamma hx0c]
          push_cast; ring
  have hr_neg : -(x * Real.pi / Real.sinh (Real.pi * x) *
      (x * Real.pi / Real.sin (Real.pi * x))) < 0 := by
    have h1 : 0 < Real.sinh (Real.pi * x) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx_pos)
    have h2 : 0 < Real.sin (Real.pi * x) := by
      rw [show Real.pi * x = Real.pi / 2 by dsimp only [x]; ring, Real.sin_pi_div_two]; norm_num
    have hpos := mul_pos (div_pos (mul_pos hx_pos Real.pi_pos) h1)
      (div_pos (mul_pos hx_pos Real.pi_pos) h2)
    linarith
  have hreal_lhs : lhs.im = 0 := by
    have hsum' : Summable (fun p : ℕ ↦
        (-1 : ℂ) ^ (p + 1) * (x : ℂ) ^ (4 * (p + 1)) *
          (Complex.polygamma (4 * (p + 1) - 1) (2 / 3 : ℂ) +
            Complex.polygamma (4 * (p + 1) - 1) (1 / 3 : ℂ)) /
          (Complex.Gamma (((4 * (p + 1) : ℕ) : ℂ) + 1) *
            ((3 : ℂ) ^ (4 * (p + 1)) - 1))) := by
      simpa only [show 2 * 2 = 4 by norm_num] using
        (hasSum_polygamma_baseThree_even_plus (k := 2) (by decide) hx0c
          (by rw [Complex.norm_real]; norm_num [x])).summable
    change Complex.imCLM lhs = 0; dsimp only [lhs]
    rw [Complex.imCLM.map_tsum hsum', tsum_congr (g := fun _ ↦ (0 : ℝ)) fun p ↦ ?_, tsum_zero]
    change (_ : ℂ).im = 0
    have hgam := Complex.Gamma_ofReal ((4 * (p + 1) : ℝ) + 1)
    have hofR : ((((-1 : ℝ) ^ (p + 1) * x ^ (4 * (p + 1)) *
          (Real.polygamma (4 * (p + 1) - 1) (2 / 3) +
            Real.polygamma (4 * (p + 1) - 1) (1 / 3)) /
          (Real.Gamma ((4 * (p + 1) : ℝ) + 1) * ((3 : ℝ) ^ (4 * (p + 1)) - 1))) : ℝ) : ℂ) =
        (-1 : ℂ) ^ (p + 1) * (x : ℂ) ^ (4 * (p + 1)) *
          (Complex.polygamma (4 * (p + 1) - 1) (2 / 3 : ℂ) +
            Complex.polygamma (4 * (p + 1) - 1) (1 / 3 : ℂ)) /
          (Complex.Gamma (((4 * (p + 1) : ℕ) : ℂ) + 1) * ((3 : ℂ) ^ (4 * (p + 1)) - 1)) := by
      push_cast at hgam ⊢; rw [← Complex.ofReal_add, ofReal_polygamma_pair, ← hgam]
    rw [← hofR, Complex.ofReal_im]
  have hlog_im : (Complex.log rhsArg / 4).im = Real.pi / 4 := by
    rw [harg_eq, Complex.div_ofNat_im, Complex.log_im, Complex.arg_ofReal_of_neg hr_neg]
  refine ⟨⟨_, hr_neg, harg_eq⟩, hreal_lhs, hlog_im, fun h ↦ ?_⟩
  have him := congrArg Complex.im h
  rw [hreal_lhs, hlog_im] at him; linarith [Real.pi_pos]

/-- Odd-degree substitution `x ↦ i x`, `k ↦ 2k + 1` in the base-3 polygamma series: for `k ≥ 1`
and `x : ℂ` with `x ≠ 0` and `‖x‖ < 1`. -/
theorem hasSum_polygamma_baseThree_odd {k : ℕ} (hk : 1 ≤ k) {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    HasSum (fun p : ℕ ↦
      (Complex.polygamma ((2 * k + 1) * (p + 1) - 1) (2 / 3 : ℂ) +
        Complex.polygamma ((2 * k + 1) * (p + 1) - 1) (1 / 3 : ℂ)) *
        x ^ ((2 * k + 1) * (p + 1)) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * ((p : ℂ) + 1) / 2) *
        (-1 : ℂ) ^ (k * (p + 1)) /
        (((3 : ℂ) ^ ((2 * k + 1) * (p + 1)) - 1) *
          Complex.Gamma ((((2 * k + 1) * (p + 1) : ℕ) : ℂ) + 1)))
      (Complex.log (-Complex.I * (-1 : ℂ) ^ k * x ^ (2 * k + 1) *
        ∏ j ∈ Finset.range (2 * k + 1),
          Complex.Gamma (-Complex.I * x * Complex.exp
            (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (2 * (k : ℂ) + 1)))) /
        (2 * (k : ℂ) + 1)) := by
  have h := hasSum_polygamma_baseThree (k := 2 * k + 1) (by omega)
    (mul_ne_zero Complex.I_ne_zero hx0) (by rw [norm_mul, Complex.norm_I, one_mul]; exact hx)
  have hrhs : (1 / ((2 * k + 1 : ℕ) : ℂ)) * Complex.log (-((Complex.I * x) ^ (2 * k + 1)) *
      ∏ j ∈ Finset.range (2 * k + 1),
        Complex.Gamma (-(Complex.I * x) * Complex.exp
          (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / ((2 * k + 1 : ℕ) : ℂ)))) =
      Complex.log (-Complex.I * (-1 : ℂ) ^ k * x ^ (2 * k + 1) *
        ∏ j ∈ Finset.range (2 * k + 1),
          Complex.Gamma (-Complex.I * x * Complex.exp
            (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (2 * (k : ℂ) + 1)))) /
        (2 * (k : ℂ) + 1) := by
    rw [one_div_mul_eq_div]; push_cast
    rw [show -((Complex.I * x) ^ (2 * k + 1)) =
        -Complex.I * (-1 : ℂ) ^ k * x ^ (2 * k + 1) by
      rw [mul_pow, pow_succ, pow_mul, Complex.I_sq]; ring]
    congr 3; exact Finset.prod_congr rfl fun _ _ ↦ by congr 1; ring
  rw [hrhs] at h
  refine h.congr_fun fun p ↦ ?_
  have hnegI_exp : Complex.exp (-Complex.I * (Real.pi : ℂ) * ((p : ℂ) + 1) / 2) =
      (-Complex.I) ^ (p + 1) := by
    rw [show -Complex.I * (Real.pi : ℂ) * ((p : ℂ) + 1) / 2 =
        ((p + 1 : ℕ) : ℂ) * (-(Real.pi / 2 : ℝ) * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [show (-(Complex.I * x)) ^ ((2 * k + 1) * (p + 1)) =
      x ^ ((2 * k + 1) * (p + 1)) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * ((p : ℂ) + 1) / 2) *
        (-1 : ℂ) ^ (k * (p + 1)) by
    rw [hnegI_exp, show -(Complex.I * x) = (-Complex.I) * x by ring, mul_pow,
      show (2 * k + 1) * (p + 1) = 2 * (k * (p + 1)) + (p + 1) by ring,
      pow_add, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by rw [neg_sq, Complex.I_sq]]; ring]
  ring

/-- Hyperbolic sine specialization (complex form) obtained by setting `k = 1` in the even-degree
base-3 polygamma identity for `x ≠ 0`, `‖x‖ < 1`. -/
theorem hasSum_polygamma_baseThree_sinh {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    HasSum (fun p : ℕ ↦
      (-1 : ℂ) ^ (p + 1) * x ^ (2 * (p + 1)) *
        (Complex.polygamma (2 * (p + 1) - 1) (2 / 3 : ℂ) +
          Complex.polygamma (2 * (p + 1) - 1) (1 / 3 : ℂ)) /
        (((3 : ℂ) ^ (2 * (p + 1)) - 1) * Complex.Gamma (((2 * (p + 1) : ℕ) : ℂ) + 1)))
      ((1 / 2 : ℂ) * Complex.log (x * (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * x))) := by
  have h := hasSum_polygamma_baseThree_even (k := 1) (by decide) hx0 hx
  have hrhs : Complex.log ((-1 : ℂ) ^ (1 + 1) * x ^ (2 * 1) *
      ∏ j ∈ Finset.range (2 * 1),
        Complex.Gamma (-Complex.I * x * Complex.exp
          (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (1 : ℕ)))) / (2 * ((1 : ℕ) : ℂ)) =
      (1 / 2 : ℂ) * Complex.log (x * (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * x)) := by
    rw [show 2 * 1 = 2 by rfl, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, mul_zero, Complex.exp_zero, mul_one, Nat.cast_one, div_one]
    rw [show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I, mul_neg_one, neg_mul, neg_neg, ← neg_mul,
      show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num, one_mul,
      sq_mul_gamma_neg_I_mul_gamma_I hx0]; ring
  rw [hrhs] at h
  exact h.congr_fun fun _ ↦ by simp only [one_mul, mul_one]; ring

/-- Hyperbolic sine specialization (real form) for `x : ℝ` with `x ≠ 0` and `|x| < 1`. -/
theorem hasSum_polygamma_baseThree_sinh_real {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum (fun p : ℕ ↦
      (-1 : ℝ) ^ (p + 1) * x ^ (2 * (p + 1)) *
        (Real.polygamma (2 * (p + 1) - 1) (2 / 3) +
          Real.polygamma (2 * (p + 1) - 1) (1 / 3)) /
        (((3 : ℝ) ^ (2 * (p + 1)) - 1) * Real.Gamma ((2 * (p + 1) : ℝ) + 1)))
      ((1 / 2 : ℝ) * Real.log (x * Real.pi / Real.sinh (Real.pi * x))) := by
  have hC := hasSum_polygamma_baseThree_sinh (Complex.ofReal_ne_zero.mpr hx0)
    (by rwa [Complex.norm_real])
  have hpos : 0 < x * Real.pi / Real.sinh (Real.pi * x) := by
    rcases lt_or_gt_of_ne hx0 with hneg | hpos'
    · have hsh : Real.sinh (Real.pi * x) < 0 := by
        have hpos_neg : 0 < Real.sinh (-(Real.pi * x)) :=
          Real.sinh_pos_iff.mpr (by nlinarith [Real.pi_pos])
        rw [Real.sinh_neg] at hpos_neg; linarith
      exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hneg Real.pi_pos) hsh
    · exact div_pos (by positivity) (Real.sinh_pos_iff.mpr (by positivity))
  refine Complex.hasSum_ofReal.mp ?_
  rw [Complex.ofReal_mul, Complex.ofReal_log hpos.le]; push_cast
  refine hC.congr_fun fun p ↦ ?_
  have hgam := Complex.Gamma_ofReal ((2 * (p + 1) : ℝ) + 1)
  push_cast at hgam ⊢
  rw [← Complex.ofReal_add, ofReal_polygamma_pair, ← hgam]

/-- Real-part identity for `k = 0`: for real `x ≠ 0`,
`Re(log(-i x Γ(-i x))) = (1/2) log(x π / sinh(π x))`. -/
theorem re_log_neg_I_mul_gamma_eq_half_log_sinh {x : ℝ} (hx0 : x ≠ 0) :
    (Complex.log (-Complex.I * (x : ℂ) * Complex.Gamma (-Complex.I * (x : ℂ)))).re =
      (1 / 2 : ℝ) * Real.log (x * Real.pi / Real.sinh (Real.pi * x)) := by
  have hnorm_sq : ‖-Complex.I * (x : ℂ) * Complex.Gamma (-Complex.I * (x : ℂ))‖ ^ 2 =
      x * Real.pi / Real.sinh (Real.pi * x) := by
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj',
      show starRingEnd ℂ (-Complex.I * (x : ℂ) * Complex.Gamma (-Complex.I * (x : ℂ))) =
        Complex.I * (x : ℂ) * Complex.Gamma (Complex.I * (x : ℂ)) by
          rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
            ← Complex.Gamma_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg],
      show (-Complex.I * (x : ℂ) * Complex.Gamma (-Complex.I * (x : ℂ))) *
          (Complex.I * (x : ℂ) * Complex.Gamma (Complex.I * (x : ℂ))) =
          (x : ℂ) ^ 2 * (Complex.Gamma (-Complex.I * (x : ℂ)) *
            Complex.Gamma (Complex.I * (x : ℂ))) by
        linear_combination -(x : ℂ) ^ 2 * Complex.Gamma (-Complex.I * (x : ℂ)) *
          Complex.Gamma (Complex.I * (x : ℂ)) * Complex.I_sq,
      sq_mul_gamma_neg_I_mul_gamma_I (Complex.ofReal_ne_zero.mpr hx0)]
    push_cast; rfl
  rw [Complex.log_re, ← hnorm_sq, Real.log_pow]; ring

end Sec8_2Part2

end Papers.arxiv_2305_17585
