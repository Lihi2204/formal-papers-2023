module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "Extended
   Blumberg-Dieckmann Series", arXiv:2306.12565, https://arxiv.org/abs/2306.12565. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12565.BranchCutTrigProducts
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Symmetric Mixed Trigonometric Products (Example 10)

Complex slit-plane theorem, real specialization, and non-real branch-cut counterexample for
Example 10 from Robert Reynolds, *Extended Blumberg–Dieckmann Series* (`arXiv:2306.12565`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_12565.prod_alternating_symm_sin_ratio_exp_csec` (Example 10, complex)
- `Papers.arxiv_2306_12565.prod_alternating_symm_sin_ratio_exp_csec_real` (Example 10, real)
- `Papers.arxiv_2306_12565.ex10_complex_counterexample` (Example 10, complex counterexample)

## Source correspondence (`main.tex`)

- `main.tex:362-396` (Example 10).

## Formalization Notes

For general complex `x`, the `j = 0` and `(2n+1)x` sine-ratio arguments must stay in
`Complex.slitPlane`; otherwise `(z⁻¹)^w * z^w` picks up the principal-branch discontinuity
`exp (-π^2)`, as witnessed by `ex10_complex_counterexample`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2306_12565

/-! ### Private helpers for Example 10 -/

private lemma odd_neg_one_pow (n : ℕ) : (-1 : ℂ) ^ (2 * n + 1) = -1 :=
  Odd.neg_one_pow ⟨n, rfl⟩

private lemma arg_ne_pi_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z.arg ≠ Real.pi := fun h ↦ by
  have hpi := Complex.arg_eq_pi_iff.mp h
  rcases Complex.mem_slitPlane_iff.mp hz with hr | hi
  · linarith
  · exact hi hpi.2

private lemma inv_cpow_mul_cpow_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) (w : ℂ) :
    z⁻¹ ^ w * z ^ w = 1 := by
  rw [Complex.inv_cpow z w (arg_ne_pi_of_mem_slitPlane hz), ← Complex.cpow_neg,
    ← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hz), neg_add_cancel, Complex.cpow_zero]

private lemma sum_alternating_csec_sub (n : ℕ) {θ : ℂ}
    (hθ : Complex.cos ((2 * (n : ℂ) + 1) * θ) ≠ 0) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - θ) =
      (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * csec ((2 * (n : ℂ) + 1) * θ) := by
  have h := sum_alternating_csec n (by rwa [mul_neg, Complex.cos_neg])
  rw [show 2 * (-θ) * (n : ℂ) + (-θ) = -((2 * (n : ℂ) + 1) * θ) by ring,
    csec_eq_inv_cos, Complex.cos_neg, ← csec_eq_inv_cos] at h
  simpa [sub_eq_add_neg] using h

private lemma ex10_cpow_tail_eq_one (n : ℕ) {x : ℂ}
    (hx1 : Complex.cos ((2 * (n : ℂ) + 1) * x) ≠ 0)
    (hx2 : Complex.cos ((2 * (n : ℂ) + 1) * (x / 2)) ≠ 0) :
    ∏ k ∈ Finset.range (2 * n),
      (sinRatio ((Real.pi : ℂ) * ((1 + k : ℕ) : ℂ) / (2 * (n : ℂ) + 1) - x) /
        sinRatio ((Real.pi : ℂ) * ((1 + k : ℕ) : ℂ) / (2 * (n : ℂ) + 1) - x / 2)) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ (1 + k)) *
      (sinRatio ((Real.pi : ℂ) * ((1 + k : ℕ) : ℂ) / (2 * (n : ℂ) + 1) + x) /
        sinRatio ((Real.pi : ℂ) * ((1 + k : ℕ) : ℂ) / (2 * (n : ℂ) + 1) + x / 2)) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ (1 + k)) = 1 := by
  let w : ℂ := 1 / 2 * Complex.I * (Real.pi : ℂ)
  let A : ℕ → ℂ := fun j ↦
    sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) /
      sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2)
  let B : ℕ → ℂ := fun j ↦
    sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) /
      sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2)
  change (∏ k ∈ Finset.range (2 * n),
    A (1 + k) ^ (w * (-1 : ℂ) ^ (1 + k)) * B (1 + k) ^ (w * (-1 : ℂ) ^ (1 + k))) = 1
  rw [Finset.prod_mul_distrib]
  have hrefl : ∏ k ∈ Finset.range (2 * n), B (1 + k) ^ (w * (-1 : ℂ) ^ (1 + k)) =
      ∏ k ∈ Finset.range (2 * n), A (1 + k) ^ (-(w * (-1 : ℂ) ^ (1 + k))) := by
    rw [← Finset.prod_range_reflect (fun k ↦ B (1 + k) ^ (w * (-1 : ℂ) ^ (1 + k))) (2 * n)]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_lt : k < 2 * n := Finset.mem_range.mp hk
    have hN : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
    have hidx : 1 + (2 * n - 1 - k) = 2 * n + 1 - (1 + k) := by omega
    have hBA : B (1 + (2 * n - 1 - k)) = A (1 + k) := by
      dsimp [A, B]; rw [hidx]
      have harg : ∀ z : ℂ, (Real.pi : ℂ) * ((2 * n + 1 - (1 + k) : ℕ) : ℂ) /
          (2 * (n : ℂ) + 1) + z =
          (Real.pi : ℂ) - ((Real.pi : ℂ) * ((1 + k : ℕ) : ℂ) / (2 * (n : ℂ) + 1) - z) := by
        intro z
        rw [Nat.cast_sub (by omega : 1 + k ≤ 2 * n + 1)]
        push_cast; field_simp [hN]; ring
      rw [harg x, harg (x / 2), sinRatio_pi_sub, sinRatio_pi_sub]
    have hsign : (-1 : ℂ) ^ (1 + (2 * n - 1 - k)) = -(-1 : ℂ) ^ (1 + k) := by
      have hm : (1 + (2 * n - 1 - k)) + (1 + k) = 2 * n + 1 := by omega
      have hprod : (-1 : ℂ) ^ (1 + (2 * n - 1 - k)) * (-1 : ℂ) ^ (1 + k) = -1 := by
        rw [← pow_add, hm, odd_neg_one_pow]
      have hk2 : (-1 : ℂ) ^ (1 + k) * (-1 : ℂ) ^ (1 + k) = 1 := by
        rw [← pow_add, ← two_mul]; simp
      calc (-1 : ℂ) ^ (1 + (2 * n - 1 - k))
          = (-1 : ℂ) ^ (1 + (2 * n - 1 - k)) * ((-1 : ℂ) ^ (1 + k) * (-1 : ℂ) ^ (1 + k)) := by
              rw [hk2, mul_one]
        _ = ((-1 : ℂ) ^ (1 + (2 * n - 1 - k)) * (-1 : ℂ) ^ (1 + k)) * (-1 : ℂ) ^ (1 + k) := by
              ring
        _ = -(-1 : ℂ) ^ (1 + k) := by rw [hprod, neg_one_mul]
    rw [hBA, hsign, mul_neg]
  rw [hrefl, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have hA_ne : A (1 + k) ≠ 0 := by
    have hx1_neg : Complex.cos ((2 * (n : ℂ) + 1) * (-x)) ≠ 0 := by rwa [mul_neg, Complex.cos_neg]
    have hx2_neg : Complex.cos ((2 * (n : ℂ) + 1) * (-(x / 2))) ≠ 0 := by
      rwa [mul_neg, Complex.cos_neg]
    dsimp [A]
    refine div_ne_zero (sinRatio_ne_zero ?_) (sinRatio_ne_zero ?_)
    · simpa [sub_eq_add_neg] using cos_pi_div_add_ne_zero n hx1_neg (1 + k)
    · simpa [sub_eq_add_neg, neg_div] using cos_pi_div_add_ne_zero n hx2_neg (1 + k)
  rw [← Complex.cpow_add _ _ hA_ne, add_neg_cancel, Complex.cpow_zero]

private lemma ex10_cpow_pair_eq_one (n : ℕ) {x : ℂ}
    (hx1 : Complex.cos ((2 * (n : ℂ) + 1) * x) ≠ 0)
    (hx2 : Complex.cos ((2 * (n : ℂ) + 1) * (x / 2)) ≠ 0)
    (hx0_slit : sinRatio x / sinRatio (x / 2) ∈ Complex.slitPlane) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) /
        sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2)) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ j) *
      (sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) /
        sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2)) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ j) = 1 := by
  let w : ℂ := 1 / 2 * Complex.I * (Real.pi : ℂ)
  rw [show 2 * n + 1 = 1 + 2 * n by omega, Finset.prod_range_add, Finset.prod_range_one]
  have h0 :
      (sinRatio ((Real.pi : ℂ) * ((0 : ℕ) : ℂ) / (2 * (n : ℂ) + 1) - x) /
        sinRatio ((Real.pi : ℂ) * ((0 : ℕ) : ℂ) / (2 * (n : ℂ) + 1) - x / 2)) ^
        (w * (-1 : ℂ) ^ 0) *
      (sinRatio ((Real.pi : ℂ) * ((0 : ℕ) : ℂ) / (2 * (n : ℂ) + 1) + x) /
        sinRatio ((Real.pi : ℂ) * ((0 : ℕ) : ℂ) / (2 * (n : ℂ) + 1) + x / 2)) ^
        (w * (-1 : ℂ) ^ 0) = 1 := by
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub, zero_add, pow_zero, mul_one]
    rw [sinRatio_neg, sinRatio_neg, inv_div_inv, ← inv_div (sinRatio x) (sinRatio (x / 2))]
    exact inv_cpow_mul_cpow_of_slitPlane hx0_slit w
  rw [h0, one_mul]
  exact ex10_cpow_tail_eq_one n hx1 hx2

private lemma ex10_exp_part (n : ℕ) {x : ℂ}
    (hx1 : Complex.cos ((2 * (n : ℂ) + 1) * x) ≠ 0)
    (hx2 : Complex.cos ((2 * (n : ℂ) + 1) * (x / 2)) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      Complex.exp ((-1 : ℂ) ^ j *
        (-csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) +
          csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2) +
          csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) -
          csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x))) =
      Complex.exp (2 * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) *
        (Complex.cos (((n : ℂ) + 1 / 2) * x) - 1) *
        (csec (((n : ℂ) + 1 / 2) * x) + 2) * csec (2 * (n : ℂ) * x + x)) := by
  rw [← Complex.exp_sum]; congr 1
  simp_rw [show ∀ j : ℕ, (-1 : ℂ) ^ j *
      (-csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) +
        csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2) +
        csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) -
        csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x)) =
      -(((-1 : ℂ) ^ j * csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x))) +
        ((-1 : ℂ) ^ j * csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2)) +
        ((-1 : ℂ) ^ j * csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2)) -
        ((-1 : ℂ) ^ j * csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x)) by
      intro j; ring]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [sum_alternating_csec_sub n hx1, sum_alternating_csec_sub n hx2,
    sum_alternating_csec n hx2, sum_alternating_csec n hx1]
  set u : ℂ := ((n : ℂ) + 1 / 2) * x
  have hcu : Complex.cos u ≠ 0 := by
    rwa [show u = (2 * (n : ℂ) + 1) * (x / 2) by dsimp [u]; ring]
  have hcos2u : 2 * Complex.cos u ^ 2 - 1 ≠ 0 := by
    rw [← Complex.cos_two_mul]; rwa [show 2 * u = (2 * (n : ℂ) + 1) * x by dsimp [u]; ring]
  rw [show (2 * (n : ℂ) + 1) * x = 2 * u by dsimp [u]; ring,
    show (2 * (n : ℂ) + 1) * (x / 2) = u by dsimp [u]; ring,
    show 2 * (x / 2) * (n : ℂ) + x / 2 = u by dsimp [u]; ring,
    show 2 * x * (n : ℂ) + x = 2 * u by dsimp [u]; ring,
    show 2 * (n : ℂ) * x + x = 2 * u by dsimp [u]; ring]
  simp_rw [csec_eq_inv_cos]; rw [Complex.cos_two_mul]; field_simp [hcu, hcos2u]; ring

/-! ### Example 10 (`main.tex:362-396`) -/

/-- **Example 10 (`main.tex:362-396`)**: symmetric mixed finite product of complex powers of sine
ratios and exponential alternating secant sums for complex `x` on the slit-plane locus where
both the `x`-ratio and `(2n+1)x`-ratio avoid the nonpositive real ray. -/
theorem prod_alternating_symm_sin_ratio_exp_csec (n : ℕ) {x : ℂ}
    (hx1 : Complex.cos ((2 * (n : ℂ) + 1) * x) ≠ 0)
    (hx2 : Complex.cos ((2 * (n : ℂ) + 1) * (x / 2)) ≠ 0)
    (hx0_slit : ((Complex.sin x - 1) * (Complex.sin (x / 2) + 1)) /
      ((Complex.sin x + 1) * (Complex.sin (x / 2) - 1)) ∈ Complex.slitPlane)
    (hxN_slit : ((Complex.sin ((2 * (n : ℂ) + 1) * x) - 1) *
        (Complex.sin ((2 * (n : ℂ) + 1) * (x / 2)) + 1)) /
      ((Complex.sin ((2 * (n : ℂ) + 1) * x) + 1) *
        (Complex.sin ((2 * (n : ℂ) + 1) * (x / 2)) - 1)) ∈ Complex.slitPlane) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) - 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2) + 1)) /
        ((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) + 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2) - 1))) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ j) *
      (((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) + 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) - 1)) /
        ((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) - 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) + 1))) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ j) *
      Complex.exp ((-1 : ℂ) ^ j *
        (-csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) +
          csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2) +
          csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) -
          csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x))) =
      (((Complex.sin (((n : ℂ) + 1 / 2) * x) + 1) *
          (Complex.sin (2 * (n : ℂ) * x + x) - 1)) /
        ((Complex.sin (((n : ℂ) + 1 / 2) * x) - 1) *
          (Complex.sin (2 * (n : ℂ) * x + x) + 1))) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ n) *
      (((Complex.sin (((n : ℂ) + 1 / 2) * x) - 1) *
          (Complex.sin (2 * (n : ℂ) * x + x) + 1)) /
        ((Complex.sin (((n : ℂ) + 1 / 2) * x) + 1) *
          (Complex.sin (2 * (n : ℂ) * x + x) - 1))) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ n) *
      Complex.exp (2 * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) *
        (Complex.cos (((n : ℂ) + 1 / 2) * x) - 1) *
        (csec (((n : ℂ) + 1 / 2) * x) + 2) *
        csec (2 * (n : ℂ) * x + x)) := by
  have h0_slit : sinRatio x / sinRatio (x / 2) ∈ Complex.slitPlane := by
    simpa [← sinRatio_div_eq_sub_add] using hx0_slit
  have hN_slit : sinRatio ((2 * (n : ℂ) + 1) * x) /
      sinRatio ((2 * (n : ℂ) + 1) * (x / 2)) ∈ Complex.slitPlane := by
    simpa [← sinRatio_div_eq_sub_add] using hxN_slit
  rw [Finset.prod_mul_distrib]
  simp_rw [sinRatio_div_eq_sub_add, sinRatio_div_eq_add_sub]
  rw [ex10_cpow_pair_eq_one n hx1 hx2 h0_slit, one_mul, ex10_exp_part n hx1 hx2,
    show ((n : ℂ) + 1 / 2) * x = (2 * (n : ℂ) + 1) * (x / 2) by ring,
    show 2 * (n : ℂ) * x + x = (2 * (n : ℂ) + 1) * x by ring,
    ← inv_div (sinRatio ((2 * (n : ℂ) + 1) * x)) (sinRatio ((2 * (n : ℂ) + 1) * (x / 2))),
    mul_comm ((sinRatio ((2 * (n : ℂ) + 1) * x) /
      sinRatio ((2 * (n : ℂ) + 1) * (x / 2))) ^ _),
    inv_cpow_mul_cpow_of_slitPlane hN_slit, one_mul,
    show (2 * (n : ℂ) + 1) * (x / 2) = ((n : ℂ) + 1 / 2) * x by ring,
    show (2 * (n : ℂ) + 1) * x = 2 * (n : ℂ) * x + x by ring]

/-- **Example 10 (`main.tex:362-396`, Real Case)**: unconditional real-parameter specialization
of `prod_alternating_symm_sin_ratio_exp_csec`. -/
theorem prod_alternating_symm_sin_ratio_exp_csec_real (n : ℕ) {x : ℝ}
    (hx1 : Real.cos ((2 * (n : ℝ) + 1) * x) ≠ 0)
    (hx2 : Real.cos ((2 * (n : ℝ) + 1) * (x / 2)) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - (x : ℂ)) - 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - (x : ℂ) / 2) + 1)) /
        ((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - (x : ℂ)) + 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - (x : ℂ) / 2) - 1))) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ j) *
      (((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (x : ℂ) / 2) + 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (x : ℂ)) - 1)) /
        ((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (x : ℂ) / 2) - 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (x : ℂ)) + 1))) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ j) *
      Complex.exp ((-1 : ℂ) ^ j *
        (-csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - (x : ℂ)) +
          csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - (x : ℂ) / 2) +
          csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (x : ℂ) / 2) -
          csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (x : ℂ)))) =
      (((Complex.sin (((n : ℂ) + 1 / 2) * (x : ℂ)) + 1) *
          (Complex.sin (2 * (n : ℂ) * (x : ℂ) + (x : ℂ)) - 1)) /
        ((Complex.sin (((n : ℂ) + 1 / 2) * (x : ℂ)) - 1) *
          (Complex.sin (2 * (n : ℂ) * (x : ℂ) + (x : ℂ)) + 1))) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ n) *
      (((Complex.sin (((n : ℂ) + 1 / 2) * (x : ℂ)) - 1) *
          (Complex.sin (2 * (n : ℂ) * (x : ℂ) + (x : ℂ)) + 1)) /
        ((Complex.sin (((n : ℂ) + 1 / 2) * (x : ℂ)) + 1) *
          (Complex.sin (2 * (n : ℂ) * (x : ℂ) + (x : ℂ)) - 1))) ^
        (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ n) *
      Complex.exp (2 * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) *
        (Complex.cos (((n : ℂ) + 1 / 2) * (x : ℂ)) - 1) *
        (csec (((n : ℂ) + 1 / 2) * (x : ℂ)) + 2) *
        csec (2 * (n : ℂ) * (x : ℂ) + (x : ℂ))) := by
  have hreal_slit : ∀ {a b : ℝ}, Real.cos a ≠ 0 → Real.cos b ≠ 0 →
      ((Complex.sin (a : ℂ) - 1) * (Complex.sin (b : ℂ) + 1)) /
        ((Complex.sin (a : ℂ) + 1) * (Complex.sin (b : ℂ) - 1)) ∈ Complex.slitPlane :=
    fun ha hb ↦ by
      rw [sinRatio_div_eq_sub_add, sinRatio_ofReal, sinRatio_ofReal, ← Complex.ofReal_div]
      exact Complex.mem_slitPlane_iff.mpr
        (Or.inl (div_pos_of_neg_of_neg (realSinRatio_neg ha) (realSinRatio_neg hb)))
  have hx1_c : Complex.cos ((2 * (n : ℂ) + 1) * (x : ℂ)) ≠ 0 := fun h0 ↦
    hx1 (Complex.ofReal_injective (by simpa [Complex.ofReal_cos] using h0))
  have hx2_c : Complex.cos ((2 * (n : ℂ) + 1) * ((x : ℂ) / 2)) ≠ 0 := fun h0 ↦
    hx2 (Complex.ofReal_injective (by simpa [Complex.ofReal_cos, Complex.ofReal_div] using h0))
  have hx0_cos : Real.cos x ≠ 0 := fun h0 ↦ cos_pi_div_add_ne_zero n hx1_c 0
    (by simpa [Complex.ofReal_cos] using congrArg (fun r : ℝ ↦ (r : ℂ)) h0)
  have hx2_cos : Real.cos (x / 2) ≠ 0 := fun h0 ↦ cos_pi_div_add_ne_zero n hx2_c 0
    (by simpa [Complex.ofReal_cos, Complex.ofReal_div] using congrArg (fun r : ℝ ↦ (r : ℂ)) h0)
  exact prod_alternating_symm_sin_ratio_exp_csec n hx1_c hx2_c
    (by simpa [Complex.ofReal_div] using hreal_slit hx0_cos hx2_cos)
    (by simpa [Complex.ofReal_div] using hreal_slit hx1 hx2)

/-- **Example 10 Complex Counterexample (`main.tex:362-396`)**: for `n = 1` and
`x = 2 * π + 2 * I * y` (where `sinh y * sinh (2 * y) = 1`), all trigonometric denominators are
nonzero, yet `sinRatio x / sinRatio (x / 2) = -1` hits the principal-branch cut `(-∞, 0]` and
gives `LHS = exp (-π ^ 2) * RHS ≠ RHS`. -/
theorem ex10_complex_counterexample :
    ∃ (n : ℕ) (x : ℂ),
      Complex.cos ((2 * (n : ℂ) + 1) * x) ≠ 0 ∧
      Complex.cos ((2 * (n : ℂ) + 1) * (x / 2)) ≠ 0 ∧
      (∀ j ∈ Finset.range (2 * n + 1),
        Complex.cos ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) ≠ 0 ∧
        Complex.cos ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2) ≠ 0 ∧
        Complex.cos ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) ≠ 0 ∧
        Complex.cos ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) ≠ 0 ∧
        (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) + 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2) - 1) ≠ 0 ∧
        (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) - 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) + 1) ≠ 0) ∧
      Complex.cos (((n : ℂ) + 1 / 2) * x) ≠ 0 ∧
      Complex.cos (2 * (n : ℂ) * x + x) ≠ 0 ∧
      (Complex.sin (((n : ℂ) + 1 / 2) * x) - 1) *
        (Complex.sin (2 * (n : ℂ) * x + x) + 1) ≠ 0 ∧
      (Complex.sin (((n : ℂ) + 1 / 2) * x) + 1) *
        (Complex.sin (2 * (n : ℂ) * x + x) - 1) ≠ 0 ∧
      (∏ j ∈ Finset.range (2 * n + 1),
        (((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) - 1) *
            (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2) + 1)) /
          ((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) + 1) *
            (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2) - 1))) ^
          (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ j) *
        (((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) + 1) *
            (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) - 1)) /
          ((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) - 1) *
            (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) + 1))) ^
          (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ j) *
        Complex.exp ((-1 : ℂ) ^ j *
          (-csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x) +
            csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) - x / 2) +
            csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) -
            csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x))) ≠
        (((Complex.sin (((n : ℂ) + 1 / 2) * x) + 1) *
            (Complex.sin (2 * (n : ℂ) * x + x) - 1)) /
          ((Complex.sin (((n : ℂ) + 1 / 2) * x) - 1) *
            (Complex.sin (2 * (n : ℂ) * x + x) + 1))) ^
          (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ n) *
        (((Complex.sin (((n : ℂ) + 1 / 2) * x) - 1) *
            (Complex.sin (2 * (n : ℂ) * x + x) + 1)) /
          ((Complex.sin (((n : ℂ) + 1 / 2) * x) + 1) *
            (Complex.sin (2 * (n : ℂ) * x + x) - 1))) ^
          (1 / 2 * Complex.I * (Real.pi : ℂ) * (-1 : ℂ) ^ n) *
        Complex.exp (2 * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) *
          (Complex.cos (((n : ℂ) + 1 / 2) * x) - 1) *
          (csec (((n : ℂ) + 1 / 2) * x) + 2) *
          csec (2 * (n : ℂ) * x + x))) := by
  have hsinh_mono : ∀ {a b : ℝ}, a < b → Real.sinh a < Real.sinh b := fun {a b} hab ↦ by
    rw [Real.sinh_eq, Real.sinh_eq]
    have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
    have h2 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hsinh_pos : ∀ {t : ℝ}, 0 < t → 0 < Real.sinh t := fun {t} ht ↦ by
    simpa [Real.sinh_zero] using hsinh_mono ht
  have hsinh2 : 1 < Real.sinh 2 := by
    have h3 : (3 : ℝ) < Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hn : Real.exp (-2) < 1 := by rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ (by linarith)
    rw [Real.sinh_eq]; linarith
  have hsinh4 : 1 < Real.sinh 4 := hsinh2.trans (hsinh_mono (by norm_num))
  have h1_lt : 1 < Real.sinh 2 * Real.sinh (2 * 2) := by
    rw [show (2 * 2 : ℝ) = 4 by norm_num]; nlinarith
  let f : ℝ → ℝ := fun t ↦ Real.sinh t * Real.sinh (2 * t)
  have hf_cont : Continuous f :=
    Real.continuous_sinh.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
    hf_cont.continuousOn ⟨by dsimp [f]; simp, h1_lt.le⟩
  dsimp only [f] at hy_eq
  have hy_pos : 0 < y := lt_of_le_of_ne hy_mem.1 (fun h0 ↦ by
    rw [← h0, Real.sinh_zero, zero_mul] at hy_eq; norm_num at hy_eq)
  let x : ℂ := (2 * Real.pi : ℂ) + 2 * Complex.I * (y : ℂ)
  have hcos_nat_pi : ∀ (k : ℕ) (t : ℝ),
      Complex.cos (((k : ℕ) : ℂ) * (Real.pi : ℂ) + (t : ℂ) * Complex.I) =
        (-1 : ℂ) ^ k * (Real.cosh t : ℂ) := fun k t ↦ by
    rw [Complex.cos_add, Complex.cos_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    push_cast; ring
  have hsin_nat_pi : ∀ (k : ℕ) (t : ℝ),
      Complex.sin (((k : ℕ) : ℂ) * (Real.pi : ℂ) + (t : ℂ) * Complex.I) =
        (-1 : ℂ) ^ k * Complex.I * (Real.sinh t : ℂ) := fun k t ↦ by
    rw [Complex.sin_add, Complex.sin_mul_I, ← Complex.ofReal_sinh,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    push_cast; ring
  have hx1 : Complex.cos ((2 * ((1 : ℕ) : ℂ) + 1) * x) ≠ 0 := by
    rw [show (2 * ((1 : ℕ) : ℂ) + 1) * x =
        ((6 : ℕ) : ℂ) * (Real.pi : ℂ) + ((6 * y : ℝ) : ℂ) * Complex.I by
        dsimp [x]; push_cast; ring,
      hcos_nat_pi 6 (6 * y), show (-1 : ℂ) ^ 6 = 1 by norm_num, one_mul]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hx2 : Complex.cos ((2 * ((1 : ℕ) : ℂ) + 1) * (x / 2)) ≠ 0 := by
    rw [show (2 * ((1 : ℕ) : ℂ) + 1) * (x / 2) =
        ((3 : ℕ) : ℂ) * (Real.pi : ℂ) + ((3 * y : ℝ) : ℂ) * Complex.I by
        dsimp [x]; push_cast; ring,
      hcos_nat_pi 3 (3 * y), odd_neg_one_pow 1, neg_one_mul, neg_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hx1_neg : Complex.cos ((2 * ((1 : ℕ) : ℂ) + 1) * (-x)) ≠ 0 := by
    rwa [mul_neg, Complex.cos_neg]
  have hx2_neg : Complex.cos ((2 * ((1 : ℕ) : ℂ) + 1) * (-(x / 2))) ≠ 0 := by
    rwa [mul_neg, Complex.cos_neg]
  refine ⟨1, x, hx1, hx2, fun j _ ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcm := cos_pi_div_add_ne_zero 1 hx1_neg j
    have hcm2 := cos_pi_div_add_ne_zero 1 hx2_neg j
    have hcp2 := cos_pi_div_add_ne_zero 1 hx2 j
    have hcp := cos_pi_div_add_ne_zero 1 hx1 j
    rw [← sub_eq_add_neg] at hcm hcm2
    exact ⟨hcm, hcm2, hcp2, hcp,
      mul_ne_zero (sin_pm_one_ne_zero_of_cos_ne_zero hcm).2
        (sin_pm_one_ne_zero_of_cos_ne_zero hcm2).1,
      mul_ne_zero (sin_pm_one_ne_zero_of_cos_ne_zero hcp2).1
        (sin_pm_one_ne_zero_of_cos_ne_zero hcp).2⟩
  · rwa [show (((1 : ℕ) : ℂ) + 1 / 2) * x = (2 * ((1 : ℕ) : ℂ) + 1) * (x / 2) by ring]
  · rwa [show 2 * ((1 : ℕ) : ℂ) * x + x = (2 * ((1 : ℕ) : ℂ) + 1) * x by ring]
  · exact mul_ne_zero (sin_pm_one_ne_zero_of_cos_ne_zero (by
      rwa [show (((1 : ℕ) : ℂ) + 1 / 2) * x = (2 * ((1 : ℕ) : ℂ) + 1) * (x / 2) by ring])).1
      (sin_pm_one_ne_zero_of_cos_ne_zero (by
        rwa [show 2 * ((1 : ℕ) : ℂ) * x + x = (2 * ((1 : ℕ) : ℂ) + 1) * x by ring])).2
  · exact mul_ne_zero (sin_pm_one_ne_zero_of_cos_ne_zero (by
      rwa [show (((1 : ℕ) : ℂ) + 1 / 2) * x = (2 * ((1 : ℕ) : ℂ) + 1) * (x / 2) by ring])).2
      (sin_pm_one_ne_zero_of_cos_ne_zero (by
        rwa [show 2 * ((1 : ℕ) : ℂ) * x + x = (2 * ((1 : ℕ) : ℂ) + 1) * x by ring])).1
  · rw [Finset.prod_mul_distrib]
    simp_rw [sinRatio_div_eq_sub_add, sinRatio_div_eq_add_sub]
    rw [ex10_exp_part 1 hx1 hx2, show 2 * 1 + 1 = 1 + 2 * 1 by omega, Finset.prod_range_add,
      Finset.prod_range_one, ex10_cpow_tail_eq_one 1 hx1 hx2, mul_one]
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub, zero_add, pow_zero, mul_one]
    rw [sinRatio_neg, sinRatio_neg, inv_div_inv]
    have hB0 : sinRatio x / sinRatio (x / 2) = -1 := by
      have hsx : Complex.sin x = Complex.I * (Real.sinh (2 * y) : ℂ) := by
        rw [show x = ((2 : ℕ) : ℂ) * (Real.pi : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I by
            dsimp [x]; push_cast; ring,
          hsin_nat_pi 2 (2 * y), show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul]
      have hsx2 : Complex.sin (x / 2) = -Complex.I * (Real.sinh y : ℂ) := by
        rw [show x / 2 = ((1 : ℕ) : ℂ) * (Real.pi : ℂ) + (y : ℂ) * Complex.I by
            dsimp [x]; push_cast; ring,
          hsin_nat_pi 1 y, pow_one, neg_one_mul]
      have ha_pos : 0 < Real.sinh y := hsinh_pos hy_pos
      have hb_pos : 0 < Real.sinh (2 * y) := hsinh_pos (by linarith)
      have hab_sum : (Real.sinh y : ℂ) + (Real.sinh (2 * y) : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      rw [sinRatio_def, sinRatio_def, div_div_div_eq, hsx, hsx2]
      have hnum : (Complex.I * (Real.sinh (2 * y) : ℂ) - 1) *
          (-Complex.I * (Real.sinh y : ℂ) + 1) =
          Complex.I * ((Real.sinh y : ℂ) + (Real.sinh (2 * y) : ℂ)) := by
        have h1 : (Real.sinh y : ℂ) * (Real.sinh (2 * y) : ℂ) = 1 := by exact_mod_cast hy_eq
        rw [show (Complex.I * (Real.sinh (2 * y) : ℂ) - 1) *
              (-Complex.I * (Real.sinh y : ℂ) + 1) =
              Complex.I * ((Real.sinh y : ℂ) + (Real.sinh (2 * y) : ℂ)) +
              (-(Complex.I ^ 2) * ((Real.sinh y : ℂ) * (Real.sinh (2 * y) : ℂ)) - 1) by ring,
            Complex.I_sq, h1]
        ring
      have hden : (Complex.I * (Real.sinh (2 * y) : ℂ) + 1) *
          (-Complex.I * (Real.sinh y : ℂ) - 1) =
          -Complex.I * ((Real.sinh y : ℂ) + (Real.sinh (2 * y) : ℂ)) := by
        have h1 : (Real.sinh y : ℂ) * (Real.sinh (2 * y) : ℂ) = 1 := by exact_mod_cast hy_eq
        rw [show (Complex.I * (Real.sinh (2 * y) : ℂ) + 1) *
              (-Complex.I * (Real.sinh y : ℂ) - 1) =
              -Complex.I * ((Real.sinh y : ℂ) + (Real.sinh (2 * y) : ℂ)) +
              (-(Complex.I ^ 2) * ((Real.sinh y : ℂ) * (Real.sinh (2 * y) : ℂ)) - 1) by ring,
            Complex.I_sq, h1]
        ring
      have hdn : -Complex.I * ((Real.sinh y : ℂ) + (Real.sinh (2 * y) : ℂ)) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hab_sum
      rw [hnum, hden, div_eq_iff hdn]; ring
    have hA0 : sinRatio (x / 2) / sinRatio x = -1 := by
      rw [← inv_div (sinRatio x) (sinRatio (x / 2)), hB0, inv_neg, inv_one]
    have hR_slit : sinRatio (2 * ((1 : ℕ) : ℂ) * x + x) /
        sinRatio ((((1 : ℕ) : ℂ) + 1 / 2) * x) ∈ Complex.slitPlane := by
      have hs3x : Complex.sin (2 * ((1 : ℕ) : ℂ) * x + x) =
          Complex.I * (Real.sinh (6 * y) : ℂ) := by
        rw [show 2 * ((1 : ℕ) : ℂ) * x + x =
            ((6 : ℕ) : ℂ) * (Real.pi : ℂ) + ((6 * y : ℝ) : ℂ) * Complex.I by
            dsimp [x]; push_cast; ring,
          hsin_nat_pi 6 (6 * y), show (-1 : ℂ) ^ 6 = 1 by norm_num, one_mul]
      have hs3x2 : Complex.sin ((((1 : ℕ) : ℂ) + 1 / 2) * x) =
          -Complex.I * (Real.sinh (3 * y) : ℂ) := by
        rw [show (((1 : ℕ) : ℂ) + 1 / 2) * x =
            ((3 : ℕ) : ℂ) * (Real.pi : ℂ) + ((3 * y : ℝ) : ℂ) * Complex.I by
            dsimp [x]; push_cast; ring,
          hsin_nat_pi 3 (3 * y), odd_neg_one_pow 1, neg_one_mul]
      let A' : ℝ := Real.sinh (3 * y)
      let B' : ℝ := Real.sinh (6 * y)
      have hA' : Real.sinh y < A' := hsinh_mono (by linarith)
      have hB' : Real.sinh (2 * y) < B' := hsinh_mono (by linarith)
      have hu : 0 < A' * B' - 1 := by
        have hy_a : 0 < Real.sinh y := hsinh_pos hy_pos
        have hy_b : 0 < Real.sinh (2 * y) := hsinh_pos (by linarith)
        nlinarith [hy_eq]
      have hv : 0 < A' + B' := by
        have hA'_pos : 0 < A' := hsinh_pos (by linarith)
        have hB'_pos : 0 < B' := hsinh_pos (by linarith)
        linarith
      let u : ℝ := A' * B' - 1
      let v : ℝ := A' + B'
      have hR_eq : sinRatio (2 * ((1 : ℕ) : ℂ) * x + x) /
          sinRatio ((((1 : ℕ) : ℂ) + 1 / 2) * x) =
          (((u ^ 2 - v ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * u * v : ℝ) : ℂ)) /
            ((u ^ 2 + v ^ 2 : ℝ) : ℂ) := by
        rw [sinRatio_def, sinRatio_def, div_div_div_eq, hs3x, hs3x2]
        have hnum : (Complex.I * (B' : ℂ) - 1) * (-Complex.I * (A' : ℂ) + 1) =
            (u : ℂ) + Complex.I * (v : ℂ) := by
          dsimp [u, v]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        have hden : (Complex.I * (B' : ℂ) + 1) * (-Complex.I * (A' : ℂ) - 1) =
            (u : ℂ) - Complex.I * (v : ℂ) := by
          dsimp [u, v]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        have hd1 : (u : ℂ) - Complex.I * (v : ℂ) ≠ 0 := fun h ↦ by
          have hr := congrArg Complex.re h; simp only [Complex.sub_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, Complex.ofReal_im, mul_zero,
            sub_zero, Complex.zero_re] at hr
          linarith [hu]
        have hd2 : ((u ^ 2 + v ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        rw [hnum, hden, div_eq_div_iff hd1 hd2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      have hR_im : 0 < (sinRatio (2 * ((1 : ℕ) : ℂ) * x + x) /
          sinRatio ((((1 : ℕ) : ℂ) + 1 / 2) * x)).im := by
        rw [hR_eq, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, zero_add,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        simp only [zero_mul, one_mul]
        exact div_pos (by positivity) (by positivity)
      exact Complex.mem_slitPlane_iff.mpr (Or.inr hR_im.ne')
    rw [hA0, hB0,
      ← inv_div (sinRatio (2 * ((1 : ℕ) : ℂ) * x + x)) (sinRatio ((((1 : ℕ) : ℂ) + 1 / 2) * x)),
      mul_comm ((sinRatio (2 * ((1 : ℕ) : ℂ) * x + x) /
        sinRatio ((((1 : ℕ) : ℂ) + 1 / 2) * x)) ^ _),
      inv_cpow_mul_cpow_of_slitPlane hR_slit, one_mul,
      show (((1 : ℕ) : ℂ) + 1 / 2) * x = (2 * ((1 : ℕ) : ℂ) + 1) * (x / 2) by ring,
      show 2 * ((1 : ℕ) : ℂ) * x + x = (2 * ((1 : ℕ) : ℂ) + 1) * x by ring]
    intro heq
    have hexp_ne : Complex.exp (2 * (-1 : ℂ) ^ 1 * (2 * ((1 : ℕ) : ℂ) + 1) *
        (Complex.cos ((2 * ((1 : ℕ) : ℂ) + 1) * (x / 2)) - 1) *
        (csec ((2 * ((1 : ℕ) : ℂ) + 1) * (x / 2)) + 2) *
        csec ((2 * ((1 : ℕ) : ℂ) + 1) * x)) ≠ 0 := Complex.exp_ne_zero _
    have h1 := mul_right_cancel₀ hexp_ne (heq.trans (one_mul _).symm)
    have hpow : (-1 : ℂ) ^ (1 / 2 * Complex.I * (Real.pi : ℂ)) *
        (-1 : ℂ) ^ (1 / 2 * Complex.I * (Real.pi : ℂ)) =
        Complex.exp (-(Real.pi : ℂ) ^ 2) := by
      rw [← Complex.cpow_add _ _ (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
        Complex.log_neg_one]
      congr 1; ring_nf; rw [Complex.I_sq]; ring
    rw [hpow, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp] at h1
    have hr := congrArg Complex.re h1
    simp only [Complex.ofReal_re, Complex.one_re] at hr
    have hneg : -(Real.pi ^ 2) < 0 := neg_lt_zero.mpr (pow_pos Real.pi_pos 2)
    linarith [Real.exp_lt_one_iff.mpr hneg]

end Papers.arxiv_2306_12565
