module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Wenchang Chu, "Integrals of
   Hyperbolic Tangent Function", arXiv:2310.19847 (v1), https://arxiv.org/abs/2310.19847.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Definitions and Integrability for Hyperbolic Tangent Integrals

This module defines the improper integral `J(m, n) = ∫_{0}^{∞} tanh(z)^m / z^n dz`, the
associated complex integrand `T_{m,n}(z) = tanh(z)^m / z^n` and its analytic-at-zero extension,
the imaginary poles `z_k = (k - 1 / 2) * π * i`, the upper semicircular contour integral, and
the closed-form quadruplicate sum expression from Theorem 2 of Li and Chu (`arXiv:2310.19847v1`).

## Main declarations

- `tanhPowDivPowIntegral`: the improper integral `J(m, n) = ∫_{0}^{∞} tanh(z)^m / z^n dz`.
- `tanhIntegrand`, `tanhIntegrandExt`: the complex integrand `T_{m,n}(z)` and its extension at `0`.
- `imaginaryPole`: the `k`-th imaginary pole `z_k = (k - 1 / 2) * π * i` (`k : ℤ`).
- `upperSemicircleIntegral`: contour integral along the upper semicircle of radius `r`.
- `resQuadruplicateSum`, `zetaLinearCombination`: the explicit quadruplicate sum and zeta-value
  linear combination in the main theorem.
- `integrableOn_real_tanhPow_div_pow`: integrability on `(0, ∞)` for `m ≥ n ≥ 2`.

## Source correspondence

In `main.tex` (`arXiv:2310.19847v1`):

- Equation (1) (line 485): `tanhPowDivPowIntegral`.
- Equation (2) (line 504): `tanhIntegrand`, `tanhIntegrand_eq_exp`.
- Poles `z_k = (k - 1/2)πi` (line 516): `imaginaryPole`.
- Upper semicircle contour `C(r)` (line 520): `upperSemicircleIntegral`.
- Theorem 2 (lines 731–744): `resQuadruplicateSum`, `zetaLinearCombination`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Papers.arxiv_2310_19847

/-- The improper integral `J(m, n) = ∫_{0}^{∞} tanh(z)^m / z^n dz` for natural numbers
`m` and `n`. -/
def tanhPowDivPowIntegral (m n : ℕ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), Real.tanh z ^ m / z ^ n

theorem tanhPowDivPowIntegral_def (m n : ℕ) :
    tanhPowDivPowIntegral m n = ∫ z in Ioi (0 : ℝ), Real.tanh z ^ m / z ^ n := by rfl

/-- The complex integrand `T_{m,n}(z) = tanh(z)^m / z^n` for `m, n : ℕ` and `z : ℂ`. -/
def tanhIntegrand (m n : ℕ) (z : ℂ) : ℂ :=
  Complex.tanh z ^ m / z ^ n

theorem tanhIntegrand_def (m n : ℕ) :
    tanhIntegrand m n = fun z ↦ Complex.tanh z ^ m / z ^ n := by rfl

@[simp, grind =] theorem tanhIntegrand_apply (m n : ℕ) (z : ℂ) :
    tanhIntegrand m n z = Complex.tanh z ^ m / z ^ n := by rfl

/-- The extension of `tanhIntegrand m n` with its removable singularity at `z = 0` resolved
to `1` when `m = n` and `0` otherwise (`m > n`). -/
def tanhIntegrandExt (m n : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then (if m = n then 1 else 0) else tanhIntegrand m n z

theorem tanhIntegrandExt_of_ne_zero (m n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    tanhIntegrandExt m n z = tanhIntegrand m n z := by
  simp [tanhIntegrandExt, hz]

@[simp] theorem tanhIntegrandExt_zero (m n : ℕ) :
    tanhIntegrandExt m n 0 = if m = n then 1 else 0 := by
  simp [tanhIntegrandExt]

/-- The `k`-th imaginary pole `z_k = (k - 1 / 2) * π * i` (`k : ℤ`) of `1 + exp (2 * z)`. -/
def imaginaryPole (k : ℤ) : ℂ :=
  ((k : ℂ) - 1 / 2) * (Real.pi : ℂ) * Complex.I

theorem imaginaryPole_def (k : ℤ) :
    imaginaryPole k = ((k : ℂ) - 1 / 2) * (Real.pi : ℂ) * Complex.I := by rfl

/-- Contour integral of `f : ℂ → ℂ` along the positively oriented upper semicircle of radius `r`
centered at the origin: `∫ θ in 0..π, f (r * exp (θ * i)) * (r * i * exp (θ * i))`. -/
def upperSemicircleIntegral (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      ((r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))

theorem upperSemicircleIntegral_def (r : ℝ) (f : ℂ → ℂ) :
    upperSemicircleIntegral r f =
      ∫ θ in (0 : ℝ)..Real.pi,
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by rfl

/-- The inner triple sum appearing in the residue and closed-form evaluation of `J(m, n)`
for indices `m, j : ℕ`. -/
def resQuadruplicateSum (m j : ℕ) : ℂ :=
  ∑ lam ∈ Finset.range (m + 1),
    ∑ mu ∈ Finset.range (m / 2 + 1),
      ∑ nu ∈ Finset.range (mu + 1),
        (-1 : ℂ) ^ (mu + nu) * ((m : ℂ) / ((m : ℂ) + (mu : ℂ))) *
          (Nat.choose m lam : ℂ) * (Nat.choose (m / 2) mu : ℂ) * (Nat.choose mu nu : ℂ) *
          (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ) : ℤ) : ℂ) ^ (m + mu - j) /
            ((2 : ℂ) ^ (m + mu) * (((m + mu - j).factorial : ℕ) : ℂ))

theorem resQuadruplicateSum_def (m j : ℕ) :
    resQuadruplicateSum m j =
      ∑ lam ∈ Finset.range (m + 1),
        ∑ mu ∈ Finset.range (m / 2 + 1),
          ∑ nu ∈ Finset.range (mu + 1),
            (-1 : ℂ) ^ (mu + nu) * ((m : ℂ) / ((m : ℂ) + (mu : ℂ))) *
              (Nat.choose m lam : ℂ) * (Nat.choose (m / 2) mu : ℂ) * (Nat.choose mu nu : ℂ) *
              (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ) : ℤ) : ℂ) ^ (m + mu - j) /
                ((2 : ℂ) ^ (m + mu) * (((m + mu - j).factorial : ℕ) : ℂ)) := by rfl

/-- The closed-form zeta-value linear combination evaluating `J(m, n)` in Theorem 2 of
Li and Chu (`arXiv:2310.19847v1`). -/
def zetaLinearCombination (m n : ℕ) : ℂ :=
  (Nat.choose (m + m / 2) m : ℂ) *
    ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ j % 2 = m % 2),
      (Ring.choose (-(n : ℤ)) (j - 1) : ℂ) *
        (((2 : ℂ) ^ (n + j - 1) - 1) / (((Real.pi : ℂ) * Complex.I) ^ (n + j - 2))) *
        riemannZeta ((n + j - 1 : ℕ) : ℂ) *
        resQuadruplicateSum m j

theorem zetaLinearCombination_def (m n : ℕ) :
    zetaLinearCombination m n =
      (Nat.choose (m + m / 2) m : ℂ) *
        ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ j % 2 = m % 2),
          (Ring.choose (-(n : ℤ)) (j - 1) : ℂ) *
            (((2 : ℂ) ^ (n + j - 1) - 1) / (((Real.pi : ℂ) * Complex.I) ^ (n + j - 2))) *
            riemannZeta ((n + j - 1 : ℕ) : ℂ) *
            resQuadruplicateSum m j := by rfl

/-- Exponential representation `Complex.tanh z = (exp (2 * z) - 1) / (exp (2 * z) + 1)`
whenever `exp (2 * z) + 1 ≠ 0`. -/
theorem complex_tanh_eq_exp_two_mul {z : ℂ} (hz : Complex.exp (2 * z) + 1 ≠ 0) :
    Complex.tanh z = (Complex.exp (2 * z) - 1) / (Complex.exp (2 * z) + 1) := by
  have hexp_neg : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp_two : Complex.exp (2 * z) = Complex.exp z * Complex.exp z := by
    rw [two_mul, Complex.exp_add]
  have hcos : Complex.exp z + Complex.exp (-z) ≠ 0 := by
    intro h0
    apply hz
    have h1 : Complex.exp z * (Complex.exp z + Complex.exp (-z)) = 0 := by rw [h0, mul_zero]
    rw [mul_add, ← hexp_two, hexp_neg] at h1
    exact h1
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh,
    div_div_div_cancel_right₀ two_ne_zero]
  rw [div_eq_div_iff hcos hz, hexp_two]
  linear_combination -2 * Complex.exp z * hexp_neg

/-- Exponential representation of `tanhIntegrand m n z` away from poles of `tanh z`. -/
theorem tanhIntegrand_eq_exp (m n : ℕ) {z : ℂ} (hz : Complex.exp (2 * z) + 1 ≠ 0) :
    tanhIntegrand m n z =
      (1 / z ^ n) * ((Complex.exp (2 * z) - 1) / (Complex.exp (2 * z) + 1)) ^ m := by
  rw [tanhIntegrand_apply, complex_tanh_eq_exp_two_mul hz, one_div, div_eq_inv_mul, mul_comm]

/-- For `m ≡ n (mod 2)`, `tanhIntegrand m n` is an even function on `ℂ`. -/
theorem tanhIntegrand_neg {m n : ℕ} (hpar : m % 2 = n % 2) (z : ℂ) :
    tanhIntegrand m n (-z) = tanhIntegrand m n z := by
  have hsign : (-1 : ℂ) ^ m = (-1 : ℂ) ^ n := by
    rw [← Nat.mod_add_div m 2, ← Nat.mod_add_div n 2, hpar, pow_add, pow_add, pow_mul, pow_mul]
    norm_num
  have hnum : Complex.tanh (-z) ^ m = (-1 : ℂ) ^ m * Complex.tanh z ^ m := by
    rw [Complex.tanh_neg, neg_eq_neg_one_mul, mul_pow]
  have hden : (-z) ^ n = (-1 : ℂ) ^ n * z ^ n := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [tanhIntegrand_apply, tanhIntegrand_apply, hnum, hden, hsign]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))

/-- On real inputs `x : ℝ`, `tanhIntegrand m n x` equals the real integrand cast to `ℂ`. -/
theorem tanhIntegrand_ofReal (m n : ℕ) (x : ℝ) :
    tanhIntegrand m n (x : ℂ) = ((Real.tanh x ^ m / x ^ n : ℝ) : ℂ) := by
  have hth : Complex.tanh (x : ℂ) = (Real.tanh x : ℂ) := by
    apply Complex.ext
    · exact Complex.tanh_ofReal_re x
    · exact Complex.tanh_ofReal_im x
  rw [tanhIntegrand_apply, hth, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_div]

/-- For `m ≥ n`, `0 ≤ Real.tanh x ^ m / x ^ n ≤ 1` for all `x ∈ (0, 1]`. -/
private lemma real_tanhPow_div_pow_bounds_Ioc {m n : ℕ} (hmn : n ≤ m) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ Real.tanh x ^ m / x ^ n ∧ Real.tanh x ^ m / x ^ n ≤ 1 := by
  have hth0 : 0 ≤ Real.tanh x := Real.tanh_nonneg hx0.le
  have hthx : Real.tanh x ≤ x := Real.tanh_le_self hx0.le
  refine ⟨div_nonneg (pow_nonneg hth0 m) (pow_nonneg hx0.le n), ?_⟩
  rw [div_le_one (pow_pos hx0 n)]
  calc
    Real.tanh x ^ m ≤ x ^ m := pow_le_pow_left₀ hth0 hthx m
    _ ≤ x ^ n := pow_le_pow_of_le_one hx0.le hx1 hmn

/-- For `m ≥ n ≥ 2`, the real integrand `x ↦ Real.tanh x ^ m / x ^ n` is integrable on `(0, ∞)`. -/
theorem integrableOn_real_tanhPow_div_pow {m n : ℕ} (hmn : n ≤ m) (hn : 2 ≤ n) :
    IntegrableOn (fun x : ℝ ↦ Real.tanh x ^ m / x ^ n) (Ioi (0 : ℝ)) := by
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun x : ℝ ↦ Real.tanh x ^ m / x ^ n) (Ioc (0 : ℝ) 1) :=
      (Real.continuous_tanh.pow m).continuousOn.div (continuous_pow n).continuousOn
        (fun x hx ↦ pow_ne_zero n hx.1.ne')
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (real_tanhPow_div_pow_bounds_Ioc hmn hx.1 hx.2).1]
    exact (real_tanhPow_div_pow_bounds_Ioc hmn hx.1 hx.2).2
  · have hlt : (-(n : ℝ)) < -1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (-(n : ℝ))) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hlt zero_lt_one
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.tanh x ^ m / x ^ n) (Ioi (1 : ℝ)) :=
      (Real.continuous_tanh.pow m).continuousOn.div (continuous_pow n).continuousOn
        (fun x hx ↦ pow_ne_zero n (zero_lt_one.trans hx).ne')
    refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hth0 : 0 ≤ Real.tanh x := Real.tanh_nonneg hx0.le
    have hth1 : Real.tanh x ≤ 1 := (Real.tanh_lt_one x).le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hth0 m) (pow_nonneg hx0.le n)),
      Real.rpow_neg hx0.le, Real.rpow_natCast, ← one_div]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hth0 hth1) (pow_nonneg hx0.le n)

end Papers.arxiv_2310_19847
