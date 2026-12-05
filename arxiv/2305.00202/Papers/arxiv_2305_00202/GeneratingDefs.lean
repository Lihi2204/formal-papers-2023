module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "The resolvent kernel on the discrete circle and twisted cosecant sums",
   arXiv:2305.00202, https://arxiv.org/abs/2305.00202, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128454. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2305_00202.Defs

/-!
# Rational Generating Functions, Spectral L-Functions, and Chebyshev Coefficients

Definitions and coefficient formulas for Chebyshev rational generating functions, recurrence
coefficients, spectral $L$-functions (`spectralL`, `oddSpectralL`, `doubleArgSpectralL`,
`shiftedSpectralL`), and Chebyshev polynomial Taylor and power-basis coefficients.

## Main declarations

* **Rational generating functions and recurrence coefficients**: `resolventRat`,
  `resolventRat_def`, `resolventRatUntwisted`, `resolventRatUntwisted_def`,
  `resolventRatUntwisted_eq_resolventRat_zero`, `cosecGenRat`, `cosecGenRat_def`,
  `cosecGenRatUntwisted`, `cosecGenRatUntwisted_def`, `secGenRat`, `secGenRat_def`,
  `secGenRat_eq_cosecGenRat`, `doubleSecGenRat`, `doubleSecGenRat_def`, `doubleCosecGenRat`,
  `doubleCosecGenRat_def`, `doubleCosecGenRatUntwisted`, `doubleCosecGenRatUntwisted_def`,
  `cosecRecCoeff`, `cosecRecCoeff_def`, `twistedCosecRecCoeff`, `twistedCosecRecCoeff_def`,
  `doubleSecRecCoeff`, `doubleSecRecCoeff_def`.
* **Spectral $L$-functions**: `spectralL`, `spectralL_def`, `oddSpectralL`, `oddSpectralL_def`,
  `doubleArgSpectralL`, `doubleArgSpectralL_def`, `shiftedSpectralL`, `shiftedSpectralL_def`,
  `spectralL_natCast`, `shiftedSpectralL_eq_sum_range`, `spectralL_eq_zero_of_odd`,
  `oddSpectralL_eq_zero_of_even`, `doubleArgSpectralL_eq_zero_of_odd`.
* **Chebyshev Taylor and power-basis coefficients**: `chebTCoeffOne`, `chebTCoeffOne_def`,
  `chebTCoeffOne_zero`, `chebTCoeffOne_eq_zero_of_lt`, `chebTCoeffOneTilde`,
  `chebTCoeffOneTilde_def`, `chebTCoeffOneTilde_zero`, `chebTCoeffOneTilde_succ`,
  `chebUCoeffOne`, `chebUCoeffOne_def`, `chebUCoeffOne_neg_one`, `chebUCoeffOne_eq_zero_of_lt`,
  `chebUCoeffOne_eq_prod_succ`, `chebTCoeffZero`, `chebTCoeffZero_def`,
  `chebTCoeffZero_zero_left`, `chebTCoeffZero_eq_zero_of_lt`, `chebUCoeffZero`,
  `chebUCoeffZero_def`, `chebUCoeffZero_neg_one`, `chebUCoeffZero_eq_zero_of_lt`,
  `coeff_taylor_one_T`, `coeff_taylor_one_U`, `coeff_U_eq_chebUCoeffZero`,
  `coeff_T_eq_chebTCoeffZero`, `coeff_taylor_one_T_complex`, `coeff_taylor_one_U_complex`,
  `coeff_T_complex`, `coeff_U_complex`.

## Source correspondence

Corresponds to `main.tex` Sections 1, 4, 5, 6, and 7.3:
equations `(392)` and `(398)`, Theorem `\label{thm: main}`, Theorem `\label{thm: main2}`,
Section 6 `\label{sec: mult twist}`, Section 7.2 `\label{sec: dif int resp to beta}`, and
Section 7.3 `\label{appendix: Cheb pol}`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00202

open scoped Polynomial

noncomputable section

/-! ### Section 4: Rational Generating Functions & Recurrence Coefficients -/

section RationalGenFuns

/-- Twisted resolvent rational function `F_{m,r}(s, β)` in terms of Chebyshev polynomials. -/
def resolventRat (m : ℕ) (r : ℤ) (β : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
    (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval (s + 1) +
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
          (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval (s + 1)) /
      ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) -
        Complex.cos (2 * Real.pi * (β : ℂ))))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.resolventRat`. -/
theorem resolventRat_def (m : ℕ) (r : ℤ) (β : ℝ) (s : ℂ) :
    resolventRat m r β s =
      Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval (s + 1) +
            Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
              (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval (s + 1)) /
          ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) -
            Complex.cos (2 * Real.pi * (β : ℂ)))) := rfl

/-- Untwisted resolvent rational function `F_{m,r}(s)` with the `1 / (m s)` pole subtracted. -/
def resolventRatUntwisted (m : ℕ) (r : ℤ) (s : ℂ) : ℂ :=
  ((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval (s + 1) +
      (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval (s + 1)) /
    ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) - 1) - ((m : ℂ) * s)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2305_00202.resolventRatUntwisted`. -/
theorem resolventRatUntwisted_def (m : ℕ) (r : ℤ) (s : ℂ) :
    resolventRatUntwisted m r s =
      ((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval (s + 1) +
          (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval (s + 1)) /
        ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) - 1) - ((m : ℂ) * s)⁻¹ := rfl

/-- `resolventRatUntwisted m r s` equals `resolventRat m r 0 s - ((m : ℂ) * s)⁻¹`. -/
theorem resolventRatUntwisted_eq_resolventRat_zero (m : ℕ) (r : ℤ) (s : ℂ) :
    resolventRatUntwisted m r s = resolventRat m r 0 s - ((m : ℂ) * s)⁻¹ := by
  simp [resolventRatUntwisted_def, resolventRat_def]

/-- Rational generating function `f_{m,r}(s, β)` for twisted cosecant sums of even powers. -/
def cosecGenRat (m : ℕ) (r : ℤ) (β : ℝ) (s : ℂ) : ℂ :=
  2 * resolventRat m r β (-2 * s)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.cosecGenRat`. -/
theorem cosecGenRat_def (m : ℕ) (r : ℤ) (β : ℝ) (s : ℂ) :
    cosecGenRat m r β s = 2 * resolventRat m r β (-2 * s) := rfl

/-- Rational generating function `f_{m,r}(s)` for unshifted twisted cosecant sums. -/
def cosecGenRatUntwisted (m : ℕ) (r : ℤ) (s : ℂ) : ℂ :=
  2 * resolventRatUntwisted m r (-2 * s)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.cosecGenRatUntwisted`. -/
theorem cosecGenRatUntwisted_def (m : ℕ) (r : ℤ) (s : ℂ) :
    cosecGenRatUntwisted m r s = 2 * resolventRatUntwisted m r (-2 * s) := rfl

/-- Rational generating function `h_{m,r}(s, α)` for twisted secant sums of even powers. -/
def secGenRat (m : ℕ) (r : ℤ) (α : ℝ) (s : ℂ) : ℂ :=
  2 * (-1 : ℂ) ^ remMod m r *
    Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
    (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval (1 - 2 * s) +
        (-1 : ℂ) ^ m * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
          (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval (1 - 2 * s)) /
      ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (1 - 2 * s) -
        (-1 : ℂ) ^ m * Complex.cos (2 * Real.pi * (α : ℂ))))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.secGenRat`. -/
theorem secGenRat_def (m : ℕ) (r : ℤ) (α : ℝ) (s : ℂ) :
    secGenRat m r α s =
      2 * (-1 : ℂ) ^ remMod m r *
        Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval (1 - 2 * s) +
            (-1 : ℂ) ^ m * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
              (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval (1 - 2 * s)) /
          ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (1 - 2 * s) -
            (-1 : ℂ) ^ m * Complex.cos (2 * Real.pi * (α : ℂ)))) := rfl

private lemma cexp_int_mul_pi_mul_I (r : ℤ) :
    Complex.exp ((r : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ r := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma neg_one_zpow_neg (r : ℤ) : (-1 : ℂ) ^ (-r) = (-1 : ℂ) ^ r := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma ccos_sub_nat_mul_pi (z : ℂ) (m : ℕ) :
    Complex.cos (z - (m : ℂ) * Real.pi) = (-1 : ℂ) ^ m * Complex.cos z := by
  have hcos : Complex.cos ((m : ℂ) * Real.pi) = (-1 : ℂ) ^ m := by
    have h := congrArg (Complex.ofReal : ℝ → ℂ) (Real.cos_nat_mul_pi m); push_cast at h; exact h
  have hsin : Complex.sin ((m : ℂ) * Real.pi) = 0 := by
    have h := congrArg (Complex.ofReal : ℝ → ℂ) (Real.sin_nat_mul_pi m); push_cast at h; exact h
  rw [Complex.cos_sub, hcos, hsin]; ring

/-- Shift identity relating `secGenRat m r α s` and `cosecGenRat m r (α - m / 2) s` for `1 ≤ m`. -/
theorem secGenRat_eq_cosecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (α : ℝ) (s : ℂ) :
    secGenRat m r α s = cosecGenRat m r (α - (m : ℝ) / 2) s := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp1 :
      Complex.exp (-2 * Real.pi * Complex.I * ((α - (m : ℝ) / 2 : ℝ) : ℂ) *
          (remMod m r : ℂ) / (m : ℂ)) =
        (-1 : ℂ) ^ remMod m r *
          Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (remMod m r : ℂ) / (m : ℂ)) := by
    have harg :
        -2 * (Real.pi : ℂ) * Complex.I * ((α - (m : ℝ) / 2 : ℝ) : ℂ) * (remMod m r : ℂ) / (m : ℂ) =
          -2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (remMod m r : ℂ) / (m : ℂ) +
            (remMod m r : ℂ) * (Real.pi * Complex.I) := by push_cast; field_simp [hm0]; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, mul_comm]
  have hexp2 :
      Complex.exp (2 * Real.pi * Complex.I * ((α - (m : ℝ) / 2 : ℝ) : ℂ)) =
        (-1 : ℂ) ^ m * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) := by
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * ((α - (m : ℝ) / 2 : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) + ((-m : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, cexp_int_mul_pi_mul_I, neg_one_zpow_neg, zpow_natCast, mul_comm]
  have hcos :
      Complex.cos (2 * Real.pi * ((α - (m : ℝ) / 2 : ℝ) : ℂ)) =
        (-1 : ℂ) ^ m * Complex.cos (2 * Real.pi * (α : ℂ)) := by
    have harg : 2 * (Real.pi : ℂ) * ((α - (m : ℝ) / 2 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * (α : ℂ) - (m : ℂ) * Real.pi := by push_cast; ring
    rw [harg, ccos_sub_nat_mul_pi]
  rw [secGenRat_def, cosecGenRat_def, resolventRat_def, hexp1, hexp2, hcos,
    show -2 * s + 1 = 1 - 2 * s by ring]; ring

/-- Rational generating function `\tilde{f}_{m,r}(z, α)` for shifted double-argument secant sums.
-/
def doubleSecGenRat (m : ℕ) (r : ℤ) (α : ℝ) (z : ℂ) : ℂ :=
  resolventRat m r α (z - 1)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.doubleSecGenRat`. -/
theorem doubleSecGenRat_def (m : ℕ) (r : ℤ) (α : ℝ) (z : ℂ) :
    doubleSecGenRat m r α z = resolventRat m r α (z - 1) := rfl

/-- Rational generating function `\tilde{h}_{m,r}(z, β)` for shifted double-argument cosecant sums
(repairing the missing `-m / 4` shift in the source exponentials). -/
def doubleCosecGenRat (m : ℕ) (r : ℤ) (β : ℝ) (z : ℂ) : ℂ :=
  resolventRat m r (β - (m : ℝ) / 4) (z - 1)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.doubleCosecGenRat`. -/
theorem doubleCosecGenRat_def (m : ℕ) (r : ℤ) (β : ℝ) (z : ℂ) :
    doubleCosecGenRat m r β z = resolventRat m r (β - (m : ℝ) / 4) (z - 1) := rfl

/-- Rational generating function `\tilde{h}_{m,r}(z)` for unshifted double-argument cosecant sums
(repairing the pole residue at `j = m / 2` for even `m`). -/
def doubleCosecGenRatUntwisted (m : ℕ) (r : ℤ) (z : ℂ) : ℂ :=
  resolventRat m r ((m : ℝ) / 4) (z - 1) -
    (if Even m then 1 + (-1 : ℂ) ^ r else 1) / ((m : ℂ) * z)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.doubleCosecGenRatUntwisted`. -/
theorem doubleCosecGenRatUntwisted_def (m : ℕ) (r : ℤ) (z : ℂ) :
    doubleCosecGenRatUntwisted m r z =
      resolventRat m r ((m : ℝ) / 4) (z - 1) -
        (if Even m then 1 + (-1 : ℂ) ^ r else 1) / ((m : ℂ) * z) := rfl

/-- Normalized recurrence coefficient `c_{m,r}(n) = (-1)^n 2^{-(n+1)} C_{m,r}(n+1)`. -/
def cosecRecCoeff (m : ℕ) (r : ℤ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) * untwistedCosecSum m r (n + 1)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.cosecRecCoeff`. -/
theorem cosecRecCoeff_def (m : ℕ) (r : ℤ) (n : ℕ) :
    cosecRecCoeff m r n = (-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) * untwistedCosecSum m r (n + 1) := rfl

/-- Normalized recurrence coefficient
`c_{m,r}(β, n) = e^{2π i β ℓ / m} (-1)^n 2^{-(n+1)} C_{m,r}(β, n+1)`. -/
def twistedCosecRecCoeff (m : ℕ) (r : ℤ) (β : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
    (-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) * twistedCosecSum m r β (n + 1)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.twistedCosecRecCoeff`. -/
theorem twistedCosecRecCoeff_def (m : ℕ) (r : ℤ) (β : ℝ) (n : ℕ) :
    twistedCosecRecCoeff m r β n =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
        (-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) * twistedCosecSum m r β (n + 1) := rfl

/-- Normalized recurrence coefficient
`\tilde{c}_{m,r}(α, n) = -e^{2π i α ℓ / m} \tilde{S}_{m,r}(α, n+1)`. -/
def doubleSecRecCoeff (m : ℕ) (r : ℤ) (α : ℝ) (n : ℕ) : ℂ :=
  -Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
    doubleArgSecSum m r α (n + 1)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.doubleSecRecCoeff`. -/
theorem doubleSecRecCoeff_def (m : ℕ) (r : ℤ) (α : ℝ) (n : ℕ) :
    doubleSecRecCoeff m r α n =
      -Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
        doubleArgSecSum m r α (n + 1) := rfl

end RationalGenFuns

/-! ### Section 5: Spectral $L$-Functions -/

section SpectralL

/-- Spectral $L$-function `L_{X_m}(s, χ)` of the discrete circle. -/
def spectralL (m : ℕ) (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.Ico 1 m,
    χ j * (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.spectralL`. -/
theorem spectralL_def (m : ℕ) (χ : DirichletCharacter ℂ m) (s : ℂ) :
    spectralL m χ s =
      ∑ j ∈ Finset.Ico 1 m,
        χ j * (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s) := rfl

/-- Odd-character spectral $L$-function `\tilde{L}_{X_m}(s, χ)` with cotangent factor. -/
def oddSpectralL (m : ℕ) (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.Ico 1 m,
    χ j * (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s) *
      (Real.cot ((j : ℝ) * Real.pi / m) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.oddSpectralL`. -/
theorem oddSpectralL_def (m : ℕ) (χ : DirichletCharacter ℂ m) (s : ℂ) :
    oddSpectralL m χ s =
      ∑ j ∈ Finset.Ico 1 m,
        χ j * (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s) *
          (Real.cot ((j : ℝ) * Real.pi / m) : ℂ) := rfl

/-- Double-argument secant spectral $L$-function `\hat{L}_{X_m}(n, χ)` at integer arguments. -/
def doubleArgSpectralL (m : ℕ) (χ : DirichletCharacter ℂ m) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Ico 1 m,
    χ j * (((Real.cos (2 * (j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ n

/-- Definitional unfolding of `Papers.arxiv_2305_00202.doubleArgSpectralL`. -/
theorem doubleArgSpectralL_def (m : ℕ) (χ : DirichletCharacter ℂ m) (n : ℕ) :
    doubleArgSpectralL m χ n =
      ∑ j ∈ Finset.Ico 1 m,
        χ j * (((Real.cos (2 * (j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ n := rfl

/-- Shifted spectral $L$-function `L_{X_m}(s, χ, β)` summed over `1 ≤ j < m`. -/
def shiftedSpectralL (m : ℕ) (χ : DirichletCharacter ℂ m) (β : ℝ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.Ico 1 m,
    χ j * (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.shiftedSpectralL`. -/
theorem shiftedSpectralL_def (m : ℕ) (χ : DirichletCharacter ℂ m) (β : ℝ) (s : ℂ) :
    shiftedSpectralL m χ β s =
      ∑ j ∈ Finset.Ico 1 m,
        χ j * (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s) := rfl

/-- At natural arguments `n : ℕ`, `spectralL m χ (n : ℂ)` reduces to the power `^ (2 * n)`. -/
theorem spectralL_natCast (m : ℕ) (χ : DirichletCharacter ℂ m) (n : ℕ) :
    spectralL m χ (n : ℂ) =
      ∑ j ∈ Finset.Ico 1 m,
        χ j * (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * n) := by
  rw [spectralL_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show 2 * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]

/-- For `1 < m`, `shiftedSpectralL m χ β s` equals the full sum over `Finset.range m` because
`χ 0 = 0`. -/
theorem shiftedSpectralL_eq_sum_range {m : ℕ} (hm : 1 < m) (χ : DirichletCharacter ℂ m)
    (β : ℝ) (s : ℂ) :
    shiftedSpectralL m χ β s =
      ∑ j ∈ Finset.range m,
        χ j * (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s) := by
  rw [shiftedSpectralL_def, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
  have h0 : χ ((0 : ℕ) : ZMod m) = 0 := by simpa using χ.map_zero' (by omega)
  rw [h0, zero_mul, zero_add]

private lemma sum_Ico_one_eq_zero_of_reflect (m : ℕ) (f : ℕ → ℂ)
    (hf : ∀ j ∈ Finset.Ico 1 m, f (m - j) = -f j) :
    ∑ j ∈ Finset.Ico 1 m, f j = 0 := by
  have hsum : ∑ j ∈ Finset.Ico 1 m, f j = ∑ j ∈ Finset.Ico 1 m, (-f j) := by
    refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro i hi; rw [Finset.mem_Ico] at hi
      exact ⟨m - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [hf j hj, neg_neg]
  rw [Finset.sum_neg_distrib] at hsum
  exact (mul_eq_zero.mp (show (2 : ℂ) * ∑ j ∈ Finset.Ico 1 m, f j = 0 by
    linear_combination hsum)).resolve_left two_ne_zero

private lemma char_cast_sub {m : ℕ} (χ : DirichletCharacter ℂ m) {j : ℕ} (hj : j ≤ m) :
    χ ((m - j : ℕ) : ZMod m) = χ (-(j : ZMod m)) := by
  rw [Nat.cast_sub hj, ZMod.natCast_self, zero_sub]

/-- For an odd Dirichlet character `χ`, `spectralL m χ s = 0`. -/
theorem spectralL_eq_zero_of_odd {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : χ.Odd) (s : ℂ) :
    spectralL m χ s = 0 := by
  rw [spectralL_def]; refine sum_Ico_one_eq_zero_of_reflect m _ fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have harg : ((m - j : ℕ) : ℝ) * Real.pi / m = Real.pi - (j : ℝ) * Real.pi / m := by
    rw [Nat.cast_sub hj.2.le]; field_simp [show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
  rw [char_cast_sub χ hj.2.le, hχ.eval_neg, harg, Real.sin_pi_sub]; ring

/-- For an even Dirichlet character `χ`, `oddSpectralL m χ s = 0`. -/
theorem oddSpectralL_eq_zero_of_even {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : χ.Even) (s : ℂ) :
    oddSpectralL m χ s = 0 := by
  rw [oddSpectralL_def]; refine sum_Ico_one_eq_zero_of_reflect m _ fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have harg : ((m - j : ℕ) : ℝ) * Real.pi / m = Real.pi - (j : ℝ) * Real.pi / m := by
    rw [Nat.cast_sub hj.2.le]; field_simp [show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
  have hcot : Real.cot (Real.pi - (j : ℝ) * Real.pi / m) = -Real.cot ((j : ℝ) * Real.pi / m) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      neg_div]
  rw [char_cast_sub χ hj.2.le, hχ.eval_neg, harg, Real.sin_pi_sub, hcot, Complex.ofReal_neg]; ring

/-- For an odd Dirichlet character `χ`, `doubleArgSpectralL m χ n = 0`. -/
theorem doubleArgSpectralL_eq_zero_of_odd {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : χ.Odd) (n : ℕ) : doubleArgSpectralL m χ n = 0 := by
  rw [doubleArgSpectralL_def]; refine sum_Ico_one_eq_zero_of_reflect m _ fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have harg :
      2 * ((m - j : ℕ) : ℝ) * Real.pi / m = 2 * Real.pi - 2 * (j : ℝ) * Real.pi / m := by
    rw [Nat.cast_sub hj.2.le]; field_simp [show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
  rw [char_cast_sub χ hj.2.le, hχ.eval_neg, harg, Real.cos_two_pi_sub]; ring

end SpectralL

/-! ### Section 6: Chebyshev Taylor & Power-Basis Coefficients -/

section ChebyshevCoefficients

/-- Taylor coefficient `a_n(k)` of `T_n(z)` at `z = 1`. -/
def chebTCoeffOne (n k : ℕ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∏ j ∈ Finset.range k, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) / (2 * (j : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.chebTCoeffOne`. -/
theorem chebTCoeffOne_def (n k : ℕ) :
    chebTCoeffOne n k =
      (k.factorial : ℝ)⁻¹ *
        ∏ j ∈ Finset.range k, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) / (2 * (j : ℝ) + 1) := rfl

@[simp]
theorem chebTCoeffOne_zero (n : ℕ) : chebTCoeffOne n 0 = 1 := by simp [chebTCoeffOne_def]

/-- For `n < k`, the Taylor coefficient `chebTCoeffOne n k` vanishes. -/
theorem chebTCoeffOne_eq_zero_of_lt {n k : ℕ} (hk : n < k) : chebTCoeffOne n k = 0 := by
  rw [chebTCoeffOne_def, Finset.prod_eq_zero (i := n) (Finset.mem_range.mpr hk) (by simp),
    mul_zero]

/-- Modified denominator coefficient `\tilde{a}_n(k)` taking `1 - cos (2π β)` at `k = 0`. -/
def chebTCoeffOneTilde (n : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 - Real.cos (2 * Real.pi * β) else chebTCoeffOne n k

/-- Definitional unfolding of `Papers.arxiv_2305_00202.chebTCoeffOneTilde`. -/
theorem chebTCoeffOneTilde_def (n : ℕ) (β : ℝ) (k : ℕ) :
    chebTCoeffOneTilde n β k =
      if k = 0 then 1 - Real.cos (2 * Real.pi * β) else chebTCoeffOne n k := rfl

@[simp]
theorem chebTCoeffOneTilde_zero (n : ℕ) (β : ℝ) :
    chebTCoeffOneTilde n β 0 = 1 - Real.cos (2 * Real.pi * β) := by
  simp [chebTCoeffOneTilde_def]

@[simp]
theorem chebTCoeffOneTilde_succ (n : ℕ) (β : ℝ) (k : ℕ) :
    chebTCoeffOneTilde n β (k + 1) = chebTCoeffOne n (k + 1) := by
  simp [chebTCoeffOneTilde_def]

/-- Taylor coefficient `b_n(k)` of `U_n(z)` at `z = 1`, defined for `n : ℤ` so `U_{-1} = 0` is
handled seamlessly. -/
def chebUCoeffOne (n : ℤ) (k : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (k.factorial : ℝ)⁻¹ *
    ∏ j ∈ Finset.range k, (((n : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2) / (2 * (j : ℝ) + 3)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.chebUCoeffOne`. -/
theorem chebUCoeffOne_def (n : ℤ) (k : ℕ) :
    chebUCoeffOne n k =
      ((n : ℝ) + 1) * (k.factorial : ℝ)⁻¹ *
        ∏ j ∈ Finset.range k, (((n : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2) / (2 * (j : ℝ) + 3) := rfl

@[simp]
theorem chebUCoeffOne_neg_one (k : ℕ) : chebUCoeffOne (-1) k = 0 := by simp [chebUCoeffOne_def]

/-- For `0 ≤ n` and `n < k`, the Taylor coefficient `chebUCoeffOne n k` vanishes. -/
theorem chebUCoeffOne_eq_zero_of_lt {n : ℤ} (hn : 0 ≤ n) {k : ℕ} (hk : n < k) :
    chebUCoeffOne n k = 0 := by
  rw [chebUCoeffOne_def]
  have hmem : n.toNat ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hzero :
      ((((n : ℝ) + 1) ^ 2 - ((n.toNat : ℝ) + 1) ^ 2) / (2 * (n.toNat : ℝ) + 3)) = 0 := by
    have hn_cast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [hn_cast, sub_self, zero_div]
  rw [Finset.prod_eq_zero hmem hzero, mul_zero]

/-- Product-from-zero form of `chebUCoeffOne n k` for `0 ≤ n`. -/
theorem chebUCoeffOne_eq_prod_succ {n : ℤ} (hn : 0 ≤ n) (k : ℕ) :
    chebUCoeffOne n k =
      (((n : ℝ) + 1) * (k.factorial : ℝ))⁻¹ *
        ∏ j ∈ Finset.range (k + 1), (((n : ℝ) + 1) ^ 2 - (j : ℝ) ^ 2) / (2 * (j : ℝ) + 1) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set P : ℝ := ∏ j ∈ Finset.range k, (((n : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2) / (2 * (j : ℝ) + 3)
  rw [chebUCoeffOne_def, Finset.prod_range_succ']
  simp only [Nat.cast_zero, zero_pow two_ne_zero, sub_zero, mul_zero, zero_add, div_one]
  change ((n : ℝ) + 1) * (k.factorial : ℝ)⁻¹ * P =
    (((n : ℝ) + 1) * (k.factorial : ℝ))⁻¹ *
      ((∏ x ∈ Finset.range k,
        (((n : ℝ) + 1) ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2) / (2 * ((x + 1 : ℕ) : ℝ) + 1)) *
          ((n : ℝ) + 1) ^ 2)
  have hprod :
      ∏ x ∈ Finset.range k,
          (((n : ℝ) + 1) ^ 2 - ((x + 1 : ℕ) : ℝ) ^ 2) / (2 * ((x + 1 : ℕ) : ℝ) + 1) = P := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast; ring
  rw [hprod, mul_inv]; field_simp [hn1]

/-- Monomial coefficient `t_n(j)` of `T_n(z)` at `z = 0`, guarded at `n = 0`. -/
def chebTCoeffZero (n j : ℕ) : ℝ :=
  if n = 0 then (if j = 0 then 1 else 0)
  else if j ≤ n ∧ j % 2 = n % 2 then
    (-1 : ℝ) ^ ((n - j) / 2) * ((n : ℝ) / ((n : ℝ) + (j : ℝ))) *
      (Nat.choose ((n + j) / 2) ((n - j) / 2) : ℝ) * (2 : ℝ) ^ j
  else 0

/-- Definitional unfolding of `Papers.arxiv_2305_00202.chebTCoeffZero`. -/
theorem chebTCoeffZero_def (n j : ℕ) :
    chebTCoeffZero n j =
      if n = 0 then (if j = 0 then 1 else 0)
      else if j ≤ n ∧ j % 2 = n % 2 then
        (-1 : ℝ) ^ ((n - j) / 2) * ((n : ℝ) / ((n : ℝ) + (j : ℝ))) *
          (Nat.choose ((n + j) / 2) ((n - j) / 2) : ℝ) * (2 : ℝ) ^ j
      else 0 := rfl

@[simp]
theorem chebTCoeffZero_zero_left (j : ℕ) : chebTCoeffZero 0 j = if j = 0 then 1 else 0 := by
  simp [chebTCoeffZero_def]

/-- For `n < j`, the monomial coefficient `chebTCoeffZero n j` vanishes. -/
theorem chebTCoeffZero_eq_zero_of_lt {n j : ℕ} (hj : n < j) : chebTCoeffZero n j = 0 := by
  rw [chebTCoeffZero_def]
  by_cases hn : n = 0
  · subst hn; simp [show j ≠ 0 by omega]
  · simp [hn, show ¬ (j ≤ n ∧ j % 2 = n % 2) by omega]

/-- Monomial coefficient `u_n(j)` of `U_n(z)` at `z = 0`, guarded by `0 ≤ n`. -/
def chebUCoeffZero (n : ℤ) (j : ℕ) : ℝ :=
  if 0 ≤ n then
    if j ≤ n.toNat ∧ j % 2 = n.toNat % 2 then
      (-1 : ℝ) ^ ((n.toNat - j) / 2) *
        (Nat.choose ((n.toNat + j) / 2) ((n.toNat - j) / 2) : ℝ) * (2 : ℝ) ^ j
    else 0
  else 0

/-- Definitional unfolding of `Papers.arxiv_2305_00202.chebUCoeffZero`. -/
theorem chebUCoeffZero_def (n : ℤ) (j : ℕ) :
    chebUCoeffZero n j =
      if 0 ≤ n then
        if j ≤ n.toNat ∧ j % 2 = n.toNat % 2 then
          (-1 : ℝ) ^ ((n.toNat - j) / 2) *
            (Nat.choose ((n.toNat + j) / 2) ((n.toNat - j) / 2) : ℝ) * (2 : ℝ) ^ j
        else 0
      else 0 := rfl

@[simp]
theorem chebUCoeffZero_neg_one (j : ℕ) : chebUCoeffZero (-1) j = 0 := by simp [chebUCoeffZero_def]

/-- For `0 ≤ n` and `n < j`, the monomial coefficient `chebUCoeffZero n j` vanishes. -/
theorem chebUCoeffZero_eq_zero_of_lt {n : ℤ} (hn : 0 ≤ n) {j : ℕ} (hj : n < j) :
    chebUCoeffZero n j = 0 := by
  have hneg : ¬ (j ≤ n.toNat ∧ j % 2 = n.toNat % 2) := by omega
  simp only [chebUCoeffZero_def, hn, ↓reduceIte, hneg]

private lemma coeff_taylor_one_eq_div_factorial (p : ℝ[X]) (k : ℕ) :
    (Polynomial.taylor 1 p).coeff k =
      (k.factorial : ℝ)⁻¹ * (Polynomial.derivative^[k] p).eval 1 := by
  rw [Polynomial.taylor_coeff]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsmul :
      (k.factorial : ℝ) * (Polynomial.hasseDeriv k p).eval 1 =
        (Polynomial.derivative^[k] p).eval 1 := by
    have hd := congrArg (Polynomial.evalRingHom (1 : ℝ))
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) k) p)
    simpa [LinearMap.smul_apply, map_nsmul, nsmul_eq_mul] using hd
  rw [← hsmul, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- The `k`-th Taylor coefficient of `T_n` at `1` equals `chebTCoeffOne n k`. -/
theorem coeff_taylor_one_T (n k : ℕ) :
    (Polynomial.taylor 1 (Polynomial.Chebyshev.T ℝ n)).coeff k = chebTCoeffOne n k := by
  rw [coeff_taylor_one_eq_div_factorial,
    Polynomial.Chebyshev.iterate_derivative_T_eval_one_eq_div, chebTCoeffOne_def,
    Finset.prod_div_distrib]
  congr 1; push_cast; rfl

/-- The `k`-th Taylor coefficient of `U_n` at `1` equals `chebUCoeffOne n k`. -/
theorem coeff_taylor_one_U (n : ℤ) (k : ℕ) :
    (Polynomial.taylor 1 (Polynomial.Chebyshev.U ℝ n)).coeff k = chebUCoeffOne n k := by
  rw [coeff_taylor_one_eq_div_factorial,
    Polynomial.Chebyshev.iterate_derivative_U_eval_one_eq_div, chebUCoeffOne_def,
    Finset.prod_div_distrib]
  push_cast; ring

private lemma chebUCoeffZero_nat_of_mem {m j : ℕ} (hle : j ≤ m) (hpar : j % 2 = m % 2) :
    chebUCoeffZero m j = (-1 : ℝ) ^ ((m - j) / 2) *
      (Nat.choose ((m + j) / 2) ((m - j) / 2) : ℝ) * (2 : ℝ) ^ j := by
  simp only [chebUCoeffZero_def, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hle, hpar,
    and_self]

private lemma chebUCoeffZero_nat_of_not_mem {m j : ℕ} (h : ¬ (j ≤ m ∧ j % 2 = m % 2)) :
    chebUCoeffZero m j = 0 := by
  simp only [chebUCoeffZero_def, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, h]

private lemma chebTCoeffZero_of_pos_of_mem {n j : ℕ} (hn : n ≠ 0) (hle : j ≤ n)
    (hpar : j % 2 = n % 2) :
    chebTCoeffZero n j = (-1 : ℝ) ^ ((n - j) / 2) * ((n : ℝ) / ((n : ℝ) + (j : ℝ))) *
      (Nat.choose ((n + j) / 2) ((n - j) / 2) : ℝ) * (2 : ℝ) ^ j := by
  simp only [chebTCoeffZero_def, hn, ↓reduceIte, hle, hpar, and_self]

private lemma chebTCoeffZero_of_pos_of_not_mem {n j : ℕ} (hn : n ≠ 0)
    (h : ¬ (j ≤ n ∧ j % 2 = n % 2)) : chebTCoeffZero n j = 0 := by
  simp only [chebTCoeffZero_def, hn, ↓reduceIte, h]

private lemma coeff_U_nat_eq_chebUCoeffZero (m j : ℕ) :
    (Polynomial.Chebyshev.U ℝ m).coeff j = chebUCoeffZero m j := by
  induction m using Nat.twoStepInduction generalizing j with
  | zero =>
    conv_lhs => rw [show ((0 : ℕ) : ℤ) = 0 from rfl, Polynomial.Chebyshev.U_zero,
      Polynomial.coeff_one]
    by_cases hj : j = 0
    · subst hj; rw [chebUCoeffZero_nat_of_mem (le_refl 0) rfl]; simp
    · rw [chebUCoeffZero_nat_of_not_mem (by omega)]; simp [hj]
  | one =>
    conv_lhs => rw [show ((1 : ℕ) : ℤ) = 1 from rfl, Polynomial.Chebyshev.U_one,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X]
    rcases j with _ | _ | j
    · rw [chebUCoeffZero_nat_of_not_mem (by omega)]; simp
    · rw [chebUCoeffZero_nat_of_mem (le_refl 1) rfl]; simp
    · rw [chebUCoeffZero_nat_of_not_mem (by omega)]; simp
  | more k ih1 ih2 =>
    have hrec :
        Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (k : ℤ) := by
      have h := Polynomial.Chebyshev.U_add_two ℝ k; push_cast at h ⊢; exact h
    rw [hrec, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_ofNat_mul]
    rcases j with _ | j
    · rw [Polynomial.coeff_X_mul_zero, mul_zero, zero_sub, ih1 0]
      rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [chebUCoeffZero_nat_of_mem (by omega) (by omega),
          chebUCoeffZero_nat_of_mem (by omega) (by omega)]
        simp [show (q + q + 2) / 2 = q + 1 by omega, show (q + q) / 2 = q by omega, pow_succ]
      · rw [chebUCoeffZero_nat_of_not_mem (by omega), chebUCoeffZero_nat_of_not_mem (by omega),
          neg_zero]
    · rw [Polynomial.coeff_X_mul, ih2 j, ih1 (j + 1)]
      by_cases hcond : j + 1 ≤ k + 2 ∧ (j + 1) % 2 = (k + 2) % 2
      · rw [chebUCoeffZero_nat_of_mem hcond.1 hcond.2,
          chebUCoeffZero_nat_of_mem (by omega) (by omega)]
        by_cases hjk : j + 1 ≤ k
        · rw [chebUCoeffZero_nat_of_mem hjk (by omega)]
          set a : ℕ := (k + 1 + j) / 2
          set b : ℕ := (k + 2 - (j + 1)) / 2
          have hb_pos : 1 ≤ b := by omega
          have ha1 : (k + 2 + (j + 1)) / 2 = a + 1 := by omega
          have ha3 : (k + (j + 1)) / 2 = a := by omega
          have hb1 : (k + 1 - j) / 2 = b := by omega
          have hb2 : (k - (j + 1)) / 2 = b - 1 := by omega
          have hchoose :
              Nat.choose (a + 1) b = Nat.choose a (b - 1) + Nat.choose a b := by
            conv_lhs => rw [show b = Nat.succ (b - 1) by omega, Nat.choose_succ_succ,
              Nat.succ_eq_add_one]
            rw [Nat.sub_add_cancel hb_pos, add_comm]
          have hpow1 : (-1 : ℝ) ^ b = -((-1 : ℝ) ^ (b - 1)) := by
            conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
            ring
          rw [ha1, ha3, hb1, hb2, hchoose, hpow1, pow_succ (2 : ℝ) j]
          push_cast; ring
        · have hj_eq : j = k + 1 := by omega
          subst hj_eq
          rw [chebUCoeffZero_nat_of_not_mem (by omega)]
          simp only [Nat.sub_self, show k + 2 - (k + 1 + 1) = 0 by omega, Nat.zero_div, pow_zero,
            Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, sub_zero]
          rw [show k + 1 + 1 = k + 2 by omega, pow_succ']; ring
      · rw [chebUCoeffZero_nat_of_not_mem hcond, chebUCoeffZero_nat_of_not_mem (by omega),
          chebUCoeffZero_nat_of_not_mem (by omega)]; ring

/-- For `-1 ≤ n`, the `j`-th monomial coefficient of `U_n` equals `chebUCoeffZero n j`. -/
theorem coeff_U_eq_chebUCoeffZero {n : ℤ} (hn : -1 ≤ n) (j : ℕ) :
    (Polynomial.Chebyshev.U ℝ n).coeff j = chebUCoeffZero n j := by
  rcases eq_or_lt_of_le hn with rfl | hn_pos
  · rw [Polynomial.Chebyshev.U_neg_one, Polynomial.coeff_zero, chebUCoeffZero_neg_one]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  exact coeff_U_nat_eq_chebUCoeffZero m j

/-- The `j`-th monomial coefficient of `T_n` equals `chebTCoeffZero n j`. -/
theorem coeff_T_eq_chebTCoeffZero (n j : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).coeff j = chebTCoeffZero n j := by
  match n with
  | 0 =>
    simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.coeff_one,
      chebTCoeffZero_zero_left]
  | 1 =>
    conv_lhs => rw [show ((1 : ℕ) : ℤ) = 1 from rfl, Polynomial.Chebyshev.T_one,
      Polynomial.coeff_X]
    match j with
    | 0 => rw [chebTCoeffZero_of_pos_of_not_mem one_ne_zero (by omega)]; simp
    | 1 => rw [chebTCoeffZero_of_pos_of_mem one_ne_zero (le_refl 1) rfl]; norm_num
    | j + 2 => rw [chebTCoeffZero_of_pos_of_not_mem one_ne_zero (by omega)]; simp
  | k + 2 =>
    have h2T :
        2 * (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).coeff j =
          (Polynomial.Chebyshev.U ℝ (k + 2 : ℕ)).coeff j -
            (Polynomial.Chebyshev.U ℝ (k : ℕ)).coeff j := by
      have h := congrArg (fun p : ℝ[X] ↦ p.coeff j)
        (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ k)
      simpa using h
    rw [coeff_U_nat_eq_chebUCoeffZero (k + 2) j, coeff_U_nat_eq_chebUCoeffZero k j] at h2T
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
    rw [h2T]
    by_cases hcond : j ≤ k + 2 ∧ j % 2 = (k + 2) % 2
    · rw [chebUCoeffZero_nat_of_mem hcond.1 hcond.2,
        chebTCoeffZero_of_pos_of_mem (by omega) hcond.1 hcond.2]
      by_cases hjk : j ≤ k
      · rw [chebUCoeffZero_nat_of_mem hjk (by omega)]
        set a : ℕ := (k + 2 + j) / 2
        set b : ℕ := (k + 2 - j) / 2
        have ha_pos : 1 ≤ a := by omega
        have hb_pos : 1 ≤ b := by omega
        have hab : a + b = k + 2 := by omega
        have ha1 : (k + j) / 2 = a - 1 := by omega
        have hb1 : (k - j) / 2 = b - 1 := by omega
        have hchoose_id :
            (a : ℝ) * (Nat.choose (a - 1) (b - 1) : ℝ) = (b : ℝ) * (Nat.choose a b : ℝ) := by
          have hnat := (Nat.add_one_mul_choose_eq (a - 1) (b - 1)).trans (mul_comm _ _)
          rw [Nat.sub_add_cancel ha_pos, Nat.sub_add_cancel hb_pos] at hnat
          exact_mod_cast hnat
        have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfac_id :
            (Nat.choose a b : ℝ) + (Nat.choose (a - 1) (b - 1) : ℝ) =
              ((a : ℝ) + (b : ℝ)) / (a : ℝ) * (Nat.choose a b : ℝ) := by
          field_simp [ha_ne]; linear_combination hchoose_id
        have hpow1 : (-1 : ℝ) ^ (b - 1) = -((-1 : ℝ) ^ b) := by
          conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
          ring
        have hsum_cast : ((k + 2 : ℕ) : ℝ) + (j : ℝ) = 2 * (a : ℝ) := by
          exact_mod_cast (by omega : k + 2 + j = 2 * a)
        have hk2_cast : ((k + 2 : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast hab.symm
        rw [ha1, hb1, hpow1, hsum_cast, hk2_cast]
        calc
          (-1 : ℝ) ^ b * (Nat.choose a b : ℝ) * 2 ^ j -
              -((-1 : ℝ) ^ b) * (Nat.choose (a - 1) (b - 1) : ℝ) * 2 ^ j
            = (-1 : ℝ) ^ b * ((Nat.choose a b : ℝ) + (Nat.choose (a - 1) (b - 1) : ℝ)) *
                2 ^ j := by ring
          _ = 2 * ((-1 : ℝ) ^ b * (((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ))) *
                (Nat.choose a b : ℝ) * 2 ^ j) := by rw [hfac_id]; ring
      · have hj_eq : j = k + 2 := by omega
        subst hj_eq
        rw [chebUCoeffZero_nat_of_not_mem (by omega)]
        have hk2_ne : (2 : ℝ) * ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.sub_self, Nat.zero_div, pow_zero, one_mul, sub_zero]
        have hden : ((k + 2 : ℕ) : ℝ) + ((k + 2 : ℕ) : ℝ) = 2 * ((k + 2 : ℕ) : ℝ) := by ring
        rw [hden]; field_simp [hk2_ne]
    · rw [chebUCoeffZero_nat_of_not_mem hcond, chebUCoeffZero_nat_of_not_mem (by omega),
        chebTCoeffZero_of_pos_of_not_mem (by omega) hcond]; ring

private lemma coeff_taylor_one_complex_of_real (p : ℝ[X]) (k : ℕ) :
    (Polynomial.taylor 1 (p.map (algebraMap ℝ ℂ))).coeff k =
      ((Polynomial.taylor 1 p).coeff k : ℂ) := by
  have h1 : (1 : ℂ) = algebraMap ℝ ℂ 1 := (map_one _).symm
  rw [h1, ← Polynomial.map_taylor, Polynomial.coeff_map]; rfl

/-- Complex cast version of `coeff_taylor_one_T`. -/
theorem coeff_taylor_one_T_complex (n k : ℕ) :
    (Polynomial.taylor 1 (Polynomial.Chebyshev.T ℂ n)).coeff k = (chebTCoeffOne n k : ℂ) := by
  rw [← Polynomial.Chebyshev.map_T (algebraMap ℝ ℂ), coeff_taylor_one_complex_of_real,
    coeff_taylor_one_T]

/-- Complex cast version of `coeff_taylor_one_U`. -/
theorem coeff_taylor_one_U_complex (n : ℤ) (k : ℕ) :
    (Polynomial.taylor 1 (Polynomial.Chebyshev.U ℂ n)).coeff k = (chebUCoeffOne n k : ℂ) := by
  rw [← Polynomial.Chebyshev.map_U (algebraMap ℝ ℂ), coeff_taylor_one_complex_of_real,
    coeff_taylor_one_U]

/-- Complex cast version of `coeff_T_eq_chebTCoeffZero`. -/
theorem coeff_T_complex (n j : ℕ) :
    (Polynomial.Chebyshev.T ℂ n).coeff j = (chebTCoeffZero n j : ℂ) := by
  rw [← Polynomial.Chebyshev.map_T (algebraMap ℝ ℂ), Polynomial.coeff_map,
    coeff_T_eq_chebTCoeffZero]; rfl

/-- Complex cast version of `coeff_U_eq_chebUCoeffZero`. -/
theorem coeff_U_complex {n : ℤ} (hn : -1 ≤ n) (j : ℕ) :
    (Polynomial.Chebyshev.U ℂ n).coeff j = (chebUCoeffZero n j : ℂ) := by
  rw [← Polynomial.Chebyshev.map_U (algebraMap ℝ ℂ), Polynomial.coeff_map,
    coeff_U_eq_chebUCoeffZero hn j]; rfl

end ChebyshevCoefficients

end

end Papers.arxiv_2305_00202
