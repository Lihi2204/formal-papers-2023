/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, Daodao Yang, "Extreme
   values of Dirichlet polynomials with multiplicative coefficients", arXiv:2303.06739 (v1),
   https://arxiv.org/abs/2303.06739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.HyperbolicTransition
public import PaperLib.NumberTheory.Analytic.ChebyshevDyadic
public import PaperLib.NumberTheory.Analytic.ResonanceInequality
public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import TauCeti.Analysis.Fourier.Decay

/-!
# Foundations for Extreme Values of Multiplicative Dirichlet Polynomials

Foundational definitions and analytic/combinatorial API for Max Wenqiang Xu and Daodao Yang,
*Extreme values of Dirichlet polynomials with multiplicative coefficients*
(`main.tex`).

## Main declarations

- **Steinhaus family**: `Papers.arxiv_2303_06739.IsUnitCircleCompletelyMultiplicative` (`_def`,
  `_iff`), `Papers.arxiv_2303_06739.steinhausFamily` (`_def`, `mem_steinhausFamily_iff`),
  `Papers.arxiv_2303_06739.liouville_mem_steinhausFamily`,
  `Papers.arxiv_2303_06739.exists_nonreal_mem_steinhausFamily`.
- **Dirichlet and resonator polynomials**: `Papers.arxiv_2303_06739.multDirichletPoly` (`_def`,
  `_zero`, `_eq_sum_exp`, `continuous_`, `norm_multDirichletPoly_sq_eq_sum`,
  `norm_multDirichletPoly_le`), `Papers.arxiv_2303_06739.resonatorPoly` (`_def`, `_eq_sum_exp`,
  `continuous_`, `norm_resonatorPoly_sq_eq_sum`), `Papers.arxiv_2303_06739.resonatorPolyPlus`
  (`_def`, `_eq_sum_exp`, `continuous_`, `norm_resonatorPolyPlus_sq_eq_sum`).
- **Smooth resonance window and Fourier transform**:
  `Papers.arxiv_2303_06739.smoothResonanceWindow` (`_def`, `contDiff_`, `continuous_`,
  `hasCompactSupport_`, `support_`, `tsupport_`, `_nonneg`, `_le_one`, `_mem_Icc`,
  `_eq_one_of_mem_Icc`, `_eq_zero_of_notMem_Ioo`, `_eq_zero_of_notMem_Icc`, `integrable_`),
  `Papers.arxiv_2303_06739.smoothResonanceFourier` (`_def`, `_eq_fourier`, `_zero`,
  `one_fourth_le_smoothResonanceFourier_zero_re`, `_zero_pos`, `_zero_im`,
  `exists_abs_pow_mul_norm_smoothResonanceFourier_le`,
  `exists_norm_smoothResonanceFourier_le_div_pow`, `_conj`).
- **Moments**: `Papers.arxiv_2303_06739.momentOne`, `Papers.arxiv_2303_06739.momentTwo`,
  `Papers.arxiv_2303_06739.momentOnePlus`, `Papers.arxiv_2303_06739.momentTwoPlus` (with `_def`,
  `_nonneg`, and `integrable_*_integrand`).
- **Resonator coefficients and diagonal decomposition**:
  `Papers.arxiv_2303_06739.lambdaParam`, `Papers.arxiv_2303_06739.resonatorPrimes`,
  `Papers.arxiv_2303_06739.resonatorPrimeCoeff`, `Papers.arxiv_2303_06739.resonatorCoeff`,
  `Papers.arxiv_2303_06739.resonatorTiltedPrimeCoeff`,
  `Papers.arxiv_2303_06739.resonatorTiltedCoeff`,
  `Papers.arxiv_2303_06739.resonatorCoeff_div_prod_primeFactors_eq_resonatorTiltedCoeff`,
  `Papers.arxiv_2303_06739.resonatorCoeff_mul_div_prod_primeFactors_eq_resonatorTiltedCoeff`,
  `Papers.arxiv_2303_06739.sum_sqfreeNumbersOfPrimes_resonatorCoeff_sq`,
  `Papers.arxiv_2303_06739.tsum_resonatorCoeff_sq`,
  `Papers.arxiv_2303_06739.diagonalMainTerm` (`_def`, `_eq_sum_tilted`, `_nonneg`),
  `Papers.arxiv_2303_06739.diagonalErrorTerm` (`_def`, `_tsum_eq_finset_sum`, `_nonneg`).

## Source correspondence

- `main.tex` (Sections 1–2):
  - `lines 105, 114–115`: `IsUnitCircleCompletelyMultiplicative`, `steinhausFamily`,
    `multDirichletPoly`.
  - `lines 137–144`: `resonatorPoly`, `smoothResonanceWindow`, `momentOne`, `momentTwo`.
  - `lines 158–161` (Eq. (2.3)): `smoothResonanceFourier`,
    `exists_abs_pow_mul_norm_smoothResonanceFourier_le`,
    `exists_norm_smoothResonanceFourier_le_div_pow`.
  - `lines 216–223` (Eqs. (2.10)–(2.11)):
    `diagonalMainTerm`, `diagonalErrorTerm`.
  - `lines 224–232`: `lambdaParam`, `resonatorPrimes`, `resonatorPrimeCoeff`,
    `resonatorCoeff`, `resonatorTiltedPrimeCoeff`, `resonatorTiltedCoeff`.
-/

public section

namespace Papers.arxiv_2303_06739

open AnalyticNumberTheory
open scoped ContDiff FourierTransform

/-! ### Steinhaus Family of Unit-Circle Completely Multiplicative Functions -/

section SteinhausFamily

/-- An arithmetic function `f : ArithmeticFunction ℂ` belongs to the Steinhaus class if it is
completely multiplicative and satisfies `‖f n‖ = 1` for all `n ≥ 1`. -/
def IsUnitCircleCompletelyMultiplicative (f : ArithmeticFunction ℂ) : Prop :=
  f.IsCompletelyMultiplicative ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1

/-- Definitional unfolding of `Papers.arxiv_2303_06739.IsUnitCircleCompletelyMultiplicative`. -/
theorem isUnitCircleCompletelyMultiplicative_def (f : ArithmeticFunction ℂ) :
    IsUnitCircleCompletelyMultiplicative f =
      (f.IsCompletelyMultiplicative ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1) := by rfl

/-- Characterization of `Papers.arxiv_2303_06739.IsUnitCircleCompletelyMultiplicative`. -/
@[simp, grind =]
theorem isUnitCircleCompletelyMultiplicative_iff {f : ArithmeticFunction ℂ} :
    IsUnitCircleCompletelyMultiplicative f ↔
      f.IsCompletelyMultiplicative ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1 := Iff.rfl

/-- Every function in the Steinhaus class is completely multiplicative. -/
theorem IsUnitCircleCompletelyMultiplicative.isCompletelyMultiplicative
    {f : ArithmeticFunction ℂ} (hf : IsUnitCircleCompletelyMultiplicative f) :
    f.IsCompletelyMultiplicative := hf.1

/-- Every function in the Steinhaus class maps `1` to `1`. -/
theorem IsUnitCircleCompletelyMultiplicative.map_one {f : ArithmeticFunction ℂ}
    (hf : IsUnitCircleCompletelyMultiplicative f) : f 1 = 1 := hf.1.map_one

/-- Every function in the Steinhaus class preserves products of natural numbers. -/
theorem IsUnitCircleCompletelyMultiplicative.map_mul {f : ArithmeticFunction ℂ}
    (hf : IsUnitCircleCompletelyMultiplicative f) (m n : ℕ) : f (m * n) = f m * f n :=
  hf.1.map_mul m n

/-- Every function in the Steinhaus class has unit norm at every positive integer `n ≥ 1`. -/
theorem IsUnitCircleCompletelyMultiplicative.norm_eq_one {f : ArithmeticFunction ℂ}
    (hf : IsUnitCircleCompletelyMultiplicative f) {n : ℕ} (hn : 1 ≤ n) : ‖f n‖ = 1 := hf.2 n hn

/-- Every function in the Steinhaus class has unit squared norm at every positive integer `n ≥ 1`.
-/
theorem IsUnitCircleCompletelyMultiplicative.norm_sq_eq_one {f : ArithmeticFunction ℂ}
    (hf : IsUnitCircleCompletelyMultiplicative f) {n : ℕ} (hn : 1 ≤ n) : ‖f n‖ ^ 2 = 1 := by
  rw [hf.norm_eq_one hn, one_pow]

/-- Every function in the Steinhaus class satisfies `star (f n) * f n = 1` for `1 ≤ n`. -/
theorem IsUnitCircleCompletelyMultiplicative.conj_mul_self_eq_one {f : ArithmeticFunction ℂ}
    (hf : IsUnitCircleCompletelyMultiplicative f) {n : ℕ} (hn : 1 ≤ n) :
    star (f n) * f n = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hf.norm_eq_one hn]
  norm_num

/-- The Steinhaus family $\mathscr{F}$ of unit-circle completely multiplicative arithmetic
functions. -/
def steinhausFamily : Set (ArithmeticFunction ℂ) := {f | IsUnitCircleCompletelyMultiplicative f}

/-- Definitional unfolding of `Papers.arxiv_2303_06739.steinhausFamily`. -/
theorem steinhausFamily_def :
    steinhausFamily = {f | IsUnitCircleCompletelyMultiplicative f} := by rfl

/-- Membership characterization of `Papers.arxiv_2303_06739.steinhausFamily`. -/
@[simp]
theorem mem_steinhausFamily_iff {f : ArithmeticFunction ℂ} :
    f ∈ steinhausFamily ↔ IsUnitCircleCompletelyMultiplicative f := Iff.rfl

end SteinhausFamily

/-! ### Multiplicative Dirichlet Polynomial and Resonator Polynomials -/

section DirichletAndResonatorPolynomials

private lemma natCast_cpow_I_mul_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * Real.log (n : ℝ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.natCast_log]
  congr 1; ring

private lemma natCast_cpow_neg_I_mul_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
      Complex.exp (-Complex.I * (t : ℂ) * Real.log (n : ℝ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.natCast_log]
  congr 1; ring

private lemma norm_sum_Icc_exp_sq (a : ℕ → ℂ) (M : ℕ) (σ t : ℝ) :
    ((‖∑ n ∈ Finset.Icc 1 M,
        a n * Complex.exp ((σ : ℂ) * Complex.I * (t : ℂ) * Real.log (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ a₁ ∈ Finset.Icc 1 M, ∑ a₂ ∈ Finset.Icc 1 M,
        a a₁ * star (a a₂) *
          Complex.exp ((σ : ℂ) * Complex.I * (t : ℂ) * Real.log ((a₁ : ℝ) / (a₂ : ℝ))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
  have ha₁0 : (a₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ha₁).1; omega)
  have ha₂0 : (a₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ha₂).1; omega)
  have hstar : star (a a₂ *
      Complex.exp ((σ : ℂ) * Complex.I * (t : ℂ) * Real.log (a₂ : ℝ))) =
      Complex.exp (-((σ : ℂ) * Complex.I * (t : ℂ) * Real.log (a₂ : ℝ))) * star (a a₂) := by
    rw [star_mul, Complex.star_def, ← Complex.exp_conj]
    congr 1
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hstar]
  calc
    a a₁ * Complex.exp ((σ : ℂ) * Complex.I * (t : ℂ) * Real.log (a₁ : ℝ)) *
        (Complex.exp (-((σ : ℂ) * Complex.I * (t : ℂ) * Real.log (a₂ : ℝ))) * star (a a₂))
        = a a₁ * star (a a₂) *
            Complex.exp ((σ : ℂ) * Complex.I * (t : ℂ) * Real.log (a₁ : ℝ) +
              -((σ : ℂ) * Complex.I * (t : ℂ) * Real.log (a₂ : ℝ))) := by
          rw [Complex.exp_add]; ring
    _ = a a₁ * star (a a₂) *
          Complex.exp ((σ : ℂ) * Complex.I * (t : ℂ) * Real.log ((a₁ : ℝ) / (a₂ : ℝ))) := by
          rw [Real.log_div ha₁0 ha₂0, Complex.ofReal_sub]; congr 2; ring

/-- Normalized multiplicative Dirichlet polynomial
$D_{f, N}(t) = N^{-1/2} \sum_{1 \le n \le N} f(n) n^{it}$. -/
noncomputable def multDirichletPoly (f : ArithmeticFunction ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ((N : ℝ).sqrt)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n * (n : ℂ) ^ (Complex.I * (t : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2303_06739.multDirichletPoly`. -/
theorem multDirichletPoly_def (f : ArithmeticFunction ℂ) (N : ℕ) (t : ℝ) :
    multDirichletPoly f N t =
      ((N : ℝ).sqrt)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n * (n : ℂ) ^ (Complex.I * (t : ℂ)) := by rfl

/-- At length `N = 0`, `Papers.arxiv_2303_06739.multDirichletPoly` vanishes. -/
@[simp]
theorem multDirichletPoly_zero (f : ArithmeticFunction ℂ) (t : ℝ) :
    multDirichletPoly f 0 t = 0 := by simp [multDirichletPoly_def]

/-- Exponential representation of `Papers.arxiv_2303_06739.multDirichletPoly`. -/
theorem multDirichletPoly_eq_sum_exp (f : ArithmeticFunction ℂ) (N : ℕ) (t : ℝ) :
    multDirichletPoly f N t =
      ((N : ℝ).sqrt)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, f n * Complex.exp (Complex.I * (t : ℂ) * Real.log (n : ℝ)) := by
  rw [multDirichletPoly_def]
  exact congrArg _ (Finset.sum_congr rfl fun n hn ↦
    by rw [natCast_cpow_I_mul_eq_exp (Finset.mem_Icc.mp hn).1 t])

/-- Continuity of `t ↦ multDirichletPoly f N t` on `ℝ`. -/
@[fun_prop]
theorem continuous_multDirichletPoly (f : ArithmeticFunction ℂ) (N : ℕ) :
    Continuous (multDirichletPoly f N) := by
  rw [show multDirichletPoly f N = fun t : ℝ ↦ ((N : ℝ).sqrt)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, f n * Complex.exp (Complex.I * (t : ℂ) * Real.log (n : ℝ))
    from funext (multDirichletPoly_eq_sum_exp f N)]
  fun_prop

/-- Exact norm-squared expansion of `Papers.arxiv_2303_06739.multDirichletPoly` for `1 ≤ N`. -/
theorem norm_multDirichletPoly_sq_eq_sum (f : ArithmeticFunction ℂ) {N : ℕ} (hN : 1 ≤ N)
    (t : ℝ) :
    ((‖multDirichletPoly f N t‖ ^ 2 : ℝ) : ℂ) =
      ((N : ℂ))⁻¹ * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        f n * star (f m) * Complex.exp (Complex.I * (t : ℂ) * Real.log ((n : ℝ) / (m : ℝ))) := by
  rw [multDirichletPoly_eq_sum_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_pos.mpr hN).le, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  have hsum := norm_sum_Icc_exp_sq f N 1 t
  simp only [Complex.ofReal_one, one_mul] at hsum
  rw [hsum, Finset.sum_comm]

/-- Trivial triangle-inequality upper bound `‖multDirichletPoly f N t‖ ≤ √N` for any
`f ∈ steinhausFamily`. -/
theorem norm_multDirichletPoly_le {f : ArithmeticFunction ℂ} (hf : f ∈ steinhausFamily)
    (N : ℕ) (t : ℝ) : ‖multDirichletPoly f N t‖ ≤ (N : ℝ).sqrt := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [multDirichletPoly_eq_sum_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hsum : ‖∑ n ∈ Finset.Icc 1 N,
      f n * Complex.exp (Complex.I * (t : ℂ) * Real.log (n : ℝ))‖ ≤ (N : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, f n * Complex.exp (Complex.I * (t : ℂ) * Real.log (n : ℝ))‖
        ≤ ∑ n ∈ Finset.Icc 1 N,
            ‖f n * Complex.exp (Complex.I * (t : ℂ) * Real.log (n : ℝ))‖ := norm_sum_le _ _
      _ = ∑ _ ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_congr rfl fun n hn ↦ by
          rw [norm_mul, (mem_steinhausFamily_iff.mp hf).norm_eq_one (Finset.mem_Icc.mp hn).1,
            one_mul, show Complex.I * (t : ℂ) * Real.log (n : ℝ) =
              ((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      _ = (N : ℝ) := by simp
  have hsqrt_pos : 0 < (N : ℝ).sqrt := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  calc (N : ℝ).sqrt⁻¹ * ‖∑ n ∈ Finset.Icc 1 N,
        f n * Complex.exp (Complex.I * (t : ℂ) * Real.log (n : ℝ))‖
      ≤ (N : ℝ).sqrt⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hsqrt_pos.le)
    _ = (N : ℝ).sqrt := by
        rw [inv_mul_eq_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg N)]

/-- Repaired resonator polynomial $R(t) = \sum_{1 \le n \le X} a(n) n^{-it}$. -/
noncomputable def resonatorPoly (a : ℕ → ℂ) (X t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))

/-- Definitional unfolding of `Papers.arxiv_2303_06739.resonatorPoly`. -/
theorem resonatorPoly_def (a : ℕ → ℂ) (X t : ℝ) :
    resonatorPoly a X t = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  rfl

/-- Exponential representation of `Papers.arxiv_2303_06739.resonatorPoly`. -/
theorem resonatorPoly_eq_sum_exp (a : ℕ → ℂ) (X t : ℝ) :
    resonatorPoly a X t =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * Complex.exp (-Complex.I * (t : ℂ) * Real.log (n : ℝ)) :=
  Finset.sum_congr rfl fun _ hn ↦
    by rw [natCast_cpow_neg_I_mul_eq_exp (Finset.mem_Icc.mp hn).1 t]

/-- Continuity of `t ↦ resonatorPoly a X t` on `ℝ`. -/
@[fun_prop]
theorem continuous_resonatorPoly (a : ℕ → ℂ) (X : ℝ) : Continuous (resonatorPoly a X) := by
  rw [show resonatorPoly a X = fun t : ℝ ↦
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * Complex.exp (-Complex.I * (t : ℂ) * Real.log (n : ℝ))
    from funext (resonatorPoly_eq_sum_exp a X)]
  fun_prop

/-- Exact norm-squared expansion of `Papers.arxiv_2303_06739.resonatorPoly`. -/
theorem norm_resonatorPoly_sq_eq_sum (a : ℕ → ℂ) (X t : ℝ) :
    ((‖resonatorPoly a X t‖ ^ 2 : ℝ) : ℂ) =
      ∑ a₁ ∈ Finset.Icc 1 ⌊X⌋₊, ∑ a₂ ∈ Finset.Icc 1 ⌊X⌋₊,
        a a₁ * star (a a₂) *
          Complex.exp (Complex.I * (t : ℂ) * Real.log ((a₂ : ℝ) / (a₁ : ℝ))) := by
  have hsum := norm_sum_Icc_exp_sq a ⌊X⌋₊ (-1) t
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at hsum
  rw [resonatorPoly_eq_sum_exp]
  simp only [neg_mul]
  rw [hsum]
  refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
  have ha₁0 : (a₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ha₁).1; omega)
  have ha₂0 : (a₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ha₂).1; omega)
  rw [Real.log_div ha₁0 ha₂0, Real.log_div ha₂0 ha₁0, Complex.ofReal_sub, Complex.ofReal_sub]
  congr 2; ring

/-- Literal source resonator polynomial $R_+(t) = \sum_{1 \le n \le X} a(n) n^{it}$ recorded for
the sign-convention analysis. -/
noncomputable def resonatorPolyPlus (a : ℕ → ℂ) (X t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (n : ℂ) ^ (Complex.I * (t : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2303_06739.resonatorPolyPlus`. -/
theorem resonatorPolyPlus_def (a : ℕ → ℂ) (X t : ℝ) :
    resonatorPolyPlus a X t = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (n : ℂ) ^ (Complex.I * (t : ℂ)) := by
  rfl

/-- Exponential representation of `Papers.arxiv_2303_06739.resonatorPolyPlus`. -/
theorem resonatorPolyPlus_eq_sum_exp (a : ℕ → ℂ) (X t : ℝ) :
    resonatorPolyPlus a X t =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * Complex.exp (Complex.I * (t : ℂ) * Real.log (n : ℝ)) :=
  Finset.sum_congr rfl fun _ hn ↦
    by rw [natCast_cpow_I_mul_eq_exp (Finset.mem_Icc.mp hn).1 t]

/-- Continuity of `t ↦ resonatorPolyPlus a X t` on `ℝ`. -/
@[fun_prop]
theorem continuous_resonatorPolyPlus (a : ℕ → ℂ) (X : ℝ) : Continuous (resonatorPolyPlus a X) := by
  rw [show resonatorPolyPlus a X = fun t : ℝ ↦
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * Complex.exp (Complex.I * (t : ℂ) * Real.log (n : ℝ))
    from funext (resonatorPolyPlus_eq_sum_exp a X)]
  fun_prop

/-- Exact norm-squared expansion of `Papers.arxiv_2303_06739.resonatorPolyPlus`. -/
theorem norm_resonatorPolyPlus_sq_eq_sum (a : ℕ → ℂ) (X t : ℝ) :
    ((‖resonatorPolyPlus a X t‖ ^ 2 : ℝ) : ℂ) =
      ∑ a₁ ∈ Finset.Icc 1 ⌊X⌋₊, ∑ a₂ ∈ Finset.Icc 1 ⌊X⌋₊,
        a a₁ * star (a a₂) *
          Complex.exp (Complex.I * (t : ℂ) * Real.log ((a₁ : ℝ) / (a₂ : ℝ))) := by
  have hsum := norm_sum_Icc_exp_sq a ⌊X⌋₊ 1 t
  simp only [Complex.ofReal_one, one_mul] at hsum
  rw [resonatorPolyPlus_eq_sum_exp, hsum]

end DirichletAndResonatorPolynomials

/-! ### Smooth Resonance Window and Its Fourier Transform -/

section SmoothWindow

/-- Soundararajan's smooth bump window $\Phi : \mathbb{R} \to \mathbb{R}$, supported in
$(1/2, 1)$, taking values in $[0, 1]$, and equal to $1$ on $[5/8, 7/8]$. -/
noncomputable def smoothResonanceWindow (y : ℝ) : ℝ :=
  Real.smoothPlateauCutoff (1 / 8) (1 / 8) (y - 3 / 4)

/-- Definitional unfolding of `Papers.arxiv_2303_06739.smoothResonanceWindow`. -/
theorem smoothResonanceWindow_def (y : ℝ) :
    smoothResonanceWindow y = Real.smoothPlateauCutoff (1 / 8) (1 / 8) (y - 3 / 4) := by rfl

/-- `Papers.arxiv_2303_06739.smoothResonanceWindow` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothResonanceWindow : ContDiff ℝ ∞ smoothResonanceWindow :=
  (Real.contDiff_smoothPlateauCutoff (1 / 8) (1 / 8)).comp (contDiff_id.sub contDiff_const)

/-- `Papers.arxiv_2303_06739.smoothResonanceWindow` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_smoothResonanceWindow : Continuous smoothResonanceWindow :=
  contDiff_smoothResonanceWindow.continuous

/-- Exact open support of `Papers.arxiv_2303_06739.smoothResonanceWindow`: `(1 / 2, 1)`. -/
theorem support_smoothResonanceWindow :
    Function.support smoothResonanceWindow = Set.Ioo (1 / 2 : ℝ) 1 := by
  ext y
  rw [Function.mem_support, ne_eq, smoothResonanceWindow_def,
    Real.smoothPlateauCutoff_eq_zero_iff (by norm_num : (0 : ℝ) < 1 / 8), not_le, abs_lt,
    Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Exact topological support of `Papers.arxiv_2303_06739.smoothResonanceWindow`: `[1 / 2, 1]`. -/
theorem tsupport_smoothResonanceWindow :
    tsupport smoothResonanceWindow = Set.Icc (1 / 2 : ℝ) 1 := by
  rw [tsupport, support_smoothResonanceWindow, closure_Ioo (by norm_num)]

/-- `Papers.arxiv_2303_06739.smoothResonanceWindow` has compact support. -/
theorem hasCompactSupport_smoothResonanceWindow : HasCompactSupport smoothResonanceWindow :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc <| by
    rw [support_smoothResonanceWindow]; exact Set.Ioo_subset_Icc_self

/-- `Papers.arxiv_2303_06739.smoothResonanceWindow` is globally nonnegative. -/
theorem smoothResonanceWindow_nonneg (y : ℝ) : 0 ≤ smoothResonanceWindow y :=
  Real.smoothPlateauCutoff_nonneg _ _ _

/-- `Papers.arxiv_2303_06739.smoothResonanceWindow` is bounded above by `1`. -/
theorem smoothResonanceWindow_le_one (y : ℝ) : smoothResonanceWindow y ≤ 1 :=
  Real.smoothPlateauCutoff_le_one _ _ _

/-- `Papers.arxiv_2303_06739.smoothResonanceWindow` takes values in `[0, 1]`. -/
theorem smoothResonanceWindow_mem_Icc (y : ℝ) :
    smoothResonanceWindow y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothResonanceWindow_nonneg y, smoothResonanceWindow_le_one y⟩

/-- On `[5 / 8, 7 / 8]`, `Papers.arxiv_2303_06739.smoothResonanceWindow` equals `1`. -/
theorem smoothResonanceWindow_eq_one_of_mem_Icc {y : ℝ}
    (hy : y ∈ Set.Icc (5 / 8 : ℝ) (7 / 8)) : smoothResonanceWindow y = 1 :=
  Real.smoothPlateauCutoff_eq_one_of_abs_le (by norm_num : (0 : ℝ) < 1 / 8)
    (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)

/-- Outside `(1 / 2, 1)`, `Papers.arxiv_2303_06739.smoothResonanceWindow` vanishes. -/
theorem smoothResonanceWindow_eq_zero_of_notMem_Ioo {y : ℝ}
    (hy : y ∉ Set.Ioo (1 / 2 : ℝ) 1) : smoothResonanceWindow y = 0 := by
  rw [← Function.notMem_support, support_smoothResonanceWindow]; exact hy

/-- Outside `[1 / 2, 1]`, `Papers.arxiv_2303_06739.smoothResonanceWindow` vanishes. -/
theorem smoothResonanceWindow_eq_zero_of_notMem_Icc {y : ℝ}
    (hy : y ∉ Set.Icc (1 / 2 : ℝ) 1) : smoothResonanceWindow y = 0 :=
  smoothResonanceWindow_eq_zero_of_notMem_Ioo fun h ↦ hy (Set.Ioo_subset_Icc_self h)

/-- `Papers.arxiv_2303_06739.smoothResonanceWindow` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_smoothResonanceWindow : MeasureTheory.Integrable smoothResonanceWindow :=
  continuous_smoothResonanceWindow.integrable_of_hasCompactSupport
    hasCompactSupport_smoothResonanceWindow

/-- Angular-frequency Fourier transform $\widehat{\Phi}(\xi) = \int_{\mathbb{R}} \Phi(y)
e^{-i \xi y}\,dy$ of `Papers.arxiv_2303_06739.smoothResonanceWindow`. -/
noncomputable def smoothResonanceFourier (ξ : ℝ) : ℂ :=
  ∫ y : ℝ, (smoothResonanceWindow y : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2303_06739.smoothResonanceFourier`. -/
theorem smoothResonanceFourier_def (ξ : ℝ) :
    smoothResonanceFourier ξ =
      ∫ y : ℝ, (smoothResonanceWindow y : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) := by
        rfl

/-- Identification of `Papers.arxiv_2303_06739.smoothResonanceFourier` with the Mathlib Fourier
transform `𝓕` at `(2π)⁻¹ * ξ`. -/
theorem smoothResonanceFourier_eq_fourier (ξ : ℝ) :
    smoothResonanceFourier ξ =
      𝓕 (fun y : ℝ ↦ (smoothResonanceWindow y : ℂ)) ((2 * Real.pi)⁻¹ * ξ) := by
  rw [smoothResonanceFourier_def, ← smul_eq_mul ((2 * Real.pi)⁻¹) ξ,
    ← TauCeti.integral_exp_smul_eq_fourier (fun y : ℝ ↦ (smoothResonanceWindow y : ℂ)) ξ]
  congr 1 with y
  rw [Real.inner_apply, smul_eq_mul, mul_comm (Complex.exp _)]
  congr 2; push_cast; ring

/-- Evaluation of `Papers.arxiv_2303_06739.smoothResonanceFourier` at frequency `0`. -/
theorem smoothResonanceFourier_zero :
    smoothResonanceFourier 0 = ((∫ y : ℝ, smoothResonanceWindow y : ℝ) : ℂ) := by
  simp only [smoothResonanceFourier_def, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one]
  exact integral_complex_ofReal

/-- Lower bound `1 / 4 ≤ (smoothResonanceFourier 0).re` from the plateau `[5 / 8, 7 / 8]`. -/
theorem one_fourth_le_smoothResonanceFourier_zero_re :
    (1 / 4 : ℝ) ≤ (smoothResonanceFourier 0).re := by
  rw [smoothResonanceFourier_zero, Complex.ofReal_re]
  have hconst : ∫ _ in Set.Icc (5 / 8 : ℝ) (7 / 8), (1 : ℝ) = (1 / 4 : ℝ) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]; norm_num
  have hmono : ∫ _ in Set.Icc (5 / 8 : ℝ) (7 / 8), (1 : ℝ) ≤
      ∫ y in Set.Icc (5 / 8 : ℝ) (7 / 8), smoothResonanceWindow y := by
    refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp))
      integrable_smoothResonanceWindow.integrableOn measurableSet_Icc fun y hy ↦ ?_
    rw [smoothResonanceWindow_eq_one_of_mem_Icc hy]
  have hfull : ∫ y in Set.Icc (5 / 8 : ℝ) (7 / 8), smoothResonanceWindow y ≤
      ∫ y : ℝ, smoothResonanceWindow y :=
    MeasureTheory.setIntegral_le_integral integrable_smoothResonanceWindow
      (Filter.Eventually.of_forall smoothResonanceWindow_nonneg)
  linarith

/-- Strict positivity of `(smoothResonanceFourier 0).re`. -/
theorem smoothResonanceFourier_zero_pos : 0 < (smoothResonanceFourier 0).re :=
  lt_of_lt_of_le (by norm_num) one_fourth_le_smoothResonanceFourier_zero_re

/-- Vanishing imaginary part of `smoothResonanceFourier 0`. -/
theorem smoothResonanceFourier_zero_im : (smoothResonanceFourier 0).im = 0 := by
  rw [smoothResonanceFourier_zero, Complex.ofReal_im]

/-- Rapid decay of `Papers.arxiv_2303_06739.smoothResonanceFourier`: for every `ν : ℕ`, there
exists `C > 0` such that `|ξ| ^ ν * ‖smoothResonanceFourier ξ‖ ≤ C` for all `ξ : ℝ`. -/
theorem exists_abs_pow_mul_norm_smoothResonanceFourier_le (ν : ℕ) :
    ∃ C > 0, ∀ ξ : ℝ, |ξ| ^ ν * ‖smoothResonanceFourier ξ‖ ≤ C := by
  let g : ℝ → ℂ := fun y ↦ (smoothResonanceWindow y : ℂ)
  have hg_diff : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp contDiff_smoothResonanceWindow
  have hg_supp : HasCompactSupport g :=
    hasCompactSupport_smoothResonanceWindow.comp_left Complex.ofReal_zero
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := TauCeti.exists_norm_pow_mul_norm_fourier_le hg_diff hg_supp ν
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  refine ⟨(2 * Real.pi) ^ ν * C₀, mul_pos (pow_pos h2pi_pos ν) hC₀_pos, fun ξ ↦ ?_⟩
  have hbound := hC₀ ((2 * Real.pi)⁻¹ * ξ)
  rw [← smoothResonanceFourier_eq_fourier ξ, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr h2pi_pos), mul_pow, inv_pow, mul_assoc] at hbound
  calc |ξ| ^ ν * ‖smoothResonanceFourier ξ‖
      = (2 * Real.pi) ^ ν *
          (((2 * Real.pi) ^ ν)⁻¹ * (|ξ| ^ ν * ‖smoothResonanceFourier ξ‖)) := by
        field_simp [h2pi_pos.ne']
    _ ≤ (2 * Real.pi) ^ ν * C₀ := mul_le_mul_of_nonneg_left hbound (pow_nonneg h2pi_pos.le ν)

/-- Inverse-power rapid decay for `Papers.arxiv_2303_06739.smoothResonanceFourier`: for every
`ν : ℕ`, there exists `C > 0` such that `‖smoothResonanceFourier ξ‖ ≤ C / |ξ| ^ ν` for all
`ξ ≠ 0`. -/
theorem exists_norm_smoothResonanceFourier_le_div_pow (ν : ℕ) :
    ∃ C > 0, ∀ ξ : ℝ, ξ ≠ 0 → ‖smoothResonanceFourier ξ‖ ≤ C / |ξ| ^ ν := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_pow_mul_norm_smoothResonanceFourier_le ν
  exact ⟨C, hC_pos, fun ξ hξ ↦ (le_div_iff₀' (pow_pos (abs_pos.mpr hξ) ν)).mpr (hC ξ)⟩

/-- Conjugate reflection symmetry `star (smoothResonanceFourier ξ) = smoothResonanceFourier (-ξ)`.
-/
theorem smoothResonanceFourier_conj (ξ : ℝ) :
    star (smoothResonanceFourier ξ) = smoothResonanceFourier (-ξ) := by
  rw [smoothResonanceFourier_def, smoothResonanceFourier_def, Complex.star_def, ← integral_conj]
  congr 1 with y
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
  congr 2; push_cast; ring

end SmoothWindow

/-! ### Resonance Moments -/

section Moments

private lemma hasCompactSupport_mul_smoothResonanceWindow_div {g : ℝ → ℝ} {T : ℝ} (hT : T ≠ 0) :
    HasCompactSupport fun t : ℝ ↦ g t * smoothResonanceWindow (t / T) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -|T|) (b := |T|)) ?_
  intro t ht
  have hwin : smoothResonanceWindow (t / T) ≠ 0 := fun h ↦
    (Function.mem_support.mp ht) (by simp [h])
  have hmem : t / T ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    support_smoothResonanceWindow ▸ Function.mem_support.mpr hwin
  have habs : |t| < |T| := by
    rw [← div_lt_one (abs_pos.mpr hT), ← abs_div]
    exact abs_lt.mpr ⟨by linarith [hmem.1], hmem.2⟩
  exact Set.mem_Icc.mpr ⟨by linarith [neg_abs_le t, abs_nonneg t, le_abs_self t, habs],
    by linarith [le_abs_self t, habs]⟩

private lemma integrable_mul_smoothResonanceWindow_div {g : ℝ → ℝ} (hg : Continuous g)
    {T : ℝ} (hT : T ≠ 0) :
    MeasureTheory.Integrable fun t : ℝ ↦ g t * smoothResonanceWindow (t / T) :=
  (hg.mul (continuous_smoothResonanceWindow.comp
    (continuous_id.div_const T))).integrable_of_hasCompactSupport
    (hasCompactSupport_mul_smoothResonanceWindow_div hT)

/-- First weighted resonance moment
$M_1(R, T) = \int_{-\infty}^{\infty} |R(t)|^2 \Phi(t / T)\,dt$. -/
noncomputable def momentOne (a : ℕ → ℂ) (X T : ℝ) : ℝ :=
  ∫ t : ℝ, ‖resonatorPoly a X t‖ ^ 2 * smoothResonanceWindow (t / T)

/-- Definitional unfolding of `Papers.arxiv_2303_06739.momentOne`. -/
theorem momentOne_def (a : ℕ → ℂ) (X T : ℝ) :
    momentOne a X T = ∫ t : ℝ, ‖resonatorPoly a X t‖ ^ 2 * smoothResonanceWindow (t / T) := by rfl

/-- Nonnegativity of `Papers.arxiv_2303_06739.momentOne`. -/
theorem momentOne_nonneg (a : ℕ → ℂ) (X T : ℝ) : 0 ≤ momentOne a X T :=
  MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (smoothResonanceWindow_nonneg _)

/-- Integrability of the integrand of `Papers.arxiv_2303_06739.momentOne` for `T ≠ 0`. -/
theorem integrable_momentOne_integrand (a : ℕ → ℂ) (X : ℝ) {T : ℝ} (hT : T ≠ 0) :
    MeasureTheory.Integrable fun t : ℝ ↦
      ‖resonatorPoly a X t‖ ^ 2 * smoothResonanceWindow (t / T) :=
  integrable_mul_smoothResonanceWindow_div
    ((continuous_pow 2).comp (continuous_resonatorPoly a X).norm) hT

/-- Second weighted resonance moment
$M_2(R, T) = \int_{-\infty}^{\infty} |R(t)|^2 \Phi(t / T) |D_{f, N}(t)|^2\,dt$. -/
noncomputable def momentTwo (f : ArithmeticFunction ℂ) (N : ℕ) (a : ℕ → ℂ) (X T : ℝ) : ℝ :=
  ∫ t : ℝ, ‖resonatorPoly a X t‖ ^ 2 * smoothResonanceWindow (t / T) * ‖multDirichletPoly f N t‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2303_06739.momentTwo`. -/
theorem momentTwo_def (f : ArithmeticFunction ℂ) (N : ℕ) (a : ℕ → ℂ) (X T : ℝ) :
    momentTwo f N a X T =
      ∫ t : ℝ, ‖resonatorPoly a X t‖ ^ 2 * smoothResonanceWindow (t / T) *
        ‖multDirichletPoly f N t‖ ^ 2 := by rfl

/-- Nonnegativity of `Papers.arxiv_2303_06739.momentTwo`. -/
theorem momentTwo_nonneg (f : ArithmeticFunction ℂ) (N : ℕ) (a : ℕ → ℂ) (X T : ℝ) :
    0 ≤ momentTwo f N a X T :=
  MeasureTheory.integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (smoothResonanceWindow_nonneg _)) (sq_nonneg _)

/-- Integrability of the integrand of `Papers.arxiv_2303_06739.momentTwo` for `T ≠ 0`. -/
theorem integrable_momentTwo_integrand (f : ArithmeticFunction ℂ) (N : ℕ) (a : ℕ → ℂ) (X : ℝ)
    {T : ℝ} (hT : T ≠ 0) :
    MeasureTheory.Integrable fun t : ℝ ↦
      ‖resonatorPoly a X t‖ ^ 2 * smoothResonanceWindow (t / T) *
        ‖multDirichletPoly f N t‖ ^ 2 := by
  have heq : (fun t : ℝ ↦
      ‖resonatorPoly a X t‖ ^ 2 * smoothResonanceWindow (t / T) *
        ‖multDirichletPoly f N t‖ ^ 2) =
      fun t : ℝ ↦ (‖resonatorPoly a X t‖ ^ 2 * ‖multDirichletPoly f N t‖ ^ 2) *
        smoothResonanceWindow (t / T) := funext fun t ↦ by ring
  rw [heq]
  exact integrable_mul_smoothResonanceWindow_div
    (((continuous_pow 2).comp (continuous_resonatorPoly a X).norm).mul
      ((continuous_pow 2).comp (continuous_multDirichletPoly f N).norm)) hT

/-- First weighted resonance moment for the literal source resonator `resonatorPolyPlus`. -/
noncomputable def momentOnePlus (a : ℕ → ℂ) (X T : ℝ) : ℝ :=
  ∫ t : ℝ, ‖resonatorPolyPlus a X t‖ ^ 2 * smoothResonanceWindow (t / T)

/-- Definitional unfolding of `Papers.arxiv_2303_06739.momentOnePlus`. -/
theorem momentOnePlus_def (a : ℕ → ℂ) (X T : ℝ) :
    momentOnePlus a X T =
      ∫ t : ℝ, ‖resonatorPolyPlus a X t‖ ^ 2 * smoothResonanceWindow (t / T) := by rfl

/-- Nonnegativity of `Papers.arxiv_2303_06739.momentOnePlus`. -/
theorem momentOnePlus_nonneg (a : ℕ → ℂ) (X T : ℝ) : 0 ≤ momentOnePlus a X T :=
  MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (smoothResonanceWindow_nonneg _)

/-- Integrability of the integrand of `Papers.arxiv_2303_06739.momentOnePlus` for `T ≠ 0`. -/
theorem integrable_momentOnePlus_integrand (a : ℕ → ℂ) (X : ℝ) {T : ℝ} (hT : T ≠ 0) :
    MeasureTheory.Integrable fun t : ℝ ↦
      ‖resonatorPolyPlus a X t‖ ^ 2 * smoothResonanceWindow (t / T) :=
  integrable_mul_smoothResonanceWindow_div
    ((continuous_pow 2).comp (continuous_resonatorPolyPlus a X).norm) hT

/-- Second weighted resonance moment for the literal source resonator `resonatorPolyPlus`. -/
noncomputable def momentTwoPlus (f : ArithmeticFunction ℂ) (N : ℕ) (a : ℕ → ℂ) (X T : ℝ) : ℝ :=
  ∫ t : ℝ,
    ‖resonatorPolyPlus a X t‖ ^ 2 * smoothResonanceWindow (t / T) * ‖multDirichletPoly f N t‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2303_06739.momentTwoPlus`. -/
theorem momentTwoPlus_def (f : ArithmeticFunction ℂ) (N : ℕ) (a : ℕ → ℂ) (X T : ℝ) :
    momentTwoPlus f N a X T =
      ∫ t : ℝ, ‖resonatorPolyPlus a X t‖ ^ 2 * smoothResonanceWindow (t / T) *
        ‖multDirichletPoly f N t‖ ^ 2 := by rfl

/-- Nonnegativity of `Papers.arxiv_2303_06739.momentTwoPlus`. -/
theorem momentTwoPlus_nonneg (f : ArithmeticFunction ℂ) (N : ℕ) (a : ℕ → ℂ) (X T : ℝ) :
    0 ≤ momentTwoPlus f N a X T :=
  MeasureTheory.integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (smoothResonanceWindow_nonneg _)) (sq_nonneg _)

/-- Integrability of the integrand of `Papers.arxiv_2303_06739.momentTwoPlus` for `T ≠ 0`. -/
theorem integrable_momentTwoPlus_integrand (f : ArithmeticFunction ℂ) (N : ℕ) (a : ℕ → ℂ) (X : ℝ)
    {T : ℝ} (hT : T ≠ 0) :
    MeasureTheory.Integrable fun t : ℝ ↦
      ‖resonatorPolyPlus a X t‖ ^ 2 * smoothResonanceWindow (t / T) *
        ‖multDirichletPoly f N t‖ ^ 2 := by
  have heq : (fun t : ℝ ↦
      ‖resonatorPolyPlus a X t‖ ^ 2 * smoothResonanceWindow (t / T) *
        ‖multDirichletPoly f N t‖ ^ 2) =
      fun t : ℝ ↦ (‖resonatorPolyPlus a X t‖ ^ 2 * ‖multDirichletPoly f N t‖ ^ 2) *
        smoothResonanceWindow (t / T) := funext fun t ↦ by ring
  rw [heq]
  exact integrable_mul_smoothResonanceWindow_div
    (((continuous_pow 2).comp (continuous_resonatorPolyPlus a X).norm).mul
      ((continuous_pow 2).comp (continuous_multDirichletPoly f N).norm)) hT

end Moments

/-! ### Resonator Parameters, Coefficients, and Diagonal Terms -/

section ResonatorCoefficients

/-- Resonator scale parameter $\lambda(X) = \sqrt{\log X \cdot \log \log X}$. -/
noncomputable def lambdaParam (X : ℝ) : ℝ :=
  Real.sqrt (Real.log X * Real.log (Real.log X))

/-- Definitional unfolding of `Papers.arxiv_2303_06739.lambdaParam`. -/
theorem lambdaParam_def (X : ℝ) :
    lambdaParam X = Real.sqrt (Real.log X * Real.log (Real.log X)) := by rfl

/-- `Papers.arxiv_2303_06739.lambdaParam` is globally nonnegative. -/
theorem lambdaParam_nonneg (X : ℝ) : 0 ≤ lambdaParam X := Real.sqrt_nonneg _

/-- For `Real.exp 1 < X`, `Papers.arxiv_2303_06739.lambdaParam X` is strictly positive. -/
theorem lambdaParam_pos {X : ℝ} (hX : Real.exp 1 < X) : 0 < lambdaParam X := by
  have h1 : 1 < Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hX
  exact Real.sqrt_pos.mpr (mul_pos (by linarith) (Real.log_pos h1))

/-- Squaring identity `lambdaParam X ^ 2 = Real.log X * Real.log (Real.log X)` for
`Real.exp 1 ≤ X`. -/
theorem lambdaParam_sq {X : ℝ} (hX : Real.exp 1 ≤ X) :
    lambdaParam X ^ 2 = Real.log X * Real.log (Real.log X) := by
  have h1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hX
  exact Real.sq_sqrt (mul_nonneg (by linarith) (Real.log_nonneg h1))

/-- Active resonator prime support
$\mathcal{P}(X) = \{p \text{ prime} : \lambda(X)^2 \le p \le \exp((\log \lambda(X))^2)\}$. -/
noncomputable def resonatorPrimes (X : ℝ) : Finset ℕ :=
  Nat.primesInRealIcc ((lambdaParam X) ^ 2) (Real.exp ((Real.log (lambdaParam X)) ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2303_06739.resonatorPrimes`. -/
theorem resonatorPrimes_def (X : ℝ) :
    resonatorPrimes X =
      Nat.primesInRealIcc ((lambdaParam X) ^ 2) (Real.exp ((Real.log (lambdaParam X)) ^ 2)) := by
        rfl

/-- Membership characterization for `Papers.arxiv_2303_06739.resonatorPrimes`. -/
@[simp, grind =]
theorem mem_resonatorPrimes_iff {X : ℝ} {p : ℕ} :
    p ∈ resonatorPrimes X ↔
      (lambdaParam X) ^ 2 ≤ (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp ((Real.log (lambdaParam X)) ^ 2) ∧ p.Prime :=
  Nat.mem_primesInRealIcc

/-- Every element of `Papers.arxiv_2303_06739.resonatorPrimes X` is prime. -/
theorem prime_of_mem_resonatorPrimes {X : ℝ} {p : ℕ} (hp : p ∈ resonatorPrimes X) : p.Prime :=
  (mem_resonatorPrimes_iff.mp hp).2.2

/-- Prime resonator coefficient $r_X(p) = \lambda(X) / (\sqrt{p} \log p)$ for
$p \in \mathcal{P}(X)$ and $0$ otherwise. -/
noncomputable def resonatorPrimeCoeff (X : ℝ) (p : ℕ) : ℝ :=
  if p ∈ resonatorPrimes X then lambdaParam X / (Real.sqrt (p : ℝ) * Real.log (p : ℝ)) else 0

/-- Definitional unfolding of `Papers.arxiv_2303_06739.resonatorPrimeCoeff`. -/
theorem resonatorPrimeCoeff_def (X : ℝ) (p : ℕ) :
    resonatorPrimeCoeff X p =
      if p ∈ resonatorPrimes X then lambdaParam X / (Real.sqrt (p : ℝ) * Real.log (p : ℝ))
      else 0 := by rfl

/-- Evaluation of `Papers.arxiv_2303_06739.resonatorPrimeCoeff` at an active prime. -/
@[simp]
theorem resonatorPrimeCoeff_of_mem {X : ℝ} {p : ℕ} (hp : p ∈ resonatorPrimes X) :
    resonatorPrimeCoeff X p = lambdaParam X / (Real.sqrt (p : ℝ) * Real.log (p : ℝ)) :=
  ite_eq_left hp

/-- Vanishing of `Papers.arxiv_2303_06739.resonatorPrimeCoeff` outside `resonatorPrimes X`. -/
@[simp]
theorem resonatorPrimeCoeff_eq_zero_of_notMem {X : ℝ} {p : ℕ} (hp : p ∉ resonatorPrimes X) :
    resonatorPrimeCoeff X p = 0 := ite_eq_right hp

/-- `Papers.arxiv_2303_06739.resonatorPrimeCoeff` is globally nonnegative. -/
theorem resonatorPrimeCoeff_nonneg (X : ℝ) (p : ℕ) : 0 ≤ resonatorPrimeCoeff X p := by
  by_cases hp : p ∈ resonatorPrimes X
  · rw [resonatorPrimeCoeff_of_mem hp]
    exact div_nonneg (lambdaParam_nonneg X)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg p))
  · rw [resonatorPrimeCoeff_eq_zero_of_notMem hp]

private lemma sqfreeMultR_eq_zero_of_notMem_sqfreeNumbersOfPrimes {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {g : ℕ → ℝ} (hg : ∀ p ∉ P, g p = 0) {n : ℕ}
    (hn : n ∉ sqfreeNumbersOfPrimes P) : sqfreeMultR g n = 0 := by
  by_cases hsq : Squarefree n
  · have hnot : ¬ ∀ p ∈ n.primeFactors, p ∈ P := fun hsub ↦
      hn ((mem_sqfreeNumbersOfPrimes_iff hP).mpr ⟨hsq, hsub⟩)
    push Not at hnot
    obtain ⟨p, hp_fac, hp_not⟩ := hnot
    rw [sqfreeMultR_def, ite_eq_left hsq]
    exact Finset.prod_eq_zero hp_fac (hg p hp_not)
  · exact sqfreeMultR_eq_zero_of_not_squarefree g hsq

/-- Squarefree multiplicative resonator weight $r_X(n)$ supported on squarefree numbers with prime
factors in `resonatorPrimes X`. -/
noncomputable def resonatorCoeff (X : ℝ) (n : ℕ) : ℝ :=
  sqfreeMultR (resonatorPrimeCoeff X) n

/-- Definitional unfolding of `Papers.arxiv_2303_06739.resonatorCoeff`. -/
theorem resonatorCoeff_def (X : ℝ) (n : ℕ) :
    resonatorCoeff X n = sqfreeMultR (resonatorPrimeCoeff X) n := by rfl

/-- At `0`, `Papers.arxiv_2303_06739.resonatorCoeff X 0 = 0`. -/
@[simp, grind =]
theorem resonatorCoeff_zero (X : ℝ) : resonatorCoeff X 0 = 0 := sqfreeMultR_zero _

/-- At `1`, `Papers.arxiv_2303_06739.resonatorCoeff X 1 = 1`. -/
@[simp, grind =]
theorem resonatorCoeff_one (X : ℝ) : resonatorCoeff X 1 = 1 := sqfreeMultR_one _

/-- At a prime `p`, `Papers.arxiv_2303_06739.resonatorCoeff X p` equals
`resonatorPrimeCoeff X p`. -/
@[simp, grind =]
theorem resonatorCoeff_prime (X : ℝ) {p : ℕ} (hp : p.Prime) :
    resonatorCoeff X p = resonatorPrimeCoeff X p := sqfreeMultR_prime _ hp

/-- Vanishing of `Papers.arxiv_2303_06739.resonatorCoeff` at non-squarefree integers. -/
theorem resonatorCoeff_eq_zero_of_not_squarefree (X : ℝ) {n : ℕ} (hn : ¬ Squarefree n) :
    resonatorCoeff X n = 0 := sqfreeMultR_eq_zero_of_not_squarefree _ hn

/-- `Papers.arxiv_2303_06739.resonatorCoeff` is globally nonnegative. -/
theorem resonatorCoeff_nonneg (X : ℝ) (n : ℕ) : 0 ≤ resonatorCoeff X n :=
  sqfreeMultR_nonneg (fun p _ ↦ resonatorPrimeCoeff_nonneg X p) n

/-- Coprime multiplicativity of `Papers.arxiv_2303_06739.resonatorCoeff`. -/
theorem resonatorCoeff_mul_of_coprime (X : ℝ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    resonatorCoeff X (m * n) = resonatorCoeff X m * resonatorCoeff X n :=
  sqfreeMultR_mul_of_coprime _ hcop

/-- Vanishing of `Papers.arxiv_2303_06739.resonatorCoeff` outside
`sqfreeNumbersOfPrimes (resonatorPrimes X)`. -/
theorem resonatorCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes (X : ℝ) {n : ℕ}
    (hn : n ∉ sqfreeNumbersOfPrimes (resonatorPrimes X)) : resonatorCoeff X n = 0 :=
  sqfreeMultR_eq_zero_of_notMem_sqfreeNumbersOfPrimes
    (fun _ hp ↦ prime_of_mem_resonatorPrimes hp)
    (fun _ hp ↦ resonatorPrimeCoeff_eq_zero_of_notMem hp) hn

/-- Tilted prime resonator coefficient $t_X(p) = r_X(p) / (1 + r_X(p)^2)$. -/
noncomputable def resonatorTiltedPrimeCoeff (X : ℝ) (p : ℕ) : ℝ :=
  resonatorPrimeCoeff X p / (1 + (resonatorPrimeCoeff X p) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2303_06739.resonatorTiltedPrimeCoeff`. -/
theorem resonatorTiltedPrimeCoeff_def (X : ℝ) (p : ℕ) :
    resonatorTiltedPrimeCoeff X p =
      resonatorPrimeCoeff X p / (1 + (resonatorPrimeCoeff X p) ^ 2) := by rfl

/-- Vanishing of `Papers.arxiv_2303_06739.resonatorTiltedPrimeCoeff` outside
`resonatorPrimes X`. -/
@[simp]
theorem resonatorTiltedPrimeCoeff_eq_zero_of_notMem {X : ℝ} {p : ℕ}
    (hp : p ∉ resonatorPrimes X) : resonatorTiltedPrimeCoeff X p = 0 := by
  simp [resonatorTiltedPrimeCoeff_def, resonatorPrimeCoeff_eq_zero_of_notMem hp]

/-- `Papers.arxiv_2303_06739.resonatorTiltedPrimeCoeff` is globally nonnegative. -/
theorem resonatorTiltedPrimeCoeff_nonneg (X : ℝ) (p : ℕ) :
    0 ≤ resonatorTiltedPrimeCoeff X p :=
  div_nonneg (resonatorPrimeCoeff_nonneg X p) (by positivity)

/-- Upper bound `resonatorTiltedPrimeCoeff X p ≤ resonatorPrimeCoeff X p`. -/
theorem resonatorTiltedPrimeCoeff_le_resonatorPrimeCoeff (X : ℝ) (p : ℕ) :
    resonatorTiltedPrimeCoeff X p ≤ resonatorPrimeCoeff X p :=
  div_le_self (resonatorPrimeCoeff_nonneg X p)
    (by linarith [sq_nonneg (resonatorPrimeCoeff X p)])

/-- Squarefree multiplicative tilted resonator weight $t_X(n)$ with prime values
$t_X(p) = r_X(p) / (1 + r_X(p)^2)$. -/
noncomputable def resonatorTiltedCoeff (X : ℝ) (n : ℕ) : ℝ :=
  sqfreeMultR (resonatorTiltedPrimeCoeff X) n

/-- Definitional unfolding of `Papers.arxiv_2303_06739.resonatorTiltedCoeff`. -/
theorem resonatorTiltedCoeff_def (X : ℝ) (n : ℕ) :
    resonatorTiltedCoeff X n = sqfreeMultR (resonatorTiltedPrimeCoeff X) n := by rfl

/-- At `0`, `Papers.arxiv_2303_06739.resonatorTiltedCoeff X 0 = 0`. -/
@[simp, grind =]
theorem resonatorTiltedCoeff_zero (X : ℝ) : resonatorTiltedCoeff X 0 = 0 := sqfreeMultR_zero _

/-- At `1`, `Papers.arxiv_2303_06739.resonatorTiltedCoeff X 1 = 1`. -/
@[simp, grind =]
theorem resonatorTiltedCoeff_one (X : ℝ) : resonatorTiltedCoeff X 1 = 1 := sqfreeMultR_one _

/-- At a prime `p`, `Papers.arxiv_2303_06739.resonatorTiltedCoeff X p` equals
`resonatorTiltedPrimeCoeff X p`. -/
@[simp, grind =]
theorem resonatorTiltedCoeff_prime (X : ℝ) {p : ℕ} (hp : p.Prime) :
    resonatorTiltedCoeff X p = resonatorTiltedPrimeCoeff X p := sqfreeMultR_prime _ hp

/-- Vanishing of `Papers.arxiv_2303_06739.resonatorTiltedCoeff` at non-squarefree integers. -/
theorem resonatorTiltedCoeff_eq_zero_of_not_squarefree (X : ℝ) {n : ℕ} (hn : ¬ Squarefree n) :
    resonatorTiltedCoeff X n = 0 := sqfreeMultR_eq_zero_of_not_squarefree _ hn

/-- `Papers.arxiv_2303_06739.resonatorTiltedCoeff` is globally nonnegative. -/
theorem resonatorTiltedCoeff_nonneg (X : ℝ) (n : ℕ) : 0 ≤ resonatorTiltedCoeff X n :=
  sqfreeMultR_nonneg (fun p _ ↦ resonatorTiltedPrimeCoeff_nonneg X p) n

/-- Coprime multiplicativity of `Papers.arxiv_2303_06739.resonatorTiltedCoeff`. -/
theorem resonatorTiltedCoeff_mul_of_coprime (X : ℝ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    resonatorTiltedCoeff X (m * n) = resonatorTiltedCoeff X m * resonatorTiltedCoeff X n :=
  sqfreeMultR_mul_of_coprime _ hcop

/-- Vanishing of `Papers.arxiv_2303_06739.resonatorTiltedCoeff` outside
`sqfreeNumbersOfPrimes (resonatorPrimes X)`. -/
theorem resonatorTiltedCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes (X : ℝ) {n : ℕ}
    (hn : n ∉ sqfreeNumbersOfPrimes (resonatorPrimes X)) : resonatorTiltedCoeff X n = 0 :=
  sqfreeMultR_eq_zero_of_notMem_sqfreeNumbersOfPrimes
    (fun _ hp ↦ prime_of_mem_resonatorPrimes hp)
    (fun _ hp ↦ resonatorTiltedPrimeCoeff_eq_zero_of_notMem hp) hn

/-- Dividing `resonatorCoeff X n` by $\prod_{p \mid n} (1 + r_X(p)^2)$ yields
`resonatorTiltedCoeff X n`. -/
theorem resonatorCoeff_div_prod_primeFactors_eq_resonatorTiltedCoeff (X : ℝ) (n : ℕ) :
    resonatorCoeff X n / ∏ p ∈ n.primeFactors, (1 + (resonatorPrimeCoeff X p) ^ 2) =
      resonatorTiltedCoeff X n := by
  by_cases hsq : Squarefree n
  · rw [resonatorCoeff_def, resonatorTiltedCoeff_def, sqfreeMultR_def, ite_eq_left hsq,
      sqfreeMultR_def, ite_eq_left hsq, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ rfl
  · rw [resonatorCoeff_eq_zero_of_not_squarefree X hsq, zero_div,
      resonatorTiltedCoeff_eq_zero_of_not_squarefree X hsq]

/-- Coprime-pair identity: dividing `resonatorCoeff X a' * resonatorCoeff X b'` by
$\prod_{p \mid a' b'} (1 + r_X(p)^2)$ gives `resonatorTiltedCoeff X a' * resonatorTiltedCoeff X b'`.
-/
theorem resonatorCoeff_mul_div_prod_primeFactors_eq_resonatorTiltedCoeff (X : ℝ) {a' b' : ℕ}
    (hcop : Nat.Coprime a' b') :
    resonatorCoeff X a' * resonatorCoeff X b' /
        ∏ p ∈ (a' * b').primeFactors, (1 + (resonatorPrimeCoeff X p) ^ 2) =
      resonatorTiltedCoeff X a' * resonatorTiltedCoeff X b' := by
  rcases eq_or_ne a' 0 with rfl | ha'
  · simp
  rcases eq_or_ne b' 0 with rfl | hb'
  · simp
  rw [Nat.primeFactors_mul ha' hb', Finset.prod_union hcop.disjoint_primeFactors,
    ← div_mul_div_comm, resonatorCoeff_div_prod_primeFactors_eq_resonatorTiltedCoeff,
    resonatorCoeff_div_prod_primeFactors_eq_resonatorTiltedCoeff]

/-- Finite Euler product identity for the sum of squares of `resonatorCoeff` over
`sqfreeNumbersOfPrimes (resonatorPrimes X)`. -/
theorem sum_sqfreeNumbersOfPrimes_resonatorCoeff_sq (X : ℝ) :
    ∑ n ∈ sqfreeNumbersOfPrimes (resonatorPrimes X), (resonatorCoeff X n) ^ 2 =
      ∏ p ∈ resonatorPrimes X, (1 + (resonatorPrimeCoeff X p) ^ 2) := by
  have hsq_eq : ∀ n ∈ sqfreeNumbersOfPrimes (resonatorPrimes X),
      (resonatorCoeff X n) ^ 2 = sqfreeMultR (fun p ↦ (resonatorPrimeCoeff X p) ^ 2) n := by
    intro n hn
    have hsq := squarefree_of_mem_sqfreeNumbersOfPrimes
      (fun _ hp ↦ prime_of_mem_resonatorPrimes hp) hn
    rw [resonatorCoeff_def, sqfreeMultR_def, ite_eq_left hsq, sqfreeMultR_def, ite_eq_left hsq,
      Finset.prod_pow]
  rw [Finset.sum_congr rfl hsq_eq]
  exact sum_sqfreeNumbersOfPrimes_sqfreeMultR (fun _ hp ↦ prime_of_mem_resonatorPrimes hp) _

/-- Summability of `n ↦ (resonatorCoeff X n) ^ 2` over `ℕ`. -/
theorem summable_resonatorCoeff_sq (X : ℝ) :
    Summable fun n : ℕ ↦ (resonatorCoeff X n) ^ 2 :=
  summable_of_ne_finset_zero (s := sqfreeNumbersOfPrimes (resonatorPrimes X)) fun n hn ↦ by
    rw [resonatorCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes X hn, zero_pow two_ne_zero]

/-- Infinite series Euler product identity for `∑' n : ℕ, (resonatorCoeff X n) ^ 2`. -/
theorem tsum_resonatorCoeff_sq (X : ℝ) :
    ∑' n : ℕ, (resonatorCoeff X n) ^ 2 =
      ∏ p ∈ resonatorPrimes X, (1 + (resonatorPrimeCoeff X p) ^ 2) := by
  rw [tsum_eq_sum (s := sqfreeNumbersOfPrimes (resonatorPrimes X)) fun n hn ↦ by
    rw [resonatorCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes X hn, zero_pow two_ne_zero]]
  exact sum_sqfreeNumbersOfPrimes_resonatorCoeff_sq X

/-- Diagonal main term $M$ from Hough's parametrization of $ma = nb$. -/
noncomputable def diagonalMainTerm (X N : ℝ) : ℝ :=
  ∑ a' ∈ Finset.Icc 1 ⌊min X N⌋₊, ∑ b' ∈ Finset.Icc 1 ⌊min X N⌋₊,
    if Nat.Coprime a' b' then
      resonatorCoeff X a' * resonatorCoeff X b' * ((a' : ℝ) * (b' : ℝ)) /
        ((max a' b' : ℝ) ^ 3) /
        ∏ p ∈ (a' * b').primeFactors, (1 + (resonatorPrimeCoeff X p) ^ 2)
    else 0

/-- Definitional unfolding of `Papers.arxiv_2303_06739.diagonalMainTerm`. -/
theorem diagonalMainTerm_def (X N : ℝ) :
    diagonalMainTerm X N =
      ∑ a' ∈ Finset.Icc 1 ⌊min X N⌋₊, ∑ b' ∈ Finset.Icc 1 ⌊min X N⌋₊,
        if Nat.Coprime a' b' then
          resonatorCoeff X a' * resonatorCoeff X b' * ((a' : ℝ) * (b' : ℝ)) /
            ((max a' b' : ℝ) ^ 3) /
            ∏ p ∈ (a' * b').primeFactors, (1 + (resonatorPrimeCoeff X p) ^ 2)
        else 0 := by rfl

/-- Rewrite of `Papers.arxiv_2303_06739.diagonalMainTerm` in terms of the tilted resonator weights
`resonatorTiltedCoeff`. -/
theorem diagonalMainTerm_eq_sum_tilted (X N : ℝ) :
    diagonalMainTerm X N =
      ∑ a' ∈ Finset.Icc 1 ⌊min X N⌋₊, ∑ b' ∈ Finset.Icc 1 ⌊min X N⌋₊,
        if Nat.Coprime a' b' then
          resonatorTiltedCoeff X a' * resonatorTiltedCoeff X b' * ((a' : ℝ) * (b' : ℝ)) /
            ((max a' b' : ℝ) ^ 3)
        else 0 := by
  rw [diagonalMainTerm_def]
  refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  split_ifs with hcop
  · have hdiv := resonatorCoeff_mul_div_prod_primeFactors_eq_resonatorTiltedCoeff X hcop
    calc
      resonatorCoeff X a' * resonatorCoeff X b' * ((a' : ℝ) * (b' : ℝ)) /
          ((max a' b' : ℝ) ^ 3) /
          ∏ p ∈ (a' * b').primeFactors, (1 + (resonatorPrimeCoeff X p) ^ 2)
          = (resonatorCoeff X a' * resonatorCoeff X b' /
              ∏ p ∈ (a' * b').primeFactors, (1 + (resonatorPrimeCoeff X p) ^ 2)) *
              ((a' : ℝ) * (b' : ℝ)) / ((max a' b' : ℝ) ^ 3) := by ring
      _ = resonatorTiltedCoeff X a' * resonatorTiltedCoeff X b' * ((a' : ℝ) * (b' : ℝ)) /
            ((max a' b' : ℝ) ^ 3) := by rw [hdiv]
  · rfl

/-- `Papers.arxiv_2303_06739.diagonalMainTerm` is globally nonnegative. -/
theorem diagonalMainTerm_nonneg (X N : ℝ) : 0 ≤ diagonalMainTerm X N := by
  rw [diagonalMainTerm_eq_sum_tilted]
  refine Finset.sum_nonneg fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ ?_
  split_ifs
  · exact div_nonneg (mul_nonneg (mul_nonneg (resonatorTiltedCoeff_nonneg X a')
      (resonatorTiltedCoeff_nonneg X b')) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (by positivity)
  · exact le_rfl

/-- Diagonal Rankin-trick error term $E$ with exponent $\alpha$. -/
noncomputable def diagonalErrorTerm (X N α : ℝ) : ℝ :=
  (∏ p ∈ resonatorPrimes X, (1 + (resonatorPrimeCoeff X p) ^ 2))⁻¹ * X ^ (-α) *
    ∑ a' ∈ Finset.Icc 1 ⌊min X N⌋₊, ∑ b' ∈ Finset.Icc 1 ⌊min X N⌋₊,
      if Nat.Coprime a' b' then
        resonatorCoeff X a' * resonatorCoeff X b' *
          ((((a' : ℝ) * (b' : ℝ)) ^ (1 + α)) / (((a' : ℝ) * (b' : ℝ)) ^ (3 / 2 : ℝ))) *
          ∑' g : ℕ, if Nat.Coprime g (a' * b') then (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α else 0
      else 0

/-- Definitional unfolding of `Papers.arxiv_2303_06739.diagonalErrorTerm`. -/
theorem diagonalErrorTerm_def (X N α : ℝ) :
    diagonalErrorTerm X N α =
      (∏ p ∈ resonatorPrimes X, (1 + (resonatorPrimeCoeff X p) ^ 2))⁻¹ * X ^ (-α) *
        ∑ a' ∈ Finset.Icc 1 ⌊min X N⌋₊, ∑ b' ∈ Finset.Icc 1 ⌊min X N⌋₊,
          if Nat.Coprime a' b' then
            resonatorCoeff X a' * resonatorCoeff X b' *
              ((((a' : ℝ) * (b' : ℝ)) ^ (1 + α)) / (((a' : ℝ) * (b' : ℝ)) ^ (3 / 2 : ℝ))) *
              ∑' g : ℕ, if Nat.Coprime g (a' * b') then
                (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α else 0
          else 0 := by rfl

/-- Reduction of the inner infinite series in `Papers.arxiv_2303_06739.diagonalErrorTerm` to a
finite sum over `sqfreeNumbersOfPrimes (resonatorPrimes X)`. -/
theorem diagonalErrorTerm_tsum_eq_finset_sum (X N α : ℝ) :
    diagonalErrorTerm X N α =
      (∏ p ∈ resonatorPrimes X, (1 + (resonatorPrimeCoeff X p) ^ 2))⁻¹ * X ^ (-α) *
        ∑ a' ∈ Finset.Icc 1 ⌊min X N⌋₊, ∑ b' ∈ Finset.Icc 1 ⌊min X N⌋₊,
          if Nat.Coprime a' b' then
            resonatorCoeff X a' * resonatorCoeff X b' *
              ((((a' : ℝ) * (b' : ℝ)) ^ (1 + α)) / (((a' : ℝ) * (b' : ℝ)) ^ (3 / 2 : ℝ))) *
              ∑ g ∈ (sqfreeNumbersOfPrimes (resonatorPrimes X)).filter
                (fun g ↦ Nat.Coprime g (a' * b')),
                (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α
          else 0 := by
  rw [diagonalErrorTerm_def]
  congr 1
  refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  split_ifs with hcop
  · congr 1
    have htsum : ∑' g : ℕ,
        (if Nat.Coprime g (a' * b') then (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α else 0) =
        ∑ g ∈ (sqfreeNumbersOfPrimes (resonatorPrimes X)).filter
          (fun g ↦ Nat.Coprime g (a' * b')),
          if Nat.Coprime g (a' * b') then (resonatorCoeff X g) ^ 2 * (g : ℝ) ^ α else 0 := by
      refine tsum_eq_sum fun g hg ↦ ?_
      rw [Finset.mem_filter, not_and] at hg
      by_cases hg_mem : g ∈ sqfreeNumbersOfPrimes (resonatorPrimes X)
      · rw [ite_eq_right (hg hg_mem)]
      · simp [resonatorCoeff_eq_zero_of_notMem_sqfreeNumbersOfPrimes X hg_mem]
    rw [htsum]
    exact Finset.sum_congr rfl fun g hg ↦ ite_eq_left (Finset.mem_filter.mp hg).2
  · rfl

/-- `Papers.arxiv_2303_06739.diagonalErrorTerm` is globally nonnegative. -/
theorem diagonalErrorTerm_nonneg (X N α : ℝ) : 0 ≤ diagonalErrorTerm X N α := by
  rw [diagonalErrorTerm_tsum_eq_finset_sum]
  rcases lt_or_ge X 0 with hX | hX
  · have hmin : min X N ≤ 0 := (min_le_left X N).trans hX.le
    rw [Nat.floor_of_nonpos hmin, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, mul_zero]
  · refine mul_nonneg (mul_nonneg ?_ (Real.rpow_nonneg hX (-α))) ?_
    · exact inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ by positivity)
    · refine Finset.sum_nonneg fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ ?_
      split_ifs
      · refine mul_nonneg (mul_nonneg (mul_nonneg (resonatorCoeff_nonneg X a')
          (resonatorCoeff_nonneg X b')) ?_) ?_
        · exact div_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Nat.cast_nonneg _)) _) (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Nat.cast_nonneg _)) _)
        · exact Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · exact le_rfl

end ResonatorCoefficients

/-! ### Non-Vacuity Witnesses for the Steinhaus Family -/

section Witnesses

/-- The complex cast of Liouville's function belongs to
`Papers.arxiv_2303_06739.steinhausFamily`. -/
theorem liouville_mem_steinhausFamily :
    (ArithmeticFunction.liouville : ArithmeticFunction ℂ) ∈ steinhausFamily := by
  rw [mem_steinhausFamily_iff, isUnitCircleCompletelyMultiplicative_iff]
  refine ⟨ArithmeticFunction.isCompletelyMultiplicative_liouville.intCast, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.liouville_apply hn0]
  push_cast
  simp

/-- Existence of a genuinely non-real unit-circle completely multiplicative function in
`Papers.arxiv_2303_06739.steinhausFamily` taking value `Complex.I` at `2`. -/
theorem exists_nonreal_mem_steinhausFamily :
    ∃ f ∈ steinhausFamily, f 2 = Complex.I := by
  let f : ArithmeticFunction ℂ :=
    { toFun := fun n ↦ if n = 0 then 0 else Complex.I ^ (n.factorization 2)
      map_zero' := ite_eq_left rfl }
  have hf_apply (n : ℕ) : f n = if n = 0 then 0 else Complex.I ^ (n.factorization 2) := rfl
  refine ⟨f, ?_, ?_⟩
  · rw [mem_steinhausFamily_iff, isUnitCircleCompletelyMultiplicative_iff]
    refine ⟨ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩, fun n hn ↦ ?_⟩
    · simp [hf_apply]
    · intro m n hm hn
      simp only [hf_apply, mul_ne_zero hm hn, ↓reduceIte, hm, hn, Nat.factorization_mul hm hn,
        Finsupp.coe_add, Pi.add_apply, pow_add]
    · have hn0 : n ≠ 0 := by omega
      simp [hf_apply, hn0]
  · simp [hf_apply, Nat.Prime.factorization_self Nat.prime_two]

end Witnesses

end Papers.arxiv_2303_06739
