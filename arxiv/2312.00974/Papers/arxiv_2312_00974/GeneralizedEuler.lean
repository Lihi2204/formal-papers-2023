module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nguyen, "Polynomial formulations of
   Multivariable Arithmetic Progressions of Alternating Powers", arXiv:2312.00974,
   https://arxiv.org/abs/2312.00974. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolGenerating
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Generalized Euler Numbers, Polynomials, and Multivariable Power Sums

This module develops generalized Euler numbers `genEulerNumber`, generalized Euler polynomials
`genEulerPoly`, their formal exponential generating series `genEulerNumberSeries` and
`genEulerPolySeries`, their convergent complex analytic generating kernel `genEulerKernel`,
multinomial and partition identities, the repaired multivariable arithmetic-progression power-sum
identity with its alternating specialization and `N = 0` corollary, the explicit worked
example, and errata counterexamples for `main.tex`.

## Main declarations

- `genEulerNumberSeries`, `genEulerNumber`, `genEulerPoly`, `genEulerPolySeries`,
  `genEulerKernel`: generalized Euler generating series, numbers, polynomials, and complex kernel
- `genEulerNumberSeries_zero_dim`, `genEulerNumber_zero`, `genEulerPoly_zero`,
  `eval_genEulerPoly_zero`, `coeff_genEulerPolySeries`, `genEulerNumber_one_pi_I`,
  `genEulerPoly_one_pi_I`: base cases, coefficient extraction, and specialization to classical
  Euler numbers and polynomials
- `mul_genEulerNumberSeries`, `mul_genEulerPolySeries`, `iteratedDeriv_genEulerKernel_zero`,
  `hasSum_genEulerKernel`, `exists_pos_poleFree_genEulerKernel`,
  `exists_pos_hasSum_genEulerKernel`: formal functional equation and convergent Taylor expansion
- `genEulerNumber_eq_sum_multinomial`, `genEulerPolySeries_eq_prod`,
  `eval_genEulerPoly_eq_sum_partition`: multinomial expansion and partition convolution identity
- `theorem1_sum_pow_mul_exp`, `theorem1_alternating`, `corollary1_N_zero`: repaired multivariable
  power-sum identity, alternating specialization, and zero-bound corollary
- `example_genEulerPoly_two`, `example_alternating_sum`: worked example evaluation
- `erratum_theorem1_spurious_sub_x`, `erratum_theorem1_pole_condition`,
  `erratum_example_genEulerPoly_two`: counterexamples documenting source discrepancies

## Source correspondence

- `main.tex`, Section 1 (Introduction):
  - Generalized Euler generating functions, numbers, and polynomials: `genEulerNumberSeries`,
    `genEulerNumber`, `genEulerPoly`, `genEulerPolySeries`, `genEulerKernel`,
    `genEulerNumber_one_pi_I`, `genEulerPoly_one_pi_I`, `hasSum_genEulerKernel`
  - Multinomial and partition formulas: `genEulerNumber_eq_sum_multinomial`,
    `eval_genEulerPoly_eq_sum_partition`
  - Multivariable arithmetic-progression power sums and alternating specialization (repaired):
    `theorem1_sum_pow_mul_exp`, `theorem1_alternating`
  - Zero-bound corollary: `corollary1_N_zero`
  - Worked example: `example_genEulerPoly_two`, `example_alternating_sum`

## Formalization Notes

- In `main.tex`, the multivariable power-sum identity includes a
  spurious `- x` inside the exponential factor `exp(c * (P_S + A_S · 1_{|S|} - x))` (and
  similarly in the alternating specialization): `erratum_theorem1_spurious_sub_x` exhibits an
  explicit counterexample satisfying all standing assumptions (`r = 1, N = ![0], A = ![1], x = 1,
  s = 1, c = π i`).
- The same theorem only assumes `c` is purely imaginary and not an integral multiple of `2π i`,
  which does not prevent `A_l * c` from being an integral multiple of `2π i` (making `1 - exp(A_l
  * c) = 0`): `erratum_theorem1_pole_condition` witnesses `A = ![2], c = π i`.
- In the worked example (`r = 2, A = (3, 1)`), the source displays `6 - 16 x + 4 x^2` instead of
  the true polynomial `3 / 2 - 4 x + x^2` (off by `4 = 2^2`, whereas the final sum `79275` uses
  `3 / 2 - 4 x + x^2`): `erratum_example_genEulerPoly_two`.
-/

@[expose] public section

namespace Papers.arxiv_2312_00974

open Finset

/-! ### 1. Generalized Euler Series, Numbers, Polynomials, and Analytic Kernel -/

section DefinitionsAndAPI

/-- Formal exponential generating power series of the generalized Euler numbers associated with
parameter `c : ℂ` and weight vector `A : Fin r → ℂ`:
$\prod_{l=0}^{r-1} \mathcal{E}(-e^{A_l c}, A_l X) = \prod_{l=0}^{r-1} \frac{2}{1 - e^{A_l(X + c)}}$
in $\mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def genEulerNumberSeries {r : ℕ} (c : ℂ) (A : Fin r → ℂ) : PowerSeries ℂ :=
  ∏ l : Fin r,
    PowerSeries.rescale (A l)
      (PowerSeries.apostolEulerNumberSeries (-Complex.exp (A l * c)))

/-- Definitional product formula for `genEulerNumberSeries`. -/
theorem genEulerNumberSeries_def {r : ℕ} (c : ℂ) (A : Fin r → ℂ) :
    genEulerNumberSeries c A =
      ∏ l : Fin r,
        PowerSeries.rescale (A l)
          (PowerSeries.apostolEulerNumberSeries (-Complex.exp (A l * c))) :=
  rfl

/-- In dimension $r = 0$, `genEulerNumberSeries c A = 1`. -/
@[simp, grind =]
theorem genEulerNumberSeries_zero_dim (c : ℂ) (A : Fin 0 → ℂ) :
    genEulerNumberSeries c A = 1 := by
  rw [genEulerNumberSeries_def, Finset.prod_eq_one]
  intro l
  exact Fin.elim0 l

/-- The $m$-th generalized Euler number $E_m(c, A) \in \mathbb{C}$ defined by
$E_m(c, A) = m!\,[X^m]\,\mathrm{genEulerNumberSeries}(c, A)$. -/
noncomputable def genEulerNumber {r : ℕ} (c : ℂ) (A : Fin r → ℂ) (m : ℕ) : ℂ :=
  (m.factorial : ℂ) * PowerSeries.coeff m (genEulerNumberSeries c A)

/-- Definitional formula for `genEulerNumber`. -/
theorem genEulerNumber_def {r : ℕ} (c : ℂ) (A : Fin r → ℂ) (m : ℕ) :
    genEulerNumber c A m =
      (m.factorial : ℂ) * PowerSeries.coeff m (genEulerNumberSeries c A) :=
  rfl

private lemma rescale_C_eq {R : Type*} [CommSemiring R] (a b : R) :
    PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

private lemma constantCoeff_rescale_eq {R : Type*} [CommSemiring R] (a : R)
    (f : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma constantCoeff_apostolEulerNumberSeries_all (lam : ℂ) :
    PowerSeries.constantCoeff (PowerSeries.apostolEulerNumberSeries lam) = 2 / (lam + 1) := by
  rw [PowerSeries.apostolEulerNumberSeries_def, map_mul, PowerSeries.constantCoeff_inv, map_add,
    map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp, mul_one, map_one,
    map_ofNat, div_eq_mul_inv]

/-- The $0$-th generalized Euler number is
$2^r / \prod_{l=0}^{r-1} (1 - e^{A_l c})$. -/
@[simp, grind =]
theorem genEulerNumber_zero {r : ℕ} (c : ℂ) (A : Fin r → ℂ) :
    genEulerNumber c A 0 = (2 : ℂ) ^ r / ∏ l : Fin r, (1 - Complex.exp (A l * c)) := by
  rw [genEulerNumber_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, genEulerNumberSeries_def, map_prod]
  simp only [constantCoeff_rescale_eq, constantCoeff_apostolEulerNumberSeries_all]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  ring

/-- In dimension $r = 0$, the generalized Euler number is $\delta_{m, 0}$. -/
theorem genEulerNumber_zero_dim (c : ℂ) (A : Fin 0 → ℂ) (m : ℕ) :
    genEulerNumber c A m = if m = 0 then 1 else 0 := by
  rw [genEulerNumber_def, genEulerNumberSeries_zero_dim, PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

/-- The $m$-th generalized Euler polynomial $E_m(X, c; A) \in \mathbb{C}[X]$ defined by
$\sum_{k=0}^m \binom{m}{k} E_k(c, A) X^{m-k}$. -/
noncomputable def genEulerPoly {r : ℕ} (c : ℂ) (A : Fin r → ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.monomial (m - k) ((m.choose k : ℂ) * genEulerNumber c A k)

/-- Definitional monomial-sum formula for `genEulerPoly`. -/
theorem genEulerPoly_def {r : ℕ} (c : ℂ) (A : Fin r → ℂ) (m : ℕ) :
    genEulerPoly c A m =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.monomial (m - k) ((m.choose k : ℂ) * genEulerNumber c A k) :=
  rfl

/-- Binomial sum formula for `(genEulerPoly c A m).eval x`. -/
theorem eval_genEulerPoly {r : ℕ} (c : ℂ) (A : Fin r → ℂ) (m : ℕ) (x : ℂ) :
    (genEulerPoly c A m).eval x =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) * genEulerNumber c A k * x ^ (m - k) := by
  rw [genEulerPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_monomial]

/-- The $0$-th generalized Euler polynomial is the constant polynomial
$2^r / \prod_{l=0}^{r-1} (1 - e^{A_l c})$. -/
@[simp, grind =]
theorem genEulerPoly_zero {r : ℕ} (c : ℂ) (A : Fin r → ℂ) :
    genEulerPoly c A 0 =
      Polynomial.C ((2 : ℂ) ^ r / ∏ l : Fin r, (1 - Complex.exp (A l * c))) := by
  simp [genEulerPoly_def]

/-- Evaluating `genEulerPoly c A m` at $0$ recovers `genEulerNumber c A m`. -/
@[simp, grind =]
theorem eval_genEulerPoly_zero {r : ℕ} (c : ℂ) (A : Fin r → ℂ) (m : ℕ) :
    (genEulerPoly c A m).eval 0 = genEulerNumber c A m := by
  rw [eval_genEulerPoly, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hz : ∑ k ∈ Finset.range m,
      (m.choose k : ℂ) * genEulerNumber c A k * (0 : ℂ) ^ (m - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), mul_zero]
  rw [hz, zero_add]

/-- In dimension $r = 0$, the $m$-th generalized Euler polynomial is $X^m$. -/
theorem genEulerPoly_zero_dim (c : ℂ) (A : Fin 0 → ℂ) (m : ℕ) :
    genEulerPoly c A m = Polynomial.X ^ m := by
  rw [genEulerPoly_def, Finset.sum_range_succ', Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, genEulerNumber_zero_dim, ite_eq_left rfl, one_mul,
    Polynomial.monomial_one_right_eq_X_pow]
  have hzero : ∑ k ∈ Finset.range m,
      Polynomial.monomial (m - (k + 1))
        ((m.choose (k + 1) : ℂ) * genEulerNumber c A (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [genEulerNumber_zero_dim, ite_eq_right (Nat.succ_ne_zero k), mul_zero,
        Polynomial.monomial_zero_right]
  rw [hzero, zero_add]

/-- Formal exponential generating power series of the generalized Euler polynomials evaluated at
$x \in \mathbb{C}$:
$\mathrm{genEulerNumberSeries}(c, A) \cdot \exp(x X) \in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def genEulerPolySeries {r : ℕ} (x c : ℂ) (A : Fin r → ℂ) : PowerSeries ℂ :=
  genEulerNumberSeries c A * PowerSeries.rescale x (PowerSeries.exp ℂ)

/-- Definitional product formula for `genEulerPolySeries`. -/
theorem genEulerPolySeries_def {r : ℕ} (x c : ℂ) (A : Fin r → ℂ) :
    genEulerPolySeries x c A =
      genEulerNumberSeries c A * PowerSeries.rescale x (PowerSeries.exp ℂ) :=
  rfl

private lemma choose_eq_factorial_div {m k : ℕ} (hk : k ≤ m) :
    (m.choose k : ℂ) =
      (m.factorial : ℂ) / ((k.factorial : ℂ) * ((m - k).factorial : ℂ)) := by
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk_ne : ((m - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  field_simp [hk_ne, hmk_ne]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma coeff_mk_mul_rescale_exp (a : ℕ → ℂ) (x : ℂ) (m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.mk (fun k ↦ (k.factorial : ℂ)⁻¹ * a k) *
          PowerSeries.rescale x (PowerSeries.exp ℂ)) =
      (m.factorial : ℂ)⁻¹ *
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * a k * x ^ (m - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    one_div, map_inv₀, map_natCast]
  rw [choose_eq_factorial_div hk]
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk_ne : ((m - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  field_simp [hm_ne, hk_ne, hmk_ne]

/-- The $m$-th coefficient of `genEulerPolySeries x c A` is $(m!)^{-1} E_m(x, c; A)$. -/
@[simp, grind =]
theorem coeff_genEulerPolySeries {r : ℕ} (x c : ℂ) (A : Fin r → ℂ) (m : ℕ) :
    PowerSeries.coeff m (genEulerPolySeries x c A) =
      (m.factorial : ℂ)⁻¹ * (genEulerPoly c A m).eval x := by
  have hnum : genEulerNumberSeries c A =
      PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ * genEulerNumber c A k := by
    ext k
    rw [PowerSeries.coeff_mk, genEulerNumber_def]
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [inv_mul_cancel_left₀ hk]
  rw [genEulerPolySeries_def, hnum, coeff_mk_mul_rescale_exp, eval_genEulerPoly]

/-- At $r = 1$, $c = \pi i$, and $A = ![1]$, `genEulerNumberSeries` equals
`PowerSeries.apostolEulerNumberSeries 1` (the classical Euler-number generating series). -/
theorem genEulerNumberSeries_one_pi_I :
    genEulerNumberSeries (Real.pi * Complex.I) ![1] =
      PowerSeries.apostolEulerNumberSeries (1 : ℂ) := by
  rw [genEulerNumberSeries_def, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, one_mul, Complex.exp_pi_mul_I, neg_neg,
    PowerSeries.rescale_one, RingHom.id_apply]

/-- At $r = 1$, $c = \pi i$, and $A = ![1]$, `genEulerNumber` recovers the classical Euler
polynomial value $E_m(0)$. -/
@[simp, grind =]
theorem genEulerNumber_one_pi_I (m : ℕ) :
    genEulerNumber (Real.pi * Complex.I) ![1] m =
      algebraMap ℚ ℂ ((Polynomial.euler m).eval 0) := by
  rw [genEulerNumber_def, genEulerNumberSeries_one_pi_I, ← apostolEulerNumber_def,
    apostolEulerNumber_one]

/-- At $r = 1$, $c = \pi i$, and $A = ![1]$, `genEulerPoly` recovers `Polynomial.euler m` mapped
into $\mathbb{C}[X]$. -/
@[simp, grind =]
theorem genEulerPoly_one_pi_I (m : ℕ) :
    genEulerPoly (Real.pi * Complex.I) ![1] m =
      (Polynomial.euler m).map (algebraMap ℚ ℂ) := by
  rw [genEulerPoly_def]
  have hEq :
      (∑ k ∈ Finset.range (m + 1),
          Polynomial.monomial (m - k)
            ((m.choose k : ℂ) * genEulerNumber (Real.pi * Complex.I) ![1] k)) =
        Polynomial.apostolEuler (1 : ℂ) m := by
    rw [Polynomial.apostolEuler_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [genEulerNumber_one_pi_I, apostolEulerNumber_one]
  rw [hEq, Polynomial.apostolEuler_one]

/-- Formal functional equation of `genEulerNumberSeries` when $e^{A_l c} \ne 1$ for every $l$:
$\bigl(\prod_{l=0}^{r-1} (1 - e^{A_l c} \exp(A_l X))\bigr)\,\mathrm{genEulerNumberSeries}(c, A)
= 2^r$. -/
theorem mul_genEulerNumberSeries {r : ℕ} {c : ℂ} {A : Fin r → ℂ}
    (hc : ∀ l : Fin r, Complex.exp (A l * c) ≠ 1) :
    (∏ l : Fin r,
        (1 - PowerSeries.C (Complex.exp (A l * c)) *
          PowerSeries.rescale (A l) (PowerSeries.exp ℂ))) *
        genEulerNumberSeries c A =
      (2 : PowerSeries ℂ) ^ r := by
  rw [genEulerNumberSeries_def, ← Finset.prod_mul_distrib]
  have hprod :
      (∏ l : Fin r,
          (1 - PowerSeries.C (Complex.exp (A l * c)) *
            PowerSeries.rescale (A l) (PowerSeries.exp ℂ)) *
          PowerSeries.rescale (A l)
            (PowerSeries.apostolEulerNumberSeries (-Complex.exp (A l * c)))) =
        ∏ _l : Fin r, (2 : PowerSeries ℂ) := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hlam : -Complex.exp (A l * c) ≠ -1 := fun h ↦ hc l (neg_inj.mp h)
    have hmul := congr_arg (PowerSeries.rescale (A l))
      (PowerSeries.mul_apostolEulerNumberSeries hlam)
    rw [map_mul, map_add, map_mul, map_one, map_ofNat, rescale_C_eq, map_neg,
      neg_mul, add_comm, ← sub_eq_add_neg] at hmul
    exact hmul
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Formal functional equation of `genEulerPolySeries` when $e^{A_l c} \ne 1$ for every $l$:
$\bigl(\prod_{l=0}^{r-1} (1 - e^{A_l c} \exp(A_l X))\bigr)\,\mathrm{genEulerPolySeries}(x, c, A)
= 2^r \exp(x X)$. -/
theorem mul_genEulerPolySeries {r : ℕ} (x : ℂ) {c : ℂ} {A : Fin r → ℂ}
    (hc : ∀ l : Fin r, Complex.exp (A l * c) ≠ 1) :
    (∏ l : Fin r,
        (1 - PowerSeries.C (Complex.exp (A l * c)) *
          PowerSeries.rescale (A l) (PowerSeries.exp ℂ))) *
        genEulerPolySeries x c A =
      (2 : PowerSeries ℂ) ^ r * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  rw [genEulerPolySeries_def, ← mul_assoc, mul_genEulerNumberSeries hc]

end DefinitionsAndAPI

section AnalyticKernel

open Complex Topology
open scoped NNReal

/-- Complex analytic exponential generating kernel of the generalized Euler polynomials:
$K(x, c; A; z) = \frac{2^r e^{x z}}{\prod_{l=0}^{r-1} (1 - e^{A_l (z + c)})}$. -/
noncomputable def genEulerKernel {r : ℕ} (x c : ℂ) (A : Fin r → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ) ^ r * Complex.exp (x * z) / ∏ l : Fin r, (1 - Complex.exp (A l * (z + c)))

/-- Definitional formula for `genEulerKernel`. -/
theorem genEulerKernel_def {r : ℕ} (x c : ℂ) (A : Fin r → ℂ) (z : ℂ) :
    genEulerKernel x c A z =
      (2 : ℂ) ^ r * Complex.exp (x * z) / ∏ l : Fin r, (1 - Complex.exp (A l * (z + c))) :=
  rfl

/-- At $z = 0$, `genEulerKernel x c A 0 = 2^r / ∏ l, (1 - exp (A l * c))`. -/
@[simp, grind =]
theorem genEulerKernel_zero {r : ℕ} (x c : ℂ) (A : Fin r → ℂ) :
    genEulerKernel x c A 0 = (2 : ℂ) ^ r / ∏ l : Fin r, (1 - Complex.exp (A l * c)) := by
  simp [genEulerKernel_def]

/-- At $r = 1$, $c = \pi i$, and $A = ![1]$, `genEulerKernel` agrees with `eulerGenKernel`. -/
@[simp, grind =]
theorem genEulerKernel_one_pi_I (x z : ℂ) :
    genEulerKernel x (Real.pi * Complex.I) ![1] z = eulerGenKernel x z := by
  rw [genEulerKernel_def, eulerGenKernel_def, Fin.prod_univ_one]
  simp only [pow_one, Matrix.cons_val_zero, one_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    mul_neg_one, sub_neg_eq_add, add_comm 1 (Complex.exp z)]

private noncomputable def taylorPowerSeries (h : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k h 0

private lemma taylorPowerSeries_congr {h₁ h₂ : ℂ → ℂ} (h : h₁ =ᶠ[𝓝 (0 : ℂ)] h₂) :
    taylorPowerSeries h₁ = taylorPowerSeries h₂ := by
  ext k
  simp only [taylorPowerSeries, PowerSeries.coeff_mk, h.iteratedDeriv_eq k]

private lemma taylorPowerSeries_mul {h₁ h₂ : ℂ → ℂ}
    (hh₁ : AnalyticAt ℂ h₁ 0) (hh₂ : AnalyticAt ℂ h₂ 0) :
    taylorPowerSeries (fun w ↦ h₁ w * h₂ w) = taylorPowerSeries h₁ * taylorPowerSeries h₂ := by
  ext m
  have hcd₁ : ContDiffAt ℂ (m : WithTop ℕ∞) h₁ 0 := hh₁.contDiffAt.of_le le_top
  have hcd₂ : ContDiffAt ℂ (m : WithTop ℕ∞) h₂ 0 := hh₂.contDiffAt.of_le le_top
  have hleib := iteratedDeriv_mul (x := (0 : ℂ)) hcd₁ hcd₂
  rw [Pi.mul_def] at hleib
  rw [taylorPowerSeries, PowerSeries.coeff_mk, hleib, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  simp only [taylorPowerSeries, PowerSeries.coeff_mk]
  rw [choose_eq_factorial_div hk]
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk_ne : ((m - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  field_simp [hm_ne, hk_ne, hmk_ne]

private lemma taylorPowerSeries_prod {r : ℕ} (g : Fin r → ℂ → ℂ)
    (hg : ∀ l : Fin r, AnalyticAt ℂ (g l) 0) :
    taylorPowerSeries (fun w ↦ ∏ l : Fin r, g l w) = ∏ l : Fin r, taylorPowerSeries (g l) := by
  induction r with
  | zero =>
    ext k
    simp only [Finset.univ_eq_empty, Finset.prod_empty, taylorPowerSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    cases k with
    | zero => simp
    | succ k => simp [iteratedDeriv_const]
  | succ r ih =>
    have hprod_eq : (fun w : ℂ ↦ ∏ l : Fin (r + 1), g l w) =
        fun w : ℂ ↦ g 0 w * ∏ l : Fin r, g l.succ w := by
      ext w; exact Fin.prod_univ_succ (fun l ↦ g l w)
    have htail_ana : AnalyticAt ℂ (fun w : ℂ ↦ ∏ l : Fin r, g l.succ w) 0 := by
      have hfin : AnalyticAt ℂ (∏ l : Fin r, fun w ↦ g l.succ w) 0 :=
        Finset.analyticAt_prod Finset.univ fun l _ ↦ hg l.succ
      refine hfin.congr (Filter.Eventually.of_forall fun w ↦ ?_)
      simp [Finset.prod_apply]
    rw [hprod_eq, taylorPowerSeries_mul (hg 0) htail_ana, ih (fun l ↦ g l.succ) fun l ↦ hg l.succ,
      Fin.prod_univ_succ]

private lemma iteratedDeriv_exp_const_mul (a : ℂ) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ ↦ Complex.exp (a * w)) =
      fun w : ℂ ↦ a ^ k * Complex.exp (a * w) := by
  induction k with
  | zero => ext w; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext w
    have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (a * z)) (Complex.exp (a * w) * a) w := by
      simpa only [mul_one] using ((hasDerivAt_id' w).const_mul a).cexp
    rw [(hexp.const_mul (a ^ k)).deriv, pow_succ]
    ring

private lemma taylorPowerSeries_factor (a c : ℂ) :
    taylorPowerSeries (fun w : ℂ ↦ 1 - Complex.exp (a * (w + c))) =
      1 - PowerSeries.C (Complex.exp (a * c)) * PowerSeries.rescale a (PowerSeries.exp ℂ) := by
  have heq : (fun w : ℂ ↦ 1 - Complex.exp (a * (w + c))) =
      fun w : ℂ ↦ 1 - Complex.exp (a * c) * Complex.exp (a * w) := by
    ext w
    rw [mul_add, Complex.exp_add, mul_comm (Complex.exp (a * w))]
  rw [heq]
  ext k
  rw [taylorPowerSeries, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [one_div, map_inv₀, map_natCast]
  cases k with
  | zero =>
    simp [pow_zero, mul_one]
  | succ k =>
    rw [iteratedDeriv_const_sub (Nat.succ_pos k), iteratedDeriv_neg,
      iteratedDeriv_const_mul_field (Complex.exp (a * c)), iteratedDeriv_exp_const_mul]
    dsimp only
    simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, Complex.exp_zero, mul_one, zero_sub,
      pow_succ]
    ring

private lemma taylorPowerSeries_num {r : ℕ} (x : ℂ) :
    taylorPowerSeries (fun w : ℂ ↦ (2 : ℂ) ^ r * Complex.exp (x * w)) =
      (2 : PowerSeries ℂ) ^ r * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  ext k
  rw [taylorPowerSeries, PowerSeries.coeff_mk, iteratedDeriv_const_mul_field ((2 : ℂ) ^ r),
    iteratedDeriv_exp_const_mul]
  dsimp only
  rw [mul_zero, Complex.exp_zero, mul_one, ← map_ofNat PowerSeries.C 2, ← map_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [one_div, map_inv₀, map_natCast]
  ring

/-- On any pole-free open disk around $0$, the $m$-th iterated complex derivative of
`genEulerKernel x c A` at $0$ equals `(genEulerPoly c A m).eval x`. -/
theorem iteratedDeriv_genEulerKernel_zero {r : ℕ} (x c : ℂ) (A : Fin r → ℂ) {R : ℝ}
    (hR0 : 0 < R)
    (hR : ∀ l : Fin r, ∀ w : ℂ, ‖w‖ < R → 1 - Complex.exp (A l * (w + c)) ≠ 0) (m : ℕ) :
    iteratedDeriv m (genEulerKernel x c A) 0 = (genEulerPoly c A m).eval x := by
  let f : ℂ → ℂ := genEulerKernel x c A
  let g : ℂ → ℂ := fun w ↦ ∏ l : Fin r, (1 - Complex.exp (A l * (w + c)))
  have hg_ne : ∀ w : ℂ, ‖w‖ < R → g w ≠ 0 := fun w hw ↦
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ hR l w hw
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) := fun w hw ↦ by
    have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ r * Complex.exp (x * z)) w := by
      fun_prop
    have hd2 : DifferentiableAt ℂ g w := by fun_prop
    exact (hd1.div hd2 (hg_ne w hwR)).differentiableWithinAt
  have hf_ana : AnalyticAt ℂ f 0 :=
    (hf_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hR0)
  have hg_ana : ∀ l : Fin r, AnalyticAt ℂ (fun w ↦ 1 - Complex.exp (A l * (w + c))) 0 :=
    fun l ↦ (differentiable_const _ |>.sub
      ((Complex.differentiable_exp.comp
        ((differentiable_id.add_const c).const_mul (A l))))).analyticAt 0
  have hprod_ana : AnalyticAt ℂ g 0 := by
    have hfin : AnalyticAt ℂ (∏ l : Fin r, fun w ↦ 1 - Complex.exp (A l * (w + c))) 0 :=
      Finset.analyticAt_prod Finset.univ fun l _ ↦ hg_ana l
    refine hfin.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [g, Finset.prod_apply]
  have hev : (fun w : ℂ ↦ g w * f w) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ (2 : ℂ) ^ r * Complex.exp (x * w) := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR0))
      fun w hw ↦ ?_
    have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    simp only [f, g, genEulerKernel_def]
    exact mul_div_cancel₀ _ (hg_ne w hwR)
  have htps :
      (∏ l : Fin r,
          (1 - PowerSeries.C (Complex.exp (A l * c)) *
            PowerSeries.rescale (A l) (PowerSeries.exp ℂ))) *
        taylorPowerSeries f =
      (2 : PowerSeries ℂ) ^ r * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
    calc
      (∏ l : Fin r,
          (1 - PowerSeries.C (Complex.exp (A l * c)) *
            PowerSeries.rescale (A l) (PowerSeries.exp ℂ))) *
          taylorPowerSeries f
          = (∏ l : Fin r, taylorPowerSeries (fun w : ℂ ↦ 1 - Complex.exp (A l * (w + c)))) *
              taylorPowerSeries f := by
            congr 1
            refine Finset.prod_congr rfl fun l _ ↦ (taylorPowerSeries_factor (A l) c).symm
      _ = taylorPowerSeries g * taylorPowerSeries f := by
            rw [← taylorPowerSeries_prod _ hg_ana]
      _ = taylorPowerSeries (fun w ↦ g w * f w) :=
            (taylorPowerSeries_mul hprod_ana hf_ana).symm
      _ = taylorPowerSeries (fun w : ℂ ↦ (2 : ℂ) ^ r * Complex.exp (x * w)) :=
            taylorPowerSeries_congr hev
      _ = (2 : PowerSeries ℂ) ^ r * PowerSeries.rescale x (PowerSeries.exp ℂ) :=
            taylorPowerSeries_num x
  have hc0 : ∀ l : Fin r, Complex.exp (A l * c) ≠ 1 := fun l h ↦ by
    have h0 := hR l 0 (by simpa using hR0)
    simp [h] at h0
  have hG_ne : (∏ l : Fin r,
      (1 - PowerSeries.C (Complex.exp (A l * c)) *
        PowerSeries.rescale (A l) (PowerSeries.exp ℂ))) ≠ 0 := by
    intro h0
    have hconst := congr_arg PowerSeries.constantCoeff h0
    rw [map_prod, map_zero] at hconst
    simp only [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
      constantCoeff_rescale_eq, PowerSeries.constantCoeff_exp, mul_one] at hconst
    exact hg_ne 0 (by simpa using hR0) (by simpa [g] using hconst)
  have hf_eq : taylorPowerSeries f = genEulerPolySeries x c A :=
    mul_left_cancel₀ hG_ne (htps.trans (mul_genEulerPolySeries x hc0).symm)
  have hcoeff := congr_arg (PowerSeries.coeff m) hf_eq
  rw [taylorPowerSeries, PowerSeries.coeff_mk, coeff_genEulerPolySeries] at hcoeff
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) hcoeff

/-- Convergent complex Taylor expansion of `genEulerKernel` on any pole-free open disk
$\|z\| < R$ around $0$:
$\sum_{m=0}^\infty E_m(x, c; A) \frac{z^m}{m!} = K(x, c; A; z)$. -/
theorem hasSum_genEulerKernel {r : ℕ} (x c : ℂ) (A : Fin r → ℂ) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ l : Fin r, ∀ w : ℂ, ‖w‖ < R → 1 - Complex.exp (A l * (w + c)) ≠ 0)
    {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun m : ℕ ↦ (genEulerPoly c A m).eval x * z ^ m / (m.factorial : ℂ))
      (genEulerKernel x c A z) := by
  let f : ℂ → ℂ := genEulerKernel x c A
  let g : ℂ → ℂ := fun w ↦ ∏ l : Fin r, (1 - Complex.exp (A l * (w + c)))
  let R' : ℝ := (‖z‖ + R) / 2
  have hR'0 : 0 < R' := by dsimp [R']; linarith [norm_nonneg z]
  have hR'lt : R' < R := by dsimp [R']; linarith
  have hzR' : ‖z‖ < R' := by dsimp [R']; linarith
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall 0 R') := fun w hw ↦ by
    have hwR : ‖w‖ < R :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hw) hR'lt
    have hg_ne : g w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ hR l w hwR
    have hd1 : DifferentiableAt ℂ (fun u : ℂ ↦ (2 : ℂ) ^ r * Complex.exp (x * u)) w := by
      fun_prop
    have hd2 : DifferentiableAt ℂ g w := by fun_prop
    exact (hd1.div hd2 hg_ne).differentiableWithinAt
  let Rnn : ℝ≥0 := ⟨R', hR'0.le⟩
  have hRnn : (0 : ℝ≥0) < Rnn := by exact_mod_cast hR'0
  have hmem : z ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
    exact_mod_cast hzR'
  have hps := hf_diff.hasFPowerSeriesOnBall hRnn
  have hsum := hps.hasSum hmem
  rw [zero_add] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hfac := hps.factorial_smul 1 m
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    iteratedDeriv_genEulerKernel_zero x c A hR0 hR m] at hfac
  have hone : cauchyPowerSeries f 0 (Rnn : ℝ) m (fun _ ↦ (1 : ℂ)) =
      (genEulerPoly c A m).eval x / (m.factorial : ℂ) := by
    have hfm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [nsmul_eq_mul] at hfac
    rwa [eq_div_iff hfm, mul_comm]
  have hw : cauchyPowerSeries f 0 (Rnn : ℝ) m (fun _ ↦ z) =
      z ^ m * cauchyPowerSeries f 0 (Rnn : ℝ) m (fun _ ↦ (1 : ℂ)) := by
    have hfun : (fun _ : Fin m ↦ z) = fun _ : Fin m ↦ z • (1 : ℂ) := by ext; simp
    conv_lhs => rw [hfun]
    rw [(cauchyPowerSeries f 0 (Rnn : ℝ) m).map_smul_univ]
    simp
  rw [hw, hone]
  ring

/-- Whenever $e^{A_l c} \ne 1$ for every $l$, there exists $R > 0$ such that every factor
$1 - e^{A_l (w + c)}$ is nonvanishing on $\|w\| < R$. -/
theorem exists_pos_poleFree_genEulerKernel {r : ℕ} {c : ℂ} {A : Fin r → ℂ}
    (hc : ∀ l : Fin r, Complex.exp (A l * c) ≠ 1) :
    ∃ R > (0 : ℝ), ∀ l : Fin r, ∀ w : ℂ, ‖w‖ < R → 1 - Complex.exp (A l * (w + c)) ≠ 0 := by
  have hev_each : ∀ l : Fin r, ∀ᶠ w in 𝓝 (0 : ℂ), 1 - Complex.exp (A l * (w + c)) ≠ 0 := by
    intro l
    have hcont : ContinuousAt (fun w : ℂ ↦ 1 - Complex.exp (A l * (w + c))) 0 := by fun_prop
    have hne0 : 1 - Complex.exp (A l * (0 + c)) ≠ 0 := by
      simpa [zero_add, sub_eq_zero] using (hc l).symm
    exact hcont.eventually_ne hne0
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ l : Fin r, 1 - Complex.exp (A l * (w + c)) ≠ 0 :=
    Filter.eventually_all.mpr hev_each
  rcases Metric.mem_nhds_iff.mp hev with ⟨R, hR0, hR⟩
  exact ⟨R, hR0, fun l w hw ↦ hR (by simpa [Metric.mem_ball, dist_zero_right] using hw) l⟩

/-- Whenever $e^{A_l c} \ne 1$ for every $l$, there exists $R > 0$ on which the complex
generalized Euler series converges to `genEulerKernel x c A z` for all $x \in \mathbb{C}$ and
$\|z\| < R$. -/
theorem exists_pos_hasSum_genEulerKernel {r : ℕ} {c : ℂ} {A : Fin r → ℂ}
    (hc : ∀ l : Fin r, Complex.exp (A l * c) ≠ 1) :
    ∃ R > (0 : ℝ), ∀ (x z : ℂ), ‖z‖ < R →
      HasSum (fun m : ℕ ↦ (genEulerPoly c A m).eval x * z ^ m / (m.factorial : ℂ))
        (genEulerKernel x c A z) := by
  rcases exists_pos_poleFree_genEulerKernel hc with ⟨R, hR0, hR⟩
  exact ⟨R, hR0, fun x z hz ↦ hasSum_genEulerKernel x c A hR0 hR hz⟩

/-- Whenever $e^{A_l c} \ne 1$ for every $l$, the $m$-th iterated derivative of
`genEulerKernel x c A` at $0$ equals `(genEulerPoly c A m).eval x`. -/
theorem iteratedDeriv_genEulerKernel_zero_of_ne_one {r : ℕ} (x : ℂ) {c : ℂ} {A : Fin r → ℂ}
    (hc : ∀ l : Fin r, Complex.exp (A l * c) ≠ 1) (m : ℕ) :
    iteratedDeriv m (genEulerKernel x c A) 0 = (genEulerPoly c A m).eval x := by
  rcases exists_pos_poleFree_genEulerKernel hc with ⟨R, hR0, hR⟩
  exact iteratedDeriv_genEulerKernel_zero x c A hR0 hR m

end AnalyticKernel

/-! ### 2. Multinomial Expansion and Partition Convolution Identities -/

section MultinomialAndPartition

private lemma multinomial_univ_cons {k i j : ℕ} {x : Fin k → ℕ} (hx : ∑ r : Fin k, x r = j) :
    Nat.multinomial (Finset.univ : Finset (Fin (k + 1))) (Fin.cons (α := fun _ ↦ ℕ) i x) =
      (i + j).choose i * Nat.multinomial (Finset.univ : Finset (Fin k)) x := by
  let y : Fin (k + 1) → ℕ := Fin.cons i x
  change Nat.multinomial Finset.univ y = _
  have hpos : 0 < i.factorial * ∏ r : Fin k, (x r).factorial :=
    Nat.mul_pos (Nat.factorial_pos i) (Finset.prod_pos fun r _ ↦ Nat.factorial_pos (x r))
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hspec1 := Nat.multinomial_spec (Finset.univ : Finset (Fin (k + 1))) y
  have hp : (∏ r : Fin (k + 1), (y r).factorial) =
      i.factorial * ∏ r : Fin k, (x r).factorial := by
    rw [Fin.prod_univ_succ]; rfl
  have hs : (∑ r : Fin (k + 1), y r) = i + j := by
    rw [Fin.sum_univ_succ, ← hx]; rfl
  rw [hp, hs] at hspec1
  have hspec2 := Nat.multinomial_spec (Finset.univ : Finset (Fin k)) x
  rw [hx] at hspec2
  have hch : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    rw [Nat.choose_symm_add]
    exact Nat.add_choose_mul_factorial_mul_factorial i j
  calc
    (i.factorial * ∏ r : Fin k, (x r).factorial) * Nat.multinomial Finset.univ y =
        (i + j).factorial := hspec1
    _ = (i + j).choose i * i.factorial * j.factorial := hch.symm
    _ = (i + j).choose i * i.factorial *
          ((∏ r : Fin k, (x r).factorial) * Nat.multinomial Finset.univ x) := by rw [hspec2]
    _ = (i.factorial * ∏ r : Fin k, (x r).factorial) *
          ((i + j).choose i * Nat.multinomial Finset.univ x) := by ring

private lemma sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (k n : ℕ)
    (F : (Fin (k + 1) → ℕ) → M) :
    ∑ l ∈ Finset.Nat.antidiagonalTuple (k + 1) n, F l =
      ∑ p ∈ Finset.antidiagonal n,
        ∑ x ∈ Finset.Nat.antidiagonalTuple k p.2, F (Fin.cons p.1 x) := by
  refine (Finset.sum_bij (fun s _ ↦ Fin.cons (α := fun _ ↦ ℕ) s.1.1 s.2) ?_ ?_ ?_
      fun _ _ ↦ rfl).symm.trans
    (Finset.sum_sigma (Finset.antidiagonal n) (fun p ↦ Finset.Nat.antidiagonalTuple k p.2)
      (fun s ↦ F (Fin.cons s.1.1 s.2)))
  · rintro ⟨⟨i, j⟩, x⟩ hs
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hs
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.cons_zero]
    dsimp only at hs ⊢
    have htail : (∑ r : Fin k, Fin.cons (α := fun _ ↦ ℕ) i x r.succ) = ∑ r : Fin k, x r := rfl
    omega
  · rintro ⟨⟨i₁, j₁⟩, x₁⟩ hs₁ ⟨⟨i₂, j₂⟩, x₂⟩ hs₂ heq
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hs₁ hs₂
    obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp heq
    have hj : j₁ = j₂ := hs₁.2.symm.trans hs₂.2
    subst hj
    rfl
  · intro l hl
    rw [Finset.Nat.mem_antidiagonalTuple] at hl
    refine ⟨⟨(l 0, ∑ r : Fin k, l r.succ), Fin.tail l⟩, ?_, Fin.cons_self_tail l⟩
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple]
    exact ⟨by simpa [Fin.sum_univ_succ] using hl, rfl⟩

private lemma factorial_mul_coeff_prod_mk (r : ℕ) (f : Fin r → ℕ → ℂ) (m : ℕ) :
    (m.factorial : ℂ) *
        PowerSeries.coeff m
          (∏ i : Fin r, PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ * f i k) =
      ∑ l ∈ Finset.Nat.antidiagonalTuple r m,
        (Nat.multinomial Finset.univ l : ℂ) * ∏ i : Fin r, f i (l i) := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero =>
      simp
    | succ m =>
      simp [Finset.Nat.antidiagonalTuple_zero_succ]
  | succ r ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul, Finset.mul_sum, sum_antidiagonalTuple_succ]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases p with ⟨i, j⟩
    have hij : i + j = m := Finset.mem_antidiagonal.mp hp
    have hfac : ((i + j).factorial : ℂ) * (i.factorial : ℂ)⁻¹ =
        ((i + j).choose i : ℂ) * (j.factorial : ℂ) := by
      have hch : ((i + j).choose i : ℂ) * (i.factorial : ℂ) * (j.factorial : ℂ) =
          ((i + j).factorial : ℂ) := by
        rw [Nat.choose_symm_add]
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)]
      rw [← hch]; ring
    subst hij
    calc
      ((i + j).factorial : ℂ) *
          (PowerSeries.coeff i (PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ * f 0 k) *
            PowerSeries.coeff j
              (∏ r' : Fin r, PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ * f r'.succ k))
          = (((i + j).factorial : ℂ) * (i.factorial : ℂ)⁻¹) *
              (f 0 i *
                PowerSeries.coeff j
                  (∏ r' : Fin r, PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ * f r'.succ k)) := by
            rw [PowerSeries.coeff_mk]; ring
      _ = (((i + j).choose i : ℂ) * (j.factorial : ℂ)) *
            (f 0 i *
              PowerSeries.coeff j
                (∏ r' : Fin r, PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ * f r'.succ k)) := by
            rw [hfac]
      _ = ((i + j).choose i : ℂ) * f 0 i *
            ((j.factorial : ℂ) *
              PowerSeries.coeff j
                (∏ r' : Fin r, PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ * f r'.succ k)) := by
            ring
      _ = ∑ x ∈ Finset.Nat.antidiagonalTuple r j,
            (Nat.multinomial Finset.univ (Fin.cons (α := fun _ ↦ ℕ) i x) : ℂ) *
              ∏ q : Fin (r + 1), f q (Fin.cons (α := fun _ ↦ ℕ) i x q) := by
            rw [ih (fun r' ↦ f r'.succ) j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxsum : ∑ q : Fin r, x q = j := Finset.Nat.mem_antidiagonalTuple.mp hx
            have hprod : (∏ q : Fin (r + 1), f q (Fin.cons (α := fun _ ↦ ℕ) i x q)) =
                f 0 i * ∏ q : Fin r, f q.succ (x q) := by
              rw [Fin.prod_univ_succ]; rfl
            rw [multinomial_univ_cons hxsum, hprod, Nat.cast_mul]; ring

/-- Multinomial expansion of generalized Euler numbers into $1$-dimensional generalized Euler
numbers:
$E_m(c, A) = \sum_{l_0 + \dots + l_{r-1} = m} \binom{m}{l_0, \dots, l_{r-1}}
\prod_{i=0}^{r-1} E_{l_i}(c, (A_i))$. -/
theorem genEulerNumber_eq_sum_multinomial {r : ℕ} (c : ℂ) (A : Fin r → ℂ) (m : ℕ) :
    genEulerNumber c A m =
      ∑ l ∈ Finset.Nat.antidiagonalTuple r m,
        (Nat.multinomial Finset.univ l : ℂ) *
          ∏ i : Fin r, genEulerNumber c (fun _ : Fin 1 ↦ A i) (l i) := by
  have hmk : genEulerNumberSeries c A =
      ∏ i : Fin r, PowerSeries.mk fun k ↦
        (k.factorial : ℂ)⁻¹ * genEulerNumber c (fun _ : Fin 1 ↦ A i) k := by
    rw [genEulerNumberSeries_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ext k
    rw [PowerSeries.coeff_mk, genEulerNumber_def, genEulerNumberSeries_def, Fin.prod_univ_one]
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [inv_mul_cancel_left₀ hk]
  rw [genEulerNumber_def, hmk]
  exact factorial_mul_coeff_prod_mk r (fun i k ↦ genEulerNumber c (fun _ : Fin 1 ↦ A i) k) m

private lemma rescale_sum_exp {ι : Type*} (t : Finset ι) (y : ι → ℂ) :
    PowerSeries.rescale (∑ k ∈ t, y k) (PowerSeries.exp ℂ) =
      ∏ k ∈ t, PowerSeries.rescale (y k) (PowerSeries.exp ℂ) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, PowerSeries.rescale_zero, RingHom.comp_apply,
      PowerSeries.constantCoeff_exp, map_one]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, ← PowerSeries.exp_mul_exp_eq_exp_add]

/-- Partition factorization of `genEulerPolySeries`: decomposing `A` into $d$ blocks of sizes
`s : Fin d → ℕ` and splitting $x = \sum_{k=0}^{d-1} x_k$ factors `genEulerPolySeries x c A`
as the product of the block polynomial generating series. -/
theorem genEulerPolySeries_eq_prod {r d : ℕ} (c : ℂ) (A : Fin r → ℂ) (s : Fin d → ℕ)
    (e : (Σ k : Fin d, Fin (s k)) ≃ Fin r) (xs : Fin d → ℂ) {x : ℂ}
    (hx : x = ∑ k : Fin d, xs k) :
    genEulerPolySeries x c A =
      ∏ k : Fin d, genEulerPolySeries (xs k) c (fun j : Fin (s k) ↦ A (e ⟨k, j⟩)) := by
  have hnum : genEulerNumberSeries c A =
      ∏ k : Fin d, genEulerNumberSeries c (fun j : Fin (s k) ↦ A (e ⟨k, j⟩)) := by
    rw [genEulerNumberSeries_def]
    rw [← Fintype.prod_equiv e
      (fun p : Σ k : Fin d, Fin (s k) ↦
        PowerSeries.rescale (A (e p))
          (PowerSeries.apostolEulerNumberSeries (-Complex.exp (A (e p) * c))))
      (fun l : Fin r ↦
        PowerSeries.rescale (A l)
          (PowerSeries.apostolEulerNumberSeries (-Complex.exp (A l * c))))
      (fun _ ↦ rfl)]
    rw [Fintype.prod_sigma]
    rfl
  rw [genEulerPolySeries_def, hx, hnum, rescale_sum_exp, ← Finset.prod_mul_distrib]
  rfl

/-- Partition convolution identity for generalized Euler polynomials: for any partition of
`Fin r` into $d$ blocks of sizes `s k` and any decomposition $x = \sum_{k=0}^{d-1} x_k$,
$E_m(x, c; A) = \sum_{l_0 + \dots + l_{d-1} = m} \binom{m}{l_0, \dots, l_{d-1}}
\prod_{k=0}^{d-1} E_{l_k}(x_k, c; A'_k)$. -/
theorem eval_genEulerPoly_eq_sum_partition {r d : ℕ} (c : ℂ) (A : Fin r → ℂ) (m : ℕ)
    (s : Fin d → ℕ) (e : (Σ k : Fin d, Fin (s k)) ≃ Fin r) (xs : Fin d → ℂ) {x : ℂ}
    (hx : x = ∑ k : Fin d, xs k) :
    (genEulerPoly c A m).eval x =
      ∑ l ∈ Finset.Nat.antidiagonalTuple d m,
        (Nat.multinomial Finset.univ l : ℂ) *
          ∏ k : Fin d,
            (genEulerPoly c (fun j : Fin (s k) ↦ A (e ⟨k, j⟩)) (l k)).eval (xs k) := by
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac : (genEulerPoly c A m).eval x =
      (m.factorial : ℂ) * PowerSeries.coeff m (genEulerPolySeries x c A) := by
    rw [coeff_genEulerPolySeries, mul_inv_cancel_left₀ hm_ne]
  have hblocks :
      (∏ k : Fin d, genEulerPolySeries (xs k) c (fun j : Fin (s k) ↦ A (e ⟨k, j⟩))) =
        ∏ k : Fin d, PowerSeries.mk fun n ↦
          (n.factorial : ℂ)⁻¹ *
            (genEulerPoly c (fun j : Fin (s k) ↦ A (e ⟨k, j⟩)) n).eval (xs k) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ext n
    rw [coeff_genEulerPolySeries, PowerSeries.coeff_mk]
  rw [hfac, genEulerPolySeries_eq_prod c A s e xs hx, hblocks]
  exact factorial_mul_coeff_prod_mk d
    (fun k n ↦ (genEulerPoly c (fun j : Fin (s k) ↦ A (e ⟨k, j⟩)) n).eval (xs k)) m

end MultinomialAndPartition

/-! ### 3. Repaired Multivariable Power-Sum Theorem, Corollary, Examples, and Errata -/

section TheoremOneAndApplications

private lemma exp_pow_eq_rescale_nat (m : ℕ) :
    (PowerSeries.exp ℂ) ^ m = PowerSeries.rescale (m : ℂ) (PowerSeries.exp ℂ) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, PowerSeries.rescale_zero, RingHom.comp_apply,
      PowerSeries.constantCoeff_exp, map_one]
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, ← PowerSeries.exp_mul_exp_eq_exp_add,
      PowerSeries.rescale_one, RingHom.id_apply]

private lemma one_sub_mul_sum_range_pow {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    (1 - y) * (∑ m ∈ Finset.range n, y ^ m) = 1 - y ^ n := by
  have h := geom_sum_mul y n
  linear_combination -h

private lemma factorial_mul_coeff_C_mul_rescale_exp (a y : ℂ) (s : ℕ) :
    (s.factorial : ℂ) *
        PowerSeries.coeff s (PowerSeries.C a * PowerSeries.rescale y (PowerSeries.exp ℂ)) =
      y ^ s * a := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [one_div, map_inv₀, map_natCast]
  have hs : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  field_simp [hs]

/-- Repaired multivariable polynomial formulation for arithmetic-progression exponential power sums:
when $e^{A_l c} \ne 1$ for every $l \in \mathrm{Fin}\,r$,
$$\sum_{0 \le M \le N} (A \cdot M + x)^s e^{c (A \cdot M)} =
2^{-r} \sum_{S \subseteq \mathrm{Fin}\,r} (-1)^{|S|}
e^{c \sum_{l \in S} A_l (N_l + 1)}
E_s\!\left(\sum_{l \in S} A_l (N_l + 1) + x,\, c;\, A\right).$$ -/
theorem theorem1_sum_pow_mul_exp {r : ℕ} (N : Fin r → ℕ) (A : Fin r → ℂ) (x c : ℂ) (s : ℕ)
    (hc : ∀ l : Fin r, Complex.exp (A l * c) ≠ 1) :
    ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
        ((∑ l, A l * (M l : ℂ)) + x) ^ s * Complex.exp (c * (∑ l, A l * (M l : ℂ))) =
      (2 : ℂ)⁻¹ ^ r *
        ∑ S : Finset (Fin r), (-1 : ℂ) ^ S.card *
          Complex.exp (c * (∑ l ∈ S, A l * ((N l : ℂ) + 1))) *
          (genEulerPoly c A s).eval ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) + x) := by
  classical
  let E : Fin r → PowerSeries ℂ := fun l ↦
    PowerSeries.C (Complex.exp (A l * c)) * PowerSeries.rescale (A l) (PowerSeries.exp ℂ)
  have hE_pow : ∀ (l : Fin r) (m : ℕ),
      E l ^ m =
        PowerSeries.C (Complex.exp (c * (A l * (m : ℂ)))) *
          PowerSeries.rescale (A l * (m : ℂ)) (PowerSeries.exp ℂ) := fun l m ↦ by
    dsimp [E]
    rw [mul_pow, ← map_pow, ← Complex.exp_nat_mul, ← map_pow, exp_pow_eq_rescale_nat,
      PowerSeries.rescale_rescale]
    congr 2
    · congr 1; ring
    · rw [mul_comm]
  have hprod_id :
      (∏ l : Fin r, (1 - E l)) * (∏ l : Fin r, ∑ m ∈ Finset.range (N l + 1), E l ^ m) =
        ∏ l : Fin r, (1 - E l ^ (N l + 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ one_sub_mul_sum_range_pow (E l) (N l + 1)
  have hLHS_sum :
      (∏ l : Fin r, ∑ m ∈ Finset.range (N l + 1), E l ^ m) =
        ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
          PowerSeries.C (Complex.exp (c * ∑ l : Fin r, A l * (M l : ℂ))) *
            PowerSeries.rescale (∑ l : Fin r, A l * (M l : ℂ)) (PowerSeries.exp ℂ) := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    simp_rw [hE_pow]
    rw [Finset.prod_mul_distrib, ← map_prod, ← Complex.exp_sum, ← Finset.mul_sum,
      ← rescale_sum_exp]
  have hRHS_sum :
      (∏ l : Fin r, (1 - E l ^ (N l + 1))) =
        ∑ S : Finset (Fin r), (-1 : PowerSeries ℂ) ^ S.card *
          PowerSeries.C (Complex.exp (c * ∑ l ∈ S, A l * ((N l : ℂ) + 1))) *
            PowerSeries.rescale (∑ l ∈ S, A l * ((N l : ℂ) + 1)) (PowerSeries.exp ℂ) := by
    have h1 : (∏ l : Fin r, (1 - E l ^ (N l + 1))) =
        ∏ l ∈ (Finset.univ : Finset (Fin r)), (1 + (-E l ^ (N l + 1))) := by
      refine Finset.prod_congr rfl fun l _ ↦ sub_eq_add_neg _ _
    rw [h1, Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_neg, mul_assoc]
    congr 1
    have hpow_prod : (∏ l ∈ S, E l ^ (N l + 1)) =
        ∏ l ∈ S,
          PowerSeries.C (Complex.exp (c * (A l * ((N l : ℂ) + 1)))) *
            PowerSeries.rescale (A l * ((N l : ℂ) + 1)) (PowerSeries.exp ℂ) := by
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      simpa [Nat.cast_add, Nat.cast_one] using hE_pow l (N l + 1)
    rw [hpow_prod, Finset.prod_mul_distrib, ← map_prod, ← Complex.exp_sum, ← Finset.mul_sum,
      ← rescale_sum_exp]
  have hseries :
      (2 : PowerSeries ℂ) ^ r *
          ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
            PowerSeries.C (Complex.exp (c * ∑ l : Fin r, A l * (M l : ℂ))) *
              PowerSeries.rescale ((∑ l : Fin r, A l * (M l : ℂ)) + x) (PowerSeries.exp ℂ) =
        ∑ S : Finset (Fin r), (-1 : PowerSeries ℂ) ^ S.card *
          PowerSeries.C (Complex.exp (c * ∑ l ∈ S, A l * ((N l : ℂ) + 1))) *
            genEulerPolySeries ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) + x) c A := by
    have hmul := congr_arg
      (fun P : PowerSeries ℂ ↦
        P * (genEulerNumberSeries c A * PowerSeries.rescale x (PowerSeries.exp ℂ)))
      hprod_id
    have hfunc : (∏ l : Fin r, (1 - E l)) * genEulerNumberSeries c A =
        (2 : PowerSeries ℂ) ^ r := by
      simpa [E] using mul_genEulerNumberSeries hc
    have hlhs_simp :
        ((∏ l : Fin r, (1 - E l)) * (∏ l : Fin r, ∑ m ∈ Finset.range (N l + 1), E l ^ m)) *
            (genEulerNumberSeries c A * PowerSeries.rescale x (PowerSeries.exp ℂ)) =
          (2 : PowerSeries ℂ) ^ r *
            ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
              PowerSeries.C (Complex.exp (c * ∑ l : Fin r, A l * (M l : ℂ))) *
                PowerSeries.rescale ((∑ l : Fin r, A l * (M l : ℂ)) + x) (PowerSeries.exp ℂ) := by
      calc
        ((∏ l : Fin r, (1 - E l)) * (∏ l : Fin r, ∑ m ∈ Finset.range (N l + 1), E l ^ m)) *
            (genEulerNumberSeries c A * PowerSeries.rescale x (PowerSeries.exp ℂ))
            = ((∏ l : Fin r, (1 - E l)) * genEulerNumberSeries c A) *
                ((∏ l : Fin r, ∑ m ∈ Finset.range (N l + 1), E l ^ m) *
                  PowerSeries.rescale x (PowerSeries.exp ℂ)) := by ring
        _ = (2 : PowerSeries ℂ) ^ r *
              ((∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
                  PowerSeries.C (Complex.exp (c * ∑ l : Fin r, A l * (M l : ℂ))) *
                    PowerSeries.rescale (∑ l : Fin r, A l * (M l : ℂ)) (PowerSeries.exp ℂ)) *
                PowerSeries.rescale x (PowerSeries.exp ℂ)) := by rw [hfunc, hLHS_sum]
        _ = (2 : PowerSeries ℂ) ^ r *
              ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
                PowerSeries.C (Complex.exp (c * ∑ l : Fin r, A l * (M l : ℂ))) *
                  PowerSeries.rescale ((∑ l : Fin r, A l * (M l : ℂ)) + x)
                    (PowerSeries.exp ℂ) := by
              rw [Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun M _ ↦ ?_
              rw [mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add]
    have hrhs_simp :
        (∏ l : Fin r, (1 - E l ^ (N l + 1))) *
            (genEulerNumberSeries c A * PowerSeries.rescale x (PowerSeries.exp ℂ)) =
          ∑ S : Finset (Fin r), (-1 : PowerSeries ℂ) ^ S.card *
            PowerSeries.C (Complex.exp (c * ∑ l ∈ S, A l * ((N l : ℂ) + 1))) *
              genEulerPolySeries ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) + x) c A := by
      rw [hRHS_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [genEulerPolySeries_def, ← PowerSeries.exp_mul_exp_eq_exp_add]
      ring
    rw [hlhs_simp, hrhs_simp] at hmul
    exact hmul
  have hcoeff := congr_arg (fun P : PowerSeries ℂ ↦ (s.factorial : ℂ) * PowerSeries.coeff s P)
    hseries
  have hlhs_coeff :
      (s.factorial : ℂ) * PowerSeries.coeff s
          ((2 : PowerSeries ℂ) ^ r *
            ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
              PowerSeries.C (Complex.exp (c * ∑ l : Fin r, A l * (M l : ℂ))) *
                PowerSeries.rescale ((∑ l : Fin r, A l * (M l : ℂ)) + x)
                  (PowerSeries.exp ℂ)) =
        (2 : ℂ) ^ r *
          ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
            ((∑ l : Fin r, A l * (M l : ℂ)) + x) ^ s *
              Complex.exp (c * ∑ l : Fin r, A l * (M l : ℂ)) := by
    rw [← map_ofNat PowerSeries.C 2, ← map_pow, PowerSeries.coeff_C_mul, mul_left_comm]
    congr 1
    simp only [map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    exact factorial_mul_coeff_C_mul_rescale_exp _ _ s
  have hrhs_coeff :
      (s.factorial : ℂ) * PowerSeries.coeff s
          (∑ S : Finset (Fin r), (-1 : PowerSeries ℂ) ^ S.card *
            PowerSeries.C (Complex.exp (c * ∑ l ∈ S, A l * ((N l : ℂ) + 1))) *
              genEulerPolySeries ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) + x) c A) =
        ∑ S : Finset (Fin r), (-1 : ℂ) ^ S.card *
          Complex.exp (c * (∑ l ∈ S, A l * ((N l : ℂ) + 1))) *
          (genEulerPoly c A s).eval ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) + x) := by
    simp only [map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hc1 : (-1 : PowerSeries ℂ) ^ S.card *
        PowerSeries.C (Complex.exp (c * ∑ l ∈ S, A l * ((N l : ℂ) + 1))) =
        PowerSeries.C ((-1 : ℂ) ^ S.card * Complex.exp (c * ∑ l ∈ S, A l * ((N l : ℂ) + 1))) := by
      rw [map_mul, map_pow, map_neg, map_one]
    rw [hc1, PowerSeries.coeff_C_mul, coeff_genEulerPolySeries]
    have hs_ne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    field_simp [hs_ne]
  rw [hlhs_coeff, hrhs_coeff] at hcoeff
  have hinv : (2 : ℂ)⁻¹ ^ r * (2 : ℂ) ^ r = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  calc
    ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
        ((∑ l, A l * (M l : ℂ)) + x) ^ s * Complex.exp (c * (∑ l, A l * (M l : ℂ)))
        = ((2 : ℂ)⁻¹ ^ r * (2 : ℂ) ^ r) *
            ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
              ((∑ l, A l * (M l : ℂ)) + x) ^ s * Complex.exp (c * (∑ l, A l * (M l : ℂ))) := by
          rw [hinv, one_mul]
    _ = (2 : ℂ)⁻¹ ^ r *
          ((2 : ℂ) ^ r *
            ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
              ((∑ l, A l * (M l : ℂ)) + x) ^ s * Complex.exp (c * (∑ l, A l * (M l : ℂ)))) := by
          ring
    _ = (2 : ℂ)⁻¹ ^ r *
          ∑ S : Finset (Fin r), (-1 : ℂ) ^ S.card *
            Complex.exp (c * (∑ l ∈ S, A l * ((N l : ℂ) + 1))) *
            (genEulerPoly c A s).eval ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) + x) := by
          rw [hcoeff]

private lemma exp_natCast_mul_pi_I (n : ℕ) :
    Complex.exp ((Real.pi * Complex.I) * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- Alternating specialization of `theorem1_sum_pow_mul_exp` at $c = \pi i$ for odd positive
integer weights `A : Fin r → ℕ`:
$$\sum_{0 \le M \le N} (A \cdot M + x)^s (-1)^{A \cdot M} =
2^{-r} \sum_{S \subseteq \mathrm{Fin}\,r} (-1)^{|S| + \sum_{l \in S} A_l (N_l + 1)}
E_s\!\left(\sum_{l \in S} A_l (N_l + 1) + x,\, \pi i;\, A\right).$$ -/
theorem theorem1_alternating {r : ℕ} (N : Fin r → ℕ) (A : Fin r → ℕ) (hA : ∀ l : Fin r, Odd (A l))
    (x : ℂ) (s : ℕ) :
    ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
        ((∑ l, (A l : ℂ) * (M l : ℂ)) + x) ^ s * (-1 : ℂ) ^ (∑ l, A l * M l) =
      (2 : ℂ)⁻¹ ^ r *
        ∑ S : Finset (Fin r), (-1 : ℂ) ^ (S.card + ∑ l ∈ S, A l * (N l + 1)) *
          (genEulerPoly (Real.pi * Complex.I) (fun l ↦ (A l : ℂ)) s).eval
            ((∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) + x) := by
  have hc : ∀ l : Fin r, Complex.exp ((A l : ℂ) * (Real.pi * Complex.I)) ≠ 1 := fun l ↦ by
    rw [mul_comm, exp_natCast_mul_pi_I, (hA l).neg_one_pow]
    norm_num
  have h := theorem1_sum_pow_mul_exp N (fun l ↦ (A l : ℂ)) x (Real.pi * Complex.I) s hc
  have hL :
      ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
          ((∑ l, (A l : ℂ) * (M l : ℂ)) + x) ^ s * (-1 : ℂ) ^ (∑ l, A l * M l) =
        ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
          ((∑ l, (A l : ℂ) * (M l : ℂ)) + x) ^ s *
            Complex.exp ((Real.pi * Complex.I) * ∑ l, (A l : ℂ) * (M l : ℂ)) := by
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    congr 1
    have hsum_nat : (∑ l : Fin r, (A l : ℂ) * (M l : ℂ)) = ((∑ l : Fin r, A l * M l : ℕ) : ℂ) := by
      push_cast; rfl
    rw [hsum_nat, exp_natCast_mul_pi_I]
  have hR :
      ∑ S : Finset (Fin r), (-1 : ℂ) ^ S.card *
          Complex.exp ((Real.pi * Complex.I) * ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) *
          (genEulerPoly (Real.pi * Complex.I) (fun l ↦ (A l : ℂ)) s).eval
            ((∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) + x) =
        ∑ S : Finset (Fin r), (-1 : ℂ) ^ (S.card + ∑ l ∈ S, A l * (N l + 1)) *
          (genEulerPoly (Real.pi * Complex.I) (fun l ↦ (A l : ℂ)) s).eval
            ((∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) + x) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    have hsum_nat :
        (∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) = ((∑ l ∈ S, A l * (N l + 1) : ℕ) : ℂ) := by
      push_cast; rfl
    rw [hsum_nat, exp_natCast_mul_pi_I, ← pow_add]
  rw [hL, h, hR]

/-- Zero-bound corollary obtained by setting $N = 0$: when $e^{A_l c} \ne 1$ for every $l$,
$$\sum_{S \subseteq \mathrm{Fin}\,r} (-1)^{|S|} e^{c \sum_{l \in S} A_l}
E_m\!\left(\sum_{l \in S} A_l + x,\, c;\, A\right) = 2^r x^m.$$ -/
theorem corollary1_N_zero {r : ℕ} (A : Fin r → ℂ) (x c : ℂ) (m : ℕ)
    (hc : ∀ l : Fin r, Complex.exp (A l * c) ≠ 1) :
    ∑ S : Finset (Fin r), (-1 : ℂ) ^ S.card * Complex.exp (c * (∑ l ∈ S, A l)) *
        (genEulerPoly c A m).eval ((∑ l ∈ S, A l) + x) =
      (2 : ℂ) ^ r * x ^ m := by
  have h := theorem1_sum_pow_mul_exp (fun _ : Fin r ↦ 0) A x c m hc
  have hpi :
      Fintype.piFinset (fun _ : Fin r ↦ Finset.range (0 + 1)) = {(fun _ : Fin r ↦ 0)} := by
    simp [Finset.range_one]
  rw [hpi, Finset.sum_singleton] at h
  simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_add, Complex.exp_zero,
    mul_one] at h
  have hmul := congr_arg (fun z : ℂ ↦ (2 : ℂ) ^ r * z) h
  have hinv : (2 : ℂ) ^ r * (2 : ℂ)⁻¹ ^ r = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  rw [← mul_assoc, hinv, one_mul] at hmul
  exact hmul.symm

private lemma coeff_eulerPoly_zero_low (k : ℕ) (hk : k ≤ 2) :
    PowerSeries.coeff k (PowerSeries.eulerPoly (0 : ℂ)) =
      if k = 0 then (1 : ℂ) else if k = 1 then (-1 / 2 : ℂ) else 0 := by
  rcases Nat.le_succ_iff.mp hk with hk1 | rfl
  · rcases Nat.le_succ_iff.mp hk1 with hk0 | rfl
    · obtain rfl := Nat.le_zero.mp hk0
      rw [PowerSeries.coeff_eulerPoly, Polynomial.euler_zero]
      simp
    · rw [PowerSeries.coeff_eulerPoly, Polynomial.euler_one]
      simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, zero_sub, ↓reduceIte]
      norm_num
  · rw [PowerSeries.coeff_eulerPoly, Polynomial.euler_two]
    simp

/-- Explicit quadratic generalized Euler polynomial for $r = 2$, $c = \pi i$, and $A = ![3, 1]$:
$E_2(x, \pi i; (3, 1)) = \frac{3}{2} - 4x + x^2$. -/
theorem example_genEulerPoly_two (x : ℂ) :
    (genEulerPoly (Real.pi * Complex.I) ![3, 1] 2).eval x = 3 / 2 - 4 * x + x ^ 2 := by
  have hser : genEulerNumberSeries (Real.pi * Complex.I) ![3, 1] =
      PowerSeries.rescale 3 (PowerSeries.eulerPoly (0 : ℂ)) *
        PowerSeries.rescale 1 (PowerSeries.eulerPoly (0 : ℂ)) := by
    rw [genEulerNumberSeries_def, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hexp3 : -Complex.exp (3 * (Real.pi * Complex.I)) = (1 : ℂ) := by
      have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
      rw [h3, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      norm_num
    have hexp1 : -Complex.exp (1 * (Real.pi * Complex.I)) = (1 : ℂ) := by
      rw [one_mul, Complex.exp_pi_mul_I, neg_neg]
    rw [hexp3, hexp1, PowerSeries.apostolEulerNumberSeries_one]
  have hE0 : genEulerNumber (Real.pi * Complex.I) ![3, 1] 0 = 1 := by
    rw [genEulerNumber_zero, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hexp3 : Complex.exp (3 * (Real.pi * Complex.I)) = (-1 : ℂ) := by
      have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
      rw [h3, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      norm_num
    have hexp1 : Complex.exp (1 * (Real.pi * Complex.I)) = (-1 : ℂ) := by
      rw [one_mul, Complex.exp_pi_mul_I]
    rw [hexp3, hexp1]
    norm_num
  have hE1 : genEulerNumber (Real.pi * Complex.I) ![3, 1] 1 = -2 := by
    rw [genEulerNumber_def, hser, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [PowerSeries.coeff_rescale, coeff_eulerPoly_zero_low 0 (by omega),
      coeff_eulerPoly_zero_low 1 (by omega)]
    norm_num
  have hE2 : genEulerNumber (Real.pi * Complex.I) ![3, 1] 2 = 3 / 2 := by
    rw [genEulerNumber_def, hser, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [PowerSeries.coeff_rescale, coeff_eulerPoly_zero_low 0 (by omega),
      coeff_eulerPoly_zero_low 1 (by omega), coeff_eulerPoly_zero_low 2 (by omega)]
    norm_num
  rw [eval_genEulerPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hE0, hE1, hE2]
  norm_num
  ring

/-- Worked numerical example evaluating the two-variable alternating power sum over
$[0, 100] \times [0, 150]$ with weights $(3, 1)$ and exponent $s = 2$:
$\sum_{m_0=0}^{100} \sum_{m_1=0}^{150} (3 m_0 + m_1)^2 (-1)^{3 m_0 + m_1} = 79275$. -/
theorem example_alternating_sum :
    ∑ M ∈ Fintype.piFinset (fun l : Fin 2 ↦ Finset.range ((![100, 150] l) + 1)),
        ((3 * (M 0 : ℂ) + (M 1 : ℂ)) ^ 2 * (-1 : ℂ) ^ (3 * M 0 + M 1)) = 79275 := by
  let N : Fin 2 → ℕ := ![100, 150]
  let A : Fin 2 → ℕ := ![3, 1]
  have hA : ∀ l : Fin 2, Odd (A l) := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hL :
      ∑ M ∈ Fintype.piFinset (fun l : Fin 2 ↦ Finset.range (N l + 1)),
          ((3 * (M 0 : ℂ) + (M 1 : ℂ)) ^ 2 * (-1 : ℂ) ^ (3 * M 0 + M 1)) =
        ∑ M ∈ Fintype.piFinset (fun l : Fin 2 ↦ Finset.range (N l + 1)),
          ((∑ l : Fin 2, (A l : ℂ) * (M l : ℂ)) + 0) ^ 2 *
            (-1 : ℂ) ^ (∑ l : Fin 2, A l * M l) := by
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.cast_ofNat, Nat.cast_one, one_mul, add_zero]
  rw [hL, theorem1_alternating N A hA 0 2]
  have hAc : (fun l : Fin 2 ↦ (A l : ℂ)) = ![3, 1] := by
    ext l; fin_cases l <;> simp [A]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [hAc]
  change (2 : ℂ)⁻¹ ^ 2 *
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin 2))),
        (-1 : ℂ) ^ (S.card + ∑ l ∈ S, A l * (N l + 1)) *
          (genEulerPoly (Real.pi * Complex.I) ![3, 1] 2).eval
            ((∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) + 0) = 79275
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [add_zero, example_genEulerPoly_two, Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.card_empty, Finset.card_singleton,
    Finset.card_insert_of_notMem (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))]
  dsimp [A, N]
  norm_num

/-- Erratum counterexample for the spurious `- x` in the exponential factor of the source's first
multivariable sum theorem: at $r = 1$, $N = ![0]$, $A = ![1]$, $x = 1$, $s = 1$, $c = \pi i$,
all standing hypotheses hold, the true LHS equals `1`, and the literal paper RHS equals `-1 ≠ 1`.
-/
theorem erratum_theorem1_spurious_sub_x :
    let N : Fin 1 → ℕ := ![0]
    let A : Fin 1 → ℂ := ![1]
    let x : ℂ := 1
    let s : ℕ := 1
    let c : ℂ := Real.pi * Complex.I
    c.re = 0 ∧
      (∀ k : ℤ, c ≠ (k : ℂ) * (2 * Real.pi * Complex.I)) ∧
      (∀ l : Fin 1, Complex.exp (A l * c) ≠ 1) ∧
      (∑ M ∈ Fintype.piFinset (fun l : Fin 1 ↦ Finset.range (N l + 1)),
          ((∑ l, A l * (M l : ℂ)) + x) ^ s * Complex.exp (c * (∑ l, A l * (M l : ℂ))) = 1) ∧
      ((2 : ℂ)⁻¹ ^ 1 *
          ∑ S : Finset (Fin 1), (-1 : ℂ) ^ S.card *
            Complex.exp (c * ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) - x)) *
            (genEulerPoly c A s).eval ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) + x) = -1) ∧
      (∑ M ∈ Fintype.piFinset (fun l : Fin 1 ↦ Finset.range (N l + 1)),
          ((∑ l, A l * (M l : ℂ)) + x) ^ s * Complex.exp (c * (∑ l, A l * (M l : ℂ))) ≠
        (2 : ℂ)⁻¹ ^ 1 *
          ∑ S : Finset (Fin 1), (-1 : ℂ) ^ S.card *
            Complex.exp (c * ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) - x)) *
            (genEulerPoly c A s).eval ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) + x)) := by
  intro N A x s c
  have hnot : ∀ k : ℤ, c ≠ (k : ℂ) * (2 * Real.pi * Complex.I) := by
    intro k hk
    have hk' : (Real.pi : ℂ) * Complex.I = ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      calc
        (Real.pi : ℂ) * Complex.I = c := rfl
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have him := congr_arg Complex.im hk'
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero] at him
    have h1 : (1 : ℝ) = 2 * (k : ℝ) := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have hZ : (1 : ℤ) = 2 * k := by exact_mod_cast h1
    omega
  have hexp : ∀ l : Fin 1, Complex.exp (A l * c) ≠ 1 := by
    intro l
    fin_cases l
    dsimp [A, c]
    simp
    norm_num
  have hLHS :
      ∑ M ∈ Fintype.piFinset (fun l : Fin 1 ↦ Finset.range (N l + 1)),
          ((∑ l, A l * (M l : ℂ)) + x) ^ s * Complex.exp (c * (∑ l, A l * (M l : ℂ))) = 1 := by
    have hpi :
        Fintype.piFinset (fun l : Fin 1 ↦ Finset.range (N l + 1)) = {(fun _ : Fin 1 ↦ 0)} := by
      ext M
      simp only [Fintype.mem_piFinset, Fin.forall_fin_one, N, Matrix.cons_val_zero, zero_add,
        Finset.range_one, Finset.mem_singleton, funext_iff]
    rw [hpi, Finset.sum_singleton]
    simp [A, x, s]
  have hRHS :
      (2 : ℂ)⁻¹ ^ 1 *
          ∑ S : Finset (Fin 1), (-1 : ℂ) ^ S.card *
            Complex.exp (c * ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) - x)) *
            (genEulerPoly c A s).eval ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) + x) = -1 := by
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    change (2 : ℂ)⁻¹ ^ 1 *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin 1))),
          (-1 : ℂ) ^ S.card *
            Complex.exp (c * ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) - x)) *
            (genEulerPoly c A s).eval ((∑ l ∈ S, A l * ((N l : ℂ) + 1)) + x) = -1
    rw [huniv, Finset.sum_pair (by decide)]
    dsimp [A, N, x, s, c]
    simp [genEulerPoly_one_pi_I, Polynomial.euler_one]
    norm_num
  refine ⟨by simp [c], hnot, hexp, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  norm_num

/-- Erratum counterexample for the insufficient pole-avoidance hypothesis on `c` alone: `c = π i`
is purely imaginary and not an integral multiple of `2π i`, and `A = ![2]` has positive integer
entries, yet `1 - Complex.exp (A 0 * (0 + c)) = 0`. -/
theorem erratum_theorem1_pole_condition :
    let A : Fin 1 → ℕ := ![2]
    let c : ℂ := Real.pi * Complex.I
    (∀ l : Fin 1, 0 < A l) ∧
      c.re = 0 ∧
      (∀ k : ℤ, c ≠ (k : ℂ) * (2 * Real.pi * Complex.I)) ∧
      1 - Complex.exp ((A 0 : ℂ) * ((0 : ℂ) + c)) = 0 := by
  intro A c
  refine ⟨fun l ↦ by fin_cases l; decide, by simp [c], ?_, ?_⟩
  · intro k hk
    have hk' : (Real.pi : ℂ) * Complex.I = ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      calc
        (Real.pi : ℂ) * Complex.I = c := rfl
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have him := congr_arg Complex.im hk'
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero] at him
    have h1 : (1 : ℝ) = 2 * (k : ℝ) := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have hZ : (1 : ℤ) = 2 * k := by exact_mod_cast h1
    omega
  · simp only [A, c, Matrix.cons_val_zero, Nat.cast_ofNat, zero_add]
    have h2 : (2 : ℂ) * (Real.pi * Complex.I) = ((2 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
      norm_num
    rw [h2, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    norm_num

/-- Erratum counterexample for the worked-example polynomial formula in the source: the source
lists `6 - 16 x + 4 x^2` (which is `4 * E_2(x, π i; ![3, 1])`) rather than
`3 / 2 - 4 x + x^2`. -/
theorem erratum_example_genEulerPoly_two :
    (genEulerPoly (Real.pi * Complex.I) ![3, 1] 2).eval 0 ≠
      6 - 16 * (0 : ℂ) + 4 * (0 : ℂ) ^ 2 := by
  rw [example_genEulerPoly_two]
  norm_num

end TheoremOneAndApplications

end Papers.arxiv_2312_00974
