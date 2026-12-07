module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Note on a numerical equality
   regarding the eta invariant on Berger spheres", arXiv:2307.03100 (v2),
   https://arxiv.org/abs/2307.03100. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.IndexTheory.GenusPowerSeries
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli

import Mathlib.Algebra.Polynomial.Taylor

/-!
# Nörlund $D$-Numbers, Diagonal Bernoulli Expansions, and Weingart's Generating Series

This module formalizes under standard Lean axioms the algebraic, combinatorial, and formal
power-series identities underlying J. S. Dowker's `arXiv:2307.03100v2` on the Dirac
Atiyah–Patodi–Singer $\eta$-invariant of odd-dimensional Berger spheres:

1. Nörlund's $D$-numbers $D_{\nu}^{(n)} = 2^{\nu} B_{\nu}^{(n)}(n / 2)$, their parity vanishing and
   diagonal scaling relations, and the exponential generating series identity
   $\sum_{\nu = 0}^{\infty} \frac{D_{\nu}^{(n)}}{\nu!} X^{\nu} = \hat{A}(2 X)^n$ connecting
   $D_n^{(n)}$ to the Hirzebruch $\hat{A}$ genus power series.
2. The rising factorial polynomial $\Phi_n(X) = \prod_{i=0}^{n-2} (X + i)$ and an unconditional
   algebraic proof of Nörlund's diagonal Bernoulli-polynomial expansion, together with the shifted
   Habel–Peter specialization in terms of $B_{l+1}(x - 1)$.
3. Formal Lagrange–Bürmann coefficient inversion along $\sinh X$, the formal power series
   $\mathrm{arsinh}(X)$, $\mathrm{arsinh}(X) / X$, and Weingart's logarithmic-derivative generating
   series $1 + X \frac{\mathrm{d}}{\mathrm{d}X} \log\bigl(\mathrm{arsinh}(X) / X\bigr)$, proving
   Liu's generating-function theorem for $D_n^{(n)} / n!$, the companion signature $L$-series
   coefficient in dimension $3$, and exact rational evaluations at all seven benchmark dimensions
   $n \in \{2, 4, 6, 8, 10, 12, 14\}$.

## Main declarations

- `Papers.«arxiv-2307.03100».norlundD`, `Papers.«arxiv-2307.03100».norlundDSeries`,
  `Papers.«arxiv-2307.03100».norlundDSeries_eq_rescale_higherOrderBernoulliPoly`,
  `Papers.«arxiv-2307.03100».norlundDSeries_eq_rescale_two_aHatSeries_pow`,
  `Papers.«arxiv-2307.03100».coeff_diag_rescale_two_aHatSeries_pow`: Nörlund $D$-numbers, their
  exponential generating series, and the Hirzebruch $\hat{A}(2X)^n$ power-series identity.
- `Papers.«arxiv-2307.03100».risingFactPoly`,
  `Papers.«arxiv-2307.03100».higherOrderBernoulli_diag_eq_norlund_sum`,
  `Papers.«arxiv-2307.03100».aeval_higherOrderBernoulli_diag_eq_norlund_sum_sub_one`,
  `Papers.«arxiv-2307.03100».norlundD_diag_eq_habel_sum`: rising factorial polynomial and Nörlund's
  diagonal expansion in unshifted, shifted, and Habel–Peter forms.
- `Papers.«arxiv-2307.03100».coeff_rescale_two_aHatSeries_pow_succ_mul_coshSeries`,
  `Papers.«arxiv-2307.03100».coeff_eq_coeff_subst_sinhSeries_mul`,
  `Papers.«arxiv-2307.03100».arsinhOverXSeries`, `Papers.«arxiv-2307.03100».arsinhSeries`,
  `Papers.«arxiv-2307.03100».weingartUnitSeries`,
  `Papers.«arxiv-2307.03100».coeff_weingartUnitSeries`: formal Lagrange–Bürmann inversion for
  $\sinh X$ and Liu's generating-function formula for $D_n^{(n)} / n!$.
- `Papers.«arxiv-2307.03100».artanhOverXSeries`,
  `Papers.«arxiv-2307.03100».weingartSignatureUnitSeries`,
  `Papers.«arxiv-2307.03100».coeff_two_weingartSignatureUnitSeries`,
  `Papers.«arxiv-2307.03100».coeff_two_hirzebruchLSeries_sq`: signature generating-series
  coefficients in degree $2$.
- `Papers.«arxiv-2307.03100».norlundD_two_two` ..
  `Papers.«arxiv-2307.03100».norlundD_fourteen_fourteen`,
  `Papers.«arxiv-2307.03100».aeval_higherOrderBernoulli_half_two` ..
  `Papers.«arxiv-2307.03100».aeval_higherOrderBernoulli_half_fourteen`: exact rational evaluations
  at $n = 2, 4, 6, 8, 10, 12, 14$.

## Source correspondence

- `main.tex` (`arXiv:2307.03100v2`):
  - Section 2, eq. `(Wein)` (lines 2386–2389): `arsinhOverXSeries`, `arsinhSeries`,
    `weingartUnitSeries`, `coeff_weingartUnitSeries`.
  - Section 2, eq. `(hab)` and product $\Phi$ (lines 2402–2409): `risingFactPoly`,
    `aeval_higherOrderBernoulli_diag_eq_norlund_sum_sub_one`, `norlundD_diag_eq_habel_sum`.
  - Section 2, eq. `(values)` (lines 2412–2415): `etaCoeff_norlundD_two` ..
    `etaCoeff_norlundD_fourteen`, `norlundD_two_two` .. `norlundD_fourteen_fourteen`,
    `aeval_higherOrderBernoulli_half_two` .. `aeval_higherOrderBernoulli_half_fourteen`.
  - Section 3, eq. `(ceen)` and Nörlund/Liu equivalences (lines 2432–2444): `norlundD`,
    `higherOrderBernoulli_half_eq_norlundD`, `two_div_factorial_mul_higherOrderBernoulli_half`,
    `higherOrderBernoulli_diag_eq_norlund_sum`, `coeff_weingartUnitSeries`.
  - Section 4, signature remark and Hirzebruch $\hat{A}$ connection (lines 2452–2454):
    `artanhOverXSeries`, `weingartSignatureUnitSeries`, `coeff_two_weingartSignatureUnitSeries`,
    `coeff_two_hirzebruchLSeries_sq`, `norlundDSeries_eq_rescale_two_aHatSeries_pow`,
    `coeff_diag_rescale_two_aHatSeries_pow`.
-/

public section

open Finset
open scoped Polynomial PowerSeries

namespace Papers.arxiv_2307_03100

/-! ### 1. Nörlund $D$-numbers, exponential generating series, and $\hat{A}(2X)^n$ -/

section NorlundDSeries

/-- The Nörlund $D$-number $D_{\nu}^{(n)} = 2^{\nu} B_{\nu}^{(n)}(n / 2) \in \mathbb{Q}$. -/
noncomputable def norlundD (n ν : ℕ) : ℚ :=
  (2 : ℚ) ^ ν * Polynomial.aeval ((n : ℚ) / 2) (Polynomial.higherOrderBernoulli n ν)

/-- Definitional formula for `norlundD`. -/
theorem norlundD_def (n ν : ℕ) : norlundD n ν =
    (2 : ℚ) ^ ν * Polynomial.aeval ((n : ℚ) / 2) (Polynomial.higherOrderBernoulli n ν) := by rfl

/-- At index $\nu = 0$, $D_0^{(n)} = 1$ for every order $n \in \mathbb{N}$. -/
@[simp, grind =] theorem norlundD_zero_right (n : ℕ) : norlundD n 0 = 1 := by
  rw [norlundD_def, pow_zero, one_mul, Polynomial.higherOrderBernoulli_zero_right, map_one]

/-- At order $n = 0$, $D_{\nu}^{(0)} = \delta_{\nu, 0}$. -/
@[simp, grind =] theorem norlundD_zero_left (ν : ℕ) : norlundD 0 ν = if ν = 0 then 1 else 0 := by
  rw [norlundD_def, Nat.cast_zero, zero_div, Polynomial.higherOrderBernoulli_zero_left, map_pow,
    Polynomial.aeval_X]
  rcases eq_or_ne ν 0 with rfl | hν <;> simp [*, zero_pow]

/-- Every odd-indexed Nörlund $D$-number vanishes: $D_{\nu}^{(n)} = 0$ whenever $\nu$ is odd. -/
theorem norlundD_eq_zero_of_odd {n ν : ℕ} (hν : Odd ν) : norlundD n ν = 0 := by
  have href := Polynomial.aeval_higherOrderBernoulli_sub (R := ℚ) n ν ((n : ℚ) / 2)
  rw [show (n : ℚ) - (n : ℚ) / 2 = (n : ℚ) / 2 by ring, hν.neg_one_pow, neg_one_mul] at href
  rw [norlundD_def, show Polynomial.aeval ((n : ℚ) / 2) _ = 0 by linarith, mul_zero]

/-- At index $\nu = 1$, $D_1^{(n)} = 0$ for every order $n \in \mathbb{N}$. -/
@[simp, grind =] theorem norlundD_one_right (n : ℕ) : norlundD n 1 = 0 :=
  norlundD_eq_zero_of_odd odd_one

/-- Diagonal midpoint evaluation $B_n^{(n)}(n / 2) = 2^{-n} D_n^{(n)}$. -/
theorem higherOrderBernoulli_half_eq_norlundD (n : ℕ) :
    Polynomial.aeval ((n : ℚ) / 2) (Polynomial.higherOrderBernoulli n n) =
      (2 : ℚ)⁻¹ ^ n * norlundD n n := by
  rw [norlundD_def, ← mul_assoc, ← mul_pow]; norm_num

/-- Scaled diagonal midpoint identity
$\frac{2}{n!} B_n^{(n)}(n / 2) = \frac{1}{2^{n - 1} n!} D_n^{(n)}$ for $n \ge 1$. -/
theorem two_div_factorial_mul_higherOrderBernoulli_half {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℚ) / (n.factorial : ℚ) *
        Polynomial.aeval ((n : ℚ) / 2) (Polynomial.higherOrderBernoulli n n) =
      1 / ((2 : ℚ) ^ (n - 1) * (n.factorial : ℚ)) * norlundD n n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [higherOrderBernoulli_half_eq_norlundD, add_tsub_cancel_left, pow_add, pow_one]
  have hpow : (2 : ℚ)⁻¹ ^ m * (2 : ℚ) ^ m = 1 := by rw [← mul_pow]; norm_num
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (1 + m))]
  linear_combination norlundD (1 + m) (1 + m) * hpow

/-- Formal exponential generating series
$\sum_{\nu = 0}^{\infty} \frac{D_{\nu}^{(n)}}{\nu!} X^{\nu} \in R\llbracket X \rrbracket$ of the
Nörlund $D$-numbers of order $n \in \mathbb{N}$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def norlundDSeries (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun ν ↦ algebraMap ℚ R (norlundD n ν / (ν.factorial : ℚ))

/-- Definitional formula for `norlundDSeries`. -/
theorem norlundDSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) : norlundDSeries R n =
    PowerSeries.mk fun ν ↦ algebraMap ℚ R (norlundD n ν / (ν.factorial : ℚ)) := by rfl

/-- Coefficient of $X^{\nu}$ in `norlundDSeries R n`. -/
@[simp, grind =] theorem coeff_norlundDSeries {R : Type*} [CommRing R] [Algebra ℚ R] (n ν : ℕ) :
    PowerSeries.coeff ν (norlundDSeries R n) = algebraMap ℚ R (norlundD n ν / (ν.factorial : ℚ)) :=
  PowerSeries.coeff_mk _ _

/-- Constant coefficient of `norlundDSeries R n`. -/
@[simp, grind =] theorem constantCoeff_norlundDSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) : PowerSeries.constantCoeff (norlundDSeries R n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_norlundDSeries, norlundD_zero_right,
    Nat.factorial_zero, Nat.cast_one, div_one, map_one]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `norlundDSeries`. -/
@[simp, grind =] theorem map_norlundDSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (norlundDSeries R n) = norlundDSeries S n := by
  ext ν; simp [RingHom.map_rat_algebraMap]

/-- Rescaled generating-series representation
`norlundDSeries R n = rescale 2 (higherOrderBernoulliPoly n (n / 2))`. -/
theorem norlundDSeries_eq_rescale_higherOrderBernoulliPoly (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    norlundDSeries R n =
      PowerSeries.rescale 2
        (PowerSeries.higherOrderBernoulliPoly n (algebraMap ℚ R ((n : ℚ) / 2))) := by
  ext ν
  rw [coeff_norlundDSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_higherOrderBernoulliPoly,
    Polynomial.aeval_algebraMap_apply, Algebra.smul_def, ← map_ofNat (algebraMap ℚ R) 2,
    ← map_pow, ← map_mul, ← map_mul]
  congr 1; rw [norlundD_def]; ring

private lemma norlundDSeries_eq_pow_one (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    norlundDSeries R n =
      (PowerSeries.rescale 2 (bernoulliPowerSeries R) * PowerSeries.exp R) ^ n := by
  rw [norlundDSeries_eq_rescale_higherOrderBernoulliPoly,
    PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp, map_mul, map_pow,
    PowerSeries.rescale_rescale]
  have hn : algebraMap ℚ R ((n : ℚ) / 2) * (2 : R) = (n : R) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, div_mul_cancel₀ _ two_ne_zero, map_natCast]
  rw [hn, ← PowerSeries.exp_pow_eq_rescale_exp, ← mul_pow]

/-- Order-$1$ specialization `norlundDSeries R 1 = rescale 2 (TauCeti.aHatSeries R)`. -/
theorem norlundDSeries_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    norlundDSeries R 1 = PowerSeries.rescale 2 (TauCeti.aHatSeries R) := by
  rw [norlundDSeries_eq_pow_one R 1, pow_one]
  have hsinh : (PowerSeries.rescale 2 (bernoulliPowerSeries R) * PowerSeries.exp R) *
      TauCeti.sinhSeries R = PowerSeries.X := by
    have hB : PowerSeries.rescale 2 (bernoulliPowerSeries R) *
        (PowerSeries.rescale 2 (PowerSeries.exp R) - 1) = 2 * PowerSeries.X := by
      simpa [PowerSeries.rescale_X, map_ofNat] using
        congrArg (PowerSeries.rescale (2 : R)) (bernoulliPowerSeries_mul_exp_sub_one R)
    have hee : PowerSeries.exp R * PowerSeries.exp R =
        PowerSeries.rescale 2 (PowerSeries.exp R) := by
      simpa using PowerSeries.rescale_exp_mul_self (R := R) 1
    have heneg : PowerSeries.exp R * PowerSeries.rescale (-1) (PowerSeries.exp R) = 1 := by
      simpa using PowerSeries.rescale_exp_mul_rescale_neg_exp (R := R) 1
    have h2 : PowerSeries.C (algebraMap ℚ R 2⁻¹) * (2 : R⟦X⟧) = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num
    rw [TauCeti.sinhSeries_def]
    linear_combination
      PowerSeries.C (algebraMap ℚ R 2⁻¹) * hB +
        PowerSeries.C (algebraMap ℚ R 2⁻¹) * PowerSeries.rescale 2 (bernoulliPowerSeries R) *
          (hee - heneg) + PowerSeries.X * h2
  rw [← PowerSeries.X_mul_inj]
  linear_combination
    PowerSeries.rescale 2 (TauCeti.aHatSeries R) * hsinh -
      (PowerSeries.rescale 2 (bernoulliPowerSeries R) * PowerSeries.exp R) *
        TauCeti.rescale_two_aHatSeries_mul_sinhSeries R

/-- Hirzebruch $\hat{A}$ power-series identity for Nörlund $D$-numbers:
$\sum_{\nu = 0}^{\infty} \frac{D_{\nu}^{(n)}}{\nu!} X^{\nu} = \hat{A}(2 X)^n$. -/
theorem norlundDSeries_eq_rescale_two_aHatSeries_pow (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) : norlundDSeries R n = PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ n := by
  rw [← norlundDSeries_one R, norlundDSeries_eq_pow_one R 1, pow_one,
    norlundDSeries_eq_pow_one R n]

/-- Diagonal coefficient $[X^n]\bigl(\hat{A}(2 X)^n\bigr) = \frac{D_n^{(n)}}{n!}$. -/
theorem coeff_diag_rescale_two_aHatSeries_pow (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale 2 (TauCeti.aHatSeries ℚ) ^ n) =
      norlundD n n / (n.factorial : ℚ) := by
  rw [← norlundDSeries_eq_rescale_two_aHatSeries_pow ℚ n, coeff_norlundDSeries,
    Algebra.algebraMap_self, RingHom.id_apply]

end NorlundDSeries

/-! ### 2. Rising factorial polynomial $\Phi_n(X)$ and Nörlund's diagonal expansion -/

section NorlundDiagonalExpansion

/-- The rising factorial polynomial $\Phi_n(X) = \prod_{i = 0}^{n - 2} (X + i) \in \mathbb{Q}[X]$.
-/
noncomputable def risingFactPoly (n : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range (n - 1), (Polynomial.X + Polynomial.C (i : ℚ))

/-- Definitional product formula for `risingFactPoly`. -/
theorem risingFactPoly_def (n : ℕ) :
    risingFactPoly n = ∏ i ∈ Finset.range (n - 1), (Polynomial.X + Polynomial.C (i : ℚ)) := by rfl

/-- Base identity $\Phi_0(X) = 1$. -/
@[simp, grind =] theorem risingFactPoly_zero : risingFactPoly 0 = 1 := by simp [risingFactPoly_def]

/-- Base identity $\Phi_1(X) = 1$. -/
@[simp, grind =] theorem risingFactPoly_one : risingFactPoly 1 = 1 := by simp [risingFactPoly_def]

/-- Step recurrence $\Phi_{n + 2}(X) = \Phi_{n + 1}(X) (X + n)$ in $\mathbb{Q}[X]$. -/
theorem risingFactPoly_succ_succ (n : ℕ) :
    risingFactPoly (n + 2) = risingFactPoly (n + 1) * (Polynomial.X + Polynomial.C (n : ℚ)) := by
  rw [risingFactPoly_def, risingFactPoly_def, show n + 2 - 1 = n + 1 by omega,
    show n + 1 - 1 = n by omega, Finset.prod_range_succ]

/-- Rational evaluation of `risingFactPoly n` at $x \in \mathbb{Q}$. -/
theorem eval_risingFactPoly (n : ℕ) (x : ℚ) :
    (risingFactPoly n).eval x = ∏ i ∈ Finset.range (n - 1), (x + (i : ℚ)) := by
  rw [risingFactPoly_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- Evaluation of `risingFactPoly n` at $x \in R$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem aeval_risingFactPoly {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    Polynomial.aeval x (risingFactPoly n) = ∏ i ∈ Finset.range (n - 1), (x + (i : R)) := by
  rw [risingFactPoly_def, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- `risingFactPoly n` is monic for every $n \in \mathbb{N}$. -/
theorem monic_risingFactPoly (n : ℕ) : (risingFactPoly n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C (i : ℚ)

/-- Degree formula $\deg \Phi_n = n - 1$ for $n \ge 1$. -/
theorem natDegree_risingFactPoly {n : ℕ} (hn : 1 ≤ n) :
    (risingFactPoly n).natDegree = n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 1 + m + 1 = m + 2 by omega, risingFactPoly_succ_succ,
      (monic_risingFactPoly (m + 1)).natDegree_mul (Polynomial.monic_X_add_C (m : ℚ)),
      show 1 + m = m + 1 by omega] at *
    rw [ih, Polynomial.natDegree_X_add_C]; omega

/-- For $n \ge 2$, $\Phi_n(0) = 0$ because $i = 0$ contributes the factor $X$. -/
theorem eval_zero_risingFactPoly {n : ℕ} (hn : 2 ≤ n) : (risingFactPoly n).eval 0 = 0 := by
  rw [eval_risingFactPoly]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < n - 1)) (by simp)

private lemma eval_descPochhammer_sub_one_eq_risingFactPoly (m : ℕ) (q : ℚ) :
    (descPochhammer ℚ m).eval (q - 1) =
      (-1 : ℚ) ^ m * (risingFactPoly (m + 1)).eval (1 - q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, risingFactPoly_succ_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Polynomial.eval_C, ih, pow_succ]
    ring

/-- Subdiagonal Nörlund polynomial identity
$B_m^{(m + 1)}(X) = (-1)^m \Phi_{m + 1}(1 - X)$ in $\mathbb{Q}[X]$. -/
theorem higherOrderBernoulli_succ_self_eq_risingFactPoly (m : ℕ) :
    Polynomial.higherOrderBernoulli (m + 1) m =
      (-1 : ℚ) ^ m • (risingFactPoly (m + 1)).comp (1 - Polynomial.X) := by
  apply Polynomial.funext; intro q
  have hnc :=
    PowerSeries.factorial_smul_coeff_logOverX_pow_mul_binomialSeries (R := ℚ) 0 m (q - 1)
  rw [pow_zero, one_mul, add_zero, sub_add_cancel, smul_eq_mul,
    PowerSeries.factorial_mul_coeff_binomialSeries,
    eval_descPochhammer_sub_one_eq_risingFactPoly] at hnc
  simpa [Polynomial.aeval_def, Polynomial.eval_smul, Polynomial.eval_comp] using hnc.symm

private noncomputable def norlundDiagLHS (n : ℕ) : ℚ[X] :=
  (n.factorial : ℚ)⁻¹ • Polynomial.higherOrderBernoulli n n

private noncomputable def norlundDiagRHS (n : ℕ) : ℚ[X] :=
  ((-1 : ℚ) ^ (n - 1) / ((n - 1).factorial : ℚ)) •
    ∑ l ∈ Finset.range n,
      (((l + 1).factorial : ℚ)⁻¹) •
        (Polynomial.bernoulli (l + 1) *
          (Polynomial.derivative^[l] (risingFactPoly n)).comp (1 - Polynomial.X))

private lemma derivative_comp_one_sub_X (p : ℚ[X]) :
    Polynomial.derivative (p.comp (1 - Polynomial.X)) =
      -(Polynomial.derivative p).comp (1 - Polynomial.X) := by
  simp [Polynomial.derivative_comp]

private lemma iterate_derivative_risingFactPoly_self {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative^[n] (risingFactPoly n) = 0 := by
  rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply,
    Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _
      (by rw [natDegree_risingFactPoly hn]; omega),
    smul_zero]

private lemma derivative_norlundDiagLHS {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (norlundDiagLHS n) =
      ((-1 : ℚ) ^ (n - 1) / ((n - 1).factorial : ℚ)) •
        (risingFactPoly n).comp (1 - Polynomial.X) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [norlundDiagLHS, Polynomial.derivative_smul, Polynomial.derivative_higherOrderBernoulli_succ,
    higherOrderBernoulli_succ_self_eq_risingFactPoly, Nat.add_sub_cancel,
    ← Polynomial.smul_eq_C_mul, smul_smul, smul_smul]
  congr 1
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.factorial_succ, Nat.cast_mul]; field_simp

private lemma derivative_norlundDiagRHS {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (norlundDiagRHS n) =
      ((-1 : ℚ) ^ (n - 1) / ((n - 1).factorial : ℚ)) •
        (risingFactPoly n).comp (1 - Polynomial.X) := by
  rw [norlundDiagRHS, Polynomial.derivative_smul, map_sum]
  let G : ℕ → ℚ[X] := fun l ↦
    ((l.factorial : ℚ)⁻¹) •
      (Polynomial.bernoulli l *
        (Polynomial.derivative^[l] (risingFactPoly n)).comp (1 - Polynomial.X))
  have hterm : ∀ l,
      Polynomial.derivative
          ((((l + 1).factorial : ℚ)⁻¹) •
            (Polynomial.bernoulli (l + 1) *
              (Polynomial.derivative^[l] (risingFactPoly n)).comp (1 - Polynomial.X))) =
        G l - G (l + 1) := by
    intro l
    rw [Polynomial.derivative_smul, Polynomial.derivative_mul,
      Polynomial.derivative_bernoulli_add_one, derivative_comp_one_sub_X,
      ← Function.iterate_succ_apply' Polynomial.derivative l, mul_neg, smul_add, smul_neg,
      ← sub_eq_add_neg]
    congr 1
    have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hcast : ((l : ℚ[X]) + 1) * Polynomial.bernoulli l =
        ((l + 1 : ℕ) : ℚ) • Polynomial.bernoulli l := by
      rw [← Nat.cast_succ, Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.C_eq_natCast]
    rw [hcast, smul_mul_assoc, smul_smul, Nat.factorial_succ, Nat.cast_mul]
    congr 1; field_simp
  simp_rw [hterm]
  rw [Finset.sum_range_sub' G n,
    show G 0 = (risingFactPoly n).comp (1 - Polynomial.X) by simp [G],
    show G n = 0 by simp [G, iterate_derivative_risingFactPoly_self hn], sub_zero]

private lemma eq_C_of_derivative_eq_zero {p : ℚ[X]} (hp : Polynomial.derivative p = 0) :
    p = Polynomial.C (p.coeff 0) := by
  ext (_ | j)
  · simp
  · have hj := congrArg (fun q : ℚ[X] ↦ q.coeff j) hp
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hj
    rw [Polynomial.coeff_C_succ, (mul_eq_zero.mp hj).resolve_right (by positivity)]

private lemma taylor_eval_sum_range {p : ℚ[X]} {n : ℕ} (hdeg : p.natDegree ≤ n) (y h : ℚ) :
    ∑ l ∈ Finset.range (n + 1),
        ((l.factorial : ℚ)⁻¹ * (Polynomial.derivative^[l] p).eval y) * h ^ l =
      p.eval (y + h) := by
  have ht := (Polynomial.taylor y p).eval_eq_sum_range'
    (n := n + 1) (by rw [Polynomial.natDegree_taylor]; omega) h
  rw [Polynomial.taylor_eval, add_comm h y] at ht
  rw [ht]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  rw [Polynomial.taylor_coeff]
  have hhd := congrArg (fun q : ℚ[X] ↦ q.eval y)
    (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℚ) l) p)
  rw [LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul] at hhd
  have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [← hhd, inv_mul_cancel_left₀ hl0]

private lemma sum_pow_mul_iterate_derivative_risingFactPoly_neg {n : ℕ} (hn : 2 ≤ n) (p : ℚ[X]) :
    (∑ l ∈ Finset.range n,
      ((l.factorial : ℚ)⁻¹) •
        (p ^ l * (Polynomial.derivative^[l] (risingFactPoly n)).comp (-p))) = 0 := by
  apply Polynomial.funext; intro q
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_zero,
    smul_eq_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hdeg : (risingFactPoly (m + 1)).natDegree ≤ m := by
    rw [natDegree_risingFactPoly (by omega : 1 ≤ m + 1)]; omega
  have ht := taylor_eval_sum_range hdeg (-p.eval q) (p.eval q)
  rw [neg_add_cancel, eval_zero_risingFactPoly hn] at ht
  exact (Finset.sum_congr rfl fun l _ ↦ by ring).trans ht

private lemma risingFactPoly_succ_comp_X_sub_one_sub {n : ℕ} (hn : 1 ≤ n) :
    (risingFactPoly (n + 1)).comp (Polynomial.X - 1) - risingFactPoly (n + 1) =
      -(n : ℚ) • risingFactPoly n := by
  apply Polynomial.funext; intro q
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_smul, smul_eq_mul, eval_risingFactPoly, Nat.add_sub_cancel]
  have hleft : (∏ i ∈ Finset.range (m + 1), (q - 1 + (i : ℚ))) =
      (q - 1) * ∏ j ∈ Finset.range m, (q + (j : ℚ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hleft, Finset.prod_range_succ _ m]; push_cast; ring

private lemma norlundDiagLHS_forward_diff (n : ℕ) :
    (norlundDiagLHS (n + 1)).comp (Polynomial.X + 1) - norlundDiagLHS (n + 1) =
      norlundDiagLHS n := by
  rw [norlundDiagLHS, norlundDiagLHS, Polynomial.smul_comp, ← smul_sub,
    Polynomial.higherOrderBernoulli_succ_comp_X_add_one_sub n (n + 1),
    ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, ← Polynomial.smul_eq_C_mul, smul_smul]
  congr 1
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ, Nat.cast_mul]; field_simp

private lemma norlundDiagRHS_forward_diff {n : ℕ} (hn : 1 ≤ n) :
    (norlundDiagRHS (n + 1)).comp (Polynomial.X + 1) - norlundDiagRHS (n + 1) =
      norlundDiagRHS n := by
  rw [norlundDiagRHS, norlundDiagRHS, Polynomial.smul_comp, ← smul_sub, Polynomial.sum_comp,
    ← Finset.sum_sub_distrib, Nat.add_sub_cancel]
  have hshift_bern : ∀ l, (Polynomial.bernoulli (l + 1)).comp (Polynomial.X + 1) =
      Polynomial.bernoulli (l + 1) + ((l + 1 : ℕ) : ℚ) • Polynomial.X ^ l := fun l ↦ by
    rw [add_comm Polynomial.X 1, Polynomial.bernoulli_comp_one_add_X (l + 1), Nat.add_sub_cancel,
      Nat.cast_smul_eq_nsmul]
  have hcomp_one_sub : (1 - Polynomial.X : ℚ[X]).comp (Polynomial.X + 1) = -Polynomial.X := by
    ext (_ | _) <;> simp [Polynomial.sub_comp, Polynomial.X_comp]
  have hphi_iter : ∀ l,
      (Polynomial.derivative^[l] (risingFactPoly (n + 1))).comp (Polynomial.X - 1) -
        Polynomial.derivative^[l] (risingFactPoly (n + 1)) =
        (-(n : ℚ)) • Polynomial.derivative^[l] (risingFactPoly n) := fun l ↦ by
    induction l with
    | zero => exact risingFactPoly_succ_comp_X_sub_one_sub hn
    | succ l ih =>
      have hd := congrArg Polynomial.derivative ih
      have hc : Polynomial.derivative
          ((Polynomial.derivative^[l] (risingFactPoly (n + 1))).comp (Polynomial.X - 1)) =
          (Polynomial.derivative^[l + 1] (risingFactPoly (n + 1))).comp (Polynomial.X - 1) := by
        rw [Function.iterate_succ_apply']; simp [Polynomial.derivative_comp]
      rwa [map_sub, hc, ← Function.iterate_succ_apply' Polynomial.derivative l,
        Polynomial.derivative_smul, ← Function.iterate_succ_apply' Polynomial.derivative l] at hd
  have hphi_diff : ∀ l,
      (Polynomial.derivative^[l] (risingFactPoly (n + 1))).comp (-Polynomial.X) -
        (Polynomial.derivative^[l] (risingFactPoly (n + 1))).comp (1 - Polynomial.X) =
        -(n : ℚ) • (Polynomial.derivative^[l] (risingFactPoly n)).comp (1 - Polynomial.X) := by
    intro l
    have hc := congrArg (fun p : ℚ[X] ↦ p.comp (1 - Polynomial.X)) (hphi_iter l)
    rw [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.smul_comp] at hc
    have hsub : (Polynomial.X - 1 : ℚ[X]).comp (1 - Polynomial.X) = -Polynomial.X := by
      ext (_ | _) <;> simp [Polynomial.sub_comp, Polynomial.X_comp]
    rwa [hsub] at hc
  have hsum_split :
      (∑ l ∈ Finset.range (n + 1),
        ((((l + 1).factorial : ℚ)⁻¹ •
          (Polynomial.bernoulli (l + 1) *
            (Polynomial.derivative^[l] (risingFactPoly (n + 1))).comp (1 - Polynomial.X))).comp
          (Polynomial.X + 1) -
          (((l + 1).factorial : ℚ)⁻¹ •
            (Polynomial.bernoulli (l + 1) *
              (Polynomial.derivative^[l] (risingFactPoly (n + 1))).comp (1 - Polynomial.X))))) =
        (-(n : ℚ)) • (∑ l ∈ Finset.range (n + 1),
          (((l + 1).factorial : ℚ)⁻¹) •
            (Polynomial.bernoulli (l + 1) *
              (Polynomial.derivative^[l] (risingFactPoly n)).comp (1 - Polynomial.X))) +
        (∑ l ∈ Finset.range (n + 1),
          ((l.factorial : ℚ)⁻¹) •
            (Polynomial.X ^ l *
              (Polynomial.derivative^[l] (risingFactPoly (n + 1))).comp (-Polynomial.X))) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.smul_comp, Polynomial.mul_comp, Polynomial.comp_assoc, hcomp_one_sub,
      hshift_bern l, add_mul, smul_add, add_sub_right_comm, ← smul_sub, ← mul_sub, hphi_diff l]
    congr 1
    · rw [mul_smul_comm, smul_comm]
    · rw [smul_mul_assoc, smul_smul]; congr 1
      have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
  rw [hsum_split, sum_pow_mul_iterate_derivative_risingFactPoly_neg (by omega) Polynomial.X,
    add_zero, Finset.sum_range_succ, iterate_derivative_risingFactPoly_self hn,
    Polynomial.zero_comp, mul_zero, smul_zero, add_zero, smul_smul]
  congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

/-- Nörlund's diagonal Bernoulli-polynomial expansion in $\mathbb{Q}[X]$: for every $n \ge 1$,
$\frac{1}{n!} B_n^{(n)}(X) = \frac{(-1)^{n - 1}}{(n - 1)!} \sum_{l = 0}^{n - 1}
\frac{B_{l + 1}(X)}{(l + 1)!} \Phi_n^{(l)}(1 - X)$. -/
theorem higherOrderBernoulli_diag_eq_norlund_sum {n : ℕ} (hn : 1 ≤ n) :
    ((n.factorial : ℚ)⁻¹) • Polynomial.higherOrderBernoulli n n =
      ((-1 : ℚ) ^ (n - 1) / ((n - 1).factorial : ℚ)) •
        ∑ l ∈ Finset.range n,
          (((l + 1).factorial : ℚ)⁻¹) •
            (Polynomial.bernoulli (l + 1) *
              (Polynomial.derivative^[l] (risingFactPoly n)).comp (1 - Polynomial.X)) := by
  change norlundDiagLHS n = norlundDiagRHS n
  rw [← sub_eq_zero]
  have hderiv : Polynomial.derivative (norlundDiagLHS (n + 1) - norlundDiagRHS (n + 1)) = 0 := by
    rw [map_sub, derivative_norlundDiagLHS (by omega), derivative_norlundDiagRHS (by omega),
      sub_self]
  have hconst := eq_C_of_derivative_eq_zero hderiv
  have hdiff :
      (norlundDiagLHS (n + 1) - norlundDiagRHS (n + 1)).comp (Polynomial.X + 1) -
        (norlundDiagLHS (n + 1) - norlundDiagRHS (n + 1)) = 0 := by
    nth_rw 1 [hconst]; nth_rw 2 [hconst]; rw [Polynomial.C_comp, sub_self]
  rwa [Polynomial.sub_comp, sub_sub_sub_comm, norlundDiagLHS_forward_diff n,
    norlundDiagRHS_forward_diff hn] at hdiff

/-- Evaluation of Nörlund's diagonal expansion at $x \in R$ in any commutative
$\mathbb{Q}$-algebra $R$ for $n \ge 1$. -/
theorem aeval_higherOrderBernoulli_diag_eq_norlund_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    ((n.factorial : ℚ)⁻¹) • Polynomial.aeval x (Polynomial.higherOrderBernoulli n n) =
      ((-1 : ℚ) ^ (n - 1) / ((n - 1).factorial : ℚ)) •
        ∑ l ∈ Finset.range n,
          (((l + 1).factorial : ℚ)⁻¹) •
            (Polynomial.aeval x (Polynomial.bernoulli (l + 1)) *
              Polynomial.aeval (1 - x) (Polynomial.derivative^[l] (risingFactPoly n))) := by
  simpa [map_smul, map_sum, map_mul, Polynomial.aeval_comp] using
    congrArg (Polynomial.aeval x) (higherOrderBernoulli_diag_eq_norlund_sum hn)

/-- Shifted Nörlund–Habel diagonal expansion over any commutative $\mathbb{Q}$-algebra $R$: for
every $n \ge 2$ and $x \in R$,
$\frac{1}{n!} B_n^{(n)}(x) = \frac{(-1)^{n - 1}}{(n - 1)!} \sum_{l = 0}^{n - 1}
\frac{B_{l + 1}(x - 1)}{(l + 1)!} \Phi_n^{(l)}(1 - x)$. -/
theorem aeval_higherOrderBernoulli_diag_eq_norlund_sum_sub_one {R : Type*} [CommRing R]
    [Algebra ℚ R] {n : ℕ} (hn : 2 ≤ n) (x : R) :
    ((n.factorial : ℚ)⁻¹) • Polynomial.aeval x (Polynomial.higherOrderBernoulli n n) =
      ((-1 : ℚ) ^ (n - 1) / ((n - 1).factorial : ℚ)) •
        ∑ l ∈ Finset.range n,
          (((l + 1).factorial : ℚ)⁻¹) •
            (Polynomial.aeval (x - 1) (Polynomial.bernoulli (l + 1)) *
              Polynomial.aeval (1 - x) (Polynomial.derivative^[l] (risingFactPoly n))) := by
  rw [aeval_higherOrderBernoulli_diag_eq_norlund_sum (by omega : 1 ≤ n) x]
  congr 1
  have htaylor_R := congrArg (Polynomial.aeval x)
    (sum_pow_mul_iterate_derivative_risingFactPoly_neg hn (Polynomial.X - 1))
  simp only [neg_sub, map_sum, map_smul, map_mul, map_pow, map_sub, Polynomial.aeval_X, map_one,
    Polynomial.aeval_comp, map_zero] at htaylor_R
  have hbern : ∀ l, Polynomial.aeval x (Polynomial.bernoulli (l + 1)) =
      Polynomial.aeval (x - 1) (Polynomial.bernoulli (l + 1)) +
        ((l + 1 : ℕ) : ℚ) • (x - 1) ^ l := fun l ↦ by
    simpa [Polynomial.aeval_comp, add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ] using
      congrArg (Polynomial.aeval (x - 1)) (Polynomial.bernoulli_comp_one_add_X (l + 1))
  have hsplit :
      (∑ l ∈ Finset.range n,
        (((l + 1).factorial : ℚ)⁻¹) •
          (Polynomial.aeval x (Polynomial.bernoulli (l + 1)) *
            Polynomial.aeval (1 - x) (Polynomial.derivative^[l] (risingFactPoly n)))) =
      (∑ l ∈ Finset.range n,
        (((l + 1).factorial : ℚ)⁻¹) •
          (Polynomial.aeval (x - 1) (Polynomial.bernoulli (l + 1)) *
            Polynomial.aeval (1 - x) (Polynomial.derivative^[l] (risingFactPoly n)))) +
      (∑ l ∈ Finset.range n,
        ((l.factorial : ℚ)⁻¹) •
          ((x - 1) ^ l *
            Polynomial.aeval (1 - x) (Polynomial.derivative^[l] (risingFactPoly n)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hbern l, add_mul, smul_add]; congr 1
    rw [smul_mul_assoc, smul_smul]; congr 1
    have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
  rw [hsplit, htaylor_R, add_zero]

/-- Direct equivalence between the Nörlund $D$-number representation and the Habel–Peter finite sum
for every even integer $n \ge 2$. -/
theorem norlundD_diag_eq_habel_sum {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    1 / ((2 : ℚ) ^ (n - 1) * (n.factorial : ℚ)) * norlundD n n =
      -(2 / ((n - 1).factorial : ℚ)) *
        ∑ l ∈ Finset.range n,
          (Polynomial.eval ((n : ℚ) / 2 - 1) (Polynomial.bernoulli (l + 1)) /
              ((l + 1).factorial : ℚ)) *
            Polynomial.eval (1 - (n : ℚ) / 2) (Polynomial.derivative^[l] (risingFactPoly n)) := by
  rw [← two_div_factorial_mul_higherOrderBernoulli_half (by omega : 1 ≤ n)]
  have hodd : Odd (n - 1) := by obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩
  have h := aeval_higherOrderBernoulli_diag_eq_norlund_sum_sub_one (R := ℚ) hn ((n : ℚ) / 2)
  simp only [smul_eq_mul, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    hodd.neg_one_pow] at h
  have h2 := congrArg (2 * ·) h
  calc
    2 / (n.factorial : ℚ) * (Polynomial.higherOrderBernoulli n n).eval ((n : ℚ) / 2)
        = 2 * ((n.factorial : ℚ)⁻¹ *
            (Polynomial.higherOrderBernoulli n n).eval ((n : ℚ) / 2)) := by ring
    _ = -(2 / ((n - 1).factorial : ℚ)) *
          ∑ l ∈ Finset.range n,
            (Polynomial.eval ((n : ℚ) / 2 - 1) (Polynomial.bernoulli (l + 1)) /
                ((l + 1).factorial : ℚ)) *
              Polynomial.eval (1 - (n : ℚ) / 2)
                (Polynomial.derivative^[l] (risingFactPoly n)) := by
          rw [h2, ← mul_assoc]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring

end NorlundDiagonalExpansion

/-! ### 3. Formal Lagrange–Bürmann inversion for `sinhSeries` and Liu's generating series -/

section LagrangeBurmannSinh

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommRing R] {U : R⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 0) {j k : ℕ} (hjk : j < k) :
    PowerSeries.coeff j (U ^ k) = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.1 0 with hp0 | hp0
    · rw [hp0, PowerSeries.coeff_zero_eq_constantCoeff, hU, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- Lagrange–Bürmann orthogonality for `TauCeti.aHatSeries`: for every $r \ge 1$,
$[X^r]\bigl(\hat{A}(2 X)^{r + 1} \cosh X\bigr) = 0$. -/
theorem coeff_rescale_two_aHatSeries_pow_succ_mul_coshSeries {R : Type*} [CommRing R]
    [Algebra ℚ R] {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.coeff r
      (PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ (r + 1) * TauCeti.coshSeries R) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  let G : R⟦X⟧ := PowerSeries.rescale 2 (TauCeti.aHatSeries R)
  let C_s : R⟦X⟧ := TauCeti.coshSeries R
  have h1 : G * TauCeti.sinhSeries R = PowerSeries.X :=
    TauCeti.rescale_two_aHatSeries_mul_sinhSeries R
  have hderiv := congrArg (PowerSeries.derivative (R := R)) h1
  rw [Derivation.leibniz, TauCeti.derivative_sinhSeries, PowerSeries.derivative_X,
    smul_eq_mul, smul_eq_mul] at hderiv
  have hG : PowerSeries.X * d⁄dX G + G ^ 2 * C_s = G := by
    linear_combination G * hderiv - d⁄dX G * h1
  have hrel : PowerSeries.X * d⁄dX (G ^ (m + 1)) + ((m + 1 : ℕ) : R⟦X⟧) * (G ^ (m + 2) * C_s) =
      ((m + 1 : ℕ) : R⟦X⟧) * G ^ (m + 1) := by
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]
    have hmul := congrArg (((m + 1 : ℕ) : R⟦X⟧) * G ^ m * ·) hG
    linear_combination hmul + ((m + 1 : ℕ) : R⟦X⟧) * C_s * (pow_add G m 2).symm -
      ((m + 1 : ℕ) : R⟦X⟧) * (pow_succ G m).symm
  have hc := congrArg (PowerSeries.coeff (m + 1)) hrel
  rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    ← map_natCast (PowerSeries.C (R := R)), PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    Nat.cast_add, Nat.cast_one] at hc
  have hzero : ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) (G ^ (m + 2) * C_s) = 0 := by
    push_cast at hc ⊢; linear_combination hc
  have hinv : algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * ((m + 1 : ℕ) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), map_one]
  calc
    PowerSeries.coeff (m + 1) (G ^ (m + 2) * C_s)
        = algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) *
            (((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) (G ^ (m + 2) * C_s)) := by
              rw [← mul_assoc, hinv, one_mul]
    _ = 0 := by rw [hzero, mul_zero]

/-- Formal Lagrange–Bürmann coefficient inversion along `TauCeti.sinhSeries`:
$[X^n] F(X) = [X^n]\bigl(F(\sinh X)\, \cosh X\, \hat{A}(2 X)^{n + 1}\bigr)$. -/
theorem coeff_eq_coeff_subst_sinhSeries_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n F =
      PowerSeries.coeff n
        (PowerSeries.subst (TauCeti.sinhSeries R) F * TauCeti.coshSeries R *
          PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ (n + 1)) := by
  let U : R⟦X⟧ := TauCeti.sinhSeries R
  let G : R⟦X⟧ := PowerSeries.rescale 2 (TauCeti.aHatSeries R)
  let H : R⟦X⟧ := TauCeti.coshSeries R * G ^ (n + 1)
  have hU0 : PowerSeries.constantCoeff U = 0 := TauCeti.constantCoeff_sinhSeries R
  have hUsub : PowerSeries.HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero' hU0
  have hsub : ∀ j ≤ n, PowerSeries.coeff j (PowerSeries.subst U F) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff j (U ^ k) :=
    fun j hj ↦ by
      rw [PowerSeries.coeff_subst' hUsub,
        finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
      · exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
      · intro k hk
        rw [Function.mem_support, smul_eq_mul] at hk
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hkn
        exact hk (by rw [coeff_pow_eq_zero_of_constantCoeff_zero hU0 (by omega), mul_zero])
  have htrunc : PowerSeries.coeff n (PowerSeries.subst U F * H) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff n (U ^ k * H) := by
    rw [PowerSeries.coeff_mul, Finset.sum_congr rfl fun p hp ↦ by
      have hp1 : p.1 ≤ n := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [hsub p.1 hp1, Finset.sum_mul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change PowerSeries.coeff n F =
    PowerSeries.coeff n (PowerSeries.subst U F * TauCeti.coshSeries R * G ^ (n + 1))
  rw [mul_assoc (PowerSeries.subst U F), htrunc, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range n,
      PowerSeries.coeff k F * PowerSeries.coeff n (U ^ k * H) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hprod : U ^ k * H = PowerSeries.X ^ k * (G ^ (n - k + 1) * TauCeti.coshSeries R) := by
      dsimp only [U, G, H]
      have hpow : PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ (n + 1) =
          PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ k *
            PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ (n - k + 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        TauCeti.sinhSeries R ^ k *
            (TauCeti.coshSeries R * PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ (n + 1))
            = (PowerSeries.rescale 2 (TauCeti.aHatSeries R) * TauCeti.sinhSeries R) ^ k *
                (PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ (n - k + 1) *
                  TauCeti.coshSeries R) := by rw [hpow, mul_pow]; ring
        _ = PowerSeries.X ^ k *
              (PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ (n - k + 1) *
                TauCeti.coshSeries R) := by rw [TauCeti.rescale_two_aHatSeries_mul_sinhSeries]
    rw [hprod, PowerSeries.coeff_X_pow_mul', ite_eq_left hkn.le,
      coeff_rescale_two_aHatSeries_pow_succ_mul_coshSeries (by omega : 1 ≤ n - k), mul_zero]
  have htop : PowerSeries.coeff n (U ^ n * H) = 1 := by
    have hprod : U ^ n * H = PowerSeries.X ^ n * (G * TauCeti.coshSeries R) := by
      dsimp only [U, G, H]
      calc
        TauCeti.sinhSeries R ^ n *
            (TauCeti.coshSeries R * PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ (n + 1))
            = (PowerSeries.rescale 2 (TauCeti.aHatSeries R) * TauCeti.sinhSeries R) ^ n *
                (PowerSeries.rescale 2 (TauCeti.aHatSeries R) * TauCeti.coshSeries R) := by
              rw [pow_succ, mul_pow]; ring
        _ = PowerSeries.X ^ n *
              (PowerSeries.rescale 2 (TauCeti.aHatSeries R) * TauCeti.coshSeries R) := by
              rw [TauCeti.rescale_two_aHatSeries_mul_sinhSeries]
    rw [hprod, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_rescale,
      TauCeti.constantCoeff_aHatSeries, TauCeti.constantCoeff_coshSeries, mul_one]
  rw [hlow, zero_add, htop, mul_one]

/-- Formal divided inverse hyperbolic sine series
$\frac{\mathrm{arsinh}(X)}{X} = \sum_{k = 0}^{\infty} \frac{\binom{-1/2}{k}}{2k + 1} X^{2k}$. -/
noncomputable def arsinhOverXSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if Even n then algebraMap ℚ R (Ring.choose (-1 / 2 : ℚ) (n / 2) / ((n + 1 : ℕ) : ℚ)) else 0

/-- Definitional formula for `arsinhOverXSeries`. -/
theorem arsinhOverXSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    arsinhOverXSeries R =
      PowerSeries.mk fun n ↦
        if Even n then
          algebraMap ℚ R (Ring.choose (-1 / 2 : ℚ) (n / 2) / ((n + 1 : ℕ) : ℚ))
        else 0 := by
  rfl

/-- Coefficient of $X^n$ in `arsinhOverXSeries R`. -/
@[simp, grind =]
theorem coeff_arsinhOverXSeries {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (arsinhOverXSeries R) =
      if Even n then algebraMap ℚ R (Ring.choose (-1 / 2 : ℚ) (n / 2) / ((n + 1 : ℕ) : ℚ))
      else 0 :=
  PowerSeries.coeff_mk _ _

/-- Constant coefficient of `arsinhOverXSeries R`. -/
@[simp, grind =] theorem constantCoeff_arsinhOverXSeries {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (arsinhOverXSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_arsinhOverXSeries]; simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `arsinhOverXSeries`. -/
@[simp, grind =] theorem map_arsinhOverXSeries {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (arsinhOverXSeries R) = arsinhOverXSeries S := by
  ext n; by_cases hn : Even n <;> simp [hn, RingHom.map_rat_algebraMap]

/-- `arsinhOverXSeries R` is an even formal power series. -/
@[simp] theorem rescale_neg_one_arsinhOverXSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.rescale (-1) (arsinhOverXSeries R) = arsinhOverXSeries R := by
  ext n; rw [PowerSeries.coeff_rescale, coeff_arsinhOverXSeries]
  split_ifs with hn; · rw [hn.neg_one_pow, one_mul]
  · rw [mul_zero]

/-- Formal inverse hyperbolic sine power series $\mathrm{arsinh}(X) = X \cdot
\frac{\mathrm{arsinh}(X)}{X} \in R\llbracket X \rrbracket$. -/
noncomputable def arsinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  PowerSeries.X * arsinhOverXSeries R

/-- Definitional formula for `arsinhSeries`. -/
theorem arsinhSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    arsinhSeries R = PowerSeries.X * arsinhOverXSeries R := by rfl

/-- Multiplying `arsinhOverXSeries R` by $X$ yields `arsinhSeries R`. -/
theorem X_mul_arsinhOverXSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.X * arsinhOverXSeries R = arsinhSeries R := by rfl

/-- Constant coefficient of `arsinhSeries R`. -/
@[simp, grind =] theorem constantCoeff_arsinhSeries {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (arsinhSeries R) = 0 := by simp [arsinhSeries_def]

/-- Linear coefficient of `arsinhSeries R`. -/
@[simp, grind =] theorem coeff_one_arsinhSeries {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.coeff 1 (arsinhSeries R) = 1 := by
  rw [arsinhSeries_def, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_arsinhOverXSeries]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `arsinhSeries`. -/
@[simp, grind =] theorem map_arsinhSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] (f : R →+* S) : PowerSeries.map f (arsinhSeries R) = arsinhSeries S := by
  rw [arsinhSeries_def, arsinhSeries_def, map_mul, PowerSeries.map_X, map_arsinhOverXSeries]

/-- Formal derivative $\frac{\mathrm{d}}{\mathrm{d}X} \mathrm{arsinh}(X) = (1 + X^2)^{-1/2}$. -/
theorem derivative_arsinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    d⁄dX (arsinhSeries R) =
      PowerSeries.subst (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) := by
  ext n
  rw [PowerSeries.coeff_derivative, arsinhSeries_def, PowerSeries.coeff_succ_X_mul,
    coeff_arsinhOverXSeries, PowerSeries.coeff_subst_X_pow (S := R) (by decide : 2 ≠ 0)]
  by_cases hn : Even n
  · rw [ite_eq_left hn, ite_eq_left (even_iff_two_dvd.mp hn), PowerSeries.binomialSeries_coeff,
      Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def, mul_one,
      ← Nat.cast_succ, ← map_natCast (algebraMap ℚ R) (n + 1), ← map_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  · rw [ite_eq_right hn, ite_eq_right (mt even_iff_two_dvd.mpr hn), zero_mul]

private lemma invSqrt_mul_sqrt_one_add_X_sq (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.subst (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) *
      PowerSeries.subst (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.binomialSeries R (1 / 2 : ℚ)) =
      1 := by
  have hsub : PowerSeries.HasSubst (PowerSeries.X ^ 2 : R⟦X⟧) :=
    PowerSeries.HasSubst.X_pow (by decide)
  rw [← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add,
    show (-1 / 2 : ℚ) + (1 / 2 : ℚ) = 0 by ring, PowerSeries.binomialSeries_zero,
    ← PowerSeries.coe_substAlgHom hsub, map_one]

private lemma sq_sqrt_one_add_X_sq (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.subst (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.binomialSeries R (1 / 2 : ℚ)) ^ 2 =
      1 + PowerSeries.X ^ 2 := by
  have hsub : PowerSeries.HasSubst (PowerSeries.X ^ 2 : R⟦X⟧) :=
    PowerSeries.HasSubst.X_pow (by decide)
  have hb : PowerSeries.binomialSeries R (1 / 2 : ℚ) ^ 2 = 1 + PowerSeries.X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1 / 2 : ℚ) + (1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  rw [← PowerSeries.subst_pow hsub, hb, PowerSeries.subst_add hsub, PowerSeries.subst_X hsub,
    ← PowerSeries.coe_substAlgHom hsub, map_one]

private lemma coshSeries_sq_sub_sinhSeries_sq (R : Type*) [CommRing R] [Algebra ℚ R] :
    TauCeti.coshSeries R ^ 2 - TauCeti.sinhSeries R ^ 2 = 1 := by
  have h2 : PowerSeries.C (algebraMap ℚ R 2⁻¹) * (2 : R⟦X⟧) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hsum : TauCeti.coshSeries R + TauCeti.sinhSeries R = PowerSeries.exp R := by
    rw [TauCeti.coshSeries_def, TauCeti.sinhSeries_def]
    linear_combination PowerSeries.exp R * h2
  have hdiff : TauCeti.coshSeries R - TauCeti.sinhSeries R =
      PowerSeries.rescale (-1) (PowerSeries.exp R) := by
    rw [TauCeti.coshSeries_def, TauCeti.sinhSeries_def]
    linear_combination PowerSeries.rescale (-1) (PowerSeries.exp R) * h2
  have hexp : PowerSeries.exp R * PowerSeries.rescale (-1) (PowerSeries.exp R) = 1 := by
    simpa using PowerSeries.rescale_exp_mul_rescale_neg_exp (R := R) 1
  linear_combination (TauCeti.coshSeries R - TauCeti.sinhSeries R) * hsum +
    PowerSeries.exp R * hdiff + hexp

private lemma map_sinhSeries {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.map (algebraMap ℚ R) (TauCeti.sinhSeries ℚ) = TauCeti.sinhSeries R := by
  ext n
  rw [PowerSeries.coeff_map, TauCeti.sinhSeries_def, TauCeti.sinhSeries_def,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_sub, map_sub, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  simp

private lemma map_coshSeries {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.map (algebraMap ℚ R) (TauCeti.coshSeries ℚ) = TauCeti.coshSeries R := by
  ext n; rw [PowerSeries.coeff_map, TauCeti.coeff_coshSeries, TauCeti.coeff_coshSeries,
    Algebra.algebraMap_self, RingHom.id_apply]

private lemma subst_sinhSeries_sqrt_one_add_X_sq (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.subst (TauCeti.sinhSeries R)
        (PowerSeries.subst (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.binomialSeries R (1 / 2 : ℚ))) =
      TauCeti.coshSeries R := by
  have hQ : PowerSeries.subst (TauCeti.sinhSeries ℚ)
      (PowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))) =
      TauCeti.coshSeries ℚ := by
    let W : ℚ⟦X⟧ := PowerSeries.subst (TauCeti.sinhSeries ℚ)
      (PowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)))
    have hS : PowerSeries.HasSubst (TauCeti.sinhSeries ℚ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (TauCeti.constantCoeff_sinhSeries ℚ)
    have hW2 : W ^ 2 = TauCeti.coshSeries ℚ ^ 2 := by
      dsimp only [W]
      rw [← PowerSeries.subst_pow hS, sq_sqrt_one_add_X_sq ℚ, PowerSeries.subst_add hS,
        PowerSeries.subst_pow hS, PowerSeries.subst_X hS, ← PowerSeries.coe_substAlgHom hS, map_one]
      linear_combination -(coshSeries_sq_sub_sinhSeries_sq ℚ)
    have hprod : (W - TauCeti.coshSeries ℚ) * (W + TauCeti.coshSeries ℚ) = 0 := by
      linear_combination hW2
    have hsum_ne : W + TauCeti.coshSeries ℚ ≠ 0 := fun h0 ↦ by
      have hc := congrArg PowerSeries.constantCoeff h0
      have hW0 : PowerSeries.constantCoeff W = 1 := by
        dsimp only [W]
        rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
          (TauCeti.constantCoeff_sinhSeries ℚ), PowerSeries.constantCoeff_subst_X_pow
          (by decide : 2 ≠ 0), PowerSeries.binomialSeries_constantCoeff, Algebra.algebraMap_self,
          RingHom.id_apply, RingHom.id_apply]
      rw [map_add, hW0, TauCeti.constantCoeff_coshSeries, map_zero] at hc; norm_num at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum_ne)
  have hS_Q : PowerSeries.HasSubst (TauCeti.sinhSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (TauCeti.constantCoeff_sinhSeries ℚ)
  have hX2_Q : PowerSeries.HasSubst (PowerSeries.X ^ 2 : ℚ⟦X⟧) :=
    PowerSeries.HasSubst.X_pow (by decide)
  have hmap_bin : PowerSeries.map (algebraMap ℚ R) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) =
      PowerSeries.binomialSeries R (1 / 2 : ℚ) := by
    ext n; simp [PowerSeries.binomialSeries_coeff, Algebra.algebraMap_eq_smul_one]
  have hm1 : PowerSeries.map (algebraMap ℚ R)
      (PowerSeries.subst (TauCeti.sinhSeries ℚ)
        (PowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)
          (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)))) =
      PowerSeries.subst (PowerSeries.map (algebraMap ℚ R) (TauCeti.sinhSeries ℚ))
        (PowerSeries.map (algebraMap ℚ R)
          (PowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)
            (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)))) :=
    PowerSeries.map_subst hS_Q _
  have hm2 : PowerSeries.map (algebraMap ℚ R)
      (PowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))) =
      PowerSeries.subst (PowerSeries.map (algebraMap ℚ R) (PowerSeries.X ^ 2 : ℚ⟦X⟧))
        (PowerSeries.map (algebraMap ℚ R) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))) :=
    PowerSeries.map_subst hX2_Q _
  rw [hQ, map_coshSeries, map_sinhSeries, hm2, map_pow, PowerSeries.map_X, hmap_bin] at hm1
  exact hm1.symm

/-- Right compositional inverse identity $\mathrm{arsinh}(\sinh X) = X$ in
$R\llbracket X \rrbracket$. -/
theorem subst_sinhSeries_arsinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.subst (TauCeti.sinhSeries R) (arsinhSeries R) = PowerSeries.X := by
  have : HasUniqueDiv R := .of_module_rat R
  have hS : PowerSeries.HasSubst (TauCeti.sinhSeries R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (TauCeti.constantCoeff_sinhSeries R)
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [PowerSeries.derivative_subst hS, derivative_arsinhSeries R, TauCeti.derivative_sinhSeries,
      PowerSeries.derivative_X, ← subst_sinhSeries_sqrt_one_add_X_sq R,
      ← PowerSeries.subst_mul hS, invSqrt_mul_sqrt_one_add_X_sq R,
      ← PowerSeries.coe_substAlgHom hS, map_one]
  · rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_eq_zero
      (TauCeti.constantCoeff_sinhSeries R) _ constantCoeff_arsinhSeries,
      PowerSeries.constantCoeff_X]

/-- Left compositional inverse identity $\sinh(\mathrm{arsinh}\, X) = X$ in
$R\llbracket X \rrbracket$. -/
theorem subst_arsinhSeries_sinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.subst (arsinhSeries R) (TauCeti.sinhSeries R) = PowerSeries.X := by
  have hS : PowerSeries.HasSubst (TauCeti.sinhSeries R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (TauCeti.constantCoeff_sinhSeries R)
  exact PowerSeries.subst_eq_X_of_subst_eq_X (arsinhSeries R) constantCoeff_arsinhSeries
    (by rw [coeff_one_arsinhSeries]; exact isUnit_one) hS (subst_sinhSeries_arsinhSeries R)

/-- Substituting $\sinh X$ into `arsinhOverXSeries R` yields $\hat{A}(2 X)$. -/
theorem subst_sinhSeries_arsinhOverXSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.subst (TauCeti.sinhSeries R) (arsinhOverXSeries R) =
      PowerSeries.rescale 2 (TauCeti.aHatSeries R) := by
  have hS : PowerSeries.HasSubst (TauCeti.sinhSeries R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (TauCeti.constantCoeff_sinhSeries R)
  have hmul := congrArg (PowerSeries.subst (TauCeti.sinhSeries R)) (X_mul_arsinhOverXSeries R)
  rw [PowerSeries.subst_mul hS, PowerSeries.subst_X hS, subst_sinhSeries_arsinhSeries R] at hmul
  rw [← PowerSeries.X_mul_inj]
  linear_combination
    PowerSeries.rescale 2 (TauCeti.aHatSeries R) * hmul -
      PowerSeries.subst (TauCeti.sinhSeries R) (arsinhOverXSeries R) *
        TauCeti.rescale_two_aHatSeries_mul_sinhSeries R

/-- Weingart's normalized logarithmic-derivative generating series
$1 + X \frac{\mathrm{d}}{\mathrm{d}X} \log\bigl(\frac{\mathrm{arsinh}(X)}{X}\bigr)
\in R\llbracket X \rrbracket$. -/
noncomputable def weingartUnitSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  1 + PowerSeries.X * PowerSeries.logDeriv (arsinhOverXSeries R)

/-- Definitional formula for `weingartUnitSeries`. -/
theorem weingartUnitSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    weingartUnitSeries R = 1 + PowerSeries.X * PowerSeries.logDeriv (arsinhOverXSeries R) := by
  rfl

/-- Constant coefficient of `weingartUnitSeries R`. -/
@[simp, grind =]
theorem constantCoeff_weingartUnitSeries {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (weingartUnitSeries R) = 1 := by
  simp [weingartUnitSeries_def]

/-- Multiplicative inverse identity
`weingartUnitSeries R * (arsinhOverXSeries R * √(1 + X²)) = 1` in $R\llbracket X \rrbracket$. -/
theorem weingartUnitSeries_mul_arsinhOverXSeries_mul_sqrt (R : Type*) [CommRing R] [Algebra ℚ R] :
    weingartUnitSeries R *
        (arsinhOverXSeries R *
          PowerSeries.subst (PowerSeries.X ^ 2 : R⟦X⟧)
            (PowerSeries.binomialSeries R (1 / 2 : ℚ))) = 1 := by
  let f : R⟦X⟧ := arsinhOverXSeries R
  have hld : PowerSeries.logDeriv f * f = d⁄dX f :=
    PowerSeries.logDeriv_mul f constantCoeff_arsinhOverXSeries
  have hd : d⁄dX (arsinhSeries R) = f + PowerSeries.X * d⁄dX f := by
    rw [arsinhSeries_def, Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul,
      mul_one, add_comm]
  have hwf : weingartUnitSeries R * f =
      PowerSeries.subst (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) := by
    rw [← derivative_arsinhSeries R, hd, weingartUnitSeries_def]
    linear_combination PowerSeries.X * hld
  rw [← mul_assoc, hwf, invSqrt_mul_sqrt_one_add_X_sq R]

/-- Hyperbolic substitution identity
`subst (sinhSeries R) (weingartUnitSeries R) * coshSeries R * rescale 2 (aHatSeries R) = 1`. -/
theorem subst_sinhSeries_weingartUnitSeries_mul_coshSeries_mul_rescale_two_aHatSeries
    (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.subst (TauCeti.sinhSeries R) (weingartUnitSeries R) *
        TauCeti.coshSeries R * PowerSeries.rescale 2 (TauCeti.aHatSeries R) = 1 := by
  have hS : PowerSeries.HasSubst (TauCeti.sinhSeries R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (TauCeti.constantCoeff_sinhSeries R)
  have h := congrArg (PowerSeries.subst (TauCeti.sinhSeries R))
    (weingartUnitSeries_mul_arsinhOverXSeries_mul_sqrt R)
  have h1 : PowerSeries.subst (TauCeti.sinhSeries R) (1 : R⟦X⟧) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hS, map_one]
  rw [PowerSeries.subst_mul hS, PowerSeries.subst_mul hS, subst_sinhSeries_arsinhOverXSeries R,
    subst_sinhSeries_sqrt_one_add_X_sq R, h1] at h
  linear_combination h

/-- Liu's generating-function theorem for Nörlund $D$-numbers: over any commutative
$\mathbb{Q}$-algebra $R$,
$[X^n]\Bigl(1 + X \frac{\mathrm{d}}{\mathrm{d}X} \log\frac{\mathrm{arsinh}(X)}{X}\Bigr) =
\frac{D_n^{(n)}}{n!}$. -/
theorem coeff_weingartUnitSeries (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (weingartUnitSeries R) =
      algebraMap ℚ R (norlundD n n / (n.factorial : ℚ)) := by
  rw [coeff_eq_coeff_subst_sinhSeries_mul (weingartUnitSeries R) n]
  have hprod :
      PowerSeries.subst (TauCeti.sinhSeries R) (weingartUnitSeries R) * TauCeti.coshSeries R *
        PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ (n + 1) =
      PowerSeries.rescale 2 (TauCeti.aHatSeries R) ^ n := by
    rw [pow_succ', ← mul_assoc,
      subst_sinhSeries_weingartUnitSeries_mul_coshSeries_mul_rescale_two_aHatSeries R, one_mul]
  rw [hprod, ← norlundDSeries_eq_rescale_two_aHatSeries_pow R n, coeff_norlundDSeries]

end LagrangeBurmannSinh

/-! ### 4. Companion signature $L$-series generating-function coefficients -/

section SignatureGeneratingSeries

/-- Formal divided inverse hyperbolic tangent series
$\frac{\mathrm{artanh}(X)}{X} = \sum_{k = 0}^{\infty} \frac{1}{2k + 1} X^{2k}$. -/
noncomputable def artanhOverXSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Even n then algebraMap ℚ R (1 / (n + 1 : ℚ)) else 0

/-- Definitional formula for `artanhOverXSeries`. -/
theorem artanhOverXSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] : artanhOverXSeries R =
    PowerSeries.mk fun n ↦ if Even n then algebraMap ℚ R (1 / (n + 1 : ℚ)) else 0 := by rfl

/-- Coefficient of $X^n$ in `artanhOverXSeries R`. -/
@[simp, grind =] theorem coeff_artanhOverXSeries {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (artanhOverXSeries R) =
      if Even n then algebraMap ℚ R (1 / (n + 1 : ℚ)) else 0 :=
  PowerSeries.coeff_mk _ _

/-- Constant coefficient of `artanhOverXSeries R`. -/
@[simp, grind =] theorem constantCoeff_artanhOverXSeries {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (artanhOverXSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_artanhOverXSeries]; simp

/-- Weingart's normalized signature generating series
$1 + X \frac{\mathrm{d}}{\mathrm{d}X} \log\bigl(\frac{\mathrm{artanh}(X)}{X}\bigr)$. -/
noncomputable def weingartSignatureUnitSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  1 + PowerSeries.X * PowerSeries.logDeriv (artanhOverXSeries R)

/-- Definitional formula for `weingartSignatureUnitSeries`. -/
theorem weingartSignatureUnitSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    weingartSignatureUnitSeries R =
      1 + PowerSeries.X * PowerSeries.logDeriv (artanhOverXSeries R) := by rfl

/-- Constant coefficient of `weingartSignatureUnitSeries R`. -/
@[simp, grind =] theorem constantCoeff_weingartSignatureUnitSeries {R : Type*} [CommRing R]
    [Algebra ℚ R] : PowerSeries.constantCoeff (weingartSignatureUnitSeries R) = 1 := by
  simp [weingartSignatureUnitSeries_def]

/-- Quadratic coefficient $[X^2]\bigl(\mathrm{weingartSignatureUnitSeries}\; \mathbb{Q}\bigr) =
\frac{2}{3}$. -/
theorem coeff_two_weingartSignatureUnitSeries :
    PowerSeries.coeff 2 (weingartSignatureUnitSeries ℚ) = 2 / 3 := by
  have hc1 := congrArg (PowerSeries.coeff 1)
    (PowerSeries.logDeriv_mul (artanhOverXSeries ℚ) constantCoeff_artanhOverXSeries)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_derivative] at hc1
  simp only [Nat.sub_zero, Nat.sub_self, coeff_artanhOverXSeries,
    show ¬Even 1 by decide, show Even 0 by decide, show Even 2 by decide, ↓reduceIte,
    Algebra.algebraMap_self, RingHom.id_apply] at hc1
  rw [weingartSignatureUnitSeries_def, map_add, PowerSeries.coeff_one,
    ite_eq_right (by decide : (2 : ℕ) ≠ 0), zero_add,
    show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_X_mul]
  norm_num at hc1; linarith

/-- Quadratic coefficient $[X^2]\bigl(L(X)^2\bigr) = \frac{2}{3}$ of the squared Hirzebruch
$L$-series over $\mathbb{Q}$. -/
theorem coeff_two_hirzebruchLSeries_sq :
    PowerSeries.coeff 2 (TauCeti.hirzebruchLSeries ℚ ^ 2) = 2 / 3 := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl,
    PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.constantCoeff_hirzebruchLSeries,
    TauCeti.coeff_hirzebruchLSeries_of_odd ℚ odd_one, TauCeti.coeff_two_hirzebruchLSeries,
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num

end SignatureGeneratingSeries

/-! ### 5. Fast rational recurrence and exact values at $n = 2, 4, 6, 8, 10, 12, 14$ -/

section BenchmarkEvaluations

private noncomputable def arsinhMulSqrtOverX : ℚ⟦X⟧ :=
  arsinhOverXSeries ℚ *
    PowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))

private lemma coeff_weingartUnitSeries_of_odd {n : ℕ} (hn : Odd n) :
    PowerSeries.coeff n (weingartUnitSeries ℚ) = 0 := by
  rw [coeff_weingartUnitSeries ℚ n, norlundD_eq_zero_of_odd hn, zero_div, map_zero]

private lemma one_add_X_sq_mul_derivative_sqrt :
    (1 + PowerSeries.X ^ 2 : ℚ⟦X⟧) *
      d⁄dX (PowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)
        (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))) =
      PowerSeries.X * PowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)
        (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) := by
  let U : ℚ⟦X⟧ :=
    PowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))
  have hd := congrArg (PowerSeries.derivative (R := ℚ)) (sq_sqrt_one_add_X_sq ℚ)
  rw [PowerSeries.derivative_pow, map_add, PowerSeries.derivative_one, PowerSeries.derivative_pow,
    PowerSeries.derivative_X] at hd
  simp only [mul_one, zero_add, Nat.cast_ofNat] at hd
  have hmul : (2 : ℚ⟦X⟧) * (U ^ 2 * d⁄dX U) = (2 : ℚ⟦X⟧) * (PowerSeries.X * U) := by
    linear_combination U * hd
  rw [sq_sqrt_one_add_X_sq ℚ] at hmul
  have hhalf := congrArg (PowerSeries.C (2⁻¹ : ℚ) * ·) hmul
  have h2 : PowerSeries.C (2⁻¹ : ℚ) * (2 : ℚ⟦X⟧) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
  linear_combination hhalf - ((1 + PowerSeries.X ^ 2) * d⁄dX U - PowerSeries.X * U) * h2

private lemma ode_X_mul_arsinhMulSqrtOverX :
    (1 + PowerSeries.X ^ 2 : ℚ⟦X⟧) * d⁄dX (PowerSeries.X * arsinhMulSqrtOverX) -
      PowerSeries.X * (PowerSeries.X * arsinhMulSqrtOverX) = 1 + PowerSeries.X ^ 2 := by
  let U : ℚ⟦X⟧ :=
    PowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))
  let V : ℚ⟦X⟧ :=
    PowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))
  have hM : PowerSeries.X * arsinhMulSqrtOverX = arsinhSeries ℚ * U := by
    rw [arsinhMulSqrtOverX, ← mul_assoc, X_mul_arsinhOverXSeries]
  rw [hM, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_arsinhSeries ℚ]
  calc
    (1 + PowerSeries.X ^ 2) * (arsinhSeries ℚ * d⁄dX U + U * V) -
        PowerSeries.X * (arsinhSeries ℚ * U)
        = arsinhSeries ℚ * ((1 + PowerSeries.X ^ 2) * d⁄dX U) +
            (1 + PowerSeries.X ^ 2) * (V * U) - PowerSeries.X * (arsinhSeries ℚ * U) := by ring
    _ = 1 + PowerSeries.X ^ 2 := by
          rw [one_add_X_sq_mul_derivative_sqrt, invSqrt_mul_sqrt_one_add_X_sq ℚ, mul_one]; ring

private lemma coeff_arsinhMulSqrtOverX_zero : PowerSeries.coeff 0 arsinhMulSqrtOverX = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, arsinhMulSqrtOverX, map_mul,
    constantCoeff_arsinhOverXSeries, PowerSeries.constantCoeff_subst_X_pow (by decide : 2 ≠ 0),
    PowerSeries.binomialSeries_constantCoeff, map_one, one_mul]

private lemma coeff_arsinhMulSqrtOverX_two : PowerSeries.coeff 2 arsinhMulSqrtOverX = 1 / 3 := by
  have hc := congrArg (PowerSeries.coeff 2) ode_X_mul_arsinhMulSqrtOverX
  rw [map_sub, add_mul, one_mul, map_add, map_add, PowerSeries.coeff_one,
    ite_eq_right (by decide : (2 : ℕ) ≠ 0), zero_add, PowerSeries.coeff_X_pow_self,
    PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, coeff_arsinhMulSqrtOverX_zero] at hc
  norm_num at hc; linarith

private lemma coeff_arsinhMulSqrtOverX_succ_succ (j : ℕ) :
    PowerSeries.coeff (2 * j + 4) arsinhMulSqrtOverX =
      -((2 * (j : ℚ) + 2) / (2 * (j : ℚ) + 5)) *
        PowerSeries.coeff (2 * j + 2) arsinhMulSqrtOverX := by
  have hc := congrArg (PowerSeries.coeff (2 * j + 4)) ode_X_mul_arsinhMulSqrtOverX
  rw [map_sub, add_mul, one_mul, map_add, map_add, PowerSeries.coeff_one,
    ite_eq_right (by omega : 2 * j + 4 ≠ 0), zero_add, PowerSeries.coeff_X_pow,
    ite_eq_right (by omega : 2 * j + 4 ≠ 2), PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by omega : 2 ≤ 2 * j + 4), show 2 * j + 4 - 2 = 2 * j + 2 by omega,
    show 2 * j + 4 = (2 * j + 3) + 1 by omega, PowerSeries.coeff_succ_X_mul,
    show 2 * j + 3 = (2 * j + 2) + 1 by omega, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    show (2 * j + 2 + 1 + 1 : ℕ) = (2 * j + 4) from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul] at hc
  have hden : (2 * (j : ℚ) + 5) ≠ 0 := by positivity
  push_cast at hc; field_simp [hden]; linarith

private lemma sum_range_double_succ_of_odd_zero (f : ℕ → ℚ) (hf : ∀ i, Odd i → f i = 0) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 1), f i = ∑ j ∈ Finset.range (k + 1), f (2 * j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, hf (2 * k + 1) ⟨k, rfl⟩, add_zero, Finset.sum_range_succ _ (k + 1),
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega]

private lemma coeff_weingartUnitSeries_even_rec {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff (2 * k) (weingartUnitSeries ℚ) =
      -∑ j ∈ Finset.range k,
        PowerSeries.coeff (2 * j) (weingartUnitSeries ℚ) *
          PowerSeries.coeff (2 * (k - j)) arsinhMulSqrtOverX := by
  have hprod : weingartUnitSeries ℚ * arsinhMulSqrtOverX = 1 :=
    weingartUnitSeries_mul_arsinhOverXSeries_mul_sqrt ℚ
  have hc := congrArg (PowerSeries.coeff (2 * k)) hprod
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one, ite_eq_right (by omega : 2 * k ≠ 0)] at hc
  dsimp only at hc
  rw [Nat.succ_eq_add_one,
    sum_range_double_succ_of_odd_zero _
      (fun i hi ↦ by rw [coeff_weingartUnitSeries_of_odd hi, zero_mul]) k,
    Finset.sum_range_succ, Nat.sub_self, coeff_arsinhMulSqrtOverX_zero, mul_one] at hc
  have hsub :
      (∑ j ∈ Finset.range k,
        PowerSeries.coeff (2 * j) (weingartUnitSeries ℚ) *
          PowerSeries.coeff (2 * k - 2 * j) arsinhMulSqrtOverX) =
      ∑ j ∈ Finset.range k,
        PowerSeries.coeff (2 * j) (weingartUnitSeries ℚ) *
          PowerSeries.coeff (2 * (k - j)) arsinhMulSqrtOverX :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjk : j < k := Finset.mem_range.mp hj
      rw [show 2 * k - 2 * j = 2 * (k - j) by omega]
  rw [hsub] at hc; linarith

private lemma m_coeffs :
    PowerSeries.coeff 0 arsinhMulSqrtOverX = 1 ∧ PowerSeries.coeff 2 arsinhMulSqrtOverX = 1 / 3 ∧
    PowerSeries.coeff 4 arsinhMulSqrtOverX = -2 / 15 ∧
    PowerSeries.coeff 6 arsinhMulSqrtOverX = 8 / 105 ∧
    PowerSeries.coeff 8 arsinhMulSqrtOverX = -16 / 315 ∧
    PowerSeries.coeff 10 arsinhMulSqrtOverX = 128 / 3465 ∧
    PowerSeries.coeff 12 arsinhMulSqrtOverX = -256 / 9009 ∧
    PowerSeries.coeff 14 arsinhMulSqrtOverX = 1024 / 45045 := by
  have h0 := coeff_arsinhMulSqrtOverX_zero
  have h1 := coeff_arsinhMulSqrtOverX_two
  have h2 := coeff_arsinhMulSqrtOverX_succ_succ 0; rw [h1] at h2
  have h3 := coeff_arsinhMulSqrtOverX_succ_succ 1; rw [h2] at h3
  have h4 := coeff_arsinhMulSqrtOverX_succ_succ 2; rw [h3] at h4
  have h5 := coeff_arsinhMulSqrtOverX_succ_succ 3; rw [h4] at h5
  have h6 := coeff_arsinhMulSqrtOverX_succ_succ 4; rw [h5] at h6
  have h7 := coeff_arsinhMulSqrtOverX_succ_succ 5; rw [h6] at h7
  refine ⟨h0, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma w_coeffs :
    PowerSeries.coeff 0 (weingartUnitSeries ℚ) = 1 ∧
    PowerSeries.coeff 2 (weingartUnitSeries ℚ) = -1 / 3 ∧
    PowerSeries.coeff 4 (weingartUnitSeries ℚ) = 11 / 45 ∧
    PowerSeries.coeff 6 (weingartUnitSeries ℚ) = -191 / 945 ∧
    PowerSeries.coeff 8 (weingartUnitSeries ℚ) = 2497 / 14175 ∧
    PowerSeries.coeff 10 (weingartUnitSeries ℚ) = -14797 / 93555 ∧
    PowerSeries.coeff 12 (weingartUnitSeries ℚ) = 92427157 / 638512875 ∧
    PowerSeries.coeff 14 (weingartUnitSeries ℚ) = -36740617 / 273648375 := by
  rcases m_coeffs with ⟨_, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩
  have hw0 : PowerSeries.coeff 0 (weingartUnitSeries ℚ) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_weingartUnitSeries]
  have r1 := coeff_weingartUnitSeries_even_rec (k := 1) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw0, hm1] at r1
  have hw1 : PowerSeries.coeff 2 (weingartUnitSeries ℚ) = -1 / 3 := by linarith
  have r2 := coeff_weingartUnitSeries_even_rec (k := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw0, hw1, hm1, hm2] at r2
  have hw2 : PowerSeries.coeff 4 (weingartUnitSeries ℚ) = 11 / 45 := by linarith
  have r3 := coeff_weingartUnitSeries_even_rec (k := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw0, hw1, hw2, hm1, hm2,
    hm3] at r3
  have hw3 : PowerSeries.coeff 6 (weingartUnitSeries ℚ) = -191 / 945 := by linarith
  have r4 := coeff_weingartUnitSeries_even_rec (k := 4) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw0, hw1, hw2, hw3, hm1, hm2,
    hm3, hm4] at r4
  have hw4 : PowerSeries.coeff 8 (weingartUnitSeries ℚ) = 2497 / 14175 := by linarith
  have r5 := coeff_weingartUnitSeries_even_rec (k := 5) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw0, hw1, hw2, hw3, hw4, hm1,
    hm2, hm3, hm4, hm5] at r5
  have hw5 : PowerSeries.coeff 10 (weingartUnitSeries ℚ) = -14797 / 93555 := by linarith
  have r6 := coeff_weingartUnitSeries_even_rec (k := 6) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw0, hw1, hw2, hw3, hw4, hw5,
    hm1, hm2, hm3, hm4, hm5, hm6] at r6
  have hw6 : PowerSeries.coeff 12 (weingartUnitSeries ℚ) = 92427157 / 638512875 := by linarith
  have r7 := coeff_weingartUnitSeries_even_rec (k := 7) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw0, hw1, hw2, hw3, hw4, hw5,
    hw6, hm1, hm2, hm3, hm4, hm5, hm6, hm7] at r7
  exact ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, by linarith⟩

private lemma norlundD_eq_factorial_mul_coeff_weingart (n : ℕ) :
    norlundD n n = (n.factorial : ℚ) * PowerSeries.coeff n (weingartUnitSeries ℚ) := by
  rw [coeff_weingartUnitSeries ℚ n, Algebra.algebraMap_self, RingHom.id_apply,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma aeval_higherOrderBernoulli_nat_eq_norlundD {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) :
    Polynomial.aeval (k : R) (Polynomial.higherOrderBernoulli (2 * k) (2 * k)) =
      algebraMap ℚ R ((2 : ℚ)⁻¹ ^ (2 * k) * norlundD (2 * k) (2 * k)) := by
  have hk : ((2 * k : ℕ) : ℚ) / 2 = (k : ℚ) := by push_cast; ring
  have h := higherOrderBernoulli_half_eq_norlundD (2 * k)
  rw [hk] at h
  rw [← map_natCast (algebraMap ℚ R) k, Polynomial.aeval_algebraMap_apply, h]

/-- Exact evaluation $D_2^{(2)} = -\frac{2}{3}$. -/
@[simp, grind =] theorem norlundD_two_two : norlundD 2 2 = -2 / 3 := by
  rw [norlundD_eq_factorial_mul_coeff_weingart 2, w_coeffs.2.1]; norm_num [Nat.factorial]

/-- Exact evaluation $D_4^{(4)} = \frac{88}{15}$. -/
@[simp, grind =] theorem norlundD_four_four : norlundD 4 4 = 88 / 15 := by
  rw [norlundD_eq_factorial_mul_coeff_weingart 4, w_coeffs.2.2.1]; norm_num [Nat.factorial]

/-- Exact evaluation $D_6^{(6)} = -\frac{3056}{21}$. -/
@[simp, grind =] theorem norlundD_six_six : norlundD 6 6 = -3056 / 21 := by
  rw [norlundD_eq_factorial_mul_coeff_weingart 6, w_coeffs.2.2.2.1]; norm_num [Nat.factorial]

/-- Exact evaluation $D_8^{(8)} = \frac{319616}{45}$. -/
@[simp, grind =] theorem norlundD_eight_eight : norlundD 8 8 = 319616 / 45 := by
  rw [norlundD_eq_factorial_mul_coeff_weingart 8, w_coeffs.2.2.2.2.1]; norm_num [Nat.factorial]

/-- Exact evaluation $D_{10}^{(10)} = -\frac{18940160}{33}$. -/
@[simp, grind =] theorem norlundD_ten_ten : norlundD 10 10 = -18940160 / 33 := by
  rw [norlundD_eq_factorial_mul_coeff_weingart 10, w_coeffs.2.2.2.2.2.1]; norm_num [Nat.factorial]

/-- Exact evaluation $D_{12}^{(12)} = \frac{94645408768}{1365}$. -/
@[simp, grind =] theorem norlundD_twelve_twelve : norlundD 12 12 = 94645408768 / 1365 := by
  rw [norlundD_eq_factorial_mul_coeff_weingart 12, w_coeffs.2.2.2.2.2.2.1]; norm_num [Nat.factorial]

/-- Exact evaluation $D_{14}^{(14)} = -\frac{526713485312}{45}$. -/
@[simp, grind =] theorem norlundD_fourteen_fourteen : norlundD 14 14 = -526713485312 / 45 := by
  rw [norlundD_eq_factorial_mul_coeff_weingart 14, w_coeffs.2.2.2.2.2.2.2]; norm_num [Nat.factorial]

/-- Exact midpoint evaluation $B_2^{(2)}(2 / 2) = -\frac{1}{6}$. -/
theorem aeval_higherOrderBernoulli_half_two :
    Polynomial.aeval ((2 : ℚ) / 2) (Polynomial.higherOrderBernoulli 2 2) = -1 / 6 := by
  have h := higherOrderBernoulli_half_eq_norlundD 2; rw [norlundD_two_two] at h; linarith

/-- Exact midpoint evaluation $B_4^{(4)}(4 / 2) = \frac{11}{30}$. -/
theorem aeval_higherOrderBernoulli_half_four :
    Polynomial.aeval ((4 : ℚ) / 2) (Polynomial.higherOrderBernoulli 4 4) = 11 / 30 := by
  have h := higherOrderBernoulli_half_eq_norlundD 4; rw [norlundD_four_four] at h; linarith

/-- Exact midpoint evaluation $B_6^{(6)}(6 / 2) = -\frac{191}{84}$. -/
theorem aeval_higherOrderBernoulli_half_six :
    Polynomial.aeval ((6 : ℚ) / 2) (Polynomial.higherOrderBernoulli 6 6) = -191 / 84 := by
  have h := higherOrderBernoulli_half_eq_norlundD 6; rw [norlundD_six_six] at h; linarith

/-- Exact midpoint evaluation $B_8^{(8)}(8 / 2) = \frac{2497}{90}$. -/
theorem aeval_higherOrderBernoulli_half_eight :
    Polynomial.aeval ((8 : ℚ) / 2) (Polynomial.higherOrderBernoulli 8 8) = 2497 / 90 := by
  have h := higherOrderBernoulli_half_eq_norlundD 8; rw [norlundD_eight_eight] at h; linarith

/-- Exact midpoint evaluation $B_{10}^{(10)}(10 / 2) = -\frac{73985}{132}$. -/
theorem aeval_higherOrderBernoulli_half_ten :
    Polynomial.aeval ((10 : ℚ) / 2) (Polynomial.higherOrderBernoulli 10 10) = -73985 / 132 := by
  have h := higherOrderBernoulli_half_eq_norlundD 10; rw [norlundD_ten_ten] at h; linarith

/-- Exact midpoint evaluation $B_{12}^{(12)}(12 / 2) = \frac{92427157}{5460}$. -/
theorem aeval_higherOrderBernoulli_half_twelve :
    Polynomial.aeval ((12 : ℚ) / 2) (Polynomial.higherOrderBernoulli 12 12) = 92427157 / 5460 := by
  have h := higherOrderBernoulli_half_eq_norlundD 12; rw [norlundD_twelve_twelve] at h; linarith

/-- Exact midpoint evaluation $B_{14}^{(14)}(14 / 2) = -\frac{257184319}{360}$. -/
theorem aeval_higherOrderBernoulli_half_fourteen :
    Polynomial.aeval ((14 : ℚ) / 2) (Polynomial.higherOrderBernoulli 14 14) = -257184319 / 360 := by
  have h := higherOrderBernoulli_half_eq_norlundD 14; rw [norlundD_fourteen_fourteen] at h; linarith

/-- Reduced midpoint evaluation $B_2^{(2)}(1) = -\frac{1}{6}$ over any $\mathbb{Q}$-algebra $R$. -/
@[simp, grind =] theorem aeval_higherOrderBernoulli_two_one {R : Type*} [CommRing R]
    [Algebra ℚ R] : Polynomial.aeval (1 : R) (Polynomial.higherOrderBernoulli 2 2) =
      algebraMap ℚ R (-1 / 6) := by
  have h := aeval_higherOrderBernoulli_nat_eq_norlundD (R := R) 1
  norm_num [norlundD_two_two] at h ⊢; exact h

/-- Reduced midpoint evaluation $B_4^{(4)}(2) = \frac{11}{30}$ over any $\mathbb{Q}$-algebra $R$. -/
@[simp, grind =] theorem aeval_higherOrderBernoulli_four_two {R : Type*} [CommRing R]
    [Algebra ℚ R] : Polynomial.aeval (2 : R) (Polynomial.higherOrderBernoulli 4 4) =
      algebraMap ℚ R (11 / 30) := by
  have h := aeval_higherOrderBernoulli_nat_eq_norlundD (R := R) 2
  norm_num [norlundD_four_four] at h ⊢; exact h

/-- Reduced midpoint evaluation $B_6^{(6)}(3) = -\frac{191}{84}$ over any $\mathbb{Q}$-algebra $R$.
-/
@[simp, grind =] theorem aeval_higherOrderBernoulli_six_three {R : Type*} [CommRing R]
    [Algebra ℚ R] : Polynomial.aeval (3 : R) (Polynomial.higherOrderBernoulli 6 6) =
      algebraMap ℚ R (-191 / 84) := by
  have h := aeval_higherOrderBernoulli_nat_eq_norlundD (R := R) 3
  norm_num [norlundD_six_six] at h ⊢; exact h

/-- Reduced midpoint evaluation $B_8^{(8)}(4) = \frac{2497}{90}$ over any $\mathbb{Q}$-algebra $R$.
-/
@[simp, grind =] theorem aeval_higherOrderBernoulli_eight_four {R : Type*} [CommRing R]
    [Algebra ℚ R] : Polynomial.aeval (4 : R) (Polynomial.higherOrderBernoulli 8 8) =
      algebraMap ℚ R (2497 / 90) := by
  have h := aeval_higherOrderBernoulli_nat_eq_norlundD (R := R) 4
  norm_num [norlundD_eight_eight] at h ⊢; exact h

/-- Reduced midpoint evaluation $B_{10}^{(10)}(5) = -\frac{73985}{132}$ over any
$\mathbb{Q}$-algebra $R$. -/
@[simp, grind =] theorem aeval_higherOrderBernoulli_ten_five {R : Type*} [CommRing R]
    [Algebra ℚ R] : Polynomial.aeval (5 : R) (Polynomial.higherOrderBernoulli 10 10) =
      algebraMap ℚ R (-73985 / 132) := by
  have h := aeval_higherOrderBernoulli_nat_eq_norlundD (R := R) 5
  norm_num [norlundD_ten_ten] at h ⊢; exact h

/-- Reduced midpoint evaluation $B_{12}^{(12)}(6) = \frac{92427157}{5460}$ over any
$\mathbb{Q}$-algebra $R$. -/
@[simp, grind =] theorem aeval_higherOrderBernoulli_twelve_six {R : Type*} [CommRing R]
    [Algebra ℚ R] : Polynomial.aeval (6 : R) (Polynomial.higherOrderBernoulli 12 12) =
      algebraMap ℚ R (92427157 / 5460) := by
  have h := aeval_higherOrderBernoulli_nat_eq_norlundD (R := R) 6
  norm_num [norlundD_twelve_twelve] at h ⊢; exact h

/-- Reduced midpoint evaluation $B_{14}^{(14)}(7) = -\frac{257184319}{360}$ over any
$\mathbb{Q}$-algebra $R$. -/
@[simp, grind =] theorem aeval_higherOrderBernoulli_fourteen_seven {R : Type*} [CommRing R]
    [Algebra ℚ R] : Polynomial.aeval (7 : R) (Polynomial.higherOrderBernoulli 14 14) =
      algebraMap ℚ R (-257184319 / 360) := by
  have h := aeval_higherOrderBernoulli_nat_eq_norlundD (R := R) 7
  norm_num [norlundD_fourteen_fourteen] at h ⊢; exact h

/-- Benchmark Berger-sphere $\eta$-coefficient for $\mathbb{S}^3$. -/
theorem etaCoeff_norlundD_two :
    1 / ((2 : ℚ) ^ (2 - 1) * (Nat.factorial 2 : ℚ)) * norlundD 2 2 = -1 / 6 := by
  rw [norlundD_two_two]; norm_num [Nat.factorial]

/-- Benchmark Berger-sphere $\eta$-coefficient for $\mathbb{S}^7$. -/
theorem etaCoeff_norlundD_four :
    1 / ((2 : ℚ) ^ (4 - 1) * (Nat.factorial 4 : ℚ)) * norlundD 4 4 = 11 / 360 := by
  rw [norlundD_four_four]; norm_num [Nat.factorial]

/-- Benchmark Berger-sphere $\eta$-coefficient for $\mathbb{S}^{11}$. -/
theorem etaCoeff_norlundD_six :
    1 / ((2 : ℚ) ^ (6 - 1) * (Nat.factorial 6 : ℚ)) * norlundD 6 6 = -191 / 30240 := by
  rw [norlundD_six_six]; norm_num [Nat.factorial]

/-- Benchmark Berger-sphere $\eta$-coefficient for $\mathbb{S}^{15}$. -/
theorem etaCoeff_norlundD_eight :
    1 / ((2 : ℚ) ^ (8 - 1) * (Nat.factorial 8 : ℚ)) * norlundD 8 8 = 2497 / 1814400 := by
  rw [norlundD_eight_eight]; norm_num [Nat.factorial]

/-- Benchmark Berger-sphere $\eta$-coefficient for $\mathbb{S}^{19}$. -/
theorem etaCoeff_norlundD_ten :
    1 / ((2 : ℚ) ^ (10 - 1) * (Nat.factorial 10 : ℚ)) * norlundD 10 10 = -14797 / 47900160 := by
  rw [norlundD_ten_ten]; norm_num [Nat.factorial]

/-- Benchmark Berger-sphere $\eta$-coefficient for $\mathbb{S}^{23}$. -/
theorem etaCoeff_norlundD_twelve :
    1 / ((2 : ℚ) ^ (12 - 1) * (Nat.factorial 12 : ℚ)) * norlundD 12 12 =
      92427157 / 1307674368000 := by
  rw [norlundD_twelve_twelve]; norm_num [Nat.factorial]

/-- Benchmark Berger-sphere $\eta$-coefficient for $\mathbb{S}^{27}$. -/
theorem etaCoeff_norlundD_fourteen :
    1 / ((2 : ℚ) ^ (14 - 1) * (Nat.factorial 14 : ℚ)) * norlundD 14 14 =
      -36740617 / 2241727488000 := by
  rw [norlundD_fourteen_fourteen]; norm_num [Nat.factorial]

/-- Concrete witness at $n = 2$ showing that the prefactor $\frac{4}{n!}$ in place of
$\frac{2}{n!}$ differs from $\frac{1}{2^{n - 1} n!} D_n^{(n)}$. -/
theorem four_div_factorial_mul_higherOrderBernoulli_half_two_ne :
    (4 : ℚ) / (Nat.factorial 2 : ℚ) *
        Polynomial.aeval ((2 : ℚ) / 2) (Polynomial.higherOrderBernoulli 2 2) ≠
      1 / ((2 : ℚ) ^ (2 - 1) * (Nat.factorial 2 : ℚ)) * norlundD 2 2 := by
  rw [aeval_higherOrderBernoulli_half_two, etaCoeff_norlundD_two]; norm_num [Nat.factorial]

end BenchmarkEvaluations

end Papers.arxiv_2307_03100
