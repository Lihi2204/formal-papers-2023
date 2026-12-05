module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kobayashi, "Applications of
   Ramanujan's work on Eisenstein series", arXiv:2304.13978 (v1),
   https://arxiv.org/abs/2304.13978. Original paper copyright (c) 2023 Masato Kobayashi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2304_13978.HahnEisenstein
public import Papers.arxiv_2304_13978.RamanujanQuotients

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import PaperLib.NumberTheory.QSeries.ThetaProduct
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Quotient Identities for Unsigned Triangular and Pentagonal Series

This module formalizes Section 2.3 and the first half of Section 2.4 (up to the mixed-series
corollary following Theorem `\label{t4}`) of Masato Kobayashi, *Applications of Ramanujan's work
on Eisenstein series* (`main.tex`, `arXiv:2304.13978v1`), under
standard Lean axioms:

1. **Weighted-homogeneous polynomials in $\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R}$**:
   the canonical weight vector `hahnWeights = ![2, 2, 4, 6]`, evaluation map `evalHahnPEQR`,
   polynomial differential operator representing $8 q \frac{d}{dq}$ on
   $\mathbb{Z}[\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R}]$, and conversion to explicit
   quadruple-indexed finite sums over `hahnWeightQuadruples`.
2. **Unsigned triangular quotients (Section 2.3, Theorem `\label{t3}`)**: unit-disc nonvanishing
   of $\psi_0(q)$, the logarithmic-derivative identity $1 + 8 q \psi_0'(q) / \psi_0(q) =
   \mathcal{P}(q)$, explicit formulas for $\psi_2 / \psi_0$, $\psi_4 / \psi_0$, and
   $\psi_6 / \psi_0$, and the general weighted-homogeneous integer polynomial representation of
   $\psi_{2n} / \psi_0$ for all $n \ge 0$.
3. **Section 2.3 Remark and L1638 discrepancy**: the exact formula for $\psi_8 / \psi_0$, concrete
   non-equality with the naive $T_8 / T_0$ substitution
   $105\mathcal{P}^4 - 420\mathcal{P}^2\mathcal{Q} + 448\mathcal{P}\mathcal{R} - 132\mathcal{Q}^2$
   and with $8 q \mathcal{R}' \neq 12(\mathcal{P}\mathcal{R} - \mathcal{Q}^2)$, the repaired
   differential equation $8 q \mathcal{Q}' = 8(\mathcal{P}\mathcal{Q} - \mathcal{R})$ for line
   1638, and a unit-disc counterexample to the misprint
   $8 q \mathcal{E}' = 8(\mathcal{P}\mathcal{Q} - \mathcal{R})$.
4. **Unsigned pentagonal quotients and mixed corollary (Section 2.4, Fact `\label{f1}` and Theorem
   `\label{t4}`)**: Fact `\label{f1}` ($\varepsilon_1(q) = \varphi(-q)^2 f(-q, -q^2)$), infinite
   product representations and nonvanishing of $\varepsilon_1(q)$, logarithmic derivative of
   $\varepsilon_1(q)$ (both divisor-sum and $3(P - 1) - 2(\mathcal{E} - 1)$ forms), explicit
   formulas for $\varepsilon_3 / \varepsilon_1$ and $\varepsilon_5 / \varepsilon_1$, the general
   weighted-homogeneous integer polynomial theorem for $\varepsilon_{2n+1} / \varepsilon_1$, and
   the mixed identities relating $\psi_0, \psi_2, \varepsilon_1, \varepsilon_3, T_0, T_2, F_0$,
   and $F_2$.

## Main declarations

* `Papers.«arxiv-2304.13978».hahnWeights`, `Papers.«arxiv-2304.13978».evalHahnPEQR`,
  `Papers.«arxiv-2304.13978».hahnWeightQuadruples`.
* `Papers.«arxiv-2304.13978».unsignedPsi_zero_ne_zero`,
  `Papers.«arxiv-2304.13978».one_add_eight_mul_q_mul_deriv_unsignedPsi_zero_div`,
  `Papers.«arxiv-2304.13978».unsignedPsi_div_zero_identities`,
  `Papers.«arxiv-2304.13978».exists_isWeightedHomogeneous_unsignedPsi_div_zero`,
  `Papers.«arxiv-2304.13978».exists_quadruple_sum_unsignedPsi_div_zero`.
* `Papers.«arxiv-2304.13978».unsignedPsi_eight_div_zero`,
  `Papers.«arxiv-2304.13978».unsignedPsi_eight_div_zero_ne_naive`,
  `Papers.«arxiv-2304.13978».eight_mul_q_mul_deriv_hahnQ`,
  `Papers.«arxiv-2304.13978».eight_mul_q_mul_deriv_hahnE_ne_counterexample`.
* `Papers.«arxiv-2304.13978».unsignedPentagonal_one_eq_thetaPhi_neg_sq_mul`,
  `Papers.«arxiv-2304.13978».unsignedPentagonal_one_eq_tprod`,
  `Papers.«arxiv-2304.13978».unsignedPentagonal_one_ne_zero`,
  `Papers.«arxiv-2304.13978».twentyfour_mul_q_mul_deriv_unsignedPentagonal_one_div`,
  `Papers.«arxiv-2304.13978».unsignedPentagonal_div_one_identities`,
  `Papers.«arxiv-2304.13978».exists_isWeightedHomogeneous_unsignedPentagonal_div_one`,
  `Papers.«arxiv-2304.13978».exists_quadruple_sum_unsignedPentagonal_div_one`,
  `Papers.«arxiv-2304.13978».mixed_series_identities`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.13978v1`):

* Section 2.3 Theorem (`\label{t3}`, lines 1555–1621): `unsignedPsi_zero_ne_zero`,
  `one_add_eight_mul_q_mul_deriv_unsignedPsi_zero_div`, `unsignedPsi_two_div_zero`,
  `unsignedPsi_four_div_zero`, `unsignedPsi_six_div_zero`, `unsignedPsi_div_zero_identities`,
  `exists_isWeightedHomogeneous_unsignedPsi_div_zero`,
  `exists_quadruple_sum_unsignedPsi_div_zero`.
* Section 2.3 Remark (lines 1622–1653): `eight_mul_q_mul_deriv_hahnP`,
  `eight_mul_q_mul_deriv_hahnQ`, `unsignedPsi_eight_div_zero`,
  `unsignedPsi_eight_div_zero_ne_naive`, `eight_mul_q_mul_deriv_hahnR_ne_twelve_mul`,
  `eight_mul_q_mul_deriv_hahnE_ne_counterexample`.
* Section 2.4 Fact (`\label{f1}`, lines 1679–1705):
  `unsignedPentagonal_one_eq_thetaPhi_neg_sq_mul`, `unsignedPentagonal_one_eq_qPochhammerInf`,
  `unsignedPentagonal_one_eq_tprod`, `unsignedPentagonal_one_ne_zero`,
  `twentyfour_mul_q_mul_deriv_unsignedPentagonal_one_div_eq_tsum`,
  `twentyfour_mul_q_mul_deriv_unsignedPentagonal_one_div`,
  `unsignedPentagonal_three_div_one_eq_ramanujanP_hahnE`.
* Section 2.4 Theorem (`\label{t4}`, lines 1767–1804): `unsignedPentagonal_three_div_one`,
  `unsignedPentagonal_five_div_one`, `unsignedPentagonal_div_one_identities`,
  `exists_isWeightedHomogeneous_unsignedPentagonal_div_one`,
  `exists_quadruple_sum_unsignedPentagonal_div_one`.
* Section 2.4 Corollary (lines 1806–1825):
  `four_mul_unsignedPsi_zero_mul_unsignedPentagonal_one_mul_ramanujanT_one`,
  `four_mul_unsignedPsi_zero_mul_unsignedPentagonal_one_mul_triangularWeightedSeries_two`,
  `mixed_series_identities`.

## Formalization notes

* Section 2.3 Remark (`main.tex` line 1638): the displayed comparison writes
  $8 q \mathcal{E}' = 8(\mathcal{P}\mathcal{Q} - \mathcal{R})$ where $8 q \mathcal{Q}' =
  8(\mathcal{P}\mathcal{Q} - \mathcal{R})$ is intended (`eight_mul_q_mul_deriv_hahnQ`). The
  literal equation $8 q \mathcal{E}' = 8(\mathcal{P}\mathcal{Q} - \mathcal{R})$ fails on the open
  unit disc (`eight_mul_q_mul_deriv_hahnE_ne_counterexample`), while
  $8 q \mathcal{E}' = 4(\mathcal{E}\mathcal{P} - \mathcal{Q})$ (`eight_mul_q_mul_deriv_hahnE`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13978

open Filter Metric ModularForm MvPolynomial QSeries
open scoped Topology

/-! ### 1. Weighted-Homogeneous Polynomial Evaluation and Differential Operator on
$\mathbb{Z}[\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R}]$ -/

/-- Canonical modular weight vector `(2, 2, 4, 6)` for Hahn's series
`(\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R})`. -/
def hahnWeights : Fin 4 → ℕ := ![2, 2, 4, 6]

/-- Explicit defining formula for `hahnWeights`. -/
theorem hahnWeights_def : hahnWeights = ![2, 2, 4, 6] := by rfl

@[simp, grind =]
theorem hahnWeights_zero : hahnWeights 0 = 2 := by rw [hahnWeights_def]; rfl

@[simp, grind =]
theorem hahnWeights_one : hahnWeights 1 = 2 := by rw [hahnWeights_def]; rfl

@[simp, grind =]
theorem hahnWeights_two : hahnWeights 2 = 4 := by rw [hahnWeights_def]; rfl

@[simp, grind =]
theorem hahnWeights_three : hahnWeights 3 = 6 := by rw [hahnWeights_def]; rfl

/-- Evaluation of a four-variable polynomial `F` at
`(\mathcal{P}(q), \mathcal{E}(q), \mathcal{Q}(q), \mathcal{R}(q))`. -/
def evalHahnPEQR {R : Type*} [CommRing R] [Algebra R ℂ]
    (F : MvPolynomial (Fin 4) R) (q : ℂ) : ℂ :=
  MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q] F

/-- Explicit defining formula for `evalHahnPEQR`. -/
theorem evalHahnPEQR_def {R : Type*} [CommRing R] [Algebra R ℂ]
    (F : MvPolynomial (Fin 4) R) (q : ℂ) :
    evalHahnPEQR F q = MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q] F := by rfl

@[simp, grind =]
theorem evalHahnPEQR_X_zero {R : Type*} [CommRing R] [Algebra R ℂ] (q : ℂ) :
    evalHahnPEQR (X 0 : MvPolynomial (Fin 4) R) q = hahnP q := by
  rw [evalHahnPEQR_def, aeval_X]; rfl

@[simp, grind =]
theorem evalHahnPEQR_X_one {R : Type*} [CommRing R] [Algebra R ℂ] (q : ℂ) :
    evalHahnPEQR (X 1 : MvPolynomial (Fin 4) R) q = hahnE q := by
  rw [evalHahnPEQR_def, aeval_X]; rfl

@[simp, grind =]
theorem evalHahnPEQR_X_two {R : Type*} [CommRing R] [Algebra R ℂ] (q : ℂ) :
    evalHahnPEQR (X 2 : MvPolynomial (Fin 4) R) q = hahnQ q := by
  rw [evalHahnPEQR_def, aeval_X]; rfl

@[simp, grind =]
theorem evalHahnPEQR_X_three {R : Type*} [CommRing R] [Algebra R ℂ] (q : ℂ) :
    evalHahnPEQR (X 3 : MvPolynomial (Fin 4) R) q = hahnR q := by
  rw [evalHahnPEQR_def, aeval_X]; rfl

@[simp, grind =]
theorem evalHahnPEQR_C {R : Type*} [CommRing R] [Algebra R ℂ] (r : R) (q : ℂ) :
    evalHahnPEQR (C r : MvPolynomial (Fin 4) R) q = algebraMap R ℂ r := by
  rw [evalHahnPEQR_def, aeval_C]

@[simp, grind =]
theorem evalHahnPEQR_zero {R : Type*} [CommRing R] [Algebra R ℂ] (q : ℂ) :
    evalHahnPEQR (0 : MvPolynomial (Fin 4) R) q = 0 := by
  rw [evalHahnPEQR_def, map_zero]

@[simp, grind =]
theorem evalHahnPEQR_one {R : Type*} [CommRing R] [Algebra R ℂ] (q : ℂ) :
    evalHahnPEQR (1 : MvPolynomial (Fin 4) R) q = 1 := by
  rw [evalHahnPEQR_def, map_one]

@[simp]
theorem evalHahnPEQR_ofNat {R : Type*} [CommRing R] [Algebra R ℂ]
    (n : ℕ) [n.AtLeastTwo] (q : ℂ) :
    evalHahnPEQR (no_index (OfNat.ofNat n) : MvPolynomial (Fin 4) R) q = OfNat.ofNat n := by
  rw [evalHahnPEQR_def, map_ofNat]

@[simp, grind =]
theorem evalHahnPEQR_add {R : Type*} [CommRing R] [Algebra R ℂ]
    (F G : MvPolynomial (Fin 4) R) (q : ℂ) :
    evalHahnPEQR (F + G) q = evalHahnPEQR F q + evalHahnPEQR G q := by
  rw [evalHahnPEQR_def, evalHahnPEQR_def, evalHahnPEQR_def, map_add]

@[simp, grind =]
theorem evalHahnPEQR_sub {R : Type*} [CommRing R] [Algebra R ℂ]
    (F G : MvPolynomial (Fin 4) R) (q : ℂ) :
    evalHahnPEQR (F - G) q = evalHahnPEQR F q - evalHahnPEQR G q := by
  rw [evalHahnPEQR_def, evalHahnPEQR_def, evalHahnPEQR_def, map_sub]

@[simp, grind =]
theorem evalHahnPEQR_neg {R : Type*} [CommRing R] [Algebra R ℂ]
    (F : MvPolynomial (Fin 4) R) (q : ℂ) :
    evalHahnPEQR (-F) q = -evalHahnPEQR F q := by
  rw [evalHahnPEQR_def, evalHahnPEQR_def, map_neg]

@[simp, grind =]
theorem evalHahnPEQR_mul {R : Type*} [CommRing R] [Algebra R ℂ]
    (F G : MvPolynomial (Fin 4) R) (q : ℂ) :
    evalHahnPEQR (F * G) q = evalHahnPEQR F q * evalHahnPEQR G q := by
  rw [evalHahnPEQR_def, evalHahnPEQR_def, evalHahnPEQR_def, map_mul]

@[simp, grind =]
theorem evalHahnPEQR_pow {R : Type*} [CommRing R] [Algebra R ℂ]
    (F : MvPolynomial (Fin 4) R) (m : ℕ) (q : ℂ) :
    evalHahnPEQR (F ^ m) q = evalHahnPEQR F q ^ m := by
  rw [evalHahnPEQR_def, evalHahnPEQR_def, map_pow]

/-- Finite set of non-negative integer exponent quadruples `(i, j, k, l)` satisfying
`2 * i + 2 * j + 4 * k + 6 * l = m`. -/
def hahnWeightQuadruples (m : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Iic m ×ˢ (Finset.Iic m ×ˢ (Finset.Iic m ×ˢ Finset.Iic m))).filter
    fun ⟨i, j, k, l⟩ ↦ 2 * i + 2 * j + 4 * k + 6 * l = m

/-- Explicit defining formula for `hahnWeightQuadruples`. -/
theorem hahnWeightQuadruples_def (m : ℕ) :
    hahnWeightQuadruples m =
      (Finset.Iic m ×ˢ (Finset.Iic m ×ˢ (Finset.Iic m ×ˢ Finset.Iic m))).filter
        fun ⟨i, j, k, l⟩ ↦ 2 * i + 2 * j + 4 * k + 6 * l = m := by rfl

@[simp, grind =]
theorem mem_hahnWeightQuadruples {m : ℕ} {p : ℕ × ℕ × ℕ × ℕ} :
    p ∈ hahnWeightQuadruples m ↔
      2 * p.1 + 2 * p.2.1 + 4 * p.2.2.1 + 6 * p.2.2.2 = m := by
  rcases p with ⟨i, j, k, l⟩
  rw [hahnWeightQuadruples_def, Finset.mem_filter]
  simp only [Finset.mem_product, Finset.mem_Iic]
  omega

/-- Scaled Hahn differential equation $8 q \mathcal{P}'(q) = 2(\mathcal{P}(q)^2 - \mathcal{Q}(q))$
on $\lVert q \rVert < 1$. -/
theorem eight_mul_q_mul_deriv_hahnP {q : ℂ} (hq : ‖q‖ < 1) :
    8 * q * deriv hahnP q = 2 * (hahnP q ^ 2 - hahnQ q) := by
  linear_combination 8 * mul_deriv_hahnP hq

/-- Scaled Hahn differential equation
$8 q \mathcal{E}'(q) = 4(\mathcal{E}(q)\mathcal{P}(q) - \mathcal{Q}(q))$ on
$\lVert q \rVert < 1$. -/
theorem eight_mul_q_mul_deriv_hahnE {q : ℂ} (hq : ‖q‖ < 1) :
    8 * q * deriv hahnE q = 4 * (hahnE q * hahnP q - hahnQ q) := by
  linear_combination 8 * mul_deriv_hahnE hq

/-- Scaled Hahn differential equation
$8 q \mathcal{Q}'(q) = 8(\mathcal{P}(q)\mathcal{Q}(q) - \mathcal{R}(q))$ on
$\lVert q \rVert < 1$. -/
theorem eight_mul_q_mul_deriv_hahnQ {q : ℂ} (hq : ‖q‖ < 1) :
    8 * q * deriv hahnQ q = 8 * (hahnP q * hahnQ q - hahnR q) := by
  have hQ := mul_deriv_hahnQ hq
  have hR := hahnR_eq_hahnE_mul_hahnQ hq
  linear_combination 8 * hQ + 8 * hR

private lemma weight_hahnWeights_eq (t : Fin 4 →₀ ℕ) :
    Finsupp.weight hahnWeights t = 2 * t 0 + 2 * t 1 + 4 * t 2 + 6 * t 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℕ (hahnWeights i)),
    Fin.sum_univ_four, hahnWeights_zero, hahnWeights_one, hahnWeights_two, hahnWeights_three]
  simp only [smul_eq_mul]
  omega

private lemma weight_hahnWeights_single_one (i : Fin 4) :
    Finsupp.weight hahnWeights (Finsupp.single i 1) = hahnWeights i := by
  fin_cases i <;> simp [weight_hahnWeights_eq]

private def hahnDeriv8Coeff : Fin 4 → MvPolynomial (Fin 4) ℤ
  | 0 => C 2 * (X 0 ^ 2 - X 2)
  | 1 => C 4 * (X 1 * X 0 - X 2)
  | 2 => C 8 * (X 0 * X 2 - X 3)
  | 3 => C 12 * (X 0 * X 3) - C 4 * X 2 ^ 2 - C 8 * (X 1 * X 3)

private def hahnDeriv8 (F : MvPolynomial (Fin 4) ℤ) : MvPolynomial (Fin 4) ℤ :=
  ∑ i : Fin 4, hahnDeriv8Coeff i * MvPolynomial.pderiv i F

private lemma isWeightedHomogeneous_hahnDeriv8Coeff (i : Fin 4) :
    IsWeightedHomogeneous hahnWeights (hahnDeriv8Coeff i) (hahnWeights i + 2) := by
  have h0 : IsWeightedHomogeneous hahnWeights (X 0 : MvPolynomial (Fin 4) ℤ) 2 :=
    isWeightedHomogeneous_X ℤ hahnWeights 0
  have h1 : IsWeightedHomogeneous hahnWeights (X 1 : MvPolynomial (Fin 4) ℤ) 2 :=
    isWeightedHomogeneous_X ℤ hahnWeights 1
  have h2 : IsWeightedHomogeneous hahnWeights (X 2 : MvPolynomial (Fin 4) ℤ) 4 :=
    isWeightedHomogeneous_X ℤ hahnWeights 2
  have h3 : IsWeightedHomogeneous hahnWeights (X 3 : MvPolynomial (Fin 4) ℤ) 6 :=
    isWeightedHomogeneous_X ℤ hahnWeights 3
  fin_cases i
  · dsimp [hahnDeriv8Coeff]
    rw [hahnWeights_zero, sq]
    exact ((h0.mul h0).sub h2).C_mul 2
  · dsimp [hahnDeriv8Coeff]
    rw [hahnWeights_one]
    exact ((h1.mul h0).sub h2).C_mul 4
  · dsimp [hahnDeriv8Coeff]
    rw [hahnWeights_two]
    exact ((h0.mul h2).sub h3).C_mul 8
  · dsimp [hahnDeriv8Coeff]
    rw [hahnWeights_three, sq]
    have ha : IsWeightedHomogeneous hahnWeights (C 12 * (X 0 * X 3) : MvPolynomial (Fin 4) ℤ) 8 :=
      (h0.mul h3).C_mul 12
    have hb : IsWeightedHomogeneous hahnWeights (C 4 * (X 2 * X 2) : MvPolynomial (Fin 4) ℤ) 8 :=
      (h2.mul h2).C_mul 4
    have hc : IsWeightedHomogeneous hahnWeights (C 8 * (X 1 * X 3) : MvPolynomial (Fin 4) ℤ) 8 :=
      (h1.mul h3).C_mul 8
    exact (ha.sub hb).sub hc

private lemma isWeightedHomogeneous_hahnDeriv8_term {d : ℕ} {F : MvPolynomial (Fin 4) ℤ}
    (hF : IsWeightedHomogeneous hahnWeights F d) (i : Fin 4) :
    IsWeightedHomogeneous hahnWeights (hahnDeriv8Coeff i * MvPolynomial.pderiv i F) (d + 2) := by
  induction hF using IsWeightedHomogeneous.induction_on with
  | zero =>
    rw [map_zero, mul_zero]
    exact isWeightedHomogeneous_zero ℤ hahnWeights (d + 2)
  | add p q _ _ ihp ihq =>
    rw [map_add, mul_add]
    exact ihp.add ihq
  | monomial t r ht =>
    rw [MvPolynomial.pderiv_monomial]
    rcases eq_or_ne (t i) 0 with hti | hti
    · simp only [hti, Nat.cast_zero, mul_zero, monomial_zero, mul_zero]
      exact isWeightedHomogeneous_zero ℤ hahnWeights (d + 2)
    · have hle : Finsupp.single i 1 ≤ t :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hti)
      have hadd : (t - Finsupp.single i 1) + Finsupp.single i 1 = t :=
        tsub_add_cancel_of_le hle
      have hw : Finsupp.weight hahnWeights (t - Finsupp.single i 1) + hahnWeights i = d := by
        have hw1 := congrArg (Finsupp.weight hahnWeights) hadd
        rw [map_add, weight_hahnWeights_single_one] at hw1
        exact hw1.trans ht
      have hmon : IsWeightedHomogeneous hahnWeights
          (monomial (t - Finsupp.single i 1) (r * (t i : ℤ)))
          (Finsupp.weight hahnWeights (t - Finsupp.single i 1)) :=
        isWeightedHomogeneous_monomial hahnWeights _ _ rfl
      have hmul := (isWeightedHomogeneous_hahnDeriv8Coeff i).mul hmon
      rwa [show (hahnWeights i + 2) + Finsupp.weight hahnWeights (t - Finsupp.single i 1) =
        d + 2 by omega] at hmul

private lemma isWeightedHomogeneous_hahnDeriv8 {d : ℕ} {F : MvPolynomial (Fin 4) ℤ}
    (hF : IsWeightedHomogeneous hahnWeights F d) :
    IsWeightedHomogeneous hahnWeights (hahnDeriv8 F) (d + 2) :=
  IsWeightedHomogeneous.sum Finset.univ
    (fun i ↦ hahnDeriv8Coeff i * MvPolynomial.pderiv i F) (d + 2)
    fun i _ ↦ isWeightedHomogeneous_hahnDeriv8_term hF i

private lemma differentiableAt_evalHahnPEQR {R : Type*} [CommRing R] [Algebra R ℂ]
    (F : MvPolynomial (Fin 4) R) {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (evalHahnPEQR F) q := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [show evalHahnPEQR (C a) = fun _ ↦ algebraMap R ℂ a from funext (evalHahnPEQR_C a)]
    exact differentiableAt_const _
  | add p1 p2 ih1 ih2 =>
    rw [show evalHahnPEQR (p1 + p2) = fun w ↦ evalHahnPEQR p1 w + evalHahnPEQR p2 w from
      funext (evalHahnPEQR_add p1 p2)]
    exact ih1.fun_add ih2
  | mul_X p i ih =>
    rw [show evalHahnPEQR (p * X i) = fun w ↦ evalHahnPEQR p w * evalHahnPEQR (X i) w from
      funext (evalHahnPEQR_mul p (X i))]
    refine ih.fun_mul ?_
    fin_cases i <;> dsimp
    · rw [show evalHahnPEQR (X 0 : MvPolynomial (Fin 4) R) = hahnP from
        funext evalHahnPEQR_X_zero]
      exact differentiableAt_hahnP hq
    · rw [show evalHahnPEQR (X 1 : MvPolynomial (Fin 4) R) = hahnE from
        funext evalHahnPEQR_X_one]
      exact differentiableAt_hahnE hq
    · rw [show evalHahnPEQR (X 2 : MvPolynomial (Fin 4) R) = hahnQ from
        funext evalHahnPEQR_X_two]
      exact differentiableAt_hahnQ hq
    · rw [show evalHahnPEQR (X 3 : MvPolynomial (Fin 4) R) = hahnR from
        funext evalHahnPEQR_X_three]
      exact differentiableAt_hahnR hq

private lemma differentiableOn_evalHahnPEQR {R : Type*} [CommRing R] [Algebra R ℂ]
    (F : MvPolynomial (Fin 4) R) :
    DifferentiableOn ℂ (evalHahnPEQR F) (Metric.ball (0 : ℂ) 1) :=
  fun _ hq ↦ (differentiableAt_evalHahnPEQR F (mem_ball_zero_iff.mp hq)).differentiableWithinAt

private lemma hahnDeriv8_C (a : ℤ) : hahnDeriv8 (C a) = 0 := by
  simp [hahnDeriv8]

private lemma hahnDeriv8_add (F G : MvPolynomial (Fin 4) ℤ) :
    hahnDeriv8 (F + G) = hahnDeriv8 F + hahnDeriv8 G := by
  simp only [hahnDeriv8, map_add, mul_add, Finset.sum_add_distrib]

private lemma hahnDeriv8_mul (F G : MvPolynomial (Fin 4) ℤ) :
    hahnDeriv8 (F * G) = hahnDeriv8 F * G + F * hahnDeriv8 G := by
  simp only [hahnDeriv8, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hahnDeriv8_X (i : Fin 4) : hahnDeriv8 (X i) = hahnDeriv8Coeff i := by
  rw [hahnDeriv8, Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_X_self, mul_one]
  · intro j _ hji
    rw [MvPolynomial.pderiv_X_of_ne hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma eight_mul_q_mul_deriv_evalHahnPEQR (F : MvPolynomial (Fin 4) ℤ)
    {q : ℂ} (hq : ‖q‖ < 1) :
    8 * q * deriv (evalHahnPEQR F) q = evalHahnPEQR (hahnDeriv8 F) q := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [show evalHahnPEQR (C a) = fun _ ↦ algebraMap ℤ ℂ a from funext (evalHahnPEQR_C a),
      deriv_const, mul_zero, hahnDeriv8_C, evalHahnPEQR_zero]
  | add p1 p2 ih1 ih2 =>
    rw [show evalHahnPEQR (p1 + p2) = fun w ↦ evalHahnPEQR p1 w + evalHahnPEQR p2 w from
      funext (evalHahnPEQR_add p1 p2),
      deriv_fun_add (differentiableAt_evalHahnPEQR p1 hq) (differentiableAt_evalHahnPEQR p2 hq),
      mul_add, ih1, ih2, hahnDeriv8_add, evalHahnPEQR_add]
  | mul_X p i ih =>
    rw [show evalHahnPEQR (p * X i) = fun w ↦ evalHahnPEQR p w * evalHahnPEQR (X i) w from
      funext (evalHahnPEQR_mul p (X i)),
      deriv_fun_mul (differentiableAt_evalHahnPEQR p hq)
        (differentiableAt_evalHahnPEQR (X i) hq),
      hahnDeriv8_mul, hahnDeriv8_X, evalHahnPEQR_add, evalHahnPEQR_mul, evalHahnPEQR_mul]
    have hXi : 8 * q * deriv (evalHahnPEQR (X i : MvPolynomial (Fin 4) ℤ)) q =
        evalHahnPEQR (hahnDeriv8Coeff i) q := by
      fin_cases i <;> dsimp
      · rw [show evalHahnPEQR (X 0 : MvPolynomial (Fin 4) ℤ) = hahnP from
          funext evalHahnPEQR_X_zero, eight_mul_q_mul_deriv_hahnP hq]
        dsimp [hahnDeriv8Coeff]; simp
      · rw [show evalHahnPEQR (X 1 : MvPolynomial (Fin 4) ℤ) = hahnE from
          funext evalHahnPEQR_X_one, eight_mul_q_mul_deriv_hahnE hq]
        dsimp [hahnDeriv8Coeff]; simp
      · rw [show evalHahnPEQR (X 2 : MvPolynomial (Fin 4) ℤ) = hahnQ from
          funext evalHahnPEQR_X_two, eight_mul_q_mul_deriv_hahnQ hq]
        dsimp [hahnDeriv8Coeff]; simp
      · rw [show evalHahnPEQR (X 3 : MvPolynomial (Fin 4) ℤ) = hahnR from
          funext evalHahnPEQR_X_three, eight_mul_q_mul_deriv_hahnR hq]
        dsimp [hahnDeriv8Coeff]; simp; ring
    linear_combination
      evalHahnPEQR (X i : MvPolynomial (Fin 4) ℤ) q * ih + evalHahnPEQR p q * hXi

private def finsuppOfQuadruple (p : ℕ × ℕ × ℕ × ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![p.1, p.2.1, p.2.2.1, p.2.2.2]

private def quadrupleOfFinsupp (t : Fin 4 →₀ ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (t 0, t 1, t 2, t 3)

private lemma finsuppOfQuadruple_quadrupleOfFinsupp (t : Fin 4 →₀ ℕ) :
    finsuppOfQuadruple (quadrupleOfFinsupp t) = t := by
  ext i; fin_cases i <;> rfl

private lemma quadrupleOfFinsupp_finsuppOfQuadruple (p : ℕ × ℕ × ℕ × ℕ) :
    quadrupleOfFinsupp (finsuppOfQuadruple p) = p := by
  rcases p with ⟨i, j, k, l⟩; rfl

private lemma evalHahnPEQR_eq_quadruple_sum {m : ℕ} {F : MvPolynomial (Fin 4) ℤ}
    (hF : IsWeightedHomogeneous hahnWeights F m) (q : ℂ) :
    evalHahnPEQR F q =
      ∑ p ∈ hahnWeightQuadruples m,
        (F.coeff (finsuppOfQuadruple p) : ℂ) *
          hahnP q ^ p.1 * hahnE q ^ p.2.1 * hahnQ q ^ p.2.2.1 * hahnR q ^ p.2.2.2 := by
  classical
  have hterm : ∀ t : Fin 4 →₀ ℕ,
      MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q] (monomial t (F.coeff t)) =
        (F.coeff t : ℂ) * hahnP q ^ t 0 * hahnE q ^ t 1 * hahnQ q ^ t 2 * hahnR q ^ t 3 := by
    intro t
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]
    simp only [eq_intCast, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hlhs : evalHahnPEQR F q =
      ∑ t ∈ F.support,
        (F.coeff t : ℂ) * hahnP q ^ t 0 * hahnE q ^ t 1 * hahnQ q ^ t 2 * hahnR q ^ t 3 := by
    rw [evalHahnPEQR_def]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ hterm t
  rw [hlhs]
  have hinj : Function.Injective quadrupleOfFinsupp :=
    Function.LeftInverse.injective finsuppOfQuadruple_quadrupleOfFinsupp
  have hsub : F.support.image quadrupleOfFinsupp ⊆ hahnWeightQuadruples m := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    rw [mem_hahnWeightQuadruples]
    have hne : F.coeff t ≠ 0 := MvPolynomial.mem_support_iff.mp ht
    have hw : Finsupp.weight hahnWeights t = m := by
      by_contra hwm; exact hne (hF.coeff_eq_zero t hwm)
    dsimp [quadrupleOfFinsupp]
    rw [← weight_hahnWeights_eq t, hw]
  have hzero : ∀ p ∈ hahnWeightQuadruples m, p ∉ F.support.image quadrupleOfFinsupp →
      (F.coeff (finsuppOfQuadruple p) : ℂ) *
        hahnP q ^ p.1 * hahnE q ^ p.2.1 * hahnQ q ^ p.2.2.1 * hahnR q ^ p.2.2.2 = 0 := by
    intro p _ hpnot
    have hnot : finsuppOfQuadruple p ∉ F.support := fun hmem ↦
      hpnot (Finset.mem_image.mpr ⟨finsuppOfQuadruple p, hmem,
        quadrupleOfFinsupp_finsuppOfQuadruple p⟩)
    rw [MvPolynomial.notMem_support_iff.mp hnot]
    simp
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image fun a _ b _ hab ↦ hinj hab]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [finsuppOfQuadruple_quadrupleOfFinsupp]
  rfl

/-! ### 2. Unsigned Series on Triangular Numbers -/

private lemma norm_sq_lt_one' {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma differentiableAt_comp_sq' {F : ℂ → ℂ} {q : ℂ}
    (hF : DifferentiableAt ℂ F (q ^ 2)) :
    DifferentiableAt ℂ (fun w : ℂ ↦ F (w ^ 2)) q :=
  (HasDerivAt.comp (h₂ := F) (h := fun w : ℂ ↦ w ^ 2) q hF.hasDerivAt
    (hasDerivAt_pow 2 q)).differentiableAt

private lemma mul_deriv_comp_sq' {F : ℂ → ℂ} {q : ℂ} (hF : DifferentiableAt ℂ F (q ^ 2)) :
    q * deriv (fun w : ℂ ↦ F (w ^ 2)) q = 2 * (q ^ 2 * deriv F (q ^ 2)) := by
  have hd : HasDerivAt (F ∘ fun w : ℂ ↦ w ^ 2) (deriv F (q ^ 2) * (2 * q ^ (2 - 1))) q :=
    HasDerivAt.comp (h₂ := F) (h := fun w : ℂ ↦ w ^ 2) q hF.hasDerivAt (hasDerivAt_pow 2 q)
  have hdf : deriv (fun w : ℂ ↦ F (w ^ 2)) q = deriv F (q ^ 2) * (2 * q ^ (2 - 1)) := hd.deriv
  rw [hdf]; norm_num; ring

/-- Nonvanishing of $\psi_0(q)$ on the open unit disc $\lVert q \rVert < 1$. -/
theorem unsignedPsi_zero_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : unsignedPsi 0 q ≠ 0 := by
  rw [unsignedPsi_zero_eq_thetaPsi hq]
  exact thetaPsi_ne_zero hq

/-- Product bridge $T_0(q)\,\psi_0(q) = T_0(q^2)^2$ on $\lVert q \rVert < 1$. -/
theorem ramanujanT_zero_mul_unsignedPsi_zero {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanT 0 q * unsignedPsi 0 q = ramanujanT 0 (q ^ 2) ^ 2 := by
  rw [ramanujanT_zero_eq_qPochhammerInf hq, unsignedPsi_zero_eq_thetaPsi hq,
    ramanujanT_zero_eq_qPochhammerInf (norm_sq_lt_one' hq), qPochhammerInf_mul_thetaPsi hq]

/-- Base division-free identity $\psi_2(q) = \mathcal{P}(q)\,\psi_0(q)$ on
$\lVert q \rVert < 1$. -/
theorem unsignedPsi_two_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPsi 2 q = hahnP q * unsignedPsi 0 q := by
  have hq2 := norm_sq_lt_one' hq
  have hev : (fun w : ℂ ↦ ramanujanT 0 w * unsignedPsi 0 w) =ᶠ[𝓝 q]
      fun w : ℂ ↦ ramanujanT 0 (w ^ 2) ^ 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact ramanujanT_zero_mul_unsignedPsi_zero (mem_ball_zero_iff.mp hw)
  have hdT := differentiableAt_ramanujanT 0 hq
  have hdT2 := differentiableAt_ramanujanT 0 hq2
  have hdT2_comp := differentiableAt_comp_sq' hdT2
  have hdPsi := differentiableAt_unsignedPsi 0 hq
  have hder := hev.deriv_eq
  rw [deriv_fun_mul hdT hdPsi, deriv_fun_pow hdT2_comp 2] at hder
  norm_num at hder
  have hcomp := mul_deriv_comp_sq' hdT2
  have hrecT := twentyfour_mul_q_mul_deriv_ramanujanT 0 hq
  have hrecT2 := twentyfour_mul_q_mul_deriv_ramanujanT 0 hq2
  have hrecPsi := eight_mul_q_mul_deriv_unsignedPsi 0 hq
  rw [zero_add] at hrecT hrecT2 hrecPsi
  have hT1 := ramanujanT_one_eq_mul hq
  have hT1_2 := ramanujanT_one_eq_mul hq2
  have hprod := ramanujanT_zero_mul_unsignedPsi_zero hq
  have hP := hahnP_eq_ramanujanP hq
  have hrel_mul : ramanujanT 0 q * (unsignedPsi 2 q - hahnP q * unsignedPsi 0 q) = 0 := by
    linear_combination
      8 * q * hder + (16 * ramanujanT 0 (q ^ 2)) * hcomp -
      ramanujanT 0 q * hrecPsi +
      (-(1 / 3 : ℂ) * unsignedPsi 0 q) * hrecT +
      (-(1 / 3 : ℂ) * unsignedPsi 0 q) * hT1 +
      ((4 / 3 : ℂ) * ramanujanT 0 (q ^ 2)) * hrecT2 +
      ((4 / 3 : ℂ) * ramanujanT 0 (q ^ 2)) * hT1_2 -
      ((4 / 3 : ℂ) * (ramanujanP (q ^ 2) - 1)) * hprod -
      (ramanujanT 0 q * unsignedPsi 0 q) * hP
  exact sub_eq_zero.mp ((mul_eq_zero.mp hrel_mul).resolve_left (ramanujanT_zero_ne_zero hq))

/-- Logarithmic-derivative identity
$1 + 8 q \frac{\psi_0'(q)}{\psi_0(q)} = \mathcal{P}(q)$ on $\lVert q \rVert < 1$. -/
theorem one_add_eight_mul_q_mul_deriv_unsignedPsi_zero_div {q : ℂ} (hq : ‖q‖ < 1) :
    1 + 8 * q * deriv (unsignedPsi 0 : ℂ → ℂ) q / unsignedPsi 0 q = hahnP q := by
  have hrec := eight_mul_q_mul_deriv_unsignedPsi 0 hq
  rw [zero_add, unsignedPsi_two_eq_mul hq] at hrec
  have hne := unsignedPsi_zero_ne_zero hq
  field_simp [hne]
  linear_combination hrec

private lemma unsignedPsi_add_two_eq_of_eqOn {m : ℕ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hPsi : ∀ w : ℂ, ‖w‖ < 1 → unsignedPsi m w = g w * unsignedPsi 0 w)
    {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPsi (m + 2) q = (8 * q * deriv g q + g q * hahnP q) * unsignedPsi 0 q := by
  have hev : (unsignedPsi m : ℂ → ℂ) =ᶠ[𝓝 q] fun w ↦ g w * unsignedPsi 0 w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact hPsi w (mem_ball_zero_iff.mp hw)
  have hg_at := hg.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq))
  have hd : deriv (unsignedPsi m : ℂ → ℂ) q =
      deriv g q * unsignedPsi 0 q + g q * deriv (unsignedPsi 0 : ℂ → ℂ) q := by
    rw [hev.deriv_eq, deriv_fun_mul hg_at (differentiableAt_unsignedPsi 0 hq)]
  have hrec_m := eight_mul_q_mul_deriv_unsignedPsi m hq
  have hrec_0 := eight_mul_q_mul_deriv_unsignedPsi 0 hq
  rw [zero_add] at hrec_0; rw [hd] at hrec_m
  linear_combination -hrec_m + g q * hrec_0 + hPsi q hq + g q * unsignedPsi_two_eq_mul hq

/-- Division-free identity $\psi_4(q) = (3\mathcal{P}(q)^2 - 2\mathcal{Q}(q))\,\psi_0(q)$ on
$\lVert q \rVert < 1$. -/
theorem unsignedPsi_four_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPsi 4 q = (3 * hahnP q ^ 2 - 2 * hahnQ q) * unsignedPsi 0 q := by
  have hdiff : DifferentiableOn ℂ hahnP (Metric.ball (0 : ℂ) 1) := fun w hw ↦
    (differentiableAt_hahnP (mem_ball_zero_iff.mp hw)).differentiableWithinAt
  rw [unsignedPsi_add_two_eq_of_eqOn hdiff (fun _ hw ↦ unsignedPsi_two_eq_mul hw) hq]
  linear_combination unsignedPsi 0 q * eight_mul_q_mul_deriv_hahnP hq

/-- Division-free identity
$\psi_6(q) = (15\mathcal{P}(q)^3 - 30\mathcal{P}(q)\mathcal{Q}(q) + 16\mathcal{R}(q))\,\psi_0(q)$
on $\lVert q \rVert < 1$. -/
theorem unsignedPsi_six_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPsi 6 q =
      (15 * hahnP q ^ 3 - 30 * hahnP q * hahnQ q + 16 * hahnR q) * unsignedPsi 0 q := by
  let g : ℂ → ℂ := fun w ↦ 3 * hahnP w ^ 2 - 2 * hahnQ w
  have hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hP := differentiableAt_hahnP (mem_ball_zero_iff.mp hw)
    have hQ := differentiableAt_hahnQ (mem_ball_zero_iff.mp hw)
    exact (((hP.fun_pow 2).const_mul 3).fun_sub (hQ.const_mul 2)).differentiableWithinAt
  have hP := differentiableAt_hahnP hq
  have hQ := differentiableAt_hahnQ hq
  have hd : deriv g q = 6 * hahnP q * deriv hahnP q - 2 * deriv hahnQ q := by
    dsimp only [g]
    rw [deriv_fun_sub ((hP.fun_pow 2).const_mul 3) (hQ.const_mul 2),
      deriv_const_mul _ (hP.fun_pow 2), deriv_const_mul _ hQ, deriv_fun_pow hP 2]
    norm_num; ring
  rw [unsignedPsi_add_two_eq_of_eqOn hg (fun _ hw ↦ unsignedPsi_four_eq_mul hw) hq, hd]
  dsimp only [g]
  linear_combination
    (6 * hahnP q * unsignedPsi 0 q) * eight_mul_q_mul_deriv_hahnP hq -
    (2 * unsignedPsi 0 q) * eight_mul_q_mul_deriv_hahnQ hq

/-- Quotient identity $\psi_2(q) / \psi_0(q) = \mathcal{P}(q)$ on $\lVert q \rVert < 1$. -/
theorem unsignedPsi_two_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPsi 2 q / unsignedPsi 0 q = hahnP q :=
  div_eq_of_eq_mul (unsignedPsi_zero_ne_zero hq) (unsignedPsi_two_eq_mul hq)

/-- Quotient identity $\psi_4(q) / \psi_0(q) = 3\mathcal{P}(q)^2 - 2\mathcal{Q}(q)$ on
$\lVert q \rVert < 1$. -/
theorem unsignedPsi_four_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPsi 4 q / unsignedPsi 0 q = 3 * hahnP q ^ 2 - 2 * hahnQ q :=
  div_eq_of_eq_mul (unsignedPsi_zero_ne_zero hq) (unsignedPsi_four_eq_mul hq)

/-- Quotient identity
$\psi_6(q) / \psi_0(q) = 15\mathcal{P}(q)^3 - 30\mathcal{P}(q)\mathcal{Q}(q) + 16\mathcal{R}(q)$
on $\lVert q \rVert < 1$. -/
theorem unsignedPsi_six_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPsi 6 q / unsignedPsi 0 q =
      15 * hahnP q ^ 3 - 30 * hahnP q * hahnQ q + 16 * hahnR q :=
  div_eq_of_eq_mul (unsignedPsi_zero_ne_zero hq) (unsignedPsi_six_eq_mul hq)

/-- Low-weight quotient identities for $\psi_2/\psi_0$, $\psi_4/\psi_0$, and $\psi_6/\psi_0$ in
terms of $\mathcal{P}, \mathcal{Q}, \mathcal{R}$ on $\lVert q \rVert < 1$. -/
theorem unsignedPsi_div_zero_identities {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPsi 2 q / unsignedPsi 0 q = hahnP q ∧
      unsignedPsi 4 q / unsignedPsi 0 q = 3 * hahnP q ^ 2 - 2 * hahnQ q ∧
      unsignedPsi 6 q / unsignedPsi 0 q =
        15 * hahnP q ^ 3 - 30 * hahnP q * hahnQ q + 16 * hahnR q :=
  ⟨unsignedPsi_two_div_zero hq, unsignedPsi_four_div_zero hq, unsignedPsi_six_div_zero hq⟩

/-- For every $n \ge 0$, there exists a polynomial $K \in \mathbb{Z}[X_0, X_1, X_2, X_3]$
weighted-homogeneous of degree $2 n$ with respect to `hahnWeights = ![2, 2, 4, 6]` such that
$\psi_{2n}(q) = K(\mathcal{P}(q), \mathcal{E}(q), \mathcal{Q}(q), \mathcal{R}(q))\,\psi_0(q)$ for
all $\lVert q \rVert < 1$. -/
theorem exists_isWeightedHomogeneous_unsignedPsi_eq_mul (n : ℕ) :
    ∃ K : MvPolynomial (Fin 4) ℤ,
      IsWeightedHomogeneous hahnWeights K (2 * n) ∧
      ∀ q : ℂ, ‖q‖ < 1 → unsignedPsi (2 * n) q = evalHahnPEQR K q * unsignedPsi 0 q := by
  induction n with
  | zero =>
    refine ⟨1, isWeightedHomogeneous_one ℤ hahnWeights, fun q _ ↦ ?_⟩
    simp
  | succ m ih =>
    rcases ih with ⟨K, hK_hom, hK_eq⟩
    refine ⟨hahnDeriv8 K + X 0 * K, ?_, fun q hq ↦ ?_⟩
    · have hX0 : IsWeightedHomogeneous hahnWeights (X 0 : MvPolynomial (Fin 4) ℤ) 2 :=
        isWeightedHomogeneous_X ℤ hahnWeights 0
      have hmul : IsWeightedHomogeneous hahnWeights (X 0 * K) (2 * m + 2) := by
        simpa [Nat.add_comm] using hX0.mul hK_hom
      simpa [Nat.mul_succ] using (isWeightedHomogeneous_hahnDeriv8 hK_hom).add hmul
    · rw [show 2 * (m + 1) = 2 * m + 2 by omega,
        unsignedPsi_add_two_eq_of_eqOn (differentiableOn_evalHahnPEQR K) hK_eq hq,
        eight_mul_q_mul_deriv_evalHahnPEQR K hq]
      simp only [evalHahnPEQR_add, evalHahnPEQR_mul, evalHahnPEQR_X_zero]
      ring

/-- For every $n \ge 0$, $\psi_{2n}(q) / \psi_0(q)$ is given on $\lVert q \rVert < 1$ by a
weighted-homogeneous integer polynomial of weight $2 n$ in
$(\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R})$. -/
theorem exists_isWeightedHomogeneous_unsignedPsi_div_zero (n : ℕ) :
    ∃ K : MvPolynomial (Fin 4) ℤ,
      IsWeightedHomogeneous hahnWeights K (2 * n) ∧
      ∀ q : ℂ, ‖q‖ < 1 → unsignedPsi (2 * n) q / unsignedPsi 0 q = evalHahnPEQR K q := by
  rcases exists_isWeightedHomogeneous_unsignedPsi_eq_mul n with ⟨K, hK_hom, hK_eq⟩
  exact ⟨K, hK_hom, fun q hq ↦ div_eq_of_eq_mul (unsignedPsi_zero_ne_zero hq) (hK_eq q hq)⟩

/-- For every $n \ge 0$, there exist integers $K_{ijkl}$ such that for all $\lVert q \rVert < 1$,
$\psi_{2n}(q) / \psi_0(q) = \sum_{2i+2j+4k+6l=2n} K_{ijkl}
\mathcal{P}(q)^i \mathcal{E}(q)^j \mathcal{Q}(q)^k \mathcal{R}(q)^l$. -/
theorem exists_quadruple_sum_unsignedPsi_div_zero (n : ℕ) :
    ∃ K : ℕ × ℕ × ℕ × ℕ → ℤ, ∀ q : ℂ, ‖q‖ < 1 →
      unsignedPsi (2 * n) q / unsignedPsi 0 q =
        ∑ p ∈ hahnWeightQuadruples (2 * n),
          (K p : ℂ) * hahnP q ^ p.1 * hahnE q ^ p.2.1 *
            hahnQ q ^ p.2.2.1 * hahnR q ^ p.2.2.2 := by
  rcases exists_isWeightedHomogeneous_unsignedPsi_div_zero n with ⟨F, hF_hom, hF_eq⟩
  refine ⟨fun p ↦ F.coeff (finsuppOfQuadruple p), fun q hq ↦ ?_⟩
  rw [hF_eq q hq, evalHahnPEQR_eq_quadruple_sum hF_hom q]

/-! ### 3. Weight-8 Quotient $\psi_8 / \psi_0$, $8 q \mathcal{R}'$, and Differential Comparison -/

/-- Exact division-free formula for $\psi_8(q)$ on $\lVert q \rVert < 1$:
$\psi_8 = (105\mathcal{P}^4 - 420\mathcal{P}^2\mathcal{Q} + 448\mathcal{P}\mathcal{R}
- 4\mathcal{Q}^2 - 128\mathcal{E}\mathcal{R})\,\psi_0$. -/
theorem unsignedPsi_eight_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPsi 8 q =
      (105 * hahnP q ^ 4 - 420 * hahnP q ^ 2 * hahnQ q + 448 * hahnP q * hahnR q -
        4 * hahnQ q ^ 2 - 128 * hahnE q * hahnR q) * unsignedPsi 0 q := by
  let g : ℂ → ℂ := fun w ↦
    15 * hahnP w ^ 3 - 30 * (hahnP w * hahnQ w) + 16 * hahnR w
  have hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hP := differentiableAt_hahnP (mem_ball_zero_iff.mp hw)
    have hQ := differentiableAt_hahnQ (mem_ball_zero_iff.mp hw)
    have hR := differentiableAt_hahnR (mem_ball_zero_iff.mp hw)
    exact ((((hP.fun_pow 3).const_mul 15).fun_sub
      ((hP.fun_mul hQ).const_mul 30)).fun_add (hR.const_mul 16)).differentiableWithinAt
  have hP := differentiableAt_hahnP hq
  have hQ := differentiableAt_hahnQ hq
  have hR := differentiableAt_hahnR hq
  have hd : deriv g q =
      45 * hahnP q ^ 2 * deriv hahnP q -
        30 * (deriv hahnP q * hahnQ q + hahnP q * deriv hahnQ q) +
        16 * deriv hahnR q := by
    dsimp only [g]
    rw [deriv_fun_add (((hP.fun_pow 3).const_mul 15).fun_sub ((hP.fun_mul hQ).const_mul 30))
        (hR.const_mul 16),
      deriv_fun_sub ((hP.fun_pow 3).const_mul 15) ((hP.fun_mul hQ).const_mul 30),
      deriv_const_mul _ (hP.fun_pow 3), deriv_const_mul _ (hP.fun_mul hQ),
      deriv_const_mul _ hR, deriv_fun_pow hP 3, deriv_fun_mul hP hQ]
    norm_num; ring
  rw [unsignedPsi_add_two_eq_of_eqOn hg (fun w hw ↦ by
      simpa only [mul_assoc] using unsignedPsi_six_eq_mul hw) hq, hd]
  dsimp only [g]
  linear_combination
    ((45 * hahnP q ^ 2 - 30 * hahnQ q) * unsignedPsi 0 q) * eight_mul_q_mul_deriv_hahnP hq -
    (30 * hahnP q * unsignedPsi 0 q) * eight_mul_q_mul_deriv_hahnQ hq +
    (16 * unsignedPsi 0 q) * eight_mul_q_mul_deriv_hahnR hq

/-- Exact quotient formula for $\psi_8(q) / \psi_0(q)$ on $\lVert q \rVert < 1$:
$\psi_8 / \psi_0 = 105\mathcal{P}^4 - 420\mathcal{P}^2\mathcal{Q} + 448\mathcal{P}\mathcal{R}
- 4\mathcal{Q}^2 - 128\mathcal{E}\mathcal{R}$. -/
theorem unsignedPsi_eight_div_zero {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPsi 8 q / unsignedPsi 0 q =
      105 * hahnP q ^ 4 - 420 * hahnP q ^ 2 * hahnQ q + 448 * hahnP q * hahnR q -
        4 * hahnQ q ^ 2 - 128 * hahnE q * hahnR q :=
  div_eq_of_eq_mul (unsignedPsi_zero_ne_zero hq) (unsignedPsi_eight_eq_mul hq)

/-- Exact difference between $\psi_8 / \psi_0$ and the naive $T_8 / T_0$ substitution
$105\mathcal{P}^4 - 420\mathcal{P}^2\mathcal{Q} + 448\mathcal{P}\mathcal{R} - 132\mathcal{Q}^2$
on $\lVert q \rVert < 1$: the difference equals
$128(\mathcal{Q}(q)^2 - \mathcal{E}(q)\mathcal{R}(q))$. -/
theorem unsignedPsi_eight_div_zero_sub_naive {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPsi 8 q / unsignedPsi 0 q -
        (105 * hahnP q ^ 4 - 420 * hahnP q ^ 2 * hahnQ q +
          448 * hahnP q * hahnR q - 132 * hahnQ q ^ 2) =
      128 * (hahnQ q ^ 2 - hahnE q * hahnR q) := by
  rw [unsignedPsi_eight_div_zero hq]; ring

private lemma hahnQ_sq_sub_hahnE_mul_hahnR_ellipticNome_one_half_ne_zero :
    ‖ellipticNome (1 / 2 : ℂ)‖ < 1 ∧
      hahnQ (ellipticNome (1 / 2 : ℂ)) ^ 2 -
        hahnE (ellipticNome (1 / 2 : ℂ)) * hahnR (ellipticNome (1 / 2 : ℂ)) ≠ 0 := by
  have hx := one_half_mem_ellipticDomain
  refine ⟨norm_ellipticNome_lt_one_of_mem hx, ?_⟩
  rw [hahnQ_ellipticNome hx, hahnE_ellipticNome hx, hahnR_ellipticNome hx]
  have hz : ellipticScale (1 / 2 : ℂ) ^ 8 ≠ 0 :=
    pow_ne_zero 8 (ellipticScale_ne_zero_of_mem hx)
  intro heq
  apply hz
  linear_combination -2 * heq

/-- There exists $q$ in the open unit disc $\lVert q \rVert < 1$ such that $\psi_8(q) / \psi_0(q)$
differs from
$105\mathcal{P}(q)^4 - 420\mathcal{P}(q)^2\mathcal{Q}(q) + 448\mathcal{P}(q)\mathcal{R}(q) -
132\mathcal{Q}(q)^2$. -/
theorem unsignedPsi_eight_div_zero_ne_naive :
    ∃ q : ℂ, ‖q‖ < 1 ∧
      unsignedPsi 8 q / unsignedPsi 0 q ≠
        105 * hahnP q ^ 4 - 420 * hahnP q ^ 2 * hahnQ q +
          448 * hahnP q * hahnR q - 132 * hahnQ q ^ 2 := by
  obtain ⟨hq, hne⟩ := hahnQ_sq_sub_hahnE_mul_hahnR_ellipticNome_one_half_ne_zero
  refine ⟨ellipticNome (1 / 2 : ℂ), hq, fun heq ↦ hne ?_⟩
  have hsub := unsignedPsi_eight_div_zero_sub_naive hq
  rw [heq, sub_self] at hsub
  linear_combination -(1 / 128 : ℂ) * hsub

/-- There exists $q$ in the open unit disc $\lVert q \rVert < 1$ such that $8 q \mathcal{R}'(q)$
differs from $12(\mathcal{P}(q)\mathcal{R}(q) - \mathcal{Q}(q)^2)$. -/
theorem eight_mul_q_mul_deriv_hahnR_ne_twelve_mul :
    ∃ q : ℂ, ‖q‖ < 1 ∧
      8 * q * deriv hahnR q ≠ 12 * (hahnP q * hahnR q - hahnQ q ^ 2) := by
  obtain ⟨hq, hne⟩ := hahnQ_sq_sub_hahnE_mul_hahnR_ellipticNome_one_half_ne_zero
  refine ⟨ellipticNome (1 / 2 : ℂ), hq, fun heq ↦ hne ?_⟩
  have hR := eight_mul_q_mul_deriv_hahnR hq
  rw [heq] at hR
  linear_combination -(1 / 8 : ℂ) * hR

private lemma deriv_comp_sq_zero {F : ℂ → ℂ} (hF : DifferentiableAt ℂ F 0) :
    deriv (fun w : ℂ ↦ F (w ^ 2)) 0 = 0 := by
  have hd : HasDerivAt (F ∘ fun w : ℂ ↦ w ^ 2) (deriv F (0 ^ 2) * (2 * (0 : ℂ) ^ (2 - 1))) 0 :=
    HasDerivAt.comp (h₂ := F) (h := fun w : ℂ ↦ w ^ 2) 0
      (by simpa only [zero_pow two_ne_zero] using hF.hasDerivAt) (hasDerivAt_pow 2 0)
  have hdf : deriv (fun w : ℂ ↦ F (w ^ 2)) 0 = deriv F (0 ^ 2) * (2 * (0 : ℂ) ^ (2 - 1)) :=
    hd.deriv
  rw [hdf]; ring

private lemma deriv_ramanujanT_zero_at_zero : deriv (ramanujanT 0) 0 = -1 := by
  let oddProd : ℂ → ℂ := fun w ↦ ∏' n : ℕ, (1 - w ^ (2 * n + 1))
  have hev : ramanujanT 0 =ᶠ[𝓝 (0 : ℂ)] fun w ↦ oddProd w * ramanujanT 0 (w ^ 2) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
    have hwn := mem_ball_zero_iff.mp hw
    rw [ramanujanT_zero_eq_qPochhammerInf hwn, qPochhammerInf_self_eq_tprod hwn,
      TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hwn,
      ← qPochhammerInf_self_eq_tprod (norm_sq_lt_one' hwn),
      ← ramanujanT_zero_eq_qPochhammerInf (norm_sq_lt_one' hwn)]
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hd1 : HasDerivAt oddProd (-1) 0 := TauCeti.hasDerivAt_tprod_one_sub_pow_odd
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ ramanujanT 0 (w ^ 2)) 0 :=
    differentiableAt_comp_sq' (differentiableAt_ramanujanT 0 (by simp))
  have hv1 : oddProd 0 = 1 := by simp [oddProd]
  rw [hev.deriv_eq, deriv_fun_mul hd1.differentiableAt hd2, hd1.deriv,
    deriv_comp_sq_zero (differentiableAt_ramanujanT 0 h0), hv1]
  simp

private lemma deriv_ramanujanP_zero : deriv ramanujanP 0 = -24 := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hev : (fun w : ℂ ↦ (ramanujanP w - 1) * ramanujanT 0 w) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ 24 * w * deriv (ramanujanT 0) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
    have hwn := mem_ball_zero_iff.mp hw
    have hrec := twentyfour_mul_q_mul_deriv_ramanujanT 0 hwn
    rw [zero_add, ramanujanT_one_eq_mul hwn] at hrec
    linear_combination -hrec
  have hdP := differentiableAt_ramanujanP h0
  have hdT := differentiableAt_ramanujanT 0 h0
  have hdT' : DifferentiableAt ℂ (deriv (ramanujanT 0)) 0 :=
    (analyticOnNhd_ramanujanT 0 0 (mem_ball_self one_pos)).deriv.differentiableAt
  have hder := hev.deriv_eq
  rw [deriv_fun_mul (hdP.sub_const 1) hdT, deriv_sub_const,
    deriv_fun_mul (differentiableAt_fun_id.const_mul 24) hdT',
    deriv_const_mul _ differentiableAt_fun_id, deriv_id''] at hder
  rw [ramanujanP_zero, ramanujanT_zero, deriv_ramanujanT_zero_at_zero] at hder
  linear_combination hder

private lemma deriv_hahnPEQ_zero :
    deriv hahnP 0 = 8 ∧ deriv hahnE 0 = 24 ∧ deriv hahnQ 0 = -16 := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hdRP := differentiableAt_ramanujanP h0
  have hdP2 : DifferentiableAt ℂ (fun w : ℂ ↦ ramanujanP (w ^ 2)) 0 :=
    differentiableAt_comp_sq' (differentiableAt_ramanujanP (by simp))
  have hP0 : deriv hahnP 0 = 8 := by
    have hev : hahnP =ᶠ[𝓝 (0 : ℂ)] fun w ↦ (4 * ramanujanP (w ^ 2) - ramanujanP w) / 3 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
      exact hahnP_eq_ramanujanP (mem_ball_zero_iff.mp hw)
    rw [hev.deriv_eq, deriv_div_const, deriv_fun_sub (hdP2.const_mul 4) hdRP,
      deriv_const_mul _ hdP2, deriv_comp_sq_zero hdRP, deriv_ramanujanP_zero]
    norm_num
  have hE0 : deriv hahnE 0 = 24 := by
    have hev : hahnE =ᶠ[𝓝 (0 : ℂ)] fun w ↦ 2 * ramanujanP (w ^ 2) - ramanujanP w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
      exact hahnE_eq_ramanujanP (mem_ball_zero_iff.mp hw)
    rw [hev.deriv_eq, deriv_fun_sub (hdP2.const_mul 2) hdRP,
      deriv_const_mul _ hdP2, deriv_comp_sq_zero hdRP, deriv_ramanujanP_zero]
    norm_num
  have hQ0 : deriv hahnQ 0 = -16 := by
    have hev : (fun w : ℂ ↦ hahnP w ^ 2 - hahnQ w) =ᶠ[𝓝 (0 : ℂ)]
        fun w : ℂ ↦ 4 * w * deriv hahnP w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
      linear_combination -4 * mul_deriv_hahnP (mem_ball_zero_iff.mp hw)
    have hdHP := differentiableAt_hahnP h0
    have hdHQ := differentiableAt_hahnQ h0
    have hdHP' : DifferentiableAt ℂ (deriv hahnP) 0 :=
      (analyticOnNhd_hahnP 0 (mem_ball_self one_pos)).deriv.differentiableAt
    have hder := hev.deriv_eq
    rw [deriv_fun_sub (hdHP.fun_pow 2) hdHQ, deriv_fun_pow hdHP 2,
      deriv_fun_mul (differentiableAt_fun_id.const_mul 4) hdHP',
      deriv_const_mul _ differentiableAt_fun_id, deriv_id''] at hder
    rw [hahnP_zero, hP0] at hder
    norm_num at hder
    linear_combination -hder
  exact ⟨hP0, hE0, hQ0⟩

/-- There exists $q$ in the open unit disc $\lVert q \rVert < 1$ such that
$8 q \mathcal{E}'(q) \neq 8(\mathcal{P}(q)\mathcal{Q}(q) - \mathcal{R}(q))$. -/
theorem eight_mul_q_mul_deriv_hahnE_ne_counterexample :
    ∃ q : ℂ, ‖q‖ < 1 ∧ 8 * q * deriv hahnE q ≠ 8 * (hahnP q * hahnQ q - hahnR q) := by
  by_contra! hall
  obtain ⟨hP0, hE0, hQ0⟩ := deriv_hahnPEQ_zero
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hev : (fun w : ℂ ↦ 4 * (hahnE w * hahnP w - hahnQ w)) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ 8 * hahnQ w * (hahnP w - hahnE w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
    have hwn := mem_ball_zero_iff.mp hw
    have h1 := eight_mul_q_mul_deriv_hahnE hwn
    have h2 := hall w hwn
    have h3 := hahnR_eq_hahnE_mul_hahnQ hwn
    linear_combination -h1 + h2 - 8 * h3
  have hdP := differentiableAt_hahnP h0
  have hdE := differentiableAt_hahnE h0
  have hdQ := differentiableAt_hahnQ h0
  have hder := hev.deriv_eq
  rw [deriv_const_mul _ ((hdE.fun_mul hdP).fun_sub hdQ),
    deriv_fun_sub (hdE.fun_mul hdP) hdQ, deriv_fun_mul hdE hdP,
    deriv_fun_mul (hdQ.const_mul 8) (hdP.fun_sub hdE),
    deriv_const_mul _ hdQ, deriv_fun_sub hdP hdE] at hder
  rw [hahnP_zero, hahnE_zero, hahnQ_zero, hP0, hE0, hQ0] at hder
  norm_num at hder

/-! ### 4. Unsigned Series on Pentagonal Numbers and Mixed Series Identities -/

/-- Theta-product form $\varepsilon_1(q) = \varphi(-q)^2 (q; q)_\infty$ on
$\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_one_eq_thetaPhi_neg_sq_mul_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 1 q = thetaPhi (-q) ^ 2 * TauCeti.qPochhammerInf q q := by
  rw [unsignedPentagonal_def, ← tsum_six_mul_add_one_mul_pow_pentagonal_eq_thetaPhi_neg hq]
  exact tsum_congr fun k ↦ by push_cast; ring

/-- Theta factorization $\varepsilon_1(q) = \varphi(-q)^2 f(-q, -q^2)$ for
$\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_one_eq_thetaPhi_neg_sq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 1 q = thetaPhi (-q) ^ 2 * ramanujanTheta (-q) (-q ^ 2) := by
  rw [unsignedPentagonal_one_eq_thetaPhi_neg_sq_mul_qPochhammerInf hq,
    ramanujanTheta_neg_self_neg_sq hq]

/-- Nonvanishing of $\varepsilon_1(q)$ on the open unit disc $\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_one_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 1 q ≠ 0 := by
  rw [unsignedPentagonal_one_eq_thetaPhi_neg_sq_mul_qPochhammerInf hq]
  exact mul_ne_zero (pow_ne_zero 2 (thetaPhi_neg_ne_zero (by simpa using hq)))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

/-- $q$-Pochhammer product expansion
$\varepsilon_1(q) = (q; q)_\infty^3 (q; q^2)_\infty^2$ on $\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_one_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 1 q =
      TauCeti.qPochhammerInf q q ^ 3 * TauCeti.qPochhammerInf q (q ^ 2) ^ 2 := by
  rw [unsignedPentagonal_def, ← tsum_six_mul_add_one_mul_pow_pentagonal hq]
  exact tsum_congr fun k ↦ by push_cast; ring

/-- Infinite-product representation
$\varepsilon_1(q) = \prod_{n=1}^{\infty} (1 - q^n)^3 (1 - q^{2n-1})^2$ on
$\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_one_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 1 q =
      ∏' n : ℕ+, (1 - q ^ (n : ℕ)) ^ 3 * (1 - q ^ (2 * (n : ℕ) - 1)) ^ 2 := by
  have hm1 : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable fun n : ℕ ↦ 1 - q ^ (2 * n + 1) :=
    TauCeti.multipliable_one_sub_pow_odd hq
  have hp1 : TauCeti.qPochhammerInf q q ^ 3 = ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 3 := by
    rw [qPochhammerInf_self_eq_tprod hq, ← hm1.tprod_pow 3]
  have hp2 : TauCeti.qPochhammerInf q (q ^ 2) ^ 2 = ∏' n : ℕ, (1 - q ^ (2 * n + 1)) ^ 2 := by
    have hodd : TauCeti.qPochhammerInf q (q ^ 2) = ∏' n : ℕ, (1 - q ^ (2 * n + 1)) := by
      rw [qPochhammerInf_eq_tprod q (norm_sq_lt_one' hq)]
      exact tprod_congr fun n ↦ by ring_nf
    rw [hodd, ← hm2.tprod_pow 2]
  rw [unsignedPentagonal_one_eq_qPochhammerInf hq, hp1, hp2,
    ← (hm1.pow 3).tprod_mul (hm2.pow 2)]
  symm
  rw [tprod_pnat_eq_tprod_succ (f := fun n : ℕ ↦ (1 - q ^ n) ^ 3 * (1 - q ^ (2 * n - 1)) ^ 2)]
  exact tprod_congr fun n ↦ by rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- Product relation $\varepsilon_1(q)\,T_0(q^2)^2 = T_0(q)^5$ on $\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_one_mul_ramanujanT_zero_sq {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 1 q * ramanujanT 0 (q ^ 2) ^ 2 = ramanujanT 0 q ^ 5 := by
  have hodd := qPochhammerInf_odd_mul_even hq
  rw [unsignedPentagonal_one_eq_qPochhammerInf hq,
    ramanujanT_zero_eq_qPochhammerInf (norm_sq_lt_one' hq),
    ramanujanT_zero_eq_qPochhammerInf hq]
  calc
    TauCeti.qPochhammerInf q q ^ 3 * TauCeti.qPochhammerInf q (q ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2
      = TauCeti.qPochhammerInf q q ^ 3 *
          (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) ^ 2 := by
        ring
    _ = TauCeti.qPochhammerInf q q ^ 3 * TauCeti.qPochhammerInf q q ^ 2 := by rw [hodd]
    _ = TauCeti.qPochhammerInf q q ^ 5 := by ring

/-- Division-free base identity $\varepsilon_3(q) = (3 P(q) - 2\mathcal{E}(q))\,\varepsilon_1(q)$
on $\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_three_eq_mul_ramanujanP_hahnE {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 3 q = (3 * ramanujanP q - 2 * hahnE q) * unsignedPentagonal 1 q := by
  have hq2 := norm_sq_lt_one' hq
  have hev : (fun w : ℂ ↦ unsignedPentagonal 1 w * ramanujanT 0 (w ^ 2) ^ 2) =ᶠ[𝓝 q]
      fun w : ℂ ↦ ramanujanT 0 w ^ 5 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact unsignedPentagonal_one_mul_ramanujanT_zero_sq (mem_ball_zero_iff.mp hw)
  have hdEps := differentiableAt_unsignedPentagonal 1 hq
  have hdT := differentiableAt_ramanujanT 0 hq
  have hdT2 := differentiableAt_ramanujanT 0 hq2
  have hdT2_comp := differentiableAt_comp_sq' hdT2
  have hder := hev.deriv_eq
  rw [deriv_fun_mul hdEps (hdT2_comp.fun_pow 2), deriv_fun_pow hdT2_comp 2,
    deriv_fun_pow hdT 5] at hder
  norm_num at hder
  have hcomp := mul_deriv_comp_sq' hdT2
  have hrecEps := twentyfour_mul_q_mul_deriv_unsignedPentagonal 1 hq
  have hrecT := twentyfour_mul_q_mul_deriv_ramanujanT 0 hq
  have hrecT2 := twentyfour_mul_q_mul_deriv_ramanujanT 0 hq2
  rw [zero_add] at hrecT hrecT2
  have hT1 := ramanujanT_one_eq_mul hq
  have hT1_2 := ramanujanT_one_eq_mul hq2
  have hprod := unsignedPentagonal_one_mul_ramanujanT_zero_sq hq
  have hE := hahnE_eq_ramanujanP hq
  have hrel_mul : ramanujanT 0 (q ^ 2) ^ 2 *
      (unsignedPentagonal 3 q -
        (3 * ramanujanP q - 2 * hahnE q) * unsignedPentagonal 1 q) = 0 := by
    linear_combination
      24 * q * hder -
      (48 * unsignedPentagonal 1 q * ramanujanT 0 (q ^ 2)) * hcomp -
      ramanujanT 0 (q ^ 2) ^ 2 * hrecEps +
      (5 * ramanujanT 0 q ^ 4) * hrecT +
      (5 * ramanujanT 0 q ^ 4) * hT1 -
      (4 * unsignedPentagonal 1 q * ramanujanT 0 (q ^ 2)) * hrecT2 -
      (4 * unsignedPentagonal 1 q * ramanujanT 0 (q ^ 2)) * hT1_2 -
      (5 * (ramanujanP q - 1)) * hprod +
      (2 * unsignedPentagonal 1 q * ramanujanT 0 (q ^ 2) ^ 2) * hE
  have hne : ramanujanT 0 (q ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ramanujanT_zero_ne_zero hq2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hrel_mul).resolve_left hne)

/-- Quotient identity $\varepsilon_3(q) / \varepsilon_1(q) = 3 P(q) - 2\mathcal{E}(q)$ on
$\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_three_div_one_eq_ramanujanP_hahnE {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 3 q / unsignedPentagonal 1 q = 3 * ramanujanP q - 2 * hahnE q :=
  div_eq_of_eq_mul (unsignedPentagonal_one_ne_zero hq)
    (unsignedPentagonal_three_eq_mul_ramanujanP_hahnE hq)

/-- Logarithmic-derivative identity
$24 q \frac{\varepsilon_1'(q)}{\varepsilon_1(q)} = 3(P(q) - 1) - 2(\mathcal{E}(q) - 1)$ on
$\lVert q \rVert < 1$. -/
theorem twentyfour_mul_q_mul_deriv_unsignedPentagonal_one_div {q : ℂ} (hq : ‖q‖ < 1) :
    24 * q * deriv (unsignedPentagonal 1 : ℂ → ℂ) q / unsignedPentagonal 1 q =
      3 * (ramanujanP q - 1) - 2 * (hahnE q - 1) := by
  have hrec := twentyfour_mul_q_mul_deriv_unsignedPentagonal 1 hq
  rw [unsignedPentagonal_three_eq_mul_ramanujanP_hahnE hq] at hrec
  have hne := unsignedPentagonal_one_ne_zero hq
  field_simp [hne]
  linear_combination hrec

/-- Divisor-sum logarithmic-derivative expansion
$24 q \frac{\varepsilon_1'(q)}{\varepsilon_1(q)} = -24 \sum_{n=1}^{\infty}
(3 \sigma_1(n) + 2 \widehat{\sigma}_1(n)) q^n$ on $\lVert q \rVert < 1$. -/
theorem twentyfour_mul_q_mul_deriv_unsignedPentagonal_one_div_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    24 * q * deriv (unsignedPentagonal 1 : ℂ → ℂ) q / unsignedPentagonal 1 q =
      -24 * ∑' n : ℕ+,
        (3 * (ArithmeticFunction.sigma 1 n : ℂ) + 2 * (oddSignSigma 1 n : ℂ)) * q ^ (n : ℕ) := by
  rw [twentyfour_mul_q_mul_deriv_unsignedPentagonal_one_div hq,
    ramanujanP_eq_tsum hq, hahnE_eq_one_add_tsum hq]
  have hs_sig : Summable fun n : ℕ+ ↦ (ArithmeticFunction.sigma 1 n : ℂ) * q ^ (n : ℕ) := by
    refine (((hasSum_ramanujanP hq).summable.comp_injective
      PNat.coe_injective).div_const (-24)).congr fun n ↦ ?_
    simp only [Function.comp_apply, PNat.ne_zero, ite_false]
    ring
  have hs_odd : Summable fun n : ℕ+ ↦ (oddSignSigma 1 n : ℂ) * q ^ (n : ℕ) := by
    refine (((hasSum_hahnE hq).summable.comp_injective
      PNat.coe_injective).div_const 24).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    rw [oddSignSigmaNorm_of_ne_zero _ _ n.ne_zero]
    push_cast; ring
  have hlin :
      3 * (1 - 24 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) * q ^ (n : ℕ) - 1) -
          2 * (1 + 24 * ∑' n : ℕ+, (oddSignSigma 1 n : ℂ) * q ^ (n : ℕ) - 1) =
        -24 * ((∑' n : ℕ+, 3 * ((ArithmeticFunction.sigma 1 n : ℂ) * q ^ (n : ℕ))) +
          ∑' n : ℕ+, 2 * ((oddSignSigma 1 n : ℂ) * q ^ (n : ℕ))) := by
    rw [tsum_mul_left, tsum_mul_left]; ring
  rw [hlin, ← (hs_sig.mul_left 3).tsum_add (hs_odd.mul_left 2)]
  congr 1
  exact tsum_congr fun n ↦ by ring

/-- Division-free identity
$\varepsilon_3(q) = (9\mathcal{P}(q) - 8\mathcal{E}(q))\,\varepsilon_1(q)$ on
$\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_three_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 3 q = (9 * hahnP q - 8 * hahnE q) * unsignedPentagonal 1 q := by
  rw [unsignedPentagonal_three_eq_mul_ramanujanP_hahnE hq,
    ramanujanP_eq_three_mul_hahnP_sub_two_mul_hahnE hq]
  ring

private lemma unsignedPentagonal_add_two_eq_of_eqOn {m : ℕ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hEps : ∀ w : ℂ, ‖w‖ < 1 → unsignedPentagonal m w = g w * unsignedPentagonal 1 w)
    {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal (m + 2) q =
      (24 * q * deriv g q + g q * (9 * hahnP q - 8 * hahnE q)) * unsignedPentagonal 1 q := by
  have hev : (unsignedPentagonal m : ℂ → ℂ) =ᶠ[𝓝 q] fun w ↦ g w * unsignedPentagonal 1 w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact hEps w (mem_ball_zero_iff.mp hw)
  have hg_at := hg.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq))
  have hd : deriv (unsignedPentagonal m : ℂ → ℂ) q =
      deriv g q * unsignedPentagonal 1 q + g q * deriv (unsignedPentagonal 1 : ℂ → ℂ) q := by
    rw [hev.deriv_eq, deriv_fun_mul hg_at (differentiableAt_unsignedPentagonal 1 hq)]
  have hrec_m := twentyfour_mul_q_mul_deriv_unsignedPentagonal m hq
  have hrec_1 := twentyfour_mul_q_mul_deriv_unsignedPentagonal 1 hq
  rw [hd] at hrec_m
  linear_combination
    -hrec_m + g q * hrec_1 + hEps q hq + g q * unsignedPentagonal_three_eq_mul hq

/-- Division-free identity
$\varepsilon_5(q) = (135\mathcal{P}(q)^2 - 240\mathcal{P}(q)\mathcal{E}(q) +
64\mathcal{E}(q)^2 + 42\mathcal{Q}(q))\,\varepsilon_1(q)$ on $\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_five_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 5 q =
      (135 * hahnP q ^ 2 - 240 * hahnP q * hahnE q + 64 * hahnE q ^ 2 + 42 * hahnQ q) *
        unsignedPentagonal 1 q := by
  let g : ℂ → ℂ := fun w ↦ 9 * hahnP w - 8 * hahnE w
  have hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hP := differentiableAt_hahnP (mem_ball_zero_iff.mp hw)
    have hE := differentiableAt_hahnE (mem_ball_zero_iff.mp hw)
    exact ((hP.const_mul 9).fun_sub (hE.const_mul 8)).differentiableWithinAt
  have hP := differentiableAt_hahnP hq
  have hE := differentiableAt_hahnE hq
  have hd : deriv g q = 9 * deriv hahnP q - 8 * deriv hahnE q := by
    dsimp only [g]
    rw [deriv_fun_sub (hP.const_mul 9) (hE.const_mul 8),
      deriv_const_mul _ hP, deriv_const_mul _ hE]
  rw [unsignedPentagonal_add_two_eq_of_eqOn hg
      (fun _ hw ↦ unsignedPentagonal_three_eq_mul hw) hq, hd]
  dsimp only [g]
  linear_combination
    (27 * unsignedPentagonal 1 q) * eight_mul_q_mul_deriv_hahnP hq -
    (24 * unsignedPentagonal 1 q) * eight_mul_q_mul_deriv_hahnE hq

/-- Quotient identity $\varepsilon_3(q) / \varepsilon_1(q) = 9\mathcal{P}(q) - 8\mathcal{E}(q)$ on
$\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_three_div_one {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 3 q / unsignedPentagonal 1 q = 9 * hahnP q - 8 * hahnE q :=
  div_eq_of_eq_mul (unsignedPentagonal_one_ne_zero hq) (unsignedPentagonal_three_eq_mul hq)

/-- Quotient identity
$\varepsilon_5(q) / \varepsilon_1(q) = 135\mathcal{P}(q)^2 - 240\mathcal{P}(q)\mathcal{E}(q) +
64\mathcal{E}(q)^2 + 42\mathcal{Q}(q)$ on $\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_five_div_one {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 5 q / unsignedPentagonal 1 q =
      135 * hahnP q ^ 2 - 240 * hahnP q * hahnE q + 64 * hahnE q ^ 2 + 42 * hahnQ q :=
  div_eq_of_eq_mul (unsignedPentagonal_one_ne_zero hq) (unsignedPentagonal_five_eq_mul hq)

/-- Low-weight quotient identities for $\varepsilon_3 / \varepsilon_1$ and
$\varepsilon_5 / \varepsilon_1$ on $\lVert q \rVert < 1$. -/
theorem unsignedPentagonal_div_one_identities {q : ℂ} (hq : ‖q‖ < 1) :
    unsignedPentagonal 3 q / unsignedPentagonal 1 q = 9 * hahnP q - 8 * hahnE q ∧
      unsignedPentagonal 5 q / unsignedPentagonal 1 q =
        135 * hahnP q ^ 2 - 240 * hahnP q * hahnE q + 64 * hahnE q ^ 2 + 42 * hahnQ q :=
  ⟨unsignedPentagonal_three_div_one hq, unsignedPentagonal_five_div_one hq⟩

/-- For every $n \ge 0$, there exists a polynomial $K \in \mathbb{Z}[X_0, X_1, X_2, X_3]$
weighted-homogeneous of degree $2 n$ with respect to `hahnWeights = ![2, 2, 4, 6]` such that
$\varepsilon_{2n+1}(q) =
K(\mathcal{P}(q), \mathcal{E}(q), \mathcal{Q}(q), \mathcal{R}(q))\,\varepsilon_1(q)$ for all
$\lVert q \rVert < 1$. -/
theorem exists_isWeightedHomogeneous_unsignedPentagonal_eq_mul (n : ℕ) :
    ∃ K : MvPolynomial (Fin 4) ℤ,
      IsWeightedHomogeneous hahnWeights K (2 * n) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        unsignedPentagonal (2 * n + 1) q = evalHahnPEQR K q * unsignedPentagonal 1 q := by
  induction n with
  | zero =>
    refine ⟨1, isWeightedHomogeneous_one ℤ hahnWeights, fun q _ ↦ ?_⟩
    simp
  | succ m ih =>
    rcases ih with ⟨K, hK_hom, hK_eq⟩
    let L : MvPolynomial (Fin 4) ℤ := C 9 * X 0 - C 8 * X 1
    have hL : IsWeightedHomogeneous hahnWeights L 2 := by
      have h0 : IsWeightedHomogeneous hahnWeights (X 0 : MvPolynomial (Fin 4) ℤ) 2 :=
        isWeightedHomogeneous_X ℤ hahnWeights 0
      have h1 : IsWeightedHomogeneous hahnWeights (X 1 : MvPolynomial (Fin 4) ℤ) 2 :=
        isWeightedHomogeneous_X ℤ hahnWeights 1
      exact (h0.C_mul 9).sub (h1.C_mul 8)
    refine ⟨C 3 * hahnDeriv8 K + L * K, ?_, fun q hq ↦ ?_⟩
    · have hd3 : IsWeightedHomogeneous hahnWeights (C 3 * hahnDeriv8 K) (2 * m + 2) :=
        (isWeightedHomogeneous_hahnDeriv8 hK_hom).C_mul 3
      have hmul : IsWeightedHomogeneous hahnWeights (L * K) (2 * m + 2) := by
        simpa [Nat.add_comm] using hL.mul hK_hom
      simpa [Nat.mul_succ] using hd3.add hmul
    · have h24 : 24 * q * deriv (evalHahnPEQR K) q =
          3 * evalHahnPEQR (hahnDeriv8 K) q := by
        linear_combination 3 * eight_mul_q_mul_deriv_evalHahnPEQR K hq
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        unsignedPentagonal_add_two_eq_of_eqOn (differentiableOn_evalHahnPEQR K) hK_eq hq, h24]
      dsimp only [L]
      simp only [map_ofNat, evalHahnPEQR_add, evalHahnPEQR_sub, evalHahnPEQR_mul,
        evalHahnPEQR_ofNat, evalHahnPEQR_X_zero, evalHahnPEQR_X_one]
      ring

/-- For every $n \ge 0$, $\varepsilon_{2n+1}(q) / \varepsilon_1(q)$ is given on
$\lVert q \rVert < 1$ by a weighted-homogeneous integer polynomial of weight $2 n$ in
$(\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R})$. -/
theorem exists_isWeightedHomogeneous_unsignedPentagonal_div_one (n : ℕ) :
    ∃ K : MvPolynomial (Fin 4) ℤ,
      IsWeightedHomogeneous hahnWeights K (2 * n) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        unsignedPentagonal (2 * n + 1) q / unsignedPentagonal 1 q = evalHahnPEQR K q := by
  rcases exists_isWeightedHomogeneous_unsignedPentagonal_eq_mul n with ⟨K, hK_hom, hK_eq⟩
  exact ⟨K, hK_hom, fun q hq ↦ div_eq_of_eq_mul (unsignedPentagonal_one_ne_zero hq) (hK_eq q hq)⟩

/-- For every $n \ge 0$, there exist integers $K_{ijkl}$ such that for all $\lVert q \rVert < 1$,
$\varepsilon_{2n+1}(q) / \varepsilon_1(q) = \sum_{2i+2j+4k+6l=2n} K_{ijkl}
\mathcal{P}(q)^i \mathcal{E}(q)^j \mathcal{Q}(q)^k \mathcal{R}(q)^l$. -/
theorem exists_quadruple_sum_unsignedPentagonal_div_one (n : ℕ) :
    ∃ K : ℕ × ℕ × ℕ × ℕ → ℤ, ∀ q : ℂ, ‖q‖ < 1 →
      unsignedPentagonal (2 * n + 1) q / unsignedPentagonal 1 q =
        ∑ p ∈ hahnWeightQuadruples (2 * n),
          (K p : ℂ) * hahnP q ^ p.1 * hahnE q ^ p.2.1 *
            hahnQ q ^ p.2.2.1 * hahnR q ^ p.2.2.2 := by
  rcases exists_isWeightedHomogeneous_unsignedPentagonal_div_one n with ⟨F, hF_hom, hF_eq⟩
  refine ⟨fun p ↦ F.coeff (finsuppOfQuadruple p), fun q hq ↦ ?_⟩
  rw [hF_eq q hq, evalHahnPEQR_eq_quadruple_sum hF_hom q]

/-- Mixed series identity
$4\,\psi_0(q)\,\varepsilon_1(q)\,T_2(q) =
T_0(q)\,(3\,\varepsilon_1(q)\,\psi_2(q) + \psi_0(q)\,\varepsilon_3(q))$ on
$\lVert q \rVert < 1$. -/
theorem four_mul_unsignedPsi_zero_mul_unsignedPentagonal_one_mul_ramanujanT_one
    {q : ℂ} (hq : ‖q‖ < 1) :
    4 * unsignedPsi 0 q * unsignedPentagonal 1 q * ramanujanT 1 q =
      ramanujanT 0 q *
        (3 * unsignedPentagonal 1 q * unsignedPsi 2 q +
          unsignedPsi 0 q * unsignedPentagonal 3 q) := by
  rw [ramanujanT_one_eq_mul hq, ramanujanP_eq_three_mul_hahnP_sub_two_mul_hahnE hq,
    unsignedPsi_two_eq_mul hq, unsignedPentagonal_three_eq_mul hq]
  ring

/-- Mixed series identity
$4\,\psi_0(q)\,\varepsilon_1(q)\,F_2(q) =
F_0(q)\,(3\,\varepsilon_1(q)\,\psi_2(q) + \psi_0(q)\,\varepsilon_3(q))$ on
$\lVert q \rVert < 1$. -/
theorem four_mul_unsignedPsi_zero_mul_unsignedPentagonal_one_mul_triangularWeightedSeries_two
    {q : ℂ} (hq : ‖q‖ < 1) :
    4 * unsignedPsi 0 q * unsignedPentagonal 1 q * triangularWeightedSeries 2 q =
      triangularWeightedSeries 0 q *
        (3 * unsignedPentagonal 1 q * unsignedPsi 2 q +
          unsignedPsi 0 q * unsignedPentagonal 3 q) := by
  rw [triangularWeightedSeries_two_eq_mul hq, ramanujanP_eq_three_mul_hahnP_sub_two_mul_hahnE hq,
    unsignedPsi_two_eq_mul hq, unsignedPentagonal_three_eq_mul hq]
  ring

/-- Mixed bilinear relations among $\psi_0, \psi_2, \varepsilon_1, \varepsilon_3, T_0, T_2, F_0$,
and $F_2$ on $\lVert q \rVert < 1$. -/
theorem mixed_series_identities {q : ℂ} (hq : ‖q‖ < 1) :
    4 * unsignedPsi 0 q * unsignedPentagonal 1 q * ramanujanT 1 q =
        ramanujanT 0 q *
          (3 * unsignedPentagonal 1 q * unsignedPsi 2 q +
            unsignedPsi 0 q * unsignedPentagonal 3 q) ∧
      4 * unsignedPsi 0 q * unsignedPentagonal 1 q * triangularWeightedSeries 2 q =
        triangularWeightedSeries 0 q *
          (3 * unsignedPentagonal 1 q * unsignedPsi 2 q +
            unsignedPsi 0 q * unsignedPentagonal 3 q) :=
  ⟨four_mul_unsignedPsi_zero_mul_unsignedPentagonal_one_mul_ramanujanT_one hq,
    four_mul_unsignedPsi_zero_mul_unsignedPentagonal_one_mul_triangularWeightedSeries_two hq⟩

end Papers.arxiv_2304_13978

end
