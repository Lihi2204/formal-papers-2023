module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Haubold, Sven Beuchler, Joachim
   Schöberl, "High Order Biorthogonal Functions in \({H}\)(curl)", arXiv:2310.06986,
   https://arxiv.org/abs/2310.06986, DOI: https://doi.org/10.1137/23m1606794. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Orthogonal Polynomial Preliminaries

This module formalizes the one-dimensional orthogonal polynomial identities and weighted scalar
products used throughout `arXiv:2310.06986`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_06986.jacobiPoly_rodrigues`: Rodrigues representation of Jacobi
  polynomials on `(-1, 1)`.
* `Papers.arxiv_2310_06986.integratedJacobiPoly`,
  `Papers.arxiv_2310_06986.legendrePoly`,
  `Papers.arxiv_2310_06986.integratedLegendrePoly`: integrated Jacobi, Legendre, and
  integrated Legendre polynomials over `ℝ` with derivative, integral, and Jacobi-factorization
  identities.
* `Papers.arxiv_2310_06986.jacobiWeightIntegral`,
  `Papers.arxiv_2310_06986.jacobiWeightIntegral_eq_gamma`,
  `Papers.arxiv_2310_06986.jacobiWeightIntegral_beta_zero`,
  `Papers.arxiv_2310_06986.jacobiWeightIntegral_beta_one`: weighted `L²` orthogonality of
  Jacobi polynomials and specializations at `β ∈ {0, 1}`.
* `Papers.arxiv_2310_06986.integral_integratedLegendrePoly_mul_jacobi_one_one`,
  `Papers.arxiv_2310_06986.integral_half_one_sub_pow_mul_jacobi_zero`,
  `Papers.arxiv_2310_06986.integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi`:
  one-dimensional Duffy-weighted orthogonal pairings.

## Source correspondence

* Section 2 (`sec:Prem`, `main.tex:121-164`): `def:Jacobi` (`jacobiPoly_rodrigues`),
  `def:IntJac` (`integratedJacobiPoly`, `eval_integratedJacobiPoly_eq_integral`),
  `eq:defLeg` (`legendrePoly`, `integratedLegendrePoly`), `Orthogonality2`
  (`jacobiWeightIntegral_eq_gamma`), `Orthogonality` (`jacobiWeightIntegral_beta_zero`,
  `jacobiWeightIntegral_beta_one`), and `dual:IntLeg` (`integratedLegendrePoly_eq_jacobi_one_one`,
  `eval_integratedJacobiPoly_pos`).

## Formalization Notes

In `def:IntJac` (`main.tex:132`), the base-case display reads `\hat{P}_1^\alpha(x) = 1` as a
typographical slip for `\hat{P}_0^\alpha(x) = 1`; similarly, in `dual:IntLeg` (`main.tex:162`),
the denominator `n` in `\hat{P}_i^\alpha(x) = \frac{1+x}{n} P_{i-1}^{(\alpha-1,1)}(x)` is a
typographical slip for `i`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_06986

open PaperLib Polynomial MeasureTheory

/-! ### Rodrigues representation of Jacobi polynomials -/

/-- Rodrigues' differentiation formula expressing the classical Jacobi polynomial
`P_n^{(α, β)}(x)` on `(-1, 1)` in terms of the `n`-th derivative of
`(1 - t)^α (1 + t)^β (t^2 - 1)^n`. -/
theorem jacobiPoly_rodrigues (α β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (Polynomial.jacobiPoly ℝ α β n).eval x =
      1 / ((2 : ℝ) ^ n * (n.factorial : ℝ) * (1 - x) ^ α * (1 + x) ^ β) *
        iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β * (t ^ 2 - 1) ^ n) x := by
  have hrod := Polynomial.jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv α β n hx
  rw [Polynomial.jacobiWeight_def] at hrod
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hw1 : (1 - x) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1x α).ne'
  have hw2 : (1 + x) ^ β ≠ 0 := (Real.rpow_pos_of_pos hx1 β).ne'
  have heq : (fun t : ℝ ↦ (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) =ᶠ[nhds x]
      (fun t : ℝ ↦ (-1 : ℝ) ^ n * ((1 - t) ^ α * (1 + t) ^ β * (t ^ 2 - 1) ^ n)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [Real.rpow_add (sub_pos.mpr ht.2), Real.rpow_add (by linarith [ht.1]),
      Real.rpow_natCast, Real.rpow_natCast]
    have hsq : (1 - t) ^ n * (1 + t) ^ n = (-1 : ℝ) ^ n * (t ^ 2 - 1) ^ n := by
      rw [← mul_pow, ← mul_pow]; congr 1; ring
    calc (1 - t) ^ α * (1 - t) ^ n * ((1 + t) ^ β * (1 + t) ^ n)
        = (1 - t) ^ α * (1 + t) ^ β * ((1 - t) ^ n * (1 + t) ^ n) := by ring
      _ = (-1 : ℝ) ^ n * ((1 - t) ^ α * (1 + t) ^ β * (t ^ 2 - 1) ^ n) := by rw [hsq]; ring
  have hcont : ContDiffAt ℝ n
      (fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β * (t ^ 2 - 1) ^ n) x :=
    ((((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne h1x.ne').mul
      ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne hx1.ne')).mul
      (((contDiffAt_id.pow 2).sub contDiffAt_const).pow n)).of_le le_top
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_const_mul ((-1 : ℝ) ^ n) hcont] at hrod
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ (a := (2 : ℝ) ^ n * (n.factorial : ℝ) * (1 - x) ^ α * (1 + x) ^ β)
    (by positivity)
  calc (2 : ℝ) ^ n * (n.factorial : ℝ) * (1 - x) ^ α * (1 + x) ^ β *
        (Polynomial.jacobiPoly ℝ α β n).eval x
      = (2 : ℝ) ^ n * (n.factorial : ℝ) *
          ((1 - x) ^ α * (1 + x) ^ β * (Polynomial.jacobiPoly ℝ α β n).eval x) := by ring
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β * (t ^ 2 - 1) ^ n) x := by
          rw [hrod]; field_simp
    _ = (2 : ℝ) ^ n * (n.factorial : ℝ) * (1 - x) ^ α * (1 + x) ^ β *
          (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ) * (1 - x) ^ α * (1 + x) ^ β) *
            iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β * (t ^ 2 - 1) ^ n) x) := by
          rw [hsign]; field_simp

/-! ### Integrated Jacobi, Legendre, and integrated Legendre polynomials -/

/-- The integrated Jacobi polynomial `\hat{P}_n^α` over `ℝ`, normalized by `\hat{P}_0^α = 1` and
`\hat{P}_{m+1}^α(x) = ((1 + x) / (m + 1)) P_m^{(α - 1, 1)}(x)`. -/
noncomputable def integratedJacobiPoly (α : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | m + 1 =>
      Polynomial.C (1 / ((m : ℝ) + 1)) * (Polynomial.X + 1) *
        Polynomial.jacobiPoly ℝ (α - 1) 1 m

/-- Explicit pattern-matching characterization of `integratedJacobiPoly`. -/
theorem integratedJacobiPoly_def (α : ℝ) (n : ℕ) :
    integratedJacobiPoly α n =
      match n with
      | 0 => 1
      | m + 1 =>
          Polynomial.C (1 / ((m : ℝ) + 1)) * (Polynomial.X + 1) *
            Polynomial.jacobiPoly ℝ (α - 1) 1 m := by
  cases n <;> rfl

/-- The degree-zero integrated Jacobi polynomial is identically `1`. -/
@[simp]
theorem integratedJacobiPoly_zero (α : ℝ) : integratedJacobiPoly α 0 = 1 := by rfl

/-- Factorization of `integratedJacobiPoly α n` for `1 ≤ n` in terms of `(X + 1)` and
`jacobiPoly ℝ (α - 1) 1 (n - 1)`. -/
theorem integratedJacobiPoly_pos_eq (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    integratedJacobiPoly α n =
      Polynomial.C (1 / (n : ℝ)) * (Polynomial.X + 1) *
        Polynomial.jacobiPoly ℝ (α - 1) 1 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [integratedJacobiPoly]

/-- Pointwise evaluation formula for `integratedJacobiPoly α n` at positive index `1 ≤ n`. -/
theorem eval_integratedJacobiPoly_pos (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (integratedJacobiPoly α n).eval x =
      (1 + x) / (n : ℝ) * (Polynomial.jacobiPoly ℝ (α - 1) 1 (n - 1)).eval x := by
  rw [integratedJacobiPoly_pos_eq α hn]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

/-- The derivative of `integratedJacobiPoly α n` for `1 ≤ n` is `jacobiPoly ℝ α 0 (n - 1)`. -/
@[simp]
theorem derivative_integratedJacobiPoly (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (integratedJacobiPoly α n).derivative = Polynomial.jacobiPoly ℝ α 0 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hshift := Polynomial.jacobiPoly_differential_shift (K := ℝ) (α - 1) 1 m
  rw [sub_add_cancel, sub_self] at hshift
  have hinner : (Polynomial.X + 1) * (Polynomial.jacobiPoly ℝ (α - 1) 1 m).derivative +
      Polynomial.jacobiPoly ℝ (α - 1) 1 m =
      Polynomial.C ((m : ℝ) + 1) * Polynomial.jacobiPoly ℝ α 0 m := by
    simpa [Polynomial.C_1] using hshift
  have hX : (Polynomial.X + 1 : ℝ[X]).derivative = 1 := by simp
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [integratedJacobiPoly_pos_eq α hn, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    mul_assoc, Polynomial.derivative_C_mul, Polynomial.derivative_mul, hX, one_mul,
    add_comm (Polynomial.jacobiPoly ℝ (α - 1) 1 m), hinner, ← mul_assoc, ← Polynomial.C_mul,
    one_div_mul_cancel hm, Polynomial.C_1, one_mul]

/-- Every integrated Jacobi polynomial of positive index vanishes at `-1`. -/
@[simp]
theorem eval_neg_one_integratedJacobiPoly (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (integratedJacobiPoly α n).eval (-1) = 0 := by
  rw [eval_integratedJacobiPoly_pos α hn]; simp

/-- Integral representation `\hat{P}_n^α(x) = ∫_{-1}^x P_{n-1}^{(α, 0)}(t) dt` for `1 ≤ n`. -/
theorem eval_integratedJacobiPoly_eq_integral (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (integratedJacobiPoly α n).eval x =
      ∫ t in (-1 : ℝ)..x, (Polynomial.jacobiPoly ℝ α 0 (n - 1)).eval t := by
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ (integratedJacobiPoly α n).eval s)
        ((Polynomial.jacobiPoly ℝ α 0 (n - 1)).eval t) t := by
    intro t _
    simpa [derivative_integratedJacobiPoly α hn] using (integratedJacobiPoly α n).hasDerivAt t
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (Polynomial.jacobiPoly ℝ α 0 (n - 1)).eval t) volume (-1) x :=
    (Polynomial.jacobiPoly ℝ α 0 (n - 1)).continuous.intervalIntegrable (-1) x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    eval_neg_one_integratedJacobiPoly α hn, sub_zero]

/-- Degree bound `natDegree (integratedJacobiPoly α n) ≤ n`. -/
theorem natDegree_integratedJacobiPoly_le (α : ℝ) (n : ℕ) :
    (integratedJacobiPoly α n).natDegree ≤ n := by
  cases n with
  | zero => simp
  | succ m =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [integratedJacobiPoly_pos_eq α hm1, Nat.add_sub_cancel]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (Polynomial.C (1 / ((m + 1 : ℕ) : ℝ)) * (Polynomial.X + 1)).natDegree ≤ 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      compute_degree
    have h2 := Polynomial.natDegree_jacobiPoly_le ℝ (α - 1) 1 m
    exact (Nat.add_le_add h1 h2).trans (by omega)

/-- The classical Legendre polynomial `L_n = P_n^{(0, 0)}` over `ℝ`. -/
noncomputable def legendrePoly (n : ℕ) : ℝ[X] :=
  Polynomial.jacobiPoly ℝ 0 0 n

/-- Definitional unfolding of `legendrePoly` as `jacobiPoly ℝ 0 0`. -/
theorem legendrePoly_def (n : ℕ) : legendrePoly n = Polynomial.jacobiPoly ℝ 0 0 n := by rfl

/-- Compatibility of `legendrePoly` with the rational polynomial `Polynomial.legendre`. -/
theorem legendrePoly_eq_map_legendre (n : ℕ) :
    legendrePoly n = (Polynomial.legendre n).map (algebraMap ℚ ℝ) :=
  (Polynomial.legendre_map_eq_jacobiPoly ℝ n).symm

/-- The degree-zero Legendre polynomial is `1`. -/
@[simp]
theorem legendrePoly_zero : legendrePoly 0 = 1 :=
  Polynomial.jacobiPoly_zero ℝ 0 0

/-- The degree-one Legendre polynomial is `X`. -/
@[simp]
theorem legendrePoly_one : legendrePoly 1 = Polynomial.X := by
  simp [legendrePoly_def, Polynomial.jacobiPoly_one]

/-- Every Legendre polynomial evaluates to `1` at `1`. -/
@[simp]
theorem eval_one_legendrePoly (n : ℕ) : (legendrePoly n).eval 1 = 1 := by
  rw [legendrePoly_eq_map_legendre, Polynomial.eval_map, ← Polynomial.aeval_def,
    Polynomial.aeval_one_legendre]

/-- Value of `legendrePoly n` at `-1`. -/
@[simp]
theorem eval_neg_one_legendrePoly (n : ℕ) : (legendrePoly n).eval (-1) = (-1 : ℝ) ^ n := by
  rw [legendrePoly_eq_map_legendre, Polynomial.eval_map, ← Polynomial.aeval_def,
    Polynomial.aeval_neg_one_legendre]

/-- Parity relation `L_n(-x) = (-1)^n L_n(x)`. -/
theorem eval_neg_legendrePoly (n : ℕ) (x : ℝ) :
    (legendrePoly n).eval (-x) = (-1 : ℝ) ^ n * (legendrePoly n).eval x :=
  Polynomial.jacobiPoly_eval_neg ℝ 0 0 n x

/-- Exact degree `natDegree (legendrePoly n) = n`. -/
@[simp]
theorem natDegree_legendrePoly (n : ℕ) : (legendrePoly n).natDegree = n :=
  Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) n

/-- The integrated Legendre polynomial `\hat{L}_n = \hat{P}_n^0` over `ℝ`. -/
noncomputable def integratedLegendrePoly (n : ℕ) : ℝ[X] :=
  integratedJacobiPoly 0 n

/-- Definitional unfolding of `integratedLegendrePoly` as `integratedJacobiPoly 0`. -/
theorem integratedLegendrePoly_def (n : ℕ) :
    integratedLegendrePoly n = integratedJacobiPoly 0 n := by rfl

/-- The index-zero integrated Legendre polynomial is `1`. -/
@[simp]
theorem integratedLegendrePoly_zero : integratedLegendrePoly 0 = 1 := by rfl

/-- The index-one integrated Legendre polynomial is `X + 1`. -/
@[simp]
theorem integratedLegendrePoly_one : integratedLegendrePoly 1 = Polynomial.X + 1 := by
  simp [integratedLegendrePoly_def, integratedJacobiPoly_def]

/-- Identification of `integratedLegendrePoly n` for `1 ≤ n` with the quadrature integrated
Legendre polynomial `Quadrature.integratedLegendre (n - 1)`. -/
theorem integratedLegendrePoly_eq_quadrature {n : ℕ} (hn : 1 ≤ n) :
    integratedLegendrePoly n = Quadrature.integratedLegendre (n - 1) := by
  have hder : (integratedLegendrePoly n - Quadrature.integratedLegendre (n - 1)).derivative =
      0 := by
    rw [Polynomial.derivative_sub, integratedLegendrePoly_def,
      derivative_integratedJacobiPoly 0 hn, Quadrature.derivative_integratedLegendre, sub_self]
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.derivative_eq_zero.mp hder)
  have hc0 : c = 0 := by
    have hev := congrArg (Polynomial.eval (-1)) hc
    rw [Polynomial.eval_C, Polynomial.eval_sub, integratedLegendrePoly_def,
      eval_neg_one_integratedJacobiPoly 0 hn, Quadrature.eval_neg_one_integratedLegendre,
      sub_self] at hev
    exact hev
  rw [hc0, map_zero] at hc
  exact sub_eq_zero.mp hc.symm

/-- Derivative of `integratedLegendrePoly n` for `1 ≤ n`. -/
@[simp]
theorem derivative_integratedLegendrePoly {n : ℕ} (hn : 1 ≤ n) :
    (integratedLegendrePoly n).derivative = legendrePoly (n - 1) := by
  rw [integratedLegendrePoly_def, derivative_integratedJacobiPoly 0 hn, legendrePoly_def]

/-- Every integrated Legendre polynomial of index `1 ≤ n` vanishes at `-1`. -/
@[simp]
theorem eval_neg_one_integratedLegendrePoly {n : ℕ} (hn : 1 ≤ n) :
    (integratedLegendrePoly n).eval (-1) = 0 :=
  eval_neg_one_integratedJacobiPoly 0 hn

/-- Every integrated Legendre polynomial of index `2 ≤ n` vanishes at `1`. -/
@[simp]
theorem eval_one_integratedLegendrePoly {n : ℕ} (hn : 2 ≤ n) :
    (integratedLegendrePoly n).eval 1 = 0 := by
  rw [integratedLegendrePoly_eq_quadrature (by omega), Quadrature.eval_one_integratedLegendre]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Integral representation `\hat{L}_n(x) = ∫_{-1}^x L_{n-1}(t) dt` for `1 ≤ n`. -/
theorem eval_integratedLegendrePoly_eq_integral {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (integratedLegendrePoly n).eval x = ∫ t in (-1 : ℝ)..x, (legendrePoly (n - 1)).eval t :=
  eval_integratedJacobiPoly_eq_integral 0 hn x

/-- Polynomial identity `\hat{L}_i(X) = ((X^2 - 1) / (2(i - 1))) P_{i-2}^{(1, 1)}(X)` for
`2 ≤ i`. -/
theorem integratedLegendrePoly_eq_jacobi_one_one {i : ℕ} (hi : 2 ≤ i) :
    integratedLegendrePoly i =
      Polynomial.C (1 / (2 * ((i : ℝ) - 1))) * (Polynomial.X ^ 2 - 1) *
        Polynomial.jacobiPoly ℝ 1 1 (i - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  rw [integratedLegendrePoly_def, integratedJacobiPoly_pos_eq 0 (by omega)]
  have h0 : (0 : ℝ) - 1 = -1 := by norm_num
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [h0, hsub1, hsub2, Polynomial.jacobiPoly_neg_one_succ (K := ℝ) 1 m]
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hcast : ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 := by push_cast; ring
  have hc : (1 / ((m + 2 : ℕ) : ℝ)) * (((m : ℝ) + 1 + 1) / (2 * ((m : ℝ) + 1))) =
      1 / (2 * (((m + 2 : ℕ) : ℝ) - 1)) := by
    rw [hcast]; push_cast; field_simp; ring
  calc Polynomial.C (1 / ((m + 2 : ℕ) : ℝ)) * (Polynomial.X + 1) *
        (Polynomial.C (((m : ℝ) + 1 + 1) / (2 * ((m : ℝ) + 1))) * (Polynomial.X - 1) *
          Polynomial.jacobiPoly ℝ 1 1 m)
      = (Polynomial.C (1 / ((m + 2 : ℕ) : ℝ)) *
          Polynomial.C (((m : ℝ) + 1 + 1) / (2 * ((m : ℝ) + 1)))) *
          ((Polynomial.X + 1) * (Polynomial.X - 1)) * Polynomial.jacobiPoly ℝ 1 1 m := by ring
    _ = Polynomial.C (1 / (2 * (((m + 2 : ℕ) : ℝ) - 1))) * (Polynomial.X ^ 2 - 1) *
          Polynomial.jacobiPoly ℝ 1 1 m := by rw [← Polynomial.C_mul, hc]; ring

/-- Pointwise evaluation of `\hat{L}_i(x)` in terms of `(x^2 - 1)` and `P_{i-2}^{(1, 1)}(x)` for
`2 ≤ i`. -/
theorem eval_integratedLegendrePoly_eq_jacobi_one_one {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    (integratedLegendrePoly i).eval x =
      (x ^ 2 - 1) / (2 * ((i : ℝ) - 1)) * (Polynomial.jacobiPoly ℝ 1 1 (i - 2)).eval x := by
  rw [integratedLegendrePoly_eq_jacobi_one_one hi]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- Three-term combination `x L_{i-1}(x) - i \hat{L}_i(x) = L_{i-2}(x)` for `2 ≤ i`. -/
theorem mul_eval_legendrePoly_sub_integratedLegendrePoly {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    x * (legendrePoly (i - 1)).eval x - (i : ℝ) * (integratedLegendrePoly i).eval x =
      (legendrePoly (i - 2)).eval x := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  have hquad : (integratedLegendrePoly (m + 2)).eval x =
      1 / (2 * (m : ℝ) + 3) * ((legendrePoly (m + 2)).eval x - (legendrePoly m).eval x) := by
    rw [integratedLegendrePoly_eq_quadrature (by omega)]
    change (Quadrature.integratedLegendre (m + 1)).eval x = _
    rw [Quadrature.integratedLegendre_succ, legendrePoly_def, legendrePoly_def]; simp
  have hrec := Polynomial.aeval_legendre_mul_add_two (R := ℝ) m x
  simp only [Polynomial.aeval_legendre_eq_eval_jacobiPoly, ← legendrePoly_def] at hrec
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, hquad]
  have hden : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  push_cast
  apply mul_left_cancel₀ hden
  calc (2 * (m : ℝ) + 3) * (x * (legendrePoly (m + 1)).eval x -
        ((m : ℝ) + 2) * (1 / (2 * (m : ℝ) + 3) *
          ((legendrePoly (m + 2)).eval x - (legendrePoly m).eval x)))
      = (2 * (m : ℝ) + 3) * x * (legendrePoly (m + 1)).eval x -
          ((m : ℝ) + 2) * (legendrePoly (m + 2)).eval x +
          ((m : ℝ) + 2) * (legendrePoly m).eval x := by field_simp; ring
    _ = (2 * (m : ℝ) + 3) * (legendrePoly m).eval x := by linarith [hrec]

/-- Degree bound `natDegree (integratedLegendrePoly n) ≤ n`. -/
theorem natDegree_integratedLegendrePoly_le (n : ℕ) :
    (integratedLegendrePoly n).natDegree ≤ n :=
  natDegree_integratedJacobiPoly_le 0 n

/-! ### Weighted Jacobi orthogonality -/

/-- Weighted `L²` pairing `I_{n, m}^{(α, β)} = ∫_{-1}^1 (1 - x)^α (1 + x)^β P_n^{(α, β)}(x)
P_m^{(α, β)}(x) dx`. -/
noncomputable def jacobiWeightIntegral (α β : ℝ) (n m : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    (1 - x) ^ α * (1 + x) ^ β *
      (Polynomial.jacobiPoly ℝ α β n).eval x * (Polynomial.jacobiPoly ℝ α β m).eval x

/-- Definitional integral formula for `jacobiWeightIntegral`. -/
theorem jacobiWeightIntegral_def (α β : ℝ) (n m : ℕ) :
    jacobiWeightIntegral α β n m =
      ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β *
          (Polynomial.jacobiPoly ℝ α β n).eval x * (Polynomial.jacobiPoly ℝ α β m).eval x := by
  rfl

/-- Exact Gamma-function formula for the weighted Jacobi pairing `jacobiWeightIntegral α β n m`
for `-1 < α`, `-1 < β`, and `n ≠ 0 ∨ α + β + 1 ≠ 0`. -/
theorem jacobiWeightIntegral_eq_gamma {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n m : ℕ)
    (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    jacobiWeightIntegral α β n m =
      if n = m then
        2 ^ (α + β + 1) / (2 * (n : ℝ) + α + β + 1) *
          (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
            ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + α + β + 1)))
      else 0 := by
  rw [jacobiWeightIntegral_def]
  split_ifs with hnm
  · subst hnm
    have hsq : (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β *
          (Polynomial.jacobiPoly ℝ α β n).eval x * (Polynomial.jacobiPoly ℝ α β n).eval x) =
        (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β *
          ((Polynomial.jacobiPoly ℝ α β n).eval x) ^ 2) := by ext x; ring
    rw [hsq, Polynomial.integral_jacobiPoly_sq hα hβ n hn,
      mul_comm (Real.Gamma ((n : ℝ) + α + β + 1)) (n.factorial : ℝ)]
  · exact Polynomial.integral_jacobiPoly_mul_eq_zero hα hβ hnm

/-- Weighted Jacobi orthogonality formula specialized to `β = 0` for `-1 < α`. -/
theorem jacobiWeightIntegral_beta_zero {α : ℝ} (hα : -1 < α) (n m : ℕ) :
    jacobiWeightIntegral α 0 n m =
      if n = m then 2 ^ (α + 1) / (2 * (n : ℝ) + α + 1) else 0 := by
  rw [jacobiWeightIntegral_eq_gamma hα (by norm_num) n m (Or.inr (by linarith))]
  split_ifs with hnm
  · have hfac : Real.Gamma ((n : ℝ) + 0 + 1) = (n.factorial : ℝ) := by
      rw [add_zero]; exact Real.Gamma_nat_eq_factorial n
    have hgpos : 0 < Real.Gamma ((n : ℝ) + α + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hfpos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hden : 2 * (n : ℝ) + α + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hfac, show (n : ℝ) + α + 0 + 1 = (n : ℝ) + α + 1 by ring,
      show α + 0 + 1 = α + 1 by ring, show 2 * (n : ℝ) + α + 0 + 1 = 2 * (n : ℝ) + α + 1 by ring]
    field_simp [hgpos.ne', hfpos.ne', hden]
  · rfl

/-- Weighted Jacobi orthogonality formula specialized to `β = 1` for `-1 < α`. -/
theorem jacobiWeightIntegral_beta_one {α : ℝ} (hα : -1 < α) (n m : ℕ) :
    jacobiWeightIntegral α 1 n m =
      if n = m then
        2 ^ (α + 2) / (2 * (n : ℝ) + α + 2) * (((n : ℝ) + 1) / ((n : ℝ) + α + 1))
      else 0 := by
  rw [jacobiWeightIntegral_eq_gamma hα (by norm_num) n m (Or.inr (by linarith))]
  split_ifs with hnm
  · have hfac : Real.Gamma ((n : ℝ) + 1 + 1) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [show (n : ℝ) + 1 + 1 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial (n + 1), Nat.factorial_succ]
      push_cast; ring
    have ha : (n : ℝ) + α + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hg : Real.Gamma ((n : ℝ) + α + 1 + 1) =
        ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + α + 1) := Real.Gamma_add_one ha
    have hgpos : 0 < Real.Gamma ((n : ℝ) + α + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hfpos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hden : 2 * (n : ℝ) + α + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hfac, hg, show α + 1 + 1 = α + 2 by ring,
      show 2 * (n : ℝ) + α + 1 + 1 = 2 * (n : ℝ) + α + 2 by ring]
    field_simp [hgpos.ne', hfpos.ne', ha, hden]
  · rfl

/-! ### One-dimensional Legendre, Jacobi, and cancellation integrals -/

/-- Unweighted `L²` orthogonality of Legendre polynomials on `[-1, 1]`. -/
theorem integral_legendrePoly_mul (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendrePoly m).eval x * (legendrePoly n).eval x =
      if m = n then 2 / (2 * (n : ℝ) + 1) else 0 := by
  simpa [legendrePoly_def, Polynomial.aeval_legendre_eq_eval_jacobiPoly] using
    Polynomial.integral_aeval_legendre_mul m n

/-- Every Legendre polynomial of positive degree has mean zero on `[-1, 1]`. -/
theorem integral_legendrePoly_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (-1 : ℝ)..1, (legendrePoly k).eval x = 0 := by
  have h1 : (fun x : ℝ ↦ (legendrePoly k).eval x) =
      (fun x : ℝ ↦ (legendrePoly 0).eval x * (legendrePoly k).eval x) := by ext x; simp
  rw [h1, integral_legendrePoly_mul]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Pairing of the integrated Legendre polynomial `\hat{L}_i` against `P_{k-2}^{(1, 1)}` on
`[-1, 1]` for `2 ≤ i` and `2 ≤ k`. -/
theorem integral_integratedLegendrePoly_mul_jacobi_one_one {i k : ℕ} (hi : 2 ≤ i) (hk : 2 ≤ k) :
    ∫ x in (-1 : ℝ)..1,
        (integratedLegendrePoly i).eval x * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x =
      if i = k then -4 / ((k : ℝ) * (2 * (k : ℝ) - 1)) else 0 := by
  have hfun : (fun x : ℝ ↦ (integratedLegendrePoly i).eval x *
        (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x) =
      (fun x : ℝ ↦ (-1 / (2 * ((i : ℝ) - 1))) *
        ((1 - x) ^ (1 : ℝ) * (1 + x) ^ (1 : ℝ) *
          (Polynomial.jacobiPoly ℝ 1 1 (i - 2)).eval x *
          (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x)) := by
    ext x; rw [eval_integratedLegendrePoly_eq_jacobi_one_one hi, Real.rpow_one, Real.rpow_one]; ring
  rw [hfun, intervalIntegral.integral_const_mul, ← jacobiWeightIntegral_def,
    jacobiWeightIntegral_beta_one (by norm_num)]
  split_ifs with h1 h2 h2 <;> try omega
  · subst h2
    have hcast : ((i - 2 : ℕ) : ℝ) = (i : ℝ) - 2 := by rw [Nat.cast_sub hi, Nat.cast_ofNat]
    have hi_le : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hi0 : (i : ℝ) ≠ 0 := by linarith
    have hi1 : (i : ℝ) - 1 ≠ 0 := by linarith
    have hi2 : 2 * (i : ℝ) - 1 ≠ 0 := by linarith
    rw [hcast]; norm_num; field_simp; ring
  · simp

/-- Weighted orthogonality of `jacobiPoly ℝ s 0` against `((1 - y) / 2)^s` on `[-1, 1]` for
`1 ≤ j` and `1 ≤ l`. -/
theorem integral_half_one_sub_pow_mul_jacobi_zero (s : ℕ) {j l : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) :
    ∫ y in (-1 : ℝ)..1,
        ((1 - y) / 2) ^ s * (Polynomial.jacobiPoly ℝ (s : ℝ) 0 (j - 1)).eval y *
          (Polynomial.jacobiPoly ℝ (s : ℝ) 0 (l - 1)).eval y =
      if j = l then 2 / (2 * (l : ℝ) + (s : ℝ) - 1) else 0 := by
  have hfun : (fun y : ℝ ↦ ((1 - y) / 2) ^ s *
        (Polynomial.jacobiPoly ℝ (s : ℝ) 0 (j - 1)).eval y *
        (Polynomial.jacobiPoly ℝ (s : ℝ) 0 (l - 1)).eval y) =
      (fun y : ℝ ↦ (1 / (2 : ℝ) ^ s) *
        ((1 - y) ^ (s : ℝ) * (1 + y) ^ (0 : ℝ) *
          (Polynomial.jacobiPoly ℝ (s : ℝ) 0 (j - 1)).eval y *
          (Polynomial.jacobiPoly ℝ (s : ℝ) 0 (l - 1)).eval y)) := by
    ext y; rw [Real.rpow_natCast, Real.rpow_zero, div_pow]; ring
  rw [hfun, intervalIntegral.integral_const_mul, ← jacobiWeightIntegral_def,
    jacobiWeightIntegral_beta_zero (by linarith [Nat.cast_nonneg (α := ℝ) s])]
  split_ifs with h1 h2 h2 <;> try omega
  · subst h2
    have hpow : (2 : ℝ) ^ ((s : ℝ) + 1) = (2 : ℝ) ^ s * 2 := by
      rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one]
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
    have h2s : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
    rw [hpow, hcast]; field_simp; ring
  · simp

/-- Duffy-weighted pairing of `integratedJacobiPoly s j` against `jacobiPoly ℝ (s - 1) 1 (l - 1)`
with weight `((1 - y) / 2)^(s - 1)` for `1 ≤ s`, `1 ≤ j`, and `1 ≤ l`. -/
theorem integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi {s j l : ℕ} (hs : 1 ≤ s)
    (hj : 1 ≤ j) (hl : 1 ≤ l) :
    ∫ y in (-1 : ℝ)..1,
        ((1 - y) / 2) ^ (s - 1) * (integratedJacobiPoly (s : ℝ) j).eval y *
          (Polynomial.jacobiPoly ℝ ((s : ℝ) - 1) 1 (l - 1)).eval y =
      if j = l then 4 / ((2 * (l : ℝ) + (s : ℝ) - 1) * ((l : ℝ) + (s : ℝ) - 1)) else 0 := by
  have hs_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
  have hfun : (fun y : ℝ ↦ ((1 - y) / 2) ^ (s - 1) *
        (integratedJacobiPoly (s : ℝ) j).eval y *
        (Polynomial.jacobiPoly ℝ ((s : ℝ) - 1) 1 (l - 1)).eval y) =
      (fun y : ℝ ↦ (1 / ((2 : ℝ) ^ (s - 1) * (j : ℝ))) *
        ((1 - y) ^ ((s : ℝ) - 1) * (1 + y) ^ (1 : ℝ) *
          (Polynomial.jacobiPoly ℝ ((s : ℝ) - 1) 1 (j - 1)).eval y *
          (Polynomial.jacobiPoly ℝ ((s : ℝ) - 1) 1 (l - 1)).eval y)) := by
    ext y
    rw [eval_integratedJacobiPoly_pos (s : ℝ) hj, ← hs_cast, Real.rpow_natCast, Real.rpow_one,
      div_pow]
    ring
  have hs_le : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  rw [hfun, intervalIntegral.integral_const_mul, ← jacobiWeightIntegral_def,
    jacobiWeightIntegral_beta_one (by linarith)]
  split_ifs with h1 h2 h2 <;> try omega
  · subst h2
    have hpow : (2 : ℝ) ^ ((s : ℝ) - 1 + 2) = (2 : ℝ) ^ (s - 1) * 4 := by
      rw [show (s : ℝ) - 1 + 2 = ((s - 1 : ℕ) : ℝ) + 2 by rw [hs_cast],
        Real.rpow_add two_pos, Real.rpow_natCast]
      norm_num
    have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
    have hj_le : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have h2s : (2 : ℝ) ^ (s - 1) ≠ 0 := pow_ne_zero (s - 1) two_ne_zero
    have hj0 : (j : ℝ) ≠ 0 := by linarith
    have hden1 : 2 * (j : ℝ) + (s : ℝ) - 1 ≠ 0 := by linarith
    have hden2 : (j : ℝ) + (s : ℝ) - 1 ≠ 0 := by linarith
    rw [hpow, hj_cast,
      show 2 * ((j : ℝ) - 1) + ((s : ℝ) - 1) + 2 = 2 * (j : ℝ) + (s : ℝ) - 1 by ring,
      show (j : ℝ) - 1 + ((s : ℝ) - 1) + 1 = (j : ℝ) + (s : ℝ) - 1 by ring,
      show (j : ℝ) - 1 + 1 = (j : ℝ) by ring]
    field_simp
  · simp


/-! ### Preliminary display counterexamples (`def:IntJac`, `dual:IntLeg`) -/

/-- Counterexample to the base-case display `\hat{P}_1^α(x) = 1` alongside
`\hat{P}_n^α(x) = ∫_{-1}^x P_{n-1}^{(α, 0)}(t) dt` (`main.tex:132`): at `n = 1` and `x = -1`,
the integral equals `0 ≠ 1` (the intended base case is `\hat{P}_0^α(x) = 1`). -/
theorem integral_jacobiPoly_zero_at_neg_one_ne_one (α : ℝ) :
    (∫ t in (-1 : ℝ)..(-1 : ℝ), (Polynomial.jacobiPoly ℝ α 0 0).eval t) ≠ 1 := by
  simp

/-- Counterexample to the unbound denominator `n` in
`\hat{P}_i^α(x) = ((1 + x) / n) P_{i-1}^{(α - 1, 1)}(x)` (`main.tex:162`): at `α = 1`, `i = 2`,
`n = 1`, and `x = 1`, `\hat{P}_2^1(1) = 2` whereas `((1 + 1) / 1) P_1^{(0, 1)}(1) = 4`. -/
theorem eval_integratedJacobiPoly_ne_unbound_denom :
    (integratedJacobiPoly 1 2).eval 1 ≠
      (1 + (1 : ℝ)) / (1 : ℝ) * (Polynomial.jacobiPoly ℝ (1 - 1) 1 (2 - 1)).eval 1 := by
  rw [eval_integratedJacobiPoly_pos 1 (by omega : 1 ≤ 2)]
  simp [Polynomial.jacobiPoly_one]
  norm_num


end Papers.arxiv_2310_06986
