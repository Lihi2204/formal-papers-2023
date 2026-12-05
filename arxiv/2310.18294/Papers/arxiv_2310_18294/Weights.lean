module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan EF Díaz, Ana
   Foulquié Moreno, Manuel Mañas, "Hypergeometric Expressions for Type I Jacobi-Pi\~neiro
   Orthogonal Polynomials with Arbitrary Number of Weights", arXiv:2310.18294,
   https://arxiv.org/abs/2310.18294, DOI: https://doi.org/10.1090/bproc/225. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18294.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Classical Multiple Orthogonal Weights, Moments, and Hypergeometric Polynomial Families

Classical weight families, exact Beta/Gamma moment formulas, and explicit hypergeometric polynomial
definitions for type I Jacobi--Piñeiro and type I Laguerre of the first kind multiple orthogonal
polynomials with an arbitrary number `p` of weights, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_18294.jacobiPineiroWeight`, `Papers.arxiv_2310_18294.jacobiPineiroMeasure`:
  weight functions `x ^ (α i)` and density measure `(1 - x) ^ β dx` on `[0, 1]`, with exact
  Beta-function moment evaluation (`integral_interval_jacobiPineiro_moment`,
  `integral_jacobiPineiro_moment`) and polynomial integral expansion
  (`integral_jacobiPineiro_poly_eq_sum`).
* `Papers.arxiv_2310_18294.laguerreIWeight`: weight functions `exp (-x) * x ^ (α i)` on
  `[0, ∞)`, with exact Gamma-function moment evaluation (`integral_laguerreI_moment`) and
  polynomial integral expansion (`integral_laguerreI_poly_eq_sum`).
* `Papers.arxiv_2310_18294.jacobiPineiroUpper`, `Papers.arxiv_2310_18294.jacobiPineiroLower`,
  `Papers.arxiv_2310_18294.jacobiPineiroTypeIPoly`: parameter vectors and polynomial tuple
  `P_{\vec n}^{(i)}(x; α_1, …, α_p, β)` for type I Jacobi--Piñeiro multiple orthogonal polynomials,
  with generalized hypergeometric evaluation (`jacobiPineiroTypeIPoly_eval`) and degree bounds.
* `Papers.arxiv_2310_18294.laguerreIUpper`, `Papers.arxiv_2310_18294.laguerreILower`,
  `Papers.arxiv_2310_18294.laguerreITypeIPoly`: parameter vectors and polynomial tuple
  `L_{\vec n}^{(i)}(x; α_1, …, α_p)` for type I Laguerre of the first kind multiple orthogonal
  polynomials, with generalized hypergeometric evaluation (`laguerreITypeIPoly_eval`) and degree
  bounds.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.18294`):

* `\label{WeightsJP}`: `Papers.arxiv_2310_18294.jacobiPineiroWeight`,
  `Papers.arxiv_2310_18294.jacobiPineiroMeasure`.
* `\label{MomentJP}`: `Papers.arxiv_2310_18294.integral_interval_jacobiPineiro_moment`,
  `Papers.arxiv_2310_18294.integral_jacobiPineiro_moment`.
* `\label{JPTypeI}`: `Papers.arxiv_2310_18294.jacobiPineiroUpper`,
  `Papers.arxiv_2310_18294.jacobiPineiroLower`,
  `Papers.arxiv_2310_18294.jacobiPineiroTypeIPoly`,
  `Papers.arxiv_2310_18294.jacobiPineiroTypeIPoly_eval`.
* `\label{WeightsLaguerreI}`: `Papers.arxiv_2310_18294.laguerreIWeight`,
  `Papers.arxiv_2310_18294.integrableOn_laguerreI_moment`,
  `Papers.arxiv_2310_18294.integral_laguerreI_moment`.
* `\label{LaguerreITypeI}`: `Papers.arxiv_2310_18294.laguerreIUpper`,
  `Papers.arxiv_2310_18294.laguerreILower`,
  `Papers.arxiv_2310_18294.laguerreITypeIPoly`,
  `Papers.arxiv_2310_18294.laguerreITypeIPoly_eval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_18294

open Finset MeasureTheory Polynomial
open scoped Nat

/-! ### Jacobi--Piñeiro weights, measure, and exact moments -/

/-- The `i`-th Jacobi--Piñeiro weight function `w_i(x) = x ^ (α i)`. -/
noncomputable def jacobiPineiroWeight {p : ℕ} (α : Fin p → ℝ) (i : Fin p) (x : ℝ) : ℝ :=
  x ^ (α i)

/-- Definitional expansion of `jacobiPineiroWeight`. -/
theorem jacobiPineiroWeight_def {p : ℕ} (α : Fin p → ℝ) (i : Fin p) :
    jacobiPineiroWeight α i = fun x ↦ x ^ (α i) := by
  rfl

/-- Pointwise evaluation of `jacobiPineiroWeight`. -/
@[simp, grind =]
theorem jacobiPineiroWeight_apply {p : ℕ} (α : Fin p → ℝ) (i : Fin p) (x : ℝ) :
    jacobiPineiroWeight α i x = x ^ (α i) := by
  rfl

/-- The Jacobi--Piñeiro reference measure `dμ(x) = (1 - x) ^ β dx` as a Lebesgue density measure. -/
noncomputable def jacobiPineiroMeasure (β : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal ((1 - x) ^ β))

/-- Definitional expansion of `jacobiPineiroMeasure`. -/
theorem jacobiPineiroMeasure_def (β : ℝ) :
    jacobiPineiroMeasure β = volume.withDensity (fun x ↦ ENNReal.ofReal ((1 - x) ^ β)) := by
  rfl

private lemma measurable_jacobiPineiroDensity (β : ℝ) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal ((1 - x) ^ β)) := by
  fun_prop

private lemma pow_mul_eval_mul_eq_sum_range (j : ℕ) (P : Polynomial ℝ) (w x : ℝ) :
    x ^ j * P.eval x * w =
      ∑ l ∈ Finset.range (P.natDegree + 1), P.coeff l * (x ^ (j + l) * w) := by
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pow_add]
  ring

/-- Integrability on `[0, 1]` with respect to `jacobiPineiroMeasure β` is equivalent to interval
integrability of `f x * (1 - x) ^ β` on `0..1` with respect to Lebesgue measure. -/
theorem integrableOn_Icc_jacobiPineiroMeasure_iff (β : ℝ) (f : ℝ → ℝ) :
    IntegrableOn f (Set.Icc (0 : ℝ) 1) (jacobiPineiroMeasure β) ↔
      IntervalIntegrable (fun x ↦ f x * (1 - x) ^ β) volume 0 1 := by
  rw [jacobiPineiroMeasure_def, IntegrableOn,
    restrict_withDensity measurableSet_Icc,
    integrable_withDensity_iff (measurable_jacobiPineiroDensity β)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1), IntegrableOn]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_nonneg.mpr hx.2) β)]

/-- Integration on `[0, 1]` against `jacobiPineiroMeasure β` equals the interval integral of
`f x * (1 - x) ^ β` over `0..1`. -/
theorem integral_Icc_jacobiPineiroMeasure (β : ℝ) (f : ℝ → ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, f x ∂(jacobiPineiroMeasure β) =
      ∫ x in (0 : ℝ)..1, f x * (1 - x) ^ β := by
  rw [jacobiPineiroMeasure_def,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_jacobiPineiroDensity β)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f measurableSet_Icc]
  have hcongr :
      ∫ x in Set.Icc (0 : ℝ) 1, (ENNReal.ofReal ((1 - x) ^ β)).toReal • f x =
        ∫ x in Set.Icc (0 : ℝ) 1, f x * (1 - x) ^ β := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_nonneg.mpr hx.2) β), smul_eq_mul, mul_comm]
  rw [hcongr, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]

/-- Every monomial moment `x ^ k * x ^ α` is integrable on `[0, 1]` against
`jacobiPineiroMeasure β` whenever `-1 < α` and `-1 < β`. -/
theorem integrableOn_jacobiPineiro_moment {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * x ^ α) (Set.Icc (0 : ℝ) 1) (jacobiPineiroMeasure β) := by
  rw [integrableOn_Icc_jacobiPineiroMeasure_iff]
  have hbeta :
      IntervalIntegrable (fun x : ℝ ↦ x ^ (α + k) * (1 - x) ^ β) volume 0 1 := by
    have h := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
      (a := α + k + 1) (b := β + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simpa only [add_sub_cancel_right] using h
  refine hbeta.congr fun x hx ↦ ?_
  rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
  have hx0 : 0 < x := hx.1
  rw [← Real.rpow_natCast, ← Real.rpow_add hx0, add_comm (k : ℝ) α]

/-- Exact Beta-function evaluation of the Jacobi--Piñeiro moment interval integral on `[0, 1]`. -/
theorem integral_interval_jacobiPineiro_moment {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (α + k) * (1 - x) ^ β =
      Real.Gamma (β + 1) * Real.Gamma (α + k + 1) / Real.Gamma (α + β + k + 2) := by
  have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := α + k + 1) (b := β + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
  simp only [add_sub_cancel_right] at h
  rw [h, ProbabilityTheory.beta, mul_comm (Real.Gamma (α + k + 1))]
  have harg : α + k + 1 + (β + 1) = α + β + k + 2 := by ring
  rw [harg]

/-- Exact Gamma-quotient evaluation of the Jacobi--Piñeiro moment integral against
`jacobiPineiroMeasure β`. -/
theorem integral_jacobiPineiro_moment {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1, x ^ k * x ^ α ∂(jacobiPineiroMeasure β) =
      Real.Gamma (β + 1) * Real.Gamma (α + k + 1) / Real.Gamma (α + β + k + 2) := by
  rw [integral_Icc_jacobiPineiroMeasure, ← integral_interval_jacobiPineiro_moment hα hβ k]
  rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  have hx0 : 0 < x := hx.1
  rw [← Real.rpow_natCast, ← Real.rpow_add hx0, add_comm (k : ℝ) α]

/-- Every polynomial-weighted Jacobi--Piñeiro integrand `x ^ j * P.eval x * x ^ α` is integrable
on `[0, 1]` against `jacobiPineiroMeasure β` whenever `-1 < α` and `-1 < β`. -/
theorem integrableOn_jacobiPineiro_poly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (j : ℕ) (P : Polynomial ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ j * P.eval x * x ^ α) (Set.Icc (0 : ℝ) 1)
      (jacobiPineiroMeasure β) := by
  have heq : (fun x : ℝ ↦ x ^ j * P.eval x * x ^ α) =
      fun x ↦ ∑ l ∈ Finset.range (P.natDegree + 1), P.coeff l * (x ^ (j + l) * x ^ α) := by
    ext x
    exact pow_mul_eval_mul_eq_sum_range j P (x ^ α) x
  rw [heq]
  exact integrable_finsetSum _ fun l _ ↦
    (integrableOn_jacobiPineiro_moment hα hβ (j + l)).const_mul (P.coeff l)

/-- Expansion of the Jacobi--Piñeiro integral of `x ^ j * P.eval x * x ^ α` over `[0, 1]` as a
finite sum of explicit Gamma-quotient moments. -/
theorem integral_jacobiPineiro_poly_eq_sum {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (j : ℕ) (P : Polynomial ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, x ^ j * P.eval x * x ^ α ∂(jacobiPineiroMeasure β) =
      ∑ l ∈ Finset.range (P.natDegree + 1),
        P.coeff l *
          (Real.Gamma (β + 1) * Real.Gamma (α + j + l + 1) /
            Real.Gamma (α + β + j + l + 2)) := by
  have heq : (fun x : ℝ ↦ x ^ j * P.eval x * x ^ α) =
      fun x ↦ ∑ l ∈ Finset.range (P.natDegree + 1), P.coeff l * (x ^ (j + l) * x ^ α) := by
    ext x
    exact pow_mul_eval_mul_eq_sum_range j P (x ^ α) x
  rw [heq, integral_finsetSum _ fun l _ ↦
    (integrableOn_jacobiPineiro_moment hα hβ (j + l)).const_mul (P.coeff l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_jacobiPineiro_moment hα hβ (j + l)]
  have h1 : α + ((j + l : ℕ) : ℝ) + 1 = α + j + l + 1 := by push_cast; ring
  have h2 : α + β + ((j + l : ℕ) : ℝ) + 2 = α + β + j + l + 2 := by push_cast; ring
  rw [h1, h2]

/-! ### Laguerre of the first kind weights and exact moments -/

/-- The `i`-th Laguerre of the first kind weight function `w_i(x) = exp (-x) * x ^ (α i)`. -/
noncomputable def laguerreIWeight {p : ℕ} (α : Fin p → ℝ) (i : Fin p) (x : ℝ) : ℝ :=
  Real.exp (-x) * x ^ (α i)

/-- Definitional expansion of `laguerreIWeight`. -/
theorem laguerreIWeight_def {p : ℕ} (α : Fin p → ℝ) (i : Fin p) :
    laguerreIWeight α i = fun x ↦ Real.exp (-x) * x ^ (α i) := by
  rfl

/-- Pointwise evaluation of `laguerreIWeight`. -/
@[simp, grind =]
theorem laguerreIWeight_apply {p : ℕ} (α : Fin p → ℝ) (i : Fin p) (x : ℝ) :
    laguerreIWeight α i x = Real.exp (-x) * x ^ (α i) := by
  rfl

/-- Every monomial moment `x ^ k * (exp (-x) * x ^ α)` is integrable on `[0, ∞)` with respect to
Lebesgue measure whenever `-1 < α`. -/
theorem integrableOn_laguerreI_moment {α : ℝ} (hα : -1 < α) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * (Real.exp (-x) * x ^ α)) (Set.Ici (0 : ℝ)) volume := by
  have hgam : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((α + k + 1) - 1))
      (Set.Ioi (0 : ℝ)) volume :=
    Real.GammaIntegral_convergent (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ k * (Real.exp (-x) * x ^ α))
      (Set.Ioi (0 : ℝ)) volume := by
    refine hgam.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    rw [add_sub_cancel_right, ← Real.rpow_natCast, ← mul_assoc, mul_comm (x ^ (k : ℝ)),
      mul_assoc, ← Real.rpow_add hx0, add_comm (k : ℝ) α]
  exact hIoi.congr_set_ae Ioi_ae_eq_Ici.symm

/-- Exact Gamma-function evaluation of the Laguerre of the first kind moment on `[0, ∞)`. -/
theorem integral_laguerreI_moment {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ∫ x in Set.Ici (0 : ℝ), x ^ k * (Real.exp (-x) * x ^ α) = Real.Gamma (α + k + 1) := by
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    Real.Gamma_eq_integral (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := hx
  rw [add_sub_cancel_right, ← Real.rpow_natCast, ← mul_assoc, mul_comm (x ^ (k : ℝ)),
    mul_assoc, ← Real.rpow_add hx0, add_comm (k : ℝ) α]

/-- Every polynomial-weighted Laguerre of the first kind integrand
`x ^ j * P.eval x * (exp (-x) * x ^ α)` is integrable on `[0, ∞)` whenever `-1 < α`. -/
theorem integrableOn_laguerreI_poly {α : ℝ} (hα : -1 < α) (j : ℕ) (P : Polynomial ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ j * P.eval x * (Real.exp (-x) * x ^ α))
      (Set.Ici (0 : ℝ)) volume := by
  have heq : (fun x : ℝ ↦ x ^ j * P.eval x * (Real.exp (-x) * x ^ α)) =
      fun x ↦ ∑ l ∈ Finset.range (P.natDegree + 1),
        P.coeff l * (x ^ (j + l) * (Real.exp (-x) * x ^ α)) := by
    ext x
    exact pow_mul_eval_mul_eq_sum_range j P (Real.exp (-x) * x ^ α) x
  rw [heq]
  exact integrable_finsetSum _ fun l _ ↦
    (integrableOn_laguerreI_moment hα (j + l)).const_mul (P.coeff l)

/-- Expansion of the Laguerre of the first kind integral of
`x ^ j * P.eval x * (exp (-x) * x ^ α)` over `[0, ∞)` as a finite sum of Gamma moments. -/
theorem integral_laguerreI_poly_eq_sum {α : ℝ} (hα : -1 < α) (j : ℕ) (P : Polynomial ℝ) :
    ∫ x in Set.Ici (0 : ℝ), x ^ j * P.eval x * (Real.exp (-x) * x ^ α) =
      ∑ l ∈ Finset.range (P.natDegree + 1), P.coeff l * Real.Gamma (α + j + l + 1) := by
  have heq : (fun x : ℝ ↦ x ^ j * P.eval x * (Real.exp (-x) * x ^ α)) =
      fun x ↦ ∑ l ∈ Finset.range (P.natDegree + 1),
        P.coeff l * (x ^ (j + l) * (Real.exp (-x) * x ^ α)) := by
    ext x
    exact pow_mul_eval_mul_eq_sum_range j P (Real.exp (-x) * x ^ α) x
  rw [heq, integral_finsetSum _ fun l _ ↦
    (integrableOn_laguerreI_moment hα (j + l)).const_mul (P.coeff l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_laguerreI_moment hα (j + l)]
  have h1 : α + ((j + l : ℕ) : ℝ) + 1 = α + j + l + 1 := by push_cast; ring
  rw [h1]

/-! ### Explicit Hypergeometric Type I Polynomial Definitions -/

/-- Upper hypergeometric parameter vector
`(-n_i + 1, α_i + β + |n|, (α_i + 1) e_{p-1} - α^{(i)} - n^{(i)})` of length `(p - 1) + 2` for the
type I Jacobi--Piñeiro polynomial `P_{\vec n}^{(i)}`. -/
def jacobiPineiroUpper {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ) (i : Fin p) :
    Fin ((p - 1) + 1 + 1) → ℝ :=
  Fin.cons (-(n i : ℝ) + 1)
    (Fin.cons (α i + β + (multiIndexNorm n : ℝ))
      ((α i + 1) • onesVec (p - 1) - removeEntry α i -
        (fun j : Fin (p - 1) ↦ ((removeEntry n i j : ℕ) : ℝ))))

/-- Definitional expansion of `jacobiPineiroUpper`. -/
theorem jacobiPineiroUpper_def {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ) (i : Fin p) :
    jacobiPineiroUpper α β n i =
      Fin.cons (-(n i : ℝ) + 1)
        (Fin.cons (α i + β + (multiIndexNorm n : ℝ))
          ((α i + 1) • onesVec (p - 1) - removeEntry α i -
            (fun j : Fin (p - 1) ↦ ((removeEntry n i j : ℕ) : ℝ)))) := by
  rfl

/-- Initial upper parameter `jacobiPineiroUpper α β n i 0 = -(n i : ℝ) + 1`. -/
@[simp, grind =]
theorem jacobiPineiroUpper_zero {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ) (i : Fin p) :
    jacobiPineiroUpper α β n i 0 = -(n i : ℝ) + 1 := by
  rfl

/-- Second upper parameter `jacobiPineiroUpper α β n i 1 = α i + β + multiIndexNorm n`. -/
@[simp, grind =]
theorem jacobiPineiroUpper_one {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ) (i : Fin p) :
    jacobiPineiroUpper α β n i 1 = α i + β + (multiIndexNorm n : ℝ) := by
  rfl

/-- Shifted tail entries of `jacobiPineiroUpper`. -/
@[simp, grind =]
theorem jacobiPineiroUpper_succ_succ {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ)
    (i : Fin p) (j : Fin (p - 1)) :
    jacobiPineiroUpper α β n i j.succ.succ =
      α i + 1 - α (removeIndex i j) - (n (removeIndex i j) : ℝ) := by
  simp [jacobiPineiroUpper_def]

/-- Lower hypergeometric parameter vector `(α_i + 1, (α_i + 1) e_{p-1} - α^{(i)})` of length
`(p - 1) + 1` shared by `P_{\vec n}^{(i)}` and `L_{\vec n}^{(i)}`. -/
def jacobiPineiroLower {p : ℕ} (α : Fin p → ℝ) (i : Fin p) :
    Fin ((p - 1) + 1) → ℝ :=
  Fin.cons (α i + 1) ((α i + 1) • onesVec (p - 1) - removeEntry α i)

/-- Definitional expansion of `jacobiPineiroLower`. -/
theorem jacobiPineiroLower_def {p : ℕ} (α : Fin p → ℝ) (i : Fin p) :
    jacobiPineiroLower α i =
      Fin.cons (α i + 1) ((α i + 1) • onesVec (p - 1) - removeEntry α i) := by
  rfl

/-- Initial lower parameter `jacobiPineiroLower α i 0 = α i + 1`. -/
@[simp, grind =]
theorem jacobiPineiroLower_zero {p : ℕ} (α : Fin p → ℝ) (i : Fin p) :
    jacobiPineiroLower α i 0 = α i + 1 := by
  rfl

/-- Shifted tail entries of `jacobiPineiroLower`. -/
@[simp, grind =]
theorem jacobiPineiroLower_succ {p : ℕ} (α : Fin p → ℝ) (i : Fin p) (j : Fin (p - 1)) :
    jacobiPineiroLower α i j.succ = α i + 1 - α (removeIndex i j) := by
  simp [jacobiPineiroLower_def]

/-- The `i`-th type I Jacobi--Piñeiro multiple orthogonal polynomial
`P_{\vec n}^{(i)}(X; α_1, …, α_p, β) ∈ ℝ[X]` (equal to `0` if `n i = 0`, and given for `1 ≤ n i`
by the terminating `_{p+1}F_p` hypergeometric expression). -/
noncomputable def jacobiPineiroTypeIPoly {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (i : Fin p) : Polynomial ℝ :=
  if n i = 0 then 0
  else
    Polynomial.C
      ((-1 : ℝ) ^ (multiIndexNorm n - 1) *
        ((∏ k : Fin p,
            (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) /
          (((n i - 1)! : ℝ) *
            ∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i))) *
        (Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) /
          (Real.Gamma (β + (multiIndexNorm n : ℝ)) * Real.Gamma (α i + 1)))) *
      terminatingGeneralizedPoly (n i - 1) (jacobiPineiroUpper α β n i) (jacobiPineiroLower α i)

/-- Definitional expansion of `jacobiPineiroTypeIPoly` when `1 ≤ n i`. -/
theorem jacobiPineiroTypeIPoly_of_one_le {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    {n : Fin p → ℕ} {i : Fin p} (hni : 1 ≤ n i) :
    jacobiPineiroTypeIPoly α β n i =
      Polynomial.C
        ((-1 : ℝ) ^ (multiIndexNorm n - 1) *
          ((∏ k : Fin p,
              (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) /
            (((n i - 1)! : ℝ) *
              ∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i))) *
          (Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) /
            (Real.Gamma (β + (multiIndexNorm n : ℝ)) * Real.Gamma (α i + 1)))) *
        terminatingGeneralizedPoly (n i - 1)
          (jacobiPineiroUpper α β n i) (jacobiPineiroLower α i) := by
  have hne : n i ≠ 0 := by omega
  simp [jacobiPineiroTypeIPoly, hne]

/-- Exact generalized hypergeometric evaluation of `jacobiPineiroTypeIPoly α β n i` at `x : ℝ`
when `1 ≤ n i`. -/
theorem jacobiPineiroTypeIPoly_eval {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    {n : Fin p → ℕ} {i : Fin p} (hni : 1 ≤ n i) (x : ℝ) :
    (jacobiPineiroTypeIPoly α β n i).eval x =
      (-1 : ℝ) ^ (multiIndexNorm n - 1) *
        ((∏ k : Fin p,
            (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) /
          (((n i - 1)! : ℝ) *
            ∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i))) *
        (Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) /
          (Real.Gamma (β + (multiIndexNorm n : ℝ)) * Real.Gamma (α i + 1))) *
        Hypergeometric.generalized (jacobiPineiroUpper α β n i) (jacobiPineiroLower α i) x := by
  have h0 : jacobiPineiroUpper α β n i 0 = -(((n i - 1 : ℕ) : ℝ)) := by
    rw [jacobiPineiroUpper_zero, Nat.cast_sub hni, Nat.cast_one]
    ring
  rw [jacobiPineiroTypeIPoly_of_one_le α β hni, eval_mul, eval_C,
    terminatingGeneralizedPoly_eval_eq_generalized (jacobiPineiroLower α i) h0 x]

/-- For `1 ≤ n i`, `(jacobiPineiroTypeIPoly α β n i).natDegree ≤ n i - 1`. -/
theorem jacobiPineiroTypeIPoly_natDegree_le {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    {n : Fin p → ℕ} {i : Fin p} (hni : 1 ≤ n i) :
    (jacobiPineiroTypeIPoly α β n i).natDegree ≤ n i - 1 := by
  rw [jacobiPineiroTypeIPoly_of_one_le α β hni]
  exact le_trans (Polynomial.natDegree_C_mul_le _ _)
    (terminatingGeneralizedPoly_natDegree_le (n i - 1)
      (jacobiPineiroUpper α β n i) (jacobiPineiroLower α i))

/-- Every `jacobiPineiroTypeIPoly α β n i` has `WithBot ℕ` degree strictly below `n i`. -/
theorem jacobiPineiroTypeIPoly_degree_lt {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (i : Fin p) :
    (jacobiPineiroTypeIPoly α β n i).degree < (n i : WithBot ℕ) := by
  by_cases hzero : n i = 0
  · simp [jacobiPineiroTypeIPoly, hzero]
  · have hni : 1 ≤ n i := Nat.pos_of_ne_zero hzero
    by_cases hp0 : jacobiPineiroTypeIPoly α β n i = 0
    · rw [hp0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe (n i)
    · rw [Polynomial.degree_eq_natDegree hp0]
      have hle := jacobiPineiroTypeIPoly_natDegree_le α β hni
      exact Nat.cast_lt.mpr (by omega)

/-- Upper hypergeometric parameter vector `(-n_i + 1, (α_i + 1) e_{p-1} - α^{(i)} - n^{(i)})` of
length `(p - 1) + 1` for the type I Laguerre of the first kind polynomial `L_{\vec n}^{(i)}`. -/
def laguerreIUpper {p : ℕ} (α : Fin p → ℝ) (n : Fin p → ℕ) (i : Fin p) :
    Fin ((p - 1) + 1) → ℝ :=
  Fin.cons (-(n i : ℝ) + 1)
    ((α i + 1) • onesVec (p - 1) - removeEntry α i -
      (fun j : Fin (p - 1) ↦ ((removeEntry n i j : ℕ) : ℝ)))

/-- Definitional expansion of `laguerreIUpper`. -/
theorem laguerreIUpper_def {p : ℕ} (α : Fin p → ℝ) (n : Fin p → ℕ) (i : Fin p) :
    laguerreIUpper α n i =
      Fin.cons (-(n i : ℝ) + 1)
        ((α i + 1) • onesVec (p - 1) - removeEntry α i -
          (fun j : Fin (p - 1) ↦ ((removeEntry n i j : ℕ) : ℝ))) := by
  rfl

/-- Initial upper parameter `laguerreIUpper α n i 0 = -(n i : ℝ) + 1`. -/
@[simp, grind =]
theorem laguerreIUpper_zero {p : ℕ} (α : Fin p → ℝ) (n : Fin p → ℕ) (i : Fin p) :
    laguerreIUpper α n i 0 = -(n i : ℝ) + 1 := by
  rfl

/-- Shifted tail entries of `laguerreIUpper`. -/
@[simp, grind =]
theorem laguerreIUpper_succ {p : ℕ} (α : Fin p → ℝ) (n : Fin p → ℕ) (i : Fin p)
    (j : Fin (p - 1)) :
    laguerreIUpper α n i j.succ =
      α i + 1 - α (removeIndex i j) - (n (removeIndex i j) : ℝ) := by
  simp [laguerreIUpper_def]

/-- Lower hypergeometric parameter vector `(α_i + 1, (α_i + 1) e_{p-1} - α^{(i)})` of length
`(p - 1) + 1` for the type I Laguerre of the first kind polynomial `L_{\vec n}^{(i)}`. -/
def laguerreILower {p : ℕ} (α : Fin p → ℝ) (i : Fin p) :
    Fin ((p - 1) + 1) → ℝ :=
  jacobiPineiroLower α i

/-- Definitional expansion of `laguerreILower`. -/
theorem laguerreILower_def {p : ℕ} (α : Fin p → ℝ) (i : Fin p) :
    laguerreILower α i = jacobiPineiroLower α i := by
  rfl

/-- Initial lower parameter `laguerreILower α i 0 = α i + 1`. -/
@[simp, grind =]
theorem laguerreILower_zero {p : ℕ} (α : Fin p → ℝ) (i : Fin p) :
    laguerreILower α i 0 = α i + 1 := by
  rfl

/-- Shifted tail entries of `laguerreILower`. -/
@[simp, grind =]
theorem laguerreILower_succ {p : ℕ} (α : Fin p → ℝ) (i : Fin p) (j : Fin (p - 1)) :
    laguerreILower α i j.succ = α i + 1 - α (removeIndex i j) := by
  simp [laguerreILower_def]

/-- The `i`-th type I Laguerre of the first kind multiple orthogonal polynomial
`L_{\vec n}^{(i)}(X; α_1, …, α_p) ∈ ℝ[X]` (equal to `0` if `n i = 0`, and given for `1 ≤ n i` by
the terminating `_pF_p` hypergeometric expression). -/
noncomputable def laguerreITypeIPoly {p : ℕ} (α : Fin p → ℝ)
    (n : Fin p → ℕ) (i : Fin p) : Polynomial ℝ :=
  if n i = 0 then 0
  else
    Polynomial.C
      ((-1 : ℝ) ^ (multiIndexNorm n - 1) /
        (((n i - 1)! : ℝ) *
          (∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i)) *
          Real.Gamma (α i + 1))) *
      terminatingGeneralizedPoly (n i - 1) (laguerreIUpper α n i) (laguerreILower α i)

/-- Definitional expansion of `laguerreITypeIPoly` when `1 ≤ n i`. -/
theorem laguerreITypeIPoly_of_one_le {p : ℕ} (α : Fin p → ℝ)
    {n : Fin p → ℕ} {i : Fin p} (hni : 1 ≤ n i) :
    laguerreITypeIPoly α n i =
      Polynomial.C
        ((-1 : ℝ) ^ (multiIndexNorm n - 1) /
          (((n i - 1)! : ℝ) *
            (∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i)) *
            Real.Gamma (α i + 1))) *
        terminatingGeneralizedPoly (n i - 1) (laguerreIUpper α n i) (laguerreILower α i) := by
  have hne : n i ≠ 0 := by omega
  simp [laguerreITypeIPoly, hne]

/-- Exact generalized hypergeometric evaluation of `laguerreITypeIPoly α n i` at `x : ℝ` when
`1 ≤ n i`. -/
theorem laguerreITypeIPoly_eval {p : ℕ} (α : Fin p → ℝ)
    {n : Fin p → ℕ} {i : Fin p} (hni : 1 ≤ n i) (x : ℝ) :
    (laguerreITypeIPoly α n i).eval x =
      ((-1 : ℝ) ^ (multiIndexNorm n - 1) /
        (((n i - 1)! : ℝ) *
          (∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i)) *
          Real.Gamma (α i + 1))) *
        Hypergeometric.generalized (laguerreIUpper α n i) (laguerreILower α i) x := by
  have h0 : laguerreIUpper α n i 0 = -(((n i - 1 : ℕ) : ℝ)) := by
    rw [laguerreIUpper_zero, Nat.cast_sub hni, Nat.cast_one]
    ring
  rw [laguerreITypeIPoly_of_one_le α hni, eval_mul, eval_C,
    terminatingGeneralizedPoly_eval_eq_generalized (laguerreILower α i) h0 x]

/-- For `1 ≤ n i`, `(laguerreITypeIPoly α n i).natDegree ≤ n i - 1`. -/
theorem laguerreITypeIPoly_natDegree_le {p : ℕ} (α : Fin p → ℝ)
    {n : Fin p → ℕ} {i : Fin p} (hni : 1 ≤ n i) :
    (laguerreITypeIPoly α n i).natDegree ≤ n i - 1 := by
  rw [laguerreITypeIPoly_of_one_le α hni]
  exact le_trans (Polynomial.natDegree_C_mul_le _ _)
    (terminatingGeneralizedPoly_natDegree_le (n i - 1)
      (laguerreIUpper α n i) (laguerreILower α i))

/-- Every `laguerreITypeIPoly α n i` has `WithBot ℕ` degree strictly below `n i`. -/
theorem laguerreITypeIPoly_degree_lt {p : ℕ} (α : Fin p → ℝ)
    (n : Fin p → ℕ) (i : Fin p) :
    (laguerreITypeIPoly α n i).degree < (n i : WithBot ℕ) := by
  by_cases hzero : n i = 0
  · simp [laguerreITypeIPoly, hzero]
  · have hni : 1 ≤ n i := Nat.pos_of_ne_zero hzero
    by_cases hp0 : laguerreITypeIPoly α n i = 0
    · rw [hp0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe (n i)
    · rw [Polynomial.degree_eq_natDegree hp0]
      have hle := laguerreITypeIPoly_natDegree_le α hni
      exact Nat.cast_lt.mpr (by omega)

end Papers.arxiv_2310_18294
