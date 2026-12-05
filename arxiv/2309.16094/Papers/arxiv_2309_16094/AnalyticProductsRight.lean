module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16094.AnalyticProductsRightDim2

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Right-Hyperpyramid 3D and 4D Analytic VPV Identities

This module re-exports `AnalyticProductsRightDim2` (and `AnalyticProductsRightCore`) and completes
Sections 7 and 8 of *Visible Point Vector Partition Identities for Hyperpyramid Lattices*
(`arXiv:2309.16094`), in Lean with standard Lean axioms.

## Main declarations

* **Section 7 (`3D` right square pyramid identities, `\eqref{21.10r}`–`\eqref{21.12r}`)**:
  `corner3D_of`, `rightPyramidNonzero3D_tprod_eq_exp_tsum`,
  `rightPyramidAll3D_unit_tprod_eq_exp_tsum`, `rightPyramidAll3D_unit_tprod_eq_exp_log`,
  `rightPyramidAll3D_unit_rec_tprod_eq_exp_log`, `rightPyramidAll3D_unit_tprod_eq_cpow`,
  `rightPyramidAll3D_unit_rec_tprod_eq_cpow`, `rightPyramidAll3D_unit_real_rpow`,
  `rightPyramidAll3D_unit_rec_real_rpow`, `rightPyramidAll3D_unit_tprod_eq_mul_nonzero`.
* **Section 8 (`4D` hyperpyramid identities, `\eqref{21.16ar}`, `\eqref{21.11r1}`–`\eqref{21.12r1}`,
  and determinant series)**: `corner4D_of`, `rightAll4DLogNumer`,
  `rightPyramidNonzero4D_tprod_eq_exp_tsum`, `rightPyramidAll4D_unit_tprod_eq_exp_tsum`,
  `rightPyramidAll4D_unit_tprod_eq_exp_log`, `rightPyramidAll4D_unit_rec_tprod_eq_exp_log`,
  `rightPyramidAll4D_unit_tprod_eq_cpow`, `rightPyramidAll4D_unit_rec_tprod_eq_cpow`,
  `rightPyramidAll4D_unit_real_rpow`, `rightPyramidAll4D_unit_rec_real_rpow`, `rightAll4DKernel`,
  `rightAll4DKernel_def`, `rightAll4D_hasSum_campbellExp`, `rightAll4D_tsum_campbellExp`,
  `det_campbellExpMatrix_rightAll4D_one`, `det_campbellExpMatrix_rightAll4D_two`,
  `det_campbellExpMatrix_rightAll4D_three`.

## Source correspondence

* Section 7 (`\eqref{21.10r}`–`\eqref{21.12r}`): 3D right square pyramid identities.
* Section 8 (`\eqref{21.16ar}`, `\eqref{21.11r1}`–`\eqref{21.12r1}`, determinant series): 4D
  specializations and Campbell determinant expansions.

## Formalization Notes

* Sections 7–8 (`\eqref{21.10r}`–`\eqref{21.12r}`, `\eqref{21.16ar}`, `\eqref{21.11r1}`–
  `\eqref{21.12r1}`, determinant series): convergence requires all `2^(d-1)` corner monomials `< 1`
  (not merely axis pairs `|x_i z|, |z / x_i| < 1`); `\eqref{21.16ar}` prints `a, b, c ≥ 0` instead
  of `|a|, |b|, |c| ≤ d`; `\eqref{21.11r1}`–`\eqref{21.12r1}` print `1/n` instead of `1/k`; and
  the `z/1!` term in the 4D determinant series omits the `k = 1` entry factor.
-/

@[expose] public section

namespace Papers.arxiv_2309_16094

open Finset Filter
open scoped BigOperators Nat Real Topology

/-! ### 1. 3D Right Square Pyramid VPV Identities (Section 7) -/

section Dim3

private lemma norm_lt_one_of_sq_mul {a b c : ℂ} (hsq : a ^ 2 = b * c)
    (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) : ‖a‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg a), ← norm_pow, hsq, norm_mul]
  nlinarith [norm_nonneg b, norm_nonneg c]

/-- Corner condition for 3D right square pyramids (`4` corners `(±1, ±1)`). -/
theorem corner3D_of {x y z : ℂ} (hxyz : ‖x * y * z‖ < 1) (hxzy : ‖x * z / y‖ < 1)
    (hyzx : ‖y * z / x‖ < 1) (hzxy : ‖z / (x * y)‖ < 1) :
    ∀ ε : Fin 2 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) →
      ‖z * ∏ i : Fin 2, (![x, y] i) ^ ε i‖ < 1 := by
  intro ε hε
  rw [Fin.prod_univ_two]
  rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, zpow_one, zpow_neg_one]
  · simpa [mul_assoc, mul_comm, mul_left_comm] using hxyz
  · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hxzy
  · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hyzx
  · simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm] using hzxy

private lemma abs_monomial_lt_one_3D {x y z : ℝ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxyzC : ‖(x : ℂ) * (y : ℂ) * (z : ℂ)‖ < 1)
    (hxzyC : ‖(x : ℂ) * (z : ℂ) / (y : ℂ)‖ < 1)
    (hyzxC : ‖(y : ℂ) * (z : ℂ) / (x : ℂ)‖ < 1)
    (hzxyC : ‖(z : ℂ) / ((x : ℂ) * (y : ℂ))‖ < 1)
    {v : Fin 3 → ℤ} (hv : v ∈ RightPyramidAll 2) :
    |x ^ v 0 * y ^ v 1 * z ^ v 2| < 1 := by
  have h := rightNormMonomialLtOne (x := ![(x : ℂ), (y : ℂ)]) (z := (z : ℂ))
    (fun i ↦ by fin_cases i <;> exact Complex.ofReal_ne_zero.mpr ‹_›)
    (corner3D_of hxyzC hxzyC hyzxC hzxyC) hv
  have hc0 : (Fin.castSucc 0 : Fin 3) = 0 := rfl
  have hc1 : (Fin.castSucc 1 : Fin 3) = 1 := rfl
  have hl2 : (Fin.last 2 : Fin 3) = 2 := rfl
  have hx0' : ![(x : ℂ), y] 0 = (x : ℂ) := rfl
  have hy1' : ![(x : ℂ), y] 1 = (y : ℂ) := rfl
  rw [Fin.prod_univ_two, hx0', hy1', hc0, hc1, hl2] at h
  have hreal : ((x ^ v 0 * y ^ v 1 * z ^ v 2 : ℝ) : ℂ) =
      (x : ℂ) ^ v 0 * (y : ℂ) ^ v 1 * (z : ℂ) ^ v 2 := by
    push_cast; rfl
  rwa [← hreal, Complex.norm_real] at h

/-- **Theorem 7.1 (`RightPyramidNonzero 2`, `\eqref{21.10r}`).** General `a + b + c = 1`
3D right square pyramid VPV identity. -/
theorem rightPyramidNonzero3D_tprod_eq_exp_tsum {x y z a b c : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxyz : ‖x * y * z‖ < 1) (hxzy : ‖x * z / y‖ < 1) (hyzx : ‖y * z / x‖ < 1)
    (hzxy : ‖z / (x * y)‖ < 1) (habc : a + b + c = 1) :
    ∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidNonzero 2 ∧ IsVPV v},
        (1 / (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2)) ^
          ((1 : ℂ) / ((v.1 0 : ℂ) ^ a * (v.1 1 : ℂ) ^ b * (v.1 2 : ℂ) ^ c)) =
      Complex.exp (∑' k : ℕ, rightNonzeroLayerSum a x (k + 1) *
        rightNonzeroLayerSum b y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ) ^ c)) := by
  have h := rightPyramidNonzero_vpv_tprod_eq_exp_tsum (x := ![x, y]) (z := z) (b := ![a, b])
    (c := c) (fun i ↦ by fin_cases i <;> assumption) (corner3D_of hxyz hxzy hyzx hzxy)
    (by simp [Fin.sum_univ_two, habc])
  have hc0 : (Fin.castSucc 0 : Fin 3) = 0 := rfl
  have hc1 : (Fin.castSucc 1 : Fin 3) = 1 := rfl
  have hl2 : (Fin.last 2 : Fin 3) = 2 := rfl
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1, hl2,
    ← mul_assoc] using h

/-- Full `RightPyramidAll 2` 3D identity for `a = b = 0, c = 1`. -/
theorem rightPyramidAll3D_unit_tprod_eq_exp_tsum {x y z : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxyz : ‖x * y * z‖ < 1) (hxzy : ‖x * z / y‖ < 1) (hyzx : ‖y * z / x‖ < 1)
    (hzxy : ‖z / (x * y)‖ < 1) :
    ∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v},
        (1 / (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2)) ^ ((1 : ℂ) / (v.1 2 : ℂ)) =
      Complex.exp (∑' k : ℕ, rightAllUnitLayerSum x (k + 1) *
        rightAllUnitLayerSum y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ))) := by
  have h := rightPyramidAll_unit_vpv_tprod_eq_exp_tsum (x := ![x, y]) (z := z)
    (fun i ↦ by fin_cases i <;> assumption) (corner3D_of hxyz hxzy hyzx hzxy)
  have hc0 : (Fin.castSucc 0 : Fin 3) = 0 := rfl
  have hc1 : (Fin.castSucc 1 : Fin 3) = 1 := rfl
  have hl2 : (Fin.last 2 : Fin 3) = 2 := rfl
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1, hl2,
    ← mul_assoc] using h

private lemma tsum_3D_unit_closed {x y z : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (hxyz : ‖x * y * z‖ < 1) (hxzy : ‖x * z / y‖ < 1)
    (hyzx : ‖y * z / x‖ < 1) (hzxy : ‖z / (x * y)‖ < 1) :
    ∑' k : ℕ, rightAllUnitLayerSum x (k + 1) * rightAllUnitLayerSum y (k + 1) *
        (z ^ (k + 1) / (k + 1 : ℂ)) =
      (x * Complex.log (1 - x * z / y) + y * Complex.log (1 - y * z / x) -
        x * y * Complex.log (1 - x * y * z) - Complex.log (1 - z / (x * y))) /
        ((1 - x) * (1 - y)) := by
  let d := (1 - x) * (1 - y)
  have h1 := (Complex.hasSum_taylorSeries_neg_log' hxyz).mul_left (x * y / d)
  have h2 := (Complex.hasSum_taylorSeries_neg_log' hzxy).mul_left (1 / d)
  have h3 := (Complex.hasSum_taylorSeries_neg_log' hxzy).mul_left (x / d)
  have h4 := (Complex.hasSum_taylorSeries_neg_log' hyzx).mul_left (y / d)
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hcongr : ∀ k : ℕ,
      rightAllUnitLayerSum x (k + 1) * rightAllUnitLayerSum y (k + 1) *
          (z ^ (k + 1) / (k + 1 : ℂ)) =
        (x * y / d) * ((x * y * z) ^ (k + 1) / (k + 1 : ℂ)) +
          (1 / d) * ((z / (x * y)) ^ (k + 1) / (k + 1 : ℂ)) -
          (x / d) * ((x * z / y) ^ (k + 1) / (k + 1 : ℂ)) -
          (y / d) * ((y * z / x) ^ (k + 1) / (k + 1 : ℂ)) := by
    intro k
    rw [rightAllUnitLayerSum_eq_div hx0 hx1 (k + 1), rightAllUnitLayerSum_eq_div hy0 hy1 (k + 1),
      mul_pow, mul_pow, div_pow, div_pow, div_pow, mul_pow]
    have hxk : x ^ (k + 1) ≠ 0 := pow_ne_zero _ hx0
    have hyk : y ^ (k + 1) ≠ 0 := pow_ne_zero _ hy0
    dsimp only [d]; field_simp [h1x, h1y, hxk, hyk]
    rw [show 2 * (k + 1) + 1 = (k + 1) + (k + 1) + 1 by omega, pow_add, pow_add, pow_one]; ring
  rw [((((h1.add h2).sub h3).sub h4).congr_fun hcongr).tsum_eq]
  dsimp only [d]; field_simp [h1x, h1y]; ring

/-- **3D closed form `\eqref{21.11r}` (`RightPyramidAll 2`, exponential form).** -/
theorem rightPyramidAll3D_unit_tprod_eq_exp_log {x y z : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxyz : ‖x * y * z‖ < 1) (hxzy : ‖x * z / y‖ < 1)
    (hyzx : ‖y * z / x‖ < 1) (hzxy : ‖z / (x * y)‖ < 1) :
    ∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v},
        (1 / (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2)) ^ ((1 : ℂ) / (v.1 2 : ℂ)) =
      Complex.exp ((x * Complex.log (1 - x * z / y) + y * Complex.log (1 - y * z / x) -
        x * y * Complex.log (1 - x * y * z) - Complex.log (1 - z / (x * y))) /
        ((1 - x) * (1 - y))) := by
  rw [rightPyramidAll3D_unit_tprod_eq_exp_tsum hx0 hy0 hxyz hxzy hyzx hzxy,
    tsum_3D_unit_closed hx0 hy0 hx1 hy1 hxyz hxzy hyzx hzxy]

/-- **3D reciprocal closed form `\eqref{21.12r}` (`RightPyramidAll 2`, exponential form).** -/
theorem rightPyramidAll3D_unit_rec_tprod_eq_exp_log {x y z : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxyz : ‖x * y * z‖ < 1) (hxzy : ‖x * z / y‖ < 1)
    (hyzx : ‖y * z / x‖ < 1) (hzxy : ‖z / (x * y)‖ < 1) :
    ∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v},
        (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2) ^ ((1 : ℂ) / (v.1 2 : ℂ)) =
      Complex.exp ((x * y * Complex.log (1 - x * y * z) + Complex.log (1 - z / (x * y)) -
        x * Complex.log (1 - x * z / y) - y * Complex.log (1 - y * z / x)) /
        ((1 - x) * (1 - y))) := by
  have h := rightPyramidAll_unit_vpv_rec_tprod_eq_exp_neg_tsum (x := ![x, y]) (z := z)
    (fun i ↦ by fin_cases i <;> assumption) (corner3D_of hxyz hxzy hyzx hzxy)
  have hc0 : (Fin.castSucc 0 : Fin 3) = 0 := rfl
  have hc1 : (Fin.castSucc 1 : Fin 3) = 1 := rfl
  have hl2 : (Fin.last 2 : Fin 3) = 2 := rfl
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1, hl2] at h
  rw [h, tsum_3D_unit_closed hx0 hy0 hx1 hy1 hxyz hxzy hyzx hzxy]; congr 1; ring

private lemma cpow_quot_3D_eq_exp {x y z : ℂ} (hxyz : ‖x * y * z‖ < 1) (hxzy : ‖x * z / y‖ < 1)
    (hyzx : ‖y * z / x‖ < 1) (hzxy : ‖z / (x * y)‖ < 1) :
    Complex.exp (x * Complex.log (1 - x * z / y) + y * Complex.log (1 - y * z / x) -
        x * y * Complex.log (1 - x * y * z) - Complex.log (1 - z / (x * y))) =
      ((1 - x * z / y) ^ x * (1 - y * z / x) ^ y) /
        ((1 - x * y * z) ^ (x * y) * (1 - z / (x * y))) := by
  rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add,
    Complex.cpow_def_of_ne_zero (rightOneSubNeZero hxzy),
    Complex.cpow_def_of_ne_zero (rightOneSubNeZero hyzx),
    Complex.cpow_def_of_ne_zero (rightOneSubNeZero hxyz),
    Complex.exp_log (rightOneSubNeZero hzxy)]
  simp only [mul_comm (Complex.log _)]
  field_simp [Complex.exp_ne_zero _, rightOneSubNeZero hzxy]

/-- Branch-safe `cpow` closed form for `\eqref{21.11r}` (`RightPyramidAll 2`). -/
theorem rightPyramidAll3D_unit_tprod_eq_cpow {x y z : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxyz : ‖x * y * z‖ < 1) (hxzy : ‖x * z / y‖ < 1)
    (hyzx : ‖y * z / x‖ < 1) (hzxy : ‖z / (x * y)‖ < 1)
    (him : (x * Complex.log (1 - x * z / y) + y * Complex.log (1 - y * z / x) -
      x * y * Complex.log (1 - x * y * z) - Complex.log (1 - z / (x * y))).im ∈
      Set.Ioc (-Real.pi) Real.pi) :
    ∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v},
        (1 / (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2)) ^ ((1 : ℂ) / (v.1 2 : ℂ)) =
      (((1 - x * z / y) ^ x * (1 - y * z / x) ^ y) /
        ((1 - x * y * z) ^ (x * y) * (1 - z / (x * y)))) ^ ((1 : ℂ) / ((1 - x) * (1 - y))) := by
  rw [rightPyramidAll3D_unit_tprod_eq_exp_log hx0 hy0 hx1 hy1 hxyz hxzy hyzx hzxy]
  exact rightExpLogEqCpowOfIm (d := (1 - x) * (1 - y))
    (cpow_quot_3D_eq_exp hxyz hxzy hyzx hzxy).symm him

/-- Branch-safe `cpow` closed form for `\eqref{21.12r}` (`RightPyramidAll 2`). -/
theorem rightPyramidAll3D_unit_rec_tprod_eq_cpow {x y z : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxyz : ‖x * y * z‖ < 1) (hxzy : ‖x * z / y‖ < 1)
    (hyzx : ‖y * z / x‖ < 1) (hzxy : ‖z / (x * y)‖ < 1)
    (him : (x * y * Complex.log (1 - x * y * z) + Complex.log (1 - z / (x * y)) -
      x * Complex.log (1 - x * z / y) - y * Complex.log (1 - y * z / x)).im ∈
      Set.Ioc (-Real.pi) Real.pi) :
    ∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v},
        (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2) ^ ((1 : ℂ) / (v.1 2 : ℂ)) =
      (((1 - x * y * z) ^ (x * y) * (1 - z / (x * y))) /
        ((1 - x * z / y) ^ x * (1 - y * z / x) ^ y)) ^ ((1 : ℂ) / ((1 - x) * (1 - y))) := by
  rw [rightPyramidAll3D_unit_rec_tprod_eq_exp_log hx0 hy0 hx1 hy1 hxyz hxzy hyzx hzxy]
  refine rightExpLogEqCpowOfIm (d := (1 - x) * (1 - y)) ?_ him
  have hexp := congrArg Inv.inv (cpow_quot_3D_eq_exp hxyz hxzy hyzx hzxy)
  rw [← Complex.exp_neg, inv_div,
    show -(x * Complex.log (1 - x * z / y) + y * Complex.log (1 - y * z / x) -
      x * y * Complex.log (1 - x * y * z) - Complex.log (1 - z / (x * y))) =
      x * y * Complex.log (1 - x * y * z) + Complex.log (1 - z / (x * y)) -
      x * Complex.log (1 - x * z / y) - y * Complex.log (1 - y * z / x) by ring] at hexp
  exact hexp.symm

/-- Real `Real.rpow` closed form for `\eqref{21.11r}` (`RightPyramidAll 2`). -/
theorem rightPyramidAll3D_unit_real_rpow {x y z : ℝ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxyz : |x * y * z| < 1) (hxzy : |x * z / y| < 1)
    (hyzx : |y * z / x| < 1) (hzxy : |z / (x * y)| < 1) :
    HasProd
      (fun v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v} ↦
        (1 / (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2)) ^ ((1 : ℝ) / (v.1 2 : ℝ)))
      ((((1 - x * z / y) ^ x * (1 - y * z / x) ^ y) /
        ((1 - x * y * z) ^ (x * y) * (1 - z / (x * y)))) ^ ((1 : ℝ) / ((1 - x) * (1 - y)))) := by
  have hxyzC : ‖(x : ℂ) * (y : ℂ) * (z : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real]; exact hxyz
  have hxzyC : ‖(x : ℂ) * (z : ℂ) / (y : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]; exact hxzy
  have hyzxC : ‖(y : ℂ) * (z : ℂ) / (x : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]; exact hyzx
  have hzxyC : ‖(z : ℂ) / ((x : ℂ) * (y : ℂ))‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]; exact hzxy
  have h1p : 0 < 1 - x * y * z := by linarith [abs_lt.mp hxyz]
  have h2p : 0 < 1 - x * z / y := by linarith [abs_lt.mp hxzy]
  have h3p : 0 < 1 - y * z / x := by linarith [abs_lt.mp hyzx]
  have h4p : 0 < 1 - z / (x * y) := by linarith [abs_lt.mp hzxy]
  have him : ((x : ℂ) * Complex.log (1 - (x : ℂ) * z / y) +
      (y : ℂ) * Complex.log (1 - (y : ℂ) * z / x) -
      (x : ℂ) * y * Complex.log (1 - (x : ℂ) * y * z) -
      Complex.log (1 - (z : ℂ) / (x * y))).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [show (1 - (x : ℂ) * z / y) = ((1 - x * z / y : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (y : ℂ) * z / x) = ((1 - y * z / x : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (x : ℂ) * y * z) = ((1 - x * y * z : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (z : ℂ) / (x * y)) = ((1 - z / (x * y) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h2p.le, ← Complex.ofReal_log h3p.le,
      ← Complex.ofReal_log h1p.le, ← Complex.ofReal_log h4p.le]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_im]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  have hC := rightPyramidAll3D_unit_tprod_eq_cpow (Complex.ofReal_ne_zero.mpr hx0)
    (Complex.ofReal_ne_zero.mpr hy0) (by exact_mod_cast hx1) (by exact_mod_cast hy1)
    hxyzC hxzyC hyzxC hzxyC him
  have hmC := hasProd_rightPyramidAll_unit_vpv (x := ![(x : ℂ), (y : ℂ)]) (z := (z : ℂ))
    (fun i ↦ by fin_cases i <;> exact Complex.ofReal_ne_zero.mpr ‹_›)
    (corner3D_of hxyzC hxzyC hyzxC hzxyC)
  have hc0 : (Fin.castSucc 0 : Fin 3) = 0 := rfl
  have hc1 : (Fin.castSucc 1 : Fin 3) = 1 := rfl
  have hl2 : (Fin.last 2 : Fin 3) = 2 := rfl
  have hmC' : HasProd
      (fun v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v} ↦
        (1 / (1 - (x : ℂ) ^ v.1 0 * (y : ℂ) ^ v.1 1 * (z : ℂ) ^ v.1 2)) ^
          ((1 : ℂ) / (v.1 2 : ℂ)))
      (Complex.exp (∑' k : ℕ, (∏ i : Fin 2, rightAllUnitLayerSum (![(x : ℂ), (y : ℂ)] i)
        (k + 1)) * ((z : ℂ) ^ (k + 1) / (k + 1 : ℂ)))) := by
    refine hmC.congr_fun fun v ↦ ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1, hl2]
  have hpC : HasProd
      (fun v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v} ↦
        (1 / (1 - (x : ℂ) ^ v.1 0 * (y : ℂ) ^ v.1 1 * (z : ℂ) ^ v.1 2)) ^
          ((1 : ℂ) / (v.1 2 : ℂ)))
      ((((1 - (x : ℂ) * z / y) ^ (x : ℂ) * (1 - (y : ℂ) * z / x) ^ (y : ℂ)) /
        ((1 - (x : ℂ) * y * z) ^ ((x : ℂ) * y) * (1 - (z : ℂ) / (x * y)))) ^
          ((1 : ℂ) / ((1 - x) * (1 - y)))) := by
    rw [← hC, hmC'.tprod_eq]; exact hmC'
  have hreal_rhs : (((((((1 - x * z / y) ^ x * (1 - y * z / x) ^ y) /
        ((1 - x * y * z) ^ (x * y) * (1 - z / (x * y)))) ^ ((1 : ℝ) / ((1 - x) * (1 - y)))) :
        ℝ) : ℂ)) =
      (((1 - (x : ℂ) * z / y) ^ (x : ℂ) * (1 - (y : ℂ) * z / x) ^ (y : ℂ)) /
        ((1 - (x : ℂ) * y * z) ^ ((x : ℂ) * y) * (1 - (z : ℂ) / (x * y)))) ^
          ((1 : ℂ) / ((1 - x) * (1 - y))) := by
    have hbase : 0 < ((1 - x * z / y) ^ x * (1 - y * z / x) ^ y) /
        ((1 - x * y * z) ^ (x * y) * (1 - z / (x * y))) :=
      div_pos (mul_pos (Real.rpow_pos_of_pos h2p _) (Real.rpow_pos_of_pos h3p _))
        (mul_pos (Real.rpow_pos_of_pos h1p _) h4p)
    rw [Complex.ofReal_cpow hbase.le, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow h2p.le, Complex.ofReal_cpow h3p.le, Complex.ofReal_cpow h1p.le]
    simp
  rw [← hreal_rhs] at hpC
  refine rightRealHasProdOfComplex (hpC.congr_fun fun v ↦ ?_)
  have hlt := abs_monomial_lt_one_3D hx0 hy0 hxyzC hxzyC hyzxC hzxyC v.2.1
  have hpos : 0 < 1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2 := by linarith [abs_lt.mp hlt]
  rw [Complex.ofReal_cpow (div_nonneg zero_le_one hpos.le)]; simp

/-- Real `Real.rpow` closed form for `\eqref{21.12r}` (`RightPyramidAll 2`). -/
theorem rightPyramidAll3D_unit_rec_real_rpow {x y z : ℝ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxyz : |x * y * z| < 1) (hxzy : |x * z / y| < 1)
    (hyzx : |y * z / x| < 1) (hzxy : |z / (x * y)| < 1) :
    HasProd
      (fun v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v} ↦
        (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2) ^ ((1 : ℝ) / (v.1 2 : ℝ)))
      ((((1 - x * y * z) ^ (x * y) * (1 - z / (x * y))) /
        ((1 - x * z / y) ^ x * (1 - y * z / x) ^ y)) ^ ((1 : ℝ) / ((1 - x) * (1 - y)))) := by
  have hxyzC : ‖(x : ℂ) * (y : ℂ) * (z : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real]; exact hxyz
  have hxzyC : ‖(x : ℂ) * (z : ℂ) / (y : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]; exact hxzy
  have hyzxC : ‖(y : ℂ) * (z : ℂ) / (x : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]; exact hyzx
  have hzxyC : ‖(z : ℂ) / ((x : ℂ) * (y : ℂ))‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]; exact hzxy
  have h1p : 0 < 1 - x * y * z := by linarith [abs_lt.mp hxyz]
  have h2p : 0 < 1 - x * z / y := by linarith [abs_lt.mp hxzy]
  have h3p : 0 < 1 - y * z / x := by linarith [abs_lt.mp hyzx]
  have h4p : 0 < 1 - z / (x * y) := by linarith [abs_lt.mp hzxy]
  have hbase : 0 < ((1 - x * z / y) ^ x * (1 - y * z / x) ^ y) /
      ((1 - x * y * z) ^ (x * y) * (1 - z / (x * y))) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos h2p _) (Real.rpow_pos_of_pos h3p _))
      (mul_pos (Real.rpow_pos_of_pos h1p _) h4p)
  have hinv := (rightPyramidAll3D_unit_real_rpow hx0 hy0 hx1 hy1 hxyz hxzy hyzx hzxy).inv₀
    (Real.rpow_pos_of_pos hbase _).ne'
  refine (hinv.congr_fun fun v ↦ ?_).trans_eq ?_
  · have hlt := abs_monomial_lt_one_3D hx0 hy0 hxyzC hxzyC hyzxC hzxyC v.2.1
    have hpos : 0 < 1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2 := by linarith [abs_lt.mp hlt]
    rw [← Real.inv_rpow (div_nonneg zero_le_one hpos.le)]
    simp only [one_div, inv_inv]
  · rw [← Real.inv_rpow hbase.le, inv_div]

/-- Exact 3D inclusion-exclusion factorization of `RightPyramidAll 2` into the `z`-axis,
two `RightPyramidNonzero 1` planes, and `RightPyramidNonzero 2`. -/
theorem rightPyramidAll3D_unit_tprod_eq_mul_nonzero {x y z : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxyz : ‖x * y * z‖ < 1) (hxzy : ‖x * z / y‖ < 1) (hyzx : ‖y * z / x‖ < 1)
    (hzxy : ‖z / (x * y)‖ < 1) :
    ∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidAll 2 ∧ IsVPV v},
        (1 / (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2)) ^ ((1 : ℂ) / (v.1 2 : ℂ)) =
      (1 / (1 - z)) *
        (∏' u : {u : Fin 2 → ℤ // u ∈ RightPyramidNonzero 1 ∧ IsVPV u},
          (1 / (1 - x ^ u.1 0 * z ^ u.1 1)) ^ ((1 : ℂ) / (u.1 1 : ℂ))) *
        (∏' u : {u : Fin 2 → ℤ // u ∈ RightPyramidNonzero 1 ∧ IsVPV u},
          (1 / (1 - y ^ u.1 0 * z ^ u.1 1)) ^ ((1 : ℂ) / (u.1 1 : ℂ))) *
        (∏' v : {v : Fin 3 → ℤ // v ∈ RightPyramidNonzero 2 ∧ IsVPV v},
          (1 / (1 - x ^ v.1 0 * y ^ v.1 1 * z ^ v.1 2)) ^ ((1 : ℂ) / (v.1 2 : ℂ))) := by
  have hxz : ‖x * z‖ < 1 :=
    norm_lt_one_of_sq_mul (by field_simp [hy0]) hxyz hxzy
  have hzx : ‖z / x‖ < 1 :=
    norm_lt_one_of_sq_mul (by field_simp [hx0, hy0]) hyzx hzxy
  have hyz : ‖y * z‖ < 1 :=
    norm_lt_one_of_sq_mul (by field_simp [hx0]) hxyz hyzx
  have hzy : ‖z / y‖ < 1 :=
    norm_lt_one_of_sq_mul (by field_simp [hx0, hy0]) hxzy hzxy
  have hz1 : ‖z‖ < 1 := norm_lt_one_of_mul_and_div hx0 hxz hzx
  have hs0 := Complex.hasSum_taylorSeries_neg_log' hz1
  have hsx : Summable fun k : ℕ ↦
      rightNonzeroLayerSum 0 x (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)) := by
    simpa [Fin.prod_univ_one] using summable_rightNonzeroLayerSum_prod (x := ![x]) (z := z)
      (b := ![0]) (c := 1) (fun i ↦ by fin_cases i; exact hx0) (corner2D_of hxz hzx)
  have hsy : Summable fun k : ℕ ↦
      rightNonzeroLayerSum 0 y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)) := by
    simpa [Fin.prod_univ_one] using summable_rightNonzeroLayerSum_prod (x := ![y]) (z := z)
      (b := ![0]) (c := 1) (fun i ↦ by fin_cases i; exact hy0) (corner2D_of hyz hzy)
  have hsxy : Summable fun k : ℕ ↦
      rightNonzeroLayerSum 0 x (k + 1) * rightNonzeroLayerSum 0 y (k + 1) *
        (z ^ (k + 1) / (k + 1 : ℂ)) := by
    simpa [Fin.prod_univ_two] using summable_rightNonzeroLayerSum_prod (x := ![x, y]) (z := z)
      (b := ![0, 0]) (c := 1) (fun i ↦ by fin_cases i <;> assumption)
      (corner3D_of hxyz hxzy hyzx hzxy)
  have hts : ∑' k : ℕ, rightAllUnitLayerSum x (k + 1) * rightAllUnitLayerSum y (k + 1) *
        (z ^ (k + 1) / (k + 1 : ℂ)) =
      -Complex.log (1 - z) +
        (∑' k : ℕ, rightNonzeroLayerSum 0 x (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ))) +
        (∑' k : ℕ, rightNonzeroLayerSum 0 y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ))) +
        (∑' k : ℕ, rightNonzeroLayerSum 0 x (k + 1) * rightNonzeroLayerSum 0 y (k + 1) *
          (z ^ (k + 1) / (k + 1 : ℂ))) := by
    rw [← hs0.tsum_eq, ← hs0.summable.tsum_add hsx, ← (hs0.summable.add hsx).tsum_add hsy,
      ← ((hs0.summable.add hsx).add hsy).tsum_add hsxy]
    refine tsum_congr fun k ↦ ?_
    rw [rightAllUnitLayerSum_eq_one_add x (k + 1), rightAllUnitLayerSum_eq_one_add y (k + 1)]
    ring
  rw [rightPyramidAll3D_unit_tprod_eq_exp_tsum hx0 hy0 hxyz hxzy hyzx hzxy, hts,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
    Complex.exp_log (rightOneSubNeZero hz1), one_div]
  have hnzx := rightPyramidNonzero2D_tprod_eq_exp_tsum hx0 hxz hzx (a := 0) (b := 1) (by ring)
  have hnzy := rightPyramidNonzero2D_tprod_eq_exp_tsum hy0 hyz hzy (a := 0) (b := 1) (by ring)
  have hnz3 := rightPyramidNonzero3D_tprod_eq_exp_tsum hx0 hy0 hxyz hxzy hyzx hzxy
    (a := 0) (b := 0) (c := 1) (by ring)
  simp only [Complex.cpow_zero, one_mul, mul_one, Complex.cpow_one] at hnzx hnzy hnz3
  rw [hnzx, hnzy, hnz3]

end Dim3

/-! ### 2. 4D Right-Hyperpyramid VPV Identities and Determinant Series (Section 8) -/

section Dim4

/-- Corner condition for 4D right hyperpyramids (`8` corners `(±1, ±1, ±1)`). -/
theorem corner4D_of {w x y z : ℂ} (hwxyz : ‖w * x * y * z‖ < 1) (hwxzy : ‖w * x * z / y‖ < 1)
    (hwyzx : ‖w * y * z / x‖ < 1) (hwzxy : ‖w * z / (x * y)‖ < 1)
    (hxyzw : ‖x * y * z / w‖ < 1) (hxzwy : ‖x * z / (w * y)‖ < 1)
    (hyzwx : ‖y * z / (w * x)‖ < 1) (hzwxy : ‖z / (w * x * y)‖ < 1) :
    ∀ ε : Fin 3 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) →
      ‖z * ∏ i : Fin 3, (![w, x, y] i) ^ ε i‖ < 1 := by
  intro ε hε
  rw [Fin.prod_univ_three]
  have hv0 : ![w, x, y] 0 = w := rfl
  have hv1 : ![w, x, y] 1 = x := rfl
  have hv2 : ![w, x, y] 2 = y := rfl
  rw [hv0, hv1, hv2]
  rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> rcases hε 2 with h2 | h2 <;>
    simp only [h0, h1, h2, zpow_one, zpow_neg_one]
  · simpa [mul_assoc, mul_comm, mul_left_comm] using hwxyz
  · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hwxzy
  · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hwyzx
  · simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm] using hwzxy
  · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hxyzw
  · simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm] using hxzwy
  · simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm] using hyzwx
  · simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm] using hzwxy

private lemma fin4_monomial (w x y z : ℂ) (v : Fin 4 → ℤ) :
    (∏ i : Fin 3, ![w, x, y] i ^ v i.castSucc) * z ^ v (Fin.last 3) =
      w ^ v 0 * x ^ v 1 * y ^ v 2 * z ^ v 3 := by
  rw [Fin.prod_univ_three]
  have hv0 : ![w, x, y] 0 = w := rfl
  have hv1 : ![w, x, y] 1 = x := rfl
  have hv2 : ![w, x, y] 2 = y := rfl
  have hc0 : (Fin.castSucc 0 : Fin 4) = 0 := rfl
  have hc1 : (Fin.castSucc 1 : Fin 4) = 1 := rfl
  have hc2 : (Fin.castSucc 2 : Fin 4) = 2 := rfl
  have hl3 : (Fin.last 3 : Fin 4) = 3 := rfl
  rw [hv0, hv1, hv2, hc0, hc1, hc2, hl3]

private lemma fin4_nz_exp (r s t u : ℂ) (v : Fin 4 → ℤ) :
    (∏ i : Fin 3, (v i.castSucc : ℂ) ^ ![r, s, t] i) * (v (Fin.last 3) : ℂ) ^ u =
      (v 0 : ℂ) ^ r * (v 1 : ℂ) ^ s * (v 2 : ℂ) ^ t * (v 3 : ℂ) ^ u := by
  rw [Fin.prod_univ_three]
  have hb0 : ![r, s, t] 0 = r := rfl
  have hb1 : ![r, s, t] 1 = s := rfl
  have hb2 : ![r, s, t] 2 = t := rfl
  have hc0 : (Fin.castSucc 0 : Fin 4) = 0 := rfl
  have hc1 : (Fin.castSucc 1 : Fin 4) = 1 := rfl
  have hc2 : (Fin.castSucc 2 : Fin 4) = 2 := rfl
  have hl3 : (Fin.last 3 : Fin 4) = 3 := rfl
  rw [hb0, hb1, hb2, hc0, hc1, hc2, hl3]

private lemma fin4_layer_sum (w x y : ℂ) (k : ℕ) :
    (∏ i : Fin 3, rightAllUnitLayerSum (![w, x, y] i) (k + 1)) =
      rightAllUnitLayerSum w (k + 1) * rightAllUnitLayerSum x (k + 1) *
        rightAllUnitLayerSum y (k + 1) := by
  rw [Fin.prod_univ_three]
  have hv0 : ![w, x, y] 0 = w := rfl
  have hv1 : ![w, x, y] 1 = x := rfl
  have hv2 : ![w, x, y] 2 = y := rfl
  rw [hv0, hv1, hv2]

private lemma fin4_nz_layer_sum (r s t w x y : ℂ) (k : ℕ) :
    (∏ i : Fin 3, rightNonzeroLayerSum (![r, s, t] i) (![w, x, y] i) (k + 1)) =
      rightNonzeroLayerSum r w (k + 1) * rightNonzeroLayerSum s x (k + 1) *
        rightNonzeroLayerSum t y (k + 1) := by
  rw [Fin.prod_univ_three]
  have hv0 : ![w, x, y] 0 = w := rfl
  have hv1 : ![w, x, y] 1 = x := rfl
  have hv2 : ![w, x, y] 2 = y := rfl
  have hb0 : ![r, s, t] 0 = r := rfl
  have hb1 : ![r, s, t] 1 = s := rfl
  have hb2 : ![r, s, t] 2 = t := rfl
  rw [hv0, hv1, hv2, hb0, hb1, hb2]

private lemma abs_monomial_lt_one_4D {w x y z : ℝ} (hw0 : w ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h1C : ‖(w : ℂ) * x * y * z‖ < 1) (h2C : ‖(w : ℂ) * x * z / y‖ < 1)
    (h3C : ‖(w : ℂ) * y * z / x‖ < 1) (h4C : ‖(w : ℂ) * z / (x * y)‖ < 1)
    (h5C : ‖(x : ℂ) * y * z / w‖ < 1) (h6C : ‖(x : ℂ) * z / (w * y)‖ < 1)
    (h7C : ‖(y : ℂ) * z / (w * x)‖ < 1) (h8C : ‖(z : ℂ) / (w * x * y)‖ < 1)
    {v : Fin 4 → ℤ} (hv : v ∈ RightPyramidAll 3) :
    |w ^ v 0 * x ^ v 1 * y ^ v 2 * z ^ v 3| < 1 := by
  have h := rightNormMonomialLtOne (x := ![(w : ℂ), x, y]) (z := (z : ℂ))
    (fun i ↦ by fin_cases i <;> exact Complex.ofReal_ne_zero.mpr ‹_›)
    (corner4D_of h1C h2C h3C h4C h5C h6C h7C h8C) hv
  rw [fin4_monomial] at h
  have hreal : ((w ^ v 0 * x ^ v 1 * y ^ v 2 * z ^ v 3 : ℝ) : ℂ) =
      (w : ℂ) ^ v 0 * x ^ v 1 * y ^ v 2 * z ^ v 3 := by
    push_cast; rfl
  rwa [← hreal, Complex.norm_real] at h

/-- **Corollary 8.1 (`RightPyramidNonzero 3`, repaired `\eqref{21.16ar}`).**
General `r + s + t + u = 1` 4D VPV identity with symmetric range `|a|, |b|, |c| ≤ d`. -/
theorem rightPyramidNonzero4D_tprod_eq_exp_tsum {w x y z r s t u : ℂ} (hw0 : w ≠ 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hwxyz : ‖w * x * y * z‖ < 1) (hwxzy : ‖w * x * z / y‖ < 1)
    (hwyzx : ‖w * y * z / x‖ < 1) (hwzxy : ‖w * z / (x * y)‖ < 1)
    (hxyzw : ‖x * y * z / w‖ < 1) (hxzwy : ‖x * z / (w * y)‖ < 1)
    (hyzwx : ‖y * z / (w * x)‖ < 1) (hzwxy : ‖z / (w * x * y)‖ < 1)
    (hrstu : r + s + t + u = 1) :
    ∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidNonzero 3 ∧ IsVPV v},
        (1 / (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^
          ((1 : ℂ) / ((v.1 0 : ℂ) ^ r * (v.1 1 : ℂ) ^ s * (v.1 2 : ℂ) ^ t *
            (v.1 3 : ℂ) ^ u)) =
      Complex.exp (∑' k : ℕ, rightNonzeroLayerSum r w (k + 1) *
        rightNonzeroLayerSum s x (k + 1) * rightNonzeroLayerSum t y (k + 1) *
        (z ^ (k + 1) / (k + 1 : ℂ) ^ u)) := by
  have h := rightPyramidNonzero_vpv_tprod_eq_exp_tsum (x := ![w, x, y]) (z := z)
    (b := ![r, s, t]) (c := u) (fun i ↦ by fin_cases i <;> assumption)
    (corner4D_of hwxyz hwxzy hwyzx hwzxy hxyzw hxzwy hyzwx hzwxy) (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hb2 : ![r, s, t] 2 = t := rfl
      rw [hb2]; linear_combination hrstu)
  simp_rw [fin4_monomial, fin4_nz_exp, fin4_nz_layer_sum] at h
  exact h

/-- Full `RightPyramidAll 3` 4D identity for `r = s = t = 0, u = 1`. -/
theorem rightPyramidAll4D_unit_tprod_eq_exp_tsum {w x y z : ℂ} (hw0 : w ≠ 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (hwxyz : ‖w * x * y * z‖ < 1) (hwxzy : ‖w * x * z / y‖ < 1)
    (hwyzx : ‖w * y * z / x‖ < 1) (hwzxy : ‖w * z / (x * y)‖ < 1)
    (hxyzw : ‖x * y * z / w‖ < 1) (hxzwy : ‖x * z / (w * y)‖ < 1)
    (hyzwx : ‖y * z / (w * x)‖ < 1) (hzwxy : ‖z / (w * x * y)‖ < 1) :
    ∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v},
        (1 / (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^ ((1 : ℂ) / (v.1 3 : ℂ)) =
      Complex.exp (∑' k : ℕ, rightAllUnitLayerSum w (k + 1) *
        rightAllUnitLayerSum x (k + 1) * rightAllUnitLayerSum y (k + 1) *
        (z ^ (k + 1) / (k + 1 : ℂ))) := by
  have h := rightPyramidAll_unit_vpv_tprod_eq_exp_tsum (x := ![w, x, y]) (z := z)
    (fun i ↦ by fin_cases i <;> assumption)
    (corner4D_of hwxyz hwxzy hwyzx hwzxy hxyzw hxzwy hyzwx hzwxy)
  have hl3 : (Fin.last 3 : Fin 4) = 3 := rfl
  simp_rw [fin4_monomial, fin4_layer_sum] at h
  simpa only [hl3] using h

/-- Numerator logarithmic combination appearing in the 4D right-hyperpyramid closed forms
`\eqref{21.11r1}` and `\eqref{21.12r1}`. -/
noncomputable def rightAll4DLogNumer (w x y z : ℂ) : ℂ :=
  w * x * y * Complex.log (1 - w * x * y * z) +
    w * Complex.log (1 - w * z / (x * y)) +
    x * Complex.log (1 - x * z / (w * y)) +
    y * Complex.log (1 - y * z / (w * x)) -
    w * x * Complex.log (1 - w * x * z / y) -
    w * y * Complex.log (1 - w * y * z / x) -
    x * y * Complex.log (1 - x * y * z / w) -
    Complex.log (1 - z / (w * x * y))

/-- Definitional unfolding of `rightAll4DLogNumer`. -/
theorem rightAll4DLogNumer_def (w x y z : ℂ) :
    rightAll4DLogNumer w x y z =
      w * x * y * Complex.log (1 - w * x * y * z) +
        w * Complex.log (1 - w * z / (x * y)) +
        x * Complex.log (1 - x * z / (w * y)) +
        y * Complex.log (1 - y * z / (w * x)) -
        w * x * Complex.log (1 - w * x * z / y) -
        w * y * Complex.log (1 - w * y * z / x) -
        x * y * Complex.log (1 - x * y * z / w) -
        Complex.log (1 - z / (w * x * y)) := rfl

private lemma tsum_4D_unit_closed {w x y z : ℂ} (hw0 : w ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hw1 : w ≠ 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hwxyz : ‖w * x * y * z‖ < 1)
    (hwxzy : ‖w * x * z / y‖ < 1) (hwyzx : ‖w * y * z / x‖ < 1)
    (hwzxy : ‖w * z / (x * y)‖ < 1) (hxyzw : ‖x * y * z / w‖ < 1)
    (hxzwy : ‖x * z / (w * y)‖ < 1) (hyzwx : ‖y * z / (w * x)‖ < 1)
    (hzwxy : ‖z / (w * x * y)‖ < 1) :
    ∑' k : ℕ, rightAllUnitLayerSum w (k + 1) * rightAllUnitLayerSum x (k + 1) *
        rightAllUnitLayerSum y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)) =
      rightAll4DLogNumer w x y z / ((1 - w) * (1 - x) * (1 - y)) := by
  let d := (1 - w) * (1 - x) * (1 - y)
  have h1 := (Complex.hasSum_taylorSeries_neg_log' hwxyz).mul_left (-w * x * y / d)
  have h2 := (Complex.hasSum_taylorSeries_neg_log' hwxzy).mul_left (w * x / d)
  have h3 := (Complex.hasSum_taylorSeries_neg_log' hwyzx).mul_left (w * y / d)
  have h4 := (Complex.hasSum_taylorSeries_neg_log' hwzxy).mul_left (-w / d)
  have h5 := (Complex.hasSum_taylorSeries_neg_log' hxyzw).mul_left (x * y / d)
  have h6 := (Complex.hasSum_taylorSeries_neg_log' hxzwy).mul_left (-x / d)
  have h7 := (Complex.hasSum_taylorSeries_neg_log' hyzwx).mul_left (-y / d)
  have h8 := (Complex.hasSum_taylorSeries_neg_log' hzwxy).mul_left (1 / d)
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hcongr : ∀ k : ℕ,
      rightAllUnitLayerSum w (k + 1) * rightAllUnitLayerSum x (k + 1) *
          rightAllUnitLayerSum y (k + 1) * (z ^ (k + 1) / (k + 1 : ℂ)) =
        (-w * x * y / d) * ((w * x * y * z) ^ (k + 1) / (k + 1 : ℂ)) +
          (w * x / d) * ((w * x * z / y) ^ (k + 1) / (k + 1 : ℂ)) +
          (w * y / d) * ((w * y * z / x) ^ (k + 1) / (k + 1 : ℂ)) +
          (-w / d) * ((w * z / (x * y)) ^ (k + 1) / (k + 1 : ℂ)) +
          (x * y / d) * ((x * y * z / w) ^ (k + 1) / (k + 1 : ℂ)) +
          (-x / d) * ((x * z / (w * y)) ^ (k + 1) / (k + 1 : ℂ)) +
          (-y / d) * ((y * z / (w * x)) ^ (k + 1) / (k + 1 : ℂ)) +
          (1 / d) * ((z / (w * x * y)) ^ (k + 1) / (k + 1 : ℂ)) := by
    intro k
    rw [rightAllUnitLayerSum_eq_div hw0 hw1 (k + 1), rightAllUnitLayerSum_eq_div hx0 hx1 (k + 1),
      rightAllUnitLayerSum_eq_div hy0 hy1 (k + 1)]
    simp only [mul_pow, div_pow]
    have hwk : w ^ (k + 1) ≠ 0 := pow_ne_zero _ hw0
    have hxk : x ^ (k + 1) ≠ 0 := pow_ne_zero _ hx0
    have hyk : y ^ (k + 1) ≠ 0 := pow_ne_zero _ hy0
    dsimp only [d]; field_simp [h1w, h1x, h1y, hwk, hxk, hyk]
    rw [show 2 * (k + 1) + 1 = (k + 1) + (k + 1) + 1 by omega, pow_add, pow_add, pow_one]; ring
  rw [((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).congr_fun
    hcongr).tsum_eq]
  dsimp only [rightAll4DLogNumer, d]; field_simp [h1w, h1x, h1y]; ring

/-- **4D closed form `\eqref{21.11r1}` (`RightPyramidAll 3`, exponential form).** -/
theorem rightPyramidAll4D_unit_tprod_eq_exp_log {w x y z : ℂ} (hw0 : w ≠ 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (hw1 : w ≠ 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hwxyz : ‖w * x * y * z‖ < 1)
    (hwxzy : ‖w * x * z / y‖ < 1) (hwyzx : ‖w * y * z / x‖ < 1)
    (hwzxy : ‖w * z / (x * y)‖ < 1) (hxyzw : ‖x * y * z / w‖ < 1)
    (hxzwy : ‖x * z / (w * y)‖ < 1) (hyzwx : ‖y * z / (w * x)‖ < 1)
    (hzwxy : ‖z / (w * x * y)‖ < 1) :
    ∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v},
        (1 / (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^ ((1 : ℂ) / (v.1 3 : ℂ)) =
      Complex.exp (rightAll4DLogNumer w x y z / ((1 - w) * (1 - x) * (1 - y))) := by
  rw [rightPyramidAll4D_unit_tprod_eq_exp_tsum hw0 hx0 hy0 hwxyz hwxzy hwyzx hwzxy hxyzw
    hxzwy hyzwx hzwxy, tsum_4D_unit_closed hw0 hx0 hy0 hw1 hx1 hy1 hwxyz hwxzy hwyzx hwzxy
    hxyzw hxzwy hyzwx hzwxy]

/-- **4D reciprocal closed form `\eqref{21.12r1}` (`RightPyramidAll 3`, exponential form).** -/
theorem rightPyramidAll4D_unit_rec_tprod_eq_exp_log {w x y z : ℂ} (hw0 : w ≠ 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (hw1 : w ≠ 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hwxyz : ‖w * x * y * z‖ < 1)
    (hwxzy : ‖w * x * z / y‖ < 1) (hwyzx : ‖w * y * z / x‖ < 1)
    (hwzxy : ‖w * z / (x * y)‖ < 1) (hxyzw : ‖x * y * z / w‖ < 1)
    (hxzwy : ‖x * z / (w * y)‖ < 1) (hyzwx : ‖y * z / (w * x)‖ < 1)
    (hzwxy : ‖z / (w * x * y)‖ < 1) :
    ∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v},
        (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3) ^ ((1 : ℂ) / (v.1 3 : ℂ)) =
      Complex.exp (-rightAll4DLogNumer w x y z / ((1 - w) * (1 - x) * (1 - y))) := by
  have h := rightPyramidAll_unit_vpv_rec_tprod_eq_exp_neg_tsum (x := ![w, x, y]) (z := z)
    (fun i ↦ by fin_cases i <;> assumption)
    (corner4D_of hwxyz hwxzy hwyzx hwzxy hxyzw hxzwy hyzwx hzwxy)
  have hl3 : (Fin.last 3 : Fin 4) = 3 := rfl
  simp_rw [fin4_monomial, fin4_layer_sum] at h
  simp only [hl3] at h
  rw [h, tsum_4D_unit_closed hw0 hx0 hy0 hw1 hx1 hy1 hwxyz hwxzy hwyzx hwzxy hxyzw
    hxzwy hyzwx hzwxy]; congr 1; ring

private lemma cpow_quot_4D_eq_exp {w x y z : ℂ} (hwxyz : ‖w * x * y * z‖ < 1)
    (hwxzy : ‖w * x * z / y‖ < 1) (hwyzx : ‖w * y * z / x‖ < 1)
    (hwzxy : ‖w * z / (x * y)‖ < 1) (hxyzw : ‖x * y * z / w‖ < 1)
    (hxzwy : ‖x * z / (w * y)‖ < 1) (hyzwx : ‖y * z / (w * x)‖ < 1)
    (hzwxy : ‖z / (w * x * y)‖ < 1) :
    Complex.exp (rightAll4DLogNumer w x y z) =
      ((1 - w * x * y * z) ^ (w * x * y) * (1 - w * z / (x * y)) ^ w *
        (1 - x * z / (w * y)) ^ x * (1 - y * z / (w * x)) ^ y) /
        ((1 - w * x * z / y) ^ (w * x) * (1 - w * y * z / x) ^ (w * y) *
          (1 - x * y * z / w) ^ (x * y) * (1 - z / (w * x * y))) := by
  dsimp only [rightAll4DLogNumer]
  rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, Complex.exp_add,
    Complex.exp_add, Complex.exp_add,
    Complex.cpow_def_of_ne_zero (rightOneSubNeZero hwxyz),
    Complex.cpow_def_of_ne_zero (rightOneSubNeZero hwzxy),
    Complex.cpow_def_of_ne_zero (rightOneSubNeZero hxzwy),
    Complex.cpow_def_of_ne_zero (rightOneSubNeZero hyzwx),
    Complex.cpow_def_of_ne_zero (rightOneSubNeZero hwxzy),
    Complex.cpow_def_of_ne_zero (rightOneSubNeZero hwyzx),
    Complex.cpow_def_of_ne_zero (rightOneSubNeZero hxyzw),
    Complex.exp_log (rightOneSubNeZero hzwxy)]
  simp only [mul_comm (Complex.log _)]
  field_simp [Complex.exp_ne_zero _, rightOneSubNeZero hzwxy]

/-- Branch-safe `cpow` closed form for `\eqref{21.11r1}` (`RightPyramidAll 3`). -/
theorem rightPyramidAll4D_unit_tprod_eq_cpow {w x y z : ℂ} (hw0 : w ≠ 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (hw1 : w ≠ 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hwxyz : ‖w * x * y * z‖ < 1)
    (hwxzy : ‖w * x * z / y‖ < 1) (hwyzx : ‖w * y * z / x‖ < 1)
    (hwzxy : ‖w * z / (x * y)‖ < 1) (hxyzw : ‖x * y * z / w‖ < 1)
    (hxzwy : ‖x * z / (w * y)‖ < 1) (hyzwx : ‖y * z / (w * x)‖ < 1)
    (hzwxy : ‖z / (w * x * y)‖ < 1)
    (him : (rightAll4DLogNumer w x y z).im ∈ Set.Ioc (-Real.pi) Real.pi) :
    ∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v},
        (1 / (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^ ((1 : ℂ) / (v.1 3 : ℂ)) =
      (((1 - w * x * y * z) ^ (w * x * y) * (1 - w * z / (x * y)) ^ w *
        (1 - x * z / (w * y)) ^ x * (1 - y * z / (w * x)) ^ y) /
        ((1 - w * x * z / y) ^ (w * x) * (1 - w * y * z / x) ^ (w * y) *
          (1 - x * y * z / w) ^ (x * y) * (1 - z / (w * x * y)))) ^
          ((1 : ℂ) / ((1 - w) * (1 - x) * (1 - y))) := by
  rw [rightPyramidAll4D_unit_tprod_eq_exp_log hw0 hx0 hy0 hw1 hx1 hy1 hwxyz hwxzy hwyzx hwzxy
    hxyzw hxzwy hyzwx hzwxy]
  exact rightExpLogEqCpowOfIm (d := (1 - w) * (1 - x) * (1 - y))
    (cpow_quot_4D_eq_exp hwxyz hwxzy hwyzx hwzxy hxyzw hxzwy hyzwx hzwxy).symm him

/-- Branch-safe `cpow` closed form for `\eqref{21.12r1}` (`RightPyramidAll 3`). -/
theorem rightPyramidAll4D_unit_rec_tprod_eq_cpow {w x y z : ℂ} (hw0 : w ≠ 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (hw1 : w ≠ 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hwxyz : ‖w * x * y * z‖ < 1)
    (hwxzy : ‖w * x * z / y‖ < 1) (hwyzx : ‖w * y * z / x‖ < 1)
    (hwzxy : ‖w * z / (x * y)‖ < 1) (hxyzw : ‖x * y * z / w‖ < 1)
    (hxzwy : ‖x * z / (w * y)‖ < 1) (hyzwx : ‖y * z / (w * x)‖ < 1)
    (hzwxy : ‖z / (w * x * y)‖ < 1)
    (him : (-rightAll4DLogNumer w x y z).im ∈ Set.Ioc (-Real.pi) Real.pi) :
    ∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v},
        (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3) ^ ((1 : ℂ) / (v.1 3 : ℂ)) =
      (((1 - w * x * z / y) ^ (w * x) * (1 - w * y * z / x) ^ (w * y) *
        (1 - x * y * z / w) ^ (x * y) * (1 - z / (w * x * y))) /
        ((1 - w * x * y * z) ^ (w * x * y) * (1 - w * z / (x * y)) ^ w *
          (1 - x * z / (w * y)) ^ x * (1 - y * z / (w * x)) ^ y)) ^
          ((1 : ℂ) / ((1 - w) * (1 - x) * (1 - y))) := by
  rw [rightPyramidAll4D_unit_rec_tprod_eq_exp_log hw0 hx0 hy0 hw1 hx1 hy1 hwxyz hwxzy hwyzx hwzxy
    hxyzw hxzwy hyzwx hzwxy]
  refine rightExpLogEqCpowOfIm (d := (1 - w) * (1 - x) * (1 - y)) ?_ him
  have hexp := congrArg Inv.inv (cpow_quot_4D_eq_exp hwxyz hwxzy hwyzx hwzxy hxyzw hxzwy
    hyzwx hzwxy)
  rw [← Complex.exp_neg, inv_div] at hexp
  exact hexp.symm

/-- Real `Real.rpow` closed form for `\eqref{21.11r1}` (`RightPyramidAll 3`). -/
theorem rightPyramidAll4D_unit_real_rpow {w x y z : ℝ} (hw0 : w ≠ 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (hw1 : w ≠ 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hwxyz : |w * x * y * z| < 1)
    (hwxzy : |w * x * z / y| < 1) (hwyzx : |w * y * z / x| < 1)
    (hwzxy : |w * z / (x * y)| < 1) (hxyzw : |x * y * z / w| < 1)
    (hxzwy : |x * z / (w * y)| < 1) (hyzwx : |y * z / (w * x)| < 1)
    (hzwxy : |z / (w * x * y)| < 1) :
    HasProd
      (fun v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v} ↦
        (1 / (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^ ((1 : ℝ) / (v.1 3 : ℝ)))
      ((((1 - w * x * y * z) ^ (w * x * y) * (1 - w * z / (x * y)) ^ w *
        (1 - x * z / (w * y)) ^ x * (1 - y * z / (w * x)) ^ y) /
        ((1 - w * x * z / y) ^ (w * x) * (1 - w * y * z / x) ^ (w * y) *
          (1 - x * y * z / w) ^ (x * y) * (1 - z / (w * x * y)))) ^
          ((1 : ℝ) / ((1 - w) * (1 - x) * (1 - y)))) := by
  have h1C : ‖(w : ℂ) * x * y * z‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real]
    exact hwxyz
  have h2C : ‖(w : ℂ) * x * z / y‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hwxzy
  have h3C : ‖(w : ℂ) * y * z / x‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hwyzx
  have h4C : ‖(w : ℂ) * z / (x * y)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hwzxy
  have h5C : ‖(x : ℂ) * y * z / w‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hxyzw
  have h6C : ‖(x : ℂ) * z / (w * y)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hxzwy
  have h7C : ‖(y : ℂ) * z / (w * x)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hyzwx
  have h8C : ‖(z : ℂ) / (w * x * y)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hzwxy
  have h1p : 0 < 1 - w * x * y * z := by linarith [abs_lt.mp hwxyz]
  have h2p : 0 < 1 - w * x * z / y := by linarith [abs_lt.mp hwxzy]
  have h3p : 0 < 1 - w * y * z / x := by linarith [abs_lt.mp hwyzx]
  have h4p : 0 < 1 - w * z / (x * y) := by linarith [abs_lt.mp hwzxy]
  have h5p : 0 < 1 - x * y * z / w := by linarith [abs_lt.mp hxyzw]
  have h6p : 0 < 1 - x * z / (w * y) := by linarith [abs_lt.mp hxzwy]
  have h7p : 0 < 1 - y * z / (w * x) := by linarith [abs_lt.mp hyzwx]
  have h8p : 0 < 1 - z / (w * x * y) := by linarith [abs_lt.mp hzwxy]
  have him : (rightAll4DLogNumer (w : ℂ) x y z).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    dsimp only [rightAll4DLogNumer]
    rw [show (1 - (w : ℂ) * x * y * z) = ((1 - w * x * y * z : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (w : ℂ) * z / (x * y)) = ((1 - w * z / (x * y) : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (x : ℂ) * z / (w * y)) = ((1 - x * z / (w * y) : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (y : ℂ) * z / (w * x)) = ((1 - y * z / (w * x) : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (w : ℂ) * x * z / y) = ((1 - w * x * z / y : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (w : ℂ) * y * z / x) = ((1 - w * y * z / x : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (x : ℂ) * y * z / w) = ((1 - x * y * z / w : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (z : ℂ) / (w * x * y)) = ((1 - z / (w * x * y) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h1p.le, ← Complex.ofReal_log h4p.le, ← Complex.ofReal_log h6p.le,
      ← Complex.ofReal_log h7p.le, ← Complex.ofReal_log h2p.le, ← Complex.ofReal_log h3p.le,
      ← Complex.ofReal_log h5p.le, ← Complex.ofReal_log h8p.le]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_im]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  have hC := rightPyramidAll4D_unit_tprod_eq_cpow (Complex.ofReal_ne_zero.mpr hw0)
    (Complex.ofReal_ne_zero.mpr hx0) (Complex.ofReal_ne_zero.mpr hy0)
    (by exact_mod_cast hw1) (by exact_mod_cast hx1) (by exact_mod_cast hy1)
    h1C h2C h3C h4C h5C h6C h7C h8C him
  have hmC := hasProd_rightPyramidAll_unit_vpv (x := ![(w : ℂ), x, y]) (z := (z : ℂ))
    (fun i ↦ by fin_cases i <;> exact Complex.ofReal_ne_zero.mpr ‹_›)
    (corner4D_of h1C h2C h3C h4C h5C h6C h7C h8C)
  have hl3 : (Fin.last 3 : Fin 4) = 3 := rfl
  have hv2 : ![(w : ℂ), x, y] 2 = (y : ℂ) := rfl
  have hmC' : HasProd
      (fun v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v} ↦
        (1 / (1 - (w : ℂ) ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^
          ((1 : ℂ) / (v.1 3 : ℂ)))
      (Complex.exp (∑' k : ℕ, (∏ i : Fin 3, rightAllUnitLayerSum (![(w : ℂ), x, y] i)
        (k + 1)) * ((z : ℂ) ^ (k + 1) / (k + 1 : ℂ)))) := by
    refine hmC.congr_fun fun v ↦ ?_
    simp_rw [fin4_monomial]; simp only [hl3]
  have hpC : HasProd
      (fun v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v} ↦
        (1 / (1 - (w : ℂ) ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^
          ((1 : ℂ) / (v.1 3 : ℂ)))
      ((((1 - (w : ℂ) * x * y * z) ^ ((w : ℂ) * x * y) * (1 - (w : ℂ) * z / (x * y)) ^ (w : ℂ) *
        (1 - (x : ℂ) * z / (w * y)) ^ (x : ℂ) * (1 - (y : ℂ) * z / (w * x)) ^ (y : ℂ)) /
        ((1 - (w : ℂ) * x * z / y) ^ ((w : ℂ) * x) * (1 - (w : ℂ) * y * z / x) ^ ((w : ℂ) * y) *
          (1 - (x : ℂ) * y * z / w) ^ ((x : ℂ) * y) * (1 - (z : ℂ) / (w * x * y)))) ^
          ((1 : ℂ) / ((1 - w) * (1 - x) * (1 - y)))) := by
    rw [← hC, hmC'.tprod_eq]; exact hmC'
  have hbase : 0 < ((1 - w * x * y * z) ^ (w * x * y) * (1 - w * z / (x * y)) ^ w *
      (1 - x * z / (w * y)) ^ x * (1 - y * z / (w * x)) ^ y) /
      ((1 - w * x * z / y) ^ (w * x) * (1 - w * y * z / x) ^ (w * y) *
        (1 - x * y * z / w) ^ (x * y) * (1 - z / (w * x * y))) :=
    div_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos h1p _) (Real.rpow_pos_of_pos h4p _))
      (Real.rpow_pos_of_pos h6p _)) (Real.rpow_pos_of_pos h7p _))
      (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos h2p _) (Real.rpow_pos_of_pos h3p _))
        (Real.rpow_pos_of_pos h5p _)) h8p)
  have hreal_rhs : (((((((1 - w * x * y * z) ^ (w * x * y) * (1 - w * z / (x * y)) ^ w *
        (1 - x * z / (w * y)) ^ x * (1 - y * z / (w * x)) ^ y) /
        ((1 - w * x * z / y) ^ (w * x) * (1 - w * y * z / x) ^ (w * y) *
          (1 - x * y * z / w) ^ (x * y) * (1 - z / (w * x * y)))) ^
          ((1 : ℝ) / ((1 - w) * (1 - x) * (1 - y)))) : ℝ) : ℂ)) =
      (((1 - (w : ℂ) * x * y * z) ^ ((w : ℂ) * x * y) * (1 - (w : ℂ) * z / (x * y)) ^ (w : ℂ) *
        (1 - (x : ℂ) * z / (w * y)) ^ (x : ℂ) * (1 - (y : ℂ) * z / (w * x)) ^ (y : ℂ)) /
        ((1 - (w : ℂ) * x * z / y) ^ ((w : ℂ) * x) * (1 - (w : ℂ) * y * z / x) ^ ((w : ℂ) * y) *
          (1 - (x : ℂ) * y * z / w) ^ ((x : ℂ) * y) * (1 - (z : ℂ) / (w * x * y)))) ^
          ((1 : ℂ) / ((1 - w) * (1 - x) * (1 - y))) := by
    rw [Complex.ofReal_cpow hbase.le, Complex.ofReal_div]
    simp only [Complex.ofReal_mul]
    rw [Complex.ofReal_cpow h1p.le, Complex.ofReal_cpow h4p.le, Complex.ofReal_cpow h6p.le,
      Complex.ofReal_cpow h7p.le, Complex.ofReal_cpow h2p.le, Complex.ofReal_cpow h3p.le,
      Complex.ofReal_cpow h5p.le]
    simp
  rw [← hreal_rhs] at hpC
  refine rightRealHasProdOfComplex (hpC.congr_fun fun v ↦ ?_)
  have hlt := abs_monomial_lt_one_4D hw0 hx0 hy0 h1C h2C h3C h4C h5C h6C h7C h8C v.2.1
  have hpos : 0 < 1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3 := by linarith [abs_lt.mp hlt]
  rw [Complex.ofReal_cpow (div_nonneg zero_le_one hpos.le)]; simp

/-- Real `Real.rpow` closed form for `\eqref{21.12r1}` (`RightPyramidAll 3`). -/
theorem rightPyramidAll4D_unit_rec_real_rpow {w x y z : ℝ} (hw0 : w ≠ 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (hw1 : w ≠ 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hwxyz : |w * x * y * z| < 1)
    (hwxzy : |w * x * z / y| < 1) (hwyzx : |w * y * z / x| < 1)
    (hwzxy : |w * z / (x * y)| < 1) (hxyzw : |x * y * z / w| < 1)
    (hxzwy : |x * z / (w * y)| < 1) (hyzwx : |y * z / (w * x)| < 1)
    (hzwxy : |z / (w * x * y)| < 1) :
    HasProd
      (fun v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v} ↦
        (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3) ^ ((1 : ℝ) / (v.1 3 : ℝ)))
      ((((1 - w * x * z / y) ^ (w * x) * (1 - w * y * z / x) ^ (w * y) *
        (1 - x * y * z / w) ^ (x * y) * (1 - z / (w * x * y))) /
        ((1 - w * x * y * z) ^ (w * x * y) * (1 - w * z / (x * y)) ^ w *
          (1 - x * z / (w * y)) ^ x * (1 - y * z / (w * x)) ^ y)) ^
          ((1 : ℝ) / ((1 - w) * (1 - x) * (1 - y)))) := by
  have h1C : ‖(w : ℂ) * x * y * z‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real]
    exact hwxyz
  have h2C : ‖(w : ℂ) * x * z / y‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hwxzy
  have h3C : ‖(w : ℂ) * y * z / x‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hwyzx
  have h4C : ‖(w : ℂ) * z / (x * y)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hwzxy
  have h5C : ‖(x : ℂ) * y * z / w‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hxyzw
  have h6C : ‖(x : ℂ) * z / (w * y)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hxzwy
  have h7C : ‖(y : ℂ) * z / (w * x)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hyzwx
  have h8C : ‖(z : ℂ) / (w * x * y)‖ < 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real]
    exact hzwxy
  have h1p : 0 < 1 - w * x * y * z := by linarith [abs_lt.mp hwxyz]
  have h2p : 0 < 1 - w * x * z / y := by linarith [abs_lt.mp hwxzy]
  have h3p : 0 < 1 - w * y * z / x := by linarith [abs_lt.mp hwyzx]
  have h4p : 0 < 1 - w * z / (x * y) := by linarith [abs_lt.mp hwzxy]
  have h5p : 0 < 1 - x * y * z / w := by linarith [abs_lt.mp hxyzw]
  have h6p : 0 < 1 - x * z / (w * y) := by linarith [abs_lt.mp hxzwy]
  have h7p : 0 < 1 - y * z / (w * x) := by linarith [abs_lt.mp hyzwx]
  have h8p : 0 < 1 - z / (w * x * y) := by linarith [abs_lt.mp hzwxy]
  have hbase : 0 < ((1 - w * x * y * z) ^ (w * x * y) * (1 - w * z / (x * y)) ^ w *
      (1 - x * z / (w * y)) ^ x * (1 - y * z / (w * x)) ^ y) /
      ((1 - w * x * z / y) ^ (w * x) * (1 - w * y * z / x) ^ (w * y) *
        (1 - x * y * z / w) ^ (x * y) * (1 - z / (w * x * y))) :=
    div_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos h1p _) (Real.rpow_pos_of_pos h4p _))
      (Real.rpow_pos_of_pos h6p _)) (Real.rpow_pos_of_pos h7p _))
      (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos h2p _) (Real.rpow_pos_of_pos h3p _))
        (Real.rpow_pos_of_pos h5p _)) h8p)
  have hinv := (rightPyramidAll4D_unit_real_rpow hw0 hx0 hy0 hw1 hx1 hy1 hwxyz hwxzy hwyzx hwzxy
    hxyzw hxzwy hyzwx hzwxy).inv₀ (Real.rpow_pos_of_pos hbase _).ne'
  refine (hinv.congr_fun fun v ↦ ?_).trans_eq ?_
  · have hlt := abs_monomial_lt_one_4D hw0 hx0 hy0 h1C h2C h3C h4C h5C h6C h7C h8C v.2.1
    have hpos : 0 < 1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3 := by linarith [abs_lt.mp hlt]
    rw [← Real.inv_rpow (div_nonneg zero_le_one hpos.le)]
    simp only [one_div, inv_inv]
  · rw [← Real.inv_rpow hbase.le, inv_div]

/-- Layer kernel `g_k` for the `4D` unit-weight right-hyperpyramid Campbell determinant series. -/
noncomputable def rightAll4DKernel (w x y : ℂ) (k : ℕ) : ℂ :=
  rightAllKernel ![w, x, y] k

lemma rightAll4DKernel_def (w x y : ℂ) (k : ℕ) :
    rightAll4DKernel w x y k =
      if k = 0 then 0 else
        rightAllUnitLayerSum w k * rightAllUnitLayerSum x k * rightAllUnitLayerSum y k := by
  have hv0 : ![w, x, y] 0 = w := rfl
  have hv1 : ![w, x, y] 1 = x := rfl
  have hv2 : ![w, x, y] 2 = y := rfl
  rw [rightAll4DKernel, rightAllKernel_def, Fin.prod_univ_three, hv0, hv1, hv2, mul_assoc]

/-- **4D Campbell determinant power-series expansion (`HasSum`).** -/
theorem rightAll4D_hasSum_campbellExp {w x y z : ℂ} (hw0 : w ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hwxyz : ‖w * x * y * z‖ < 1) (hwxzy : ‖w * x * z / y‖ < 1)
    (hwyzx : ‖w * y * z / x‖ < 1) (hwzxy : ‖w * z / (x * y)‖ < 1)
    (hxyzw : ‖x * y * z / w‖ < 1) (hxzwy : ‖x * z / (w * y)‖ < 1)
    (hyzwx : ‖y * z / (w * x)‖ < 1) (hzwxy : ‖z / (w * x * y)‖ < 1) :
    HasSum
      (fun m : ℕ ↦ (campbellExpMatrix (rightAll4DKernel w x y) m).det / (m ! : ℂ) * z ^ m)
      (∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v},
        (1 / (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^ ((1 : ℂ) / (v.1 3 : ℂ))) := by
  have h := rightAll_hasSum_campbellExp (x := ![w, x, y]) (z := z)
    (fun i ↦ by fin_cases i <;> assumption)
    (corner4D_of hwxyz hwxzy hwyzx hwzxy hxyzw hxzwy hyzwx hzwxy)
  have hl3 : (Fin.last 3 : Fin 4) = 3 := rfl
  rw [show rightAll4DKernel w x y = rightAllKernel ![w, x, y] from rfl]
  simp_rw [fin4_monomial] at h
  simpa only [hl3] using h

/-- **4D Campbell determinant power-series expansion (`tsum` form).** -/
theorem rightAll4D_tsum_campbellExp {w x y z : ℂ} (hw0 : w ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hwxyz : ‖w * x * y * z‖ < 1) (hwxzy : ‖w * x * z / y‖ < 1)
    (hwyzx : ‖w * y * z / x‖ < 1) (hwzxy : ‖w * z / (x * y)‖ < 1)
    (hxyzw : ‖x * y * z / w‖ < 1) (hxzwy : ‖x * z / (w * y)‖ < 1)
    (hyzwx : ‖y * z / (w * x)‖ < 1) (hzwxy : ‖z / (w * x * y)‖ < 1) :
    (∑' m : ℕ, (campbellExpMatrix (rightAll4DKernel w x y) m).det / (m ! : ℂ) * z ^ m) =
      ∏' v : {v : Fin 4 → ℤ // v ∈ RightPyramidAll 3 ∧ IsVPV v},
        (1 / (1 - w ^ v.1 0 * x ^ v.1 1 * y ^ v.1 2 * z ^ v.1 3)) ^
          ((1 : ℂ) / (v.1 3 : ℂ)) :=
  (rightAll4D_hasSum_campbellExp hw0 hx0 hy0 hwxyz hwxzy hwyzx hwzxy hxyzw hxzwy hyzwx
    hzwxy).tsum_eq

private lemma rightAll4DKernel_eq_div {w x y : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    rightAll4DKernel w x y k =
      ((1 - w ^ (2 * k + 1)) * (1 - x ^ (2 * k + 1)) * (1 - y ^ (2 * k + 1))) /
        (w ^ k * x ^ k * y ^ k * (1 - w) * (1 - x) * (1 - y)) := by
  have hv0 : ![w, x, y] 0 = w := rfl
  have hv1 : ![w, x, y] 1 = x := rfl
  have hv2 : ![w, x, y] 2 = y := rfl
  rw [rightAll4DKernel, rightAllKernel_eq_prod_div (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) hk, Fin.prod_univ_three, hv0, hv1, hv2]
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hwk : w ^ k ≠ 0 := pow_ne_zero _ hw0
  have hxk : x ^ k ≠ 0 := pow_ne_zero _ hx0
  have hyk : y ^ k ≠ 0 := pow_ne_zero _ hy0
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hy1' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  field_simp [h1w, h1x, h1y, hwk, hxk, hyk, hw1', hx1', hy1']; ring

/-- Repaired `z^1 / 1!` coefficient of the 4D Campbell determinant series. -/
theorem det_campbellExpMatrix_rightAll4D_one {w x y : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (campbellExpMatrix (rightAll4DKernel w x y) 1).det / ((1 : ℕ)! : ℂ) =
      ((1 - w ^ 3) * (1 - x ^ 3) * (1 - y ^ 3)) /
        (w * x * y * (1 - w) * (1 - x) * (1 - y)) := by
  rw [det_campbellExpMatrix_one, rightAll4DKernel_eq_div hw0 hw1 hx0 hx1 hy0 hy1 le_rfl]
  simp

/-- `z^2 / 2!` Campbell determinant coefficient of the 4D determinant series. -/
theorem det_campbellExpMatrix_rightAll4D_two {w x y : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (campbellExpMatrix (rightAll4DKernel w x y) 2).det / ((2 : ℕ)! : ℂ) =
      ((((1 - w ^ 3) * (1 - x ^ 3) * (1 - y ^ 3)) /
          (w * x * y * (1 - w) * (1 - x) * (1 - y))) ^ 2 +
        ((1 - w ^ 5) * (1 - x ^ 5) * (1 - y ^ 5)) /
          (w ^ 2 * x ^ 2 * y ^ 2 * (1 - w) * (1 - x) * (1 - y))) / 2 := by
  rw [det_campbellExpMatrix_two, rightAll4DKernel_eq_div hw0 hw1 hx0 hx1 hy0 hy1 le_rfl,
    rightAll4DKernel_eq_div hw0 hw1 hx0 hx1 hy0 hy1 (by decide)]
  norm_num

/-- `z^3 / 3!` Campbell determinant coefficient of the 4D determinant series. -/
theorem det_campbellExpMatrix_rightAll4D_three {w x y : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (campbellExpMatrix (rightAll4DKernel w x y) 3).det / ((3 : ℕ)! : ℂ) =
      let g1 := ((1 - w ^ 3) * (1 - x ^ 3) * (1 - y ^ 3)) /
        (w * x * y * (1 - w) * (1 - x) * (1 - y))
      let g2 := ((1 - w ^ 5) * (1 - x ^ 5) * (1 - y ^ 5)) /
        (w ^ 2 * x ^ 2 * y ^ 2 * (1 - w) * (1 - x) * (1 - y))
      let g3 := ((1 - w ^ 7) * (1 - x ^ 7) * (1 - y ^ 7)) /
        (w ^ 3 * x ^ 3 * y ^ 3 * (1 - w) * (1 - x) * (1 - y))
      (g1 ^ 3 + 3 * g1 * g2 + 2 * g3) / 6 := by
  rw [det_campbellExpMatrix_three, rightAll4DKernel_eq_div hw0 hw1 hx0 hx1 hy0 hy1 le_rfl,
    rightAll4DKernel_eq_div hw0 hw1 hx0 hx1 hy0 hy1 (by decide),
    rightAll4DKernel_eq_div hw0 hw1 hx0 hx1 hy0 hy1 (by decide)]
  norm_num

end Dim4

end Papers.arxiv_2309_16094
