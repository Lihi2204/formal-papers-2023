module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Laplagne, "Sum of squares
   decomposition of positive polynomials with rational coefficients", arXiv:2312.16801,
   https://arxiv.org/abs/2312.16801v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Santiago Laplagne, "Sum of squares decomposition of positive polynomials with rational
coefficients", arXiv:2312.16801 (arXiv:2312.16801v1; Journal of Pure and Applied Algebra,
2024, https://doi.org/10.1016/j.jpaa.2024.107631), https://arxiv.org/abs/2312.16801v1.
Copyright © 2023–2024 Santiago Laplagne. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see
Section 5 of CC BY 4.0). This Lean 4 formalization is an AI-generated adaptation of the
source preprint; no endorsement by the author is implied.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Strictly positive polynomial on the boundary of the SOS cone

Formalization of Section 3.2 of Santiago Laplagne, "Sum of squares decomposition of positive
polynomials with rational coefficients" (`arXiv:2312.16801v1`). We construct the quaternary
quartic `g = q₁² + q₂² + q₃² + q₄² ∈ ℚ[y₀, y₁, y₂, y₃]`, prove its strict positivity on
`ℝ⁴ \ {0}`, define the exact dual functional `ellY` with its 10×10 Gram matrix `matQY` and
4×4 slice `matAY`, characterize `ker(p ↦ ellY (p²)) = span ℝ {q₁, q₂, q₃, q₄}` on `H₄,₂`, and
prove that every real PSD Gram matrix of `g` is singular.

## Main declarations

- `LaplagneSOS.q1Poly`, `LaplagneSOS.q2Poly`, `LaplagneSOS.q3Poly`, `LaplagneSOS.q4Poly`,
  `LaplagneSOS.gPoly`, `LaplagneSOS.gPoly_isHomogeneous`, `LaplagneSOS.gPoly_isSumSq_rat`,
  `LaplagneSOS.gPoly_isSumSq_real`, `LaplagneSOS.gPoly_nonneg`, `LaplagneSOS.gPoly_eq_zero_iff`,
  `LaplagneSOS.gPoly_strictly_positive`.
- `LaplagneSOS.ellY`, `LaplagneSOS.monomialBasisY`, `LaplagneSOS.coordVecY`,
  `LaplagneSOS.polyOfCoordY`, `LaplagneSOS.matQY`, `LaplagneSOS.paperMatQY`, `LaplagneSOS.matAY`.
- `LaplagneSOS.matQY_eq_paperMatrix`, `LaplagneSOS.ellY_sq_eq_sum_sq`,
  `LaplagneSOS.ellY_sq_nonneg`, `LaplagneSOS.matQY_posSemidef`,
  `LaplagneSOS.ellY_sq_eq_zero_iff`, `LaplagneSOS.ellY_mul_eq_zero_of_sq_eq_zero`,
  `LaplagneSOS.ellY_gPoly_eq_zero`, `LaplagneSOS.ellY_y2_pow4`, `LaplagneSOS.matAY_posDef`,
  `LaplagneSOS.gPoly_gram_not_isUnit`.

## Source correspondence

- `section:g` (`nonRatStrictrlyPositive-arxiv.tex`, lines 268–296, `arXiv:2312.16801v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace LaplagneSOS

open MvPolynomial Matrix

/-! ### Quadratic forms `q₁, q₂, q₃, q₄` and quartic `g` -/

/-- First quadratic generator `q₁ = y₀² - y₃²` in `ℚ[y₀, y₁, y₂, y₃]`. -/
noncomputable def q1Poly : MvPolynomial (Fin 4) ℚ := X 0 ^ 2 - X 3 ^ 2

/-- Second quadratic generator `q₂ = y₁² - y₃²` in `ℚ[y₀, y₁, y₂, y₃]`. -/
noncomputable def q2Poly : MvPolynomial (Fin 4) ℚ := X 1 ^ 2 - X 3 ^ 2

/-- Third quadratic generator `q₃ = y₂² - y₃²` in `ℚ[y₀, y₁, y₂, y₃]`. -/
noncomputable def q3Poly : MvPolynomial (Fin 4) ℚ := X 2 ^ 2 - X 3 ^ 2

/-- Fourth quadratic generator `q₄ = -y₀² - y₀y₁ - y₀y₂ + y₀y₃ - y₁y₂ + y₁y₃ + y₂y₃`. -/
noncomputable def q4Poly : MvPolynomial (Fin 4) ℚ :=
  -(X 0 ^ 2) - X 0 * X 1 - X 0 * X 2 + X 0 * X 3 - X 1 * X 2 + X 1 * X 3 + X 2 * X 3

/-- The strictly positive quaternary quartic `g = q₁² + q₂² + q₃² + q₄²` on `∂Σ₄,₄`. -/
noncomputable def gPoly : MvPolynomial (Fin 4) ℚ :=
  q1Poly ^ 2 + q2Poly ^ 2 + q3Poly ^ 2 + q4Poly ^ 2

private lemma isHomogeneous_X_mul_X {R : Type*} [CommSemiring R] (i j : Fin 4) :
    (X i * X j : MvPolynomial (Fin 4) R).IsHomogeneous 2 :=
  (isHomogeneous_X R i).mul (isHomogeneous_X R j)

private lemma isHomogeneous_X_sq {R : Type*} [CommSemiring R] (i : Fin 4) :
    (X i ^ 2 : MvPolynomial (Fin 4) R).IsHomogeneous 2 :=
  (isHomogeneous_X R i).pow 2

/-- `q₁` is homogeneous of degree `2`. -/
theorem q1Poly_isHomogeneous : q1Poly.IsHomogeneous 2 :=
  (isHomogeneous_X_sq 0).sub (isHomogeneous_X_sq 3)

/-- `q₂` is homogeneous of degree `2`. -/
theorem q2Poly_isHomogeneous : q2Poly.IsHomogeneous 2 :=
  (isHomogeneous_X_sq 1).sub (isHomogeneous_X_sq 3)

/-- `q₃` is homogeneous of degree `2`. -/
theorem q3Poly_isHomogeneous : q3Poly.IsHomogeneous 2 :=
  (isHomogeneous_X_sq 2).sub (isHomogeneous_X_sq 3)

/-- `q₄` is homogeneous of degree `2`. -/
theorem q4Poly_isHomogeneous : q4Poly.IsHomogeneous 2 :=
  ((((((isHomogeneous_X_sq 0).neg.sub (isHomogeneous_X_mul_X 0 1)).sub
    (isHomogeneous_X_mul_X 0 2)).add (isHomogeneous_X_mul_X 0 3)).sub
    (isHomogeneous_X_mul_X 1 2)).add (isHomogeneous_X_mul_X 1 3)).add (isHomogeneous_X_mul_X 2 3)

/-- `g` is homogeneous of degree `4`. -/
theorem gPoly_isHomogeneous : gPoly.IsHomogeneous 4 :=
  (((q1Poly_isHomogeneous.pow 2).add (q2Poly_isHomogeneous.pow 2)).add
    (q3Poly_isHomogeneous.pow 2)).add (q4Poly_isHomogeneous.pow 2)

/-- `g` is a sum of squares in `ℚ[y₀, y₁, y₂, y₃]`. -/
theorem gPoly_isSumSq_rat : IsSumSq gPoly := by
  simp only [gPoly, sq]
  exact (((IsSumSq.mul_self _).add (.mul_self _)).add (.mul_self _)).add (.mul_self _)

/-- The real image of `g` is a sum of squares in `ℝ[y₀, y₁, y₂, y₃]`. -/
theorem gPoly_isSumSq_real : IsSumSq (gPoly.map (algebraMap ℚ ℝ)) := by
  simp only [gPoly, map_add, map_mul, sq]
  exact (((IsSumSq.mul_self _).add (.mul_self _)).add (.mul_self _)).add (.mul_self _)

private lemma eval_gPoly_eq (y : Fin 4 → ℝ) :
    eval y (gPoly.map (algebraMap ℚ ℝ)) =
      (y 0 ^ 2 - y 3 ^ 2) ^ 2 + (y 1 ^ 2 - y 3 ^ 2) ^ 2 + (y 2 ^ 2 - y 3 ^ 2) ^ 2 +
        (-(y 0 ^ 2) - y 0 * y 1 - y 0 * y 2 + y 0 * y 3 - y 1 * y 2 + y 1 * y 3 +
          y 2 * y 3) ^ 2 := by
  simp only [gPoly, q1Poly, q2Poly, q3Poly, q4Poly, map_add, map_sub, map_neg, map_mul,
    map_pow, eval_X, map_X]

private lemma eq_zero_of_sum_four_sq_le_zero {a b c d : ℝ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have := sq_nonneg a; have := sq_nonneg b; have := sq_nonneg c; have := sq_nonneg d
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- `g` is everywhere nonnegative on `ℝ⁴`. -/
theorem gPoly_nonneg (y : Fin 4 → ℝ) : 0 ≤ eval y (gPoly.map (algebraMap ℚ ℝ)) := by
  rw [eval_gPoly_eq]; positivity

/-- `g(y) = 0` for `y ∈ ℝ⁴` if and only if `y = 0`. -/
theorem gPoly_eq_zero_iff (y : Fin 4 → ℝ) :
    eval y (gPoly.map (algebraMap ℚ ℝ)) = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, eval_gPoly_eq]; norm_num⟩
  rw [eval_gPoly_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := eq_zero_of_sum_four_sq_le_zero h.le
  have hy0 : y 0 = y 3 ∨ y 0 = -y 3 := sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h1)
  have hy1 : y 1 = y 3 ∨ y 1 = -y 3 := sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h2)
  have hy2 : y 2 = y 3 ∨ y 2 = -y 3 := sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h3)
  have hy3 : y 3 = 0 := by
    rcases hy0 with _ | _ <;> rcases hy1 with _ | _ <;> rcases hy2 with _ | _ <;> nlinarith [h4]
  ext i; fin_cases i <;> rcases hy0 with _ | _ <;> rcases hy1 with _ | _ <;>
    rcases hy2 with _ | _ <;> simp_all

/-- `g` is strictly positive on `ℝ⁴ \ {0}`. -/
theorem gPoly_strictly_positive (y : Fin 4 → ℝ) (hy : y ≠ 0) :
    0 < eval y (gPoly.map (algebraMap ℚ ℝ)) :=
  lt_of_le_of_ne (gPoly_nonneg y) (Ne.symm (mt (gPoly_eq_zero_iff y).mp hy))

/-! ### Exact dual functional `ellY`, monomial basis, and matrices `matQY`, `matAY` -/

private lemma finsupp_degree_fin4 (e : Fin 4 →₀ ℕ) : e.degree = e 0 + e 1 + e 2 + e 3 := by
  have h : e.degree = ∑ i : Fin 4, e i := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi
  rw [h, Fin.sum_univ_four]

/-- Monomial value of `ellY` on `y^e`: `6` if `deg(e) = 4` and all exponents are even; `1` if
`deg(e) = 4`, not all even, and `e 3` is odd; `-1` if `deg(e) = 4`, not all even, and `e 3` is
even; `0` if `deg(e) ≠ 4`. -/
def ellYCoeff (e : Fin 4 →₀ ℕ) : ℝ :=
  if e.degree = 4 then
    if Even (e 0) ∧ Even (e 1) ∧ Even (e 2) ∧ Even (e 3) then 6
    else if Odd (e 3) then 1 else -1
  else 0

/-- The dual linear functional `ℓ ∈ Σ₄,₄*` acting on `ℝ[y₀, y₁, y₂, y₃]` via `ellYCoeff`. -/
noncomputable def ellY : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ where
  toFun p := p.coeff.sum fun e r ↦ r * ellYCoeff e
  map_add' _ _ := Finsupp.sum_add_index (fun _ _ ↦ zero_mul _) (fun _ _ _ _ ↦ add_mul _ _ _)
  map_smul' a p := by
    change (a • p.coeff).sum (fun e r ↦ r * ellYCoeff e) =
      a * p.coeff.sum (fun e r ↦ r * ellYCoeff e)
    rw [Finsupp.sum_smul_index (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    exact Finsupp.sum_congr fun _ _ ↦ by simp [mul_assoc]

@[simp]
lemma ellY_monomial (e : Fin 4 →₀ ℕ) (r : ℝ) : ellY (monomial e r) = r * ellYCoeff e := by
  change (Finsupp.single e r).sum (fun d c ↦ c * ellYCoeff d) = r * ellYCoeff e
  exact Finsupp.sum_single_index (zero_mul _)

/-- The 10 exponent vectors of the monomial basis `M_y` of `H₄,₂`. -/
noncomputable def basisExpY : Fin 10 → (Fin 4 →₀ ℕ) :=
  ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1,
    Finsupp.single 0 1 + Finsupp.single 2 1, Finsupp.single 0 1 + Finsupp.single 3 1,
    Finsupp.single 1 2, Finsupp.single 1 1 + Finsupp.single 2 1,
    Finsupp.single 1 1 + Finsupp.single 3 1, Finsupp.single 2 2,
    Finsupp.single 2 1 + Finsupp.single 3 1, Finsupp.single 3 2]

/-- The monomial basis
`M_y = (y₀², y₀y₁, y₀y₂, y₀y₃, y₁², y₁y₂, y₁y₃, y₂², y₂y₃, y₃²)` of `H₄,₂`. -/
noncomputable def monomialBasisY : Fin 10 → MvPolynomial (Fin 4) ℝ :=
  ![X 0 ^ 2, X 0 * X 1, X 0 * X 2, X 0 * X 3, X 1 ^ 2,
    X 1 * X 2, X 1 * X 3, X 2 ^ 2, X 2 * X 3, X 3 ^ 2]

private lemma monomialBasisY_eq_monomial (i : Fin 10) :
    monomialBasisY i = monomial (basisExpY i) 1 := by
  fin_cases i <;>
    simp [monomialBasisY, basisExpY, X, sq, monomial_mul_monomial, ← Finsupp.single_add]

/-- Every basis monomial in `monomialBasisY` is homogeneous of degree `2`. -/
theorem monomialBasisY_isHomogeneous (i : Fin 10) : (monomialBasisY i).IsHomogeneous 2 := by
  rw [monomialBasisY_eq_monomial]
  exact isHomogeneous_monomial 1 (by fin_cases i <;> simp [basisExpY, finsupp_degree_fin4])

/-- Coordinate extraction map `p ↦ (coeff_{e} p)_{e ∈ M_y}` from `ℝ[y₀, y₁, y₂, y₃]` to `ℝ¹⁰`. -/
noncomputable def coordVecY : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] (Fin 10 → ℝ) :=
  LinearMap.pi fun i ↦ lcoeff ℝ (basisExpY i)

/-- Reconstruction map `c ↦ ∑ i, c i • monomialBasisY i` from `ℝ¹⁰` to `ℝ[y₀, y₁, y₂, y₃]`. -/
noncomputable def polyOfCoordY : (Fin 10 → ℝ) →ₗ[ℝ] MvPolynomial (Fin 4) ℝ where
  toFun c := ∑ i : Fin 10, C (c i) * monomialBasisY i
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, C_mul, mul_assoc, ← Finset.mul_sum,
      Algebra.smul_def, algebraMap_eq]

/-- Every polynomial reconstructed via `polyOfCoordY` is homogeneous of degree `2`. -/
theorem polyOfCoordY_isHomogeneous (c : Fin 10 → ℝ) : (polyOfCoordY c).IsHomogeneous 2 :=
  IsHomogeneous.sum Finset.univ _ 2 fun i _ ↦ (monomialBasisY_isHomogeneous i).C_mul (c i)

private lemma basisExpY_injective : Function.Injective basisExpY := by
  intro i j h
  have h' (k : Fin 4) : basisExpY i k = basisExpY j k := congrArg (fun f ↦ f k) h
  fin_cases i <;> fin_cases j <;> first | rfl | (
    exfalso; have := h' 0; have := h' 1; have := h' 2; have := h' 3; simp [basisExpY] at *)

private lemma exists_basisExpY_of_degree_eq_two {e : Fin 4 →₀ ℕ} (he : e.degree = 2) :
    ∃ i : Fin 10, basisExpY i = e := by
  have hsum : e 0 + e 1 + e 2 + e 3 = 2 := by rw [← finsupp_degree_fin4, he]
  have ⟨h0, h1, h2, h3⟩ : e 0 ≤ 2 ∧ e 1 ≤ 2 ∧ e 2 ≤ 2 ∧ e 3 ≤ 2 := by omega
  interval_cases a0 : e 0 <;> interval_cases a1 : e 1 <;>
    interval_cases a2 : e 2 <;> interval_cases a3 : e 3 <;> try omega
  · exact ⟨9, by ext k; fin_cases k <;> (simp [basisExpY]; omega)⟩
  · exact ⟨8, by ext k; fin_cases k <;> (simp [basisExpY]; omega)⟩
  · exact ⟨7, by ext k; fin_cases k <;> (simp [basisExpY]; omega)⟩
  · exact ⟨6, by ext k; fin_cases k <;> (simp [basisExpY]; omega)⟩
  · exact ⟨5, by ext k; fin_cases k <;> (simp [basisExpY]; omega)⟩
  · exact ⟨4, by ext k; fin_cases k <;> (simp [basisExpY]; omega)⟩
  · exact ⟨3, by ext k; fin_cases k <;> (simp [basisExpY]; omega)⟩
  · exact ⟨2, by ext k; fin_cases k <;> (simp [basisExpY]; omega)⟩
  · exact ⟨1, by ext k; fin_cases k <;> (simp [basisExpY]; omega)⟩
  · exact ⟨0, by ext k; fin_cases k <;> (simp [basisExpY]; omega)⟩

/-- Every homogeneous degree-2 polynomial in `ℝ[y₀, y₁, y₂, y₃]` is reconstructed from its
coordinate vector `coordVecY p`. -/
theorem polyOfCoordY_coordVecY {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 2) :
    polyOfCoordY (coordVecY p) = p := by
  ext e
  simp only [polyOfCoordY, coordVecY, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    lcoeff_apply, coeff_sum, monomialBasisY_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
  by_cases he : e.degree = 2
  · obtain ⟨i, hi⟩ := exists_basisExpY_of_degree_eq_two he
    rw [Finset.sum_eq_single i (fun _ _ hji ↦ ite_eq_right fun hje ↦
      hji (basisExpY_injective (hje.trans hi.symm))) (by simp)]; simp [hi]
  · rw [hp.coeff_eq_zero he]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hie ↦ he <| by
      rw [← hie]; fin_cases i <;> simp [basisExpY, finsupp_degree_fin4]

/-- Left inverse property: `coordVecY (polyOfCoordY c) = c`. -/
@[simp]
theorem coordVecY_polyOfCoordY (c : Fin 10 → ℝ) : coordVecY (polyOfCoordY c) = c := by
  ext i
  simp only [coordVecY, polyOfCoordY, LinearMap.pi_apply, lcoeff_apply, LinearMap.coe_mk,
    AddHom.coe_mk, coeff_sum, monomialBasisY_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_eq_single i (fun _ _ hji ↦ ite_eq_right fun h ↦
    hji (basisExpY_injective h)) (by simp)]; simp

/-- The 10×10 Gram matrix `Q_y` of `p ↦ ellY (p²)` in the monomial basis `M_y`. -/
noncomputable def matQY : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦ ellY (monomialBasisY i * monomialBasisY j)

@[simp]
lemma matQY_apply (i j : Fin 10) : matQY i j = ellY (monomialBasisY i * monomialBasisY j) := rfl

/-- Explicit 10×10 integer-valued real symmetric matrix representing `p ↦ ellY (p²)`. -/
def paperMatQY : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i ↦ match i with
    | 0 => ![ 6, -1, -1,  1,  6, -1,  1,  6,  1,  6]
    | 1 => ![-1,  6, -1,  1, -1, -1,  1, -1,  1, -1]
    | 2 => ![-1, -1,  6,  1, -1, -1,  1, -1,  1, -1]
    | 3 => ![ 1,  1,  1,  6,  1,  1, -1,  1, -1,  1]
    | 4 => ![ 6, -1, -1,  1,  6, -1,  1,  6,  1,  6]
    | 5 => ![-1, -1, -1,  1, -1,  6,  1, -1,  1, -1]
    | 6 => ![ 1,  1,  1, -1,  1,  1,  6,  1, -1,  1]
    | 7 => ![ 6, -1, -1,  1,  6, -1,  1,  6,  1,  6]
    | 8 => ![ 1,  1,  1, -1,  1,  1, -1,  1,  6,  1]
    | 9 => ![ 6, -1, -1,  1,  6, -1,  1,  6,  1,  6]

/-- The matrix `matQY` matches the explicit 10×10 constant matrix `paperMatQY` entry-by-entry. -/
theorem matQY_eq_paperMatrix : matQY = paperMatQY := by
  ext i j
  have hm : matQY i j = ellYCoeff (basisExpY i + basisExpY j) := by
    simp [matQY, monomialBasisY_eq_monomial, monomial_mul_monomial]
  rw [hm]
  fin_cases i <;> fin_cases j <;>
    simp [paperMatQY, ellYCoeff, basisExpY, finsupp_degree_fin4, Nat.even_iff, Nat.odd_iff]

/-- The 4×4 matrix `A_y` with entries `(A_y)_{j, l} = ellY (y_j y_l y_2²)`. -/
noncomputable def matAY : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun j l ↦ ellY (X j * X l * X 2 ^ 2)

@[simp]
lemma matAY_apply (j l : Fin 4) : matAY j l = ellY (X j * X l * X 2 ^ 2) := rfl

/-! ### Rank-6 sum-of-squares factorization, PSD property, and kernel of `ellY` -/

private def clsY : Fin 10 → Fin 7 := ![0, 1, 2, 3, 0, 4, 5, 0, 6, 0]
private def sgnY : Fin 10 → ℝ := ![1, 1, 1, -1, 1, 1, -1, 1, -1, 1]
private def vRowY (a : Fin 7) (i : Fin 10) : ℝ := if clsY i = a then sgnY i else 0
private def vVecY (c : Fin 10 → ℝ) : Fin 7 → ℝ :=
  ![c 0 + c 4 + c 7 + c 9, c 1, c 2, -c 3, c 5, -c 6, -c 8]

private lemma paperMatQY_eq_cls_sgn (i j : Fin 10) :
    paperMatQY i j = (if clsY i = clsY j then (6 : ℝ) else -1) * sgnY i * sgnY j := by
  fin_cases i <;> fin_cases j <;> simp [paperMatQY, clsY, sgnY]

private lemma matQY_eq_sum_outer (i j : Fin 10) :
    matQY i j = (1 / 2 : ℝ) * ∑ a : Fin 7, ∑ b : Fin 7,
      (vRowY a i - vRowY b i) * (vRowY a j - vRowY b j) := by
  have h1 (k : Fin 10) : ∑ a : Fin 7, vRowY a k = sgnY k := by simp [vRowY]
  have h2 : ∑ a : Fin 7, vRowY a i * vRowY a j =
      if clsY i = clsY j then sgnY i * sgnY j else 0 := by
    simp only [vRowY, mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [matQY_eq_paperMatrix, paperMatQY_eq_cls_sgn]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, h1, h2]
  split_ifs <;> ring

private lemma sum_vRowY_mul (c : Fin 10 → ℝ) (a : Fin 7) :
    ∑ i : Fin 10, vRowY a i * c i = vVecY c a := by
  fin_cases a <;> simp [vRowY, clsY, sgnY, vVecY, Fin.sum_univ_succ, add_assoc]

private lemma sum_mul_matQY (f : Fin 10 → Fin 10 → ℝ) :
    ∑ i : Fin 10, ∑ j : Fin 10, f i j * matQY j i =
      (1 / 2 : ℝ) * ∑ a : Fin 7, ∑ b : Fin 7, ∑ i : Fin 10, ∑ j : Fin 10,
        (vRowY a i - vRowY b i) * (f i j * (vRowY a j - vRowY b j)) := by
  have hswap (g : Fin 7 → Fin 7 → Fin 10 → Fin 10 → ℝ) :
      ∑ a, ∑ b, ∑ i, ∑ j, g a b i j = ∑ i, ∑ j, ∑ a, ∑ b, g a b i j := by
    trans ∑ a, ∑ i, ∑ b, ∑ j, g a b i j
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ a, ∑ j, ∑ b, g a b i j
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    exact Finset.sum_comm
  rw [hswap]; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matQY_eq_sum_outer j i]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bilinear form evaluation: `ellY (polyOfCoordY c * polyOfCoordY d) = c ⬝ᵥ matQY *ᵥ d`. -/
theorem ellY_polyOfCoordY_mul (c d : Fin 10 → ℝ) :
    ellY (polyOfCoordY c * polyOfCoordY d) = c ⬝ᵥ matQY *ᵥ d := by
  have h1 : polyOfCoordY c * polyOfCoordY d =
      ∑ i : Fin 10, ∑ j : Fin 10, (c i * d j) • (monomialBasisY i * monomialBasisY j) := by
    simp only [polyOfCoordY, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_C_mul, C_mul]; ring
  rw [h1, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, mulVec, matQY_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bilinear form evaluation on homogeneous degree-2 polynomials:
`ellY (p * q) = coordVecY p ⬝ᵥ matQY *ᵥ coordVecY q`. -/
theorem ellY_mul_eq_dotProduct_matQY {p q : MvPolynomial (Fin 4) ℝ}
    (hp : p.IsHomogeneous 2) (hq : q.IsHomogeneous 2) :
    ellY (p * q) = coordVecY p ⬝ᵥ matQY *ᵥ coordVecY q := by
  conv_lhs => rw [← polyOfCoordY_coordVecY hp, ← polyOfCoordY_coordVecY hq]
  exact ellY_polyOfCoordY_mul (coordVecY p) (coordVecY q)

/-- Exact sum-of-squares decomposition of `ellY (p²)` for any homogeneous degree-2 polynomial `p`:
setting `v = (c₀ + c₄ + c₇ + c₉, c₁, c₂, -c₃, c₅, -c₆, -c₈)` where `c = coordVecY p`,
we have `ellY (p²) = (1 / 2) ∑_{i, j : Fin 7} (v i - v j)²`. -/
theorem ellY_sq_eq_sum_sq {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 2) :
    let c := coordVecY p
    let v : Fin 7 → ℝ := ![c 0 + c 4 + c 7 + c 9, c 1, c 2, -c 3, c 5, -c 6, -c 8]
    ellY (p ^ 2) = (1 / 2 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7, (v i - v j) ^ 2 := by
  intro c v
  rw [sq, ellY_mul_eq_dotProduct_matQY hp hp]
  have hquad : c ⬝ᵥ matQY *ᵥ c = ∑ i : Fin 10, ∑ j : Fin 10, (c i * c j) * matQY j i := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have h : matQY i j = matQY j i := by simp [matQY, mul_comm]
      rw [h]; ring
  rw [hquad, sum_mul_matQY]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hsub : v a - v b = ∑ i : Fin 10, (vRowY a i - vRowY b i) * c i := by
    simp only [sub_mul, Finset.sum_sub_distrib, sum_vRowY_mul]; rfl
  rw [hsub, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of the quadratic form: `0 ≤ ellY (p²)` for every homogeneous degree-2 `p`. -/
theorem ellY_sq_nonneg {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 2) :
    0 ≤ ellY (p ^ 2) := by
  rw [ellY_sq_eq_sum_sq hp]; positivity

/-- The 10×10 matrix `matQY` is positive semidefinite. -/
theorem matQY_posSemidef : matQY.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [matQY, mul_comm]
  · have h := ellY_sq_nonneg (polyOfCoordY_isHomogeneous c)
    rw [sq, ellY_polyOfCoordY_mul c c] at h; simpa [star_trivial] using h

private lemma q_map_eq_polyOfCoordY :
    q1Poly.map (algebraMap ℚ ℝ) = polyOfCoordY ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1] ∧
    q2Poly.map (algebraMap ℚ ℝ) = polyOfCoordY ![0, 0, 0, 0, 1, 0, 0, 0, 0, -1] ∧
    q3Poly.map (algebraMap ℚ ℝ) = polyOfCoordY ![0, 0, 0, 0, 0, 0, 0, 1, 0, -1] ∧
    q4Poly.map (algebraMap ℚ ℝ) = polyOfCoordY ![-1, -1, -1, 1, 0, -1, 1, 0, 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [q1Poly, q2Poly, q3Poly, q4Poly, polyOfCoordY, monomialBasisY, Fin.sum_univ_succ] <;> ring

/-- Kernel characterization: for homogeneous degree-2 `p ∈ ℝ[y₀, y₁, y₂, y₃]`,
`ellY (p²) = 0` if and only if `p` lies in `span ℝ {q₁, q₂, q₃, q₄}`. -/
theorem ellY_sq_eq_zero_iff {p : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous 2) :
    ellY (p ^ 2) = 0 ↔
      p ∈ Submodule.span ℝ
        ({q1Poly.map (algebraMap ℚ ℝ), q2Poly.map (algebraMap ℚ ℝ),
          q3Poly.map (algebraMap ℚ ℝ), q4Poly.map (algebraMap ℚ ℝ)} :
            Set (MvPolynomial (Fin 4) ℝ)) := by
  set S : Set (MvPolynomial (Fin 4) ℝ) :=
    {q1Poly.map (algebraMap ℚ ℝ), q2Poly.map (algebraMap ℚ ℝ),
      q3Poly.map (algebraMap ℚ ℝ), q4Poly.map (algebraMap ℚ ℝ)}
  obtain ⟨hq1, hq2, hq3, hq4⟩ := q_map_eq_polyOfCoordY
  constructor
  · intro h0
    rw [ellY_sq_eq_sum_sq hp] at h0
    set c := coordVecY p; set v := vVecY c
    change (1 / 2 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7, (v i - v j) ^ 2 = 0 at h0
    have hsum0 : ∑ i : Fin 7, ∑ j : Fin 7, (v i - v j) ^ 2 = 0 := by linarith
    have hall (i j : Fin 7) : v i = v j := by
      have hi : ∑ k : Fin 7, (v i - v k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)))
    have hcomb : p = (c 0 - c 1) • q1Poly.map (algebraMap ℚ ℝ) +
        c 4 • q2Poly.map (algebraMap ℚ ℝ) + c 7 • q3Poly.map (algebraMap ℚ ℝ) +
        (-c 1) • q4Poly.map (algebraMap ℚ ℝ) := by
      rw [← polyOfCoordY_coordVecY hp, hq1, hq2, hq3, hq4, ← map_smul, ← map_smul, ← map_smul,
        ← map_smul, ← map_add, ← map_add, ← map_add]
      have := hall 0 1; have := hall 2 1; have := hall 3 1
      have := hall 4 1; have := hall 5 1; have := hall 6 1
      congr 1; ext i; fin_cases i <;> simp [c] <;> simp [v, vVecY] at * <;> linarith
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S]))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S]))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
  · intro hp_mem
    have hconst : ∀ q ∈ Submodule.span ℝ S, ∀ a b : Fin 7,
        ∑ i : Fin 10, vRowY a i * coordVecY q i = ∑ i : Fin 10, vRowY b i * coordVecY q i := by
      intro q hq
      refine Submodule.span_induction ?_ (by simp) ?_ ?_ hq
      · intro g hg a b
        rcases hg with rfl | rfl | rfl | rfl
        · rw [hq1, coordVecY_polyOfCoordY, sum_vRowY_mul, sum_vRowY_mul]
          fin_cases a <;> fin_cases b <;> simp [vVecY]
        · rw [hq2, coordVecY_polyOfCoordY, sum_vRowY_mul, sum_vRowY_mul]
          fin_cases a <;> fin_cases b <;> simp [vVecY]
        · rw [hq3, coordVecY_polyOfCoordY, sum_vRowY_mul, sum_vRowY_mul]
          fin_cases a <;> fin_cases b <;> simp [vVecY]
        · rw [hq4, coordVecY_polyOfCoordY, sum_vRowY_mul, sum_vRowY_mul]
          fin_cases a <;> fin_cases b <;> simp [vVecY]
      · intro x y _ _ hx hy a b
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hx a b, hy a b]
      · intro r x _ hx a b
        have hpull (t : Fin 7) : ∑ i : Fin 10, vRowY t i * coordVecY (r • x) i =
            r * ∑ i : Fin 10, vRowY t i * coordVecY x i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring
        rw [hpull a, hpull b, hx a b]
    rw [ellY_sq_eq_sum_sq hp]
    have hzero (a b : Fin 7) : vVecY (coordVecY p) a - vVecY (coordVecY p) b = 0 := by
      rw [← sum_vRowY_mul, ← sum_vRowY_mul, hconst p hp_mem a b, sub_self]
    change (1 / 2 : ℝ) * ∑ a : Fin 7, ∑ b : Fin 7,
      (vVecY (coordVecY p) a - vVecY (coordVecY p) b) ^ 2 = 0
    simp [hzero]

/-- Radical property of the PSD bilinear form `B_ℓ`: if `p, q` are homogeneous of degree `2`
and `ellY (p²) = 0`, then `ellY (p * q) = 0`. -/
theorem ellY_mul_eq_zero_of_sq_eq_zero {p q : MvPolynomial (Fin 4) ℝ}
    (hp : p.IsHomogeneous 2) (hq : q.IsHomogeneous 2) (h0 : ellY (p ^ 2) = 0) :
    ellY (p * q) = 0 := by
  rw [sq, ellY_mul_eq_dotProduct_matQY hp hp] at h0
  have hker : matQY *ᵥ coordVecY p = 0 :=
    matQY_posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa [star_trivial] using h0)
  rw [mul_comm, ellY_mul_eq_dotProduct_matQY hq hp, hker, dotProduct_zero]

/-- The dual functional `ellY` vanishes on `g`. -/
theorem ellY_gPoly_eq_zero : ellY (gPoly.map (algebraMap ℚ ℝ)) = 0 := by
  simp only [gPoly, map_add, map_pow]
  rw [(ellY_sq_eq_zero_iff (q1Poly_isHomogeneous.map _)).mpr (Submodule.subset_span (by simp)),
      (ellY_sq_eq_zero_iff (q2Poly_isHomogeneous.map _)).mpr (Submodule.subset_span (by simp)),
      (ellY_sq_eq_zero_iff (q3Poly_isHomogeneous.map _)).mpr (Submodule.subset_span (by simp)),
      (ellY_sq_eq_zero_iff (q4Poly_isHomogeneous.map _)).mpr (Submodule.subset_span (by simp))]
  ring

/-- `ellY (y₂⁴) = 6`. -/
theorem ellY_y2_pow4 : ellY (X 2 ^ 4) = 6 := by
  have hx : (X 2 ^ 4 : MvPolynomial (Fin 4) ℝ) = monomial (Finsupp.single 2 4) 1 := by
    simp [X, monomial_pow]
  rw [hx, ellY_monomial]; simp [ellYCoeff, Nat.even_iff]

/-! ### Positive definiteness of `matAY` and boundary property of `g` -/

/-- Explicit entry formula for `matAY`: `6` on the diagonal, `1` off-diagonal in row or column
`3`, and `-1` on all other off-diagonal entries. -/
theorem matAY_eq_explicit (j l : Fin 4) :
    matAY j l = if j = l then 6 else if j = 3 ∨ l = 3 then 1 else -1 := by
  have h : (X j * X l * X 2 ^ 2 : MvPolynomial (Fin 4) ℝ) =
      monomial (Finsupp.single j 1 + Finsupp.single l 1 + Finsupp.single 2 2) 1 := by
    simp [X, sq, monomial_mul_monomial, ← Finsupp.single_add]
  rw [matAY_apply, h, ellY_monomial, one_mul]
  fin_cases j <;> fin_cases l <;>
    simp [ellYCoeff, finsupp_degree_fin4, Nat.even_iff, Nat.odd_iff]

/-- The 4×4 slice matrix `matAY` is positive definite. -/
theorem matAY_posDef : matAY.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext j l
    simp only [Matrix.transpose_apply, matAY_apply]; congr 1; ring
  · have hquad : star w ⬝ᵥ matAY *ᵥ w =
        3 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) +
          (w 0 - w 1) ^ 2 + (w 0 - w 2) ^ 2 + (w 0 + w 3) ^ 2 +
          (w 1 - w 2) ^ 2 + (w 1 + w 3) ^ 2 + (w 2 + w 3) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, matAY_eq_explicit, Fin.sum_univ_four]
      norm_num; ring
    rw [hquad]
    have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
      by_contra hle; push Not at hle
      obtain ⟨h0, h1, h2, h3⟩ := eq_zero_of_sum_four_sq_le_zero hle
      exact hw (funext fun i ↦ by fin_cases i <;> assumption)
    nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 0 - w 2), sq_nonneg (w 0 + w 3),
      sq_nonneg (w 1 - w 2), sq_nonneg (w 1 + w 3), sq_nonneg (w 2 + w 3)]

/-- Boundary property: every real positive semidefinite Gram matrix `Q` representing `g` in the
monomial basis `M_y` is singular (`¬ IsUnit Q.det`). -/
theorem gPoly_gram_not_isUnit (Q : Matrix (Fin 10) (Fin 10) ℝ) (hQ : Q.PosSemidef)
    (hgram : gPoly.map (algebraMap ℚ ℝ) =
      ∑ i : Fin 10, ∑ j : Fin 10, C (Q i j) * (monomialBasisY i * monomialBasisY j)) :
    ¬ IsUnit Q.det := by
  intro hunit
  have hQ_pd : Q.PosDef := hQ.posDef_iff_det_ne_zero.mpr (isUnit_iff_ne_zero.mp hunit)
  have htr : (Q * matQY).trace = 0 := by
    have h0 := ellY_gPoly_eq_zero
    rw [hgram, map_sum] at h0
    simp only [map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul] at h0
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matQY, mul_comm] using h0
  have hsum0 : ∑ a : Fin 7, ∑ b : Fin 7,
      (vRowY a - vRowY b) ⬝ᵥ Q *ᵥ (vRowY a - vRowY b) = 0 := by
    have h1 : (1 / 2 : ℝ) * ∑ a : Fin 7, ∑ b : Fin 7,
        (vRowY a - vRowY b) ⬝ᵥ Q *ᵥ (vRowY a - vRowY b) = (Q * matQY).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_mul_matQY Q]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [dotProduct, mulVec, Finset.mul_sum]
    linarith
  have hnn (a b : Fin 7) : 0 ≤ (vRowY a - vRowY b) ⬝ᵥ Q *ᵥ (vRowY a - vRowY b) := by
    simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (vRowY a - vRowY b)
  have h01 : (vRowY 0 - vRowY 1) ⬝ᵥ Q *ᵥ (vRowY 0 - vRowY 1) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hnn 0 _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ hnn _ _).mp hsum0 0 (Finset.mem_univ 0)) 1 (Finset.mem_univ 1)
  have hne : vRowY 0 - vRowY 1 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [vRowY, clsY, sgnY] at h0
  have hpos : 0 < (vRowY 0 - vRowY 1) ⬝ᵥ Q *ᵥ (vRowY 0 - vRowY 1) := by
    simpa [star_trivial] using hQ_pd.dotProduct_mulVec_pos hne
  linarith

end LaplagneSOS
