module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.Cl03
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Coordinate Forms, Blade Logarithms, and Worked Examples in `Cl(0, 3)`

Formalizes Appendix `coordFormCL03`, Section 3.4 (`individualcl03`), and worked Examples 2–6
of `arXiv:2305.09469`:
* Coordinate-form exponential `expCl03Coeffs` and unconditional equivalence
  `expCl03_eq_ofCoeffs : NormedSpace.exp A = expCl03Coeffs A`.
* Coordinate-form logarithm `log03Coord`, equivalence `log03Coord_eq_log03Generic`,
  Theorem 3.1 in coordinates (`theoremCl03_coord`), and inverse parameter equations
  `aMinus03_exp_eq_arctan2` / `aPlus03_exp_eq_arctan2`.
* Blade/combination norms (`vecNorm03`, `paravecNorm03`, `bivNorm03`, `rotorNorm03`) and
  logarithm formulas (`logVec03`, `logParavec03`, `logBiv03`, `logRotor03`, `logCenter03Reg`,
  `logCenter03`) with exponential-inverse and `log(0₊)` limit theorems.
* Worked Examples 2–6 (`example2_cl03`–`example6_cl03`), including closed forms and `0⁺`
  convergence in Example 6.

## Main declarations

* `expCl03Coeffs`, `expCl03_eq_ofCoeffs`, `log03Coord`, `log03Coord_eq_log03Generic`,
  `theoremCl03_coord`, `aMinus03_exp_eq_arctan2`, `aPlus03_exp_eq_arctan2`: Appendix.
* `vecNorm03`, `paravecNorm03`, `bivNorm03`, `rotorNorm03`, `logVec03`, `logParavec03`,
  `logBiv03`, `logRotor03`, `logCenter03Reg`, `logCenter03`: Section 3.4.
* `example2_cl03`, `example3_cl03`, `example4_cl03`, `example5_cl03`, `example6_cl03`:
  worked Examples 2–6.

## Source correspondence

Corresponds to Section 3.2 (Examples 2–6), Section 3.4 (`individualcl03`), and Appendix
(`coordFormCL03`) of A. Acus and A. Dargys, `arXiv:2305.09469`.

## Formalization Notes

* Example 4 (`logarithm3D.tex:724`): prints `(\ba+\e{3}+\cA)` where `(\ba+\cA)` is intended.
* Example 5 (`logarithm3D.tex:743`): prints `a_0+a_{123}=9` for `a_0+a_{123}=8` (lines
  748–749 use `8`).
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti Filter Topology
open scoped Quaternion

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-! ### Appendix: Coordinate-Form Exponential, Logarithm, and Inverse Relations -/

section CoordFormCl03

private theorem cl03EquivQuatProd_vbvPart_coords (A : CliffordAlgebra (realCliffordForm 0 3)) :
    cl03EquivQuatProd (vbvPart (p := 0) (q := 3) rfl A) =
      (⟨0, coeff1 rfl A + coeff23 rfl A, coeff2 rfl A - coeff13 rfl A,
          coeff3 rfl A + coeff12 rfl A⟩,
       ⟨0, coeff1 rfl A - coeff23 rfl A, coeff2 rfl A + coeff13 rfl A,
          -coeff3 rfl A + coeff12 rfl A⟩) := by
  have he12 : cl03EquivQuatProd (e12 (p := 0) (q := 3) rfl) = (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩) := by
    rw [e12_def, map_mul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e2]; ext <;> simp
  have he13 : cl03EquivQuatProd (e13 (p := 0) (q := 3) rfl) =
      (⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩) := by
    rw [e13_def, map_mul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e3]; ext <;> simp
  have he23 : cl03EquivQuatProd (e23 (p := 0) (q := 3) rfl) =
      (⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩) := by
    rw [e23_def, map_mul, cl03EquivQuatProd_e2, cl03EquivQuatProd_e3]; ext <;> simp
  rw [vbvPart_apply, vecPart_apply, bivPart_apply]
  simp only [map_add, map_smul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e2,
    cl03EquivQuatProd_e3, he12, he13, he23]
  ext <;> simp <;> ring

/-- Coordinate-form `Cl(0, 3)` exponential `expCl03Coeffs A` using `Real.sinc`
(Appendix Eqs. `exp03components07`–`exp03componentsbiv`). -/
noncomputable def expCl03Coeffs (A : CliffordAlgebra (realCliffordForm 0 3)) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  let a0 := coeff0 (p := 0) (q := 3) rfl A
  let a1 := coeff1 (p := 0) (q := 3) rfl A
  let a2 := coeff2 (p := 0) (q := 3) rfl A
  let a3 := coeff3 (p := 0) (q := 3) rfl A
  let a12 := coeff12 (p := 0) (q := 3) rfl A
  let a13 := coeff13 (p := 0) (q := 3) rfl A
  let a23 := coeff23 (p := 0) (q := 3) rfl A
  let a123 := coeff123 (p := 0) (q := 3) rfl A
  let ap := aPlus03 A
  let am := aMinus03 A
  let b0 := (1 / 2 : ℝ) * Real.exp a0 *
    (Real.exp a123 * Real.cos ap + Real.exp (-a123) * Real.cos am)
  let b123 := (1 / 2 : ℝ) * Real.exp a0 *
    (Real.exp a123 * Real.cos ap - Real.exp (-a123) * Real.cos am)
  let b1 := (1 / 2 : ℝ) * Real.exp a0 *
    (Real.exp a123 * (a1 - a23) * Real.sinc ap +
      Real.exp (-a123) * (a1 + a23) * Real.sinc am)
  let b2 := (1 / 2 : ℝ) * Real.exp a0 *
    (Real.exp a123 * (a2 + a13) * Real.sinc ap +
      Real.exp (-a123) * (a2 - a13) * Real.sinc am)
  let b3 := (1 / 2 : ℝ) * Real.exp a0 *
    (Real.exp a123 * (a3 - a12) * Real.sinc ap +
      Real.exp (-a123) * (a3 + a12) * Real.sinc am)
  let b12 := (1 / 2 : ℝ) * Real.exp a0 *
    (-Real.exp a123 * (a3 - a12) * Real.sinc ap +
      Real.exp (-a123) * (a3 + a12) * Real.sinc am)
  let b13 := (1 / 2 : ℝ) * Real.exp a0 *
    (Real.exp a123 * (a2 + a13) * Real.sinc ap -
      Real.exp (-a123) * (a2 - a13) * Real.sinc am)
  let b23 := (1 / 2 : ℝ) * Real.exp a0 *
    (-Real.exp a123 * (a1 - a23) * Real.sinc ap +
      Real.exp (-a123) * (a1 + a23) * Real.sinc am)
  ofCoeffs rfl b0 b1 b2 b3 b12 b13 b23 b123

/-- Definitional unfolding of `expCl03Coeffs`. -/
theorem expCl03Coeffs_def (A : CliffordAlgebra (realCliffordForm 0 3)) :
    expCl03Coeffs A =
      let a0 := coeff0 (p := 0) (q := 3) rfl A
      let a1 := coeff1 (p := 0) (q := 3) rfl A
      let a2 := coeff2 (p := 0) (q := 3) rfl A
      let a3 := coeff3 (p := 0) (q := 3) rfl A
      let a12 := coeff12 (p := 0) (q := 3) rfl A
      let a13 := coeff13 (p := 0) (q := 3) rfl A
      let a23 := coeff23 (p := 0) (q := 3) rfl A
      let a123 := coeff123 (p := 0) (q := 3) rfl A
      let ap := aPlus03 A
      let am := aMinus03 A
      let b0 := (1 / 2 : ℝ) * Real.exp a0 *
        (Real.exp a123 * Real.cos ap + Real.exp (-a123) * Real.cos am)
      let b123 := (1 / 2 : ℝ) * Real.exp a0 *
        (Real.exp a123 * Real.cos ap - Real.exp (-a123) * Real.cos am)
      let b1 := (1 / 2 : ℝ) * Real.exp a0 *
        (Real.exp a123 * (a1 - a23) * Real.sinc ap +
          Real.exp (-a123) * (a1 + a23) * Real.sinc am)
      let b2 := (1 / 2 : ℝ) * Real.exp a0 *
        (Real.exp a123 * (a2 + a13) * Real.sinc ap +
          Real.exp (-a123) * (a2 - a13) * Real.sinc am)
      let b3 := (1 / 2 : ℝ) * Real.exp a0 *
        (Real.exp a123 * (a3 - a12) * Real.sinc ap +
          Real.exp (-a123) * (a3 + a12) * Real.sinc am)
      let b12 := (1 / 2 : ℝ) * Real.exp a0 *
        (-Real.exp a123 * (a3 - a12) * Real.sinc ap +
          Real.exp (-a123) * (a3 + a12) * Real.sinc am)
      let b13 := (1 / 2 : ℝ) * Real.exp a0 *
        (Real.exp a123 * (a2 + a13) * Real.sinc ap -
          Real.exp (-a123) * (a2 - a13) * Real.sinc am)
      let b23 := (1 / 2 : ℝ) * Real.exp a0 *
        (-Real.exp a123 * (a1 - a23) * Real.sinc ap +
          Real.exp (-a123) * (a1 + a23) * Real.sinc am)
      ofCoeffs rfl b0 b1 b2 b3 b12 b13 b23 b123 :=
  (rfl)

/-- Unconditional coordinate-form exponential identity in `Cl(0, 3)`:
`NormedSpace.exp A = expCl03Coeffs A`. -/
theorem expCl03_eq_ofCoeffs (A : CliffordAlgebra (realCliffordForm 0 3)) :
    NormedSpace.exp A = expCl03Coeffs A := by
  have he1 : e1 (p := 0) (q := 3) rfl * e1 (p := 0) (q := 3) rfl = -1 := by
    rw [e1_sq, sigWeight_of_le rfl (by decide), map_neg, map_one]
  set rP := coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A
  set rM := coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A
  set ap := aPlus03 A
  set am := aMinus03 A
  let wP := if ap = 0 then pPlus03 * e1 (p := 0) (q := 3) rfl
    else ap⁻¹ • (pPlus03 * vbvPart (p := 0) (q := 3) rfl A)
  let wM := if am = 0 then pMinus03 * e1 (p := 0) (q := 3) rfl
    else am⁻¹ • (pMinus03 * vbvPart (p := 0) (q := 3) rfl A)
  have hwP_mul : pPlus03 * wP = wP := by
    dsimp [wP]; split_ifs
    · rw [← mul_assoc, pPlus03_mul_self]
    · rw [mul_smul_comm, ← mul_assoc, pPlus03_mul_self]
  have hwP_sq : wP * wP = -pPlus03 := by
    dsimp [wP]; split_ifs with hp
    · exact pPlus03_mul_sq_of_sq_eq_neg_one he1
    · rw [smul_mul_assoc, mul_smul_comm, pPlus03_mul_vbvPart_sq, smul_smul, smul_smul,
        ← neg_one_smul ℝ pPlus03]
      congr 1; dsimp [ap] at hp ⊢; field_simp [hp]
  have hwM_mul : pMinus03 * wM = wM := by
    dsimp [wM]; split_ifs
    · rw [← mul_assoc, pMinus03_mul_self]
    · rw [mul_smul_comm, ← mul_assoc, pMinus03_mul_self]
  have hwM_sq : wM * wM = -pMinus03 := by
    dsimp [wM]; split_ifs with hm
    · exact pMinus03_mul_sq_of_sq_eq_neg_one he1
    · rw [smul_mul_assoc, mul_smul_comm, pMinus03_mul_vbvPart_sq, smul_smul, smul_smul,
        ← neg_one_smul ℝ pMinus03]
      congr 1; dsimp [am] at hm ⊢; field_simp [hm]
  have hap_wP : ap • wP = pPlus03 * vbvPart (p := 0) (q := 3) rfl A := by
    dsimp [wP]; split_ifs with hp
    · rw [hp, zero_smul, ((pPlus03_mul_vbvPart_eq_zero_iff A).mpr hp).symm]
    · rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
  have ham_wM : am • wM = pMinus03 * vbvPart (p := 0) (q := 3) rfl A := by
    dsimp [wM]; split_ifs with hm
    · rw [hm, zero_smul, ((pMinus03_mul_vbvPart_eq_zero_iff A).mpr hm).symm]
    · rw [smul_smul, mul_inv_cancel₀ hm, one_smul]
  have hsplit : A = rP • pPlus03 + ap • wP + (rM • pMinus03 + am • wM) := by
    rw [hap_wP, ham_wM]
    apply cl03EquivQuatProd.injective
    simp only [map_add, map_mul, map_smul, cl03EquivQuatProd_pPlus03,
      cl03EquivQuatProd_pMinus03, cl03EquivQuatProd_vbvPart_coords]
    conv_lhs => rw [cl03_equiv_coeffs]
    ext <;> simp [rP, rM]
  have hsin_p : (Real.exp rP * Real.sin ap) • wP =
      (Real.exp rP * Real.sinc ap) • (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) := by
    dsimp [wP]; split_ifs with hp
    · have hz : pPlus03 * vbvPart (p := 0) (q := 3) rfl A = 0 :=
        (pPlus03_mul_vbvPart_eq_zero_iff A).mpr hp
      rw [hp, Real.sin_zero, mul_zero, zero_smul, hz, smul_zero]
    · rw [Real.sinc_of_ne_zero hp, smul_smul]
      congr 1; ring
  have hsin_m : (Real.exp rM * Real.sin am) • wM =
      (Real.exp rM * Real.sinc am) • (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) := by
    dsimp [wM]; split_ifs with hm
    · have hz : pMinus03 * vbvPart (p := 0) (q := 3) rfl A = 0 :=
        (pMinus03_mul_vbvPart_eq_zero_iff A).mpr hm
      rw [hm, Real.sin_zero, mul_zero, zero_smul, hz, smul_zero]
    · rw [Real.sinc_of_ne_zero hm, smul_smul]
      congr 1; ring
  conv_lhs => rw [hsplit]
  rw [exp_cl03_idem_split rP ap rM am hwP_mul hwP_sq hwM_mul hwM_sq, hsin_p, hsin_m]
  apply cl03EquivQuatProd.injective
  rw [expCl03Coeffs_def]
  dsimp only
  simp only [map_add, map_mul, map_smul, cl03EquivQuatProd_pPlus03,
    cl03EquivQuatProd_pMinus03, cl03EquivQuatProd_vbvPart_coords]
  conv_rhs => rw [cl03_equiv_coeffs]
  simp only [coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs,
    coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, coeff123_ofCoeffs]
  have hexp_p : Real.exp rP =
      Real.exp (coeff0 (p := 0) (q := 3) rfl A) *
        Real.exp (coeff123 (p := 0) (q := 3) rfl A) := Real.exp_add _ _
  have hexp_m : Real.exp rM =
      Real.exp (coeff0 (p := 0) (q := 3) rfl A) *
        Real.exp (-coeff123 (p := 0) (q := 3) rfl A) := by
    rw [← Real.exp_add]; congr 1
  ext <;> simp [hexp_p, hexp_m, ap, am] <;> ring

/-- Coordinate-form generic `Cl(0, 3)` logarithm `log03Coord B`
(Appendix Eqs. `log03coord1`–`log03coord3`). -/
noncomputable def log03Coord (B : CliffordAlgebra (realCliffordForm 0 3)) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  let b0 := coeff0 (p := 0) (q := 3) rfl B
  let b1 := coeff1 (p := 0) (q := 3) rfl B
  let b2 := coeff2 (p := 0) (q := 3) rfl B
  let b3 := coeff3 (p := 0) (q := 3) rfl B
  let b12 := coeff12 (p := 0) (q := 3) rfl B
  let b13 := coeff13 (p := 0) (q := 3) rfl B
  let b23 := coeff23 (p := 0) (q := 3) rfl B
  let b123 := coeff123 (p := 0) (q := 3) rfl B
  let bp := aPlus03 B
  let bm := aMinus03 B
  let tp := Real.arctan2 bp (b0 + b123) / bp
  let tm := Real.arctan2 bm (b0 - b123) / bm
  let a0 := (1 / 4 : ℝ) *
    (Real.log ((b0 - b123) ^ 2 + bm ^ 2) + Real.log ((b0 + b123) ^ 2 + bp ^ 2))
  let a123 := (1 / 4 : ℝ) *
    (Real.log ((b0 + b123) ^ 2 + bp ^ 2) - Real.log ((b0 - b123) ^ 2 + bm ^ 2))
  let a1 := (1 / 2 : ℝ) * ((b1 + b23) * tm + (b1 - b23) * tp)
  let a2 := (1 / 2 : ℝ) * ((b2 - b13) * tm + (b2 + b13) * tp)
  let a3 := (1 / 2 : ℝ) * ((b3 + b12) * tm + (b3 - b12) * tp)
  let a12 := (1 / 2 : ℝ) * ((b3 + b12) * tm + (b12 - b3) * tp)
  let a13 := (1 / 2 : ℝ) * ((b13 - b2) * tm + (b2 + b13) * tp)
  let a23 := (1 / 2 : ℝ) * ((b1 + b23) * tm + (b23 - b1) * tp)
  ofCoeffs rfl a0 a1 a2 a3 a12 a13 a23 a123

/-- Definitional unfolding of `log03Coord`. -/
theorem log03Coord_def (B : CliffordAlgebra (realCliffordForm 0 3)) :
    log03Coord B =
      let b0 := coeff0 (p := 0) (q := 3) rfl B
      let b1 := coeff1 (p := 0) (q := 3) rfl B
      let b2 := coeff2 (p := 0) (q := 3) rfl B
      let b3 := coeff3 (p := 0) (q := 3) rfl B
      let b12 := coeff12 (p := 0) (q := 3) rfl B
      let b13 := coeff13 (p := 0) (q := 3) rfl B
      let b23 := coeff23 (p := 0) (q := 3) rfl B
      let b123 := coeff123 (p := 0) (q := 3) rfl B
      let bp := aPlus03 B
      let bm := aMinus03 B
      let tp := Real.arctan2 bp (b0 + b123) / bp
      let tm := Real.arctan2 bm (b0 - b123) / bm
      let a0 := (1 / 4 : ℝ) *
        (Real.log ((b0 - b123) ^ 2 + bm ^ 2) + Real.log ((b0 + b123) ^ 2 + bp ^ 2))
      let a123 := (1 / 4 : ℝ) *
        (Real.log ((b0 + b123) ^ 2 + bp ^ 2) - Real.log ((b0 - b123) ^ 2 + bm ^ 2))
      let a1 := (1 / 2 : ℝ) * ((b1 + b23) * tm + (b1 - b23) * tp)
      let a2 := (1 / 2 : ℝ) * ((b2 - b13) * tm + (b2 + b13) * tp)
      let a3 := (1 / 2 : ℝ) * ((b3 + b12) * tm + (b3 - b12) * tp)
      let a12 := (1 / 2 : ℝ) * ((b3 + b12) * tm + (b12 - b3) * tp)
      let a13 := (1 / 2 : ℝ) * ((b13 - b2) * tm + (b2 + b13) * tp)
      let a23 := (1 / 2 : ℝ) * ((b1 + b23) * tm + (b23 - b1) * tp)
      ofCoeffs rfl a0 a1 a2 a3 a12 a13 a23 a123 :=
  (rfl)

/-- Exact equality between the coordinate-form logarithm `log03Coord B` and the principal
coordinate-free formula `log03Generic B 0 0`. -/
theorem log03Coord_eq_log03Generic (B : CliffordAlgebra (realCliffordForm 0 3)) :
    log03Coord B = log03Generic B 0 0 := by
  apply cl03EquivQuatProd.injective
  rw [log03Coord_def, log03Generic_def, log03_A0Plus_def, log03_A0Minus_def,
    log03_A12Plus_def, log03_A12Minus_def]
  dsimp only
  simp only [Int.cast_zero, mul_zero, add_zero, map_smul, map_add, map_sub, map_mul, map_one,
    Algebra.algebraMap_eq_smul_one, cl03EquivQuatProd_volI, cl03EquivQuatProd_vbvPart_coords]
  conv_lhs => rw [cl03_equiv_coeffs]
  simp only [coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs,
    coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, coeff123_ofCoeffs]
  ext <;> simp <;> ring

/-- **Theorem 3.1 in coordinate form**: for `a₊(B) ≠ 0` and `a₋(B) ≠ 0`,
`NormedSpace.exp (log03Coord B) = B`. -/
theorem theoremCl03_coord (B : CliffordAlgebra (realCliffordForm 0 3))
    (haP : aPlus03 B ≠ 0) (haM : aMinus03 B ≠ 0) :
    NormedSpace.exp (log03Coord B) = B := by
  rw [log03Coord_eq_log03Generic, theoremCl03_generic B haP haM 0 0]

/-- Exact formula `a₋(exp A) = exp(a₀ - a₁₂₃) * sin(a₋(A))` for `a₋(A) ∈ [0, π]`. -/
theorem aMinus03_exp_eq (A : CliffordAlgebra (realCliffordForm 0 3))
    (hm : aMinus03 A ∈ Set.Icc 0 Real.pi) :
    aMinus03 (NormedSpace.exp A) =
      Real.exp (coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A) *
        Real.sin (aMinus03 A) := by
  have h1 : coeff3 rfl (expCl03Coeffs A) + coeff12 rfl (expCl03Coeffs A) =
      Real.exp (coeff0 rfl A - coeff123 rfl A) *
        (coeff3 rfl A + coeff12 rfl A) * Real.sinc (aMinus03 A) := by
    rw [expCl03Coeffs_def]; dsimp only
    simp only [coeff3_ofCoeffs, coeff12_ofCoeffs, sub_eq_add_neg, Real.exp_add]; ring
  have h2 : coeff2 rfl (expCl03Coeffs A) - coeff13 rfl (expCl03Coeffs A) =
      Real.exp (coeff0 rfl A - coeff123 rfl A) *
        (coeff2 rfl A - coeff13 rfl A) * Real.sinc (aMinus03 A) := by
    rw [expCl03Coeffs_def]; dsimp only
    simp only [coeff2_ofCoeffs, coeff13_ofCoeffs, sub_eq_add_neg, Real.exp_add]; ring
  have h3 : coeff1 rfl (expCl03Coeffs A) + coeff23 rfl (expCl03Coeffs A) =
      Real.exp (coeff0 rfl A - coeff123 rfl A) *
        (coeff1 rfl A + coeff23 rfl A) * Real.sinc (aMinus03 A) := by
    rw [expCl03Coeffs_def]; dsimp only
    simp only [coeff1_ofCoeffs, coeff23_ofCoeffs, sub_eq_add_neg, Real.exp_add]; ring
  have hsq_am : aMinus03 A ^ 2 =
      (coeff3 (p := 0) (q := 3) rfl A + coeff12 (p := 0) (q := 3) rfl A) ^ 2 +
      (coeff2 (p := 0) (q := 3) rfl A - coeff13 (p := 0) (q := 3) rfl A) ^ 2 +
      (coeff1 (p := 0) (q := 3) rfl A + coeff23 (p := 0) (q := 3) rfl A) ^ 2 :=
    (aMinus03_sq A).trans (aMinusSq03_eq A)
  rw [expCl03_eq_ofCoeffs, aMinus03_def, aMinusSq03_eq, h1, h2, h3]
  have hrad :
      (Real.exp (coeff0 rfl A - coeff123 rfl A) * (coeff3 rfl A + coeff12 rfl A) *
          Real.sinc (aMinus03 A)) ^ 2 +
        (Real.exp (coeff0 rfl A - coeff123 rfl A) * (coeff2 rfl A - coeff13 rfl A) *
          Real.sinc (aMinus03 A)) ^ 2 +
        (Real.exp (coeff0 rfl A - coeff123 rfl A) * (coeff1 rfl A + coeff23 rfl A) *
          Real.sinc (aMinus03 A)) ^ 2 =
      (Real.exp (coeff0 rfl A - coeff123 rfl A) * Real.sin (aMinus03 A)) ^ 2 := by
    rw [← Real.mul_sinc (aMinus03 A)]
    calc _ = (Real.exp (coeff0 rfl A - coeff123 rfl A) * Real.sinc (aMinus03 A)) ^ 2 *
          ((coeff3 rfl A + coeff12 rfl A) ^ 2 + (coeff2 rfl A - coeff13 rfl A) ^ 2 +
            (coeff1 rfl A + coeff23 rfl A) ^ 2) := by ring
      _ = _ := by rw [← hsq_am]; ring
  rw [hrad, Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le
    (Real.sin_nonneg_of_nonneg_of_le_pi hm.1 hm.2))]

/-- Exact formula `a₊(exp A) = exp(a₀ + a₁₂₃) * sin(a₊(A))` for `a₊(A) ∈ [0, π]`. -/
theorem aPlus03_exp_eq (A : CliffordAlgebra (realCliffordForm 0 3))
    (hp : aPlus03 A ∈ Set.Icc 0 Real.pi) :
    aPlus03 (NormedSpace.exp A) =
      Real.exp (coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A) *
        Real.sin (aPlus03 A) := by
  have h1 : coeff3 rfl (expCl03Coeffs A) - coeff12 rfl (expCl03Coeffs A) =
      Real.exp (coeff0 rfl A + coeff123 rfl A) *
        (coeff3 rfl A - coeff12 rfl A) * Real.sinc (aPlus03 A) := by
    rw [expCl03Coeffs_def]; dsimp only
    simp only [coeff3_ofCoeffs, coeff12_ofCoeffs, Real.exp_add]; ring
  have h2 : coeff2 rfl (expCl03Coeffs A) + coeff13 rfl (expCl03Coeffs A) =
      Real.exp (coeff0 rfl A + coeff123 rfl A) *
        (coeff2 rfl A + coeff13 rfl A) * Real.sinc (aPlus03 A) := by
    rw [expCl03Coeffs_def]; dsimp only
    simp only [coeff2_ofCoeffs, coeff13_ofCoeffs, Real.exp_add]; ring
  have h3 : coeff1 rfl (expCl03Coeffs A) - coeff23 rfl (expCl03Coeffs A) =
      Real.exp (coeff0 rfl A + coeff123 rfl A) *
        (coeff1 rfl A - coeff23 rfl A) * Real.sinc (aPlus03 A) := by
    rw [expCl03Coeffs_def]; dsimp only
    simp only [coeff1_ofCoeffs, coeff23_ofCoeffs, Real.exp_add]; ring
  have hsq_ap : aPlus03 A ^ 2 =
      (coeff3 (p := 0) (q := 3) rfl A - coeff12 (p := 0) (q := 3) rfl A) ^ 2 +
      (coeff2 (p := 0) (q := 3) rfl A + coeff13 (p := 0) (q := 3) rfl A) ^ 2 +
      (coeff1 (p := 0) (q := 3) rfl A - coeff23 (p := 0) (q := 3) rfl A) ^ 2 :=
    (aPlus03_sq A).trans (aPlusSq03_eq A)
  rw [expCl03_eq_ofCoeffs, aPlus03_def, aPlusSq03_eq, h1, h2, h3]
  have hrad :
      (Real.exp (coeff0 rfl A + coeff123 rfl A) * (coeff3 rfl A - coeff12 rfl A) *
          Real.sinc (aPlus03 A)) ^ 2 +
        (Real.exp (coeff0 rfl A + coeff123 rfl A) * (coeff2 rfl A + coeff13 rfl A) *
          Real.sinc (aPlus03 A)) ^ 2 +
        (Real.exp (coeff0 rfl A + coeff123 rfl A) * (coeff1 rfl A - coeff23 rfl A) *
          Real.sinc (aPlus03 A)) ^ 2 =
      (Real.exp (coeff0 rfl A + coeff123 rfl A) * Real.sin (aPlus03 A)) ^ 2 := by
    rw [← Real.mul_sinc (aPlus03 A)]
    calc _ = (Real.exp (coeff0 rfl A + coeff123 rfl A) * Real.sinc (aPlus03 A)) ^ 2 *
          ((coeff3 rfl A - coeff12 rfl A) ^ 2 + (coeff2 rfl A + coeff13 rfl A) ^ 2 +
            (coeff1 rfl A - coeff23 rfl A) ^ 2) := by ring
      _ = _ := by rw [← hsq_ap]; ring
  rw [hrad, Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le
    (Real.sin_nonneg_of_nonneg_of_le_pi hp.1 hp.2))]


/-- Inverse relation Eq. `(1879)`: for `a₋(A) ∈ (0, π)`,
`a₋(A) = arctan2 (a₋(exp A)) (b₀ - b₁₂₃)`. -/
theorem aMinus03_exp_eq_arctan2 (A : CliffordAlgebra (realCliffordForm 0 3))
    (hm : aMinus03 A ∈ Set.Ioo 0 Real.pi) :
    aMinus03 A =
      Real.arctan2 (aMinus03 (NormedSpace.exp A))
        (coeff0 (p := 0) (q := 3) rfl (NormedSpace.exp A) -
          coeff123 (p := 0) (q := 3) rfl (NormedSpace.exp A)) := by
  have ham := aMinus03_exp_eq A ⟨hm.1.le, hm.2.le⟩
  have hcos : coeff0 (p := 0) (q := 3) rfl (NormedSpace.exp A) -
      coeff123 (p := 0) (q := 3) rfl (NormedSpace.exp A) =
      Real.exp (coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A) *
        Real.cos (aMinus03 A) := by
    rw [expCl03_eq_ofCoeffs, expCl03Coeffs_def]
    dsimp only
    simp only [coeff0_ofCoeffs, coeff123_ofCoeffs]
    conv_rhs => rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [ham, hcos]
  exact (Real.arctan2_mul_sin_cos (Real.exp_pos _)
    ⟨by linarith [Real.pi_pos, hm.1], hm.2.le⟩).symm

/-- Inverse relation Eq. `(1880)`: for `a₊(A) ∈ (0, π)`,
`a₊(A) = arctan2 (a₊(exp A)) (b₀ + b₁₂₃)`. -/
theorem aPlus03_exp_eq_arctan2 (A : CliffordAlgebra (realCliffordForm 0 3))
    (hp : aPlus03 A ∈ Set.Ioo 0 Real.pi) :
    aPlus03 A =
      Real.arctan2 (aPlus03 (NormedSpace.exp A))
        (coeff0 (p := 0) (q := 3) rfl (NormedSpace.exp A) +
          coeff123 (p := 0) (q := 3) rfl (NormedSpace.exp A)) := by
  have hap := aPlus03_exp_eq A ⟨hp.1.le, hp.2.le⟩
  have hcos : coeff0 (p := 0) (q := 3) rfl (NormedSpace.exp A) +
      coeff123 (p := 0) (q := 3) rfl (NormedSpace.exp A) =
      Real.exp (coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A) *
        Real.cos (aPlus03 A) := by
    rw [expCl03_eq_ofCoeffs, expCl03Coeffs_def]
    dsimp only
    simp only [coeff0_ofCoeffs, coeff123_ofCoeffs]
    rw [Real.exp_add]; ring
  rw [hap, hcos]
  exact (Real.arctan2_mul_sin_cos (Real.exp_pos _)
    ⟨by linarith [Real.pi_pos, hp.1], hp.2.le⟩).symm

end CoordFormCl03

/-! ### Section 3.4: Norms and Logarithms of Blades and Combinations -/

section IndividualCl03

/-- Euclidean norm of the vector part `ba` in `Cl(0, 3)`: `|ba| = √(ba * involute ba)`. -/
noncomputable def vecNorm03 (A : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  Real.sqrt (coeff0 (p := 0) (q := 3) rfl
    (vecPart (p := 0) (q := 3) rfl A * involute (vecPart (p := 0) (q := 3) rfl A)))

/-- Paravector norm `|a₀ + ba| = √((a₀ + ba) * involute (a₀ + ba))` in `Cl(0, 3)`. -/
noncomputable def paravecNorm03 (A : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  Real.sqrt (coeff0 (p := 0) (q := 3) rfl
    ((scalPart (p := 0) (q := 3) rfl A + vecPart (p := 0) (q := 3) rfl A) *
      involute (scalPart (p := 0) (q := 3) rfl A + vecPart (p := 0) (q := 3) rfl A)))

/-- Bivector norm `|cA| = √(cA * reverse cA)` in `Cl(0, 3)`. -/
noncomputable def bivNorm03 (A : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  Real.sqrt (coeff0 (p := 0) (q := 3) rfl
    (bivPart (p := 0) (q := 3) rfl A * reverse (bivPart (p := 0) (q := 3) rfl A)))

/-- Rotor norm `|a₀ + cA| = √((a₀ + cA) * reverse (a₀ + cA))` in `Cl(0, 3)`. -/
noncomputable def rotorNorm03 (A : CliffordAlgebra (realCliffordForm 0 3)) : ℝ :=
  Real.sqrt (coeff0 (p := 0) (q := 3) rfl
    ((scalPart (p := 0) (q := 3) rfl A + bivPart (p := 0) (q := 3) rfl A) *
      reverse (scalPart (p := 0) (q := 3) rfl A + bivPart (p := 0) (q := 3) rfl A)))

/-- Definitional unfolding of `vecNorm03`. -/
theorem vecNorm03_def (A : CliffordAlgebra (realCliffordForm 0 3)) :
    vecNorm03 A = Real.sqrt (coeff0 (p := 0) (q := 3) rfl
      (vecPart (p := 0) (q := 3) rfl A * involute (vecPart (p := 0) (q := 3) rfl A))) := (rfl)

/-- Definitional unfolding of `paravecNorm03`. -/
theorem paravecNorm03_def (A : CliffordAlgebra (realCliffordForm 0 3)) :
    paravecNorm03 A = Real.sqrt (coeff0 (p := 0) (q := 3) rfl
      ((scalPart (p := 0) (q := 3) rfl A + vecPart (p := 0) (q := 3) rfl A) *
        involute (scalPart (p := 0) (q := 3) rfl A + vecPart (p := 0) (q := 3) rfl A))) := (rfl)

/-- Definitional unfolding of `bivNorm03`. -/
theorem bivNorm03_def (A : CliffordAlgebra (realCliffordForm 0 3)) :
    bivNorm03 A = Real.sqrt (coeff0 (p := 0) (q := 3) rfl
      (bivPart (p := 0) (q := 3) rfl A * reverse (bivPart (p := 0) (q := 3) rfl A))) := (rfl)

/-- Definitional unfolding of `rotorNorm03`. -/
theorem rotorNorm03_def (A : CliffordAlgebra (realCliffordForm 0 3)) :
    rotorNorm03 A = Real.sqrt (coeff0 (p := 0) (q := 3) rfl
      ((scalPart (p := 0) (q := 3) rfl A + bivPart (p := 0) (q := 3) rfl A) *
        reverse (scalPart (p := 0) (q := 3) rfl A + bivPart (p := 0) (q := 3) rfl A))) := (rfl)

private theorem vecPart_mul_involute_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    vecPart (p := 0) (q := 3) rfl A * involute (vecPart (p := 0) (q := 3) rfl A) =
      ofCoeffs rfl (coeff1 rfl A ^ 2 + coeff2 rfl A ^ 2 + coeff3 rfl A ^ 2)
        0 0 0 0 0 0 0 := by
  have hv : vecPart (p := 0) (q := 3) rfl A =
      ofCoeffs rfl 0 (coeff1 rfl A) (coeff2 rfl A) (coeff3 rfl A) 0 0 0 0 := by
    rw [ofCoeffs_def, vecPart_apply]
    simp only [map_zero, zero_smul, zero_add, add_zero]
  rw [hv, involute_ofCoeffs]
  apply cl03EquivQuatProd.injective
  simp only [map_mul, cl03_equiv_coeffs, coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs,
    coeff3_ofCoeffs, coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, coeff123_ofCoeffs]
  ext <;> simp <;> ring

private theorem paravec_mul_involute_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    (scalPart (p := 0) (q := 3) rfl A + vecPart (p := 0) (q := 3) rfl A) *
        involute (scalPart (p := 0) (q := 3) rfl A + vecPart (p := 0) (q := 3) rfl A) =
      ofCoeffs rfl
        (coeff0 rfl A ^ 2 + coeff1 rfl A ^ 2 + coeff2 rfl A ^ 2 + coeff3 rfl A ^ 2)
        0 0 0 0 0 0 0 := by
  have hpv : scalPart (p := 0) (q := 3) rfl A + vecPart (p := 0) (q := 3) rfl A =
      ofCoeffs rfl (coeff0 rfl A) (coeff1 rfl A) (coeff2 rfl A) (coeff3 rfl A) 0 0 0 0 := by
    rw [ofCoeffs_def, scalPart_apply, vecPart_apply]
    simp only [zero_smul, add_zero]; abel
  rw [hpv, involute_ofCoeffs]
  apply cl03EquivQuatProd.injective
  simp only [map_mul, cl03_equiv_coeffs, coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs,
    coeff3_ofCoeffs, coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, coeff123_ofCoeffs]
  ext <;> simp <;> ring

private theorem bivPart_mul_reverse_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    bivPart (p := 0) (q := 3) rfl A * reverse (bivPart (p := 0) (q := 3) rfl A) =
      ofCoeffs rfl (coeff12 rfl A ^ 2 + coeff13 rfl A ^ 2 + coeff23 rfl A ^ 2)
        0 0 0 0 0 0 0 := by
  have hb : bivPart (p := 0) (q := 3) rfl A =
      ofCoeffs rfl 0 0 0 0 (coeff12 rfl A) (coeff13 rfl A) (coeff23 rfl A) 0 := by
    rw [ofCoeffs_def, bivPart_apply]
    simp only [map_zero, zero_smul, zero_add, add_zero]
  rw [hb, reverse_ofCoeffs]
  apply cl03EquivQuatProd.injective
  simp only [map_mul, cl03_equiv_coeffs, coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs,
    coeff3_ofCoeffs, coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, coeff123_ofCoeffs]
  ext <;> simp <;> ring

private theorem rotor_mul_reverse_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    (scalPart (p := 0) (q := 3) rfl A + bivPart (p := 0) (q := 3) rfl A) *
        reverse (scalPart (p := 0) (q := 3) rfl A + bivPart (p := 0) (q := 3) rfl A) =
      ofCoeffs rfl
        (coeff0 rfl A ^ 2 + coeff12 rfl A ^ 2 + coeff13 rfl A ^ 2 + coeff23 rfl A ^ 2)
        0 0 0 0 0 0 0 := by
  have hr : scalPart (p := 0) (q := 3) rfl A + bivPart (p := 0) (q := 3) rfl A =
      ofCoeffs rfl (coeff0 rfl A) 0 0 0 (coeff12 rfl A) (coeff13 rfl A) (coeff23 rfl A) 0 := by
    rw [ofCoeffs_def, scalPart_apply, bivPart_apply]
    simp only [zero_smul, add_zero]; abel
  rw [hr, reverse_ofCoeffs]
  apply cl03EquivQuatProd.injective
  simp only [map_mul, cl03_equiv_coeffs, coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs,
    coeff3_ofCoeffs, coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, coeff123_ofCoeffs]
  ext <;> simp <;> ring

/-- Coordinate formula for `vecNorm03`. -/
theorem vecNorm03_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    vecNorm03 A =
      Real.sqrt (coeff1 rfl A ^ 2 + coeff2 rfl A ^ 2 + coeff3 rfl A ^ 2) := by
  rw [vecNorm03_def, vecPart_mul_involute_eq, coeff0_ofCoeffs]

/-- Coordinate formula for `paravecNorm03`. -/
theorem paravecNorm03_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    paravecNorm03 A = Real.sqrt
      (coeff0 rfl A ^ 2 + coeff1 rfl A ^ 2 + coeff2 rfl A ^ 2 + coeff3 rfl A ^ 2) := by
  rw [paravecNorm03_def, paravec_mul_involute_eq, coeff0_ofCoeffs]

/-- Coordinate formula for `bivNorm03`. -/
theorem bivNorm03_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    bivNorm03 A =
      Real.sqrt (coeff12 rfl A ^ 2 + coeff13 rfl A ^ 2 + coeff23 rfl A ^ 2) := by
  rw [bivNorm03_def, bivPart_mul_reverse_eq, coeff0_ofCoeffs]

/-- Coordinate formula for `rotorNorm03`. -/
theorem rotorNorm03_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    rotorNorm03 A = Real.sqrt
      (coeff0 rfl A ^ 2 + coeff12 rfl A ^ 2 + coeff13 rfl A ^ 2 + coeff23 rfl A ^ 2) := by
  rw [rotorNorm03_def, rotor_mul_reverse_eq, coeff0_ofCoeffs]

@[simp]
theorem vecNorm03_sq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    vecNorm03 A ^ 2 = coeff1 rfl A ^ 2 + coeff2 rfl A ^ 2 + coeff3 rfl A ^ 2 := by
  rw [vecNorm03_eq, Real.sq_sqrt (by positivity)]

@[simp]
theorem paravecNorm03_sq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    paravecNorm03 A ^ 2 =
      coeff0 rfl A ^ 2 + coeff1 rfl A ^ 2 + coeff2 rfl A ^ 2 + coeff3 rfl A ^ 2 := by
  rw [paravecNorm03_eq, Real.sq_sqrt (by positivity)]

@[simp]
theorem bivNorm03_sq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    bivNorm03 A ^ 2 = coeff12 rfl A ^ 2 + coeff13 rfl A ^ 2 + coeff23 rfl A ^ 2 := by
  rw [bivNorm03_eq, Real.sq_sqrt (by positivity)]

@[simp]
theorem rotorNorm03_sq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    rotorNorm03 A ^ 2 =
      coeff0 rfl A ^ 2 + coeff12 rfl A ^ 2 + coeff13 rfl A ^ 2 + coeff23 rfl A ^ 2 := by
  rw [rotorNorm03_eq, Real.sq_sqrt (by positivity)]

theorem vecNorm03_nonneg (A : CliffordAlgebra (realCliffordForm 0 3)) : 0 ≤ vecNorm03 A :=
  Real.sqrt_nonneg _

theorem bivNorm03_nonneg (A : CliffordAlgebra (realCliffordForm 0 3)) : 0 ≤ bivNorm03 A :=
  Real.sqrt_nonneg _

private theorem bivPart_eq_zero_coeffs {A : CliffordAlgebra (realCliffordForm 0 3)}
    (hb : bivPart (p := 0) (q := 3) rfl A = 0) :
    coeff12 (p := 0) (q := 3) rfl A = 0 ∧ coeff13 (p := 0) (q := 3) rfl A = 0 ∧
      coeff23 (p := 0) (q := 3) rfl A = 0 := by
  have hof : ofCoeffs rfl 0 0 0 0 (coeff12 rfl A) (coeff13 rfl A) (coeff23 rfl A) 0 =
      ofCoeffs (p := 0) (q := 3) rfl 0 0 0 0 0 0 0 0 := by
    have hb' : ofCoeffs rfl 0 0 0 0 (coeff12 rfl A) (coeff13 rfl A) (coeff23 rfl A) 0 =
        bivPart rfl A := by
      rw [ofCoeffs_def, bivPart_apply]
      simp only [map_zero, zero_smul, zero_add, add_zero]
    rw [hb', hb]; simp [ofCoeffs_def]
  rw [ofCoeffs_inj] at hof
  exact ⟨hof.2.2.2.2.1, hof.2.2.2.2.2.1, hof.2.2.2.2.2.2.1⟩

private theorem vecPart_eq_zero_coeffs {A : CliffordAlgebra (realCliffordForm 0 3)}
    (hv : vecPart (p := 0) (q := 3) rfl A = 0) :
    coeff1 (p := 0) (q := 3) rfl A = 0 ∧ coeff2 (p := 0) (q := 3) rfl A = 0 ∧
      coeff3 (p := 0) (q := 3) rfl A = 0 := by
  have hof : ofCoeffs rfl 0 (coeff1 rfl A) (coeff2 rfl A) (coeff3 rfl A) 0 0 0 0 =
      ofCoeffs (p := 0) (q := 3) rfl 0 0 0 0 0 0 0 0 := by
    have hv' : ofCoeffs rfl 0 (coeff1 rfl A) (coeff2 rfl A) (coeff3 rfl A) 0 0 0 0 =
        vecPart rfl A := by
      rw [ofCoeffs_def, vecPart_apply]
      simp only [map_zero, zero_smul, zero_add, add_zero]
    rw [hv', hv]; simp [ofCoeffs_def]
  rw [ofCoeffs_inj] at hof
  exact ⟨hof.2.1, hof.2.2.1, hof.2.2.2.1⟩

/-- Logarithm formula for a pure vector `ba` in `Cl(0, 3)` (Eq. `VecForCl03`). -/
noncomputable def logVec03 (A : CliffordAlgebra (realCliffordForm 0 3)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (vecNorm03 A ^ 2)) +
    (Real.pi • ((vecNorm03 A)⁻¹ • vecPart (p := 0) (q := 3) rfl A)) *
      (algebraMap ℝ _ (1 / 2 : ℝ) +
        (c1 : ℝ) • (1 + volI (p := 0) (q := 3) rfl) +
        (c2 : ℝ) • (1 - volI (p := 0) (q := 3) rfl))

/-- Logarithm formula for a paravector `a₀ + ba` in `Cl(0, 3)` (`logarithm3D.tex:822-827`). -/
noncomputable def logParavec03 (A : CliffordAlgebra (realCliffordForm 0 3)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (paravecNorm03 A ^ 2)) +
    ((vecNorm03 A)⁻¹ • vecPart (p := 0) (q := 3) rfl A) *
      (algebraMap ℝ _ (Real.arctan2 (vecNorm03 A) (coeff0 (p := 0) (q := 3) rfl A)) +
        Real.pi • ((c1 : ℝ) • (1 + volI (p := 0) (q := 3) rfl) +
          (c2 : ℝ) • (1 - volI (p := 0) (q := 3) rfl)))

/-- Logarithm formula for a pure bivector `cA` in `Cl(0, 3)` (Eq. `BivForCl03`). -/
noncomputable def logBiv03 (A : CliffordAlgebra (realCliffordForm 0 3)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (bivNorm03 A ^ 2)) +
    (Real.pi • ((bivNorm03 A)⁻¹ • bivPart (p := 0) (q := 3) rfl A)) *
      (algebraMap ℝ _ (1 / 2 : ℝ) +
        (c1 : ℝ) • (1 + volI (p := 0) (q := 3) rfl) +
        (c2 : ℝ) • (1 - volI (p := 0) (q := 3) rfl))

/-- Logarithm formula for a parabivector / rotor `a₀ + cA` in `Cl(0, 3)`
(Eq. `ParaVecForCl03`). -/
noncomputable def logRotor03 (A : CliffordAlgebra (realCliffordForm 0 3)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (rotorNorm03 A ^ 2)) +
    ((bivNorm03 A)⁻¹ • bivPart (p := 0) (q := 3) rfl A) *
      (algebraMap ℝ _ (Real.arctan2 (bivNorm03 A) (coeff0 (p := 0) (q := 3) rfl A)) +
        Real.pi • ((c1 : ℝ) • (1 + volI (p := 0) (q := 3) rfl) +
          (c2 : ℝ) • (1 - volI (p := 0) (q := 3) rfl)))

/-- Regularized logarithm formula for a center element `a₀ + a₁₂₃ I` in `Cl(0, 3)`
(Eq. `centerCL03` with `log x` regularizing `log(0₊)`). -/
noncomputable def logCenter03Reg (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1 c2 : ℤ) (u1 u2 U1 U2 : CliffordAlgebra (realCliffordForm 0 3)) (x : ℝ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  let sM := coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A
  let sP := coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A
  let mPart :=
    if 0 < sM then
      (algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log sM) + (Real.pi * (c1 : ℝ)) • U1) *
        (1 - volI (p := 0) (q := 3) rfl)
    else if sM < 0 then
      (algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (-sM)) +
        (Real.pi * ((c1 : ℝ) + 1 / 2)) • u1) * (1 - volI (p := 0) (q := 3) rfl)
    else algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log x) * (1 - volI (p := 0) (q := 3) rfl)
  let pPart :=
    if 0 < sP then
      (algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log sP) + (Real.pi * (c2 : ℝ)) • U2) *
        (1 + volI (p := 0) (q := 3) rfl)
    else if sP < 0 then
      (algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (-sP)) +
        (Real.pi * ((c2 : ℝ) + 1 / 2)) • u2) * (1 + volI (p := 0) (q := 3) rfl)
    else algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log x) * (1 + volI (p := 0) (q := 3) rfl)
  mPart + pPart

/-- Logarithm formula for a non-singular center element `a₀ + a₁₂₃ I` in `Cl(0, 3)`
(Eq. `centerCL03`). -/
noncomputable def logCenter03 (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1 c2 : ℤ) (u1 u2 U1 U2 : CliffordAlgebra (realCliffordForm 0 3)) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  logCenter03Reg A c1 c2 u1 u2 U1 U2 1

theorem logVec03_def (A : CliffordAlgebra (realCliffordForm 0 3)) (c1 c2 : ℤ) :
    logVec03 A c1 c2 =
      algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (vecNorm03 A ^ 2)) +
        (Real.pi • ((vecNorm03 A)⁻¹ • vecPart (p := 0) (q := 3) rfl A)) *
          (algebraMap ℝ _ (1 / 2 : ℝ) +
            (c1 : ℝ) • (1 + volI (p := 0) (q := 3) rfl) +
            (c2 : ℝ) • (1 - volI (p := 0) (q := 3) rfl)) := (rfl)

theorem logParavec03_def (A : CliffordAlgebra (realCliffordForm 0 3)) (c1 c2 : ℤ) :
    logParavec03 A c1 c2 =
      algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (paravecNorm03 A ^ 2)) +
        ((vecNorm03 A)⁻¹ • vecPart (p := 0) (q := 3) rfl A) *
          (algebraMap ℝ _ (Real.arctan2 (vecNorm03 A) (coeff0 (p := 0) (q := 3) rfl A)) +
            Real.pi • ((c1 : ℝ) • (1 + volI (p := 0) (q := 3) rfl) +
              (c2 : ℝ) • (1 - volI (p := 0) (q := 3) rfl))) := (rfl)

theorem logBiv03_def (A : CliffordAlgebra (realCliffordForm 0 3)) (c1 c2 : ℤ) :
    logBiv03 A c1 c2 =
      algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (bivNorm03 A ^ 2)) +
        (Real.pi • ((bivNorm03 A)⁻¹ • bivPart (p := 0) (q := 3) rfl A)) *
          (algebraMap ℝ _ (1 / 2 : ℝ) +
            (c1 : ℝ) • (1 + volI (p := 0) (q := 3) rfl) +
            (c2 : ℝ) • (1 - volI (p := 0) (q := 3) rfl)) := (rfl)

theorem logRotor03_def (A : CliffordAlgebra (realCliffordForm 0 3)) (c1 c2 : ℤ) :
    logRotor03 A c1 c2 =
      algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (rotorNorm03 A ^ 2)) +
        ((bivNorm03 A)⁻¹ • bivPart (p := 0) (q := 3) rfl A) *
          (algebraMap ℝ _ (Real.arctan2 (bivNorm03 A) (coeff0 (p := 0) (q := 3) rfl A)) +
            Real.pi • ((c1 : ℝ) • (1 + volI (p := 0) (q := 3) rfl) +
              (c2 : ℝ) • (1 - volI (p := 0) (q := 3) rfl))) := (rfl)

theorem logCenter03Reg_def (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1 c2 : ℤ) (u1 u2 U1 U2 : CliffordAlgebra (realCliffordForm 0 3)) (x : ℝ) :
    logCenter03Reg A c1 c2 u1 u2 U1 U2 x =
      let sM := coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A
      let sP := coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A
      let mPart :=
        if 0 < sM then
          (algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log sM) + (Real.pi * (c1 : ℝ)) • U1) *
            (1 - volI (p := 0) (q := 3) rfl)
        else if sM < 0 then
          (algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (-sM)) +
            (Real.pi * ((c1 : ℝ) + 1 / 2)) • u1) * (1 - volI (p := 0) (q := 3) rfl)
        else algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log x) * (1 - volI (p := 0) (q := 3) rfl)
      let pPart :=
        if 0 < sP then
          (algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log sP) + (Real.pi * (c2 : ℝ)) • U2) *
            (1 + volI (p := 0) (q := 3) rfl)
        else if sP < 0 then
          (algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (-sP)) +
            (Real.pi * ((c2 : ℝ) + 1 / 2)) • u2) * (1 + volI (p := 0) (q := 3) rfl)
        else algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log x) * (1 + volI (p := 0) (q := 3) rfl)
      mPart + pPart := (rfl)

theorem logCenter03_def (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1 c2 : ℤ) (u1 u2 U1 U2 : CliffordAlgebra (realCliffordForm 0 3)) :
    logCenter03 A c1 c2 u1 u2 U1 U2 = logCenter03Reg A c1 c2 u1 u2 U1 U2 1 := (rfl)

theorem logParavec03_eq_log03Generic {A : CliffordAlgebra (realCliffordForm 0 3)}
    (hb : bivPart (p := 0) (q := 3) rfl A = 0)
    (hi : coeff123 (p := 0) (q := 3) rfl A = 0)
    (c1 c2 : ℤ) :
    logParavec03 A c1 c2 = log03Generic A c1 c2 := by
  obtain ⟨h12, h13, h23⟩ := bivPart_eq_zero_coeffs hb
  have hap : aPlus03 A = vecNorm03 A := by
    rw [aPlus03_def, aPlusSq03_eq, vecNorm03_eq, h12, h13, h23]
    simp only [add_zero, sub_zero]; congr 1; ring
  have ham : aMinus03 A = vecNorm03 A := by
    rw [aMinus03_def, aMinusSq03_eq, vecNorm03_eq, h12, h13, h23]
    simp only [add_zero, sub_zero]; congr 1; ring
  have hnorm : paravecNorm03 A ^ 2 = coeff0 (p := 0) (q := 3) rfl A ^ 2 + vecNorm03 A ^ 2 := by
    rw [paravecNorm03_sq, vecNorm03_sq]; ring
  rw [logParavec03_def, log03Generic_def, log03_A0Plus_def, log03_A0Minus_def,
    log03_A12Plus_def, log03_A12Minus_def, vbvPart_apply]
  simp only [hb, add_zero, hi, hap, ham, hnorm, sub_zero, sub_self, zero_mul,
    smul_add, smul_sub, mul_add, add_mul, mul_sub, sub_mul]
  simp only [(commute_volI rfl (vecPart (p := 0) (q := 3) rfl A)).eq,
    Algebra.algebraMap_eq_smul_one, smul_smul, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm]
  module

theorem exp_logParavec03 {A : CliffordAlgebra (realCliffordForm 0 3)}
    (hb : bivPart (p := 0) (q := 3) rfl A = 0)
    (hi : coeff123 (p := 0) (q := 3) rfl A = 0) (hv : vecNorm03 A ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (logParavec03 A c1 c2) = A := by
  obtain ⟨h12, h13, h23⟩ := bivPart_eq_zero_coeffs hb
  have hap : aPlus03 A ≠ 0 := by
    rw [aPlus03_def, aPlusSq03_eq, h12, h13, h23]
    simpa [vecNorm03_eq, add_comm, add_left_comm, add_assoc] using hv
  have ham : aMinus03 A ≠ 0 := by
    rw [aMinus03_def, aMinusSq03_eq, h12, h13, h23]
    simpa [vecNorm03_eq, add_comm, add_left_comm, add_assoc] using hv
  rw [logParavec03_eq_log03Generic hb hi c1 c2, theoremCl03_generic A hap ham c1 c2]

theorem logVec03_eq_logParavec03 {A : CliffordAlgebra (realCliffordForm 0 3)}
    (h0 : coeff0 (p := 0) (q := 3) rfl A = 0) (hv : vecNorm03 A ≠ 0) (c1 c2 : ℤ) :
    logVec03 A c1 c2 = logParavec03 A c1 c2 := by
  have hvpos : 0 < vecNorm03 A := lt_of_le_of_ne (vecNorm03_nonneg A) (Ne.symm hv)
  have hnorm : paravecNorm03 A ^ 2 = vecNorm03 A ^ 2 := by
    rw [paravecNorm03_sq, vecNorm03_sq, h0]; ring
  rw [logVec03_def, logParavec03_def, h0, hnorm, arctan2_of_zero_of_pos hvpos]
  simp only [Algebra.algebraMap_eq_smul_one, smul_add, smul_mul_assoc, mul_smul_comm,
    mul_add, mul_one, smul_smul]
  module

theorem exp_logVec03 {A : CliffordAlgebra (realCliffordForm 0 3)}
    (h0 : coeff0 (p := 0) (q := 3) rfl A = 0)
    (hb : bivPart (p := 0) (q := 3) rfl A = 0)
    (hi : coeff123 (p := 0) (q := 3) rfl A = 0) (hv : vecNorm03 A ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (logVec03 A c1 c2) = A := by
  rw [logVec03_eq_logParavec03 h0 hv c1 c2, exp_logParavec03 hb hi hv c1 c2]

theorem logRotor03_eq_log03Generic {A : CliffordAlgebra (realCliffordForm 0 3)}
    (hv : vecPart (p := 0) (q := 3) rfl A = 0)
    (hi : coeff123 (p := 0) (q := 3) rfl A = 0)
    (c1 c2 : ℤ) :
    logRotor03 A c1 c2 = log03Generic A c1 c2 := by
  obtain ⟨h1, h2, h3⟩ := vecPart_eq_zero_coeffs hv
  have hap : aPlus03 A = bivNorm03 A := by
    rw [aPlus03_def, aPlusSq03_eq, bivNorm03_eq, h1, h2, h3]
    simp only [zero_sub, zero_add, neg_sq]
  have ham : aMinus03 A = bivNorm03 A := by
    rw [aMinus03_def, aMinusSq03_eq, bivNorm03_eq, h1, h2, h3]
    simp only [zero_sub, zero_add, neg_sq]
  have hnorm : rotorNorm03 A ^ 2 = coeff0 (p := 0) (q := 3) rfl A ^ 2 + bivNorm03 A ^ 2 := by
    rw [rotorNorm03_sq, bivNorm03_sq]; ring
  rw [logRotor03_def, log03Generic_def, log03_A0Plus_def, log03_A0Minus_def,
    log03_A12Plus_def, log03_A12Minus_def, vbvPart_apply]
  simp only [hv, zero_add, hi, hap, ham, hnorm, add_zero, sub_zero, sub_self, zero_mul,
    smul_add, smul_sub, mul_add, add_mul, mul_sub, sub_mul]
  simp only [(commute_volI rfl (bivPart (p := 0) (q := 3) rfl A)).eq,
    Algebra.algebraMap_eq_smul_one, smul_smul, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm]
  module

theorem exp_logRotor03 {A : CliffordAlgebra (realCliffordForm 0 3)}
    (hv : vecPart (p := 0) (q := 3) rfl A = 0)
    (hi : coeff123 (p := 0) (q := 3) rfl A = 0) (hb : bivNorm03 A ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (logRotor03 A c1 c2) = A := by
  obtain ⟨h1, h2, h3⟩ := vecPart_eq_zero_coeffs hv
  have hap : aPlus03 A ≠ 0 := by
    rw [aPlus03_def, aPlusSq03_eq, h1, h2, h3]
    simpa [bivNorm03_eq, zero_sub, zero_add, neg_sq, add_comm, add_left_comm, add_assoc] using hb
  have ham : aMinus03 A ≠ 0 := by
    rw [aMinus03_def, aMinusSq03_eq, h1, h2, h3]
    simpa [bivNorm03_eq, zero_sub, zero_add, neg_sq, add_comm, add_left_comm, add_assoc] using hb
  rw [logRotor03_eq_log03Generic hv hi c1 c2, theoremCl03_generic A hap ham c1 c2]

theorem logBiv03_eq_logRotor03 {A : CliffordAlgebra (realCliffordForm 0 3)}
    (h0 : coeff0 (p := 0) (q := 3) rfl A = 0) (hb : bivNorm03 A ≠ 0) (c1 c2 : ℤ) :
    logBiv03 A c1 c2 = logRotor03 A c1 c2 := by
  have hbpos : 0 < bivNorm03 A := lt_of_le_of_ne (bivNorm03_nonneg A) (Ne.symm hb)
  have hnorm : rotorNorm03 A ^ 2 = bivNorm03 A ^ 2 := by
    rw [rotorNorm03_sq, bivNorm03_sq, h0]; ring
  rw [logBiv03_def, logRotor03_def, h0, hnorm, arctan2_of_zero_of_pos hbpos]
  simp only [Algebra.algebraMap_eq_smul_one, smul_add, smul_mul_assoc, mul_smul_comm,
    mul_add, mul_one, smul_smul]
  module

theorem exp_logBiv03 {A : CliffordAlgebra (realCliffordForm 0 3)}
    (h0 : coeff0 (p := 0) (q := 3) rfl A = 0)
    (hv : vecPart (p := 0) (q := 3) rfl A = 0)
    (hi : coeff123 (p := 0) (q := 3) rfl A = 0) (hb : bivNorm03 A ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (logBiv03 A c1 c2) = A := by
  rw [logBiv03_eq_logRotor03 h0 hb c1 c2, exp_logRotor03 hv hi hb c1 c2]

theorem logCenter03Reg_eq_log03Reg {A : CliffordAlgebra (realCliffordForm 0 3)}
    (hvbv : vbvPart (p := 0) (q := 3) rfl A = 0)
    (c1 c2 : ℤ) (u1 u2 U1 U2 : CliffordAlgebra (realCliffordForm 0 3)) (x : ℝ) :
    logCenter03Reg A c1 c2 u1 u2 U1 U2 x = log03Reg A 0 0 c2 c1 u2 u1 U2 U1 x := by
  have hap : aPlus03 A = 0 := (aPlus03_eq_zero_iff A).mpr (by rw [hvbv, mul_zero])
  have ham : aMinus03 A = 0 := (aMinus03_eq_zero_iff A).mpr (by rw [hvbv, mul_zero])
  rw [logCenter03Reg_def, log03Reg_def, log03Reg_A0Plus_def, log03Reg_A0Minus_def,
    log03Full_A12Plus_def, log03Full_A12Minus_def]
  dsimp only
  simp only [hap, ham, hvbv, mul_zero, smul_zero, ne_eq, not_true_eq_false, ↓reduceIte]
  split_ifs <;>
  · simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      Algebra.algebraMap_eq_smul_one, smul_add, smul_sub, smul_smul, smul_mul_assoc]
    module

theorem exp_logCenter03 {A : CliffordAlgebra (realCliffordForm 0 3)}
    (hvbv : vbvPart (p := 0) (q := 3) rfl A = 0)
    (hm : coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A ≠ 0)
    (hp : coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A ≠ 0)
    (c1 c2 : ℤ) {u1 u2 U1 U2 : CliffordAlgebra (realCliffordForm 0 3)}
    (hu1 : u1 * u1 = -1) (hu2 : u2 * u2 = -1) (hU1 : U1 * U1 = -1) (hU2 : U2 * U2 = -1) :
    NormedSpace.exp (logCenter03 A c1 c2 u1 u2 U1 U2) = A := by
  have hdet : detCoeff (p := 0) (q := 3) rfl A ≠ 0 := by
    rw [cl03_detCoeff_eq_factorized]
    have h1 : aMinus03 A ^ 2 + (coeff0 rfl A - coeff123 rfl A) ^ 2 ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hm))
    have h2 : aPlus03 A ^ 2 + (coeff0 rfl A + coeff123 rfl A) ^ 2 ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hp))
    exact mul_ne_zero h1 h2
  rw [logCenter03_def, logCenter03Reg_eq_log03Reg hvbv, ← log03Full_def]
  exact theoremCl03_full A hdet 0 0 c2 c1 hu2 hu1 hU2 hU1

theorem tendsto_logCenter03Reg {A : CliffordAlgebra (realCliffordForm 0 3)}
    (hvbv : vbvPart (p := 0) (q := 3) rfl A = 0)
    (c1 c2 : ℤ) {u1 u2 U1 U2 : CliffordAlgebra (realCliffordForm 0 3)}
    (hu1 : u1 * u1 = -1) (hu2 : u2 * u2 = -1) (hU1 : U1 * U1 = -1) (hU2 : U2 * U2 = -1) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp (logCenter03Reg A c1 c2 u1 u2 U1 U2 x))
      (𝓝[>] 0) (𝓝 A) := by
  simp_rw [logCenter03Reg_eq_log03Reg hvbv]
  exact tendsto_log03Reg A 0 0 c2 c1 hu2 hu1 hU2 hU1

end IndividualCl03

/-! ### Worked Examples 2–6 (`logarithm3D.tex:667-789`) -/

section ExamplesCl03

/-- **Example 2** (`logarithm3D.tex:667-691`): `A = 9/10 - (1/3) e₃` and `A' = -9/10 - (1/3) e₃`
in `Cl(0, 3)`. -/
theorem example2_cl03 :
    let A : CliffordAlgebra (realCliffordForm 0 3) :=
      algebraMap ℝ _ (9 / 10 : ℝ) - (1 / 3 : ℝ) • e3 (p := 0) (q := 3) rfl
    let A' : CliffordAlgebra (realCliffordForm 0 3) :=
      algebraMap ℝ _ (-(9 / 10 : ℝ)) - (1 / 3 : ℝ) • e3 (p := 0) (q := 3) rfl
    aPlus03 A = 1 / 3 ∧ aMinus03 A = 1 / 3 ∧
      log03Generic A 0 0 =
        algebraMap ℝ _ (-(1 / 2 : ℝ) * Real.log (900 / 829)) -
          Real.arctan (10 / 27) • e3 (p := 0) (q := 3) rfl ∧
      NormedSpace.exp (log03Generic A 0 0) = A ∧
      aPlus03 A' = 1 / 3 ∧ aMinus03 A' = 1 / 3 ∧
      log03Generic A' 0 0 =
        algebraMap ℝ _ (-(1 / 2 : ℝ) * Real.log (900 / 829)) +
          (Real.arctan (10 / 27) - Real.pi) • e3 (p := 0) (q := 3) rfl ∧
      NormedSpace.exp (log03Generic A' 0 0) = A' := by
  intro A A'
  have hA : A = ofCoeffs rfl (9 / 10) 0 0 (-(1 / 3)) 0 0 0 0 := by
    simp [A, ofCoeffs_def, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  have hA' : A' = ofCoeffs rfl (-(9 / 10)) 0 0 (-(1 / 3)) 0 0 0 0 := by
    simp [A', ofCoeffs_def, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  have hapA : aPlus03 A = 1 / 3 := by
    rw [aPlus03_def, aPlusSq03_eq, hA]
    simp only [coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    rw [show (-(1 / 3 : ℝ) - 0) ^ 2 + (0 + 0) ^ 2 + (0 - 0) ^ 2 = (1 / 3 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hamA : aMinus03 A = 1 / 3 := by
    rw [aMinus03_def, aMinusSq03_eq, hA]
    simp only [coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    rw [show (-(1 / 3 : ℝ) + 0) ^ 2 + (0 - 0) ^ 2 + (0 + 0) ^ 2 = (1 / 3 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hapA' : aPlus03 A' = 1 / 3 := by
    rw [aPlus03_def, aPlusSq03_eq, hA']
    simp only [coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    rw [show (-(1 / 3 : ℝ) - 0) ^ 2 + (0 + 0) ^ 2 + (0 - 0) ^ 2 = (1 / 3 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hamA' : aMinus03 A' = 1 / 3 := by
    rw [aMinus03_def, aMinusSq03_eq, hA']
    simp only [coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    rw [show (-(1 / 3 : ℝ) + 0) ^ 2 + (0 - 0) ^ 2 + (0 + 0) ^ 2 = (1 / 3 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hlog_val : Real.log ((9 / 10 : ℝ) ^ 2 + (1 / 3 : ℝ) ^ 2) = -Real.log (900 / 829) := by
    rw [show (9 / 10 : ℝ) ^ 2 + (1 / 3 : ℝ) ^ 2 = (900 / 829 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hat_pos : Real.arctan2 (1 / 3 : ℝ) (9 / 10) = Real.arctan (10 / 27) := by
    rw [Real.arctan2_of_pos (by norm_num), show (1 / 3 : ℝ) / (9 / 10) = 10 / 27 by norm_num]
  have hat_neg : Real.arctan2 (1 / 3 : ℝ) (-(9 / 10)) = Real.pi - Real.arctan (10 / 27) := by
    rw [arctan2_of_neg_of_nonneg (by norm_num) (by norm_num),
      show (1 / 3 : ℝ) / -(9 / 10) = -(10 / 27) by norm_num, Real.arctan_neg]; ring
  have hlogA : log03Generic A 0 0 =
      algebraMap ℝ _ (-(1 / 2 : ℝ) * Real.log (900 / 829)) -
        Real.arctan (10 / 27) • e3 (p := 0) (q := 3) rfl := by
    apply cl03EquivQuatProd.injective
    rw [log03Generic_def, log03_A0Plus_def, log03_A0Minus_def, log03_A12Plus_def,
      log03_A12Minus_def, hapA, hamA, hA]
    simp only [coeff0_ofCoeffs, coeff123_ofCoeffs, Int.cast_zero, mul_zero, add_zero, sub_zero,
      hlog_val, hat_pos, vbvPart_ofCoeffs]
    simp only [map_sub, map_add, map_mul, map_smul, Algebra.algebraMap_eq_smul_one, map_one,
      cl03EquivQuatProd_volI, cl03EquivQuatProd_e3]
    ext <;> simp <;> ring
  have hlogA' : log03Generic A' 0 0 =
      algebraMap ℝ _ (-(1 / 2 : ℝ) * Real.log (900 / 829)) +
        (Real.arctan (10 / 27) - Real.pi) • e3 (p := 0) (q := 3) rfl := by
    apply cl03EquivQuatProd.injective
    rw [log03Generic_def, log03_A0Plus_def, log03_A0Minus_def, log03_A12Plus_def,
      log03_A12Minus_def, hapA', hamA', hA']
    simp only [coeff0_ofCoeffs, coeff123_ofCoeffs, Int.cast_zero, mul_zero, add_zero, sub_zero,
      show (-(9 / 10 : ℝ)) ^ 2 + (1 / 3 : ℝ) ^ 2 = (9 / 10 : ℝ) ^ 2 + (1 / 3 : ℝ) ^ 2 by ring,
      hlog_val, hat_neg, vbvPart_ofCoeffs]
    simp only [map_sub, map_add, map_mul, map_smul, Algebra.algebraMap_eq_smul_one, map_one,
      cl03EquivQuatProd_volI, cl03EquivQuatProd_e3]
    ext <;> simp <;> ring
  refine ⟨hapA, hamA, hlogA,
    theoremCl03_generic A (by rw [hapA]; norm_num) (by rw [hamA]; norm_num) 0 0,
    hapA', hamA', hlogA',
    theoremCl03_generic A' (by rw [hapA']; norm_num) (by rw [hamA']; norm_num) 0 0⟩

/-- **Example 3** (`logarithm3D.tex:693-713`): generic `Cl(0, 3)` multivector
`A = -8 - 6 e₂ - 9 e₃ + 5 e₁₂ - 5 e₁₃ + 6 e₂₃ - 4 I`. -/
theorem example3_cl03 (c1p c1m : ℤ) :
    let A : CliffordAlgebra (realCliffordForm 0 3) := ofCoeffs rfl (-8) 0 (-6) (-9) 5 (-5) 6 (-4)
    aMinus03 A = Real.sqrt 53 ∧ aPlus03 A = Real.sqrt 353 ∧
      log03_A0Plus A = algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log 497) ∧
      log03_A0Minus A = algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log 69) ∧
      log03_A12Plus A c1p =
        ((Real.pi - Real.arctan (Real.sqrt 353 / 12) + 2 * Real.pi * (c1p : ℝ)) /
          Real.sqrt 353) •
          ((1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A) ∧
      log03_A12Minus A c1m =
        ((Real.pi - Real.arctan (Real.sqrt 53 / 4) + 2 * Real.pi * (c1m : ℝ)) /
          Real.sqrt 53) •
          ((1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A) ∧
      NormedSpace.exp (log03Generic A c1p c1m) = A := by
  intro A
  have ham : aMinus03 A = Real.sqrt 53 := by
    rw [aMinus03_def, aMinusSq03_eq]
    simp only [A, coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    norm_num
  have hap : aPlus03 A = Real.sqrt 353 := by
    rw [aPlus03_def, aPlusSq03_eq]
    simp only [A, coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    norm_num
  have ha0p : log03_A0Plus A = algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log 497) := by
    rw [log03_A0Plus_def, hap]
    simp only [A, coeff0_ofCoeffs, coeff123_ofCoeffs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 353)]
    norm_num
  have ha0m : log03_A0Minus A = algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log 69) := by
    rw [log03_A0Minus_def, ham]
    simp only [A, coeff0_ofCoeffs, coeff123_ofCoeffs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 53)]
    norm_num
  have ha12p : log03_A12Plus A c1p =
      ((Real.pi - Real.arctan (Real.sqrt 353 / 12) + 2 * Real.pi * (c1p : ℝ)) /
        Real.sqrt 353) •
        ((1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [log03_A12Plus_def, hap]
    simp only [A, coeff0_ofCoeffs, coeff123_ofCoeffs]
    rw [show (-8 : ℝ) + -4 = -12 by norm_num,
      arctan2_of_neg_of_nonneg (by norm_num) (Real.sqrt_nonneg _),
      show Real.sqrt 353 / -12 = -(Real.sqrt 353 / 12) by ring, Real.arctan_neg]
    congr 1; ring
  have ha12m : log03_A12Minus A c1m =
      ((Real.pi - Real.arctan (Real.sqrt 53 / 4) + 2 * Real.pi * (c1m : ℝ)) /
        Real.sqrt 53) •
        ((1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [log03_A12Minus_def, ham]
    simp only [A, coeff0_ofCoeffs, coeff123_ofCoeffs]
    rw [show (-8 : ℝ) - -4 = -4 by norm_num,
      arctan2_of_neg_of_nonneg (by norm_num) (Real.sqrt_nonneg _),
      show Real.sqrt 53 / -4 = -(Real.sqrt 53 / 4) by ring, Real.arctan_neg]
    congr 1; ring
  exact ⟨ham, hap, ha0p, ha0m, ha12p, ha12m,
    theoremCl03_generic A (by rw [hap]; positivity) (by rw [ham]; positivity) c1p c1m⟩

/-- **Example 4** (`logarithm3D.tex:716-735`): special case `a₊ = 0`, `a₀ + a₁₂₃ > 0`. -/
theorem example4_cl03 (c1p c1m c2p c2m : ℤ) {uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)}
    (huP : uP * uP = -1) (huM : uM * uM = -1) (hUP : UP * UP = -1) (hUM : UM * UM = -1) :
    let A : CliffordAlgebra (realCliffordForm 0 3) := ofCoeffs rfl 1 3 (-2) 1 1 2 3 7
    aPlus03 A = 0 ∧ aMinus03 A = 2 * Real.sqrt 14 ∧
      coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 8 ∧
      coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = -6 ∧
      log03Full A c1p c1m c2p c2m uP uM UP UM =
        (1 / 28 : ℝ) •
          (7 • (algebraMap ℝ _ (Real.log 5888) -
              Real.log (23 / 16) • volI (p := 0) (q := 3) rfl) +
            Real.sqrt 14 • (((2 * (c1m : ℝ) + 1) * Real.pi - Real.arctan (Real.sqrt 14 / 3)) •
              vbvPart (p := 0) (q := 3) rfl A)) +
          (1 + volI (p := 0) (q := 3) rfl) * ((Real.pi * (c2p : ℝ)) • UP) ∧
      NormedSpace.exp (log03Full A c1p c1m c2p c2m uP uM UP UM) = A := by
  intro A
  have hap : aPlus03 A = 0 := by
    rw [aPlus03_def, aPlusSq03_eq]
    simp only [A, coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    norm_num
  have ham : aMinus03 A = 2 * Real.sqrt 14 := by
    rw [aMinus03_def, aMinusSq03_eq]
    simp only [A, coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    rw [show (1 + 1 : ℝ) ^ 2 + (-2 - 2) ^ 2 + (3 + 3) ^ 2 = 2 ^ 2 * 14 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsP : coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 8 := by
    simp only [A, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have hsM : coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = -6 := by
    simp only [A, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have h1Ip : (1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A = 0 :=
    (aPlus03_eq_zero_iff A).mp hap
  have h1Im : (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
      (2 : ℝ) • vbvPart (p := 0) (q := 3) rfl A := by
    have hsum : (1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A +
        (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
        (2 : ℝ) • vbvPart (p := 0) (q := 3) rfl A := by
      rw [← add_mul, show (1 + volI rfl + (1 - volI rfl)) =
        (2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3)) by
          rw [two_smul]; abel, smul_mul_assoc, one_mul]
    rw [h1Ip] at hsum
    simp only [zero_add] at hsum
    exact hsum
  have hlog_eq : log03Full A c1p c1m c2p c2m uP uM UP UM =
      (1 / 28 : ℝ) •
        (7 • (algebraMap ℝ _ (Real.log 5888) -
            Real.log (23 / 16) • volI (p := 0) (q := 3) rfl) +
          Real.sqrt 14 • (((2 * (c1m : ℝ) + 1) * Real.pi - Real.arctan (Real.sqrt 14 / 3)) •
            vbvPart (p := 0) (q := 3) rfl A)) +
        (1 + volI (p := 0) (q := 3) rfl) * ((Real.pi * (c2p : ℝ)) • UP) := by
    have hdet' : Real.log 5888 = 2 * Real.log 8 + Real.log 92 := by
      rw [show (5888 : ℝ) = 8 ^ 2 * 92 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hlog_div : Real.log (23 / 16 : ℝ) = Real.log 92 - 2 * Real.log 8 := by
      rw [show (23 / 16 : ℝ) = 92 / 8 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have ham_ne : aMinus03 A ≠ 0 := by rw [ham]; positivity
    have hat : Real.arctan2 (aMinus03 A) (-6) = Real.pi - Real.arctan (Real.sqrt 14 / 3) := by
      rw [ham, arctan2_of_neg_of_nonneg (by norm_num) (by positivity),
        show 2 * Real.sqrt 14 / -6 = -(Real.sqrt 14 / 3) by ring, Real.arctan_neg]; ring
    rw [log03Full_def, log03Reg_def, log03Reg_A0Plus_def, log03Reg_A0Minus_def,
      log03Full_A12Plus_def, log03Full_A12Minus_def]
    dsimp only
    simp only [hap, hsP, ham_ne, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      show (0 : ℝ) < 8 by norm_num, log03_A0Minus_def, log03_A12Minus_def, hsM, h1Ip, h1Im,
      smul_zero, add_zero]
    rw [hat, ham, show (-6 : ℝ) ^ 2 + (2 * Real.sqrt 14) ^ 2 = 92 by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    have hrt : (1 / 2 : ℝ) *
        ((Real.pi - Real.arctan (Real.sqrt 14 / 3) + 2 * Real.pi * (c1m : ℝ)) /
          (2 * Real.sqrt 14) * 2) =
        (1 / 28 : ℝ) * (Real.sqrt 14 *
          ((2 * (c1m : ℝ) + 1) * Real.pi - Real.arctan (Real.sqrt 14 / 3))) := by
      field_simp [show Real.sqrt 14 ≠ 0 by positivity]
      rw [Real.sq_sqrt (by norm_num)]; ring
    have h7 : ∀ x : CliffordAlgebra (realCliffordForm 0 3), (7 : ℕ) • x = (7 : ℝ) • x := by
      intro x; simp only [Algebra.smul_def]; norm_cast
    simp only [add_mul, sub_mul, mul_add, smul_add, smul_sub, Algebra.algebraMap_eq_smul_one,
      smul_smul, mul_smul_comm, smul_mul_assoc, one_mul, (commute_volI rfl UP).eq,
      h7, hdet', hlog_div]
    rw [hrt]
    module
  have hdet : detCoeff (p := 0) (q := 3) rfl A ≠ 0 := by
    rw [cl03_detCoeff_eq_factorized, hap, ham, hsP, hsM]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
  exact ⟨hap, ham, hsP, hsM, hlog_eq, theoremCl03_full A hdet c1p c1m c2p c2m huP huM hUP hUM⟩

/-- **Example 5** (`logarithm3D.tex:739-754`): special case `a₋ = 0`, `a₀ - a₁₂₃ < 0`
(with `a₀ + a₁₂₃ = 8`, correcting the `9` typo on line 743). -/
theorem example5_cl03 (c1p c1m c2p c2m : ℤ) {uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)}
    (huP : uP * uP = -1) (huM : uM * uM = -1) (hUP : UP * UP = -1) (hUM : UM * UM = -1) :
    let A : CliffordAlgebra (realCliffordForm 0 3) := ofCoeffs rfl 1 (-3) 2 (-1) 1 2 3 7
    aMinus03 A = 0 ∧ aPlus03 A = 2 * Real.sqrt 14 ∧
      coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 8 ∧
      coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = -6 ∧
      log03Reg_A0Minus A c2m uM UM 1 =
        algebraMap ℝ _ (Real.log 6) + (Real.pi + 2 * Real.pi * (c2m : ℝ)) • uM ∧
      log03Reg_A0Plus A c2p uP UP 1 = algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log 120) ∧
      log03Full_A12Plus A c1p =
        ((Real.arctan (Real.sqrt (7 / 2) / 2) + 2 * Real.pi * (c1p : ℝ)) /
          (2 * Real.sqrt 14)) •
          ((1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A) ∧
      log03Full_A12Minus A c1m = 0 ∧
      NormedSpace.exp (log03Full A c1p c1m c2p c2m uP uM UP UM) = A := by
  intro A
  have ham : aMinus03 A = 0 := by
    rw [aMinus03_def, aMinusSq03_eq]
    simp only [A, coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    norm_num
  have hap : aPlus03 A = 2 * Real.sqrt 14 := by
    rw [aPlus03_def, aPlusSq03_eq]
    simp only [A, coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    rw [show (-1 - 1 : ℝ) ^ 2 + (2 + 2) ^ 2 + (-3 - 3) ^ 2 = 2 ^ 2 * 14 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsP : coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 8 := by
    simp only [A, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have hsM : coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = -6 := by
    simp only [A, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have hap_ne : aPlus03 A ≠ 0 := by rw [hap]; positivity
  have ha0m : log03Reg_A0Minus A c2m uM UM 1 =
      algebraMap ℝ _ (Real.log 6) + (Real.pi + 2 * Real.pi * (c2m : ℝ)) • uM := by
    rw [log03Reg_A0Minus_def]; dsimp only
    simp only [ham, hsM, ne_eq, not_true_eq_false, ↓reduceIte,
      show ¬ ((0 : ℝ) < -6) by norm_num, show (-6 : ℝ) < 0 by norm_num]
    norm_num
  have ha0p : log03Reg_A0Plus A c2p uP UP 1 = algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log 120) := by
    rw [log03Reg_A0Plus_def]; dsimp only
    split_ifs
    rw [log03_A0Plus_def, hsP, hap]
    rw [show (8 : ℝ) ^ 2 + (2 * Real.sqrt 14) ^ 2 = 120 by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  have ha12p : log03Full_A12Plus A c1p =
      ((Real.arctan (Real.sqrt (7 / 2) / 2) + 2 * Real.pi * (c1p : ℝ)) /
        (2 * Real.sqrt 14)) •
        ((1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [log03Full_A12Plus_def]; dsimp only
    split_ifs
    rw [log03_A12Plus_def, hsP, hap, Real.arctan2_of_pos (by norm_num)]
    have hsq : 2 * Real.sqrt 14 / 8 = Real.sqrt (7 / 2) / 2 := by
      have hpos : 0 ≤ Real.sqrt (7 / 2) / 2 := by positivity
      rw [← Real.sqrt_sq hpos,
        show (Real.sqrt (7 / 2) / 2) ^ 2 = (2 * Real.sqrt 14 / 8) ^ 2 by
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt (by norm_num)]
          norm_num,
        Real.sqrt_sq (by positivity)]
    rw [hsq]
  have ha12m : log03Full_A12Minus A c1m = 0 := by
    rw [log03Full_A12Minus_def]; dsimp only
    have h1Im : (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A = 0 :=
      (aMinus03_eq_zero_iff A).mp ham
    simp only [ham, hsM, ne_eq, not_true_eq_false, ↓reduceIte,
      show ¬ ((0 : ℝ) < -6) by norm_num, show (-6 : ℝ) < 0 by norm_num, h1Im, smul_zero]
  have hdet : detCoeff (p := 0) (q := 3) rfl A ≠ 0 := by
    rw [cl03_detCoeff_eq_factorized, hap, ham, hsP, hsM]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
  exact ⟨ham, hap, hsP, hsM, ha0m, ha0p, ha12p, ha12m,
    theoremCl03_full A hdet c1p c1m c2p c2m huP huM hUP hUM⟩

/-- **Example 6** (`logarithm3D.tex:757-789`): singular multivector `a₊ = 0`, `a₀ + a₁₂₃ = 0`
with `log(0₊)` regularization, exact exponential Eq. `(782)`, and `0⁺` convergence. -/
theorem example6_cl03 (c1p c1m c2p c2m : ℤ)
    {uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)} :
    let A : CliffordAlgebra (realCliffordForm 0 3) := ofCoeffs rfl 1 (-2) (-3) 5 5 3 (-2) (-1)
    aPlus03 A = 0 ∧ coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 0 ∧
      aMinus03 A = 2 * Real.sqrt 38 ∧
      coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = 2 ∧
      (∀ x : ℝ, log03Reg A c1p c1m c2p c2m uP uM UP UM x =
        ((Real.arctan (Real.sqrt 38) + 2 * Real.pi * (c1m : ℝ)) / (2 * Real.sqrt 38)) •
          vbvPart (p := 0) (q := 3) rfl A +
        (1 / 2 : ℝ) • (Real.log x • (1 + volI (p := 0) (q := 3) rfl) +
          ((1 / 2 : ℝ) * Real.log 156) • (1 - volI (p := 0) (q := 3) rfl))) ∧
      (∀ x : ℝ, 0 < x →
        NormedSpace.exp (log03Reg A c1p c1m c2p c2m uP uM UP UM x) =
          algebraMap ℝ _ (x / 2 + 1) + vbvPart (p := 0) (q := 3) rfl A +
            (x / 2 - 1) • volI (p := 0) (q := 3) rfl) ∧
      (uP * uP = -1 → uM * uM = -1 → UP * UP = -1 → UM * UM = -1 →
        Tendsto (fun x : ℝ ↦ NormedSpace.exp (log03Reg A c1p c1m c2p c2m uP uM UP UM x))
          (𝓝[>] 0) (𝓝 A)) := by
  intro A
  have hap : aPlus03 A = 0 := by
    rw [aPlus03_def, aPlusSq03_eq]
    simp only [A, coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    norm_num
  have hsP : coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 0 := by
    simp only [A, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have ham : aMinus03 A = 2 * Real.sqrt 38 := by
    rw [aMinus03_def, aMinusSq03_eq]
    simp only [A, coeff3_ofCoeffs, coeff12_ofCoeffs, coeff2_ofCoeffs, coeff13_ofCoeffs,
      coeff1_ofCoeffs, coeff23_ofCoeffs]
    rw [show (5 + 5 : ℝ) ^ 2 + (-3 - 3) ^ 2 + (-2 + -2) ^ 2 = 2 ^ 2 * 38 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsM : coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = 2 := by
    simp only [A, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have ham_ne : aMinus03 A ≠ 0 := by rw [ham]; positivity
  have h1Ip : (1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A = 0 :=
    (aPlus03_eq_zero_iff A).mp hap
  have h1Im : (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
      (2 : ℝ) • vbvPart (p := 0) (q := 3) rfl A := by
    have hsum : (1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A +
        (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
        (2 : ℝ) • vbvPart (p := 0) (q := 3) rfl A := by
      rw [← add_mul, show (1 + volI rfl + (1 - volI rfl)) =
        (2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3)) by
          rw [two_smul]; abel, smul_mul_assoc, one_mul]
    rw [h1Ip] at hsum
    simp only [zero_add] at hsum
    exact hsum
  have hreg : ∀ x : ℝ, log03Reg A c1p c1m c2p c2m uP uM UP UM x =
      ((Real.arctan (Real.sqrt 38) + 2 * Real.pi * (c1m : ℝ)) / (2 * Real.sqrt 38)) •
        vbvPart (p := 0) (q := 3) rfl A +
      (1 / 2 : ℝ) • (Real.log x • (1 + volI (p := 0) (q := 3) rfl) +
        ((1 / 2 : ℝ) * Real.log 156) • (1 - volI (p := 0) (q := 3) rfl)) := by
    intro x
    rw [log03Reg_def, log03Reg_A0Plus_def, log03Reg_A0Minus_def, log03Full_A12Plus_def,
      log03Full_A12Minus_def]
    dsimp only
    simp only [hap, hsP, ham_ne, ne_eq, not_true_eq_false, not_false_eq_true, lt_irrefl,
      ↓reduceIte, log03_A0Minus_def, log03_A12Minus_def, hsM, h1Im, add_zero]
    rw [ham, Real.arctan2_of_pos (by norm_num),
      show 2 * Real.sqrt 38 / 2 = Real.sqrt 38 by ring,
      show (2 : ℝ) ^ 2 + (2 * Real.sqrt 38) ^ 2 = 156 by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    simp only [Algebra.algebraMap_eq_smul_one, smul_add, smul_sub, sub_mul, smul_mul_assoc,
      one_mul, smul_smul]
    module
  have hexp_x : ∀ x : ℝ, 0 < x →
      NormedSpace.exp (log03Reg A c1p c1m c2p c2m uP uM UP UM x) =
        algebraMap ℝ _ (x / 2 + 1) + vbvPart (p := 0) (q := 3) rfl A +
          (x / 2 - 1) • volI (p := 0) (q := 3) rfl := by
    intro x hx
    rw [hreg x]
    set θ := Real.arctan (Real.sqrt 38) + 2 * Real.pi * (c1m : ℝ)
    set wM := (2 * Real.sqrt 38)⁻¹ • (pMinus03 * vbvPart (p := 0) (q := 3) rfl A)
    have hwM_mul : pMinus03 * wM = wM := by
      dsimp [wM]; rw [mul_smul_comm, ← mul_assoc, pMinus03_mul_self]
    have hwM_sq : wM * wM = -pMinus03 := by
      dsimp [wM]
      rw [smul_mul_assoc, mul_smul_comm, pMinus03_mul_vbvPart_sq, ham, smul_smul, smul_smul,
        ← neg_one_smul ℝ pMinus03]
      congr 1
      have h38 : Real.sqrt 38 ≠ 0 := by positivity
      field_simp [h38]
    have he1 : e1 (p := 0) (q := 3) rfl * e1 (p := 0) (q := 3) rfl = -1 := by
      rw [e1_sq, sigWeight_of_le rfl (by decide), map_neg, map_one]
    have hwP_mul : pPlus03 * (pPlus03 * e1 (p := 0) (q := 3) rfl) =
        pPlus03 * e1 (p := 0) (q := 3) rfl := by
      rw [← mul_assoc, pPlus03_mul_self]
    have hwP_sq : (pPlus03 * e1 (p := 0) (q := 3) rfl) *
        (pPlus03 * e1 (p := 0) (q := 3) rfl) = -pPlus03 :=
      pPlus03_mul_sq_of_sq_eq_neg_one he1
    have hsplit : (θ / (2 * Real.sqrt 38)) • vbvPart (p := 0) (q := 3) rfl A +
        (1 / 2 : ℝ) • (Real.log x • (1 + volI (p := 0) (q := 3) rfl) +
          ((1 / 2 : ℝ) * Real.log 156) • (1 - volI (p := 0) (q := 3) rfl)) =
        Real.log x • pPlus03 + (0 : ℝ) • (pPlus03 * e1 (p := 0) (q := 3) rfl) +
          (((1 / 2 : ℝ) * Real.log 156) • pMinus03 + θ • wM) := by
      have hvbv : vbvPart (p := 0) (q := 3) rfl A =
          pMinus03 * vbvPart (p := 0) (q := 3) rfl A := by
        rw [pMinus03_def, smul_mul_assoc, h1Im, smul_smul]; norm_num
      dsimp [wM]
      rw [← hvbv, pPlus03_def, pMinus03_def]
      simp only [zero_smul, add_zero, smul_add, smul_sub, smul_smul]
      module
    have hcos : Real.cos θ = 1 / Real.sqrt 39 := by
      have hper : θ = Real.arctan (Real.sqrt 38) + (c1m : ℤ) * (2 * Real.pi) := by
        dsimp [θ]; ring
      rw [hper, Real.cos_add_int_mul_two_pi, Real.cos_arctan,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 38)]
      norm_num
    have hsin : Real.sin θ = Real.sqrt 38 / Real.sqrt 39 := by
      have hper : θ = Real.arctan (Real.sqrt 38) + (c1m : ℤ) * (2 * Real.pi) := by
        dsimp [θ]; ring
      rw [hper, Real.sin_add_int_mul_two_pi, Real.sin_arctan,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 38)]
      norm_num
    have hexp_156 : Real.exp ((1 / 2 : ℝ) * Real.log 156) = 2 * Real.sqrt 39 := by
      rw [show (1 / 2 : ℝ) * Real.log 156 = Real.log (Real.sqrt 156) by
          rw [Real.log_sqrt (by norm_num)]; ring,
        Real.exp_log (by positivity),
        show (156 : ℝ) = 2 ^ 2 * 39 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsplit, exp_cl03_idem_split (Real.log x) 0 ((1 / 2 : ℝ) * Real.log 156) θ
        hwP_mul hwP_sq hwM_mul hwM_sq,
      Real.exp_log hx, Real.cos_zero, Real.sin_zero, hexp_156, hcos, hsin]
    have hvbv' : pMinus03 * vbvPart (p := 0) (q := 3) rfl A =
        vbvPart (p := 0) (q := 3) rfl A := by
      rw [pMinus03_def, smul_mul_assoc, h1Im, smul_smul]; norm_num
    dsimp [wM]
    rw [hvbv', pPlus03_def, pMinus03_def]
    have h39 : Real.sqrt 39 ≠ 0 := by positivity
    have h38 : Real.sqrt 38 ≠ 0 := by positivity
    simp only [mul_one, mul_zero, zero_smul, add_zero, smul_add, smul_sub, smul_smul,
      Algebra.algebraMap_eq_smul_one]
    rw [show (2 * Real.sqrt 39 * (1 / Real.sqrt 39)) * (2 : ℝ)⁻¹ = 1 by field_simp [h39],
      show (2 * Real.sqrt 39 * (Real.sqrt 38 / Real.sqrt 39)) * (2 * Real.sqrt 38)⁻¹ = 1 by
        field_simp [h39, h38]]
    module
  refine ⟨hap, hsP, ham, hsM, hreg, hexp_x, ?_⟩
  intro huP huM hUP hUM
  exact tendsto_log03Reg A c1p c1m c2p c2m huP huM hUP hUM

end ExamplesCl03

end Papers.arxiv_2305_09469

end
