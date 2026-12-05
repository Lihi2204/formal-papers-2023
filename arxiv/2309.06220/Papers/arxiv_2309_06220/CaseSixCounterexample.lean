module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06220.SectionFiveExamples

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Case 6 `(1, 2, 1)` Block-Diagonal Sub-Claim at `p = 3`

Explicit rational model over `ℚ` at `p = 3` satisfying Case 6 (`caseTable 5`, admissible for
`caseWeights8 5`) and failing all earlier cases, for which every `(1, 2, 1)` block-diagonal
coordinate change in `GL_4(ℤ_{(3)})` fails to make `v_3(H'_{15}) ≥ 2`, refuting the intermediate
`(1, 2, 1)` sub-claim in Tom Fisher and Mengzhen Liu, *Minimisation of 2-coverings of genus 2
Jacobians* (`arXiv:2309.06220v1`, Section 5, Case 6), proved under standard Lean axioms in
`namespace Papers.«arxiv-2309.06220»`.

## Main declarations

* `case6CounterPoly`, `case6CounterH`, `IsBlockDiag121`
* `case6CounterPoly_natDegree_and_separable`, `isModel_case6CounterH`
* `case6CounterH_caseTable_and_rank`, `case6CounterH_blockDiag121_not_dvd_pi_sq`,
  `case6Counterexample_summary`

## Source correspondence

`main.tex` (`arXiv:2309.06220v1`), Section 5, Case 6 (`w =
(0, 1, 1, 3)`, lines 872–875).

## Formalization notes

In `arXiv:2309.06220v1`, Section 5, Case 6 (lines 872–875), the intermediate sentence claiming that
a `(1, 2, 1)` block-diagonal matrix in `GL_4(𝒪_K)` suffices to achieve `H_{15} ≡ 0 (mod π^2)` does
not hold in general: at `K = ℚ` and `p = 3`, `case6CounterH` is an integral model of the smooth
genus-`2` curve `y^2 = case6CounterPoly(x)` belonging to Case 6 (and no earlier case) with
`rank Hbar = 4`, yet every `(1, 2, 1)` block-diagonal `P ∈ GL_4(ℤ_{(3)})` leaves `v_3(H'_{15}) = 1`
(`case6CounterH_blockDiag121_not_dvd_pi_sq`). See `## Formalization Notes` in
`Papers/arxiv-2309.06220/README.md`.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix Polynomial Papers.arxiv_2309_06220

/-! ### 1. Curve Polynomial, Integral Quadratic Form, and Block-Diagonal Predicate -/

section Case6Counterexample

/-- Genus-`2` curve polynomial `f(x) = x^6 - 306 x^4 + 81 x^2 - 2916` over `ℚ` for the Case 6
counterexample at `p = 3`. -/
noncomputable def case6CounterPoly : ℚ[X] :=
  Polynomial.X ^ 6 - 306 * Polynomial.X ^ 4 + 81 * Polynomial.X ^ 2 - 2916

/-- Definitional equation for `case6CounterPoly`. -/
theorem case6CounterPoly_def :
    case6CounterPoly =
      Polynomial.X ^ 6 - 306 * Polynomial.X ^ 4 + 81 * Polynomial.X ^ 2 - 2916 := by
  rfl

/-- Degree-`6` coefficient of `case6CounterPoly` equals `1`. -/
@[simp] theorem coeff_six_case6CounterPoly : case6CounterPoly.coeff 6 = 1 := by
  rw [case6CounterPoly_def]
  norm_num [Polynomial.coeff_X_pow]

private def case6CounterIntMat : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of
    ![ ![81, 0, 0, 0, 3, 0],
       ![0, 0, 0, 0, 0, 3],
       ![0, 0, 0, 0, 1, 0],
       ![0, 0, 0, 1, 0, 0],
       ![3, 0, 1, 0, 0, 0],
       ![0, 3, 0, 0, 0, 1] ]

/-- Integral quadratic form `81 z_{12}^2 + 3 z_{12} z_{24} + 3 z_{13} z_{34} + z_{23} z_{24} +
z_{14}^2 + z_{34}^2` over `RatLoc 3`. -/
noncomputable def case6CounterH : QuadraticForm (RatLoc 3) (Fin 6 → RatLoc 3) :=
  quadOfUpper (case6CounterIntMat.map (algebraMap ℤ (RatLoc 3)))

/-- Definitional equation for `case6CounterH`. -/
theorem case6CounterH_def :
    case6CounterH = quadOfUpper (
      (Matrix.of
        ![ ![81, 0, 0, 0, 3, 0],
           ![0, 0, 0, 0, 0, 3],
           ![0, 0, 0, 0, 1, 0],
           ![0, 0, 0, 1, 0, 0],
           ![3, 0, 1, 0, 0, 0],
           ![0, 3, 0, 0, 0, 1] ] :
        Matrix (Fin 6) (Fin 6) ℤ).map (algebraMap ℤ (RatLoc 3))) := by
  rfl

/-- Pointwise evaluation of `case6CounterH`. -/
@[simp] theorem case6CounterH_apply (z : Fin 6 → RatLoc 3) :
    case6CounterH z =
      81 * z 0 ^ 2 + 3 * z 0 * z 4 + 3 * z 1 * z 5 + z 2 * z 4 + z 3 ^ 2 + z 5 ^ 2 := by
  rw [case6CounterH, quadOfUpper_matrix_apply]
  simp only [case6CounterIntMat, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, eq_intCast]
  norm_num
  ring

/-- Predicate asserting that a `4 × 4` matrix has `(1, 2, 1)` block-diagonal shape. -/
def IsBlockDiag121 {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧
  M 1 0 = 0 ∧ M 1 3 = 0 ∧
  M 2 0 = 0 ∧ M 2 3 = 0 ∧
  M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0

/-- Definitional characterization of `IsBlockDiag121`. -/
theorem isBlockDiag121_def {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsBlockDiag121 M ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧
      M 1 0 = 0 ∧ M 1 3 = 0 ∧
      M 2 0 = 0 ∧ M 2 3 = 0 ∧
      M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 := by
  rfl

/-- Simplification characterization of `IsBlockDiag121`. -/
@[simp] theorem isBlockDiag121_iff {R : Type*} [Zero R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsBlockDiag121 M ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧
      M 1 0 = 0 ∧ M 1 3 = 0 ∧
      M 2 0 = 0 ∧ M 2 3 = 0 ∧
      M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 := by
  rfl

/-! ### 2. Smoothness, Rational Model, Case Classification, and Universal Refutation -/

/-- `case6CounterPoly` has degree `6` and is separable over `ℚ`. -/
theorem case6CounterPoly_natDegree_and_separable :
    case6CounterPoly.natDegree = 6 ∧ case6CounterPoly.Separable := by
  refine ⟨?_, ?_⟩
  · refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp))
    rw [case6CounterPoly_def]
    compute_degree!
  · let u : ℚ[X] := 390 * Polynomial.X ^ 4 - 58806 * Polynomial.X ^ 2 - 4223448
    let v : ℚ[X] := -65 * Polynomial.X ^ 5 + 16431 * Polynomial.X ^ 3 + 1053216 * Polynomial.X
    have hderiv : Polynomial.derivative case6CounterPoly =
        6 * Polynomial.X ^ 5 - 1224 * Polynomial.X ^ 3 + 162 * Polynomial.X := by
      rw [case6CounterPoly_def]
      simp only [map_sub, map_add, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
        zero_mul, zero_add, Polynomial.derivative_X_pow]
      norm_num [map_ofNat]
      ring
    refine separable_of_int_bezout (N := 12315574368) (u := u) (v := v) (by norm_num) ?_
    rw [hderiv, case6CounterPoly_def]
    dsimp [u, v]
    norm_num [map_ofNat]
    ring

/-- `(1, mapQuad (algebraMap (RatLoc 3) ℚ) case6CounterH)` is a rational model for
`y^2 = case6CounterPoly(x)`. -/
theorem isModel_case6CounterH :
    IsModel case6CounterPoly 1 (mapQuad (algebraMap (RatLoc 3) ℚ) case6CounterH) := by
  have hsymm : ∀ i j, case6CounterIntMat j i = case6CounterIntMat i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hsymmLoc : ∀ i j,
      case6CounterIntMat.map (algebraMap ℤ (RatLoc 3)) j i =
        case6CounterIntMat.map (algebraMap ℤ (RatLoc 3)) i j := fun i j ↦ by
    simp [Matrix.map_apply, hsymm i j]
  have hmap : mapQuad (algebraMap (RatLoc 3) ℚ) case6CounterH =
      quadOfUpper (case6CounterIntMat.map (Int.castRingHom ℚ)) := by
    rw [quad_ext_iff_coeffUpper_eq]
    ext i j
    have hsymmQ : ∀ a b,
        case6CounterIntMat.map (Int.castRingHom ℚ) b a =
          case6CounterIntMat.map (Int.castRingHom ℚ) a b := fun a b ↦ by
      simp [Matrix.map_apply, hsymm a b]
    rw [coeffUpper_mapQuad, case6CounterH, coeffUpper_quadOfUpper hsymmLoc,
      coeffUpper_quadOfUpper hsymmQ]
    simp [Matrix.map_apply]
  rw [hmap, isModel_iff, coeff_six_case6CounterPoly]
  refine ⟨one_ne_zero, ?_⟩
  have h1 : (1 : ℚˣ) = Units.mk0 ((1 : ℤ) : ℚ) (by norm_num) := Units.ext (by norm_num)
  rw [h1]
  refine modelDetPoly_eq_of_int_hessian 1 (by norm_num) case6CounterIntMat hsymm _
    (by rw [case6CounterPoly_def]; compute_degree!)
    (fun k ↦ -(k ^ 6 - 306 * k ^ 4 + 81 * k ^ 2 - 2916))
    (by decide) fun k ↦ ?_
  rw [case6CounterPoly_def]
  simp only [Units.val_mk0, Int.cast_one, one_pow, inv_one, mul_one, Polynomial.C_1, neg_mul,
    one_mul, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  push_cast
  ring

private noncomputable def ratLoc3ToZMod3 : RatLoc 3 →+* ZMod 3 :=
  IsLocalization.lift (M := (Ideal.span {((3 : ℕ) : ℤ)}).primeCompl)
    (g := Int.castRingHom (ZMod 3)) fun y ↦ by
      rcases y with ⟨m, hm⟩
      have hndvd : ¬ ((3 : ℤ) ∣ m) := by simpa [Ideal.mem_span_singleton] using hm
      have hne : (Int.castRingHom (ZMod 3)) m ≠ 0 := by
        simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hndvd
      exact Ne.isUnit hne

private theorem ratLoc3ToZMod3_piLoc : ratLoc3ToZMod3 (piLoc 3) = 0 := by
  rw [piLoc_def]
  change ratLoc3ToZMod3 (algebraMap ℤ (RatLoc 3) (3 : ℤ)) = 0
  rw [ratLoc3ToZMod3, IsLocalization.lift_eq]
  decide

private theorem isUnit_of_ratLoc3ToZMod3_ne_zero {x : RatLoc 3} (hx : ratLoc3ToZMod3 x ≠ 0) :
    IsUnit x := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← span_piLoc_eq_maximalIdeal 3, Ideal.mem_span_singleton]
  rintro ⟨q, rfl⟩
  exact hx (by rw [map_mul, ratLoc3ToZMod3_piLoc, zero_mul])

/-- `case6CounterH` satisfies Case 6 (`caseTable 5`, admissible for `caseWeights8 5`), fails all
earlier `caseTable c` (`c < 5`, including Cases 4 and 5), and has residue rank `4`. -/
theorem case6CounterH_caseTable_and_rank :
    (∀ i j : Fin 6, (caseTable 5 i j : WithTop ℤ) ≤
      valK (RatLoc 3) (algebraMap (RatLoc 3) ℚ (coeffUpper case6CounterH i j))) ∧
    IsAdmissible (RatLoc 3) ℚ (piLoc 3) (piLoc_ne_zero 3) (caseWeights8 5) case6CounterH ∧
    (∀ c : Fin 8, c < 5 → ¬ ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
      valK (RatLoc 3) (algebraMap (RatLoc 3) ℚ (coeffUpper case6CounterH i j))) ∧
    rankQuad (mapQuad (IsLocalRing.residue (RatLoc 3)) case6CounterH) = 4 := by
  have hsymmLoc : ∀ i j,
      case6CounterIntMat.map (algebraMap ℤ (RatLoc 3)) j i =
        case6CounterIntMat.map (algebraMap ℤ (RatLoc 3)) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [case6CounterIntMat]
  have h81 : valK (RatLoc 3) (81 : ℚ) = 4 := by
    simpa [show (81 : ℚ) = ((3 : ℕ) : ℚ) ^ 4 by norm_num] using
      valK_ratLoc_natCast_prime_pow 3 4
  have h3 : valK (RatLoc 3) (3 : ℚ) = 1 := valK_ratLoc_natCast_prime 3
  have hcoeffQ (i j : Fin 6) :
      algebraMap (RatLoc 3) ℚ (coeffUpper case6CounterH i j) = (case6CounterIntMat i j : ℚ) := by
    rw [case6CounterH, coeffUpper_quadOfUpper hsymmLoc, Matrix.map_apply,
      ← IsScalarTower.algebraMap_apply ℤ (RatLoc 3) ℚ, eq_intCast]
  have htab : ∀ i j : Fin 6, (caseTable 5 i j : WithTop ℤ) ≤
      valK (RatLoc 3) (algebraMap (RatLoc 3) ℚ (coeffUpper case6CounterH i j)) := by
    intro i j; rw [hcoeffQ]; fin_cases i <;> fin_cases j <;> simp [case6CounterIntMat, caseTable,
      h81, h3]
  have hadm : IsAdmissible (RatLoc 3) ℚ (piLoc 3) (piLoc_ne_zero 3) (caseWeights8 5)
      case6CounterH := (isAdmissible_def _ _ _ _ _ _).mpr ⟨1, by
    simpa [weightBound_caseWeights8] using
      (valQuad_diagPi_pos_iff_weightBound (RatLoc 3) ℚ (irreducible_piLoc 3)
        case6CounterH (caseWeights8 5)).mpr fun i j ↦ by
        simpa [weightBound_caseWeights8] using htab i j⟩
  have hnot : ∀ c : Fin 8, c < 5 → ¬ ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
      valK (RatLoc 3) (algebraMap (RatLoc 3) ℚ (coeffUpper case6CounterH i j)) := by
    intro c hc
    have hent (i₀ j₀ : Fin 6)
        (hlt : valK (RatLoc 3) (case6CounterIntMat i₀ j₀ : ℚ) <
          (caseTable c i₀ j₀ : WithTop ℤ)) :=
      not_all_caseTable_le_of_entry c i₀ j₀ (by rwa [hcoeffQ])
    fin_cases c
    · exact hent 5 5 (by simp [case6CounterIntMat, caseTable])
    · exact hent 2 4 (by simp [case6CounterIntMat, caseTable])
    · exact hent 3 3 (by simp [case6CounterIntMat, caseTable])
    · exact hent 3 3 (by simp [case6CounterIntMat, caseTable])
    · exact hent 2 4 (by simp [case6CounterIntMat, caseTable])
    · simp at hc
    · simp at hc
    · simp at hc
  refine ⟨htab, hadm, hnot, ?_⟩
  let Qbar := mapQuad (IsLocalRing.residue (RatLoc 3)) case6CounterH
  have h3res : IsLocalRing.residue (RatLoc 3) 3 = 0 := by
    simpa [piLoc_def] using residue_piLoc 3
  have h2_unit : IsUnit (2 : RatLoc 3) :=
    isUnit_of_ratLoc3ToZMod3_ne_zero (by rw [map_ofNat]; decide)
  have h2_ne : (2 : IsLocalRing.ResidueField (RatLoc 3)) ≠ 0 := by
    rw [← map_ofNat (IsLocalRing.residue (RatLoc 3)) 2]
    exact (h2_unit.map (IsLocalRing.residue (RatLoc 3))).ne_zero
  have hQbar (z : Fin 6 → IsLocalRing.ResidueField (RatLoc 3)) :
      Qbar z = z 2 * z 4 + z 3 ^ 2 + z 5 ^ 2 := by
    dsimp [Qbar]
    rw [mapQuad_def]
    change quadOfUpper (Matrix.of fun i j ↦
      IsLocalRing.residue (RatLoc 3) (coeffUpper case6CounterH i j)) z = _
    rw [quadOfUpper_matrix_apply, case6CounterH]
    simp_rw [coeffUpper_quadOfUpper hsymmLoc]
    have h81res : IsLocalRing.residue (RatLoc 3) 81 = 0 := by
      rw [show (81 : RatLoc 3) = 3 ^ 4 by norm_num, map_pow, h3res, zero_pow (by decide)]
    simp only [Matrix.of_apply, case6CounterIntMat, Matrix.map_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, eq_intCast, Int.cast_zero, Int.cast_one,
      Int.cast_ofNat, map_zero, map_one, h3res, h81res]
    ring
  have hpol (z w) : QuadraticMap.polar Qbar z w =
      z 2 * w 4 + z 4 * w 2 + 2 * z 3 * w 3 + 2 * z 5 * w 5 := by
    simp only [QuadraticMap.polar, hQbar, Pi.add_apply]; ring
  change rankQuad Qbar = 4
  rw [rankQuad_of_kerQuad_spanFin6 ({0, 1} : Finset (Fin 6))]
  · decide
  · intro z _ hp i hi
    have e2 := hp 2; have e3 := hp 3; have e4 := hp 4; have e5 := hp 5
    rw [hpol] at e2 e3 e4 e5
    simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at e2 e3 e4 e5
    have hz3 : z 3 = 0 := (mul_eq_zero.mp e3).resolve_left h2_ne
    have hz5 : z 5 = 0 := (mul_eq_zero.mp e5).resolve_left h2_ne
    fin_cases i <;> simp_all
  · intro z hs
    have hz2 := hs 2 (by decide); have hz3 := hs 3 (by decide)
    have hz4 := hs 4 (by decide); have hz5 := hs 5 (by decide)
    exact ⟨by simp [hQbar, hz2, hz3, hz4, hz5], fun w ↦ by simp [hpol, hz2, hz3, hz4, hz5]⟩

private theorem det_of_isBlockDiag121 {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R}
    (hM : IsBlockDiag121 M) :
    M.det = M 0 0 * M 3 3 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) := by
  rcases hM with ⟨h01, h02, h03, h10, h13, h20, h23, h30, h31, h32⟩
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.succAbove_zero, Matrix.submatrix_apply, h01, h02, h03,
    mul_zero, Matrix.det_fin_three]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl,
    h13, h23, h31, h32, Fin.val_zero, pow_zero]
  ring

private theorem coeffUpper_comp_wedge2_04_of_isBlockDiag121
    {M : Matrix (Fin 4) (Fin 4) (RatLoc 3)} (hM : IsBlockDiag121 M) :
    coeffUpper (case6CounterH.comp (wedge2 M).mulVecLin) 0 4 =
      piLoc 3 * M 0 0 * M 3 3 * (M 1 1 ^ 2 + M 2 1 ^ 2) := by
  rcases hM with ⟨h01, _, h03, h10, h13, h20, h23, h30, h31, _⟩
  have hsymmLoc : ∀ i j,
      case6CounterIntMat.map (algebraMap ℤ (RatLoc 3)) j i =
        case6CounterIntMat.map (algebraMap ℤ (RatLoc 3)) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [case6CounterIntMat]
  rw [← hessianMat_eq_coeffUpper_of_ne _ (by decide : (0 : Fin 6) ≠ 4), hessianMat_comp,
    Matrix.mul_apply, Fin.sum_univ_six]
  simp_rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.transpose_apply]
  have hhess (i j : Fin 6) :
      hessianMat case6CounterH i j =
        if i = j then 2 * (case6CounterIntMat i i : RatLoc 3)
        else (case6CounterIntMat i j : RatLoc 3) := by
    by_cases hij : i = j
    · subst hij
      rw [hessianMat_diag, case6CounterH, coeffUpper_quadOfUpper hsymmLoc]
      simp [Matrix.map_apply]
    · rw [hessianMat_eq_coeffUpper_of_ne _ hij, case6CounterH, coeffUpper_quadOfUpper hsymmLoc]
      simp [Matrix.map_apply, hij]
  have hpi3 : piLoc 3 = 3 := by simp [piLoc_def]
  simp only [hhess, case6CounterIntMat, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, wedge2_apply, pairOfFin6_zero, pairOfFin6_one,
    pairOfFin6_two, pairOfFin6_three, pairOfFin6_four, pairOfFin6_five,
    h01, h03, h10, h13, h20, h23, h30, h31, hpi3]
  norm_num
  ring

/-- **Universal failure of `(1, 2, 1)` block-diagonal elimination in Case 6**: for every
`P ∈ GL_4(ℤ_{(3)})` with `(1, 2, 1)` block-diagonal shape, the transformed quadratic form
`H' = (det P)⁻¹ • case6CounterH ∘ ∧^2 P` satisfies `v_3(H'_{15}) = 1`, hence
`¬ (π₃^2 ∣ H'_{15})`. -/
theorem case6CounterH_blockDiag121_not_dvd_pi_sq (P : GL (Fin 4) (RatLoc 3))
    (hP : IsBlockDiag121 P.1) :
    let H' : QuadraticForm (RatLoc 3) (Fin 6 → RatLoc 3) :=
      ((P.det⁻¹ : (RatLoc 3)ˣ) : RatLoc 3) • case6CounterH.comp (wedge2 P.1).mulVecLin
    valK (RatLoc 3) (algebraMap (RatLoc 3) ℚ (coeffUpper H' 0 4)) = 1 ∧
      ¬ (piLoc 3 ^ 2 ∣ coeffUpper H' 0 4) := by
  intro H'
  have hdet_unit : IsUnit P.1.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact P.det.isUnit
  rw [det_of_isBlockDiag121 hP] at hdet_unit
  have h03_unit : IsUnit (P.1 0 0 * P.1 3 3) := (IsUnit.mul_iff.mp hdet_unit).1
  have h22_unit : IsUnit (P.1 1 1 * P.1 2 2 - P.1 1 2 * P.1 2 1) :=
    (IsUnit.mul_iff.mp hdet_unit).2
  have h00_unit : IsUnit (P.1 0 0) := (IsUnit.mul_iff.mp h03_unit).1
  have h33_unit : IsUnit (P.1 3 3) := (IsUnit.mul_iff.mp h03_unit).2
  have hsq_mod3 : ∀ a c : ZMod 3, a ^ 2 + c ^ 2 = 0 → a = 0 ∧ c = 0 := by decide
  have hsq_unit : IsUnit (P.1 1 1 ^ 2 + P.1 2 1 ^ 2) := by
    refine isUnit_of_ratLoc3ToZMod3_ne_zero fun h0 ↦ ?_
    rw [map_add, map_pow, map_pow] at h0
    obtain ⟨ha0, hc0⟩ := hsq_mod3 _ _ h0
    have hdet22_zero : ratLoc3ToZMod3 (P.1 1 1 * P.1 2 2 - P.1 1 2 * P.1 2 1) = 0 := by
      simp [ha0, hc0]
    exact (h22_unit.map ratLoc3ToZMod3).ne_zero hdet22_zero
  have hu_unit : IsUnit (((P.det⁻¹ : (RatLoc 3)ˣ) : RatLoc 3) * P.1 0 0 * P.1 3 3 *
      (P.1 1 1 ^ 2 + P.1 2 1 ^ 2)) :=
    (((P.det⁻¹.isUnit.mul h00_unit).mul h33_unit).mul hsq_unit)
  obtain ⟨u, hu⟩ := hu_unit
  have hcoeff : coeffUpper H' 0 4 = piLoc 3 * (u : RatLoc 3) := by
    dsimp [H']
    rw [coeffUpper_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      coeffUpper_comp_wedge2_04_of_isBlockDiag121 hP, hu]
    ring
  have hval : valK (RatLoc 3) (algebraMap (RatLoc 3) ℚ (coeffUpper H' 0 4)) = 1 := by
    rw [hcoeff, map_mul, valK_mul, valK_algebraMap_pi (RatLoc 3) (irreducible_piLoc 3),
      valK_algebraMap_unit (RatLoc 3) u, add_zero]
  refine ⟨hval, fun hdvd ↦ ?_⟩
  have hge := (valK_ge_nat_iff_pow_dvd (RatLoc 3) (K := ℚ) (irreducible_piLoc 3) 2
    (coeffUpper H' 0 4)).mpr hdvd
  rw [hval] at hge
  exact absurd hge (by decide)

/-- Joint non-vacuity and counterexample theorem for Section 5, Case 6 at `p = 3`. -/
theorem case6Counterexample_summary :
    case6CounterPoly.natDegree = 6 ∧
    case6CounterPoly.Separable ∧
    IsModel case6CounterPoly 1 (mapQuad (algebraMap (RatLoc 3) ℚ) case6CounterH) ∧
    (∀ i j : Fin 6, (caseTable 5 i j : WithTop ℤ) ≤
      valK (RatLoc 3) (algebraMap (RatLoc 3) ℚ (coeffUpper case6CounterH i j))) ∧
    IsAdmissible (RatLoc 3) ℚ (piLoc 3) (piLoc_ne_zero 3) (caseWeights8 5) case6CounterH ∧
    (∀ c : Fin 8, c < 5 → ¬ ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
      valK (RatLoc 3) (algebraMap (RatLoc 3) ℚ (coeffUpper case6CounterH i j))) ∧
    rankQuad (mapQuad (IsLocalRing.residue (RatLoc 3)) case6CounterH) = 4 ∧
    (∀ P : GL (Fin 4) (RatLoc 3), IsBlockDiag121 P.1 →
      ¬ (piLoc 3 ^ 2 ∣ coeffUpper
        (((P.det⁻¹ : (RatLoc 3)ˣ) : RatLoc 3) •
          case6CounterH.comp (wedge2 P.1).mulVecLin) 0 4)) :=
  ⟨case6CounterPoly_natDegree_and_separable.1,
   case6CounterPoly_natDegree_and_separable.2,
   isModel_case6CounterH,
   case6CounterH_caseTable_and_rank.1,
   case6CounterH_caseTable_and_rank.2.1,
   case6CounterH_caseTable_and_rank.2.2.1,
   case6CounterH_caseTable_and_rank.2.2.2,
   fun P hP ↦ (case6CounterH_blockDiag121_not_dvd_pi_sq P hP).2⟩

end Case6Counterexample

end Papers.arxiv_2309_06220
