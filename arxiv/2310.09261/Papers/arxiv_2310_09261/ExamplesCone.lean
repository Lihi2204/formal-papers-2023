module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Global
   Positioning: the Uniqueness Question and a New Solution Method", arXiv:2310.09261 (v1),
   https://arxiv.org/abs/2310.09261v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09261.Examples

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Section 4 Cone Example and Counterexamples

This module formalizes the 2D and 3D cone-of-revolution examples, the Bancroft rank drop and
shifted-time quadratic verification, and the counterexample to Chaffee–Abel (1994) from Section
4 of Mireille Boutin and Gregor Kemper, *Global
Positioning: the Uniqueness Question and a New Solution Method* (`arXiv:2310.09261v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `exCone2DX`, `exCone2DA`, `exCone2DU`, `exCone2DCone`, `example_exCone_2d`:
  2D cone example ( left).
* `exCone3DX`, `exCone3DA`, `exCone3DU`, `exCone3DCone`, `exCone3D_generalPosition`,
  `example_exCone_3d`: 3D Pythagorean-triple cone example (,  right).
* `example_exCone_bancroft_rank_drop`: Bancroft rank drop at `t = 0` and shifted quadratic at
  `t = √2`.
* `chaffeeAbelMatrix`, `chaffeeAbelNullVec`, `example_exCone_chaffee_abel_counterexample`:
  counterexample to Chaffee–Abel (1994).

## Source correspondence

* `unknown_emission.tex`, Section 4 (`sExamples`, lines 1520–1698): ,
  .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_09261

open scoped RealInnerProductSpace
open Finset

noncomputable section

private lemma inner_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_fin3 (p q : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma det4_castSucc_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 (Fin.castSucc 0) * (M 1 (Fin.castSucc 1) * M 2 (Fin.castSucc 2) * M 3 3 -
        M 1 (Fin.castSucc 1) * M 2 3 * M 3 (Fin.castSucc 2) -
        M 1 (Fin.castSucc 2) * M 2 (Fin.castSucc 1) * M 3 3 +
        M 1 (Fin.castSucc 2) * M 2 3 * M 3 (Fin.castSucc 1) +
        M 1 3 * M 2 (Fin.castSucc 1) * M 3 (Fin.castSucc 2) -
        M 1 3 * M 2 (Fin.castSucc 2) * M 3 (Fin.castSucc 1)) -
      M 0 (Fin.castSucc 1) * (M 1 (Fin.castSucc 0) * M 2 (Fin.castSucc 2) * M 3 3 -
        M 1 (Fin.castSucc 0) * M 2 3 * M 3 (Fin.castSucc 2) -
        M 1 (Fin.castSucc 2) * M 2 (Fin.castSucc 0) * M 3 3 +
        M 1 (Fin.castSucc 2) * M 2 3 * M 3 (Fin.castSucc 0) +
        M 1 3 * M 2 (Fin.castSucc 0) * M 3 (Fin.castSucc 2) -
        M 1 3 * M 2 (Fin.castSucc 2) * M 3 (Fin.castSucc 0)) +
      M 0 (Fin.castSucc 2) * (M 1 (Fin.castSucc 0) * M 2 (Fin.castSucc 1) * M 3 3 -
        M 1 (Fin.castSucc 0) * M 2 3 * M 3 (Fin.castSucc 1) -
        M 1 (Fin.castSucc 1) * M 2 (Fin.castSucc 0) * M 3 3 +
        M 1 (Fin.castSucc 1) * M 2 3 * M 3 (Fin.castSucc 0) +
        M 1 3 * M 2 (Fin.castSucc 0) * M 3 (Fin.castSucc 1) -
        M 1 3 * M 2 (Fin.castSucc 1) * M 3 (Fin.castSucc 0)) -
      M 0 3 * (M 1 (Fin.castSucc 0) * M 2 (Fin.castSucc 1) * M 3 (Fin.castSucc 2) -
        M 1 (Fin.castSucc 0) * M 2 (Fin.castSucc 2) * M 3 (Fin.castSucc 1) -
        M 1 (Fin.castSucc 1) * M 2 (Fin.castSucc 0) * M 3 (Fin.castSucc 2) +
        M 1 (Fin.castSucc 1) * M 2 (Fin.castSucc 2) * M 3 (Fin.castSucc 0) +
        M 1 (Fin.castSucc 2) * M 2 (Fin.castSucc 0) * M 3 (Fin.castSucc 1) -
        M 1 (Fin.castSucc 2) * M 2 (Fin.castSucc 1) * M 3 (Fin.castSucc 0)) := by
  rw [Matrix.det_succ_row_zero M, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_castSucc, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl,
    show Fin.succ (0 : Fin 3) = (1 : Fin 4) from rfl,
    show Fin.succ (1 : Fin 3) = (2 : Fin 4) from rfl,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
  norm_num; ring

/-! ### Section 4, Example  -/

/-- User position `x = (0, 0)` in  (left). -/
def exCone2DX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]

theorem exCone2DX_def : exCone2DX = WithLp.toLp 2 ![0, 0] := by unfold exCone2DX; rfl

/-- Three satellite positions `(1/2, 1/2), (6/5, 6/5), (-1, 1)` in  (left). -/
def exCone2DA : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![6 / 5, 6 / 5], WithLp.toLp 2 ![-1, 1]]

theorem exCone2DA_def : exCone2DA = ![WithLp.toLp 2 ![1 / 2, 1 / 2],
    WithLp.toLp 2 ![6 / 5, 6 / 5], WithLp.toLp 2 ![-1, 1]] := by unfold exCone2DA; rfl

/-- Direction vector `u = (0, √2)` for the 2D cone in  (left). -/
def exCone2DU : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.sqrt 2]

theorem exCone2DU_def : exCone2DU = WithLp.toLp 2 ![0, Real.sqrt 2] := by
  unfold exCone2DU; rfl

private lemma exCone2DU_norm : ‖exCone2DU‖ = Real.sqrt 2 :=
  norm_fin2_eq (by positivity) (by
    rw [exCone2DU_def]; dsimp; rw [zero_pow (by norm_num), zero_add, Real.sq_sqrt (by norm_num)])

private lemma exCone2D_not_collinear : ¬ Collinear ℝ (focusQuadricSet exCone2DX exCone2DU 0) := by
  refine (not_collinear_focusQuadricSet_iff (by norm_num)).mpr (Or.inr ?_)
  rw [exCone2DU_norm, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- 2D cone of revolution `Q` in  (left). -/
def exCone2DCone : FocusQuadric 2 := FocusQuadric.mk exCone2DX exCone2DU 0 exCone2D_not_collinear

/-- 2D cone example ( left): all three points lie on `Q_+` of `exCone2DCone`,
yielding `quadDiscriminant = 0` and the unique basic solution `(t, exCone2DX)`. -/
theorem example_exCone_2d :
    (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, exCone2DA i ∈ H) ∧
      exCone2DCone.IsConeOfRevolution ∧
      (∀ i : Fin 3, exCone2DA i ∈ posSheet exCone2DX exCone2DU 0) ∧
      (∃ S, exCone2DCone.IsSheet S ∧ ∀ i, exCone2DA i ∈ S) ∧
      ∀ t : ℝ,
        quadDiscriminant exCone2DA (setupTimes exCone2DA exCone2DX t) = 0 ∧
          {sol | IsBasicSolution exCone2DA (setupTimes exCone2DA exCone2DX t) sol} =
            {(t, exCone2DX)} := by
  have hnh := not_coplanar_fin2 (a := exCone2DA) (by rw [exCone2DA_def]; dsimp; norm_num)
  have hcone : exCone2DCone.IsConeOfRevolution := by
    unfold exCone2DCone
    rw [FocusQuadric.isConeOfRevolution_iff, FocusQuadric.eccentricity_mk,
      FocusQuadric.semilatusRectum_mk, exCone2DU_norm,
      show ⟪exCone2DU, exCone2DX⟫ - (0 : ℝ) = 0 by
        rw [inner_fin2, exCone2DU_def, exCone2DX_def]; dsimp; ring, abs_zero]
    exact ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num), rfl⟩
  have hdist : ∀ i : Fin 3,
      ‖exCone2DA i - exCone2DX‖ = ![1 / 2 * Real.sqrt 2, 6 / 5 * Real.sqrt 2, Real.sqrt 2] i :=
    fun i ↦ norm_sub_fin2_eq (by fin_cases i <;> dsimp <;> positivity) (by
      rw [exCone2DA_def, exCone2DX_def]
      fin_cases i <;> dsimp <;> [rw [mul_pow]; rw [mul_pow]; skip] <;>
        rw [Real.sq_sqrt (by norm_num)] <;> norm_num)
  have hpos : ∀ i : Fin 3, exCone2DA i ∈ posSheet exCone2DX exCone2DU 0 := fun i ↦ by
    rw [mem_posSheet, hdist i, inner_fin2, exCone2DU_def, exCone2DA_def]
    fin_cases i <;> dsimp <;> ring
  have hS : ∃ S, exCone2DCone.IsSheet S ∧ ∀ i, exCone2DA i ∈ S :=
    exists_isSheet_pos (hnc := exCone2D_not_collinear) (by norm_num) hpos
  have hF : exCone2DCone.focus = exCone2DX := by unfold exCone2DCone; rfl
  refine ⟨hnh, hcone, hpos, hS, fun t ↦ ?_⟩
  have he := theorem_tUnique_partE (by norm_num) hnh exCone2DX t hF hS
  exact ⟨he.1.mp hcone, (he.2 hcone).2.2⟩

/-- User position `x = (0, 0, 0)` in  (3D). -/
def exCone3DX : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]

theorem exCone3DX_def : exCone3DX = WithLp.toLp 2 ![0, 0, 0] := by unfold exCone3DX; rfl

private lemma exCone3DX_eq_zero : exCone3DX = 0 := by
  unfold exCone3DX; ext k; fin_cases k <;> rfl

/-- Four Pythagorean-triple satellite positions `(3,4,5), (5,12,13), (8,15,17), (7,24,25)`. -/
def exCone3DA : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![3, 4, 5], WithLp.toLp 2 ![5, 12, 13],
    WithLp.toLp 2 ![8, 15, 17], WithLp.toLp 2 ![7, 24, 25]]

theorem exCone3DA_def : exCone3DA = ![WithLp.toLp 2 ![3, 4, 5], WithLp.toLp 2 ![5, 12, 13],
    WithLp.toLp 2 ![8, 15, 17], WithLp.toLp 2 ![7, 24, 25]] := by unfold exCone3DA; rfl

/-- Direction vector `u = (0, 0, √2)` in  (3D). -/
def exCone3DU : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, Real.sqrt 2]

theorem exCone3DU_def : exCone3DU = WithLp.toLp 2 ![0, 0, Real.sqrt 2] := by
  unfold exCone3DU; rfl

private lemma exCone3DU_norm : ‖exCone3DU‖ = Real.sqrt 2 := norm_fin3_eq (by positivity)
  (by rw [exCone3DU_def]; dsimp; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])

private lemma exCone3D_not_collinear : ¬ Collinear ℝ (focusQuadricSet exCone3DX exCone3DU 0) := by
  refine (not_collinear_focusQuadricSet_iff (by norm_num)).mpr (Or.inr ?_)
  rw [exCone3DU_norm, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Cone of revolution `Q` in  (3D). -/
def exCone3DCone : FocusQuadric 3 := FocusQuadric.mk exCone3DX exCone3DU 0 exCone3D_not_collinear

/-- Non-coplanarity and linear general position of `exCone3DA`. -/
theorem exCone3D_generalPosition :
    (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, exCone3DA i ∈ H) ∧
      InLinearGeneralPosition exCone3DA ∧ EuclideanSpace.InGeneralPosition exCone3DA := by
  let z : Fin 4 → Fin 3 → ℤ := ![![3, 4, 5], ![5, 12, 13], ![8, 15, 17], ![7, 24, 25]]
  have hq : toEuclidZ 1 z = exCone3DA := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exCone3DA_def, z]
  have hgp : EuclideanSpace.InGeneralPosition exCone3DA := by
    rw [← hq]; exact inGeneralPosition_fin3_of_det4Z (by norm_num) (by norm_num) z (by decide)
  exact ⟨not_mem_affineHyperplane_of_inGeneralPosition (by norm_num) (by norm_num) hgp,
    (inLinearGeneralPosition_iff_inGeneralPosition _).mpr hgp, hgp⟩

private lemma exCone3D_setupTimes_zero :
    setupTimes exCone3DA exCone3DX 0 =
      ![5 * Real.sqrt 2, 13 * Real.sqrt 2, 17 * Real.sqrt 2, 25 * Real.sqrt 2] := by
  ext i; rw [setupTimes_apply, add_zero]
  refine norm_sub_fin3_eq (by fin_cases i <;> dsimp <;> positivity) ?_
  rw [exCone3DA_def, exCone3DX_def]
  fin_cases i <;> dsimp <;> rw [mul_pow, Real.sq_sqrt (by norm_num)] <;> norm_num

/-- 3D numerical example of : exact reception times at `t = 0`, cone membership,
`vecU = (0, 0, √2)`, `vecV = 0`, `scalarAlpha = scalarBeta = 0`, `quadDiscriminant = 0`, and
unique solution `(t, exCone3DX)`. -/
theorem example_exCone_3d :
    setupTimes exCone3DA exCone3DX 0 =
        ![5 * Real.sqrt 2, 13 * Real.sqrt 2, 17 * Real.sqrt 2, 25 * Real.sqrt 2] ∧
      exCone3DCone.IsConeOfRevolution ∧
      (∀ i : Fin 4, exCone3DA i ∈ posSheet exCone3DX exCone3DU 0) ∧
      (∃ S, exCone3DCone.IsSheet S ∧ ∀ i, exCone3DA i ∈ S) ∧
      vecU exCone3DA (setupTimes exCone3DA exCone3DX 0) = exCone3DU ∧
      scalarAlpha exCone3DA (setupTimes exCone3DA exCone3DX 0) = 0 ∧
      vecV exCone3DA (setupTimes exCone3DA exCone3DX 0) = 0 ∧
      scalarBeta exCone3DA (setupTimes exCone3DA exCone3DX 0) = 0 ∧
      quadLeadCoeff exCone3DA (setupTimes exCone3DA exCone3DX 0) = 1 ∧
      quadHalfLinearCoeff exCone3DA (setupTimes exCone3DA exCone3DX 0) = 0 ∧
      quadConstCoeff exCone3DA (setupTimes exCone3DA exCone3DX 0) = 0 ∧
      quadDiscriminant exCone3DA (setupTimes exCone3DA exCone3DX 0) = 0 ∧
      ∀ t : ℝ,
        quadDiscriminant exCone3DA (setupTimes exCone3DA exCone3DX t) = 0 ∧
          {sol | IsBasicSolution exCone3DA (setupTimes exCone3DA exCone3DX t) sol} =
            {(t, exCone3DX)} := by
  have hnh := exCone3D_generalPosition.1
  have hcone : exCone3DCone.IsConeOfRevolution := by
    unfold exCone3DCone
    rw [FocusQuadric.isConeOfRevolution_iff, FocusQuadric.eccentricity_mk,
      FocusQuadric.semilatusRectum_mk, exCone3DU_norm, exCone3DU_def, exCone3DX_def, inner_fin3]
    refine ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num), ?_⟩
    dsimp; simp
  have hpos : ∀ i : Fin 4, exCone3DA i ∈ posSheet exCone3DX exCone3DU 0 := fun i ↦ by
    rw [mem_posSheet, show ‖exCone3DA i - exCone3DX‖ = setupTimes exCone3DA exCone3DX 0 i by
      simp [setupTimes_apply], exCone3D_setupTimes_zero, inner_fin3, exCone3DU_def, exCone3DA_def]
    fin_cases i <;> dsimp <;> ring
  obtain ⟨hu_eq, hα_eq⟩ := lemma_lSide_unique (by norm_num) hnh exCone3DX exCone3DU 0
    fun i ↦ (mem_posSheet.mp (hpos i)).symm
  obtain ⟨hv_eq0, hβ_eq0⟩ := lemma_lSide_vecV_scalarBeta (by norm_num) hnh exCone3DX
  have hv_eq : vecV exCone3DA (setupTimes exCone3DA exCone3DX 0) = 0 :=
    hv_eq0.trans exCone3DX_eq_zero
  have hβ_eq : scalarBeta exCone3DA (setupTimes exCone3DA exCone3DX 0) = 0 := by
    rw [hβ_eq0, exCone3DX_eq_zero, norm_zero, zero_pow (by norm_num)]
  have hlead : quadLeadCoeff exCone3DA (setupTimes exCone3DA exCone3DX 0) = 1 := by
    rw [quadLeadCoeff_def, ← hu_eq, exCone3DU_norm, Real.sq_sqrt (by norm_num)]; norm_num
  have hhalf : quadHalfLinearCoeff exCone3DA (setupTimes exCone3DA exCone3DX 0) = 0 := by
    rw [quadHalfLinearCoeff_def, hv_eq, ← hα_eq, inner_zero_right, sub_zero]
  have hconst : quadConstCoeff exCone3DA (setupTimes exCone3DA exCone3DX 0) = 0 := by
    rw [quadConstCoeff_def, hv_eq, hβ_eq, norm_zero, zero_pow (by norm_num), sub_zero]
  have hdisc : quadDiscriminant exCone3DA (setupTimes exCone3DA exCone3DX 0) = 0 := by
    rw [quadDiscriminant_def, hhalf, hconst]; norm_num
  have hS : ∃ S, exCone3DCone.IsSheet S ∧ ∀ i, exCone3DA i ∈ S :=
    exists_isSheet_pos (hnc := exCone3D_not_collinear) (by norm_num) hpos
  have hF : exCone3DCone.focus = exCone3DX := by unfold exCone3DCone; rfl
  refine ⟨exCone3D_setupTimes_zero, hcone, hpos, hS, hu_eq.symm, hα_eq.symm, hv_eq, hβ_eq, hlead,
    hhalf, hconst, hdisc, fun t ↦ ?_⟩
  have he := theorem_tUnique_partE (by norm_num) hnh exCone3DX t hF hS
  exact ⟨he.1.mp hcone, (he.2 hcone).2.2⟩

/-- Bancroft's matrix has `rank = 3 < 4` at `t = 0` in , whereas shifting to
`t = √2` restores full rank `4` and yields Bancroft's quadratic `1/2 λ^2 + λ + 1/2 = 0`. -/
theorem example_exCone_bancroft_rank_drop :
    (bancroftMatrix exCone3DA (setupTimes exCone3DA exCone3DX 0)).rank < 4 ∧
      (bancroftMatrix exCone3DA (setupTimes exCone3DA exCone3DX 0)).rank = 3 ∧
      (bancroftMatrix exCone3DA (setupTimes exCone3DA exCone3DX (Real.sqrt 2))).rank = 4 ∧
      (let M1 := bancroftMatrix exCone3DA (setupTimes exCone3DA exCone3DX (Real.sqrt 2))
       let rB : Fin 4 → ℝ := fun i ↦ (∑ j : Fin 3, M1 i j.castSucc ^ 2 - M1 i 3 ^ 2) / 2
       let uB := M1⁻¹.mulVec (fun _ ↦ 1)
       let vB := M1⁻¹.mulVec rB
       let E := uB 0 ^ 2 + uB 1 ^ 2 + uB 2 ^ 2 - uB 3 ^ 2
       let F := uB 0 * vB 0 + uB 1 * vB 1 + uB 2 * vB 2 - uB 3 * vB 3 - 1
       let G := vB 0 ^ 2 + vB 1 ^ 2 + vB 2 ^ 2 - vB 3 ^ 2
       E = 1 / 2 ∧ F = 1 / 2 ∧ G = 1 / 2 ∧ (2 * F) ^ 2 - 4 * E * G = 0 ∧
         (-1 : ℝ) • uB + vB = ![0, 0, 0, -Real.sqrt 2]) := by
  let M0 := bancroftMatrix exCone3DA (setupTimes exCone3DA exCone3DX 0)
  have hker_mem : (![0, 0, Real.sqrt 2, -1] : Fin 4 → ℝ) ∈ LinearMap.ker M0.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
    have ht0 : setupTimes exCone3DA exCone3DX 0 i = Real.sqrt 2 * exCone3DA i 2 := by
      rw [exCone3D_setupTimes_zero, exCone3DA_def]; fin_cases i <;> dsimp <;> ring
    dsimp only [M0]
    change bancroftMatrix exCone3DA (setupTimes exCone3DA exCone3DX 0) i 0 * 0 +
      bancroftMatrix exCone3DA (setupTimes exCone3DA exCone3DX 0) i 1 * 0 +
      bancroftMatrix exCone3DA (setupTimes exCone3DA exCone3DX 0) i (Fin.castSucc 2) *
        Real.sqrt 2 +
      bancroftMatrix exCone3DA (setupTimes exCone3DA exCone3DX 0) i (Fin.last 3) * (-1) = 0
    rw [bancroftMatrix_apply_castSucc, bancroftMatrix_apply_last, ht0]; ring
  have hker_ne : LinearMap.ker M0.mulVecLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hker_mem; have h3 := congr_fun hker_mem 3; norm_num at h3
  have hrk_add : M0.rank + Module.finrank ℝ (LinearMap.ker M0.mulVecLin) = 4 := by
    simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_range_add_finrank_ker M0.mulVecLin
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker M0.mulVecLin) :=
    Nat.pos_of_ne_zero fun h0 ↦ hker_ne (Submodule.finrank_eq_zero.mp h0)
  have hlt : M0.rank < 4 := by omega
  let Msub : Matrix (Fin 3) (Fin 3) ℝ := M0.submatrix Fin.castSucc Fin.castSucc
  have hMsub_det : Msub.det ≠ 0 := by
    have heq : Msub = Matrix.of ![![3, 4, 5], ![5, 12, 13], ![8, 15, 17]] := by
      ext i j; rw [show Msub i j = M0 i.castSucc j.castSucc by rfl]
      dsimp only [M0]; rw [bancroftMatrix_apply_castSucc, exCone3DA_def]
      fin_cases i <;> fin_cases j <;> dsimp <;> norm_num
    rw [heq, Matrix.det_fin_three]; norm_num
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun w ↦ M0.mulVec (Fin.snoc w 0)
      map_add' := fun u v ↦ by
        rw [← Matrix.mulVec_add]; congr 1; ext k
        fin_cases k <;> simp [Fin.snoc]
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← Matrix.mulVec_smul]; congr 1; ext k
        fin_cases k <;> simp [Fin.snoc] }
  have hL_inj : LinearMap.ker L = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw; rw [LinearMap.mem_ker] at hw
    have hsub : Msub.mulVec w = 0 := by
      ext i; have hi := congr_fun hw i.castSucc
      change M0.mulVec (Fin.snoc w 0) i.castSucc = 0 at hi
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at hi
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero] at hi
      simpa [Msub, Matrix.mulVec, dotProduct] using hi
    calc w = (Msub⁻¹ * Msub).mulVec w := by
          rw [Matrix.nonsing_inv_mul Msub (isUnit_iff_ne_zero.mpr hMsub_det), Matrix.one_mulVec]
      _ = Msub⁻¹.mulVec (Msub.mulVec w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hsub, Matrix.mulVec_zero]
  have hge : 3 ≤ M0.rank := calc
    (3 : ℕ) = Module.finrank ℝ (Fin 3 → ℝ) := by simp [Fintype.card_fin]
    _ = Module.finrank ℝ (LinearMap.range L) := by
        have h := LinearMap.finrank_range_add_finrank_ker L
        rw [hL_inj, finrank_bot, add_zero] at h; exact h.symm
    _ ≤ M0.rank := Submodule.finrank_mono (by rintro _ ⟨w, rfl⟩; exact ⟨Fin.snoc w 0, rfl⟩)
  let M1 := bancroftMatrix exCone3DA (setupTimes exCone3DA exCone3DX (Real.sqrt 2))
  have hcol (i : Fin 4) :
      setupTimes exCone3DA exCone3DX (Real.sqrt 2) i = (exCone3DA i 2 + 1) * Real.sqrt 2 := by
    rw [show (Real.sqrt 2 : ℝ) = 0 - (-Real.sqrt 2) by ring, setupTimes_sub_const,
      exCone3D_setupTimes_zero, exCone3DA_def]; fin_cases i <;> dsimp <;> ring
  have hm (i : Fin 4) (j : Fin 3) : M1 i j.castSucc = exCone3DA i j :=
    bancroftMatrix_apply_castSucc exCone3DA _ i j
  have hl (i : Fin 4) : M1 i 3 = (exCone3DA i 2 + 1) * Real.sqrt 2 :=
    (bancroftMatrix_apply_last exCone3DA _ i).trans (hcol i)
  have hM1_det : M1.det ≠ 0 := by
    have hM1_val : M1.det = 8 * Real.sqrt 2 := by
      rw [det4_castSucc_eq M1]; simp only [hm, hl, exCone3DA_def]; dsimp; ring
    rw [hM1_val]; exact mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hrank4 : M1.rank = 4 := by
    have hsurj : Function.Surjective M1.mulVec := fun y ↦ ⟨M1⁻¹.mulVec y, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M1 (isUnit_iff_ne_zero.mpr hM1_det),
        Matrix.one_mulVec]⟩
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
      Fintype.card_fin]
  refine ⟨hlt, show M0.rank = 3 by omega, hrank4, ?_⟩
  dsimp only
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : M1⁻¹ * M1 = 1 := Matrix.nonsing_inv_mul M1 (isUnit_iff_ne_zero.mpr hM1_det)
  have hu_mul : M1.mulVec ![0, 0, -1, (Real.sqrt 2)⁻¹] = (fun _ ↦ 1) := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    change M1 i (Fin.castSucc 0) * 0 + M1 i (Fin.castSucc 1) * 0 +
      M1 i (Fin.castSucc 2) * (-1) + M1 i 3 * (Real.sqrt 2)⁻¹ = 1
    simp only [hm, hl]; field_simp [hsqrt2]; ring
  have hv_mul : M1.mulVec ![0, 0, -1, -(Real.sqrt 2)⁻¹] =
      fun i ↦ (∑ j : Fin 3, M1 i j.castSucc ^ 2 - M1 i 3 ^ 2) / 2 := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
    change M1 i (Fin.castSucc 0) * 0 + M1 i (Fin.castSucc 1) * 0 +
      M1 i (Fin.castSucc 2) * (-1) + M1 i 3 * (-(Real.sqrt 2)⁻¹) =
      (M1 i (Fin.castSucc 0) ^ 2 + M1 i (Fin.castSucc 1) ^ 2 + M1 i (Fin.castSucc 2) ^ 2 -
        M1 i 3 ^ 2) / 2
    simp only [hm, hl, exCone3DA_def]
    fin_cases i <;> dsimp <;> field_simp [hsqrt2] <;> rw [hsq2] <;> norm_num
  have huB : M1⁻¹.mulVec (fun _ ↦ 1) = ![0, 0, -1, (Real.sqrt 2)⁻¹] := by
    rw [← hu_mul, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hvB : M1⁻¹.mulVec (fun i ↦ (∑ j : Fin 3, M1 i j.castSucc ^ 2 - M1 i 3 ^ 2) / 2) =
      ![0, 0, -1, -(Real.sqrt 2)⁻¹] := by
    rw [← hv_mul, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by rw [← sq, inv_pow, hsq2]; norm_num
  rw [huB, hvB]; dsimp; simp only [inv_pow, hsq2, mul_neg, neg_mul, hinv2]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  ext k; fin_cases k <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> dsimp
  · ring
  · ring
  · ring
  · field_simp [hsqrt2]; linarith [hsq2]

/-- Chaffee–Abel (1994) difference matrix `[(a_{i+1} - a_1)^T, t_{i+1} - t_1]` for
 (3D). -/
def chaffeeAbelMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i : Fin 3 ↦
    Fin.snoc (fun j : Fin 3 ↦ exCone3DA i.succ j - exCone3DA 0 j)
      (setupTimes exCone3DA exCone3DX 0 i.succ - setupTimes exCone3DA exCone3DX 0 0)

theorem chaffeeAbelMatrix_def :
    chaffeeAbelMatrix = Matrix.of fun i : Fin 3 ↦
      Fin.snoc (fun j : Fin 3 ↦ exCone3DA i.succ j - exCone3DA 0 j)
        (setupTimes exCone3DA exCone3DX 0 i.succ - setupTimes exCone3DA exCone3DX 0 0) := by
  unfold chaffeeAbelMatrix; rfl

/-- Null vector `a^⊥ = (0, 0, √2, -1)` of `chaffeeAbelMatrix` in . -/
def chaffeeAbelNullVec : Fin 4 → ℝ := ![0, 0, Real.sqrt 2, -1]

theorem chaffeeAbelNullVec_def : chaffeeAbelNullVec = ![0, 0, Real.sqrt 2, -1] := by
  unfold chaffeeAbelNullVec; rfl

/-- Chaffee–Abel (1994) counterexample in : `chaffeeAbelMatrix` has nonzero null
vector `a^⊥` (and unit rescaling) with positive Lorentz norm (`1 > 0`), yet unique solution. -/
theorem example_exCone_chaffee_abel_counterexample :
    chaffeeAbelMatrix =
        ![![2, 8, 8, 8 * Real.sqrt 2],
          ![5, 11, 12, 12 * Real.sqrt 2],
          ![4, 20, 20, 20 * Real.sqrt 2]] ∧
      chaffeeAbelMatrix.mulVec chaffeeAbelNullVec = 0 ∧
      chaffeeAbelNullVec ≠ 0 ∧
      (chaffeeAbelNullVec 0 ^ 2 + chaffeeAbelNullVec 1 ^ 2 + chaffeeAbelNullVec 2 ^ 2 -
        chaffeeAbelNullVec 3 ^ 2 = 1) ∧
      (let uNull := (Real.sqrt 3)⁻¹ • chaffeeAbelNullVec
       chaffeeAbelMatrix.mulVec uNull = 0 ∧
         (∑ k : Fin 4, uNull k ^ 2 = 1) ∧
         0 < uNull 0 ^ 2 + uNull 1 ^ 2 + uNull 2 ^ 2 - uNull 3 ^ 2) ∧
      {sol | IsBasicSolution exCone3DA (setupTimes exCone3DA exCone3DX 0) sol} =
        {(0, exCone3DX)} := by
  have hmat :
      chaffeeAbelMatrix =
        ![![2, 8, 8, 8 * Real.sqrt 2],
          ![5, 11, 12, 12 * Real.sqrt 2],
          ![4, 20, 20, 20 * Real.sqrt 2]] := by
    ext i k; rw [chaffeeAbelMatrix_def, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [Fin.snoc_last, exCone3D_setupTimes_zero]
      fin_cases i <;> simp <;> ring
    · simp only [Fin.snoc_castSucc, exCone3DA_def]
      fin_cases i <;> fin_cases j <;> dsimp <;> norm_num
  have hmul : chaffeeAbelMatrix.mulVec chaffeeAbelNullVec = 0 := by
    rw [hmat]; ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, chaffeeAbelNullVec_def, Pi.zero_apply]
    fin_cases i <;> simp
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨hmat, hmul, fun h0 ↦ by have h3 := congr_fun h0 3; simp [chaffeeAbelNullVec_def] at h3,
    by rw [chaffeeAbelNullVec_def]; dsimp; rw [hsq2]; norm_num,
    ⟨by rw [Matrix.mulVec_smul, hmul, smul_zero],
     by rw [Fin.sum_univ_four]; simp only [Pi.smul_apply, smul_eq_mul, chaffeeAbelNullVec_def]
        dsimp; simp only [mul_pow, inv_pow, hsq3, hsq2]; norm_num,
     by simp only [Pi.smul_apply, smul_eq_mul, chaffeeAbelNullVec_def]
        dsimp; simp only [mul_pow, inv_pow, hsq3, hsq2]; norm_num⟩,
    (example_exCone_3d.2.2.2.2.2.2.2.2.2.2.2.2 0).2⟩

end

end Papers.arxiv_2310_09261
