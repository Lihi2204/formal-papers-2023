module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Matteo Nerini,
   Marco Di Renzo, Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Mutual Coupling: Modeling and Optimization", arXiv:2310.02708 (v1),
   https://arxiv.org/abs/2310.02708v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02708.Defs
public import TauCeti.Analysis.Matrix.Cayley
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.PDE.WaveguideScattering.CayleyImpedance

/-!
# Mutual-Coupling-Aware BD-RIS Channel Model (Section II)

Formalizes Section II.A–II.B of `FINAL_VERSION.tex` (`arXiv:2310.02708v1`), connecting the
general scattering-parameter multiport network model (`eq:general_channel`) to the simplified
unilateral scattering model (`eq:channel`) and impedance-parameter channel model (`eq:channel1`).

## Main declarations

- BD-RIS reflection matrix: `Papers.arxiv_2310_02708.bdRisImpedance_mul`,
  `Papers.arxiv_2310_02708.isUnit_bdRisImpedance_iff`,
  `Papers.arxiv_2310_02708.reflectionCoeff_bdRisImpedance`,
  `Papers.arxiv_2310_02708.isSymm_reflectionCoeff`,
  `Papers.arxiv_2310_02708.reflectionCoeff_mem_unitaryGroup`,
  `Papers.arxiv_2310_02708.reflectionCoeff_bdRis_props`.
- Passivity & invertibility: `Papers.arxiv_2310_02708.IsPassive`,
  `Papers.arxiv_2310_02708.IsStrictlyPassive`,
  `Papers.arxiv_2310_02708.isUnit_of_isStrictlyPassive`,
  `Papers.arxiv_2310_02708.isUnit_add_of_isStrictlyPassive_of_isGroupBDRIS`,
  `Papers.arxiv_2310_02708.isUnit_add_ofReal_of_isPassive`.
- Unilateral block model & equivalence: `Papers.arxiv_2310_02708.blockImpedance`,
  `Papers.arxiv_2310_02708.assumption1_gamma_zero`,
  `Papers.arxiv_2310_02708.reflectionCoeff_blockImpedance_unilateral`,
  `Papers.arxiv_2310_02708.generalChannel_eq_unilateralScatteringChannel`,
  `Papers.arxiv_2310_02708.one_sub_reflection_mul_sII`,
  `Papers.arxiv_2310_02708.unilateralScatteringChannel_eq_unilateralImpedanceChannel`,
  `Papers.arxiv_2310_02708.generalChannel_eq_unilateralImpedanceChannel`,
  `Papers.arxiv_2310_02708.generalChannel_eq_unilateralImpedanceChannel_of_passive`.
- Perturbation approximation & witness:
  `Papers.arxiv_2310_02708.norm_reflectionCoeff_add_sub_le`,
  `Papers.arxiv_2310_02708.reflectionCoeff_unilateral_approx`,
  `Papers.arxiv_2310_02708.jointNonVacuity_channel_witness`.

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2310.02708v1`), Section II.A (`lines 130–175`, `eq:z_blkdiag`,
  `eq:z_cons`, `eq:theta_z`, `eq:general_channel`) and Section II.B (`lines 178–236`,
  Assumptions 1–3, Results 1–2, `eq:channel`, `eq:s2z` (6a)–(6d), `eq:channel1`, Remark 1).

## Formalization Notes

None for Sections II.A–II.B.
-/

public section

namespace Papers.arxiv_2310_02708

open Matrix Complex
open scoped NNReal

/-! ### 1. BD-RIS Reflection Matrix, Symmetry, Cayley Bridge, and Unitarity -/

section ReflectionMatrix

/-- Block-diagonal BD-RIS matrix of all identity blocks equals the identity matrix. -/
@[simp]
theorem bdRisImpedance_one (G Mbar : ℕ) :
    bdRisImpedance (fun _ : Fin G ↦ (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ)) = 1 := by
  rw [bdRisImpedance_def,
    show (fun _ : Fin G ↦ (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ)) = 1 from rfl,
    Matrix.blockDiagonal_one]
  ext r c
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
    (groupEquiv G Mbar).symm.injective.eq_iff]

/-- Subtraction of group block families commutes with `bdRisImpedance`. -/
@[simp]
theorem bdRisImpedance_sub {G Mbar : ℕ}
    (A B : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    bdRisImpedance (A - B) = bdRisImpedance A - bdRisImpedance B := by
  ext r c; simp only [bdRisImpedance_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs <;> simp

/-- Negation of a group block family commutes with `bdRisImpedance`. -/
@[simp]
theorem bdRisImpedance_neg {G Mbar : ℕ} (A : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    bdRisImpedance (-A) = -bdRisImpedance A := by
  ext r c; simp only [bdRisImpedance_apply, Matrix.neg_apply, Pi.neg_apply]
  split_ifs <;> simp

/-- Multiplication of group block-diagonal matrices acts blockwise. -/
theorem bdRisImpedance_mul {G Mbar : ℕ}
    (A B : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    bdRisImpedance A * bdRisImpedance B = bdRisImpedance (fun g ↦ A g * B g) := by
  rw [bdRisImpedance_def, bdRisImpedance_def, bdRisImpedance_def]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_mul]

/-- Determinant of a group block-diagonal matrix equals the product of block determinants. -/
theorem det_bdRisImpedance {G Mbar : ℕ}
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    (bdRisImpedance blocks).det = ∏ g : Fin G, (blocks g).det := by
  rw [bdRisImpedance_def, Matrix.det_reindex_self, Matrix.det_blockDiagonal]

/-- A group block-diagonal matrix is invertible iff every group block is invertible. -/
theorem isUnit_bdRisImpedance_iff {G Mbar : ℕ}
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) :
    IsUnit (bdRisImpedance blocks) ↔ ∀ g : Fin G, IsUnit (blocks g) := by
  simp only [Matrix.isUnit_iff_isUnit_det, det_bdRisImpedance, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]

private lemma nonsing_inv_mul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((A.isUnit_iff_isUnit_det).mp hA)

private lemma mul_nonsing_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((A.isUnit_iff_isUnit_det).mp hA)

/-- Inverse of an invertible group block-diagonal matrix acts blockwise. -/
theorem bdRisImpedance_inv {G Mbar : ℕ}
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (hblocks : ∀ g : Fin G, IsUnit (blocks g)) :
    (bdRisImpedance blocks)⁻¹ = bdRisImpedance (fun g ↦ (blocks g)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [bdRisImpedance_mul, show (fun g ↦ blocks g * (blocks g)⁻¹) = fun _ ↦ 1 from
    funext fun g ↦ mul_nonsing_inv_of_isUnit (hblocks g), bdRisImpedance_one]

/-- Commutativity of the factors `(Z + Z₀ • 1)` and `(Z - Z₀ • 1)` in `reflectionCoeff`. -/
theorem commute_add_smul_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (Z₀ : ℂ) (Z : Matrix n n ℂ) :
    Commute (Z + Z₀ • 1) (Z - Z₀ • 1) := by
  simp only [Commute, SemiconjBy, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub,
    smul_smul]
  abel

/-- Reordered form `(Z - Z₀ • 1) * (Z + Z₀ • 1)⁻¹` of `reflectionCoeff`. -/
theorem reflectionCoeff_eq_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    (Z₀ : ℂ) (Z : Matrix n n ℂ) :
    reflectionCoeff Z₀ Z = (Z - Z₀ • 1) * (Z + Z₀ • 1)⁻¹ := by
  rw [reflectionCoeff_def]
  by_cases hdet : IsUnit (Z + Z₀ • 1).det
  · calc (Z + Z₀ • 1)⁻¹ * (Z - Z₀ • 1)
        = (Z + Z₀ • 1)⁻¹ * ((Z - Z₀ • 1) * ((Z + Z₀ • 1) * (Z + Z₀ • 1)⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = ((Z + Z₀ • 1)⁻¹ * (Z + Z₀ • 1)) * ((Z - Z₀ • 1) * (Z + Z₀ • 1)⁻¹) := by
          rw [← Matrix.mul_assoc (Z - Z₀ • 1), ← (commute_add_smul_sub_smul Z₀ Z).eq]
          simp only [Matrix.mul_assoc]
      _ = (Z - Z₀ • 1) * (Z + Z₀ • 1)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.zero_mul, Matrix.mul_zero]

/-- Resolvent identity for `reflectionCoeff` in terms of `(Z + Z₀ • 1)⁻¹`. -/
theorem reflectionCoeff_eq_one_sub_two_smul {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℂ} {Z : Matrix n n ℂ} (hZ : IsUnit (Z + Z₀ • 1)) :
    reflectionCoeff Z₀ Z = 1 - (2 * Z₀) • (Z + Z₀ • 1)⁻¹ := by
  have hsub : Z - Z₀ • (1 : Matrix n n ℂ) = (Z + Z₀ • 1) - (2 * Z₀) • 1 := by
    rw [two_mul, add_smul]; abel
  rw [reflectionCoeff_def, hsub, Matrix.mul_sub, nonsing_inv_mul_of_isUnit hZ,
    Matrix.mul_smul, Matrix.mul_one]

/-- The reflection transform preserves matrix symmetry `Zᵀ = Z`. -/
theorem isSymm_reflectionCoeff {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℂ} {Z : Matrix n n ℂ} (hZ : Zᵀ = Z) :
    (reflectionCoeff Z₀ Z)ᵀ = reflectionCoeff Z₀ Z := by
  conv_lhs => rw [reflectionCoeff_def]
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, hZ, reflectionCoeff_eq_mul_inv]

/-- Reflection transform of a block-diagonal matrix acts blockwise when blocks are invertible. -/
theorem reflectionCoeff_bdRisImpedance {G Mbar : ℕ} (Z₀ : ℂ)
    (blocks : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (hblocks : ∀ g : Fin G, IsUnit (blocks g + Z₀ • 1)) :
    reflectionCoeff Z₀ (bdRisImpedance blocks) =
      bdRisImpedance (fun g ↦ reflectionCoeff Z₀ (blocks g)) := by
  have hadd : bdRisImpedance blocks + Z₀ • 1 = bdRisImpedance (fun g ↦ blocks g + Z₀ • 1) := by
    rw [← bdRisImpedance_one G Mbar, ← bdRisImpedance_smul, ← bdRisImpedance_add]; rfl
  have hsub : bdRisImpedance blocks - Z₀ • 1 = bdRisImpedance (fun g ↦ blocks g - Z₀ • 1) := by
    rw [← bdRisImpedance_one G Mbar, ← bdRisImpedance_smul, ← bdRisImpedance_sub]; rfl
  rw [reflectionCoeff_def, hadd, hsub, bdRisImpedance_inv _ hblocks, bdRisImpedance_mul]
  congr 1; funext g; exact (reflectionCoeff_def Z₀ (blocks g)).symm

private lemma isHermitian_neg_inv_ofReal_smul_neg_I_smul {n : Type*}
    {Z₀ : ℝ} {Z : Matrix n n ℂ} (hZ : Zᴴ = -Z) :
    ((-(Z₀⁻¹ : ℝ) : ℂ) • ((-Complex.I) • Z)).IsHermitian := by
  have hIZ : ((-Complex.I) • Z).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_neg, star_def, Complex.conj_I,
      neg_neg, hZ, smul_neg, neg_smul]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_def, map_neg, Complex.conj_ofReal,
    hIZ.eq]

private lemma scaled_skew_eq_neg_I_smul {n : Type*} [DecidableEq n]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (Z_I : Matrix n n ℂ) :
    let A : Matrix n n ℂ := (-(Z₀⁻¹ : ℝ) : ℂ) • ((-Complex.I) • Z_I)
    Z_I + (Z₀ : ℂ) • 1 = (Z₀ : ℂ) • (1 + (-Complex.I) • A) ∧
      Z_I - (Z₀ : ℂ) • 1 = (Z₀ : ℂ) • ((-Complex.I) • A - 1) := by
  intro A
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  have hIA : (-Complex.I) • A = (Z₀ : ℂ)⁻¹ • Z_I := by
    simp only [A, smul_smul, Complex.ofReal_inv]
    rw [show (-Complex.I) * (-(Z₀ : ℂ)⁻¹ * -Complex.I) = (Z₀ : ℂ)⁻¹ by
      calc (-Complex.I) * (-(Z₀ : ℂ)⁻¹ * -Complex.I)
          = (-(Complex.I * Complex.I)) * (Z₀ : ℂ)⁻¹ := by ring
        _ = (Z₀ : ℂ)⁻¹ := by rw [Complex.I_mul_I]; ring]
  have hZ : (Z₀ : ℂ) • ((-Complex.I) • A) = Z_I := by
    rw [hIA, smul_smul, mul_inv_cancel₀ hZ₀c, one_smul]
  exact ⟨by rw [smul_add, hZ, add_comm], by rw [smul_sub, hZ]⟩

/-- For real `Z₀ ≠ 0` and skew-Hermitian `Z_I`, `Z_I + Z₀ • 1` is invertible. -/
theorem isUnit_add_ofReal_of_conjTranspose_eq_neg {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {Z_I : Matrix n n ℂ} (hZ : Z_Iᴴ = -Z_I) :
    IsUnit (Z_I + (Z₀ : ℂ) • 1) := by
  set A : Matrix n n ℂ := (-(Z₀⁻¹ : ℝ) : ℂ) • ((-Complex.I) • Z_I)
  have hA : A.IsHermitian := isHermitian_neg_inv_ofReal_smul_neg_I_smul hZ
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  obtain ⟨hplus, _⟩ := scaled_skew_eq_neg_I_smul hZ₀ Z_I
  rw [Matrix.isUnit_iff_isUnit_det, hplus, neg_smul, ← sub_eq_add_neg, Matrix.det_smul]
  exact ((isUnit_iff_ne_zero.mpr hZ₀c).pow _).mul hA.isUnit_det_one_sub_I_smul

/-- Cayley representation of `reflectionCoeff (Z₀ : ℂ) Z_I` for skew-Hermitian `Z_I`. -/
theorem reflectionCoeff_eq_neg_cayley_of_conjTranspose_eq_neg {n : Type*}
    [Fintype n] [DecidableEq n] {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {Z_I : Matrix n n ℂ}
    (hZ : Z_Iᴴ = -Z_I) :
    reflectionCoeff (Z₀ : ℂ) Z_I =
      -Matrix.cayley ((-(Z₀⁻¹ : ℝ) : ℂ) • ((-Complex.I) • Z_I)) := by
  set A : Matrix n n ℂ := (-(Z₀⁻¹ : ℝ) : ℂ) • ((-Complex.I) • Z_I)
  have hA : A.IsHermitian := isHermitian_neg_inv_ofReal_smul_neg_I_smul hZ
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  obtain ⟨hplus, hminus⟩ := scaled_skew_eq_neg_I_smul hZ₀ Z_I
  have hdet : IsUnit (1 + (-Complex.I) • A).det := by
    rw [neg_smul, ← sub_eq_add_neg]; exact hA.isUnit_det_one_sub_I_smul
  have hinv : ((Z₀ : ℂ) • (1 + (-Complex.I) • A))⁻¹ =
      (Z₀ : ℂ)⁻¹ • (1 + (-Complex.I) • A)⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hZ₀c, one_smul]
    exact Matrix.mul_nonsing_inv _ hdet
  rw [reflectionCoeff_eq_mul_inv, hplus, hminus, hinv, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_cancel₀ hZ₀c, one_smul]
  exact PaperLib.Matrix.neg_I_smul_sub_one_mul_inv_one_add_neg_I_smul A

/-- Unitarity of `reflectionCoeff (Z₀ : ℂ) Z_I` for real `Z₀ ≠ 0` and skew-Hermitian `Z_I`. -/
theorem reflectionCoeff_mem_unitaryGroup_of_conjTranspose_eq_neg {n : Type*}
    [Fintype n] [DecidableEq n] {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {Z_I : Matrix n n ℂ}
    (hZ : Z_Iᴴ = -Z_I) :
    reflectionCoeff (Z₀ : ℂ) Z_I ∈ Matrix.unitaryGroup n ℂ := by
  rw [reflectionCoeff_eq_neg_cayley_of_conjTranspose_eq_neg hZ₀ hZ]
  have hU := (isHermitian_neg_inv_ofReal_smul_neg_I_smul (Z₀ := Z₀) hZ).cayley_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  simpa only [star_neg, neg_mul, mul_neg, neg_neg] using hU

/-- Invertibility of `Z_I + Z₀ • 1` for `Z₀ : ℝ`, `Z₀ ≠ 0`, and `IsSymmPureImag Z_I`. -/
theorem isUnit_add_ofReal_of_isSymmPureImag {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {Z_I : Matrix n n ℂ} (hZ : IsSymmPureImag Z_I) :
    IsUnit (Z_I + (Z₀ : ℂ) • 1) :=
  isUnit_add_ofReal_of_conjTranspose_eq_neg hZ₀ hZ.conjTranspose_eq_neg

/-- Invertibility of `Z_I + Z₀ • 1` for real `Z₀ ≠ 0` and `IsGroupBDRISImpedance Z_I`. -/
theorem isUnit_bdRisImpedance_add_ofReal {G Mbar : ℕ} {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0)
    {Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ} (hZ : IsGroupBDRISImpedance Z_I) :
    IsUnit (Z_I + (Z₀ : ℂ) • 1) :=
  isUnit_add_ofReal_of_conjTranspose_eq_neg hZ₀ hZ.conjTranspose_eq_neg

/-- Explicit Cayley formula for `reflectionCoeff (Z₀ : ℂ) Z_I` under `IsGroupBDRISImpedance`. -/
theorem reflectionCoeff_eq_neg_cayley_of_isGroupBDRIS {G Mbar : ℕ}
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hZ : IsGroupBDRISImpedance Z_I) :
    reflectionCoeff (Z₀ : ℂ) Z_I =
      -Matrix.cayley ((-(Z₀⁻¹ : ℝ)) • (Z_I.map Complex.im).map ((↑) : ℝ → ℂ)) := by
  have him : (Z_I.map Complex.im).map ((↑) : ℝ → ℂ) = (-Complex.I) • Z_I := by
    ext i j
    have hre : (Z_I i j).re = 0 := congrFun₂ hZ.re_eq_zero i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    exact Complex.ext (by simp) (by simp [hre])
  rw [reflectionCoeff_eq_neg_cayley_of_conjTranspose_eq_neg hZ₀ hZ.conjTranspose_eq_neg, him]
  congr 2; ext i j; simp [Complex.real_smul]

/-- Reflection matrix of a lossless reciprocal group-connected BD-RIS is unitary. -/
theorem reflectionCoeff_mem_unitaryGroup {G Mbar : ℕ} {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0)
    {Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ} (hZ : IsGroupBDRISImpedance Z_I) :
    reflectionCoeff (Z₀ : ℂ) Z_I ∈ Matrix.unitaryGroup (Fin (G * Mbar)) ℂ :=
  reflectionCoeff_mem_unitaryGroup_of_conjTranspose_eq_neg hZ₀ hZ.conjTranspose_eq_neg

/-- Combined block-diagonal, symmetric, and unitary properties of a group-connected BD-RIS
reflection matrix. -/
theorem reflectionCoeff_bdRis_props {G Mbar : ℕ} {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0)
    {Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ} (hZ : IsGroupBDRISImpedance Z_I) :
    IsUnit (Z_I + (Z₀ : ℂ) • 1) ∧
      (∃ blocks' : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ,
        reflectionCoeff (Z₀ : ℂ) Z_I = bdRisImpedance blocks' ∧
          ∀ g, (blocks' g)ᵀ = blocks' g ∧
            blocks' g ∈ Matrix.unitaryGroup (Fin Mbar) ℂ) ∧
      (reflectionCoeff (Z₀ : ℂ) Z_I)ᵀ = reflectionCoeff (Z₀ : ℂ) Z_I ∧
      reflectionCoeff (Z₀ : ℂ) Z_I ∈ Matrix.unitaryGroup (Fin (G * Mbar)) ℂ := by
  rw [isGroupBDRISImpedance_iff] at hZ
  rcases hZ with ⟨blocks, rfl, hblk⟩
  have hZ' : IsGroupBDRISImpedance (bdRisImpedance blocks) :=
    isGroupBDRISImpedance_iff.mpr ⟨blocks, rfl, hblk⟩
  refine ⟨isUnit_bdRisImpedance_add_ofReal hZ₀ hZ', ?_,
    isSymm_reflectionCoeff hZ'.transpose_eq, reflectionCoeff_mem_unitaryGroup hZ₀ hZ'⟩
  refine ⟨fun g ↦ reflectionCoeff (Z₀ : ℂ) (blocks g),
    reflectionCoeff_bdRisImpedance (Z₀ : ℂ) blocks
      fun g ↦ isUnit_add_ofReal_of_isSymmPureImag hZ₀ (hblk g),
    fun g ↦ ⟨isSymm_reflectionCoeff (hblk g).transpose_eq,
      reflectionCoeff_mem_unitaryGroup_of_conjTranspose_eq_neg hZ₀ (hblk g).conjTranspose_eq_neg⟩⟩

end ReflectionMatrix

/-! ### 2. Passivity and Invertibility Criteria -/

section Passivity

/-- A square complex impedance matrix `Z` is passive when `0 ≤ (star x ⬝ᵥ (Z *ᵥ x)).re`
for every vector `x`. -/
def IsPassive {n : Type*} [Fintype n] (Z : Matrix n n ℂ) : Prop :=
  ∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ (Z *ᵥ x)).re

/-- Definitional unfolding of `IsPassive`. -/
theorem isPassive_def {n : Type*} [Fintype n] (Z : Matrix n n ℂ) :
    IsPassive Z = ∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ (Z *ᵥ x)).re := by rfl

/-- Equivalence characterization of `IsPassive`. -/
@[simp, grind =]
theorem isPassive_iff {n : Type*} [Fintype n] {Z : Matrix n n ℂ} :
    IsPassive Z ↔ ∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ (Z *ᵥ x)).re := Iff.rfl

/-- Pointwise nonnegativity of the quadratic form real part for passive matrices. -/
theorem IsPassive.re_nonneg {n : Type*} [Fintype n] {Z : Matrix n n ℂ}
    (hZ : IsPassive Z) (x : n → ℂ) : 0 ≤ (star x ⬝ᵥ (Z *ᵥ x)).re := hZ x

/-- A square complex impedance matrix `Z` is strictly passive when
`0 < (star x ⬝ᵥ (Z *ᵥ x)).re` for every nonzero vector `x`. -/
def IsStrictlyPassive {n : Type*} [Fintype n] (Z : Matrix n n ℂ) : Prop :=
  ∀ x : n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (Z *ᵥ x)).re

/-- Definitional unfolding of `IsStrictlyPassive`. -/
theorem isStrictlyPassive_def {n : Type*} [Fintype n] (Z : Matrix n n ℂ) :
    IsStrictlyPassive Z = ∀ x : n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (Z *ᵥ x)).re := by rfl

/-- Equivalence characterization of `IsStrictlyPassive`. -/
@[simp, grind =]
theorem isStrictlyPassive_iff {n : Type*} [Fintype n] {Z : Matrix n n ℂ} :
    IsStrictlyPassive Z ↔ ∀ x : n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (Z *ᵥ x)).re := Iff.rfl

/-- Pointwise positivity of the quadratic form real part for strictly passive matrices. -/
theorem IsStrictlyPassive.re_pos {n : Type*} [Fintype n] {Z : Matrix n n ℂ}
    (hZ : IsStrictlyPassive Z) {x : n → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ (Z *ᵥ x)).re := hZ x hx

/-- Every strictly passive matrix is passive. -/
theorem IsStrictlyPassive.isPassive {n : Type*} [Fintype n] {Z : Matrix n n ℂ}
    (hZ : IsStrictlyPassive Z) : IsPassive Z := fun x ↦ by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (hZ x hx).le

/-- Skew-Hermitian matrices satisfy `(star x ⬝ᵥ (A *ᵥ x)).re = 0` for all vectors `x`. -/
theorem star_dotProduct_mulVec_re_eq_zero_of_conjTranspose_eq_neg {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : Aᴴ = -A) (x : n → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).re = 0 := by
  have hstar : star (star x ⬝ᵥ (A *ᵥ x)) = -(star x ⬝ᵥ (A *ᵥ x)) := by
    calc star (star x ⬝ᵥ (A *ᵥ x))
        = star (A *ᵥ x) ⬝ᵥ star (star x) := (Matrix.star_dotProduct_star (A *ᵥ x) (star x)).symm
      _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by rw [star_star, Matrix.star_mulVec]
      _ = -(star x ⬝ᵥ (A *ᵥ x)) := by
          rw [hA, Matrix.vecMul_neg, neg_dotProduct, Matrix.dotProduct_mulVec]
  have hre : (star x ⬝ᵥ (A *ᵥ x)).re = -(star x ⬝ᵥ (A *ᵥ x)).re := by
    simpa only [Complex.star_def, Complex.conj_re, Complex.neg_re] using congrArg Complex.re hstar
  linarith

/-- Symmetric purely imaginary matrices have zero quadratic-form real part. -/
theorem IsSymmPureImag.star_dotProduct_mulVec_re_eq_zero {n : Type*} [Fintype n]
    {Z_I : Matrix n n ℂ} (hZ : IsSymmPureImag Z_I) (x : n → ℂ) :
    (star x ⬝ᵥ (Z_I *ᵥ x)).re = 0 :=
  star_dotProduct_mulVec_re_eq_zero_of_conjTranspose_eq_neg hZ.conjTranspose_eq_neg x

/-- Group-connected BD-RIS impedance matrices have zero quadratic-form real part. -/
theorem IsGroupBDRISImpedance.star_dotProduct_mulVec_re_eq_zero {G Mbar : ℕ}
    {Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ} (hZ : IsGroupBDRISImpedance Z_I)
    (x : Fin (G * Mbar) → ℂ) :
    (star x ⬝ᵥ (Z_I *ᵥ x)).re = 0 :=
  star_dotProduct_mulVec_re_eq_zero_of_conjTranspose_eq_neg hZ.conjTranspose_eq_neg x

/-- Every strictly passive matrix is invertible. -/
theorem isUnit_of_isStrictlyPassive {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsStrictlyPassive A) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := hA.re_pos hx0
  rw [hAx, dotProduct_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Adding a skew-Hermitian matrix preserves strict passivity. -/
theorem isStrictlyPassive_add_of_conjTranspose_eq_neg {n : Type*} [Fintype n]
    {Z_II Z_I : Matrix n n ℂ} (hII : IsStrictlyPassive Z_II) (hI : Z_Iᴴ = -Z_I) :
    IsStrictlyPassive (Z_II + Z_I) := fun x hx ↦ by
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    star_dotProduct_mulVec_re_eq_zero_of_conjTranspose_eq_neg hI x, add_zero]
  exact hII.re_pos hx

/-- If `Z_II` is strictly passive and `Z_I` is skew-Hermitian, `Z_II + Z_I` is invertible. -/
theorem isUnit_add_of_conjTranspose_eq_neg {n : Type*} [Fintype n] [DecidableEq n]
    {Z_II Z_I : Matrix n n ℂ} (hII : IsStrictlyPassive Z_II) (hI : Z_Iᴴ = -Z_I) :
    IsUnit (Z_II + Z_I) :=
  isUnit_of_isStrictlyPassive (isStrictlyPassive_add_of_conjTranspose_eq_neg hII hI)

/-- If `Z_II` is strictly passive and `Z_I` satisfies `IsGroupBDRISImpedance`, then
`Z_II + Z_I` is strictly passive. -/
theorem isStrictlyPassive_add_of_isGroupBDRIS {G Mbar : ℕ}
    {Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hII : IsStrictlyPassive Z_II) (hI : IsGroupBDRISImpedance Z_I) :
    IsStrictlyPassive (Z_II + Z_I) :=
  isStrictlyPassive_add_of_conjTranspose_eq_neg hII hI.conjTranspose_eq_neg

/-- If `Z_II` is strictly passive and `Z_I` satisfies `IsGroupBDRISImpedance`, then
`Z_II + Z_I` is invertible. -/
theorem isUnit_add_of_isStrictlyPassive_of_isGroupBDRIS {G Mbar : ℕ}
    {Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hII : IsStrictlyPassive Z_II) (hI : IsGroupBDRISImpedance Z_I) :
    IsUnit (Z_II + Z_I) :=
  isUnit_of_isStrictlyPassive (isStrictlyPassive_add_of_isGroupBDRIS hII hI)

private lemma star_dotProduct_self_re_pos {n : Type*} [Fintype n] {x : n → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ x).re := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : n, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  have hterm : ∀ i : n, 0 ≤ (star (x i) * x i).re := fun i ↦ by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add]
    nlinarith
  have hpos : 0 < (star (x i₀) * x i₀).re := by
    simpa only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add, Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hi₀
  rw [dotProduct, Complex.re_sum]
  exact Finset.sum_pos' (fun i _ ↦ hterm i) ⟨i₀, Finset.mem_univ i₀, hpos⟩

/-- Adding a positive real multiple of the identity to a passive matrix yields strict
passivity. -/
theorem isStrictlyPassive_add_ofReal_of_isPassive {n : Type*} [Fintype n] [DecidableEq n]
    {Z_II : Matrix n n ℂ} (hII : IsPassive Z_II) {Z₀ : ℝ} (hZ₀ : 0 < Z₀) :
    IsStrictlyPassive (Z_II + (Z₀ : ℂ) • 1) := fun x hx ↦ by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
  exact add_pos_of_nonneg_of_pos (hII.re_nonneg x) (mul_pos hZ₀ (star_dotProduct_self_re_pos hx))

/-- If `Z_II` is passive and `0 < Z₀` is real, then `Z_II + Z₀ • 1` is invertible. -/
theorem isUnit_add_ofReal_of_isPassive {n : Type*} [Fintype n] [DecidableEq n]
    {Z_II : Matrix n n ℂ} (hII : IsPassive Z_II) {Z₀ : ℝ} (hZ₀ : 0 < Z₀) :
    IsUnit (Z_II + (Z₀ : ℂ) • 1) :=
  isUnit_of_isStrictlyPassive (isStrictlyPassive_add_ofReal_of_isPassive hII hZ₀)

end Passivity

/-! ### 3. Matched Source and Load Termination -/

section MatchedTermination

/-- Matched scalar impedance `Z₀ • 1` has zero reflection matrix for every `Z₀ : ℂ`. -/
@[simp]
theorem reflectionCoeff_smul_one {n : Type*} [Fintype n] [DecidableEq n] (Z₀ : ℂ) :
    reflectionCoeff Z₀ (Z₀ • (1 : Matrix n n ℂ)) = 0 := by
  rw [reflectionCoeff_def, sub_self, Matrix.mul_zero]

/-- Matched source and load impedances `Z_T = Z₀ • 1` and `Z_R = Z₀ • 1` yield vanishing
transmitter and receiver reflection matrices. -/
theorem assumption1_gamma_zero {N K : ℕ} {Z₀ : ℂ}
    {Z_T : Matrix (Fin N) (Fin N) ℂ} {Z_R : Matrix (Fin K) (Fin K) ℂ}
    (hT : Z_T = Z₀ • 1) (hR : Z_R = Z₀ • 1) :
    reflectionCoeff Z₀ Z_T = 0 ∧ reflectionCoeff Z₀ Z_R = 0 := by
  subst hT; subst hR
  exact ⟨reflectionCoeff_smul_one Z₀, reflectionCoeff_smul_one Z₀⟩

end MatchedTermination

/-! ### 4. Block Impedance Matrix and Unilateral Scattering Formulae -/

section BlockImpedanceModel

/-- Three-port block matrix on `Fin (N + M + K)` assembled from nine port blocks via
`portEquiv N M K`. -/
def blockImpedance {N M K : ℕ}
    (Z_TT : Matrix (Fin N) (Fin N) ℂ) (Z_TI : Matrix (Fin N) (Fin M) ℂ)
    (Z_TR : Matrix (Fin N) (Fin K) ℂ) (Z_IT : Matrix (Fin M) (Fin N) ℂ)
    (Z_II : Matrix (Fin M) (Fin M) ℂ) (Z_IR : Matrix (Fin M) (Fin K) ℂ)
    (Z_RT : Matrix (Fin K) (Fin N) ℂ) (Z_RI : Matrix (Fin K) (Fin M) ℂ)
    (Z_RR : Matrix (Fin K) (Fin K) ℂ) :
    Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ :=
  (Matrix.fromBlocks3 Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR).reindex
    (portEquiv N M K) (portEquiv N M K)

/-- Definitional unfolding of `blockImpedance`. -/
theorem blockImpedance_def {N M K : ℕ} (Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) :
    blockImpedance (N := N) (M := M) (K := K) Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR =
      (Matrix.fromBlocks3 Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR).reindex
        (portEquiv N M K) (portEquiv N M K) := by rfl

/-- Evaluation of `blockImpedance` after reindexing back along `(portEquiv N M K).symm`. -/
theorem blockImpedance_reindex_symm {N M K : ℕ} (Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) :
    (blockImpedance (N := N) (M := M) (K := K)
        Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR).reindex
        (portEquiv N M K).symm (portEquiv N M K).symm =
      Matrix.fromBlocks3 Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR := by
  ext r c; simp [blockImpedance_def]

/-- Extract the transmitter-to-transmitter `(N × N)` block from a `(N + M + K)`-port matrix. -/
def blockTT (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inl i))) (portEquiv N M K (Sum.inl (Sum.inl j)))

/-- Extract the RIS-to-transmitter `(N × M)` block from a `(N + M + K)`-port matrix. -/
def blockTI (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    Matrix (Fin N) (Fin M) ℂ :=
  fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inl i))) (portEquiv N M K (Sum.inl (Sum.inr j)))

/-- Extract the receiver-to-transmitter `(N × K)` block from a `(N + M + K)`-port matrix. -/
def blockTR (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    Matrix (Fin N) (Fin K) ℂ :=
  fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inl i))) (portEquiv N M K (Sum.inr j))

/-- Extract the transmitter-to-RIS `(M × N)` block from a `(N + M + K)`-port matrix. -/
def blockIT (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inr i))) (portEquiv N M K (Sum.inl (Sum.inl j)))

/-- Extract the RIS-to-RIS `(M × M)` block from a `(N + M + K)`-port matrix. -/
def blockII (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inr i))) (portEquiv N M K (Sum.inl (Sum.inr j)))

/-- Extract the receiver-to-RIS `(M × K)` block from a `(N + M + K)`-port matrix. -/
def blockIR (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    Matrix (Fin M) (Fin K) ℂ :=
  fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inr i))) (portEquiv N M K (Sum.inr j))

/-- Extract the transmitter-to-receiver `(K × N)` block from a `(N + M + K)`-port matrix. -/
def blockRT (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    Matrix (Fin K) (Fin N) ℂ :=
  fun i j ↦ A (portEquiv N M K (Sum.inr i)) (portEquiv N M K (Sum.inl (Sum.inl j)))

/-- Extract the RIS-to-receiver `(K × M)` block from a `(N + M + K)`-port matrix. -/
def blockRI (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    Matrix (Fin K) (Fin M) ℂ :=
  fun i j ↦ A (portEquiv N M K (Sum.inr i)) (portEquiv N M K (Sum.inl (Sum.inr j)))

/-- Extract the receiver-to-receiver `(K × K)` block from a `(N + M + K)`-port matrix. -/
def blockRR (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  fun i j ↦ A (portEquiv N M K (Sum.inr i)) (portEquiv N M K (Sum.inr j))

/-- Definitional unfolding of `blockTT`. -/
theorem blockTT_def (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    blockTT N M K A = fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inl i)))
      (portEquiv N M K (Sum.inl (Sum.inl j))) := by rfl

/-- Definitional unfolding of `blockTI`. -/
theorem blockTI_def (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    blockTI N M K A = fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inl i)))
      (portEquiv N M K (Sum.inl (Sum.inr j))) := by rfl

/-- Definitional unfolding of `blockTR`. -/
theorem blockTR_def (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    blockTR N M K A = fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inl i)))
      (portEquiv N M K (Sum.inr j)) := by rfl

/-- Definitional unfolding of `blockIT`. -/
theorem blockIT_def (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    blockIT N M K A = fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inr i)))
      (portEquiv N M K (Sum.inl (Sum.inl j))) := by rfl

/-- Definitional unfolding of `blockII`. -/
theorem blockII_def (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    blockII N M K A = fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inr i)))
      (portEquiv N M K (Sum.inl (Sum.inr j))) := by rfl

/-- Definitional unfolding of `blockIR`. -/
theorem blockIR_def (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    blockIR N M K A = fun i j ↦ A (portEquiv N M K (Sum.inl (Sum.inr i)))
      (portEquiv N M K (Sum.inr j)) := by rfl

/-- Definitional unfolding of `blockRT`. -/
theorem blockRT_def (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    blockRT N M K A = fun i j ↦ A (portEquiv N M K (Sum.inr i))
      (portEquiv N M K (Sum.inl (Sum.inl j))) := by rfl

/-- Definitional unfolding of `blockRI`. -/
theorem blockRI_def (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    blockRI N M K A = fun i j ↦ A (portEquiv N M K (Sum.inr i))
      (portEquiv N M K (Sum.inl (Sum.inr j))) := by rfl

/-- Definitional unfolding of `blockRR`. -/
theorem blockRR_def (N M K : ℕ) (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    blockRR N M K A = fun i j ↦ A (portEquiv N M K (Sum.inr i))
      (portEquiv N M K (Sum.inr j)) := by rfl

/-- Pointwise evaluation of `blockTT` on `blockImpedance`. -/
@[simp] theorem blockTT_blockImpedance {N M K : ℕ}
    (Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) :
    blockTT N M K (blockImpedance Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) = Z_TT := by
  ext i j; simp only [blockTT_def, blockImpedance_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks3_apply₁₁]

/-- Pointwise evaluation of `blockTI` on `blockImpedance`. -/
@[simp] theorem blockTI_blockImpedance {N M K : ℕ}
    (Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) :
    blockTI N M K (blockImpedance Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) = Z_TI := by
  ext i j; simp only [blockTI_def, blockImpedance_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks3_apply₁₂]

/-- Pointwise evaluation of `blockTR` on `blockImpedance`. -/
@[simp] theorem blockTR_blockImpedance {N M K : ℕ}
    (Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) :
    blockTR N M K (blockImpedance Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) = Z_TR := by
  ext i j; simp only [blockTR_def, blockImpedance_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks3_apply₁₃]

/-- Pointwise evaluation of `blockIT` on `blockImpedance`. -/
@[simp] theorem blockIT_blockImpedance {N M K : ℕ}
    (Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) :
    blockIT N M K (blockImpedance Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) = Z_IT := by
  ext i j; simp only [blockIT_def, blockImpedance_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks3_apply₂₁]

/-- Pointwise evaluation of `blockII` on `blockImpedance`. -/
@[simp] theorem blockII_blockImpedance {N M K : ℕ}
    (Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) :
    blockII N M K (blockImpedance Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) = Z_II := by
  ext i j; simp only [blockII_def, blockImpedance_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks3_apply₂₂]

/-- Pointwise evaluation of `blockIR` on `blockImpedance`. -/
@[simp] theorem blockIR_blockImpedance {N M K : ℕ}
    (Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) :
    blockIR N M K (blockImpedance Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) = Z_IR := by
  ext i j; simp only [blockIR_def, blockImpedance_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks3_apply₂₃]

/-- Pointwise evaluation of `blockRT` on `blockImpedance`. -/
@[simp] theorem blockRT_blockImpedance {N M K : ℕ}
    (Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) :
    blockRT N M K (blockImpedance Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) = Z_RT := by
  ext i j; simp only [blockRT_def, blockImpedance_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks3_apply₃₁]

/-- Pointwise evaluation of `blockRI` on `blockImpedance`. -/
@[simp] theorem blockRI_blockImpedance {N M K : ℕ}
    (Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) :
    blockRI N M K (blockImpedance Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) = Z_RI := by
  ext i j; simp only [blockRI_def, blockImpedance_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks3_apply₃₂]

/-- Pointwise evaluation of `blockRR` on `blockImpedance`. -/
@[simp] theorem blockRR_blockImpedance {N M K : ℕ}
    (Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) :
    blockRR N M K (blockImpedance Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR) = Z_RR := by
  ext i j; simp only [blockRR_def, blockImpedance_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks3_apply₃₃]

/-- Reconstruction of any `(N + M + K)`-port matrix from its nine sub-blocks. -/
theorem eq_blockImpedance {N M K : ℕ} (A : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) :
    A = blockImpedance (blockTT N M K A) (blockTI N M K A) (blockTR N M K A)
      (blockIT N M K A) (blockII N M K A) (blockIR N M K A)
      (blockRT N M K A) (blockRI N M K A) (blockRR N M K A) := by
  rw [blockImpedance_def]; ext r c; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hr := Equiv.apply_symm_apply (portEquiv N M K) r
  have hc := Equiv.apply_symm_apply (portEquiv N M K) c
  conv_lhs => rw [← hr, ← hc]
  generalize (portEquiv N M K).symm r = xr; generalize (portEquiv N M K).symm c = xc
  rcases xr with (i | i) | i <;> rcases xc with (j | j) | j
  · rw [Matrix.fromBlocks3_apply₁₁, blockTT_def]
  · rw [Matrix.fromBlocks3_apply₁₂, blockTI_def]
  · rw [Matrix.fromBlocks3_apply₁₃, blockTR_def]
  · rw [Matrix.fromBlocks3_apply₂₁, blockIT_def]
  · rw [Matrix.fromBlocks3_apply₂₂, blockII_def]
  · rw [Matrix.fromBlocks3_apply₂₃, blockIR_def]
  · rw [Matrix.fromBlocks3_apply₃₁, blockRT_def]
  · rw [Matrix.fromBlocks3_apply₃₂, blockRI_def]
  · rw [Matrix.fromBlocks3_apply₃₃, blockRR_def]

/-- Block-diagonal identity inside `blockImpedance`. -/
@[simp] theorem blockImpedance_one (N M K : ℕ) :
    blockImpedance (1 : Matrix (Fin N) (Fin N) ℂ) 0 0 0 (1 : Matrix (Fin M) (Fin M) ℂ)
      0 0 0 (1 : Matrix (Fin K) (Fin K) ℂ) = 1 := by
  rw [blockImpedance_def, Matrix.fromBlocks3_one]
  ext r c; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
    (portEquiv N M K).symm.injective.eq_iff]

/-- Addition of `blockImpedance` matrices acts blockwise. -/
theorem blockImpedance_add {N M K : ℕ}
    (A₁₁ B₁₁ : Matrix (Fin N) (Fin N) ℂ) (A₁₂ B₁₂ : Matrix (Fin N) (Fin M) ℂ)
    (A₁₃ B₁₃ : Matrix (Fin N) (Fin K) ℂ) (A₂₁ B₂₁ : Matrix (Fin M) (Fin N) ℂ)
    (A₂₂ B₂₂ : Matrix (Fin M) (Fin M) ℂ) (A₂₃ B₂₃ : Matrix (Fin M) (Fin K) ℂ)
    (A₃₁ B₃₁ : Matrix (Fin K) (Fin N) ℂ) (A₃₂ B₃₂ : Matrix (Fin K) (Fin M) ℂ)
    (A₃₃ B₃₃ : Matrix (Fin K) (Fin K) ℂ) :
    blockImpedance A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ +
      blockImpedance B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ =
      blockImpedance (A₁₁ + B₁₁) (A₁₂ + B₁₂) (A₁₃ + B₁₃)
        (A₂₁ + B₂₁) (A₂₂ + B₂₂) (A₂₃ + B₂₃) (A₃₁ + B₃₁) (A₃₂ + B₃₂) (A₃₃ + B₃₃) := by
  rw [blockImpedance_def, blockImpedance_def, blockImpedance_def, ← Matrix.fromBlocks3_add]; rfl

/-- Subtraction of `blockImpedance` matrices acts blockwise. -/
theorem blockImpedance_sub {N M K : ℕ}
    (A₁₁ B₁₁ : Matrix (Fin N) (Fin N) ℂ) (A₁₂ B₁₂ : Matrix (Fin N) (Fin M) ℂ)
    (A₁₃ B₁₃ : Matrix (Fin N) (Fin K) ℂ) (A₂₁ B₂₁ : Matrix (Fin M) (Fin N) ℂ)
    (A₂₂ B₂₂ : Matrix (Fin M) (Fin M) ℂ) (A₂₃ B₂₃ : Matrix (Fin M) (Fin K) ℂ)
    (A₃₁ B₃₁ : Matrix (Fin K) (Fin N) ℂ) (A₃₂ B₃₂ : Matrix (Fin K) (Fin M) ℂ)
    (A₃₃ B₃₃ : Matrix (Fin K) (Fin K) ℂ) :
    blockImpedance A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ -
      blockImpedance B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ =
      blockImpedance (A₁₁ - B₁₁) (A₁₂ - B₁₂) (A₁₃ - B₁₃)
        (A₂₁ - B₂₁) (A₂₂ - B₂₂) (A₂₃ - B₂₃) (A₃₁ - B₃₁) (A₃₂ - B₃₂) (A₃₃ - B₃₃) := by
  rw [blockImpedance_def, blockImpedance_def, blockImpedance_def, ← Matrix.fromBlocks3_sub]; rfl

/-- Scalar multiplication of `blockImpedance` acts blockwise. -/
theorem blockImpedance_smul {N M K : ℕ} (c : ℂ)
    (A₁₁ : Matrix (Fin N) (Fin N) ℂ) (A₁₂ : Matrix (Fin N) (Fin M) ℂ)
    (A₁₃ : Matrix (Fin N) (Fin K) ℂ) (A₂₁ : Matrix (Fin M) (Fin N) ℂ)
    (A₂₂ : Matrix (Fin M) (Fin M) ℂ) (A₂₃ : Matrix (Fin M) (Fin K) ℂ)
    (A₃₁ : Matrix (Fin K) (Fin N) ℂ) (A₃₂ : Matrix (Fin K) (Fin M) ℂ)
    (A₃₃ : Matrix (Fin K) (Fin K) ℂ) :
    c • blockImpedance A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ =
      blockImpedance (c • A₁₁) (c • A₁₂) (c • A₁₃)
        (c • A₂₁) (c • A₂₂) (c • A₂₃) (c • A₃₁) (c • A₃₂) (c • A₃₃) := by
  rw [blockImpedance_def, blockImpedance_def, ← Matrix.fromBlocks3_smul]; rfl

/-- Product of two `blockImpedance` matrices acts via `Matrix.fromBlocks3_mul`. -/
theorem blockImpedance_mul {N M K : ℕ}
    (A₁₁ B₁₁ : Matrix (Fin N) (Fin N) ℂ) (A₁₂ B₁₂ : Matrix (Fin N) (Fin M) ℂ)
    (A₁₃ B₁₃ : Matrix (Fin N) (Fin K) ℂ) (A₂₁ B₂₁ : Matrix (Fin M) (Fin N) ℂ)
    (A₂₂ B₂₂ : Matrix (Fin M) (Fin M) ℂ) (A₂₃ B₂₃ : Matrix (Fin M) (Fin K) ℂ)
    (A₃₁ B₃₁ : Matrix (Fin K) (Fin N) ℂ) (A₃₂ B₃₂ : Matrix (Fin K) (Fin M) ℂ)
    (A₃₃ B₃₃ : Matrix (Fin K) (Fin K) ℂ) :
    blockImpedance A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *
      blockImpedance B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ =
      blockImpedance
        (A₁₁ * B₁₁ + A₁₂ * B₂₁ + A₁₃ * B₃₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂ + A₁₃ * B₃₂)
        (A₁₁ * B₁₃ + A₁₂ * B₂₃ + A₁₃ * B₃₃) (A₂₁ * B₁₁ + A₂₂ * B₂₁ + A₂₃ * B₃₁)
        (A₂₁ * B₁₂ + A₂₂ * B₂₂ + A₂₃ * B₃₂) (A₂₁ * B₁₃ + A₂₂ * B₂₃ + A₂₃ * B₃₃)
        (A₃₁ * B₁₁ + A₃₂ * B₂₁ + A₃₃ * B₃₁) (A₃₁ * B₁₂ + A₃₂ * B₂₂ + A₃₃ * B₃₂)
        (A₃₁ * B₁₃ + A₃₂ * B₂₃ + A₃₃ * B₃₃) := by
  rw [blockImpedance_def, blockImpedance_def, blockImpedance_def]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks3_mul]

/-- Reindexing along `portEquiv N M K` preserves invertibility. -/
theorem isUnit_reindex_portEquiv_iff {N M K : ℕ}
    (A : Matrix ((Fin N ⊕ Fin M) ⊕ Fin K) ((Fin N ⊕ Fin M) ⊕ Fin K) ℂ) :
    IsUnit (A.reindex (portEquiv N M K) (portEquiv N M K)) ↔ IsUnit A := by
  simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]

/-- Invertibility of the unilateral `(Z + Z₀ • 1)` impedance matrix under matched source and
load antennas. -/
theorem isUnit_blockImpedance_add_smul_one_of_unilateral {N M K : ℕ} {Z₀ : ℂ}
    (hZ₀ : 2 * Z₀ ≠ 0)
    (Z_IT : Matrix (Fin M) (Fin N) ℂ) (Z_II : Matrix (Fin M) (Fin M) ℂ)
    (Z_RT : Matrix (Fin K) (Fin N) ℂ) (Z_RI : Matrix (Fin K) (Fin M) ℂ)
    (hZ_II : IsUnit (Z_II + Z₀ • 1)) :
    IsUnit (blockImpedance (Z₀ • 1) 0 0 Z_IT Z_II 0 Z_RT Z_RI (Z₀ • 1) + Z₀ • 1) := by
  have hadd :
      blockImpedance (Z₀ • 1) 0 0 Z_IT Z_II 0 Z_RT Z_RI (Z₀ • 1) + Z₀ • 1 =
        blockImpedance ((2 * Z₀) • 1) 0 0 Z_IT (Z_II + Z₀ • 1) 0
          Z_RT Z_RI ((2 * Z₀) • 1) := by
    rw [← blockImpedance_one N M K, blockImpedance_smul, blockImpedance_add,
      ← add_smul, ← two_mul Z₀, ← add_smul, ← two_mul Z₀]
    simp only [add_zero, smul_zero]
  rw [hadd, blockImpedance_def, isUnit_reindex_portEquiv_iff,
    Matrix.isUnit_fromBlocks3_lowerTriangular_iff]
  have h2Z₀ : IsUnit (2 * Z₀) := isUnit_iff_ne_zero.mpr hZ₀
  have hN : IsUnit ((2 * Z₀) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact h2Z₀.map (algebraMap ℂ _)
  have hK : IsUnit ((2 * Z₀) • (1 : Matrix (Fin K) (Fin K) ℂ)) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact h2Z₀.map (algebraMap ℂ _)
  exact ⟨hN, hZ_II, hK⟩

/-- Explicit unilateral scattering matrix from the impedance matrix under matched antennas and
unilateral propagation. -/
theorem reflectionCoeff_blockImpedance_unilateral {N M K : ℕ} {Z₀ : ℂ}
    (hZ₀ : 2 * Z₀ ≠ 0)
    (Z_IT : Matrix (Fin M) (Fin N) ℂ) (Z_II : Matrix (Fin M) (Fin M) ℂ)
    (Z_RT : Matrix (Fin K) (Fin N) ℂ) (Z_RI : Matrix (Fin K) (Fin M) ℂ)
    (hZ_II : IsUnit (Z_II + Z₀ • 1)) :
    let Z := blockImpedance (Z₀ • 1) 0 0 Z_IT Z_II 0 Z_RT Z_RI (Z₀ • 1)
    let S_II := (Z_II + Z₀ • 1)⁻¹ * (Z_II - Z₀ • 1)
    let S_RI := ((2 * Z₀)⁻¹ • Z_RI) * (1 - S_II)
    let S_IT := (Z_II + Z₀ • 1)⁻¹ * Z_IT
    let S_RT := (2 * Z₀)⁻¹ • Z_RT - ((2 * Z₀)⁻¹ • Z_RI) * (Z_II + Z₀ • 1)⁻¹ * Z_IT
    reflectionCoeff Z₀ Z = blockImpedance 0 0 0 S_IT S_II 0 S_RT S_RI 0 := by
  intro Z S_II S_RI S_IT S_RT
  set c : ℂ := (2 * Z₀)⁻¹
  set A : Matrix (Fin M) (Fin M) ℂ := Z_II + Z₀ • 1
  have hdetA : IsUnit A.det := (A.isUnit_iff_isUnit_det).mp hZ_II
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdetA
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdetA
  have h2c : (2 * Z₀) * c = 1 := mul_inv_cancel₀ hZ₀
  have hc2 : c * (2 * Z₀) = 1 := inv_mul_cancel₀ hZ₀
  have hplus : Z + Z₀ • 1 =
      blockImpedance ((2 * Z₀) • 1) 0 0 Z_IT A 0 Z_RT Z_RI ((2 * Z₀) • 1) := by
    rw [← blockImpedance_one N M K, blockImpedance_smul, blockImpedance_add,
      ← add_smul, ← two_mul Z₀, ← add_smul, ← two_mul Z₀]
    simp only [add_zero, smul_zero, A]
  have hminus : Z - Z₀ • 1 =
      blockImpedance 0 0 0 Z_IT (Z_II - Z₀ • 1) 0 Z_RT Z_RI 0 := by
    rw [← blockImpedance_one N M K, blockImpedance_smul, blockImpedance_sub]
    simp only [sub_zero, smul_zero, sub_self]
  set Minv := blockImpedance (c • (1 : Matrix (Fin N) (Fin N) ℂ)) 0 0
    (-(c • (A⁻¹ * Z_IT))) A⁻¹ 0
    (-(c ^ 2 • Z_RT) + c ^ 2 • (Z_RI * A⁻¹ * Z_IT)) (-(c • (Z_RI * A⁻¹)))
    (c • (1 : Matrix (Fin K) (Fin K) ℂ))
  have hinv_eq : (Z + Z₀ • 1)⁻¹ = Minv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hplus, blockImpedance_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_zero,
      neg_zero, hA_mul]
    have h21 : c • Z_IT + -(c • (A * (A⁻¹ * Z_IT))) = 0 := by
      rw [← Matrix.mul_assoc, hA_mul, Matrix.one_mul, add_neg_cancel]
    have h31 : c • Z_RT + -(c • (Z_RI * (A⁻¹ * Z_IT))) +
        (2 * Z₀) • (-(c ^ 2 • Z_RT) + c ^ 2 • (Z_RI * A⁻¹ * Z_IT)) = 0 := by
      have hc_sq : (2 * Z₀) * c ^ 2 = c := by rw [sq, ← mul_assoc, h2c, one_mul]
      rw [smul_add, smul_neg, smul_smul, smul_smul, hc_sq, ← Matrix.mul_assoc]; abel
    simp only [hc2, one_smul, add_neg_cancel, h21, h31, blockImpedance_one]
  rw [reflectionCoeff_def, hinv_eq, hminus, blockImpedance_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
    Matrix.one_mul]
  have h1S : 1 - S_II = (2 * Z₀) • A⁻¹ := by
    have hZII : Z_II - Z₀ • (1 : Matrix (Fin M) (Fin M) ℂ) = A - (2 * Z₀) • 1 := by
      rw [two_mul, add_smul]; simp only [A]; abel
    rw [show S_II = A⁻¹ * (Z_II - Z₀ • 1) from rfl, hZII, Matrix.mul_sub, hA_inv,
      Matrix.mul_smul, Matrix.mul_one, sub_sub_cancel]
  have h32' : -(c • (Z_RI * A⁻¹)) * (Z_II - Z₀ • 1) + c • Z_RI = S_RI := by
    have hsub : Z_RI * (A⁻¹ * (Z_II - Z₀ • 1)) + Z_RI * ((2 * Z₀) • A⁻¹) = Z_RI := by
      rw [← show S_II = A⁻¹ * (Z_II - Z₀ • 1) from rfl, ← h1S, ← Matrix.mul_add,
        add_sub_cancel, Matrix.mul_one]
    have hsub_c : c • (Z_RI * (A⁻¹ * (Z_II - Z₀ • 1))) + Z_RI * A⁻¹ = c • Z_RI := by
      rw [← one_smul ℂ (Z_RI * A⁻¹), ← hc2, ← smul_smul, ← smul_add, ← Matrix.mul_smul, hsub]
    rw [show S_RI = (c • Z_RI) * (1 - S_II) from rfl, h1S, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hc2, one_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc, ← hsub_c]
    abel
  have h31' : -(c • (Z_RI * A⁻¹)) * Z_IT + c • Z_RT = S_RT := by
    simp only [show S_RT = c • Z_RT - (c • Z_RI) * A⁻¹ * Z_IT from rfl, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  rw [h32', h31']

/-- Unilateral zero blocks of `reflectionCoeff Z₀ Z` under matched antennas and unilateral
impedance coupling. -/
theorem result1_zero_blocks {N M K : ℕ} {Z₀ : ℂ} (hZ₀ : 2 * Z₀ ≠ 0)
    (Z_IT : Matrix (Fin M) (Fin N) ℂ) (Z_II : Matrix (Fin M) (Fin M) ℂ)
    (Z_RT : Matrix (Fin K) (Fin N) ℂ) (Z_RI : Matrix (Fin K) (Fin M) ℂ)
    (hZ_II : IsUnit (Z_II + Z₀ • 1)) :
    let S := reflectionCoeff Z₀ (blockImpedance (Z₀ • 1) 0 0 Z_IT Z_II 0 Z_RT Z_RI (Z₀ • 1))
    blockTT N M K S = 0 ∧ blockTI N M K S = 0 ∧ blockTR N M K S = 0 ∧
      blockIR N M K S = 0 ∧ blockRR N M K S = 0 := by
  intro S
  have hS := reflectionCoeff_blockImpedance_unilateral hZ₀ Z_IT Z_II Z_RT Z_RI hZ_II
  change S = _ at hS
  rw [hS]; simp

/-- Closed-form nonzero scattering blocks in terms of the impedance sub-matrices under
matched antennas and unilateral coupling. -/
theorem result2_s2z {N M K : ℕ} {Z₀ : ℂ} (hZ₀ : 2 * Z₀ ≠ 0)
    (Z_IT : Matrix (Fin M) (Fin N) ℂ) (Z_II : Matrix (Fin M) (Fin M) ℂ)
    (Z_RT : Matrix (Fin K) (Fin N) ℂ) (Z_RI : Matrix (Fin K) (Fin M) ℂ)
    (hZ_II : IsUnit (Z_II + Z₀ • 1)) :
    let S := reflectionCoeff Z₀ (blockImpedance (Z₀ • 1) 0 0 Z_IT Z_II 0 Z_RT Z_RI (Z₀ • 1))
    blockRI N M K S = ((2 * Z₀)⁻¹ • Z_RI) * (1 - (Z_II + Z₀ • 1)⁻¹ * (Z_II - Z₀ • 1)) ∧
      blockII N M K S = (Z_II + Z₀ • 1)⁻¹ * (Z_II - Z₀ • 1) ∧
      blockIT N M K S = (Z_II + Z₀ • 1)⁻¹ * Z_IT ∧
      blockRT N M K S =
        (2 * Z₀)⁻¹ • Z_RT - ((2 * Z₀)⁻¹ • Z_RI) * (Z_II + Z₀ • 1)⁻¹ * Z_IT := by
  intro S
  have hS := reflectionCoeff_blockImpedance_unilateral hZ₀ Z_IT Z_II Z_RT Z_RI hZ_II
  change S = _ at hS
  rw [hS]; simp

end BlockImpedanceModel

/-! ### 5. Simplification of the General Channel Model to the Unilateral Scattering Model -/

section GeneralChannelReduction

/-- When source and load reflections vanish and `S` is block lower-triangular with vanishing
diagonal transmitter and receiver blocks, `1 - Γ * S` is invertible. -/
theorem isUnit_one_sub_blkdiag_mul_of_lowerTriangular {N M K : ℕ}
    (Θ : Matrix (Fin M) (Fin M) ℂ)
    {S : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ}
    (hTT : blockTT N M K S = 0) (hTI : blockTI N M K S = 0) (hTR : blockTR N M K S = 0)
    (hIR : blockIR N M K S = 0) (hRR : blockRR N M K S = 0)
    (hInv : IsUnit (1 - Θ * blockII N M K S)) :
    let Γ := blockImpedance (0 : Matrix (Fin N) (Fin N) ℂ) 0 0 0 Θ 0 0 0
      (0 : Matrix (Fin K) (Fin K) ℂ)
    IsUnit (1 - Γ * S) := by
  intro Γ
  have hS : S = blockImpedance 0 0 0 (blockIT N M K S) (blockII N M K S) 0
      (blockRT N M K S) (blockRI N M K S) 0 := by
    conv_lhs => rw [eq_blockImpedance S]
    rw [hTT, hTI, hTR, hIR, hRR]
  have h1 : 1 - Γ * S =
      blockImpedance 1 0 0 (-(Θ * blockIT N M K S)) (1 - Θ * blockII N M K S) 0 0 0 1 := by
    rw [hS]; simp only [Γ]
    rw [blockImpedance_mul, ← blockImpedance_one N M K, blockImpedance_sub]; simp
  rw [h1, blockImpedance_def, isUnit_reindex_portEquiv_iff,
    Matrix.isUnit_fromBlocks3_lowerTriangular_iff]
  exact ⟨isUnit_one, hInv, isUnit_one⟩

/-- Explicit transmitter and receiver-transmitter blocks of the scattering transfer matrix
`T = S * (1 - Γ * S)⁻¹` under matched ports and unilateral scattering. -/
theorem scatteringTransfer_lowerTriangular_blocks {N M K : ℕ}
    (Θ : Matrix (Fin M) (Fin M) ℂ)
    {S : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ}
    (hTT : blockTT N M K S = 0) (hTI : blockTI N M K S = 0) (hTR : blockTR N M K S = 0)
    (hIR : blockIR N M K S = 0) (hRR : blockRR N M K S = 0)
    (hInv : IsUnit (1 - Θ * blockII N M K S)) :
    let Γ := blockImpedance (0 : Matrix (Fin N) (Fin N) ℂ) 0 0 0 Θ 0 0 0
      (0 : Matrix (Fin K) (Fin K) ℂ)
    let T := scatteringTransfer S Γ
    blockTT N M K T = 0 ∧
      blockRT N M K T = blockRT N M K S +
        blockRI N M K S * (1 - Θ * blockII N M K S)⁻¹ * Θ * blockIT N M K S := by
  intro Γ T
  set S_IT := blockIT N M K S; set S_II := blockII N M K S
  set S_RT := blockRT N M K S; set S_RI := blockRI N M K S
  set D : Matrix (Fin M) (Fin M) ℂ := 1 - Θ * S_II
  have hD_mul : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D ((D.isUnit_iff_isUnit_det).mp hInv)
  have hS : S = blockImpedance 0 0 0 S_IT S_II 0 S_RT S_RI 0 := by
    conv_lhs => rw [eq_blockImpedance S]
    rw [hTT, hTI, hTR, hIR, hRR]
  have h1GS : 1 - Γ * S = blockImpedance 1 0 0 (-(Θ * S_IT)) D 0 0 0 1 := by
    rw [hS]; simp only [Γ]
    rw [blockImpedance_mul, ← blockImpedance_one N M K, blockImpedance_sub]; simp [D]
  have hinv : (1 - Γ * S)⁻¹ = blockImpedance 1 0 0 (D⁻¹ * (Θ * S_IT)) D⁻¹ 0 0 0 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h1GS, blockImpedance_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, ← Matrix.mul_assoc, hD_mul, neg_add_cancel, blockImpedance_one]
  have hT : T = blockImpedance 0 0 0 (S_IT + S_II * (D⁻¹ * (Θ * S_IT))) (S_II * D⁻¹) 0
      (S_RT + S_RI * (D⁻¹ * (Θ * S_IT))) (S_RI * D⁻¹) 0 := by
    rw [show T = S * (1 - Γ * S)⁻¹ from scatteringTransfer_def S Γ, hinv]
    conv_lhs => rw [hS]
    rw [blockImpedance_mul]; simp
  rw [hT]; refine ⟨by simp, ?_⟩; simp only [blockRT_blockImpedance, Matrix.mul_assoc, D]

/-- Under matched transmitter/receiver terminations and unilateral zero blocks, the general
multiport channel simplifies to `unilateralScatteringChannel`. -/
theorem generalChannel_eq_unilateralScatteringChannel {N M K : ℕ}
    (Θ : Matrix (Fin M) (Fin M) ℂ)
    {S : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ}
    (hTT : blockTT N M K S = 0) (hTI : blockTI N M K S = 0) (hTR : blockTR N M K S = 0)
    (hIR : blockIR N M K S = 0) (hRR : blockRR N M K S = 0)
    (hInv : IsUnit (1 - Θ * blockII N M K S)) :
    generalChannel (0 : Matrix (Fin N) (Fin N) ℂ) Θ (0 : Matrix (Fin K) (Fin K) ℂ) S =
      unilateralScatteringChannel (blockRT N M K S) (blockRI N M K S)
        (blockII N M K S) (blockIT N M K S) Θ := by
  rw [generalChannel_def, unilateralScatteringChannel_def, ← blockImpedance_def]
  dsimp only
  set Γ := blockImpedance (0 : Matrix (Fin N) (Fin N) ℂ) 0 0 0 Θ 0 0 0
    (0 : Matrix (Fin K) (Fin K) ℂ)
  have hT := scatteringTransfer_lowerTriangular_blocks Θ hTT hTI hTR hIR hRR hInv
  change blockTT N M K (scatteringTransfer S Γ) = 0 ∧
    blockRT N M K (scatteringTransfer S Γ) = _ at hT
  have hT_TT : ((fun i j ↦ (scatteringTransfer S Γ).reindex (portEquiv N M K).symm
      (portEquiv N M K).symm (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))) :
      Matrix (Fin N) (Fin N) ℂ) = (0 : Matrix (Fin N) (Fin N) ℂ) := hT.1
  have hT_RT : ((fun k i ↦ (scatteringTransfer S Γ).reindex (portEquiv N M K).symm
      (portEquiv N M K).symm (Sum.inr k) (Sum.inl (Sum.inl i))) :
      Matrix (Fin K) (Fin N) ℂ) = _ := hT.2
  have h1K : ((0 : Matrix (Fin K) (Fin K) ℂ) + 1)⁻¹ = 1 := by
    rw [zero_add]; exact Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have h1N : (1 + (0 : Matrix (Fin N) (Fin N) ℂ) * 0 + 0)⁻¹ = 1 := by
    rw [Matrix.zero_mul, add_zero, add_zero]; exact Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [hT_TT, hT_RT, h1K, h1N, Matrix.one_mul, Matrix.mul_one]

end GeneralChannelReduction

/-! ### 6. Equivalence of Scattering and Impedance Channel Models -/

section ChannelEquivalence

private lemma isUnit_nonsing_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : IsUnit A⁻¹ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
  exact ((A.isUnit_iff_isUnit_det).mp hA).ringInverse

/-- Key algebraic factorization of `1 - Θ * S_II` in terms of `Z_II + Z_I`. -/
theorem one_sub_reflection_mul_sII {M : ℕ} {Z₀ : ℂ}
    {Z_I Z_II : Matrix (Fin M) (Fin M) ℂ}
    (hZ_I : IsUnit (Z_I + Z₀ • 1)) (hZ_II : IsUnit (Z_II + Z₀ • 1)) :
    1 - reflectionCoeff Z₀ Z_I * ((Z_II + Z₀ • 1)⁻¹ * (Z_II - Z₀ • 1)) =
      (Z_I + Z₀ • 1)⁻¹ * ((2 * Z₀) • (Z_II + Z_I)) * (Z_II + Z₀ • 1)⁻¹ := by
  set A_I : Matrix (Fin M) (Fin M) ℂ := Z_I + Z₀ • 1
  set A_II : Matrix (Fin M) (Fin M) ℂ := Z_II + Z₀ • 1
  have hI_inv : A_I⁻¹ * A_I = 1 := nonsing_inv_mul_of_isUnit hZ_I
  have hII_mul : A_II * A_II⁻¹ = 1 := mul_nonsing_inv_of_isUnit hZ_II
  have hΘ : reflectionCoeff Z₀ Z_I = 1 - (2 * Z₀) • A_I⁻¹ :=
    reflectionCoeff_eq_one_sub_two_smul hZ_I
  have hS_II : A_II⁻¹ * (Z_II - Z₀ • 1) = 1 - (2 * Z₀) • A_II⁻¹ := by
    rw [← reflectionCoeff_def Z₀ Z_II]; exact reflectionCoeff_eq_one_sub_two_smul hZ_II
  rw [hΘ, hS_II]
  have h1 : 1 - (1 - (2 * Z₀) • A_I⁻¹) * (1 - (2 * Z₀) • A_II⁻¹) =
      (2 * Z₀) • A_I⁻¹ + (2 * Z₀) • A_II⁻¹ - ((2 * Z₀) * (2 * Z₀)) • (A_I⁻¹ * A_II⁻¹) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]; abel
  have h2 : A_I⁻¹ * ((2 * Z₀) • (Z_II + Z_I)) * A_II⁻¹ =
      (2 * Z₀) • (A_I⁻¹ * (A_II + A_I - (2 * Z₀) • 1) * A_II⁻¹) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 2; rw [two_mul, add_smul]; simp only [A_I, A_II]; abel_nf
  have h3 : A_I⁻¹ * (A_II + A_I - (2 * Z₀) • 1) * A_II⁻¹ =
      A_I⁻¹ + A_II⁻¹ - (2 * Z₀) • (A_I⁻¹ * A_II⁻¹) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, hII_mul, hI_inv,
      Matrix.one_mul]
  rw [h1, h2, h3, smul_sub, smul_add, smul_smul]

/-- Invertibility of `1 - Θ * S_II` from invertibility of `Z_II + Z_I`, `Z_I + Z₀ • 1`, and
`Z_II + Z₀ • 1`. -/
theorem isUnit_one_sub_reflection_mul_sII {M : ℕ} {Z₀ : ℂ} (hZ₀ : 2 * Z₀ ≠ 0)
    {Z_I Z_II : Matrix (Fin M) (Fin M) ℂ}
    (hZ_I : IsUnit (Z_I + Z₀ • 1)) (hZ_II : IsUnit (Z_II + Z₀ • 1))
    (hSum : IsUnit (Z_II + Z_I)) :
    IsUnit (1 - reflectionCoeff Z₀ Z_I * ((Z_II + Z₀ • 1)⁻¹ * (Z_II - Z₀ • 1))) := by
  rw [one_sub_reflection_mul_sII hZ_I hZ_II]
  have h2Z₀ : IsUnit ((2 * Z₀) • (Z_II + Z_I)) := by
    rw [← Matrix.one_mul (Z_II + Z_I), ← Matrix.smul_mul, ← Algebra.algebraMap_eq_smul_one]
    exact ((isUnit_iff_ne_zero.mpr hZ₀).map (algebraMap ℂ _)).mul hSum
  exact ((isUnit_nonsing_inv_of_isUnit hZ_I).mul h2Z₀).mul (isUnit_nonsing_inv_of_isUnit hZ_II)

/-- Equivalence between the unilateral scattering channel and the unilateral impedance channel. -/
theorem unilateralScatteringChannel_eq_unilateralImpedanceChannel {N M K : ℕ} {Z₀ : ℂ}
    (hZ₀ : 2 * Z₀ ≠ 0)
    {Z_RT S_RT : Matrix (Fin K) (Fin N) ℂ} {Z_RI S_RI : Matrix (Fin K) (Fin M) ℂ}
    {Z_II S_II : Matrix (Fin M) (Fin M) ℂ} {Z_IT S_IT : Matrix (Fin M) (Fin N) ℂ}
    {Z_I Θ : Matrix (Fin M) (Fin M) ℂ}
    (hS_RI : S_RI = ((2 * Z₀)⁻¹ • Z_RI) * (1 - S_II))
    (hS_II : S_II = (Z_II + Z₀ • 1)⁻¹ * (Z_II - Z₀ • 1))
    (hS_IT : S_IT = (Z_II + Z₀ • 1)⁻¹ * Z_IT)
    (hS_RT : S_RT = (2 * Z₀)⁻¹ • Z_RT - ((2 * Z₀)⁻¹ • Z_RI) * (Z_II + Z₀ • 1)⁻¹ * Z_IT)
    (hΘ : Θ = reflectionCoeff Z₀ Z_I)
    (hZ_I : IsUnit (Z_I + Z₀ • 1)) (hZ_II : IsUnit (Z_II + Z₀ • 1))
    (hSum : IsUnit (Z_II + Z_I)) :
    unilateralScatteringChannel S_RT S_RI S_II S_IT Θ =
      unilateralImpedanceChannel Z₀ Z_RT Z_RI Z_II Z_IT Z_I := by
  set A_I : Matrix (Fin M) (Fin M) ℂ := Z_I + Z₀ • 1
  set A_II : Matrix (Fin M) (Fin M) ℂ := Z_II + Z₀ • 1
  set S_sum : Matrix (Fin M) (Fin M) ℂ := Z_II + Z_I
  have hI_inv : A_I⁻¹ * A_I = 1 := nonsing_inv_mul_of_isUnit hZ_I
  have hI_mul : A_I * A_I⁻¹ = 1 := mul_nonsing_inv_of_isUnit hZ_I
  have hII_inv : A_II⁻¹ * A_II = 1 := nonsing_inv_mul_of_isUnit hZ_II
  have hII_mul : A_II * A_II⁻¹ = 1 := mul_nonsing_inv_of_isUnit hZ_II
  have hS_inv : S_sum⁻¹ * S_sum = 1 := nonsing_inv_mul_of_isUnit hSum
  have hS_mul : S_sum * S_sum⁻¹ = 1 := mul_nonsing_inv_of_isUnit hSum
  have h1S : 1 - S_II = (2 * Z₀) • A_II⁻¹ := by
    have hZII : Z_II - Z₀ • (1 : Matrix (Fin M) (Fin M) ℂ) = A_II - (2 * Z₀) • 1 := by
      rw [two_mul, add_smul]; simp only [A_II]; abel
    rw [hS_II, hZII, Matrix.mul_sub, hII_inv, Matrix.mul_smul, Matrix.mul_one, sub_sub_cancel]
  have hS_RI' : S_RI = Z_RI * A_II⁻¹ := by
    rw [hS_RI, h1S, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hZ₀, one_smul]
  have hD_inv : (1 - Θ * S_II)⁻¹ = (2 * Z₀)⁻¹ • (A_II * S_sum⁻¹ * A_I) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hΘ, hS_II, one_sub_reflection_mul_sII hZ_I hZ_II]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hZ₀, one_smul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A_II⁻¹ A_II, hII_inv, Matrix.one_mul,
      ← Matrix.mul_assoc S_sum S_sum⁻¹, hS_mul, Matrix.one_mul, hI_inv]
  have hmid : (1 - Θ * S_II)⁻¹ * Θ = (2 * Z₀)⁻¹ • (A_II * S_sum⁻¹ * (Z_I - Z₀ • 1)) := by
    rw [hD_inv, hΘ, reflectionCoeff_def, Matrix.smul_mul]
    congr 1; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A_I A_I⁻¹, hI_mul, Matrix.one_mul]
  have hprod : S_RI * (1 - Θ * S_II)⁻¹ * Θ * S_IT =
      (2 * Z₀)⁻¹ • (Z_RI * (S_sum⁻¹ * (Z_I - Z₀ • 1) * (A_II⁻¹ * Z_IT))) := by
    rw [Matrix.mul_assoc S_RI (1 - Θ * S_II)⁻¹ Θ, hmid, hS_RI', hS_IT,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A_II⁻¹ A_II, hII_inv, Matrix.one_mul]
  have hdiff : S_sum⁻¹ * (Z_I - Z₀ • 1) - 1 = -(S_sum⁻¹ * A_II) := by
    have hlin : (Z_I - Z₀ • 1) - S_sum = -A_II := by simp only [S_sum, A_II]; abel
    calc S_sum⁻¹ * (Z_I - Z₀ • 1) - 1
        = S_sum⁻¹ * (Z_I - Z₀ • 1) - S_sum⁻¹ * S_sum := by rw [hS_inv]
      _ = -(S_sum⁻¹ * A_II) := by rw [← Matrix.mul_sub, hlin, Matrix.mul_neg]
  rw [unilateralScatteringChannel_def, unilateralImpedanceChannel_def, hprod, hS_RT]
  have hcombine :
      ((2 * Z₀)⁻¹ • Z_RT - ((2 * Z₀)⁻¹ • Z_RI) * A_II⁻¹ * Z_IT) +
        (2 * Z₀)⁻¹ • (Z_RI * (S_sum⁻¹ * (Z_I - Z₀ • 1) * (A_II⁻¹ * Z_IT))) =
      (2 * Z₀)⁻¹ • (Z_RT + Z_RI * ((S_sum⁻¹ * (Z_I - Z₀ • 1) - 1) * (A_II⁻¹ * Z_IT))) := by
    conv_lhs => rw [Matrix.smul_mul, Matrix.smul_mul]
    conv_rhs => rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, smul_add, smul_sub]
    simp only [Matrix.mul_assoc]; abel
  rw [hcombine, hdiff, Matrix.neg_mul, Matrix.mul_assoc S_sum⁻¹ A_II (A_II⁻¹ * Z_IT),
    ← Matrix.mul_assoc A_II A_II⁻¹ Z_IT, hII_mul, Matrix.one_mul, Matrix.mul_neg,
    ← sub_eq_add_neg, ← Matrix.mul_assoc]

/-- End-to-end equivalence reducing `generalChannel` directly to `unilateralImpedanceChannel`
under matched terminations, unilateral block zeros, and invertibility assumptions. -/
theorem generalChannel_eq_unilateralImpedanceChannel {N M K : ℕ} {Z₀ : ℂ} (hZ₀ : 2 * Z₀ ≠ 0)
    {Z_T : Matrix (Fin N) (Fin N) ℂ} {Z_R : Matrix (Fin K) (Fin K) ℂ}
    {Z_IT : Matrix (Fin M) (Fin N) ℂ} {Z_II : Matrix (Fin M) (Fin M) ℂ}
    {Z_RT : Matrix (Fin K) (Fin N) ℂ} {Z_RI : Matrix (Fin K) (Fin M) ℂ}
    {Z_I : Matrix (Fin M) (Fin M) ℂ}
    (hT : Z_T = Z₀ • 1) (hR : Z_R = Z₀ • 1)
    (hZ_I : IsUnit (Z_I + Z₀ • 1)) (hZ_II : IsUnit (Z_II + Z₀ • 1))
    (hSum : IsUnit (Z_II + Z_I)) :
    let Γ_T := reflectionCoeff Z₀ Z_T
    let Γ_R := reflectionCoeff Z₀ Z_R
    let Θ := reflectionCoeff Z₀ Z_I
    let Z := blockImpedance (Z₀ • 1) 0 0 Z_IT Z_II 0 Z_RT Z_RI (Z₀ • 1)
    let S := reflectionCoeff Z₀ Z
    generalChannel Γ_T Θ Γ_R S = unilateralImpedanceChannel Z₀ Z_RT Z_RI Z_II Z_IT Z_I := by
  intro Γ_T Γ_R Θ Z S
  obtain ⟨hΓ1, hΓ2⟩ := assumption1_gamma_zero hT hR
  change Γ_T = 0 at hΓ1; change Γ_R = 0 at hΓ2
  obtain ⟨h11, h12, h13, h23, h33⟩ := result1_zero_blocks hZ₀ Z_IT Z_II Z_RT Z_RI hZ_II
  obtain ⟨hRI, hII, hIT, hRT⟩ := result2_s2z hZ₀ Z_IT Z_II Z_RT Z_RI hZ_II
  change blockRI N M K S = _ at hRI; change blockII N M K S = _ at hII
  change blockIT N M K S = _ at hIT; change blockRT N M K S = _ at hRT
  rw [hΓ1, hΓ2, generalChannel_eq_unilateralScatteringChannel Θ h11 h12 h13 h23 h33
    (by rw [hII]; exact isUnit_one_sub_reflection_mul_sII hZ₀ hZ_I hZ_II hSum)]
  exact unilateralScatteringChannel_eq_unilateralImpedanceChannel hZ₀
    (by rw [hII]; exact hRI) hII hIT hRT rfl hZ_I hZ_II hSum

/-- End-to-end passivity version of the multiport channel reduction for group-connected BD-RIS
and strictly passive RIS mutual coupling impedance with positive real reference impedance. -/
theorem generalChannel_eq_unilateralImpedanceChannel_of_passive {N G Mbar K : ℕ} {Z₀ : ℝ}
    (hZ₀ : 0 < Z₀)
    {Z_T : Matrix (Fin N) (Fin N) ℂ} {Z_R : Matrix (Fin K) (Fin K) ℂ}
    {Z_IT : Matrix (Fin (G * Mbar)) (Fin N) ℂ}
    {Z_II : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    {Z_RT : Matrix (Fin K) (Fin N) ℂ}
    {Z_RI : Matrix (Fin K) (Fin (G * Mbar)) ℂ}
    {Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hT : Z_T = (Z₀ : ℂ) • 1) (hR : Z_R = (Z₀ : ℂ) • 1)
    (hII : IsStrictlyPassive Z_II) (hI : IsGroupBDRISImpedance Z_I) :
    let Γ_T := reflectionCoeff (Z₀ : ℂ) Z_T
    let Γ_R := reflectionCoeff (Z₀ : ℂ) Z_R
    let Θ := reflectionCoeff (Z₀ : ℂ) Z_I
    let Z := blockImpedance ((Z₀ : ℂ) • 1) 0 0 Z_IT Z_II 0 Z_RT Z_RI ((Z₀ : ℂ) • 1)
    let S := reflectionCoeff (Z₀ : ℂ) Z
    generalChannel Γ_T Θ Γ_R S =
      unilateralImpedanceChannel (Z₀ : ℂ) Z_RT Z_RI Z_II Z_IT Z_I := by
  have h2Z₀ : 2 * (Z₀ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hZ₀.ne')
  exact generalChannel_eq_unilateralImpedanceChannel h2Z₀ hT hR
    (isUnit_bdRisImpedance_add_ofReal hZ₀.ne' hI)
    (isUnit_add_ofReal_of_isPassive hII.isPassive hZ₀)
    (isUnit_add_of_isStrictlyPassive_of_isGroupBDRIS hII hI)

end ChannelEquivalence

/-! ### 7. Quantitative Perturbation Approximation for Unilateral Coupling -/

section Perturbation

open scoped Matrix.Norms.Operator

private lemma linfty_opNorm_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  by_cases h : Nonempty n
  · exact le_of_eq norm_one
  · rw [not_nonempty_iff] at h
    rw [show (1 : Matrix n n ℂ) = 0 from Subsingleton.elim _ _, norm_zero]; exact zero_le_one

private lemma isUnit_one_sub_of_linfty_opNorm_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℂ} (hE : ‖E‖ < 1) : IsUnit (1 - E) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hvEq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hEv : E *ᵥ v = v := (sub_eq_zero.mp (by
    simpa only [Matrix.sub_mulVec, Matrix.one_mulVec] using hvEq)).symm
  have hle : 1 * ‖v‖ ≤ ‖E‖ * ‖v‖ := by
    conv_lhs => rw [one_mul, ← hEv]
    exact Matrix.linfty_opNorm_mulVec E v
  exact not_le_of_gt hE (le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv0))

private lemma linfty_opNorm_one_sub_inv_le {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℂ} (hE : ‖E‖ < 1) :
    ‖(1 - E)⁻¹‖ ≤ (1 - ‖E‖)⁻¹ := by
  have hU : IsUnit (1 - E) := isUnit_one_sub_of_linfty_opNorm_lt_one hE
  have hid : (1 - E)⁻¹ = 1 + (1 - E)⁻¹ * E := by
    have hmul := nonsing_inv_mul_of_isUnit hU
    rw [Matrix.mul_sub, Matrix.mul_one] at hmul; exact eq_add_of_sub_eq hmul
  have hnorm : ‖(1 - E)⁻¹‖ ≤ 1 + ‖(1 - E)⁻¹‖ * ‖E‖ := by
    calc ‖(1 - E)⁻¹‖ = ‖1 + (1 - E)⁻¹ * E‖ := by conv_lhs => rw [hid]
      _ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖(1 - E)⁻¹ * E‖ := norm_add_le _ _
      _ ≤ 1 + ‖(1 - E)⁻¹‖ * ‖E‖ := add_le_add linfty_opNorm_one_le (Matrix.linfty_opNorm_mul _ _)
  have hpos : 0 < 1 - ‖E‖ := sub_pos.mpr hE
  have hmul_le : (1 - ‖E‖) * ‖(1 - E)⁻¹‖ ≤ 1 := by linarith
  calc ‖(1 - E)⁻¹‖ = (1 - ‖E‖)⁻¹ * ((1 - ‖E‖) * ‖(1 - E)⁻¹‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (1 - ‖E‖)⁻¹ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hpos.le)

/-- Stability of matrix invertibility under small `L∞` operator-norm perturbations. -/
theorem isUnit_add_of_norm_mul_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {A ΔA : Matrix n n ℂ} (hA : IsUnit A) (hlt : ‖ΔA‖ * ‖A⁻¹‖ < 1) :
    IsUnit (A + ΔA) := by
  have hA_mul : A * A⁻¹ = 1 := mul_nonsing_inv_of_isUnit hA
  set E : Matrix n n ℂ := -(A⁻¹ * ΔA)
  have hE_norm : ‖E‖ < 1 := ((norm_neg _).trans_le (Matrix.linfty_opNorm_mul _ _)).trans_lt
    (by rw [mul_comm]; exact hlt)
  have hfac : A + ΔA = A * (1 - E) := by
    simp only [E, sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hA_mul,
      Matrix.one_mul]
  rw [hfac]; exact hA.mul (isUnit_one_sub_of_linfty_opNorm_lt_one hE_norm)

/-- Resolvent norm bound for `‖(A + ΔA)⁻¹‖` under `‖ΔA‖ * ‖A⁻¹‖ < 1`. -/
theorem linfty_opNorm_add_inv_le {n : Type*} [Fintype n] [DecidableEq n]
    {A ΔA : Matrix n n ℂ} (hA : IsUnit A) (hlt : ‖ΔA‖ * ‖A⁻¹‖ < 1) :
    ‖(A + ΔA)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖ΔA‖ * ‖A⁻¹‖) := by
  have hA_mul : A * A⁻¹ = 1 := mul_nonsing_inv_of_isUnit hA
  set E : Matrix n n ℂ := -(A⁻¹ * ΔA)
  have hE_norm : ‖E‖ ≤ ‖ΔA‖ * ‖A⁻¹‖ :=
    (norm_neg _).trans_le ((Matrix.linfty_opNorm_mul _ _).trans_eq (mul_comm _ _))
  have hE_lt : ‖E‖ < 1 := hE_norm.trans_lt hlt
  have hU : IsUnit (1 - E) := isUnit_one_sub_of_linfty_opNorm_lt_one hE_lt
  have hfac : A + ΔA = A * (1 - E) := by
    simp only [E, sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hA_mul,
      Matrix.one_mul]
  have hinv_eq : (A + ΔA)⁻¹ = (1 - E)⁻¹ * A⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - E),
      mul_nonsing_inv_of_isUnit hU, Matrix.one_mul, hA_mul]
  have hinv_le : (1 - ‖E‖)⁻¹ ≤ (1 - ‖ΔA‖ * ‖A⁻¹‖)⁻¹ :=
    (inv_le_inv₀ (sub_pos.mpr hE_lt) (sub_pos.mpr hlt)).mpr (by linarith)
  calc ‖(A + ΔA)⁻¹‖ = ‖(1 - E)⁻¹ * A⁻¹‖ := by rw [hinv_eq]
    _ ≤ ‖(1 - E)⁻¹‖ * ‖A⁻¹‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ (1 - ‖E‖)⁻¹ * ‖A⁻¹‖ := by gcongr; exact linfty_opNorm_one_sub_inv_le hE_lt
    _ ≤ ‖A⁻¹‖ / (1 - ‖ΔA‖ * ‖A⁻¹‖) := by rw [div_eq_inv_mul]; gcongr

/-- Explicit Lipschitz perturbation bound on `reflectionCoeff` in the `L∞` operator norm. -/
theorem norm_reflectionCoeff_add_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℂ} {Z ΔZ : Matrix n n ℂ}
    (hZ : IsUnit (Z + Z₀ • 1)) (hlt : ‖ΔZ‖ * ‖(Z + Z₀ • 1)⁻¹‖ < 1) :
    ‖reflectionCoeff Z₀ (Z + ΔZ) - reflectionCoeff Z₀ Z‖ ≤
      (‖2 * Z₀‖ * ‖(Z + Z₀ • 1)⁻¹‖ ^ 2 / (1 - ‖ΔZ‖ * ‖(Z + Z₀ • 1)⁻¹‖)) * ‖ΔZ‖ := by
  set A : Matrix n n ℂ := Z + Z₀ • 1
  have hadd_eq : Z + ΔZ + Z₀ • 1 = A + ΔZ := by simp only [A]; abel
  have hZ' : IsUnit (Z + ΔZ + Z₀ • 1) := by
    rw [hadd_eq]; exact isUnit_add_of_norm_mul_lt_one hZ hlt
  have hres_diff : A⁻¹ - (A + ΔZ)⁻¹ = (A + ΔZ)⁻¹ * ΔZ * A⁻¹ := by
    calc A⁻¹ - (A + ΔZ)⁻¹
        = (A + ΔZ)⁻¹ * (A + ΔZ) * A⁻¹ - (A + ΔZ)⁻¹ * (A * A⁻¹) := by
          rw [nonsing_inv_mul_of_isUnit (hadd_eq ▸ hZ'), Matrix.one_mul,
            mul_nonsing_inv_of_isUnit hZ, Matrix.mul_one]
      _ = (A + ΔZ)⁻¹ * ΔZ * A⁻¹ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul, add_sub_cancel_left]
  rw [reflectionCoeff_eq_one_sub_two_smul hZ', reflectionCoeff_eq_one_sub_two_smul hZ, hadd_eq]
  have hdiff_eq : (1 - (2 * Z₀) • (A + ΔZ)⁻¹) - (1 - (2 * Z₀) • A⁻¹) =
      (2 * Z₀) • ((A + ΔZ)⁻¹ * ΔZ * A⁻¹) := by rw [← hres_diff, smul_sub]; abel
  rw [hdiff_eq, norm_smul]
  have hnorm_prod : ‖(A + ΔZ)⁻¹ * ΔZ * A⁻¹‖ ≤ ‖(A + ΔZ)⁻¹‖ * ‖ΔZ‖ * ‖A⁻¹‖ :=
    (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
  have hB_inv := linfty_opNorm_add_inv_le hZ hlt
  calc ‖2 * Z₀‖ * ‖(A + ΔZ)⁻¹ * ΔZ * A⁻¹‖
      ≤ ‖2 * Z₀‖ * ((‖A⁻¹‖ / (1 - ‖ΔZ‖ * ‖A⁻¹‖)) * ‖ΔZ‖ * ‖A⁻¹‖) := by
        gcongr; exact hnorm_prod.trans (by gcongr)
    _ = (‖2 * Z₀‖ * ‖A⁻¹‖ ^ 2 / (1 - ‖ΔZ‖ * ‖A⁻¹‖)) * ‖ΔZ‖ := by ring

private lemma linfty_opNorm_submatrix_le {α β γ₁ γ₂ : Type*}
    [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂]
    (D : Matrix γ₁ γ₂ ℂ) {f : α → γ₁} {g : β → γ₂} (hg : Function.Injective g) :
    ‖D.submatrix f g‖ ≤ ‖D‖ := by
  change ((‖D.submatrix f g‖₊ : ℝ)) ≤ (‖D‖₊ : ℝ); gcongr
  rw [Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ ↦ ?_
  have hsum : ∑ j : β, ‖(D.submatrix f g) i j‖₊ ≤ ∑ k : γ₂, ‖D (f i) k‖₊ := by
    calc ∑ j : β, ‖D (f i) (g j)‖₊
        = ∑ k ∈ Finset.univ.map ⟨g, hg⟩, ‖D (f i) k‖₊ := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ k : γ₂, ‖D (f i) k‖₊ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact hsum.trans (Finset.le_sup (f := fun k ↦ ∑ j : γ₂, ‖D k j‖₊) (Finset.mem_univ (f i)))

/-- `L∞` operator norm of `blockTT N M K D` is bounded by `‖D‖`. -/
theorem linfty_opNorm_blockTT_le {N M K : ℕ}
    (D : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) : ‖blockTT N M K D‖ ≤ ‖D‖ :=
  linfty_opNorm_submatrix_le D
    ((portEquiv N M K).injective.comp (Sum.inl_injective.comp Sum.inl_injective))

/-- `L∞` operator norm of `blockTI N M K D` is bounded by `‖D‖`. -/
theorem linfty_opNorm_blockTI_le {N M K : ℕ}
    (D : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) : ‖blockTI N M K D‖ ≤ ‖D‖ :=
  linfty_opNorm_submatrix_le D
    ((portEquiv N M K).injective.comp (Sum.inl_injective.comp Sum.inr_injective))

/-- `L∞` operator norm of `blockTR N M K D` is bounded by `‖D‖`. -/
theorem linfty_opNorm_blockTR_le {N M K : ℕ}
    (D : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) : ‖blockTR N M K D‖ ≤ ‖D‖ :=
  linfty_opNorm_submatrix_le D ((portEquiv N M K).injective.comp Sum.inr_injective)

/-- `L∞` operator norm of `blockIR N M K D` is bounded by `‖D‖`. -/
theorem linfty_opNorm_blockIR_le {N M K : ℕ}
    (D : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) : ‖blockIR N M K D‖ ≤ ‖D‖ :=
  linfty_opNorm_submatrix_le D ((portEquiv N M K).injective.comp Sum.inr_injective)

/-- `L∞` operator norm of `blockRR N M K D` is bounded by `‖D‖`. -/
theorem linfty_opNorm_blockRR_le {N M K : ℕ}
    (D : Matrix (Fin (N + M + K)) (Fin (N + M + K)) ℂ) : ‖blockRR N M K D‖ ≤ ‖D‖ :=
  linfty_opNorm_submatrix_le D ((portEquiv N M K).injective.comp Sum.inr_injective)

/-- Operator norm bound for the upper-triangular coupling perturbation
`ΔZ = blockImpedance 0 Z_TI Z_TR 0 0 Z_IR 0 0 0`. -/
theorem linfty_opNorm_blockImpedance_offDiag_le {N M K : ℕ}
    (Z_TI : Matrix (Fin N) (Fin M) ℂ) (Z_TR : Matrix (Fin N) (Fin K) ℂ)
    (Z_IR : Matrix (Fin M) (Fin K) ℂ) :
    ‖blockImpedance (0 : Matrix (Fin N) (Fin N) ℂ) Z_TI Z_TR 0
        (0 : Matrix (Fin M) (Fin M) ℂ) Z_IR 0 0 (0 : Matrix (Fin K) (Fin K) ℂ)‖ ≤
      max (‖Z_TI‖ + ‖Z_TR‖) ‖Z_IR‖ := by
  let ΔZ := blockImpedance (0 : Matrix (Fin N) (Fin N) ℂ) Z_TI Z_TR 0
    (0 : Matrix (Fin M) (Fin M) ℂ) Z_IR 0 0 (0 : Matrix (Fin K) (Fin K) ℂ)
  change ((‖ΔZ‖₊ : ℝ)) ≤ max ((‖Z_TI‖₊ : ℝ) + (‖Z_TR‖₊ : ℝ)) (‖Z_IR‖₊ : ℝ)
  rw [← NNReal.coe_add, ← NNReal.coe_max, NNReal.coe_le_coe, Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun r _ ↦ ?_
  rw [← (portEquiv N M K).sum_comp fun c ↦ ‖ΔZ r c‖₊, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hrow : ∀ x y : (Fin N ⊕ Fin M) ⊕ Fin K,
      ΔZ (portEquiv N M K x) (portEquiv N M K y) =
        Matrix.fromBlocks3 (0 : Matrix (Fin N) (Fin N) ℂ) Z_TI Z_TR 0
          (0 : Matrix (Fin M) (Fin M) ℂ) Z_IR 0 0 (0 : Matrix (Fin K) (Fin K) ℂ) x y :=
    fun x y ↦ by simp only [ΔZ, blockImpedance_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
  rcases hr : (portEquiv N M K).symm r with (i | i) | i <;>
    have hr' : r = portEquiv N M K _ := (Equiv.symm_apply_eq (portEquiv N M K)).mp hr
  · simp only [hr', hrow, Matrix.fromBlocks3_apply₁₁, Matrix.fromBlocks3_apply₁₂,
      Matrix.fromBlocks3_apply₁₃, Matrix.zero_apply, nnNorm_zero, Finset.sum_const_zero, zero_add]
    exact (add_le_add
      (by rw [Matrix.linfty_opNNNorm_def]
          exact Finset.le_sup (f := fun k ↦ ∑ j, ‖Z_TI k j‖₊) (Finset.mem_univ i))
      (by rw [Matrix.linfty_opNNNorm_def]
          exact Finset.le_sup (f := fun k ↦ ∑ j, ‖Z_TR k j‖₊) (Finset.mem_univ i))
      ).trans (le_max_left _ _)
  · simp only [hr', hrow, Matrix.fromBlocks3_apply₂₁, Matrix.fromBlocks3_apply₂₂,
      Matrix.fromBlocks3_apply₂₃, Matrix.zero_apply, nnNorm_zero, Finset.sum_const_zero,
      zero_add, add_zero]
    exact ((by rw [Matrix.linfty_opNNNorm_def]
               exact Finset.le_sup (f := fun k ↦ ∑ j, ‖Z_IR k j‖₊) (Finset.mem_univ i)) :
      (∑ j : Fin K, ‖Z_IR i j‖₊) ≤ ‖Z_IR‖₊).trans (le_max_right _ _)
  · simp only [hr', hrow, Matrix.fromBlocks3_apply₃₁, Matrix.fromBlocks3_apply₃₂,
      Matrix.fromBlocks3_apply₃₃, Matrix.zero_apply, nnNorm_zero, Finset.sum_const_zero, add_zero]
    exact bot_le

private lemma eq_sub_of_block_zero {α β γ : Type*} {S T : Matrix γ γ ℂ}
    {f : α → γ} {g : β → γ} (h : (fun i j ↦ T (f i) (g j)) = 0) :
    (fun i j ↦ S (f i) (g j)) = fun i j ↦ (S - T) (f i) (g j) := by
  ext i j; simp only [Matrix.sub_apply, show T (f i) (g j) = 0 from congrFun₂ h i j, sub_zero]

/-- Quantitative unilateral approximation bound: when upper-triangular coupling blocks are
sufficiently small, `(Z_unilat + ΔZ) + Z₀ • 1` remains invertible and the five vanishing
scattering blocks are bounded at order `O(‖ΔZ‖)`. -/
theorem reflectionCoeff_unilateral_approx {N M K : ℕ} {Z₀ : ℂ} (hZ₀ : 2 * Z₀ ≠ 0)
    (Z_IT : Matrix (Fin M) (Fin N) ℂ) (Z_II : Matrix (Fin M) (Fin M) ℂ)
    (Z_RT : Matrix (Fin K) (Fin N) ℂ) (Z_RI : Matrix (Fin K) (Fin M) ℂ)
    (Z_TI : Matrix (Fin N) (Fin M) ℂ) (Z_TR : Matrix (Fin N) (Fin K) ℂ)
    (Z_IR : Matrix (Fin M) (Fin K) ℂ)
    (hZ_II : IsUnit (Z_II + Z₀ • 1))
    (hlt : ‖blockImpedance (0 : Matrix (Fin N) (Fin N) ℂ) Z_TI Z_TR 0
        (0 : Matrix (Fin M) (Fin M) ℂ) Z_IR 0 0 (0 : Matrix (Fin K) (Fin K) ℂ)‖ *
      ‖(blockImpedance (Z₀ • 1) 0 0 Z_IT Z_II 0 Z_RT Z_RI (Z₀ • 1) + Z₀ • 1)⁻¹‖ < 1) :
    let Z_unilat := blockImpedance (Z₀ • 1) 0 0 Z_IT Z_II 0 Z_RT Z_RI (Z₀ • 1)
    let ΔZ := blockImpedance 0 Z_TI Z_TR 0 0 Z_IR 0 0 0
    let S := reflectionCoeff Z₀ (Z_unilat + ΔZ)
    let bound :=
      (‖2 * Z₀‖ * ‖(Z_unilat + Z₀ • 1)⁻¹‖ ^ 2 / (1 - ‖ΔZ‖ * ‖(Z_unilat + Z₀ • 1)⁻¹‖)) * ‖ΔZ‖
    IsUnit ((Z_unilat + ΔZ) + Z₀ • 1) ∧
      ‖blockTT N M K S‖ ≤ bound ∧ ‖blockTI N M K S‖ ≤ bound ∧
      ‖blockTR N M K S‖ ≤ bound ∧ ‖blockIR N M K S‖ ≤ bound ∧
      ‖blockRR N M K S‖ ≤ bound := by
  intro Z_unilat ΔZ S bound
  have hU := isUnit_blockImpedance_add_smul_one_of_unilateral hZ₀ Z_IT Z_II Z_RT Z_RI hZ_II
  change IsUnit (Z_unilat + Z₀ • 1) at hU
  have hU_pert : IsUnit ((Z_unilat + ΔZ) + Z₀ • 1) := by
    rw [show (Z_unilat + ΔZ) + Z₀ • 1 = (Z_unilat + Z₀ • 1) + ΔZ by abel]
    exact isUnit_add_of_norm_mul_lt_one hU hlt
  have hdiff : ‖S - reflectionCoeff Z₀ Z_unilat‖ ≤ bound := norm_reflectionCoeff_add_sub_le hU hlt
  obtain ⟨h01, h02, h03, h04, h05⟩ := result1_zero_blocks hZ₀ Z_IT Z_II Z_RT Z_RI hZ_II
  change blockTT N M K (reflectionCoeff Z₀ Z_unilat) = 0 at h01
  change blockTI N M K (reflectionCoeff Z₀ Z_unilat) = 0 at h02
  change blockTR N M K (reflectionCoeff Z₀ Z_unilat) = 0 at h03
  change blockIR N M K (reflectionCoeff Z₀ Z_unilat) = 0 at h04
  change blockRR N M K (reflectionCoeff Z₀ Z_unilat) = 0 at h05
  rw [blockTT_def] at h01; rw [blockTI_def] at h02; rw [blockTR_def] at h03
  rw [blockIR_def] at h04; rw [blockRR_def] at h05
  refine ⟨hU_pert, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show blockTT N M K S = blockTT N M K (S - reflectionCoeff Z₀ Z_unilat) from
      eq_sub_of_block_zero (S := S) h01]; exact (linfty_opNorm_blockTT_le _).trans hdiff
  · rw [show blockTI N M K S = blockTI N M K (S - reflectionCoeff Z₀ Z_unilat) from
      eq_sub_of_block_zero (S := S) h02]; exact (linfty_opNorm_blockTI_le _).trans hdiff
  · rw [show blockTR N M K S = blockTR N M K (S - reflectionCoeff Z₀ Z_unilat) from
      eq_sub_of_block_zero (S := S) h03]; exact (linfty_opNorm_blockTR_le _).trans hdiff
  · rw [show blockIR N M K S = blockIR N M K (S - reflectionCoeff Z₀ Z_unilat) from
      eq_sub_of_block_zero (S := S) h04]; exact (linfty_opNorm_blockIR_le _).trans hdiff
  · rw [show blockRR N M K S = blockRR N M K (S - reflectionCoeff Z₀ Z_unilat) from
      eq_sub_of_block_zero (S := S) h05]; exact (linfty_opNorm_blockRR_le _).trans hdiff

end Perturbation

/-! ### 8. Joint Non-Vacuity Witness (`G = 2`, `Mbar = 2`, `M = 4`) -/

section NonVacuityWitness

/-- Concrete `4 × 4` coupled RIS impedance matrix with nonzero real and imaginary off-diagonal
mutual coupling entries (`50 + 2i` self-impedance, `1 + i` mutual coupling). -/
def coupledRisImpedance4 : Matrix (Fin 4) (Fin 4) ℂ :=
  (49 : ℂ) • 1 + Matrix.of (fun _ _ ↦ (1 : ℂ)) +
    Complex.I • Matrix.of (fun i j ↦ if i = j then (2 : ℂ) else 1)

/-- Definitional unfolding of `coupledRisImpedance4`. -/
theorem coupledRisImpedance4_def :
    coupledRisImpedance4 =
      (49 : ℂ) • 1 + Matrix.of (fun _ _ ↦ (1 : ℂ)) +
        Complex.I • Matrix.of (fun i j ↦ if i = j then (2 : ℂ) else 1) := by rfl

/-- `coupledRisImpedance4` has nonzero off-diagonal mutual coupling entries. -/
theorem coupledRisImpedance4_offDiag_ne_zero : coupledRisImpedance4 0 1 ≠ 0 := by
  rw [coupledRisImpedance4_def]
  intro h; have hre := congrArg Complex.re h; norm_num at hre

/-- `coupledRisImpedance4` is strictly passive. -/
theorem isStrictlyPassive_coupledRisImpedance4 :
    IsStrictlyPassive coupledRisImpedance4 := by
  rw [isStrictlyPassive_iff]
  intro x hx
  set J : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of (fun _ _ ↦ (1 : ℂ))
  set X : Matrix (Fin 4) (Fin 4) ℂ :=
    Complex.I • Matrix.of (fun i j ↦ if i = j then (2 : ℂ) else 1)
  have hX_skew : Xᴴ = -X := by
    ext i j
    simp only [X, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_I]
    by_cases hij : i = j
    · subst hij; simp [map_ofNat, mul_comm]
    · simp [hij, Ne.symm hij, mul_comm]
  have hX_re : (star x ⬝ᵥ (X *ᵥ x)).re = 0 :=
    star_dotProduct_mulVec_re_eq_zero_of_conjTranspose_eq_neg hX_skew x
  have hJ_re : 0 ≤ (star x ⬝ᵥ (J *ᵥ x)).re := by
    have hsum : star x ⬝ᵥ (J *ᵥ x) = star (∑ i : Fin 4, x i) * (∑ j : Fin 4, x j) := by
      simp only [dotProduct, Matrix.mulVec, J, Matrix.of_apply, one_mul, star_sum,
        Pi.star_apply, Finset.sum_mul]
    rw [hsum]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add]
    nlinarith
  have hdiag_pos : 0 < (star x ⬝ᵥ (((49 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ x)).re := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      show (49 : ℂ) = ((49 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    exact mul_pos (by norm_num) (star_dotProduct_self_re_pos hx)
  rw [coupledRisImpedance4_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
    dotProduct_add, Complex.add_re, Complex.add_re, hX_re, add_zero]
  exact add_pos_of_pos_of_nonneg hdiag_pos hJ_re

/-- Joint non-vacuity witness instantiating the full multiport channel reduction on a `2`-antenna
transmitter, `4`-element `2`-group BD-RIS with mutual coupling, and `2`-antenna receiver. -/
theorem jointNonVacuity_channel_witness :
    let Z₀ : ℝ := 50
    let Z_I := bdRisImpedance (fig1GroupBlock4 10 20 5 (-10) (-20) 7)
    let Z_II := coupledRisImpedance4
    let Z_T : Matrix (Fin 2) (Fin 2) ℂ := (Z₀ : ℂ) • 1
    let Z_R : Matrix (Fin 2) (Fin 2) ℂ := (Z₀ : ℂ) • 1
    let Z_IT : Matrix (Fin (2 * 2)) (Fin 2) ℂ := Matrix.of fun i j ↦ (i.val + j.val + 1 : ℂ)
    let Z_RT : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Z_RI : Matrix (Fin 2) (Fin (2 * 2)) ℂ := Matrix.of fun i j ↦ (i.val + 2 * j.val + 1 : ℂ)
    let Γ_T := reflectionCoeff (Z₀ : ℂ) Z_T
    let Γ_R := reflectionCoeff (Z₀ : ℂ) Z_R
    let Θ := reflectionCoeff (Z₀ : ℂ) Z_I
    let Z := blockImpedance ((Z₀ : ℂ) • 1) 0 0 Z_IT Z_II 0 Z_RT Z_RI ((Z₀ : ℂ) • 1)
    let S := reflectionCoeff (Z₀ : ℂ) Z
    IsGroupBDRISImpedance Z_I ∧
      IsStrictlyPassive Z_II ∧
      Z_II 0 1 ≠ 0 ∧
      Θᵀ = Θ ∧
      Θ ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
      generalChannel Γ_T Θ Γ_R S =
        unilateralImpedanceChannel (Z₀ : ℂ) Z_RT Z_RI Z_II Z_IT Z_I := by
  intro Z₀ Z_I Z_II Z_T Z_R Z_IT Z_RT Z_RI Γ_T Γ_R Θ Z S
  have hZ₀ : 0 < Z₀ := by norm_num [Z₀]
  have hI : IsGroupBDRISImpedance Z_I := isGroupBDRISImpedance_fig1Group 10 20 5 (-10) (-20) 7
  have hII : IsStrictlyPassive Z_II := isStrictlyPassive_coupledRisImpedance4
  have hprops := reflectionCoeff_bdRis_props hZ₀.ne' hI
  refine ⟨hI, hII, coupledRisImpedance4_offDiag_ne_zero, hprops.2.2.1, hprops.2.2.2, ?_⟩
  exact generalChannel_eq_unilateralImpedanceChannel_of_passive hZ₀ rfl rfl hII hI

end NonVacuityWitness

end Papers.arxiv_2310_02708
