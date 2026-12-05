module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Dami Lee, Wonjoo Lee,
   Seong-Deog Yang, "Spinor representation in isotropic 3-space via Laguerre geometry",
   arXiv:2303.13677, https://arxiv.org/abs/2303.13677, DOI:
   https://doi.org/10.1007/s00025-023-02031-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2303_13677.HermitianFrame
public import Papers.arxiv_2303_13677.HermitianModel
public import Papers.arxiv_2303_13677.IsotropicLaguerre
public import Papers.arxiv_2303_13677.StructureEquations
public import Papers.arxiv_2303_13677.SurfaceTheory
public import Papers.arxiv_2303_13677.WirtingerCalculus

import PaperLib.Analysis.PDE.Green.ClosedExact
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Green.Basic

/-!
# Spin Transformations and the Dirac-Type Equation in Isotropic 3-Space

This module formalizes Section 3.2 of `spinorI3.tex`
(`arXiv:2303.13677`):

- `IsInSpinGroupG`: the conformal spin group `G = ℝ⁺ ⊗ SU(1, 0, 1)` inside `M_2(ℂ)`.
- `IsSpinTransformationOn`: spin transformations `dX̃ = B dX B^*`.
- `spinOmega`, `spinLambda`, `SpinCompatCond`: connection matrices `Ω = F⁻¹ B⁻¹ B_z F` and
  `Λ = F⁻¹ B⁻¹ B_{z̄} F` and the integrability condition.
- `diracEquationOn`: the Dirac-type equation `B⁻¹ dB ∧ dX = -ρ dX ∧ P̃ dX`.
- Curvature transformation formulas `H̃ = (H + ρ) / det B` and
  `Q̃ = (det B / 2)(e^σ \bar{Λ_{12}} + 2 Q)`.
- Necessity and local existence (`exists_spinTransformation_of_diracEquation`) on star-convex
  open domains via Poincaré's lemma (`StarConvex.hasPlanarPotentialOn_planarPoincarePotential`).
-/

namespace Papers.arxiv_2303_13677

public section

open Complex Matrix PaperLib.Green PseudoEuclidean TauCeti TauCeti.Green
open scoped Matrix.Norms.Elementwise

/-! ### 1. The Group `G = ℝ⁺ ⊗ SU(1, 0, 1)` and Spin Transformations (`def:spin`) -/

section SpinGroup

/-- Membership predicate in `G = ℝ⁺ ⊗ SU(1, 0, 1)`: `B = r • A` for some `r > 0` and
`A ∈ SU(1, 0, 1)`. -/
def IsInSpinGroupG (B : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ), 0 < r ∧ IsInSU101 A ∧ B = (r : ℂ) • A

lemma isInSpinGroupG_def (B : Matrix (Fin 2) (Fin 2) ℂ) :
    IsInSpinGroupG B ↔
      ∃ (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ), 0 < r ∧ IsInSU101 A ∧ B = (r : ℂ) • A := by
  rfl

/-- Coordinate characterization of `G`: `B 1 0 = 0`, `B 1 1 = star (B 0 0)`, and `B 0 0 ≠ 0`. -/
theorem isInSpinGroupG_iff_coords (B : Matrix (Fin 2) (Fin 2) ℂ) :
    IsInSpinGroupG B ↔ B 1 0 = 0 ∧ B 1 1 = star (B 0 0) ∧ B 0 0 ≠ 0 := by
  constructor
  · rintro ⟨r, A, hr, hA, rfl⟩
    obtain ⟨h10, h11, h00⟩ := (isInSU101_iff_coords A).mp hA
    refine ⟨by simp [h10], ?_, ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, Complex.star_def, map_mul,
        Complex.conj_ofReal, h11]
    · simp only [Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero]
      rintro (rfl | hA0)
      · exact hr.ne' rfl
      · simp [hA0] at h00
  · rintro ⟨h10, h11, h00⟩
    have hns : 0 < Complex.normSq (B 0 0) := Complex.normSq_pos.mpr h00
    let r : ℝ := Real.sqrt (Complex.normSq (B 0 0))
    have hr : 0 < r := Real.sqrt_pos.mpr hns
    have hr_ne : r ≠ 0 := hr.ne'
    let A : Matrix (Fin 2) (Fin 2) ℂ := ((r⁻¹ : ℝ) : ℂ) • B
    refine ⟨r, A, hr, (isInSU101_iff_coords A).mpr ?_, ?_⟩
    · refine ⟨by simp [A, h10], ?_, ?_⟩
      · simp only [A, Matrix.smul_apply, smul_eq_mul, Complex.star_def, map_mul,
          Complex.conj_ofReal, h11]
      · simp only [A, Matrix.smul_apply, smul_eq_mul, Complex.star_def, map_mul,
          Complex.conj_ofReal]
        have hmul : (r : ℂ) ^ 2 = (Complex.normSq (B 0 0) : ℂ) := by
          exact_mod_cast Real.sq_sqrt hns.le
        have hself : B 0 0 * (starRingEnd ℂ) (B 0 0) = (Complex.normSq (B 0 0) : ℂ) := by
          rw [mul_comm, Complex.normSq_eq_conj_mul_self]
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
        calc ((r⁻¹ : ℝ) : ℂ) * B 0 0 * (((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (B 0 0))
            = ((r⁻¹ : ℂ) ^ 2) * (B 0 0 * (starRingEnd ℂ) (B 0 0)) := by push_cast; ring
          _ = ((r : ℂ) ^ 2)⁻¹ * (r : ℂ) ^ 2 := by rw [hself, ← hmul, inv_pow]
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hrC)
    · ext i j
      simp only [A, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hr_ne, Complex.ofReal_one, one_mul]

/-- Determinant properties of any `B ∈ G`: `det B = |B 0 0|^2 ∈ ℝ⁺`. -/
theorem det_isInSpinGroupG {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsInSpinGroupG B) :
    B.det = (Complex.normSq (B 0 0) : ℂ) ∧ 0 < B.det.re ∧ B.det.im = 0 ∧ B.det ≠ 0 := by
  obtain ⟨h10, h11, h00⟩ := (isInSpinGroupG_iff_coords B).mp hB
  have hdet : B.det = (Complex.normSq (B 0 0) : ℂ) := by
    rw [Matrix.det_fin_two, h10, h11, mul_zero, sub_zero, Complex.star_def, mul_comm,
      Complex.normSq_eq_conj_mul_self]
  refine ⟨hdet, ?_, ?_, ?_⟩
  · rw [hdet, Complex.ofReal_re]; exact Complex.normSq_pos.mpr h00
  · rw [hdet, Complex.ofReal_im]
  · rw [hdet, Complex.ofReal_ne_zero]; exact (Complex.normSq_pos.mpr h00).ne'

lemma isInSpinGroupG_inv_mul_self {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsInSpinGroupG B) :
    B⁻¹ * B = 1 :=
  Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr (det_isInSpinGroupG hB).2.2.2)

lemma isInSpinGroupG_mul_inv_self {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsInSpinGroupG B) :
    B * B⁻¹ = 1 :=
  Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr (det_isInSpinGroupG hB).2.2.2)

lemma isInSpinGroupG_conjTranspose_mul_inv {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsInSpinGroupG B) :
    Bᴴ * (Bᴴ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv Bᴴ <|
    isUnit_iff_ne_zero.mpr <| by
      rw [Matrix.det_conjTranspose, star_ne_zero]
      exact (det_isInSpinGroupG hB).2.2.2

lemma isInSpinGroupG_inv_conjTranspose_mul {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsInSpinGroupG B) :
    (Bᴴ)⁻¹ * Bᴴ = 1 :=
  Matrix.nonsing_inv_mul Bᴴ <|
    isUnit_iff_ne_zero.mpr <| by
      rw [Matrix.det_conjTranspose, star_ne_zero]
      exact (det_isInSpinGroupG hB).2.2.2

lemma isInSpinGroupG_inv_coords {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsInSpinGroupG B) :
    B⁻¹ 1 0 = 0 ∧ B⁻¹ 0 0 = (B 0 0)⁻¹ ∧ B⁻¹ 1 1 = (star (B 0 0))⁻¹ := by
  obtain ⟨h10, h11, h00⟩ := (isInSpinGroupG_iff_coords B).mp hB
  have hdet := (det_isInSpinGroupG hB).1
  have hdet0 : B.det ≠ 0 := (det_isInSpinGroupG hB).2.2.2
  have h00_mul : B 0 0 * star (B 0 0) = B.det := by
    rw [hdet, Complex.star_def, mul_comm, Complex.normSq_eq_conj_mul_self]
  have hs0 : star (B 0 0) ≠ 0 := star_ne_zero.mpr h00
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.adjugate_fin_two, h10]
  · simp only [Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, smul_eq_mul, h11]
    field_simp [hdet0, h00, hs0]
    rw [← h00_mul]; ring
  · simp only [Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
    field_simp [hdet0, h00, hs0]
    exact h00_mul

/-- A `C^1` map `B : U → G` defines a **spin transformation** from `x` to `xTilde` on `U` if
`dX̃ = B dX B^*` everywhere on `U`. -/
def IsSpinTransformationOn (xTilde x : ℂ → Fin 4 → ℝ)
    (B : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 B U ∧ (∀ z ∈ U, IsInSpinGroupG (B z)) ∧
    ∀ z ∈ U, ∀ v : ℂ,
      toHermMat (fderiv ℝ xTilde z v) = B z * toHermMat (fderiv ℝ x z v) * (B z)ᴴ

lemma isSpinTransformationOn_def (xTilde x : ℂ → Fin 4 → ℝ)
    (B : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) :
    IsSpinTransformationOn xTilde x B U ↔
      IsOpen U ∧ ContDiffOn ℝ 1 B U ∧ (∀ z ∈ U, IsInSpinGroupG (B z)) ∧
        ∀ z ∈ U, ∀ v : ℂ,
          toHermMat (fderiv ℝ xTilde z v) = B z * toHermMat (fderiv ℝ x z v) * (B z)ᴴ := by
  rfl

/-- Characterization of spin transformations via `X̃_z = B X_z B^*`. -/
theorem isSpinTransformationOn_iff_XZ {xTilde x : ℂ → Fin 4 → ℝ}
    {B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hopen : IsOpen U) (hB : ContDiffOn ℝ 1 B U) (hBG : ∀ z ∈ U, IsInSpinGroupG (B z))
    (hxT : DifferentiableOn ℝ xTilde U) (hx : DifferentiableOn ℝ x U) :
    IsSpinTransformationOn xTilde x B U ↔
      ∀ z ∈ U, XZ xTilde z = B z * XZ x z * (B z)ᴴ := by
  constructor
  · intro h z hz
    have hxTd := (hxT z hz).differentiableAt (hopen.mem_nhds hz)
    have hxd := (hx z hz).differentiableAt (hopen.mem_nhds hz)
    rw [XZ_eq_half_sub xTilde hxTd, XZ_eq_half_sub x hxd, h.2.2.2 z hz 1,
      h.2.2.2 z hz Complex.I]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      smul_eq_mul]
    ring
  · intro hXZ
    refine ⟨hopen, hB, hBG, fun z hz v ↦ ?_⟩
    have hxTd := (hxT z hz).differentiableAt (hopen.mem_nhds hz)
    have hxd := (hx z hz).differentiableAt (hopen.mem_nhds hz)
    have hXz := hXZ z hz
    have hXzb : XZBar xTilde z = B z * XZBar x z * (B z)ᴴ := by
      rw [XZBar_eq_conjTranspose_XZ, hXz, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, ← XZBar_eq_conjTranspose_XZ, Matrix.mul_assoc]
    have h1 : toHermMat (fderiv ℝ xTilde z 1) = B z * toHermMat (fderiv ℝ x z 1) * (B z)ᴴ := by
      rw [← XZ_add_XZBar xTilde hxTd, ← XZ_add_XZBar x hxd, hXz, hXzb, Matrix.mul_add,
        Matrix.add_mul]
    have hI : toHermMat (fderiv ℝ xTilde z Complex.I) =
        B z * toHermMat (fderiv ℝ x z Complex.I) * (B z)ᴴ := by
      rw [← I_smul_XZ_sub_XZBar xTilde hxTd, ← I_smul_XZ_sub_XZBar x hxd, hXz, hXzb,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul, toHermMat.map_add, toHermMat.map_smul,
      toHermMat.map_smul, h1, hI]
    conv_rhs => rw [hv, map_add, map_smul, map_smul, toHermMat.map_add, toHermMat.map_smul,
      toHermMat.map_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]

private lemma contDiffOn_det_re_spin {B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hB : ContDiffOn ℝ 1 B U) : ContDiffOn ℝ 1 (fun z ↦ (B z).det.re) U := by
  have hE : ∀ i j : Fin 2, ContDiffOn ℝ 1 (fun z ↦ B z i j) U := fun i j ↦
    contDiffOn_pi.mp (contDiffOn_pi.mp hB i) j
  have hdet : ContDiffOn ℝ 1 (fun z ↦ (B z).det) U :=
    (((hE 0 0).mul (hE 1 1)).sub ((hE 0 1).mul (hE 1 0))).congr fun z _ ↦
      Matrix.det_fin_two (B z)
  exact Complex.reCLM.contDiff.comp_contDiffOn hdet

/-- A spin transformation preserves oriented conformal spacelike immersions with transformed
conformal factor `σ̃ = σ + log (det B)`. -/
theorem isOrientedConformalImmersionOn_of_spin {xTilde x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ}
    {B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hx : IsOrientedConformalImmersionOn x σ U)
    (hcd : ContDiffOn ℝ 2 xTilde U)
    (hxI : ∀ z ∈ U, xTilde z ∈ isotropicSpaceSubmodule)
    (hspin : IsSpinTransformationOn xTilde x B U) :
    IsOrientedConformalImmersionOn xTilde (fun z ↦ σ z + Real.log (B z).det.re) U := by
  obtain ⟨hx1, _⟩ := (isOrientedConformalImmersionOn_def x σ U).mp hx
  obtain ⟨hU, hx_cd, hσ_cd, _, hmet⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx1
  obtain ⟨_, hB_cd, hBG, hspin_d⟩ := (isSpinTransformationOn_def xTilde x B U).mp hspin
  have hdet_cd := contDiffOn_det_re_spin hB_cd
  have hlog_cd : ContDiffOn ℝ 1 (fun z ↦ Real.log (B z).det.re) U :=
    hdet_cd.log fun z hz ↦ (det_isInSpinGroupG (hBG z hz)).2.1.ne'
  have hnorm_v : ∀ z ∈ U, ∀ v : ℂ,
      minkowskiInner (fderiv ℝ xTilde z v) (fderiv ℝ xTilde z v) =
        (B z).det.re ^ 2 * minkowskiInner (fderiv ℝ x z v) (fderiv ℝ x z v) := by
    intro z hz v
    have hdet := det_isInSpinGroupG (hBG z hz)
    have hdet_eq : (B z).det = ((B z).det.re : ℂ) := by
      apply Complex.ext <;> simp [hdet.2.2.1]
    apply Complex.ofReal_injective
    have h1 := congrArg Matrix.det (hspin_d z hz v)
    rw [det_toHermMat, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, det_toHermMat,
      hdet_eq, Complex.star_def, Complex.conj_ofReal] at h1
    push_cast
    linear_combination -h1
  have hconf : IsConformalSpacelikeImmersionOn xTilde (fun z ↦ σ z + Real.log (B z).det.re) U := by
    refine (isConformalSpacelikeImmersionOn_def _ _ _).mpr
      ⟨hU, hcd, hσ_cd.add hlog_cd, hxI, fun z hz ↦ ?_⟩
    obtain ⟨huu, hvv, huv⟩ := hmet z hz
    have hpos := (det_isInSpinGroupG (hBG z hz)).2.1
    have hexp : Real.exp (2 * (σ z + Real.log (B z).det.re)) =
        (B z).det.re ^ 2 * Real.exp (2 * σ z) := by
      rw [mul_add, Real.exp_add, show 2 * Real.log (B z).det.re = Real.log ((B z).det.re ^ 2) by
        rw [Real.log_pow]; ring, Real.exp_log (sq_pos_of_pos hpos), mul_comm]
    refine ⟨?_, ?_, ?_⟩
    · rw [hnorm_v z hz 1, huu, hexp]
    · rw [hnorm_v z hz Complex.I, hvv, hexp]
    · have hu_v := hnorm_v z hz (1 + Complex.I)
      have h1 := hnorm_v z hz 1
      have hI := hnorm_v z hz Complex.I
      have hdT : fderiv ℝ xTilde z (1 + Complex.I) =
          fderiv ℝ xTilde z 1 + fderiv ℝ xTilde z Complex.I := map_add _ _ _
      have hdX : fderiv ℝ x z (1 + Complex.I) = fderiv ℝ x z 1 + fderiv ℝ x z Complex.I :=
        map_add _ _ _
      rw [hdT, hdX] at hu_v
      simp only [minkowskiInner_def, signedInner_add_left, signedInner_add_right] at hu_v
      simp only [← minkowskiInner_def] at hu_v
      rw [minkowskiInner_comm (fderiv ℝ xTilde z Complex.I),
        minkowskiInner_comm (fderiv ℝ x z Complex.I)] at hu_v
      rw [h1, hI, huv] at hu_v
      linarith
  refine (isOrientedConformalImmersionOn_iff_conjWirtingerDeriv_eq_zero hconf).mpr fun z hz ↦ ?_
  have hxTd := (hcd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have hXZ : XZ xTilde z = B z * XZ x z * (B z)ᴴ :=
    (isSpinTransformationOn_iff_XZ hU hB_cd hBG
      (hcd.differentiableOn (by norm_num)) (hx_cd.differentiableOn (by norm_num))).mp hspin z hz
  have h10 : XZ xTilde z 1 0 = 0 := by
    have hB10 := ((isInSpinGroupG_iff_coords (B z)).mp (hBG z hz)).1
    have hX10 : XZ x z 1 0 = 0 := by rw [(XZ_eq_matrix_of_isOrientedConformal hx hz).1]; rfl
    have hX11 : XZ x z 1 1 = 0 := by rw [(XZ_eq_matrix_of_isOrientedConformal hx hz).1]; rfl
    rw [hXZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, hB10, hX10, hX11]
    simp
  have hcz_eq : star (XZ xTilde z 1 0) =
      conjWirtingerDeriv (fun w ↦ (xTilde w 1 : ℂ) + I * (xTilde w 2 : ℂ)) z 1 := by
    rw [XZ_def, toHermC_apply_one_zero, star_sub, star_mul, show star I = -I by simp,
      ← xZBar_eq_star_xZ, ← xZBar_eq_star_xZ,
      xZBar_apply xTilde hxTd 1, xZBar_apply xTilde hxTd 2]
    have hf1 : fderiv ℝ (fun w ↦ (xTilde w 1 : ℂ)) z =
        Complex.ofRealCLM.comp (fderiv ℝ (fun w ↦ xTilde w 1) z) :=
      (Complex.ofRealCLM.hasFDerivAt.comp z (differentiableAt_pi.mp hxTd 1).hasFDerivAt).fderiv
    have hf2 : fderiv ℝ (fun w ↦ I * (xTilde w 2 : ℂ)) z =
        (I • Complex.ofRealCLM).comp (fderiv ℝ (fun w ↦ xTilde w 2) z) :=
      ((I • Complex.ofRealCLM).hasFDerivAt.comp z
        (differentiableAt_pi.mp hxTd 2).hasFDerivAt).fderiv
    have hsum : fderiv ℝ (fun w ↦ (xTilde w 1 : ℂ) + I * (xTilde w 2 : ℂ)) z =
        fderiv ℝ (fun w ↦ (xTilde w 1 : ℂ)) z + fderiv ℝ (fun w ↦ I * (xTilde w 2 : ℂ)) z :=
      fderiv_add (Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hxTd 1))
        ((I • Complex.ofRealCLM).differentiableAt.comp z (differentiableAt_pi.mp hxTd 2))
    rw [← wDzBar_def, wDzBar_apply, hsum]
    simp only [add_apply, hf1, hf2, ContinuousLinearMap.comp_apply, smul_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, fderiv_pi_apply xTilde hxTd 1 1,
      fderiv_pi_apply xTilde hxTd 1 2, fderiv_pi_apply xTilde hxTd Complex.I 1,
      fderiv_pi_apply xTilde hxTd Complex.I 2]
    ring_nf
  rw [← hcz_eq, h10, star_zero]

end SpinGroup

/-! ### 2. Compatibility Condition (`eqn:compatibility`) and Dirac Equation (`thm:Dirac`) -/

section DiracCompatibility

/-- Connection coefficient `Ω = F⁻¹ B⁻¹ B_z F`. -/
noncomputable def spinOmega (F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (F z)⁻¹ * (B z)⁻¹ * wDz B z * F z

/-- Connection coefficient `Λ = F⁻¹ B⁻¹ B_{z̄} F`. -/
noncomputable def spinLambda (F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (F z)⁻¹ * (B z)⁻¹ * wDzBar B z * F z

lemma spinOmega_def (F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    spinOmega F B z = (F z)⁻¹ * (B z)⁻¹ * wDz B z * F z := by rfl

lemma spinLambda_def (F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    spinLambda F B z = (F z)⁻¹ * (B z)⁻¹ * wDzBar B z * F z := by rfl

/-- Integrability compatibility condition:
`Ω_{12} ∈ ℝ`, `Λ_{21} ∈ ℝ`, and `\bar{Λ_{11}} + Ω_{22} = 0`. -/
def SpinCompatCond (F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : Prop :=
  (spinOmega F B z 0 1).im = 0 ∧ (spinLambda F B z 1 0).im = 0 ∧
    star (spinLambda F B z 0 0) + spinOmega F B z 1 1 = 0

lemma spinCompatCond_def (F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    SpinCompatCond F B z ↔
      (spinOmega F B z 0 1).im = 0 ∧ (spinLambda F B z 1 0).im = 0 ∧
        star (spinLambda F B z 0 0) + spinOmega F B z 1 1 = 0 := by rfl

private lemma upperTri_inv_mul_upperTri_mul_upperTri {P Q R : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P 1 0 = 0) (hQ : Q 1 0 = 0) (hR : R 1 0 = 0) :
    (P * Q * R) 1 0 = 0 ∧
      (P * Q * R) 0 0 = P 0 0 * Q 0 0 * R 0 0 ∧
      (P * Q * R) 1 1 = P 1 1 * Q 1 1 * R 1 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hP, hQ, hR, zero_mul, mul_zero, add_zero,
      zero_add]

lemma spinOmega_and_spinLambda_coords {F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hopen : IsOpen U) (hB_cd : ContDiffOn ℝ 1 B U) (hBG : ∀ w ∈ U, IsInSpinGroupG (B w))
    {z : ℂ} (hz : z ∈ U) (hSU : IsInSU101 (F z)) :
    spinOmega F B z 1 0 = 0 ∧ spinLambda F B z 1 0 = 0 ∧
      star (spinLambda F B z 0 0) = spinOmega F B z 1 1 := by
  obtain ⟨hSU_det, _⟩ := (isInSU101_def (F z)).mp hSU
  have hBd := (hB_cd.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hz)
  have hF10 := ((isInSU101_iff_coords (F z)).mp hSU).1
  have hFinv_10 : (F z)⁻¹ 1 0 = 0 := by
    rw [Matrix.inv_def, hSU_det]; simp [Matrix.adjugate_fin_two, hF10]
  have hFinv_00 : (F z)⁻¹ 0 0 * F z 0 0 = 1 := by
    have hmul := congrArg (· 0 0) (isInSU101_inv_mul_self hSU)
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hF10] using hmul
  have hFinv_11 : (F z)⁻¹ 1 1 * F z 1 1 = 1 := by
    have hmul := congrArg (· 1 1) (isInSU101_inv_mul_self hSU)
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hFinv_10] using hmul
  have hB10_ev : (fun w ↦ B w 1 0) =ᶠ[nhds z] (fun _ ↦ (0 : ℂ)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦
      ((isInSpinGroupG_iff_coords (B w)).mp (hBG w hw)).1
  have hBz10 : wDz B z 1 0 = 0 := by
    rw [wDz_matrix_apply B hBd 1 0, wDz_def, Filter.EventuallyEq.wirtingerDeriv_eq hB10_ev,
      ← wDz_def, wDz_const]
  have hBzb10 : wDzBar B z 1 0 = 0 := by
    rw [wDzBar_matrix_apply B hBd 1 0, wDzBar_def,
      Filter.EventuallyEq.conjWirtingerDeriv_eq hB10_ev, ← wDzBar_def, wDzBar_const]
  have hBinv := isInSpinGroupG_inv_coords (hBG z hz)
  have hOm_mid : ((B z)⁻¹ * wDz B z) 1 0 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hBinv.1, hBz10]
  have hLa_mid : ((B z)⁻¹ * wDzBar B z) 1 0 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hBinv.1, hBzb10]
  have hOm_ut := upperTri_inv_mul_upperTri_mul_upperTri hFinv_10 hOm_mid hF10
  have hLa_ut := upperTri_inv_mul_upperTri_mul_upperTri hFinv_10 hLa_mid hF10
  refine ⟨by rw [spinOmega_def, Matrix.mul_assoc (F z)⁻¹]; exact hOm_ut.1,
    by rw [spinLambda_def, Matrix.mul_assoc (F z)⁻¹]; exact hLa_ut.1, ?_⟩
  have hB00_d : DifferentiableAt ℝ (fun w ↦ B w 0 0) z :=
    (differentiableAt_matrix_iff B z).mp hBd 0 0
  have hB11_ev : (fun w ↦ B w 1 1) =ᶠ[nhds z] (fun w ↦ star (B w 0 0)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦
      ((isInSpinGroupG_iff_coords (B w)).mp (hBG w hw)).2.1
  have hB11_dz : wDz (fun w ↦ B w 1 1) z = star (wDzBar (fun w ↦ B w 0 0) z) := by
    rw [wDz_def, Filter.EventuallyEq.wirtingerDeriv_eq hB11_ev, ← wDz_def, wDz_star _ hB00_d]
  have hLa00 : spinLambda F B z 0 0 = (B z 0 0)⁻¹ * wDzBar (fun w ↦ B w 0 0) z := by
    rw [spinLambda_def, Matrix.mul_assoc (F z)⁻¹, hLa_ut.2.1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hBzb10, mul_zero, add_zero, hBinv.2.1]
    rw [wDzBar_matrix_apply B hBd 0 0]
    calc (F z)⁻¹ 0 0 * ((B z 0 0)⁻¹ * wDzBar (fun w ↦ B w 0 0) z) * F z 0 0
        = ((F z)⁻¹ 0 0 * F z 0 0) * ((B z 0 0)⁻¹ * wDzBar (fun w ↦ B w 0 0) z) := by ring
      _ = (B z 0 0)⁻¹ * wDzBar (fun w ↦ B w 0 0) z := by rw [hFinv_00, one_mul]
  have hOm11 : spinOmega F B z 1 1 = (star (B z 0 0))⁻¹ * star (wDzBar (fun w ↦ B w 0 0) z) := by
    rw [spinOmega_def, Matrix.mul_assoc (F z)⁻¹, hOm_ut.2.2]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hBinv.1, zero_mul, zero_add, hBinv.2.2]
    rw [wDz_matrix_apply B hBd 1 1, hB11_dz]
    calc (F z)⁻¹ 1 1 * ((star (B z 0 0))⁻¹ * star (wDzBar (fun w ↦ B w 0 0) z)) * F z 1 1
        = ((F z)⁻¹ 1 1 * F z 1 1) * ((star (B z 0 0))⁻¹ * star (wDzBar (fun w ↦ B w 0 0) z)) :=
          by ring
      _ = (star (B z 0 0))⁻¹ * star (wDzBar (fun w ↦ B w 0 0) z) := by rw [hFinv_11, one_mul]
  rw [hLa00, hOm11, star_mul, star_inv₀]; ring

theorem spinCompatCond_iff_entries {F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hopen : IsOpen U) (hB_cd : ContDiffOn ℝ 1 B U) (hBG : ∀ w ∈ U, IsInSpinGroupG (B w))
    {z : ℂ} (hz : z ∈ U) (hSU : IsInSU101 (F z)) :
    SpinCompatCond F B z ↔
      (spinOmega F B z 0 1).im = 0 ∧ spinOmega F B z 1 1 = 0 ∧
        spinLambda F B z 0 0 = 0 ∧ spinLambda F B z 1 0 = 0 := by
  obtain ⟨_, hLa10, hstar⟩ := spinOmega_and_spinLambda_coords hopen hB_cd hBG hz hSU
  constructor
  · rintro ⟨him, _, hsum⟩
    have hOm11 : spinOmega F B z 1 1 = 0 := by
      rw [hstar] at hsum
      have h2 : (2 : ℂ) * spinOmega F B z 1 1 = 0 := by linear_combination hsum
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hLa00 : spinLambda F B z 0 0 = 0 := by
      have hs0 : star (spinLambda F B z 0 0) = 0 := by rw [hstar, hOm11]
      simpa using congrArg star hs0
    exact ⟨him, hOm11, hLa00, hLa10⟩
  · rintro ⟨him, hOm11, hLa00, _⟩
    exact ⟨him, by simp [hLa10], by simp [hLa00, hOm11]⟩

private lemma hatF_wirtinger {F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hFd : DifferentiableAt ℝ F z) (hBd : DifferentiableAt ℝ B z)
    (hBG : IsInSpinGroupG (B z)) :
    (F z)⁻¹ * (B z)⁻¹ * wDz (fun w ↦ B w * F w) z = spinOmega F B z + (F z)⁻¹ * wDz F z ∧
      (F z)⁻¹ * (B z)⁻¹ * wDzBar (fun w ↦ B w * F w) z =
        spinLambda F B z + (F z)⁻¹ * wDzBar F z := by
  have hBinv : (B z)⁻¹ * B z = 1 := isInSpinGroupG_inv_mul_self hBG
  refine ⟨?_, ?_⟩
  · rw [wDz_matrix_mul hBd hFd, Matrix.mul_add]
    calc (F z)⁻¹ * (B z)⁻¹ * (wDz B z * F z) + (F z)⁻¹ * (B z)⁻¹ * (B z * wDz F z)
        = (F z)⁻¹ * (B z)⁻¹ * wDz B z * F z + (F z)⁻¹ * ((B z)⁻¹ * B z) * wDz F z := by
          simp only [Matrix.mul_assoc]
      _ = spinOmega F B z + (F z)⁻¹ * wDz F z := by rw [hBinv, Matrix.mul_one]; rfl
  · rw [wDzBar_matrix_mul hBd hFd, Matrix.mul_add]
    calc (F z)⁻¹ * (B z)⁻¹ * (wDzBar B z * F z) + (F z)⁻¹ * (B z)⁻¹ * (B z * wDzBar F z)
        = (F z)⁻¹ * (B z)⁻¹ * wDzBar B z * F z + (F z)⁻¹ * ((B z)⁻¹ * B z) * wDzBar F z := by
          simp only [Matrix.mul_assoc]
      _ = spinLambda F B z + (F z)⁻¹ * wDzBar F z := by rw [hBinv, Matrix.mul_one]; rfl

private lemma wDzBar_B_XZ_Bstar {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ}
    {F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) (hF : IsAdaptedHermitianFrameOn x σ F U)
    (hB_cd : ContDiffOn ℝ 1 B U) (hBG : ∀ w ∈ U, IsInSpinGroupG (B w)) {z : ℂ} (hz : z ∈ U) :
    wDzBar (fun w ↦ B w * XZ x w * (B w)ᴴ) z =
      (Real.exp (σ z) : ℂ) • (B z * F z *
        Matrix.of ![![star (spinOmega F B z 0 1) + (Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ),
          spinLambda F B z 0 0 + star (spinOmega F B z 1 1)], ![0, spinLambda F B z 1 0]] *
        (B z * F z)ᴴ) := by
  obtain ⟨hU, _, hσ_cd, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  obtain ⟨hF_open, hF_cd, hF_su, _⟩ := (isAdaptedHermitianFrameOn_def x σ F U).mp hF
  have hFd : DifferentiableAt ℝ F z :=
    (hF_cd.differentiableOn one_ne_zero).differentiableAt (hF_open.mem_nhds hz)
  have hBd : DifferentiableAt ℝ B z :=
    (hB_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hσd : DifferentiableAt ℝ σ z :=
    (hσ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hSU := hF_su z hz
  have hG := hBG z hz
  set Fhat : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ B w * F w
  have hFhd : DifferentiableAt ℝ Fhat z := differentiableAt_matrix_mul hBd hFd
  have hFhcd := differentiableAt_matrix_conjTranspose Fhat hFhd
  have hFhep : DifferentiableAt ℝ (fun w ↦ Fhat w * matEp) z :=
    differentiableAt_matrix_mul hFhd (differentiableAt_const matEp)
  have hFhmat : DifferentiableAt ℝ (fun w ↦ Fhat w * matEp * (Fhat w)ᴴ) z :=
    differentiableAt_matrix_mul hFhep hFhcd
  have hexp_d : DifferentiableAt ℝ (fun w ↦ (Real.exp (σ w) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hσd.exp
  have hev : (fun w ↦ B w * XZ x w * (B w)ᴴ) =ᶠ[nhds z]
      fun w ↦ (Real.exp (σ w) : ℂ) • (Fhat w * matEp * (Fhat w)ᴴ) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ by
      dsimp only
      rw [(XZ_eq_of_isAdaptedHermitianFrameOn hx hF hw).1, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Fhat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hd : wDzBar (fun w ↦ B w * XZ x w * (B w)ᴴ) z =
      wDzBar (fun w ↦ (Real.exp (σ w) : ℂ) • (Fhat w * matEp * (Fhat w)ᴴ)) z := by
    rw [wDzBar_def, wDzBar_def]
    exact congrArg (fun φ : ℂ →L⋆[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦ φ 1)
      (Filter.EventuallyEq.conjWirtingerDeriv_eq hev)
  have hFh_mul : Fhat z * ((F z)⁻¹ * (B z)⁻¹) = 1 := by
    calc (B z * F z) * ((F z)⁻¹ * (B z)⁻¹)
        = B z * (F z * (F z)⁻¹) * (B z)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [isInSU101_mul_inv_self hSU, Matrix.mul_one, isInSpinGroupG_mul_inv_self hG]
  have hU_mul : wDz Fhat z = Fhat z * (spinOmega F B z + (F z)⁻¹ * wDz F z) := by
    rw [← (hatF_wirtinger hFd hBd hG).1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show Fhat z * (F z)⁻¹ * (B z)⁻¹ = Fhat z * ((F z)⁻¹ * (B z)⁻¹) by simp [Matrix.mul_assoc],
      hFh_mul, Matrix.one_mul]
  have hV_mul : wDzBar Fhat z = Fhat z * (spinLambda F B z + (F z)⁻¹ * wDzBar F z) := by
    rw [← (hatF_wirtinger hFd hBd hG).2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show Fhat z * (F z)⁻¹ * (B z)⁻¹ = Fhat z * ((F z)⁻¹ * (B z)⁻¹) by simp [Matrix.mul_assoc],
      hFh_mul, Matrix.one_mul]
  rw [hd, wDzBar_smul hexp_d hFhmat, wDzBar_ofReal_exp σ hσd,
    wDzBar_matrix_mul hFhep hFhcd, wDzBar_matrix_mul hFhd (differentiableAt_const matEp),
    wDzBar_const, Matrix.mul_zero, add_zero, wDzBar_matrix_conjTranspose Fhat hFhd,
    hV_mul, hU_mul, Matrix.conjTranspose_mul (Fhat z)]
  have hgw := frame_wirtinger_eq hx hF hz
  have hcore : (wDzBarR σ z) • matEp +
      (spinLambda F B z + (F z)⁻¹ * wDzBar F z) * matEp +
      matEp * (spinOmega F B z + (F z)⁻¹ * wDz F z)ᴴ =
      Matrix.of ![![star (spinOmega F B z 0 1) + (Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ),
        spinLambda F B z 0 0 + star (spinOmega F B z 1 1)], ![0, spinLambda F B z 1 0]] := by
    rw [hgw.1, hgw.2]
    have hstar_s : star (wDzR σ z) = wDzBarR σ z := (wDzBarR_eq_star_wDzR σ z).symm
    have hstar_h : star ((Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ)) =
        (Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ) := by
      rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    ext i j; fin_cases i <;> fin_cases j <;> dsimp <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        matEp_apply, star_add, star_div₀, star_neg, star_ofNat, ← Complex.star_def, hstar_s,
        hstar_h] <;> ring
  calc (Real.exp (σ z) : ℂ) • (Fhat z * (spinLambda F B z + (F z)⁻¹ * wDzBar F z) * matEp *
          (Fhat z)ᴴ + Fhat z * matEp * ((spinOmega F B z + (F z)⁻¹ * wDz F z)ᴴ * (Fhat z)ᴴ)) +
        ((Real.exp (σ z) : ℂ) * wDzBarR σ z) • (Fhat z * matEp * (Fhat z)ᴴ)
      = (Real.exp (σ z) : ℂ) • (Fhat z *
          ((wDzBarR σ z) • matEp + (spinLambda F B z + (F z)⁻¹ * wDzBar F z) * matEp +
            matEp * (spinOmega F B z + (F z)⁻¹ * wDz F z)ᴴ) * (Fhat z)ᴴ) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
            smul_smul, Matrix.mul_assoc]
          abel
    _ = _ := by rw [hcore]

theorem wDzBar_B_XZ_Bstar_hermitian_iff {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ}
    {F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) (hF : IsAdaptedHermitianFrameOn x σ F U)
    (hB_cd : ContDiffOn ℝ 1 B U) (hBG : ∀ w ∈ U, IsInSpinGroupG (B w)) {z : ℂ} (hz : z ∈ U) :
    (wDzBar (fun w ↦ B w * XZ x w * (B w)ᴴ) z).IsHermitian ↔ SpinCompatCond F B z := by
  obtain ⟨_, _, hF_su, _⟩ := (isAdaptedHermitianFrameOn_def x σ F U).mp hF
  have hSU := hF_su z hz
  have hG := hBG z hz
  rw [wDzBar_B_XZ_Bstar hx hF hB_cd hBG hz]
  set M := Matrix.of ![![star (spinOmega F B z 0 1) +
      (Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ),
    spinLambda F B z 0 0 + star (spinOmega F B z 1 1)], ![0, spinLambda F B z 1 0]]
  set Fhat := B z * F z
  have hFhi : (F z)⁻¹ * (B z)⁻¹ * Fhat = 1 := by
    calc (F z)⁻¹ * (B z)⁻¹ * (B z * F z)
        = (F z)⁻¹ * ((B z)⁻¹ * B z) * F z := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [isInSpinGroupG_inv_mul_self hG, Matrix.mul_one, isInSU101_inv_mul_self hSU]
  have hFhic : Fhatᴴ * ((B z)ᴴ)⁻¹ * ((F z)ᴴ)⁻¹ = 1 := by
    calc (B z * F z)ᴴ * ((B z)ᴴ)⁻¹ * ((F z)ᴴ)⁻¹
        = (F z)ᴴ * ((B z)ᴴ * ((B z)ᴴ)⁻¹) * ((F z)ᴴ)⁻¹ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [isInSpinGroupG_conjTranspose_mul_inv hG, Matrix.mul_one,
        isInSU101_conjTranspose_mul_inv hSU]
  have h_eq : ((Real.exp (σ z) : ℂ) • (Fhat * M * Fhatᴴ)).IsHermitian ↔ M.IsHermitian := by
    constructor
    · intro hH
      have hH' := hH.eq
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul (Fhat * M), Matrix.conjTranspose_mul Fhat,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at hH'
      have hexp : (Real.exp (-σ z) : ℂ) * (Real.exp (σ z) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
      have hconj := congrArg (fun X ↦ (Real.exp (-σ z) : ℂ) •
        (((F z)⁻¹ * (B z)⁻¹) * X * (((B z)ᴴ)⁻¹ * ((F z)ᴴ)⁻¹))) hH'
      have simplify : ∀ N : Matrix (Fin 2) (Fin 2) ℂ,
          (Real.exp (-σ z) : ℂ) • (((F z)⁻¹ * (B z)⁻¹) *
            ((Real.exp (σ z) : ℂ) • (Fhat * N * Fhatᴴ)) * (((B z)ᴴ)⁻¹ * ((F z)ᴴ)⁻¹)) = N :=
        fun N ↦ by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hexp, one_smul]
          calc ((F z)⁻¹ * (B z)⁻¹) * (Fhat * N * Fhatᴴ) * (((B z)ᴴ)⁻¹ * ((F z)ᴴ)⁻¹)
              = ((F z)⁻¹ * (B z)⁻¹ * Fhat) * N * (Fhatᴴ * ((B z)ᴴ)⁻¹ * ((F z)ᴴ)⁻¹) := by
                simp only [Matrix.mul_assoc]
            _ = N := by rw [hFhi, hFhic, Matrix.one_mul, Matrix.mul_one]
      have hrew : B z * (F z * (Mᴴ * Fhatᴴ)) = Fhat * Mᴴ * Fhatᴴ := by
        simp only [Fhat, Matrix.mul_assoc]
      rw [hrew, simplify Mᴴ, simplify M] at hconj
      exact hconj
    · intro hM
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      congr 1
      exact Matrix.isHermitian_mul_mul_conjTranspose Fhat hM
  rw [h_eq]
  constructor
  · intro hM
    have hOm_im : (spinOmega F B z 0 1).im = 0 := by
      have h00 := congrArg (· 0 0) hM.eq
      dsimp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero] at h00
      have him := congrArg Complex.im h00
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_im,
        add_im, mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero] at him
      linarith
    have hLa_im : (spinLambda F B z 1 0).im = 0 := by
      have h11 := congrArg (· 1 1) hM.eq
      simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h11
      have him := congrArg Complex.im h11
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hdiag : star (spinLambda F B z 0 0) + spinOmega F B z 1 1 = 0 := by
      have h01 := congrArg (· 0 1) hM.eq
      dsimp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h01
      rw [star_zero] at h01
      have h01' := congrArg star h01.symm
      rw [star_add, star_star, star_zero] at h01'
      exact h01'
    exact ⟨hOm_im, hLa_im, hdiag⟩
  · rintro ⟨hOm_im, hLa_im, hdiag⟩
    have hOm_star : star (spinOmega F B z 0 1) = spinOmega F B z 0 1 := by
      apply Complex.ext <;> simp [hOm_im]
    have hLa_star : star (spinLambda F B z 1 0) = spinLambda F B z 1 0 := by
      apply Complex.ext <;> simp [hLa_im]
    ext i j; fin_cases i <;> fin_cases j <;> dsimp [M]
    · simp only [← Complex.star_def]
      rw [star_add, star_star, star_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal, ← Complex.star_def, hOm_star]; ring
    · simp only [← Complex.star_def]
      rw [star_zero]
      have h01_eq := congrArg star hdiag
      rw [star_add, star_star, star_zero] at h01_eq
      exact h01_eq.symm
    · simp only [← Complex.star_def]
      rw [star_add, star_star]
      exact hdiag
    · exact hLa_star

/-- The **Dirac-type equation** for spin transformations in isotropic 3-space:
`B⁻¹ dB ∧ dX = -ρ dX ∧ P̃ dX` evaluated on all tangent pairs `(u, v)`. -/
def diracEquationOn (x : ℂ → Fin 4 → ℝ) (B : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, ∀ u v : ℂ,
    (B z)⁻¹ * fderiv ℝ B z u * toHermMat (fderiv ℝ x z v) -
      (B z)⁻¹ * fderiv ℝ B z v * toHermMat (fderiv ℝ x z u) =
      (-ρ z : ℂ) •
        (toHermMat (fderiv ℝ x z u) * matPTilde * toHermMat (fderiv ℝ x z v) -
          toHermMat (fderiv ℝ x z v) * matPTilde * toHermMat (fderiv ℝ x z u))

lemma diracEquationOn_def (x : ℂ → Fin 4 → ℝ) (B : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : ℂ → ℝ) (U : Set ℂ) :
    diracEquationOn x B ρ U ↔
      ∀ z ∈ U, ∀ u v : ℂ,
        (B z)⁻¹ * fderiv ℝ B z u * toHermMat (fderiv ℝ x z v) -
          (B z)⁻¹ * fderiv ℝ B z v * toHermMat (fderiv ℝ x z u) =
          (-ρ z : ℂ) •
            (toHermMat (fderiv ℝ x z u) * matPTilde * toHermMat (fderiv ℝ x z v) -
              toHermMat (fderiv ℝ x z v) * matPTilde * toHermMat (fderiv ℝ x z u)) := by
  rfl

private lemma alternating_pair_eq_of_unit_I {A₁ A₂ C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ}
    {P : Matrix (Fin 2) (Fin 2) ℂ} (D₁ D₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hD₁ : ∀ u : ℂ, D₁ u = (u.re : ℂ) • A₁ + (u.im : ℂ) • A₂)
    (hD₂ : ∀ u : ℂ, D₂ u = (u.re : ℂ) • C₁ + (u.im : ℂ) • C₂)
    (h1I : D₁ 1 * D₂ Complex.I - D₁ Complex.I * D₂ 1 =
      P * (D₂ 1 * matPTilde * D₂ Complex.I - D₂ Complex.I * matPTilde * D₂ 1)) :
    ∀ u v : ℂ, D₁ u * D₂ v - D₁ v * D₂ u =
      P * (D₂ u * matPTilde * D₂ v - D₂ v * matPTilde * D₂ u) := by
  have h1 : A₁ = D₁ 1 := by simp [hD₁]
  have h2 : A₂ = D₁ Complex.I := by simp [hD₁]
  have g1 : C₁ = D₂ 1 := by simp [hD₂]
  have g2 : C₂ = D₂ Complex.I := by simp [hD₂]
  intro u v
  have hL : D₁ u * D₂ v - D₁ v * D₂ u =
      ((u.re * v.im - v.re * u.im : ℝ) : ℂ) •
        (D₁ 1 * D₂ Complex.I - D₁ Complex.I * D₂ 1) := by
    rw [hD₁ u, hD₁ v, hD₂ u, hD₂ v, h1, h2, g1, g2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, smul_eq_mul]
    push_cast
    ring
  have hR : P * (D₂ u * matPTilde * D₂ v - D₂ v * matPTilde * D₂ u) =
      ((u.re * v.im - v.re * u.im : ℝ) : ℂ) •
        (P * (D₂ 1 * matPTilde * D₂ Complex.I - D₂ Complex.I * matPTilde * D₂ 1)) := by
    rw [hD₂ u, hD₂ v, g1, g2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, smul_eq_mul]
    push_cast
    ring
  rw [hL, hR, h1I]

/-- Equivalence between `diracEquationOn` at `z` and the matrix identity
`[[Ω_{12}, -Λ_{11}], [Ω_{22}, -Λ_{21}]] = [[ρ e^σ, 0], [0, 0]]`. -/
theorem diracEquationAt_iff_matrix {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ}
    {F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ρ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) (hF : IsAdaptedHermitianFrameOn x σ F U)
    {z : ℂ} (hz : z ∈ U) :
    (∀ u v : ℂ,
      (B z)⁻¹ * fderiv ℝ B z u * toHermMat (fderiv ℝ x z v) -
        (B z)⁻¹ * fderiv ℝ B z v * toHermMat (fderiv ℝ x z u) =
        (-ρ z : ℂ) •
          (toHermMat (fderiv ℝ x z u) * matPTilde * toHermMat (fderiv ℝ x z v) -
            toHermMat (fderiv ℝ x z v) * matPTilde * toHermMat (fderiv ℝ x z u))) ↔
      Matrix.of ![![spinOmega F B z 0 1, -spinLambda F B z 0 0],
          ![spinOmega F B z 1 1, -spinLambda F B z 1 0]] =
        Matrix.of ![![((ρ z * Real.exp (σ z) : ℝ) : ℂ), 0], ![0, 0]] := by
  obtain ⟨hU, hx_cd, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  obtain ⟨_, _, hF_su, _⟩ := (isAdaptedHermitianFrameOn_def x σ F U).mp hF
  have hxd := (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have hSU := hF_su z hz
  have hL_wirt : (B z)⁻¹ * fderiv ℝ B z 1 * toHermMat (fderiv ℝ x z Complex.I) -
      (B z)⁻¹ * fderiv ℝ B z Complex.I * toHermMat (fderiv ℝ x z 1) =
      (-2 * I * (Real.exp (σ z) : ℂ)) •
        (F z * Matrix.of ![![spinOmega F B z 0 1, -spinLambda F B z 0 0],
          ![spinOmega F B z 1 1, -spinLambda F B z 1 0]] * (F z)ᴴ) := by
    have hB1 : fderiv ℝ B z 1 = wDz B z + wDzBar B z := (wDz_add_wDzBar B z).symm
    have hBI : fderiv ℝ B z Complex.I = I • (wDz B z - wDzBar B z) :=
      (I_smul_wDz_sub_wDzBar B z).symm
    have hX1 : toHermMat (fderiv ℝ x z 1) = XZ x z + XZBar x z := (XZ_add_XZBar x hxd).symm
    have hXI : toHermMat (fderiv ℝ x z Complex.I) = I • (XZ x z - XZBar x z) :=
      (I_smul_XZ_sub_XZBar x hxd).symm
    have hOm : (B z)⁻¹ * wDz B z = F z * spinOmega F B z * (F z)⁻¹ := by
      calc (B z)⁻¹ * wDz B z
          = (F z * (F z)⁻¹) * ((B z)⁻¹ * wDz B z) * (F z * (F z)⁻¹) := by
            rw [isInSU101_mul_inv_self hSU, Matrix.one_mul, Matrix.mul_one]
        _ = F z * spinOmega F B z * (F z)⁻¹ := by
            rw [spinOmega_def]; simp only [Matrix.mul_assoc]
    have hLa : (B z)⁻¹ * wDzBar B z = F z * spinLambda F B z * (F z)⁻¹ := by
      calc (B z)⁻¹ * wDzBar B z
          = (F z * (F z)⁻¹) * ((B z)⁻¹ * wDzBar B z) * (F z * (F z)⁻¹) := by
            rw [isInSU101_mul_inv_self hSU, Matrix.one_mul, Matrix.mul_one]
        _ = F z * spinLambda F B z * (F z)⁻¹ := by
            rw [spinLambda_def]; simp only [Matrix.mul_assoc]
    have hL1 : (B z)⁻¹ * fderiv ℝ B z 1 =
        F z * spinOmega F B z * (F z)⁻¹ + F z * spinLambda F B z * (F z)⁻¹ := by
      rw [hB1, Matrix.mul_add, hOm, hLa]
    have hLI : (B z)⁻¹ * fderiv ℝ B z Complex.I =
        I • (F z * spinOmega F B z * (F z)⁻¹ - F z * spinLambda F B z * (F z)⁻¹) := by
      rw [hBI, Matrix.mul_smul, Matrix.mul_sub, hOm, hLa]
    have hXZs := XZ_eq_of_isAdaptedHermitianFrameOn hx hF hz
    have hprod1 : (F z * spinOmega F B z * (F z)⁻¹) *
        ((Real.exp (σ z) : ℂ) • (F z * matEm * (F z)ᴴ)) =
        (Real.exp (σ z) : ℂ) • (F z * (spinOmega F B z * matEm) * (F z)ᴴ) := by
      rw [Matrix.mul_smul]
      congr 1
      calc (F z * spinOmega F B z * (F z)⁻¹) * (F z * matEm * (F z)ᴴ)
          = F z * spinOmega F B z * ((F z)⁻¹ * F z) * matEm * (F z)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = F z * (spinOmega F B z * matEm) * (F z)ᴴ := by
            rw [isInSU101_inv_mul_self hSU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hprod2 : (F z * spinLambda F B z * (F z)⁻¹) *
        ((Real.exp (σ z) : ℂ) • (F z * matEp * (F z)ᴴ)) =
        (Real.exp (σ z) : ℂ) • (F z * (spinLambda F B z * matEp) * (F z)ᴴ) := by
      rw [Matrix.mul_smul]
      congr 1
      calc (F z * spinLambda F B z * (F z)⁻¹) * (F z * matEp * (F z)ᴴ)
          = F z * spinLambda F B z * ((F z)⁻¹ * F z) * matEp * (F z)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = F z * (spinLambda F B z * matEp) * (F z)ᴴ := by
            rw [isInSU101_inv_mul_self hSU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hmat : spinOmega F B z * matEm - spinLambda F B z * matEp =
        Matrix.of ![![spinOmega F B z 0 1, -spinLambda F B z 0 0],
          ![spinOmega F B z 1 1, -spinLambda F B z 1 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, matEm_apply, matEp_apply]
    have hcomb :
        (F z * spinOmega F B z * (F z)⁻¹ + F z * spinLambda F B z * (F z)⁻¹) *
            (I • ((Real.exp (σ z) : ℂ) • (F z * matEp * (F z)ᴴ) -
              (Real.exp (σ z) : ℂ) • (F z * matEm * (F z)ᴴ))) -
          I • (F z * spinOmega F B z * (F z)⁻¹ - F z * spinLambda F B z * (F z)⁻¹) *
            ((Real.exp (σ z) : ℂ) • (F z * matEp * (F z)ᴴ) +
              (Real.exp (σ z) : ℂ) • (F z * matEm * (F z)ᴴ)) =
        (-2 * I) •
          ((F z * spinOmega F B z * (F z)⁻¹) * ((Real.exp (σ z) : ℂ) • (F z * matEm * (F z)ᴴ)) -
            (F z * spinLambda F B z * (F z)⁻¹) *
              ((Real.exp (σ z) : ℂ) • (F z * matEp * (F z)ᴴ))) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp; ring
    rw [hL1, hLI, hX1, hXI, hXZs.1, hXZs.2, hcomb, hprod1, hprod2, ← smul_sub, smul_smul,
      ← Matrix.sub_mul, ← Matrix.mul_sub, hmat]
  have hR_wirt : (-ρ z : ℂ) •
      (toHermMat (fderiv ℝ x z 1) * matPTilde * toHermMat (fderiv ℝ x z Complex.I) -
        toHermMat (fderiv ℝ x z Complex.I) * matPTilde * toHermMat (fderiv ℝ x z 1)) =
      (-2 * I * (Real.exp (σ z) : ℂ)) •
        (F z * Matrix.of ![![((ρ z * Real.exp (σ z) : ℝ) : ℂ), 0], ![0, 0]] * (F z)ᴴ) := by
    have hX1 : toHermMat (fderiv ℝ x z 1) = XZ x z + XZBar x z := (XZ_add_XZBar x hxd).symm
    have hXI : toHermMat (fderiv ℝ x z Complex.I) = I • (XZ x z - XZBar x z) :=
      (I_smul_XZ_sub_XZBar x hxd).symm
    have hXZs := XZ_eq_of_isAdaptedHermitianFrameOn hx hF hz
    rw [hX1, hXI, hXZs.1, hXZs.2]
    have hcomb :
        ((Real.exp (σ z) : ℂ) • (F z * matEp * (F z)ᴴ) +
            (Real.exp (σ z) : ℂ) • (F z * matEm * (F z)ᴴ)) * matPTilde *
          (I • ((Real.exp (σ z) : ℂ) • (F z * matEp * (F z)ᴴ) -
            (Real.exp (σ z) : ℂ) • (F z * matEm * (F z)ᴴ))) -
          (I • ((Real.exp (σ z) : ℂ) • (F z * matEp * (F z)ᴴ) -
            (Real.exp (σ z) : ℂ) • (F z * matEm * (F z)ᴴ))) * matPTilde *
          ((Real.exp (σ z) : ℂ) • (F z * matEp * (F z)ᴴ) +
            (Real.exp (σ z) : ℂ) • (F z * matEm * (F z)ᴴ)) =
        (-2 * I * (Real.exp (σ z) : ℂ) * (Real.exp (σ z) : ℂ)) •
          ((F z * matEp * (F z)ᴴ) * matPTilde * (F z * matEm * (F z)ᴴ) -
            (F z * matEm * (F z)ᴴ) * matPTilde * (F z * matEp * (F z)ᴴ)) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp; ring
    have hp1 : (F z * matEp * (F z)ᴴ) * matPTilde * (F z * matEm * (F z)ᴴ) =
        F z * (matEp * matPTilde * matEm) * (F z)ᴴ := by
      calc (F z * matEp * (F z)ᴴ) * matPTilde * (F z * matEm * (F z)ᴴ)
          = F z * matEp * ((F z)ᴴ * matPTilde * F z) * matEm * (F z)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = F z * (matEp * matPTilde * matEm) * (F z)ᴴ := by
            rw [isInSU101_conjTranspose_matPTilde hSU]; simp only [Matrix.mul_assoc]
    have hp2 : (F z * matEm * (F z)ᴴ) * matPTilde * (F z * matEp * (F z)ᴴ) =
        F z * (matEm * matPTilde * matEp) * (F z)ᴴ := by
      calc (F z * matEm * (F z)ᴴ) * matPTilde * (F z * matEp * (F z)ᴴ)
          = F z * matEm * ((F z)ᴴ * matPTilde * F z) * matEp * (F z)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = F z * (matEm * matPTilde * matEp) * (F z)ᴴ := by
            rw [isInSU101_conjTranspose_matPTilde hSU]; simp only [Matrix.mul_assoc]
    have hmat : matEp * matPTilde * matEm - matEm * matPTilde * matEp =
        Matrix.of ![![(-1 : ℂ), 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, matEp_apply, matPTilde_apply, matEm_apply]
    rw [hcomb, hp1, hp2, ← Matrix.sub_mul, ← Matrix.mul_sub, hmat, smul_smul]
    have hs_eq : ((-ρ z : ℂ) * (-2 * I * (Real.exp (σ z) : ℂ) * (Real.exp (σ z) : ℂ))) •
        Matrix.of ![![(-1 : ℂ), 0], ![0, 0]] =
        (-2 * I * (Real.exp (σ z) : ℂ)) •
          Matrix.of ![![((ρ z * Real.exp (σ z) : ℝ) : ℂ), 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    rw [Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.smul_mul, hs_eq, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc]
  constructor
  · intro h
    have h1I := h 1 Complex.I
    rw [hL_wirt, hR_wirt] at h1I
    have hne : -2 * I * (Real.exp (σ z) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    have hconj := congrArg (fun M ↦ ((-2 * I * (Real.exp (σ z) : ℂ))⁻¹) •
      ((F z)⁻¹ * M * ((F z)ᴴ)⁻¹)) h1I
    have simp_side : ∀ N : Matrix (Fin 2) (Fin 2) ℂ,
        ((-2 * I * (Real.exp (σ z) : ℂ))⁻¹) • ((F z)⁻¹ *
          ((-2 * I * (Real.exp (σ z) : ℂ)) • (F z * N * (F z)ᴴ)) * ((F z)ᴴ)⁻¹) = N := fun N ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hne, one_smul]
      calc (F z)⁻¹ * (F z * N * (F z)ᴴ) * ((F z)ᴴ)⁻¹
          = ((F z)⁻¹ * F z) * N * ((F z)ᴴ * ((F z)ᴴ)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = N := by rw [isInSU101_inv_mul_self hSU, isInSU101_conjTranspose_mul_inv hSU,
          Matrix.one_mul, Matrix.mul_one]
    rwa [simp_side, simp_side] at hconj
  · intro hmat
    have h1I : (B z)⁻¹ * fderiv ℝ B z 1 * toHermMat (fderiv ℝ x z Complex.I) -
        (B z)⁻¹ * fderiv ℝ B z Complex.I * toHermMat (fderiv ℝ x z 1) =
        ((-ρ z : ℂ) • 1) *
          (toHermMat (fderiv ℝ x z 1) * matPTilde * toHermMat (fderiv ℝ x z Complex.I) -
            toHermMat (fderiv ℝ x z Complex.I) * matPTilde * toHermMat (fderiv ℝ x z 1)) := by
      rw [Matrix.smul_mul, Matrix.one_mul, hL_wirt, hR_wirt, hmat]
    let D₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ (B z)⁻¹ * fderiv ℝ B z u
    let D₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ toHermMat (fderiv ℝ x z u)
    have hD₁ : ∀ u : ℂ, D₁ u = (u.re : ℂ) • D₁ 1 + (u.im : ℂ) • D₁ Complex.I := fun u ↦ by
      have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
      dsimp [D₁]
      conv_lhs => rw [hu, map_add, map_smul, map_smul, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_smul]
    have hD₂ : ∀ u : ℂ, D₂ u = (u.re : ℂ) • D₂ 1 + (u.im : ℂ) • D₂ Complex.I := fun u ↦ by
      have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
      dsimp [D₂]
      conv_lhs => rw [hu, map_add, map_smul, map_smul, toHermMat.map_add, toHermMat.map_smul,
        toHermMat.map_smul]
    have hall := alternating_pair_eq_of_unit_I D₁ D₂ hD₁ hD₂ h1I
    intro u v
    simpa only [D₁, D₂, Matrix.smul_mul, Matrix.one_mul] using hall u v

end DiracCompatibility

/-! ### 3. Frame, Mean Curvature, and Hopf Differential Transformation (`eqn:newMean`) -/

section CurvatureTransformation

/-- Rescaled adapted `SU(1, 0, 1)` Hermitian frame `F̃ = (det B)^{-1/2} B F` for a spin
transformation `dX̃ = B dX B^*`. -/
noncomputable def spinAdaptedFrame (B F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt (B z).det.re)⁻¹ : ℂ) • (B z * F z)

lemma spinAdaptedFrame_def (B F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    spinAdaptedFrame B F z = ((Real.sqrt (B z).det.re)⁻¹ : ℂ) • (B z * F z) := by rfl

/-- `spinAdaptedFrame B F` is an adapted `SU(1, 0, 1)` Hermitian frame for `xTilde`. -/
theorem isAdaptedHermitianFrameOn_spinAdaptedFrame {xTilde x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ}
    {F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hx : IsOrientedConformalImmersionOn x σ U)
    (hF : IsAdaptedHermitianFrameOn x σ F U)
    (hcd : ContDiffOn ℝ 2 xTilde U)
    (hxI : ∀ z ∈ U, xTilde z ∈ isotropicSpaceSubmodule)
    (hspin : IsSpinTransformationOn xTilde x B U) :
    IsAdaptedHermitianFrameOn xTilde (fun z ↦ σ z + Real.log (B z).det.re)
      (spinAdaptedFrame B F) U := by
  obtain ⟨hx1, _⟩ := (isOrientedConformalImmersionOn_def x σ U).mp hx
  obtain ⟨_, hx_cd, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx1
  obtain ⟨_, hF_cd, hF_su, _⟩ := (isAdaptedHermitianFrameOn_def x σ F U).mp hF
  obtain ⟨hU, hB_cd, hBG, _⟩ := (isSpinTransformationOn_def xTilde x B U).mp hspin
  have hxT := isOrientedConformalImmersionOn_of_spin hx hcd hxI hspin
  have hxT1 := ((isOrientedConformalImmersionOn_def _ _ _).mp hxT).1
  have hdet_cd := contDiffOn_det_re_spin hB_cd
  have hsqrt_cd : ContDiffOn ℝ 1 (fun z ↦ Real.sqrt (B z).det.re) U :=
    hdet_cd.sqrt fun z hz ↦ (det_isInSpinGroupG (hBG z hz)).2.1.ne'
  have hfinv_cd : ContDiffOn ℝ 1 (fun z ↦ ((Real.sqrt (B z).det.re : ℂ)⁻¹)) U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hsqrt_cd).inv fun z hz ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (det_isInSpinGroupG (hBG z hz)).2.1).ne'
  have hBF_cd : ContDiffOn ℝ 1 (fun z ↦ B z * F z) U := by
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
    have hBi : ∀ a b, ContDiffOn ℝ 1 (fun z ↦ B z a b) U := fun a b ↦
      contDiffOn_pi.mp (contDiffOn_pi.mp hB_cd a) b
    have hFi : ∀ a b, ContDiffOn ℝ 1 (fun z ↦ F z a b) U := fun a b ↦
      contDiffOn_pi.mp (contDiffOn_pi.mp hF_cd a) b
    exact (((hBi i 0).mul (hFi 0 j)).add ((hBi i 1).mul (hFi 1 j))).congr fun z _ ↦ by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hFT_cd : ContDiffOn ℝ 1 (spinAdaptedFrame B F) U := hfinv_cd.smul hBF_cd
  have hFT_su : ∀ z ∈ U, IsInSU101 (spinAdaptedFrame B F z) := fun z hz ↦ by
    obtain ⟨r, A, hr, hA, hB⟩ := hBG z hz
    obtain ⟨hA_det, hA_stab⟩ := (isInSU101_def A).mp hA
    have hdet_r : (B z).det.re = r ^ 2 := by
      have hB_det : (B z).det = (r : ℂ) ^ 2 := by
        rw [hB, Matrix.det_smul, Fintype.card_fin, hA_det, mul_one]
      rw [hB_det, show ((r : ℂ) ^ 2) = ((r ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    have hsqrt_r : Real.sqrt (B z).det.re = r := by rw [hdet_r, Real.sqrt_sq hr.le]
    have hAF : spinAdaptedFrame B F z = A * F z := by
      rw [spinAdaptedFrame_def, hsqrt_r, hB, Matrix.smul_mul, smul_smul, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
    rw [hAF]
    have hSUF := hF_su z hz
    obtain ⟨hF_det, hF_stab⟩ := (isInSU101_def (F z)).mp hSUF
    refine (isInSU101_def (A * F z)).mpr ⟨by rw [Matrix.det_mul, hA_det, hF_det, mul_one], ?_⟩
    rw [Matrix.conjTranspose_mul]
    calc A * F z * Matrix.of ![![1, 0], ![0, 0]] * ((F z)ᴴ * Aᴴ)
        = A * (F z * Matrix.of ![![1, 0], ![0, 0]] * (F z)ᴴ) * Aᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.of ![![1, 0], ![0, 0]] := by rw [hF_stab, hA_stab]
  refine (isAdaptedHermitianFrameOn_iff_XZ hxT1 hU hFT_cd hFT_su).mpr fun z hz ↦ ?_
  have hXz := (isSpinTransformationOn_iff_XZ hU hB_cd hBG
    (hcd.differentiableOn (by norm_num))
    (hx_cd.differentiableOn (by norm_num))).mp hspin z hz
  have hF_xz := (XZ_eq_of_isAdaptedHermitianFrameOn hx1 hF hz).1
  have hpos := (det_isInSpinGroupG (hBG z hz)).2.1
  have hexp : (Real.exp (σ z + Real.log (B z).det.re) : ℂ) =
      (Real.exp (σ z) : ℂ) * ((B z).det.re : ℂ) := by
    rw [Real.exp_add, Real.exp_log hpos, Complex.ofReal_mul]
  have hsq : ((Real.sqrt (B z).det.re : ℂ)⁻¹) * ((Real.sqrt (B z).det.re : ℂ)⁻¹) *
      ((B z).det.re : ℂ) = 1 := by
    have hsq_r : Real.sqrt (B z).det.re * Real.sqrt (B z).det.re = (B z).det.re :=
      Real.mul_self_sqrt hpos.le
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, hsq_r,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  have hstar_inv : star ((Real.sqrt (B z).det.re : ℂ)⁻¹) = (Real.sqrt (B z).det.re : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hXz, hF_xz, spinAdaptedFrame_def, hexp, Matrix.conjTranspose_smul, hstar_inv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]
  congr 1
  linear_combination (Real.exp (σ z) : ℂ) * hsq.symm

/-- **Necessity of the Dirac equation and transformation of `H` and `Q`**: if `x̃` is a spin
transformation of `x` via `B` on `U`, then `B` satisfies the Dirac-type equation with
`ρ = e^{-σ} Ω_{12}`, and `H̃ = (H + ρ) / det B`, `Q̃ = (det B / 2)(e^σ \bar{Λ_{12}} + 2 Q)`. -/
theorem spin_transformation_necessity_and_curvatures {xTilde x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ}
    {F B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hx : IsOrientedConformalImmersionOn x σ U)
    (hF : IsAdaptedHermitianFrameOn x σ F U)
    (hcd : ContDiffOn ℝ 2 xTilde U)
    (hxI : ∀ z ∈ U, xTilde z ∈ isotropicSpaceSubmodule)
    (hspin : IsSpinTransformationOn xTilde x B U) :
    let ρ : ℂ → ℝ := fun z ↦ Real.exp (-σ z) * (spinOmega F B z 0 1).re
    let σTilde : ℂ → ℝ := fun z ↦ σ z + Real.log (B z).det.re
    diracEquationOn x B ρ U ∧
      ∀ z ∈ U,
        SpinCompatCond F B z ∧
          spinOmega F B z 1 0 = 0 ∧ spinOmega F B z 1 1 = 0 ∧
          spinLambda F B z 0 0 = 0 ∧ spinLambda F B z 1 0 = 0 ∧
          spinOmega F B z 0 0 = star (spinLambda F B z 1 1) ∧
          meanCurv xTilde σTilde z = (meanCurv x σ z + ρ z) / (B z).det.re ∧
          hopfCoeff xTilde z = (2 : ℂ)⁻¹ * (B z).det *
            ((Real.exp (σ z) : ℂ) * star (spinLambda F B z 0 1) + 2 * hopfCoeff x z) := by
  intro ρ σTilde
  obtain ⟨hx1, _⟩ := (isOrientedConformalImmersionOn_def x σ U).mp hx
  obtain ⟨hU, hx_cd, hσ_cd, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx1
  obtain ⟨hF_open, hF_cd, hF_su, _⟩ := (isAdaptedHermitianFrameOn_def x σ F U).mp hF
  obtain ⟨_, hB_cd, hBG, _⟩ := (isSpinTransformationOn_def xTilde x B U).mp hspin
  have hxT := isOrientedConformalImmersionOn_of_spin hx hcd hxI hspin
  have hxT1 := ((isOrientedConformalImmersionOn_def _ _ _).mp hxT).1
  have hFT := isAdaptedHermitianFrameOn_spinAdaptedFrame hx hF hcd hxI hspin
  have hcomp_all : ∀ z ∈ U, SpinCompatCond F B z := fun z hz ↦ by
    have hHerm : (wDzBar (fun w ↦ B w * XZ x w * (B w)ᴴ) z).IsHermitian := by
      have hev : (fun w ↦ B w * XZ x w * (B w)ᴴ) =ᶠ[nhds z] XZ xTilde :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦
          ((isSpinTransformationOn_iff_XZ hU hB_cd hBG
            (hcd.differentiableOn (by norm_num))
            (hx_cd.differentiableOn (by norm_num))).mp hspin w hw).symm
      have hdzb : wDzBar (fun w ↦ B w * XZ x w * (B w)ᴴ) z = wDzBar (XZ xTilde) z := by
        rw [wDzBar_def, wDzBar_def]
        exact congrArg (fun φ : ℂ →L⋆[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦ φ 1)
          (Filter.EventuallyEq.conjWirtingerDeriv_eq hev)
      rw [hdzb, (gaussWeingarten_hermitian hxT1 hz).2.1, Matrix.IsHermitian,
        Matrix.conjTranspose_smul, isHermitian_matP.eq]
      congr 1
      have hexp : Complex.exp (2 * (σTilde z : ℂ)) = (Real.exp (2 * σTilde z) : ℂ) := by
        rw [show (2 * (σTilde z : ℂ)) = ((2 * σTilde z : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp]
      rw [hexp, Complex.star_def, map_mul, map_mul, map_inv₀, map_ofNat,
        Complex.conj_ofReal, Complex.conj_ofReal]
    exact (wDzBar_B_XZ_Bstar_hermitian_iff hx1 hF hB_cd hBG hz).mp hHerm
  have hentries : ∀ z ∈ U,
      (spinOmega F B z 0 1).im = 0 ∧ spinOmega F B z 1 0 = 0 ∧ spinOmega F B z 1 1 = 0 ∧
        spinLambda F B z 0 0 = 0 ∧ spinLambda F B z 1 0 = 0 := fun z hz ↦ by
    have hc := (spinCompatCond_iff_entries hU hB_cd hBG hz (hF_su z hz)).mp (hcomp_all z hz)
    have hOm10 := (spinOmega_and_spinLambda_coords hU hB_cd hBG hz (hF_su z hz)).1
    exact ⟨hc.1, hOm10, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have hdirac : diracEquationOn x B ρ U := fun z hz ↦ by
    obtain ⟨him, _, hOm11, hLa00, hLa10⟩ := hentries z hz
    refine (diracEquationAt_iff_matrix hx1 hF hz).mpr ?_
    have h01_eq : spinOmega F B z 0 1 = ((ρ z * Real.exp (σ z) : ℝ) : ℂ) := by
      have hexp : Real.exp (-σ z) * Real.exp (σ z) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hre : ((ρ z * Real.exp (σ z) : ℝ) : ℂ) = ((spinOmega F B z 0 1).re : ℂ) := by
        dsimp [ρ]; rw [mul_right_comm, hexp, one_mul]
      rw [hre]; apply Complex.ext <;> simp [him]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01_eq, hOm11, hLa00, hLa10]
  refine ⟨hdirac, fun z hz ↦ ?_⟩
  obtain ⟨him, hOm10, hOm11, hLa00, hLa10⟩ := hentries z hz
  have hSU := hF_su z hz
  have hG := hBG z hz
  have hFd : DifferentiableAt ℝ F z :=
    (hF_cd.differentiableOn one_ne_zero).differentiableAt (hF_open.mem_nhds hz)
  have hBd : DifferentiableAt ℝ B z :=
    (hB_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hσd : DifferentiableAt ℝ σ z :=
    (hσ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hpos := (det_isInSpinGroupG hG).2.1
  have hdet_cd := contDiffOn_det_re_spin hB_cd
  have hsqrt_cd : ContDiffOn ℝ 1 (fun w ↦ Real.sqrt (B w).det.re) U :=
    hdet_cd.sqrt fun w hw ↦ (det_isInSpinGroupG (hBG w hw)).2.1.ne'
  let f : ℂ → ℝ := fun w ↦ (Real.sqrt (B w).det.re)⁻¹
  have hf_cd : ContDiffOn ℝ 1 f U :=
    hsqrt_cd.inv fun w hw ↦ (Real.sqrt_pos.mpr (det_isInSpinGroupG (hBG w hw)).2.1).ne'
  have hfd : DifferentiableAt ℝ f z :=
    (hf_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hf_pos : 0 < f z := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hf_sq : ∀ w ∈ U, f w * f w = ((B w).det.re)⁻¹ := fun w hw ↦ by
    have hw_pos := (det_isInSpinGroupG (hBG w hw)).2.1
    rw [← mul_inv, Real.mul_self_sqrt hw_pos.le]
  have hf_dz : (f z : ℂ)⁻¹ * wDzR f z = (wDzR σ z - wDzR σTilde z) / 2 := by
    have hdet_d : DifferentiableAt ℝ (fun w ↦ (B w).det.re) z :=
      (hdet_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hlog_d : DifferentiableAt ℝ (fun w ↦ Real.log (B w).det.re) z := hdet_d.log hpos.ne'
    have hσT_eq : wDzR σTilde z = wDzR σ z + wDzR (fun w ↦ Real.log (B w).det.re) z := by
      have hf_add : (fun w ↦ (σTilde w : ℂ)) =
          (fun w ↦ (σ w : ℂ)) + (fun w ↦ (Real.log (B w).det.re : ℂ)) := by
        ext w; simp [σTilde]
      have hd1 : DifferentiableAt ℝ (fun w ↦ (σ w : ℂ)) z :=
        Complex.ofRealCLM.differentiableAt.comp z hσd
      have hd2 : DifferentiableAt ℝ (fun w ↦ (Real.log (B w).det.re : ℂ)) z :=
        Complex.ofRealCLM.differentiableAt.comp z hlog_d
      rw [wDzR_def, hf_add, wDz_add hd1 hd2, wDzR_def, wDzR_def]
    have hlog_f : (fun w ↦ Real.log (B w).det.re) =ᶠ[nhds z] (fun w ↦ -2 * Real.log (f w)) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ by
        have hw_pos := (det_isInSpinGroupG (hBG w hw)).2.1
        have hfw_pos : 0 < f w := inv_pos.mpr (Real.sqrt_pos.mpr hw_pos)
        have heq : (B w).det.re = (f w * f w)⁻¹ := by rw [hf_sq w hw, inv_inv]
        dsimp only
        rw [heq, Real.log_inv, Real.log_mul hfw_pos.ne' hfw_pos.ne']
        ring
    have hlog_dz : wDzR (fun w ↦ Real.log (B w).det.re) z = -2 * ((f z : ℂ)⁻¹ * wDzR f z) := by
      have hlgf : HasFDerivAt (fun w ↦ Real.log (f w)) ((f z)⁻¹ • fderiv ℝ f z) z :=
        hfd.hasFDerivAt.log hf_pos.ne'
      have hlgf_w : wDzR (fun w ↦ Real.log (f w)) z = (f z : ℂ)⁻¹ * wDzR f z := by
        rw [wDzR_apply _ (hfd.log hf_pos.ne'), wDzR_apply _ hfd, hlgf.fderiv]
        simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]; ring
      have hdz2 : wDz (fun w ↦ (-2 : ℂ) * (Real.log (f w) : ℂ)) z =
          (-2 : ℂ) * wDzR (fun w ↦ Real.log (f w)) z := by
        simpa [wDzR_def, smul_eq_mul] using
          wDz_const_smul (-2 : ℂ) (fun w ↦ (Real.log (f w) : ℂ))
            (Complex.ofRealCLM.differentiableAt.comp z (hfd.log hf_pos.ne'))
      have hev_C : (fun w ↦ (Real.log (B w).det.re : ℂ)) =ᶠ[nhds z]
          fun w ↦ (-2 : ℂ) * (Real.log (f w) : ℂ) := hlog_f.mono fun w hw ↦ by simp [hw]
      rw [wDzR_def, wDz_def, Filter.EventuallyEq.wirtingerDeriv_eq hev_C, ← wDz_def, hdz2, hlgf_w]
    rw [hσT_eq, hlog_dz]; ring
  have hf_dzb : (f z : ℂ)⁻¹ * wDzBarR f z = (wDzBarR σ z - wDzBarR σTilde z) / 2 := by
    have h1 := congrArg star hf_dz
    rw [star_mul, star_inv₀, star_div₀, star_sub, star_ofNat, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, ← wDzBarR_eq_star_wDzR, ← wDzBarR_eq_star_wDzR,
      ← wDzBarR_eq_star_wDzR, mul_comm] at h1
    exact h1
  have hFT_eq : spinAdaptedFrame B F = fun w ↦ (f w : ℂ) • (B w * F w) :=
    funext fun w ↦ by rw [spinAdaptedFrame_def, Complex.ofReal_inv]
  have hinv_eq : (spinAdaptedFrame B F z)⁻¹ = (f z : ℂ)⁻¹ • ((F z)⁻¹ * (B z)⁻¹) := by
    have hinv1 : ((f z : ℂ) • (B z * F z)) * ((f z : ℂ)⁻¹ • ((F z)⁻¹ * (B z)⁻¹)) = 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hf_pos.ne'), one_smul]
      calc B z * F z * ((F z)⁻¹ * (B z)⁻¹) = B z * (F z * (F z)⁻¹) * (B z)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [isInSU101_mul_inv_self hSU, Matrix.mul_one, isInSpinGroupG_mul_inv_self hG]
    rw [hFT_eq]
    dsimp only
    exact Matrix.inv_eq_right_inv hinv1
  have h_unit : (F z)⁻¹ * (B z)⁻¹ * (B z * F z) = 1 := by
    calc (F z)⁻¹ * (B z)⁻¹ * (B z * F z) = (F z)⁻¹ * ((B z)⁻¹ * B z) * F z := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [isInSpinGroupG_inv_mul_self hG, Matrix.mul_one, isInSU101_inv_mul_self hSU]
  have hBFd : DifferentiableAt ℝ (fun w ↦ B w * F w) z := differentiableAt_matrix_mul hBd hFd
  have hfdC : DifferentiableAt ℝ (fun w ↦ (f w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hfd
  have hFT_dz : (spinAdaptedFrame B F z)⁻¹ * wDz (spinAdaptedFrame B F) z =
      spinOmega F B z + (F z)⁻¹ * wDz F z + ((f z : ℂ)⁻¹ * wDzR f z) • 1 := by
    rw [hFT_eq, wDz_smul hfdC hBFd, ← hFT_eq, hinv_eq]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hf_pos.ne'), one_smul,
      (hatF_wirtinger hFd hBd hG).1, h_unit, ← wDzR_def]
    congr 1; congr 1; ring
  have hFT_dzb : (spinAdaptedFrame B F z)⁻¹ * wDzBar (spinAdaptedFrame B F) z =
      spinLambda F B z + (F z)⁻¹ * wDzBar F z + ((f z : ℂ)⁻¹ * wDzBarR f z) • 1 := by
    rw [hFT_eq, wDzBar_smul hfdC hBFd, ← hFT_eq, hinv_eq]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hf_pos.ne'), one_smul,
      (hatF_wirtinger hFd hBd hG).2, h_unit, ← wDzBarR_def]
    congr 1; congr 1; ring
  have hgw := frame_wirtinger_eq hx1 hF hz
  have hgwT := frame_wirtinger_eq hxT1 hFT hz
  rw [hf_dz, hgw.1] at hFT_dz
  rw [hf_dzb, hgw.2] at hFT_dzb
  have hcmp_z : Matrix.of ![![wDzR σTilde z / 2, (Real.exp (σTilde z) : ℂ) *
        (meanCurv xTilde σTilde z : ℂ)], ![0, -wDzR σTilde z / 2]] =
      spinOmega F B z + Matrix.of ![![wDzR σ z / 2, (Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ)],
        ![0, -wDzR σ z / 2]] + ((wDzR σ z - wDzR σTilde z) / 2) • 1 := by
    rw [← hgwT.1, hFT_dz]
  have hcmp_zb : Matrix.of ![![-wDzBarR σTilde z / 2, 2 * (Real.exp (-σTilde z) : ℂ) *
        star (hopfCoeff xTilde z)], ![0, wDzBarR σTilde z / 2]] =
      spinLambda F B z + Matrix.of ![![-wDzBarR σ z / 2, 2 * (Real.exp (-σ z) : ℂ) *
        star (hopfCoeff x z)], ![0, wDzBarR σ z / 2]] +
        ((wDzBarR σ z - wDzBarR σTilde z) / 2) • 1 := by
    rw [← hgwT.2, hFT_dzb]
  have h00_z := congrArg (· 0 0) hcmp_z
  have h11_zb := congrArg (· 1 1) hcmp_zb
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one] at h00_z h11_zb
  have hOm00 : spinOmega F B z 0 0 = wDzR σTilde z - wDzR σ z := by linear_combination -h00_z
  have hLa11 : spinLambda F B z 1 1 = wDzBarR σTilde z - wDzBarR σ z := by
    linear_combination -h11_zb
  have hOm00_eq : spinOmega F B z 0 0 = star (spinLambda F B z 1 1) := by
    rw [hOm00, hLa11, star_sub, ← wDzR_eq_star_wDzBarR, ← wDzR_eq_star_wDzBarR]
  have h01_z := congrArg (· 0 1) hcmp_z
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero,
    add_zero] at h01_z
  have hH_eq : meanCurv xTilde σTilde z = (meanCurv x σ z + ρ z) / (B z).det.re := by
    have hexp_T : (Real.exp (σTilde z) : ℂ) = (Real.exp (σ z) : ℂ) * ((B z).det.re : ℂ) := by
      dsimp [σTilde]; rw [Real.exp_add, Real.exp_log hpos, Complex.ofReal_mul]
    have hOm01_re : spinOmega F B z 0 1 = ((spinOmega F B z 0 1).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hexp_inv : (Real.exp (-σ z) : ℂ) * (Real.exp (σ z) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    have hρC : (ρ z : ℂ) = (Real.exp (-σ z) : ℂ) * spinOmega F B z 0 1 := by
      dsimp [ρ]; rw [Complex.ofReal_mul, ← hOm01_re]
    have hexp_ne : (Real.exp (σ z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hmulC : (Real.exp (σ z) : ℂ) * (((B z).det.re : ℂ) * (meanCurv xTilde σTilde z : ℂ)) =
        (Real.exp (σ z) : ℂ) * ((meanCurv x σ z : ℂ) + (ρ z : ℂ)) := by
      rw [hexp_T] at h01_z
      have hOm_eq : spinOmega F B z 0 1 = (Real.exp (σ z) : ℂ) * (ρ z : ℂ) := by
        rw [hρC, ← mul_assoc, mul_comm (Real.exp (σ z) : ℂ) (Real.exp (-σ z) : ℂ), hexp_inv,
          one_mul]
      rw [hOm_eq] at h01_z
      linear_combination h01_z
    have hmulR : (B z).det.re * meanCurv xTilde σTilde z = meanCurv x σ z + ρ z := by
      apply Complex.ofReal_injective
      push_cast
      exact mul_left_cancel₀ hexp_ne hmulC
    exact (eq_div_iff hpos.ne').mpr (by linarith)
  have h01_zb := congrArg (· 0 1) hcmp_zb
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero,
    add_zero] at h01_zb
  have hQ_eq : hopfCoeff xTilde z = (2 : ℂ)⁻¹ * (B z).det *
      ((Real.exp (σ z) : ℂ) * star (spinLambda F B z 0 1) + 2 * hopfCoeff x z) := by
    have hstar_eq := congrArg star h01_zb
    have hdet_re : (B z).det = ((B z).det.re : ℂ) := by
      apply Complex.ext <;> simp [(det_isInSpinGroupG hG).2.2.1]
    have hexp_T : (Real.exp (σTilde z) : ℂ) = (Real.exp (σ z) : ℂ) * ((B z).det.re : ℂ) := by
      dsimp [σTilde]; rw [Real.exp_add, Real.exp_log hpos, Complex.ofReal_mul]
    have hexp_inv_T : (Real.exp (-σTilde z) : ℂ) =
        ((Real.exp (σ z) : ℂ) * ((B z).det.re : ℂ))⁻¹ := by
      rw [Real.exp_neg, Complex.ofReal_inv, hexp_T]
    have hexp_m : (Real.exp (-σ z) : ℂ) = (Real.exp (σ z) : ℂ)⁻¹ := by
      rw [Real.exp_neg, Complex.ofReal_inv]
    have hstar_r : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hexp_m] at hstar_eq
    simp only [star_add, star_mul, star_star, star_ofNat, star_inv₀, hexp_inv_T,
      hstar_r] at hstar_eq
    have hdet_ne : ((B z).det.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hexp_ne : (Real.exp (σ z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    rw [hdet_re]
    field_simp [hdet_ne, hexp_ne] at hstar_eq ⊢
    linear_combination hstar_eq
  exact ⟨hcomp_all z hz, hOm10, hOm11, hLa00, hLa10, hOm00_eq, hH_eq, hQ_eq⟩

end CurvatureTransformation

/-! ### 4. Local Existence of Spin Transformations from the Dirac Equation (`thm:Dirac`) -/

section LocalExistence

private lemma planar_potential_contDiffOn_two {P Q f : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hpot : HasPlanarPotentialOn P Q f U) :
    ContDiffOn ℝ 2 f U := by
  have hf_diff : DifferentiableOn ℝ f U := fun z hz ↦
    ((hasPlanarPotentialOn_iff_fderiv_apply.mp hpot) z hz).1.differentiableWithinAt
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_apply hU.uniqueDiffOn]
  refine ⟨hf_diff, fun h1 ↦ by simp at h1, fun v ↦ ?_⟩
  have heq : ∀ z ∈ U, fderivWithin ℝ f U z v = v.re * P z + v.im * Q z := fun z hz ↦ by
    obtain ⟨_, h1, hI⟩ := hasPlanarPotentialOn_iff_fderiv_apply.mp hpot z hz
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs =>
      rw [fderivWithin_of_isOpen hU hz, hv, map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, h1, hI]
  exact (((contDiffOn_const (c := v.re)).mul hP).add
    ((contDiffOn_const (c := v.im)).mul hQ)).congr heq

private lemma contDiffOn_toHermC_symm_apply {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hM : ContDiffOn ℝ 1 M U) (i : Fin 4) :
    ContDiffOn ℝ 1 (fun w ↦ toHermC.symm (M w) i) U := by
  have hE : ∀ a b : Fin 2, ContDiffOn ℝ 1 (fun w ↦ M w a b) U := fun a b ↦
    contDiffOn_pi.mp (contDiffOn_pi.mp hM a) b
  have hfun : (fun w ↦ toHermC.symm (M w) i) =
      match i with
      | 0 => fun w ↦ (M w 0 0 + M w 1 1) / 2
      | 1 => fun w ↦ (M w 0 1 + M w 1 0) / 2
      | 2 => fun w ↦ -(I * (M w 0 1 - M w 1 0)) / 2
      | 3 => fun w ↦ (M w 0 0 - M w 1 1) / 2 := by
    ext w
    fin_cases i <;> simp [toHermC_symm_def]
  rw [hfun]
  fin_cases i
  · exact ((hE 0 0).add (hE 1 1)).div_const 2
  · exact ((hE 0 1).add (hE 1 0)).div_const 2
  · exact ((contDiffOn_const.mul ((hE 0 1).sub (hE 1 0))).neg).div_const 2
  · exact ((hE 0 0).sub (hE 1 1)).div_const 2

private lemma wDzBar_toHermC {W : ℂ → Fin 4 → ℂ} {z : ℂ} (hWd : DifferentiableAt ℝ W z) :
    wDzBar (fun w ↦ toHermC (W w)) z = toHermC (wDzBar W z) := by
  have hWk : ∀ i : Fin 4, DifferentiableAt ℝ (fun w ↦ W w i) z := differentiableAt_pi.mp hWd
  have hsub_bar : ∀ {f g : ℂ → ℂ}, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      wDzBar (fun w ↦ f w - g w) z = wDzBar f z - wDzBar g z := fun {f g} hf hg ↦ by
    have h_eq : (fun w ↦ f w - g w) = f + (-g) := rfl
    rw [h_eq, wDzBar_add hf hg.neg, show wDzBar (-g) z = wDzBar (fun w ↦ -g w) z from rfl,
      wDzBar_neg, sub_eq_add_neg]
  have h00 : (fun w ↦ toHermC (W w) 0 0) = (fun w ↦ W w 0) + (fun w ↦ W w 3) := by
    ext w; exact toHermC_apply_zero_zero (W w)
  have h01 : (fun w ↦ toHermC (W w) 0 1) = (fun w ↦ W w 1) + I • (fun w ↦ W w 2) := by
    ext w; exact toHermC_apply_zero_one (W w)
  have h10 : (fun w ↦ toHermC (W w) 1 0) = fun w ↦ W w 1 - (I • fun q ↦ W q 2) w := by
    ext w; exact toHermC_apply_one_zero (W w)
  have h11 : (fun w ↦ toHermC (W w) 1 1) = fun w ↦ W w 0 - W w 3 := by
    ext w; exact toHermC_apply_one_one (W w)
  have hT : DifferentiableAt ℝ (fun w ↦ toHermC (W w)) z := by
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [h00]; exact (hWk 0).add (hWk 3)
    · rw [h01]; exact (hWk 1).add ((hWk 2).const_smul I)
    · rw [h10]; exact (hWk 1).sub ((hWk 2).const_smul I)
    · rw [h11]; exact (hWk 0).sub (hWk 3)
  ext i j
  rw [wDzBar_matrix_apply _ hT i j]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [h00, wDzBar_add (hWk 0) (hWk 3), toHermC_apply_zero_zero,
      wDzBar_pi_apply W hWd 0, wDzBar_pi_apply W hWd 3]
  · rw [h01, wDzBar_add (hWk 1) ((hWk 2).const_smul I),
      show (I • fun w ↦ W w 2) = fun w ↦ I • W w 2 from rfl,
      wDzBar_const_smul I (fun w ↦ W w 2) z, toHermC_apply_zero_one,
      wDzBar_pi_apply W hWd 1, wDzBar_pi_apply W hWd 2, smul_eq_mul]
  · rw [h10, hsub_bar (hWk 1) ((hWk 2).const_smul I),
      show (I • fun w ↦ W w 2) = fun w ↦ I • W w 2 from rfl,
      wDzBar_const_smul I (fun w ↦ W w 2) z, toHermC_apply_one_zero,
      wDzBar_pi_apply W hWd 1, wDzBar_pi_apply W hWd 2, smul_eq_mul]
  · rw [h11, hsub_bar (hWk 0) (hWk 3), toHermC_apply_one_one,
      wDzBar_pi_apply W hWd 0, wDzBar_pi_apply W hWd 3]

private lemma isClosedOneFormOn_of_wDzBar_hermitian {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hM_cd : ContDiffOn ℝ 1 M U)
    (hM_herm : ∀ z ∈ U, (wDzBar M z).IsHermitian) :
    ∀ i : Fin 4,
      let W : ℂ → Fin 4 → ℂ := fun w ↦ toHermC.symm (M w)
      IsClosedOneFormOn (fun w ↦ 2 * (W w i).re) (fun w ↦ -2 * (W w i).im) U := by
  intro i W
  let P : ℂ → ℝ := fun w ↦ 2 * (W w i).re
  let Q : ℂ → ℝ := fun w ↦ -2 * (W w i).im
  have hW_cd : ContDiffOn ℝ 1 W U :=
    contDiffOn_pi.mpr (contDiffOn_toHermC_symm_apply hM_cd)
  have hWi_cd : ContDiffOn ℝ 1 (fun w ↦ W w i) U := contDiffOn_pi.mp hW_cd i
  have hP_cd : ContDiffOn ℝ 1 P U :=
    contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn hWi_cd)
  have hQ_cd : ContDiffOn ℝ 1 Q U :=
    contDiffOn_const.mul (Complex.imCLM.contDiff.comp_contDiffOn hWi_cd)
  rw [isClosedOneFormOn_iff]
  refine ⟨fun z hz ↦
    ⟨(hP_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz),
     (hQ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)⟩,
    fun z hz ↦ ?_⟩
  have hWd : DifferentiableAt ℝ W z :=
    (hW_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hW_herm : (toHermC (wDzBar W z)).IsHermitian := by
    have hMw : M = fun w ↦ toHermC (W w) := funext fun w ↦ (toHermC.apply_symm_apply (M w)).symm
    rw [← wDzBar_toHermC hWd, ← hMw]
    exact hM_herm z hz
  have hW_im0 : (wDzBar (fun w ↦ W w i) z).im = 0 := by
    have hct := congrArg (fun X ↦ toHermC.symm X i) hW_herm.eq
    rw [toHermC_conjTranspose, toHermC.symm_apply_apply, toHermC.symm_apply_apply] at hct
    have him := congrArg Complex.im hct
    rw [Complex.star_def, Complex.conj_im, wDzBar_pi_apply W hWd i] at him
    linarith
  have hP_d : DifferentiableAt ℝ P z :=
    (hP_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hQ_d : DifferentiableAt ℝ Q z :=
    (hQ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hW_split : ∀ w, W w i = ((2⁻¹ * P w : ℝ) : ℂ) - I * ((2⁻¹ * Q w : ℝ) : ℂ) := fun w ↦ by
    apply Complex.ext <;> simp [P, Q]
  have hWf : fderiv ℝ (fun w ↦ W w i) z =
      (Complex.ofRealCLM.comp ((2⁻¹ : ℝ) • fderiv ℝ P z)) -
        ((I • Complex.ofRealCLM).comp ((2⁻¹ : ℝ) • fderiv ℝ Q z)) := by
    have hP1 := Complex.ofRealCLM.hasFDerivAt.comp z (hP_d.hasFDerivAt.const_mul (2⁻¹ : ℝ))
    have hQ1 :=
      (I • Complex.ofRealCLM).hasFDerivAt.comp z (hQ_d.hasFDerivAt.const_mul (2⁻¹ : ℝ))
    exact ((hP1.sub hQ1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hW_split)).fderiv
  have hf1 : fderiv ℝ (fun w ↦ W w i) z 1 =
      ((2⁻¹ * fderiv ℝ P z 1 : ℝ) : ℂ) - I * ((2⁻¹ * fderiv ℝ Q z 1 : ℝ) : ℂ) := by
    rw [hWf]; simp [Complex.ofRealCLM_apply]; ring
  have hfI : fderiv ℝ (fun w ↦ W w i) z Complex.I =
      ((2⁻¹ * fderiv ℝ P z Complex.I : ℝ) : ℂ) - I * ((2⁻¹ * fderiv ℝ Q z Complex.I : ℝ) : ℂ) := by
    rw [hWf]; simp [Complex.ofRealCLM_apply]; ring
  rw [wDzBar_apply, hf1, hfI] at hW_im0
  simp only [smul_eq_mul, add_im, mul_im, sub_im, sub_re, mul_re, I_re, I_im, ofReal_re,
    ofReal_im, zero_mul, sub_zero, one_mul, mul_zero, inv_im, re_ofNat, im_ofNat,
    inv_re] at hW_im0
  norm_num [Complex.normSq_ofNat] at hW_im0
  rw [curl_eq_deriv_slices hP_d hQ_d]
  have hQd_re : deriv (fun x_1 : ℝ ↦ Q ⟨x_1, z.im⟩) z.re = fderiv ℝ Q z 1 := by
    have hc_eq : (fun t : ℝ ↦ (⟨t, z.im⟩ : ℂ)) = fun t : ℝ ↦ (t : ℂ) + I * (z.im : ℂ) := by
      ext t; apply Complex.ext <;> simp
    have hc : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + I * (z.im : ℂ)) (1 : ℂ) z.re := by
      simpa using (hasDerivAt_id z.re).ofReal_comp.add_const (I * (z.im : ℂ))
    rw [← hc_eq] at hc
    exact (hQ_d.hasFDerivAt.comp_hasDerivAt z.re hc).deriv
  have hPd_im : deriv (fun y : ℝ ↦ P ⟨z.re, y⟩) z.im = fderiv ℝ P z Complex.I := by
    have hc_eq : (fun t : ℝ ↦ (⟨z.re, t⟩ : ℂ)) = fun t : ℝ ↦ (z.re : ℂ) + (t : ℂ) * I := by
      ext t; apply Complex.ext <;> simp
    have hc : HasDerivAt (fun t : ℝ ↦ (z.re : ℂ) + (t : ℂ) * I) Complex.I z.im := by
      simpa using ((hasDerivAt_id z.im).ofReal_comp.mul_const I).const_add (z.re : ℂ)
    rw [← hc_eq] at hc
    exact (hP_d.hasFDerivAt.comp_hasDerivAt z.im hc).deriv
  rw [hQd_re, hPd_im]
  linarith

/-- **Sufficiency of the Dirac-type equation**: on any star-convex open
subset `U ⊆ ℂ`, a `C^1` solution `B : U → G` of `B⁻¹ dB ∧ dX = -ρ dX ∧ P̃ dX` integrates locally
to a `C^2` spin transformation `x̃ : U → I³` with transformed mean curvature `(H + ρ) / det B`. -/
theorem exists_spinTransformation_of_diracEquation {x : ℂ → Fin 4 → ℝ} {σ ρ : ℂ → ℝ}
    {B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hx : IsOrientedConformalImmersionOn x σ U) (hs : StarConvex ℝ z₀ U)
    (hB_cd : ContDiffOn ℝ 1 B U) (hBG : ∀ z ∈ U, IsInSpinGroupG (B z))
    (hdirac : diracEquationOn x B ρ U) :
    ∃ xTilde : ℂ → Fin 4 → ℝ,
      IsOrientedConformalImmersionOn xTilde (fun z ↦ σ z + Real.log (B z).det.re) U ∧
        IsSpinTransformationOn xTilde x B U ∧
        ∀ z ∈ U,
          meanCurv xTilde (fun w ↦ σ w + Real.log (B w).det.re) z =
            (meanCurv x σ z + ρ z) / (B z).det.re := by
  obtain ⟨hx1, _⟩ := (isOrientedConformalImmersionOn_def x σ U).mp hx
  obtain ⟨hU, hx_cd, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx1
  obtain ⟨F, hF⟩ := exists_adaptedHermitianFrameOn_of_starConvex hx hs
  let M : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ B w * XZ x w * (B w)ᴴ
  let W : ℂ → Fin 4 → ℂ := fun w ↦ toHermC.symm (M w)
  let P : Fin 4 → ℂ → ℝ := fun i w ↦ 2 * (W w i).re
  let Q : Fin 4 → ℂ → ℝ := fun i w ↦ -2 * (W w i).im
  have hM_cd : ContDiffOn ℝ 1 M U := by
    have hXz_cd : ContDiffOn ℝ 1 (XZ x) U := contDiffOn_XZ hU hx_cd (by norm_num)
    have hBi : ∀ a b, ContDiffOn ℝ 1 (fun w ↦ B w a b) U := fun a b ↦
      contDiffOn_pi.mp (contDiffOn_pi.mp hB_cd a) b
    have hXi : ∀ a b, ContDiffOn ℝ 1 (fun w ↦ XZ x w a b) U := fun a b ↦
      contDiffOn_pi.mp (contDiffOn_pi.mp hXz_cd a) b
    have hBci : ∀ a b, ContDiffOn ℝ 1 (fun w ↦ (B w)ᴴ a b) U := fun a b ↦
      Complex.conjCLE.contDiff.comp_contDiffOn (hBi b a)
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
    have hBX : ∀ a b, ContDiffOn ℝ 1 (fun w ↦ (B w * XZ x w) a b) U := fun a b ↦
      (((hBi a 0).mul (hXi 0 b)).add ((hBi a 1).mul (hXi 1 b))).congr fun w _ ↦ by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact (((hBX i 0).mul (hBci 0 j)).add ((hBX i 1).mul (hBci 1 j))).congr fun w _ ↦ by
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have hW_cd : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun w ↦ W w i) U :=
    contDiffOn_toHermC_symm_apply hM_cd
  have hP_cd : ∀ i : Fin 4, ContDiffOn ℝ 1 (P i) U := fun i ↦
    contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn (hW_cd i))
  have hQ_cd : ∀ i : Fin 4, ContDiffOn ℝ 1 (Q i) U := fun i ↦
    contDiffOn_const.mul (Complex.imCLM.contDiff.comp_contDiffOn (hW_cd i))
  have hM_herm : ∀ z ∈ U, (wDzBar M z).IsHermitian := fun z hz ↦ by
    rw [wDzBar_B_XZ_Bstar_hermitian_iff hx1 hF hB_cd hBG hz]
    have hmat := (diracEquationAt_iff_matrix hx1 hF hz).mp (hdirac z hz)
    have h01 := congrArg (· 0 1) hmat
    have h00 := congrArg (· 0 0) hmat
    have h10 := congrArg (· 1 0) hmat
    have h11 := congrArg (· 1 1) hmat
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_eq_zero] at h00 h01 h10 h11
    exact ⟨by rw [h00, Complex.ofReal_im], by simp [h11], by simp [h01, h10]⟩
  have hclosed : ∀ i : Fin 4, IsClosedOneFormOn (P i) (Q i) U :=
    isClosedOneFormOn_of_wDzBar_hermitian hU hM_cd hM_herm
  have hpot : ∀ i : Fin 4,
      HasPlanarPotentialOn (P i) (Q i) (planarPoincarePotential z₀ (P i) (Q i)) U :=
    fun i ↦ PaperLib.StarConvex.hasPlanarPotentialOn_planarPoincarePotential
      hs hU (hP_cd i) (hQ_cd i) (hclosed i)
  let xTilde : ℂ → Fin 4 → ℝ := fun z i ↦ planarPoincarePotential z₀ (P i) (Q i) z
  have hxT_cd : ContDiffOn ℝ 2 xTilde U :=
    contDiffOn_pi.mpr fun i ↦ planar_potential_contDiffOn_two hU (hP_cd i) (hQ_cd i) (hpot i)
  have hM11_0 : ∀ w ∈ U, M w 1 1 = 0 := fun w hw ↦ by
    have hB10 := ((isInSpinGroupG_iff_coords (B w)).mp (hBG w hw)).1
    have hX10 : XZ x w 1 0 = 0 := by rw [(XZ_eq_matrix_of_isOrientedConformal hx hw).1]; rfl
    have hX11 : XZ x w 1 1 = 0 := by rw [(XZ_eq_matrix_of_isOrientedConformal hx hw).1]; rfl
    dsimp [M]
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, hB10, hX10, hX11]
    simp
  have hW03 : ∀ w ∈ U, W w 0 = W w 3 := fun w hw ↦ by
    dsimp [W]
    rw [toHermC_symm_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val]
    rw [hM11_0 w hw, add_zero, sub_zero]
  have hxT_I : ∀ z ∈ U, xTilde z ∈ isotropicSpaceSubmodule := fun z hz ↦ by
    rw [mem_isotropicSpaceSubmodule_iff_coord]
    dsimp [xTilde]
    apply planarPoincarePotential_congr
    · intro w hw; simp [P, hW03 w (hs.segment_subset hz hw)]
    · intro w hw; simp [Q, hW03 w (hs.segment_subset hz hw)]
  have hspin : IsSpinTransformationOn xTilde x B U := by
    refine (isSpinTransformationOn_iff_XZ hU hB_cd hBG
      (hxT_cd.differentiableOn (by norm_num))
      (hx_cd.differentiableOn (by norm_num))).mpr fun z hz ↦ ?_
    have hxd : DifferentiableAt ℝ xTilde z :=
      (hxT_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hXZ_eq : xZ xTilde z = W z := by
      ext i
      obtain ⟨_, h1_i, hI_i⟩ := hasPlanarPotentialOn_iff_fderiv_apply.mp (hpot i) z hz
      rw [xZ_apply xTilde hxd i, ← fderiv_pi_apply xTilde hxd 1 i,
        ← fderiv_pi_apply xTilde hxd Complex.I i, h1_i, hI_i]
      apply Complex.ext <;> simp [P, Q]
    rw [XZ_def, hXZ_eq]
    exact toHermC.apply_symm_apply (M z)
  have hnorm_res := spin_transformation_necessity_and_curvatures hx hF hxT_cd hxT_I hspin
  refine ⟨xTilde, isOrientedConformalImmersionOn_of_spin hx hxT_cd hxT_I hspin,
    hspin, fun z hz ↦ ?_⟩
  have hH := (hnorm_res.2 z hz).2.2.2.2.2.2.1
  have hρ_eq : Real.exp (-σ z) * (spinOmega F B z 0 1).re = ρ z := by
    have hmat := (diracEquationAt_iff_matrix hx1 hF hz).mp (hdirac z hz)
    have h00 := congrArg (· 0 0) hmat
    simp only [Matrix.of_apply, Matrix.cons_val_zero] at h00
    have h00_re := congrArg Complex.re h00
    rw [Complex.ofReal_re] at h00_re
    rw [h00_re, mul_comm (Real.exp (-σ z)), mul_assoc, mul_comm (Real.exp (σ z)),
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  dsimp only at hH
  rwa [hρ_eq] at hH

end LocalExistence

end

end Papers.arxiv_2303_13677
