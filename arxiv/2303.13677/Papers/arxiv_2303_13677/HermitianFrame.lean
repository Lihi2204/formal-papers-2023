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
public import Papers.arxiv_2303_13677.HermitianModel
public import Papers.arxiv_2303_13677.IsotropicLaguerre
public import Papers.arxiv_2303_13677.StructureEquations
public import Papers.arxiv_2303_13677.SurfaceTheory
public import Papers.arxiv_2303_13677.WirtingerCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Contour.Primitive

/-!
# Adapted Hermitian Frames and Frame Equations in `Herm(2)`

This module formalizes the Hermitian matrix frame theory of Section 3.1 of
`spinorI3.tex` (`arXiv:2303.13677`):

- `XZ`, `XZBar`: complexified tangent vectors `X_z`, `X_{z̄}` in `M_2(ℂ)`.
- `IsInSU101`, `IsAdaptedHermitianFrameOn`: `SU(1, 0, 1)` frames `F` satisfying
  `X_u = e^σ F E₁ F^*`, `X_v = e^σ F E₂ F^*`.
- `gaussWeingarten_hermitian`: Gauss–Weingarten equations in `Herm(2)`.
- `gaussWeingarten_hermitian_frame`: frame-derivative expansions of `X_{zz}`,
  `X_{z z̄}`, and `G_z` in terms of `F⁻¹ F_z` and `F⁻¹ F_{z̄}`.
- `frame_wirtinger_eq`: explicit matrices `F⁻¹ F_z` and `F⁻¹ F_{z̄}`.
- `exists_adaptedHermitianFrameOn_of_starConvex`: local existence of adapted `SU(1, 0, 1)`
  frames on star-convex open sets.
-/

namespace Papers.arxiv_2303_13677

public section

open Complex Matrix PseudoEuclidean TauCeti
open scoped Matrix.Norms.Elementwise

/-! ### 1. Matrix Wirtinger Helpers and `SU(1, 0, 1)` Matrix Algebra -/

section MatrixHelpers

lemma wDz_matrix_apply (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {z : ℂ} (hA : DifferentiableAt ℝ A z)
    (i j : Fin 2) :
    wDz A z i j = wDz (fun w ↦ A w i j) z := by
  have hi : DifferentiableAt ℝ (fun w ↦ A w i) z := differentiableAt_pi.mp hA i
  have hfd : ∀ v : ℂ, fderiv ℝ (fun w ↦ A w i j) z v = fderiv ℝ A z v i j := fun v ↦ by
    rw [(hasFDerivAt_pi'.mp hi.hasFDerivAt j).fderiv]
    change fderiv ℝ (fun w ↦ A w i) z v j = _
    rw [(hasFDerivAt_pi'.mp hA.hasFDerivAt i).fderiv]; rfl
  rw [wDz_apply, wDz_apply, hfd 1, hfd Complex.I]; rfl

lemma wDzBar_matrix_apply (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {z : ℂ}
    (hA : DifferentiableAt ℝ A z) (i j : Fin 2) :
    wDzBar A z i j = wDzBar (fun w ↦ A w i j) z := by
  have hi : DifferentiableAt ℝ (fun w ↦ A w i) z := differentiableAt_pi.mp hA i
  have hfd : ∀ v : ℂ, fderiv ℝ (fun w ↦ A w i j) z v = fderiv ℝ A z v i j := fun v ↦ by
    rw [(hasFDerivAt_pi'.mp hi.hasFDerivAt j).fderiv]
    change fderiv ℝ (fun w ↦ A w i) z v j = _
    rw [(hasFDerivAt_pi'.mp hA.hasFDerivAt i).fderiv]; rfl
  rw [wDzBar_apply, wDzBar_apply, hfd 1, hfd Complex.I]; rfl

lemma differentiableAt_matrix_iff (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    DifferentiableAt ℝ A z ↔ ∀ i j : Fin 2, DifferentiableAt ℝ (fun w ↦ A w i j) z := by
  refine ⟨fun h i j ↦ differentiableAt_pi.mp (differentiableAt_pi.mp h i) j, fun h ↦ ?_⟩
  exact differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ h i j

lemma differentiableAt_matrix_conjTranspose (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {z : ℂ}
    (hA : DifferentiableAt ℝ A z) : DifferentiableAt ℝ (fun w ↦ (A w)ᴴ) z := by
  rw [differentiableAt_matrix_iff] at hA ⊢
  intro i j
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp z (hA j i)

lemma differentiableAt_matrix_mul {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) :
    DifferentiableAt ℝ (fun w ↦ A w * B w) z := by
  rw [differentiableAt_matrix_iff] at hA hB ⊢
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

lemma wDz_matrix_conjTranspose (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {z : ℂ}
    (hA : DifferentiableAt ℝ A z) :
    wDz (fun w ↦ (A w)ᴴ) z = (wDzBar A z)ᴴ := by
  have hAc := differentiableAt_matrix_conjTranspose A hA
  ext i j
  rw [wDz_matrix_apply _ hAc i j, Matrix.conjTranspose_apply, wDzBar_matrix_apply A hA j i]
  exact wDz_star (fun w ↦ A w j i) ((differentiableAt_matrix_iff A z).mp hA j i)

lemma wDzBar_matrix_conjTranspose (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {z : ℂ}
    (hA : DifferentiableAt ℝ A z) :
    wDzBar (fun w ↦ (A w)ᴴ) z = (wDz A z)ᴴ := by
  have hAc := differentiableAt_matrix_conjTranspose A hA
  ext i j
  rw [wDzBar_matrix_apply _ hAc i j, Matrix.conjTranspose_apply, wDz_matrix_apply A hA j i]
  exact wDzBar_star (fun w ↦ A w j i) ((differentiableAt_matrix_iff A z).mp hA j i)

lemma wDz_matrix_mul {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) :
    wDz (fun w ↦ A w * B w) z = wDz A z * B z + A z * wDz B z := by
  have hAB := differentiableAt_matrix_mul hA hB
  have hA' := (differentiableAt_matrix_iff A z).mp hA
  have hB' := (differentiableAt_matrix_iff B z).mp hB
  ext i j
  rw [wDz_matrix_apply _ hAB i j, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hfn : (fun w ↦ (A w * B w) i j) =
      (fun w ↦ A w i 0 * B w 0 j) + (fun w ↦ A w i 1 * B w 1 j) := by
    ext w; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hadd : wDz ((fun w ↦ A w i 0 * B w 0 j) + (fun w ↦ A w i 1 * B w 1 j)) z =
      wDz (fun w ↦ A w i 0 * B w 0 j) z + wDz (fun w ↦ A w i 1 * B w 1 j) z :=
    wDz_add ((hA' i 0).mul (hB' 0 j)) ((hA' i 1).mul (hB' 1 j))
  have hm0 : wDz (fun w ↦ A w i 0 * B w 0 j) z =
      A z i 0 * wDz (fun w ↦ B w 0 j) z + wDz (fun w ↦ A w i 0) z * B z 0 j :=
    wDz_mul (hA' i 0) (hB' 0 j)
  have hm1 : wDz (fun w ↦ A w i 1 * B w 1 j) z =
      A z i 1 * wDz (fun w ↦ B w 1 j) z + wDz (fun w ↦ A w i 1) z * B z 1 j :=
    wDz_mul (hA' i 1) (hB' 1 j)
  rw [hfn, hadd, hm0, hm1, wDz_matrix_apply A hA i 0, wDz_matrix_apply A hA i 1,
    wDz_matrix_apply B hB 0 j, wDz_matrix_apply B hB 1 j]
  ring

lemma wDzBar_matrix_mul {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) :
    wDzBar (fun w ↦ A w * B w) z = wDzBar A z * B z + A z * wDzBar B z := by
  have hAB := differentiableAt_matrix_mul hA hB
  have hA' := (differentiableAt_matrix_iff A z).mp hA
  have hB' := (differentiableAt_matrix_iff B z).mp hB
  ext i j
  rw [wDzBar_matrix_apply _ hAB i j, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hfn : (fun w ↦ (A w * B w) i j) =
      (fun w ↦ A w i 0 * B w 0 j) + (fun w ↦ A w i 1 * B w 1 j) := by
    ext w; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hadd : wDzBar ((fun w ↦ A w i 0 * B w 0 j) + (fun w ↦ A w i 1 * B w 1 j)) z =
      wDzBar (fun w ↦ A w i 0 * B w 0 j) z + wDzBar (fun w ↦ A w i 1 * B w 1 j) z :=
    wDzBar_add ((hA' i 0).mul (hB' 0 j)) ((hA' i 1).mul (hB' 1 j))
  have hm0 : wDzBar (fun w ↦ A w i 0 * B w 0 j) z =
      A z i 0 * wDzBar (fun w ↦ B w 0 j) z + wDzBar (fun w ↦ A w i 0) z * B z 0 j :=
    wDzBar_mul (hA' i 0) (hB' 0 j)
  have hm1 : wDzBar (fun w ↦ A w i 1 * B w 1 j) z =
      A z i 1 * wDzBar (fun w ↦ B w 1 j) z + wDzBar (fun w ↦ A w i 1) z * B z 1 j :=
    wDzBar_mul (hA' i 1) (hB' 1 j)
  rw [hfn, hadd, hm0, hm1, wDzBar_matrix_apply A hA i 0, wDzBar_matrix_apply A hA i 1,
    wDzBar_matrix_apply B hB 0 j, wDzBar_matrix_apply B hB 1 j]
  ring

/-- Membership predicate in `SU(1, 0, 1)` for raw `2 × 2` complex matrices. -/
def IsInSU101 (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  A.det = 1 ∧ A * Matrix.of ![![1, 0], ![0, 0]] * Aᴴ = Matrix.of ![![1, 0], ![0, 0]]

lemma isInSU101_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    IsInSU101 A ↔
      A.det = 1 ∧ A * Matrix.of ![![1, 0], ![0, 0]] * Aᴴ = Matrix.of ![![1, 0], ![0, 0]] := by
  rfl

theorem isInSU101_iff_mem_SU101 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    IsInSU101 A ↔ ∃ h : A.det = 1, (⟨A, h⟩ : SpecialLinearGroup (Fin 2) ℂ) ∈ SU101 := by
  constructor
  · rintro ⟨hdet, hstab⟩
    exact ⟨hdet, mem_SU101_def.mpr hstab⟩
  · rintro ⟨hdet, hmem⟩
    exact ⟨hdet, mem_SU101_def.mp hmem⟩

theorem isInSU101_iff_coords (A : Matrix (Fin 2) (Fin 2) ℂ) :
    IsInSU101 A ↔ A 1 0 = 0 ∧ A 1 1 = star (A 0 0) ∧ A 0 0 * star (A 0 0) = 1 := by
  constructor
  · intro hA
    obtain ⟨hdet, hmem⟩ := (isInSU101_iff_mem_SU101 A).mp hA
    obtain ⟨θ, α, β, hmat⟩ := mem_SU101_iff.mp hmem
    have hstar : star (Complex.exp (I * (θ : ℂ))) = Complex.exp (-I * (θ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul]
    rw [show A = (⟨A, hdet⟩ : SpecialLinearGroup (Fin 2) ℂ).1 from rfl, hmat]
    refine ⟨rfl, ?_, ?_⟩
    · simp [hstar]
    · simp [hstar, ← Complex.exp_add]
  · rintro ⟨h10, h11, h00⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_fin_two, h10, h11, mul_zero, sub_zero, h00]
    · ext i j
      fin_cases i <;> fin_cases j
      · have h00' : A 0 0 * (starRingEnd ℂ) (A 0 0) = 1 := by rwa [← Complex.star_def]
        simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using h00'
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h10]

lemma isInSU101_inv_mul_self {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsInSU101 A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (by rw [hA.1]; exact isUnit_one)

lemma isInSU101_mul_inv_self {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsInSU101 A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (by rw [hA.1]; exact isUnit_one)

lemma isInSU101_conjTranspose_inv_mul {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsInSU101 A) :
    (Aᴴ)⁻¹ * Aᴴ = 1 :=
  Matrix.nonsing_inv_mul Aᴴ (by rw [Matrix.det_conjTranspose, hA.1, star_one]; exact isUnit_one)

lemma isInSU101_conjTranspose_mul_inv {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsInSU101 A) :
    Aᴴ * (Aᴴ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv Aᴴ (by rw [Matrix.det_conjTranspose, hA.1, star_one]; exact isUnit_one)

theorem isInSU101_conj_matP {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsInSU101 A) :
    A * matP * Aᴴ = matP := by
  have hP : matP = (2 : ℂ) • Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matP_apply]
  rw [hP, Matrix.mul_smul, Matrix.smul_mul, hA.2]

theorem isInSU101_conjTranspose_matPTilde {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsInSU101 A) :
    Aᴴ * matPTilde * A = matPTilde := by
  obtain ⟨hdet, hmem⟩ := (isInSU101_iff_mem_SU101 A).mp hA
  have hconj := conjTranspose_mul_e22_mul_of_mem_SU101 hmem
  have hP : matPTilde = (-1 : ℂ) • Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matPTilde_apply]
  rw [hP, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg ((-1 : ℂ) • ·) hconj

end MatrixHelpers

/-! ### 2. Complexified Tangent Matrices and Adapted Frames (`eqn:frame`) -/

section AdaptedFrames

/-- Complexified holomorphic surface derivative in `M_2(ℂ)`: `X_z = toHermC (x_z)`. -/
noncomputable def XZ (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  toHermC (xZ x z)

/-- Complexified anti-holomorphic surface derivative in `M_2(ℂ)`: `X_{z̄} = toHermC (x_{z̄})`. -/
noncomputable def XZBar (x : ℂ → Fin 4 → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  toHermC (xZBar x z)

lemma XZ_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) : XZ x z = toHermC (xZ x z) := by rfl
lemma XZBar_def (x : ℂ → Fin 4 → ℝ) (z : ℂ) : XZBar x z = toHermC (xZBar x z) := by rfl

theorem XZBar_eq_conjTranspose_XZ (x : ℂ → Fin 4 → ℝ) (z : ℂ) :
    XZBar x z = (XZ x z)ᴴ := by
  rw [XZBar_def, XZ_def, toHermC_conjTranspose]
  congr 1; ext i; exact xZBar_eq_star_xZ x z i

theorem XZ_add_XZBar (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z) :
    XZ x z + XZBar x z = toHermMat (fderiv ℝ x z 1) := by
  rw [XZ_def, XZBar_def, ← toHermC.map_add, ← toHermC_ofReal]
  congr 1; ext i; exact (fderiv_one_eq_xZ_add_xZBar x hx i).symm

theorem I_smul_XZ_sub_XZBar (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z) :
    I • (XZ x z - XZBar x z) = toHermMat (fderiv ℝ x z Complex.I) := by
  rw [XZ_def, XZBar_def, ← map_sub, ← map_smul, ← toHermC_ofReal]
  congr 1; ext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  exact (fderiv_I_eq_I_mul_xZ_sub_xZBar x hx i).symm

theorem XZ_eq_half_sub (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z) :
    XZ x z = (2 : ℂ)⁻¹ • (toHermMat (fderiv ℝ x z 1) - I • toHermMat (fderiv ℝ x z Complex.I)) := by
  rw [← XZ_add_XZBar x hx, ← I_smul_XZ_sub_XZBar x hx]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring_nf; simp [I_sq]; ring

theorem XZBar_eq_half_add (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z) :
    XZBar x z =
      (2 : ℂ)⁻¹ • (toHermMat (fderiv ℝ x z 1) + I • toHermMat (fderiv ℝ x z Complex.I)) := by
  rw [← XZ_add_XZBar x hx, ← I_smul_XZ_sub_XZBar x hx]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring_nf; simp [I_sq]; ring

private lemma wDz_toHermC_comp (u : ℂ → Fin 4 → ℂ) {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    wDz (fun w ↦ toHermC (u w)) z = toHermC (wDz u z) := by
  have hcomp : DifferentiableAt ℝ (fun w ↦ toHermC (u w)) z := by
    rw [differentiableAt_matrix_iff]
    have hu' := differentiableAt_pi.mp hu
    intro i j; fin_cases i <;> fin_cases j <;> dsimp
    · rw [show (fun w ↦ toHermC (u w) 0 0) = fun w ↦ u w 0 + u w 3 from
        funext fun w ↦ toHermC_apply_zero_zero (u w)]
      exact (hu' 0).add (hu' 3)
    · rw [show (fun w ↦ toHermC (u w) 0 1) = fun w ↦ u w 1 + I * u w 2 from
        funext fun w ↦ toHermC_apply_zero_one (u w)]
      exact (hu' 1).add ((hu' 2).const_mul I)
    · rw [show (fun w ↦ toHermC (u w) 1 0) = fun w ↦ u w 1 - I * u w 2 from
        funext fun w ↦ toHermC_apply_one_zero (u w)]
      exact (hu' 1).sub ((hu' 2).const_mul I)
    · rw [show (fun w ↦ toHermC (u w) 1 1) = fun w ↦ u w 0 - u w 3 from
        funext fun w ↦ toHermC_apply_one_one (u w)]
      exact (hu' 0).sub (hu' 3)
  have hu' := differentiableAt_pi.mp hu
  ext i j
  rw [wDz_matrix_apply _ hcomp i j]
  fin_cases i <;> fin_cases j <;> dsimp
  · have hfn : (fun w ↦ toHermC (u w) 0 0) = (fun w ↦ u w 0) + (fun w ↦ u w 3) := by
      ext w; simp [toHermC_apply_zero_zero]
    rw [hfn, wDz_add (hu' 0) (hu' 3), toHermC_apply_zero_zero, wDz_pi_apply u hu 0,
      wDz_pi_apply u hu 3]
  · have hfn : (fun w ↦ toHermC (u w) 0 1) = (fun w ↦ u w 1) + (fun w ↦ I * u w 2) := by
      ext w; simp [toHermC_apply_zero_one]
    have hsm := wDz_const_smul I (fun w ↦ u w 2) (hu' 2)
    simp only [smul_eq_mul] at hsm
    rw [hfn, wDz_add (hu' 1) ((hu' 2).const_mul I), hsm, toHermC_apply_zero_one,
      wDz_pi_apply u hu 1, wDz_pi_apply u hu 2]
  · have hfn : (fun w ↦ toHermC (u w) 1 0) = (fun w ↦ u w 1) + (fun w ↦ (-I) * u w 2) := by
      ext w; simp [toHermC_apply_one_zero]; ring
    have hsm := wDz_const_smul (-I) (fun w ↦ u w 2) (hu' 2)
    simp only [smul_eq_mul] at hsm
    rw [hfn, wDz_add (hu' 1) ((hu' 2).const_mul (-I)), hsm, toHermC_apply_one_zero,
      wDz_pi_apply u hu 1, wDz_pi_apply u hu 2]
    ring
  · have hfn : (fun w ↦ toHermC (u w) 1 1) = (fun w ↦ u w 0) + (fun w ↦ (-1 : ℂ) * u w 3) := by
      ext w; simp [toHermC_apply_one_one]; ring
    have hsm := wDz_const_smul (-1 : ℂ) (fun w ↦ u w 3) (hu' 3)
    simp only [smul_eq_mul] at hsm
    rw [hfn, wDz_add (hu' 0) ((hu' 3).const_mul (-1 : ℂ)), hsm, toHermC_apply_one_one,
      wDz_pi_apply u hu 0, wDz_pi_apply u hu 3]
    ring

private lemma wDzBar_toHermC_comp (u : ℂ → Fin 4 → ℂ) {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    wDzBar (fun w ↦ toHermC (u w)) z = toHermC (wDzBar u z) := by
  have hcomp : DifferentiableAt ℝ (fun w ↦ toHermC (u w)) z := by
    rw [differentiableAt_matrix_iff]
    have hu' := differentiableAt_pi.mp hu
    intro i j; fin_cases i <;> fin_cases j <;> dsimp
    · rw [show (fun w ↦ toHermC (u w) 0 0) = fun w ↦ u w 0 + u w 3 from
        funext fun w ↦ toHermC_apply_zero_zero (u w)]
      exact (hu' 0).add (hu' 3)
    · rw [show (fun w ↦ toHermC (u w) 0 1) = fun w ↦ u w 1 + I * u w 2 from
        funext fun w ↦ toHermC_apply_zero_one (u w)]
      exact (hu' 1).add ((hu' 2).const_mul I)
    · rw [show (fun w ↦ toHermC (u w) 1 0) = fun w ↦ u w 1 - I * u w 2 from
        funext fun w ↦ toHermC_apply_one_zero (u w)]
      exact (hu' 1).sub ((hu' 2).const_mul I)
    · rw [show (fun w ↦ toHermC (u w) 1 1) = fun w ↦ u w 0 - u w 3 from
        funext fun w ↦ toHermC_apply_one_one (u w)]
      exact (hu' 0).sub (hu' 3)
  have hu' := differentiableAt_pi.mp hu
  ext i j
  rw [wDzBar_matrix_apply _ hcomp i j]
  fin_cases i <;> fin_cases j <;> dsimp
  · have hfn : (fun w ↦ toHermC (u w) 0 0) = (fun w ↦ u w 0) + (fun w ↦ u w 3) := by
      ext w; simp [toHermC_apply_zero_zero]
    rw [hfn, wDzBar_add (hu' 0) (hu' 3), toHermC_apply_zero_zero, wDzBar_pi_apply u hu 0,
      wDzBar_pi_apply u hu 3]
  · have hfn : (fun w ↦ toHermC (u w) 0 1) = (fun w ↦ u w 1) + (fun w ↦ I * u w 2) := by
      ext w; simp [toHermC_apply_zero_one]
    have hsm := wDzBar_const_smul I (fun w ↦ u w 2) z
    simp only [smul_eq_mul] at hsm
    rw [hfn, wDzBar_add (hu' 1) ((hu' 2).const_mul I), hsm, toHermC_apply_zero_one,
      wDzBar_pi_apply u hu 1, wDzBar_pi_apply u hu 2]
  · have hfn : (fun w ↦ toHermC (u w) 1 0) = (fun w ↦ u w 1) + (fun w ↦ (-I) * u w 2) := by
      ext w; simp [toHermC_apply_one_zero]; ring
    have hsm := wDzBar_const_smul (-I) (fun w ↦ u w 2) z
    simp only [smul_eq_mul] at hsm
    rw [hfn, wDzBar_add (hu' 1) ((hu' 2).const_mul (-I)), hsm, toHermC_apply_one_zero,
      wDzBar_pi_apply u hu 1, wDzBar_pi_apply u hu 2]
    ring
  · have hfn : (fun w ↦ toHermC (u w) 1 1) = (fun w ↦ u w 0) + (fun w ↦ (-1 : ℂ) * u w 3) := by
      ext w; simp [toHermC_apply_one_one]; ring
    have hsm := wDzBar_const_smul (-1 : ℂ) (fun w ↦ u w 3) z
    simp only [smul_eq_mul] at hsm
    rw [hfn, wDzBar_add (hu' 0) ((hu' 3).const_mul (-1 : ℂ)), hsm, toHermC_apply_one_one,
      wDzBar_pi_apply u hu 0, wDzBar_pi_apply u hu 3]
    ring

lemma wDz_toHermMat_eq (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z) :
    wDz (fun w ↦ toHermMat (x w)) z = XZ x z := by
  have hxC : DifferentiableAt ℝ (fun w i ↦ (x w i : ℂ)) z :=
    differentiableAt_pi.mpr fun j ↦
      Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hx j)
  have hfn : (fun w ↦ toHermMat (x w)) = fun w ↦ toHermC (fun i ↦ (x w i : ℂ)) := by
    ext w i j; simp [toHermC_ofReal]
  rw [hfn, wDz_toHermC_comp _ hxC, ← xZ_def, ← XZ_def]

lemma wDzBar_toHermMat_eq (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z) :
    wDzBar (fun w ↦ toHermMat (x w)) z = XZBar x z := by
  have hxC : DifferentiableAt ℝ (fun w i ↦ (x w i : ℂ)) z :=
    differentiableAt_pi.mpr fun j ↦
      Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hx j)
  have hfn : (fun w ↦ toHermMat (x w)) = fun w ↦ toHermC (fun i ↦ (x w i : ℂ)) := by
    ext w i j; simp [toHermC_ofReal]
  rw [hfn, wDzBar_toHermC_comp _ hxC, ← xZBar_def, ← XZBar_def]

lemma contDiffOn_XZ {x : ℂ → Fin 4 → ℝ} {U : Set ℂ} {m n : WithTop ℕ∞}
    (hU : IsOpen U) (hx : ContDiffOn ℝ n x U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (XZ x) U := by
  have hxz := contDiffOn_xZ hU hx hmn
  have hx' : ∀ i : Fin 4, ContDiffOn ℝ m (fun w ↦ xZ x w i) U := fun i ↦ contDiffOn_pi.mp hxz i
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp
  · exact ((hx' 0).add (hx' 3)).congr fun w _ ↦ by simp [XZ_def, toHermC_apply_zero_zero]
  · exact ((hx' 1).add ((contDiffOn_const (c := I)).mul (hx' 2))).congr
      fun w _ ↦ by simp [XZ_def, toHermC_apply_zero_one]
  · exact ((hx' 1).sub ((contDiffOn_const (c := I)).mul (hx' 2))).congr
      fun w _ ↦ by simp [XZ_def, toHermC_apply_one_zero]
  · exact ((hx' 0).sub (hx' 3)).congr fun w _ ↦ by simp [XZ_def, toHermC_apply_one_one]

/-- Explicit matrix entries of `XZ x z` for an oriented conformal immersion. -/
theorem XZ_eq_matrix_of_isOrientedConformal {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsOrientedConformalImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    XZ x z = Matrix.of
        ![![2 * xZ x z 0, (fderiv ℝ x z 1 1 : ℂ) + I * (fderiv ℝ x z 1 2 : ℂ)], ![0, 0]] ∧
      Complex.normSq ((fderiv ℝ x z 1 1 : ℂ) + I * (fderiv ℝ x z 1 2 : ℂ)) =
        Real.exp (2 * σ z) := by
  obtain ⟨hx1, _⟩ := (isOrientedConformalImmersionOn_def x σ U).mp hx
  obtain ⟨hU, hx_cd, _, _, hmet⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx1
  have hdf := (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have hcz := (isOrientedConformalImmersionOn_iff_conjWirtingerDeriv_eq_zero hx1).mp hx z hz
  have h03 := xZ_coord_zero_eq_three hx1 hz
  have huI := fderiv_mem_isotropicSpace_of_isConformal hx1 hz 1
  have hvI := fderiv_mem_isotropicSpace_of_isConformal hx1 hz Complex.I
  obtain ⟨huu, hvv, _⟩ := hmet z hz
  rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace huI huI, isotropicMetric_def] at huu
  rw [minkowskiInner_eq_isotropicMetric_of_mem_isotropicSpace hvI hvI, isotropicMetric_def] at hvv
  have hdet := det_eq_exp_two_of_isOrientedConformal hx hz
  have hsq : (fderiv ℝ x z 1 1 - fderiv ℝ x z Complex.I 2) ^ 2 +
      (fderiv ℝ x z 1 2 + fderiv ℝ x z Complex.I 1) ^ 2 = 0 := by
    linear_combination huu + hvv - 2 * hdet
  have heq1 : fderiv ℝ x z Complex.I 2 = fderiv ℝ x z 1 1 := by
    nlinarith [sq_nonneg (fderiv ℝ x z 1 1 - fderiv ℝ x z Complex.I 2),
      sq_nonneg (fderiv ℝ x z 1 2 + fderiv ℝ x z Complex.I 1)]
  have heq2 : fderiv ℝ x z Complex.I 1 = -fderiv ℝ x z 1 2 := by
    nlinarith [sq_nonneg (fderiv ℝ x z 1 1 - fderiv ℝ x z Complex.I 2),
      sq_nonneg (fderiv ℝ x z 1 2 + fderiv ℝ x z Complex.I 1)]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> dsimp
    · rw [XZ_def, toHermC_apply_zero_zero, ← h03]; ring
    · rw [XZ_def, toHermC_apply_zero_one, xZ_apply x hdf 1, xZ_apply x hdf 2, heq1, heq2]
      ring_nf; simp [I_sq]; ring
    · rw [XZ_def, toHermC_apply_one_zero, xZ_apply x hdf 1, xZ_apply x hdf 2, heq1, heq2]
      ring_nf; simp [I_sq]
    · rw [XZ_def, toHermC_apply_one_one, h03, sub_self]
  · rw [Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, ofReal_im, I_im, mul_zero, sub_self,
      add_zero, add_im, mul_im, one_mul, zero_add]
    linear_combination huu

/-- Adapted `SU(1, 0, 1)` Hermitian frame `F : U → SU(1, 0, 1)` satisfying
`X_u = e^σ F E₁ F^*` and `X_v = e^σ F E₂ F^*`. -/
def IsAdaptedHermitianFrameOn (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ)
    (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 F U ∧ (∀ z ∈ U, IsInSU101 (F z)) ∧
    ∀ z ∈ U,
      toHermMat (fderiv ℝ x z 1) = (Real.exp (σ z) : ℂ) • (F z * matE1 * (F z)ᴴ) ∧
      toHermMat (fderiv ℝ x z Complex.I) = (Real.exp (σ z) : ℂ) • (F z * matE2 * (F z)ᴴ)

lemma isAdaptedHermitianFrameOn_def (x : ℂ → Fin 4 → ℝ) (σ : ℂ → ℝ)
    (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) :
    IsAdaptedHermitianFrameOn x σ F U ↔
      IsOpen U ∧ ContDiffOn ℝ 1 F U ∧ (∀ z ∈ U, IsInSU101 (F z)) ∧
        ∀ z ∈ U,
          toHermMat (fderiv ℝ x z 1) = (Real.exp (σ z) : ℂ) • (F z * matE1 * (F z)ᴴ) ∧
          toHermMat (fderiv ℝ x z Complex.I) =
            (Real.exp (σ z) : ℂ) • (F z * matE2 * (F z)ᴴ) := by rfl

theorem XZ_eq_of_isAdaptedHermitianFrameOn {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ}
    {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) (hF : IsAdaptedHermitianFrameOn x σ F U)
    {z : ℂ} (hz : z ∈ U) :
    XZ x z = (Real.exp (σ z) : ℂ) • (F z * matEp * (F z)ᴴ) ∧
      XZBar x z = (Real.exp (σ z) : ℂ) • (F z * matEm * (F z)ᴴ) := by
  obtain ⟨hU, hx_cd, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  have hdf := (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  obtain ⟨hXu, hXv⟩ := hF.2.2.2 z hz
  refine ⟨?_, ?_⟩
  · rw [XZ_eq_half_sub x hdf, hXu, hXv, matEp_eq, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  · rw [XZBar_eq_half_add x hdf, hXu, hXv, matEm_eq, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

theorem isAdaptedHermitianFrameOn_iff_XZ {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ}
    {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U)
    (hopen : IsOpen U) (hcd : ContDiffOn ℝ 1 F U) (hsu : ∀ z ∈ U, IsInSU101 (F z)) :
    IsAdaptedHermitianFrameOn x σ F U ↔
      ∀ z ∈ U, XZ x z = (Real.exp (σ z) : ℂ) • (F z * matEp * (F z)ᴴ) := by
  obtain ⟨hU, hx_cd, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  refine ⟨fun h z hz ↦ (XZ_eq_of_isAdaptedHermitianFrameOn hx h hz).1, fun hXz ↦ ?_⟩
  refine ⟨hopen, hcd, hsu, fun z hz ↦ ?_⟩
  have hdf := (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have h1 := hXz z hz
  have h2 : XZBar x z = (Real.exp (σ z) : ℂ) • (F z * matEm * (F z)ᴴ) := by
    rw [XZBar_eq_conjTranspose_XZ, h1, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, matEp_conjTranspose, Matrix.mul_assoc]
  have hE1 : matE1 = matEp + matEm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hE2 : matE2 = I • (matEp - matEm) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_⟩
  · rw [← XZ_add_XZBar x hdf, h1, h2, hE1, Matrix.mul_add, Matrix.add_mul, smul_add]
  · rw [← I_smul_XZ_sub_XZBar x hdf, h1, h2, hE2, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, ← smul_sub, smul_comm I]

/-- An adapted `SU(1, 0, 1)` frame recovers the lightlike Gauss map via `G = F P̃ F^*`. -/
theorem toHermMat_lightlikeGauss_eq_of_isAdaptedHermitianFrameOn
    {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) (hF : IsAdaptedHermitianFrameOn x σ F U)
    {z : ℂ} (hz : z ∈ U) :
    toHermMat (lightlikeGaussOfImmersion x z) = F z * matPTilde * (F z)ᴴ := by
  obtain ⟨hU, hx_cd, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  obtain ⟨hdet, hmem⟩ := (isInSU101_iff_mem_SU101 (F z)).mp (hF.2.2.1 z hz)
  let Fsl : SpecialLinearGroup (Fin 2) ℂ := ⟨F z, hdet⟩
  let g0 : Fin 4 → ℝ := sl2LorentzEquiv Fsl ![-1 / 2, 0, 0, 1 / 2]
  have hg0_herm : toHermMat g0 = F z * matPTilde * (F z)ᴴ := by
    dsimp [g0]
    rw [toHermMat_sl2LorentzEquiv, sl2Act_def, toHermMat_pTilde]
  have hg0_norm : IsNormalizedIsoPlaneDir g0 := by
    rw [isNormalizedIsoPlaneDir_def]
    refine ⟨?_, ?_⟩
    · dsimp [g0]
      rw [minkowskiInner_sl2LorentzEquiv, minkowskiInner_apply]; norm_num
    · dsimp [g0]
      have hfix : sl2LorentzEquiv Fsl ![1, 0, 0, 1] = ![1, 0, 0, 1] :=
        (sl2Lorentz_fixes_point_iff_mem_SU101 Fsl).mpr hmem
      rw [pointSphereComplexI_def, ← hfix, minkowskiInner_sl2LorentzEquiv, minkowskiInner_apply]
      norm_num
  have hg0_orth : ∀ X : ℂ, minkowskiInner (fderiv ℝ x z X) g0 = 0 := by
    have hdf := (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have horth1 : minkowskiInner (fderiv ℝ x z 1) g0 = 0 := by
      apply Complex.ofReal_injective
      have htr := congrArg (fun M ↦ -((2 : ℂ)⁻¹) * M.trace) <|
        congrArg (fun M ↦ toHermMat (fderiv ℝ x z 1) * M.adjugate) hg0_herm
      rw [trace_toHermMat_mul_adjugate] at htr
      have hXu := (hF.2.2.2 z hz).1
      rw [hXu] at htr
      have hadj : (F z * matPTilde * (F z)ᴴ).adjugate =
          ((F z)ᴴ)⁻¹ * matPTilde.adjugate * (F z)⁻¹ := by
        rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
        have hFadj : (F z).adjugate = (F z)⁻¹ := by rw [Matrix.inv_def, hdet]; simp
        have hFc_adj : (F z)ᴴ.adjugate = ((F z)ᴴ)⁻¹ := by
          rw [Matrix.inv_def, Matrix.det_conjTranspose, hdet, star_one]; simp
        rw [hFadj, hFc_adj, Matrix.mul_assoc]
      have h0tr : ((((Real.exp (σ z) : ℂ) • (F z * matE1 * (F z)ᴴ)) *
          (F z * matPTilde * (F z)ᴴ).adjugate)).trace = 0 := by
        rw [hadj, Matrix.smul_mul]
        have heq : (F z * matE1 * (F z)ᴴ) * (((F z)ᴴ)⁻¹ * matPTilde.adjugate * (F z)⁻¹) =
            F z * (matE1 * matPTilde.adjugate) * (F z)⁻¹ := by
          calc (F z * matE1 * (F z)ᴴ) * (((F z)ᴴ)⁻¹ * matPTilde.adjugate * (F z)⁻¹)
              = F z * matE1 * ((F z)ᴴ * ((F z)ᴴ)⁻¹) * matPTilde.adjugate * (F z)⁻¹ := by
                simp only [Matrix.mul_assoc]
            _ = F z * (matE1 * matPTilde.adjugate) * (F z)⁻¹ := by
                rw [isInSU101_conjTranspose_mul_inv (hF.2.2.1 z hz), Matrix.mul_one]
                simp only [Matrix.mul_assoc]
        rw [Matrix.trace_smul, heq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          isInSU101_inv_mul_self (hF.2.2.1 z hz), Matrix.one_mul]
        simp [matE1_def, matPTilde_def, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
      rw [h0tr, mul_zero] at htr
      exact_mod_cast (by linear_combination htr : (minkowskiInner (fderiv ℝ x z 1) g0 : ℂ) = 0)
    have horthI : minkowskiInner (fderiv ℝ x z Complex.I) g0 = 0 := by
      apply Complex.ofReal_injective
      have htr := congrArg (fun M ↦ -((2 : ℂ)⁻¹) * M.trace) <|
        congrArg (fun M ↦ toHermMat (fderiv ℝ x z Complex.I) * M.adjugate) hg0_herm
      rw [trace_toHermMat_mul_adjugate] at htr
      have hXv := (hF.2.2.2 z hz).2
      rw [hXv] at htr
      have hadj : (F z * matPTilde * (F z)ᴴ).adjugate =
          ((F z)ᴴ)⁻¹ * matPTilde.adjugate * (F z)⁻¹ := by
        rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
        have hFadj : (F z).adjugate = (F z)⁻¹ := by rw [Matrix.inv_def, hdet]; simp
        have hFc_adj : (F z)ᴴ.adjugate = ((F z)ᴴ)⁻¹ := by
          rw [Matrix.inv_def, Matrix.det_conjTranspose, hdet, star_one]; simp
        rw [hFadj, hFc_adj, Matrix.mul_assoc]
      have h0tr : ((((Real.exp (σ z) : ℂ) • (F z * matE2 * (F z)ᴴ)) *
          (F z * matPTilde * (F z)ᴴ).adjugate)).trace = 0 := by
        rw [hadj, Matrix.smul_mul]
        have heq : (F z * matE2 * (F z)ᴴ) * (((F z)ᴴ)⁻¹ * matPTilde.adjugate * (F z)⁻¹) =
            F z * (matE2 * matPTilde.adjugate) * (F z)⁻¹ := by
          calc (F z * matE2 * (F z)ᴴ) * (((F z)ᴴ)⁻¹ * matPTilde.adjugate * (F z)⁻¹)
              = F z * matE2 * ((F z)ᴴ * ((F z)ᴴ)⁻¹) * matPTilde.adjugate * (F z)⁻¹ := by
                simp only [Matrix.mul_assoc]
            _ = F z * (matE2 * matPTilde.adjugate) * (F z)⁻¹ := by
                rw [isInSU101_conjTranspose_mul_inv (hF.2.2.1 z hz), Matrix.mul_one]
                simp only [Matrix.mul_assoc]
        rw [Matrix.trace_smul, heq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          isInSU101_inv_mul_self (hF.2.2.1 z hz), Matrix.one_mul]
        simp [matE2_def, matPTilde_def, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
      rw [h0tr, mul_zero] at htr
      exact_mod_cast
        (by linear_combination htr : (minkowskiInner (fderiv ℝ x z Complex.I) g0 : ℂ) = 0)
    intro X
    have hX : X = X.re • (1 : ℂ) + X.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hX, map_add, map_smul, map_smul]
    rw [minkowskiInner_def, signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
      ← minkowskiInner_def, ← minkowskiInner_def, horth1, horthI, mul_zero, mul_zero, add_zero]
  have hg_eq := eq_lightlikeGaussOfImmersion (isSpacelikeImmersionI_of_isConformal hx) hz
    hg0_norm hg0_orth
  rw [← hg_eq, hg0_herm]

end AdaptedFrames

/-! ### 3. Hermitian Gauss–Weingarten Equations (`eqn:GW2`, `eqn:GW3`, `eqn:GWHerm`) -/

section HermitianGW

/-- **Gauss–Weingarten equations in `Herm(2)`**:
`X_{zz} = 2 σ_z X_z + Q P`, `X_{z z̄} = (1/2 e^{2σ} H) P`, and
`G_z = -H X_z - 2 e^{-2σ} Q X_{z̄}`. -/
theorem gaussWeingarten_hermitian {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) {z : ℂ} (hz : z ∈ U) :
    wDz (XZ x) z = (2 * wDzR σ z) • XZ x z + hopfCoeff x z • matP ∧
      wDzBar (XZ x) z =
        ((2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * (meanCurv x σ z : ℂ)) • matP ∧
      wDz (fun w ↦ toHermMat (lightlikeGaussOfImmersion x w)) z =
        (-(meanCurv x σ z : ℂ)) • XZ x z +
          (-2 * Complex.exp (-2 * (σ z : ℂ)) * hopfCoeff x z) • XZBar x z := by
  obtain ⟨hU, hx_cd, _, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  obtain ⟨hzz, hzzb, hgz⟩ := gaussWeingarten hx hz
  have hx_z_cd : ContDiffOn ℝ 1 (xZ x) U := contDiffOn_xZ hU hx_cd (by norm_num)
  have hxz_diff : DifferentiableAt ℝ (xZ x) z :=
    (hx_z_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hg1 : ContDiffOn ℝ 1 (lightlikeGaussOfImmersion x) U :=
    contDiffOn_lightlikeGaussOfImmersion hx hx_cd (by norm_num)
  have hg_diff : DifferentiableAt ℝ (lightlikeGaussOfImmersion x) z :=
    (hg1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hpC : toHermC (fun i ↦ (pointSphereComplexI i : ℂ)) = matP := by
    rw [toHermC_ofReal, pointSphereComplexI_def, toHermMat_p]
  refine ⟨?_, ?_, ?_⟩
  · have hfn : XZ x = fun w ↦ toHermC (xZ x w) := funext (XZ_def x)
    rw [hfn, wDz_toHermC_comp (xZ x) hxz_diff, ← xZZ_def, hzz, toHermC.map_add,
      toHermC.map_smul, toHermC.map_smul, hpC]
  · have hfn : XZ x = fun w ↦ toHermC (xZ x w) := funext (XZ_def x)
    rw [hfn, wDzBar_toHermC_comp (xZ x) hxz_diff, ← xZZBar_def, hzzb, toHermC.map_smul, hpC]
  · rw [wDz_toHermMat_eq (lightlikeGaussOfImmersion x) hg_diff, XZ_def, ← gZ_def, hgz,
      toHermC.map_add, toHermC.map_smul, toHermC.map_smul]; rfl

/-- **Gauss–Weingarten frame expansions**: for any adapted frame
`F : U → SU(1, 0, 1)`, differentiating `X_z = e^σ F E_+ F^*` and `G = F P̃ F^*` yields
`X_{zz}`, `X_{z z̄}`, and `G_z` in terms of `F⁻¹ F_z` and `F⁻¹ F_{z̄}`. -/
theorem gaussWeingarten_hermitian_frame {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ}
    {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) (hF : IsAdaptedHermitianFrameOn x σ F U)
    {z : ℂ} (hz : z ∈ U) :
    wDz (XZ x) z = (Real.exp (σ z) : ℂ) •
        (F z * (wDzR σ z • matEp + ((F z)⁻¹ * wDz F z) * matEp +
          matEp * ((F z)⁻¹ * wDzBar F z)ᴴ) * (F z)ᴴ) ∧
      wDzBar (XZ x) z = (Real.exp (σ z) : ℂ) •
        (F z * (wDzBarR σ z • matEp + ((F z)⁻¹ * wDzBar F z) * matEp +
          matEp * ((F z)⁻¹ * wDz F z)ᴴ) * (F z)ᴴ) ∧
      wDz (fun w ↦ toHermMat (lightlikeGaussOfImmersion x w)) z =
        F z * (((F z)⁻¹ * wDz F z) * matPTilde +
          matPTilde * ((F z)⁻¹ * wDzBar F z)ᴴ) * (F z)ᴴ := by
  obtain ⟨hU, _, hσ_cd, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  have hFd : DifferentiableAt ℝ F z :=
    (hF.2.1.differentiableOn one_ne_zero).differentiableAt (hF.1.mem_nhds hz)
  have hFcd := differentiableAt_matrix_conjTranspose F hFd
  have hσd : DifferentiableAt ℝ σ z :=
    (hσ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hexp_d : DifferentiableAt ℝ (fun w ↦ (Real.exp (σ w) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hσd.exp
  have hSU := hF.2.2.1 z hz
  set Umat := (F z)⁻¹ * wDz F z
  set Vmat := (F z)⁻¹ * wDzBar F z
  have hU_mul : wDz F z = F z * Umat := by
    dsimp [Umat]; rw [← Matrix.mul_assoc, isInSU101_mul_inv_self hSU, Matrix.one_mul]
  have hV_mul : wDzBar F z = F z * Vmat := by
    dsimp [Vmat]; rw [← Matrix.mul_assoc, isInSU101_mul_inv_self hSU, Matrix.one_mul]
  have hFep : DifferentiableAt ℝ (fun w ↦ F w * matEp) z :=
    differentiableAt_matrix_mul hFd (differentiableAt_const matEp)
  have hFmat : DifferentiableAt ℝ (fun w ↦ F w * matEp * (F w)ᴴ) z :=
    differentiableAt_matrix_mul hFep hFcd
  have hevX : XZ x =ᶠ[nhds z] fun w ↦ (Real.exp (σ w) : ℂ) • (F w * matEp * (F w)ᴴ) :=
    Filter.eventually_of_mem (hF.1.mem_nhds hz) fun w hw ↦
      (XZ_eq_of_isAdaptedHermitianFrameOn hx hF hw).1
  refine ⟨?_, ?_, ?_⟩
  · have hd : wDz (XZ x) z =
        wDz (fun w ↦ (Real.exp (σ w) : ℂ) • (F w * matEp * (F w)ᴴ)) z := by
      rw [wDz_def, wDz_def]
      exact congrArg (fun φ : ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦ φ 1)
        (Filter.EventuallyEq.wirtingerDeriv_eq hevX)
    rw [hd, wDz_smul hexp_d hFmat, wDz_ofReal_exp σ hσd,
      wDz_matrix_mul hFep hFcd, wDz_matrix_mul hFd (differentiableAt_const matEp),
      wDz_const, Matrix.mul_zero, add_zero, wDz_matrix_conjTranspose F hFd,
      hU_mul, hV_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, Matrix.mul_assoc]
    abel
  · have hd : wDzBar (XZ x) z =
        wDzBar (fun w ↦ (Real.exp (σ w) : ℂ) • (F w * matEp * (F w)ᴴ)) z := by
      rw [wDzBar_def, wDzBar_def]
      exact congrArg (fun φ : ℂ →L⋆[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦ φ 1)
        (Filter.EventuallyEq.conjWirtingerDeriv_eq hevX)
    rw [hd, wDzBar_smul hexp_d hFmat, wDzBar_ofReal_exp σ hσd,
      wDzBar_matrix_mul hFep hFcd, wDzBar_matrix_mul hFd (differentiableAt_const matEp),
      wDzBar_const, Matrix.mul_zero, add_zero, wDzBar_matrix_conjTranspose F hFd,
      hV_mul, hU_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, Matrix.mul_assoc]
    abel
  · have hevG : (fun w ↦ toHermMat (lightlikeGaussOfImmersion x w)) =ᶠ[nhds z]
        fun w ↦ F w * matPTilde * (F w)ᴴ :=
      Filter.eventually_of_mem (hF.1.mem_nhds hz) fun w hw ↦
        toHermMat_lightlikeGauss_eq_of_isAdaptedHermitianFrameOn hx hF hw
    have hd : wDz (fun w ↦ toHermMat (lightlikeGaussOfImmersion x w)) z =
        wDz (fun w ↦ F w * matPTilde * (F w)ᴴ) z := by
      rw [wDz_def, wDz_def]
      exact congrArg (fun φ : ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦ φ 1)
        (Filter.EventuallyEq.wirtingerDeriv_eq hevG)
    have hFp : DifferentiableAt ℝ (fun w ↦ F w * matPTilde) z :=
      differentiableAt_matrix_mul hFd (differentiableAt_const matPTilde)
    rw [hd, wDz_matrix_mul hFp hFcd, wDz_matrix_mul hFd (differentiableAt_const matPTilde),
      wDz_const, Matrix.mul_zero, add_zero, wDz_matrix_conjTranspose F hFd,
      hU_mul, hV_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]

/-- **Adapted frame Wirtinger equations**:
`F⁻¹ F_z = [[σ_z / 2, e^σ H], [0, -σ_z / 2]]` and
`F⁻¹ F_{z̄} = [[-σ_{z̄} / 2, 2 e^{-σ} \bar{Q}], [0, σ_{z̄} / 2]]`. -/
theorem frame_wirtinger_eq {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ}
    {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hx : IsConformalSpacelikeImmersionOn x σ U) (hF : IsAdaptedHermitianFrameOn x σ F U)
    {z : ℂ} (hz : z ∈ U) :
    (F z)⁻¹ * wDz F z =
        Matrix.of ![![wDzR σ z / 2, (Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ)],
          ![0, -wDzR σ z / 2]] ∧
      (F z)⁻¹ * wDzBar F z =
        Matrix.of ![![-wDzBarR σ z / 2, 2 * (Real.exp (-σ z) : ℂ) * star (hopfCoeff x z)],
          ![0, wDzBarR σ z / 2]] := by
  obtain ⟨hU, _, hσ_cd, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx
  have hFd : DifferentiableAt ℝ F z :=
    (hF.2.1.differentiableOn one_ne_zero).differentiableAt (hF.1.mem_nhds hz)
  have hFcd := differentiableAt_matrix_conjTranspose F hFd
  have hσd : DifferentiableAt ℝ σ z :=
    (hσ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hSU := hF.2.2.1 z hz
  set Umat := (F z)⁻¹ * wDz F z
  set Vmat := (F z)⁻¹ * wDzBar F z
  have hU_mul : wDz F z = F z * Umat := by
    dsimp [Umat]; rw [← Matrix.mul_assoc, isInSU101_mul_inv_self hSU, Matrix.one_mul]
  have hV_mul : wDzBar F z = F z * Vmat := by
    dsimp [Vmat]; rw [← Matrix.mul_assoc, isInSU101_mul_inv_self hSU, Matrix.one_mul]
  have h10_ev : (fun w ↦ F w 1 0) =ᶠ[nhds z] (fun _ ↦ (0 : ℂ)) :=
    Filter.eventually_of_mem (hF.1.mem_nhds hz) fun w hw ↦
      ((isInSU101_iff_coords (F w)).mp (hF.2.2.1 w hw)).1
  have hU10 : Umat 1 0 = 0 := by
    have hFz10 : F z 1 0 = 0 := ((isInSU101_iff_coords (F z)).mp hSU).1
    have hinv10 : (F z)⁻¹ 1 0 = 0 := by
      rw [Matrix.inv_def, hSU.1]; simp [Matrix.adjugate_fin_two, hFz10]
    have hdz10 : wDz F z 1 0 = 0 := by
      rw [wDz_matrix_apply F hFd 1 0, wDz_def, Filter.EventuallyEq.wirtingerDeriv_eq h10_ev,
        ← wDz_def, wDz_const]
    dsimp [Umat]; rw [Matrix.mul_apply, Fin.sum_univ_two, hinv10, hdz10, zero_mul, mul_zero,
      add_zero]
  have hV10 : Vmat 1 0 = 0 := by
    have hFz10 : F z 1 0 = 0 := ((isInSU101_iff_coords (F z)).mp hSU).1
    have hinv10 : (F z)⁻¹ 1 0 = 0 := by
      rw [Matrix.inv_def, hSU.1]; simp [Matrix.adjugate_fin_two, hFz10]
    have hdzb10 : wDzBar F z 1 0 = 0 := by
      rw [wDzBar_matrix_apply F hFd 1 0, wDzBar_def,
        Filter.EventuallyEq.conjWirtingerDeriv_eq h10_ev, ← wDzBar_def, wDzBar_const]
    dsimp [Vmat]; rw [Matrix.mul_apply, Fin.sum_univ_two, hinv10, hdzb10, zero_mul, mul_zero,
      add_zero]
  have hdet_ev : (fun w ↦ F w 0 0 * F w 1 1 - F w 0 1 * F w 1 0) =ᶠ[nhds z] (fun _ ↦ (1 : ℂ)) :=
    Filter.eventually_of_mem (hF.1.mem_nhds hz) fun w hw ↦ by
      dsimp only
      rw [← Matrix.det_fin_two (F w), (hF.2.2.1 w hw).1]
  have hFd_ij := (differentiableAt_matrix_iff F z).mp hFd
  have hU_trace : Umat 0 0 + Umat 1 1 = 0 := by
    have hFz10 : F z 1 0 = 0 := ((isInSU101_iff_coords (F z)).mp hSU).1
    have hdet1 : F z 0 0 * F z 1 1 = 1 := by
      have := hSU.1; rw [Matrix.det_fin_two, hFz10, mul_zero, sub_zero] at this; exact this
    have hinv : (F z)⁻¹ = Matrix.of ![![F z 1 1, -F z 0 1], ![0, F z 0 0]] := by
      rw [Matrix.inv_def, hSU.1]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.adjugate_fin_two, hFz10]
    have hdz10 : wDz F z 1 0 = 0 := by
      rw [wDz_matrix_apply F hFd 1 0, wDz_def, Filter.EventuallyEq.wirtingerDeriv_eq h10_ev,
        ← wDz_def, wDz_const]
    have hdz_det : wDz (fun w ↦ F w 0 0 * F w 1 1 - F w 0 1 * F w 1 0) z =
        wDz (fun _ ↦ (1 : ℂ)) z := by
      simpa only [← wDz_def] using
        congrArg (fun φ : ℂ →L[ℂ] ℂ ↦ φ 1) (Filter.EventuallyEq.wirtingerDeriv_eq hdet_ev)
    have hadd0 : wDz ((fun w ↦ F w 0 0 * F w 1 1) + (fun w ↦ -(F w 0 1 * F w 1 0))) z =
        wDz (fun w ↦ F w 0 0 * F w 1 1) z + wDz (fun w ↦ -(F w 0 1 * F w 1 0)) z :=
      wDz_add ((hFd_ij 0 0).mul (hFd_ij 1 1)) ((hFd_ij 0 1).mul (hFd_ij 1 0)).neg
    have hneg0 : wDz (fun w ↦ -(F w 0 1 * F w 1 0)) z = -wDz (fun w ↦ F w 0 1 * F w 1 0) z :=
      wDz_neg (fun w ↦ F w 0 1 * F w 1 0) z
    have hm0 : wDz (fun w ↦ F w 0 0 * F w 1 1) z =
        F z 0 0 * wDz (fun w ↦ F w 1 1) z + wDz (fun w ↦ F w 0 0) z * F z 1 1 :=
      wDz_mul (hFd_ij 0 0) (hFd_ij 1 1)
    have hm1 : wDz (fun w ↦ F w 0 1 * F w 1 0) z =
        F z 0 1 * wDz (fun w ↦ F w 1 0) z + wDz (fun w ↦ F w 0 1) z * F z 1 0 :=
      wDz_mul (hFd_ij 0 1) (hFd_ij 1 0)
    rw [wDz_const, show (fun w ↦ F w 0 0 * F w 1 1 - F w 0 1 * F w 1 0) =
        (fun w ↦ F w 0 0 * F w 1 1) + (fun w ↦ -(F w 0 1 * F w 1 0)) from rfl,
      hadd0, hneg0, hm0, hm1,
      ← wDz_matrix_apply F hFd 0 0, ← wDz_matrix_apply F hFd 1 1,
      ← wDz_matrix_apply F hFd 0 1, ← wDz_matrix_apply F hFd 1 0, hFz10, hdz10] at hdz_det
    simp only [mul_zero, add_zero, neg_zero] at hdz_det
    dsimp [Umat]; rw [hinv, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdz10, mul_zero,
      add_zero, zero_mul, zero_add]
    linear_combination hdz_det
  have hV_trace : Vmat 0 0 + Vmat 1 1 = 0 := by
    have hFz10 : F z 1 0 = 0 := ((isInSU101_iff_coords (F z)).mp hSU).1
    have hinv : (F z)⁻¹ = Matrix.of ![![F z 1 1, -F z 0 1], ![0, F z 0 0]] := by
      rw [Matrix.inv_def, hSU.1]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.adjugate_fin_two, hFz10]
    have hdzb10 : wDzBar F z 1 0 = 0 := by
      rw [wDzBar_matrix_apply F hFd 1 0, wDzBar_def,
        Filter.EventuallyEq.conjWirtingerDeriv_eq h10_ev, ← wDzBar_def, wDzBar_const]
    have hdzb_det : wDzBar (fun w ↦ F w 0 0 * F w 1 1 - F w 0 1 * F w 1 0) z =
        wDzBar (fun _ ↦ (1 : ℂ)) z := by
      simpa only [← wDzBar_def] using
        congrArg (fun φ : ℂ →L⋆[ℂ] ℂ ↦ φ 1) (Filter.EventuallyEq.conjWirtingerDeriv_eq hdet_ev)
    have hadd0 : wDzBar ((fun w ↦ F w 0 0 * F w 1 1) + (fun w ↦ -(F w 0 1 * F w 1 0))) z =
        wDzBar (fun w ↦ F w 0 0 * F w 1 1) z + wDzBar (fun w ↦ -(F w 0 1 * F w 1 0)) z :=
      wDzBar_add ((hFd_ij 0 0).mul (hFd_ij 1 1)) ((hFd_ij 0 1).mul (hFd_ij 1 0)).neg
    have hneg0 : wDzBar (fun w ↦ -(F w 0 1 * F w 1 0)) z =
        -wDzBar (fun w ↦ F w 0 1 * F w 1 0) z :=
      wDzBar_neg (fun w ↦ F w 0 1 * F w 1 0) z
    have hm0 : wDzBar (fun w ↦ F w 0 0 * F w 1 1) z =
        F z 0 0 * wDzBar (fun w ↦ F w 1 1) z + wDzBar (fun w ↦ F w 0 0) z * F z 1 1 :=
      wDzBar_mul (hFd_ij 0 0) (hFd_ij 1 1)
    have hm1 : wDzBar (fun w ↦ F w 0 1 * F w 1 0) z =
        F z 0 1 * wDzBar (fun w ↦ F w 1 0) z + wDzBar (fun w ↦ F w 0 1) z * F z 1 0 :=
      wDzBar_mul (hFd_ij 0 1) (hFd_ij 1 0)
    rw [wDzBar_const, show (fun w ↦ F w 0 0 * F w 1 1 - F w 0 1 * F w 1 0) =
        (fun w ↦ F w 0 0 * F w 1 1) + (fun w ↦ -(F w 0 1 * F w 1 0)) from rfl,
      hadd0, hneg0, hm0, hm1,
      ← wDzBar_matrix_apply F hFd 0 0, ← wDzBar_matrix_apply F hFd 1 1,
      ← wDzBar_matrix_apply F hFd 0 1, ← wDzBar_matrix_apply F hFd 1 0, hFz10, hdzb10] at hdzb_det
    simp only [mul_zero, add_zero, neg_zero] at hdzb_det
    dsimp [Vmat]; rw [hinv, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdzb10, mul_zero,
      add_zero, zero_mul, zero_add]
    linear_combination hdzb_det
  have hUV_diag : Umat 0 0 + star (Vmat 0 0) = 0 := by
    let E11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
    have hev : (fun w ↦ F w * E11 * (F w)ᴴ) =ᶠ[nhds z] (fun _ ↦ E11) :=
      Filter.eventually_of_mem (hF.1.mem_nhds hz) fun w hw ↦ (hF.2.2.1 w hw).2
    have hd : wDz (fun w ↦ F w * E11 * (F w)ᴴ) z = wDz (fun _ ↦ E11) z := by
      rw [wDz_def, wDz_def]
      exact congrArg (fun φ : ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦ φ 1)
        (Filter.EventuallyEq.wirtingerDeriv_eq hev)
    have hFE11 : DifferentiableAt ℝ (fun w ↦ F w * E11) z :=
      differentiableAt_matrix_mul hFd (differentiableAt_const E11)
    rw [wDz_const, wDz_matrix_mul hFE11 hFcd, wDz_matrix_mul hFd (differentiableAt_const E11),
      wDz_const, Matrix.mul_zero, add_zero, wDz_matrix_conjTranspose F hFd, hU_mul, hV_mul] at hd
    have hc : (F z)⁻¹ * (F z * Umat * E11 * (F z)ᴴ + F z * E11 * (F z * Vmat)ᴴ) * ((F z)ᴴ)⁻¹ =
        0 := by rw [hd, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul] at hc
    have hL : (F z)⁻¹ * (F z * Umat * E11 * (F z)ᴴ) * ((F z)ᴴ)⁻¹ = Umat * E11 := by
      calc (F z)⁻¹ * (F z * Umat * E11 * (F z)ᴴ) * ((F z)ᴴ)⁻¹
          = ((F z)⁻¹ * F z) * (Umat * E11) * ((F z)ᴴ * ((F z)ᴴ)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = Umat * E11 := by
            rw [isInSU101_inv_mul_self hSU, isInSU101_conjTranspose_mul_inv hSU,
              Matrix.one_mul, Matrix.mul_one]
    have hR : (F z)⁻¹ * (F z * E11 * (Vmatᴴ * (F z)ᴴ)) * ((F z)ᴴ)⁻¹ = E11 * Vmatᴴ := by
      calc (F z)⁻¹ * (F z * E11 * (Vmatᴴ * (F z)ᴴ)) * ((F z)ᴴ)⁻¹
          = ((F z)⁻¹ * F z) * (E11 * Vmatᴴ) * ((F z)ᴴ * ((F z)ᴴ)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = E11 * Vmatᴴ := by
            rw [isInSU101_inv_mul_self hSU, isInSU101_conjTranspose_mul_inv hSU,
              Matrix.one_mul, Matrix.mul_one]
    rw [hL, hR] at hc
    have hc00 := congrArg (· 0 0) hc
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.zero_apply, E11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero, zero_mul, one_mul] at hc00
    exact hc00
  have hXzzb : Vmat * matEp + matEp * Umatᴴ + (wDzBarR σ z) • matEp =
      ((Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ)) • Matrix.of ![![1, 0], ![0, 0]] := by
    have hev : XZ x =ᶠ[nhds z] fun w ↦ (Real.exp (σ w) : ℂ) • (F w * matEp * (F w)ᴴ) :=
      Filter.eventually_of_mem (hF.1.mem_nhds hz) fun w hw ↦
        (XZ_eq_of_isAdaptedHermitianFrameOn hx hF hw).1
    have hd : wDzBar (XZ x) z =
        wDzBar (fun w ↦ (Real.exp (σ w) : ℂ) • (F w * matEp * (F w)ᴴ)) z := by
      rw [wDzBar_def, wDzBar_def]
      exact congrArg (fun φ : ℂ →L⋆[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦ φ 1)
        (Filter.EventuallyEq.conjWirtingerDeriv_eq hev)
    have hexp_d : DifferentiableAt ℝ (fun w ↦ (Real.exp (σ w) : ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z hσd.exp
    have hFep : DifferentiableAt ℝ (fun w ↦ F w * matEp) z :=
      differentiableAt_matrix_mul hFd (differentiableAt_const matEp)
    have hFmat : DifferentiableAt ℝ (fun w ↦ F w * matEp * (F w)ᴴ) z :=
      differentiableAt_matrix_mul hFep hFcd
    rw [wDzBar_smul hexp_d hFmat, wDzBar_ofReal_exp σ hσd,
      wDzBar_matrix_mul hFep hFcd, wDzBar_matrix_mul hFd (differentiableAt_const matEp),
      wDzBar_const, Matrix.mul_zero, add_zero, wDzBar_matrix_conjTranspose F hFd,
      hV_mul, hU_mul, Matrix.conjTranspose_mul] at hd
    have hgw := (gaussWeingarten_hermitian hx hz).2.1
    rw [hgw] at hd
    have hcancel := congrArg
      (fun M ↦ ((Real.exp (-σ z) : ℂ) • ((F z)⁻¹ * M * ((F z)ᴴ)⁻¹))) hd
    have hexp_inv : (Real.exp (-σ z) : ℂ) * (Real.exp (σ z) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    have hexp2_mul : (Real.exp (-σ z) : ℂ) * Complex.exp (2 * (σ z : ℂ)) =
        (Real.exp (σ z) : ℂ) := by
      rw [show (2 * (σ z : ℂ)) = ((2 * σ z : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, ← Real.exp_add]
      congr 1; ring_nf
    have hL : (Real.exp (-σ z) : ℂ) • ((F z)⁻¹ *
        (((2 : ℂ)⁻¹ * Complex.exp (2 * (σ z : ℂ)) * (meanCurv x σ z : ℂ)) • matP) *
        ((F z)ᴴ)⁻¹) =
        ((Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ)) • Matrix.of ![![1, 0], ![0, 0]] := by
      have hmat : (F z)⁻¹ * matP * ((F z)ᴴ)⁻¹ = matP := by
        calc (F z)⁻¹ * matP * ((F z)ᴴ)⁻¹
            = (F z)⁻¹ * (F z * matP * (F z)ᴴ) * ((F z)ᴴ)⁻¹ := by rw [isInSU101_conj_matP hSU]
          _ = ((F z)⁻¹ * F z) * matP * ((F z)ᴴ * ((F z)ᴴ)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = matP := by
              rw [isInSU101_inv_mul_self hSU, isInSU101_conjTranspose_mul_inv hSU,
                Matrix.one_mul, Matrix.mul_one]
      have hP2 : matP = (2 : ℂ) • Matrix.of ![![1, 0], ![0, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matP_apply]
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hmat, hP2, smul_smul]
      congr 1
      linear_combination (meanCurv x σ z : ℂ) * hexp2_mul
    have hR : (Real.exp (-σ z) : ℂ) • ((F z)⁻¹ *
        ((Real.exp (σ z) : ℂ) • (F z * Vmat * matEp * (F z)ᴴ +
          F z * matEp * (Umatᴴ * (F z)ᴴ)) +
          ((Real.exp (σ z) : ℂ) * wDzBarR σ z) • (F z * matEp * (F z)ᴴ)) *
        ((F z)ᴴ)⁻¹) =
        Vmat * matEp + matEp * Umatᴴ + (wDzBarR σ z) • matEp := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul, hexp_inv, one_smul]
      have h1 : (F z)⁻¹ * (F z * Vmat * matEp * (F z)ᴴ) * ((F z)ᴴ)⁻¹ = Vmat * matEp := by
        calc (F z)⁻¹ * (F z * Vmat * matEp * (F z)ᴴ) * ((F z)ᴴ)⁻¹
            = ((F z)⁻¹ * F z) * (Vmat * matEp) * ((F z)ᴴ * ((F z)ᴴ)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = Vmat * matEp := by
              rw [isInSU101_inv_mul_self hSU, isInSU101_conjTranspose_mul_inv hSU,
                Matrix.one_mul, Matrix.mul_one]
      have h2 : (F z)⁻¹ * (F z * matEp * (Umatᴴ * (F z)ᴴ)) * ((F z)ᴴ)⁻¹ = matEp * Umatᴴ := by
        calc (F z)⁻¹ * (F z * matEp * (Umatᴴ * (F z)ᴴ)) * ((F z)ᴴ)⁻¹
            = ((F z)⁻¹ * F z) * (matEp * Umatᴴ) * ((F z)ᴴ * ((F z)ᴴ)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = matEp * Umatᴴ := by
              rw [isInSU101_inv_mul_self hSU, isInSU101_conjTranspose_mul_inv hSU,
                Matrix.one_mul, Matrix.mul_one]
      have h3 : (F z)⁻¹ * (F z * matEp * (F z)ᴴ) * ((F z)ᴴ)⁻¹ = matEp := by
        calc (F z)⁻¹ * (F z * matEp * (F z)ᴴ) * ((F z)ᴴ)⁻¹
            = ((F z)⁻¹ * F z) * matEp * ((F z)ᴴ * ((F z)ᴴ)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = matEp := by
              rw [isInSU101_inv_mul_self hSU, isInSU101_conjTranspose_mul_inv hSU,
                Matrix.one_mul, Matrix.mul_one]
      rw [h1, h2, h3, ← mul_assoc, hexp_inv, one_mul]
    rw [hL, hR] at hcancel
    exact hcancel.symm
  have hU01 : Umat 0 1 = (Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ) := by
    have h00 := congrArg (· 0 0) hXzzb
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.smul_apply, matEp_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, smul_eq_mul] at h00
    have hs := congrArg star h00
    rw [star_star] at hs
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal] at hs
    exact hs
  have hV00 : Vmat 0 0 = -wDzBarR σ z / 2 := by
    have h01 := congrArg (· 0 1) hXzzb
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.smul_apply, matEp_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, smul_eq_mul] at h01
    have hu11_star : star (Umat 1 1) = Vmat 0 0 := by
      have h1 := congrArg star hUV_diag
      rw [star_add, star_star, star_zero] at h1
      have h2 : Umat 1 1 = -Umat 0 0 := by linear_combination hU_trace
      rw [h2, star_neg]; linear_combination -h1
    rw [hu11_star] at h01
    linear_combination h01 / 2
  have hV11 : Vmat 1 1 = wDzBarR σ z / 2 := by linear_combination hV_trace - hV00
  have hU00 : Umat 0 0 = wDzR σ z / 2 := by
    have h1 := hUV_diag
    rw [hV00, show (-wDzBarR σ z / 2 : ℂ) = (-1 / 2 : ℂ) * wDzBarR σ z by ring,
      Complex.star_def, map_mul, show (starRingEnd ℂ) (-1 / 2 : ℂ) = -1 / 2 by
        simp [map_div₀, map_neg, map_ofNat], ← Complex.star_def, ← wDzR_eq_star_wDzBarR] at h1
    linear_combination h1
  have hU11 : Umat 1 1 = -wDzR σ z / 2 := by linear_combination hU_trace - hU00
  have hGz_mat : Umat * matPTilde + matPTilde * Vmatᴴ =
      (-(Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ)) • matEp +
        (-2 * (Real.exp (-σ z) : ℂ) * hopfCoeff x z) • matEm := by
    have hev : (fun w ↦ toHermMat (lightlikeGaussOfImmersion x w)) =ᶠ[nhds z]
        fun w ↦ F w * matPTilde * (F w)ᴴ :=
      Filter.eventually_of_mem (hF.1.mem_nhds hz) fun w hw ↦
        toHermMat_lightlikeGauss_eq_of_isAdaptedHermitianFrameOn hx hF hw
    have hd : wDz (fun w ↦ toHermMat (lightlikeGaussOfImmersion x w)) z =
        wDz (fun w ↦ F w * matPTilde * (F w)ᴴ) z := by
      rw [wDz_def, wDz_def]
      exact congrArg (fun φ : ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦ φ 1)
        (Filter.EventuallyEq.wirtingerDeriv_eq hev)
    have hFp : DifferentiableAt ℝ (fun w ↦ F w * matPTilde) z :=
      differentiableAt_matrix_mul hFd (differentiableAt_const matPTilde)
    rw [(gaussWeingarten_hermitian hx hz).2.2,
      (XZ_eq_of_isAdaptedHermitianFrameOn hx hF hz).1,
      (XZ_eq_of_isAdaptedHermitianFrameOn hx hF hz).2,
      wDz_matrix_mul hFp hFcd, wDz_matrix_mul hFd (differentiableAt_const matPTilde),
      wDz_const, Matrix.mul_zero, add_zero, wDz_matrix_conjTranspose F hFd,
      hU_mul, hV_mul, Matrix.conjTranspose_mul] at hd
    have hcancel := congrArg (fun M ↦ (F z)⁻¹ * M * ((F z)ᴴ)⁻¹) hd
    have hL : (F z)⁻¹ * ((-(meanCurv x σ z : ℂ)) •
          ((Real.exp (σ z) : ℂ) • (F z * matEp * (F z)ᴴ)) +
        (-2 * Complex.exp (-2 * (σ z : ℂ)) * hopfCoeff x z) •
          ((Real.exp (σ z) : ℂ) • (F z * matEm * (F z)ᴴ))) * ((F z)ᴴ)⁻¹ =
        (-(Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ)) • matEp +
          (-2 * (Real.exp (-σ z) : ℂ) * hopfCoeff x z) • matEm := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : (F z)⁻¹ * (F z * matEp * (F z)ᴴ) * ((F z)ᴴ)⁻¹ = matEp := by
        calc (F z)⁻¹ * (F z * matEp * (F z)ᴴ) * ((F z)ᴴ)⁻¹
            = ((F z)⁻¹ * F z) * matEp * ((F z)ᴴ * ((F z)ᴴ)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = matEp := by
              rw [isInSU101_inv_mul_self hSU, isInSU101_conjTranspose_mul_inv hSU,
                Matrix.one_mul, Matrix.mul_one]
      have h2 : (F z)⁻¹ * (F z * matEm * (F z)ᴴ) * ((F z)ᴴ)⁻¹ = matEm := by
        calc (F z)⁻¹ * (F z * matEm * (F z)ᴴ) * ((F z)ᴴ)⁻¹
            = ((F z)⁻¹ * F z) * matEm * ((F z)ᴴ * ((F z)ᴴ)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = matEm := by
              rw [isInSU101_inv_mul_self hSU, isInSU101_conjTranspose_mul_inv hSU,
                Matrix.one_mul, Matrix.mul_one]
      rw [h1, h2]
      have hexp_m : Complex.exp (-2 * (σ z : ℂ)) * (Real.exp (σ z) : ℂ) =
          (Real.exp (-σ z) : ℂ) := by
        rw [show (-2 * (σ z : ℂ)) = ((-2 * σ z : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 1; ring_nf
      have hc1 : (-(meanCurv x σ z : ℂ)) * (Real.exp (σ z) : ℂ) =
          -(Real.exp (σ z) : ℂ) * (meanCurv x σ z : ℂ) := by ring
      have hc2 : (-2 * Complex.exp (-2 * (σ z : ℂ)) * hopfCoeff x z) * (Real.exp (σ z) : ℂ) =
          -2 * (Real.exp (-σ z) : ℂ) * hopfCoeff x z := by
        linear_combination -2 * hopfCoeff x z * hexp_m
      rw [hc1, hc2]
    have hR : (F z)⁻¹ * (F z * Umat * matPTilde * (F z)ᴴ +
          F z * matPTilde * (Vmatᴴ * (F z)ᴴ)) * ((F z)ᴴ)⁻¹ =
        Umat * matPTilde + matPTilde * Vmatᴴ := by
      simp only [Matrix.add_mul, Matrix.mul_add]
      have h1 : (F z)⁻¹ * (F z * Umat * matPTilde * (F z)ᴴ) * ((F z)ᴴ)⁻¹ = Umat * matPTilde := by
        calc (F z)⁻¹ * (F z * Umat * matPTilde * (F z)ᴴ) * ((F z)ᴴ)⁻¹
            = ((F z)⁻¹ * F z) * (Umat * matPTilde) * ((F z)ᴴ * ((F z)ᴴ)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = Umat * matPTilde := by
              rw [isInSU101_inv_mul_self hSU, isInSU101_conjTranspose_mul_inv hSU,
                Matrix.one_mul, Matrix.mul_one]
      have h2 : (F z)⁻¹ * (F z * matPTilde * (Vmatᴴ * (F z)ᴴ)) * ((F z)ᴴ)⁻¹ =
          matPTilde * Vmatᴴ := by
        calc (F z)⁻¹ * (F z * matPTilde * (Vmatᴴ * (F z)ᴴ)) * ((F z)ᴴ)⁻¹
            = ((F z)⁻¹ * F z) * (matPTilde * Vmatᴴ) * ((F z)ᴴ * ((F z)ᴴ)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = matPTilde * Vmatᴴ := by
              rw [isInSU101_inv_mul_self hSU, isInSU101_conjTranspose_mul_inv hSU,
                Matrix.one_mul, Matrix.mul_one]
      rw [h1, h2]
    rw [hL, hR] at hcancel
    exact hcancel.symm
  have hV01 : Vmat 0 1 = 2 * (Real.exp (-σ z) : ℂ) * star (hopfCoeff x z) := by
    have h10 := congrArg (· 1 0) hGz_mat
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.smul_apply, matPTilde_apply, matEp_apply, matEm_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_mul, add_zero,
      zero_add, smul_eq_mul] at h10
    have hs := congrArg star (by linear_combination -h10 : star (Vmat 0 1) =
        2 * (Real.exp (-σ z) : ℂ) * hopfCoeff x z)
    rw [star_star, Complex.star_def, map_mul, map_mul, map_ofNat,
      Complex.conj_ofReal, ← Complex.star_def] at hs
    exact hs
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Umat, hU00, hU01, hU10, hU11]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Vmat, hV00, hV01, hV10, hV11]

end HermitianGW

/-! ### 4. Local Existence of Adapted `SU(1, 0, 1)` Frames on Star-Convex Open Sets -/

section LocalFrameExistence

/-- On any star-convex open set `U ⊆ ℂ`, every `C^2` oriented conformal immersion admits an
adapted `SU(1, 0, 1)` Hermitian frame `F : U → SU(1, 0, 1)`. -/
theorem exists_adaptedHermitianFrameOn_of_starConvex
    {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hx : IsOrientedConformalImmersionOn x σ U) (hs : StarConvex ℝ z₀ U) :
    ∃ F : ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsAdaptedHermitianFrameOn x σ F U := by
  obtain ⟨hx1, _⟩ := (isOrientedConformalImmersionOn_def x σ U).mp hx
  obtain ⟨hU, hx_cd, hσ_cd, _, _⟩ := (isConformalSpacelikeImmersionOn_def x σ U).mp hx1
  let f : ℂ → ℂ := fun w ↦ (x w 1 : ℂ) + I * (x w 2 : ℂ)
  have hf_diff : DifferentiableOn ℂ f U := fun w hw ↦ by
    have hdf := (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hw)
    have hfR : DifferentiableAt ℝ f w :=
      (Complex.ofRealCLM.differentiableAt.comp w (differentiableAt_pi.mp hdf 1)).add
        ((I • Complex.ofRealCLM).differentiableAt.comp w (differentiableAt_pi.mp hdf 2))
    have hcz : conjWirtingerDeriv f w 1 = 0 :=
      (isOrientedConformalImmersionOn_iff_conjWirtingerDeriv_eq_zero hx1).mp hx w hw
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hfR).mpr hcz
      ).differentiableWithinAt
  let φ : ℂ → ℂ := deriv f
  have hφ_eq : ∀ w ∈ U, φ w = (fderiv ℝ x w 1 1 : ℂ) + I * (fderiv ℝ x w 1 2 : ℂ) := fun w hw ↦ by
    have hdc : DifferentiableAt ℂ f w := (hf_diff w hw).differentiableAt (hU.mem_nhds hw)
    have hfderiv : fderiv ℝ f w 1 = (fderiv ℝ x w 1 1 : ℂ) + I * (fderiv ℝ x w 1 2 : ℂ) := by
      have hdf := (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hw)
      have hd1 : fderiv ℝ (fun q ↦ (x q 1 : ℂ)) w =
          Complex.ofRealCLM.comp (fderiv ℝ (fun q ↦ x q 1) w) :=
        (Complex.ofRealCLM.hasFDerivAt.comp w (differentiableAt_pi.mp hdf 1).hasFDerivAt).fderiv
      have hd2 : fderiv ℝ (fun q ↦ I * (x q 2 : ℂ)) w =
          (I • Complex.ofRealCLM).comp (fderiv ℝ (fun q ↦ x q 2) w) :=
        ((I • Complex.ofRealCLM).hasFDerivAt.comp w
          (differentiableAt_pi.mp hdf 2).hasFDerivAt).fderiv
      have hsum : fderiv ℝ f w =
          fderiv ℝ (fun q ↦ (x q 1 : ℂ)) w + fderiv ℝ (fun q ↦ I * (x q 2 : ℂ)) w :=
        fderiv_add (Complex.ofRealCLM.differentiableAt.comp w (differentiableAt_pi.mp hdf 1))
          ((I • Complex.ofRealCLM).differentiableAt.comp w (differentiableAt_pi.mp hdf 2))
      rw [hsum]
      simp only [add_apply, hd1, hd2, ContinuousLinearMap.comp_apply,
        smul_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        fderiv_pi_apply x hdf 1 1, fderiv_pi_apply x hdf 1 2]
    have hrestrict : fderiv ℝ f w = (fderiv ℂ f w).restrictScalars ℝ :=
      (hdc.hasFDerivAt.restrictScalars ℝ).fderiv
    have hcomp : fderiv ℝ f w 1 = fderiv ℂ f w 1 := by rw [hrestrict]; rfl
    have hd_eq : deriv f w = fderiv ℂ f w 1 := rfl
    rw [show φ w = deriv f w from rfl, hd_eq, ← hcomp, hfderiv]
  have hφ_diff : DifferentiableOn ℂ φ U := hf_diff.deriv hU
  have hφ_ne : ∀ w ∈ U, φ w ≠ 0 := fun w hw h0 ↦ by
    have hns := (XZ_eq_matrix_of_isOrientedConformal hx hw).2
    rw [← hφ_eq w hw, h0, Complex.normSq_zero] at hns
    exact (Real.exp_pos (2 * σ w)).ne' hns.symm
  have hφ_im0 : 0 ∉ φ '' U := by rintro ⟨w, hw, hw0⟩; exact hφ_ne w hw hw0
  have hlog_diff : DifferentiableOn ℂ (logDeriv φ) U := by
    change DifferentiableOn ℂ (fun w ↦ deriv φ w / φ w) U
    exact (hφ_diff.deriv hU).div hφ_diff hφ_ne
  have hex : Complex.IsExactOn (logDeriv φ) U :=
    TauCeti.Contour.isExactOn_of_starConvex hU hs hlog_diff
  obtain ⟨L, hL_diff, hL_exp⟩ :=
    TauCeti.Contour.exists_differentiableOn_eqOn_exp_comp_of_isExactOn
      hU hφ_diff hφ_im0 hex
  let α : ℂ → ℂ := fun w ↦ Complex.exp (L w / 2)
  have hα_cd : ContDiffOn ℝ 1 α U := by
    have hLC : ContDiffOn ℂ 1 (fun w ↦ L w / 2) U :=
      (hL_diff.div_const 2).contDiffOn hU
    exact (Complex.contDiff_exp.comp_contDiffOn hLC).restrict_scalars ℝ
  have hα_sq : ∀ w ∈ U, α w * α w = φ w := fun w hw ↦ by
    dsimp [α]; rw [← Complex.exp_add, add_halves]; exact hL_exp hw
  let a : ℂ → ℂ := fun w ↦ (Real.exp (-σ w / 2) : ℂ) * α w
  let b : ℂ → ℂ := fun w ↦
    2 * (Real.exp (-σ w) : ℂ) * wDzBarR (fun q ↦ x q 0) w * a w
  let F : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦
    Matrix.of ![![a w, b w], ![0, star (a w)]]
  have ha_cd : ContDiffOn ℝ 1 a U := by
    have hrexp : ContDiffOn ℝ 1 (fun w ↦ (Real.exp (-σ w / 2) : ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (Real.contDiff_exp.comp_contDiffOn ((hσ_cd.neg).div_const 2))
    exact hrexp.mul hα_cd
  have hb_cd : ContDiffOn ℝ 1 b U := by
    have hx0_cd : ContDiffOn ℝ 2 (fun q ↦ x q 0) U := contDiffOn_pi.mp hx_cd 0
    have hlzb_cd : ContDiffOn ℝ 1 (wDzBarR (fun q ↦ x q 0)) U :=
      contDiffOn_wDzBarR hU hx0_cd (by norm_num)
    have hrexp : ContDiffOn ℝ 1 (fun w ↦ (Real.exp (-σ w) : ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (Real.contDiff_exp.comp_contDiffOn hσ_cd.neg)
    exact (((contDiffOn_const.mul hrexp).mul hlzb_cd).mul ha_cd)
  have hF_cd : ContDiffOn ℝ 1 F U := by
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact ha_cd
    · exact hb_cd
    · exact contDiffOn_const
    · exact Complex.conjCLE.contDiff.comp_contDiffOn ha_cd
  have hF_su : ∀ w ∈ U, IsInSU101 (F w) := fun w hw ↦ by
    rw [isInSU101_iff_coords]
    refine ⟨rfl, rfl, ?_⟩
    have ha_norm : a w * star (a w) = 1 := by
      have hα_norm : α w * star (α w) = (Real.exp (σ w) : ℂ) := by
        have hsqn : Complex.normSq (α w) ^ 2 = Real.exp (2 * σ w) := by
          rw [sq, ← Complex.normSq_mul, hα_sq w hw, hφ_eq w hw,
            (XZ_eq_matrix_of_isOrientedConformal hx hw).2]
        have hrexp : Real.exp (σ w) ^ 2 = Real.exp (2 * σ w) := by
          rw [← Real.exp_nat_mul]; norm_cast
        have heq : Complex.normSq (α w) = Real.exp (σ w) := by
          nlinarith [Complex.normSq_nonneg (α w), Real.exp_pos (σ w)]
        rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, heq]
      dsimp [a]
      rw [map_mul, Complex.conj_ofReal]
      calc (Real.exp (-σ w / 2) : ℂ) * α w *
            ((Real.exp (-σ w / 2) : ℂ) * (starRingEnd ℂ) (α w))
          = ((Real.exp (-σ w / 2) : ℂ) * (Real.exp (-σ w / 2) : ℂ)) * (α w * star (α w)) := by
            rw [Complex.star_def]; ring
        _ = (Real.exp (-σ w) : ℂ) * (Real.exp (σ w) : ℂ) := by
            rw [hα_norm, ← Complex.ofReal_mul, ← Real.exp_add,
              show -σ w / 2 + -σ w / 2 = -σ w by ring]
        _ = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
              Complex.ofReal_one]
    exact ha_norm
  refine ⟨F, (isAdaptedHermitianFrameOn_iff_XZ hx1 hU hF_cd hF_su).mpr fun w hw ↦ ?_⟩
  have hXz := (XZ_eq_matrix_of_isOrientedConformal hx hw).1
  have hσ_mul : (Real.exp (σ w) : ℂ) * (Real.exp (-σ w / 2) : ℂ) ^ 2 = 1 := by
    rw [sq, ← Complex.ofReal_mul, ← Real.exp_add, show -σ w / 2 + -σ w / 2 = -σ w by ring,
      ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have ha_star : a w * star (a w) = 1 := ((isInSU101_iff_coords (F w)).mp (hF_su w hw)).2.2
  have hexp_inv : (Real.exp (σ w) : ℂ) * (Real.exp (-σ w) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hlz_eq : xZ x w 0 = wDzR (fun q ↦ x q 0) w := by
    have hdf := (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hw)
    rw [xZ_apply x hdf 0, wDzR_apply (fun q ↦ x q 0) (differentiableAt_pi.mp hdf 0),
      fderiv_pi_apply x hdf 1 0, fderiv_pi_apply x hdf Complex.I 0]
  have hFmat : F w * matEp * (F w)ᴴ =
      Matrix.of ![![a w * star (b w), a w * a w], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, F, matEp_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_mul,
        add_zero, zero_add, star_zero, star_star]
    rw [← Complex.star_def]
  rw [hXz, hFmat]
  ext i j
  fin_cases i <;> fin_cases j
  · dsimp
    dsimp [b]
    rw [map_mul, map_mul, map_mul, map_ofNat,
      Complex.conj_ofReal, ← Complex.star_def, ← wDzR_eq_star_wDzBarR, ← hlz_eq]
    calc 2 * xZ x w 0
        = 2 * xZ x w 0 * (((Real.exp (σ w) : ℂ) * (Real.exp (-σ w) : ℂ)) *
            (a w * star (a w))) := by rw [hexp_inv, ha_star, mul_one, mul_one]
      _ = (Real.exp (σ w) : ℂ) *
            (a w * (2 * (Real.exp (-σ w) : ℂ) * xZ x w 0 * star (a w))) := by
          ring
  · dsimp
    rw [← hφ_eq w hw]
    calc φ w
        = 1 * φ w := (one_mul _).symm
      _ = ((Real.exp (σ w) : ℂ) * (Real.exp (-σ w / 2) : ℂ) ^ 2) * (α w * α w) := by
          rw [hσ_mul, hα_sq w hw]
      _ = (Real.exp (σ w) : ℂ) * (a w * a w) := by dsimp [a]; ring
  · dsimp; simp
  · dsimp; simp

end LocalFrameExistence

end

end Papers.arxiv_2303_13677
