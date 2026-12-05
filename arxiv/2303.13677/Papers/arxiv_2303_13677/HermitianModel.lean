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
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Hermitian Matrix Model of Minkowski 4-Space and Isotropic 3-Space

Formalization of the `Herm(2)` matrix model of Minkowski 4-space and isotropic 3-space, the
double-cover Lorentz action of `SL(2, ℂ)`, the isotropy subgroup `SU(1, 0, 1)` and its Lie algebra
`su(1, 0, 1)`, the basis matrices `E₁, E₂, P, P̃`, and `SU(1, 0, 1)`-transitivity on spacelike
planes through the origin (`spinorI3.tex`, `arXiv:2303.13677`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_13677

open Complex Matrix PseudoEuclidean

/-! ### 1. Hermitian Matrix Identification `L⁴ ≅ Herm(2)` -/

/-- The `ℝ`-submodule of `2 × 2` complex Hermitian matrices. -/
def herm2Submodule : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | X.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul (IsSelfAdjoint.all c)

lemma herm2Submodule_def :
    (herm2Submodule : Set (Matrix (Fin 2) (Fin 2) ℂ)) = {X | X.IsHermitian} := by rfl

@[simp] lemma mem_herm2Submodule_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ herm2Submodule ↔ X.IsHermitian := Iff.rfl

/-- `ℝ`-linear map identifying Minkowski 4-space `Fin 4 → ℝ` with `2 × 2` Hermitian matrices. -/
def toHermMat : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := Matrix.of
    ![![(x 0 : ℂ) + x 3, (x 1 : ℂ) + I * x 2], ![(x 1 : ℂ) - I * x 2, (x 0 : ℂ) - x 3]]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

lemma toHermMat_def (x : Fin 4 → ℝ) : toHermMat x = Matrix.of
    ![![(x 0 : ℂ) + x 3, (x 1 : ℂ) + I * x 2], ![(x 1 : ℂ) - I * x 2, (x 0 : ℂ) - x 3]] := by rfl

@[simp] lemma toHermMat_apply_zero_zero (x : Fin 4 → ℝ) :
    toHermMat x 0 0 = (x 0 : ℂ) + x 3 := by rfl
@[simp] lemma toHermMat_apply_zero_one (x : Fin 4 → ℝ) :
    toHermMat x 0 1 = (x 1 : ℂ) + I * x 2 := by rfl
@[simp] lemma toHermMat_apply_one_zero (x : Fin 4 → ℝ) :
    toHermMat x 1 0 = (x 1 : ℂ) - I * x 2 := by rfl
@[simp] lemma toHermMat_apply_one_one (x : Fin 4 → ℝ) :
    toHermMat x 1 1 = (x 0 : ℂ) - x 3 := by rfl

/-- Every matrix in the image of `toHermMat` is Hermitian. -/
theorem isHermitian_toHermMat (x : Fin 4 → ℝ) : (toHermMat x).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal, sub_eq_add_neg]

/-- `ℝ`-linear map extracting Minkowski 4-coordinates from the Hermitian part of a `2 × 2`
complex matrix. -/
def ofHermMat : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun X := ![(X 0 0 + X 1 1).re / 2, (X 0 1 + X 1 0).re / 2,
    (X 0 1 - X 1 0).im / 2, (X 0 0 - X 1 1).re / 2]
  map_add' X Y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c X := by ext i; fin_cases i <;> simp <;> ring

lemma ofHermMat_def (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ofHermMat X = ![(X 0 0 + X 1 1).re / 2, (X 0 1 + X 1 0).re / 2,
      (X 0 1 - X 1 0).im / 2, (X 0 0 - X 1 1).re / 2] := by rfl

@[simp] lemma ofHermMat_apply_zero (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ofHermMat X 0 = (X 0 0 + X 1 1).re / 2 := by rfl
@[simp] lemma ofHermMat_apply_one (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ofHermMat X 1 = (X 0 1 + X 1 0).re / 2 := by rfl
@[simp] lemma ofHermMat_apply_two (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ofHermMat X 2 = (X 0 1 - X 1 0).im / 2 := by rfl
@[simp] lemma ofHermMat_apply_three (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ofHermMat X 3 = (X 0 0 - X 1 1).re / 2 := by rfl

@[simp] theorem ofHermMat_toHermMat (x : Fin 4 → ℝ) : ofHermMat (toHermMat x) = x := by
  ext i; fin_cases i <;> simp

/-- Injectivity of the Hermitian matrix embedding `toHermMat`. -/
theorem toHermMat_injective : Function.Injective toHermMat :=
  Function.LeftInverse.injective ofHermMat_toHermMat

/-- Taking conjugate transpose does not change the extracted Hermitian coordinates `ofHermMat`. -/
theorem ofHermMat_conjTranspose (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ofHermMat Xᴴ = ofHermMat X := by
  ext i; fin_cases i <;> simp [Complex.conj_re, Complex.conj_im] <;> ring

/-- Every Hermitian `2 × 2` matrix is recovered by `toHermMat (ofHermMat X)`. -/
theorem toHermMat_ofHermMat_of_isHermitian {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.IsHermitian) : toHermMat (ofHermMat X) = X := by
  have him0 : ∀ i, (X i i).im = 0 := fun i ↦ by
    have h := congrArg Complex.im (hX.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  have hre : (X 1 0).re = (X 0 1).re := by
    simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re (hX.apply 0 1)
  have him : -(X 1 0).im = (X 0 1).im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im (hX.apply 0 1)
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [him0 0, him0 1, hre] <;> linarith [him]

/-- A `2 × 2` complex matrix is Hermitian if and only if it lies in the range of `toHermMat`. -/
theorem isHermitian_iff_exists_toHermMat (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X.IsHermitian ↔ ∃ x : Fin 4 → ℝ, toHermMat x = X :=
  ⟨fun hX ↦ ⟨ofHermMat X, toHermMat_ofHermMat_of_isHermitian hX⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ isHermitian_toHermMat x⟩

/-- `ℝ`-linear equivalence `Fin 4 → ℝ ≃ₗ[ℝ] herm2Submodule`. -/
def toHerm : (Fin 4 → ℝ) ≃ₗ[ℝ] herm2Submodule where
  toFun x := ⟨toHermMat x, isHermitian_toHermMat x⟩
  invFun X := ofHermMat X.1
  left_inv := ofHermMat_toHermMat
  right_inv X := Subtype.ext (toHermMat_ofHermMat_of_isHermitian X.2)
  map_add' x y := Subtype.ext (toHermMat.map_add x y)
  map_smul' c x := Subtype.ext (toHermMat.map_smul c x)

@[simp] lemma coe_toHerm_apply (x : Fin 4 → ℝ) :
    ((toHerm x : herm2Submodule) : Matrix (Fin 2) (Fin 2) ℂ) = toHermMat x := by rfl
@[simp] lemma toHerm_symm_apply (X : herm2Submodule) : toHerm.symm X = ofHermMat X.1 := by rfl

/-- Complexified `ℂ`-linear equivalence `Fin 4 → ℂ ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ`. -/
def toHermC : (Fin 4 → ℂ) ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun z := Matrix.of ![![z 0 + z 3, z 1 + I * z 2], ![z 1 - I * z 2, z 0 - z 3]]
  invFun X := ![(X 0 0 + X 1 1) / 2, (X 0 1 + X 1 0) / 2,
    -(I * (X 0 1 - X 1 0)) / 2, (X 0 0 - X 1 1) / 2]
  left_inv z := by ext i; fin_cases i <;> simp; linear_combination -(z 2) * I_sq
  right_inv X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · ring
    · linear_combination (X 1 0 / 2 - X 0 1 / 2) * I_sq
    · linear_combination (X 0 1 / 2 - X 1 0 / 2) * I_sq
    · ring
  map_add' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c u := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp] lemma toHermC_apply_zero_zero (z : Fin 4 → ℂ) : toHermC z 0 0 = z 0 + z 3 := by rfl
@[simp] lemma toHermC_apply_zero_one (z : Fin 4 → ℂ) : toHermC z 0 1 = z 1 + I * z 2 := by rfl
@[simp] lemma toHermC_apply_one_zero (z : Fin 4 → ℂ) : toHermC z 1 0 = z 1 - I * z 2 := by rfl
@[simp] lemma toHermC_apply_one_one (z : Fin 4 → ℂ) : toHermC z 1 1 = z 0 - z 3 := by rfl
lemma toHermC_symm_def (X : Matrix (Fin 2) (Fin 2) ℂ) :
    toHermC.symm X = ![(X 0 0 + X 1 1) / 2, (X 0 1 + X 1 0) / 2,
      -(I * (X 0 1 - X 1 0)) / 2, (X 0 0 - X 1 1) / 2] := by rfl

@[simp] theorem toHermC_ofReal (x : Fin 4 → ℝ) :
    toHermC (fun i ↦ (x i : ℂ)) = toHermMat x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Conjugate transpose corresponds under `toHermC` to entrywise complex conjugation. -/
theorem toHermC_conjTranspose (z : Fin 4 → ℂ) :
    (toHermC z)ᴴ = toHermC (fun i ↦ star (z i)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

/-- Determinant identity `det (toHermMat x) = -⟨x, x⟩`. -/
theorem det_toHermMat (x : Fin 4 → ℝ) :
    (toHermMat x).det = -(minkowskiInner x x : ℂ) := by
  rw [Matrix.det_fin_two, minkowskiInner_apply]
  simp only [toHermMat_apply_zero_zero, toHermMat_apply_zero_one, toHermMat_apply_one_zero,
    toHermMat_apply_one_one, ofReal_add, ofReal_neg, ofReal_mul]
  linear_combination (x 2 : ℂ) ^ 2 * I_sq

/-- Complexified determinant identity for `toHermC`. -/
theorem det_toHermC (z : Fin 4 → ℂ) :
    (toHermC z).det = -(-z 0 * z 0 + z 1 * z 1 + z 2 * z 2 + z 3 * z 3) := by
  rw [Matrix.det_fin_two]
  simp only [toHermC_apply_zero_zero, toHermC_apply_zero_one, toHermC_apply_one_zero,
    toHermC_apply_one_one]
  linear_combination (z 2) ^ 2 * I_sq

/-- Bilinear Minkowski pairing via trace against the adjugate Hermitian matrix. -/
theorem trace_toHermMat_mul_adjugate (x y : Fin 4 → ℝ) :
    (toHermMat x * (toHermMat y).adjugate).trace = -2 * (minkowskiInner x y : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, toHermMat_apply_zero_zero, toHermMat_apply_zero_one,
    toHermMat_apply_one_zero, toHermMat_apply_one_one, minkowskiInner_apply, ofReal_add,
    ofReal_neg, ofReal_mul]
  linear_combination (2 : ℂ) * (x 2 : ℂ) * (y 2 : ℂ) * I_sq

/-- Complexified bilinear pairing via trace against the adjugate matrix. -/
theorem trace_toHermC_mul_adjugate (u v : Fin 4 → ℂ) :
    (toHermC u * (toHermC v).adjugate).trace =
      -2 * (-u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, toHermC_apply_zero_zero, toHermC_apply_zero_one,
    toHermC_apply_one_zero, toHermC_apply_one_one]
  linear_combination (2 : ℂ) * u 2 * v 2 * I_sq

/-- Determinant polarization identity recovering `minkowskiInner x y`. -/
theorem minkowskiInner_eq_herm_polarization (x y : Fin 4 → ℝ) :
    (minkowskiInner x y : ℂ) =
      ((toHermMat x).det + (toHermMat y).det - (toHermMat (x + y)).det) / 2 := by
  rw [det_toHermMat, det_toHermMat, det_toHermMat]
  simp only [minkowskiInner_apply, Pi.add_apply, ofReal_add, ofReal_neg, ofReal_mul]; ring

/-! ### 2. Isotropic 3-Space `I³` in the Hermitian Model -/

/-- Orthogonality to `![1, 0, 0, 1]` means `x 0 = x 3`. -/
theorem minkowskiInner_pointI_eq_zero_iff (x : Fin 4 → ℝ) :
    minkowskiInner x ![1, 0, 0, 1] = 0 ↔ x 0 = x 3 := by
  rw [minkowskiInner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_one, mul_zero, add_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Membership in isotropic 3-space is vanishing of the bottom-right Hermitian matrix entry. -/
theorem mem_isotropicHerm_iff (x : Fin 4 → ℝ) :
    minkowskiInner x ![1, 0, 0, 1] = 0 ↔ (toHermMat x) 1 1 = 0 := by
  rw [minkowskiInner_pointI_eq_zero_iff, toHermMat_apply_one_one, sub_eq_zero]
  exact Complex.ofReal_inj.symm

/-- Explicit coordinate form of `toHermMat x` for `x` orthogonal to `![1, 0, 0, 1]`. -/
theorem toHermMat_isotropic_eq {x : Fin 4 → ℝ} (hx : minkowskiInner x ![1, 0, 0, 1] = 0) :
    toHermMat x = Matrix.of
      ![![(2 * x 0 : ℂ), (x 1 : ℂ) + I * x 2], ![(x 1 : ℂ) - I * x 2, 0]] := by
  have hx03 : x 0 = x 3 := (minkowskiInner_pointI_eq_zero_iff x).mp hx
  ext i j; fin_cases i <;> fin_cases j <;> simp [hx03]; ring

/-- Hermitian matrices with vanishing `(1, 1)` entry are precisely those of the isotropic form. -/
theorem isHermitian_entry11_zero_iff {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    X 1 1 = 0 ↔ ∃ l x₁ x₂ : ℝ,
      X = Matrix.of ![![(2 * l : ℂ), (x₁ : ℂ) + I * x₂], ![(x₁ : ℂ) - I * x₂, 0]] := by
  constructor
  · intro h11; obtain ⟨x, rfl⟩ := (isHermitian_iff_exists_toHermMat X).mp hX
    exact ⟨x 0, x 1, x 2, toHermMat_isotropic_eq ((mem_isotropicHerm_iff x).mpr h11)⟩
  · rintro ⟨l, x₁, x₂, rfl⟩; rfl

/-! ### 3. `SL(2, ℂ)` Action and Double Cover of `SO(3, 1)` -/

/-- The congruence action of `SL(2, ℂ)` on `2 × 2` matrices: `F • X = F X F^*`. -/
def sl2Act (F : SpecialLinearGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := F.1 * X * F.1ᴴ

lemma sl2Act_def (F : SpecialLinearGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2Act F X = F.1 * X * F.1ᴴ := by rfl

@[simp] theorem sl2Act_one (X : Matrix (Fin 2) (Fin 2) ℂ) : sl2Act 1 X = X := by simp [sl2Act_def]

/-- Congruence action `sl2Act` is a left action of `SL(2, ℂ)`. -/
theorem sl2Act_mul (F G : SpecialLinearGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2Act (F * G) X = sl2Act F (sl2Act G X) := by
  simp only [sl2Act_def, SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Negating `F ∈ SL(2, ℂ)` gives the same congruence action. -/
theorem sl2Act_neg (F : SpecialLinearGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2Act (-F) X = sl2Act F X := by simp [sl2Act_def]

theorem sl2Act_add (F : SpecialLinearGroup (Fin 2) ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2Act F (X + Y) = sl2Act F X + sl2Act F Y := by simp [sl2Act_def, mul_add, add_mul]

theorem sl2Act_smul_real (F : SpecialLinearGroup (Fin 2) ℂ) (c : ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : sl2Act F (c • X) = c • sl2Act F X := by
  rw [sl2Act_def, Matrix.mul_smul, Matrix.smul_mul, sl2Act_def]

/-- Congruence by `SL(2, ℂ)` preserves Hermiticity. -/
theorem isHermitian_sl2Act (F : SpecialLinearGroup (Fin 2) ℂ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) : (sl2Act F X).IsHermitian := by
  rw [sl2Act_def]; exact Matrix.isHermitian_mul_mul_conjTranspose F.1 hX

/-- Congruence by `SL(2, ℂ)` preserves matrix determinants. -/
theorem det_sl2Act (F : SpecialLinearGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (sl2Act F X).det = X.det := by
  rw [sl2Act_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, F.det_coe, star_one,
    one_mul, mul_one]

/-- Induced `ℝ`-linear automorphism on Minkowski 4-space from `SL(2, ℂ)`. -/
def sl2LorentzEquiv : SpecialLinearGroup (Fin 2) ℂ →* ((Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) where
  toFun F :=
    { toFun := fun x ↦ ofHermMat (sl2Act F (toHermMat x))
      invFun := fun x ↦ ofHermMat (sl2Act F⁻¹ (toHermMat x))
      left_inv := fun x ↦ by
        dsimp
        rw [toHermMat_ofHermMat_of_isHermitian (isHermitian_sl2Act F (isHermitian_toHermMat x)),
          ← sl2Act_mul, inv_mul_cancel, sl2Act_one, ofHermMat_toHermMat]
      right_inv := fun x ↦ by
        dsimp
        rw [toHermMat_ofHermMat_of_isHermitian (isHermitian_sl2Act F⁻¹ (isHermitian_toHermMat x)),
          ← sl2Act_mul, mul_inv_cancel, sl2Act_one, ofHermMat_toHermMat]
      map_add' := fun x y ↦ by simp only [toHermMat.map_add, sl2Act_add, ofHermMat.map_add]
      map_smul' := fun c x ↦ by
        simp only [toHermMat.map_smul, sl2Act_smul_real, ofHermMat.map_smul, RingHom.id_apply] }
  map_one' := by ext x i; simp [sl2Act_one]
  map_mul' F G := by
    ext x i
    change ofHermMat (sl2Act (F * G) (toHermMat x)) i =
      ofHermMat (sl2Act F (toHermMat (ofHermMat (sl2Act G (toHermMat x))))) i
    rw [toHermMat_ofHermMat_of_isHermitian (isHermitian_sl2Act G (isHermitian_toHermMat x)),
      sl2Act_mul]

@[simp] theorem sl2LorentzEquiv_apply (F : SpecialLinearGroup (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    sl2LorentzEquiv F x = ofHermMat (sl2Act F (toHermMat x)) := by rfl

theorem toHermMat_sl2LorentzEquiv (F : SpecialLinearGroup (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    toHermMat (sl2LorentzEquiv F x) = sl2Act F (toHermMat x) :=
  toHermMat_ofHermMat_of_isHermitian (isHermitian_sl2Act F (isHermitian_toHermMat x))

theorem sl2LorentzEquiv_neg (F : SpecialLinearGroup (Fin 2) ℂ) :
    sl2LorentzEquiv (-F) = sl2LorentzEquiv F := by ext x i; simp [sl2Act_neg]

/-- Every element of `SL(2, ℂ)` preserves the Minkowski inner product on `Fin 4 → ℝ`. -/
theorem minkowskiInner_sl2LorentzEquiv (F : SpecialLinearGroup (Fin 2) ℂ) (x y : Fin 4 → ℝ) :
    minkowskiInner (sl2LorentzEquiv F x) (sl2LorentzEquiv F y) = minkowskiInner x y := by
  apply Complex.ofReal_injective
  rw [minkowskiInner_eq_herm_polarization, minkowskiInner_eq_herm_polarization,
    ← (sl2LorentzEquiv F).map_add x y, toHermMat_sl2LorentzEquiv, toHermMat_sl2LorentzEquiv,
    toHermMat_sl2LorentzEquiv, det_sl2Act, det_sl2Act, det_sl2Act]

private lemma minkowskiBilin_apply (x y : Fin 4 → ℝ) :
    minkowskiBilin x y = minkowskiInner x y := by
  rw [minkowskiBilin_def, signedBilinForm_apply, ← signedInner_apply, ← minkowskiInner_def]

private lemma det_sl2LorentzEquiv_mul_self (G : SpecialLinearGroup (Fin 2) ℂ) :
    LinearEquiv.det (sl2LorentzEquiv (G * G)) = 1 := by
  have hisom : TauCeti.BilinForm.IsIsometry minkowskiBilin
      ((sl2LorentzEquiv G : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) :=
    TauCeti.BilinForm.isIsometry_iff.mpr fun x y ↦ by
      rw [minkowskiBilin_apply, minkowskiBilin_apply]; exact minkowskiInner_sl2LorentzEquiv G x y
  have hnd : (LinearMap.BilinForm.toMatrix (Pi.basisFun ℝ (Fin 4)) minkowskiBilin).det ∈
      nonZeroDivisors ℝ := mem_nonZeroDivisors_of_ne_zero
    ((LinearMap.separatingLeft_iff_det_ne_zero _).mp nondegenerate_minkowskiBilin.1)
  have hsq : (LinearEquiv.det (sl2LorentzEquiv G) : ℝ) ^ 2 = 1 := by
    simpa using hisom.det_sq_eq_one (Pi.basisFun ℝ (Fin 4)) hnd
  ext; rw [map_mul, map_mul, Units.val_mul, ← sq, hsq, Units.val_one]

private def slUpper (z : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, z], ![0, 1]], by simp [Matrix.det_fin_two]⟩
private def slLower (z : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, 0], ![z, 1]], by simp [Matrix.det_fin_two]⟩
private def slDiag (a : ℂ) (ha : a ≠ 0) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![a, 0], ![0, a⁻¹]], by simp [Matrix.det_fin_two, ha]⟩

private lemma sl2_eq_mul {A B C : SpecialLinearGroup (Fin 2) ℂ}
    (h : ∀ i j, A.1 i j = B.1 i 0 * C.1 0 j + B.1 i 1 * C.1 1 j) : A = B * C := by
  ext i j; rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; exact h i j

/-- Every element of `SL(2, ℂ)` induces a determinant-one Lorentz transformation. -/
theorem det_sl2LorentzEquiv (F : SpecialLinearGroup (Fin 2) ℂ) :
    LinearEquiv.det (sl2LorentzEquiv F) = 1 := by
  have hU : ∀ z, LinearEquiv.det (sl2LorentzEquiv (slUpper z)) = 1 := fun z ↦ by
    rw [show slUpper z = slUpper (z / 2) * slUpper (z / 2) from sl2_eq_mul fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [slUpper], det_sl2LorentzEquiv_mul_self]
  have hL : ∀ z, LinearEquiv.det (sl2LorentzEquiv (slLower z)) = 1 := fun z ↦ by
    rw [show slLower z = slLower (z / 2) * slLower (z / 2) from sl2_eq_mul fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [slLower], det_sl2LorentzEquiv_mul_self]
  have hD : ∀ {a} (ha : a ≠ 0), LinearEquiv.det (sl2LorentzEquiv (slDiag a ha)) = 1 :=
    fun {a} ha ↦ by
    let w := Complex.exp (Complex.log a / 2); have hw := Complex.exp_ne_zero (Complex.log a / 2)
    have hw2 : w * w = a := by dsimp [w]; rw [← Complex.exp_add, add_halves, Complex.exp_log ha]
    rw [show slDiag a ha = slDiag w hw * slDiag w hw from sl2_eq_mul fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [slDiag, hw2, ← mul_inv], det_sl2LorentzEquiv_mul_self]
  have hTop : ∀ (G : SpecialLinearGroup (Fin 2) ℂ), G.1 0 0 ≠ 0 →
      LinearEquiv.det (sl2LorentzEquiv G) = 1 := fun G h00 ↦ by
    have hdet := G.det_coe; rw [Matrix.det_fin_two] at hdet
    let M : SpecialLinearGroup (Fin 2) ℂ :=
      ⟨Matrix.of ![![G.1 0 0, G.1 0 1], ![0, (G.1 0 0)⁻¹]], by simp [Matrix.det_fin_two, h00]⟩
    have hM : M = slDiag (G.1 0 0) h00 * slUpper (G.1 0 1 / G.1 0 0) := sl2_eq_mul fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [M, slDiag, slUpper, mul_div_cancel₀ _ h00]
    have hG : G = slLower (G.1 1 0 / G.1 0 0) * M := sl2_eq_mul fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simp [M, slLower]
      · simp [M, slLower]
      · have h10 : G.1 1 0 = (G.1 1 0 / G.1 0 0) * G.1 0 0 := (div_mul_cancel₀ _ h00).symm
        simpa [M, slLower] using h10
      · have h11 : G.1 1 1 = (G.1 1 0 / G.1 0 0) * G.1 0 1 + (G.1 0 0)⁻¹ := by
          field_simp [h00]; linear_combination hdet
        simpa [M, slLower] using h11
    rw [hG, hM, map_mul, map_mul, map_mul, map_mul, hL, hD h00, hU, one_mul, one_mul]
  by_cases h00 : F.1 0 0 = 0
  · have hdet := F.det_coe; rw [Matrix.det_fin_two, h00, zero_mul, zero_sub] at hdet
    have hG00 : (slUpper 1 * F).1 0 0 ≠ 0 := by
      rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [slUpper, h00]; exact fun h ↦ by simp [h] at hdet
    have hu : slUpper (-1) * slUpper 1 = 1 :=
      (sl2_eq_mul fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [slUpper]).symm
    rw [show F = slUpper (-1) * (slUpper 1 * F) by rw [← mul_assoc, hu, one_mul],
      map_mul, map_mul, hU, hTop _ hG00, one_mul]
  · exact hTop F h00

/-- Every `SL(2, ℂ)` action preserves time orientation on `![1, 0, 0, 0]`. -/
theorem sl2LorentzEquiv_time_pos (F : SpecialLinearGroup (Fin 2) ℂ) :
    0 < (sl2LorentzEquiv F ![1, 0, 0, 0]) 0 := by
  have h1 : toHermMat ![1, 0, 0, 0] = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  simp only [sl2LorentzEquiv_apply, h1, sl2Act_def, Matrix.mul_one, ofHermMat_apply_zero]
  have hsum : (F.1 * F.1ᴴ) 0 0 + (F.1 * F.1ᴴ) 1 1 = ((Complex.normSq (F.1 0 0) +
      Complex.normSq (F.1 0 1) + Complex.normSq (F.1 1 0) + Complex.normSq (F.1 1 1) : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.normSq_eq_conj_mul_self, ofReal_add]; ring
  rw [hsum, Complex.ofReal_re]
  have hne : F.1 0 0 ≠ 0 ∨ F.1 0 1 ≠ 0 := by
    by_contra h; push Not at h
    have hd := F.det_coe; rw [Matrix.det_fin_two, h.1, h.2] at hd; norm_num at hd
  rcases hne with h0 | h1 <;> linarith [Complex.normSq_nonneg (F.1 0 0),
    Complex.normSq_nonneg (F.1 0 1), Complex.normSq_nonneg (F.1 1 0),
    Complex.normSq_nonneg (F.1 1 1), Complex.normSq_pos.mpr ‹_›]

/-- Group homomorphism `SL(2, ℂ) →* SO(3, 1)` into `minkowskiBilin.specialIsometryGroup`. -/
def sl2Lorentz : SpecialLinearGroup (Fin 2) ℂ →* minkowskiBilin.specialIsometryGroup where
  toFun F := ⟨sl2LorentzEquiv F, LinearMap.BilinForm.mem_specialIsometryGroup_iff.mpr
    ⟨LinearMap.BilinForm.mem_isometryGroup_iff.mpr fun x y ↦ by
      rw [minkowskiBilin_apply, minkowskiBilin_apply]; exact minkowskiInner_sl2LorentzEquiv F x y,
     det_sl2LorentzEquiv F⟩⟩
  map_one' := Subtype.ext (map_one sl2LorentzEquiv)
  map_mul' F G := Subtype.ext (sl2LorentzEquiv.map_mul F G)

/-- Group homomorphism `SL(2, ℂ) →* O(3, 1)` into `minkowskiBilin.isometryGroup`. -/
def sl2LorentzHom : SpecialLinearGroup (Fin 2) ℂ →* minkowskiBilin.isometryGroup :=
  (LinearMap.BilinForm.specialIsometryToIsometry minkowskiBilin).comp sl2Lorentz

@[simp] theorem coe_sl2Lorentz_apply (F : SpecialLinearGroup (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    (sl2Lorentz F : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x = sl2LorentzEquiv F x := by rfl

@[simp] theorem coe_sl2LorentzHom_apply (F : SpecialLinearGroup (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    (sl2LorentzHom F : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x = sl2LorentzEquiv F x := by
  simp [sl2LorentzHom]

theorem sl2Lorentz_neg (F : SpecialLinearGroup (Fin 2) ℂ) :
    sl2Lorentz (-F) = sl2Lorentz F := Subtype.ext (sl2LorentzEquiv_neg F)

theorem sl2LorentzHom_neg (F : SpecialLinearGroup (Fin 2) ℂ) :
    sl2LorentzHom (-F) = sl2LorentzHom F := by simp [sl2LorentzHom, sl2Lorentz_neg]

/-- The kernel of `sl2Lorentz : SL(2, ℂ) →* SO(3, 1)` is `{1, -1}`. -/
theorem sl2Lorentz_eq_one_iff (F : SpecialLinearGroup (Fin 2) ℂ) :
    sl2Lorentz F = 1 ↔ F = 1 ∨ F = -1 := by
  constructor
  · intro h
    have hact : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.IsHermitian → F.1 * X * F.1ᴴ = X := by
      intro X hX; obtain ⟨x, rfl⟩ := (isHermitian_iff_exists_toHermMat X).mp hX
      have hx := congrArg (fun f : minkowskiBilin.specialIsometryGroup ↦
        toHermMat ((f : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) x)) h
      rwa [coe_sl2Lorentz_apply, toHermMat_sl2LorentzEquiv, OneMemClass.coe_one,
        FunLike.coe_one_eq_id, id_eq] at hx
    have hI : F.1 * F.1ᴴ = 1 := by simpa using hact 1 Matrix.isHermitian_one
    have hFinv_mul : F⁻¹.1 * F.1 = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    have hFinv : F.1ᴴ = F⁻¹.1 := by
      rw [← one_mul F.1ᴴ, ← hFinv_mul, Matrix.mul_assoc, hI, mul_one]
    have hcomm : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.IsHermitian → F.1 * X = X * F.1 := fun X hX ↦ by
      have hX' := hact X hX; rw [hFinv] at hX'
      calc F.1 * X = (F.1 * X * F⁻¹.1) * F.1 := by
            rw [Matrix.mul_assoc (F.1 * X), hFinv_mul, mul_one]
        _ = X * F.1 := by rw [hX']
    have hc1 := hcomm (Matrix.of ![![(1 : ℂ), 0], ![0, 0]]) <|
      Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
    have hc2 := hcomm (Matrix.of ![![(0 : ℂ), 1], ![1, 0]]) <|
      Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
    have h01 : F.1 0 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using (congrArg (· 0 1) hc1).symm
    have h10 : F.1 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (· 1 0) hc1
    have h0011 : F.1 0 0 = F.1 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (· 0 1) hc2
    have hsq : F.1 0 0 ^ 2 = 1 := by
      have hd := F.det_coe; rw [Matrix.det_fin_two, h01, h10, ← h0011] at hd; linear_combination hd
    rcases sq_eq_one_iff.mp hsq with ha | ha <;>
      [left; right] <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [ha, h01, h10, ← h0011]
  · rintro (rfl | rfl) <;> [exact map_one sl2Lorentz; rw [sl2Lorentz_neg, map_one]]

/-- `sl2Lorentz` is a two-to-one double cover: `sl2Lorentz F = sl2Lorentz G ↔ F = ±G`. -/
theorem sl2Lorentz_eq_iff (F G : SpecialLinearGroup (Fin 2) ℂ) :
    sl2Lorentz F = sl2Lorentz G ↔ F = G ∨ F = -G := by
  rw [show (sl2Lorentz F = sl2Lorentz G ↔ sl2Lorentz (G⁻¹ * F) = 1) by
    rw [map_mul, map_inv, mul_eq_one_iff_eq_inv, _root_.inv_inj, eq_comm], sl2Lorentz_eq_one_iff]
  refine ⟨?_, by rintro (rfl | rfl) <;> simp⟩
  rintro (h | h) <;> [left; right] <;> simpa using congrArg (G * ·) h

/-! ### 4. The Subgroup `SU(1, 0, 1)`, Lie Algebra `su(1, 0, 1)`, and `cor:conj` -/

/-- The subgroup `SU(1, 0, 1)` of `SL(2, ℂ)` stabilizing `diag(1, 0)` under `F X F^*`. -/
def SU101 : Subgroup (SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {F | F.1 * Matrix.of ![![1, 0], ![0, 0]] * F.1ᴴ = Matrix.of ![![1, 0], ![0, 0]]}
  one_mem' := by simp
  mul_mem' {F G} hF hG := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul] at hF hG ⊢
    calc F.1 * G.1 * Matrix.of ![![1, 0], ![0, 0]] * (G.1ᴴ * F.1ᴴ)
        = F.1 * (G.1 * Matrix.of ![![1, 0], ![0, 0]] * G.1ᴴ) * F.1ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.of ![![1, 0], ![0, 0]] := by rw [hG, hF]
  inv_mem' {F} hF := by
    simp only [Set.mem_ofPred_eq] at hF ⊢
    have hL : F⁻¹.1 * F.1 = 1 := by rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
    have hR : F.1ᴴ * F⁻¹.1ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
    calc F⁻¹.1 * Matrix.of ![![1, 0], ![0, 0]] * F⁻¹.1ᴴ
        = (F⁻¹.1 * F.1) * Matrix.of ![![1, 0], ![0, 0]] * (F.1ᴴ * F⁻¹.1ᴴ) := by
          conv_lhs => rw [← hF]
          simp only [Matrix.mul_assoc]
      _ = Matrix.of ![![1, 0], ![0, 0]] := by rw [hL, hR, one_mul, mul_one]

lemma mem_SU101_def {F : SpecialLinearGroup (Fin 2) ℂ} : F ∈ SU101 ↔
    F.1 * Matrix.of ![![1, 0], ![0, 0]] * F.1ᴴ = Matrix.of ![![1, 0], ![0, 0]] := Iff.rfl

private def mkSU101SL (θ α β : ℝ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![Complex.exp (I * θ), (α : ℂ) + I * β], ![0, Complex.exp (-I * θ)]], by
    simp [Matrix.det_fin_two, ← Complex.exp_add]⟩

private lemma mkSU101SL_mem (θ α β : ℝ) : mkSU101SL θ α β ∈ SU101 := by
  rw [mem_SU101_def]
  have hstar : (starRingEnd ℂ) (Complex.exp (I * (θ : ℂ))) = Complex.exp (-I * (θ : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [mkSU101SL, Matrix.conjTranspose_apply, hstar, ← Complex.exp_add]

/-- Constructor for elements of `SU(1, 0, 1)` from `(θ, α, β) : ℝ³`. -/
def mkSU101 (θ α β : ℝ) : SU101 := ⟨mkSU101SL θ α β, mkSU101SL_mem θ α β⟩

lemma mkSU101_val (θ α β : ℝ) : (mkSU101 θ α β : SpecialLinearGroup (Fin 2) ℂ).1 =
    Matrix.of ![![Complex.exp (I * θ), (α : ℂ) + I * β], ![0, Complex.exp (-I * θ)]] := by rfl

@[simp] lemma coe_mkSU101_apply (θ α β : ℝ) (i j : Fin 2) :
    ((mkSU101 θ α β : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j = Matrix.of
      ![![Complex.exp (I * θ), (α : ℂ) + I * β], ![0, Complex.exp (-I * θ)]] i j := by rfl

/-- Explicit matrix formula for `F * toHermMat ![1, 0, 0, 1] * Fᴴ`. -/
theorem sl2Act_pointI_eq (F : SpecialLinearGroup (Fin 2) ℂ) :
    sl2Act F (toHermMat ![1, 0, 0, 1]) = Matrix.of
      ![![2 * (F.1 0 0 * star (F.1 0 0)), 2 * (F.1 0 0 * star (F.1 1 0))],
        ![2 * (F.1 1 0 * star (F.1 0 0)), 2 * (F.1 1 0 * star (F.1 1 0))]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2Act_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma exists_theta_of_mul_star_eq_one {a : ℂ} (ha : a * star a = 1) :
    ∃ θ : ℝ, Complex.exp (I * θ) = a := by
  have hsq : a.re ^ 2 + a.im ^ 2 = 1 := by
    have hns : Complex.normSq a = 1 := Complex.ofReal_injective <| by
      rw [Complex.normSq_eq_conj_mul_self, mul_comm, Complex.ofReal_one]; exact ha
    simpa [Complex.normSq_apply, sq] using hns
  let θ0 := Real.arccos a.re
  have hcos : Real.cos θ0 = a.re :=
    Real.cos_arccos (by nlinarith [sq_nonneg a.im]) (by nlinarith [sq_nonneg a.im])
  have hsin_abs : Real.sin θ0 = |a.im| := by
    have h1 := Real.cos_sq_add_sin_sq θ0; rw [hcos] at h1
    have hnn := Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg a.re, Real.arccos_le_pi a.re⟩
    rw [← Real.sqrt_sq hnn, show Real.sin θ0 ^ 2 = a.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  refine ⟨if 0 ≤ a.im then θ0 else -θ0, ?_⟩
  split_ifs with him
  · rw [mul_comm, Complex.exp_ofReal_mul_I, hcos, hsin_abs, abs_of_nonneg him, Complex.re_add_im]
  · rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, hcos, hsin_abs,
      abs_of_neg (not_le.mp him), neg_neg, Complex.re_add_im]

/-- Explicit upper-triangular parametrization of `SU(1, 0, 1)`. -/
theorem mem_SU101_iff {F : SpecialLinearGroup (Fin 2) ℂ} :
    F ∈ SU101 ↔ ∃ θ α β : ℝ, F.1 = Matrix.of
      ![![Complex.exp (I * θ), (α : ℂ) + I * β], ![0, Complex.exp (-I * θ)]] := by
  constructor
  · intro hF; rw [mem_SU101_def] at hF
    have h11 : F.1 1 0 * star (F.1 1 0) = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (· 1 1) hF
    have h00 : F.1 0 0 * star (F.1 0 0) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (· 0 0) hF
    have hc : F.1 1 0 = 0 := by
      rwa [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at h11
    obtain ⟨θ, hθ⟩ := exists_theta_of_mul_star_eq_one h00
    have hd : F.1 1 1 = Complex.exp (-I * θ) := by
      have hdet := F.det_coe; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero, ← hθ] at hdet
      have hm := congrArg (Complex.exp (-I * θ) * ·) hdet
      rwa [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul,
        mul_one, ← neg_mul] at hm
    refine ⟨θ, (F.1 0 1).re, (F.1 0 1).im, ?_⟩
    ext i j; fin_cases i <;> fin_cases j
    · exact hθ.symm
    · simp [mul_comm I, Complex.re_add_im]
    · exact hc
    · simpa [mul_comm] using hd
  · rintro ⟨θ, α, β, hF⟩
    rw [show F = (mkSU101 θ α β : SpecialLinearGroup (Fin 2) ℂ) from Subtype.ext hF]
    exact (mkSU101 θ α β).2

/-- `sl2LorentzEquiv F` fixes `![1, 0, 0, 1]` if and only if `F ∈ SU101`. -/
theorem sl2Lorentz_fixes_point_iff_mem_SU101 (F : SpecialLinearGroup (Fin 2) ℂ) :
    sl2LorentzEquiv F ![1, 0, 0, 1] = ![1, 0, 0, 1] ↔ F ∈ SU101 := by
  have h1 : toHermMat ![1, 0, 0, 1] = (2 : ℂ) • Matrix.of ![![(1 : ℂ), 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hinj : sl2LorentzEquiv F ![1, 0, 0, 1] = ![1, 0, 0, 1] ↔
      sl2Act F (toHermMat ![1, 0, 0, 1]) = toHermMat ![1, 0, 0, 1] :=
    ⟨fun h ↦ by simpa only [toHermMat_sl2LorentzEquiv] using congrArg toHermMat h,
     fun h ↦ toHermMat_injective (by simpa only [toHermMat_sl2LorentzEquiv] using h)⟩
  rw [hinj, mem_SU101_def, sl2Act_def, h1, Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨fun h ↦ by simpa [smul_smul] using congrArg ((2 : ℂ)⁻¹ • ·) h, fun h ↦ by rw [h]⟩

theorem sl2Lorentz_mem_SU101_fixes_point {F : SpecialLinearGroup (Fin 2) ℂ} (hF : F ∈ SU101) :
    (sl2Lorentz F : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) ![1, 0, 0, 1] = ![1, 0, 0, 1] :=
  (sl2Lorentz_fixes_point_iff_mem_SU101 F).mpr hF

theorem sl2Lorentz_preserves_isotropic_of_mem_SU101 {F : SpecialLinearGroup (Fin 2) ℂ}
    (hF : F ∈ SU101) {x : Fin 4 → ℝ} (hx : minkowskiInner x ![1, 0, 0, 1] = 0) :
    minkowskiInner (sl2LorentzEquiv F x) ![1, 0, 0, 1] = 0 := by
  rw [← (sl2Lorentz_fixes_point_iff_mem_SU101 F).mpr hF, minkowskiInner_sl2LorentzEquiv, hx]

/-- `sl2LorentzEquiv F` preserves the isotropic subspace iff `F` is upper-triangular. -/
theorem sl2LorentzEquiv_preserves_isotropic_iff {F : SpecialLinearGroup (Fin 2) ℂ} :
    (∀ x : Fin 4 → ℝ, minkowskiInner x ![1, 0, 0, 1] = 0 →
      minkowskiInner (sl2LorentzEquiv F x) ![1, 0, 0, 1] = 0) ↔ F.1 1 0 = 0 := by
  constructor
  · intro h
    have h1 := (mem_isotropicHerm_iff _).mp
      (h ![1, 0, 0, 1] ((minkowskiInner_pointI_eq_zero_iff _).mpr rfl))
    rw [toHermMat_sl2LorentzEquiv, sl2Act_pointI_eq] at h1
    simp only [Matrix.of_apply, Matrix.cons_val_one] at h1
    have hns : F.1 1 0 * star (F.1 1 0) = 0 := by
      simpa [mul_assoc] using congrArg ((2 : ℂ)⁻¹ * ·) h1
    rwa [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at hns
  · intro h10 x hx
    rw [mem_isotropicHerm_iff, toHermMat_sl2LorentzEquiv, sl2Act_def]
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10, (mem_isotropicHerm_iff x).mp hx]

/-- The Lie algebra `su(1, 0, 1)` as a real submodule of `2 × 2` complex matrices. -/
def su101 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {A | A.trace = 0 ∧
    A * Matrix.of ![![1, 0], ![0, 0]] + Matrix.of ![![1, 0], ![0, 0]] * Aᴴ = 0}
  zero_mem' := ⟨Matrix.trace_zero _ _, by simp⟩
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1],
    by rw [Matrix.conjTranspose_add, add_mul, mul_add, add_add_add_comm, hA.2, hB.2, add_zero]⟩
  smul_mem' c {A} hA := ⟨by simp [hA.1], by
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      hA.2, smul_zero]⟩

lemma mem_su101_def {A : Matrix (Fin 2) (Fin 2) ℂ} : A ∈ su101 ↔ A.trace = 0 ∧
    A * Matrix.of ![![1, 0], ![0, 0]] + Matrix.of ![![1, 0], ![0, 0]] * Aᴴ = 0 := Iff.rfl

/-- Explicit parametrization of the Lie algebra `su(1, 0, 1)`. -/
theorem mem_su101_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    A ∈ su101 ↔ ∃ (a : ℝ) (z : ℂ), A = Matrix.of ![![I * a, z], ![0, -I * a]] := by
  constructor
  · rintro ⟨htr, he⟩
    have h10 : A 1 0 = 0 := by
      have h := congrArg (· 1 0) he; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two] at h; simpa using h
    have h00 : A 0 0 + star (A 0 0) = 0 := by
      have h := congrArg (· 0 0) he; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two] at h; simpa using h
    have hre : (A 0 0).re = 0 := by have := congrArg Complex.re h00; simp at this; linarith
    have h00eq : A 0 0 = I * ((A 0 0).im : ℂ) := by apply Complex.ext <;> simp [hre]
    have h11eq : A 1 1 = -I * ((A 0 0).im : ℂ) := by
      rw [Matrix.trace_fin_two, h00eq] at htr; linear_combination htr
    refine ⟨(A 0 0).im, A 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> first | exact h00eq | rfl | exact h10 | exact h11eq
  · rintro ⟨a, z, rfl⟩
    have hstar : star (I * (a : ℂ)) = -I * (a : ℂ) := by simp [Complex.conj_ofReal]
    refine ⟨by rw [Matrix.trace_fin_two]; simp, ?_⟩
    ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [hstar]

/-- The Lie algebra `su(1, 0, 1)` is closed under the matrix commutator `[A, B] = A B - B A`. -/
theorem lieBracket_mem_su101 {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ su101) (hB : B ∈ su101) : A * B - B * A ∈ su101 := by
  obtain ⟨a, z, rfl⟩ := mem_su101_iff.mp hA; obtain ⟨b, w, rfl⟩ := mem_su101_iff.mp hB
  rw [mem_su101_iff]; refine ⟨0, 2 * I * (a * w - b * z), ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Derivative at the identity of a smooth curve in `SU(1, 0, 1)` lies in `su(1, 0, 1)`. -/
theorem deriv_mem_su101_of_mem_SU101
    {F : ℝ → SpecialLinearGroup (Fin 2) ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hmem : ∀ t, F t ∈ SU101) (h0 : F 0 = 1)
    (hderiv : ∀ i j, HasDerivAt (fun t ↦ (F t).1 i j) (A i j) 0) : A ∈ su101 := by
  have hF0 : ∀ i j, (F 0).1 i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j ↦ by rw [h0]; rfl
  have htr : A.trace = 0 := by
    have hd := (((hderiv 0 0).mul (hderiv 1 1)).sub
      ((hderiv 0 1).mul (hderiv 1 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (Matrix.det_fin_two (F t).1 ▸ (F t).det_coe).symm)
    have huniq := hd.unique (hasDerivAt_const 0 (1 : ℂ))
    simp only [hF0, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, one_mul, mul_zero, zero_mul,
      add_zero, sub_zero] at huniq; rw [Matrix.trace_fin_two]; exact huniq
  have hE : ∀ i j, (A * Matrix.of ![![(1 : ℂ), 0], ![0, 0]] +
      Matrix.of ![![(1 : ℂ), 0], ![0, 0]] * Aᴴ) i j = 0 := fun i j ↦ by
    have hd := ((hderiv i 0).mul (hderiv j 0).star).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using
          (congrArg (· i j) (mem_SU101_def.mp (hmem t))).symm)
    have huniq := hd.unique (hasDerivAt_const 0 _)
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      (first | (simp; done) | simpa [hF0, Complex.star_def, add_comm] using huniq)
  exact mem_su101_def.mpr ⟨htr, by ext i j; exact hE i j⟩

/-- Every element of `su(1, 0, 1)` is tangent at `t = 0` to a curve in `SU(1, 0, 1)`. -/
theorem exists_curve_SU101_hasDerivAt_of_mem_su101 {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ su101) :
    ∃ F : ℝ → SU101, F 0 = 1 ∧
      ∀ i j, HasDerivAt (fun t ↦ ((F t : SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) i j) (A i j) 0 := by
  obtain ⟨a, z, rfl⟩ := mem_su101_iff.mp hA
  refine ⟨fun t ↦ mkSU101 (t * a) (t * z.re) (t * z.im), ?_, fun i j ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hdiag : ∀ c : ℂ, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) c 0 := fun c ↦ by
      simpa [Complex.real_smul, mul_comm] using ((hasDerivAt_id (0 : ℝ)).smul_const c).cexp
    have h01 : HasDerivAt (fun t : ℝ ↦ ((t * z.re : ℝ) : ℂ) + I * ((t * z.im : ℝ) : ℂ)) z 0 := by
      have hd := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (z.re : ℂ)).add
        (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (z.im : ℂ)).const_mul I)
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp [Complex.ofReal_mul])).congr_deriv (by simp [mul_comm I, Complex.re_add_im])
    fin_cases i <;> fin_cases j <;> first
      | simpa [Complex.ofReal_mul, mul_comm, mul_assoc, mul_left_comm] using hdiag (I * a)
      | simpa using h01 | simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
      | simpa [Complex.ofReal_mul, mul_comm, mul_assoc, mul_left_comm] using hdiag (-I * a)

/-- Conjugate invariance of `diag(0, 1)` under `SU(1, 0, 1)` (`F^* diag(0, 1) F = diag(0, 1)`). -/
theorem conjTranspose_mul_e22_mul_of_mem_SU101 {F : SpecialLinearGroup (Fin 2) ℂ} (hF : F ∈ SU101) :
    F.1ᴴ * Matrix.of ![![0, 0], ![0, 1]] * F.1 = Matrix.of ![![0, 0], ![0, 1]] := by
  obtain ⟨θ, α, β, hmat⟩ := mem_SU101_iff.mp hF
  have hstar : (starRingEnd ℂ) (Complex.exp (-(I * (θ : ℂ)))) = Complex.exp (I * (θ : ℂ)) := by
    rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  rw [hmat]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hstar, ← Complex.exp_add]

/-! ### 5. Basis Matrices and Transitivity on Spacelike Planes -/

/-- Hermitian matrix `E₁` corresponding to `e₁ = (0, 1, 0, 0)ᵗ`. -/
def matE1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
lemma matE1_def : matE1 = Matrix.of ![![0, 1], ![1, 0]] := by rfl
@[simp] lemma matE1_apply (i j : Fin 2) : matE1 i j = Matrix.of ![![0, 1], ![1, 0]] i j := by rfl
/-- Hermitian matrix `E₂` corresponding to `e₂ = (0, 0, 1, 0)ᵗ`. -/
def matE2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, I], ![-I, 0]]
lemma matE2_def : matE2 = Matrix.of ![![0, I], ![-I, 0]] := by rfl
@[simp] lemma matE2_apply (i j : Fin 2) : matE2 i j = Matrix.of ![![0, I], ![-I, 0]] i j := by rfl
/-- Hermitian matrix `𝔓` corresponding to `𝔭 = (1, 0, 0, 1)ᵗ`. -/
def matP : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 0]]
lemma matP_def : matP = Matrix.of ![![2, 0], ![0, 0]] := by rfl
@[simp] lemma matP_apply (i j : Fin 2) : matP i j = Matrix.of ![![2, 0], ![0, 0]] i j := by rfl
/-- Hermitian matrix `𝔓̃` corresponding to `𝔭̃ = (-1/2, 0, 0, 1/2)ᵗ`. -/
def matPTilde : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![0, -1]]
lemma matPTilde_def : matPTilde = Matrix.of ![![0, 0], ![0, -1]] := by rfl
@[simp] lemma matPTilde_apply (i j : Fin 2) :
    matPTilde i j = Matrix.of ![![(0 : ℂ), 0], ![0, -1]] i j := by rfl
/-- Complex upper-right matrix `(E₁ - i E₂) / 2 = E₁₂`. -/
def matEp : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
lemma matEp_def : matEp = Matrix.of ![![0, 1], ![0, 0]] := by rfl
@[simp] lemma matEp_apply (i j : Fin 2) : matEp i j = Matrix.of ![![0, 1], ![0, 0]] i j := by rfl
/-- Complex lower-left matrix `(E₁ + i E₂) / 2 = E₂₁`. -/
def matEm : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
lemma matEm_def : matEm = Matrix.of ![![0, 0], ![1, 0]] := by rfl
@[simp] lemma matEm_apply (i j : Fin 2) : matEm i j = Matrix.of ![![0, 0], ![1, 0]] i j := by rfl

theorem isHermitian_matE1 : matE1.IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
theorem isHermitian_matE2 : matE2.IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
theorem isHermitian_matP : matP.IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
theorem isHermitian_matPTilde : matPTilde.IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

@[simp] theorem toHermMat_e1 : toHermMat ![0, 1, 0, 0] = matE1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem toHermMat_e2 : toHermMat ![0, 0, 1, 0] = matE2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem toHermMat_p : toHermMat ![1, 0, 0, 1] = matP := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
theorem toHermMat_pTilde : toHermMat ![-1 / 2, 0, 0, 1 / 2] = matPTilde := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
theorem matEp_eq : matEp = (2⁻¹ : ℂ) • (matE1 - I • matE2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
theorem matEm_eq : matEm = (2⁻¹ : ℂ) • (matE1 + I • matE2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
@[simp] theorem matEp_conjTranspose : matEpᴴ = matEm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem matEm_conjTranspose : matEmᴴ = matEp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every normalized spacelike plane normal `g` is carried to `𝔭̃` by an element of
`SU(1, 0, 1)`. -/
theorem exists_SU101_conj_toHermMat_eq_matPTilde {g : Fin 4 → ℝ}
    (hg_null : minkowskiInner g g = 0) (hg_norm : minkowskiInner g ![1, 0, 0, 1] = 1) :
    ∃ F ∈ SU101, sl2Act F (toHermMat g) = matPTilde ∧
      sl2LorentzEquiv F g = ![-1 / 2, 0, 0, 1 / 2] := by
  have hg3 : g 3 = g 0 + 1 := by
    rw [minkowskiInner_apply] at hg_norm; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one, mul_zero, add_zero] at hg_norm; linarith
  have hg0c : (2 * (g 0 : ℂ) + 1) = -((g 1 : ℂ) ^ 2 + (g 2 : ℂ) ^ 2) := by
    rw [minkowskiInner_apply, hg3] at hg_null
    exact_mod_cast (by linarith : 2 * g 0 + 1 = -(g 1 ^ 2 + g 2 ^ 2))
  have hact : sl2Act (mkSU101 0 (g 1) (g 2) : SpecialLinearGroup (Fin 2) ℂ) (toHermMat g) =
      matPTilde := by
    rw [sl2Act_def]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, hg3]
    · linear_combination hg0c - (g 2 : ℂ) ^ 2 * I_sq
    · ring
  refine ⟨_, (mkSU101 0 (g 1) (g 2)).2, hact, ?_⟩
  apply toHermMat_injective; rw [toHermMat_sl2LorentzEquiv, hact, toHermMat_pTilde]

/-- Up to origin-fixing isometries in `SU(1, 0, 1)`, there is a unique spacelike plane through the
origin in isotropic 3-space. -/
theorem exists_SU101_image_spacelikePlane_eq {g h : Fin 4 → ℝ}
    (hg_null : minkowskiInner g g = 0) (hg_ne : minkowskiInner g ![1, 0, 0, 1] ≠ 0)
    (hh_null : minkowskiInner h h = 0) (hh_ne : minkowskiInner h ![1, 0, 0, 1] ≠ 0) :
    ∃ F ∈ SU101,
      (sl2Lorentz F : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) ''
        {x | minkowskiInner x ![1, 0, 0, 1] = 0 ∧ minkowskiInner x g = 0} =
        {y | minkowskiInner y ![1, 0, 0, 1] = 0 ∧ minkowskiInner y h = 0} := by
  have reduce_one : ∀ {k : Fin 4 → ℝ}, minkowskiInner k k = 0 →
      minkowskiInner k ![1, 0, 0, 1] ≠ 0 → ∃ K ∈ SU101,
        sl2LorentzEquiv K '' {x | minkowskiInner x ![1, 0, 0, 1] = 0 ∧ minkowskiInner x k = 0} =
          {y | minkowskiInner y ![1, 0, 0, 1] = 0 ∧
            minkowskiInner y ![-1 / 2, 0, 0, 1 / 2] = 0} := by
    intro k hk_null hk_ne; let c := minkowskiInner k ![1, 0, 0, 1]
    have hk'_null : minkowskiInner (c⁻¹ • k) (c⁻¹ • k) = 0 := by
      rw [minkowskiInner_def, signedInner_smul_left, signedInner_smul_right,
        ← minkowskiInner_def, hk_null, mul_zero, mul_zero]
    have hk'_norm : minkowskiInner (c⁻¹ • k) ![1, 0, 0, 1] = 1 := by
      rw [minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def]
      exact inv_mul_cancel₀ hk_ne
    obtain ⟨K, hK, _, hKvec⟩ := exists_SU101_conj_toHermMat_eq_matPTilde hk'_null hk'_norm
    refine ⟨K, hK, Set.ext fun y ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨x, ⟨hxI, hxk⟩, rfl⟩
      refine ⟨sl2Lorentz_preserves_isotropic_of_mem_SU101 hK hxI, ?_⟩
      rw [← hKvec, minkowskiInner_sl2LorentzEquiv, minkowskiInner_def, signedInner_smul_right,
        ← minkowskiInner_def, hxk, mul_zero]
    · rintro ⟨hyI, hyp⟩
      refine ⟨(sl2LorentzEquiv K).symm y, ⟨?_, ?_⟩, (sl2LorentzEquiv K).apply_symm_apply y⟩
      · simpa [map_inv] using sl2Lorentz_preserves_isotropic_of_mem_SU101 (SU101.inv_mem hK) hyI
      · have hs := (minkowskiInner_sl2LorentzEquiv K ((sl2LorentzEquiv K).symm y) (c⁻¹ • k)).symm
        rw [LinearEquiv.apply_symm_apply, hKvec, hyp, minkowskiInner_def, signedInner_smul_right,
          ← minkowskiInner_def] at hs
        dsimp [c] at hs; exact (mul_eq_zero.mp hs).resolve_left (inv_ne_zero hk_ne)
  obtain ⟨F₁, hF₁, hIm₁⟩ := reduce_one hg_null hg_ne
  obtain ⟨F₂, hF₂, hIm₂⟩ := reduce_one hh_null hh_ne
  refine ⟨F₂⁻¹ * F₁, SU101.mul_mem (SU101.inv_mem hF₂) hF₁, ?_⟩
  have hact : ⇑(sl2Lorentz (F₂⁻¹ * F₁) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) =
      ⇑(sl2LorentzEquiv F₂).symm ∘ ⇑(sl2LorentzEquiv F₁) := by
    ext x; rw [coe_sl2Lorentz_apply, map_mul, map_inv]; rfl
  rw [hact, Set.image_comp, hIm₁, ← hIm₂, ← Set.image_comp,
    show ⇑(sl2LorentzEquiv F₂).symm ∘ ⇑(sl2LorentzEquiv F₂) = id from
      funext (sl2LorentzEquiv F₂).symm_apply_apply, Set.image_id]

/-! ### 6. Non-Vacuity Witness -/

/-- Explicit nontrivial element of `SU(1, 0, 1)` with `θ = π / 2, α = 1, β = 2`. -/
def witnessSU101 : SU101 := mkSU101 (Real.pi / 2) 1 2

private lemma exp_I_pi_div_two : Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
  rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

/-- `witnessSU101` is distinct from the identity element. -/
theorem witnessSU101_ne_one : witnessSU101 ≠ 1 := by
  intro h; have h00 := congrArg (fun g : SU101 ↦ ((g : SpecialLinearGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp only [witnessSU101, coe_mkSU101_apply, Matrix.of_apply, Matrix.cons_val_zero,
    OneMemClass.coe_one, SpecialLinearGroup.coe_one, Matrix.one_apply_eq, exp_I_pi_div_two] at h00
  have := congrArg Complex.re h00; norm_num at this

theorem witnessSU101_sl2Lorentz_fixes_point :
    sl2LorentzEquiv (witnessSU101 : SpecialLinearGroup (Fin 2) ℂ) ![1, 0, 0, 1] = ![1, 0, 0, 1] :=
  sl2Lorentz_mem_SU101_fixes_point witnessSU101.2

theorem witnessSU101_cor_conj :
    (witnessSU101 : SpecialLinearGroup (Fin 2) ℂ).1ᴴ * Matrix.of ![![0, 0], ![0, 1]] *
      (witnessSU101 : SpecialLinearGroup (Fin 2) ℂ).1 = Matrix.of ![![0, 0], ![0, 1]] :=
  conjTranspose_mul_e22_mul_of_mem_SU101 witnessSU101.2

theorem witnessSU101_sl2Lorentz_e1 :
    sl2LorentzEquiv (witnessSU101 : SpecialLinearGroup (Fin 2) ℂ) ![0, 1, 0, 0] =
      ![2, -1, 0, 2] := by
  have hexpNeg : Complex.exp (-I * ((Real.pi / 2 : ℝ) : ℂ)) = -I := by
    rw [neg_mul, Complex.exp_neg, exp_I_pi_div_two, inv_I]
  apply toHermMat_injective; rw [toHermMat_sl2LorentzEquiv, toHermMat_e1, sl2Act_def, witnessSU101]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.conjTranspose_apply, coe_mkSU101_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, matE1_apply,
    exp_I_pi_div_two, hexpNeg] <;> (first | (simp; done) | (simp; ring_nf; rw [I_sq]; norm_num))

end Papers.arxiv_2303_13677
