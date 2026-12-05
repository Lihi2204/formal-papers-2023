module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, C. Rodriguez, "Special
   Cosserat rods with rate-dependent evolving natural configurations", arXiv:2304.04633 (v1),
   https://arxiv.org/abs/2304.04633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kinematics of Special Cosserat Rods with Evolving Natural Configurations

Finite-strain kinematics of a special Cosserat rod in $\mathbb{R}^3$ equipped with an evolving
natural configuration, following Sections 2.1, 3.1, 3.4, and 4.2 of Rajagopal and Rodriguez
(`arXiv:2304.04633v1`).

## Main declarations

* **Section 2.1**: `director`, `centerline_eq_add_integral`,
  `centerline_sub_const_of_eq_tangent`, `director_dot_director`, `director_cross_zero_one`,
  `director_cross_one_two`, `director_cross_two_zero`, `rotationOfDirectors`,
  `eq_rotationOfDirectors_of_director_zero_one`, `rot_eq_sum_outer_director`, `frameCoord`,
  `axialVector`, `rotAxialDeriv`, `rotAxialDeriv_mulVec`, `hasDerivAt_director`,
  `rotAxialDeriv_eq_half_sum_cross`, `rotAxialDeriv_iff_half_sum_cross`,
  `eq_rotAxialDeriv_iff_mulVec_stdBasis`, `rotAxialDeriv_const_mul`,
  `orientation_pos_stretch_ne_zero`.
* **Section 3.1**: `elasticRot`, `elasticTangent`, `tangent_decomp`, `rot_decomp`, `axial_decomp`,
  `elasticRot_mulVec_eq_sum_director`, `u_comp_decomp`, `v_comp_decomp`.
* **Section 3.4**: `IsInextensible`, `IsUnshearable`, `unshearable_iff_parallel`,
  `unshearable_elasticTangent_eq`, `elasticTangent_eq_zero_iff`, `inextensible_unshearable_iff`,
  `inextensible_unshearable_frameCoord_ve`, `kinematics_nonvacuity_witness`.
* **Section 4.2**: `hasDerivAt_matrix_mulVec`, `hasDerivAt_tangent_convected`,
  `hasDerivAt_tangent_convected_sum`, `hasDerivAt_space_angularVel_eq`,
  `hasDerivAt_space_angularVel_sum_eq`, `hasDerivAt_so3_eq_mul_crossProductMatrix`,
  `eq_of_frameCoord_rotAxialDeriv_eq`, `eq_of_rot_eq_hasDerivAt_angularVel_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_04633

open Matrix
open scoped Matrix.Norms.Frobenius

/-- The `k`-th standard basis vector `e_k` in `ℝ³` (`Fin 3 → ℝ`). -/
def stdBasis (k : Fin 3) : Fin 3 → ℝ := Pi.single k 1

@[simp]
lemma stdBasis_apply (k i : Fin 3) : stdBasis k i = if i = k then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

lemma stdBasis_zero : stdBasis 0 = ![1, 0, 0] := by ext i; fin_cases i <;> simp

lemma stdBasis_one : stdBasis 1 = ![0, 1, 0] := by ext i; fin_cases i <;> simp

lemma stdBasis_two : stdBasis 2 = ![0, 0, 1] := by ext i; fin_cases i <;> simp

/-- Centerline reconstruction from the tangent vector field on `[0, L]` (Section 2.1):
`r(s) = r(0) + ∫₀ˢ v(σ) dσ` for all `s ∈ [[0, L]]`. -/
theorem centerline_eq_add_integral {r v : ℝ → Fin 3 → ℝ} {L : ℝ}
    (hv : ContinuousOn v (Set.uIcc 0 L))
    (hr : ∀ s ∈ Set.uIcc 0 L, HasDerivAt r (v s) s)
    {s : ℝ} (hs : s ∈ Set.uIcc 0 L) :
    r s = r 0 + ∫ σ in (0 : ℝ)..s, v σ := by
  have hsub : Set.uIcc 0 s ⊆ Set.uIcc 0 L := Set.uIcc_subset_uIcc_left hs
  have hint : IntervalIntegrable v MeasureTheory.volume 0 s := (hv.mono hsub).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ hσ ↦ hr σ (hsub hσ)) hint,
    add_sub_cancel]

/-- Uniqueness of the centerline up to spatial translation (Section 2.1): two curves with the
same tangent field `v` on `[[0, L]]` satisfy `r₁(s) - r₂(s) = r₁(0) - r₂(0)`. -/
theorem centerline_sub_const_of_eq_tangent {r₁ r₂ v : ℝ → Fin 3 → ℝ} {L : ℝ}
    (hr₁ : ∀ s ∈ Set.uIcc 0 L, HasDerivAt r₁ (v s) s)
    (hr₂ : ∀ s ∈ Set.uIcc 0 L, HasDerivAt r₂ (v s) s)
    {s : ℝ} (hs : s ∈ Set.uIcc 0 L) :
    r₁ s - r₂ s = r₁ 0 - r₂ 0 := by
  by_cases hs0 : s = 0
  · subst hs0; rfl
  · have h0L : (0 : ℝ) ≠ L := by rintro rfl; exact hs0 (by simpa using hs)
    have hdiff : ∀ σ ∈ Set.uIcc 0 L, HasDerivAt (r₁ - r₂) 0 σ := fun σ hσ ↦ by
      simpa only [sub_self] using (hr₁ σ hσ).sub (hr₂ σ hσ)
    exact (convex_uIcc 0 L).is_const_of_fderivWithin_eq_zero
      (fun σ hσ ↦ (hdiff σ hσ).differentiableAt.differentiableWithinAt)
      (fun σ hσ ↦ by
        rw [(hdiff σ hσ).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_uIcc h0L σ hσ)]
        simp)
      hs Set.left_mem_uIcc

/-- The `k`-th director vector `d_k = R e_k` associated with a proper rotation `R ∈ SO(3)`. -/
def director (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : Fin 3) : Fin 3 → ℝ :=
  R.1 *ᵥ stdBasis k

lemma director_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : Fin 3) :
    director R k = R.1 *ᵥ stdBasis k := rfl

private lemma specialOrthogonal_transpose_mul (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1ᵀ * R.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp R.2.1

private lemma specialOrthogonal_mul_transpose (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1 * R.1ᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp R.2.1

private lemma specialOrthogonal_det (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1.det = 1 := R.2.2

@[simp]
lemma specialOrthogonal_inv_val (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (R⁻¹).1 = R.1ᵀ := rfl

/-- Orthonormality of the director frame `{d_1, d_2, d_3}` for any `R ∈ SO(3)`. -/
theorem director_dot_director (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 3) :
    director R i ⬝ᵥ director R j = if i = j then 1 else 0 := by
  rw [director_def, director_def, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    specialOrthogonal_transpose_mul, Matrix.vecMul_one]
  fin_cases i <;> fin_cases j <;> simp [dotProduct]

private lemma director_cross_aux (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (i j k : Fin 3) (h : stdBasis i ⨯₃ stdBasis j = stdBasis k) :
    director R i ⨯₃ director R j = director R k := by
  rw [director_def, director_def, director_def,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2, h]

/-- Right-handedness of the director frame: `d_1 × d_2 = d_3`. -/
theorem director_cross_zero_one (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    director R 0 ⨯₃ director R 1 = director R 2 :=
  director_cross_aux R 0 1 2 (by ext i; fin_cases i <;> simp [cross_apply])

/-- Right-handedness of the director frame: `d_2 × d_3 = d_1`. -/
theorem director_cross_one_two (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    director R 1 ⨯₃ director R 2 = director R 0 :=
  director_cross_aux R 1 2 0 (by ext i; fin_cases i <;> simp [cross_apply])

/-- Right-handedness of the director frame: `d_3 × d_1 = d_2`. -/
theorem director_cross_two_zero (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    director R 2 ⨯₃ director R 0 = director R 1 :=
  director_cross_aux R 2 0 1 (by ext i; fin_cases i <;> simp [cross_apply])

/-- A proper rotation in `SO(3)` is uniquely determined by its three directors. -/
theorem eq_of_director_eq {R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h : ∀ k : Fin 3, director R₁ k = director R₂ k) : R₁ = R₂ := by
  ext i j
  simpa [director_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (h j) i

/-- The matrix whose columns are `d₀`, `d₁`, and `d₀ × d₁`. -/
def frameMatrix (d₀ d₁ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => d₀ i
    | 1 => d₁ i
    | 2 => (d₀ ⨯₃ d₁) i

/-- Reconstruction of the unique proper rotation `R ∈ SO(3)` satisfying `R e_k = d_k`
from an orthonormal pair `(d₁, d₂)` with `d₃ = d₁ × d₂`. -/
def rotationOfDirectors (d₀ d₁ : Fin 3 → ℝ)
    (h₀ : d₀ ⬝ᵥ d₀ = 1) (h₁ : d₁ ⬝ᵥ d₁ = 1) (h₀₁ : d₀ ⬝ᵥ d₁ = 0) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨frameMatrix d₀ d₁, by
    have horth : frameMatrix d₀ d₁ ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, frameMatrix, Fin.sum_univ_three, cross_apply] <;>
        simp only [dotProduct, Fin.sum_univ_three] at h₀ h₁ h₀₁ <;>
        nlinarith [sq_nonneg (d₀ 0 * d₁ 1 - d₀ 1 * d₁ 0),
          sq_nonneg (d₀ 1 * d₁ 2 - d₀ 2 * d₁ 1), sq_nonneg (d₀ 2 * d₁ 0 - d₀ 0 * d₁ 2)]
    refine ⟨horth, ?_⟩
    change (frameMatrix d₀ d₁).det = 1
    rw [Matrix.det_fin_three]; simp [frameMatrix, cross_apply]
    simp only [dotProduct, Fin.sum_univ_three] at h₀ h₁ h₀₁
    linear_combination (d₀ 0 ^ 2 + d₀ 1 ^ 2 + d₀ 2 ^ 2) * h₁ + h₀ -
      (d₀ 0 * d₁ 0 + d₀ 1 * d₁ 1 + d₀ 2 * d₁ 2) * h₀₁⟩

@[simp]
lemma director_rotationOfDirectors_zero {d₀ d₁ : Fin 3 → ℝ}
    (h₀ : d₀ ⬝ᵥ d₀ = 1) (h₁ : d₁ ⬝ᵥ d₁ = 1) (h₀₁ : d₀ ⬝ᵥ d₁ = 0) :
    director (rotationOfDirectors d₀ d₁ h₀ h₁ h₀₁) 0 = d₀ := by
  ext i; fin_cases i <;>
    simp [director_def, rotationOfDirectors, frameMatrix, Matrix.mulVec, dotProduct]

@[simp]
lemma director_rotationOfDirectors_one {d₀ d₁ : Fin 3 → ℝ}
    (h₀ : d₀ ⬝ᵥ d₀ = 1) (h₁ : d₁ ⬝ᵥ d₁ = 1) (h₀₁ : d₀ ⬝ᵥ d₁ = 0) :
    director (rotationOfDirectors d₀ d₁ h₀ h₁ h₀₁) 1 = d₁ := by
  ext i; fin_cases i <;>
    simp [director_def, rotationOfDirectors, frameMatrix, Matrix.mulVec, dotProduct]

@[simp]
lemma director_rotationOfDirectors_two {d₀ d₁ : Fin 3 → ℝ}
    (h₀ : d₀ ⬝ᵥ d₀ = 1) (h₁ : d₁ ⬝ᵥ d₁ = 1) (h₀₁ : d₀ ⬝ᵥ d₁ = 0) :
    director (rotationOfDirectors d₀ d₁ h₀ h₁ h₀₁) 2 = d₀ ⨯₃ d₁ := by
  ext i; fin_cases i <;>
    simp [director_def, rotationOfDirectors, frameMatrix, Matrix.mulVec, dotProduct]

/-- Uniqueness of the proper rotation `R ∈ SO(3)` satisfying `R e₀ = d₀` and `R e₁ = d₁` for
an orthonormal pair `(d₀, d₁)`. -/
theorem eq_rotationOfDirectors_of_director_zero_one
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {d₀ d₁ : Fin 3 → ℝ}
    (h₀ : d₀ ⬝ᵥ d₀ = 1) (h₁ : d₁ ⬝ᵥ d₁ = 1) (h₀₁ : d₀ ⬝ᵥ d₁ = 0)
    (hR0 : director R 0 = d₀) (hR1 : director R 1 = d₁) :
    R = rotationOfDirectors d₀ d₁ h₀ h₁ h₀₁ := by
  refine eq_of_director_eq fun k ↦ ?_
  fin_cases k
  · simp [hR0]
  · simp [hR1]
  · simp [← director_cross_zero_one R, hR0, hR1]

/-- Equation `(2.2)`: outer-product expansion `R = ∑_k d_k ⊗ e_k`. -/
theorem rot_eq_sum_outer_director (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1 = ∑ k : Fin 3, Matrix.of fun i j ↦ director R k i * stdBasis k j := by
  ext i j
  fin_cases j <;> simp [director_def, Matrix.mulVec, dotProduct]

/-- Component of a spatial vector `w` in the director frame `{d_k}` of `R ∈ SO(3)`. -/
def frameCoord (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k ↦ w ⬝ᵥ director R k

lemma frameCoord_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (w : Fin 3 → ℝ) (k : Fin 3) :
    frameCoord R w k = w ⬝ᵥ director R k := rfl

lemma frameCoord_eq_transpose_mulVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (w : Fin 3 → ℝ) : frameCoord R w = R.1ᵀ *ᵥ w := by
  ext k
  simp [frameCoord_apply, director_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three, mul_comm]

lemma mulVec_frameCoord (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (w : Fin 3 → ℝ) :
    R.1 *ᵥ frameCoord R w = w := by
  rw [frameCoord_eq_transpose_mulVec, Matrix.mulVec_mulVec, specialOrthogonal_mul_transpose,
    Matrix.one_mulVec]

lemma sum_frameCoord_smul_director (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (w : Fin 3 → ℝ) : ∑ k : Fin 3, frameCoord R w k • director R k = w := by
  conv_rhs => rw [← mulVec_frameCoord R w]
  ext i
  simp [frameCoord_apply, director_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

/-- Expansion of `R u` in the director frame: `R u = ∑_k u_k d_k`. -/
lemma mulVec_eq_sum_director (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    R.1 *ᵥ u = ∑ k : Fin 3, u k • director R k := by
  ext i
  simp [director_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

@[simp]
lemma frameCoord_add (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (w₁ w₂ : Fin 3 → ℝ) :
    frameCoord R (w₁ + w₂) = frameCoord R w₁ + frameCoord R w₂ := by
  ext k; simp [frameCoord_apply, add_dotProduct]

@[simp]
lemma frameCoord_sub (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (w₁ w₂ : Fin 3 → ℝ) :
    frameCoord R (w₁ - w₂) = frameCoord R w₁ - frameCoord R w₂ := by
  ext k; simp [frameCoord_apply, sub_dotProduct]

@[simp]
lemma frameCoord_smul (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) (w : Fin 3 → ℝ) :
    frameCoord R (c • w) = c • frameCoord R w := by
  ext k; simp [frameCoord_apply, smul_dotProduct]

@[simp]
lemma frameCoord_zero (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    frameCoord R 0 = 0 := by ext k; simp [frameCoord_apply]

/-- The axial vector `w` of a `3 × 3` matrix `W`, inverting `TauCeti.crossProductMatrix`.
For skew-symmetric `W`, `W *ᵥ a = axialVector W ⨯₃ a`. -/
def axialVector (W : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := ![W 2 1, W 0 2, W 1 0]

lemma axialVector_def (W : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVector W = ![W 2 1, W 0 2, W 1 0] := rfl

@[simp]
lemma axialVector_crossProductMatrix (u : Fin 3 → ℝ) :
    axialVector (TauCeti.crossProductMatrix ℝ u) = u := by
  ext i; fin_cases i <;> simp [axialVector, TauCeti.crossProductMatrix_apply]

lemma crossProductMatrix_axialVector_of_skew {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : Wᵀ = -W) :
    TauCeti.crossProductMatrix ℝ (axialVector W) = W := by
  have hij : ∀ i j : Fin 3, W j i = -W i j := fun i j ↦ congrFun (congrFun hW i) j
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.crossProductMatrix_apply, axialVector] <;>
    linarith [hij 0 0, hij 1 1, hij 2 2, hij 0 1, hij 0 2, hij 1 2]

/-- If `W` is skew-symmetric, then `W *ᵥ a = axialVector W ⨯₃ a` for all `a ∈ ℝ³`. -/
theorem skew_mulVec_eq_cross {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : Wᵀ = -W) (a : Fin 3 → ℝ) :
    W *ᵥ a = axialVector W ⨯₃ a := by
  rw [← TauCeti.crossProductMatrix_mulVec, crossProductMatrix_axialVector_of_skew hW]

/-- Uniqueness of the axial vector: if `W *ᵥ a = u ⨯₃ a` for all `a`, then `u = axialVector W`. -/
theorem eq_axialVector_of_mulVec_eq_cross {W : Matrix (Fin 3) (Fin 3) ℝ} {u : Fin 3 → ℝ}
    (h : ∀ a : Fin 3 → ℝ, W *ᵥ a = u ⨯₃ a) : u = axialVector W := by
  have hmat : TauCeti.crossProductMatrix ℝ u = W :=
    Matrix.toLin'.injective (LinearMap.ext fun a ↦ by simp [TauCeti.crossProductMatrix_mulVec, h a])
  rw [← hmat, axialVector_crossProductMatrix]

/-- Conjugating a skew-symmetric matrix `W` by `Q ∈ SO(3)` rotates its axial vector by `Q`. -/
theorem axialVector_conj_of_mem_so3 {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : Wᵀ = -W) :
    axialVector (Q.1 * W * Q.1ᵀ) = Q.1 *ᵥ axialVector W := by
  refine (eq_axialVector_of_mulVec_eq_cross fun (a : Fin 3 → ℝ) ↦ ?_).symm
  calc (Q.1 * W * Q.1ᵀ) *ᵥ a
      = Q.1 *ᵥ (W *ᵥ (Q.1ᵀ *ᵥ a)) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = Q.1 *ᵥ (axialVector W ⨯₃ (Q.1ᵀ *ᵥ a)) := by rw [skew_mulVec_eq_cross hW]
    _ = (Q.1 *ᵥ axialVector W) ⨯₃ (Q.1 *ᵥ (Q.1ᵀ *ᵥ a)) := by
        rw [Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup Q.2]
    _ = (Q.1 *ᵥ axialVector W) ⨯₃ a := by
        rw [Matrix.mulVec_mulVec, specialOrthogonal_mul_transpose, Matrix.one_mulVec]

lemma hasDerivAt_matrix_entry {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {df : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ} (hf : HasDerivAt f df x) (i j : Fin 3) :
    HasDerivAt (fun y ↦ f y i j) (df i j) x := by
  have hfi : HasDerivAt (fun y ↦ (f y : Fin 3 → Fin 3 → ℝ) i)
      ((df : Fin 3 → Fin 3 → ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ (Fin 3 → ℝ))
      i).hasFDerivAt.comp_hasDerivAt x hf
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
    j).hasFDerivAt.comp_hasDerivAt x hfi

lemma hasDerivAt_matrix_transpose {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {df : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ} (hf : HasDerivAt f df x) :
    HasDerivAt (fun y ↦ (f y)ᵀ) dfᵀ x := by
  change HasDerivAt (fun y (i j : Fin 3) ↦ f y j i) (fun i j ↦ df j i) x
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
  exact hasDerivAt_matrix_entry hf j i

lemma hasDerivAt_matrix_mul {f g : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {df dg : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun y ↦ f y * g y) (df * g x + f x * dg) x := by
  change HasDerivAt (fun y (i j : Fin 3) ↦ (f y * g y) i j)
    (fun i j ↦ (df * g x + f x * dg) i j) x
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
  simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three]
  convert (((hasDerivAt_matrix_entry hf i 0).mul (hasDerivAt_matrix_entry hg 0 j)).add
    ((hasDerivAt_matrix_entry hf i 1).mul (hasDerivAt_matrix_entry hg 1 j))).add
    ((hasDerivAt_matrix_entry hf i 2).mul (hasDerivAt_matrix_entry hg 2 j)) using 1
  ring

/-- Derivative of a matrix-vector product `f(x) g(x)`. -/
theorem hasDerivAt_matrix_mulVec {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {g : ℝ → Fin 3 → ℝ}
    {df : Matrix (Fin 3) (Fin 3) ℝ} {dg : Fin 3 → ℝ} {x : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun y ↦ f y *ᵥ g y) (df *ᵥ g x + f x *ᵥ dg) x := by
  rw [hasDerivAt_pi]
  intro i
  have hgi : ∀ j : Fin 3, HasDerivAt (fun y ↦ g y j) (dg j) x := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
      x hg
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fin.sum_univ_three]
  convert (((hasDerivAt_matrix_entry hf i 0).mul (hgi 0)).add
    ((hasDerivAt_matrix_entry hf i 1).mul (hgi 1))).add
    ((hasDerivAt_matrix_entry hf i 2).mul (hgi 2)) using 1
  ring

private lemma hasDerivAt_matrix_mulVec_const {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {df : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ} (hf : HasDerivAt f df x) (v : Fin 3 → ℝ) :
    HasDerivAt (fun y ↦ f y *ᵥ v) (df *ᵥ v) x := by
  simpa using hasDerivAt_matrix_mulVec hf (hasDerivAt_const x v)

/-- Along any curve `R : ℝ → SO(3)` differentiable at `x` with derivative `dR`, the matrix
`dR * R(x)ᵀ` is skew-symmetric. -/
theorem hasDerivAt_so3_mul_transpose_skew {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ}
    (hR : HasDerivAt (fun y ↦ (R y).1) dR x) :
    (dR * (R x).1ᵀ)ᵀ = -(dR * (R x).1ᵀ) := by
  have hprod := hasDerivAt_matrix_mul hR (hasDerivAt_matrix_transpose hR)
  have hconst : (fun y ↦ (R y).1 * (R y).1ᵀ) = fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext y i j
    exact congrFun (congrFun (specialOrthogonal_mul_transpose (R y)) i) j
  rw [hconst] at hprod
  have hzero : dR * (R x).1ᵀ + (R x).1 * dRᵀ = 0 :=
    HasDerivAt.unique hprod (hasDerivAt_const x 1)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_right hzero

/-- The Darboux / angular-velocity axial vector of `dR * R(x)ᵀ`. -/
def rotAxialDeriv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dR : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  axialVector (dR * R.1ᵀ)

lemma rotAxialDeriv_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dR : Matrix (Fin 3) (Fin 3) ℝ) :
    rotAxialDeriv R dR = axialVector (dR * R.1ᵀ) := rfl

/-- Equation `(2.6)`–`(2.7)`: `[∂_s R] R* a = u × a` and `[∂_t R] R* a = w × a`. -/
theorem rotAxialDeriv_mulVec {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ}
    (hR : HasDerivAt (fun y ↦ (R y).1) dR x) (a : Fin 3 → ℝ) :
    (dR * (R x).1ᵀ) *ᵥ a = rotAxialDeriv (R x) dR ⨯₃ a :=
  skew_mulVec_eq_cross (hasDerivAt_so3_mul_transpose_skew hR) a

/-- Equations `(2.8)`–`(2.9)`: `∂_s d_k = u × d_k` and `∂_t d_k = w × d_k`. -/
theorem hasDerivAt_director {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ}
    (hR : HasDerivAt (fun y ↦ (R y).1) dR x) (k : Fin 3) :
    HasDerivAt (fun y ↦ director (R y) k)
      (rotAxialDeriv (R x) dR ⨯₃ director (R x) k) x := by
  have h1 : HasDerivAt (fun y ↦ (R y).1 *ᵥ stdBasis k) (dR *ᵥ stdBasis k) x :=
    hasDerivAt_matrix_mulVec_const hR (stdBasis k)
  have heq : dR *ᵥ stdBasis k = rotAxialDeriv (R x) dR ⨯₃ director (R x) k := by
    rw [← rotAxialDeriv_mulVec hR, director_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      specialOrthogonal_transpose_mul, Matrix.mul_one]
  simpa [director_def, heq] using h1

/-- Equation `(4.8)`: time derivative of a convected vector `v(t) = R(t) v_b(t)` in terms of
the angular velocity `w` and body-frame rate `∂_t v_b`, namely `∂_t v = R ∂_t v_b + w × v`. -/
theorem hasDerivAt_tangent_convected {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dRt : Matrix (Fin 3) (Fin 3) ℝ} {vb : ℝ → Fin 3 → ℝ} {dt_vb : Fin 3 → ℝ} {t : ℝ}
    (hR : HasDerivAt (fun τ ↦ (R τ).1) dRt t) (hvb : HasDerivAt vb dt_vb t) :
    HasDerivAt (fun τ ↦ (R τ).1 *ᵥ vb τ)
      ((R t).1 *ᵥ dt_vb + rotAxialDeriv (R t) dRt ⨯₃ ((R t).1 *ᵥ vb t)) t := by
  have hmul := hasDerivAt_matrix_mulVec hR hvb
  have hrot : dRt *ᵥ vb t = rotAxialDeriv (R t) dRt ⨯₃ ((R t).1 *ᵥ vb t) := by
    rw [← rotAxialDeriv_mulVec hR, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      specialOrthogonal_transpose_mul, Matrix.mul_one]
  simpa [hrot, add_comm] using hmul

/-- Director-component form of Equation `(4.8)`: `∂_t v = ∑_k (∂_t v_k) d_k + w × v`. -/
theorem hasDerivAt_tangent_convected_sum {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dRt : Matrix (Fin 3) (Fin 3) ℝ} {vb : ℝ → Fin 3 → ℝ} {dt_vb : Fin 3 → ℝ} {t : ℝ}
    (hR : HasDerivAt (fun τ ↦ (R τ).1) dRt t) (hvb : HasDerivAt vb dt_vb t) :
    HasDerivAt (fun τ ↦ (R τ).1 *ᵥ vb τ)
      (∑ k : Fin 3, dt_vb k • director (R t) k +
        rotAxialDeriv (R t) dRt ⨯₃ ((R t).1 *ᵥ vb t)) t := by
  simpa [mulVec_eq_sum_director] using hasDerivAt_tangent_convected hR hvb

private lemma hasDerivAt_axialVector {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {dM : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ} (hM : HasDerivAt M dM x) :
    HasDerivAt (fun y ↦ axialVector (M y)) (axialVector dM) x := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hasDerivAt_matrix_entry hM 2 1
  · exact hasDerivAt_matrix_entry hM 0 2
  · exact hasDerivAt_matrix_entry hM 1 0

private lemma so3_deriv_transpose_eq {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR : Matrix (Fin 3) (Fin 3) ℝ} (hskew : (dR * R.1ᵀ)ᵀ = -(dR * R.1ᵀ)) :
    dRᵀ = -(R.1ᵀ * (dR * R.1ᵀ)) := by
  have h1 : R.1 * dRᵀ = -(dR * R.1ᵀ) := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hskew
  calc dRᵀ
      = (R.1ᵀ * R.1) * dRᵀ := by rw [specialOrthogonal_transpose_mul, Matrix.one_mul]
    _ = R.1ᵀ * (R.1 * dRᵀ) := Matrix.mul_assoc _ _ _
    _ = -(R.1ᵀ * (dR * R.1ᵀ)) := by rw [h1, Matrix.mul_neg]

/-- Equation `(4.7)`: for a `C^2` two-parameter family of rotations `R(s, t) ∈ SO(3)`,
the spatial derivative of the angular velocity equals the convected time derivative of the
body-frame Darboux vector: `∂_s w = R ∂_t 𝔲 = ∑_k (∂_t u_k) d_k`. -/
theorem hasDerivAt_space_angularVel_eq
    {R : ℝ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {s₀ t₀ : ℝ}
    (hR : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ((R p.1 p.2).1 : Fin 3 → Fin 3 → ℝ)) (s₀, t₀)) :
    let dRs : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s t ↦ Matrix.of fun i j ↦
        fderiv ℝ (fun p : ℝ × ℝ ↦ (R p.1 p.2).1 i j) (s, t) (1, 0)
    let dRt : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s t ↦ Matrix.of fun i j ↦
        fderiv ℝ (fun p : ℝ × ℝ ↦ (R p.1 p.2).1 i j) (s, t) (0, 1)
    let u : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ rotAxialDeriv (R s t) (dRs s t)
    let w : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ rotAxialDeriv (R s t) (dRt s t)
    let bodyU : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ frameCoord (R s t) (u s t)
    ∃ dt_bodyU : Fin 3 → ℝ,
      HasDerivAt (fun τ ↦ bodyU s₀ τ) dt_bodyU t₀ ∧
      HasDerivAt (fun σ ↦ w σ t₀) ((R s₀ t₀).1 *ᵥ dt_bodyU) s₀ := by
  intro dRs dRt u w bodyU
  let f : Fin 3 → Fin 3 → ℝ × ℝ → ℝ := fun i j p ↦ (R p.1 p.2).1 i j
  let evalIJ (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := LinearMap.continuous_of_finiteDimensional
        ({ toFun := fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ) }
  have hf_c2 : ∀ i j : Fin 3, ContDiffAt ℝ 2 (f i j) (s₀, t₀) := fun i j ↦
    (evalIJ i j).contDiff.contDiffAt.comp (s₀, t₀) hR
  have hf_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (f i j) (s₀, t₀) := fun i j ↦
    (hf_c2 i j).differentiableAt (by norm_num)
  have hdf_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fderiv ℝ (f i j)) (s₀, t₀) := fun i j ↦
    ((hf_c2 i j).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by norm_num)
  have hsymm : ∀ i j : Fin 3, IsSymmSndFDerivAt ℝ (f i j) (s₀, t₀) := fun i j ↦
    (hf_c2 i j).isSymmSndFDerivAt (by simp)
  have hσ : HasDerivAt (fun σ : ℝ ↦ (σ, t₀)) (1, 0) s₀ :=
    (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ t₀)
  have hτ : HasDerivAt (fun τ : ℝ ↦ (s₀, τ)) (0, 1) t₀ :=
    (hasDerivAt_const t₀ s₀).prodMk (hasDerivAt_id t₀)
  have hRs : HasDerivAt (fun σ ↦ (R σ t₀).1) (dRs s₀ t₀) s₀ := by
    change HasDerivAt (fun σ (i j : Fin 3) ↦ (R σ t₀).1 i j) (fun i j ↦ dRs s₀ t₀ i j) s₀
    rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
    exact (hf_diff i j).hasFDerivAt.comp_hasDerivAt s₀ hσ
  have hRt : HasDerivAt (fun τ ↦ (R s₀ τ).1) (dRt s₀ t₀) t₀ := by
    change HasDerivAt (fun τ (i j : Fin 3) ↦ (R s₀ τ).1 i j) (fun i j ↦ dRt s₀ t₀ i j) t₀
    rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
    exact (hf_diff i j).hasFDerivAt.comp_hasDerivAt t₀ hτ
  let ddR : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (f i j)) (s₀, t₀) (1, 0) (0, 1)
  have happly : ∀ (i j : Fin 3) (v : ℝ × ℝ), HasFDerivAt (fun p ↦ fderiv ℝ (f i j) p v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (f i j)) (s₀, t₀)))
      (s₀, t₀) := fun i j v ↦
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (s₀, t₀) (hdf_diff i j).hasFDerivAt
  have hdRt_s : HasDerivAt (fun σ ↦ dRt σ t₀) ddR s₀ := by
    change HasDerivAt (fun σ (i j : Fin 3) ↦ dRt σ t₀ i j) (fun i j ↦ ddR i j) s₀
    rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
    exact (happly i j (0, 1)).comp_hasDerivAt s₀ hσ
  have hdRs_t : HasDerivAt (fun τ ↦ dRs s₀ τ) ddR t₀ := by
    change HasDerivAt (fun τ (i j : Fin 3) ↦ dRs s₀ τ i j) (fun i j ↦ ddR i j) t₀
    rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
    have h1 := (happly i j (1, 0)).comp_hasDerivAt t₀ hτ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h1
    rw [← (hsymm i j).eq (1, 0) (0, 1)] at h1
    exact h1
  let dW : Matrix (Fin 3) (Fin 3) ℝ := ddR * (R s₀ t₀).1ᵀ + dRt s₀ t₀ * (dRs s₀ t₀)ᵀ
  let dU : Matrix (Fin 3) (Fin 3) ℝ := ddR * (R s₀ t₀).1ᵀ + dRs s₀ t₀ * (dRt s₀ t₀)ᵀ
  have hw_s : HasDerivAt (fun σ ↦ w σ t₀) (axialVector dW) s₀ :=
    hasDerivAt_axialVector (hasDerivAt_matrix_mul hdRt_s (hasDerivAt_matrix_transpose hRs))
  have hu_t : HasDerivAt (fun τ ↦ u s₀ τ) (axialVector dU) t₀ :=
    hasDerivAt_axialVector (hasDerivAt_matrix_mul hdRs_t (hasDerivAt_matrix_transpose hRt))
  let dt_bodyU : Fin 3 → ℝ := (dRt s₀ t₀)ᵀ *ᵥ u s₀ t₀ + (R s₀ t₀).1ᵀ *ᵥ axialVector dU
  have hbodyU : HasDerivAt (fun τ ↦ bodyU s₀ τ) dt_bodyU t₀ := by
    simpa only [bodyU, frameCoord_eq_transpose_mulVec] using
      hasDerivAt_matrix_mulVec (hasDerivAt_matrix_transpose hRt) hu_t
  have hu_t' : HasDerivAt (fun τ ↦ u s₀ τ)
      ((R s₀ t₀).1 *ᵥ dt_bodyU + w s₀ t₀ ⨯₃ u s₀ t₀) t₀ := by
    simpa only [bodyU, mulVec_frameCoord, w] using hasDerivAt_tangent_convected hRt hbodyU
  have haxU_eq : axialVector dU = (R s₀ t₀).1 *ᵥ dt_bodyU + w s₀ t₀ ⨯₃ u s₀ t₀ :=
    HasDerivAt.unique hu_t hu_t'
  have hU_skew := hasDerivAt_so3_mul_transpose_skew hRs
  have hW_skew := hasDerivAt_so3_mul_transpose_skew hRt
  have hu_eq : TauCeti.crossProductMatrix ℝ (u s₀ t₀) = dRs s₀ t₀ * (R s₀ t₀).1ᵀ := by
    simpa [u, rotAxialDeriv] using crossProductMatrix_axialVector_of_skew hU_skew
  have hw_eq : TauCeti.crossProductMatrix ℝ (w s₀ t₀) = dRt s₀ t₀ * (R s₀ t₀).1ᵀ := by
    simpa [w, rotAxialDeriv] using crossProductMatrix_axialVector_of_skew hW_skew
  have hdWU : dW - dU =
      TauCeti.crossProductMatrix ℝ (u s₀ t₀) * TauCeti.crossProductMatrix ℝ (w s₀ t₀) -
      TauCeti.crossProductMatrix ℝ (w s₀ t₀) * TauCeti.crossProductMatrix ℝ (u s₀ t₀) := by
    rw [hu_eq, hw_eq]
    simp only [dW, dU, so3_deriv_transpose_eq hU_skew, so3_deriv_transpose_eq hW_skew,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have hdW_eq : dW = dU + TauCeti.crossProductMatrix ℝ (u s₀ t₀ ⨯₃ w s₀ t₀) := by
    rw [TauCeti.crossProductMatrix_cross, ← hdWU, add_sub_cancel]
  have hax_add : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
      axialVector (A + B) = axialVector A + axialVector B := fun A B ↦ by
    ext i; fin_cases i <;> simp [axialVector]
  have hcross_anti : w s₀ t₀ ⨯₃ u s₀ t₀ + u s₀ t₀ ⨯₃ w s₀ t₀ = 0 := by
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  have haxW_eq : axialVector dW = (R s₀ t₀).1 *ᵥ dt_bodyU := by
    rw [hdW_eq, hax_add, axialVector_crossProductMatrix, haxU_eq, add_assoc, hcross_anti, add_zero]
  exact ⟨dt_bodyU, hbodyU, by simpa [haxW_eq] using hw_s⟩

/-- Director-component form of Equation `(4.7)`: `∂_s w = ∑_k (∂_t u_k) d_k`. -/
theorem hasDerivAt_space_angularVel_sum_eq
    {R : ℝ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {s₀ t₀ : ℝ}
    (hR : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ((R p.1 p.2).1 : Fin 3 → Fin 3 → ℝ)) (s₀, t₀)) :
    let dRs : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s t ↦ Matrix.of fun i j ↦
        fderiv ℝ (fun p : ℝ × ℝ ↦ (R p.1 p.2).1 i j) (s, t) (1, 0)
    let dRt : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s t ↦ Matrix.of fun i j ↦
        fderiv ℝ (fun p : ℝ × ℝ ↦ (R p.1 p.2).1 i j) (s, t) (0, 1)
    let u : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ rotAxialDeriv (R s t) (dRs s t)
    let w : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ rotAxialDeriv (R s t) (dRt s t)
    let bodyU : ℝ → ℝ → Fin 3 → ℝ := fun s t ↦ frameCoord (R s t) (u s t)
    ∃ dt_bodyU : Fin 3 → ℝ,
      HasDerivAt (fun τ ↦ bodyU s₀ τ) dt_bodyU t₀ ∧
      HasDerivAt (fun σ ↦ w σ t₀) (∑ k : Fin 3, dt_bodyU k • director (R s₀ t₀) k) s₀ := by
  simpa only [mulVec_eq_sum_director] using hasDerivAt_space_angularVel_eq hR

/-- Similarity transformation relating the spatial cross-product matrix `[u×]` and the
body-frame cross-product matrix `[Rᵀ u×]`: `[u×] = R [Rᵀ u×] Rᵀ`. -/
lemma mulVec_crossProductMatrix_frameCoord (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ u =
      R.1 * TauCeti.crossProductMatrix ℝ (frameCoord R u) * R.1ᵀ := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  simp only [Matrix.toLin'_apply, TauCeti.crossProductMatrix_mulVec]
  calc u ⨯₃ v
      = (R.1 *ᵥ frameCoord R u) ⨯₃ (R.1 *ᵥ (R.1ᵀ *ᵥ v)) := by
        rw [mulVec_frameCoord, Matrix.mulVec_mulVec, specialOrthogonal_mul_transpose,
          Matrix.one_mulVec]
    _ = R.1 *ᵥ (frameCoord R u ⨯₃ (R.1ᵀ *ᵥ v)) := by
        rw [Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2]
    _ = (R.1 * TauCeti.crossProductMatrix ℝ (frameCoord R u) * R.1ᵀ) *ᵥ v := by
        rw [← TauCeti.crossProductMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Matrix ODE form of the Darboux / angular-velocity vector: along any differentiable curve
`R : ℝ → SO(3)` with derivative `dR` at `s`, `dR = R(s) [R(s)ᵀ u×]` and
`dRᵀ = -[R(s)ᵀ u×] R(s)ᵀ`, where `u = rotAxialDeriv (R s) dR`. -/
theorem hasDerivAt_so3_eq_mul_crossProductMatrix
    {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
    (hR : HasDerivAt (fun x ↦ (R x).1) dR s) :
    dR = (R s).1 *
        TauCeti.crossProductMatrix ℝ (frameCoord (R s) (rotAxialDeriv (R s) dR)) ∧
      dRᵀ = -TauCeti.crossProductMatrix ℝ (frameCoord (R s) (rotAxialDeriv (R s) dR)) *
        (R s).1ᵀ := by
  have hskew := hasDerivAt_so3_mul_transpose_skew hR
  have hax : dR * (R s).1ᵀ = TauCeti.crossProductMatrix ℝ (rotAxialDeriv (R s) dR) :=
    (crossProductMatrix_axialVector_of_skew hskew).symm
  have hdR : dR = (R s).1 *
      TauCeti.crossProductMatrix ℝ (frameCoord (R s) (rotAxialDeriv (R s) dR)) := by
    calc dR
        = (dR * (R s).1ᵀ) * (R s).1 := by
          rw [Matrix.mul_assoc, specialOrthogonal_transpose_mul, Matrix.mul_one]
      _ = TauCeti.crossProductMatrix ℝ (rotAxialDeriv (R s) dR) * (R s).1 := by rw [hax]
      _ = (R s).1 * TauCeti.crossProductMatrix ℝ (frameCoord (R s) (rotAxialDeriv (R s) dR)) *
            (R s).1ᵀ * (R s).1 := by
          rw [mulVec_crossProductMatrix_frameCoord (R s) (rotAxialDeriv (R s) dR)]
      _ = (R s).1 *
            TauCeti.crossProductMatrix ℝ (frameCoord (R s) (rotAxialDeriv (R s) dR)) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, specialOrthogonal_transpose_mul, Matrix.mul_one]
  refine ⟨hdR, ?_⟩
  have hcross_skew : ∀ a : Fin 3 → ℝ,
      (TauCeti.crossProductMatrix ℝ a)ᵀ = -TauCeti.crossProductMatrix ℝ a := fun a ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.crossProductMatrix_apply]
  calc dRᵀ
      = ((R s).1 *
          TauCeti.crossProductMatrix ℝ (frameCoord (R s) (rotAxialDeriv (R s) dR)))ᵀ := by
        nth_rw 1 [hdR]
    _ = (TauCeti.crossProductMatrix ℝ (frameCoord (R s) (rotAxialDeriv (R s) dR)))ᵀ *
          (R s).1ᵀ := Matrix.transpose_mul _ _
    _ = -TauCeti.crossProductMatrix ℝ (frameCoord (R s) (rotAxialDeriv (R s) dR)) *
          (R s).1ᵀ := by rw [hcross_skew, Matrix.neg_mul]

/-- Uniqueness of a rotation curve `R : [0, L] → SO(3)` solving the frame-compatibility ODE
with prescribed initial rotation `R(0)` and body-frame Darboux vector. -/
theorem eq_of_frameCoord_rotAxialDeriv_eq {L : ℝ} (hL : 0 ≤ L)
    {R₁ R₂ : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR₁ dR₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hR₁ : ∀ s ∈ Set.Icc 0 L, HasDerivAt (fun x ↦ (R₁ x).1) (dR₁ s) s)
    (hR₂ : ∀ s ∈ Set.Icc 0 L, HasDerivAt (fun x ↦ (R₂ x).1) (dR₂ s) s)
    (h0 : R₁ 0 = R₂ 0)
    (hK : ∀ s ∈ Set.Icc 0 L,
      frameCoord (R₁ s) (rotAxialDeriv (R₁ s) (dR₁ s)) =
        frameCoord (R₂ s) (rotAxialDeriv (R₂ s) (dR₂ s))) :
    ∀ s ∈ Set.Icc 0 L, R₁ s = R₂ s := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0, h0]
  · let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ (R₂ x).1 * (R₁ x).1ᵀ
    have hF_zero : ∀ σ ∈ Set.Icc 0 L, HasDerivAt F 0 σ := by
      intro σ hσ
      have hprod := hasDerivAt_matrix_mul (hR₂ σ hσ) (hasDerivAt_matrix_transpose (hR₁ σ hσ))
      obtain ⟨hdR₂, _⟩ := hasDerivAt_so3_eq_mul_crossProductMatrix (hR₂ σ hσ)
      obtain ⟨_, hdR₁T⟩ := hasDerivAt_so3_eq_mul_crossProductMatrix (hR₁ σ hσ)
      have hderiv0 : dR₂ σ * (R₁ σ).1ᵀ + (R₂ σ).1 * (dR₁ σ)ᵀ = 0 := by
        rw [hdR₂, hdR₁T, ← hK σ hσ, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
          add_neg_cancel]
      simpa only [F, hderiv0] using hprod
    have hF_const : ∀ s ∈ Set.Icc 0 L, F s = F 0 := by
      intro s hs
      ext i j
      exact (convex_Icc 0 L).is_const_of_fderivWithin_eq_zero
        (fun σ hσ ↦
          (hasDerivAt_matrix_entry (hF_zero σ hσ) i j).differentiableAt.differentiableWithinAt)
        (fun σ hσ ↦ by
          rw [(hasDerivAt_matrix_entry (hF_zero σ hσ) i
            j).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hL_pos σ hσ)]
          simp)
        hs (Set.left_mem_Icc.mpr hL)
    intro s hs
    have hFs : (R₂ s).1 * (R₁ s).1ᵀ = 1 := by
      calc (R₂ s).1 * (R₁ s).1ᵀ
          = F s := rfl
        _ = F 0 := hF_const s hs
        _ = (R₁ 0).1 * (R₁ 0).1ᵀ := by simp [F, h0]
        _ = 1 := specialOrthogonal_mul_transpose (R₁ 0)
    apply Subtype.ext
    calc (R₁ s).1
        = 1 * (R₁ s).1 := (Matrix.one_mul _).symm
      _ = ((R₂ s).1 * (R₁ s).1ᵀ) * (R₁ s).1 := by rw [hFs]
      _ = (R₂ s).1 * ((R₁ s).1ᵀ * (R₁ s).1) := Matrix.mul_assoc _ _ _
      _ = (R₂ s).1 := by rw [specialOrthogonal_transpose_mul, Matrix.mul_one]

/-- Uniqueness of angular velocity (or any vector curve) on `[0, L]` with prescribed initial
value at `0` and prescribed derivative `g` on `[0, L]`. -/
theorem eq_of_rot_eq_hasDerivAt_angularVel_eq {L : ℝ} (hL : 0 ≤ L)
    {w₁ w₂ g : ℝ → Fin 3 → ℝ}
    (h0 : w₁ 0 = w₂ 0)
    (hw₁ : ∀ s ∈ Set.Icc 0 L, HasDerivAt w₁ (g s) s)
    (hw₂ : ∀ s ∈ Set.Icc 0 L, HasDerivAt w₂ (g s) s) :
    ∀ s ∈ Set.Icc 0 L, w₁ s = w₂ s := by
  intro s hs
  rw [← Set.uIcc_of_le hL] at hs hw₁ hw₂
  have hsub := centerline_sub_const_of_eq_tangent hw₁ hw₂ hs
  rw [h0, sub_self, sub_eq_zero] at hsub
  exact hsub

/-- Equations `(2.10)`–`(2.11)`: `u = (1/2) ∑_k d_k × (u × d_k)` for any right-handed
orthonormal frame `{d_1, d_2, d_3}`. -/
theorem axial_eq_half_sum_cross (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    u = (1 / 2 : ℝ) • ∑ k : Fin 3, director R k ⨯₃ (u ⨯₃ director R k) := by
  have hframe : ∀ k : Fin 3,
      director R k ⨯₃ (u ⨯₃ director R k) = u - (u ⬝ᵥ director R k) • director R k := by
    intro k
    have hunit := director_dot_director R k k
    simp [dotProduct, Fin.sum_univ_three] at hunit
    ext i
    fin_cases i
    · simp [cross_apply, dotProduct, Fin.sum_univ_three]; linear_combination u 0 * hunit
    · simp [cross_apply, dotProduct, Fin.sum_univ_three]; linear_combination u 1 * hunit
    · simp [cross_apply, dotProduct, Fin.sum_univ_three]; linear_combination u 2 * hunit
  simp_rw [hframe, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [show (∑ k : Fin 3, (u ⬝ᵥ director R k) • director R k) = u from
    sum_frameCoord_smul_director R u]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  norm_num; ring

/-- Equations `(2.10)`–`(2.11)` applied to a differentiable rotation curve:
`u = (1/2) ∑_k d_k × ∂_s d_k` and `w = (1/2) ∑_k d_k × ∂_t d_k`. -/
theorem rotAxialDeriv_eq_half_sum_cross {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ}
    (hR : HasDerivAt (fun y ↦ (R y).1) dR x) :
    rotAxialDeriv (R x) dR =
      (1 / 2 : ℝ) • ∑ k : Fin 3, director (R x) k ⨯₃ (dR *ᵥ stdBasis k) := by
  have hdir : ∀ k : Fin 3, dR *ᵥ stdBasis k = rotAxialDeriv (R x) dR ⨯₃ director (R x) k := by
    intro k
    rw [← rotAxialDeriv_mulVec hR, director_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      specialOrthogonal_transpose_mul, Matrix.mul_one]
  simp_rw [hdir]
  exact axial_eq_half_sum_cross (R x) (rotAxialDeriv (R x) dR)

/-- Equivalence between `(2.8)`–`(2.9)` (`dR e_k = u × d_k` for `k = 0, 1, 2`) and the
half-sum cross formula `(2.10)`–`(2.11)`. -/
theorem rotAxialDeriv_iff_half_sum_cross {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ}
    (hR : HasDerivAt (fun y ↦ (R y).1) dR x) (u : Fin 3 → ℝ) :
    (∀ k : Fin 3, dR *ᵥ stdBasis k = u ⨯₃ director (R x) k) ↔
      u = (1 / 2 : ℝ) • ∑ k : Fin 3, director (R x) k ⨯₃ (dR *ᵥ stdBasis k) := by
  constructor
  · intro hu
    simp_rw [hu]
    exact axial_eq_half_sum_cross (R x) u
  · intro hu k
    rw [hu, ← rotAxialDeriv_eq_half_sum_cross hR, ← rotAxialDeriv_mulVec hR, director_def,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, specialOrthogonal_transpose_mul, Matrix.mul_one]

/-- Equivalence between `dR e_k = u × d_k` for all `k` and `u = rotAxialDeriv (R x) dR`. -/
theorem eq_rotAxialDeriv_iff_mulVec_stdBasis {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ}
    (hR : HasDerivAt (fun y ↦ (R y).1) dR x) (u : Fin 3 → ℝ) :
    (∀ k : Fin 3, dR *ᵥ stdBasis k = u ⨯₃ director (R x) k) ↔
      u = rotAxialDeriv (R x) dR := by
  rw [rotAxialDeriv_iff_half_sum_cross hR u, rotAxialDeriv_eq_half_sum_cross hR]

/-- Left-multiplication by a constant proper rotation `Q ∈ SO(3)` transforms the axial vector
equivariantly: `rotAxialDeriv (Q * R x) (Q * dR) = Q *ᵥ rotAxialDeriv (R x) dR`. -/
theorem rotAxialDeriv_const_mul (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ}
    (hR : HasDerivAt (fun y ↦ (R y).1) dR x) :
    HasDerivAt (fun y ↦ (Q * R y).1) (Q.1 * dR) x ∧
      rotAxialDeriv (Q * R x) (Q.1 * dR) = Q.1 *ᵥ rotAxialDeriv (R x) dR := by
  refine ⟨?_, ?_⟩
  · simpa [Submonoid.coe_mul] using hasDerivAt_matrix_mul (hasDerivAt_const x Q.1) hR
  · have hskew := hasDerivAt_so3_mul_transpose_skew hR
    rw [rotAxialDeriv_def, rotAxialDeriv_def, Submonoid.coe_mul, Matrix.transpose_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc Q.1 dR (R x).1ᵀ,
      axialVector_conj_of_mem_so3 hskew]

/-- Equation `(2.15)`: the orientation condition `v_3 > 0` implies `v ≠ 0` (nonzero stretch). -/
theorem orientation_pos_stretch_ne_zero {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {v : Fin 3 → ℝ} (hv3 : 0 < frameCoord R v 2) : v ≠ 0 := by
  intro hv0; rw [hv0, frameCoord_zero] at hv3; exact lt_irrefl 0 hv3

/-- Equation `(3.3)`: the elastic rotation `R_e = R * R_d⁻¹ = R * R_dᵀ`. -/
def elasticRot (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ := R * R_d⁻¹

lemma elasticRot_def (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    elasticRot R R_d = R * R_d⁻¹ := rfl

/-- Equation `(3.4)`: the elastic tangent vector `v_e = v - R_e v_d`. -/
def elasticTangent (v v_d : Fin 3 → ℝ)
    (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Fin 3 → ℝ :=
  v - (elasticRot R R_d).1 *ᵥ v_d

/-- Equation `(3.5)`: additive-multiplicative decomposition `v = R_e v_d + v_e`. -/
theorem tangent_decomp (v v_d : Fin 3 → ℝ) (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    v = (elasticRot R R_d).1 *ᵥ v_d + elasticTangent v v_d R R_d := by simp [elasticTangent]

/-- Equation `(3.6)`: multiplicative decomposition `R = R_e R_d`. -/
theorem rot_decomp (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R = elasticRot R R_d * R_d := by simp [elasticRot]

/-- Equation `(3.8)`: decomposition of the Darboux vector `u = R_e u_d + u_e` along a
differentiable curve of current and natural rotations `R(s)` and `R_d(s)`. -/
theorem axial_decomp {R R_d : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dR dRd : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
    (hR : HasDerivAt (fun x ↦ (R x).1) dR s)
    (hRd : HasDerivAt (fun x ↦ (R_d x).1) dRd s) :
    ∃ dRe : Matrix (Fin 3) (Fin 3) ℝ,
      HasDerivAt (fun x ↦ (elasticRot (R x) (R_d x)).1) dRe s ∧
      rotAxialDeriv (R s) dR =
        (elasticRot (R s) (R_d s)).1 *ᵥ rotAxialDeriv (R_d s) dRd +
          rotAxialDeriv (elasticRot (R s) (R_d s)) dRe := by
  let dRe : Matrix (Fin 3) (Fin 3) ℝ := dR * (R_d s).1ᵀ + (R s).1 * dRdᵀ
  have hRe : HasDerivAt (fun x ↦ (elasticRot (R x) (R_d x)).1) dRe s := by
    simpa [elasticRot, Submonoid.coe_mul, specialOrthogonal_inv_val] using
      hasDerivAt_matrix_mul hR (hasDerivAt_matrix_transpose hRd)
  refine ⟨dRe, hRe, ?_⟩
  let Re := elasticRot (R s) (R_d s)
  have hRe_val : Re.1 = (R s).1 * (R_d s).1ᵀ := rfl
  have hR_factor : (R s).1 = Re.1 * (R_d s).1 := by
    rw [hRe_val, Matrix.mul_assoc, specialOrthogonal_transpose_mul, Matrix.mul_one]
  have hRd_skew : (dRd * (R_d s).1ᵀ)ᵀ = -(dRd * (R_d s).1ᵀ) :=
    hasDerivAt_so3_mul_transpose_skew hRd
  have hskew' : (R_d s).1 * dRdᵀ = -(dRd * (R_d s).1ᵀ) := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hRd_skew
  have hmat : dR * (R s).1ᵀ = Re.1 * (dRd * (R_d s).1ᵀ) * Re.1ᵀ + dRe * Re.1ᵀ := by
    have h1 : dRe * Re.1ᵀ = dR * (R s).1ᵀ - Re.1 * (dRd * (R_d s).1ᵀ) * Re.1ᵀ := by
      calc dRe * Re.1ᵀ
          = (dR * (R_d s).1ᵀ + (R s).1 * dRdᵀ) * ((R_d s).1 * (R s).1ᵀ) := by
            simp [dRe, hRe_val, Matrix.transpose_mul]
        _ = dR * ((R_d s).1ᵀ * (R_d s).1) * (R s).1ᵀ +
              Re.1 * ((R_d s).1 * dRdᵀ) * ((R_d s).1 * (R s).1ᵀ) := by
            rw [Matrix.add_mul, hR_factor]; simp only [Matrix.mul_assoc]
        _ = dR * (R s).1ᵀ - Re.1 * (dRd * (R_d s).1ᵀ) * Re.1ᵀ := by
            rw [specialOrthogonal_transpose_mul, Matrix.mul_one, hskew', Matrix.mul_neg,
              Matrix.neg_mul, sub_eq_add_neg]; simp [hRe_val, Matrix.transpose_mul]
    exact eq_add_of_sub_eq' h1.symm
  have hax : axialVector (dR * (R s).1ᵀ) =
      axialVector (Re.1 * (dRd * (R_d s).1ᵀ) * Re.1ᵀ) + axialVector (dRe * Re.1ᵀ) := by
    rw [hmat]; ext i; fin_cases i <;> simp [axialVector]
  rw [rotAxialDeriv, rotAxialDeriv, rotAxialDeriv, hax, axialVector_conj_of_mem_so3 hRd_skew]

/-- Equation `(3.11)`: `R_e w = ∑_k w_{d,k} d_k` when `w = ∑_k w_{d,k} d_{d,k}`. -/
theorem elasticRot_mulVec_eq_sum_director (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (w : Fin 3 → ℝ) :
    (elasticRot R R_d).1 *ᵥ w = ∑ k : Fin 3, frameCoord R_d w k • director R k := by
  calc (elasticRot R R_d).1 *ᵥ w
      = (elasticRot R R_d).1 *ᵥ (∑ k : Fin 3, frameCoord R_d w k • director R_d k) := by
        rw [sum_frameCoord_smul_director]
    _ = ∑ k : Fin 3, frameCoord R_d w k • ((elasticRot R R_d).1 *ᵥ director R_d k) := by
        simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
    _ = ∑ k : Fin 3, frameCoord R_d w k • director R k :=
        Finset.sum_congr rfl fun k _ ↦ by
          simp [elasticRot, director_def, Submonoid.coe_mul, specialOrthogonal_inv_val,
            Matrix.mulVec_mulVec, Matrix.mul_assoc, specialOrthogonal_transpose_mul]

/-- Rotating a vector by `R_e` preserves its components between the natural director frame
`{d_{d,k}}` and the current director frame `{d_k}`. -/
@[simp]
theorem frameCoord_elasticRot_mulVec (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (w : Fin 3 → ℝ) :
    frameCoord R ((elasticRot R R_d).1 *ᵥ w) = frameCoord R_d w := by
  ext k
  rw [frameCoord_eq_transpose_mulVec, frameCoord_eq_transpose_mulVec, elasticRot,
    Submonoid.coe_mul, specialOrthogonal_inv_val, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc R.1ᵀ R.1, specialOrthogonal_transpose_mul, Matrix.one_mul]

/-- Equations `(3.12)` and `(4.3)`: componentwise and body-frame flexural/torsional strain
decomposition `u_k = u_{d,k} + u_{e,k}`. -/
theorem u_comp_decomp (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u u_d u_e : Fin 3 → ℝ) (hu : u = (elasticRot R R_d).1 *ᵥ u_d + u_e) :
    frameCoord R u = frameCoord R_d u_d + frameCoord R u_e := by
  rw [hu, frameCoord_add, frameCoord_elasticRot_mulVec]

/-- Equations `(3.13)` and `(4.3)`: componentwise and body-frame shear/dilation strain
decomposition `v_k = v_{d,k} + v_{e,k}`. -/
theorem v_comp_decomp (v v_d : Fin 3 → ℝ) (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    frameCoord R v = frameCoord R_d v_d + frameCoord R (elasticTangent v v_d R R_d) := by
  rw [elasticTangent, frameCoord_sub, frameCoord_elasticRot_mulVec, add_sub_cancel]

/-! ### Inextensible and unshearable rods (Section 3.4) -/

/-- Definition 3.5 (first part): a rod is *inextensible* if both the natural tangent and the
current tangent have unit Euclidean norm (`|v_d| = 1` and `|v| = 1`). -/
def IsInextensible (v v_d : Fin 3 → ℝ) : Prop := v_d ⬝ᵥ v_d = 1 ∧ v ⬝ᵥ v = 1

/-- Definition 3.5 (second part): a rod is *unshearable* if the transverse shear components vanish
(`v_{d,1} = v_{d,2} = 0` and `v_1 = v_2 = 0`). -/
def IsUnshearable (v v_d : Fin 3 → ℝ)
    (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Prop :=
  frameCoord R_d v_d 0 = 0 ∧ frameCoord R_d v_d 1 = 0 ∧
    frameCoord R v 0 = 0 ∧ frameCoord R v 1 = 0

lemma norm_sq_eq_sum_frameCoord_sq (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (w : Fin 3 → ℝ) :
    w ⬝ᵥ w = (frameCoord R w 0) ^ 2 + (frameCoord R w 1) ^ 2 + (frameCoord R w 2) ^ 2 := by
  have h1 : frameCoord R w ⬝ᵥ frameCoord R w = w ⬝ᵥ w := by
    rw [frameCoord_eq_transpose_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec, specialOrthogonal_mul_transpose, Matrix.one_mulVec]
  simpa [dotProduct, Fin.sum_univ_three, sq] using h1.symm

private lemma unshearable_single_iff {w : Fin 3 → ℝ}
    {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hw3 : 0 ≤ frameCoord Q w 2) :
    (frameCoord Q w 0 = 0 ∧ frameCoord Q w 1 = 0) ↔
      w = Real.sqrt (w ⬝ᵥ w) • director Q 2 := by
  constructor
  · rintro ⟨h0, h1⟩
    have hnorm : Real.sqrt (w ⬝ᵥ w) = frameCoord Q w 2 := by
      rw [norm_sq_eq_sum_frameCoord_sq Q w, h0, h1]; simp [Real.sqrt_sq hw3]
    rw [hnorm]; conv_lhs => rw [← sum_frameCoord_smul_director Q w]
    rw [Fin.sum_univ_three, h0, h1]; simp
  · intro hw; rw [hw]; simp [frameCoord_apply, director_dot_director]

/-- Equivalent characterization of unshearability: `v_d = |v_d| R_d e_3` and `v = |v| R e_3`
whenever the axial components `v_{d,3}` and `v_3` are non-negative. -/
theorem unshearable_iff_parallel {v v_d : Fin 3 → ℝ}
    {R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hvd3 : 0 ≤ frameCoord R_d v_d 2) (hv3 : 0 ≤ frameCoord R v 2) :
    IsUnshearable v v_d R R_d ↔
      v_d = Real.sqrt (v_d ⬝ᵥ v_d) • director R_d 2 ∧
      v = Real.sqrt (v ⬝ᵥ v) • director R 2 := by
  simp only [IsUnshearable, ← unshearable_single_iff hvd3, ← unshearable_single_iff hv3, and_assoc]

/-- Equations `(3.16)`–`(3.17)`: for an unshearable rod, `v = (|v| / |v_d|) R_e v_d` and
`v_e = (|v| / |v_d| - 1) R_e v_d`. -/
theorem unshearable_elasticTangent_eq {v v_d : Fin 3 → ℝ}
    {R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hunsh : IsUnshearable v v_d R R_d)
    (hvd3 : 0 < frameCoord R_d v_d 2) (hv3 : 0 ≤ frameCoord R v 2) :
    v = (Real.sqrt (v ⬝ᵥ v) / Real.sqrt (v_d ⬝ᵥ v_d)) • ((elasticRot R R_d).1 *ᵥ v_d) ∧
    elasticTangent v v_d R R_d =
      (Real.sqrt (v ⬝ᵥ v) / Real.sqrt (v_d ⬝ᵥ v_d) - 1) • ((elasticRot R R_d).1 *ᵥ v_d) := by
  obtain ⟨hvd_eq, hv_eq⟩ := (unshearable_iff_parallel hvd3.le hv3).mp hunsh
  have hnormd_pos : 0 < Real.sqrt (v_d ⬝ᵥ v_d) := by
    rw [norm_sq_eq_sum_frameCoord_sq R_d v_d, hunsh.1, hunsh.2.1]
    simpa [Real.sqrt_sq hvd3.le] using hvd3
  have hRev : (elasticRot R R_d).1 *ᵥ v_d = Real.sqrt (v_d ⬝ᵥ v_d) • director R 2 := by
    calc (elasticRot R R_d).1 *ᵥ v_d
        = (elasticRot R R_d).1 *ᵥ (Real.sqrt (v_d ⬝ᵥ v_d) • director R_d 2) := by rw [← hvd_eq]
      _ = Real.sqrt (v_d ⬝ᵥ v_d) • director R 2 := by
          simp [Matrix.mulVec_smul, elasticRot, director_def, Submonoid.coe_mul,
            specialOrthogonal_inv_val, Matrix.mulVec_mulVec, Matrix.mul_assoc,
            specialOrthogonal_transpose_mul]
  have hv_rel : v = (Real.sqrt (v ⬝ᵥ v) / Real.sqrt (v_d ⬝ᵥ v_d)) •
      ((elasticRot R R_d).1 *ᵥ v_d) := by
    rw [hRev, smul_smul, div_mul_cancel₀ _ hnormd_pos.ne', ← hv_eq]
  refine ⟨hv_rel, ?_⟩
  rw [elasticTangent]; (conv_lhs => rw [hv_rel]); rw [sub_smul, one_smul]

/-- Vanishing of the elastic tangent strain `v_e = 0` iff `v = R_e v_d`. -/
@[simp]
theorem elasticTangent_eq_zero_iff (v v_d : Fin 3 → ℝ)
    (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    elasticTangent v v_d R R_d = 0 ↔ v = (elasticRot R R_d).1 *ᵥ v_d := by
  simp [elasticTangent, sub_eq_zero]

/-- Equations `(3.18)`–`(3.21)`: an inextensible and unshearable rod satisfies `v = R_e v_d`
(equivalently `v_e = 0`) and has fixed convected strains `v = v_d = e_3`, `v_e = 0`. -/
theorem inextensible_unshearable_iff {v v_d : Fin 3 → ℝ}
    {R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hvd3 : 0 ≤ frameCoord R_d v_d 2) (hv3 : 0 ≤ frameCoord R v 2) :
    (IsInextensible v v_d ∧ IsUnshearable v v_d R R_d) ↔
      frameCoord R v = ![0, 0, 1] ∧
      frameCoord R_d v_d = ![0, 0, 1] ∧
      elasticTangent v v_d R R_d = 0 := by
  constructor
  · rintro ⟨⟨hnd, hn⟩, hunsh⟩
    have hvd3_eq : frameCoord R_d v_d 2 = 1 := by
      have hsq := norm_sq_eq_sum_frameCoord_sq R_d v_d
      rw [hnd, hunsh.1, hunsh.2.1] at hsq; nlinarith
    have hv3_eq : frameCoord R v 2 = 1 := by
      have hsq := norm_sq_eq_sum_frameCoord_sq R v
      rw [hn, hunsh.2.2.1, hunsh.2.2.2] at hsq; nlinarith
    have hfc_v : frameCoord R v = ![0, 0, 1] := by
      ext k; fin_cases k <;> simp [hunsh.2.2.1, hunsh.2.2.2, hv3_eq]
    have hfc_vd : frameCoord R_d v_d = ![0, 0, 1] := by
      ext k; fin_cases k <;> simp [hunsh.1, hunsh.2.1, hvd3_eq]
    exact ⟨hfc_v, hfc_vd, by simpa [hnd, hn] using
      (unshearable_elasticTangent_eq hunsh (by linarith) hv3).2⟩
  · rintro ⟨hv_eq, hvd_eq, _⟩
    have hv_at : ∀ k : Fin 3, frameCoord R v k = ![0, 0, 1] k := fun k ↦ congrFun hv_eq k
    have hvd_at : ∀ k : Fin 3, frameCoord R_d v_d k = ![0, 0, 1] k := fun k ↦ congrFun hvd_eq k
    refine ⟨⟨?_, ?_⟩, ⟨hvd_at 0, hvd_at 1, hv_at 0, hv_at 1⟩⟩
    · rw [norm_sq_eq_sum_frameCoord_sq R_d v_d, hvd_at 0, hvd_at 1, hvd_at 2]; norm_num
    · rw [norm_sq_eq_sum_frameCoord_sq R v, hv_at 0, hv_at 1, hv_at 2]; norm_num

/-- Extended Section 3.4 characterization including `v = R_e v_d` and vanishing body-frame
elastic tangent coordinates `frameCoord R v_e = 0`. -/
theorem inextensible_unshearable_frameCoord_ve {v v_d : Fin 3 → ℝ}
    {R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hvd3 : 0 ≤ frameCoord R_d v_d 2) (hv3 : 0 ≤ frameCoord R v 2) :
    (IsInextensible v v_d ∧ IsUnshearable v v_d R R_d) ↔
      frameCoord R v = ![0, 0, 1] ∧
      frameCoord R_d v_d = ![0, 0, 1] ∧
      elasticTangent v v_d R R_d = 0 ∧
      v = (elasticRot R R_d).1 *ᵥ v_d ∧
      frameCoord R (elasticTangent v v_d R R_d) = 0 := by
  rw [inextensible_unshearable_iff hvd3 hv3]
  refine ⟨fun ⟨hv, hvd, hve⟩ ↦ ⟨hv, hvd, hve,
    (elasticTangent_eq_zero_iff v v_d R R_d).mp hve, by rw [hve, frameCoord_zero]⟩,
    fun ⟨hv, hvd, hve, _, _⟩ ↦ ⟨hv, hvd, hve⟩⟩

/-- Non-vacuity witness for the kinematic orientation, inextensibility, unshearability, and
nonzero-stretch hypotheses using concrete non-identity rotations in `SO(3)`. -/
theorem kinematics_nonvacuity_witness :
    ∃ (v v_d : Fin 3 → ℝ) (R R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      0 < frameCoord R v 2 ∧
      IsInextensible v v_d ∧
      IsUnshearable v v_d R R_d ∧
      v ≠ 0 := by
  let R : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    rotationOfDirectors ![0, 0, 1] ![1, 0, 0]
      (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three])
  let R_d : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    rotationOfDirectors ![0, 1, 0] ![0, 0, 1]
      (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three])
  refine ⟨director R 2, director R_d 2, R, R_d, ?_, ?_, ?_, ?_⟩
  · simp [frameCoord_apply, director_dot_director]
  · simp [IsInextensible, director_dot_director]
  · simp [IsUnshearable, frameCoord_apply, director_dot_director]
  · exact orientation_pos_stretch_ne_zero (R :=
    R) (by simp [frameCoord_apply, director_dot_director])

end Papers.arxiv_2304_04633
