module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomi Saleva, Jukka Tuomela, "A Method for
   Finding Exact Solutions to the 2D and 3D Euler-Boussinesq Equations in Lagrangian
   Coordinates", arXiv:2309.09692, https://arxiv.org/abs/2309.09692v1, DOI:
   https://doi.org/10.1007/s00021-023-00835-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09692.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4: Two-Dimensional Case ($m = 2$ and $m = 4$)
This module formalizes Section 4 of Tomi Saleva and Jukka Tuomela, *A Method for Finding Exact
Solutions to the 2D and 3D Euler--Boussinesq Equations in Lagrangian Coordinates*
(`arXiv:2309.09692v1`), covering two-dimensional separation-of-variables solutions for $m = 2$
(Section 4.1) and $m = 4$ Cases 1--4 (Section 4.2).
-/

public section

namespace Papers.arxiv_2309_09692
open Matrix BigOperators

/-! ### Helper lemmas for 2D matrices, minors, Wronskians, rotations, and separated flows -/

private lemma fin2_zero_ne_one : ¬((0 : Fin 2) = 1) := by decide
private lemma fin2_one_ne_zero : ¬((1 : Fin 2) = 0) := by decide
private lemma mat2x2_00 (a0 a1 b0 b1 : ℝ) :
    (Matrix.of ![![a0, a1], ![b0, b1]] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a0 := by rfl
private lemma mat2x2_01 (a0 a1 b0 b1 : ℝ) :
    (Matrix.of ![![a0, a1], ![b0, b1]] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = a1 := by rfl
private lemma mat2x2_10 (a0 a1 b0 b1 : ℝ) :
    (Matrix.of ![![a0, a1], ![b0, b1]] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = b0 := by rfl
private lemma mat2x2_11 (a0 a1 b0 b1 : ℝ) :
    (Matrix.of ![![a0, a1], ![b0, b1]] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = b1 := by rfl
private lemma mat2x4_00 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 0 0 = a0 := rfl
private lemma mat2x4_01 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 0 1 = a1 := rfl
private lemma mat2x4_02 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 0 2 = a2 := rfl
private lemma mat2x4_03 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 0 3 = a3 := rfl
private lemma mat2x4_10 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 1 0 = b0 := rfl
private lemma mat2x4_11 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 1 1 = b1 := rfl
private lemma mat2x4_12 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 1 2 = b2 := rfl
private lemma mat2x4_13 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (Matrix.of ![![a0, a1, a2, a3], ![b0, b1, b2, b3]] : Matrix (Fin 2) (Fin 4) ℝ) 1 3 = b3 := rfl
private lemma matrix_ext_fin2x2 {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by ext i j; fin_cases i <;> fin_cases j <;> assumption
private lemma matrix_ext_fin2x4 {M N : Matrix (Fin 2) (Fin 4) ℝ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2) (h03 : M 0 3 = N 0 3)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2) (h13 : M 1 3 = N 1 3) :
    M = N := by ext i j; fin_cases i <;> fin_cases j <;> assumption
private lemma eq_zero_of_add_sq_eq_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 :=
  ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg a, sq_nonneg b]),
   sq_eq_zero_iff.mp (by linarith [sq_nonneg a, sq_nonneg b])⟩
private lemma differentiableAt_coord {n : ℕ} (i : Fin n) (z : Fin n → ℝ) :
    DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ w i) z := (hasFDerivAt_apply i z).differentiableAt
private lemma differentiableAt_comp_coord {n : ℕ} (i : Fin n) {f : ℝ → ℝ} {z : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (z i)) : DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ f (w i)) z :=
  hf.comp z (differentiableAt_coord i z)
private lemma partialDeriv_comp_zero {f : ℝ → ℝ} {z : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f (z 0)) :
    partialDeriv 0 (fun w : Fin 2 → ℝ ↦ f (w 0)) z = deriv f (z 0) ∧
      partialDeriv 1 (fun w : Fin 2 → ℝ ↦ f (w 0)) z = 0 :=
  ⟨by rw [partialDeriv_comp_coord 0 0 hf]; simp, by rw [partialDeriv_comp_coord 1 0 hf]; simp⟩
private lemma partialDeriv_comp_one {f : ℝ → ℝ} {z : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f (z 1)) :
    partialDeriv 0 (fun w : Fin 2 → ℝ ↦ f (w 1)) z = 0 ∧
      partialDeriv 1 (fun w : Fin 2 → ℝ ↦ f (w 1)) z = deriv f (z 1) :=
  ⟨by rw [partialDeriv_comp_coord 0 1 hf]; simp, by rw [partialDeriv_comp_coord 1 1 hf]; simp⟩
private lemma partialDeriv_linear_zero (c : ℝ) (z : Fin 2 → ℝ) :
    partialDeriv 0 (fun w : Fin 2 → ℝ ↦ c * w 0) z = c ∧
      partialDeriv 1 (fun w : Fin 2 → ℝ ↦ c * w 0) z = 0 :=
  ⟨by rw [partialDeriv_const_mul 0 c (differentiableAt_coord 0 z), partialDeriv_id_apply]; simp,
   by rw [partialDeriv_const_mul 1 c (differentiableAt_coord 0 z), partialDeriv_id_apply]; simp⟩
private lemma partialDeriv_linear_one (c : ℝ) (z : Fin 2 → ℝ) :
    partialDeriv 0 (fun w : Fin 2 → ℝ ↦ c * w 1) z = 0 ∧
      partialDeriv 1 (fun w : Fin 2 → ℝ ↦ c * w 1) z = c :=
  ⟨by rw [partialDeriv_const_mul 0 c (differentiableAt_coord 1 z), partialDeriv_id_apply]; simp,
   by rw [partialDeriv_const_mul 1 c (differentiableAt_coord 1 z), partialDeriv_id_apply]; simp⟩
private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hfg : ∀ s, g s = f s) (hfg' : g' = f') : HasDerivAt g g' t := by
  rw [show g = f from funext hfg, hfg']; exact hf
private lemma hasDerivAt_pow_comp {f : ℝ → ℝ} {f' : ℝ} (n : ℕ) {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s) ^ n) ((n : ℝ) * (f t) ^ (n - 1) * f') t := by
  convert hf.pow n using 1
private lemma hasDerivAt_id_pow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ n) ((n : ℝ) * t ^ (n - 1)) t :=
  hasDerivAt_congr (hasDerivAt_pow_comp n (hasDerivAt_id t)) (fun _ ↦ rfl) (by simp)
private lemma hasDerivAt_one_div {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hft : f t ≠ 0) :
    HasDerivAt (fun s ↦ 1 / f s) (-deriv f t / (f t) ^ 2) t := by
  have heq : (fun s ↦ 1 / f s) = fun s ↦ (f s)⁻¹ := funext fun s ↦ one_div (f s)
  rw [heq]; exact hf.hasDerivAt.inv hft
private lemma spatialMinor2D_apply {m : ℕ} (v : (Fin 2 → ℝ) → (Fin m → ℝ))
    (i j : Fin m) (z : Fin 2 → ℝ) : spatialMinor2D v i j z =
      partialDeriv 0 (fun w ↦ v w i) z * partialDeriv 1 (fun w ↦ v w j) z -
        partialDeriv 1 (fun w ↦ v w i) z * partialDeriv 0 (fun w ↦ v w j) z := by
  rw [spatialMinor2D_def, det2Vec_def, spatialGrad_apply, spatialGrad_apply,
    spatialGrad_apply, spatialGrad_apply]
private lemma columnWronskian_fin_two {m : ℕ} (A : ℝ → Matrix (Fin 2) (Fin m) ℝ)
    (i j : Fin m) (t : ℝ) : columnWronskian A i j t =
      (deriv (fun s ↦ A s 0 i) t * A t 0 j + deriv (fun s ↦ A s 1 i) t * A t 1 j) -
        (deriv (fun s ↦ A s 0 j) t * A t 0 i + deriv (fun s ↦ A s 1 j) t * A t 1 i) := by
  rw [columnWronskian_def, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [matrixCol_apply, matrixTimeDeriv_apply]
private lemma separatedDet2D_fin_two (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (z : Fin 2 → ℝ) (t : ℝ) :
    separatedDet2D A v z t = matrixMinor2D A 0 1 t * spatialMinor2D v 0 1 z := by
  rw [separatedDet2D_def]; simp only [Fin.sum_univ_two, Fin.lt_def, Fin.val_zero, Fin.val_one]
  norm_num
private lemma separatedDet2D_fin_four (A : ℝ → Matrix (Fin 2) (Fin 4) ℝ)
    (v : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (z : Fin 2 → ℝ) (t : ℝ) : separatedDet2D A v z t =
      matrixMinor2D A 0 1 t * spatialMinor2D v 0 1 z +
        matrixMinor2D A 0 2 t * spatialMinor2D v 0 2 z +
        matrixMinor2D A 0 3 t * spatialMinor2D v 0 3 z +
        matrixMinor2D A 1 2 t * spatialMinor2D v 1 2 z +
        matrixMinor2D A 1 3 t * spatialMinor2D v 1 3 z +
        matrixMinor2D A 2 3 t * spatialMinor2D v 2 3 z := by
  rw [separatedDet2D_def]
  simp only [Fin.sum_univ_four, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
private lemma separatedCauchy2D_fin_two (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ρ : (Fin 2 → ℝ) → ℝ)
    (y : Fin 2 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ) : separatedCauchy2D A v ρ y z t =
      columnWronskian A 0 1 t * spatialMinor2D v 0 1 z +
        (y 0 t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 0) z) +
          y 1 t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 1) z)) := by
  rw [separatedCauchy2D_def]
  simp only [Fin.sum_univ_two, Fin.lt_def, Fin.val_zero, Fin.val_one]; norm_num
private lemma separatedCauchy2D_fin_four (A : ℝ → Matrix (Fin 2) (Fin 4) ℝ)
    (v : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (ρ : (Fin 2 → ℝ) → ℝ)
    (y : Fin 4 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ) : separatedCauchy2D A v ρ y z t =
      (columnWronskian A 0 1 t * spatialMinor2D v 0 1 z +
        columnWronskian A 0 2 t * spatialMinor2D v 0 2 z +
        columnWronskian A 0 3 t * spatialMinor2D v 0 3 z +
        columnWronskian A 1 2 t * spatialMinor2D v 1 2 z +
        columnWronskian A 1 3 t * spatialMinor2D v 1 3 z +
        columnWronskian A 2 3 t * spatialMinor2D v 2 3 z) +
      (y 0 t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 0) z) +
        y 1 t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 1) z) +
        y 2 t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 2) z) +
        y 3 t * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 3) z)) := by
  rw [separatedCauchy2D_def]
  simp only [Fin.sum_univ_four, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
@[simp] private lemma det2_rotMatrix2D_mul {m : ℕ} (θ : ℝ) (B : Matrix (Fin 2) (Fin m) ℝ)
    (i j : Fin m) : (rotMatrix2D θ * B) 0 i * (rotMatrix2D θ * B) 1 j -
      (rotMatrix2D θ * B) 1 i * (rotMatrix2D θ * B) 0 j =
    B 0 i * B 1 j - B 1 i * B 0 j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_zero_zero, rotMatrix2D_zero_one,
    rotMatrix2D_one_zero, rotMatrix2D_one_one]
  linear_combination (B 0 i * B 1 j - B 1 i * B 0 j) * Real.cos_sq_add_sin_sq θ
private lemma deriv_rotMatrix2D_mul_zero {m : ℕ} (θ : ℝ → ℝ)
    (B : ℝ → Matrix (Fin 2) (Fin m) ℝ) (k : Fin m) (t : ℝ) (hθ : DifferentiableAt ℝ θ t)
    (hB0 : DifferentiableAt ℝ (fun s ↦ B s 0 k) t) (hB1 : DifferentiableAt ℝ (fun s ↦ B s 1 k) t) :
    deriv (fun s ↦ (rotMatrix2D (θ s) * B s) 0 k) t =
      (deriv (fun s ↦ B s 0 k) t - deriv θ t * B t 1 k) * Real.cos (θ t) -
        (deriv (fun s ↦ B s 1 k) t + deriv θ t * B t 0 k) * Real.sin (θ t) := by
  have hcos := (Real.hasDerivAt_cos (θ t)).comp t hθ.hasDerivAt
  have hsin := ((Real.hasDerivAt_sin (θ t)).comp t hθ.hasDerivAt).neg
  have hfull : HasDerivAt (fun s ↦ (rotMatrix2D (θ s) * B s) 0 k) _ t :=
    hasDerivAt_congr ((hcos.mul hB0.hasDerivAt).add (hsin.mul hB1.hasDerivAt))
      (fun s ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]) rfl
  rw [hfull.deriv]; dsimp; ring
private lemma deriv_rotMatrix2D_mul_one {m : ℕ} (θ : ℝ → ℝ)
    (B : ℝ → Matrix (Fin 2) (Fin m) ℝ) (k : Fin m) (t : ℝ) (hθ : DifferentiableAt ℝ θ t)
    (hB0 : DifferentiableAt ℝ (fun s ↦ B s 0 k) t) (hB1 : DifferentiableAt ℝ (fun s ↦ B s 1 k) t) :
    deriv (fun s ↦ (rotMatrix2D (θ s) * B s) 1 k) t =
      (deriv (fun s ↦ B s 0 k) t - deriv θ t * B t 1 k) * Real.sin (θ t) +
        (deriv (fun s ↦ B s 1 k) t + deriv θ t * B t 0 k) * Real.cos (θ t) := by
  have hsin := (Real.hasDerivAt_sin (θ t)).comp t hθ.hasDerivAt
  have hcos := (Real.hasDerivAt_cos (θ t)).comp t hθ.hasDerivAt
  have hfull : HasDerivAt (fun s ↦ (rotMatrix2D (θ s) * B s) 1 k) _ t :=
    hasDerivAt_congr ((hsin.mul hB0.hasDerivAt).add (hcos.mul hB1.hasDerivAt))
      (fun s ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]) rfl
  rw [hfull.deriv]; dsimp; ring
private lemma columnWronskian_rotMatrix2D_mul {m : ℕ} (θ : ℝ → ℝ)
    (B : ℝ → Matrix (Fin 2) (Fin m) ℝ) (i j : Fin m) (t : ℝ) (hθ : DifferentiableAt ℝ θ t)
    (hBi0 : DifferentiableAt ℝ (fun s ↦ B s 0 i) t) (hBi1 : DifferentiableAt ℝ (fun s ↦ B s 1 i) t)
    (hBj0 : DifferentiableAt ℝ (fun s ↦ B s 0 j) t)
    (hBj1 : DifferentiableAt ℝ (fun s ↦ B s 1 j) t) :
    columnWronskian (fun s ↦ rotMatrix2D (θ s) * B s) i j t =
      columnWronskian B i j t + 2 * deriv θ t * matrixMinor2D B i j t := by
  rw [columnWronskian_fin_two, columnWronskian_fin_two, matrixMinor2D_apply,
    deriv_rotMatrix2D_mul_zero θ B i t hθ hBi0 hBi1,
    deriv_rotMatrix2D_mul_one θ B i t hθ hBi0 hBi1,
    deriv_rotMatrix2D_mul_zero θ B j t hθ hBj0 hBj1,
    deriv_rotMatrix2D_mul_one θ B j t hθ hBj0 hBj1]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_zero_zero, rotMatrix2D_zero_one,
    rotMatrix2D_one_zero, rotMatrix2D_one_one]
  linear_combination
    ((deriv (fun s ↦ B s 0 i) t * B t 0 j + deriv (fun s ↦ B s 1 i) t * B t 1 j) -
      (deriv (fun s ↦ B s 0 j) t * B t 0 i + deriv (fun s ↦ B s 1 j) t * B t 1 i) +
      2 * deriv θ t * (B t 0 i * B t 1 j - B t 1 i * B t 0 j)) * Real.cos_sq_add_sin_sq (θ t)
private lemma inv_fin_two_of_det_eq_one (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1) :
    M⁻¹ = Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]] := by
  rw [Matrix.inv_def, hM, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
private lemma det_jacobianMatrix_separatedFlow_fin_four (A : ℝ → Matrix (Fin 2) (Fin 4) ℝ)
    (v : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (z : Fin 2 → ℝ) (t : ℝ)
    (hv : ∀ k : Fin 4, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    (jacobianMatrix (fun w ↦ separatedFlow A v w t) z).det = separatedDet2D A v z t := by
  rw [jacobianMatrix_separatedFlow A v z t hv, Matrix.det_fin_two, separatedDet2D_fin_four]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, jacobianMatrix_apply, matrixMinor2D_apply,
    spatialMinor2D_apply]; ring
private lemma timeDeriv2Vec_separatedFlow_of_nhds {n m : ℕ}
    (A A1 : ℝ → Matrix (Fin n) (Fin m) ℝ) (A2 : Matrix (Fin n) (Fin m) ℝ)
    (v : (Fin n → ℝ) → (Fin m → ℝ)) (t : ℝ)
    (hA1 : ∀ᶠ s in nhds t, ∀ i j, HasDerivAt (fun τ ↦ A τ i j) (A1 s i j) s)
    (hA2 : ∀ i j, HasDerivAt (fun s ↦ A1 s i j) (A2 i j) t) (w : Fin n → ℝ) :
    timeDeriv2Vec (separatedFlow A v) w t = A2.mulVec (v w) := by
  ext i; rw [timeDeriv2Vec_apply, Matrix.mulVec, dotProduct]
  have hnear : (fun s ↦ deriv (fun τ ↦ separatedFlow A v w τ i) s) =ᶠ[nhds t]
      fun s ↦ ∑ j : Fin m, A1 s i j * v w j := by
    filter_upwards [hA1] with s hs
    have hsum : HasDerivAt (∑ j : Fin m, fun τ ↦ A τ i j * v w j)
        (∑ j : Fin m, A1 s i j * v w j) s :=
      HasDerivAt.sum fun j _ ↦ (hs i j).mul_const (v w j)
    have heq : (fun τ ↦ separatedFlow A v w τ i) = ∑ j : Fin m, fun τ ↦ A τ i j * v w j := by
      ext τ; simp [separatedFlow_apply]
    rw [heq, hsum.deriv]
  have hd2 : HasDerivAt (fun s ↦ deriv (fun τ ↦ separatedFlow A v w τ i) s)
      (∑ j : Fin m, A2 i j * v w j) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hnear
    convert HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hA2 i j).mul_const (v w j) using 1
    ext s; simp
  exact hd2.deriv
private lemma vorticityLHS2D_separatedFlow_of_timeDeriv2Vec
    (A : ℝ → Matrix (Fin 2) (Fin 4) ℝ) (A2 : Matrix (Fin 2) (Fin 4) ℝ)
    (v : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (ρ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hacc : ∀ w, timeDeriv2Vec (separatedFlow A v) w t = A2.mulVec (v w))
    (hv : ∀ k : Fin 4, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    vorticityLHS2D (separatedFlow A v) ρ z t = ((A2 0 0 * A t 0 1 + A2 1 0 * A t 1 1) -
        (A2 0 1 * A t 0 0 + A2 1 1 * A t 1 0)) * spatialMinor2D v 0 1 z +
      ((A2 0 0 * A t 0 2 + A2 1 0 * A t 1 2) -
        (A2 0 2 * A t 0 0 + A2 1 2 * A t 1 0)) * spatialMinor2D v 0 2 z +
      ((A2 0 0 * A t 0 3 + A2 1 0 * A t 1 3) -
        (A2 0 3 * A t 0 0 + A2 1 3 * A t 1 0)) * spatialMinor2D v 0 3 z +
      ((A2 0 1 * A t 0 2 + A2 1 1 * A t 1 2) -
        (A2 0 2 * A t 0 1 + A2 1 2 * A t 1 1)) * spatialMinor2D v 1 2 z +
      ((A2 0 1 * A t 0 3 + A2 1 1 * A t 1 3) -
        (A2 0 3 * A t 0 1 + A2 1 3 * A t 1 1)) * spatialMinor2D v 1 3 z +
      ((A2 0 2 * A t 0 3 + A2 1 2 * A t 1 3) -
        (A2 0 3 * A t 0 2 + A2 1 3 * A t 1 2)) * spatialMinor2D v 2 3 z +
      (A t 1 0 * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 0) z) +
        A t 1 1 * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 1) z) +
        A t 1 2 * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 2) z) +
        A t 1 3 * det2Vec (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 3) z)) := by
  rw [vorticityLHS2D_def, Fin.sum_univ_two]
  have h2eq : ∀ r : Fin 2, (fun w ↦ timeDeriv2Vec (separatedFlow A v) w t r) =
      fun w ↦ ∑ j : Fin 4, A2 r j * v w j := by
    intro r; ext w; rw [hacc w]; simp [Matrix.mulVec, dotProduct]
  have h0eq : ∀ r : Fin 2, (fun w ↦ separatedFlow A v w t r) =
      fun w ↦ ∑ j : Fin 4, A t r j * v w j := by
    intro r; ext w; rw [separatedFlow_apply]
  have hgrad2 : ∀ r : Fin 2, spatialGrad (fun w ↦ timeDeriv2Vec (separatedFlow A v) w t r) z =
      ∑ j : Fin 4, A2 r j • spatialGrad (fun w ↦ v w j) z := by
    intro r; rw [h2eq r, spatialGrad_sum Finset.univ (fun k _ ↦ (hv k).const_mul _)]
    exact Finset.sum_congr rfl fun k _ ↦ spatialGrad_const_mul (A2 r k) (hv k)
  have hgrad0 : ∀ r : Fin 2, spatialGrad (fun w ↦ separatedFlow A v w t r) z =
      ∑ j : Fin 4, A t r j • spatialGrad (fun w ↦ v w j) z := by
    intro r; rw [h0eq r, spatialGrad_sum Finset.univ (fun k _ ↦ (hv k).const_mul _)]
    exact Finset.sum_congr rfl fun k _ ↦ spatialGrad_const_mul (A t r k) (hv k)
  rw [hgrad2 0, hgrad0 0, hgrad2 1, hgrad0 1]
  simp only [det2Vec_def, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    spatialMinor2D_apply, spatialGrad_apply]; ring

/-! ### Section 4.1: Case $n = 2, m = 2$ -/

/-- First part of Eq. (4.1) (`\label{2x2}`, `main.tex:401`): for $m = 2$ and $v(z) = z$, the
separated determinant expansion is $a_{11} a_{22} - a_{12} a_{21}$. -/
theorem separatedDet2D_id (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ) (t : ℝ) :
    separatedDet2D A id z t = A t 0 0 * A t 1 1 - A t 0 1 * A t 1 0 := by
  rw [separatedDet2D_fin_two, matrixMinor2D_apply, spatialMinor2D_apply]
  change (A t 0 0 * A t 1 1 - A t 1 0 * A t 0 1) *
    (partialDeriv 0 (fun w : Fin 2 → ℝ ↦ w 0) z * partialDeriv 1 (fun w : Fin 2 → ℝ ↦ w 1) z -
      partialDeriv 1 (fun w : Fin 2 → ℝ ↦ w 0) z * partialDeriv 0 (fun w : Fin 2 → ℝ ↦ w 1) z) = _
  simp only [partialDeriv_id_apply, fin2_zero_ne_one, fin2_one_ne_zero, ite_true, ite_false]; ring
/-- For $m = 2$ and $v(z) = z$, `separatedDet2D A id z t` equals `(A t).det`. -/
theorem separatedDet2D_id_eq_det (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ) (t : ℝ) :
    separatedDet2D A id z t = (A t).det := by rw [separatedDet2D_id, Matrix.det_fin_two]
/-- Second part of Eq. (4.1) (`\label{2x2}`, `main.tex:402`): for $m = 2$ and $v(z) = z$, the
separated 2D Cauchy invariant expands as $a_{11}' a_{12} - a_{12}' a_{11} + a_{21}' a_{22} -
a_{22}' a_{21} - y_1 \rho_{01} + y_2 \rho_{10}$. -/
theorem separatedCauchy2D_id (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (ρ : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ) :
    separatedCauchy2D A id ρ y z t =
      (deriv (fun s ↦ A s 0 0) t * A t 0 1 - deriv (fun s ↦ A s 0 1) t * A t 0 0 +
        deriv (fun s ↦ A s 1 0) t * A t 1 1 - deriv (fun s ↦ A s 1 1) t * A t 1 0) -
        y 0 t * partialDeriv 1 ρ z + y 1 t * partialDeriv 0 ρ z := by
  rw [separatedCauchy2D_fin_two, columnWronskian_fin_two, spatialMinor2D_apply,
    det2Vec_def, det2Vec_def]; simp only [spatialGrad_apply]
  have hid0 : (fun w : Fin 2 → ℝ ↦ id w 0) = fun w ↦ w 0 := by rfl
  have hid1 : (fun w : Fin 2 → ℝ ↦ id w 1) = fun w ↦ w 1 := by rfl
  rw [hid0, hid1]
  simp only [partialDeriv_id_apply, fin2_zero_ne_one, fin2_one_ne_zero, ite_true, ite_false]; ring
/-- Upper-triangular $2 \times 2$ matrix family for Subcase 4.1a ($a_{21} = 0$,
`main.tex:408-413`). -/
noncomputable def twoByTwoUpperMatrix (a₁₂ a₂₂ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / a₂₂ t, a₁₂ t], ![0, a₂₂ t]]
lemma twoByTwoUpperMatrix_def (a₁₂ a₂₂) (t) :
    twoByTwoUpperMatrix a₁₂ a₂₂ t = Matrix.of ![![1 / a₂₂ t, a₁₂ t], ![0, a₂₂ t]] := by rfl
@[simp] lemma twoByTwoUpperMatrix_zero_zero (a₁₂ a₂₂) (t) :
    twoByTwoUpperMatrix a₁₂ a₂₂ t 0 0 = 1 / a₂₂ t := by rfl
@[simp] lemma twoByTwoUpperMatrix_zero_one (a₁₂ a₂₂) (t) :
    twoByTwoUpperMatrix a₁₂ a₂₂ t 0 1 = a₁₂ t := by rfl
@[simp] lemma twoByTwoUpperMatrix_one_zero (a₁₂ a₂₂) (t) :
    twoByTwoUpperMatrix a₁₂ a₂₂ t 1 0 = 0 := by rfl
@[simp] lemma twoByTwoUpperMatrix_one_one (a₁₂ a₂₂) (t) :
    twoByTwoUpperMatrix a₁₂ a₂₂ t 1 1 = a₂₂ t := by rfl
/-- The upper-triangular $2 \times 2$ matrix satisfies $\det A(t) = 1$ when $a_{22}(t) \ne 0$
(`main.tex:410`). -/
theorem det_twoByTwoUpperMatrix (a₁₂ a₂₂ : ℝ → ℝ) (t : ℝ) (ha : a₂₂ t ≠ 0) :
    (twoByTwoUpperMatrix a₁₂ a₂₂ t).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [twoByTwoUpperMatrix_zero_zero, twoByTwoUpperMatrix_one_one,
    twoByTwoUpperMatrix_zero_one, twoByTwoUpperMatrix_one_zero]; field_simp; ring
/-- Wronskian identity for Subcase 4.1a (`main.tex:411-413`). -/
theorem twoByTwoUpperMatrix_wronskian_eq (a₁₂ a₂₂ y₂ : ℝ → ℝ) (c₀ c t : ℝ)
    (ha : a₂₂ t ≠ 0) (ha₁₂ : DifferentiableAt ℝ a₁₂ t) (ha₂₂ : DifferentiableAt ℝ a₂₂ t)
    (hode : deriv (fun s ↦ a₁₂ s * a₂₂ s) t = (c₀ * y₂ t - c) * (a₂₂ t) ^ 2) :
    deriv (fun s ↦ 1 / a₂₂ s) t * a₁₂ t - deriv a₁₂ t * (1 / a₂₂ t) + c₀ * y₂ t = c := by
  have hinv := hasDerivAt_one_div ha₂₂ ha
  have hmul : HasDerivAt (fun s ↦ a₁₂ s * a₂₂ s)
      (deriv a₁₂ t * a₂₂ t + a₁₂ t * deriv a₂₂ t) t := ha₁₂.hasDerivAt.mul ha₂₂.hasDerivAt
  rw [hinv.deriv]; rw [hmul.deriv] at hode
  apply mul_right_cancel₀ (pow_ne_zero 2 ha)
  calc (-deriv a₂₂ t / (a₂₂ t) ^ 2 * a₁₂ t - deriv a₁₂ t * (1 / a₂₂ t) + c₀ * y₂ t) * (a₂₂ t) ^ 2
      = -(deriv a₁₂ t * a₂₂ t + a₁₂ t * deriv a₂₂ t) + c₀ * y₂ t * (a₂₂ t) ^ 2 := by
        field_simp; ring
    _ = -((c₀ * y₂ t - c) * (a₂₂ t) ^ 2) + c₀ * y₂ t * (a₂₂ t) ^ 2 := by rw [hode]
    _ = c * (a₂₂ t) ^ 2 := by ring
/-- Eulerian inverse flow map and density $\rho \circ \varphi^{-1}$ for Subcase 4.1a
(`main.tex:415`). -/
theorem eulerianDensity_twoByTwoUpperMatrix (a₁₂ a₂₂ f : ℝ → ℝ) (c₀ t : ℝ)
    (z x : Fin 2 → ℝ) (ha : a₂₂ t ≠ 0) (hx : x = (twoByTwoUpperMatrix a₁₂ a₂₂ t).mulVec z) :
    z 0 = a₂₂ t * x 0 - a₁₂ t * x 1 ∧ z 1 = x 1 / a₂₂ t ∧
      c₀ * z 0 + f (z 1) = c₀ * (a₂₂ t * x 0 - a₁₂ t * x 1) + f (x 1 / a₂₂ t) := by
  have hx0 : x 0 = 1 / a₂₂ t * z 0 + a₁₂ t * z 1 := by
    rw [hx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; rfl
  have hx1 : x 1 = a₂₂ t * z 1 := by rw [hx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp
  have hz1 : z 1 = x 1 / a₂₂ t := by rw [hx1, mul_div_cancel_left₀ (z 1) ha]
  have hz0 : z 0 = a₂₂ t * x 0 - a₁₂ t * x 1 := by rw [hx0, hx1]; field_simp; ring
  exact ⟨hz0, hz1, by rw [hz0, hz1]⟩
/-- Explicit Eulerian velocity matrix $A'(t) A(t)^{-1}$ for Subcase 4.1a (`main.tex:416-418`). -/
theorem eulerianVelocityMatrix_twoByTwoUpperMatrix (a₁₂ a₂₂ y₂ : ℝ → ℝ) (c₀ c t : ℝ)
    (ha : a₂₂ t ≠ 0) (ha₁₂ : DifferentiableAt ℝ a₁₂ t) (ha₂₂ : DifferentiableAt ℝ a₂₂ t)
    (hode : deriv (fun s ↦ a₁₂ s * a₂₂ s) t = (c₀ * y₂ t - c) * (a₂₂ t) ^ 2) :
    matrixTimeDeriv (twoByTwoUpperMatrix a₁₂ a₂₂) t * (twoByTwoUpperMatrix a₁₂ a₂₂ t)⁻¹ =
      Matrix.of ![![-deriv a₂₂ t / a₂₂ t, c₀ * y₂ t - c], ![0, deriv a₂₂ t / a₂₂ t]] := by
  rw [inv_fin_two_of_det_eq_one _ (det_twoByTwoUpperMatrix a₁₂ a₂₂ t ha)]
  have hinv := (hasDerivAt_one_div ha₂₂ ha).deriv
  have hw := twoByTwoUpperMatrix_wronskian_eq a₁₂ a₂₂ y₂ c₀ c t ha ha₁₂ ha₂₂ hode
  refine matrix_ext_fin2x2 ?_ ?_ ?_ ?_
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, matrixTimeDeriv_apply,
      twoByTwoUpperMatrix_zero_zero, twoByTwoUpperMatrix_zero_one, twoByTwoUpperMatrix_one_zero,
      twoByTwoUpperMatrix_one_one, mat2x2_00, mat2x2_10, hinv]; field_simp; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, matrixTimeDeriv_apply,
      twoByTwoUpperMatrix_zero_zero, twoByTwoUpperMatrix_zero_one, twoByTwoUpperMatrix_one_zero,
      twoByTwoUpperMatrix_one_one, mat2x2_01, mat2x2_11]; linarith
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, matrixTimeDeriv_apply,
      twoByTwoUpperMatrix_one_zero, twoByTwoUpperMatrix_one_one, twoByTwoUpperMatrix_zero_zero,
      twoByTwoUpperMatrix_zero_one, mat2x2_01, mat2x2_11, deriv_const]; field_simp; ring
/-- Rotated $2 \times 2$ matrix family for Subcase 4.1b (`main.tex:423-430`). -/
noncomputable def twoByTwoRotatedMatrix (θ b ℓ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMatrix2D (θ t) * Matrix.of ![![b t, ℓ t * b t], ![0, 1 / b t]]
lemma twoByTwoRotatedMatrix_def (θ b ℓ : ℝ → ℝ) (t : ℝ) : twoByTwoRotatedMatrix θ b ℓ t =
      rotMatrix2D (θ t) * Matrix.of ![![b t, ℓ t * b t], ![0, 1 / b t]] := by rfl
/-- The $(2, 1)$-entry $a_{21}(t)$ of `twoByTwoRotatedMatrix` equals $b(t)\sin(\theta(t))$
(`main.tex:436`). -/
theorem twoByTwoRotatedMatrix_one_zero (θ b ℓ : ℝ → ℝ) (t : ℝ) :
    twoByTwoRotatedMatrix θ b ℓ t 1 0 = b t * Real.sin (θ t) := by
  simp only [twoByTwoRotatedMatrix, Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_one_zero,
    rotMatrix2D_one_one, mat2x2_00, mat2x2_10]; ring
/-- The rotated $2 \times 2$ matrix satisfies $\det A(t) = 1$ when $b(t) \ne 0$ (`main.tex:432`).
-/
theorem det_twoByTwoRotatedMatrix (θ b ℓ : ℝ → ℝ) (t : ℝ) (hb : b t ≠ 0) :
    (twoByTwoRotatedMatrix θ b ℓ t).det = 1 := by
  rw [twoByTwoRotatedMatrix_def, Matrix.det_mul, det_rotMatrix2D, one_mul, Matrix.det_fin_two]
  simp only [mat2x2_00, mat2x2_01, mat2x2_10, mat2x2_11]; field_simp; ring
/-- Column Wronskian $Q_{12}(t) = 2\theta'(t) - b(t)^2 \ell'(t)$ for Subcase 4.1b
(`main.tex:434`). -/
theorem columnWronskian_twoByTwoRotatedMatrix (θ b ℓ : ℝ → ℝ) (t : ℝ) (hbt : b t ≠ 0)
    (hθ : DifferentiableAt ℝ θ t) (hb : DifferentiableAt ℝ b t) (hℓ : DifferentiableAt ℝ ℓ t) :
    columnWronskian (twoByTwoRotatedMatrix θ b ℓ) 0 1 t =
      2 * deriv θ t - (b t) ^ 2 * deriv ℓ t := by
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![b s, ℓ s * b s], ![0, 1 / b s]]
  have hB11 : DifferentiableAt ℝ (fun s ↦ B s 1 1) t := (hasDerivAt_one_div hb hbt).differentiableAt
  have hrot := columnWronskian_rotMatrix2D_mul θ B 0 1 t hθ
    hb (differentiableAt_const 0) (hℓ.mul hb) hB11
  have hA : twoByTwoRotatedMatrix θ b ℓ = fun s ↦ rotMatrix2D (θ s) * B s :=
    funext (twoByTwoRotatedMatrix_def θ b ℓ)
  rw [hA, hrot, columnWronskian_fin_two, matrixMinor2D_apply]
  have hmul : deriv (fun s ↦ B s 0 1) t = deriv ℓ t * b t + ℓ t * deriv b t :=
    (hℓ.hasDerivAt.mul hb.hasDerivAt).deriv
  have h00 : deriv (fun s ↦ B s 0 0) t = deriv b t := by rfl
  have h10 : deriv (fun s ↦ B s 1 0) t = 0 := deriv_const t 0
  rw [hmul, h00, h10]; simp only [B, mat2x2_00, mat2x2_01, mat2x2_10, mat2x2_11]; field_simp; ring
/-- Separated Cauchy invariant formula for Subcase 4.1b (`main.tex:433-435`). -/
theorem separatedCauchy2D_twoByTwoRotatedMatrix (θ b ℓ : ℝ → ℝ) (c₀ : ℝ)
    (y : Fin 2 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ) (hbt : b t ≠ 0)
    (hθ : DifferentiableAt ℝ θ t) (hb : DifferentiableAt ℝ b t) (hℓ : DifferentiableAt ℝ ℓ t) :
    separatedCauchy2D (twoByTwoRotatedMatrix θ b ℓ) id (fun w ↦ c₀ * w 1) y z t =
      2 * deriv θ t - (b t) ^ 2 * deriv ℓ t - c₀ * y 0 t := by
  obtain ⟨hp0, hp1⟩ := partialDeriv_linear_one c₀ z
  rw [separatedCauchy2D_fin_two, columnWronskian_twoByTwoRotatedMatrix θ b ℓ t hbt hθ hb hℓ,
    spatialMinor2D_apply, det2Vec_def, det2Vec_def]; simp only [spatialGrad_apply, hp0, hp1]
  have hid0 : (fun w : Fin 2 → ℝ ↦ id w 0) = fun w ↦ w 0 := by rfl
  have hid1 : (fun w : Fin 2 → ℝ ↦ id w 1) = fun w ↦ w 1 := by rfl
  rw [hid0, hid1]
  simp only [partialDeriv_id_apply, fin2_zero_ne_one, fin2_one_ne_zero, ite_true, ite_false]; ring
/-- Eulerian density formula $\rho \circ \varphi^{-1}$ for Subcase 4.1b (`main.tex:438-439`). -/
theorem eulerianDensity_twoByTwoRotatedMatrix (θ b ℓ : ℝ → ℝ) (c₀ t : ℝ)
    (z x : Fin 2 → ℝ) (hb : b t ≠ 0) (hx : x = (twoByTwoRotatedMatrix θ b ℓ t).mulVec z) :
    c₀ * z 1 = c₀ * b t * (Real.cos (θ t) * x 1 - Real.sin (θ t) * x 0) := by
  have hx0 : x 0 =
      Real.cos (θ t) * (b t * z 0 + ℓ t * b t * z 1) - Real.sin (θ t) * (1 / b t * z 1) := by
    rw [hx, twoByTwoRotatedMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_zero_zero, rotMatrix2D_zero_one,
      mat2x2_00, mat2x2_01, mat2x2_10, mat2x2_11]; ring
  have hx1 : x 1 =
      Real.sin (θ t) * (b t * z 0 + ℓ t * b t * z 1) + Real.cos (θ t) * (1 / b t * z 1) := by
    rw [hx, twoByTwoRotatedMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix2D_one_zero, rotMatrix2D_one_one,
      mat2x2_00, mat2x2_01, mat2x2_10, mat2x2_11]; ring
  have hcomb : Real.cos (θ t) * x 1 - Real.sin (θ t) * x 0 = 1 / b t * z 1 := by
    rw [hx0, hx1]; linear_combination (1 / b t * z 1) * Real.cos_sq_add_sin_sq (θ t)
  rw [hcomb]; field_simp
/-- Eulerian velocity matrix decomposition $A'(t) A(t)^{-1}$ for Subcase 4.1b
(`main.tex:440-450`). -/
theorem eulerianVelocityMatrix_twoByTwoRotatedMatrix (θ b ℓ y₁ : ℝ → ℝ) (c₀ c t : ℝ)
    (hb : b t ≠ 0) (hθ : DifferentiableAt ℝ θ t) (hb' : DifferentiableAt ℝ b t)
    (hℓ : DifferentiableAt ℝ ℓ t) (hode : (b t) ^ 2 * deriv ℓ t = 2 * deriv θ t - c - c₀ * y₁ t) :
    matrixTimeDeriv (twoByTwoRotatedMatrix θ b ℓ) t * (twoByTwoRotatedMatrix θ b ℓ t)⁻¹ =
      rotMatrix2D (2 * θ t) *
        Matrix.of ![![deriv b t / b t, deriv θ t], ![deriv θ t, -deriv b t / b t]] +
        (c₀ * y₁ t + c) • Matrix.of ![![Real.sin (θ t) * Real.cos (θ t), -(Real.cos (θ t)) ^ 2],
            ![(Real.sin (θ t)) ^ 2, -Real.sin (θ t) * Real.cos (θ t)]] := by
  rw [inv_fin_two_of_det_eq_one _ (det_twoByTwoRotatedMatrix θ b ℓ t hb)]
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![b s, ℓ s * b s], ![0, 1 / b s]]
  have hB11 : DifferentiableAt ℝ (fun s ↦ B s 1 1) t :=
    (hasDerivAt_one_div hb' hb).differentiableAt
  have hd00 := deriv_rotMatrix2D_mul_zero θ B 0 t hθ hb' (differentiableAt_const 0)
  have hd10 := deriv_rotMatrix2D_mul_one θ B 0 t hθ hb' (differentiableAt_const 0)
  have hd01 := deriv_rotMatrix2D_mul_zero θ B 1 t hθ (hℓ.mul hb') hB11
  have hd11 := deriv_rotMatrix2D_mul_one θ B 1 t hθ (hℓ.mul hb') hB11
  have hmul : deriv (fun s ↦ B s 0 1) t = deriv ℓ t * b t + ℓ t * deriv b t :=
    (hℓ.hasDerivAt.mul hb'.hasDerivAt).deriv
  have hinv : deriv (fun s ↦ B s 1 1) t = -deriv b t / (b t) ^ 2 :=
    (hasDerivAt_one_div hb' hb).deriv
  have h00 : deriv (fun s ↦ B s 0 0) t = deriv b t := by rfl
  have h10 : deriv (fun s ↦ B s 1 0) t = 0 := deriv_const t 0
  rw [h00, h10] at hd00 hd10; rw [hmul, hinv] at hd01 hd11
  have hℓ_eq : deriv ℓ t = (2 * deriv θ t - c - c₀ * y₁ t) / (b t) ^ 2 := by
    rw [← hode, mul_div_cancel_left₀ _ (pow_ne_zero 2 hb)]
  rw [funext (twoByTwoRotatedMatrix_def θ b ℓ)]
  refine matrix_ext_fin2x2 ?_ ?_ ?_ ?_ <;>
  · rw [Matrix.mul_apply, Fin.sum_univ_two, matrixTimeDeriv_apply, matrixTimeDeriv_apply]
    try rw [hd00, hd01]
    try rw [hd10, hd11]
    rw [hℓ_eq]
    simp only [B, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two,
      rotMatrix2D_zero_zero, rotMatrix2D_zero_one, rotMatrix2D_one_zero, rotMatrix2D_one_one,
      mat2x2_00, mat2x2_01, mat2x2_10, mat2x2_11, Real.cos_two_mul', Real.sin_two_mul,
      smul_eq_mul]; field_simp; ring

/-! ### Section 4.2.1: Case $n = 2, m = 4$, Case 1 -/

/-- Spatial vector $v(z) = (z_1, z_2, f^1(z), f^2(z)) \in \mathbb{R}^4$ for Section 4.2.1 (Case 1,
`main.tex:472`). -/
def spatialVec2DCase1 (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![z 0, z 1, f₁ z, f₂ z]
lemma spatialVec2DCase1_def (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) :
    spatialVec2DCase1 f₁ f₂ z = ![z 0, z 1, f₁ z, f₂ z] := by rfl
@[simp] lemma spatialVec2DCase1_zero (f₁ f₂) (z) : spatialVec2DCase1 f₁ f₂ z 0 = z 0 := by rfl
@[simp] lemma spatialVec2DCase1_one (f₁ f₂) (z) : spatialVec2DCase1 f₁ f₂ z 1 = z 1 := by rfl
@[simp] lemma spatialVec2DCase1_two (f₁ f₂) (z) : spatialVec2DCase1 f₁ f₂ z 2 = f₁ z := by rfl
@[simp] lemma spatialVec2DCase1_three (f₁ f₂) (z) : spatialVec2DCase1 f₁ f₂ z 3 = f₂ z := by rfl
/-- Anti-CR spatial minor relations $g_{12} = 1$, $g_{13} + g_{24} = 0$, $g_{14} - g_{23} = 0$,
and $g_{34} = -|\nabla f^1|^2$ (`main.tex:461, 472`). -/
theorem spatialMinor2D_spatialVec2DCase1_of_isAntiCRPair (D : Set (Fin 2 → ℝ))
    (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) (hCR : IsAntiCRPair D f₁ f₂) (hz : z ∈ D) :
    spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 1 z = 1 ∧
      spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 2 z +
        spatialMinor2D (spatialVec2DCase1 f₁ f₂) 1 3 z = 0 ∧
      spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 3 z -
        spatialMinor2D (spatialVec2DCase1 f₁ f₂) 1 2 z = 0 ∧
      spatialMinor2D (spatialVec2DCase1 f₁ f₂) 2 3 z =
        -((partialDeriv 0 f₁ z) ^ 2 + (partialDeriv 1 f₁ z) ^ 2) := by
  obtain ⟨h1, h2⟩ := (isAntiCRPair_iff D f₁ f₂).mp hCR z hz
  simp only [spatialMinor2D_apply, spatialVec2DCase1_zero, spatialVec2DCase1_one,
    spatialVec2DCase1_two, spatialVec2DCase1_three, partialDeriv_id_apply, fin2_zero_ne_one,
    fin2_one_ne_zero, ite_true, ite_false]
  have hf20 : partialDeriv 0 f₂ z = partialDeriv 1 f₁ z := by linarith
  have hf21 : partialDeriv 1 f₂ z = -partialDeriv 0 f₁ z := by linarith
  rw [hf20, hf21]; exact ⟨by ring, by ring, by ring, by ring⟩
/-- Reduced $2 \times 4$ matrix family $A(t)$ for Section 4.2.1 (Case 1, `main.tex:474-480`). -/
noncomputable def matrix2DCase1 (θ b₁₁ b₁₂ μ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  rotMatrix2D (θ t) * Matrix.of ![![b₁₁ t, b₁₂ t, Real.cos (μ t) * b₁₁ t + Real.sin (μ t) * b₁₂ t,
        Real.cos (μ t) * b₁₂ t - Real.sin (μ t) * b₁₁ t],
      ![0, 1 / b₁₁ t, Real.sin (μ t) / b₁₁ t, Real.cos (μ t) / b₁₁ t]]
lemma matrix2DCase1_def (θ b₁₁ b₁₂ μ : ℝ → ℝ) (t : ℝ) : matrix2DCase1 θ b₁₁ b₁₂ μ t =
      rotMatrix2D (θ t) *
        Matrix.of ![![b₁₁ t, b₁₂ t, Real.cos (μ t) * b₁₁ t + Real.sin (μ t) * b₁₂ t,
            Real.cos (μ t) * b₁₂ t - Real.sin (μ t) * b₁₁ t],
          ![0, 1 / b₁₁ t, Real.sin (μ t) / b₁₁ t, Real.cos (μ t) / b₁₁ t]] := by rfl
/-- Incompressibility determinant formula for Case 1 (`main.tex:484`): $\det(d\varphi) = 1 -
|\nabla f^1(z)|^2$. -/
theorem separatedDet2D_matrix2DCase1 (D : Set (Fin 2 → ℝ)) (f₁ f₂ : (Fin 2 → ℝ) → ℝ)
    (θ b₁₁ b₁₂ μ : ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hCR : IsAntiCRPair D f₁ f₂) (hz : z ∈ D) (hb : b₁₁ t ≠ 0) :
    separatedDet2D (matrix2DCase1 θ b₁₁ b₁₂ μ) (spatialVec2DCase1 f₁ f₂) z t =
      1 - ((partialDeriv 0 f₁ z) ^ 2 + (partialDeriv 1 f₁ z) ^ 2) := by
  obtain ⟨hg01, hg02, hg03, hg23⟩ :=
    spatialMinor2D_spatialVec2DCase1_of_isAntiCRPair D f₁ f₂ z hCR hz
  rw [separatedDet2D_fin_four]
  simp only [matrixMinor2D_apply, matrix2DCase1_def, det2_rotMatrix2D_mul, mat2x4_00, mat2x4_01,
    mat2x4_02, mat2x4_03, mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13, hg01, hg23]
  have h13 : spatialMinor2D (spatialVec2DCase1 f₁ f₂) 1 3 z =
      -spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 2 z := by linarith
  have h12 : spatialMinor2D (spatialVec2DCase1 f₁ f₂) 1 2 z =
      spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 3 z := by linarith
  rw [h13, h12]; field_simp; ring_nf; rw [show Real.sin (μ t) ^ 2 = 1 - Real.cos (μ t) ^ 2 by
    linarith [Real.cos_sq_add_sin_sq (μ t)]]; ring
/-- Separated Cauchy invariant decomposition for Case 1 with $\rho(z) = c_0 z_2$
(`main.tex:490-491`). -/
theorem separatedCauchy2D_spatialVec2DCase1 (D : Set (Fin 2 → ℝ))
    (A : ℝ → Matrix (Fin 2) (Fin 4) ℝ) (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (c₀ : ℝ)
    (y : Fin 4 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ) (hCR : IsAntiCRPair D f₁ f₂) (hz : z ∈ D) :
    separatedCauchy2D A (spatialVec2DCase1 f₁ f₂) (fun w ↦ c₀ * w 1) y z t =
      (columnWronskian A 0 1 t - c₀ * y 0 t) * spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 1 z +
        columnWronskian A 2 3 t * spatialMinor2D (spatialVec2DCase1 f₁ f₂) 2 3 z +
        (columnWronskian A 0 2 t - columnWronskian A 1 3 t - c₀ * y 3 t) *
          spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 2 z +
        (columnWronskian A 0 3 t + columnWronskian A 1 2 t + c₀ * y 2 t) *
          spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 3 z := by
  obtain ⟨hg01, hg02, hg03, _⟩ :=
    spatialMinor2D_spatialVec2DCase1_of_isAntiCRPair D f₁ f₂ z hCR hz
  obtain ⟨hcr1, hcr2⟩ := (isAntiCRPair_iff D f₁ f₂).mp hCR z hz
  obtain ⟨hp0, hp1⟩ := partialDeriv_linear_one c₀ z
  rw [separatedCauchy2D_fin_four]
  have hg02_val : spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 2 z = partialDeriv 1 f₁ z := by
    simp [spatialMinor2D_apply]
  have hg03_val : spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 3 z = partialDeriv 1 f₂ z := by
    simp [spatialMinor2D_apply]
  have h13 : spatialMinor2D (spatialVec2DCase1 f₁ f₂) 1 3 z =
      -spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 2 z := by linarith
  have h12 : spatialMinor2D (spatialVec2DCase1 f₁ f₂) 1 2 z =
      spatialMinor2D (spatialVec2DCase1 f₁ f₂) 0 3 z := by linarith
  rw [h13, h12, hg01, hg02_val, hg03_val]
  simp only [det2Vec_def, spatialGrad_apply, hp0, hp1, spatialVec2DCase1_zero,
    spatialVec2DCase1_one, spatialVec2DCase1_two, spatialVec2DCase1_three, partialDeriv_id_apply,
    fin2_zero_ne_one, fin2_one_ne_zero, ite_true, ite_false]
  have hf20 : partialDeriv 0 f₂ z = partialDeriv 1 f₁ z := by linarith
  have hf10 : partialDeriv 0 f₁ z = -partialDeriv 1 f₂ z := by linarith
  rw [hf20, hf10]; ring
/-- The four explicit Cauchy invariant Wronskian expressions for Case 1 (`main.tex:497-500`). -/
theorem case1_wronskian_identities (θ b₁₁ b₁₂ μ : ℝ → ℝ) (c₀ : ℝ)
    (y : Fin 4 → ℝ → ℝ) (t : ℝ) (hb : b₁₁ t ≠ 0) (hθ : DifferentiableAt ℝ θ t)
    (hb₁₁ : DifferentiableAt ℝ b₁₁ t) (hb₁₂ : DifferentiableAt ℝ b₁₂ t)
    (hμ : DifferentiableAt ℝ μ t) :
    (columnWronskian (matrix2DCase1 θ b₁₁ b₁₂ μ) 0 1 t - c₀ * y 0 t =
      2 * deriv θ t + deriv b₁₁ t * b₁₂ t - deriv b₁₂ t * b₁₁ t - c₀ * y 0 t) ∧
    (columnWronskian (matrix2DCase1 θ b₁₁ b₁₂ μ) 2 3 t =
      2 * deriv θ t + deriv b₁₁ t * b₁₂ t - deriv b₁₂ t * b₁₁ t +
        deriv μ t * ((b₁₁ t) ^ 2 + (b₁₂ t) ^ 2 + 1 / (b₁₁ t) ^ 2)) ∧
    (columnWronskian (matrix2DCase1 θ b₁₁ b₁₂ μ) 0 2 t -
        columnWronskian (matrix2DCase1 θ b₁₁ b₁₂ μ) 1 3 t - c₀ * y 3 t =
      deriv μ t * Real.sin (μ t) * ((b₁₁ t) ^ 2 - (b₁₂ t) ^ 2 - 1 / (b₁₁ t) ^ 2) -
        2 * deriv μ t * Real.cos (μ t) * b₁₁ t * b₁₂ t - c₀ * y 3 t) ∧
    (columnWronskian (matrix2DCase1 θ b₁₁ b₁₂ μ) 0 3 t +
        columnWronskian (matrix2DCase1 θ b₁₁ b₁₂ μ) 1 2 t + c₀ * y 2 t =
      deriv μ t * Real.cos (μ t) * ((b₁₁ t) ^ 2 - (b₁₂ t) ^ 2 - 1 / (b₁₁ t) ^ 2) +
        2 * deriv μ t * Real.sin (μ t) * b₁₁ t * b₁₂ t + c₀ * y 2 t) := by
  let B : ℝ → Matrix (Fin 2) (Fin 4) ℝ := fun s ↦
    Matrix.of ![![b₁₁ s, b₁₂ s, Real.cos (μ s) * b₁₁ s + Real.sin (μ s) * b₁₂ s,
        Real.cos (μ s) * b₁₂ s - Real.sin (μ s) * b₁₁ s],
      ![0, 1 / b₁₁ s, Real.sin (μ s) / b₁₁ s, Real.cos (μ s) / b₁₁ s]]
  have hcos : HasDerivAt (fun s ↦ Real.cos (μ s)) (-Real.sin (μ t) * deriv μ t) t :=
    (Real.hasDerivAt_cos (μ t)).comp t hμ.hasDerivAt
  have hsin : HasDerivAt (fun s ↦ Real.sin (μ s)) (Real.cos (μ t) * deriv μ t) t :=
    (Real.hasDerivAt_sin (μ t)).comp t hμ.hasDerivAt
  have hinv := hasDerivAt_one_div hb₁₁ hb
  have hd00 : HasDerivAt (fun s ↦ B s 0 0) (deriv b₁₁ t) t := hb₁₁.hasDerivAt
  have hd10 : HasDerivAt (fun s ↦ B s 1 0) 0 t := hasDerivAt_const t 0
  have hd01 : HasDerivAt (fun s ↦ B s 0 1) (deriv b₁₂ t) t := hb₁₂.hasDerivAt
  have hd11 : HasDerivAt (fun s ↦ B s 1 1) (-deriv b₁₁ t / (b₁₁ t) ^ 2) t := hinv
  have hd02 : HasDerivAt (fun s ↦ B s 0 2) _ t :=
    (hcos.mul hb₁₁.hasDerivAt).add (hsin.mul hb₁₂.hasDerivAt)
  have hd12 : HasDerivAt (fun s ↦ B s 1 2) _ t :=
    hasDerivAt_congr (hsin.mul hinv) (fun s ↦ by simp [B, div_eq_mul_inv]) rfl
  have hd03 : HasDerivAt (fun s ↦ B s 0 3) _ t :=
    (hcos.mul hb₁₂.hasDerivAt).sub (hsin.mul hb₁₁.hasDerivAt)
  have hd13 : HasDerivAt (fun s ↦ B s 1 3) _ t :=
    hasDerivAt_congr (hcos.mul hinv) (fun s ↦ by simp [B, div_eq_mul_inv]) rfl
  have hQ01 := columnWronskian_rotMatrix2D_mul θ B 0 1 t hθ
    hd00.differentiableAt hd10.differentiableAt hd01.differentiableAt hd11.differentiableAt
  have hQ23 := columnWronskian_rotMatrix2D_mul θ B 2 3 t hθ
    hd02.differentiableAt hd12.differentiableAt hd03.differentiableAt hd13.differentiableAt
  have hQ02 := columnWronskian_rotMatrix2D_mul θ B 0 2 t hθ
    hd00.differentiableAt hd10.differentiableAt hd02.differentiableAt hd12.differentiableAt
  have hQ13 := columnWronskian_rotMatrix2D_mul θ B 1 3 t hθ
    hd01.differentiableAt hd11.differentiableAt hd03.differentiableAt hd13.differentiableAt
  have hQ03 := columnWronskian_rotMatrix2D_mul θ B 0 3 t hθ
    hd00.differentiableAt hd10.differentiableAt hd03.differentiableAt hd13.differentiableAt
  have hQ12 := columnWronskian_rotMatrix2D_mul θ B 1 2 t hθ
    hd01.differentiableAt hd11.differentiableAt hd02.differentiableAt hd12.differentiableAt
  rw [funext (matrix2DCase1_def θ b₁₁ b₁₂ μ), hQ01, hQ23, hQ02, hQ13, hQ03, hQ12]
  simp only [columnWronskian_fin_two, matrixMinor2D_apply, hd00.deriv, hd10.deriv, hd01.deriv,
    hd11.deriv, hd02.deriv, hd12.deriv, hd03.deriv, hd13.deriv]
  simp only [B, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03, mat2x4_10, mat2x4_11, mat2x4_12,
    mat2x4_13]
  refine ⟨by field_simp; ring, ?_, by field_simp; ring, by field_simp; ring⟩
  field_simp; ring_nf
  rw [show Real.sin (μ t) ^ 2 = 1 - Real.cos (μ t) ^ 2 by
    linarith [Real.cos_sq_add_sin_sq (μ t)]]; ring
/-- First-order ODE system for $(b_{11}, b_{12}, s, \theta_0, \theta)$ in Section 4.2.1 (Case 1,
`main.tex:504-509`). -/
def SatisfiesCase1ODESystem (c₀ : ℝ) (b₁₁ b₁₂ s θ₀ θ : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv b₁₁ t = -(c₀ * b₁₁ t * b₁₂ t * Real.cos (θ t) + 2 * b₁₂ t * (s t) ^ 2 +
      c₀ * Real.sin (θ t)) / (4 * s t) ∧
  deriv b₁₂ t = (c₀ * (b₁₁ t) ^ 2 * b₁₂ t * Real.sin (θ t) -
      c₀ * (b₁₁ t) ^ 3 * (b₁₂ t) ^ 2 * Real.cos (θ t) - 2 * c₀ * b₁₁ t * Real.cos (θ t) +
      2 * ((b₁₁ t) ^ 4 - 1) * (s t) ^ 2) / (4 * (b₁₁ t) ^ 3 * s t) ∧
  deriv s t = c₀ * (b₁₁ t * b₁₂ t * Real.cos (θ t) - Real.sin (θ t)) / (2 * b₁₁ t) ∧
  deriv θ₀ t = (2 * c₀ ^ 2 * (b₁₁ t) ^ 2 * b₁₂ t * (Real.sin (θ t)) ^ 2 +
      c₀ ^ 2 * (b₁₁ t) ^ 2 * b₁₂ t - 8 * b₁₂ t * (s t) ^ 4 +
      (4 * c₀ * (b₁₁ t) ^ 3 * b₁₂ t * s t * θ₀ t -
        10 * c₀ * b₁₁ t * b₁₂ t * (s t) ^ 2) * Real.cos (θ t) +
      (4 * c₀ * (b₁₁ t) ^ 2 * s t * θ₀ t + 2 * (3 * c₀ * (b₁₁ t) ^ 4 - c₀) * (s t) ^ 2 -
        (3 * c₀ ^ 2 * (b₁₁ t) ^ 3 * (b₁₂ t) ^ 2 + 5 * c₀ ^ 2 * b₁₁ t) *
          Real.cos (θ t)) * Real.sin (θ t)) / (16 * (b₁₁ t) ^ 3 * (s t) ^ 2) ∧
  deriv θ t = θ₀ t
lemma satisfiesCase1ODESystem_iff (c₀ : ℝ) (b₁₁ b₁₂ s θ₀ θ : ℝ → ℝ) (t : ℝ) :
    SatisfiesCase1ODESystem c₀ b₁₁ b₁₂ s θ₀ θ t ↔
      deriv b₁₁ t = -(c₀ * b₁₁ t * b₁₂ t * Real.cos (θ t) + 2 * b₁₂ t * (s t) ^ 2 +
          c₀ * Real.sin (θ t)) / (4 * s t) ∧
      deriv b₁₂ t = (c₀ * (b₁₁ t) ^ 2 * b₁₂ t * Real.sin (θ t) -
          c₀ * (b₁₁ t) ^ 3 * (b₁₂ t) ^ 2 * Real.cos (θ t) - 2 * c₀ * b₁₁ t * Real.cos (θ t) +
          2 * ((b₁₁ t) ^ 4 - 1) * (s t) ^ 2) / (4 * (b₁₁ t) ^ 3 * s t) ∧
      deriv s t = c₀ * (b₁₁ t * b₁₂ t * Real.cos (θ t) - Real.sin (θ t)) / (2 * b₁₁ t) ∧
      deriv θ₀ t = (2 * c₀ ^ 2 * (b₁₁ t) ^ 2 * b₁₂ t * (Real.sin (θ t)) ^ 2 +
          c₀ ^ 2 * (b₁₁ t) ^ 2 * b₁₂ t - 8 * b₁₂ t * (s t) ^ 4 +
          (4 * c₀ * (b₁₁ t) ^ 3 * b₁₂ t * s t * θ₀ t -
            10 * c₀ * b₁₁ t * b₁₂ t * (s t) ^ 2) * Real.cos (θ t) +
          (4 * c₀ * (b₁₁ t) ^ 2 * s t * θ₀ t + 2 * (3 * c₀ * (b₁₁ t) ^ 4 - c₀) * (s t) ^ 2 -
            (3 * c₀ ^ 2 * (b₁₁ t) ^ 3 * (b₁₂ t) ^ 2 + 5 * c₀ ^ 2 * b₁₁ t) *
              Real.cos (θ t)) * Real.sin (θ t)) / (16 * (b₁₁ t) ^ 3 * (s t) ^ 2) ∧
      deriv θ t = θ₀ t := by rfl
/-- The constant state $(b_{11}, b_{12}, s, \theta_0, \theta) = (c_1, 0, \mu_0, 0, 0)$ is an
equilibrium solution of the Case 1 ODE system whenever $\mu_0^2 (c_1^4 - 1) = c_0 c_1$
(`main.tex:513-516`). -/
theorem satisfiesCase1ODESystem_equilibrium (c₀ c₁ μ₀ t : ℝ)
    (hμ : μ₀ ^ 2 * (c₁ ^ 4 - 1) = c₀ * c₁) :
    SatisfiesCase1ODESystem c₀ (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ μ₀)
      (fun _ ↦ 0) (fun _ ↦ 0) t := by
  refine ⟨by simp [Real.sin_zero], ?_, by simp [Real.sin_zero], by simp [Real.sin_zero], by simp⟩
  simp only [deriv_const, Real.sin_zero, Real.cos_zero]
  have hnum : c₀ * c₁ ^ 2 * 0 * 0 - c₀ * c₁ ^ 3 * 0 ^ 2 * 1 - 2 * c₀ * c₁ * 1 +
      2 * (c₁ ^ 4 - 1) * μ₀ ^ 2 = 0 := by linarith
  rw [hnum, zero_div]
/-- Gerstner-type equilibrium matrix Eq. (4.2) (`\label{24ell}`, `main.tex:520-527`). -/
noncomputable def gerstnerMatrix2D (c₁ μ₀ : ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![c₁, 0, c₁ * Real.cos (μ₀ * t), -c₁ * Real.sin (μ₀ * t)],
    ![0, 1 / c₁, Real.sin (μ₀ * t) / c₁, Real.cos (μ₀ * t) / c₁]]
lemma gerstnerMatrix2D_def (c₁ μ₀ : ℝ) (t : ℝ) : gerstnerMatrix2D c₁ μ₀ t =
      Matrix.of ![![c₁, 0, c₁ * Real.cos (μ₀ * t), -c₁ * Real.sin (μ₀ * t)],
        ![0, 1 / c₁, Real.sin (μ₀ * t) / c₁, Real.cos (μ₀ * t) / c₁]] := by rfl
/-- Factorization of `gerstnerMatrix2D` matching Eq. (4.2) (`\label{24ell}`, `main.tex:520-527`). -/
theorem gerstnerMatrix2D_eq_diag_mul (c₁ μ₀ : ℝ) (t : ℝ) : gerstnerMatrix2D c₁ μ₀ t =
      Matrix.of ![![c₁, 0], ![0, 1 / c₁]] *
        Matrix.of ![![1, 0, Real.cos (μ₀ * t), -Real.sin (μ₀ * t)],
          ![0, 1, Real.sin (μ₀ * t), Real.cos (μ₀ * t)]] := by
  refine matrix_ext_fin2x4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [gerstnerMatrix2D, Matrix.mul_apply, Fin.sum_univ_two,
      mat2x2_00, mat2x2_01, mat2x2_10, mat2x2_11, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03,
      mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13]; ring
/-- `gerstnerMatrix2D c₁ μ₀` is the specialization of `matrix2DCase1` to the equilibrium state
$\theta = 0$, $b_{11} = c_1$, $b_{12} = 0$, $\mu(t) = \mu_0 t$. -/
theorem gerstnerMatrix2D_eq_matrix2DCase1 (c₁ μ₀ : ℝ) (t : ℝ) : gerstnerMatrix2D c₁ μ₀ t =
      matrix2DCase1 (fun _ ↦ 0) (fun _ ↦ c₁) (fun _ ↦ 0) (fun s ↦ μ₀ * s) t := by
  refine matrix_ext_fin2x4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [gerstnerMatrix2D, matrix2DCase1, Matrix.mul_apply, Fin.sum_univ_two,
      rotMatrix2D_zero_zero, rotMatrix2D_zero_one, rotMatrix2D_one_zero, rotMatrix2D_one_one,
      Real.cos_zero, Real.sin_zero, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03,
      mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13]; ring
private noncomputable def gerstnerMatrix2DDeriv1 (c₁ μ₀ : ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, -c₁ * μ₀ * Real.sin (μ₀ * t), -c₁ * μ₀ * Real.cos (μ₀ * t)],
    ![0, 0, μ₀ * Real.cos (μ₀ * t) / c₁, -μ₀ * Real.sin (μ₀ * t) / c₁]]
private noncomputable def gerstnerMatrix2DDeriv2 (c₁ μ₀ : ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, -c₁ * μ₀ ^ 2 * Real.cos (μ₀ * t), c₁ * μ₀ ^ 2 * Real.sin (μ₀ * t)],
    ![0, 0, -μ₀ ^ 2 * Real.sin (μ₀ * t) / c₁, -μ₀ ^ 2 * Real.cos (μ₀ * t) / c₁]]
private lemma timeDeriv2Vec_gerstnerMatrix2D (c₁ μ₀ : ℝ) (v : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (z : Fin 2 → ℝ) (t : ℝ) : timeDeriv2Vec (separatedFlow (gerstnerMatrix2D c₁ μ₀) v) z t =
      (gerstnerMatrix2DDeriv2 c₁ μ₀ t).mulVec (v z) := by
  refine timeDeriv2Vec_separatedFlow_of_nhds (gerstnerMatrix2D c₁ μ₀)
    (gerstnerMatrix2DDeriv1 c₁ μ₀) (gerstnerMatrix2DDeriv2 c₁ μ₀ t) v t
    (Filter.Eventually.of_forall fun s i j ↦ ?_) (fun i j ↦ ?_) z
  · have hlin : HasDerivAt (fun τ ↦ μ₀ * τ) μ₀ s := by simpa using (hasDerivAt_id s).const_mul μ₀
    have hcos := (Real.hasDerivAt_cos (μ₀ * s)).comp s hlin
    have hsin := (Real.hasDerivAt_sin (μ₀ * s)).comp s hlin
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gerstnerMatrix2D,
        gerstnerMatrix2DDeriv1, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03, mat2x4_10, mat2x4_11,
        mat2x4_12, mat2x4_13] <;>
      try exact hasDerivAt_const _ _
    · exact hasDerivAt_congr (hcos.const_mul c₁) (fun _ ↦ by simp) (by ring)
    · exact hasDerivAt_congr (hsin.const_mul (-c₁)) (fun _ ↦ by simp) (by ring)
    · exact hasDerivAt_congr (hsin.div_const c₁) (fun _ ↦ by simp) (by ring)
    · exact hasDerivAt_congr (hcos.div_const c₁) (fun _ ↦ by simp) (by ring)
  · have hlin : HasDerivAt (fun τ ↦ μ₀ * τ) μ₀ t := by simpa using (hasDerivAt_id t).const_mul μ₀
    have hcos := (Real.hasDerivAt_cos (μ₀ * t)).comp t hlin
    have hsin := (Real.hasDerivAt_sin (μ₀ * t)).comp t hlin
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gerstnerMatrix2DDeriv1,
        gerstnerMatrix2DDeriv2, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03, mat2x4_10, mat2x4_11,
        mat2x4_12, mat2x4_13] <;>
      try exact hasDerivAt_const _ _
    · exact hasDerivAt_congr (hsin.const_mul (-c₁ * μ₀)) (fun _ ↦ by simp) (by ring)
    · exact hasDerivAt_congr (hcos.const_mul (-c₁ * μ₀)) (fun _ ↦ by simp) (by ring)
    · exact hasDerivAt_congr ((hcos.const_mul μ₀).div_const c₁) (fun _ ↦ by simp) (by ring)
    · exact hasDerivAt_congr ((hsin.const_mul (-μ₀)).div_const c₁) (fun _ ↦ by simp) (by ring)
/-- The Gerstner-type flow $\varphi(z, t) = A(t) v(z)$ with `gerstnerMatrix2D c₁ μ₀` and $\rho(z)
= c_0 z_2$ is an exact solution to the 2D Euler--Boussinesq equations on $D$ whenever $(f^1, f^2)$
is an anti-CR pair with $1 - |\nabla f^1|^2 \ne 0$ and $\mu_0^2 (c_1^4 - 1) = c_0 c_1$
(`main.tex:513-529`). -/
theorem isEulerBoussinesqSolution2D_gerstnerMatrix2D (D : Set (Fin 2 → ℝ))
    (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (c₀ c₁ μ₀ : ℝ) (hCR : IsAntiCRPair D f₁ f₂)
    (hdiff : ∀ z ∈ D, DifferentiableAt ℝ f₁ z ∧ DifferentiableAt ℝ f₂ z)
    (hdet : ∀ z ∈ D, 1 - ((partialDeriv 0 f₁ z) ^ 2 + (partialDeriv 1 f₁ z) ^ 2) ≠ 0)
    (hc₁ : c₁ ≠ 0) (hμ : μ₀ ^ 2 * (c₁ ^ 4 - 1) = c₀ * c₁) : IsEulerBoussinesqSolution2D D
      (separatedFlow (gerstnerMatrix2D c₁ μ₀) (spatialVec2DCase1 f₁ f₂))
      (fun z _ ↦ c₀ * z 1) := by
  have hv : ∀ z ∈ D, ∀ k : Fin 4, DifferentiableAt ℝ (fun w ↦ spatialVec2DCase1 f₁ f₂ w k) z := by
    intro z hz k; fin_cases k <;>
      first | exact differentiableAt_coord _ z | exact (hdiff z hz).1 | exact (hdiff z hz).2
  have hdet_eq : ∀ z ∈ D, ∀ s : ℝ, (jacobianMatrix (fun w ↦
        separatedFlow (gerstnerMatrix2D c₁ μ₀) (spatialVec2DCase1 f₁ f₂) w s) z).det =
        1 - ((partialDeriv 0 f₁ z) ^ 2 + (partialDeriv 1 f₁ z) ^ 2) := by
    intro z hz s
    rw [det_jacobianMatrix_separatedFlow_fin_four _ _ z s (hv z hz),
      funext (gerstnerMatrix2D_eq_matrix2DCase1 c₁ μ₀),
      separatedDet2D_matrix2DCase1 D f₁ f₂ _ _ _ _ z s hCR hz hc₁]
  rw [isEulerBoussinesqSolution2D_iff]
  refine ⟨fun z hz t ↦ by rw [hdet_eq z hz t]; exact hdet z hz, ?_,
    fun z _ t ↦ deriv_const t (c₀ * z 1), ?_⟩
  · intro z hz t; rw [funext (hdet_eq z hz), deriv_const]
  · intro z hz t
    rw [vorticityLHS2D_separatedFlow_of_timeDeriv2Vec (gerstnerMatrix2D c₁ μ₀)
      (gerstnerMatrix2DDeriv2 c₁ μ₀ t) (spatialVec2DCase1 f₁ f₂) (fun w ↦ c₀ * w 1) z t
      (fun w ↦ timeDeriv2Vec_gerstnerMatrix2D c₁ μ₀ _ w t) (hv z hz)]
    obtain ⟨hcr1, hcr2⟩ := (isAntiCRPair_iff D f₁ f₂).mp hCR z hz
    obtain ⟨hp0, hp1⟩ := partialDeriv_linear_one c₀ z
    simp only [gerstnerMatrix2D, gerstnerMatrix2DDeriv2, mat2x4_00, mat2x4_01, mat2x4_02,
      mat2x4_03, mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13, det2Vec_def, spatialGrad_apply, hp0,
      hp1, spatialMinor2D_apply, spatialVec2DCase1_zero, spatialVec2DCase1_one,
      spatialVec2DCase1_two, spatialVec2DCase1_three, partialDeriv_id_apply, fin2_zero_ne_one,
      fin2_one_ne_zero, ite_true, ite_false]
    have hf20 : partialDeriv 0 (fun w ↦ f₂ w) z = partialDeriv 1 (fun w ↦ f₁ w) z := by
      change partialDeriv 0 f₂ z = partialDeriv 1 f₁ z; linarith
    have hf21 : partialDeriv 1 (fun w ↦ f₂ w) z = -partialDeriv 0 (fun w ↦ f₁ w) z := by
      change partialDeriv 1 f₂ z = -partialDeriv 0 f₁ z; linarith
    have hc₀ : c₀ = μ₀ ^ 2 * (c₁ ^ 4 - 1) / c₁ := by rw [hμ, mul_div_cancel_right₀ _ hc₁]
    rw [hf20, hf21, hc₀]; field_simp; ring
/-- Stability octic polynomial $q(y) = y^8 - 12 y^4 + 3$ (`main.tex:541`). -/
def gerstnerStabilityPoly (y : ℝ) : ℝ := y ^ 8 - 12 * y ^ 4 + 3
lemma gerstnerStabilityPoly_def (y : ℝ) : gerstnerStabilityPoly y = y ^ 8 - 12 * y ^ 4 + 3 := by rfl
/-- Completing the square on $q(y) = (y^4 - 6)^2 - 33$ (`main.tex:541`). -/
theorem gerstnerStabilityPoly_eq_sq_sub (y : ℝ) :
    gerstnerStabilityPoly y = (y ^ 4 - 6) ^ 2 - 33 := by rw [gerstnerStabilityPoly_def]; ring
/-- Sign of the stability polynomial at $y = 0$ and $y = 1$: $q(0) = 3$ and $q(1) = -8$
(`main.tex:541`). -/
theorem gerstnerStabilityPoly_zero_and_one :
    gerstnerStabilityPoly 0 = 3 ∧ gerstnerStabilityPoly 1 = -8 := by
  simp only [gerstnerStabilityPoly_def]; norm_num

/-! ### Free boundary condition obstruction (Eq. (4.3)) -/

/-- Parameter $\gamma = c_1^2 - 1 / c_1^2$ (`main.tex:595`). -/
noncomputable def gerstnerGamma (c₁ : ℝ) : ℝ := c₁ ^ 2 - 1 / c₁ ^ 2
lemma gerstnerGamma_def (c₁ : ℝ) : gerstnerGamma c₁ = c₁ ^ 2 - 1 / c₁ ^ 2 := by rfl
/-- First spatial entry $g_1(z) = f^1 f^1_{10} - f^2 f^1_{01}$ of $G(z)$ (`main.tex:619`). -/
noncomputable def freeBoundaryG1 (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) : ℝ :=
  f₁ z * partialDeriv 0 f₁ z - f₂ z * partialDeriv 1 f₁ z
lemma freeBoundaryG1_def (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) :
    freeBoundaryG1 f₁ f₂ z = f₁ z * partialDeriv 0 f₁ z - f₂ z * partialDeriv 1 f₁ z := by rfl
/-- Second spatial entry $g_2(z) = f^1 f^1_{01} + f^2 f^1_{10}$ of $G(z)$ (`main.tex:619`). -/
noncomputable def freeBoundaryG2 (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) : ℝ :=
  f₁ z * partialDeriv 1 f₁ z + f₂ z * partialDeriv 0 f₁ z
lemma freeBoundaryG2_def (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) :
    freeBoundaryG2 f₁ f₂ z = f₁ z * partialDeriv 1 f₁ z + f₂ z * partialDeriv 0 f₁ z := by rfl
/-- The $2 \times 2$ matrix $G(z) = \begin{pmatrix} g_1 & -g_2 \\ g_2 & g_1 \end{pmatrix}$
encoding the second-harmonic pressure gradient coefficients (`main.tex:611-617`). -/
noncomputable def freeBoundaryMatrixG (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![freeBoundaryG1 f₁ f₂ z, -freeBoundaryG2 f₁ f₂ z],
    ![freeBoundaryG2 f₁ f₂ z, freeBoundaryG1 f₁ f₂ z]]
lemma freeBoundaryMatrixG_def (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) :
    freeBoundaryMatrixG f₁ f₂ z = Matrix.of ![![freeBoundaryG1 f₁ f₂ z, -freeBoundaryG2 f₁ f₂ z],
        ![freeBoundaryG2 f₁ f₂ z, freeBoundaryG1 f₁ f₂ z]] := by rfl
/-- Normalized pressure gradient formula for the Gerstner-type solution Eq. (4.2) from the
standard Boussinesq momentum equation Eq. (2.7) (`main.tex:597-608`). -/
theorem gerstner_pressure_gradient_formula (D : Set (Fin 2 → ℝ))
    (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (pHat : (Fin 2 → ℝ) → ℝ → ℝ)
    (ρBar c₀ c₁ μ₀ : ℝ) (z : Fin 2 → ℝ) (t : ℝ) (hCR : IsAntiCRPair D f₁ f₂) (hz : z ∈ D)
    (hdiff : DifferentiableAt ℝ f₁ z ∧ DifferentiableAt ℝ f₂ z) (hmom : (jacobianMatrix (fun w ↦
        separatedFlow (gerstnerMatrix2D c₁ μ₀) (spatialVec2DCase1 f₁ f₂) w t) z)ᵀ.mulVec
      (ρBar • timeDeriv2Vec
          (separatedFlow (gerstnerMatrix2D c₁ μ₀) (spatialVec2DCase1 f₁ f₂)) z t +
        (ρBar * c₀ * z 1) • stdBasisVec 2 1) +
      spatialGrad (fun w ↦ pHat w t) z = 0)
    (hc₁ : c₁ ≠ 0) (hρBar : ρBar ≠ 0) (hμ₀ : μ₀ ≠ 0) (hμ : μ₀ ^ 2 * (c₁ ^ 4 - 1) = c₀ * c₁) :
    partialDeriv 0 (fun w ↦ pHat w t) z / (ρBar * μ₀ ^ 2) =
      gerstnerGamma c₁ * freeBoundaryG1 f₁ f₂ z * (Real.cos (μ₀ * t)) ^ 2 -
        gerstnerGamma c₁ * freeBoundaryG2 f₁ f₂ z * Real.cos (μ₀ * t) * Real.sin (μ₀ * t) +
        (c₁ ^ 2 * f₁ z - gerstnerGamma c₁ * z 1 * partialDeriv 1 f₁ z) * Real.cos (μ₀ * t) -
        (gerstnerGamma c₁ * z 1 * partialDeriv 0 f₁ z + c₁ ^ 2 * f₂ z) * Real.sin (μ₀ * t) +
        c₁ ^ 2 * f₂ z * partialDeriv 1 f₁ z + f₁ z * partialDeriv 0 f₁ z / c₁ ^ 2 ∧
    partialDeriv 1 (fun w ↦ pHat w t) z / (ρBar * μ₀ ^ 2) =
      gerstnerGamma c₁ * freeBoundaryG2 f₁ f₂ z * (Real.cos (μ₀ * t)) ^ 2 +
        gerstnerGamma c₁ * freeBoundaryG1 f₁ f₂ z * Real.cos (μ₀ * t) * Real.sin (μ₀ * t) +
        (gerstnerGamma c₁ * z 1 * partialDeriv 0 f₁ z + f₂ z / c₁ ^ 2) * Real.cos (μ₀ * t) +
        (f₁ z / c₁ ^ 2 - gerstnerGamma c₁ * z 1 * partialDeriv 1 f₁ z) * Real.sin (μ₀ * t) +
        f₁ z * partialDeriv 1 f₁ z / c₁ ^ 2 - c₁ ^ 2 * f₂ z * partialDeriv 0 f₁ z -
        gerstnerGamma c₁ * z 1 := by
  have hv : ∀ k : Fin 4, DifferentiableAt ℝ (fun w ↦ spatialVec2DCase1 f₁ f₂ w k) z := by
    intro k; fin_cases k <;>
      first | exact differentiableAt_coord _ z | exact hdiff.1 | exact hdiff.2
  rw [jacobianMatrix_separatedFlow (gerstnerMatrix2D c₁ μ₀) (spatialVec2DCase1 f₁ f₂) z t hv,
    timeDeriv2Vec_gerstnerMatrix2D c₁ μ₀ (spatialVec2DCase1 f₁ f₂) z t] at hmom
  have hgrad := eq_neg_of_add_eq_zero_right hmom
  have hm0 := congr_fun hgrad 0
  have hm1 := congr_fun hgrad 1
  simp only [spatialGrad_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_four, Matrix.transpose_apply, Matrix.mul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, stdBasisVec_apply, jacobianMatrix_apply, gerstnerMatrix2D,
    gerstnerMatrix2DDeriv2, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03, mat2x4_10, mat2x4_11,
    mat2x4_12, mat2x4_13, spatialVec2DCase1_zero, spatialVec2DCase1_one, spatialVec2DCase1_two,
    spatialVec2DCase1_three, partialDeriv_id_apply, fin2_zero_ne_one, fin2_one_ne_zero, ite_true,
    ite_false] at hm0 hm1
  obtain ⟨hcr1, hcr2⟩ := (isAntiCRPair_iff D f₁ f₂).mp hCR z hz
  have hf20 : partialDeriv 0 (fun w ↦ f₂ w) z = partialDeriv 1 f₁ z := by
    change partialDeriv 0 f₂ z = partialDeriv 1 f₁ z; linarith
  have hf21 : partialDeriv 1 (fun w ↦ f₂ w) z = -partialDeriv 0 f₁ z := by
    change partialDeriv 1 f₂ z = -partialDeriv 0 f₁ z; linarith
  have hf10 : partialDeriv 0 (fun w ↦ f₁ w) z = partialDeriv 0 f₁ z := by rfl
  have hf11 : partialDeriv 1 (fun w ↦ f₁ w) z = partialDeriv 1 f₁ z := by rfl
  have hc₀ : c₀ = μ₀ ^ 2 * (c₁ ^ 4 - 1) / c₁ := by rw [hμ, mul_div_cancel_right₀ _ hc₁]
  rw [hm0, hm1, hf20, hf21, hf10, hf11, hc₀]
  simp only [gerstnerGamma_def, freeBoundaryG1_def, freeBoundaryG2_def]
  refine ⟨?_, ?_⟩ <;>
  · field_simp; ring_nf
    rw [show Real.sin (μ₀ * t) ^ 2 = 1 - Real.cos (μ₀ * t) ^ 2 by
      linarith [Real.cos_sq_add_sin_sq (μ₀ * t)]]; ring
/-- Determinant of the free-boundary matrix $G(z)$ equals $g_1(z)^2 + g_2(z)^2$ (`main.tex:621`).
-/
theorem det_freeBoundaryMatrixG (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) :
    (freeBoundaryMatrixG f₁ f₂ z).det =
      (freeBoundaryG1 f₁ f₂ z) ^ 2 + (freeBoundaryG2 f₁ f₂ z) ^ 2 := by
  rw [freeBoundaryMatrixG_def, Matrix.det_fin_two]
  simp only [mat2x2_00, mat2x2_01, mat2x2_10, mat2x2_11]; ring
/-- Factorization $\det G(z) = |\nabla f^1(z)|^2 ((f^1(z))^2 + (f^2(z))^2)$ (`main.tex:621`). -/
theorem det_freeBoundaryMatrixG_factored (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) :
    (freeBoundaryMatrixG f₁ f₂ z).det = ((partialDeriv 0 f₁ z) ^ 2 + (partialDeriv 1 f₁ z) ^ 2) *
        ((f₁ z) ^ 2 + (f₂ z) ^ 2) := by
  rw [det_freeBoundaryMatrixG, freeBoundaryG1_def, freeBoundaryG2_def]; ring
/-- Free surface obstruction theorem (`main.tex:619-623`): if a regular boundary curve tangent
vector $\beta' \in \mathbb{R}^2 \setminus \{0\}$ satisfies $G(z)^T \beta' = 0$, then $\det G(z) =
0$, and therefore either $\nabla f^1(z) = 0$ or $f^1(z) = f^2(z) = 0$. -/
theorem freeBoundary_obstruction (f₁ f₂ : (Fin 2 → ℝ) → ℝ) (z β' : Fin 2 → ℝ)
    (hβ : β' 0 ≠ 0 ∨ β' 1 ≠ 0) (hfree : (freeBoundaryMatrixG f₁ f₂ z)ᵀ.mulVec β' = 0) :
    (freeBoundaryMatrixG f₁ f₂ z).det = 0 ∧
      ((partialDeriv 0 f₁ z = 0 ∧ partialDeriv 1 f₁ z = 0) ∨ (f₁ z = 0 ∧ f₂ z = 0)) := by
  have h0 : freeBoundaryG1 f₁ f₂ z * β' 0 + freeBoundaryG2 f₁ f₂ z * β' 1 = 0 := by
    have h := congr_fun hfree 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      freeBoundaryMatrixG_def, mat2x2_00, mat2x2_10, Pi.zero_apply] at h; linarith
  have h1 : -freeBoundaryG2 f₁ f₂ z * β' 0 + freeBoundaryG1 f₁ f₂ z * β' 1 = 0 := by
    have h := congr_fun hfree 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      freeBoundaryMatrixG_def, mat2x2_01, mat2x2_11, Pi.zero_apply] at h; linarith
  have hprod : ((freeBoundaryG1 f₁ f₂ z) ^ 2 + (freeBoundaryG2 f₁ f₂ z) ^ 2) *
      ((β' 0) ^ 2 + (β' 1) ^ 2) = 0 := by
    linear_combination (freeBoundaryG1 f₁ f₂ z * β' 0 + freeBoundaryG2 f₁ f₂ z * β' 1) * h0 +
      (-freeBoundaryG2 f₁ f₂ z * β' 0 + freeBoundaryG1 f₁ f₂ z * β' 1) * h1
  have hβ_pos : (β' 0) ^ 2 + (β' 1) ^ 2 ≠ 0 := by rcases hβ with hβ0 | hβ1 <;> positivity
  have hdet0 : (freeBoundaryMatrixG f₁ f₂ z).det = 0 := by
    rw [det_freeBoundaryMatrixG]; exact (mul_eq_zero.mp hprod).resolve_right hβ_pos
  refine ⟨hdet0, ?_⟩
  have hfac := det_freeBoundaryMatrixG_factored f₁ f₂ z
  rw [hdet0] at hfac
  rcases mul_eq_zero.mp hfac.symm with hgrad | hval
  · exact Or.inl (eq_zero_of_add_sq_eq_zero hgrad)
  · exact Or.inr (eq_zero_of_add_sq_eq_zero hval)

/-! ### Section 4.2.2: Case $n = 2, m = 4$, Case 2 -/

/-- Spatial vector $v(z) = (z_1, z_2, f^1(z_1), f^2(z_2)) \in \mathbb{R}^4$ for Section 4.2.2
(Case 2, `main.tex:627`). -/
def spatialVec2DCase2 (f₁ f₂ : ℝ → ℝ) (z : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![z 0, z 1, f₁ (z 0), f₂ (z 1)]
lemma spatialVec2DCase2_def (f₁ f₂) (z) :
    spatialVec2DCase2 f₁ f₂ z = ![z 0, z 1, f₁ (z 0), f₂ (z 1)] := by rfl
@[simp] lemma spatialVec2DCase2_zero (f₁ f₂) (z) : spatialVec2DCase2 f₁ f₂ z 0 = z 0 := by rfl
@[simp] lemma spatialVec2DCase2_one (f₁ f₂) (z) : spatialVec2DCase2 f₁ f₂ z 1 = z 1 := by rfl
@[simp] lemma spatialVec2DCase2_two (f₁ f₂) (z) : spatialVec2DCase2 f₁ f₂ z 2 = f₁ (z 0) := by rfl
@[simp] lemma spatialVec2DCase2_three (f₁ f₂) (z) : spatialVec2DCase2 f₁ f₂ z 3 = f₂ (z 1) := by rfl
/-- Reduced $2 \times 4$ matrix family $A(t)$ for Section 4.2.2 (Case 2, `main.tex:629-635`). -/
noncomputable def matrix2DCase2 (θ b₁₁ b₁₂ ℓ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  rotMatrix2D (θ t) *
    Matrix.of ![![b₁₁ t, b₁₂ t, ℓ t * b₁₂ t, b₁₁ t / ℓ t], ![0, 1 / b₁₁ t, ℓ t / b₁₁ t, 0]]
lemma matrix2DCase2_def (θ b₁₁ b₁₂ ℓ : ℝ → ℝ) (t : ℝ) : matrix2DCase2 θ b₁₁ b₁₂ ℓ t =
      rotMatrix2D (θ t) * Matrix.of ![![b₁₁ t, b₁₂ t, ℓ t * b₁₂ t, b₁₁ t / ℓ t],
          ![0, 1 / b₁₁ t, ℓ t / b₁₁ t, 0]] := by rfl
/-- Incompressibility determinant formula for Case 2 (`main.tex:639`): $\det(d\varphi) = 1 -
(f^1)'(z_1) (f^2)'(z_2)$ whenever $b_{11}(t) \ne 0$ and $\ell(t) \ne 0$. -/
theorem separatedDet2D_matrix2DCase2 (f₁ f₂ : ℝ → ℝ) (θ b₁₁ b₁₂ ℓ : ℝ → ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) (hf₁ : DifferentiableAt ℝ f₁ (z 0))
    (hf₂ : DifferentiableAt ℝ f₂ (z 1)) (hb : b₁₁ t ≠ 0) (hℓ : ℓ t ≠ 0) :
    separatedDet2D (matrix2DCase2 θ b₁₁ b₁₂ ℓ) (spatialVec2DCase2 f₁ f₂) z t =
      1 - deriv f₁ (z 0) * deriv f₂ (z 1) := by
  obtain ⟨hf10, hf11⟩ := partialDeriv_comp_zero hf₁
  obtain ⟨hf20, hf21⟩ := partialDeriv_comp_one hf₂
  rw [separatedDet2D_fin_four]
  simp only [matrixMinor2D_apply, matrix2DCase2_def, det2_rotMatrix2D_mul, mat2x4_00, mat2x4_01,
    mat2x4_02, mat2x4_03, mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13, spatialMinor2D_apply,
    spatialVec2DCase2_zero, spatialVec2DCase2_one, spatialVec2DCase2_two,
    spatialVec2DCase2_three, partialDeriv_id_apply, hf10, hf11, hf20, hf21, fin2_zero_ne_one,
    fin2_one_ne_zero, ite_true, ite_false]
  field_simp; ring
/-- The rational functions $\ell(t) = k_3 / (c_0 t + k_2)^5$ and $y(t) = k_1 - 10 / (k_2 + c_0 t)$
satisfy the shifted Case 2 ODE system (`main.tex:648-656`); they satisfy the literal ODE system
$\ell' = (c_0 / 2) y \ell$, $y' = c_0 y^2 / 10$ if and only if $k_1 = 0$ (when $c_0 \ne 0$). -/
theorem case2_rational_ode_solution (c₀ k₁ k₂ k₃ t : ℝ) (hden : c₀ * t + k₂ ≠ 0) :
    deriv (fun s ↦ k₃ / (c₀ * s + k₂) ^ 5) t =
      (c₀ / 2) * ((k₁ - 10 / (k₂ + c₀ * t)) - k₁) * (k₃ / (c₀ * t + k₂) ^ 5) ∧
    deriv (fun s ↦ k₁ - 10 / (k₂ + c₀ * s)) t =
      c₀ * ((k₁ - 10 / (k₂ + c₀ * t)) - k₁) ^ 2 / 10 := by
  have hden' : k₂ + c₀ * t ≠ 0 := by rw [add_comm]; exact hden
  have hlin1 : HasDerivAt (fun s ↦ c₀ * s + k₂) c₀ t := by
    simpa using ((hasDerivAt_id t).const_mul c₀).add_const k₂
  have hlin2 : HasDerivAt (fun s ↦ k₂ + c₀ * s) c₀ t := by
    simpa using ((hasDerivAt_id t).const_mul c₀).const_add k₂
  have hpow5 := hasDerivAt_pow_comp 5 hlin1
  have hℓ : HasDerivAt (fun s ↦ k₃ / (c₀ * s + k₂) ^ 5) _ t :=
    hasDerivAt_congr ((hasDerivAt_const t k₃).div hpow5 (pow_ne_zero 5 hden)) (fun _ ↦ rfl) rfl
  have hy : HasDerivAt (fun s ↦ k₁ - 10 / (k₂ + c₀ * s)) _ t := hasDerivAt_congr
      ((hasDerivAt_const t k₁).sub ((hasDerivAt_const t (10 : ℝ)).div hlin2 hden'))
      (fun _ ↦ rfl) rfl
  rw [hℓ.deriv, hy.deriv]
  exact ⟨by push_cast; field_simp; ring, by field_simp; ring⟩
/-- Sharp repair of `main.tex:648-656`: setting $k_1 = 0$, the pair
$\ell(t) = k_3 / (c_0 t + k_2)^5$ and $y(t) = -10 / (k_2 + c_0 t)$ satisfies both literal ODEs
$\ell' = (c_0 / 2) y \ell$ and $y' = (c_0 y^3) / (10 y)$ of `main.tex:648-649` for $k_0 = 0$. -/
theorem case2_rational_ode_solution_k1_zero (c₀ k₂ k₃ t : ℝ) (hden : c₀ * t + k₂ ≠ 0) :
    let ℓ : ℝ → ℝ := fun s ↦ k₃ / (c₀ * s + k₂) ^ 5
    let y : ℝ → ℝ := fun s ↦ -10 / (k₂ + c₀ * s)
    deriv ℓ t = (c₀ / 2) * y t * ℓ t ∧ deriv y t = (c₀ * (y t) ^ 3) / (10 * y t) := by
  have h := case2_rational_ode_solution c₀ 0 k₂ k₃ t hden
  have hden' : k₂ + c₀ * t ≠ 0 := by rw [add_comm]; exact hden
  have hy_ne : -10 / (k₂ + c₀ * t) ≠ 0 := div_ne_zero (by norm_num) hden'
  have hy_eq : (fun s ↦ -10 / (k₂ + c₀ * s)) = fun s ↦ (0 : ℝ) - 10 / (k₂ + c₀ * s) := by
    ext s; ring
  dsimp only; rw [hy_eq, h.1, h.2]
  exact ⟨by ring, by field_simp; ring⟩
/-- Counterexample to the literal $k_1$-dependence in `main.tex:648-656`: for $c_0 = 1$,
$k_1 = 1$, $k_2 = 0$, $k_3 = 1$, at $t = 1$ both literal ODEs $\ell' = (c_0 / 2) y \ell$ and
$y' = (c_0 y^3) / (10 y)$ fail for $y(t) = 1 - 10 / t$ and $\ell(t) = 1 / t^5$. -/
theorem case2_rational_ode_counterexample :
    let ℓ : ℝ → ℝ := fun s ↦ 1 / (1 * s + 0) ^ 5
    let y : ℝ → ℝ := fun s ↦ 1 - 10 / (0 + 1 * s)
    deriv ℓ 1 ≠ (1 / 2 : ℝ) * y 1 * ℓ 1 ∧ deriv y 1 ≠ (1 * (y 1) ^ 3) / (10 * y 1) := by
  have h := case2_rational_ode_solution 1 1 0 1 1 (by norm_num)
  dsimp only; rw [h.1, h.2]; norm_num
/-- Explicit power-law $2 \times 4$ matrix solution for Section 4.2.2 (Case 2,
`main.tex:660-667`). -/
noncomputable def explicitMatrix2DCase2 (c₀ : ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![(10 / c₀) * t⁻¹ ^ 2, 0, 0, (10 / c₀) * t ^ 3],
    ![0, (c₀ / 10) * t ^ 2, (c₀ / 10) * t⁻¹ ^ 3, 0]]
lemma explicitMatrix2DCase2_def (c₀ : ℝ) (t : ℝ) : explicitMatrix2DCase2 c₀ t =
      Matrix.of ![![(10 / c₀) * t⁻¹ ^ 2, 0, 0, (10 / c₀) * t ^ 3],
        ![0, (c₀ / 10) * t ^ 2, (c₀ / 10) * t⁻¹ ^ 3, 0]] := by rfl
/-- Factorization of `explicitMatrix2DCase2` matching `main.tex:660-667`. -/
theorem explicitMatrix2DCase2_eq_diag_mul (c₀ : ℝ) (t : ℝ) : explicitMatrix2DCase2 c₀ t =
      Matrix.of ![![10 / c₀, 0], ![0, c₀ / 10]] *
        Matrix.of ![![t⁻¹ ^ 2, 0, 0, t ^ 3], ![0, t ^ 2, t⁻¹ ^ 3, 0]] := by
  refine matrix_ext_fin2x4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [explicitMatrix2DCase2, Matrix.mul_apply, Fin.sum_univ_two,
      mat2x2_00, mat2x2_01, mat2x2_10, mat2x2_11, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03,
      mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13]; ring
/-- The separated determinant of `explicitMatrix2DCase2` is $1 - (f^1)'(z_1) (f^2)'(z_2)$ for $c_0
\ne 0$ and $t \ne 0$ (`main.tex:639, 660-667`). -/
theorem separatedDet2D_explicitMatrix2DCase2 (f₁ f₂ : ℝ → ℝ) (c₀ : ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) (hf₁ : DifferentiableAt ℝ f₁ (z 0))
    (hf₂ : DifferentiableAt ℝ f₂ (z 1)) (hc₀ : c₀ ≠ 0) (ht : t ≠ 0) :
    separatedDet2D (explicitMatrix2DCase2 c₀) (spatialVec2DCase2 f₁ f₂) z t =
      1 - deriv f₁ (z 0) * deriv f₂ (z 1) := by
  obtain ⟨hf10, hf11⟩ := partialDeriv_comp_zero hf₁
  obtain ⟨hf20, hf21⟩ := partialDeriv_comp_one hf₂
  rw [separatedDet2D_fin_four]
  simp only [matrixMinor2D_apply, explicitMatrix2DCase2_def, mat2x4_00, mat2x4_01, mat2x4_02,
    mat2x4_03, mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13, spatialMinor2D_apply,
    spatialVec2DCase2_zero, spatialVec2DCase2_one, spatialVec2DCase2_two,
    spatialVec2DCase2_three, partialDeriv_id_apply, hf10, hf11, hf20, hf21, fin2_zero_ne_one,
    fin2_one_ne_zero, ite_true, ite_false]
  field_simp; ring
private noncomputable def explicitMatrix2DCase2Deriv1 (c₀ : ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![(10 / c₀) * (-2 * t⁻¹ ^ 3), 0, 0, (10 / c₀) * (3 * t ^ 2)],
    ![0, (c₀ / 10) * (2 * t), (c₀ / 10) * (-3 * t⁻¹ ^ 4), 0]]
private noncomputable def explicitMatrix2DCase2Deriv2 (c₀ : ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![(10 / c₀) * (6 * t⁻¹ ^ 4), 0, 0, (10 / c₀) * (6 * t)],
    ![0, (c₀ / 10) * 2, (c₀ / 10) * (12 * t⁻¹ ^ 5), 0]]
/-- The 2D vorticity equation `vorticityLHS2D = 0` holds identically for `explicitMatrix2DCase2`
with $\rho(z) = c_0 z_2$ for all $c_0 \ne 0$ and $t \ne 0$ (`main.tex:660-667`). -/
theorem vorticityLHS2D_explicitMatrix2DCase2 (f₁ f₂ : ℝ → ℝ) (c₀ : ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) (hf₁ : DifferentiableAt ℝ f₁ (z 0))
    (hf₂ : DifferentiableAt ℝ f₂ (z 1)) (hc₀ : c₀ ≠ 0) (ht : t ≠ 0) :
    vorticityLHS2D (separatedFlow (explicitMatrix2DCase2 c₀) (spatialVec2DCase2 f₁ f₂))
      (fun w ↦ c₀ * w 1) z t = 0 := by
  have hv : ∀ k : Fin 4, DifferentiableAt ℝ (fun w ↦ spatialVec2DCase2 f₁ f₂ w k) z := by
    intro k; fin_cases k <;>
      first | exact differentiableAt_coord _ z | exact differentiableAt_comp_coord 0 hf₁
            | exact differentiableAt_comp_coord 1 hf₂
  have hacc : ∀ w, timeDeriv2Vec
      (separatedFlow (explicitMatrix2DCase2 c₀) (spatialVec2DCase2 f₁ f₂)) w t =
        (explicitMatrix2DCase2Deriv2 c₀ t).mulVec (spatialVec2DCase2 f₁ f₂ w) := by
    refine timeDeriv2Vec_separatedFlow_of_nhds (explicitMatrix2DCase2 c₀)
      (explicitMatrix2DCase2Deriv1 c₀) (explicitMatrix2DCase2Deriv2 c₀ t)
      (spatialVec2DCase2 f₁ f₂) t ?_ (fun i j ↦ ?_)
    · filter_upwards [isOpen_ne.mem_nhds ht] with s (hs : s ≠ 0) i j
      have hm2 : HasDerivAt (fun τ : ℝ ↦ τ⁻¹ ^ 2) (-2 * s⁻¹ ^ 3) s :=
        hasDerivAt_congr (hasDerivAt_pow_comp 2 (hasDerivAt_inv hs))
          (fun _ ↦ rfl) (by push_cast; field_simp)
      have hm3 : HasDerivAt (fun τ : ℝ ↦ τ⁻¹ ^ 3) (-3 * s⁻¹ ^ 4) s :=
        hasDerivAt_congr (hasDerivAt_pow_comp 3 (hasDerivAt_inv hs))
          (fun _ ↦ rfl) (by push_cast; field_simp)
      have hp2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s :=
        hasDerivAt_congr (hasDerivAt_id_pow 2 s) (fun _ ↦ rfl) (by push_cast; ring)
      have hp3 : HasDerivAt (fun τ : ℝ ↦ τ ^ 3) (3 * s ^ 2) s :=
        hasDerivAt_congr (hasDerivAt_id_pow 3 s) (fun _ ↦ rfl) (by push_cast; ring)
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, explicitMatrix2DCase2,
          explicitMatrix2DCase2Deriv1, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03, mat2x4_10,
          mat2x4_11, mat2x4_12, mat2x4_13] <;>
        try exact hasDerivAt_const _ _
      · exact hm2.const_mul (10 / c₀)
      · exact hp3.const_mul (10 / c₀)
      · exact hp2.const_mul (c₀ / 10)
      · exact hm3.const_mul (c₀ / 10)
    · have hm3 : HasDerivAt (fun s : ℝ ↦ -2 * s⁻¹ ^ 3) (6 * t⁻¹ ^ 4) t :=
        hasDerivAt_congr ((hasDerivAt_pow_comp 3 (hasDerivAt_inv ht)).const_mul (-2))
          (fun _ ↦ rfl) (by push_cast; field_simp; ring)
      have hm4 : HasDerivAt (fun s : ℝ ↦ -3 * s⁻¹ ^ 4) (12 * t⁻¹ ^ 5) t :=
        hasDerivAt_congr ((hasDerivAt_pow_comp 4 (hasDerivAt_inv ht)).const_mul (-3))
          (fun _ ↦ rfl) (by push_cast; field_simp; ring)
      have hp2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t :=
        hasDerivAt_congr ((hasDerivAt_id_pow 2 t).const_mul 3) (fun _ ↦ rfl) (by push_cast; ring)
      have hp1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t :=
        hasDerivAt_congr ((hasDerivAt_id t).const_mul 2) (fun _ ↦ rfl) (by ring)
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, explicitMatrix2DCase2Deriv1,
          explicitMatrix2DCase2Deriv2, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03, mat2x4_10,
          mat2x4_11, mat2x4_12, mat2x4_13] <;>
        try exact hasDerivAt_const _ _
      · exact hm3.const_mul (10 / c₀)
      · exact hp2.const_mul (10 / c₀)
      · exact hp1.const_mul (c₀ / 10)
      · exact hm4.const_mul (c₀ / 10)
  rw [vorticityLHS2D_separatedFlow_of_timeDeriv2Vec (explicitMatrix2DCase2 c₀)
    (explicitMatrix2DCase2Deriv2 c₀ t) (spatialVec2DCase2 f₁ f₂) (fun w ↦ c₀ * w 1) z t hacc hv]
  obtain ⟨hp0, hp1⟩ := partialDeriv_linear_one c₀ z
  obtain ⟨hf10, hf11⟩ := partialDeriv_comp_zero hf₁
  obtain ⟨hf20, hf21⟩ := partialDeriv_comp_one hf₂
  simp only [explicitMatrix2DCase2, explicitMatrix2DCase2Deriv2, mat2x4_00, mat2x4_01, mat2x4_02,
    mat2x4_03, mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13, det2Vec_def, spatialGrad_apply, hp0,
    hp1, spatialMinor2D_apply, spatialVec2DCase2_zero, spatialVec2DCase2_one,
    spatialVec2DCase2_two, spatialVec2DCase2_three, partialDeriv_id_apply, hf10, hf11, hf20,
    hf21, fin2_zero_ne_one, fin2_one_ne_zero, ite_true, ite_false]; field_simp; ring

/-! ### Section 4.2.3: Case $n = 2, m = 4$, Case 3 -/

/-- Spatial vector $v(z) = (z_1, z_2, z_2 (f^1)'(z_1) + f^2(z_1), f^1(z_1)) \in \mathbb{R}^4$ for
Section 4.2.3 (Case 3, `main.tex:672`). -/
noncomputable def spatialVec2DCase3 (f₁ f₂ : ℝ → ℝ) (z : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![z 0, z 1, z 1 * deriv f₁ (z 0) + f₂ (z 0), f₁ (z 0)]
lemma spatialVec2DCase3_def (f₁ f₂ : ℝ → ℝ) (z : Fin 2 → ℝ) :
    spatialVec2DCase3 f₁ f₂ z = ![z 0, z 1, z 1 * deriv f₁ (z 0) + f₂ (z 0), f₁ (z 0)] := by rfl
@[simp] lemma spatialVec2DCase3_zero (f₁ f₂) (z) : spatialVec2DCase3 f₁ f₂ z 0 = z 0 := by rfl
@[simp] lemma spatialVec2DCase3_one (f₁ f₂) (z) : spatialVec2DCase3 f₁ f₂ z 1 = z 1 := by rfl
@[simp] lemma spatialVec2DCase3_two (f₁ f₂) (z) :
    spatialVec2DCase3 f₁ f₂ z 2 = z 1 * deriv f₁ (z 0) + f₂ (z 0) := by rfl
@[simp] lemma spatialVec2DCase3_three (f₁ f₂) (z) : spatialVec2DCase3 f₁ f₂ z 3 = f₁ (z 0) := by rfl
/-- Reduced $2 \times 4$ matrix family $A(t)$ for Section 4.2.3 (Case 3, `main.tex:674-680`). -/
noncomputable def matrix2DCase3 (θ b₁₂ b₁₃ ℓ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  rotMatrix2D (θ t) *
    Matrix.of ![![ℓ t * b₁₂ t, b₁₂ t, b₁₃ t, ℓ t * b₁₃ t], ![-ℓ t / b₁₃ t, -1 / b₁₃ t, 0, 0]]
lemma matrix2DCase3_def (θ b₁₂ b₁₃ ℓ : ℝ → ℝ) (t : ℝ) : matrix2DCase3 θ b₁₂ b₁₃ ℓ t =
      rotMatrix2D (θ t) * Matrix.of ![![ℓ t * b₁₂ t, b₁₂ t, b₁₃ t, ℓ t * b₁₃ t],
          ![-ℓ t / b₁₃ t, -1 / b₁₃ t, 0, 0]] := by rfl
private lemma partialDeriv_spatialVec2DCase3_two (f₁ f₂ : ℝ → ℝ) (z : Fin 2 → ℝ)
    (hdf₁ : DifferentiableAt ℝ (deriv f₁) (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 0)) :
    partialDeriv 0 (fun w : Fin 2 → ℝ ↦ w 1 * deriv f₁ (w 0) + f₂ (w 0)) z =
      z 1 * deriv (deriv f₁) (z 0) + deriv f₂ (z 0) ∧
    partialDeriv 1 (fun w : Fin 2 → ℝ ↦ w 1 * deriv f₁ (w 0) + f₂ (w 0)) z = deriv f₁ (z 0) := by
  obtain ⟨hdf10, hdf11⟩ := partialDeriv_comp_zero hdf₁
  obtain ⟨hf20, hf21⟩ := partialDeriv_comp_zero hf₂
  have hmul : ∀ i : Fin 2,
      partialDeriv i (fun w : Fin 2 → ℝ ↦ w 1 * deriv f₁ (w 0) + f₂ (w 0)) z =
        (partialDeriv i (fun w : Fin 2 → ℝ ↦ w 1) z * deriv f₁ (z 0) +
          z 1 * partialDeriv i (fun w : Fin 2 → ℝ ↦ deriv f₁ (w 0)) z) +
        partialDeriv i (fun w : Fin 2 → ℝ ↦ f₂ (w 0)) z := fun i ↦ by
    rw [partialDeriv_add i (f := fun w : Fin 2 → ℝ ↦ w 1 * deriv f₁ (w 0))
      (g := fun w : Fin 2 → ℝ ↦ f₂ (w 0))
      ((differentiableAt_coord 1 z).mul (differentiableAt_comp_coord 0 hdf₁))
      (differentiableAt_comp_coord 0 hf₂), partialDeriv_mul i (f := fun w : Fin 2 → ℝ ↦ w 1)
      (g := fun w : Fin 2 → ℝ ↦ deriv f₁ (w 0))
      (differentiableAt_coord 1 z) (differentiableAt_comp_coord 0 hdf₁)]
  exact ⟨by rw [hmul 0, partialDeriv_id_apply, hdf10, hf20]; simp,
    by rw [hmul 1, partialDeriv_id_apply, hdf11, hf21]; simp⟩
/-- Incompressibility determinant formula for Case 3 (`main.tex:684`): $\det(d\varphi) = -z_2
(f^1)''(z_1) - (f^2)'(z_1)$ whenever $b_{13}(t) \ne 0$. -/
theorem separatedDet2D_matrix2DCase3 (f₁ f₂ : ℝ → ℝ) (θ b₁₂ b₁₃ ℓ : ℝ → ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) (hf₁ : DifferentiableAt ℝ f₁ (z 0))
    (hdf₁ : DifferentiableAt ℝ (deriv f₁) (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 0))
    (hb : b₁₃ t ≠ 0) : separatedDet2D (matrix2DCase3 θ b₁₂ b₁₃ ℓ) (spatialVec2DCase3 f₁ f₂) z t =
      -z 1 * deriv (deriv f₁) (z 0) - deriv f₂ (z 0) := by
  obtain ⟨hv20, hv21⟩ := partialDeriv_spatialVec2DCase3_two f₁ f₂ z hdf₁ hf₂
  obtain ⟨hf10, hf11⟩ := partialDeriv_comp_zero hf₁
  rw [separatedDet2D_fin_four]
  simp only [matrixMinor2D_apply, matrix2DCase3_def, det2_rotMatrix2D_mul, mat2x4_00, mat2x4_01,
    mat2x4_02, mat2x4_03, mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13, spatialMinor2D_apply,
    spatialVec2DCase3_zero, spatialVec2DCase3_one, spatialVec2DCase3_two,
    spatialVec2DCase3_three, partialDeriv_id_apply, hv20, hv21, hf10, hf11, fin2_zero_ne_one,
    fin2_one_ne_zero, ite_true, ite_false]
  field_simp; ring
/-- Elimination of $\ell$ in Section 4.2.3 (`main.tex:688-695`): if $\ell' = \pm k_0 / b_{13}^2$
and $b_{13}' = (c_2 \ell - c_1) b_{13}^4 / (4 k_0)$ near $t$, then $b_{13}$ satisfies the
autonomous second-order ODE $4 b_{13} b_{13}'' - 16 (b_{13}')^2 \mp c_2 b_{13}^3 = 0$. -/
theorem case3_ell_elimination (b₁₃ ℓ : ℝ → ℝ) (k₀ c₁ c₂ t : ℝ)
    (hk₀ : k₀ ≠ 0) (hb : DifferentiableAt ℝ b₁₃ t) (hℓ : DifferentiableAt ℝ ℓ t)
    (hb' : ∀ᶠ s in nhds t, deriv b₁₃ s = (c₂ * ℓ s - c₁) * (b₁₃ s) ^ 4 / (4 * k₀)) :
    (deriv ℓ t = k₀ / (b₁₃ t) ^ 2 →
      4 * b₁₃ t * deriv (deriv b₁₃) t - 16 * (deriv b₁₃ t) ^ 2 - c₂ * (b₁₃ t) ^ 3 = 0) ∧
    (deriv ℓ t = -k₀ / (b₁₃ t) ^ 2 →
      4 * b₁₃ t * deriv (deriv b₁₃) t - 16 * (deriv b₁₃ t) ^ 2 + c₂ * (b₁₃ t) ^ 3 = 0) := by
  have hb'_at : deriv b₁₃ t = (c₂ * ℓ t - c₁) * (b₁₃ t) ^ 4 / (4 * k₀) := hb'.self_of_nhds
  have hnum1 : HasDerivAt (fun s ↦ c₂ * ℓ s - c₁) (c₂ * deriv ℓ t) t := by
    simpa using (hℓ.hasDerivAt.const_mul c₂).sub_const c₁
  have hpow4 : HasDerivAt (fun s ↦ (b₁₃ s) ^ 4) (4 * (b₁₃ t) ^ 3 * deriv b₁₃ t) t :=
    hasDerivAt_congr (hasDerivAt_pow_comp 4 hb.hasDerivAt) (fun _ ↦ rfl) (by push_cast; ring)
  have hd2 : HasDerivAt (deriv b₁₃) ((c₂ * deriv ℓ t * (b₁₃ t) ^ 4 +
        (c₂ * ℓ t - c₁) * (4 * (b₁₃ t) ^ 3 * deriv b₁₃ t)) / (4 * k₀)) t :=
    ((hnum1.mul hpow4).div_const (4 * k₀)).congr_of_eventuallyEq hb'
  rw [hd2.deriv]
  refine ⟨fun hℓ' ↦ ?_, fun hℓ' ↦ ?_⟩ <;>
  · by_cases hbt : b₁₃ t = 0
    · simp [hb'_at, hbt]
    · rw [hℓ', hb'_at]; field_simp; ring
/-- Counterexample to the printed `+ c₂ b₁₃^3` sign in `main.tex:695`: for $k_0 = 1$, $c_1 = 0$,
$c_2 = 1$, the smooth pair $b_{13}(t) = -40 / t^2$, $\ell(t) = t^5 / 8000$ satisfies the
first-order Case 3 system (`main.tex:688-689`) on $(0, \infty)$, satisfies the repaired ODE
$4 b_{13} b_{13}'' - 16 (b_{13}')^2 - c_2 b_{13}^3 = 0$, and violates the printed $+ c_2 b_{13}^3$
equation at $t = 1$. -/
theorem case3_ell_elimination_sign_counterexample :
    let b₁₃ : ℝ → ℝ := fun s ↦ -40 * s⁻¹ ^ 2
    let ℓ : ℝ → ℝ := fun s ↦ s ^ 5 / 8000
    (∀ s > 0, deriv ℓ s = 1 / (b₁₃ s) ^ 2 ∧
      deriv b₁₃ s = (1 * ℓ s - 0) * (b₁₃ s) ^ 4 / (4 * 1)) ∧
    4 * b₁₃ 1 * deriv (deriv b₁₃) 1 - 16 * (deriv b₁₃ 1) ^ 2 - 1 * (b₁₃ 1) ^ 3 = 0 ∧
    4 * b₁₃ 1 * deriv (deriv b₁₃) 1 - 16 * (deriv b₁₃ 1) ^ 2 + 1 * (b₁₃ 1) ^ 3 ≠ 0 := by
  intro b₁₃ ℓ
  have hℓ' : ∀ s : ℝ, deriv ℓ s = s ^ 4 / 1600 := fun s ↦ by
    have h : HasDerivAt ℓ (5 * s ^ 4 / 8000) s :=
      hasDerivAt_congr ((hasDerivAt_id_pow 5 s).div_const 8000) (fun _ ↦ rfl) (by push_cast; ring)
    rw [h.deriv]; ring
  have hb' : ∀ s : ℝ, s ≠ 0 → deriv b₁₃ s = 80 * s⁻¹ ^ 3 := fun s hs ↦ by
    have h : HasDerivAt b₁₃ (-40 * (2 * s⁻¹ * (-s⁻¹ ^ 2))) s :=
      hasDerivAt_congr ((hasDerivAt_pow_comp 2 (hasDerivAt_inv hs)).const_mul (-40))
        (fun _ ↦ rfl) (by push_cast; ring)
    rw [h.deriv]; field_simp; ring
  have hsys : ∀ s > 0, deriv ℓ s = 1 / (b₁₃ s) ^ 2 ∧
      deriv b₁₃ s = (1 * ℓ s - 0) * (b₁₃ s) ^ 4 / (4 * 1) := fun s hs ↦ by
    rw [hℓ' s, hb' s hs.ne']
    exact ⟨by dsimp [b₁₃]; field_simp; ring, by dsimp [b₁₃, ℓ]; field_simp; ring⟩
  have hev : ∀ᶠ s in nhds (1 : ℝ), deriv b₁₃ s = (1 * ℓ s - 0) * (b₁₃ s) ^ 4 / (4 * 1) := by
    filter_upwards
      [isOpen_lt continuous_const continuous_id |>.mem_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
    exact (hsys s hs).2
  have hb_diff : DifferentiableAt ℝ b₁₃ 1 :=
    ((hasDerivAt_pow_comp 2 (hasDerivAt_inv one_ne_zero)).const_mul (-40)).differentiableAt
  have hℓ_diff : DifferentiableAt ℝ ℓ 1 := ((hasDerivAt_id_pow 5 1).div_const 8000).differentiableAt
  have hrep := (case3_ell_elimination b₁₃ ℓ 1 0 1 1 one_ne_zero hb_diff hℓ_diff hev).1
    (hsys 1 zero_lt_one).1
  refine ⟨hsys, hrep, ?_⟩
  have hb1 : b₁₃ 1 = -40 := by dsimp [b₁₃]; norm_num
  intro hbad; rw [hb1] at hrep hbad; linarith
/-- For $c_2 = 0$, the fractional power $b_{13}(t) = t^{-1/3}$ satisfies the reduced Case 3 ODE $4
b_{13} b_{13}'' - 16 (b_{13}')^2 = 0$ for all $t > 0$ (`main.tex:697`). -/
theorem case3_power_ode_solution (t : ℝ) (ht : 0 < t) :
    4 * t ^ (-(1 / 3 : ℝ)) * deriv (deriv (fun s : ℝ ↦ s ^ (-(1 / 3 : ℝ)))) t -
      16 * (deriv (fun s : ℝ ↦ s ^ (-(1 / 3 : ℝ))) t) ^ 2 = 0 := by
  have hd1_near : (fun s ↦ deriv (fun τ : ℝ ↦ τ ^ (-(1 / 3 : ℝ))) s) =ᶠ[nhds t]
      fun s ↦ -(1 / 3 : ℝ) * s ^ (-(4 / 3 : ℝ)) := by
    filter_upwards [isOpen_lt continuous_const continuous_id |>.mem_nhds ht] with s (hs : 0 < s)
    rw [(Real.hasDerivAt_rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hs.ne')).deriv]; norm_num
  have hd2 : HasDerivAt (deriv (fun s : ℝ ↦ s ^ (-(1 / 3 : ℝ))))
      (-(1 / 3 : ℝ) * (-(4 / 3 : ℝ) * t ^ (-(4 / 3 : ℝ) - 1))) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul
      (-(1 / 3 : ℝ))).congr_of_eventuallyEq hd1_near
  have hd1_at : deriv (fun s : ℝ ↦ s ^ (-(1 / 3 : ℝ))) t =
      -(1 / 3 : ℝ) * t ^ (-(4 / 3 : ℝ)) := hd1_near.self_of_nhds
  rw [hd1_at, hd2.deriv]
  have h1 : t ^ (-(1 / 3 : ℝ)) * t ^ (-(4 / 3 : ℝ) - 1) = t ^ (-(8 / 3 : ℝ)) := by
    rw [← Real.rpow_add ht]; norm_num
  have h2 : (t ^ (-(4 / 3 : ℝ))) ^ 2 = t ^ (-(8 / 3 : ℝ)) := by
    rw [sq, ← Real.rpow_add ht]; norm_num
  linear_combination (16 / 9 : ℝ) * h1 - (16 / 9 : ℝ) * h2
/-- Explicit fractional-power $2 \times 4$ matrix solution for Section 4.2.3 (Case 3,
`main.tex:699-703`). -/
noncomputable def explicitMatrix2DCase3 (c₁ : ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, t ^ (-(1 / 3 : ℝ)), (9 / 20) * c₁ * t ^ (4 / 3 : ℝ)],
    ![-(9 / 20) * c₁ * t ^ 2, -t ^ (1 / 3 : ℝ), 0, 0]]
lemma explicitMatrix2DCase3_def (c₁ : ℝ) (t : ℝ) : explicitMatrix2DCase3 c₁ t =
      Matrix.of ![![0, 0, t ^ (-(1 / 3 : ℝ)), (9 / 20) * c₁ * t ^ (4 / 3 : ℝ)],
        ![-(9 / 20) * c₁ * t ^ 2, -t ^ (1 / 3 : ℝ), 0, 0]] := by rfl
/-- The separated determinant of `explicitMatrix2DCase3` is $-z_2 (f^1)''(z_1) - (f^2)'(z_1)$ for
all $t > 0$ (`main.tex:684, 699-703`). -/
theorem separatedDet2D_explicitMatrix2DCase3 (f₁ f₂ : ℝ → ℝ) (c₁ : ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) (hf₁ : DifferentiableAt ℝ f₁ (z 0))
    (hdf₁ : DifferentiableAt ℝ (deriv f₁) (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 0))
    (ht : 0 < t) : separatedDet2D (explicitMatrix2DCase3 c₁) (spatialVec2DCase3 f₁ f₂) z t =
      -z 1 * deriv (deriv f₁) (z 0) - deriv f₂ (z 0) := by
  obtain ⟨hv20, hv21⟩ := partialDeriv_spatialVec2DCase3_two f₁ f₂ z hdf₁ hf₂
  obtain ⟨hf10, hf11⟩ := partialDeriv_comp_zero hf₁
  have hrpow1 : t ^ (1 / 3 : ℝ) * t ^ (-(1 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add ht]; simp
  have hrpow2 : t ^ (1 / 3 : ℝ) * t ^ (4 / 3 : ℝ) = t ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
    have h2 : (t : ℝ) ^ (2 : ℕ) = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
    rw [h2, ← Real.rpow_add ht, ← Real.rpow_add ht]; norm_num
  rw [separatedDet2D_fin_four]
  simp only [matrixMinor2D_apply, explicitMatrix2DCase3_def, mat2x4_00, mat2x4_01, mat2x4_02,
    mat2x4_03, mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13, spatialMinor2D_apply,
    spatialVec2DCase3_zero, spatialVec2DCase3_one, spatialVec2DCase3_two,
    spatialVec2DCase3_three, partialDeriv_id_apply, hv20, hv21, hf10, hf11, fin2_zero_ne_one,
    fin2_one_ne_zero, ite_true, ite_false]
  linear_combination (-z 1 * deriv (deriv f₁) (z 0) - deriv f₂ (z 0)) * hrpow1 -
      ((9 / 20 : ℝ) * c₁ * deriv f₁ (z 0)) * hrpow2
private noncomputable def explicitMatrix2DCase3Deriv1 (c₁ : ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, -(1 / 3 : ℝ) * t ^ (-(4 / 3 : ℝ)),
      (9 / 20) * c₁ * ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ))],
    ![-(9 / 20) * c₁ * (2 * t), -(1 / 3 : ℝ) * t ^ (-(2 / 3 : ℝ)), 0, 0]]
private noncomputable def explicitMatrix2DCase3Deriv2 (c₁ : ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, (4 / 9 : ℝ) * t ^ (-(7 / 3 : ℝ)),
      (9 / 20) * c₁ * ((4 / 9 : ℝ) * t ^ (-(2 / 3 : ℝ)))],
    ![-(9 / 20) * c₁ * 2, (2 / 9 : ℝ) * t ^ (-(5 / 3 : ℝ)), 0, 0]]
/-- The 2D vorticity equation `vorticityLHS2D = 0` holds identically for `explicitMatrix2DCase3`
with $\rho(z) = c_1 z_1$ for all $t > 0$ (`main.tex:699-703`). -/
theorem vorticityLHS2D_explicitMatrix2DCase3 (f₁ f₂ : ℝ → ℝ) (c₁ : ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) (hf₁ : DifferentiableAt ℝ f₁ (z 0))
    (hdf₁ : DifferentiableAt ℝ (deriv f₁) (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 0))
    (ht : 0 < t) :
    vorticityLHS2D (separatedFlow (explicitMatrix2DCase3 c₁) (spatialVec2DCase3 f₁ f₂))
      (fun w ↦ c₁ * w 0) z t = 0 := by
  have hv : ∀ k : Fin 4, DifferentiableAt ℝ (fun w ↦ spatialVec2DCase3 f₁ f₂ w k) z := by
    intro k; fin_cases k <;>
      first | exact differentiableAt_coord _ z | exact differentiableAt_comp_coord 0 hf₁
            | exact ((differentiableAt_coord 1 z).mul (differentiableAt_comp_coord 0 hdf₁)).add
                (differentiableAt_comp_coord 0 hf₂)
  have hacc : ∀ w, timeDeriv2Vec
      (separatedFlow (explicitMatrix2DCase3 c₁) (spatialVec2DCase3 f₁ f₂)) w t =
        (explicitMatrix2DCase3Deriv2 c₁ t).mulVec (spatialVec2DCase3 f₁ f₂ w) := by
    refine timeDeriv2Vec_separatedFlow_of_nhds (explicitMatrix2DCase3 c₁)
      (explicitMatrix2DCase3Deriv1 c₁) (explicitMatrix2DCase3Deriv2 c₁ t)
      (spatialVec2DCase3 f₁ f₂) t ?_ (fun i j ↦ ?_)
    · filter_upwards [isOpen_lt continuous_const continuous_id |>.mem_nhds ht] with s (hs : 0 < s)
      intro i j
      have hm13 : HasDerivAt (fun τ : ℝ ↦ τ ^ (-(1 / 3 : ℝ)))
          (-(1 / 3 : ℝ) * s ^ (-(4 / 3 : ℝ))) s :=
        hasDerivAt_congr (Real.hasDerivAt_rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hs.ne'))
          (fun _ ↦ rfl) (by norm_num)
      have hp43 : HasDerivAt (fun τ : ℝ ↦ τ ^ (4 / 3 : ℝ)) ((4 / 3 : ℝ) * s ^ (1 / 3 : ℝ)) s :=
        hasDerivAt_congr (Real.hasDerivAt_rpow_const (p := (4 / 3 : ℝ)) (Or.inl hs.ne'))
          (fun _ ↦ rfl) (by norm_num)
      have hp2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s :=
        hasDerivAt_congr (hasDerivAt_id_pow 2 s) (fun _ ↦ rfl) (by push_cast; ring)
      have hp13 : HasDerivAt (fun τ : ℝ ↦ -τ ^ (1 / 3 : ℝ))
          (-(1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ))) s :=
        hasDerivAt_congr ((Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hs.ne')).neg)
          (fun _ ↦ rfl) (by norm_num)
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, explicitMatrix2DCase3,
          explicitMatrix2DCase3Deriv1, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03, mat2x4_10,
          mat2x4_11, mat2x4_12, mat2x4_13] <;>
        try exact hasDerivAt_const _ _
      · exact hm13
      · exact hp43.const_mul ((9 / 20) * c₁)
      · exact hp2.const_mul (-(9 / 20) * c₁)
      · exact hp13
    · have hm43 : HasDerivAt (fun s : ℝ ↦ -(1 / 3 : ℝ) * s ^ (-(4 / 3 : ℝ)))
          ((4 / 9 : ℝ) * t ^ (-(7 / 3 : ℝ))) t :=
        hasDerivAt_congr ((Real.hasDerivAt_rpow_const (p := -(4 / 3 : ℝ))
          (Or.inl ht.ne')).const_mul (-(1 / 3 : ℝ))) (fun _ ↦ rfl) (by norm_num; ring)
      have hp13 : HasDerivAt (fun s : ℝ ↦ (4 / 3 : ℝ) * s ^ (1 / 3 : ℝ))
          ((4 / 9 : ℝ) * t ^ (-(2 / 3 : ℝ))) t :=
        hasDerivAt_congr ((Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ))
          (Or.inl ht.ne')).const_mul (4 / 3 : ℝ)) (fun _ ↦ rfl) (by norm_num; ring)
      have hp1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t :=
        hasDerivAt_congr ((hasDerivAt_id t).const_mul 2) (fun _ ↦ rfl) (by ring)
      have hm23 : HasDerivAt (fun s : ℝ ↦ -(1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ)))
          ((2 / 9 : ℝ) * t ^ (-(5 / 3 : ℝ))) t :=
        hasDerivAt_congr ((Real.hasDerivAt_rpow_const (p := -(2 / 3 : ℝ))
          (Or.inl ht.ne')).const_mul (-(1 / 3 : ℝ))) (fun _ ↦ rfl) (by norm_num; ring)
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, explicitMatrix2DCase3Deriv1,
          explicitMatrix2DCase3Deriv2, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03, mat2x4_10,
          mat2x4_11, mat2x4_12, mat2x4_13] <;>
        try exact hasDerivAt_const _ _
      · exact hm43
      · exact hp13.const_mul ((9 / 20) * c₁)
      · exact hp1.const_mul (-(9 / 20) * c₁)
      · exact hm23
  rw [vorticityLHS2D_separatedFlow_of_timeDeriv2Vec (explicitMatrix2DCase3 c₁)
    (explicitMatrix2DCase3Deriv2 c₁ t) (spatialVec2DCase3 f₁ f₂) (fun w ↦ c₁ * w 0) z t hacc hv]
  obtain ⟨hv20, hv21⟩ := partialDeriv_spatialVec2DCase3_two f₁ f₂ z hdf₁ hf₂
  obtain ⟨hp0, hp1⟩ := partialDeriv_linear_zero c₁ z
  obtain ⟨hf10, hf11⟩ := partialDeriv_comp_zero hf₁
  have hr1 : t ^ (-(7 / 3 : ℝ)) * t ^ (4 / 3 : ℝ) = t ^ (-1 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have hr2 : t ^ (-(2 / 3 : ℝ)) * t ^ (-(1 / 3 : ℝ)) = t ^ (-1 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have hr3 : t ^ (-(5 / 3 : ℝ)) * t ^ 2 = t ^ (1 / 3 : ℝ) := by
    have h2 : (t : ℝ) ^ (2 : ℕ) = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
    rw [h2, ← Real.rpow_add ht]; norm_num
  simp only [explicitMatrix2DCase3, explicitMatrix2DCase3Deriv2, mat2x4_00, mat2x4_01, mat2x4_02,
    mat2x4_03, mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13, det2Vec_def, spatialGrad_apply, hp0,
    hp1, spatialMinor2D_apply, spatialVec2DCase3_zero, spatialVec2DCase3_one,
    spatialVec2DCase3_two, spatialVec2DCase3_three, partialDeriv_id_apply, hv20, hv21, hf10,
    hf11, fin2_zero_ne_one, fin2_one_ne_zero, ite_true, ite_false]
  linear_combination (-(1 / 5 : ℝ) * c₁ * (deriv f₁ (z 0)) ^ 2) * hr1 +
    ((1 / 5 : ℝ) * c₁ * (deriv f₁ (z 0)) ^ 2) * hr2 + ((1 / 10 : ℝ) * c₁) * hr3

/-! ### Section 4.2.4: Case $n = 2, m = 4$, Case 4 -/

/-- Spatial vector $v(z) = (z_1, z_2, f^1(z_2), f^2(z_2)) \in \mathbb{R}^4$ for Section 4.2.4
(Case 4, `main.tex:710`). -/
def spatialVec2DCase4 (f₁ f₂ : ℝ → ℝ) (z : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![z 0, z 1, f₁ (z 1), f₂ (z 1)]
lemma spatialVec2DCase4_def (f₁ f₂) (z) :
    spatialVec2DCase4 f₁ f₂ z = ![z 0, z 1, f₁ (z 1), f₂ (z 1)] := by rfl
@[simp] lemma spatialVec2DCase4_zero (f₁ f₂) (z) : spatialVec2DCase4 f₁ f₂ z 0 = z 0 := by rfl
@[simp] lemma spatialVec2DCase4_one (f₁ f₂) (z) : spatialVec2DCase4 f₁ f₂ z 1 = z 1 := by rfl
@[simp] lemma spatialVec2DCase4_two (f₁ f₂) (z) : spatialVec2DCase4 f₁ f₂ z 2 = f₁ (z 1) := by rfl
@[simp] lemma spatialVec2DCase4_three (f₁ f₂) (z) : spatialVec2DCase4 f₁ f₂ z 3 = f₂ (z 1) := by rfl
/-- Reduced $2 \times 4$ matrix family $A(t)$ for Section 4.2.4 (Case 4, `main.tex:712-718`). -/
noncomputable def matrix2DCase4 (θ b₁ b₂ b₃ b₄ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  rotMatrix2D (θ t) * Matrix.of ![![b₁ t, b₂ t, b₃ t, b₄ t], ![0, 1 / b₁ t, 0, 0]]
lemma matrix2DCase4_def (θ b₁ b₂ b₃ b₄ : ℝ → ℝ) (t : ℝ) : matrix2DCase4 θ b₁ b₂ b₃ b₄ t =
      rotMatrix2D (θ t) * Matrix.of ![![b₁ t, b₂ t, b₃ t, b₄ t], ![0, 1 / b₁ t, 0, 0]] := by rfl
/-- Incompressibility determinant formula for Case 4 (`main.tex:720`): $\det(d\varphi) = 1$
whenever $b_1(t) \ne 0$. -/
theorem separatedDet2D_matrix2DCase4 (f₁ f₂ : ℝ → ℝ) (θ b₁ b₂ b₃ b₄ : ℝ → ℝ)
    (z : Fin 2 → ℝ) (t : ℝ) (hf₁ : DifferentiableAt ℝ f₁ (z 1))
    (hf₂ : DifferentiableAt ℝ f₂ (z 1)) (hb : b₁ t ≠ 0) :
    separatedDet2D (matrix2DCase4 θ b₁ b₂ b₃ b₄) (spatialVec2DCase4 f₁ f₂) z t = 1 := by
  obtain ⟨hf10, hf11⟩ := partialDeriv_comp_one hf₁
  obtain ⟨hf20, hf21⟩ := partialDeriv_comp_one hf₂
  rw [separatedDet2D_fin_four]
  simp only [matrixMinor2D_apply, matrix2DCase4_def, det2_rotMatrix2D_mul, mat2x4_00, mat2x4_01,
    mat2x4_02, mat2x4_03, mat2x4_10, mat2x4_11, mat2x4_12, mat2x4_13, spatialMinor2D_apply,
    spatialVec2DCase4_zero, spatialVec2DCase4_one, spatialVec2DCase4_two,
    spatialVec2DCase4_three, partialDeriv_id_apply, hf10, hf11, hf20, hf21, fin2_zero_ne_one,
    fin2_one_ne_zero, ite_true, ite_false]
  field_simp; ring
/-- Separated Cauchy invariant formula for Section 4.2.4 (Case 4, `main.tex:722-724`) with
$\rho(z) = c_0 f^2(z_2)$. -/
theorem separatedCauchy2D_matrix2DCase4 (f₁ f₂ : ℝ → ℝ) (θ b₁ b₂ b₃ b₄ : ℝ → ℝ)
    (c₀ : ℝ) (y : Fin 4 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hf₁ : DifferentiableAt ℝ f₁ (z 1)) (hf₂ : DifferentiableAt ℝ f₂ (z 1))
    (hb : b₁ t ≠ 0) (hθ : DifferentiableAt ℝ θ t)
    (hb₁ : DifferentiableAt ℝ b₁ t) (hb₂ : DifferentiableAt ℝ b₂ t)
    (hb₃ : DifferentiableAt ℝ b₃ t) (hb₄ : DifferentiableAt ℝ b₄ t) :
    separatedCauchy2D (matrix2DCase4 θ b₁ b₂ b₃ b₄) (spatialVec2DCase4 f₁ f₂)
        (fun w ↦ c₀ * f₂ (w 1)) y z t =
      (deriv b₁ t * b₂ t - deriv b₂ t * b₁ t + 2 * deriv θ t) +
        (deriv b₁ t * b₃ t - deriv b₃ t * b₁ t) * deriv f₁ (z 1) +
        (deriv b₁ t * b₄ t - deriv b₄ t * b₁ t - c₀ * y 0 t) * deriv f₂ (z 1) := by
  let B : ℝ → Matrix (Fin 2) (Fin 4) ℝ :=
    fun s ↦ Matrix.of ![![b₁ s, b₂ s, b₃ s, b₄ s], ![0, 1 / b₁ s, 0, 0]]
  have hB11 : DifferentiableAt ℝ (fun s ↦ B s 1 1) t :=
    (hasDerivAt_one_div hb₁ hb).differentiableAt
  have hQ01 := columnWronskian_rotMatrix2D_mul θ B 0 1 t hθ
    hb₁ (differentiableAt_const 0) hb₂ hB11
  have hQ02 := columnWronskian_rotMatrix2D_mul θ B 0 2 t hθ
    hb₁ (differentiableAt_const 0) hb₃ (differentiableAt_const 0)
  have hQ03 := columnWronskian_rotMatrix2D_mul θ B 0 3 t hθ
    hb₁ (differentiableAt_const 0) hb₄ (differentiableAt_const 0)
  obtain ⟨hf10, hf11⟩ := partialDeriv_comp_one hf₁
  obtain ⟨hf20, hf21⟩ := partialDeriv_comp_one hf₂
  have hp0 : partialDeriv 0 (fun w : Fin 2 → ℝ ↦ c₀ * f₂ (w 1)) z = 0 := by
    rw [partialDeriv_const_mul 0 c₀ (differentiableAt_comp_coord 1 hf₂), hf20, mul_zero]
  have hp1 : partialDeriv 1 (fun w : Fin 2 → ℝ ↦ c₀ * f₂ (w 1)) z = c₀ * deriv f₂ (z 1) := by
    rw [partialDeriv_const_mul 1 c₀ (differentiableAt_comp_coord 1 hf₂), hf21]
  rw [separatedCauchy2D_fin_four, funext (matrix2DCase4_def θ b₁ b₂ b₃ b₄), hQ01, hQ02, hQ03]
  have hd00 : deriv (fun s ↦ B s 0 0) t = deriv b₁ t := by rfl
  have hd01 : deriv (fun s ↦ B s 0 1) t = deriv b₂ t := by rfl
  have hd02 : deriv (fun s ↦ B s 0 2) t = deriv b₃ t := by rfl
  have hd03 : deriv (fun s ↦ B s 0 3) t = deriv b₄ t := by rfl
  have hd10 : deriv (fun s ↦ B s 1 0) t = 0 := deriv_const t 0
  simp only [columnWronskian_fin_two, matrixMinor2D_apply, hd00, hd01, hd02, hd03, hd10]
  simp only [B, mat2x4_00, mat2x4_01, mat2x4_02, mat2x4_03, mat2x4_10, mat2x4_11, mat2x4_12,
    mat2x4_13, spatialMinor2D_apply, det2Vec_def, spatialGrad_apply, hp0, hp1,
    spatialVec2DCase4_zero, spatialVec2DCase4_one, spatialVec2DCase4_two,
    spatialVec2DCase4_three, partialDeriv_id_apply, hf10, hf11, hf20, hf21, fin2_zero_ne_one,
    fin2_one_ne_zero, ite_true, ite_false]; field_simp; ring
/-- General solution identities for the Section 4.2.4 ODE system (`main.tex:725-732`). -/
theorem case4_ode_solution_identities (f₁ f₂ : ℝ → ℝ) (θ b₁ b₂ b₃ b₄ : ℝ → ℝ)
    (c₀ c₁₂ c₁₃ c₁₄ : ℝ) (y : Fin 4 → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hf₁ : DifferentiableAt ℝ f₁ (z 1)) (hf₂ : DifferentiableAt ℝ f₂ (z 1))
    (hb : b₁ t ≠ 0) (hθ : DifferentiableAt ℝ θ t)
    (hb₁ : DifferentiableAt ℝ b₁ t) (hb₂ : DifferentiableAt ℝ b₂ t)
    (hb₃ : DifferentiableAt ℝ b₃ t) (hb₄ : DifferentiableAt ℝ b₄ t)
    (hode2 : deriv (fun s ↦ b₂ s / b₁ s) t = (2 * deriv θ t - c₁₂) / (b₁ t) ^ 2)
    (hode3 : deriv (fun s ↦ b₃ s / b₁ s) t = -c₁₃ / (b₁ t) ^ 2)
    (hode4 : deriv (fun s ↦ b₄ s / b₁ s) t = -(c₀ * y 0 t + c₁₄) / (b₁ t) ^ 2) :
    (deriv b₁ t * b₂ t - deriv b₂ t * b₁ t + 2 * deriv θ t = c₁₂) ∧
    (deriv b₁ t * b₃ t - deriv b₃ t * b₁ t = c₁₃) ∧
    (deriv b₁ t * b₄ t - deriv b₄ t * b₁ t - c₀ * y 0 t = c₁₄) ∧
    separatedCauchy2D (matrix2DCase4 θ b₁ b₂ b₃ b₄) (spatialVec2DCase4 f₁ f₂)
        (fun w ↦ c₀ * f₂ (w 1)) y z t =
      c₁₂ + c₁₃ * deriv f₁ (z 1) + c₁₄ * deriv f₂ (z 1) := by
  have hdiv2 : deriv (fun s ↦ b₂ s / b₁ s) t =
      (deriv b₂ t * b₁ t - b₂ t * deriv b₁ t) / (b₁ t) ^ 2 :=
    (hb₂.hasDerivAt.div hb₁.hasDerivAt hb).deriv
  have hdiv3 : deriv (fun s ↦ b₃ s / b₁ s) t =
      (deriv b₃ t * b₁ t - b₃ t * deriv b₁ t) / (b₁ t) ^ 2 :=
    (hb₃.hasDerivAt.div hb₁.hasDerivAt hb).deriv
  have hdiv4 : deriv (fun s ↦ b₄ s / b₁ s) t =
      (deriv b₄ t * b₁ t - b₄ t * deriv b₁ t) / (b₁ t) ^ 2 :=
    (hb₄.hasDerivAt.div hb₁.hasDerivAt hb).deriv
  rw [hdiv2] at hode2; rw [hdiv3] at hode3; rw [hdiv4] at hode4
  have hsq : (b₁ t) ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have h2 : deriv b₁ t * b₂ t - deriv b₂ t * b₁ t + 2 * deriv θ t = c₁₂ := by
    have hmul := congr_arg (· * (b₁ t) ^ 2) hode2
    simp only [div_mul_cancel₀ _ hsq] at hmul; linarith
  have h3 : deriv b₁ t * b₃ t - deriv b₃ t * b₁ t = c₁₃ := by
    have hmul := congr_arg (· * (b₁ t) ^ 2) hode3
    simp only [div_mul_cancel₀ _ hsq] at hmul; linarith
  have h4 : deriv b₁ t * b₄ t - deriv b₄ t * b₁ t - c₀ * y 0 t = c₁₄ := by
    have hmul := congr_arg (· * (b₁ t) ^ 2) hode4
    simp only [div_mul_cancel₀ _ hsq] at hmul; linarith
  refine ⟨h2, h3, h4, ?_⟩
  rw [separatedCauchy2D_matrix2DCase4 f₁ f₂ θ b₁ b₂ b₃ b₄ c₀ y z t
    hf₁ hf₂ hb hθ hb₁ hb₂ hb₃ hb₄, h2, h3, h4]

end Papers.arxiv_2309_09692
