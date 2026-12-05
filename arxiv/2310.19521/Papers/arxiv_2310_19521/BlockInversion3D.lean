module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Milani, Florent Renac, Jean Ruel,
   "Maximum principle preserving time implicit DGSEM for linear scalar hyperbolic conservation
   laws", arXiv:2310.19521, https://arxiv.org/abs/2310.19521. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_2310_19521.CalLEigen

/-!
# 3D Diagonal Block Diagonalization, Woodbury Inversion, and Algorithm 3

This module formalizes Appendix C.3 and Algorithm 3 (`algo:invert_L3d^v`) of `arXiv:2310.19521`:
the complex Kronecker diagonalization and explicit inverse of the 3D high-order diagonal block
`L_{3d} (M ⊗ M ⊗ M)`, the low-rank decomposition `L_{3d}^v = L_{3d}^0 - U_v V_vᵀ` for the 3D
low-order diagonal block with graph viscosity, unconditional invertibility of `L_{3d}^0`,
`L_{3d}^v`, and the Woodbury capacitance matrix, and exactness of Steps 1–4 of Algorithm 3.

## Main declarations
- `psi3D`, `blockL3D_eq_weighted_blockL1D`, `blockL3D_diagonalization`, `psi3D_ne_zero`,
  `isUnit_blockL3D`, `isUnit_blockL3D_mul_mass`, `blockL3D_mul_mass_inv_eq`
- `uvMat3D`, `vvMat3D`, `blockL3Dv_eq_sub_uv_vv`, `psi3D0`, `blockL3D0_diagonalization`,
  `psi3D0_ne_zero`, `isUnit_blockL3D0`, `isUnit_blockL3Dv`, `isUnit_blockL3Dv_mul_mass`,
  `isUnit_capacitance3D`, `blockL3Dv_inv_woodbury`
- `uvRInv3D`, `algo_invert_L3d_v_step1_eq`, `algo_invert_L3d_v_step2_eq`,
  `algo_invert_L3d_v_correct`

## Source correspondence
- Appendix C.3 (`app:3D_DGSEM_scheme`, Section "Inversion of diagonal blocks") and Algorithm 3
  (`algo:invert_L3d^v`) in `arXiv:2310.19521`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2310_19521

open scoped Matrix Kronecker
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

public section

/-! ### Private Kronecker, complexification, and 1D energy helpers -/

private theorem isUnit_kronecker {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] {A : Matrix m m R} {B : Matrix n n R}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (A ⊗ₖ B) := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet := (Matrix.isUnit_iff_isUnit_det B).mp hB
  refine ⟨⟨A ⊗ₖ B, A⁻¹ ⊗ₖ B⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv A hAdet,
      Matrix.mul_nonsing_inv B hBdet, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul A hAdet,
      Matrix.nonsing_inv_mul B hBdet, Matrix.one_kronecker_one]

private theorem map_kronecker {m n m' n' R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix m n R) (B : Matrix m' n' R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp [Matrix.kroneckerMap_apply]

private theorem isUnit_of_map_complex {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : IsUnit (A.map (algebraMap ℝ ℂ))) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h ⊢
  intro hdet
  apply h
  change ((algebraMap ℝ ℂ).mapMatrix A).det = 0
  rw [← RingHom.map_det, hdet, map_zero]

private theorem isUnit_inv_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : IsUnit A⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩

private theorem inv_map_complex_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) :
    (A⁻¹).map (algebraMap ℝ ℂ) = (A.map (algebraMap ℝ ℂ))⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.map_one _ (map_zero _) (map_one _)]

private theorem isUnit_diagonal_of_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {d : n → K} (hd : ∀ i, d i ≠ 0) : IsUnit (Matrix.diagonal d) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

private theorem weightVec_pos {p : ℕ} (hp : 1 ≤ p) (k : Fin (p + 1)) :
    0 < weightVec p k := by
  rw [weightVec_apply]
  exact div_pos (gllRefWeights_pos hp k) zero_lt_two

private theorem weightVec_nonneg {p : ℕ} (hp : 1 ≤ p) (k : Fin (p + 1)) :
    0 ≤ weightVec p k :=
  le_of_lt (weightVec_pos hp k)

private theorem sum_weightVec_eq_one {p : ℕ} (hp : 1 ≤ p) :
    ∑ k : Fin (p + 1), weightVec p k = 1 := by
  have hsum : ∑ k : Fin (p + 1), gllRefWeights p k = 2 := by
    have h := sum_gllRefWeights hp
    exact h
  simp_rw [weightVec_apply, ← Finset.sum_div, hsum]
  norm_num

private theorem sum_ite_and_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (g : ι → ι → ℝ) :
    ∑ k : ι, ∑ l : ι, (if k = a ∧ l = a then (1 : ℝ) else 0) * g k l = g a a := by
  have hi : ∀ k : ι, ∑ l : ι, (if k = a ∧ l = a then (1 : ℝ) else 0) * g k l =
      if k = a then g a a else 0 := fun k ↦ by by_cases hk : k = a <;> simp [hk]
  simp_rw [hi]; simp

private theorem neg_calLMatrix_mul_mass_quadForm {p : ℕ} (hp : 1 ≤ p) (f : Fin (p + 1) → ℝ) :
    f ⬝ᵥ (((-calLMatrix p) * massMatrix1D p) *ᵥ f) =
      ((f (Fin.last p)) ^ 2 + (f 0) ^ 2) / 4 := by
  have hωp : gllRefWeights p (Fin.last p) ≠ 0 := ne_of_gt (gllRefWeights_pos hp (Fin.last p))
  have hentry : ∀ k l : Fin (p + 1),
      ((-calLMatrix p) * massMatrix1D p) k l =
        -(gllRefWeights p l * gllDiffMatrix p l k) / 2 +
          if k = Fin.last p ∧ l = Fin.last p then (1 / 2 : ℝ) else 0 := by
    intro k l
    rw [Matrix.neg_mul, Matrix.neg_apply, massMatrix1D_def, Matrix.mul_diagonal, calLMatrix_apply,
      weightVec_apply]
    by_cases hkl : k = Fin.last p ∧ l = Fin.last p
    · rcases hkl with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      field_simp [hωp]
      ring
    · simp only [hkl, ↓reduceIte, sub_zero]
      ring
  have hdot : f ⬝ᵥ (((-calLMatrix p) * massMatrix1D p) *ᵥ f) =
      -(1 / 2 : ℝ) * (∑ k, ∑ l, gllRefWeights p l * gllDiffMatrix p l k * (f k * f l)) +
        (1 / 2 : ℝ) * (f (Fin.last p)) ^ 2 := by
    change ∑ k, f k * (∑ l, ((-calLMatrix p) * massMatrix1D p) k l * f l) = _
    simp_rw [hentry, add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    · have h2 : ∑ k : Fin (p + 1), f k * ∑ l : Fin (p + 1),
          (if k = Fin.last p ∧ l = Fin.last p then (1 / 2 : ℝ) else 0) * f l =
          ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
            (if k = Fin.last p ∧ l = Fin.last p then (1 : ℝ) else 0) *
              ((1 / 2 : ℝ) * (f k * f l)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hkl : k = Fin.last p ∧ l = Fin.last p <;> simp [hkl]; ring
      rw [h2, sum_ite_and_eq]
      ring
  have hswap : ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
      gllRefWeights p k * gllDiffMatrix p k l * (f k * f l) =
      ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
        gllRefWeights p l * gllDiffMatrix p l k * (f k * f l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hsbp : 2 * ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
      gllRefWeights p l * gllDiffMatrix p l k * (f k * f l) =
      (f (Fin.last p)) ^ 2 - (f 0) ^ 2 := by
    have h2 : 2 * ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
        gllRefWeights p l * gllDiffMatrix p l k * (f k * f l) =
        ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
          (gllRefWeights p k * gllDiffMatrix p k l + gllRefWeights p l * gllDiffMatrix p l k) *
            (f k * f l) := by
      simp_rw [add_mul, Finset.sum_add_distrib, hswap]; ring
    rw [h2]
    simp_rw [gll_sbp_entry hp, sub_mul, Finset.sum_sub_distrib, sum_ite_and_eq]
    ring
  linarith

private theorem one_sub_rankOne_mul_mass_quadForm {p : ℕ} (hp : 1 ≤ p) (f : Fin (p + 1) → ℝ) :
    let P : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.vecMulVec (weightVec p) (fun _ ↦ 1)
    f ⬝ᵥ (((1 - P) * massMatrix1D p) *ᵥ f) =
      (1 / 2 : ℝ) * ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
        weightVec p k * weightVec p l * (f k - f l) ^ 2 := by
  intro P
  have hwsum : ∑ k : Fin (p + 1), weightVec p k = 1 := sum_weightVec_eq_one hp
  have hlhs : f ⬝ᵥ (((1 - P) * massMatrix1D p) *ᵥ f) =
      (∑ k : Fin (p + 1), weightVec p k * (f k) ^ 2) -
        ∑ k : Fin (p + 1), ∑ l : Fin (p + 1), weightVec p k * weightVec p l * (f k * f l) := by
    rw [sub_mul, one_mul, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · rw [massMatrix1D_def]
      change ∑ k, f k * ((Matrix.diagonal (weightVec p) *ᵥ f) k) = _
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_diagonal]; ring
    · change ∑ k, f k * (∑ l, (P * massMatrix1D p) k l * f l) = _
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [massMatrix1D_def, Matrix.mul_diagonal]
      simp only [P, Matrix.vecMulVec_apply, mul_one]
      ring
  have hrhs : ∑ k : Fin (p + 1), ∑ l : Fin (p + 1),
      weightVec p k * weightVec p l * (f k - f l) ^ 2 =
      2 * (∑ k : Fin (p + 1), weightVec p k * (f k) ^ 2) -
        2 * ∑ k : Fin (p + 1), ∑ l : Fin (p + 1), weightVec p k * weightVec p l * (f k * f l) := by
    have hexp : ∀ k l : Fin (p + 1), weightVec p k * weightVec p l * (f k - f l) ^ 2 =
        weightVec p k * (f k) ^ 2 * weightVec p l +
          weightVec p k * (weightVec p l * (f l) ^ 2) -
          2 * (weightVec p k * weightVec p l * (f k * f l)) := fun k l ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hwsum, mul_one, one_mul]
    ring
  rw [hlhs, hrhs]; ring

private theorem quadForm_kronecker_right_nonneg {p : ℕ} (hp : 1 ≤ p)
    {B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : ∀ f, 0 ≤ f ⬝ᵥ (B *ᵥ f))
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    0 ≤ U ⬝ᵥ (((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ B) *ᵥ U) := by
  have hsum : U ⬝ᵥ (((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ B) *ᵥ U) =
      ∑ r : Fin (p + 1), ∑ m : Fin (p + 1),
        weightVec p r * weightVec p m *
          ((fun l ↦ U ((r, m), l)) ⬝ᵥ (B *ᵥ fun l ↦ U ((r, m), l))) := by
    change ∑ rml, U rml * (∑ rml', ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ B) rml rml' * U rml') = _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hinner : ∀ l : Fin (p + 1),
        ∑ rml' : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
          ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ B) ((r, m), l) rml' * U rml' =
          weightVec p r * weightVec p m * ∑ l', B l l' * U ((r, m), l') := by
      intro l
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single m]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l' _ ↦ ?_
          simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply, weightVec_apply, ↓reduceIte]
          ring
        · intro m' _ hm'
          refine Finset.sum_eq_zero fun l' _ ↦ ?_
          simp [Matrix.kroneckerMap_apply, massMatrix1D_apply, Ne.symm hm']
        · intro h; exact (h (Finset.mem_univ m)).elim
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
        simp [Matrix.kroneckerMap_apply, massMatrix1D_apply, Ne.symm hr']
      · intro h; exact (h (Finset.mem_univ r)).elim
    simp_rw [hinner]
    change ∑ l, U ((r, m), l) * (weightVec p r * weightVec p m * ∑ l', B l l' * U ((r, m), l')) =
      weightVec p r * weightVec p m * ∑ l, U ((r, m), l) * ∑ l', B l l' * U ((r, m), l')
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun m _ ↦
    mul_nonneg (mul_nonneg (weightVec_nonneg hp r) (weightVec_nonneg hp m)) (hB _)

private theorem quadForm_kronecker_mid_nonneg {p : ℕ} (hp : 1 ≤ p)
    {B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : ∀ f, 0 ≤ f ⬝ᵥ (B *ᵥ f))
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    0 ≤ U ⬝ᵥ (((massMatrix1D p ⊗ₖ B) ⊗ₖ massMatrix1D p) *ᵥ U) := by
  have hsum : U ⬝ᵥ (((massMatrix1D p ⊗ₖ B) ⊗ₖ massMatrix1D p) *ᵥ U) =
      ∑ r : Fin (p + 1), ∑ l : Fin (p + 1),
        weightVec p r * weightVec p l *
          ((fun m ↦ U ((r, m), l)) ⬝ᵥ (B *ᵥ fun m ↦ U ((r, m), l))) := by
    change ∑ rml, U rml * (∑ rml', ((massMatrix1D p ⊗ₖ B) ⊗ₖ massMatrix1D p) rml rml' * U rml') = _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hinner : ∀ m : Fin (p + 1),
        ∑ rml' : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
          ((massMatrix1D p ⊗ₖ B) ⊗ₖ massMatrix1D p) ((r, m), l) rml' * U rml' =
          weightVec p r * weightVec p l * ∑ m', B m m' * U ((r, m'), l) := by
      intro m
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        rw [Finset.sum_eq_single l]
        · simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply, weightVec_apply, ↓reduceIte]
          ring
        · intro l' _ hl'
          simp [Matrix.kroneckerMap_apply, massMatrix1D_apply, Ne.symm hl']
        · intro h; exact (h (Finset.mem_univ l)).elim
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
        simp [Matrix.kroneckerMap_apply, massMatrix1D_apply, Ne.symm hr']
      · intro h; exact (h (Finset.mem_univ r)).elim
    simp_rw [hinner]
    change ∑ m, U ((r, m), l) * (weightVec p r * weightVec p l * ∑ m', B m m' * U ((r, m'), l)) =
      weightVec p r * weightVec p l * ∑ m, U ((r, m), l) * ∑ m', B m m' * U ((r, m'), l)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum]
  exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (weightVec_nonneg hp r) (weightVec_nonneg hp l)) (hB _)

private theorem quadForm_kronecker_left_nonneg {p : ℕ} (hp : 1 ≤ p)
    {B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : ∀ f, 0 ≤ f ⬝ᵥ (B *ᵥ f))
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    0 ≤ U ⬝ᵥ (((B ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ U) := by
  have hsum : U ⬝ᵥ (((B ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ U) =
      ∑ m : Fin (p + 1), ∑ l : Fin (p + 1),
        weightVec p m * weightVec p l *
          ((fun r ↦ U ((r, m), l)) ⬝ᵥ (B *ᵥ fun r ↦ U ((r, m), l))) := by
    change ∑ rml, U rml * (∑ rml', ((B ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) rml rml' * U rml') = _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hinner : ∀ r : Fin (p + 1),
        ∑ rml' : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
          ((B ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) ((r, m), l) rml' * U rml' =
          weightVec p m * weightVec p l * ∑ r', B r r' * U ((r', m), l) := by
      intro r
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single l]
        · simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply, weightVec_apply, ↓reduceIte]
          ring
        · intro l' _ hl'
          simp [Matrix.kroneckerMap_apply, massMatrix1D_apply, Ne.symm hl']
        · intro h; exact (h (Finset.mem_univ l)).elim
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun l' _ ↦ ?_
        simp [Matrix.kroneckerMap_apply, massMatrix1D_apply, Ne.symm hm']
      · intro h; exact (h (Finset.mem_univ m)).elim
    simp_rw [hinner]
    change ∑ r, U ((r, m), l) * (weightVec p m * weightVec p l * ∑ r', B r r' * U ((r', m), l)) =
      weightVec p m * weightVec p l * ∑ r, U ((r, m), l) * ∑ r', B r r' * U ((r', m), l)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum]
  exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (weightVec_nonneg hp m) (weightVec_nonneg hp l)) (hB _)

private theorem quadForm_mass3D_pos {p : ℕ} (hp : 1 ≤ p)
    {U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ} (hU : U ≠ 0) :
    0 < U ⬝ᵥ (((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ U) := by
  have hsum : U ⬝ᵥ (((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ U) =
      ∑ rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
        weightVec p rml.1.1 * weightVec p rml.1.2 * weightVec p rml.2 * (U rml) ^ 2 := by
    change ∑ rml, U rml *
      (∑ rml', ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) rml rml' * U rml') = _
    refine Finset.sum_congr rfl fun rml _ ↦ ?_
    rw [Finset.sum_eq_single rml]
    · simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply, weightVec_apply, ↓reduceIte]
      ring
    · intro rml' _ hne
      have h0 : ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) rml rml' = 0 := by
        simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply]
        by_cases h1 : rml.1.1 = rml'.1.1
        · by_cases h2 : rml.1.2 = rml'.1.2
          · have h3 : rml.2 ≠ rml'.2 := by
              intro h3; apply hne; exact Prod.ext (Prod.ext h1.symm h2.symm) h3.symm
            simp [h3]
          · simp [h2]
        · simp [h1]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ rml)).elim
  rw [hsum]
  obtain ⟨rml₀, hrml₀⟩ : ∃ rml, U rml ≠ 0 := Function.ne_iff.mp hU
  refine Finset.sum_pos' (fun rml _ ↦ ?_) ⟨rml₀, Finset.mem_univ rml₀, ?_⟩
  · have hw1 : 0 < weightVec p rml.1.1 := weightVec_pos hp rml.1.1
    have hw2 : 0 < weightVec p rml.1.2 := weightVec_pos hp rml.1.2
    have hw3 : 0 < weightVec p rml.2 := weightVec_pos hp rml.2
    positivity
  · have hw1 : 0 < weightVec p rml₀.1.1 := weightVec_pos hp rml₀.1.1
    have hw2 : 0 < weightVec p rml₀.1.2 := weightVec_pos hp rml₀.1.2
    have hw3 : 0 < weightVec p rml₀.2 := weightVec_pos hp rml₀.2
    have hsq : 0 < (U rml₀) ^ 2 := sq_pos_of_ne_zero hrml₀
    positivity

/-! ### 3D high-order diagonal block diagonalization and explicit inverse (Appendix C.3) -/

/-- Eigenvalues of the 3D high-order diagonal block `L_{3d}` (`Ψ_{3d}`, Appendix C.3):
`1 - 2 (λ_x ψ_l + λ_y ψ_m + λ_z ψ_r)` for index `rml = ((r, m), l)`. -/
noncomputable def psi3D {p : ℕ} (ψ : Fin (p + 1) → ℂ) (lamX lamY lamZ : ℝ) :
    (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℂ :=
  fun rml ↦ 1 - 2 * ((lamX : ℂ) * ψ rml.2 + (lamY : ℂ) * ψ rml.1.2 + (lamZ : ℂ) * ψ rml.1.1)

theorem psi3D_def {p : ℕ} (ψ : Fin (p + 1) → ℂ) (lamX lamY lamZ : ℝ) :
    psi3D ψ lamX lamY lamZ = fun rml ↦
      1 - 2 * ((lamX : ℂ) * ψ rml.2 + (lamY : ℂ) * ψ rml.1.2 + (lamZ : ℂ) * ψ rml.1.1) := by
  rfl

@[simp]
theorem psi3D_apply {p : ℕ} (ψ : Fin (p + 1) → ℂ) (lamX lamY lamZ : ℝ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) :
    psi3D ψ lamX lamY lamZ rml =
      1 - 2 * ((lamX : ℂ) * ψ rml.2 + (lamY : ℂ) * ψ rml.1.2 + (lamZ : ℂ) * ψ rml.1.1) := by
  rfl

/-- Weighted Kronecker decomposition of `L_{3d}` in terms of `L_{1d}(λ)` where
`λ = λ_x + λ_y + λ_z ≠ 0` (Appendix C.3). -/
theorem blockL3D_eq_weighted_blockL1D (p : ℕ) {lamX lamY lamZ : ℝ}
    (hlam : lamX + lamY + lamZ ≠ 0) :
    let I : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1
    let lam : ℝ := lamX + lamY + lamZ
    blockL3D p lamX lamY lamZ =
      (lamX / lam) • ((I ⊗ₖ I) ⊗ₖ blockL1D p lam) +
        (lamY / lam) • ((I ⊗ₖ blockL1D p lam) ⊗ₖ I) +
        (lamZ / lam) • ((blockL1D p lam ⊗ₖ I) ⊗ₖ I) := by
  intro I lam
  have h1 : lamX / lam + lamY / lam + lamZ / lam = 1 := by
    dsimp only [lam]; field_simp [hlam]
  have hx : (lamX / lam) * (2 * lam) = 2 * lamX := by
    dsimp only [lam]; field_simp [hlam]
  have hy : (lamY / lam) * (2 * lam) = 2 * lamY := by
    dsimp only [lam]; field_simp [hlam]
  have hz : (lamZ / lam) * (2 * lam) = 2 * lamZ := by
    dsimp only [lam]; field_simp [hlam]
  rw [blockL3D_def, blockL1D_def]
  ext ⟨⟨r, m⟩, l⟩ ⟨⟨r', m'⟩, l'⟩
  simp only [I, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hr : r = r' <;> by_cases hm : m = m' <;> by_cases hl : l = l'
  · subst hr; subst hm; subst hl
    simp only [↓reduceIte, one_mul, mul_one]
    calc
      1 - 2 * lamX * calLMatrix p l l - 2 * lamY * calLMatrix p m m -
          2 * lamZ * calLMatrix p r r
        = (lamX / lam + lamY / lam + lamZ / lam) -
            (lamX / lam) * (2 * lam) * calLMatrix p l l -
            (lamY / lam) * (2 * lam) * calLMatrix p m m -
            (lamZ / lam) * (2 * lam) * calLMatrix p r r := by rw [h1, hx, hy, hz]
      _ = _ := by ring
  all_goals
    simp [-calLMatrix_apply, hr, hm, hl, ← mul_assoc, hx, hy, hz]

/-- Complex diagonalization of `L_{3d}` via `R ⊗ R ⊗ R` (Appendix C.3). -/
theorem blockL3D_diagonalization {p : ℕ} (lamX lamY lamZ : ℝ) {ψ : Fin (p + 1) → ℂ}
    {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ} (hR : IsUnit R)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹) :
    (blockL3D p lamX lamY lamZ).map (algebraMap ℝ ℂ) =
      ((R ⊗ₖ R) ⊗ₖ R) * Matrix.diagonal (psi3D ψ lamX lamY lamZ) * ((R ⊗ₖ R) ⊗ₖ R)⁻¹ := by
  have hR_det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRR : IsUnit (R ⊗ₖ R) := isUnit_kronecker hR hR
  have hRRR : IsUnit ((R ⊗ₖ R) ⊗ₖ R) := isUnit_kronecker hRR hR
  have hRRR_det := (Matrix.isUnit_iff_isUnit_det ((R ⊗ₖ R) ⊗ₖ R)).mp hRRR
  have hinv : ((R ⊗ₖ R) ⊗ₖ R)⁻¹ = (R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹ := by
    rw [kronecker_inv hRR hR, kronecker_inv hR hR]
  have hI : (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) = R * 1 * R⁻¹ := by
    rw [mul_one, Matrix.mul_nonsing_inv R hR_det]
  let IC : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ := 1
  have hmap : (blockL3D p lamX lamY lamZ).map (algebraMap ℝ ℂ) =
      1 - (2 * (lamX : ℂ)) • ((IC ⊗ₖ IC) ⊗ₖ calLMatrixC p) -
        (2 * (lamY : ℂ)) • ((IC ⊗ₖ calLMatrixC p) ⊗ₖ IC) -
        (2 * (lamZ : ℂ)) • ((calLMatrixC p ⊗ₖ IC) ⊗ₖ IC) := by
    ext rml rml'
    simp only [blockL3D_def, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, calLMatrixC_apply, IC, map_sub, map_mul]
    simp only [Matrix.one_apply, apply_ite (algebraMap ℝ ℂ), map_one, map_zero,
      Complex.coe_algebraMap, Complex.ofReal_ofNat]
  have hdiag_split : Matrix.diagonal (psi3D ψ lamX lamY lamZ) =
      1 - (2 * (lamX : ℂ)) • ((IC ⊗ₖ IC) ⊗ₖ Matrix.diagonal ψ) -
        (2 * (lamY : ℂ)) • ((IC ⊗ₖ Matrix.diagonal ψ) ⊗ₖ IC) -
        (2 * (lamZ : ℂ)) • ((Matrix.diagonal ψ ⊗ₖ IC) ⊗ₖ IC) := by
    ext ⟨⟨r, m⟩, l⟩ ⟨⟨r', m'⟩, l'⟩
    simp only [Matrix.diagonal_apply, psi3D_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Matrix.one_apply, IC]
    by_cases hr : r = r' <;> by_cases hm : m = m' <;> by_cases hl : l = l'
    · subst hr; subst hm; subst hl; simp; ring
    all_goals simp [hr, hm, hl]
  have h1 : ((R ⊗ₖ R) ⊗ₖ R) * (1 : Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) _ ℂ) *
      ((R ⊗ₖ R) ⊗ₖ R)⁻¹ = 1 := by
    rw [mul_one, Matrix.mul_nonsing_inv _ hRRR_det]
  have hX : ((R ⊗ₖ R) ⊗ₖ R) * ((IC ⊗ₖ IC) ⊗ₖ Matrix.diagonal ψ) * ((R ⊗ₖ R) ⊗ₖ R)⁻¹ =
      (IC ⊗ₖ IC) ⊗ₖ calLMatrixC p := by
    rw [hinv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hI, ← hdiag]
  have hY : ((R ⊗ₖ R) ⊗ₖ R) * ((IC ⊗ₖ Matrix.diagonal ψ) ⊗ₖ IC) * ((R ⊗ₖ R) ⊗ₖ R)⁻¹ =
      (IC ⊗ₖ calLMatrixC p) ⊗ₖ IC := by
    rw [hinv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hI, ← hdiag]
  have hZ : ((R ⊗ₖ R) ⊗ₖ R) * ((Matrix.diagonal ψ ⊗ₖ IC) ⊗ₖ IC) * ((R ⊗ₖ R) ⊗ₖ R)⁻¹ =
      (calLMatrixC p ⊗ₖ IC) ⊗ₖ IC := by
    rw [hinv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hI, ← hdiag]
  rw [hmap, hdiag_split, mul_sub, mul_sub, mul_sub, sub_mul, sub_mul, sub_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, h1, hX, hY, hZ]

/-- Every eigenvalue `psi3D ψ lamX lamY lamZ rml` is nonzero (having real part `≥ 1`) when
`∀ j, (ψ j).re < 0` and `0 ≤ λ_x, λ_y, λ_z`. -/
theorem psi3D_ne_zero {p : ℕ} {ψ : Fin (p + 1) → ℂ} (hψ : ∀ j, (ψ j).re < 0)
    {lamX lamY lamZ : ℝ} (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) :
    psi3D ψ lamX lamY lamZ rml ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [psi3D_apply, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re,
    zero_mul, sub_zero] at hre
  have h1 : lamX * (ψ rml.2).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hX (le_of_lt (hψ rml.2))
  have h2 : lamY * (ψ rml.1.2).re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hY (le_of_lt (hψ rml.1.2))
  have h3 : lamZ * (ψ rml.1.1).re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hZ (le_of_lt (hψ rml.1.1))
  linarith

/-- Unconditional invertibility of `L_{3d}` for `p ≥ 1` and `λ_x, λ_y, λ_z ≥ 0`. -/
theorem isUnit_blockL3D {p : ℕ} (hp : 1 ≤ p) {lamX lamY lamZ : ℝ}
    (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ) :
    IsUnit (blockL3D p lamX lamY lamZ) := by
  obtain ⟨ψ, R, hR, hre, _, _, hdiag⟩ := exists_calL_diagonalization hp
  apply isUnit_of_map_complex
  rw [blockL3D_diagonalization lamX lamY lamZ hR hdiag]
  have hRRR : IsUnit ((R ⊗ₖ R) ⊗ₖ R) := isUnit_kronecker (isUnit_kronecker hR hR) hR
  have hD : IsUnit (Matrix.diagonal (psi3D ψ lamX lamY lamZ)) :=
    isUnit_diagonal_of_ne_zero (psi3D_ne_zero hre hX hY hZ)
  have hinv : IsUnit (((R ⊗ₖ R) ⊗ₖ R)⁻¹) := isUnit_inv_of_isUnit hRRR
  exact (hRRR.mul hD).mul hinv

/-- Unconditional invertibility of the 3D high-order diagonal block `L_{3d} (M ⊗ M ⊗ M)`. -/
theorem isUnit_blockL3D_mul_mass {p : ℕ} (hp : 1 ≤ p) {lamX lamY lamZ : ℝ}
    (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ) :
    IsUnit (blockL3D p lamX lamY lamZ *
      ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)) := by
  have hM := isUnit_massMatrix1D hp
  exact (isUnit_blockL3D hp hX hY hZ).mul (isUnit_kronecker (isUnit_kronecker hM hM) hM)

/-- Explicit inverse formula for the 3D high-order diagonal block (Appendix C.3):
`(L_{3d} (M ⊗ M ⊗ M))⁻¹ = (M⁻¹ R ⊗ M⁻¹ R ⊗ M⁻¹ R) Ψ_{3d}⁻¹ (R⁻¹ ⊗ R⁻¹ ⊗ R⁻¹)`. -/
theorem blockL3D_mul_mass_inv_eq {p : ℕ} (hp : 1 ≤ p) {lamX lamY lamZ : ℝ}
    (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ)
    {ψ : Fin (p + 1) → ℂ} {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ}
    (hR : IsUnit R) (hψ : ∀ j, (ψ j).re < 0)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹) :
    let M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := massMatrix1D p
    let MinvC : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ := (M⁻¹).map (algebraMap ℝ ℂ)
    ((blockL3D p lamX lamY lamZ * ((M ⊗ₖ M) ⊗ₖ M))⁻¹).map (algebraMap ℝ ℂ) =
      (((MinvC * R) ⊗ₖ (MinvC * R)) ⊗ₖ (MinvC * R)) *
        Matrix.diagonal (fun rml ↦ (psi3D ψ lamX lamY lamZ rml)⁻¹) *
        ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) := by
  intro M MinvC
  have hM : IsUnit M := isUnit_massMatrix1D hp
  have hLM : IsUnit (blockL3D p lamX lamY lamZ * ((M ⊗ₖ M) ⊗ₖ M)) :=
    isUnit_blockL3D_mul_mass hp hX hY hZ
  have hR_det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRR : IsUnit (R ⊗ₖ R) := isUnit_kronecker hR hR
  have hRRR_inv : ((R ⊗ₖ R) ⊗ₖ R)⁻¹ = (R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹ := by
    rw [kronecker_inv hRR hR, kronecker_inv hR hR]
  have hMC_inv : MinvC * M.map (algebraMap ℝ ℂ) = 1 := by
    dsimp only [MinvC]
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [inv_map_complex_of_isUnit hLM]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.map_mul, blockL3D_diagonalization lamX lamY lamZ hR hdiag,
    map_kronecker, map_kronecker, hRRR_inv]
  have hRinvR : ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) * ((R ⊗ₖ R) ⊗ₖ R) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.nonsing_inv_mul R hR_det, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hDinvD : Matrix.diagonal (fun rml ↦ (psi3D ψ lamX lamY lamZ rml)⁻¹) *
      Matrix.diagonal (psi3D ψ lamX lamY lamZ) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext rml rml'
    by_cases h : rml = rml'
    · subst h
      rw [Matrix.diagonal_apply_eq, inv_mul_cancel₀ (psi3D_ne_zero hψ hX hY hZ rml),
        Matrix.one_apply_eq]
    · simp [h]
  calc
    ((((MinvC * R) ⊗ₖ (MinvC * R)) ⊗ₖ (MinvC * R)) *
        Matrix.diagonal (fun rml ↦ (psi3D ψ lamX lamY lamZ rml)⁻¹) *
        ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹)) *
        ((((R ⊗ₖ R) ⊗ₖ R) * Matrix.diagonal (psi3D ψ lamX lamY lamZ) *
          ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹)) *
          ((M.map (algebraMap ℝ ℂ) ⊗ₖ M.map (algebraMap ℝ ℂ)) ⊗ₖ M.map (algebraMap ℝ ℂ)))
      = (((MinvC * R) ⊗ₖ (MinvC * R)) ⊗ₖ (MinvC * R)) *
          (Matrix.diagonal (fun rml ↦ (psi3D ψ lamX lamY lamZ rml)⁻¹) *
            (((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) * ((R ⊗ₖ R) ⊗ₖ R)) *
            Matrix.diagonal (psi3D ψ lamX lamY lamZ)) *
          ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) *
          ((M.map (algebraMap ℝ ℂ) ⊗ₖ M.map (algebraMap ℝ ℂ)) ⊗ₖ M.map (algebraMap ℝ ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = (((MinvC * R) ⊗ₖ (MinvC * R)) ⊗ₖ (MinvC * R)) *
          ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) *
          ((M.map (algebraMap ℝ ℂ) ⊗ₖ M.map (algebraMap ℝ ℂ)) ⊗ₖ M.map (algebraMap ℝ ℂ)) := by
        rw [hRinvR, mul_one, hDinvD, mul_one]
    _ = ((MinvC ⊗ₖ MinvC) ⊗ₖ MinvC) *
          ((M.map (algebraMap ℝ ℂ) ⊗ₖ M.map (algebraMap ℝ ℂ)) ⊗ₖ M.map (algebraMap ℝ ℂ)) := by
        congr 1
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_det, mul_one]
    _ = 1 := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hMC_inv,
          Matrix.one_kronecker_one, Matrix.one_kronecker_one]

/-! ### 3D low-order diagonal block `L_{3d}^v = L_{3d}^0 - U_v V_vᵀ` and Woodbury inversion -/

/-- The 3D low-rank factor `U_v ∈ ℝ^{(p+1)^3 × 3(p+1)^2}` in Appendix C.3:
`U_v = 2 d (λ_x I ⊗ I ⊗ ω̄, λ_y I ⊗ ω̄ ⊗ I, λ_z ω̄ ⊗ I ⊗ I)`. -/
noncomputable def uvMat3D (p : ℕ) (d lamX lamY lamZ : ℝ) :
    Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
      (Fin 3 × (Fin (p + 1) × Fin (p + 1))) ℝ :=
  Matrix.of fun rml c ↦
    if c.1 = 0 then
      if rml.1 = c.2 then 2 * d * lamX * weightVec p rml.2 else 0
    else if c.1 = 1 then
      if rml.1.1 = c.2.1 ∧ rml.2 = c.2.2 then 2 * d * lamY * weightVec p rml.1.2 else 0
    else
      if rml.1.2 = c.2.1 ∧ rml.2 = c.2.2 then 2 * d * lamZ * weightVec p rml.1.1 else 0

theorem uvMat3D_def (p : ℕ) (d lamX lamY lamZ : ℝ) :
    uvMat3D p d lamX lamY lamZ = Matrix.of fun rml c ↦
      if c.1 = 0 then
        if rml.1 = c.2 then 2 * d * lamX * weightVec p rml.2 else 0
      else if c.1 = 1 then
        if rml.1.1 = c.2.1 ∧ rml.2 = c.2.2 then 2 * d * lamY * weightVec p rml.1.2 else 0
      else
        if rml.1.2 = c.2.1 ∧ rml.2 = c.2.2 then 2 * d * lamZ * weightVec p rml.1.1 else 0 := by
  rfl

@[simp]
theorem uvMat3D_apply (p : ℕ) (d lamX lamY lamZ : ℝ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
    (c : Fin 3 × (Fin (p + 1) × Fin (p + 1))) :
    uvMat3D p d lamX lamY lamZ rml c =
      if c.1 = 0 then
        if rml.1 = c.2 then 2 * d * lamX * weightVec p rml.2 else 0
      else if c.1 = 1 then
        if rml.1.1 = c.2.1 ∧ rml.2 = c.2.2 then 2 * d * lamY * weightVec p rml.1.2 else 0
      else
        if rml.1.2 = c.2.1 ∧ rml.2 = c.2.2 then 2 * d * lamZ * weightVec p rml.1.1 else 0 := by
  rfl

/-- The 3D low-rank factor `V_v ∈ ℝ^{(p+1)^3 × 3(p+1)^2}` in Appendix C.3:
`V_v = (I ⊗ I ⊗ 1, I ⊗ 1 ⊗ I, 1 ⊗ I ⊗ I)`. -/
def vvMat3D (p : ℕ) :
    Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
      (Fin 3 × (Fin (p + 1) × Fin (p + 1))) ℝ :=
  Matrix.of fun rml c ↦
    if c.1 = 0 then
      if rml.1 = c.2 then 1 else 0
    else if c.1 = 1 then
      if rml.1.1 = c.2.1 ∧ rml.2 = c.2.2 then 1 else 0
    else
      if rml.1.2 = c.2.1 ∧ rml.2 = c.2.2 then 1 else 0

theorem vvMat3D_def (p : ℕ) :
    vvMat3D p = Matrix.of fun rml c ↦
      if c.1 = 0 then
        if rml.1 = c.2 then 1 else 0
      else if c.1 = 1 then
        if rml.1.1 = c.2.1 ∧ rml.2 = c.2.2 then 1 else 0
      else
        if rml.1.2 = c.2.1 ∧ rml.2 = c.2.2 then 1 else 0 := by
  rfl

@[simp]
theorem vvMat3D_apply (p : ℕ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
    (c : Fin 3 × (Fin (p + 1) × Fin (p + 1))) :
    vvMat3D p rml c =
      if c.1 = 0 then
        if rml.1 = c.2 then 1 else 0
      else if c.1 = 1 then
        if rml.1.1 = c.2.1 ∧ rml.2 = c.2.2 then 1 else 0
      else
        if rml.1.2 = c.2.1 ∧ rml.2 = c.2.2 then 1 else 0 := by
  rfl

/-- Low-rank decomposition of the 3D low-order diagonal block:
`L_{3d}^v = L_{3d}^0 - U_v V_vᵀ` (Appendix C.3). -/
theorem blockL3Dv_eq_sub_uv_vv (p : ℕ) (d lamX lamY lamZ : ℝ) :
    blockL3Dv p d lamX lamY lamZ =
      blockL3D0 p d lamX lamY lamZ - uvMat3D p d lamX lamY lamZ * (vvMat3D p)ᵀ := by
  ext ⟨⟨r, m⟩, l⟩ ⟨⟨r', m'⟩, l'⟩
  rw [blockL3Dv_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    mul_one]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have h0 : ∑ ab : Fin (p + 1) × Fin (p + 1),
      uvMat3D p d lamX lamY lamZ ((r, m), l) (0, ab) * vvMat3D p ((r', m'), l') (0, ab) =
      (2 * d * lamX) * (((if r = r' then (1 : ℝ) else 0) * if m = m' then 1 else 0) *
        weightVec p l) := by
    rw [Finset.sum_eq_single (r, m)]
    · simp only [uvMat3D_apply, vvMat3D_apply, ↓reduceIte]
      by_cases hr : r = r' <;> by_cases hm : m = m' <;>
        simp [-weightVec_apply, hr, hm, eq_comm]
    · intro ab _ hab
      simp [uvMat3D_apply, Ne.symm hab]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h1 : ∑ ab : Fin (p + 1) × Fin (p + 1),
      uvMat3D p d lamX lamY lamZ ((r, m), l) (1, ab) * vvMat3D p ((r', m'), l') (1, ab) =
      (2 * d * lamY) * (((if r = r' then (1 : ℝ) else 0) * weightVec p m) *
        if l = l' then 1 else 0) := by
    rw [Finset.sum_eq_single (r, l)]
    · simp only [uvMat3D_apply, vvMat3D_apply, Fin.isValue, one_ne_zero, ↓reduceIte, and_self]
      by_cases hr : r = r' <;> by_cases hl : l = l' <;>
        simp [-weightVec_apply, hr, hl, eq_comm]
    · intro ab _ hab
      have hne : ¬ (r = ab.1 ∧ l = ab.2) := fun ⟨h1, h2⟩ ↦ hab (Prod.ext h1.symm h2.symm)
      simp [uvMat3D_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : ∑ ab : Fin (p + 1) × Fin (p + 1),
      uvMat3D p d lamX lamY lamZ ((r, m), l) (2, ab) * vvMat3D p ((r', m'), l') (2, ab) =
      (2 * d * lamZ) * ((weightVec p r * if m = m' then (1 : ℝ) else 0) *
        if l = l' then 1 else 0) := by
    rw [Finset.sum_eq_single (m, l)]
    · simp only [uvMat3D_apply, vvMat3D_apply, Fin.isValue, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, and_self]
      by_cases hm : m = m' <;> by_cases hl : l = l' <;>
        simp [-weightVec_apply, hm, hl, eq_comm]
    · intro ab _ hab
      have hne : ¬ (m = ab.1 ∧ l = ab.2) := fun ⟨h1, h2⟩ ↦ hab (Prod.ext h1.symm h2.symm)
      simp [uvMat3D_apply, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h0, h1, h2]; ring

/-- Shifted eigenvalues of `L_{3d}^0 = L_{3d} + 2 d (λ_x + λ_y + λ_z) I`:
`psi3D0 ψ d lamX lamY lamZ rml = psi3D ψ lamX lamY lamZ rml + 2 d (λ_x + λ_y + λ_z)`. -/
noncomputable def psi3D0 {p : ℕ} (ψ : Fin (p + 1) → ℂ) (d lamX lamY lamZ : ℝ) :
    (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℂ :=
  fun rml ↦ psi3D ψ lamX lamY lamZ rml + 2 * (d : ℂ) * ((lamX : ℂ) + (lamY : ℂ) + (lamZ : ℂ))

theorem psi3D0_def {p : ℕ} (ψ : Fin (p + 1) → ℂ) (d lamX lamY lamZ : ℝ) :
    psi3D0 ψ d lamX lamY lamZ = fun rml ↦
      psi3D ψ lamX lamY lamZ rml + 2 * (d : ℂ) * ((lamX : ℂ) + (lamY : ℂ) + (lamZ : ℂ)) := by
  rfl

@[simp]
theorem psi3D0_apply {p : ℕ} (ψ : Fin (p + 1) → ℂ) (d lamX lamY lamZ : ℝ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) :
    psi3D0 ψ d lamX lamY lamZ rml =
      psi3D ψ lamX lamY lamZ rml + 2 * (d : ℂ) * ((lamX : ℂ) + (lamY : ℂ) + (lamZ : ℂ)) := by
  rfl

/-- Complex diagonalization of `L_{3d}^0` via `R ⊗ R ⊗ R` (Appendix C.3). -/
theorem blockL3D0_diagonalization {p : ℕ} (d lamX lamY lamZ : ℝ) {ψ : Fin (p + 1) → ℂ}
    {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ} (hR : IsUnit R)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹) :
    (blockL3D0 p d lamX lamY lamZ).map (algebraMap ℝ ℂ) =
      ((R ⊗ₖ R) ⊗ₖ R) * Matrix.diagonal (psi3D0 ψ d lamX lamY lamZ) * ((R ⊗ₖ R) ⊗ₖ R)⁻¹ := by
  have hRRR : IsUnit ((R ⊗ₖ R) ⊗ₖ R) := isUnit_kronecker (isUnit_kronecker hR hR) hR
  have hRRR_det := (Matrix.isUnit_iff_isUnit_det ((R ⊗ₖ R) ⊗ₖ R)).mp hRRR
  have hmap : (blockL3D0 p d lamX lamY lamZ).map (algebraMap ℝ ℂ) =
      (blockL3D p lamX lamY lamZ).map (algebraMap ℝ ℂ) +
        (2 * (d : ℂ) * ((lamX : ℂ) + (lamY : ℂ) + (lamZ : ℂ))) • 1 := by
    ext rml rml'
    by_cases h : rml = rml' <;> simp [blockL3D0_def, h]
  have hdiag_add : Matrix.diagonal (psi3D0 ψ d lamX lamY lamZ) =
      Matrix.diagonal (psi3D ψ lamX lamY lamZ) +
        (2 * (d : ℂ) * ((lamX : ℂ) + (lamY : ℂ) + (lamZ : ℂ))) • 1 := by
    ext rml rml'
    by_cases h : rml = rml'
    · subst h; simp [psi3D0_apply]
    · simp [h]
  rw [hmap, hdiag_add, blockL3D_diagonalization lamX lamY lamZ hR hdiag,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    Matrix.mul_nonsing_inv _ hRRR_det]

/-- Every eigenvalue `psi3D0 ψ d lamX lamY lamZ rml` is nonzero (having real part `≥ 1`) when
`∀ j, (ψ j).re < 0`, `0 ≤ d`, and `0 ≤ λ_x, λ_y, λ_z`. -/
theorem psi3D0_ne_zero {p : ℕ} {ψ : Fin (p + 1) → ℂ} (hψ : ∀ j, (ψ j).re < 0)
    {d lamX lamY lamZ : ℝ} (hd : 0 ≤ d) (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) :
    psi3D0 ψ d lamX lamY lamZ rml ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [psi3D0_apply, psi3D_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, zero_mul, mul_zero, sub_zero,
    add_zero] at hre
  have h1 : lamX * (ψ rml.2).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hX (le_of_lt (hψ rml.2))
  have h2 : lamY * (ψ rml.1.2).re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hY (le_of_lt (hψ rml.1.2))
  have h3 : lamZ * (ψ rml.1.1).re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hZ (le_of_lt (hψ rml.1.1))
  have h4 : 0 ≤ 2 * d * (lamX + lamY + lamZ) := by positivity
  linarith

/-- Unconditional invertibility of `L_{3d}^0` for `p ≥ 1`, `d ≥ 0`, and `λ_x, λ_y, λ_z ≥ 0`. -/
theorem isUnit_blockL3D0 {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hd : 0 ≤ d) (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ) :
    IsUnit (blockL3D0 p d lamX lamY lamZ) := by
  obtain ⟨ψ, R, hR, hre, _, _, hdiag⟩ := exists_calL_diagonalization hp
  apply isUnit_of_map_complex
  rw [blockL3D0_diagonalization d lamX lamY lamZ hR hdiag]
  have hRRR : IsUnit ((R ⊗ₖ R) ⊗ₖ R) := isUnit_kronecker (isUnit_kronecker hR hR) hR
  have hD : IsUnit (Matrix.diagonal (psi3D0 ψ d lamX lamY lamZ)) :=
    isUnit_diagonal_of_ne_zero (psi3D0_ne_zero hre hd hX hY hZ)
  have hinv : IsUnit (((R ⊗ₖ R) ⊗ₖ R)⁻¹) := isUnit_inv_of_isUnit hRRR
  exact (hRRR.mul hD).mul hinv

/-- Unconditional invertibility of `L_{3d}^v (M ⊗ M ⊗ M)` for `p ≥ 1`, `d ≥ 0`, and
`λ_x, λ_y, λ_z ≥ 0`, proved via 3D discrete energy positivity. -/
theorem isUnit_blockL3Dv_mul_mass {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hd : 0 ≤ d) (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ) :
    IsUnit (blockL3Dv p d lamX lamY lamZ *
      ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)) := by
  set M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := massMatrix1D p
  set M3 : Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
      ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) ℝ := (M ⊗ₖ M) ⊗ₖ M
  set P : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.vecMulVec (weightVec p) (fun _ ↦ 1)
  have hsplit : blockL3Dv p d lamX lamY lamZ * M3 =
      M3 +
        (2 * lamX) • ((M ⊗ₖ M) ⊗ₖ ((-calLMatrix p) * M)) +
        (2 * lamY) • ((M ⊗ₖ ((-calLMatrix p) * M)) ⊗ₖ M) +
        (2 * lamZ) • ((((-calLMatrix p) * M) ⊗ₖ M) ⊗ₖ M) +
        (2 * d * lamX) • ((M ⊗ₖ M) ⊗ₖ ((1 - P) * M)) +
        (2 * d * lamY) • ((M ⊗ₖ ((1 - P) * M)) ⊗ₖ M) +
        (2 * d * lamZ) • ((((1 - P) * M) ⊗ₖ M) ⊗ₖ M) := by
    have hL : blockL3Dv p d lamX lamY lamZ =
        1 +
          (2 * lamX) • (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ 1) ⊗ₖ (-calLMatrix p)) +
          (2 * lamY) • (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ (-calLMatrix p)) ⊗ₖ 1) +
          (2 * lamZ) • (((-calLMatrix p) ⊗ₖ (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)) ⊗ₖ 1) +
          (2 * d * lamX) • (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ 1) ⊗ₖ (1 - P)) +
          (2 * d * lamY) • (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ (1 - P)) ⊗ₖ 1) +
          (2 * d * lamZ) • (((1 - P) ⊗ₖ (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)) ⊗ₖ 1) := by
      rw [blockL3Dv_def, blockL3D0_def, blockL3D_def]
      ext ⟨⟨r, m⟩, l⟩ ⟨⟨r', m'⟩, l'⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hr : r = r' <;> by_cases hm : m = m' <;> by_cases hl : l = l' <;>
        simp [-calLMatrix_apply, -weightVec_apply, hr, hm, hl] <;> ring
    rw [hL]
    simp only [add_mul, one_mul, Matrix.smul_mul, M3, ← Matrix.mul_kronecker_mul, one_mul]
  have hB1 : ∀ f : Fin (p + 1) → ℝ, 0 ≤ f ⬝ᵥ (((-calLMatrix p) * M) *ᵥ f) := fun f ↦ by
    rw [neg_calLMatrix_mul_mass_quadForm hp f]; positivity
  have hB2 : ∀ f : Fin (p + 1) → ℝ, 0 ≤ f ⬝ᵥ (((1 - P) * M) *ᵥ f) := fun f ↦ by
    rw [one_sub_rankOne_mul_mass_quadForm hp f]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_)
    have hwk : 0 < weightVec p k := weightVec_pos hp k
    have hwl : 0 < weightVec p l := weightVec_pos hp l
    positivity
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨U, hU, hAU⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdot0 : U ⬝ᵥ ((blockL3Dv p d lamX lamY lamZ * M3) *ᵥ U) = 0 := by
    rw [hAU, dotProduct_zero]
  have hpos : 0 < U ⬝ᵥ (M3 *ᵥ U) := quadForm_mass3D_pos hp hU
  have h1 : 0 ≤ (2 * lamX) * (U ⬝ᵥ (((M ⊗ₖ M) ⊗ₖ ((-calLMatrix p) * M)) *ᵥ U)) :=
    mul_nonneg (by positivity) (quadForm_kronecker_right_nonneg hp hB1 U)
  have h2 : 0 ≤ (2 * lamY) * (U ⬝ᵥ (((M ⊗ₖ ((-calLMatrix p) * M)) ⊗ₖ M) *ᵥ U)) :=
    mul_nonneg (by positivity) (quadForm_kronecker_mid_nonneg hp hB1 U)
  have h3 : 0 ≤ (2 * lamZ) * (U ⬝ᵥ (((((-calLMatrix p) * M) ⊗ₖ M) ⊗ₖ M) *ᵥ U)) :=
    mul_nonneg (by positivity) (quadForm_kronecker_left_nonneg hp hB1 U)
  have h4 : 0 ≤ (2 * d * lamX) * (U ⬝ᵥ (((M ⊗ₖ M) ⊗ₖ ((1 - P) * M)) *ᵥ U)) :=
    mul_nonneg (by positivity) (quadForm_kronecker_right_nonneg hp hB2 U)
  have h5 : 0 ≤ (2 * d * lamY) * (U ⬝ᵥ (((M ⊗ₖ ((1 - P) * M)) ⊗ₖ M) *ᵥ U)) :=
    mul_nonneg (by positivity) (quadForm_kronecker_mid_nonneg hp hB2 U)
  have h6 : 0 ≤ (2 * d * lamZ) * (U ⬝ᵥ (((((1 - P) * M) ⊗ₖ M) ⊗ₖ M) *ᵥ U)) :=
    mul_nonneg (by positivity) (quadForm_kronecker_left_nonneg hp hB2 U)
  rw [hsplit] at hdot0
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hdot0
  linarith

/-- Unconditional invertibility of `L_{3d}^v` for `p ≥ 1`, `d ≥ 0`, and `λ_x, λ_y, λ_z ≥ 0`. -/
theorem isUnit_blockL3Dv {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hd : 0 ≤ d) (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ) :
    IsUnit (blockL3Dv p d lamX lamY lamZ) := by
  have hM := isUnit_massMatrix1D hp
  have hM3 : IsUnit ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) :=
    isUnit_kronecker (isUnit_kronecker hM hM) hM
  have hLM := isUnit_blockL3Dv_mul_mass hp hd hX hY hZ
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hLM
  rw [Matrix.isUnit_iff_isUnit_det] at hM3 ⊢
  exact isUnit_of_mul_isUnit_left hLM

/-- Unconditional invertibility of the 3D Woodbury capacitance matrix
`I_{3(p+1)^2} - V_vᵀ (L_{3d}^0)⁻¹ U_v` (Step 3 of Algorithm 3). -/
theorem isUnit_capacitance3D {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hd : 0 ≤ d) (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ) :
    IsUnit ((1 : Matrix (Fin 3 × (Fin (p + 1) × Fin (p + 1)))
        (Fin 3 × (Fin (p + 1) × Fin (p + 1))) ℝ) -
      (vvMat3D p)ᵀ * (blockL3D0 p d lamX lamY lamZ)⁻¹ * uvMat3D p d lamX lamY lamZ) := by
  have hL0 := isUnit_blockL3D0 hp hd hX hY hZ
  have hLv := isUnit_blockL3Dv hp hd hX hY hZ
  rw [blockL3Dv_eq_sub_uv_vv, sub_eq_add_neg, ← Matrix.neg_mul] at hLv
  have hC := (Matrix.isUnit_add_mul_iff (-uvMat3D p d lamX lamY lamZ) (vvMat3D p)ᵀ hL0).mp hLv
  simpa only [Matrix.mul_neg, ← sub_eq_add_neg] using hC

/-- Woodbury inversion identity for the 3D low-order diagonal block `L_{3d}^v` (Appendix C.3):
`(L_{3d}^v)⁻¹ = (L_{3d}^0)⁻¹ + (L_{3d}^0)⁻¹ U_v (I - V_vᵀ (L_{3d}^0)⁻¹ U_v)⁻¹ V_vᵀ (L_{3d}^0)⁻¹`.
-/
theorem blockL3Dv_inv_woodbury {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hd : 0 ≤ d) (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ) :
    let L0 := blockL3D0 p d lamX lamY lamZ
    let U := uvMat3D p d lamX lamY lamZ
    let V := vvMat3D p
    (blockL3Dv p d lamX lamY lamZ)⁻¹ =
      L0⁻¹ + L0⁻¹ * U *
        ((1 : Matrix (Fin 3 × (Fin (p + 1) × Fin (p + 1)))
          (Fin 3 × (Fin (p + 1) × Fin (p + 1))) ℝ) - Vᵀ * L0⁻¹ * U)⁻¹ * Vᵀ * L0⁻¹ := by
  intro L0 U V
  have hL0 : IsUnit L0 := isUnit_blockL3D0 hp hd hX hY hZ
  have hLv : IsUnit (L0 + (-U) * Vᵀ) := by
    have h := isUnit_blockL3Dv hp hd hX hY hZ
    simpa only [blockL3Dv_eq_sub_uv_vv, sub_eq_add_neg, Matrix.neg_mul] using h
  have hW := Matrix.woodbury_inv_add_mul_of_isUnit hL0 hLv
  rw [show blockL3Dv p d lamX lamY lamZ = L0 + (-U) * Vᵀ by
    rw [blockL3Dv_eq_sub_uv_vv, sub_eq_add_neg, Matrix.neg_mul], hW]
  simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]

/-! ### Algorithm 3 (`algo:invert_L3d^v`) exactness and Steps 1–2 Kronecker formulas -/

/-- Transformed low-rank matrix `((R⁻¹ ⊗ R⁻¹) ⊗ R⁻¹) U_v` appearing in Step 2 of Algorithm 3
(`algo:invert_L3d^v`):
`2 d (λ_x R⁻¹ ⊗ R⁻¹ ⊗ (R⁻¹ ω̄), λ_y R⁻¹ ⊗ (R⁻¹ ω̄) ⊗ R⁻¹, λ_z (R⁻¹ ω̄) ⊗ R⁻¹ ⊗ R⁻¹)`. -/
noncomputable def uvRInv3D (p : ℕ) (d lamX lamY lamZ : ℝ)
    (R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) :
    Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
      (Fin 3 × (Fin (p + 1) × Fin (p + 1))) ℂ :=
  let rw : Fin (p + 1) → ℂ := R⁻¹ *ᵥ (fun k ↦ (weightVec p k : ℂ))
  Matrix.of fun rml c ↦
    if c.1 = 0 then
      (2 * (d : ℂ) * (lamX : ℂ)) * (R⁻¹ rml.1.1 c.2.1 * R⁻¹ rml.1.2 c.2.2 * rw rml.2)
    else if c.1 = 1 then
      (2 * (d : ℂ) * (lamY : ℂ)) * (R⁻¹ rml.1.1 c.2.1 * rw rml.1.2 * R⁻¹ rml.2 c.2.2)
    else
      (2 * (d : ℂ) * (lamZ : ℂ)) * (rw rml.1.1 * R⁻¹ rml.1.2 c.2.1 * R⁻¹ rml.2 c.2.2)

theorem uvRInv3D_def (p : ℕ) (d lamX lamY lamZ : ℝ)
    (R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) :
    uvRInv3D p d lamX lamY lamZ R =
      let rw : Fin (p + 1) → ℂ := R⁻¹ *ᵥ (fun k ↦ (weightVec p k : ℂ))
      Matrix.of fun rml c ↦
        if c.1 = 0 then
          (2 * (d : ℂ) * (lamX : ℂ)) * (R⁻¹ rml.1.1 c.2.1 * R⁻¹ rml.1.2 c.2.2 * rw rml.2)
        else if c.1 = 1 then
          (2 * (d : ℂ) * (lamY : ℂ)) * (R⁻¹ rml.1.1 c.2.1 * rw rml.1.2 * R⁻¹ rml.2 c.2.2)
        else
          (2 * (d : ℂ) * (lamZ : ℂ)) * (rw rml.1.1 * R⁻¹ rml.1.2 c.2.1 * R⁻¹ rml.2 c.2.2) := by
  rfl

@[simp]
theorem uvRInv3D_apply (p : ℕ) (d lamX lamY lamZ : ℝ)
    (R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
    (c : Fin 3 × (Fin (p + 1) × Fin (p + 1))) :
    uvRInv3D p d lamX lamY lamZ R rml c =
      let rw : Fin (p + 1) → ℂ := R⁻¹ *ᵥ (fun k ↦ (weightVec p k : ℂ))
      if c.1 = 0 then
        (2 * (d : ℂ) * (lamX : ℂ)) * (R⁻¹ rml.1.1 c.2.1 * R⁻¹ rml.1.2 c.2.2 * rw rml.2)
      else if c.1 = 1 then
        (2 * (d : ℂ) * (lamY : ℂ)) * (R⁻¹ rml.1.1 c.2.1 * rw rml.1.2 * R⁻¹ rml.2 c.2.2)
      else
        (2 * (d : ℂ) * (lamZ : ℂ)) * (rw rml.1.1 * R⁻¹ rml.1.2 c.2.1 * R⁻¹ rml.2 c.2.2) := by
  rfl

private theorem blockL3D0_inv_map_eq {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hd : 0 ≤ d) (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ)
    {ψ : Fin (p + 1) → ℂ} {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ}
    (hR : IsUnit R) (hψ : ∀ j, (ψ j).re < 0)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹) :
    ((blockL3D0 p d lamX lamY lamZ)⁻¹).map (algebraMap ℝ ℂ) =
      ((R ⊗ₖ R) ⊗ₖ R) *
        Matrix.diagonal (fun rml ↦ (psi3D0 ψ d lamX lamY lamZ rml)⁻¹) *
        ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) := by
  have hL0 := isUnit_blockL3D0 hp hd hX hY hZ
  have hR_det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRR : IsUnit (R ⊗ₖ R) := isUnit_kronecker hR hR
  have hRRR_inv : ((R ⊗ₖ R) ⊗ₖ R)⁻¹ = (R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹ := by
    rw [kronecker_inv hRR hR, kronecker_inv hR hR]
  rw [inv_map_complex_of_isUnit hL0]
  refine Matrix.inv_eq_right_inv ?_
  rw [blockL3D0_diagonalization d lamX lamY lamZ hR hdiag, hRRR_inv]
  have hRinvR : ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) * ((R ⊗ₖ R) ⊗ₖ R) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.nonsing_inv_mul R hR_det, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hRRinv : ((R ⊗ₖ R) ⊗ₖ R) * ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_nonsing_inv R hR_det, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hDDinv : Matrix.diagonal (psi3D0 ψ d lamX lamY lamZ) *
      Matrix.diagonal (fun rml ↦ (psi3D0 ψ d lamX lamY lamZ rml)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext rml rml'
    by_cases h : rml = rml'
    · subst h
      rw [Matrix.diagonal_apply_eq, mul_inv_cancel₀ (psi3D0_ne_zero hψ hd hX hY hZ rml),
        Matrix.one_apply_eq]
    · simp [h]
  calc
    (((R ⊗ₖ R) ⊗ₖ R) * Matrix.diagonal (psi3D0 ψ d lamX lamY lamZ) * ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹)) *
        (((R ⊗ₖ R) ⊗ₖ R) * Matrix.diagonal (fun rml ↦ (psi3D0 ψ d lamX lamY lamZ rml)⁻¹) *
          ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹))
      = ((R ⊗ₖ R) ⊗ₖ R) *
          (Matrix.diagonal (psi3D0 ψ d lamX lamY lamZ) *
            (((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) * ((R ⊗ₖ R) ⊗ₖ R)) *
            Matrix.diagonal (fun rml ↦ (psi3D0 ψ d lamX lamY lamZ rml)⁻¹)) *
          ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = ((R ⊗ₖ R) ⊗ₖ R) * ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) := by
        rw [hRinvR, mul_one, hDDinv, mul_one]
    _ = 1 := hRRinv

/-- Step 1 of Algorithm 3 (`algo:invert_L3d^v`): exact complex Kronecker formula for
`y = (L_{3d}^0)⁻¹ b`. -/
theorem algo_invert_L3d_v_step1_eq {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hd : 0 ≤ d) (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ)
    {ψ : Fin (p + 1) → ℂ} {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ}
    (hR : IsUnit R) (hψ : ∀ j, (ψ j).re < 0)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹)
    (b : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    (fun rml ↦ (((blockL3D0 p d lamX lamY lamZ)⁻¹ *ᵥ b) rml : ℂ)) =
      (((R ⊗ₖ R) ⊗ₖ R) *
        Matrix.diagonal (fun rml ↦ (psi3D0 ψ d lamX lamY lamZ rml)⁻¹) *
        ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹)) *ᵥ (fun rml ↦ (b rml : ℂ)) := by
  rw [← blockL3D0_inv_map_eq hp hd hX hY hZ hR hψ hdiag]
  ext rml
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- Step 2 of Algorithm 3 (`algo:invert_L3d^v`): exact complex Kronecker formula for
`Z = (L_{3d}^0)⁻¹ U_v`. -/
theorem algo_invert_L3d_v_step2_eq {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hd : 0 ≤ d) (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ)
    {ψ : Fin (p + 1) → ℂ} {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ}
    (hR : IsUnit R) (hψ : ∀ j, (ψ j).re < 0)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹) :
    ((blockL3D0 p d lamX lamY lamZ)⁻¹ * uvMat3D p d lamX lamY lamZ).map (algebraMap ℝ ℂ) =
      ((R ⊗ₖ R) ⊗ₖ R) *
        Matrix.diagonal (fun rml ↦ (psi3D0 ψ d lamX lamY lamZ rml)⁻¹) *
        uvRInv3D p d lamX lamY lamZ R := by
  rw [Matrix.map_mul, blockL3D0_inv_map_eq hp hd hX hY hZ hR hψ hdiag, Matrix.mul_assoc]
  congr 1
  ext ⟨⟨r, m⟩, l⟩ ⟨idx, ⟨a, b⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, uvRInv3D_apply]
  fin_cases idx
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, uvMat3D_apply, ↓reduceIte,
          Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_ofNat, Matrix.mulVec,
          dotProduct]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l' _ ↦ by ring
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun l' _ ↦ ?_
        have hne : (a, m') ≠ (a, b) := fun h ↦ hm' (congrArg Prod.snd h)
        simp [uvMat3D_apply, hne]
      · intro h; exact (h (Finset.mem_univ b)).elim
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
      have hne : (r', m') ≠ (a, b) := fun h ↦ hr' (congrArg Prod.fst h)
      simp [uvMat3D_apply, hne]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, uvMat3D_apply, Fin.isValue,
        one_ne_zero, ↓reduceIte, true_and, Matrix.mulVec, dotProduct]
      have hinner : ∀ m' : Fin (p + 1),
          ∑ l' : Fin (p + 1), R⁻¹ r a * R⁻¹ m m' * R⁻¹ l l' *
            algebraMap ℝ ℂ (if l' = b then 2 * d * lamY * weightVec p m' else 0) =
            (2 * (d : ℂ) * (lamY : ℂ)) *
              (R⁻¹ r a * (R⁻¹ m m' * (weightVec p m' : ℂ)) * R⁻¹ l b) := by
        intro m'
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_ofNat]
          ring
        · intro l' _ hl'; simp [hl']
        · intro h; exact (h (Finset.mem_univ b)).elim
      simp_rw [hinner]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun l' _ ↦ ?_
      simp [uvMat3D_apply, hr']
    · intro h; exact (h (Finset.mem_univ a)).elim
  · simp only [Fin.reduceFinMk, Fin.isValue, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    have hinner : ∀ r' : Fin (p + 1),
        ∑ m' : Fin (p + 1), ∑ l' : Fin (p + 1),
          ((R⁻¹ ⊗ₖ R⁻¹) ⊗ₖ R⁻¹) ((r, m), l) ((r', m'), l') *
            (uvMat3D p d lamX lamY lamZ).map (algebraMap ℝ ℂ) ((r', m'), l') (2, (a, b)) =
          (2 * (d : ℂ) * (lamZ : ℂ)) *
            ((R⁻¹ r r' * (weightVec p r' : ℂ)) * R⁻¹ m a * R⁻¹ l b) := by
      intro r'
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, uvMat3D_apply, Fin.isValue,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, and_self, ↓reduceIte,
            Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_ofNat]
          ring
        · intro l' _ hl'
          simp [uvMat3D_apply, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, hl']
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun l' _ ↦ ?_
        simp [uvMat3D_apply, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, hm']
      · intro h; exact (h (Finset.mem_univ a)).elim
    simp_rw [hinner]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]

/-- Exactness of Algorithm 3 (`algo:invert_L3d^v`, Appendix C.3): Steps 1–4 produce the unique
solution `x` to `L_{3d}^v (M ⊗ M ⊗ M) x = b`. -/
theorem algo_invert_L3d_v_correct {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hd : 0 ≤ d) (hX : 0 ≤ lamX) (hY : 0 ≤ lamY) (hZ : 0 ≤ lamZ)
    (b : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    let M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := massMatrix1D p
    let L0 := blockL3D0 p d lamX lamY lamZ
    let U := uvMat3D p d lamX lamY lamZ
    let V := vvMat3D p
    let y := L0⁻¹ *ᵥ b
    let Z := L0⁻¹ * U
    let z := ((1 : Matrix (Fin 3 × (Fin (p + 1) × Fin (p + 1)))
        (Fin 3 × (Fin (p + 1) × Fin (p + 1))) ℝ) - Vᵀ * Z)⁻¹ *ᵥ (Vᵀ *ᵥ y)
    let x := ((M⁻¹ ⊗ₖ M⁻¹) ⊗ₖ M⁻¹) *ᵥ (y + Z *ᵥ z)
    (blockL3Dv p d lamX lamY lamZ * ((M ⊗ₖ M) ⊗ₖ M)) *ᵥ x = b ∧
      ∀ x', (blockL3Dv p d lamX lamY lamZ * ((M ⊗ₖ M) ⊗ₖ M)) *ᵥ x' = b → x' = x := by
  intro M L0 U V y Z z x
  have hM : IsUnit M := isUnit_massMatrix1D hp
  have hM_det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hLv : IsUnit (blockL3Dv p d lamX lamY lamZ) := isUnit_blockL3Dv hp hd hX hY hZ
  have hLM : IsUnit (blockL3Dv p d lamX lamY lamZ * ((M ⊗ₖ M) ⊗ₖ M)) :=
    isUnit_blockL3Dv_mul_mass hp hd hX hY hZ
  have hyZ : y + Z *ᵥ z = (blockL3Dv p d lamX lamY lamZ)⁻¹ *ᵥ b := by
    rw [blockL3Dv_inv_woodbury hp hd hX hY hZ]
    dsimp only [y, Z, z, L0, U, V]
    simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsol : (blockL3Dv p d lamX lamY lamZ * ((M ⊗ₖ M) ⊗ₖ M)) *ᵥ x = b := by
    dsimp only [x]
    rw [hyZ, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hMM : ((M ⊗ₖ M) ⊗ₖ M) * ((M⁻¹ ⊗ₖ M⁻¹) ⊗ₖ M⁻¹) = 1 := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_nonsing_inv M hM_det, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    rw [hMM, mul_one, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hLv), Matrix.one_mulVec]
  refine ⟨hsol, fun x' hx' ↦ ?_⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hLM
  have h1 := congrArg
    ((blockL3Dv p d lamX lamY lamZ * ((M ⊗ₖ M) ⊗ₖ M))⁻¹ *ᵥ ·) (hx'.trans hsol.symm)
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] using h1

end

end Papers.arxiv_2310_19521
