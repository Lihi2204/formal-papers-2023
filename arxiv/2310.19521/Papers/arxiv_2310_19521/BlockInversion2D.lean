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
public import Papers.arxiv_2310_19521.TwoDimGraphViscosity

/-!
# Fast Inversion of 2D High-Order and Low-Order DGSEM Diagonal Blocks

This module formalizes Sections 4.4.2–4.4.3, Algorithm 2 (`algo:invert_L2d^v`), and Appendix B of
`arXiv:2310.19521`: complex Kronecker diagonalization and explicit inversion of the 2D high-order
diagonal block `L_{2d} (M ⊗ M)` (`eq:L2d_mat_def`, `eq:inverse_L2d`, `eq:app_2D_inv`), the
low-rank decomposition `L_{2d}^v = L_{2d}^0 - U_v V_vᵀ` (`eq:2D_diag_block_with_graph_visc`,
`eq:matL2d0_U_V`), unconditional invertibility of `L_{2d}^v` and its Woodbury capacitance matrix
for all `d ≥ 0` and `λ_x, λ_y ≥ 0`, the Woodbury inverse formula, and exactness of Algorithm 2
(`algo:invert_L2d^v`, `eq:app_2D_inv_v`). All results are proved under standard Lean axioms.

## Main declarations
- `psi2D`, `blockL2D_eq_weighted_blockL1D`, `blockL2D_diagonalization`, `psi2D_ne_zero`,
  `isUnit_blockL2D`, `isUnit_blockL2D_mul_mass`, `blockL2D_mul_mass_inv_eq`
- `uvMat2D`, `vvMat2D`, `blockL2Dv_eq_sub_uv_vv`, `psi2D0`, `blockL2D0_diagonalization`,
  `psi2D0_ne_zero`, `isUnit_blockL2D0`, `isUnit_blockL2Dv`, `isUnit_capacitance2D`,
  `blockL2Dv_inv_woodbury`
- `kronecker_inv_mul_uvMat2D`, `algo_invert_L2d_v_step1_eq`, `algo_invert_L2d_v_step2_eq`,
  `algo_invert_L2d_v_correct`

## Source correspondence
- Section 4.4.2: `eq:L2d_mat_def`, `eq:inverse_L2d`
- Section 4.4.3: `eq:2D_diag_block_with_graph_visc`, `eq:matL2d0_U_V`, Algorithm 2
  (`algo:invert_L2d^v`)
- Appendix B: `eq:app_2D`, `eq:app_L2d_mat_def`, `eq:app_2D_inv`, `eq:app_2D_v`, `eq:app_2D_inv_v`
  in `arXiv:2310.19521`.
-/

namespace Papers.arxiv_2310_19521

open scoped Matrix Kronecker
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

public section

/-! ### Private matrix, Kronecker, and SBP energy helpers -/

private theorem isUnit_of_mulVec_eq_zero_imp {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n K} (h : ∀ v : n → K, A *ᵥ v = 0 → v = 0) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (h v hAv)

private theorem isUnit_of_map_complex {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : IsUnit (A.map (algebraMap ℝ ℂ))) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h ⊢
  intro h0
  have hdet : (A.map (algebraMap ℝ ℂ)).det = (algebraMap ℝ ℂ) A.det :=
    (RingHom.map_det (algebraMap ℝ ℂ) A).symm
  rw [hdet, h0, map_zero] at h
  exact h rfl

private theorem map_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) :
    (A⁻¹).map (algebraMap ℝ ℂ) = (A.map (algebraMap ℝ ℂ))⁻¹ := by
  symm
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]

private theorem isUnit_kronecker {n m K : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] [CommRing K] {A : Matrix n n K} {B : Matrix m m K}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (A ⊗ₖ B) := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet := (Matrix.isUnit_iff_isUnit_det B).mp hB
  refine ⟨⟨A ⊗ₖ B, A⁻¹ ⊗ₖ B⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv A hAdet,
      Matrix.mul_nonsing_inv B hBdet, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul A hAdet,
      Matrix.nonsing_inv_mul B hBdet, Matrix.one_kronecker_one]

private theorem kronecker_inv_local {n m K : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] [CommRing K] {A : Matrix n n K} {B : Matrix m m K}
    (hA : IsUnit A) (hB : IsUnit B) : (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet := (Matrix.isUnit_iff_isUnit_det B).mp hB
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv A hAdet,
    Matrix.mul_nonsing_inv B hBdet, Matrix.one_kronecker_one]

private theorem isUnit_diagonal_of_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {d : n → K} (hd : ∀ i, d i ≠ 0) : IsUnit (Matrix.diagonal d) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

private theorem isUnit_massMatrix1D_local {p : ℕ} (hp : 1 ≤ p) : IsUnit (massMatrix1D p) := by
  rw [massMatrix1D_def]
  exact isUnit_diagonal_of_ne_zero fun k ↦ by
    rw [weightVec_apply]
    exact div_ne_zero (gllRefWeights_pos hp k).ne' two_ne_zero

private theorem map_mulVec_complex {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : n → ℝ) :
    (fun i ↦ ((A *ᵥ b) i : ℂ)) = A.map (algebraMap ℝ ℂ) *ᵥ (fun j ↦ (b j : ℂ)) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private theorem gll_sbp_quad {p : ℕ} (hp : 1 ≤ p) (f : Fin (p + 1) → ℝ) :
    ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
      gllRefWeights p m * gllDiffMatrix p m k * (f k * f m) =
      ((f (Fin.last p)) ^ 2 - (f 0) ^ 2) / 2 := by
  have hswap : ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
      gllRefWeights p k * gllDiffMatrix p k m * (f k * f m) =
      ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
        gllRefWeights p m * gllDiffMatrix p m k * (f k * f m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have h2 : 2 * ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
      gllRefWeights p m * gllDiffMatrix p m k * (f k * f m) =
      ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
        (gllRefWeights p k * gllDiffMatrix p k m +
          gllRefWeights p m * gllDiffMatrix p m k) * (f k * f m) := by
    simp_rw [add_mul, Finset.sum_add_distrib, hswap]
    ring
  have hsbp : ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
      (gllRefWeights p k * gllDiffMatrix p k m +
        gllRefWeights p m * gllDiffMatrix p m k) * (f k * f m) =
      (f (Fin.last p)) ^ 2 - (f 0) ^ 2 := by
    simp_rw [gll_sbp_entry hp, sub_mul, Finset.sum_sub_distrib]
    have hhi : ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
        (if k = Fin.last p ∧ m = Fin.last p then (1 : ℝ) else 0) * (f k * f m) =
        (f (Fin.last p)) ^ 2 := by
      simp [ite_and, ite_mul, Finset.sum_ite_eq', sq]
    have hlo : ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
        (if k = 0 ∧ m = 0 then (1 : ℝ) else 0) * (f k * f m) = (f 0) ^ 2 := by
      simp [ite_and, ite_mul, Finset.sum_ite_eq', sq]
    rw [hhi, hlo]
  linarith

private theorem calLMatrix_mul_mass_dotProduct {p : ℕ} (hp : 1 ≤ p) (f : Fin (p + 1) → ℝ) :
    f ⬝ᵥ ((calLMatrix p * massMatrix1D p) *ᵥ f) = -((f (Fin.last p)) ^ 2 + (f 0) ^ 2) / 4 := by
  have hwp : gllRefWeights p (Fin.last p) ≠ 0 := (gllRefWeights_pos hp (Fin.last p)).ne'
  have hentry : ∀ k m : Fin (p + 1),
      (calLMatrix p * massMatrix1D p) k m =
        (gllRefWeights p m / 2) * gllDiffMatrix p m k -
          if k = Fin.last p ∧ m = Fin.last p then 1 / 2 else 0 := by
    intro k m
    simp only [Matrix.mul_apply, calLMatrix_apply, massMatrix1D_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_mul]
    by_cases hkm : k = Fin.last p ∧ m = Fin.last p
    · rcases hkm with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hinv : (gllRefWeights p (Fin.last p))⁻¹ * (gllRefWeights p (Fin.last p) / 2) =
          1 / 2 := by field_simp [hwp]
      rw [hinv]; ring
    · simp only [hkm, ↓reduceIte, zero_mul]; ring
  rw [dotProduct]
  have hterm : ∀ k : Fin (p + 1),
      f k * ((calLMatrix p * massMatrix1D p) *ᵥ f) k =
        (1 / 2 : ℝ) * (∑ m, gllRefWeights p m * gllDiffMatrix p m k * (f k * f m)) -
          if k = Fin.last p then (1 / 2 : ℝ) * (f (Fin.last p)) ^ 2 else 0 := by
    intro k
    change f k * ∑ m, (calLMatrix p * massMatrix1D p) k m * f m = _
    simp_rw [hentry, sub_mul, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    · by_cases hk : k = Fin.last p
      · subst hk; simp [ite_mul, Finset.sum_ite_eq', sq]; ring
      · simp [hk]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, gll_sbp_quad hp]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem blockL2Dv_decomp_local (p : ℕ) (d lamX lamY : ℝ) :
    blockL2Dv p d lamX lamY =
      blockL2D p lamX lamY +
        (2 * d) • (lamX • ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ
            ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
              Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1))) +
          lamY • (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
              Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) ⊗ₖ
            (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ))) := by
  rw [blockL2Dv_def, blockL2D0_def]
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h1 : r1 = c1 <;> by_cases h2 : r2 = c2 <;> simp [h1, h2] <;> ring

/-! ### Section 4.4.2 & Appendix B: 2D High-Order Diagonal Block Diagonalization and Inverse -/

/-- Eigenvalues of the 2D high-order diagonal block `L_{2d}` (`eq:L2d_mat_def`, `eq:inverse_L2d`):
`Ψ_{2d}(l, k) = 1 - 2 (λ_x ψ_k + λ_y ψ_l)`. -/
noncomputable def psi2D {p : ℕ} (ψ : Fin (p + 1) → ℂ) (lamX lamY : ℝ) :
    Fin (p + 1) × Fin (p + 1) → ℂ :=
  fun lk ↦ 1 - 2 * ((lamX : ℂ) * ψ lk.2 + (lamY : ℂ) * ψ lk.1)

theorem psi2D_def {p : ℕ} (ψ : Fin (p + 1) → ℂ) (lamX lamY : ℝ) :
    psi2D ψ lamX lamY = fun lk ↦ 1 - 2 * ((lamX : ℂ) * ψ lk.2 + (lamY : ℂ) * ψ lk.1) := by rfl

@[simp]
theorem psi2D_apply {p : ℕ} (ψ : Fin (p + 1) → ℂ) (lamX lamY : ℝ)
    (lk : Fin (p + 1) × Fin (p + 1)) :
    psi2D ψ lamX lamY lk = 1 - 2 * ((lamX : ℂ) * ψ lk.2 + (lamY : ℂ) * ψ lk.1) := by rfl

/-- Weighted 1D Kronecker decomposition of `L_{2d}` (`eq:L2d_mat_def`, `eq:app_L2d_mat_def`):
when `λ = λ_x + λ_y ≠ 0`, `L_{2d} = (λ_x / λ) (I ⊗ L_{1d}(λ)) + (λ_y / λ) (L_{1d}(λ) ⊗ I)`. -/
theorem blockL2D_eq_weighted_blockL1D (p : ℕ) {lamX lamY : ℝ} (hsum : lamX + lamY ≠ 0) :
    blockL2D p lamX lamY =
      (lamX / (lamX + lamY)) •
        ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ blockL1D p (lamX + lamY)) +
      (lamY / (lamX + lamY)) •
        (blockL1D p (lamX + lamY) ⊗ₖ (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)) := by
  rw [blockL2D_def, blockL1D_def]
  ext ⟨l, k⟩ ⟨l', k'⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases hl : l = l' <;> by_cases hk : k = k' <;> simp [hl, hk] <;> field_simp [hsum]; ring

/-- Complex Kronecker diagonalization of the 2D high-order diagonal block `L_{2d}`
(`eq:L2d_mat_def`, `eq:app_L2d_mat_def`). -/
theorem blockL2D_diagonalization {p : ℕ} (lamX lamY : ℝ) {ψ : Fin (p + 1) → ℂ}
    {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ} (hR : IsUnit R)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹) :
    (blockL2D p lamX lamY).map (algebraMap ℝ ℂ) =
      (R ⊗ₖ R) * Matrix.diagonal (psi2D ψ lamX lamY) * (R ⊗ₖ R)⁻¹ := by
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hmap : (blockL2D p lamX lamY).map (algebraMap ℝ ℂ) =
      (1 : Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) × Fin (p + 1)) ℂ) -
        (2 * (lamX : ℂ)) • ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) ⊗ₖ calLMatrixC p) -
        (2 * (lamY : ℂ)) • (calLMatrixC p ⊗ₖ (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ)) := by
    ext ⟨l, k⟩ ⟨l', k'⟩
    simp only [blockL2D_def, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, calLMatrixC_apply, smul_eq_mul]
    by_cases hl : l = l' <;> by_cases hk : k = k' <;> simp [hl, hk]
  have hD : Matrix.diagonal (psi2D ψ lamX lamY) =
      (1 : Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) × Fin (p + 1)) ℂ) -
        (2 * (lamX : ℂ)) •
          ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) ⊗ₖ Matrix.diagonal ψ) -
        (2 * (lamY : ℂ)) •
          (Matrix.diagonal ψ ⊗ₖ (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ)) := by
    ext ⟨l, k⟩ ⟨l', k'⟩
    by_cases hl : l = l' <;> by_cases hk : k = k' <;>
      simp [Matrix.diagonal, psi2D_apply, hl, hk]; ring
  rw [hmap, kronecker_inv_local hR hR, hD, mul_sub, mul_sub, sub_mul, sub_mul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv R hRdet,
    Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_nonsing_inv R hRdet, ← hdiag]

/-- Every eigenvalue `Ψ_{2d}(l, k)` has real part at least `1` and is therefore nonzero when
`Re(ψ_j) < 0` and `λ_x, λ_y ≥ 0` (`eq:L2d_mat_def`). -/
theorem psi2D_ne_zero {p : ℕ} {ψ : Fin (p + 1) → ℂ} {lamX lamY : ℝ}
    (hψ : ∀ j, (ψ j).re < 0) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) :
    ∀ lk : Fin (p + 1) × Fin (p + 1), psi2D ψ lamX lamY lk ≠ 0 := by
  intro lk h0
  have hre : (psi2D ψ lamX lamY lk).re =
      1 - 2 * (lamX * (ψ lk.2).re + lamY * (ψ lk.1).re) := by
    rw [psi2D_apply]
    simp [Complex.sub_re, Complex.mul_re, Complex.add_re]
  have hpos : 0 < (psi2D ψ lamX lamY lk).re := by
    rw [hre]
    nlinarith [hψ lk.2, hψ lk.1]
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Unconditional invertibility of the 2D high-order diagonal block factor `L_{2d}` for `p ≥ 1`
and `λ_x, λ_y ≥ 0` (Section 4.4.2). -/
theorem isUnit_blockL2D {p : ℕ} (hp : 1 ≤ p) {lamX lamY : ℝ} (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) :
    IsUnit (blockL2D p lamX lamY) := by
  obtain ⟨ψ, R, hR, hψ, _, _, hdiag⟩ := exists_calL_diagonalization hp
  refine isUnit_of_map_complex ?_
  rw [blockL2D_diagonalization lamX lamY hR hdiag]
  have hRR : IsUnit (R ⊗ₖ R) := isUnit_kronecker hR hR
  exact (hRR.mul (isUnit_diagonal_of_ne_zero (psi2D_ne_zero hψ hx hy))).mul
    (Matrix.isUnit_nonsing_inv_iff.mpr hRR)

/-- Unconditional invertibility of the 2D high-order diagonal block `L_{2d} (M ⊗ M)` for `p ≥ 1`
and `λ_x, λ_y ≥ 0` (Section 4.4.2). -/
theorem isUnit_blockL2D_mul_mass {p : ℕ} (hp : 1 ≤ p) {lamX lamY : ℝ}
    (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) :
    IsUnit (blockL2D p lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) :=
  (isUnit_blockL2D hp hx hy).mul
    (isUnit_kronecker (isUnit_massMatrix1D_local hp) (isUnit_massMatrix1D_local hp))

/-- Explicit complex Kronecker inverse of the 2D high-order diagonal block `L_{2d} (M ⊗ M)`
(`eq:inverse_L2d`, `eq:app_2D_inv`). -/
theorem blockL2D_mul_mass_inv_eq {p : ℕ} (hp : 1 ≤ p) {lamX lamY : ℝ}
    (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) {ψ : Fin (p + 1) → ℂ}
    {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ} (hR : IsUnit R) (hψ : ∀ j, (ψ j).re < 0)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹) :
    ((blockL2D p lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p))⁻¹).map (algebraMap ℝ ℂ) =
      (((massMatrix1D p)⁻¹.map (algebraMap ℝ ℂ) * R) ⊗ₖ
        ((massMatrix1D p)⁻¹.map (algebraMap ℝ ℂ) * R)) *
        Matrix.diagonal (fun lk ↦ (psi2D ψ lamX lamY lk)⁻¹) * (R⁻¹ ⊗ₖ R⁻¹) := by
  have hM : IsUnit (massMatrix1D p) := isUnit_massMatrix1D_local hp
  have hMdet := (Matrix.isUnit_iff_isUnit_det (massMatrix1D p)).mp hM
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hunit := isUnit_blockL2D_mul_mass hp hx hy
  rw [map_inv_of_isUnit hunit]
  refine Matrix.inv_eq_right_inv ?_
  have hMmap : ((massMatrix1D p ⊗ₖ massMatrix1D p).map (algebraMap ℝ ℂ)) =
      (massMatrix1D p).map (algebraMap ℝ ℂ) ⊗ₖ (massMatrix1D p).map (algebraMap ℝ ℂ) := by
    ext ⟨l, k⟩ ⟨l', k'⟩
    simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, map_mul]
  have hMM : (massMatrix1D p).map (algebraMap ℝ ℂ) * (massMatrix1D p)⁻¹.map (algebraMap ℝ ℂ) =
      1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hMdet,
      Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  have hdiag_inv : Matrix.diagonal (psi2D ψ lamX lamY) *
      Matrix.diagonal (fun lk ↦ (psi2D ψ lamX lamY lk)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext lk
    exact mul_inv_cancel₀ (psi2D_ne_zero hψ hx hy lk)
  calc
    (blockL2D p lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)).map (algebraMap ℝ ℂ) *
        ((((massMatrix1D p)⁻¹.map (algebraMap ℝ ℂ) * R) ⊗ₖ
          ((massMatrix1D p)⁻¹.map (algebraMap ℝ ℂ) * R)) *
          Matrix.diagonal (fun lk ↦ (psi2D ψ lamX lamY lk)⁻¹) * (R⁻¹ ⊗ₖ R⁻¹))
      = ((R ⊗ₖ R) * Matrix.diagonal (psi2D ψ lamX lamY) * (R⁻¹ ⊗ₖ R⁻¹)) *
          (((massMatrix1D p).map (algebraMap ℝ ℂ) ⊗ₖ (massMatrix1D p).map (algebraMap ℝ ℂ)) *
            (((massMatrix1D p)⁻¹.map (algebraMap ℝ ℂ) * R) ⊗ₖ
              ((massMatrix1D p)⁻¹.map (algebraMap ℝ ℂ) * R))) *
          Matrix.diagonal (fun lk ↦ (psi2D ψ lamX lamY lk)⁻¹) * (R⁻¹ ⊗ₖ R⁻¹) := by
            rw [Matrix.map_mul, blockL2D_diagonalization lamX lamY hR hdiag,
              kronecker_inv_local hR hR, hMmap]
            simp only [Matrix.mul_assoc]
    _ = (R ⊗ₖ R) * Matrix.diagonal (psi2D ψ lamX lamY) *
          ((R⁻¹ ⊗ₖ R⁻¹) * (R ⊗ₖ R)) *
          Matrix.diagonal (fun lk ↦ (psi2D ψ lamX lamY lk)⁻¹) * (R⁻¹ ⊗ₖ R⁻¹) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMM,
              Matrix.one_mul]
    _ = (R ⊗ₖ R) * (Matrix.diagonal (psi2D ψ lamX lamY) *
          Matrix.diagonal (fun lk ↦ (psi2D ψ lamX lamY lk)⁻¹)) * (R⁻¹ ⊗ₖ R⁻¹) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul R hRdet,
              Matrix.one_kronecker_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    _ = 1 := by
            rw [hdiag_inv, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
              Matrix.mul_nonsing_inv R hRdet, Matrix.one_kronecker_one]

/-! ### Section 4.4.3: Low-Order Diagonal Block Decomposition and Woodbury Inversion -/

/-- Low-rank left factor `U_v = 2 d (λ_x I ⊗ ω_bar, λ_y ω_bar ⊗ I)` in `ℝ^{N_p × (2p + 2)}`
(`eq:matL2d0_U_V-b`). -/
noncomputable def uvMat2D (p : ℕ) (d lamX lamY : ℝ) :
    Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) ⊕ Fin (p + 1)) ℝ :=
  Matrix.of fun lk j ↦
    match j with
    | Sum.inl l' => if lk.1 = l' then 2 * d * lamX * weightVec p lk.2 else 0
    | Sum.inr k' => if lk.2 = k' then 2 * d * lamY * weightVec p lk.1 else 0

theorem uvMat2D_def (p : ℕ) (d lamX lamY : ℝ) :
    uvMat2D p d lamX lamY =
      Matrix.of fun lk j ↦
        match j with
        | Sum.inl l' => if lk.1 = l' then 2 * d * lamX * weightVec p lk.2 else 0
        | Sum.inr k' => if lk.2 = k' then 2 * d * lamY * weightVec p lk.1 else 0 := by rfl

@[simp]
theorem uvMat2D_apply (p : ℕ) (d lamX lamY : ℝ) (lk : Fin (p + 1) × Fin (p + 1))
    (j : Fin (p + 1) ⊕ Fin (p + 1)) :
    uvMat2D p d lamX lamY lk j =
      match j with
      | Sum.inl l' => if lk.1 = l' then 2 * d * lamX * weightVec p lk.2 else 0
      | Sum.inr k' => if lk.2 = k' then 2 * d * lamY * weightVec p lk.1 else 0 := by rfl

/-- Low-rank right factor `V_v = (I ⊗ 1, 1 ⊗ I)` in `ℝ^{N_p × (2p + 2)}` (`eq:matL2d0_U_V-b`). -/
def vvMat2D (p : ℕ) :
    Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) ⊕ Fin (p + 1)) ℝ :=
  Matrix.of fun lk j ↦
    match j with
    | Sum.inl l' => if lk.1 = l' then 1 else 0
    | Sum.inr k' => if lk.2 = k' then 1 else 0

theorem vvMat2D_def (p : ℕ) :
    vvMat2D p =
      Matrix.of fun lk j ↦
        match j with
        | Sum.inl l' => if lk.1 = l' then 1 else 0
        | Sum.inr k' => if lk.2 = k' then 1 else 0 := by rfl

@[simp]
theorem vvMat2D_apply (p : ℕ) (lk : Fin (p + 1) × Fin (p + 1))
    (j : Fin (p + 1) ⊕ Fin (p + 1)) :
    vvMat2D p lk j =
      match j with
      | Sum.inl l' => if lk.1 = l' then 1 else 0
      | Sum.inr k' => if lk.2 = k' then 1 else 0 := by rfl

/-- Low-rank decomposition `L_{2d}^v = L_{2d}^0 - U_v V_vᵀ` (`eq:2D_diag_block_with_graph_visc`,
`eq:matL2d0_U_V`). -/
theorem blockL2Dv_eq_sub_uv_vv (p : ℕ) (d lamX lamY : ℝ) :
    blockL2Dv p d lamX lamY =
      blockL2D0 p d lamX lamY - uvMat2D p d lamX lamY * (vvMat2D p)ᵀ := by
  rw [blockL2Dv_def]
  ext ⟨l, k⟩ ⟨l', k'⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    uvMat2D_apply, vvMat2D_apply, smul_eq_mul, mul_one]
  have h1 : ∑ m : Fin (p + 1),
      (if l = m then 2 * d * lamX * weightVec p k else 0) * (if l' = m then (1 : ℝ) else 0) =
      if l = l' then 2 * d * lamX * weightVec p k else 0 := by
    by_cases hl : l = l'
    · subst hl; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hlm : l = m
      · subst hlm; simp [Ne.symm hl]
      · simp [hlm]
  have h2 : ∑ m : Fin (p + 1),
      (if k = m then 2 * d * lamY * weightVec p l else 0) * (if k' = m then (1 : ℝ) else 0) =
      if k = k' then 2 * d * lamY * weightVec p l else 0 := by
    by_cases hk : k = k'
    · subst hk; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hkm : k = m
      · subst hkm; simp [Ne.symm hk]
      · simp [hkm]
  rw [h1, h2]
  by_cases hl : l = l' <;> by_cases hk : k = k' <;> simp [hl, hk]; ring

/-- Eigenvalues of the shifted 2D diagonal block `L_{2d}^0 = L_{2d} + 2 d (λ_x + λ_y) (I ⊗ I)`
(`eq:matL2d0_U_V-a`): `Ψ_{2d}^0(l, k) = 1 + 2 d (λ_x + λ_y) - 2 (λ_x ψ_k + λ_y ψ_l)`. -/
noncomputable def psi2D0 {p : ℕ} (ψ : Fin (p + 1) → ℂ) (d lamX lamY : ℝ) :
    Fin (p + 1) × Fin (p + 1) → ℂ :=
  fun lk ↦ psi2D ψ lamX lamY lk + 2 * (d : ℂ) * ((lamX : ℂ) + (lamY : ℂ))

theorem psi2D0_def {p : ℕ} (ψ : Fin (p + 1) → ℂ) (d lamX lamY : ℝ) :
    psi2D0 ψ d lamX lamY =
      fun lk ↦ psi2D ψ lamX lamY lk + 2 * (d : ℂ) * ((lamX : ℂ) + (lamY : ℂ)) := by rfl

@[simp]
theorem psi2D0_apply {p : ℕ} (ψ : Fin (p + 1) → ℂ) (d lamX lamY : ℝ)
    (lk : Fin (p + 1) × Fin (p + 1)) :
    psi2D0 ψ d lamX lamY lk =
      psi2D ψ lamX lamY lk + 2 * (d : ℂ) * ((lamX : ℂ) + (lamY : ℂ)) := by rfl

/-- Complex Kronecker diagonalization of `L_{2d}^0` (`eq:matL2d0_U_V-a`). -/
theorem blockL2D0_diagonalization {p : ℕ} (d lamX lamY : ℝ) {ψ : Fin (p + 1) → ℂ}
    {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ} (hR : IsUnit R)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹) :
    (blockL2D0 p d lamX lamY).map (algebraMap ℝ ℂ) =
      (R ⊗ₖ R) * Matrix.diagonal (psi2D0 ψ d lamX lamY) * (R ⊗ₖ R)⁻¹ := by
  have hRR : IsUnit (R ⊗ₖ R) := isUnit_kronecker hR hR
  have hRRdet := (Matrix.isUnit_iff_isUnit_det (R ⊗ₖ R)).mp hRR
  have hmap : (blockL2D0 p d lamX lamY).map (algebraMap ℝ ℂ) =
      (blockL2D p lamX lamY).map (algebraMap ℝ ℂ) +
        (2 * (d : ℂ) * ((lamX : ℂ) + (lamY : ℂ))) •
          (1 : Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) × Fin (p + 1)) ℂ) := by
    ext ⟨l, k⟩ ⟨l', k'⟩
    by_cases h : (l, k) = (l', k') <;> simp [blockL2D0_def, h]
  have hD : Matrix.diagonal (psi2D0 ψ d lamX lamY) =
      Matrix.diagonal (psi2D ψ lamX lamY) +
        (2 * (d : ℂ) * ((lamX : ℂ) + (lamY : ℂ))) •
          (1 : Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) × Fin (p + 1)) ℂ) := by
    ext ⟨l, k⟩ ⟨l', k'⟩
    by_cases h : (l, k) = (l', k') <;> simp [Matrix.diagonal, psi2D0_apply, h]
  rw [hmap, blockL2D_diagonalization lamX lamY hR hdiag, hD, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_nonsing_inv (R ⊗ₖ R) hRRdet]

/-- Every shifted eigenvalue `Ψ_{2d}^0(l, k)` has real part at least `1` and is therefore nonzero
when `Re(ψ_j) < 0` and `d, λ_x, λ_y ≥ 0` (`eq:matL2d0_U_V-a`). -/
theorem psi2D0_ne_zero {p : ℕ} {ψ : Fin (p + 1) → ℂ} {d lamX lamY : ℝ}
    (hψ : ∀ j, (ψ j).re < 0) (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) :
    ∀ lk : Fin (p + 1) × Fin (p + 1), psi2D0 ψ d lamX lamY lk ≠ 0 := by
  intro lk h0
  have hre : (psi2D0 ψ d lamX lamY lk).re =
      1 - 2 * (lamX * (ψ lk.2).re + lamY * (ψ lk.1).re) + 2 * d * (lamX + lamY) := by
    rw [psi2D0_apply, psi2D_apply]
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
  have hpos : 0 < (psi2D0 ψ d lamX lamY lk).re := by
    rw [hre]
    have hshift : 0 ≤ 2 * d * (lamX + lamY) := by positivity
    nlinarith [hψ lk.2, hψ lk.1]
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Unconditional invertibility of `L_{2d}^0` for `p ≥ 1` and `d, λ_x, λ_y ≥ 0`
(`eq:matL2d0_U_V-a`). -/
theorem isUnit_blockL2D0 {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) :
    IsUnit (blockL2D0 p d lamX lamY) := by
  obtain ⟨ψ, R, hR, hψ, _, _, hdiag⟩ := exists_calL_diagonalization hp
  refine isUnit_of_map_complex ?_
  rw [blockL2D0_diagonalization d lamX lamY hR hdiag]
  have hRR : IsUnit (R ⊗ₖ R) := isUnit_kronecker hR hR
  exact (hRR.mul (isUnit_diagonal_of_ne_zero (psi2D0_ne_zero hψ hd hx hy))).mul
    (Matrix.isUnit_nonsing_inv_iff.mpr hRR)

private theorem blockL2Dv_mul_mass_energy_ge {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) (U : Fin (p + 1) × Fin (p + 1) → ℝ) :
    U ⬝ᵥ ((massMatrix1D p ⊗ₖ massMatrix1D p) *ᵥ U) ≤
      U ⬝ᵥ ((blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ U) := by
  rw [blockL2Dv_decomp_local, add_mul, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mul,
    Matrix.smul_mulVec]
  have hgv : 0 ≤ U ⬝ᵥ ((2 * d) • (((lamX • ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ
        (1 - Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1))) +
      lamY • ((1 - Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) ⊗ₖ
        (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ))) *
      (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ U)) := by
    rw [← graphViscosity2D_eq_kronecker hp d lamX lamY U]
    exact dotProduct_graphViscosity2D_nonneg hp hd hx hy U
  rw [blockL2D_def, sub_mul, sub_mul, one_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, dotProduct_sub,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hLx_nonpos :
      U ⬝ᵥ ((massMatrix1D p ⊗ₖ (calLMatrix p * massMatrix1D p)) *ᵥ U) ≤ 0 := by
    have hsplit : U ⬝ᵥ ((massMatrix1D p ⊗ₖ (calLMatrix p * massMatrix1D p)) *ᵥ U) =
        ∑ l : Fin (p + 1), (gllRefWeights p l / 2) *
          ((fun k ↦ U (l, k)) ⬝ᵥ ((calLMatrix p * massMatrix1D p) *ᵥ (fun k ↦ U (l, k)))) := by
      rw [dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change U (l, k) * ∑ lk' : Fin (p + 1) × Fin (p + 1),
          (massMatrix1D p ⊗ₖ (calLMatrix p * massMatrix1D p)) (l, k) lk' * U lk' =
        (gllRefWeights p l / 2) *
          (U (l, k) * ∑ k', (calLMatrix p * massMatrix1D p) k k' * U (l, k'))
      rw [Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply, ite_mul, zero_mul]
      have hsum : ∑ l' : Fin (p + 1), ∑ k' : Fin (p + 1),
          (if l = l' then gllRefWeights p l / 2 * (calLMatrix p * massMatrix1D p) k k' * U (l', k')
          else 0) =
          (gllRefWeights p l / 2) * ∑ k', (calLMatrix p * massMatrix1D p) k k' * U (l, k') := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k' _ ↦ by ring
      rw [hsum]; ring
    rw [hsplit]
    refine Finset.sum_nonpos fun l _ ↦ ?_
    rw [calLMatrix_mul_mass_dotProduct hp]
    have hwl := (gllRefWeights_pos hp l).le
    have hsq : 0 ≤ (U (l, Fin.last p)) ^ 2 + (U (l, 0)) ^ 2 := by positivity
    nlinarith
  have hLy_nonpos :
      U ⬝ᵥ (((calLMatrix p * massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ U) ≤ 0 := by
    have hsplit : U ⬝ᵥ (((calLMatrix p * massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ U) =
        ∑ k : Fin (p + 1), (gllRefWeights p k / 2) *
          ((fun l ↦ U (l, k)) ⬝ᵥ ((calLMatrix p * massMatrix1D p) *ᵥ (fun l ↦ U (l, k)))) := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change U (l, k) * ∑ lk' : Fin (p + 1) × Fin (p + 1),
          ((calLMatrix p * massMatrix1D p) ⊗ₖ massMatrix1D p) (l, k) lk' * U lk' =
        (gllRefWeights p k / 2) *
          (U (l, k) * ∑ l', (calLMatrix p * massMatrix1D p) l l' * U (l', k))
      rw [Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply, mul_ite, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      have hre : ∀ l', (calLMatrix p * massMatrix1D p) l l' * (gllRefWeights p k / 2) * U (l', k) =
          (gllRefWeights p k / 2) * ((calLMatrix p * massMatrix1D p) l l' * U (l', k)) :=
        fun l' ↦ by ring
      simp_rw [hre, ← Finset.mul_sum]; ring
    rw [hsplit]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    rw [calLMatrix_mul_mass_dotProduct hp]
    have hwk := (gllRefWeights_pos hp k).le
    have hsq : 0 ≤ (U (Fin.last p, k)) ^ 2 + (U (0, k)) ^ 2 := by positivity
    nlinarith
  nlinarith

/-- Unconditional invertibility of `L_{2d}^v` for all `p ≥ 1`, `d ≥ 0`, and `λ_x, λ_y ≥ 0`
(without requiring `d ≥ d_min(p)`), proved via SBP energy coercivity (Section 4.4.3). -/
theorem isUnit_blockL2Dv {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) :
    IsUnit (blockL2Dv p d lamX lamY) := by
  have hM2 : IsUnit (massMatrix1D p ⊗ₖ massMatrix1D p) :=
    isUnit_kronecker (isUnit_massMatrix1D_local hp) (isUnit_massMatrix1D_local hp)
  have hprod : IsUnit (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) := by
    refine isUnit_of_mulVec_eq_zero_imp fun U hU ↦ ?_
    have hle := blockL2Dv_mul_mass_energy_ge hp hd hx hy U
    rw [hU, dotProduct_zero] at hle
    have hmass_eq : U ⬝ᵥ ((massMatrix1D p ⊗ₖ massMatrix1D p) *ᵥ U) =
        ∑ lk : Fin (p + 1) × Fin (p + 1),
          (gllRefWeights p lk.1 / 2) * (gllRefWeights p lk.2 / 2) * (U lk) ^ 2 := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun ⟨l, k⟩ _ ↦ ?_
      change U (l, k) * ∑ lk' : Fin (p + 1) × Fin (p + 1),
          (massMatrix1D p ⊗ₖ massMatrix1D p) (l, k) lk' * U lk' = _
      rw [Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply, mul_ite, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hmass_eq] at hle
    have hnn : ∀ lk ∈ (Finset.univ : Finset (Fin (p + 1) × Fin (p + 1))),
        0 ≤ (gllRefWeights p lk.1 / 2) * (gllRefWeights p lk.2 / 2) * (U lk) ^ 2 := fun lk _ ↦ by
      have h1 := (gllRefWeights_pos hp lk.1).le
      have h2 := (gllRefWeights_pos hp lk.2).le
      positivity
    have hsum0 : ∑ lk : Fin (p + 1) × Fin (p + 1),
        (gllRefWeights p lk.1 / 2) * (gllRefWeights p lk.2 / 2) * (U lk) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg hnn)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
    ext lk
    have hlk := hall lk (Finset.mem_univ lk)
    have hwpos : 0 < (gllRefWeights p lk.1 / 2) * (gllRefWeights p lk.2 / 2) :=
      mul_pos (div_pos (gllRefWeights_pos hp lk.1) two_pos)
        (div_pos (gllRefWeights_pos hp lk.2) two_pos)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hlk).resolve_left hwpos.ne')
  have hM2det := (Matrix.isUnit_iff_isUnit_det _).mp hM2
  have hrec : blockL2Dv p d lamX lamY =
      (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) *
        (massMatrix1D p ⊗ₖ massMatrix1D p)⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM2det, Matrix.mul_one]
  rw [hrec]
  exact hprod.mul (Matrix.isUnit_nonsing_inv_iff.mpr hM2)

/-- Unconditional invertibility of the `(2p + 2) × (2p + 2)` Woodbury capacitance matrix
`I_{2p+2} - V_vᵀ (L_{2d}^0)⁻¹ U_v` for all `p ≥ 1`, `d ≥ 0`, and `λ_x, λ_y ≥ 0`
(Section 4.4.3). -/
theorem isUnit_capacitance2D {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) :
    IsUnit (1 - (vvMat2D p)ᵀ * (blockL2D0 p d lamX lamY)⁻¹ * uvMat2D p d lamX lamY) := by
  have hL0 := isUnit_blockL2D0 hp hd hx hy
  have hLv := isUnit_blockL2Dv hp hd hx hy
  rw [blockL2Dv_eq_sub_uv_vv, sub_eq_add_neg, ← Matrix.neg_mul] at hLv
  have hC := (Matrix.isUnit_add_mul_iff (-uvMat2D p d lamX lamY) (vvMat2D p)ᵀ hL0).mp hLv
  simpa only [Matrix.mul_neg, ← sub_eq_add_neg] using hC

/-- Explicit Woodbury inversion formula for `(L_{2d}^v)⁻¹` (Section 4.4.3). -/
theorem blockL2Dv_inv_woodbury {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) :
    (blockL2Dv p d lamX lamY)⁻¹ =
      (1 + (blockL2D0 p d lamX lamY)⁻¹ * uvMat2D p d lamX lamY *
        (1 - (vvMat2D p)ᵀ * (blockL2D0 p d lamX lamY)⁻¹ * uvMat2D p d lamX lamY)⁻¹ *
        (vvMat2D p)ᵀ) * (blockL2D0 p d lamX lamY)⁻¹ := by
  have hL0 := isUnit_blockL2D0 hp hd hx hy
  have hLv := isUnit_blockL2Dv hp hd hx hy
  have hdecomp : blockL2Dv p d lamX lamY =
      blockL2D0 p d lamX lamY + (-uvMat2D p d lamX lamY) * (vvMat2D p)ᵀ := by
    rw [blockL2Dv_eq_sub_uv_vv, Matrix.neg_mul, sub_eq_add_neg]
  rw [hdecomp] at hLv ⊢
  rw [Matrix.woodbury_inv_add_mul_of_isUnit hL0 hLv]
  simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_assoc]

/-! ### Algorithm 2 (`algo:invert_L2d^v`, `eq:app_2D_inv_v`): Complex Formulas and Exactness -/

private theorem blockL2D0_inv_eq {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) {ψ : Fin (p + 1) → ℂ}
    {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ} (hR : IsUnit R) (hψ : ∀ j, (ψ j).re < 0)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹) :
    ((blockL2D0 p d lamX lamY)⁻¹).map (algebraMap ℝ ℂ) =
      (R ⊗ₖ R) * Matrix.diagonal (fun lk ↦ (psi2D0 ψ d lamX lamY lk)⁻¹) * (R⁻¹ ⊗ₖ R⁻¹) := by
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  rw [map_inv_of_isUnit (isUnit_blockL2D0 hp hd hx hy)]
  refine Matrix.inv_eq_right_inv ?_
  have hdiag_inv : Matrix.diagonal (psi2D0 ψ d lamX lamY) *
      Matrix.diagonal (fun lk ↦ (psi2D0 ψ d lamX lamY lk)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext lk
    exact mul_inv_cancel₀ (psi2D0_ne_zero hψ hd hx hy lk)
  calc
    (blockL2D0 p d lamX lamY).map (algebraMap ℝ ℂ) *
        ((R ⊗ₖ R) * Matrix.diagonal (fun lk ↦ (psi2D0 ψ d lamX lamY lk)⁻¹) * (R⁻¹ ⊗ₖ R⁻¹))
      = (R ⊗ₖ R) * Matrix.diagonal (psi2D0 ψ d lamX lamY) *
          ((R⁻¹ ⊗ₖ R⁻¹) * (R ⊗ₖ R)) *
          Matrix.diagonal (fun lk ↦ (psi2D0 ψ d lamX lamY lk)⁻¹) * (R⁻¹ ⊗ₖ R⁻¹) := by
            rw [blockL2D0_diagonalization d lamX lamY hR hdiag, kronecker_inv_local hR hR]
            simp only [Matrix.mul_assoc]
    _ = (R ⊗ₖ R) * (Matrix.diagonal (psi2D0 ψ d lamX lamY) *
          Matrix.diagonal (fun lk ↦ (psi2D0 ψ d lamX lamY lk)⁻¹)) * (R⁻¹ ⊗ₖ R⁻¹) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul R hRdet,
              Matrix.one_kronecker_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    _ = 1 := by
            rw [hdiag_inv, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
              Matrix.mul_nonsing_inv R hRdet, Matrix.one_kronecker_one]

/-- Kronecker simplification of `(R⁻¹ ⊗ R⁻¹) U_v` used in Step 2 of Algorithm 2:
its `Sum.inl` block is `2 d λ_x (R⁻¹ ⊗ (R⁻¹ ω_bar))` and its `Sum.inr` block is
`2 d λ_y ((R⁻¹ ω_bar) ⊗ R⁻¹)`. -/
theorem kronecker_inv_mul_uvMat2D (p : ℕ) (d lamX lamY : ℝ)
    (R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) :
    (R⁻¹ ⊗ₖ R⁻¹) * (uvMat2D p d lamX lamY).map (algebraMap ℝ ℂ) =
      (2 * (d : ℂ)) •
        (Matrix.of fun lk j ↦
          match j with
          | Sum.inl l' =>
            (lamX : ℂ) * R⁻¹ lk.1 l' * (R⁻¹ *ᵥ (fun m ↦ (weightVec p m : ℂ))) lk.2
          | Sum.inr k' =>
            (lamY : ℂ) * (R⁻¹ *ᵥ (fun m ↦ (weightVec p m : ℂ))) lk.1 * R⁻¹ lk.2 k') := by
  ext ⟨l, k⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  cases j with
  | inl l' =>
    simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, uvMat2D_apply, Matrix.mulVec,
      dotProduct, Complex.coe_algebraMap]
    have hinner : ∀ a : Fin (p + 1),
        ∑ b : Fin (p + 1), R⁻¹ l a * R⁻¹ k b *
            ((if a = l' then 2 * d * lamX * weightVec p b else 0 : ℝ) : ℂ) =
          if a = l' then
            (2 * (d : ℂ)) * ((lamX : ℂ) * R⁻¹ l l' * ∑ b, R⁻¹ k b * (weightVec p b : ℂ))
          else 0 := by
      intro a
      by_cases ha : a = l'
      · subst ha
        simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
      · simp [ha]
    rw [Finset.sum_congr rfl fun a _ ↦ hinner a]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | inr k' =>
    simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, uvMat2D_apply, Matrix.mulVec,
      dotProduct, Complex.coe_algebraMap]
    have hinner : ∀ a : Fin (p + 1),
        ∑ b : Fin (p + 1), R⁻¹ l a * R⁻¹ k b *
            ((if b = k' then 2 * d * lamY * weightVec p a else 0 : ℝ) : ℂ) =
          (2 * (d : ℂ)) * ((lamY : ℂ) * (R⁻¹ l a * (weightVec p a : ℂ)) * R⁻¹ k k') := by
      intro a
      rw [Finset.sum_eq_single k']
      · simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ k') h
    rw [Finset.sum_congr rfl fun a _ ↦ hinner a, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]

/-- Step 1 of Algorithm 2 (`algo:invert_L2d^v`, `eq:app_2D_inv_v`): complex diagonalized formula
for `y = (L_{2d}^0)⁻¹ b`. -/
theorem algo_invert_L2d_v_step1_eq {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) {ψ : Fin (p + 1) → ℂ}
    {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ} (hR : IsUnit R) (hψ : ∀ j, (ψ j).re < 0)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹)
    (b : Fin (p + 1) × Fin (p + 1) → ℝ) :
    (fun lk ↦ (((blockL2D0 p d lamX lamY)⁻¹ *ᵥ b) lk : ℂ)) =
      ((R ⊗ₖ R) * Matrix.diagonal (fun lk ↦ (psi2D0 ψ d lamX lamY lk)⁻¹) * (R⁻¹ ⊗ₖ R⁻¹)) *ᵥ
        (fun lk ↦ (b lk : ℂ)) := by
  rw [map_mulVec_complex, blockL2D0_inv_eq hp hd hx hy hR hψ hdiag]

/-- Step 2 of Algorithm 2 (`algo:invert_L2d^v`, `eq:app_2D_inv_v`): complex diagonalized Kronecker
formula for `Z = (L_{2d}^0)⁻¹ U_v`. -/
theorem algo_invert_L2d_v_step2_eq {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) {ψ : Fin (p + 1) → ℂ}
    {R : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ} (hR : IsUnit R) (hψ : ∀ j, (ψ j).re < 0)
    (hdiag : calLMatrixC p = R * Matrix.diagonal ψ * R⁻¹) :
    ((blockL2D0 p d lamX lamY)⁻¹ * uvMat2D p d lamX lamY).map (algebraMap ℝ ℂ) =
      (2 * (d : ℂ)) •
        (((R ⊗ₖ R) * Matrix.diagonal (fun lk ↦ (psi2D0 ψ d lamX lamY lk)⁻¹)) *
          (Matrix.of fun (lk : Fin (p + 1) × Fin (p + 1)) (j : Fin (p + 1) ⊕ Fin (p + 1)) ↦
            match j with
            | Sum.inl l' =>
              (lamX : ℂ) * R⁻¹ lk.1 l' * (R⁻¹ *ᵥ (fun m ↦ (weightVec p m : ℂ))) lk.2
            | Sum.inr k' =>
              (lamY : ℂ) * (R⁻¹ *ᵥ (fun m ↦ (weightVec p m : ℂ))) lk.1 * R⁻¹ lk.2 k')) := by
  rw [Matrix.map_mul, blockL2D0_inv_eq hp hd hx hy hR hψ hdiag, Matrix.mul_assoc,
    kronecker_inv_mul_uvMat2D, Matrix.mul_smul]

/-- **Exactness of Algorithm 2 (`algo:invert_L2d^v`, `eq:app_2D_inv_v`)**: solving
`L_{2d}^0 y = b`, `L_{2d}^0 Z = U_v`, `(I_{2p+2} - V_vᵀ Z) z = V_vᵀ y`, and setting
`x = (M ⊗ M)⁻¹ (y + Z z)` produces the unique solution of `L_{2d}^v (M ⊗ M) x = b`. -/
theorem algo_invert_L2d_v_correct {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY)
    (b y : Fin (p + 1) × Fin (p + 1) → ℝ)
    (Z : Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) ⊕ Fin (p + 1)) ℝ)
    (z : Fin (p + 1) ⊕ Fin (p + 1) → ℝ)
    (x : Fin (p + 1) × Fin (p + 1) → ℝ)
    (hy_eq : y = (blockL2D0 p d lamX lamY)⁻¹ *ᵥ b)
    (hZ_eq : Z = (blockL2D0 p d lamX lamY)⁻¹ * uvMat2D p d lamX lamY)
    (hz_eq : (1 - (vvMat2D p)ᵀ * Z) *ᵥ z = (vvMat2D p)ᵀ *ᵥ y)
    (hx_eq : x = (massMatrix1D p ⊗ₖ massMatrix1D p)⁻¹ *ᵥ (y + Z *ᵥ z)) :
    (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ x = b ∧
      ∀ x', (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ x' = b →
        x' = x := by
  have hM2 : IsUnit (massMatrix1D p ⊗ₖ massMatrix1D p) :=
    isUnit_kronecker (isUnit_massMatrix1D_local hp) (isUnit_massMatrix1D_local hp)
  have hM2det := (Matrix.isUnit_iff_isUnit_det _).mp hM2
  have hC := isUnit_capacitance2D hp hd hx hy
  have hCdet := (Matrix.isUnit_iff_isUnit_det _).mp hC
  have hLv := isUnit_blockL2Dv hp hd hx hy
  have hLvdet := (Matrix.isUnit_iff_isUnit_det _).mp hLv
  have hz_sol : z =
      (1 - (vvMat2D p)ᵀ * (blockL2D0 p d lamX lamY)⁻¹ * uvMat2D p d lamX lamY)⁻¹ *ᵥ
        ((vvMat2D p)ᵀ *ᵥ y) := by
    rw [hZ_eq, ← Matrix.mul_assoc] at hz_eq
    have hmul := congrArg
      ((1 - (vvMat2D p)ᵀ * (blockL2D0 p d lamX lamY)⁻¹ * uvMat2D p d lamX lamY)⁻¹ *ᵥ ·) hz_eq
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hCdet, Matrix.one_mulVec] at hmul
  have hyZ : y + Z *ᵥ z = (blockL2Dv p d lamX lamY)⁻¹ *ᵥ b := by
    rw [blockL2Dv_inv_woodbury hp hd hx hy, Matrix.add_mul, Matrix.one_mul, Matrix.add_mulVec,
      hz_sol, hZ_eq, hy_eq]
    simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsol : (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ x = b := by
    rw [hx_eq, hyZ, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ (massMatrix1D p ⊗ₖ massMatrix1D p),
      Matrix.mul_nonsing_inv _ hM2det, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hLvdet, Matrix.one_mulVec]
  refine ⟨hsol, fun x' hx' ↦ ?_⟩
  have hA : IsUnit (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) := hLv.mul hM2
  have hAdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have h1 : (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ x' =
      (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ x := hx'.trans hsol.symm
  have h2 := congrArg
    ((blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p))⁻¹ *ᵥ ·) h1
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mulVec] using h2

end

end Papers.arxiv_2310_19521
