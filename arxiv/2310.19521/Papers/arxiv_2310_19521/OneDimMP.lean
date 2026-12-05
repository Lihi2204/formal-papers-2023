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

public import Papers.arxiv_2310_19521.Defs
public import Papers.arxiv_2310_19521.LagrangeDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Implicit DGSEM Maximum Principle, Well-Posedness, and Linear Scaling Limiter

Formalizes Section 3.1 (vector form, cell-averaged scheme, discrete square entropy inequality,
existence and uniqueness), Section 3.3 (equivalence of positivity and maximum principle, resolvent
elimination, cell-average M-matrix system, existence of `λ_min(p)`,
Theorem `th:MP_preservation_CFL`, Table 1 exact bounds for `p = 1, 2`, and remarks on hyperbolic
systems, geometric source terms, and inflow Dirichlet boundary conditions), and Section 5.1
(Zhang–Shu linear scaling limiter).

## Main declarations
- `isDGSEM1DSolution_iff_vector_form`, `cellAvg1D_eq_of_isDGSEM1DSolution`,
  `discrete_entropy_ineq_1D`, `isDGSEM1DSolution_unique`, `existsUnique_isDGSEM1DSolution`
- `isDGSEM1DSolution_const`, `isDGSEM1DSolution_sub_const`, `isDGSEM1DSolution_const_sub`,
  `positivity_implies_mp_1D`, `positivity_implies_mp_1D_cellAvg`
- `calD_elimination_1D`, `sigma_mul_last_eq`, `cellAvg1D_linear_system`, `cellAvgMatrix1D`,
  `cellAvg1D_matrix_isNonsingularMMatrix`
- `genDiffMatrix_penult_sub_eq`, `exists_lambda_min_mpp`, `dgsem1D_cellAvg_mp`,
  `exists_lambda_min_dgsem1D_cellAvg_mp`, `satisfiesStrictMPPCond_one`, `satisfiesMPPCond_two_iff`
- `hyperbolic_system_roe_decouple`, `dgsem1D_geometric_source_positivity`,
  `dgsem1D_dirichlet_cellAvg_mp`
- `linearScalingLimiter_preserves_avg`, `linearScalingLimiter_mem_Icc`,
  `linearScalingLimiter_eq_self`

## Source correspondence
- Section 3.1 (`sec:1d_BE_DGSEM_scheme`), Section 3.3 (`sec:MP_DGSEM_1D`), Section 3.4
  (`rk:Dirichlet_BC`), Section 5.1 (`sec:pos_limiter`) in `arXiv:2310.19521`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2310_19521

open scoped Matrix Polynomial
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

public section

/-! ### Normalized GLL weights and cell-average helpers -/

/-- Normalized GLL weights `ω_k / 2` are strictly positive for `p ≥ 1`. -/
theorem weightVec_pos {p : ℕ} (hp : 1 ≤ p) (k : Fin (p + 1)) : 0 < weightVec p k := by
  rw [weightVec_apply]
  exact div_pos (gllRefWeights_pos hp k) two_pos

/-- Normalized GLL weights `ω_k / 2` sum to `1` for `p ≥ 1`. -/
theorem sum_weightVec {p : ℕ} (hp : 1 ≤ p) : ∑ k : Fin (p + 1), weightVec p k = 1 := by
  simp only [weightVec_apply, ← Finset.sum_div, sum_gllRefWeights hp]; norm_num

/-- The 1D cell average of a constant state equals that constant for `p ≥ 1`. -/
theorem cellAvg1D_const {p : ℕ} (hp : 1 ≤ p) (c : ℝ) : cellAvg1D p (fun _ ↦ c) = c := by
  rw [cellAvg1D_def, ← Finset.sum_mul]
  have h : ∑ k : Fin (p + 1), gllRefWeights p k / 2 = 1 := by
    simpa [weightVec_apply] using sum_weightVec hp
  rw [h, one_mul]

/-- Subtractivity of `cellAvg1D`. -/
theorem cellAvg1D_sub (p : ℕ) (U V : Fin (p + 1) → ℝ) :
    cellAvg1D p (fun k ↦ U k - V k) = cellAvg1D p U - cellAvg1D p V := by
  simp only [cellAvg1D_def, mul_sub, Finset.sum_sub_distrib]

/-! ### Section 3.1: Vector form, cell average, discrete entropy, and well-posedness -/

/-- Equivalence between the componentwise 1D backward-Euler DGSEM scheme (`eq:discr_DGSEM_lin`)
and its vector form (`eq:discr_DGSEM_lin_vector_form`). -/
theorem isDGSEM1DSolution_iff_vector_form {Nx : ℕ} [NeZero Nx] (p : ℕ) (lam : Fin Nx → ℝ)
    (Un Un1 : Fin Nx → Fin (p + 1) → ℝ) :
    IsDGSEM1DSolution p lam Un Un1 ↔
      ∀ i : Fin Nx,
        massMatrix1D p *ᵥ Un1 i =
          massMatrix1D p *ᵥ Un i +
            lam i •
              (((2 : ℝ) • ((gllDiffMatrix p)ᵀ * massMatrix1D p) -
                  Matrix.vecMulVec (Pi.single (Fin.last p) (1 : ℝ))
                    (Pi.single (Fin.last p) (1 : ℝ))) *ᵥ Un1 i +
                Matrix.vecMulVec (Pi.single 0 (1 : ℝ))
                  (Pi.single (Fin.last p) (1 : ℝ)) *ᵥ Un1 (i - 1)) := by
  rw [isDGSEM1DSolution_def]
  refine forall_congr' fun i ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun k ↦ ?_
  have hM : ∀ U, (massMatrix1D p *ᵥ U) k = (gllRefWeights p k / 2) * U k :=
    fun U ↦ by rw [massMatrix1D_def, Matrix.mulVec_diagonal, weightVec_apply]
  have hDM :
      (((2 : ℝ) • ((gllDiffMatrix p)ᵀ * massMatrix1D p)) *ᵥ Un1 i) k =
        ∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * Un1 i l := by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec,
      dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [massMatrix1D_def, Matrix.mulVec_diagonal, weightVec_apply, Matrix.transpose_apply]; ring
  have hE : ∀ (a : Fin (p + 1)) (U : Fin (p + 1) → ℝ),
      (Matrix.vecMulVec (Pi.single a (1 : ℝ)) (Pi.single (Fin.last p) (1 : ℝ)) *ᵥ U) k =
        if k = a then U (Fin.last p) else 0 := fun a U ↦ by
    rw [Matrix.mulVec, dotProduct]; simp only [Matrix.vecMulVec_apply, Pi.single_apply]
    by_cases hk : k = a
    · subst hk; simp [Finset.sum_ite_eq']
    · simp [hk]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Pi.sub_apply,
    hM, hDM, hE]
  constructor <;> intro h <;> linarith

private theorem cellAvg1D_eq_of_cell_eq {p : ℕ} {lam uInflow : ℝ} {U U1 : Fin (p + 1) → ℝ}
    (hcell : ∀ k : Fin (p + 1),
      (gllRefWeights p k / 2) * U1 k +
        lam * (-∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * U1 l +
          (if k = Fin.last p then U1 (Fin.last p) else 0) - (if k = 0 then uInflow else 0)) =
        (gllRefWeights p k / 2) * U k) :
    cellAvg1D p U1 + lam * (U1 (Fin.last p) - uInflow) = cellAvg1D p U := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun k _ ↦ hcell k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hvol :
      ∑ k : Fin (p + 1), ∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * U1 l = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hr : ∑ k : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * U1 l =
        gllRefWeights p l * U1 l * ∑ k : Fin (p + 1), gllDiffMatrix p l k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hr, sum_gllDiffMatrix_row p l, mul_zero]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    hvol, neg_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  simpa only [cellAvg1D_def] using hsum

private theorem calD_elimination_cell {p : ℕ} {lam uInflow : ℝ} {U U1 : Fin (p + 1) → ℝ}
    (hcell : ∀ k : Fin (p + 1),
      (gllRefWeights p k / 2) * U1 k +
        lam * (-∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * U1 l +
          (if k = Fin.last p then U1 (Fin.last p) else 0) - (if k = 0 then uInflow else 0)) =
        (gllRefWeights p k / 2) * U k)
    (k : Fin (p + 1)) :
    (gllRefWeights p k / 2) * U1 k =
      ∑ l : Fin (p + 1), (gllRefWeights p l / 2) * calDMatrix p lam k l * U l -
        lam * (calDMatrix p lam k (Fin.last p) * U1 (Fin.last p) -
          calDMatrix p lam k 0 * uInflow) := by
  let v1 : Fin (p + 1) → ℝ := fun l ↦ (gllRefWeights p l / 2) * U1 l
  let rhs : Fin (p + 1) → ℝ := fun l ↦ (gllRefWeights p l / 2) * U l -
    lam * ((if l = Fin.last p then U1 (Fin.last p) else 0) - (if l = 0 then uInflow else 0))
  have heq : (1 - (2 * lam) • (gllDiffMatrix p)ᵀ) *ᵥ v1 = rhs := by
    ext j
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, v1, rhs]
    have hs : 2 * lam * ∑ l : Fin (p + 1), gllDiffMatrix p l j * ((gllRefWeights p l / 2) * U1 l) =
        lam * ∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l j * U1 l := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hcell j, hs]
  have hinv := congrArg (calDMatrix p lam *ᵥ ·) heq
  rw [Matrix.mulVec_mulVec, calD_mul_one_sub_two_smul_transpose p lam, Matrix.one_mulVec] at hinv
  have hk := congrFun hinv k
  simp only [v1, rhs, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib] at hk
  rw [hk]
  have h1 : ∑ l, calDMatrix p lam k l * ((gllRefWeights p l / 2) * U l) =
      ∑ l, (gllRefWeights p l / 2) * calDMatrix p lam k l * U l :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ l, calDMatrix p lam k l * (lam * (if l = Fin.last p then U1 (Fin.last p) else 0)) =
      lam * (calDMatrix p lam k (Fin.last p) * U1 (Fin.last p)) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have h3 : ∑ l, calDMatrix p lam k l * (lam * (if l = 0 then uInflow else 0)) =
      lam * (calDMatrix p lam k 0 * uInflow) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [h1, h2, h3]; ring

private theorem sigma_mul_last_eq_cell {p : ℕ} {lam uInflow : ℝ} {U U1 : Fin (p + 1) → ℝ}
    (hcell : ∀ k : Fin (p + 1),
      (gllRefWeights p k / 2) * U1 k +
        lam * (-∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * U1 l +
          (if k = Fin.last p then U1 (Fin.last p) else 0) - (if k = 0 then uInflow else 0)) =
        (gllRefWeights p k / 2) * U k) :
    sigmaCoeff p lam * U1 (Fin.last p) =
      xiCoeff p lam U +
        2 * calDMatrix p lam (Fin.last p) 0 * (cellAvg1D p U1 - cellAvg1D p U) := by
  have hD := calD_elimination_cell hcell (Fin.last p)
  have hu : lam * uInflow = lam * U1 (Fin.last p) + cellAvg1D p U1 - cellAvg1D p U := by
    linarith [cellAvg1D_eq_of_cell_eq hcell]
  have hxi : 2 * ∑ l, (gllRefWeights p l / 2) * calDMatrix p lam (Fin.last p) l * U l =
      xiCoeff p lam U := by
    rw [xiCoeff_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2D : gllRefWeights p (Fin.last p) * U1 (Fin.last p) =
      xiCoeff p lam U - 2 * lam * calDMatrix p lam (Fin.last p) (Fin.last p) * U1 (Fin.last p) +
        2 * calDMatrix p lam (Fin.last p) 0 * (lam * uInflow) := by
    linarith [congrArg (2 * ·) hD]
  rw [hu] at h2D; rw [sigmaCoeff_def]; linarith

/-- Cell-averaged 1D backward-Euler DGSEM equation (`eq:DGSEM_cell_averaged`). -/
theorem cellAvg1D_eq_of_isDGSEM1DSolution {Nx : ℕ} [NeZero Nx] {p : ℕ}
    {lam : Fin Nx → ℝ} {Un Un1 : Fin Nx → Fin (p + 1) → ℝ}
    (hsol : IsDGSEM1DSolution p lam Un Un1) (i : Fin Nx) :
    cellAvg1D p (Un1 i) + lam i * (Un1 i (Fin.last p) - Un1 (i - 1) (Fin.last p)) =
      cellAvg1D p (Un i) :=
  cellAvg1D_eq_of_cell_eq ((isDGSEM1DSolution_def ..).mp hsol i)

/-- Discrete square-entropy inequality for the 1D backward-Euler DGSEM scheme (Section 3.1). -/
theorem discrete_entropy_ineq_1D {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} {Un Un1 : Fin Nx → Fin (p + 1) → ℝ}
    (hsol : IsDGSEM1DSolution p lam Un Un1) (i : Fin Nx) (hlam : 0 ≤ lam i) :
    (1 / 2 : ℝ) * cellAvg1D p (fun k ↦ (Un1 i k) ^ 2) -
        (1 / 2 : ℝ) * cellAvg1D p (fun k ↦ (Un i k) ^ 2) +
        (lam i / 2) * ((Un1 i (Fin.last p)) ^ 2 - (Un1 (i - 1) (Fin.last p)) ^ 2) ≤ 0 := by
  have hsol' := (isDGSEM1DSolution_def ..).mp hsol i
  have hmul : ∀ k : Fin (p + 1),
      (gllRefWeights p k / 2) * (Un1 i k * (Un1 i k - Un i k)) +
        lam i * (-∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1 i l * Un1 i k +
          (if k = Fin.last p then (Un1 i (Fin.last p)) ^ 2 else 0) -
          (if k = 0 then Un1 (i - 1) (Fin.last p) * Un1 i 0 else 0)) = 0 := fun k ↦ by
    have hk := congrArg (· * Un1 i k) (hsol' k)
    have hsk : (∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1 i l) * Un1 i k =
        ∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1 i l * Un1 i k := Finset.sum_mul ..
    have h1 : (if k = Fin.last p then Un1 i (Fin.last p) else 0) * Un1 i k =
        if k = Fin.last p then (Un1 i (Fin.last p)) ^ 2 else 0 := by
      by_cases h : k = Fin.last p <;> simp [h, sq]
    have h2 : (if k = 0 then Un1 (i - 1) (Fin.last p) else 0) * Un1 i k =
        if k = 0 then Un1 (i - 1) (Fin.last p) * Un1 i 0 else 0 := by
      by_cases h : k = 0 <;> simp [h]
    have h3 : lam i * ((-∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1 i l +
          (if k = Fin.last p then Un1 i (Fin.last p) else 0) -
          (if k = 0 then Un1 (i - 1) (Fin.last p) else 0)) * Un1 i k) =
        lam i * (-∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1 i l * Un1 i k +
          (if k = Fin.last p then (Un1 i (Fin.last p)) ^ 2 else 0) -
          (if k = 0 then Un1 (i - 1) (Fin.last p) * Un1 i 0 else 0)) := by
      congr 1; linarith
    linarith
  have hsum :
      ∑ k, (gllRefWeights p k / 2) * (Un1 i k * (Un1 i k - Un i k)) +
        lam i * (-∑ k, ∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1 i l * Un1 i k +
          (Un1 i (Fin.last p)) ^ 2 - Un1 (i - 1) (Fin.last p) * Un1 i 0) = 0 := by
    have hs := Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) ↦ hmul k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hs
  have hsbp_quad :
      2 * ∑ k, ∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1 i l * Un1 i k =
        (Un1 i (Fin.last p)) ^ 2 - (Un1 i 0) ^ 2 := by
    have hadd : 2 * ∑ k, ∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1 i l * Un1 i k =
        ∑ k, ∑ l, (gllRefWeights p k * gllDiffMatrix p k l +
          gllRefWeights p l * gllDiffMatrix p l k) * (Un1 i k * Un1 i l) := by
      rw [two_mul]; conv_lhs => arg 1; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiag : ∀ a : Fin (p + 1),
        ∑ k, ∑ l, (if k = a ∧ l = a then Un1 i k * Un1 i l else 0) = (Un1 i a) ^ 2 :=
      fun a ↦ by simp [ite_and, sq]
    rw [hadd]
    have hsub : ∑ k, ∑ l, (gllRefWeights p k * gllDiffMatrix p k l +
          gllRefWeights p l * gllDiffMatrix p l k) * (Un1 i k * Un1 i l) =
        ∑ k, ∑ l, ((if k = Fin.last p ∧ l = Fin.last p then Un1 i k * Un1 i l else 0) -
          (if k = 0 ∧ l = 0 then Un1 i k * Un1 i l else 0)) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [gll_sbp_entry hp k l]; split_ifs <;> ring
    rw [hsub]; simp only [Finset.sum_sub_distrib, hdiag]
  have htime : (1 / 2 : ℝ) * cellAvg1D p (fun k ↦ (Un1 i k) ^ 2) -
      (1 / 2 : ℝ) * cellAvg1D p (fun k ↦ (Un i k) ^ 2) ≤
      ∑ k, (gllRefWeights p k / 2) * (Un1 i k * (Un1 i k - Un i k)) := by
    rw [cellAvg1D_def, cellAvg1D_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    linarith [mul_nonneg (by linarith [gllRefWeights_pos hp k] : 0 ≤ gllRefWeights p k / 4)
      (sq_nonneg (Un1 i k - Un i k))]
  have hflux : ((Un1 i (Fin.last p)) ^ 2 - (Un1 (i - 1) (Fin.last p)) ^ 2) / 2 ≤
      -∑ k, ∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1 i l * Un1 i k +
        (Un1 i (Fin.last p)) ^ 2 - Un1 (i - 1) (Fin.last p) * Un1 i 0 := by
    linarith [sq_nonneg (Un1 i 0 - Un1 (i - 1) (Fin.last p))]
  linarith [mul_le_mul_of_nonneg_left hflux hlam]

/-- Linearity of `IsDGSEM1DSolution` under subtraction. -/
theorem isDGSEM1DSolution_sub {Nx : ℕ} [NeZero Nx] {p : ℕ} {lam : Fin Nx → ℝ}
    {Un₁ Un₂ Un1₁ Un1₂ : Fin Nx → Fin (p + 1) → ℝ}
    (h1 : IsDGSEM1DSolution p lam Un₁ Un1₁) (h2 : IsDGSEM1DSolution p lam Un₂ Un1₂) :
    IsDGSEM1DSolution p lam (fun i k ↦ Un₁ i k - Un₂ i k) (fun i k ↦ Un1₁ i k - Un1₂ i k) := by
  rw [isDGSEM1DSolution_def] at h1 h2 ⊢
  intro i k
  have hsum : ∑ l, gllRefWeights p l * gllDiffMatrix p l k * (Un1₁ i l - Un1₂ i l) =
      ∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1₁ i l -
        ∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1₂ i l := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; have ha := h1 i k; have hb := h2 i k; split_ifs at ha hb ⊢ <;> linarith

private theorem isDGSEM1DSolution_eq_zero_of_zero {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} (hlam : ∀ i, 0 < lam i) {Un1 : Fin Nx → Fin (p + 1) → ℝ}
    (hsol : IsDGSEM1DSolution p lam (fun _ _ ↦ 0) Un1) : Un1 = 0 := by
  have hineq : ∀ i : Fin Nx,
      (lam i)⁻¹ * ((1 / 2 : ℝ) * cellAvg1D p (fun k ↦ (Un1 i k) ^ 2)) +
        (1 / 2 : ℝ) * ((Un1 i (Fin.last p)) ^ 2 - (Un1 (i - 1) (Fin.last p)) ^ 2) ≤ 0 := fun i ↦ by
    have h0 := discrete_entropy_ineq_1D hp hsol i (le_of_lt (hlam i))
    have hzero : cellAvg1D p (fun _ ↦ (0 : ℝ) ^ 2) = 0 := by simp [cellAvg1D_def]
    rw [hzero, mul_zero, sub_zero] at h0
    have hmul := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr (le_of_lt (hlam i)))
    have hne : lam i ≠ 0 := ne_of_gt (hlam i)
    have hc : (lam i)⁻¹ * ((lam i / 2) *
        ((Un1 i (Fin.last p)) ^ 2 - (Un1 (i - 1) (Fin.last p)) ^ 2)) =
        (1 / 2 : ℝ) * ((Un1 i (Fin.last p)) ^ 2 - (Un1 (i - 1) (Fin.last p)) ^ 2) := by
      field_simp [hne]
    rwa [mul_add, mul_zero, hc] at hmul
  have htele : ∑ i : Fin Nx, ((Un1 i (Fin.last p)) ^ 2 - (Un1 (i - 1) (Fin.last p)) ^ 2) = 0 := by
    have hshift :
        ∑ i : Fin Nx, (Un1 (i - 1) (Fin.last p)) ^ 2 =
          ∑ i : Fin Nx, (Un1 i (Fin.last p)) ^ 2 :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin Nx)) _ _ fun _ ↦ rfl
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  have hsum_le : ∑ i : Fin Nx, (lam i)⁻¹ * ((1 / 2 : ℝ) * cellAvg1D p (fun k ↦ (Un1 i k) ^ 2)) ≤
      0 := by
    have hs := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hineq i
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, htele, mul_zero, add_zero] at hs
  have hterm_nn : ∀ i : Fin Nx,
      0 ≤ (lam i)⁻¹ * ((1 / 2 : ℝ) * cellAvg1D p (fun k ↦ (Un1 i k) ^ 2)) := fun i ↦
    mul_nonneg (inv_nonneg.mpr (le_of_lt (hlam i))) (mul_nonneg (by norm_num) (by
      rw [cellAvg1D_def]; exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (div_nonneg (le_of_lt (gllRefWeights_pos hp k)) (by norm_num)) (sq_nonneg _)))
  have heach := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).mp
    (le_antisymm hsum_le (Finset.sum_nonneg fun i _ ↦ hterm_nn i))
  funext i k
  have hi := heach i (Finset.mem_univ i); rw [← mul_assoc] at hi
  have havg0 : cellAvg1D p (fun l ↦ (Un1 i l) ^ 2) = 0 :=
    (mul_eq_zero.mp hi).resolve_left (ne_of_gt (mul_pos (inv_pos.mpr (hlam i)) (by norm_num)))
  rw [cellAvg1D_def] at havg0
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
    mul_nonneg (div_nonneg (le_of_lt (gllRefWeights_pos hp l)) (by norm_num))
      (sq_nonneg _)).mp havg0 k (Finset.mem_univ k)
  exact sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hk0).resolve_left (ne_of_gt (div_pos (gllRefWeights_pos hp k) two_pos)))

/-- Uniqueness of solutions to the 1D backward-Euler DGSEM scheme (Section 3.1). -/
theorem isDGSEM1DSolution_unique {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} (hlam : ∀ i, 0 < lam i) {Un Un1 Un1' : Fin Nx → Fin (p + 1) → ℝ}
    (h1 : IsDGSEM1DSolution p lam Un Un1) (h2 : IsDGSEM1DSolution p lam Un Un1') :
    Un1 = Un1' := by
  have hzero := isDGSEM1DSolution_eq_zero_of_zero hp hlam
    (by simpa only [sub_self] using isDGSEM1DSolution_sub h1 h2)
  funext i k; have hk := congrFun (congrFun hzero i) k; simp only [Pi.zero_apply] at hk; linarith

/-- Existence and uniqueness of solutions to the 1D backward-Euler DGSEM scheme (Section 3.1). -/
theorem existsUnique_isDGSEM1DSolution {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} (hlam : ∀ i, 0 < lam i) (Un : Fin Nx → Fin (p + 1) → ℝ) :
    ∃! Un1 : Fin Nx → Fin (p + 1) → ℝ, IsDGSEM1DSolution p lam Un Un1 := by
  let L : (Fin Nx → Fin (p + 1) → ℝ) →ₗ[ℝ] (Fin Nx → Fin (p + 1) → ℝ) :=
    { toFun := fun V i k ↦ (gllRefWeights p k / 2) * V i k +
        lam i * (-∑ l, gllRefWeights p l * gllDiffMatrix p l k * V i l +
          (if k = Fin.last p then V i (Fin.last p) else 0) -
          (if k = 0 then V (i - 1) (Fin.last p) else 0))
      map_add' := fun V W ↦ by
        funext i k; simp only [Pi.add_apply]
        have hs : ∑ l, gllRefWeights p l * gllDiffMatrix p l k * (V i l + W i l) =
            ∑ l, gllRefWeights p l * gllDiffMatrix p l k * V i l +
              ∑ l, gllRefWeights p l * gllDiffMatrix p l k * W i l := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs]; split_ifs <;> ring
      map_smul' := fun c V ↦ by
        funext i k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hs : ∑ l, gllRefWeights p l * gllDiffMatrix p l k * (c * V i l) =
            c * ∑ l, gllRefWeights p l * gllDiffMatrix p l k * V i l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs]; split_ifs <;> ring }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro V hV; refine isDGSEM1DSolution_eq_zero_of_zero hp hlam ?_
    rw [isDGSEM1DSolution_def]; intro i k
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero] using
      congrFun (congrFun hV i) k
  obtain ⟨Un1, hUn1⟩ := LinearMap.injective_iff_surjective.mp hinj
    (fun i k ↦ (gllRefWeights p k / 2) * Un i k)
  have hsol : IsDGSEM1DSolution p lam Un Un1 := by
    rw [isDGSEM1DSolution_def]; exact fun i k ↦ congrFun (congrFun hUn1 i) k
  exact ⟨Un1, hsol, fun Un1' hUn1' ↦ (isDGSEM1DSolution_unique hp hlam hsol hUn1').symm⟩

/-! ### Section 3.3: Positivity implies maximum principle and cell-average linear system -/

/-- Constant states are fixed points of the 1D backward-Euler DGSEM scheme (`th:PP_implies_MP`). -/
theorem isDGSEM1DSolution_const {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    (lam : Fin Nx → ℝ) (c : ℝ) :
    IsDGSEM1DSolution p lam (fun _ _ ↦ c) (fun _ _ ↦ c) := by
  rw [isDGSEM1DSolution_def]; intro i k
  rw [show ∑ l, gllRefWeights p l * gllDiffMatrix p l k * c =
    ((if k = Fin.last p then (1 : ℝ) else 0) - (if k = 0 then 1 else 0)) * c by
      rw [← Finset.sum_mul, sum_weight_mul_gllDiffMatrix hp k]]
  split_ifs <;> ring

/-- Shifting a 1D DGSEM solution down by a constant `c` preserves the scheme. -/
theorem isDGSEM1DSolution_sub_const {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} {Un Un1 : Fin Nx → Fin (p + 1) → ℝ}
    (hsol : IsDGSEM1DSolution p lam Un Un1) (c : ℝ) :
    IsDGSEM1DSolution p lam (fun i k ↦ Un i k - c) (fun i k ↦ Un1 i k - c) :=
  isDGSEM1DSolution_sub hsol (isDGSEM1DSolution_const hp lam c)

/-- Reflecting a 1D DGSEM solution about a constant `c` preserves the scheme. -/
theorem isDGSEM1DSolution_const_sub {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} {Un Un1 : Fin Nx → Fin (p + 1) → ℝ}
    (hsol : IsDGSEM1DSolution p lam Un Un1) (c : ℝ) :
    IsDGSEM1DSolution p lam (fun i k ↦ c - Un i k) (fun i k ↦ c - Un1 i k) :=
  isDGSEM1DSolution_sub (isDGSEM1DSolution_const hp lam c) hsol

/-- Lemma `th:PP_implies_MP` (full-DOF version): positivity preservation implies the discrete
maximum principle on all nodal values. -/
theorem positivity_implies_mp_1D {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ}
    (hPP : ∀ Un Un1, IsDGSEM1DSolution p lam Un Un1 → (∀ i k, 0 ≤ Un i k) → ∀ i k, 0 ≤ Un1 i k)
    {Un Un1 : Fin Nx → Fin (p + 1) → ℝ} (hsol : IsDGSEM1DSolution p lam Un Un1)
    {m M : ℝ} (hU : ∀ i k, Un i k ∈ Set.Icc m M) (i : Fin Nx) (k : Fin (p + 1)) :
    Un1 i k ∈ Set.Icc m M := by
  have hlo := hPP _ _ (isDGSEM1DSolution_sub_const hp hsol m)
    (fun j l ↦ sub_nonneg.mpr (hU j l).1) i k
  have hhi := hPP _ _ (isDGSEM1DSolution_const_sub hp hsol M)
    (fun j l ↦ sub_nonneg.mpr (hU j l).2) i k
  exact ⟨by linarith, by linarith⟩

/-- Lemma `th:PP_implies_MP` (cell-average version): positivity preservation of the cell average
implies the discrete maximum principle for the cell average. -/
theorem positivity_implies_mp_1D_cellAvg {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ}
    (hPP : ∀ Un Un1, IsDGSEM1DSolution p lam Un Un1 →
      (∀ i k, 0 ≤ Un i k) → ∀ i, 0 ≤ cellAvg1D p (Un1 i))
    {Un Un1 : Fin Nx → Fin (p + 1) → ℝ} (hsol : IsDGSEM1DSolution p lam Un Un1)
    {m M : ℝ} (hU : ∀ i k, Un i k ∈ Set.Icc m M) (i : Fin Nx) :
    cellAvg1D p (Un1 i) ∈ Set.Icc m M := by
  have hlo := hPP _ _ (isDGSEM1DSolution_sub_const hp hsol m)
    (fun j l ↦ sub_nonneg.mpr (hU j l).1) i
  have hhi := hPP _ _ (isDGSEM1DSolution_const_sub hp hsol M)
    (fun j l ↦ sub_nonneg.mpr (hU j l).2) i
  rw [cellAvg1D_sub, cellAvg1D_const hp] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Resolvent elimination for the periodic 1D DGSEM scheme (Section 3.3). -/
theorem calD_elimination_1D {Nx : ℕ} [NeZero Nx] {p : ℕ} {lam : Fin Nx → ℝ}
    {Un Un1 : Fin Nx → Fin (p + 1) → ℝ} (hsol : IsDGSEM1DSolution p lam Un Un1)
    (i : Fin Nx) (k : Fin (p + 1)) :
    (gllRefWeights p k / 2) * Un1 i k =
      ∑ l : Fin (p + 1), (gllRefWeights p l / 2) * calDMatrix p (lam i) k l * Un i l -
        lam i * (calDMatrix p (lam i) k (Fin.last p) * Un1 i (Fin.last p) -
          calDMatrix p (lam i) k 0 * Un1 (i - 1) (Fin.last p)) :=
  calD_elimination_cell ((isDGSEM1DSolution_def ..).mp hsol i) k

/-- Boundary value elimination formula `σ_i^p U_i^{p, n+1} = ξ_i^{p, n} + 2 calD^i_{p, 0}
(⟨u^{n+1}⟩_i - ⟨u^n⟩_i)` (Section 3.3). -/
theorem sigma_mul_last_eq {Nx : ℕ} [NeZero Nx] {p : ℕ} {lam : Fin Nx → ℝ}
    {Un Un1 : Fin Nx → Fin (p + 1) → ℝ} (hsol : IsDGSEM1DSolution p lam Un Un1) (i : Fin Nx) :
    sigmaCoeff p (lam i) * Un1 i (Fin.last p) =
      xiCoeff p (lam i) (Un i) +
        2 * calDMatrix p (lam i) (Fin.last p) 0 * (cellAvg1D p (Un1 i) - cellAvg1D p (Un i)) :=
  sigma_mul_last_eq_cell ((isDGSEM1DSolution_def ..).mp hsol i)

private theorem xiCoeff_sub_two_calD_cellAvg1D (p : ℕ) (lam : ℝ) (U : Fin (p + 1) → ℝ) :
    xiCoeff p lam U - 2 * calDMatrix p lam (Fin.last p) 0 * cellAvg1D p U =
      ∑ k : Fin (p + 1), (gllRefWeights p k / 2) *
        (2 * (calDMatrix p lam (Fin.last p) k - calDMatrix p lam (Fin.last p) 0)) * U k := by
  rw [xiCoeff_def, cellAvg1D_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem cellAvg1D_two_cell_rel {p : ℕ} {lamI lamP : ℝ} {UI U1I UP U1P : Fin (p + 1) → ℝ}
    (hσI : sigmaCoeff p lamI ≠ 0) (hσP : sigmaCoeff p lamP ≠ 0)
    (havg : cellAvg1D p U1I + lamI * (U1I (Fin.last p) - U1P (Fin.last p)) = cellAvg1D p UI)
    (hsigI : sigmaCoeff p lamI * U1I (Fin.last p) =
      xiCoeff p lamI UI + 2 * calDMatrix p lamI (Fin.last p) 0 * (cellAvg1D p U1I - cellAvg1D p UI))
    (hsigP : sigmaCoeff p lamP * U1P (Fin.last p) = xiCoeff p lamP UP +
      2 * calDMatrix p lamP (Fin.last p) 0 * (cellAvg1D p U1P - cellAvg1D p UP)) :
    (1 + 2 * lamI * (calDMatrix p lamI (Fin.last p) 0 / sigmaCoeff p lamI)) * cellAvg1D p U1I -
      2 * lamI * (calDMatrix p lamP (Fin.last p) 0 / sigmaCoeff p lamP) * cellAvg1D p U1P =
      ∑ k, (gllRefWeights p k / 2) *
        ((1 - 2 * lamI * (calDMatrix p lamI (Fin.last p) k - calDMatrix p lamI (Fin.last p) 0) /
            sigmaCoeff p lamI) * UI k +
          (2 * lamI * (calDMatrix p lamP (Fin.last p) k - calDMatrix p lamP (Fin.last p) 0) /
            sigmaCoeff p lamP) * UP k) := by
  have hlastI : U1I (Fin.last p) = (xiCoeff p lamI UI + 2 * calDMatrix p lamI (Fin.last p) 0 *
      (cellAvg1D p U1I - cellAvg1D p UI)) / sigmaCoeff p lamI :=
    eq_div_of_mul_eq hσI (by rw [mul_comm]; exact hsigI)
  have hlastP : U1P (Fin.last p) = (xiCoeff p lamP UP + 2 * calDMatrix p lamP (Fin.last p) 0 *
      (cellAvg1D p U1P - cellAvg1D p UP)) / sigmaCoeff p lamP :=
    eq_div_of_mul_eq hσP (by rw [mul_comm]; exact hsigP)
  have hmid :
      (1 + 2 * lamI * (calDMatrix p lamI (Fin.last p) 0 / sigmaCoeff p lamI)) * cellAvg1D p U1I -
        2 * lamI * (calDMatrix p lamP (Fin.last p) 0 / sigmaCoeff p lamP) * cellAvg1D p U1P =
        cellAvg1D p UI - lamI * ((xiCoeff p lamI UI -
            2 * calDMatrix p lamI (Fin.last p) 0 * cellAvg1D p UI) / sigmaCoeff p lamI) +
          lamI * ((xiCoeff p lamP UP -
            2 * calDMatrix p lamP (Fin.last p) 0 * cellAvg1D p UP) / sigmaCoeff p lamP) := by
    rw [hlastI, hlastP] at havg; field_simp [hσI, hσP] at havg ⊢; linarith
  rw [hmid, xiCoeff_sub_two_calD_cellAvg1D, xiCoeff_sub_two_calD_cellAvg1D, cellAvg1D_def,
    Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem mpp_self_coeff_nonneg {p : ℕ} {lam : ℝ} (hmpp : SatisfiesMPPCond p lam)
    (k : Fin (p + 1)) :
    0 ≤ 1 - 2 * lam * (calDMatrix p lam (Fin.last p) k - calDMatrix p lam (Fin.last p) 0) /
      sigmaCoeff p lam := by
  obtain ⟨hσ, _, h1, _⟩ := (satisfiesMPPCond_def p lam).mp hmpp
  have hne : sigmaCoeff p lam ≠ 0 := ne_of_gt hσ
  have hnum : 1 - 2 * lam * (calDMatrix p lam (Fin.last p) k - calDMatrix p lam (Fin.last p) 0) /
        sigmaCoeff p lam = (gllRefWeights p (Fin.last p) + 2 * lam *
        (calDMatrix p lam (Fin.last p) (Fin.last p) - calDMatrix p lam (Fin.last p) k)) /
        sigmaCoeff p lam := by rw [sigmaCoeff_def] at hne ⊢; field_simp [hne]; ring
  rw [hnum]; exact div_nonneg (h1 k) (le_of_lt hσ)

private theorem cellAvg1D_two_cell_rhs_nonneg {p : ℕ} (hp : 1 ≤ p) {lamI lamP : ℝ}
    (hlamI : 0 < lamI) (hmppI : SatisfiesMPPCond p lamI) (hmppP : SatisfiesMPPCond p lamP)
    {UI UP : Fin (p + 1) → ℝ} (hUI : ∀ k, 0 ≤ UI k) (hUP : ∀ k, 0 ≤ UP k) :
    0 ≤ ∑ k, (gllRefWeights p k / 2) *
      ((1 - 2 * lamI * (calDMatrix p lamI (Fin.last p) k - calDMatrix p lamI (Fin.last p) 0) /
          sigmaCoeff p lamI) * UI k +
        (2 * lamI * (calDMatrix p lamP (Fin.last p) k - calDMatrix p lamP (Fin.last p) 0) /
          sigmaCoeff p lamP) * UP k) := by
  obtain ⟨hσP, _, _, h2P⟩ := (satisfiesMPPCond_def p lamP).mp hmppP
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (div_nonneg (le_of_lt (gllRefWeights_pos hp k)) (by norm_num))
      (add_nonneg (mul_nonneg (mpp_self_coeff_nonneg hmppI k) (hUI k))
        (mul_nonneg (div_nonneg (mul_nonneg (by linarith) (h2P k)) (le_of_lt hσP)) (hUP k)))

/-- Linear relation for the 1D cell-averaged solution (`eq:lin_cell_average_relation`). -/
theorem cellAvg1D_linear_system {Nx : ℕ} [NeZero Nx] {p : ℕ} {lam : Fin Nx → ℝ}
    (hsigma : ∀ i, sigmaCoeff p (lam i) ≠ 0)
    {Un Un1 : Fin Nx → Fin (p + 1) → ℝ} (hsol : IsDGSEM1DSolution p lam Un Un1) (i : Fin Nx) :
    (1 + 2 * lam i * (calDMatrix p (lam i) (Fin.last p) 0 / sigmaCoeff p (lam i))) *
        cellAvg1D p (Un1 i) -
      2 * lam i * (calDMatrix p (lam (i - 1)) (Fin.last p) 0 / sigmaCoeff p (lam (i - 1))) *
        cellAvg1D p (Un1 (i - 1)) =
      ∑ k : Fin (p + 1), (gllRefWeights p k / 2) *
        ((1 - 2 * lam i *
            (calDMatrix p (lam i) (Fin.last p) k - calDMatrix p (lam i) (Fin.last p) 0) /
              sigmaCoeff p (lam i)) * Un i k +
          (2 * lam i *
            (calDMatrix p (lam (i - 1)) (Fin.last p) k -
              calDMatrix p (lam (i - 1)) (Fin.last p) 0) /
              sigmaCoeff p (lam (i - 1))) * Un (i - 1) k) :=
  cellAvg1D_two_cell_rel (hsigma i) (hsigma (i - 1))
    (cellAvg1D_eq_of_isDGSEM1DSolution hsol i)
    (sigma_mul_last_eq hsol i) (sigma_mul_last_eq hsol (i - 1))

/-- The `Nx × Nx` cell-average linear system matrix `A` from `eq:lin_cell_average_relation`. -/
noncomputable def cellAvgMatrix1D {Nx : ℕ} [NeZero Nx] (p : ℕ) (lam : Fin Nx → ℝ) :
    Matrix (Fin Nx) (Fin Nx) ℝ :=
  Matrix.of fun i j ↦
    (if j = i then 1 + 2 * lam i * (calDMatrix p (lam i) (Fin.last p) 0 / sigmaCoeff p (lam i))
      else 0) -
    (if j = i - 1 then
      2 * lam i * (calDMatrix p (lam (i - 1)) (Fin.last p) 0 / sigmaCoeff p (lam (i - 1))) else 0)

theorem cellAvgMatrix1D_def {Nx : ℕ} [NeZero Nx] (p : ℕ) (lam : Fin Nx → ℝ) :
    cellAvgMatrix1D p lam = Matrix.of fun i j ↦
      (if j = i then 1 + 2 * lam i * (calDMatrix p (lam i) (Fin.last p) 0 / sigmaCoeff p (lam i))
        else 0) -
      (if j = i - 1 then
        2 * lam i * (calDMatrix p (lam (i - 1)) (Fin.last p) 0 / sigmaCoeff p (lam (i - 1)))
      else 0) := by rfl

@[simp]
theorem cellAvgMatrix1D_apply {Nx : ℕ} [NeZero Nx] (p : ℕ) (lam : Fin Nx → ℝ) (i j : Fin Nx) :
    cellAvgMatrix1D p lam i j =
      (if j = i then 1 + 2 * lam i * (calDMatrix p (lam i) (Fin.last p) 0 / sigmaCoeff p (lam i))
        else 0) -
      (if j = i - 1 then
        2 * lam i * (calDMatrix p (lam (i - 1)) (Fin.last p) 0 / sigmaCoeff p (lam (i - 1)))
      else 0) := by rfl

/-- Matrix-vector action of `cellAvgMatrix1D` recovers the LHS of `eq:lin_cell_average_relation`.
-/
theorem cellAvgMatrix1D_mulVec {Nx : ℕ} [NeZero Nx] (p : ℕ) (lam : Fin Nx → ℝ)
    (v : Fin Nx → ℝ) (i : Fin Nx) :
    (cellAvgMatrix1D p lam *ᵥ v) i =
      (1 + 2 * lam i * (calDMatrix p (lam i) (Fin.last p) 0 / sigmaCoeff p (lam i))) * v i -
        2 * lam i * (calDMatrix p (lam (i - 1)) (Fin.last p) 0 / sigmaCoeff p (lam (i - 1))) *
          v (i - 1) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [cellAvgMatrix1D_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Under `λ_i > 0`, `σ_i^p > 0`, and `calD^i_{p, 0} ≥ 0`, `cellAvgMatrix1D p lam` is a
nonsingular M-matrix (Section 3.3, Theorem `th:M-matrix2`). -/
theorem cellAvg1D_matrix_isNonsingularMMatrix {Nx : ℕ} [NeZero Nx] {p : ℕ}
    {lam : Fin Nx → ℝ} (hlam : ∀ i, 0 < lam i) (hsigma : ∀ i, 0 < sigmaCoeff p (lam i))
    (hD0 : ∀ i, 0 ≤ calDMatrix p (lam i) (Fin.last p) 0) :
    (cellAvgMatrix1D p lam).IsNonsingularMMatrix := by
  let c : Fin Nx → ℝ := fun j ↦ calDMatrix p (lam j) (Fin.last p) 0 / sigmaCoeff p (lam j)
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ div_nonneg (hD0 j) (le_of_lt (hsigma j))
  have hZ : (cellAvgMatrix1D p lam).IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    rw [cellAvgMatrix1D_apply, ite_eq_right_iff.mpr (fun h ↦ (hij h.symm).elim), zero_sub]
    split_ifs
    · linarith [mul_nonneg (by linarith [hlam i] : 0 ≤ 2 * lam i) (hc_nn (i - 1))]
    · norm_num
  rw [isNonsingularMMatrix_iff_semi_positive hZ]
  by_cases hpos : ∀ j : Fin Nx, 0 < c j
  · refine ⟨fun i ↦ ∏ j ∈ Finset.univ.erase i, c j,
      fun i ↦ Finset.prod_pos fun j _ ↦ hpos j, fun i ↦ ?_⟩
    rw [cellAvgMatrix1D_mulVec]
    have hprod : c i * (∏ j ∈ Finset.univ.erase i, c j) =
        c (i - 1) * (∏ j ∈ Finset.univ.erase (i - 1), c j) := by
      rw [Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i),
        Finset.mul_prod_erase Finset.univ c (Finset.mem_univ (i - 1))]
    change 0 < (1 + 2 * lam i * c i) * (∏ j ∈ Finset.univ.erase i, c j) -
      2 * lam i * c (i - 1) * (∏ j ∈ Finset.univ.erase (i - 1), c j)
    have hval : (1 + 2 * lam i * c i) * (∏ j ∈ Finset.univ.erase i, c j) -
          2 * lam i * c (i - 1) * (∏ j ∈ Finset.univ.erase (i - 1), c j) =
        ∏ j ∈ Finset.univ.erase i, c j := by
      calc _ = (∏ j ∈ Finset.univ.erase i, c j) + 2 * lam i *
            (c i * (∏ j ∈ Finset.univ.erase i, c j) -
              c (i - 1) * (∏ j ∈ Finset.univ.erase (i - 1), c j)) := by ring
        _ = ∏ j ∈ Finset.univ.erase i, c j := by rw [hprod, sub_self, mul_zero, add_zero]
    rw [hval]; exact Finset.prod_pos fun j _ ↦ hpos j
  · push Not at hpos; obtain ⟨j0, hj0⟩ := hpos
    have hcj0 : c j0 = 0 := le_antisymm hj0 (hc_nn j0)
    let M : ℝ := 1 + ∑ k : Fin Nx, 2 * lam k * c (k - 1)
    have hM_ge : 1 ≤ M := by
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
        mul_nonneg (by linarith [hlam k] : 0 ≤ 2 * lam k) (hc_nn (k - 1))]
    have hM_pos : 0 < M := by linarith
    let x : Fin Nx → ℝ := fun i ↦ M ^ (i - (j0 + 1)).val
    refine ⟨x, fun i ↦ pow_pos hM_pos _, fun i ↦ ?_⟩
    rw [cellAvgMatrix1D_mulVec]
    change 0 < (1 + 2 * lam i * c i) * x i - 2 * lam i * c (i - 1) * x (i - 1)
    by_cases hi : i = j0 + 1
    · rw [show i - 1 = j0 by rw [hi]; abel, hcj0, mul_zero, zero_mul, sub_zero]
      exact mul_pos (by linarith [mul_nonneg (by linarith [hlam i] : 0 ≤ 2 * lam i) (hc_nn i)])
        (pow_pos hM_pos _)
    · have hu_ne : i - (j0 + 1) ≠ 0 := sub_ne_zero.mpr hi
      have hNx_ge2 : 2 ≤ Nx := by
        by_contra hlt; have hNx1 : Nx = 1 := by have := NeZero.ne Nx; omega
        exact hu_ne (Fin.ext (by have := (i - (j0 + 1)).isLt; omega))
      have hval_sub : ((i - 1) - (j0 + 1)).val + 1 = (i - (j0 + 1)).val := by
        rw [show (i - 1) - (j0 + 1) = (i - (j0 + 1)) - 1 by abel]
        set u : Fin Nx := i - (j0 + 1)
        have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h0 ↦ hu_ne (Fin.ext h0))
        have hu_lt : u.val < Nx := u.isLt
        have h1_val : (1 : Fin Nx).val = 1 := by
          change 1 % Nx = 1; exact Nat.mod_eq_of_lt (by omega)
        have hsub : (u - 1).val = u.val - 1 := by
          change (Nx - (1 : Fin Nx).val + u.val) % Nx = u.val - 1
          rw [h1_val, show Nx - 1 + u.val = Nx + (u.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      have hx_rel : x i = M * x (i - 1) := by simp only [x, ← hval_sub, pow_succ']
      have hbound : 2 * lam i * c (i - 1) < M := by
        linarith [Finset.single_le_sum (f := fun k ↦ 2 * lam k * c (k - 1))
          (fun k _ ↦ mul_nonneg (by linarith [hlam k]) (hc_nn (k - 1))) (Finset.mem_univ i)]
      rw [hx_rel]
      have hfac : 0 < (1 + 2 * lam i * c i) * M - 2 * lam i * c (i - 1) := by
        linarith [mul_nonneg (mul_nonneg (by linarith [hlam i] : 0 ≤ 2 * lam i) (hc_nn i))
          (le_of_lt hM_pos)]
      linarith [mul_pos hfac (pow_pos hM_pos ((i - 1) - (j0 + 1)).val)]

/-! ### Existence of `λ_min(p)`, Theorem `th:MP_preservation_CFL`, and Table 1 exact bounds -/

private theorem natDegree_iterate_derivative_le (q : ℝ[X]) (n : ℕ) :
    (Polynomial.derivative^[n] q).natDegree ≤ q.natDegree - n := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih q.derivative; have h2 := Polynomial.natDegree_derivative_le q; omega

private theorem eval_of_natDegree_le_one {q : ℝ[X]} (hq : q.natDegree ≤ 1) (x : ℝ) :
    q.eval x = q.coeff 0 + q.coeff 1 * x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [mul_comm]

private theorem derivative_eval_of_natDegree_le_one {q : ℝ[X]} (hq : q.natDegree ≤ 1) (x : ℝ) :
    q.derivative.eval x = q.coeff 1 := by
  have hd0 : q.derivative.natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_derivative_le q).trans (by omega))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval_C, Polynomial.coeff_derivative]
  simp

/-- Penultimate-derivative difference identity from Lemma `th:lemme_lambda_min`:
`D^{(p-1)}_{p, p} - D^{(p-1)}_{k, p} = (1 - ξ_k) D^{(p)}_{p, p}`. -/
theorem genDiffMatrix_penult_sub_eq {p : ℕ} (hp : 1 ≤ p) (k : Fin (p + 1)) :
    genDiffMatrix p (p - 1) (Fin.last p) (Fin.last p) - genDiffMatrix p (p - 1) k (Fin.last p) =
      (1 - gllRefNodes p k) * genDiffMatrix p p (Fin.last p) (Fin.last p) := by
  set q : ℝ[X] := Polynomial.derivative^[p - 1] (lagrangePoly p (Fin.last p))
  have hq : q.natDegree ≤ 1 := (natDegree_iterate_derivative_le _ _).trans
    (by have := lagrangePoly_natDegree_le (p := p) (Fin.last p); omega)
  have hderiv : q.derivative = Polynomial.derivative^[p] (lagrangePoly p (Fin.last p)) := by
    rw [show q.derivative = Polynomial.derivative^[p - 1 + 1] (lagrangePoly p (Fin.last p)) from
      (Function.iterate_succ_apply' Polynomial.derivative (p - 1) _).symm, Nat.sub_add_cancel hp]
  rw [genDiffMatrix_apply, genDiffMatrix_apply, genDiffMatrix_apply, ← hderiv,
    gllRefNodes_last hp, eval_of_natDegree_le_one hq 1,
    eval_of_natDegree_le_one hq (gllRefNodes p k), derivative_eval_of_natDegree_le_one hq 1]
  ring

/-- Companion penultimate-derivative difference identity:
`D^{(p-1)}_{k, p} - D^{(p-1)}_{0, p} = (1 + ξ_k) D^{(p)}_{p, p}`. -/
theorem genDiffMatrix_penult_sub_zero_eq {p : ℕ} (hp : 1 ≤ p) (k : Fin (p + 1)) :
    genDiffMatrix p (p - 1) k (Fin.last p) - genDiffMatrix p (p - 1) 0 (Fin.last p) =
      (1 + gllRefNodes p k) * genDiffMatrix p p (Fin.last p) (Fin.last p) := by
  set q : ℝ[X] := Polynomial.derivative^[p - 1] (lagrangePoly p (Fin.last p))
  have hq : q.natDegree ≤ 1 := (natDegree_iterate_derivative_le _ _).trans
    (by have := lagrangePoly_natDegree_le (p := p) (Fin.last p); omega)
  have hderiv : q.derivative = Polynomial.derivative^[p] (lagrangePoly p (Fin.last p)) := by
    rw [show q.derivative = Polynomial.derivative^[p - 1 + 1] (lagrangePoly p (Fin.last p)) from
      (Function.iterate_succ_apply' Polynomial.derivative (p - 1) _).symm, Nat.sub_add_cancel hp]
  rw [genDiffMatrix_apply, genDiffMatrix_apply, genDiffMatrix_apply, ← hderiv,
    gllRefNodes_zero p, gllRefNodes_last hp, eval_of_natDegree_le_one hq (gllRefNodes p k),
    eval_of_natDegree_le_one hq (-1), derivative_eval_of_natDegree_le_one hq 1]
  ring

private theorem poly_sum_pos_of_large {d : ℕ} (c : ℕ → ℝ) (hlead : 0 < c d) :
    ∃ x0 : ℝ, 0 ≤ x0 ∧ ∀ x : ℝ, x0 < x → 0 < ∑ m ∈ Finset.range (d + 1), x ^ m * c m := by
  cases d with
  | zero => exact ⟨0, le_refl 0, fun _ _ ↦ by simpa using hlead⟩
  | succ d =>
    refine ⟨max 1 (∑ m ∈ Finset.range (d + 1), |c m| / c (d + 1)),
      le_trans zero_le_one (le_max_left _ _), fun x hx ↦ ?_⟩
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hx0 : 0 < x := by linarith
    have hsum_abs : ∑ m ∈ Finset.range (d + 1), |c m| < x * c (d + 1) := by
      have hlt := lt_of_le_of_lt (le_max_right _ _) hx
      rwa [← Finset.sum_div, div_lt_iff₀ hlead] at hlt
    have hlower : -(∑ m ∈ Finset.range (d + 1), x ^ m * c m) ≤
        x ^ d * ∑ m ∈ Finset.range (d + 1), |c m| := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hpow := pow_le_pow_right₀ (le_of_lt hx1) (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
      have h1 : -(x ^ m * c m) ≤ x ^ m * |c m| := by
        linarith [mul_le_mul_of_nonneg_left (neg_le_abs (c m)) (pow_nonneg (le_of_lt hx0) m)]
      exact h1.trans (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
    have hstrict := mul_lt_mul_of_pos_left hsum_abs (pow_pos hx0 d)
    rw [← mul_assoc, ← pow_succ] at hstrict; rw [Finset.sum_range_succ]; linarith

private theorem calD_sub_eq_range_pred {p : ℕ} (hp : 1 ≤ p) (lam : ℝ) (a b : Fin (p + 1)) :
    calDMatrix p lam (Fin.last p) a - calDMatrix p lam (Fin.last p) b =
      ∑ m ∈ Finset.range ((p - 1) + 1),
        (2 * lam) ^ m * (genDiffMatrix p m a (Fin.last p) - genDiffMatrix p m b (Fin.last p)) := by
  rw [calDMatrix_apply, calDMatrix_apply, ← Finset.sum_sub_distrib, Finset.sum_range_succ,
    Nat.sub_add_cancel hp, genDiffMatrix_top_const_col p a b (Fin.last p), sub_self, add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Lemma `th:lemme_lambda_min`: for every `p ≥ 1`, there exists `λ_min ≥ 0` such that
`SatisfiesStrictMPPCond p λ` holds for all `λ > λ_min`. -/
theorem exists_lambda_min_mpp {p : ℕ} (hp : 1 ≤ p) :
    ∃ lamMin : ℝ, 0 ≤ lamMin ∧ ∀ lam : ℝ, lamMin < lam → SatisfiesStrictMPPCond p lam := by
  obtain ⟨x0, hx0_nn, hx0⟩ := poly_sum_pos_of_large
    (fun m ↦ genDiffMatrix p m 0 (Fin.last p)) (genDiffMatrix_top_last_pos hp 0)
  have hDsub_last : ∀ k : Fin (p + 1), ∃ x1 : ℝ, 0 ≤ x1 ∧ ∀ lam : ℝ, x1 < 2 * lam →
      0 ≤ gllRefWeights p (Fin.last p) + 2 * lam *
        (calDMatrix p lam (Fin.last p) (Fin.last p) - calDMatrix p lam (Fin.last p) k) ∧
      (k ≠ Fin.last p →
        0 < calDMatrix p lam (Fin.last p) (Fin.last p) - calDMatrix p lam (Fin.last p) k) := by
    intro k
    by_cases hkp : k = Fin.last p
    · subst hkp
      refine ⟨0, le_refl 0, fun _ _ ↦ ⟨?_, fun h ↦ (h rfl).elim⟩⟩
      simpa only [sub_self, mul_zero, add_zero] using le_of_lt (gllRefWeights_pos hp (Fin.last p))
    · have hξ : gllRefNodes p k < 1 := by
        rw [← gllRefNodes_last hp]
        exact strictMono_gllRefNodes hp (lt_of_le_of_ne (Fin.le_last k) hkp)
      have hlead : 0 < genDiffMatrix p (p - 1) (Fin.last p) (Fin.last p) -
          genDiffMatrix p (p - 1) k (Fin.last p) := by
        rw [genDiffMatrix_penult_sub_eq hp k]
        exact mul_pos (sub_pos.mpr hξ) (genDiffMatrix_top_last_pos hp (Fin.last p))
      obtain ⟨x1, hx1_nn, hx1⟩ := poly_sum_pos_of_large
        (fun m ↦ genDiffMatrix p m (Fin.last p) (Fin.last p) - genDiffMatrix p m k (Fin.last p))
        hlead
      refine ⟨x1, hx1_nn, fun lam hlam ↦ ?_⟩
      have hpos :
          0 < calDMatrix p lam (Fin.last p) (Fin.last p) - calDMatrix p lam (Fin.last p) k := by
        rw [calD_sub_eq_range_pred hp]; exact hx1 (2 * lam) hlam
      have hprod := mul_pos (lt_of_le_of_lt hx1_nn hlam) hpos
      exact ⟨by linarith [gllRefWeights_pos hp (Fin.last p)], fun _ ↦ hpos⟩
  have hDsub_zero : ∀ k : Fin (p + 1), ∃ x2 : ℝ, 0 ≤ x2 ∧ ∀ lam : ℝ, x2 < 2 * lam →
      0 ≤ calDMatrix p lam (Fin.last p) k - calDMatrix p lam (Fin.last p) 0 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨0, le_refl 0, fun _ _ ↦ by simp⟩
    · have hξ : -1 < gllRefNodes p k := by
        rw [← gllRefNodes_zero p]; exact strictMono_gllRefNodes hp (Fin.pos_of_ne_zero hk0)
      have hlead : 0 < genDiffMatrix p (p - 1) k (Fin.last p) -
          genDiffMatrix p (p - 1) 0 (Fin.last p) := by
        rw [genDiffMatrix_penult_sub_zero_eq hp k]
        exact mul_pos (by linarith) (genDiffMatrix_top_last_pos hp (Fin.last p))
      obtain ⟨x2, hx2_nn, hx2⟩ := poly_sum_pos_of_large
        (fun m ↦ genDiffMatrix p m k (Fin.last p) - genDiffMatrix p m 0 (Fin.last p)) hlead
      exact ⟨x2, hx2_nn, fun lam hlam ↦ by
        rw [calD_sub_eq_range_pred hp]; exact le_of_lt (hx2 (2 * lam) hlam)⟩
  choose x1 _ hx1 using hDsub_last; choose x2 _ hx2 using hDsub_zero
  let X : ℝ := max x0 (max (Finset.univ.sup' Finset.univ_nonempty x1)
    (Finset.univ.sup' Finset.univ_nonempty x2))
  have hX_nn : 0 ≤ X := le_trans hx0_nn (le_max_left _ _)
  refine ⟨X / 2, div_nonneg hX_nn (by norm_num), fun lam hlam ↦ ?_⟩
  have h2lam : X < 2 * lam := by linarith
  have hD0_pos : 0 < calDMatrix p lam (Fin.last p) 0 := by
    rw [calDMatrix_apply]; exact hx0 (2 * lam) (lt_of_le_of_lt (le_max_left _ _) h2lam)
  have h1 : ∀ k, x1 k < 2 * lam := fun k ↦
    lt_of_le_of_lt
      ((Finset.le_sup' x1 (Finset.mem_univ k)).trans ((le_max_left _ _).trans (le_max_right _ _)))
      h2lam
  have h2 : ∀ k, x2 k < 2 * lam := fun k ↦
    lt_of_le_of_lt
      ((Finset.le_sup' x2 (Finset.mem_univ k)).trans ((le_max_right _ _).trans (le_max_right _ _)))
      h2lam
  have h0_ne_last : (0 : Fin (p + 1)) ≠ Fin.last p := fun heq ↦ by
    have hval := congrArg Fin.val heq; simp only [Fin.val_zero, Fin.val_last] at hval; omega
  rw [satisfiesStrictMPPCond_def, satisfiesMPPCond_def]
  refine ⟨⟨?_, le_of_lt hD0_pos, fun k ↦ (hx1 k lam (h1 k)).1, fun k ↦ hx2 k lam (h2 k)⟩, hD0_pos⟩
  rw [sigmaCoeff_def]
  linarith [gllRefWeights_pos hp (Fin.last p),
    mul_pos (lt_of_le_of_lt hX_nn h2lam) ((hx1 0 lam (h1 0)).2 h0_ne_last)]

/-- Positivity preservation of the 1D cell-averaged solution under `SatisfiesMPPCond`. -/
theorem dgsem1D_cellAvg_nonneg {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} (hlam : ∀ i, 0 < lam i) (hmpp : ∀ i, SatisfiesMPPCond p (lam i))
    {Un Un1 : Fin Nx → Fin (p + 1) → ℝ} (hsol : IsDGSEM1DSolution p lam Un Un1)
    (hU : ∀ i k, 0 ≤ Un i k) (i : Fin Nx) : 0 ≤ cellAvg1D p (Un1 i) := by
  have hM : (cellAvgMatrix1D p lam).IsNonsingularMMatrix :=
    cellAvg1D_matrix_isNonsingularMMatrix hlam
      (fun j ↦ ((satisfiesMPPCond_def p (lam j)).mp (hmpp j)).1)
      (fun j ↦ ((satisfiesMPPCond_def p (lam j)).mp (hmpp j)).2.1)
  have hmul_nn : 0 ≤ cellAvgMatrix1D p lam *ᵥ (fun j ↦ cellAvg1D p (Un1 j)) := fun j ↦ by
    rw [cellAvgMatrix1D_mulVec, cellAvg1D_linear_system
      (fun r ↦ ne_of_gt ((satisfiesMPPCond_def p (lam r)).mp (hmpp r)).1) hsol j]
    exact cellAvg1D_two_cell_rhs_nonneg hp (hlam j) (hmpp j) (hmpp (j - 1)) (hU j) (hU (j - 1))
  exact hM.vec_nonneg_of_mulVec_nonneg hmul_nn i

/-- Theorem `th:MP_preservation_CFL`: under `λ_i > 0` and `SatisfiesMPPCond p (λ_i)`, the 1D
backward-Euler DGSEM scheme preserves the discrete maximum principle for cell averages. -/
theorem dgsem1D_cellAvg_mp {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} (hlam : ∀ i, 0 < lam i) (hmpp : ∀ i, SatisfiesMPPCond p (lam i))
    {Un Un1 : Fin Nx → Fin (p + 1) → ℝ} (hsol : IsDGSEM1DSolution p lam Un Un1)
    {m M : ℝ} (hU : ∀ i k, Un i k ∈ Set.Icc m M) (i : Fin Nx) :
    cellAvg1D p (Un1 i) ∈ Set.Icc m M :=
  positivity_implies_mp_1D_cellAvg hp
    (fun _ _ hs hnn j ↦ dgsem1D_cellAvg_nonneg hp hlam hmpp hs hnn j) hsol hU i

/-- Combined form of Lemma `th:lemme_lambda_min` and Theorem `th:MP_preservation_CFL`. -/
theorem exists_lambda_min_dgsem1D_cellAvg_mp {p : ℕ} (hp : 1 ≤ p) :
    ∃ lamMin : ℝ, 0 ≤ lamMin ∧
      ∀ {Nx : ℕ} [NeZero Nx] (lam : Fin Nx → ℝ) (Un Un1 : Fin Nx → Fin (p + 1) → ℝ) (m M : ℝ),
        (∀ i, lamMin < lam i) → IsDGSEM1DSolution p lam Un Un1 →
        (∀ i k, Un i k ∈ Set.Icc m M) → ∀ i, cellAvg1D p (Un1 i) ∈ Set.Icc m M := by
  obtain ⟨lamMin, hmin_nn, hmin⟩ := exists_lambda_min_mpp hp
  exact ⟨lamMin, hmin_nn, fun lam Un Un1 m M hlam hsol hU i ↦
    dgsem1D_cellAvg_mp hp (fun j ↦ lt_of_le_of_lt hmin_nn (hlam j))
      (fun j ↦ ((satisfiesStrictMPPCond_def p (lam j)).mp (hmin (lam j) (hlam j))).1) hsol hU i⟩

/-! ### Table 1 exact bounds (`tab:lower_bounds_CFL`) for `p = 1` and `p = 2` -/

private theorem integral_poly_deriv_ref (q : ℝ[X]) :
    ∫ ξ in (-1 : ℝ)..1, q.derivative.eval ξ = q.eval 1 - q.eval (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ q.hasDerivAt x)
    ((continuous_iff_continuousAt.mpr fun x ↦
      (q.derivative.hasDerivAt x).continuousAt).intervalIntegrable _ _)

private theorem integral_X_ref : ∫ ξ in (-1 : ℝ)..1, (Polynomial.X : ℝ[X]).eval ξ = 0 := by
  have hd : (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2).derivative = Polynomial.X := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      Polynomial.derivative_X, mul_one, ← mul_assoc, ← Polynomial.C_mul]
    norm_num
  rw [← hd, integral_poly_deriv_ref]; simp

private theorem integral_X_sq_ref :
    ∫ ξ in (-1 : ℝ)..1, (Polynomial.X ^ 2 : ℝ[X]).eval ξ = 2 / 3 := by
  have hd : (Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3).derivative = Polynomial.X ^ 2 := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, Polynomial.derivative_X,
      mul_one, ← mul_assoc, ← Polynomial.C_mul]
    norm_num
  rw [← hd, integral_poly_deriv_ref]; simp; norm_num

/-- Table 1 (`p = 1`): `λ_min(1) = 0`, so `SatisfiesStrictMPPCond 1 λ` holds for all `λ > 0`. -/
theorem satisfiesStrictMPPCond_one {lam : ℝ} (hlam : 0 < lam) : SatisfiesStrictMPPCond 1 lam := by
  have hsum := sum_gllRefWeights (le_refl 1); rw [Fin.sum_univ_two] at hsum
  have hx := gllRefWeights_exact (P := 1) (le_refl 1) (q := Polynomial.X) (by simp)
  rw [Fin.sum_univ_two, integral_X_ref] at hx
  have h0 : gllRefNodes 1 0 = -1 := gllRefNodes_zero 1
  have h1 : gllRefNodes 1 1 = 1 := gllRefNodes_last (le_refl 1)
  simp only [Polynomial.eval_X, h0, h1] at hx
  have hw1 : gllRefWeights 1 1 = 1 := by linarith
  have hrow0 := sum_gllDiffMatrix_row 1 0; have hrow1 := sum_gllDiffMatrix_row 1 1
  rw [Fin.sum_univ_two] at hrow0 hrow1
  have hmul := gllDiffMatrix_mulVec_eval_poly (P := 1) (p := Polynomial.X) (by simp)
  have hm0 := congrFun hmul 0; have hm1 := congrFun hmul 1
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hm0 hm1
  simp only [Polynomial.eval_X, Polynomial.derivative_X, Polynomial.eval_one, h0, h1] at hm0 hm1
  have hd01 : gllDiffMatrix 1 0 1 = 1 / 2 := by linarith
  have hd11 : gllDiffMatrix 1 1 1 = 1 / 2 := by linarith
  have hD0 : calDMatrix 1 lam 1 0 = lam := by
    rw [calDMatrix_apply, Finset.sum_range_succ, Finset.sum_range_one, genDiffMatrix_zero,
      genDiffMatrix_one, Matrix.one_apply, hd01]; norm_num; ring
  have hD1 : calDMatrix 1 lam 1 1 = 1 + lam := by
    rw [calDMatrix_apply, Finset.sum_range_succ, Finset.sum_range_one, genDiffMatrix_zero,
      genDiffMatrix_one, Matrix.one_apply, hd11]; norm_num; ring
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [satisfiesStrictMPPCond_def, satisfiesMPPCond_def]
  refine ⟨⟨by rw [sigmaCoeff_def, hlast, hw1, hD1, hD0]; linarith,
    by rw [hlast, hD0]; exact le_of_lt hlam, ?_, ?_⟩, by rw [hlast, hD0]; exact hlam⟩
  · intro k; fin_cases k
    · change 0 ≤ gllRefWeights 1 1 + 2 * lam * (calDMatrix 1 lam 1 1 - calDMatrix 1 lam 1 0)
      rw [hw1, hD1, hD0]; linarith
    · change 0 ≤ gllRefWeights 1 1 + 2 * lam * (calDMatrix 1 lam 1 1 - calDMatrix 1 lam 1 1)
      rw [hw1]; linarith
  · intro k; fin_cases k
    · change 0 ≤ calDMatrix 1 lam 1 0 - calDMatrix 1 lam 1 0; linarith
    · change 0 ≤ calDMatrix 1 lam 1 1 - calDMatrix 1 lam 1 0; rw [hD1, hD0]; linarith

/-- Table 1 (`p = 2`): for `λ > 0`, `SatisfiesMPPCond 2 λ ↔ 1 / 4 ≤ λ` (`λ_min(2) = 1 / 4`). -/
theorem satisfiesMPPCond_two_iff {lam : ℝ} (hlam : 0 < lam) :
    SatisfiesMPPCond 2 lam ↔ 1 / 4 ≤ lam := by
  have h0 : gllRefNodes 2 0 = -1 := gllRefNodes_zero 2
  have h1 : gllRefNodes 2 1 = 0 := gllRefNodes_two_one
  have h2 : gllRefNodes 2 2 = 1 := gllRefNodes_last (by omega)
  have hw2 : gllRefWeights 2 (Fin.last 2) = 1 / 3 := by
    have hx := gllRefWeights_exact (P := 2) (by omega) (q := Polynomial.X) (by simp)
    have hx2 := gllRefWeights_exact (P := 2) (by omega) (q := Polynomial.X ^ 2) (by simp)
    rw [Fin.sum_univ_three, integral_X_ref] at hx; rw [Fin.sum_univ_three, integral_X_sq_ref] at hx2
    simp only [Polynomial.eval_X, Polynomial.eval_pow, h0, h1, h2] at hx hx2
    change gllRefWeights 2 2 = 1 / 3; linarith
  have hx := gllDiffMatrix_mulVec_eval_poly (P := 2) (p := Polynomial.X) (by simp)
  have hx2 := gllDiffMatrix_mulVec_eval_poly (P := 2) (p := Polynomial.X ^ 2) (by simp)
  have hx_i : ∀ i : Fin 3, -gllDiffMatrix 2 i 0 + gllDiffMatrix 2 i 2 = 1 := fun i ↦ by
    have hi := congrFun hx i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
    simp only [Polynomial.eval_X, Polynomial.derivative_X, Polynomial.eval_one, h0, h1, h2] at hi
    linarith
  have hx2_i : ∀ i : Fin 3, gllDiffMatrix 2 i 0 + gllDiffMatrix 2 i 2 = 2 * gllRefNodes 2 i :=
    fun i ↦ by
      have hi := congrFun hx2 i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
      rw [show (Polynomial.X ^ 2 : ℝ[X]).derivative = Polynomial.C 2 * Polynomial.X by
        simp [Polynomial.derivative_pow]] at hi
      simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
        h0, h1, h2] at hi
      linarith
  have hd02 : gllDiffMatrix 2 0 2 = -1 / 2 := by
    have := hx_i 0; have := hx2_i 0; rw [h0] at this; linarith
  have hd12 : gllDiffMatrix 2 1 2 = 1 / 2 := by
    have := hx_i 1; have := hx2_i 1; rw [h1] at this; linarith
  have hd22 : gllDiffMatrix 2 2 2 = 3 / 2 := by
    have := hx_i 2; have := hx2_i 2; rw [h2] at this; linarith
  have htop : ∀ k : Fin 3, genDiffMatrix 2 2 k 2 = 1 := fun k ↦ by
    rw [genDiffMatrix_top_apply, show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), h0, h1, h2]; norm_num
  have hcalD : ∀ l : Fin 3, calDMatrix 2 lam 2 l =
      (if l = 2 then 1 else 0) + 2 * lam * gllDiffMatrix 2 l 2 + (2 * lam) ^ 2 := fun l ↦ by
    rw [calDMatrix_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      genDiffMatrix_zero, genDiffMatrix_one, htop l]
    simp only [pow_zero, one_mul, pow_one, mul_one, Matrix.one_apply]
  have hD0 : calDMatrix 2 lam 2 0 = 4 * lam ^ 2 - lam := by rw [hcalD 0, hd02]; norm_num; ring
  have hD1 : calDMatrix 2 lam 2 1 = 4 * lam ^ 2 + lam := by rw [hcalD 1, hd12]; norm_num; ring
  have hD2 : calDMatrix 2 lam 2 2 = 1 + 3 * lam + 4 * lam ^ 2 := by
    rw [hcalD 2, hd22]; norm_num; ring
  have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
  rw [satisfiesMPPCond_def]
  constructor
  · intro hmpp; have h0' := hmpp.2.1; rw [hlast, hD0] at h0'; nlinarith
  · intro hge
    refine ⟨by rw [sigmaCoeff_def, hw2, hlast, hD2, hD0]; nlinarith,
      by rw [hlast, hD0]; nlinarith, ?_, ?_⟩
    · intro k; fin_cases k
      · change 0 ≤ gllRefWeights 2 (Fin.last 2) +
          2 * lam * (calDMatrix 2 lam 2 2 - calDMatrix 2 lam 2 0)
        rw [hw2, hD2, hD0]; nlinarith
      · change 0 ≤ gllRefWeights 2 (Fin.last 2) +
          2 * lam * (calDMatrix 2 lam 2 2 - calDMatrix 2 lam 2 1)
        rw [hw2, hD2, hD1]; nlinarith
      · change 0 ≤ gllRefWeights 2 (Fin.last 2) +
          2 * lam * (calDMatrix 2 lam 2 2 - calDMatrix 2 lam 2 2)
        rw [hw2]; linarith
    · intro k; fin_cases k
      · change 0 ≤ calDMatrix 2 lam 2 0 - calDMatrix 2 lam 2 0; linarith
      · change 0 ≤ calDMatrix 2 lam 2 1 - calDMatrix 2 lam 2 0; rw [hD1, hD0]; nlinarith
      · change 0 ≤ calDMatrix 2 lam 2 2 - calDMatrix 2 lam 2 0; rw [hD2, hD0]; nlinarith

/-! ### Remarks: Linear hyperbolic systems, geometric source, and Dirichlet boundary conditions -/

/-- Remark (Linear hyperbolic systems, Section 3.3): left multiplication by row `r` of `L = R⁻¹`
decouples the Roe numerical flux into the scalar upwind flux for characteristic variable `r`. -/
theorem hyperbolic_system_roe_decouple {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A R L : Matrix ι ι ℝ} {ψ : ι → ℝ} (hLR : L * R = 1) (hA : A = R * Matrix.diagonal ψ * L)
    (uMinus uPlus : ι → ℝ) (r : ι) :
    (L *ᵥ ((1 / 2 : ℝ) • (A *ᵥ (uMinus + uPlus)) +
        (1 / 2 : ℝ) • ((R * Matrix.diagonal (fun k ↦ |ψ k|) * L) *ᵥ (uMinus - uPlus)))) r =
      ((ψ r + |ψ r|) / 2) * (L *ᵥ uMinus) r + ((ψ r - |ψ r|) / 2) * (L *ᵥ uPlus) r ∧
    ((ψ r + |ψ r|) / 2) * (L *ᵥ uMinus) r + ((ψ r - |ψ r|) / 2) * (L *ᵥ uPlus) r =
      if 0 ≤ ψ r then ψ r * (L *ᵥ uMinus) r else ψ r * (L *ᵥ uPlus) r := by
  have h1 : L *ᵥ (A *ᵥ (uMinus + uPlus)) = Matrix.diagonal ψ *ᵥ (L *ᵥ uMinus + L *ᵥ uPlus) := by
    rw [Matrix.mulVec_mulVec, hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLR, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  have h2 : L *ᵥ ((R * Matrix.diagonal (fun k ↦ |ψ k|) * L) *ᵥ (uMinus - uPlus)) =
      Matrix.diagonal (fun k ↦ |ψ k|) *ᵥ (L *ᵥ uMinus - L *ᵥ uPlus) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLR, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  constructor
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, Pi.sub_apply]; ring
  · by_cases hψ : 0 ≤ ψ r
    · simp only [hψ, ↓reduceIte, abs_of_nonneg hψ]; ring
    · simp only [hψ, ↓reduceIte, abs_of_neg (lt_of_not_ge hψ)]; ring

/-- Remark `rk:adv_reac_pbs` (Geometric source): replacing `U^n` by `U^n + Δt s` with `U^n ≥ 0`,
`Δt ≥ 0`, and `s ≥ 0` preserves positivity of the cell average under `SatisfiesMPPCond`. -/
theorem dgsem1D_geometric_source_positivity {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} (hlam : ∀ i, 0 < lam i) (hmpp : ∀ i, SatisfiesMPPCond p (lam i))
    {dt : ℝ} (hdt : 0 ≤ dt) {Un Un1 s : Fin Nx → Fin (p + 1) → ℝ}
    (hsol : IsDGSEM1DSolution p lam (fun i k ↦ Un i k + dt * s i k) Un1)
    (hU : ∀ i k, 0 ≤ Un i k) (hs : ∀ i k, 0 ≤ s i k) (i : Fin Nx) : 0 ≤ cellAvg1D p (Un1 i) :=
  dgsem1D_cellAvg_nonneg hp hlam hmpp hsol
    (fun j k ↦ add_nonneg (hU j k) (mul_nonneg hdt (hs j k))) i

private theorem isDGSEM1DDirichletSolution_sub {Nx : ℕ} {p : ℕ} {lam : Fin Nx → ℝ}
    {g₁ g₂ : ℝ} {Un₁ Un₂ Un1₁ Un1₂ : Fin Nx → Fin (p + 1) → ℝ}
    (h1 : IsDGSEM1DDirichletSolution p lam g₁ Un₁ Un1₁)
    (h2 : IsDGSEM1DDirichletSolution p lam g₂ Un₂ Un1₂) :
    IsDGSEM1DDirichletSolution p lam (g₁ - g₂)
      (fun i k ↦ Un₁ i k - Un₂ i k) (fun i k ↦ Un1₁ i k - Un1₂ i k) := by
  rw [isDGSEM1DDirichletSolution_def] at h1 h2 ⊢
  intro i k
  have hsum : ∑ l, gllRefWeights p l * gllDiffMatrix p l k * (Un1₁ i l - Un1₂ i l) =
      ∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1₁ i l -
        ∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1₂ i l := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have ha := h1 i k; have hb := h2 i k
  dsimp only at ha hb ⊢; rw [hsum]; split_ifs at ha hb ⊢ <;> linarith

private theorem isDGSEM1DDirichletSolution_const {Nx : ℕ} {p : ℕ} (hp : 1 ≤ p)
    (lam : Fin Nx → ℝ) (c : ℝ) :
    IsDGSEM1DDirichletSolution p lam c (fun _ _ ↦ c) (fun _ _ ↦ c) := by
  rw [isDGSEM1DDirichletSolution_def]; intro i k; dsimp only
  rw [show ∑ l, gllRefWeights p l * gllDiffMatrix p l k * c =
    ((if k = Fin.last p then (1 : ℝ) else 0) - (if k = 0 then 1 else 0)) * c by
      rw [← Finset.sum_mul, sum_weight_mul_gllDiffMatrix hp k]]
  split_ifs <;> ring

private theorem dgsem1D_dirichlet_cellAvg_nonneg {Nx : ℕ} {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} (hlam : ∀ i, 0 < lam i) (hmpp : ∀ i, SatisfiesMPPCond p (lam i))
    {g : ℝ} (hg : 0 ≤ g) {Un Un1 : Fin Nx → Fin (p + 1) → ℝ}
    (hsol : IsDGSEM1DDirichletSolution p lam g Un Un1)
    (hU : ∀ i k, 0 ≤ Un i k) (i : Fin Nx) : 0 ≤ cellAvg1D p (Un1 i) := by
  have hsol' := (isDGSEM1DDirichletSolution_def ..).mp hsol
  suffices h : ∀ (n : ℕ) (hn : n < Nx), 0 ≤ cellAvg1D p (Un1 ⟨n, hn⟩) from h i.val i.isLt
  intro n
  induction n with
  | zero =>
    intro hn; set i0 : Fin Nx := ⟨0, hn⟩
    obtain ⟨hσ, hD0, _, _⟩ := (satisfiesMPPCond_def p (lam i0)).mp (hmpp i0)
    have hσ_ne : sigmaCoeff p (lam i0) ≠ 0 := ne_of_gt hσ
    have hcell : ∀ k, (gllRefWeights p k / 2) * Un1 i0 k +
        lam i0 * (-∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1 i0 l +
          (if k = Fin.last p then Un1 i0 (Fin.last p) else 0) - (if k = 0 then g else 0)) =
        (gllRefWeights p k / 2) * Un i0 k := fun k ↦ by simpa [i0] using hsol' i0 k
    have havg := cellAvg1D_eq_of_cell_eq hcell
    have hlast : Un1 i0 (Fin.last p) = (xiCoeff p (lam i0) (Un i0) +
        2 * calDMatrix p (lam i0) (Fin.last p) 0 * (cellAvg1D p (Un1 i0) - cellAvg1D p (Un i0))) /
        sigmaCoeff p (lam i0) :=
      eq_div_of_mul_eq hσ_ne (by rw [mul_comm]; exact sigma_mul_last_eq_cell hcell)
    have hrel :
        (1 + 2 * lam i0 * (calDMatrix p (lam i0) (Fin.last p) 0 / sigmaCoeff p (lam i0))) *
            cellAvg1D p (Un1 i0) =
          (∑ k, (gllRefWeights p k / 2) * (1 - 2 * lam i0 *
              (calDMatrix p (lam i0) (Fin.last p) k - calDMatrix p (lam i0) (Fin.last p) 0) /
                sigmaCoeff p (lam i0)) * Un i0 k) + lam i0 * g := by
      have hmid :
          (1 + 2 * lam i0 * (calDMatrix p (lam i0) (Fin.last p) 0 / sigmaCoeff p (lam i0))) *
            cellAvg1D p (Un1 i0) = cellAvg1D p (Un i0) - lam i0 * ((xiCoeff p (lam i0) (Un i0) -
              2 * calDMatrix p (lam i0) (Fin.last p) 0 * cellAvg1D p (Un i0)) /
                sigmaCoeff p (lam i0)) + lam i0 * g := by
        rw [hlast] at havg; field_simp [hσ_ne] at havg ⊢; linarith
      rw [hmid, xiCoeff_sub_two_calD_cellAvg1D, cellAvg1D_def, Finset.sum_div, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs_nn : 0 ≤ (∑ k, (gllRefWeights p k / 2) * (1 - 2 * lam i0 *
        (calDMatrix p (lam i0) (Fin.last p) k - calDMatrix p (lam i0) (Fin.last p) 0) /
          sigmaCoeff p (lam i0)) * Un i0 k) + lam i0 * g :=
      add_nonneg (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (div_nonneg (le_of_lt (gllRefWeights_pos hp k)) (by norm_num))
          (mpp_self_coeff_nonneg (hmpp i0) k)) (hU i0 k)) (mul_nonneg (le_of_lt (hlam i0)) hg)
    have hcoeff : 0 < 1 + 2 * lam i0 *
        (calDMatrix p (lam i0) (Fin.last p) 0 / sigmaCoeff p (lam i0)) := by
      linarith [mul_nonneg (by linarith [hlam i0] : 0 ≤ 2 * lam i0) (div_nonneg hD0 (le_of_lt hσ))]
    nlinarith
  | succ n ih =>
    intro hn; have hn' : n < Nx := Nat.lt_of_succ_lt hn
    set j : Fin Nx := ⟨n + 1, hn⟩; set jprev : Fin Nx := ⟨n, hn'⟩
    obtain ⟨hσj, hD0j, _, _⟩ := (satisfiesMPPCond_def p (lam j)).mp (hmpp j)
    obtain ⟨hσp, hD0p, _, _⟩ := (satisfiesMPPCond_def p (lam jprev)).mp (hmpp jprev)
    have hcell_j : ∀ k, (gllRefWeights p k / 2) * Un1 j k +
        lam j * (-∑ l, gllRefWeights p l * gllDiffMatrix p l k * Un1 j l +
          (if k = Fin.last p then Un1 j (Fin.last p) else 0) -
          (if k = 0 then Un1 jprev (Fin.last p) else 0)) =
        (gllRefWeights p k / 2) * Un j k := fun k ↦ by simpa [j, jprev] using hsol' j k
    have hrel := cellAvg1D_two_cell_rel (ne_of_gt hσj) (ne_of_gt hσp)
      (cellAvg1D_eq_of_cell_eq hcell_j)
      (sigma_mul_last_eq_cell hcell_j) (sigma_mul_last_eq_cell (hsol' jprev))
    have hrhs := cellAvg1D_two_cell_rhs_nonneg hp (hlam j) (hmpp j) (hmpp jprev) (hU j) (hU jprev)
    have hprev : 0 ≤ 2 * lam j *
        (calDMatrix p (lam jprev) (Fin.last p) 0 / sigmaCoeff p (lam jprev)) *
          cellAvg1D p (Un1 jprev) :=
      mul_nonneg (mul_nonneg (by linarith [hlam j]) (div_nonneg hD0p (le_of_lt hσp))) (ih hn')
    have hcoeff : 0 < 1 + 2 * lam j *
        (calDMatrix p (lam j) (Fin.last p) 0 / sigmaCoeff p (lam j)) := by
      linarith [mul_nonneg (by linarith [hlam j] : 0 ≤ 2 * lam j) (div_nonneg hD0j (le_of_lt hσj))]
    nlinarith

/-- Remark `rk:Dirichlet_BC`: under an inflow Dirichlet boundary value `g ∈ [m, M]`, the 1D
backward-Euler DGSEM scheme preserves the cell-average maximum principle under `SatisfiesMPPCond`.
-/
theorem dgsem1D_dirichlet_cellAvg_mp {Nx : ℕ} {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} (hlam : ∀ i, 0 < lam i) (hmpp : ∀ i, SatisfiesMPPCond p (lam i))
    {g m M : ℝ} (hg : g ∈ Set.Icc m M) {Un Un1 : Fin Nx → Fin (p + 1) → ℝ}
    (hsol : IsDGSEM1DDirichletSolution p lam g Un Un1)
    (hU : ∀ i k, Un i k ∈ Set.Icc m M) (i : Fin Nx) : cellAvg1D p (Un1 i) ∈ Set.Icc m M := by
  have hlo := dgsem1D_dirichlet_cellAvg_nonneg hp hlam hmpp (sub_nonneg.mpr hg.1)
    (isDGSEM1DDirichletSolution_sub hsol (isDGSEM1DDirichletSolution_const hp lam m))
    (fun j k ↦ sub_nonneg.mpr (hU j k).1) i
  have hhi := dgsem1D_dirichlet_cellAvg_nonneg hp hlam hmpp (sub_nonneg.mpr hg.2)
    (isDGSEM1DDirichletSolution_sub (isDGSEM1DDirichletSolution_const hp lam M) hsol)
    (fun j k ↦ sub_nonneg.mpr (hU j k).2) i
  rw [cellAvg1D_sub, cellAvg1D_const hp] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-! ### Section 5.1: Zhang–Shu linear scaling limiter (`eq:pos_limiter`) -/

/-- The Zhang–Shu linear scaling limiter preserves the weighted cell average (`sec:pos_limiter`).
-/
theorem linearScalingLimiter_preserves_avg {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∑ k : ι, w k = 1) (m M : ℝ) (U : ι → ℝ) :
    ∑ k : ι, w k * linearScalingLimiter w m M U k = ∑ k : ι, w k * U k := by
  simp only [linearScalingLimiter_apply, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ k, w k * (linearScalingTheta w m M U * U k) =
      linearScalingTheta w m M U * ∑ k, w k * U k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ k, w k * ((1 - linearScalingTheta w m M U) * ∑ j, w j * U j) =
      (1 - linearScalingTheta w m M U) * ∑ j, w j * U j := by rw [← Finset.sum_mul, hw, one_mul]
  rw [h1, h2]; ring

/-- If the weighted average lies in `[m, M]`, the Zhang–Shu linear scaling limiter brings every DOF
into `[m, M]` (`eq:pos_limiter`). -/
theorem linearScalingLimiter_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} {m M : ℝ} {U : ι → ℝ} (havg : ∑ k : ι, w k * U k ∈ Set.Icc m M) (k : ι) :
    linearScalingLimiter w m M U k ∈ Set.Icc m M := by
  set ubar : ℝ := ∑ j : ι, w j * U j
  set umax : ℝ := Finset.univ.sup' Finset.univ_nonempty U
  set umin : ℝ := Finset.univ.inf' Finset.univ_nonempty U
  set θ : ℝ := linearScalingTheta w m M U
  have hθ_nn : 0 ≤ θ := by
    simp only [θ, linearScalingTheta_def]
    refine le_min (le_min ?_ ?_) zero_le_one <;> (split_ifs <;> positivity)
  rw [linearScalingLimiter_apply]
  change θ * U k + (1 - θ) * ubar ∈ Set.Icc m M
  rw [show θ * U k + (1 - θ) * ubar = ubar + θ * (U k - ubar) by ring]
  constructor
  · by_cases hUk : ubar ≤ U k
    · linarith [havg.1, mul_nonneg hθ_nn (sub_nonneg.mpr hUk)]
    · push Not at hUk
      have hmin_lt : umin < ubar := lt_of_le_of_lt (Finset.inf'_le U (Finset.mem_univ k)) hUk
      have hθ_le : θ ≤ (ubar - m) / (ubar - umin) := by
        have h1 : θ ≤ |(m - ubar) / (umin - ubar)| := by
          dsimp only [θ]; rw [linearScalingTheta_def]
          change min (min (if umax = ubar then 1 else |(M - ubar) / (umax - ubar)|)
            (if umin = ubar then 1 else |(m - ubar) / (umin - ubar)|)) 1 ≤ _
          simp only [ne_of_lt hmin_lt, ↓reduceIte]
          exact le_trans (min_le_left _ _) (min_le_right _ _)
        have hdiv : (m - ubar) / (umin - ubar) = (ubar - m) / (ubar - umin) := by
          have hne : umin - ubar ≠ 0 := ne_of_lt (sub_neg.mpr hmin_lt)
          have hne' : ubar - umin ≠ 0 := ne_of_gt (sub_pos.mpr hmin_lt)
          field_simp [hne, hne']; ring
        rwa [hdiv, abs_of_nonneg (div_nonneg (sub_nonneg.mpr havg.1)
          (le_of_lt (sub_pos.mpr hmin_lt)))] at h1
      have hbound : θ * (ubar - U k) ≤ ubar - m := by
        calc θ * (ubar - U k) ≤ ((ubar - m) / (ubar - umin)) * (ubar - umin) :=
              mul_le_mul hθ_le (by linarith [Finset.inf'_le U (Finset.mem_univ k)])
                (sub_nonneg.mpr (le_of_lt hUk))
                (div_nonneg (sub_nonneg.mpr havg.1) (le_of_lt (sub_pos.mpr hmin_lt)))
          _ = ubar - m := div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hmin_lt))
      linarith
  · by_cases hUk : U k ≤ ubar
    · linarith [havg.2, mul_nonpos_of_nonneg_of_nonpos hθ_nn (sub_nonpos.mpr hUk)]
    · push Not at hUk
      have hmax_gt : ubar < umax := lt_of_lt_of_le hUk (Finset.le_sup' U (Finset.mem_univ k))
      have hθ_le : θ ≤ (M - ubar) / (umax - ubar) := by
        have h1 : θ ≤ |(M - ubar) / (umax - ubar)| := by
          dsimp only [θ]; rw [linearScalingTheta_def]
          change min (min (if umax = ubar then 1 else |(M - ubar) / (umax - ubar)|)
            (if umin = ubar then 1 else |(m - ubar) / (umin - ubar)|)) 1 ≤ _
          simp only [ne_of_gt hmax_gt, ↓reduceIte]
          exact le_trans (min_le_left _ _) (min_le_left _ _)
        rwa [abs_of_nonneg (div_nonneg (sub_nonneg.mpr havg.2)
          (le_of_lt (sub_pos.mpr hmax_gt)))] at h1
      have hbound : θ * (U k - ubar) ≤ M - ubar := by
        calc θ * (U k - ubar) ≤ ((M - ubar) / (umax - ubar)) * (umax - ubar) :=
              mul_le_mul hθ_le (by linarith [Finset.le_sup' U (Finset.mem_univ k)])
                (sub_nonneg.mpr (le_of_lt hUk))
                (div_nonneg (sub_nonneg.mpr havg.2) (le_of_lt (sub_pos.mpr hmax_gt)))
          _ = M - ubar := div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hmax_gt))
      linarith

/-- If every DOF already lies in `[m, M]`, the Zhang–Shu linear scaling limiter leaves `U`
unchanged (for any nonnegative quadrature weights summing to `1`). -/
theorem linearScalingLimiter_eq_self {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : ι, w k = 1)
    {m M : ℝ} {U : ι → ℝ} (hU : ∀ k, U k ∈ Set.Icc m M) :
    linearScalingLimiter w m M U = U := by
  set ubar : ℝ := ∑ j : ι, w j * U j
  set umax : ℝ := Finset.univ.sup' Finset.univ_nonempty U
  set umin : ℝ := Finset.univ.inf' Finset.univ_nonempty U
  have hle_max : ubar ≤ umax := by
    calc ubar ≤ ∑ j, w j * umax := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' U (Finset.mem_univ j)) (hw_nn j)
      _ = umax := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hmin_le : umin ≤ ubar := by
    calc umin = ∑ j, w j * umin := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ubar := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le U (Finset.mem_univ j)) (hw_nn j)
  have hmax_le_M : umax ≤ M := Finset.sup'_le _ _ fun j _ ↦ (hU j).2
  have hm_le_min : m ≤ umin := Finset.le_inf' _ _ fun j _ ↦ (hU j).1
  have h1 : 1 ≤ if umax = ubar then (1 : ℝ) else |(M - ubar) / (umax - ubar)| := by
    split_ifs with heq
    · exact le_rfl
    · have hlt : ubar < umax := lt_of_le_of_ne hle_max (Ne.symm heq)
      exact ((one_le_div (sub_pos.mpr hlt)).mpr (by linarith)).trans (le_abs_self _)
  have h2 : 1 ≤ if umin = ubar then (1 : ℝ) else |(m - ubar) / (umin - ubar)| := by
    split_ifs with heq
    · exact le_rfl
    · have hlt : umin < ubar := lt_of_le_of_ne hmin_le heq
      have hpos : 0 < ubar - umin := sub_pos.mpr hlt
      have hdiv : (m - ubar) / (umin - ubar) = (ubar - m) / (ubar - umin) := by
        have hne : umin - ubar ≠ 0 := ne_of_lt (sub_neg.mpr hlt)
        have hne' : ubar - umin ≠ 0 := ne_of_gt hpos
        field_simp [hne, hne']; ring
      rw [hdiv]; exact ((one_le_div hpos).mpr (by linarith)).trans (le_abs_self _)
  have hθ : linearScalingTheta w m M U = 1 := by
    rw [linearScalingTheta_def]; exact min_eq_right (le_min h1 h2)
  funext k; rw [linearScalingLimiter_apply, hθ]; ring

/-- 1D specialization of `linearScalingLimiter_preserves_avg`. -/
theorem linearScalingLimiter_1D_preserves_avg {p : ℕ} (hp : 1 ≤ p) (m M : ℝ)
    (U : Fin (p + 1) → ℝ) :
    cellAvg1D p (linearScalingLimiter (weightVec p) m M U) = cellAvg1D p U := by
  simpa only [cellAvg1D_def, weightVec_apply] using
    linearScalingLimiter_preserves_avg (sum_weightVec hp) m M U

/-- 1D specialization of `linearScalingLimiter_mem_Icc`. -/
theorem linearScalingLimiter_1D_mem_Icc {p : ℕ} {m M : ℝ}
    {U : Fin (p + 1) → ℝ} (havg : cellAvg1D p U ∈ Set.Icc m M) (k : Fin (p + 1)) :
    linearScalingLimiter (weightVec p) m M U k ∈ Set.Icc m M :=
  linearScalingLimiter_mem_Icc (by simpa only [weightVec_apply, cellAvg1D_def] using havg) k

/-- 1D specialization of `linearScalingLimiter_eq_self`. -/
theorem linearScalingLimiter_1D_eq_self {p : ℕ} (hp : 1 ≤ p) {m M : ℝ}
    {U : Fin (p + 1) → ℝ} (hU : ∀ k, U k ∈ Set.Icc m M) :
    linearScalingLimiter (weightVec p) m M U = U :=
  linearScalingLimiter_eq_self (fun k ↦ (weightVec_pos hp k).le) (sum_weightVec hp) hU

/-- 2D specialization of `linearScalingLimiter_mem_Icc`. -/
theorem linearScalingLimiter_2D_mem_Icc {p : ℕ} {m M : ℝ}
    {U : Fin (p + 1) × Fin (p + 1) → ℝ} (havg : cellAvg2D p U ∈ Set.Icc m M)
    (lk : Fin (p + 1) × Fin (p + 1)) :
    linearScalingLimiter (fun ab ↦ gllRefWeights p ab.1 * gllRefWeights p ab.2 / 4) m M U lk ∈
      Set.Icc m M :=
  linearScalingLimiter_mem_Icc (by simpa only [cellAvg2D_def] using havg) lk

/-- 3D specialization of `linearScalingLimiter_mem_Icc`. -/
theorem linearScalingLimiter_3D_mem_Icc {p : ℕ} {m M : ℝ}
    {U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ} (havg : cellAvg3D p U ∈ Set.Icc m M)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) :
    linearScalingLimiter
        (fun abc ↦ gllRefWeights p abc.1.1 * gllRefWeights p abc.1.2 * gllRefWeights p abc.2 / 8)
        m M U rml ∈ Set.Icc m M :=
  linearScalingLimiter_mem_Icc (by simpa only [cellAvg3D_def] using havg) rml

end

end Papers.arxiv_2310_19521
