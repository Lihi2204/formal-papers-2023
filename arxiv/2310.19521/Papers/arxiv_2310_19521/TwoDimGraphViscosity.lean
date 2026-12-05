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

/-!
# 2D Implicit DGSEM and Graph Viscosity M-Matrix Property

This module formalizes Section 4.1 (2D space-time discretization, Kronecker vector form,
cell-average conservation, and discrete `L^2` stability) and Section 4.2 (graph viscosity, Lemma
`th:Mmat_condition_on_GV`, invertibility of low-order diagonal blocks, and exact Table 2 lower
bounds for `p = 1, 2`) of `arXiv:2310.19521`.

## Main declarations
- `graphViscosity2D_eq_kronecker`, `isDGSEM2DSolution_iff_kronecker`,
  `sum_graphViscosity2D_eq_zero`, `dotProduct_graphViscosity2D_eq`,
  `dotProduct_graphViscosity2D_nonneg`, `cellAvg2D_eq_of_isDGSEM2DSolution`,
  `discrete_entropy_ineq_2D`
- `globalMatrix2D`, `globalMass2D`, `flatten2D`, `isDGSEM2DSolution_iff_globalMatrix2D`,
  `globalMatrix2D_isZMatrix`, `globalMatrix2D_diag_pos`,
  `globalMatrix2D_strictlyRowDiagDominant`, `globalMatrix2D_isNonsingularMMatrix`,
  `dgsem2D_gv_mp`, `blockL2Dv_mul_mass_isNonsingularMMatrix`, `isUnit_blockL2Dv_mul_mass`,
  `graphViscosityMinCoeff_one`, `graphViscosityMinCoeff_two`

## Source correspondence
- Section 4.1: `eq:fully-discr_DGSEM_2d`, `eq:2D_discr_DGSEM_lin_vector_form`,
  `eq:DGSEM_cell_averaged_2d`, and the discrete `L^2` stability inequality
- Section 4.2: `eq:2D_discr_DGSEM_with_GV_lin_vector_form`, `eq:2D_graph_viscosity`,
  `eq:graph_viscosity_compnentwise`, Lemma `th:Mmat_condition_on_GV`,
  `eq:cond_on_dij_for_M_matrix`, Table 2 (`tab:lower_bounds_d`) in `arXiv:2310.19521`.
-/

namespace Papers.arxiv_2310_19521

open scoped Matrix Kronecker Polynomial
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

public section

/-! ### Helper identities for 1D weights and Kronecker operators -/

private theorem sum_half_weights {p : ℕ} (hp : 1 ≤ p) :
    ∑ m : Fin (p + 1), gllRefWeights p m / 2 = 1 := by
  rw [← Finset.sum_div, sum_gllRefWeights hp]; norm_num

private theorem fin_zero_ne_last {p : ℕ} (hp : 1 ≤ p) : (0 : Fin (p + 1)) ≠ Fin.last p := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega

private theorem one_sub_P_mul_mass_apply (p : ℕ) (k m : Fin (p + 1)) :
    (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
        Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ (1 : ℝ))) * massMatrix1D p) k m =
      (if k = m then gllRefWeights p m / 2 else 0) -
        (gllRefWeights p k / 2) * (gllRefWeights p m / 2) := by
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    weightVec_apply, massMatrix1D_apply, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, sub_mul, ite_mul, one_mul, zero_mul]

private theorem calLMatrix_mul_mass_apply {p : ℕ} (hp : 1 ≤ p) (k m : Fin (p + 1)) :
    (calLMatrix p * massMatrix1D p) k m =
      (gllRefWeights p m / 2) * gllDiffMatrix p m k -
        if k = Fin.last p ∧ m = Fin.last p then 1 / 2 else 0 := by
  have hwp : gllRefWeights p (Fin.last p) ≠ 0 := (gllRefWeights_pos hp (Fin.last p)).ne'
  simp only [Matrix.mul_apply, calLMatrix_apply, massMatrix1D_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_mul]
  by_cases hkm : k = Fin.last p ∧ m = Fin.last p
  · rcases hkm with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have hinv : (gllRefWeights p (Fin.last p))⁻¹ * (gllRefWeights p (Fin.last p) / 2) = 1 / 2 := by
      field_simp [hwp]
    rw [hinv]; ring
  · simp only [hkm, ↓reduceIte, zero_mul]; ring

private theorem blockL2Dv_decomp (p : ℕ) (d lamX lamY : ℝ) :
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

/-! ### Section 4.1: 2D Space-Time Discretization, Conservation, and `L^2` Stability -/

/-- Matrix Kronecker representation of the 2D graph viscosity operator (`eq:2D_graph_viscosity`).
-/
theorem graphViscosity2D_eq_kronecker {p : ℕ} (hp : 1 ≤ p) (d lamX lamY : ℝ)
    (U : Fin (p + 1) × Fin (p + 1) → ℝ) :
    graphViscosity2D p d lamX lamY U =
      (2 * d) • ((lamX • ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ
          (1 - Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1))) +
        lamY • ((1 - Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) ⊗ₖ
          (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ))) *
        (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ U := by
  have hsumW := sum_half_weights hp
  have h1D : ∀ (f : Fin (p + 1) → ℝ) (k : Fin (p + 1)),
      ∑ m : Fin (p + 1),
        (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
          Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ (1 : ℝ))) *
          massMatrix1D p) k m * f m =
        (gllRefWeights p k / 2) *
          ∑ m : Fin (p + 1), (gllRefWeights p m / 2) * (f k - f m) := by
    intro f k
    simp only [one_sub_P_mul_mass_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_sub, ← Finset.sum_mul, hsumW, one_mul]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  ext ⟨l, k⟩
  rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    one_mul]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, massMatrix1D_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, graphViscosity2D_apply]
  have hx : ∑ m : Fin (p + 1), (gllRefWeights p l / 2) *
      (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
        Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) * massMatrix1D p) k m *
        U (l, m) =
      (gllRefWeights p l / 2) * (gllRefWeights p k / 2) *
        ∑ m : Fin (p + 1), (gllRefWeights p m / 2) * (U (l, k) - U (l, m)) := by
    have hre : ∀ m, (gllRefWeights p l / 2) *
        (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
          Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) * massMatrix1D p) k m *
          U (l, m) = (gllRefWeights p l / 2) *
          ((((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
            Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) * massMatrix1D p) k m *
            U (l, m)) := fun m ↦ by ring
    simp_rw [hre, ← Finset.mul_sum, h1D (fun m ↦ U (l, m)) k]; ring
  have hy : ∑ m : Fin (p + 1),
      (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
        Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) * massMatrix1D p) l m *
      (gllRefWeights p k / 2) * U (m, k) =
      (gllRefWeights p k / 2) * (gllRefWeights p l / 2) *
        ∑ m : Fin (p + 1), (gllRefWeights p m / 2) * (U (l, k) - U (m, k)) := by
    have hre : ∀ m,
        (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
          Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) * massMatrix1D p) l m *
        (gllRefWeights p k / 2) * U (m, k) = (gllRefWeights p k / 2) *
          ((((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
            Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) * massMatrix1D p) l m *
            U (m, k)) :=
      fun m ↦ by ring
    simp_rw [hre, ← Finset.mul_sum, h1D (fun m ↦ U (m, k)) l]; ring
  have hx' : ∑ x : Fin (p + 1), ∑ x_1 : Fin (p + 1),
      (if l = x then
        gllRefWeights p l / 2 *
          (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
            Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) * massMatrix1D p) k x_1 *
          U (x, x_1) else 0) =
      ∑ m : Fin (p + 1), gllRefWeights p l / 2 *
        (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
          Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) * massMatrix1D p) k m *
        U (l, m) := by
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hx', hx, hy]; ring

private theorem blockL2Dv_mul_mass_mulVec {p : ℕ} (hp : 1 ≤ p) (d lamX lamY : ℝ)
    (U : Fin (p + 1) × Fin (p + 1) → ℝ) (lk : Fin (p + 1) × Fin (p + 1)) :
    ((blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ U) lk =
      (gllRefWeights p lk.2 * gllRefWeights p lk.1 / 4) * U lk -
        (gllRefWeights p lk.1 / 2) * lamX *
          (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m lk.2 * U (lk.1, m) -
            if lk.2 = Fin.last p then U (lk.1, Fin.last p) else 0) -
        (gllRefWeights p lk.2 / 2) * lamY *
          (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m lk.1 * U (m, lk.2) -
            if lk.1 = Fin.last p then U (Fin.last p, lk.2) else 0) +
        graphViscosity2D p d lamX lamY U lk := by
  rcases lk with ⟨l, k⟩
  have h1D : ∀ (f : Fin (p + 1) → ℝ) (k : Fin (p + 1)),
      ∑ m : Fin (p + 1), (calLMatrix p * massMatrix1D p) k m * f m =
        (1 / 2 : ℝ) * (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m k * f m -
          if k = Fin.last p then f (Fin.last p) else 0) := by
    intro f k
    simp_rw [calLMatrix_mul_mass_apply hp, sub_mul, Finset.sum_sub_distrib]
    have hbd : ∑ m : Fin (p + 1),
        (if k = Fin.last p ∧ m = Fin.last p then (1 / 2 : ℝ) else 0) * f m =
        (1 / 2 : ℝ) * (if k = Fin.last p then f (Fin.last p) else 0) := by
      by_cases hk : k = Fin.last p <;> simp [hk, ite_mul, Finset.sum_ite_eq']
    rw [hbd, mul_sub, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [blockL2Dv_decomp, add_mul, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mul,
    Matrix.smul_mulVec]
  have hgv : ((2 * d) • (((lamX • ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ
        (1 - Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1))) +
      lamY • ((1 - Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)) ⊗ₖ
        (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ))) *
      (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ U)) (l, k) =
      graphViscosity2D p d lamX lamY U (l, k) :=
    congrFun (graphViscosity2D_eq_kronecker hp d lamX lamY U).symm (l, k)
  rw [hgv, blockL2D_def, sub_mul, sub_mul, one_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, massMatrix1D_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hx' : ∑ x : Fin (p + 1), ∑ x_1 : Fin (p + 1),
      (if l = x then gllRefWeights p l / 2 * (calLMatrix p * massMatrix1D p) k x_1 * U (x, x_1)
      else 0) =
      ∑ m : Fin (p + 1), gllRefWeights p l / 2 * (calLMatrix p * massMatrix1D p) k m * U (l, m) :=
    by rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hx : ∑ m : Fin (p + 1),
      (gllRefWeights p l / 2) * (calLMatrix p * massMatrix1D p) k m * U (l, m) =
      (gllRefWeights p l / 2) *
        ((1 / 2 : ℝ) * (∑ m, gllRefWeights p m * gllDiffMatrix p m k * U (l, m) -
          if k = Fin.last p then U (l, Fin.last p) else 0)) := by
    have hre : ∀ m, (gllRefWeights p l / 2) * (calLMatrix p * massMatrix1D p) k m * U (l, m) =
        (gllRefWeights p l / 2) * ((calLMatrix p * massMatrix1D p) k m * U (l, m)) :=
      fun m ↦ by ring
    simp_rw [hre, ← Finset.mul_sum, h1D (fun m ↦ U (l, m)) k]
  have hy : ∑ m : Fin (p + 1),
      (calLMatrix p * massMatrix1D p) l m * (gllRefWeights p k / 2) * U (m, k) =
      (gllRefWeights p k / 2) *
        ((1 / 2 : ℝ) * (∑ m, gllRefWeights p m * gllDiffMatrix p m l * U (m, k) -
          if l = Fin.last p then U (Fin.last p, k) else 0)) := by
    have hre : ∀ m, (calLMatrix p * massMatrix1D p) l m * (gllRefWeights p k / 2) * U (m, k) =
        (gllRefWeights p k / 2) * ((calLMatrix p * massMatrix1D p) l m * U (m, k)) :=
      fun m ↦ by ring
    simp_rw [hre, ← Finset.mul_sum, h1D (fun m ↦ U (m, k)) l]
  rw [hx', hx, hy]; ring

private theorem inflowX_mulVec (p : ℕ) (U : Fin (p + 1) × Fin (p + 1) → ℝ)
    (lk : Fin (p + 1) × Fin (p + 1)) :
    ((massMatrix1D p ⊗ₖ Matrix.vecMulVec (Pi.single 0 (1 : ℝ)) (Pi.single (Fin.last p) 1)) *ᵥ U)
      lk = (gllRefWeights p lk.1 / 2) * (if lk.2 = 0 then U (lk.1, Fin.last p) else 0) := by
  rcases lk with ⟨l, k⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have h1 : ∀ l' m,
      (massMatrix1D p ⊗ₖ Matrix.vecMulVec (Pi.single 0 (1 : ℝ)) (Pi.single (Fin.last p) 1))
        (l, k) (l', m) * U (l', m) =
      if l = l' then
        if m = Fin.last p then (gllRefWeights p l / 2) * (if k = 0 then U (l', m) else 0) else 0
      else 0 := fun l' m ↦ by
    simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply, Matrix.vecMulVec_apply,
      Pi.single_apply]
    by_cases hl : l = l' <;> by_cases hm : m = Fin.last p <;> by_cases hk : k = 0 <;>
      simp [hl, hm, hk]
  simp_rw [h1]
  have h2 : ∀ l',
      (∑ m : Fin (p + 1), if l = l' then
        if m = Fin.last p then (gllRefWeights p l / 2) * (if k = 0 then U (l', m) else 0) else 0
      else 0) = if l = l' then (gllRefWeights p l / 2) * (if k = 0 then U (l', Fin.last p) else 0)
      else 0 := fun l' ↦ by by_cases hl : l = l' <;> simp [hl]
  simp_rw [h2]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem inflowY_mulVec (p : ℕ) (U : Fin (p + 1) × Fin (p + 1) → ℝ)
    (lk : Fin (p + 1) × Fin (p + 1)) :
    ((Matrix.vecMulVec (Pi.single 0 (1 : ℝ)) (Pi.single (Fin.last p) 1) ⊗ₖ massMatrix1D p) *ᵥ U)
      lk = (gllRefWeights p lk.2 / 2) * (if lk.1 = 0 then U (Fin.last p, lk.2) else 0) := by
  rcases lk with ⟨l, k⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have h1 : ∀ m k',
      (Matrix.vecMulVec (Pi.single 0 (1 : ℝ)) (Pi.single (Fin.last p) 1) ⊗ₖ massMatrix1D p)
        (l, k) (m, k') * U (m, k') =
      if m = Fin.last p then
        if k = k' then (gllRefWeights p k / 2) * (if l = 0 then U (m, k') else 0) else 0
      else 0 := fun m k' ↦ by
    simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply, Matrix.vecMulVec_apply,
      Pi.single_apply]
    by_cases hl : l = 0 <;> by_cases hm : m = Fin.last p <;> by_cases hk : k = k' <;>
      simp [hl, hm, hk]
  simp_rw [h1]
  have h2 : ∀ m,
      (∑ k' : Fin (p + 1), if m = Fin.last p then
        if k = k' then (gllRefWeights p k / 2) * (if l = 0 then U (m, k') else 0) else 0
      else 0) = if m = Fin.last p then
        (gllRefWeights p k / 2) * (if l = 0 then U (m, k) else 0) else 0 :=
    fun m ↦ by by_cases hm : m = Fin.last p <;> simp [hm]
  simp_rw [h2]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Equivalence of the componentwise 2D implicit DGSEM scheme with graph viscosity and its
Kronecker vector form (`eq:2D_discr_DGSEM_lin_vector_form` for `d = 0`,
`eq:2D_discr_DGSEM_with_GV_lin_vector_form` in general). -/
theorem isDGSEM2DSolution_iff_kronecker {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ} (hp : 1 ≤ p)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (d : Fin Nx → Fin Ny → ℝ)
    (Un Un1 : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ) :
    IsDGSEM2DSolution p lamX lamY d Un Un1 ↔
      ∀ (i : Fin Nx) (j : Fin Ny),
        (blockL2Dv p (d i j) (lamX i) (lamY j) * (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ Un1 i j -
          lamX i • ((massMatrix1D p ⊗ₖ
            Matrix.vecMulVec (Pi.single 0 1) (Pi.single (Fin.last p) 1)) *ᵥ Un1 (i - 1) j) -
          lamY j • ((Matrix.vecMulVec (Pi.single 0 1) (Pi.single (Fin.last p) 1) ⊗ₖ
            massMatrix1D p) *ᵥ Un1 i (j - 1)) =
          (massMatrix1D p ⊗ₖ massMatrix1D p) *ᵥ Un i j := by
  have hM2 : ∀ (V : Fin (p + 1) × Fin (p + 1) → ℝ) (lk : Fin (p + 1) × Fin (p + 1)),
      ((massMatrix1D p ⊗ₖ massMatrix1D p) *ᵥ V) lk =
        (gllRefWeights p lk.2 * gllRefWeights p lk.1 / 4) * V lk := by
    intro V ⟨l, k⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  rw [isDGSEM2DSolution_def]
  constructor
  · intro h i j; ext lk
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, blockL2Dv_mul_mass_mulVec hp,
      inflowX_mulVec, inflowY_mulVec, hM2]
    linarith [h i j lk]
  · intro h i j lk
    have hlk := congrFun (h i j) lk
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, blockL2Dv_mul_mass_mulVec hp,
      inflowX_mulVec, inflowY_mulVec, hM2] at hlk
    linarith

private theorem sum_antisym_zero {p : ℕ} (w f : Fin (p + 1) → ℝ) :
    ∑ k : Fin (p + 1), ∑ m : Fin (p + 1), w k * w m * (f k - f m) = 0 := by
  have hswap : ∑ k : Fin (p + 1), ∑ m : Fin (p + 1), w k * w m * (f k - f m) =
      -(∑ k : Fin (p + 1), ∑ m : Fin (p + 1), w k * w m * (f k - f m)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  linarith

/-- Conservation of the 2D graph viscosity term: `∑_{k, l} V_{ij}^{kl} = 0` (Section 4.2). -/
theorem sum_graphViscosity2D_eq_zero (p : ℕ) (d lamX lamY : ℝ)
    (U : Fin (p + 1) × Fin (p + 1) → ℝ) :
    ∑ lk : Fin (p + 1) × Fin (p + 1), graphViscosity2D p d lamX lamY U lk = 0 := by
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ l k, graphViscosity2D p d lamX lamY U (l, k) =
      d * lamX * (gllRefWeights p l / 4) *
        (∑ m, gllRefWeights p k * gllRefWeights p m * (U (l, k) - U (l, m))) +
      d * lamY * (gllRefWeights p k / 4) *
        (∑ m, gllRefWeights p l * gllRefWeights p m * (U (l, k) - U (m, k))) := by
    intro l k
    rw [graphViscosity2D_apply, mul_add]
    congr 1 <;> simp_rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hx : ∑ l : Fin (p + 1), ∑ k : Fin (p + 1), d * lamX * (gllRefWeights p l / 4) *
      ∑ m, gllRefWeights p k * gllRefWeights p m * (U (l, k) - U (l, m)) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      rw [← Finset.mul_sum, sum_antisym_zero (gllRefWeights p) (fun k ↦ U (l, k)), mul_zero]
  have hy : ∑ l : Fin (p + 1), ∑ k : Fin (p + 1), d * lamY * (gllRefWeights p k / 4) *
      ∑ m, gllRefWeights p l * gllRefWeights p m * (U (l, k) - U (m, k)) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← Finset.mul_sum, sum_antisym_zero (gllRefWeights p) (fun l ↦ U (l, k)), mul_zero]
  rw [hx, hy, add_zero]

/-- Exact quadratic-difference identity for `U · V` (Section 4.2). -/
theorem dotProduct_graphViscosity2D_eq (p : ℕ) (d lamX lamY : ℝ)
    (U : Fin (p + 1) × Fin (p + 1) → ℝ) :
    U ⬝ᵥ graphViscosity2D p d lamX lamY U =
      d * ∑ lk : Fin (p + 1) × Fin (p + 1),
        (gllRefWeights p lk.2 * gllRefWeights p lk.1 / 2) *
          (lamX * ∑ m : Fin (p + 1),
              (gllRefWeights p m / 2) * ((U lk - U (lk.1, m)) ^ 2 / 2) +
            lamY * ∑ m : Fin (p + 1),
              (gllRefWeights p m / 2) * ((U lk - U (m, lk.2)) ^ 2 / 2)) := by
  have hsym : ∀ (w f : Fin (p + 1) → ℝ),
      ∑ k : Fin (p + 1), ∑ m : Fin (p + 1), w k * w m * (f k * (f k - f m)) =
        ∑ k : Fin (p + 1), ∑ m : Fin (p + 1), w k * w m * ((f k - f m) ^ 2 / 2) := by
    intro w f
    have hdiff := sum_antisym_zero w (fun k ↦ f k ^ 2)
    have hpt : ∀ k m, w k * w m * (f k * (f k - f m)) =
        w k * w m * ((f k - f m) ^ 2 / 2) + (1 / 2) * (w k * w m * (f k ^ 2 - f m ^ 2)) :=
      fun k m ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hdiff, mul_zero, add_zero]
  rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  have hL : ∀ l k, U (l, k) * graphViscosity2D p d lamX lamY U (l, k) =
      d * lamX * (gllRefWeights p l / 4) *
        (∑ m, gllRefWeights p k * gllRefWeights p m * (U (l, k) * (U (l, k) - U (l, m)))) +
      d * lamY * (gllRefWeights p k / 4) *
        (∑ m, gllRefWeights p l * gllRefWeights p m * (U (l, k) * (U (l, k) - U (m, k)))) := by
    intro l k; rw [graphViscosity2D_apply, mul_add, mul_add]
    congr 1 <;> simp_rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hR : ∀ l k, d * ((gllRefWeights p k * gllRefWeights p l / 2) *
        (lamX * ∑ m, (gllRefWeights p m / 2) * ((U (l, k) - U (l, m)) ^ 2 / 2) +
          lamY * ∑ m, (gllRefWeights p m / 2) * ((U (l, k) - U (m, k)) ^ 2 / 2))) =
      d * lamX * (gllRefWeights p l / 4) *
        (∑ m, gllRefWeights p k * gllRefWeights p m * ((U (l, k) - U (l, m)) ^ 2 / 2)) +
      d * lamY * (gllRefWeights p k / 4) *
        (∑ m, gllRefWeights p l * gllRefWeights p m * ((U (l, k) - U (m, k)) ^ 2 / 2)) := by
    intro l k; rw [mul_add, mul_add]
    congr 1 <;> simp_rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun m _ ↦ by ring
  conv_rhs => enter [2, l]; rw [Finset.mul_sum]
  simp_rw [hL, hR, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsym (gllRefWeights p) (fun k ↦ U (l, k))]
  · rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsym (gllRefWeights p) (fun l ↦ U (l, k))]

/-- Nonnegativity of the 2D graph viscosity quadratic form `U · V ≥ 0` (Section 4.2). -/
theorem dotProduct_graphViscosity2D_nonneg {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) (U : Fin (p + 1) × Fin (p + 1) → ℝ) :
    0 ≤ U ⬝ᵥ graphViscosity2D p d lamX lamY U := by
  rw [dotProduct_graphViscosity2D_eq]
  refine mul_nonneg hd (Finset.sum_nonneg fun lk _ ↦ mul_nonneg ?_ (add_nonneg ?_ ?_))
  · have h1 := (gllRefWeights_pos hp lk.2).le; have h2 := (gllRefWeights_pos hp lk.1).le; positivity
  · refine mul_nonneg hx (Finset.sum_nonneg fun m _ ↦ ?_)
    have hm := (gllRefWeights_pos hp m).le; positivity
  · refine mul_nonneg hy (Finset.sum_nonneg fun m _ ↦ ?_)
    have hm := (gllRefWeights_pos hp m).le; positivity

private theorem sum_advection1D (p : ℕ) (f : Fin (p + 1) → ℝ) (uIn : ℝ) :
    ∑ k : Fin (p + 1),
      (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m k * f m -
        (if k = Fin.last p then f (Fin.last p) else 0) +
        (if k = 0 then uIn else 0)) = uIn - f (Fin.last p) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
  have hvol : ∑ m : Fin (p + 1), ∑ k : Fin (p + 1),
      gllRefWeights p m * gllDiffMatrix p m k * f m = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      have hre : ∀ k, gllRefWeights p m * gllDiffMatrix p m k * f m =
          (gllRefWeights p m * f m) * gllDiffMatrix p m k := fun k ↦ by ring
      simp_rw [hre, ← Finset.mul_sum, sum_gllDiffMatrix_row p m, mul_zero]
  rw [hvol, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; ring

/-- 2D cell-averaged conservation equation (`eq:DGSEM_cell_averaged_2d`), valid for both the
high-order scheme (`d = 0`) and the low-order graph-viscosity scheme. -/
theorem cellAvg2D_eq_of_isDGSEM2DSolution {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ}
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {d : Fin Nx → Fin Ny → ℝ}
    {Un Un1 : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ}
    (hsol : IsDGSEM2DSolution p lamX lamY d Un Un1) (i : Fin Nx) (j : Fin Ny) :
    cellAvg2D p (Un1 i j) - cellAvg2D p (Un i j) +
      (lamX i / 2) * ∑ l : Fin (p + 1),
        gllRefWeights p l * (Un1 i j (l, Fin.last p) - Un1 (i - 1) j (l, Fin.last p)) +
      (lamY j / 2) * ∑ k : Fin (p + 1),
        gllRefWeights p k * (Un1 i j (Fin.last p, k) - Un1 i (j - 1) (Fin.last p, k)) = 0 := by
  have hsum : ∑ lk : Fin (p + 1) × Fin (p + 1),
      ((gllRefWeights p lk.2 * gllRefWeights p lk.1 / 4) * (Un1 i j lk - Un i j lk) -
        (gllRefWeights p lk.1 / 2) * lamX i *
          (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m lk.2 * Un1 i j (lk.1, m) -
            (if lk.2 = Fin.last p then Un1 i j (lk.1, Fin.last p) else 0) +
            (if lk.2 = 0 then Un1 (i - 1) j (lk.1, Fin.last p) else 0)) -
        (gllRefWeights p lk.2 / 2) * lamY j *
          (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m lk.1 * Un1 i j (m, lk.2) -
            (if lk.1 = Fin.last p then Un1 i j (Fin.last p, lk.2) else 0) +
            (if lk.1 = 0 then Un1 i (j - 1) (Fin.last p, lk.2) else 0)) +
        graphViscosity2D p (d i j) (lamX i) (lamY j) (Un1 i j) lk) = 0 :=
    Finset.sum_eq_zero fun lk _ ↦ (isDGSEM2DSolution_def p lamX lamY d Un Un1).mp hsol i j lk
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_graphViscosity2D_eq_zero, add_zero] at hsum
  have htime : ∑ lk : Fin (p + 1) × Fin (p + 1),
      (gllRefWeights p lk.2 * gllRefWeights p lk.1 / 4) * (Un1 i j lk - Un i j lk) =
      cellAvg2D p (Un1 i j) - cellAvg2D p (Un i j) := by
    rw [cellAvg2D_def, cellAvg2D_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun lk _ ↦ by ring
  have hx : ∑ lk : Fin (p + 1) × Fin (p + 1),
      (gllRefWeights p lk.1 / 2) * lamX i *
        (∑ m, gllRefWeights p m * gllDiffMatrix p m lk.2 * Un1 i j (lk.1, m) -
          (if lk.2 = Fin.last p then Un1 i j (lk.1, Fin.last p) else 0) +
          (if lk.2 = 0 then Un1 (i - 1) j (lk.1, Fin.last p) else 0)) =
      -(lamX i / 2) * ∑ l : Fin (p + 1),
        gllRefWeights p l * (Un1 i j (l, Fin.last p) - Un1 (i - 1) j (l, Fin.last p)) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only; rw [← Finset.mul_sum, sum_advection1D]; ring
  have hy : ∑ lk : Fin (p + 1) × Fin (p + 1),
      (gllRefWeights p lk.2 / 2) * lamY j *
        (∑ m, gllRefWeights p m * gllDiffMatrix p m lk.1 * Un1 i j (m, lk.2) -
          (if lk.1 = Fin.last p then Un1 i j (Fin.last p, lk.2) else 0) +
          (if lk.1 = 0 then Un1 i (j - 1) (Fin.last p, lk.2) else 0)) =
      -(lamY j / 2) * ∑ k : Fin (p + 1),
        gllRefWeights p k * (Un1 i j (Fin.last p, k) - Un1 i (j - 1) (Fin.last p, k)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only; rw [← Finset.mul_sum, sum_advection1D]; ring
  linarith [hsum, htime, hx, hy]

private theorem sbp_energy_1D {p : ℕ} (hp : 1 ≤ p) (f : Fin (p + 1) → ℝ) (uIn : ℝ) :
    -(∑ k : Fin (p + 1), f k *
      (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m k * f m -
        (if k = Fin.last p then f (Fin.last p) else 0) +
        (if k = 0 then uIn else 0))) =
    (1 / 2) * ((f (Fin.last p)) ^ 2 - uIn ^ 2) + (1 / 2) * (f 0 - uIn) ^ 2 := by
  have hvol : 2 * ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
      f k * (gllRefWeights p m * gllDiffMatrix p m k * f m) =
      (f (Fin.last p)) ^ 2 - (f 0) ^ 2 := by
    have hswap : ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
        f k * (gllRefWeights p m * gllDiffMatrix p m k * f m) =
        ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
          f m * (gllRefWeights p k * gllDiffMatrix p k m * f k) := Finset.sum_comm
    have hcomb : 2 * ∑ k, ∑ m, f k * (gllRefWeights p m * gllDiffMatrix p m k * f m) =
        ∑ k, ∑ m, (gllRefWeights p k * gllDiffMatrix p k m +
          gllRefWeights p m * gllDiffMatrix p m k) * (f k * f m) := by
      have h2 : 2 * ∑ k, ∑ m, f k * (gllRefWeights p m * gllDiffMatrix p m k * f m) =
          (∑ k, ∑ m, f m * (gllRefWeights p k * gllDiffMatrix p k m * f k)) +
            (∑ k, ∑ m, f k * (gllRefWeights p m * gllDiffMatrix p m k * f m)) := by
        rw [← hswap]; ring
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcomb]; simp_rw [gll_sbp_entry hp, sub_mul, Finset.sum_sub_distrib]
    have hhi : ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
        (if k = Fin.last p ∧ m = Fin.last p then (1 : ℝ) else 0) * (f k * f m) =
        (f (Fin.last p)) ^ 2 := by simp [ite_and, ite_mul, Finset.sum_ite_eq', sq]
    have hlo : ∑ k : Fin (p + 1), ∑ m : Fin (p + 1),
        (if k = 0 ∧ m = 0 then (1 : ℝ) else 0) * (f k * f m) = (f 0) ^ 2 := by
      simp [ite_and, ite_mul, Finset.sum_ite_eq', sq]
    rw [hhi, hlo]
  have hsplit : ∑ k : Fin (p + 1), f k *
      (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m k * f m -
        (if k = Fin.last p then f (Fin.last p) else 0) + (if k = 0 then uIn else 0)) =
      (∑ k, ∑ m, f k * (gllRefWeights p m * gllDiffMatrix p m k * f m)) -
      (f (Fin.last p)) ^ 2 + f 0 * uIn := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
  linarith [hvol, hsplit]

/-- Discrete 2D `L^2` (entropy) stability inequality (Section 4.1 for `d = 0`, Section 4.2 for
`d ≥ 0`). -/
theorem discrete_entropy_ineq_2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ} (hp : 1 ≤ p)
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {d : Fin Nx → Fin Ny → ℝ}
    {Un Un1 : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ} (i : Fin Nx) (j : Fin Ny)
    (hlamX : 0 ≤ lamX i) (hlamY : 0 ≤ lamY j) (hd : 0 ≤ d i j)
    (hsol : IsDGSEM2DSolution p lamX lamY d Un Un1) :
    (1 / 2) * cellAvg2D p (fun lk ↦ (Un1 i j lk) ^ 2) -
      (1 / 2) * cellAvg2D p (fun lk ↦ (Un i j lk) ^ 2) +
      (lamX i / 2) * ∑ l : Fin (p + 1),
        (gllRefWeights p l / 2) *
          ((Un1 i j (l, Fin.last p)) ^ 2 - (Un1 (i - 1) j (l, Fin.last p)) ^ 2) +
      (lamY j / 2) * ∑ k : Fin (p + 1),
        (gllRefWeights p k / 2) *
          ((Un1 i j (Fin.last p, k)) ^ 2 - (Un1 i (j - 1) (Fin.last p, k)) ^ 2) ≤ 0 := by
  have hdot : ∑ lk : Fin (p + 1) × Fin (p + 1),
      (Un1 i j lk * ((gllRefWeights p lk.2 * gllRefWeights p lk.1 / 4) *
          (Un1 i j lk - Un i j lk)) -
        Un1 i j lk * ((gllRefWeights p lk.1 / 2) * lamX i *
          (∑ m, gllRefWeights p m * gllDiffMatrix p m lk.2 * Un1 i j (lk.1, m) -
            (if lk.2 = Fin.last p then Un1 i j (lk.1, Fin.last p) else 0) +
            (if lk.2 = 0 then Un1 (i - 1) j (lk.1, Fin.last p) else 0))) -
        Un1 i j lk * ((gllRefWeights p lk.2 / 2) * lamY j *
          (∑ m, gllRefWeights p m * gllDiffMatrix p m lk.1 * Un1 i j (m, lk.2) -
            (if lk.1 = Fin.last p then Un1 i j (Fin.last p, lk.2) else 0) +
            (if lk.1 = 0 then Un1 i (j - 1) (Fin.last p, lk.2) else 0))) +
        Un1 i j lk * graphViscosity2D p (d i j) (lamX i) (lamY j) (Un1 i j) lk) = 0 :=
    Finset.sum_eq_zero fun lk _ ↦ by
      have h0 := (isDGSEM2DSolution_def p lamX lamY d Un Un1).mp hsol i j lk
      have hmul : Un1 i j lk *
          ((gllRefWeights p lk.2 * gllRefWeights p lk.1 / 4) * (Un1 i j lk - Un i j lk) -
            (gllRefWeights p lk.1 / 2) * lamX i *
              (∑ m, gllRefWeights p m * gllDiffMatrix p m lk.2 * Un1 i j (lk.1, m) -
                (if lk.2 = Fin.last p then Un1 i j (lk.1, Fin.last p) else 0) +
                (if lk.2 = 0 then Un1 (i - 1) j (lk.1, Fin.last p) else 0)) -
            (gllRefWeights p lk.2 / 2) * lamY j *
              (∑ m, gllRefWeights p m * gllDiffMatrix p m lk.1 * Un1 i j (m, lk.2) -
                (if lk.1 = Fin.last p then Un1 i j (Fin.last p, lk.2) else 0) +
                (if lk.1 = 0 then Un1 i (j - 1) (Fin.last p, lk.2) else 0)) +
            graphViscosity2D p (d i j) (lamX i) (lamY j) (Un1 i j) lk) = 0 := by
        rw [h0, mul_zero]
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hdot
  have hgv : 0 ≤ ∑ lk, Un1 i j lk * graphViscosity2D p (d i j) (lamX i) (lamY j) (Un1 i j) lk :=
    dotProduct_graphViscosity2D_nonneg hp hd hlamX hlamY (Un1 i j)
  have htime : (1 / 2) * cellAvg2D p (fun lk ↦ (Un1 i j lk) ^ 2) -
      (1 / 2) * cellAvg2D p (fun lk ↦ (Un i j lk) ^ 2) ≤
      ∑ lk, Un1 i j lk * ((gllRefWeights p lk.2 * gllRefWeights p lk.1 / 4) *
        (Un1 i j lk - Un i j lk)) := by
    rw [cellAvg2D_def, cellAvg2D_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun lk _ ↦ ?_
    have hsq : 0 ≤ gllRefWeights p lk.1 * gllRefWeights p lk.2 * (Un1 i j lk - Un i j lk) ^ 2 :=
      mul_nonneg (mul_nonneg (gllRefWeights_pos hp lk.1).le (gllRefWeights_pos hp lk.2).le)
        (sq_nonneg _)
    linarith
  have hstep : ∀ (lam w : ℝ) (f : Fin (p + 1) → ℝ) (uIn : ℝ), 0 ≤ lam → 0 ≤ w →
      (lam / 2) * ((w / 2) * ((f (Fin.last p)) ^ 2 - uIn ^ 2)) ≤
        -(∑ k : Fin (p + 1), f k * ((w / 2) * lam *
          (∑ m, gllRefWeights p m * gllDiffMatrix p m k * f m -
            (if k = Fin.last p then f (Fin.last p) else 0) +
            (if k = 0 then uIn else 0)))) := by
    intro lam w f uIn hlam hw
    have hfac : -(∑ k : Fin (p + 1), f k * ((w / 2) * lam *
        (∑ m, gllRefWeights p m * gllDiffMatrix p m k * f m -
          (if k = Fin.last p then f (Fin.last p) else 0) + (if k = 0 then uIn else 0)))) =
        (w / 2) * lam * (-(∑ k : Fin (p + 1), f k *
          (∑ m, gllRefWeights p m * gllDiffMatrix p m k * f m -
            (if k = Fin.last p then f (Fin.last p) else 0) + (if k = 0 then uIn else 0)))) := by
      rw [mul_neg, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac, sbp_energy_1D hp]
    have hnn : 0 ≤ (w / 2) * lam * ((1 / 2) * (f 0 - uIn) ^ 2) := by positivity
    linarith
  have hx : (lamX i / 2) * ∑ l : Fin (p + 1), (gllRefWeights p l / 2) *
        ((Un1 i j (l, Fin.last p)) ^ 2 - (Un1 (i - 1) j (l, Fin.last p)) ^ 2) ≤
      -(∑ lk, Un1 i j lk * ((gllRefWeights p lk.1 / 2) * lamX i *
        (∑ m, gllRefWeights p m * gllDiffMatrix p m lk.2 * Un1 i j (lk.1, m) -
          (if lk.2 = Fin.last p then Un1 i j (lk.1, Fin.last p) else 0) +
          (if lk.2 = 0 then Un1 (i - 1) j (lk.1, Fin.last p) else 0)))) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun l _ ↦
      hstep (lamX i) (gllRefWeights p l) (fun m ↦ Un1 i j (l, m))
        (Un1 (i - 1) j (l, Fin.last p)) hlamX (gllRefWeights_pos hp l).le
  have hy : (lamY j / 2) * ∑ k : Fin (p + 1), (gllRefWeights p k / 2) *
        ((Un1 i j (Fin.last p, k)) ^ 2 - (Un1 i (j - 1) (Fin.last p, k)) ^ 2) ≤
      -(∑ lk, Un1 i j lk * ((gllRefWeights p lk.2 / 2) * lamY j *
        (∑ m, gllRefWeights p m * gllDiffMatrix p m lk.1 * Un1 i j (m, lk.2) -
          (if lk.1 = Fin.last p then Un1 i j (Fin.last p, lk.2) else 0) +
          (if lk.1 = 0 then Un1 i (j - 1) (Fin.last p, lk.2) else 0)))) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ ↦
      hstep (lamY j) (gllRefWeights p k) (fun m ↦ Un1 i j (m, k))
        (Un1 i (j - 1) (Fin.last p, k)) hlamY (gllRefWeights_pos hp k).le
  linarith

/-! ### Section 4.2: Graph Viscosity M-Matrix Property and 2D LO Maximum Principle -/

/-- Global 2D mass matrix `𝕄_{2d}` indexed by `((i, j), (l, k))`. -/
noncomputable def globalMass2D {Nx Ny : ℕ} (p : ℕ) :
    Matrix ((Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1)))
      ((Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1))) ℝ :=
  Matrix.diagonal fun idx ↦ gllRefWeights p idx.2.2 * gllRefWeights p idx.2.1 / 4

theorem globalMass2D_def {Nx Ny : ℕ} (p : ℕ) :
    globalMass2D (Nx := Nx) (Ny := Ny) p =
      Matrix.diagonal fun idx ↦ gllRefWeights p idx.2.2 * gllRefWeights p idx.2.1 / 4 := by rfl

/-- Global 2D linear system matrix `𝔸_{2d}` for `eq:2D_discr_DGSEM_with_GV_lin_vector_form`. -/
noncomputable def globalMatrix2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (d : Fin Nx → Fin Ny → ℝ) :
    Matrix ((Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1)))
      ((Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1))) ℝ :=
  Matrix.of fun r c ↦
    (if r.1 = c.1 then
      (blockL2Dv p (d r.1.1 r.1.2) (lamX r.1.1) (lamY r.1.2) *
        (massMatrix1D p ⊗ₖ massMatrix1D p)) r.2 c.2
    else 0) -
    (if c.1 = (r.1.1 - 1, r.1.2) ∧ r.2.1 = c.2.1 ∧ r.2.2 = 0 ∧ c.2.2 = Fin.last p then
      lamX r.1.1 * (gllRefWeights p r.2.1 / 2)
    else 0) -
    (if c.1 = (r.1.1, r.1.2 - 1) ∧ r.2.2 = c.2.2 ∧ r.2.1 = 0 ∧ c.2.1 = Fin.last p then
      lamY r.1.2 * (gllRefWeights p r.2.2 / 2)
    else 0)

theorem globalMatrix2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (d : Fin Nx → Fin Ny → ℝ) :
    globalMatrix2D p lamX lamY d =
      Matrix.of fun r c ↦
        (if r.1 = c.1 then
          (blockL2Dv p (d r.1.1 r.1.2) (lamX r.1.1) (lamY r.1.2) *
            (massMatrix1D p ⊗ₖ massMatrix1D p)) r.2 c.2
        else 0) -
        (if c.1 = (r.1.1 - 1, r.1.2) ∧ r.2.1 = c.2.1 ∧ r.2.2 = 0 ∧ c.2.2 = Fin.last p then
          lamX r.1.1 * (gllRefWeights p r.2.1 / 2)
        else 0) -
        (if c.1 = (r.1.1, r.1.2 - 1) ∧ r.2.2 = c.2.2 ∧ r.2.1 = 0 ∧ c.2.1 = Fin.last p then
          lamY r.1.2 * (gllRefWeights p r.2.2 / 2)
        else 0) := by rfl

/-- Flattening a 2D element-DOF array `Fin Nx → Fin Ny → Fin (p+1) × Fin (p+1) → ℝ` into a global
vector. -/
def flatten2D {Nx Ny p : ℕ} (U : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ) :
    (Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1)) → ℝ :=
  fun idx ↦ U idx.1.1 idx.1.2 idx.2

@[simp]
theorem flatten2D_apply {Nx Ny p : ℕ}
    (U : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (idx : (Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1))) :
    flatten2D U idx = U idx.1.1 idx.1.2 idx.2 := by rfl

/-- Equivalence between `IsDGSEM2DSolution` and the global matrix equation
`𝔸_{2d} U^{n+1} = 𝕄_{2d} U^n`. -/
theorem isDGSEM2DSolution_iff_globalMatrix2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ}
    (hp : 1 ≤ p) (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (d : Fin Nx → Fin Ny → ℝ)
    (Un Un1 : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ) :
    IsDGSEM2DSolution p lamX lamY d Un Un1 ↔
      globalMatrix2D p lamX lamY d *ᵥ flatten2D Un1 = globalMass2D p *ᵥ flatten2D Un := by
  rw [isDGSEM2DSolution_iff_kronecker hp]
  have hrow : ∀ (i : Fin Nx) (j : Fin Ny) (l k : Fin (p + 1)),
      (globalMatrix2D p lamX lamY d *ᵥ flatten2D Un1) ((i, j), (l, k)) =
        ((blockL2Dv p (d i j) (lamX i) (lamY j) * (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ
          Un1 i j) (l, k) -
        lamX i * ((massMatrix1D p ⊗ₖ
          Matrix.vecMulVec (Pi.single 0 1) (Pi.single (Fin.last p) 1)) *ᵥ Un1 (i - 1) j) (l, k) -
        lamY j * ((Matrix.vecMulVec (Pi.single 0 1) (Pi.single (Fin.last p) 1) ⊗ₖ
          massMatrix1D p) *ᵥ Un1 i (j - 1)) (l, k) := by
    intro i j l k
    rw [Matrix.mulVec, dotProduct]
    simp only [globalMatrix2D_def, Matrix.of_apply, flatten2D_apply, sub_mul,
      Finset.sum_sub_distrib, inflowX_mulVec, inflowY_mulVec]
    have h1 : ∑ c : (Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1)),
        (if (i, j) = c.1 then
          (blockL2Dv p (d i j) (lamX i) (lamY j) * (massMatrix1D p ⊗ₖ massMatrix1D p)) (l, k) c.2
        else 0) * Un1 c.1.1 c.1.2 c.2 =
        ((blockL2Dv p (d i j) (lamX i) (lamY j) * (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ
          Un1 i j) (l, k) := by
      rw [Fintype.sum_prod_type]
      have hre : ∀ ij' : Fin Nx × Fin Ny, ∑ lk' : Fin (p + 1) × Fin (p + 1),
          (if (i, j) = ij' then
            (blockL2Dv p (d i j) (lamX i) (lamY j) * (massMatrix1D p ⊗ₖ massMatrix1D p))
              (l, k) lk' else 0) * Un1 ij'.1 ij'.2 lk' =
          if (i, j) = ij' then ∑ lk',
            (blockL2Dv p (d i j) (lamX i) (lamY j) * (massMatrix1D p ⊗ₖ massMatrix1D p))
              (l, k) lk' * Un1 ij'.1 ij'.2 lk' else 0 :=
        fun ij' ↦ by by_cases h : (i, j) = ij' <;> simp [h]
      simp_rw [hre]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
    have h2 : ∑ c : (Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1)),
        (if c.1 = (i - 1, j) ∧ l = c.2.1 ∧ k = 0 ∧ c.2.2 = Fin.last p then
          lamX i * (gllRefWeights p l / 2) else 0) * Un1 c.1.1 c.1.2 c.2 =
        lamX i * ((gllRefWeights p l / 2) *
          if k = 0 then Un1 (i - 1) j (l, Fin.last p) else 0) := by
      by_cases hk : k = 0
      · subst hk
        rw [Finset.sum_eq_single ((i - 1, j), (l, Fin.last p))]
        · simp only [↓reduceIte, and_self]; ring
        · intro ⟨ij', ⟨l', k'⟩⟩ _ hne
          have hcond : ¬(ij' = (i - 1, j) ∧ l = l' ∧ (0 : Fin (p + 1)) = 0 ∧ k' = Fin.last p) :=
            fun ⟨h1, h2, _, h3⟩ ↦ hne (Prod.ext h1 (Prod.ext h2.symm h3))
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hk, false_and, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
    have h3 : ∑ c : (Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1)),
        (if c.1 = (i, j - 1) ∧ k = c.2.2 ∧ l = 0 ∧ c.2.1 = Fin.last p then
          lamY j * (gllRefWeights p k / 2) else 0) * Un1 c.1.1 c.1.2 c.2 =
        lamY j * ((gllRefWeights p k / 2) *
          if l = 0 then Un1 i (j - 1) (Fin.last p, k) else 0) := by
      by_cases hl : l = 0
      · subst hl
        rw [Finset.sum_eq_single ((i, j - 1), (Fin.last p, k))]
        · simp only [↓reduceIte, and_self]; ring
        · intro ⟨ij', ⟨l', k'⟩⟩ _ hne
          have hcond : ¬(ij' = (i, j - 1) ∧ k = k' ∧ (0 : Fin (p + 1)) = 0 ∧ l' = Fin.last p) :=
            fun ⟨h1, h2, _, h3⟩ ↦ hne (Prod.ext h1 (Prod.ext h3 h2.symm))
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hl, false_and, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
    rw [h1, h2, h3]
  have hrhs : ∀ (i : Fin Nx) (j : Fin Ny) (l k : Fin (p + 1)),
      (globalMass2D p *ᵥ flatten2D Un) ((i, j), (l, k)) =
        ((massMatrix1D p ⊗ₖ massMatrix1D p) *ᵥ Un i j) (l, k) := by
    intro i j l k
    rw [globalMass2D_def, Matrix.mulVec_diagonal, flatten2D_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, massMatrix1D_apply, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  constructor
  · intro h; ext ⟨⟨i, j⟩, ⟨l, k⟩⟩; rw [hrow, hrhs]
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun (h i j) (l, k)
  · intro h i j; ext ⟨l, k⟩; have h1 := congrFun h ((i, j), (l, k)); rw [hrow, hrhs] at h1
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h1

private theorem graphViscosityMinCoeff_nonneg {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ graphViscosityMinCoeff p := by
  have hsum := sum_weight_mul_gllDiffMatrix hp 0
  have h0ne : (0 : Fin (p + 1)) ≠ Fin.last p := fin_zero_ne_last hp
  simp only [h0ne, ↓reduceIte, zero_sub] at hsum
  have hdiag := gll_sbp_diag hp 0
  simp only [h0ne, ↓reduceIte, sub_zero, zero_add] at hdiag
  have hrest : ∑ m ∈ Finset.univ.erase (0 : Fin (p + 1)),
      gllRefWeights p m * gllDiffMatrix p m 0 = -(1 / 2 : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (p + 1)))] at hsum; linarith
  have hex : ∃ m ∈ Finset.univ.erase (0 : Fin (p + 1)),
      gllRefWeights p m * gllDiffMatrix p m 0 < 0 := by
    by_contra hall; push Not at hall; linarith [Finset.sum_nonneg hall]
  rcases hex with ⟨m, hm, hlt⟩
  have hne : (0 : Fin (p + 1)) ≠ m := (Finset.mem_erase.mp hm).1.symm
  have hDneg : gllDiffMatrix p m 0 < 0 :=
    (mul_neg_iff.mp hlt).resolve_right (fun ⟨h1, _⟩ ↦ (gllRefWeights_pos hp m).not_ge h1.le) |>.2
  have hbound := (graphViscosityMinCoeff_le_iff hp (graphViscosityMinCoeff p)).mp le_rfl 0 m hne
  have hpos : 0 < 2 * (-gllDiffMatrix p m 0 / gllRefWeights p 0) :=
    mul_pos (by norm_num) (div_pos (neg_pos.mpr hDneg) (gllRefWeights_pos hp 0))
  linarith

private theorem blockL2Dv_mul_mass_apply {p : ℕ} (hp : 1 ≤ p) (d lamX lamY : ℝ)
    (l k l' k' : Fin (p + 1)) :
    (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) (l, k) (l', k') =
      (if l = l' ∧ k = k' then
        gllRefWeights p k * gllRefWeights p l / 4 +
          lamX * (gllRefWeights p l / 2) *
            (((if k = Fin.last p then (1 : ℝ) else 0) + (if k = 0 then 1 else 0)) / 2) +
          lamY * (gllRefWeights p k / 2) *
            (((if l = Fin.last p then (1 : ℝ) else 0) + (if l = 0 then 1 else 0)) / 2) +
          (gllRefWeights p k * gllRefWeights p l / 2) * d *
            (lamX * (1 - gllRefWeights p k / 2) + lamY * (1 - gllRefWeights p l / 2))
      else if l = l' ∧ k ≠ k' then
        -lamX * (gllRefWeights p l / 2) * gllRefWeights p k' *
          (gllDiffMatrix p k' k + (gllRefWeights p k / 2) * d)
      else if l ≠ l' ∧ k = k' then
        -lamY * (gllRefWeights p k / 2) * gllRefWeights p l' *
          (gllDiffMatrix p l' l + (gllRefWeights p l / 2) * d)
      else 0) := by
  rw [blockL2Dv_decomp, add_mul, Matrix.add_apply, blockL2D_def, sub_mul, sub_mul, one_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, one_mul]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, massMatrix1D_apply, calLMatrix_mul_mass_apply hp,
    one_sub_P_mul_mass_apply]
  by_cases hl : l = l' <;> by_cases hk : k = k'
  · subst hl; subst hk; simp only [↓reduceIte, and_self]
    have hsx : gllRefWeights p k / 2 * gllDiffMatrix p k k -
        (if k = Fin.last p then (1 / 2 : ℝ) else 0) =
        -(((if k = Fin.last p then (1 : ℝ) else 0) + (if k = 0 then 1 else 0)) / 4) := by
      have h := gll_sbp_diag hp k
      by_cases hkp : k = Fin.last p <;> simp only [hkp, ↓reduceIte] at h ⊢ <;> linarith
    have hsy : gllRefWeights p l / 2 * gllDiffMatrix p l l -
        (if l = Fin.last p then (1 / 2 : ℝ) else 0) =
        -(((if l = Fin.last p then (1 : ℝ) else 0) + (if l = 0 then 1 else 0)) / 4) := by
      have h := gll_sbp_diag hp l
      by_cases hlp : l = Fin.last p <;> simp only [hlp, ↓reduceIte] at h ⊢ <;> linarith
    rw [hsx, hsy]; ring
  · subst hl
    have hnot : ¬(k = Fin.last p ∧ k' = Fin.last p) := fun ⟨h1, h2⟩ ↦ hk (h1.trans h2.symm)
    simp only [hk, hnot, ne_eq, not_false_eq_true, ↓reduceIte, and_false, true_and, mul_zero,
      sub_zero, zero_sub]; ring
  · subst hk
    have hnot : ¬(l = Fin.last p ∧ l' = Fin.last p) := fun ⟨h1, h2⟩ ↦ hl (h1.trans h2.symm)
    simp only [hl, hnot, ne_eq, not_false_eq_true, ↓reduceIte, false_and, and_true, mul_zero,
      zero_mul, sub_zero, zero_sub]; ring
  · simp [hl, hk]

private theorem blockL2Dv_mul_mass_isZMatrix {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hd : graphViscosityMinCoeff p ≤ d) :
    (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro ⟨l, k⟩ ⟨l', k'⟩ hne
  rw [blockL2Dv_mul_mass_apply hp]
  have hnotboth : ¬(l = l' ∧ k = k') := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
  have hfac_nn : ∀ {a b : Fin (p + 1)}, a ≠ b →
      0 ≤ gllDiffMatrix p b a + (gllRefWeights p a / 2) * d := fun {a b} hab ↦ by
    have hcond := (graphViscosityMinCoeff_le_iff hp d).mp hd a b hab
    have h2 := (div_le_iff₀ (gllRefWeights_pos hp a)).mp
      (show -gllDiffMatrix p b a / gllRefWeights p a ≤ d / 2 by linarith)
    linarith
  simp only [hnotboth, ↓reduceIte]
  by_cases hl : l = l'
  · have hk : k ≠ k' := fun h ↦ hne (Prod.ext hl h)
    simp only [hl, hk, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    have hwl := gllRefWeights_pos hp l'; have hwk' := gllRefWeights_pos hp k'
    have hpre : 0 ≤ lamX * (gllRefWeights p l' / 2) * gllRefWeights p k' := by positivity
    nlinarith [hfac_nn hk]
  · by_cases hk : k = k'
    · simp only [hl, hk, ne_eq, not_false_eq_true, false_and, and_self, ↓reduceIte]
      have hwk := gllRefWeights_pos hp k'; have hwl' := gllRefWeights_pos hp l'
      have hpre : 0 ≤ lamY * (gllRefWeights p k' / 2) * gllRefWeights p l' := by positivity
      nlinarith [hfac_nn hl]
    · simp only [hl, hk, false_and, and_false, ↓reduceIte, le_refl]

private theorem blockL2Dv_mul_mass_row_sum {p : ℕ} (hp : 1 ≤ p) (d lamX lamY : ℝ)
    (l k : Fin (p + 1)) :
    ((blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) *ᵥ fun _ ↦ (1 : ℝ)) (l, k) =
      gllRefWeights p k * gllRefWeights p l / 4 +
        lamX * (gllRefWeights p l / 2) * (if k = 0 then 1 else 0) +
        lamY * (gllRefWeights p k / 2) * (if l = 0 then 1 else 0) := by
  rw [blockL2Dv_mul_mass_mulVec hp]
  simp only [graphViscosity2D_apply, sub_self, mul_zero, Finset.sum_const_zero, add_zero, mul_one,
    sum_weight_mul_gllDiffMatrix hp]
  ring

/-- Each 2D diagonal block with graph viscosity `d ≥ d_min(p)` is a nonsingular M-matrix
(Section 4.2). -/
theorem blockL2Dv_mul_mass_isNonsingularMMatrix {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hd : graphViscosityMinCoeff p ≤ d) :
    (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)).IsNonsingularMMatrix := by
  rw [isNonsingularMMatrix_iff_semi_positive (blockL2Dv_mul_mass_isZMatrix hp hlamX hlamY hd)]
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun ⟨l, k⟩ ↦ ?_⟩
  rw [blockL2Dv_mul_mass_row_sum hp]
  have hwk := gllRefWeights_pos hp k; have hwl := gllRefWeights_pos hp l
  have hw : 0 < gllRefWeights p k * gllRefWeights p l / 4 := by positivity
  have hx : 0 ≤ lamX * (gllRefWeights p l / 2) * (if k = 0 then (1 : ℝ) else 0) := by
    split_ifs <;> positivity
  have hy : 0 ≤ lamY * (gllRefWeights p k / 2) * (if l = 0 then (1 : ℝ) else 0) := by
    split_ifs <;> positivity
  linarith

/-- Each 2D diagonal block with graph viscosity `d ≥ d_min(p)` is invertible (Section 4.2). -/
theorem isUnit_blockL2Dv_mul_mass {p : ℕ} (hp : 1 ≤ p) {d lamX lamY : ℝ}
    (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hd : graphViscosityMinCoeff p ≤ d) :
    IsUnit (blockL2Dv p d lamX lamY * (massMatrix1D p ⊗ₖ massMatrix1D p)) :=
  (isNonsingularMMatrix_iff_inverse_positive
    (blockL2Dv_mul_mass_isZMatrix hp hlamX hlamY hd)).mp
    (blockL2Dv_mul_mass_isNonsingularMMatrix hp hlamX hlamY hd) |>.1

/-- Under `d_{ij} ≥ d_min(p)`, the global 2D linear system matrix `𝔸_{2d}` is a Z-matrix
(Lemma `th:Mmat_condition_on_GV`). -/
theorem globalMatrix2D_isZMatrix {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ} (hp : 1 ≤ p)
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {d : Fin Nx → Fin Ny → ℝ}
    (hlamX : ∀ i, 0 ≤ lamX i) (hlamY : ∀ j, 0 ≤ lamY j)
    (hd : ∀ i j, graphViscosityMinCoeff p ≤ d i j) :
    (globalMatrix2D p lamX lamY d).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro ⟨⟨i, j⟩, ⟨l, k⟩⟩ ⟨⟨i', j'⟩, ⟨l', k'⟩⟩ hne
  rw [globalMatrix2D_def, Matrix.of_apply]
  have h1 : (if (i, j) = (i', j') then
      (blockL2Dv p (d i j) (lamX i) (lamY j) * (massMatrix1D p ⊗ₖ massMatrix1D p)) (l, k) (l', k')
    else 0) ≤ 0 := by
    by_cases hij : (i, j) = (i', j')
    · simp only [hij, ↓reduceIte]
      exact (blockL2Dv_mul_mass_isZMatrix hp (hlamX i) (hlamY j) (hd i j)).offDiag_nonpos
        (fun h ↦ hne (Prod.ext hij h))
    · simp [hij]
  have h2 : 0 ≤ if (i', j') = (i - 1, j) ∧ l = l' ∧ k = 0 ∧ k' = Fin.last p then
      lamX i * (gllRefWeights p l / 2) else 0 := by
    split_ifs
    · exact mul_nonneg (hlamX i) (div_nonneg (gllRefWeights_pos hp l).le (by norm_num))
    · exact le_rfl
  have h3 : 0 ≤ if (i', j') = (i, j - 1) ∧ k = k' ∧ l = 0 ∧ l' = Fin.last p then
      lamY j * (gllRefWeights p k / 2) else 0 := by
    split_ifs
    · exact mul_nonneg (hlamY j) (div_nonneg (gllRefWeights_pos hp k).le (by norm_num))
    · exact le_rfl
  linarith

/-- Under `d_{ij} ≥ d_min(p)`, every diagonal entry of `𝔸_{2d}` is strictly positive
(Lemma `th:Mmat_condition_on_GV`). -/
theorem globalMatrix2D_diag_pos {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ} (hp : 1 ≤ p)
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {d : Fin Nx → Fin Ny → ℝ}
    (hlamX : ∀ i, 0 ≤ lamX i) (hlamY : ∀ j, 0 ≤ lamY j)
    (hd : ∀ i j, graphViscosityMinCoeff p ≤ d i j)
    (r : (Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1))) :
    0 < globalMatrix2D p lamX lamY d r r := by
  rcases r with ⟨⟨i, j⟩, ⟨l, k⟩⟩
  have h0ne := fin_zero_ne_last hp
  rw [globalMatrix2D_def, Matrix.of_apply]
  have hnot2 : ¬(k = 0 ∧ k = Fin.last p) := fun ⟨hk0, hkp⟩ ↦ h0ne (hk0.symm.trans hkp)
  have hnot3 : ¬(l = 0 ∧ l = Fin.last p) := fun ⟨hl0, hlp⟩ ↦ h0ne (hl0.symm.trans hlp)
  simp only [↓reduceIte, hnot2, hnot3, and_false, sub_zero, blockL2Dv_mul_mass_apply hp, and_self]
  have hw_le : ∀ m : Fin (p + 1), gllRefWeights p m / 2 ≤ 1 := fun m ↦ by
    have hle := Finset.single_le_sum (f := fun r ↦ gllRefWeights p r / 2)
      (fun r _ ↦ div_nonneg (gllRefWeights_pos hp r).le (by norm_num)) (Finset.mem_univ m)
    linarith [sum_half_weights hp]
  have hd0 : 0 ≤ d i j := (graphViscosityMinCoeff_nonneg hp).trans (hd i j)
  have hwk := gllRefWeights_pos hp k; have hwl := gllRefWeights_pos hp l
  have hmass : 0 < gllRefWeights p k * gllRefWeights p l / 4 := by positivity
  have hx : 0 ≤ lamX i * (gllRefWeights p l / 2) *
      (((if k = Fin.last p then (1 : ℝ) else 0) + (if k = 0 then 1 else 0)) / 2) := by
    have h1 : 0 ≤ ((if k = Fin.last p then (1 : ℝ) else 0) + (if k = 0 then 1 else 0)) / 2 := by
      split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (hlamX i) (by positivity)) h1
  have hy : 0 ≤ lamY j * (gllRefWeights p k / 2) *
      (((if l = Fin.last p then (1 : ℝ) else 0) + (if l = 0 then 1 else 0)) / 2) := by
    have h1 : 0 ≤ ((if l = Fin.last p then (1 : ℝ) else 0) + (if l = 0 then 1 else 0)) / 2 := by
      split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (hlamY j) (by positivity)) h1
  have hgv : 0 ≤ (gllRefWeights p k * gllRefWeights p l / 2) * d i j *
      (lamX i * (1 - gllRefWeights p k / 2) + lamY j * (1 - gllRefWeights p l / 2)) :=
    mul_nonneg (mul_nonneg (by positivity) hd0)
      (add_nonneg (mul_nonneg (hlamX i) (sub_nonneg.mpr (hw_le k)))
        (mul_nonneg (hlamY j) (sub_nonneg.mpr (hw_le l))))
  linarith

private theorem globalMatrix2D_mulVec_ones {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ}
    (hp : 1 ≤ p) (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (d : Fin Nx → Fin Ny → ℝ) :
    globalMatrix2D p lamX lamY d *ᵥ (fun _ ↦ (1 : ℝ)) =
      globalMass2D p *ᵥ (fun _ ↦ (1 : ℝ)) := by
  have hsol : IsDGSEM2DSolution p lamX lamY d (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) := by
    rw [isDGSEM2DSolution_def]; intro i j ⟨l, k⟩
    simp only [sub_self, mul_zero, zero_sub, graphViscosity2D_apply, Finset.sum_const_zero,
      add_zero, mul_one, sum_weight_mul_gllDiffMatrix hp]
    by_cases hk : k = Fin.last p <;> by_cases hk0 : k = 0 <;>
      by_cases hl : l = Fin.last p <;> by_cases hl0 : l = 0 <;> simp [hk, hk0, hl, hl0]
  exact (isDGSEM2DSolution_iff_globalMatrix2D hp lamX lamY d _ _).mp hsol

/-- Under `d_{ij} ≥ d_min(p)`, the global 2D linear system matrix `𝔸_{2d}` is strictly row
diagonally dominant (Lemma `th:Mmat_condition_on_GV`). -/
theorem globalMatrix2D_strictlyRowDiagDominant {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ}
    (hp : 1 ≤ p) {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {d : Fin Nx → Fin Ny → ℝ}
    (hlamX : ∀ i, 0 ≤ lamX i) (hlamY : ∀ j, 0 ≤ lamY j)
    (hd : ∀ i j, graphViscosityMinCoeff p ≤ d i j)
    (r : (Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1))) :
    ∑ c ∈ Finset.univ.erase r, |globalMatrix2D p lamX lamY d r c| <
      globalMatrix2D p lamX lamY d r r := by
  have hZ := globalMatrix2D_isZMatrix hp hlamX hlamY hd
  have hrow := congrFun (globalMatrix2D_mulVec_ones hp lamX lamY d) r
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    globalMass2D_def, Matrix.mulVec_diagonal] at hrow
  simp only [mul_one] at hrow
  have hsum : ∑ c ∈ Finset.univ.erase r, |globalMatrix2D p lamX lamY d r c| =
      -∑ c ∈ Finset.univ.erase r, globalMatrix2D p lamX lamY d r c := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c hc ↦
      abs_of_nonpos (hZ.offDiag_nonpos (Finset.mem_erase.mp hc).1.symm)
  have hmass_pos : 0 < gllRefWeights p r.2.2 * gllRefWeights p r.2.1 / 4 :=
    div_pos (mul_pos (gllRefWeights_pos hp r.2.2) (gllRefWeights_pos hp r.2.1)) (by norm_num)
  linarith

/-- Under `d_{ij} ≥ d_min(p)`, the global 2D linear system matrix `𝔸_{2d}` is a nonsingular
M-matrix (Lemma `th:Mmat_condition_on_GV`). -/
theorem globalMatrix2D_isNonsingularMMatrix {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ}
    (hp : 1 ≤ p) {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {d : Fin Nx → Fin Ny → ℝ}
    (hlamX : ∀ i, 0 ≤ lamX i) (hlamY : ∀ j, 0 ≤ lamY j)
    (hd : ∀ i j, graphViscosityMinCoeff p ≤ d i j) :
    (globalMatrix2D p lamX lamY d).IsNonsingularMMatrix :=
  isNonsingularMMatrix_of_strictlyRowDiagDominant (globalMatrix2D_isZMatrix hp hlamX hlamY hd)
    (globalMatrix2D_strictlyRowDiagDominant hp hlamX hlamY hd)

/-- **Lemma `th:Mmat_condition_on_GV`**: Under `d_{ij} ≥ d_min(p)` (`eq:cond_on_dij_for_M_matrix`),
the 2D implicit DGSEM scheme with graph viscosity preserves the discrete maximum principle on all
nodal DOFs and cell averages. -/
theorem dgsem2D_gv_mp {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ} (hp : 1 ≤ p)
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {d : Fin Nx → Fin Ny → ℝ}
    {Un Un1 : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ} {m M : ℝ}
    (hlamX : ∀ i, 0 ≤ lamX i) (hlamY : ∀ j, 0 ≤ lamY j)
    (hd : ∀ i j, graphViscosityMinCoeff p ≤ d i j)
    (hsol : IsDGSEM2DSolution p lamX lamY d Un Un1)
    (hUn : ∀ i j lk, Un i j lk ∈ Set.Icc m M) :
    (∀ i j lk, Un1 i j lk ∈ Set.Icc m M) ∧ (∀ i j, cellAvg2D p (Un1 i j) ∈ Set.Icc m M) := by
  have hM := globalMatrix2D_isNonsingularMMatrix hp hlamX hlamY hd
  have heq := (isDGSEM2DSolution_iff_globalMatrix2D hp lamX lamY d Un Un1).mp hsol
  have hones := globalMatrix2D_mulVec_ones hp lamX lamY d
  have hmass_nn : ∀ v : (Fin Nx × Fin Ny) × (Fin (p + 1) × Fin (p + 1)) → ℝ,
      (∀ r, 0 ≤ v r) → 0 ≤ globalMass2D p *ᵥ v := fun v hv r ↦ by
    rw [Pi.zero_apply, globalMass2D_def, Matrix.mulVec_diagonal]
    exact mul_nonneg (div_nonneg (mul_nonneg (gllRefWeights_pos hp r.2.2).le
      (gllRefWeights_pos hp r.2.1).le) (by norm_num)) (hv r)
  have hlo : ∀ i j lk, m ≤ Un1 i j lk := by
    have hvec := hM.vec_nonneg_of_mulVec_nonneg (x := flatten2D Un1 - m • fun _ ↦ (1 : ℝ)) <| by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, heq, hones, ← Matrix.mulVec_smul,
        ← Matrix.mulVec_sub]
      exact hmass_nn _ fun r ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, flatten2D_apply]
        linarith [(hUn r.1.1 r.1.2 r.2).1]
    intro i j lk
    have h1 := hvec ((i, j), lk)
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      flatten2D_apply] at h1
    linarith
  have hhi : ∀ i j lk, Un1 i j lk ≤ M := by
    have hvec := hM.vec_nonneg_of_mulVec_nonneg (x := (M • fun _ ↦ (1 : ℝ)) - flatten2D Un1) <| by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, heq, hones, ← Matrix.mulVec_smul,
        ← Matrix.mulVec_sub]
      exact hmass_nn _ fun r ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, flatten2D_apply]
        linarith [(hUn r.1.1 r.1.2 r.2).2]
    intro i j lk
    have h1 := hvec ((i, j), lk)
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      flatten2D_apply] at h1
    linarith
  refine ⟨fun i j lk ↦ ⟨hlo i j lk, hhi i j lk⟩, fun i j ↦ ?_⟩
  have hsum2D : ∑ lk : Fin (p + 1) × Fin (p + 1),
      gllRefWeights p lk.1 * gllRefWeights p lk.2 / 4 = 1 := by
    rw [Fintype.sum_prod_type]
    have hre : ∀ l, ∑ k : Fin (p + 1), gllRefWeights p l * gllRefWeights p k / 4 =
        (gllRefWeights p l / 2) * ∑ k : Fin (p + 1), gllRefWeights p k / 2 := fun l ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hre, sum_half_weights hp, mul_one]; exact sum_half_weights hp
  have hw2 : ∀ lk : Fin (p + 1) × Fin (p + 1),
      0 ≤ gllRefWeights p lk.1 * gllRefWeights p lk.2 / 4 := fun lk ↦
    div_nonneg (mul_nonneg (gllRefWeights_pos hp lk.1).le (gllRefWeights_pos hp lk.2).le)
      (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [cellAvg2D_def, ← one_mul m, ← hsum2D, Finset.sum_mul]
    exact Finset.sum_le_sum fun lk _ ↦ mul_le_mul_of_nonneg_left (hlo i j lk) (hw2 lk)
  · rw [cellAvg2D_def, ← one_mul M, ← hsum2D, Finset.sum_mul]
    exact Finset.sum_le_sum fun lk _ ↦ mul_le_mul_of_nonneg_left (hhi i j lk) (hw2 lk)

/-! ### Exact Table 2 (`tab:lower_bounds_d`) values for `p = 1` and `p = 2` -/

private theorem gllDiffMatrix_one_apply (m k : Fin 2) :
    gllDiffMatrix 1 m k = if k = 0 then -(1 / 2 : ℝ) else 1 / 2 := by
  have hrow := sum_gllDiffMatrix_row 1 m
  have hlin := congrFun (gllDiffMatrix_mulVec_eval_poly (P := 1) (p := Polynomial.X) (by simp)) m
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gllRefNodes_zero 1,
    show (1 : Fin 2) = Fin.last 1 from rfl, gllRefNodes_last (P := 1) (by decide)] at hlin
  rw [Fin.sum_univ_two] at hrow
  simp only [Polynomial.eval_X, Polynomial.derivative_X, Polynomial.eval_one] at hlin
  change gllDiffMatrix 1 m 0 * (-1) + gllDiffMatrix 1 m 1 * 1 = 1 at hlin
  match k with
  | 0 => simp only [↓reduceIte]; linarith
  | 1 => simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; linarith

private theorem gllRefWeights_one (k : Fin 2) : gllRefWeights 1 k = 1 := by
  have h0 := gll_sbp_diag (p := 1) (by decide) 0
  have h1 := gll_sbp_diag (p := 1) (by decide) 1
  rw [gllDiffMatrix_one_apply] at h0 h1
  match k with
  | 0 =>
    simp only [show (0 : Fin 2) ≠ Fin.last 1 by decide, ↓reduceIte, sub_zero, zero_add] at h0
    linarith
  | 1 =>
    have h1' : -(gllRefWeights 1 1 * (1 / 2 : ℝ) - 1) = 1 / 2 := by
      simpa [show (1 : Fin 2) = Fin.last 1 from rfl] using h1
    linarith

/-- Exact Table 2 (`tab:lower_bounds_d`) value for `p = 1`: `d_min(1) = 1`. -/
theorem graphViscosityMinCoeff_one : graphViscosityMinCoeff 1 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [graphViscosityMinCoeff_le_iff (by decide)]
    intro k m hkm
    rw [gllRefWeights_one, gllDiffMatrix_one_apply]
    match k, m with
    | 0, 0 => exact absurd rfl hkm
    | 0, 1 => norm_num
    | 1, 0 => norm_num
    | 1, 1 => exact absurd rfl hkm
  · have h := (graphViscosityMinCoeff_le_iff (p := 1) (by decide) (graphViscosityMinCoeff 1)).mp
      le_rfl 0 1 (by decide)
    rw [gllRefWeights_one, gllDiffMatrix_one_apply] at h; norm_num at h; exact h

private theorem gllDiffMatrix_two_entries (m : Fin 3) :
    gllDiffMatrix 2 m 0 = gllRefNodes 2 m - 1 / 2 ∧
    gllDiffMatrix 2 m 1 = -2 * gllRefNodes 2 m ∧
    gllDiffMatrix 2 m 2 = gllRefNodes 2 m + 1 / 2 := by
  have h0 := sum_gllDiffMatrix_row 2 m
  have h1 := congrFun (gllDiffMatrix_mulVec_eval_poly (P := 2) (p := Polynomial.X) (by simp)) m
  have h2 := congrFun (gllDiffMatrix_mulVec_eval_poly (P := 2) (p := Polynomial.X ^ 2) (by simp)) m
  rw [Fin.sum_univ_three] at h0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gllRefNodes_zero 2, gllRefNodes_two_one,
    show (2 : Fin 3) = Fin.last 2 from rfl, gllRefNodes_last (P := 2) (by decide)] at h1 h2
  simp only [Polynomial.eval_X, Polynomial.derivative_X, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.eval_mul,
    Polynomial.eval_C] at h1 h2
  change gllDiffMatrix 2 m 0 * (-1) + gllDiffMatrix 2 m 1 * 0 + gllDiffMatrix 2 m 2 * 1 = 1 at h1
  have h2' : gllDiffMatrix 2 m 0 + gllDiffMatrix 2 m 2 = 2 * gllRefNodes 2 m := by
    change gllDiffMatrix 2 m 0 * (-1) ^ 2 + gllDiffMatrix 2 m 1 * 0 ^ 2 +
      gllDiffMatrix 2 m 2 * 1 ^ 2 = 2 * gllRefNodes 2 m ^ (2 - 1) at h2
    simpa using h2
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem gllRefWeights_two :
    gllRefWeights 2 0 = 1 / 3 ∧ gllRefWeights 2 1 = 4 / 3 ∧ gllRefWeights 2 2 = 1 / 3 := by
  have h0 := gll_sbp_diag (p := 2) (by decide) 0
  have h2 := gll_sbp_diag (p := 2) (by decide) 2
  have hsum := sum_gllRefWeights (N := 2) (by decide)
  rw [Fin.sum_univ_three] at hsum
  obtain ⟨hd00, _, _⟩ := gllDiffMatrix_two_entries 0
  obtain ⟨_, _, hd22⟩ := gllDiffMatrix_two_entries 2
  rw [gllRefNodes_zero 2] at hd00
  have hn2 : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by decide)
  rw [hn2] at hd22
  have h0' : -(gllRefWeights 2 0 * gllDiffMatrix 2 0 0) = 1 / 2 := by
    simpa [show (0 : Fin 3) ≠ Fin.last 2 by decide] using h0
  have h2' : -(gllRefWeights 2 2 * gllDiffMatrix 2 2 2 - 1) = 1 / 2 := by
    simpa [show (2 : Fin 3) = Fin.last 2 from rfl] using h2
  rw [hd00] at h0'; rw [hd22] at h2'
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Exact Table 2 (`tab:lower_bounds_d`) value for `p = 2`: `d_min(2) = 3`. -/
theorem graphViscosityMinCoeff_two : graphViscosityMinCoeff 2 = 3 := by
  obtain ⟨hw0, hw1, hw2⟩ := gllRefWeights_two
  have hn0 : gllRefNodes 2 0 = -1 := gllRefNodes_zero 2
  have hn1 : gllRefNodes 2 1 = 0 := gllRefNodes_two_one
  have hn2 : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by decide)
  refine le_antisymm ?_ ?_
  · rw [graphViscosityMinCoeff_le_iff (by decide)]
    intro k m hkm
    obtain ⟨hd0, hd1, hd2⟩ := gllDiffMatrix_two_entries m
    match k, m with
    | 0, 0 => exact absurd rfl hkm
    | 0, 1 => rw [hw0, hd0, hn1]; norm_num
    | 0, 2 => rw [hw0, hd0, hn2]; norm_num
    | 1, 0 => rw [hw1, hd1, hn0]; norm_num
    | 1, 1 => exact absurd rfl hkm
    | 1, 2 => rw [hw1, hd1, hn2]; norm_num
    | 2, 0 => rw [hw2, hd2, hn0]; norm_num
    | 2, 1 => rw [hw2, hd2, hn1]; norm_num
    | 2, 2 => exact absurd rfl hkm
  · have h := (graphViscosityMinCoeff_le_iff (p := 2) (by decide) (graphViscosityMinCoeff 2)).mp
      le_rfl 0 1 (by decide)
    obtain ⟨hd0, _, _⟩ := gllDiffMatrix_two_entries 1
    rw [hw0, hd0, hn1] at h; norm_num at h; exact h

end

end Papers.arxiv_2310_19521
