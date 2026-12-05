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
# 3D Implicit DGSEM, Graph Viscosity M-Matrix Property, and 3D FCT Limiter

This module formalizes Appendix C.1 (3D space-time discretization, Kronecker vector form,
conservation, quadratic dissipation, diagonal-block invertibility, and M-matrix maximum principle)
and Appendix C.2 (3D FCT antidiffusive fluxes, Zalesak/Guermond limiting, explicit interface DOF
update, cell-average maximum principle, conservation, and an erratum counterexample to the
printed unscaled/sign-flipped 3D fluxes) of `arXiv:2310.19521`.

## Main declarations
- Appendix C.1: `graphViscosity3D_eq_kronecker`, `isDGSEM3DSolution_iff_kronecker`,
  `sum_graphViscosity3D_eq_zero`, `dotProduct_graphViscosity3D_nonneg`,
  `cellAvg3D_eq_of_isDGSEM3DSolution`, `globalMass3D`, `globalMatrix3D`, `flatten3D`,
  `isDGSEM3DSolution_iff_globalMatrix3D`, `blockL3Dv_mul_mass_isNonsingularMMatrix`,
  `isUnit_blockL3Dv_mul_mass_of_minCoeff`, `globalMatrix3D_isZMatrix`,
  `globalMatrix3D_strictlyRowDiagDominant`, `globalMatrix3D_isNonsingularMMatrix`,
  `dgsem3D_gv_mp`
- Appendix C.2: `fctFlux3DLeft`, `fctFlux3DRight`, `fctFlux3DBottom`, `fctFlux3DTop`,
  `fctFlux3DBack`, `fctFlux3DFront`, `cellAvg3D_ho_sub_lo_eq_sum_fctFlux`,
  `fctPMinus3D`, `fctPPlus3D`, `fctQMinus3D`, `fctQPlus3D`, `fctLMinus3D`, `fctLPlus3D`,
  `fctEdgeL3DLeft`, `fctEdgeL3DRight`, `fctEdgeL3DBottom`, `fctEdgeL3DTop`,
  `fctEdgeL3DBack`, `fctEdgeL3DFront`, `fctLimitedDOF3D`, `cellAvg3D_fctLimitedDOF3D`,
  `cellAvg3D_fctLimitedDOF3D_mem_Icc`, `fctEdgeL3D_symm_x`, `fctEdgeL3D_symm_y`,
  `fctEdgeL3D_symm_z`, `sum_vol_cellAvg3D_fctLimitedDOF3D_eq`,
  `sum_cellAvg3D_fctLimitedDOF3D_eq_uniform`,
  `erratum_3D_fct_flux_missing_sign_cfl_counterexample`

## Source correspondence
- Appendix C.1 (`app:3D_DGSEM_scheme`): `eq:3D_discr_DGSEM_lin_vector_form`,
  `eq:3D_graph_viscosity`, and the M-matrix maximum principle under `eq:cond_on_dij_for_M_matrix`
- Appendix C.2 (`app:3D_DGSEM_scheme`): 3D explicit interface DOF update, Zalesak/Guermond
  FCT limiter, cell-average bounds, and conservation in `arXiv:2310.19521`.

## Formalization Notes
In Appendix C.2, the printed 3D antidiffusive fluxes omit the CFL factors `λ_{x_i}`, `λ_{y_j}`,
`λ_{z_k}` and carry the opposite sign on the positive-face terms (`+ (UHO - ULO)` instead of
`λ (-UHO + ULO)`). `erratum_3D_fct_flux_missing_sign_cfl_counterexample` exhibits a `p = 1`
3D solution on a uniform mesh where the literal printed fluxes violate the cell-average flux
balance identity, whereas the sign- and CFL-corrected fluxes satisfy it identically
(`cellAvg3D_ho_sub_lo_eq_sum_fctFlux`).
-/

namespace Papers.arxiv_2310_19521

open scoped Matrix Kronecker Polynomial
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

public section

/-! ### Helper identities for 1D weights and 3D Kronecker operators -/

private theorem sum_half_weights3D {p : ℕ} (hp : 1 ≤ p) :
    ∑ m : Fin (p + 1), gllRefWeights p m / 2 = 1 := by
  rw [← Finset.sum_div, sum_gllRefWeights hp]; norm_num

private theorem one_sub_P_mul_mass_apply3D (p : ℕ) (k m : Fin (p + 1)) :
    (((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) -
        Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ (1 : ℝ))) * massMatrix1D p) k m =
      (if k = m then gllRefWeights p m / 2 else 0) -
        (gllRefWeights p k / 2) * (gllRefWeights p m / 2) := by
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    weightVec_apply, massMatrix1D_apply, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, sub_mul, ite_mul, one_mul, zero_mul]

private theorem calLMatrix_mul_mass_apply3D {p : ℕ} (hp : 1 ≤ p) (k m : Fin (p + 1)) :
    (calLMatrix p * massMatrix1D p) k m =
      (gllRefWeights p m / 2) * gllDiffMatrix p m k -
        if k = Fin.last p ∧ m = Fin.last p then 1 / 2 else 0 := by
  have hwp : gllRefWeights p (Fin.last p) ≠ 0 := (gllRefWeights_pos hp (Fin.last p)).ne'
  simp only [Matrix.mul_apply, calLMatrix_apply, massMatrix1D_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_mul]
  by_cases hkm : k = Fin.last p ∧ m = Fin.last p
  · rcases hkm with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    have hinv : (gllRefWeights p (Fin.last p))⁻¹ * (gllRefWeights p (Fin.last p) / 2) = 1 / 2 :=
      by field_simp [hwp]
    rw [hinv]; ring
  · simp only [hkm, ↓reduceIte, zero_mul]; ring

private theorem sum_ite_const {ι : Type*} [Fintype ι] (P : Prop) [Decidable P] (f : ι → ℝ) :
    ∑ x : ι, (if P then f x else 0) = if P then ∑ x, f x else 0 := by split_ifs <;> simp

private theorem kron3_mass_mulVec_x (p : ℕ) (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) (r m l : Fin (p + 1)) :
    (((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ A) *ᵥ U) ((r, m), l) =
      (gllRefWeights p r / 2) * (gllRefWeights p m / 2) * ∑ q, A l q * U ((r, m), q) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, massMatrix1D_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_const, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring

private theorem kron3_mass_mulVec_y (p : ℕ) (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) (r m l : Fin (p + 1)) :
    (((massMatrix1D p ⊗ₖ A) ⊗ₖ massMatrix1D p) *ᵥ U) ((r, m), l) =
      (gllRefWeights p r / 2) * (gllRefWeights p l / 2) * ∑ q, A m q * U ((r, q), l) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, massMatrix1D_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_const, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring

private theorem kron3_mass_mulVec_z (p : ℕ) (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) (r m l : Fin (p + 1)) :
    (((A ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ U) ((r, m), l) =
      (gllRefWeights p m / 2) * (gllRefWeights p l / 2) * ∑ q, A r q * U ((q, m), l) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, massMatrix1D_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring

private theorem mass3D_mulVec (p : ℕ) (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) :
    (((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ U) rml =
      (gllRefWeights p rml.2 * gllRefWeights p rml.1.2 * gllRefWeights p rml.1.1 / 8) *
        U rml := by
  rcases rml with ⟨⟨r, m⟩, l⟩; rw [kron3_mass_mulVec_x]
  simp only [massMatrix1D_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]; ring

private theorem blockL3Dv_decomp (p : ℕ) (d lamX lamY lamZ : ℝ) :
    blockL3Dv p d lamX lamY lamZ =
      let I : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1
      let Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
        1 - Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)
      blockL3D p lamX lamY lamZ +
        (2 * d) • (lamX • ((I ⊗ₖ I) ⊗ₖ Q) + lamY • ((I ⊗ₖ Q) ⊗ₖ I) +
          lamZ • ((Q ⊗ₖ I) ⊗ₖ I)) := by
  rw [blockL3Dv_def, blockL3D0_def]
  ext ⟨⟨r1, m1⟩, l1⟩ ⟨⟨r2, m2⟩, l2⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases hr : r1 = r2 <;> by_cases hm : m1 = m2 <;> by_cases hl : l1 = l2 <;>
    simp [hr, hm, hl] <;> ring

/-! ### Appendix C.1: 3D Kronecker Form, Conservation, Dissipation, and M-Matrix Property -/

/-- Matrix Kronecker representation of the 3D graph viscosity operator (`eq:3D_graph_viscosity`).
-/
theorem graphViscosity3D_eq_kronecker {p : ℕ} (hp : 1 ≤ p) (d lamX lamY lamZ : ℝ)
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    graphViscosity3D p d lamX lamY lamZ U =
      (2 * d) • ((lamX • ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ
          (massMatrix1D p -
            Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1) * massMatrix1D p)) +
        lamY • ((massMatrix1D p ⊗ₖ
          (massMatrix1D p -
            Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1) * massMatrix1D p)) ⊗ₖ
          massMatrix1D p) +
        lamZ • (((massMatrix1D p -
          Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1) * massMatrix1D p) ⊗ₖ
          massMatrix1D p) ⊗ₖ massMatrix1D p)) *ᵥ U) := by
  set Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    1 - Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ 1)
  have hMsub : massMatrix1D p -
      Matrix.vecMulVec (weightVec p) (fun _ : Fin (p + 1) ↦ (1 : ℝ)) * massMatrix1D p =
      Q * massMatrix1D p := by dsimp [Q]; rw [sub_mul, one_mul]
  have h1D : ∀ (f : Fin (p + 1) → ℝ) (k : Fin (p + 1)),
      ∑ q, (Q * massMatrix1D p) k q * f q =
        (gllRefWeights p k / 2) * ∑ q, (gllRefWeights p q / 2) * (f k - f q) := fun f k ↦ by
    simp only [Q, one_sub_P_mul_mass_apply3D, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_sub, ← Finset.sum_mul,
      sum_half_weights3D hp, one_mul]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  ext ⟨⟨r, m⟩, l⟩
  rw [hMsub, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, kron3_mass_mulVec_x, kron3_mass_mulVec_y,
    kron3_mass_mulVec_z, graphViscosity3D_apply]
  rw [h1D (fun q ↦ U ((r, m), q)) l, h1D (fun q ↦ U ((r, q), l)) m,
    h1D (fun q ↦ U ((q, m), l)) r]; ring

private theorem blockL3Dv_mul_mass_mulVec {p : ℕ} (hp : 1 ≤ p) (d lamX lamY lamZ : ℝ)
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) :
    ((blockL3Dv p d lamX lamY lamZ *
        ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)) *ᵥ U) rml =
      (gllRefWeights p rml.2 * gllRefWeights p rml.1.2 * gllRefWeights p rml.1.1 / 8) * U rml -
        (gllRefWeights p rml.1.2 * gllRefWeights p rml.1.1 / 4) * lamX *
          (∑ q, gllRefWeights p q * gllDiffMatrix p q rml.2 * U (rml.1, q) -
            if rml.2 = Fin.last p then U (rml.1, Fin.last p) else 0) -
        (gllRefWeights p rml.2 * gllRefWeights p rml.1.1 / 4) * lamY *
          (∑ q, gllRefWeights p q * gllDiffMatrix p q rml.1.2 * U ((rml.1.1, q), rml.2) -
            if rml.1.2 = Fin.last p then U ((rml.1.1, Fin.last p), rml.2) else 0) -
        (gllRefWeights p rml.2 * gllRefWeights p rml.1.2 / 4) * lamZ *
          (∑ q, gllRefWeights p q * gllDiffMatrix p q rml.1.1 * U ((q, rml.1.2), rml.2) -
            if rml.1.1 = Fin.last p then U ((Fin.last p, rml.1.2), rml.2) else 0) +
        graphViscosity3D p d lamX lamY lamZ U rml := by
  rcases rml with ⟨⟨r, m⟩, l⟩; dsimp only
  have h1D : ∀ (f : Fin (p + 1) → ℝ) (k : Fin (p + 1)),
      ∑ q, (calLMatrix p * massMatrix1D p) k q * f q =
        (1 / 2 : ℝ) * (∑ q, gllRefWeights p q * gllDiffMatrix p q k * f q -
          if k = Fin.last p then f (Fin.last p) else 0) := fun f k ↦ by
    simp_rw [calLMatrix_mul_mass_apply3D hp, sub_mul, Finset.sum_sub_distrib]
    have hbd : ∑ q, (if k = Fin.last p ∧ q = Fin.last p then (1 / 2 : ℝ) else 0) * f q =
        (1 / 2 : ℝ) * (if k = Fin.last p then f (Fin.last p) else 0) := by
      by_cases hk : k = Fin.last p <;> simp [hk, ite_mul, Finset.sum_ite_eq']
    rw [hbd, mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [blockL3Dv_decomp, add_mul, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mul,
    Matrix.smul_mulVec]
  congr 1
  · rw [blockL3D_def]
    simp only [sub_mul, Matrix.smul_mul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      ← Matrix.mul_kronecker_mul, one_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mass3D_mulVec]
    rw [kron3_mass_mulVec_x, kron3_mass_mulVec_y, kron3_mass_mulVec_z,
      h1D (fun q ↦ U ((r, m), q)) l, h1D (fun q ↦ U ((r, q), l)) m,
      h1D (fun q ↦ U ((q, m), l)) r]; ring
  · simp only [add_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, sub_mul, one_mul]
    exact congrFun (graphViscosity3D_eq_kronecker hp d lamX lamY lamZ U).symm ((r, m), l)

private theorem sum_single_vecMulVec (p : ℕ) (k : Fin (p + 1)) (f : Fin (p + 1) → ℝ) :
    ∑ q, Matrix.vecMulVec (Pi.single 0 (1 : ℝ)) (Pi.single (Fin.last p) 1) k q * f q =
      if k = 0 then f (Fin.last p) else 0 := by
  simp only [Matrix.vecMulVec_apply, Pi.single_apply]
  by_cases hk : k = 0 <;> simp [hk, ite_mul, Finset.sum_ite_eq']

private theorem inflowX3D_mulVec (p : ℕ) (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) :
    (((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ
        Matrix.vecMulVec (Pi.single 0 (1 : ℝ)) (Pi.single (Fin.last p) 1)) *ᵥ U) rml =
      (gllRefWeights p rml.1.2 * gllRefWeights p rml.1.1 / 4) *
        (if rml.2 = 0 then U (rml.1, Fin.last p) else 0) := by
  rcases rml with ⟨⟨r, m⟩, l⟩
  rw [kron3_mass_mulVec_x, sum_single_vecMulVec p l (fun q ↦ U ((r, m), q))]; ring

private theorem inflowY3D_mulVec (p : ℕ) (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) :
    (((massMatrix1D p ⊗ₖ Matrix.vecMulVec (Pi.single 0 (1 : ℝ)) (Pi.single (Fin.last p) 1)) ⊗ₖ
        massMatrix1D p) *ᵥ U) rml =
      (gllRefWeights p rml.2 * gllRefWeights p rml.1.1 / 4) *
        (if rml.1.2 = 0 then U ((rml.1.1, Fin.last p), rml.2) else 0) := by
  rcases rml with ⟨⟨r, m⟩, l⟩
  rw [kron3_mass_mulVec_y, sum_single_vecMulVec p m (fun q ↦ U ((r, q), l))]; ring

private theorem inflowZ3D_mulVec (p : ℕ) (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) :
    (((Matrix.vecMulVec (Pi.single 0 (1 : ℝ)) (Pi.single (Fin.last p) 1) ⊗ₖ
        massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ U) rml =
      (gllRefWeights p rml.2 * gllRefWeights p rml.1.2 / 4) *
        (if rml.1.1 = 0 then U ((Fin.last p, rml.1.2), rml.2) else 0) := by
  rcases rml with ⟨⟨r, m⟩, l⟩
  rw [kron3_mass_mulVec_z, sum_single_vecMulVec p r (fun q ↦ U ((q, m), l))]; ring

/-- Equivalence of the componentwise 3D implicit DGSEM scheme with graph viscosity and its
Kronecker vector form (`eq:3D_discr_DGSEM_lin_vector_form`). -/
theorem isDGSEM3DSolution_iff_kronecker {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {p : ℕ} (hp : 1 ≤ p) (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (lamZ : Fin Nz → ℝ)
    (d : Fin Nx → Fin Ny → Fin Nz → ℝ)
    (Un Un1 : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    IsDGSEM3DSolution p lamX lamY lamZ d Un Un1 ↔
      ∀ (i : Fin Nx) (j : Fin Ny) (k : Fin Nz),
        (blockL3Dv p (d i j k) (lamX i) (lamY j) (lamZ k) *
            ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)) *ᵥ Un1 i j k -
          lamX i • (((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ
            Matrix.vecMulVec (Pi.single 0 1) (Pi.single (Fin.last p) 1)) *ᵥ Un1 (i - 1) j k) -
          lamY j • (((massMatrix1D p ⊗ₖ
            Matrix.vecMulVec (Pi.single 0 1) (Pi.single (Fin.last p) 1)) ⊗ₖ
            massMatrix1D p) *ᵥ Un1 i (j - 1) k) -
          lamZ k • (((Matrix.vecMulVec (Pi.single 0 1) (Pi.single (Fin.last p) 1) ⊗ₖ
            massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ Un1 i j (k - 1)) =
          ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ Un i j k := by
  rw [isDGSEM3DSolution_def]
  constructor
  · intro h i j k; ext rml
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, blockL3Dv_mul_mass_mulVec hp,
      inflowX3D_mulVec, inflowY3D_mulVec, inflowZ3D_mulVec, mass3D_mulVec]
    linarith [h i j k rml]
  · intro h i j k rml
    have hrml := congrFun (h i j k) rml
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, blockL3Dv_mul_mass_mulVec hp,
      inflowX3D_mulVec, inflowY3D_mulVec, inflowZ3D_mulVec, mass3D_mulVec] at hrml
    linarith

private theorem sum_antisym_zero3D {p : ℕ} (w f : Fin (p + 1) → ℝ) :
    ∑ k : Fin (p + 1), ∑ m : Fin (p + 1), w k * w m * (f k - f m) = 0 := by
  have hswap : ∑ k : Fin (p + 1), ∑ m : Fin (p + 1), w k * w m * (f k - f m) =
      -(∑ k : Fin (p + 1), ∑ m : Fin (p + 1), w k * w m * (f k - f m)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  linarith

private theorem sum_quad_sym3D {p : ℕ} (w f : Fin (p + 1) → ℝ) :
    ∑ k : Fin (p + 1), ∑ m : Fin (p + 1), w k * w m * (f k * (f k - f m)) =
      ∑ k : Fin (p + 1), ∑ m : Fin (p + 1), w k * w m * ((f k - f m) ^ 2 / 2) := by
  have hdiff := sum_antisym_zero3D w (fun k ↦ f k ^ 2)
  have hpt : ∀ k m, w k * w m * (f k * (f k - f m)) =
      w k * w m * ((f k - f m) ^ 2 / 2) + (1 / 2) * (w k * w m * (f k ^ 2 - f m ^ 2)) :=
    fun k m ↦ by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hdiff, mul_zero, add_zero]

/-- Conservation of the 3D graph viscosity term: `∑_{l, m, r} V_{ijk}^{lmr} = 0`. -/
theorem sum_graphViscosity3D_eq_zero (p : ℕ) (d lamX lamY lamZ : ℝ)
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    ∑ rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
      graphViscosity3D p d lamX lamY lamZ U rml = 0 := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have hsplit : ∀ r m l, graphViscosity3D p d lamX lamY lamZ U ((r, m), l) =
      d * lamX * (gllRefWeights p r * gllRefWeights p m / 8) *
        (∑ q, gllRefWeights p l * gllRefWeights p q * (U ((r, m), l) - U ((r, m), q))) +
      d * lamY * (gllRefWeights p r * gllRefWeights p l / 8) *
        (∑ q, gllRefWeights p m * gllRefWeights p q * (U ((r, m), l) - U ((r, q), l))) +
      d * lamZ * (gllRefWeights p m * gllRefWeights p l / 8) *
        (∑ q, gllRefWeights p r * gllRefWeights p q * (U ((r, m), l) - U ((q, m), l))) :=
    fun r m l ↦ by
      rw [graphViscosity3D_apply, mul_add, mul_add]; congr 1
      · congr 1 <;> simp_rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun q _ ↦ by ring
      · simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  refine Eq.trans ?_ (by ring : (0 : ℝ) + 0 + 0 = 0); congr 1
  · congr 1
    · exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun m _ ↦ by
        rw [← Finset.mul_sum, sum_antisym_zero3D (gllRefWeights p) (fun l ↦ U ((r, m), l)),
          mul_zero]
    · refine Finset.sum_eq_zero fun r _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [← Finset.mul_sum, sum_antisym_zero3D (gllRefWeights p) (fun m ↦ U ((r, m), l)),
          mul_zero]
  · rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun m _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [← Finset.mul_sum, sum_antisym_zero3D (gllRefWeights p) (fun r ↦ U ((r, m), l)), mul_zero]

/-- Nonnegativity of the 3D graph viscosity quadratic form `U · V ≥ 0`. -/
theorem dotProduct_graphViscosity3D_nonneg {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ lamX) (hy : 0 ≤ lamY) (hz : 0 ≤ lamZ)
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    0 ≤ U ⬝ᵥ graphViscosity3D p d lamX lamY lamZ U := by
  have hw := fun a ↦ (gllRefWeights_pos hp a).le
  have h1d : ∀ f : Fin (p + 1) → ℝ,
      0 ≤ ∑ k, ∑ q, gllRefWeights p k * gllRefWeights p q * (f k * (f k - f q)) := fun f ↦ by
    rw [sum_quad_sym3D]
    exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun q _ ↦ by
      have hk := hw k; have hq := hw q; positivity
  rw [dotProduct, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have hL : ∀ r m l, U ((r, m), l) * graphViscosity3D p d lamX lamY lamZ U ((r, m), l) =
      d * lamX * (gllRefWeights p r * gllRefWeights p m / 8) *
        (∑ q, gllRefWeights p l * gllRefWeights p q *
          (U ((r, m), l) * (U ((r, m), l) - U ((r, m), q)))) +
      d * lamY * (gllRefWeights p r * gllRefWeights p l / 8) *
        (∑ q, gllRefWeights p m * gllRefWeights p q *
          (U ((r, m), l) * (U ((r, m), l) - U ((r, q), l)))) +
      d * lamZ * (gllRefWeights p m * gllRefWeights p l / 8) *
        (∑ q, gllRefWeights p r * gllRefWeights p q *
          (U ((r, m), l) * (U ((r, m), l) - U ((q, m), l)))) := fun r m l ↦ by
    rw [graphViscosity3D_apply, mul_add, mul_add, mul_add, mul_add]; congr 1
    · congr 1 <;> simp_rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun q _ ↦ by ring
    · simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hL, Finset.sum_add_distrib]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun m _ ↦ ?_; rw [← Finset.mul_sum]
    have h1 := hw r; have h2 := hw m; exact mul_nonneg (by positivity) (h1d fun l ↦ U ((r, m), l))
  · refine Finset.sum_nonneg fun r _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun l _ ↦ ?_; rw [← Finset.mul_sum]
    have h1 := hw r; have h2 := hw l; exact mul_nonneg (by positivity) (h1d fun m ↦ U ((r, m), l))
  · rw [Finset.sum_comm]; refine Finset.sum_nonneg fun m _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun l _ ↦ ?_; rw [← Finset.mul_sum]
    have h1 := hw m; have h2 := hw l; exact mul_nonneg (by positivity) (h1d fun r ↦ U ((r, m), l))

private theorem sum_advection1D_3D (p : ℕ) (f : Fin (p + 1) → ℝ) (uIn : ℝ) :
    ∑ k : Fin (p + 1),
      (∑ q : Fin (p + 1), gllRefWeights p q * gllDiffMatrix p q k * f q -
        (if k = Fin.last p then f (Fin.last p) else 0) +
        (if k = 0 then uIn else 0)) = uIn - f (Fin.last p) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
  have hvol : ∑ q, ∑ k, gllRefWeights p q * gllDiffMatrix p q k * f q = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by
      simp_rw [show ∀ k, gllRefWeights p q * gllDiffMatrix p q k * f q =
        (gllRefWeights p q * f q) * gllDiffMatrix p q k from fun k ↦ by ring,
        ← Finset.mul_sum, sum_gllDiffMatrix_row p q, mul_zero]
  rw [hvol, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; ring

/-- 3D cell-averaged balance equation, valid for both the high-order (`d = 0`) and low-order
graph-viscosity schemes (Appendix C.1). -/
theorem cellAvg3D_eq_of_isDGSEM3DSolution {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {p : ℕ} {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    {d : Fin Nx → Fin Ny → Fin Nz → ℝ}
    {Un Un1 : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ}
    (hsol : IsDGSEM3DSolution p lamX lamY lamZ d Un Un1)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    cellAvg3D p (Un1 i j k) - cellAvg3D p (Un i j k) +
      (lamX i / 4) * ∑ r : Fin (p + 1), ∑ m : Fin (p + 1),
        gllRefWeights p r * gllRefWeights p m *
          (Un1 i j k ((r, m), Fin.last p) - Un1 (i - 1) j k ((r, m), Fin.last p)) +
      (lamY j / 4) * ∑ r : Fin (p + 1), ∑ l : Fin (p + 1),
        gllRefWeights p r * gllRefWeights p l *
          (Un1 i j k ((r, Fin.last p), l) - Un1 i (j - 1) k ((r, Fin.last p), l)) +
      (lamZ k / 4) * ∑ m : Fin (p + 1), ∑ l : Fin (p + 1),
        gllRefWeights p m * gllRefWeights p l *
          (Un1 i j k ((Fin.last p, m), l) - Un1 i j (k - 1) ((Fin.last p, m), l)) = 0 := by
  have hsum := Finset.sum_eq_zero (s := Finset.univ) fun rml _ ↦
    (isDGSEM3DSolution_def p lamX lamY lamZ d Un Un1).mp hsol i j k rml
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sum_graphViscosity3D_eq_zero, add_zero] at hsum
  suffices h : (cellAvg3D p (Un1 i j k) - cellAvg3D p (Un i j k)) -
      (-(lamX i / 4) * ∑ r, ∑ m, gllRefWeights p r * gllRefWeights p m *
        (Un1 i j k ((r, m), Fin.last p) - Un1 (i - 1) j k ((r, m), Fin.last p))) -
      (-(lamY j / 4) * ∑ r, ∑ l, gllRefWeights p r * gllRefWeights p l *
        (Un1 i j k ((r, Fin.last p), l) - Un1 i (j - 1) k ((r, Fin.last p), l))) -
      (-(lamZ k / 4) * ∑ m, ∑ l, gllRefWeights p m * gllRefWeights p l *
        (Un1 i j k ((Fin.last p, m), l) - Un1 i j (k - 1) ((Fin.last p, m), l))) = 0 by linarith
  refine Eq.trans ?_ hsum; congr 1
  · congr 1
    · congr 1
      · rw [cellAvg3D_def, cellAvg3D_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun rml _ ↦ by ring
      · symm; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← Finset.mul_sum, sum_advection1D_3D]; ring
    · symm; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← Finset.mul_sum, sum_advection1D_3D]; ring
  · symm; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← Finset.mul_sum, sum_advection1D_3D]; ring

/-! ### Global 3D Matrix, Diagonal Block Invertibility, and M-Matrix Maximum Principle -/

/-- Global 3D mass matrix `𝕄_{3d}` indexed by `(((i, j), k), ((r, m), l))`. -/
noncomputable def globalMass3D {Nx Ny Nz : ℕ} (p : ℕ) :
    Matrix (((Fin Nx × Fin Ny) × Fin Nz) × ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)))
      (((Fin Nx × Fin Ny) × Fin Nz) × ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))) ℝ :=
  Matrix.diagonal fun idx ↦
    gllRefWeights p idx.2.2 * gllRefWeights p idx.2.1.2 * gllRefWeights p idx.2.1.1 / 8

theorem globalMass3D_def {Nx Ny Nz : ℕ} (p : ℕ) :
    globalMass3D (Nx := Nx) (Ny := Ny) (Nz := Nz) p =
      Matrix.diagonal fun idx ↦
        gllRefWeights p idx.2.2 * gllRefWeights p idx.2.1.2 * gllRefWeights p idx.2.1.1 / 8 :=
  by rfl

/-- Global 3D linear system matrix `𝔸_{3d}` for `eq:3D_discr_DGSEM_lin_vector_form`. -/
noncomputable def globalMatrix3D {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (lamZ : Fin Nz → ℝ)
    (d : Fin Nx → Fin Ny → Fin Nz → ℝ) :
    Matrix (((Fin Nx × Fin Ny) × Fin Nz) × ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)))
      (((Fin Nx × Fin Ny) × Fin Nz) × ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))) ℝ :=
  Matrix.of fun r c ↦
    (if r.1 = c.1 then
      (blockL3Dv p (d r.1.1.1 r.1.1.2 r.1.2) (lamX r.1.1.1) (lamY r.1.1.2) (lamZ r.1.2) *
        ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)) r.2 c.2
    else 0) -
    (if c.1 = ((r.1.1.1 - 1, r.1.1.2), r.1.2) ∧
        r.2.1 = c.2.1 ∧ r.2.2 = 0 ∧ c.2.2 = Fin.last p then
      lamX r.1.1.1 * (gllRefWeights p r.2.1.2 * gllRefWeights p r.2.1.1 / 4) else 0) -
    (if c.1 = ((r.1.1.1, r.1.1.2 - 1), r.1.2) ∧
        r.2.1.1 = c.2.1.1 ∧ r.2.2 = c.2.2 ∧ r.2.1.2 = 0 ∧ c.2.1.2 = Fin.last p then
      lamY r.1.1.2 * (gllRefWeights p r.2.2 * gllRefWeights p r.2.1.1 / 4) else 0) -
    (if c.1 = ((r.1.1.1, r.1.1.2), r.1.2 - 1) ∧
        r.2.1.2 = c.2.1.2 ∧ r.2.2 = c.2.2 ∧ r.2.1.1 = 0 ∧ c.2.1.1 = Fin.last p then
      lamZ r.1.2 * (gllRefWeights p r.2.2 * gllRefWeights p r.2.1.2 / 4) else 0)

theorem globalMatrix3D_def {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (lamZ : Fin Nz → ℝ)
    (d : Fin Nx → Fin Ny → Fin Nz → ℝ) :
    globalMatrix3D p lamX lamY lamZ d =
      Matrix.of fun r c ↦
        (if r.1 = c.1 then
          (blockL3Dv p (d r.1.1.1 r.1.1.2 r.1.2) (lamX r.1.1.1) (lamY r.1.1.2) (lamZ r.1.2) *
            ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)) r.2 c.2
        else 0) -
        (if c.1 = ((r.1.1.1 - 1, r.1.1.2), r.1.2) ∧
            r.2.1 = c.2.1 ∧ r.2.2 = 0 ∧ c.2.2 = Fin.last p then
          lamX r.1.1.1 * (gllRefWeights p r.2.1.2 * gllRefWeights p r.2.1.1 / 4) else 0) -
        (if c.1 = ((r.1.1.1, r.1.1.2 - 1), r.1.2) ∧
            r.2.1.1 = c.2.1.1 ∧ r.2.2 = c.2.2 ∧ r.2.1.2 = 0 ∧ c.2.1.2 = Fin.last p then
          lamY r.1.1.2 * (gllRefWeights p r.2.2 * gllRefWeights p r.2.1.1 / 4) else 0) -
        (if c.1 = ((r.1.1.1, r.1.1.2), r.1.2 - 1) ∧
            r.2.1.2 = c.2.1.2 ∧ r.2.2 = c.2.2 ∧ r.2.1.1 = 0 ∧ c.2.1.1 = Fin.last p then
          lamZ r.1.2 * (gllRefWeights p r.2.2 * gllRefWeights p r.2.1.2 / 4) else 0) := by rfl

/-- Flattening a 3D element-DOF array into a global vector. -/
def flatten3D {Nx Ny Nz p : ℕ}
    (U : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    ((Fin Nx × Fin Ny) × Fin Nz) × ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) → ℝ :=
  fun idx ↦ U idx.1.1.1 idx.1.1.2 idx.1.2 idx.2

theorem flatten3D_def {Nx Ny Nz p : ℕ}
    (U : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    flatten3D U = fun idx ↦ U idx.1.1.1 idx.1.1.2 idx.1.2 idx.2 := by rfl

@[simp]
theorem flatten3D_apply {Nx Ny Nz p : ℕ}
    (U : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (idx : ((Fin Nx × Fin Ny) × Fin Nz) × ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))) :
    flatten3D U idx = U idx.1.1.1 idx.1.1.2 idx.1.2 idx.2 := by rfl

private theorem sum_ite_unique {ι : Type*} [Fintype ι] (P : ι → Prop)
    [DecidablePred P] (a : ι) (c : ℝ) (f : ι → ℝ) (hiff : ∀ x, P x ↔ x = a) :
    ∑ x : ι, (if P x then c else 0) * f x = c * f a := by
  classical
  simp_rw [show ∀ x : ι, (if P x then c else 0) * f x = if x = a then c * f x else 0 from
    fun x ↦ by by_cases hx : x = a <;> simp [hiff, hx]]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Equivalence between `IsDGSEM3DSolution` and the global matrix equation
`𝔸_{3d} U^{n+1} = 𝕄_{3d} U^n`. -/
theorem isDGSEM3DSolution_iff_globalMatrix3D {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {p : ℕ} (hp : 1 ≤ p) (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (lamZ : Fin Nz → ℝ)
    (d : Fin Nx → Fin Ny → Fin Nz → ℝ)
    (Un Un1 : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    IsDGSEM3DSolution p lamX lamY lamZ d Un Un1 ↔
      globalMatrix3D p lamX lamY lamZ d *ᵥ flatten3D Un1 = globalMass3D p *ᵥ flatten3D Un := by
  rw [isDGSEM3DSolution_iff_kronecker hp]
  set M3 := (massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p
  have hrow : ∀ (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) (r m l : Fin (p + 1)),
      (globalMatrix3D p lamX lamY lamZ d *ᵥ flatten3D Un1) (((i, j), k), ((r, m), l)) =
        ((blockL3Dv p (d i j k) (lamX i) (lamY j) (lamZ k) * M3) *ᵥ Un1 i j k) ((r, m), l) -
        lamX i * (((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ
          Matrix.vecMulVec (Pi.single 0 1) (Pi.single (Fin.last p) 1)) *ᵥ
          Un1 (i - 1) j k) ((r, m), l) -
        lamY j * (((massMatrix1D p ⊗ₖ
          Matrix.vecMulVec (Pi.single 0 1) (Pi.single (Fin.last p) 1)) ⊗ₖ
          massMatrix1D p) *ᵥ Un1 i (j - 1) k) ((r, m), l) -
        lamZ k * (((Matrix.vecMulVec (Pi.single 0 1) (Pi.single (Fin.last p) 1) ⊗ₖ
          massMatrix1D p) ⊗ₖ massMatrix1D p) *ᵥ Un1 i j (k - 1)) ((r, m), l) := by
    intro i j k r m l; rw [Matrix.mulVec, dotProduct]
    simp only [globalMatrix3D_def, Matrix.of_apply, flatten3D_apply, sub_mul,
      Finset.sum_sub_distrib, inflowX3D_mulVec, inflowY3D_mulVec, inflowZ3D_mulVec]
    congr 1
    · congr 1
      · congr 1
        · rw [Fintype.sum_prod_type]
          simp only [ite_mul, zero_mul, sum_ite_const, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]; rfl
        · by_cases hl : l = 0
          · subst hl
            rw [sum_ite_unique _ (((i - 1, j), k), ((r, m), Fin.last p)) _ _
              (fun ⟨_, ⟨_, _⟩⟩ ↦ by simp [Prod.ext_iff, eq_comm])]; simp only [↓reduceIte]; ring
          · simp [hl]
      · by_cases hm : m = 0
        · subst hm
          rw [sum_ite_unique _ (((i, j - 1), k), ((r, Fin.last p), l)) _ _
            (fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ by simp [Prod.ext_iff, eq_comm, and_comm, and_left_comm])]
          simp only [↓reduceIte]; ring
        · simp [hm]
    · by_cases hr : r = 0
      · subst hr
        rw [sum_ite_unique _ (((i, j), k - 1), ((Fin.last p, m), l)) _ _
          (fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ by simp [Prod.ext_iff, eq_comm, and_comm, and_left_comm])]
        simp only [↓reduceIte]; ring
      · simp [hr]
  have hrhs : ∀ i j k r m l,
      (globalMass3D p *ᵥ flatten3D Un) (((i, j), k), ((r, m), l)) = (M3 *ᵥ Un i j k) ((r, m), l) :=
    fun i j k r m l ↦ by
      rw [globalMass3D_def, Matrix.mulVec_diagonal, flatten3D_apply, mass3D_mulVec]
  constructor
  · intro h; ext ⟨⟨⟨i, j⟩, k⟩, ⟨⟨r, m⟩, l⟩⟩; rw [hrow, hrhs]
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun (h i j k) ((r, m), l)
  · intro h i j k; ext ⟨⟨r, m⟩, l⟩
    have h1 := congrFun h (((i, j), k), ((r, m), l)); rw [hrow, hrhs] at h1
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h1

private theorem blockL3Dv_mul_mass_apply {p : ℕ} (hp : 1 ≤ p) (d lamX lamY lamZ : ℝ)
    (r m l r' m' l' : Fin (p + 1)) :
    (blockL3Dv p d lamX lamY lamZ *
        ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)) ((r, m), l) ((r', m'), l') =
      (if r = r' ∧ m = m' ∧ l = l' then
        gllRefWeights p l * gllRefWeights p m * gllRefWeights p r / 8 +
          lamX * (gllRefWeights p m * gllRefWeights p r / 4) *
            (((if l = Fin.last p then (1 : ℝ) else 0) + (if l = 0 then 1 else 0)) / 2) +
          lamY * (gllRefWeights p l * gllRefWeights p r / 4) *
            (((if m = Fin.last p then (1 : ℝ) else 0) + (if m = 0 then 1 else 0)) / 2) +
          lamZ * (gllRefWeights p l * gllRefWeights p m / 4) *
            (((if r = Fin.last p then (1 : ℝ) else 0) + (if r = 0 then 1 else 0)) / 2) +
          (gllRefWeights p l * gllRefWeights p m * gllRefWeights p r / 4) * d *
            (lamX * (1 - gllRefWeights p l / 2) + lamY * (1 - gllRefWeights p m / 2) +
              lamZ * (1 - gllRefWeights p r / 2))
      else if r = r' ∧ m = m' ∧ l ≠ l' then
        -lamX * (gllRefWeights p m * gllRefWeights p r / 4) * gllRefWeights p l' *
          (gllDiffMatrix p l' l + (gllRefWeights p l / 2) * d)
      else if r = r' ∧ m ≠ m' ∧ l = l' then
        -lamY * (gllRefWeights p l * gllRefWeights p r / 4) * gllRefWeights p m' *
          (gllDiffMatrix p m' m + (gllRefWeights p m / 2) * d)
      else if r ≠ r' ∧ m = m' ∧ l = l' then
        -lamZ * (gllRefWeights p l * gllRefWeights p m / 4) * gllRefWeights p r' *
          (gllDiffMatrix p r' r + (gllRefWeights p r / 2) * d)
      else 0) := by
  rw [blockL3Dv_decomp, add_mul, blockL3D_def, sub_mul, sub_mul, sub_mul]
  simp only [add_mul, one_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, massMatrix1D_apply,
    calLMatrix_mul_mass_apply3D hp, one_sub_P_mul_mass_apply3D]
  have hsbp : ∀ a : Fin (p + 1),
      gllRefWeights p a / 2 * gllDiffMatrix p a a -
        (if a = Fin.last p then (1 / 2 : ℝ) else 0) =
      -(((if a = Fin.last p then (1 : ℝ) else 0) + (if a = 0 then 1 else 0)) / 4) := fun a ↦ by
    have h := gll_sbp_diag hp a
    by_cases hap : a = Fin.last p <;> simp only [hap, ↓reduceIte] at h ⊢ <;> linarith
  by_cases hr : r = r' <;> by_cases hm : m = m' <;> by_cases hl : l = l' <;>
    try (simp [hr, hm, hl]; done)
  · subst hr; subst hm; subst hl; simp only [↓reduceIte, and_self]; rw [hsbp l, hsbp m, hsbp r]
    ring
  · subst hr; subst hm
    have hnot : ¬(l = Fin.last p ∧ l' = Fin.last p) := fun ⟨h1, h2⟩ ↦ hl (h1.trans h2.symm)
    simp only [hl, hnot, ne_eq, not_false_eq_true, ↓reduceIte, and_false, true_and, mul_zero,
      sub_zero, zero_sub]; ring
  · subst hr; subst hl
    have hnot : ¬(m = Fin.last p ∧ m' = Fin.last p) := fun ⟨h1, h2⟩ ↦ hm (h1.trans h2.symm)
    simp only [hm, hnot, ne_eq, not_false_eq_true, ↓reduceIte, and_false, false_and,
      and_true, mul_zero, zero_mul, sub_zero, zero_sub]; ring
  · subst hm; subst hl
    have hnot : ¬(r = Fin.last p ∧ r' = Fin.last p) := fun ⟨h1, h2⟩ ↦ hr (h1.trans h2.symm)
    simp only [hr, hnot, ne_eq, not_false_eq_true, ↓reduceIte, false_and, and_true, mul_zero,
      zero_mul, sub_zero, zero_sub]; ring

private theorem blockL3Dv_mul_mass_isZMatrix {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlamZ : 0 ≤ lamZ) (hd : graphViscosityMinCoeff p ≤ d) :
    (blockL3Dv p d lamX lamY lamZ *
      ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro ⟨⟨r, m⟩, l⟩ ⟨⟨r', m'⟩, l'⟩ hne
  rw [blockL3Dv_mul_mass_apply hp]
  have hw := fun a ↦ (gllRefWeights_pos hp a).le
  have hfac : ∀ {a b : Fin (p + 1)}, a ≠ b →
      0 ≤ gllDiffMatrix p b a + (gllRefWeights p a / 2) * d := fun {a b} hab ↦ by
    have hcond := (graphViscosityMinCoeff_le_iff hp d).mp hd a b hab
    have h2 := (div_le_iff₀ (gllRefWeights_pos hp a)).mp
      (show -gllDiffMatrix p b a / gllRefWeights p a ≤ d / 2 by linarith)
    linarith
  have hneg : ∀ {c u v w f : ℝ}, 0 ≤ c → 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ f →
      -c * (u * v / 4) * w * f ≤ 0 := fun {c u v w _} hc hu hv hw' hf ↦ by
    have h1 : 0 ≤ c * (u * v / 4) * w := by positivity
    nlinarith
  by_cases hr : r = r' <;> by_cases hm : m = m' <;> by_cases hl : l = l' <;>
    try (simp [hr, hm, hl]; done)
  · exact (hne (Prod.ext (Prod.ext hr hm) hl)).elim
  · simp only [hr, hm, hl, ne_eq, not_false_eq_true, and_false, and_self, ↓reduceIte]
    exact hneg hlamX (hw m') (hw r') (hw l') (hfac hl)
  · simp only [hr, hm, hl, ne_eq, not_false_eq_true, and_false, false_and, and_self, ↓reduceIte]
    exact hneg hlamY (hw l') (hw r') (hw m') (hfac hm)
  · simp only [hr, hm, hl, ne_eq, not_false_eq_true, false_and, and_self, ↓reduceIte]
    exact hneg hlamZ (hw l') (hw m') (hw r') (hfac hr)

private theorem blockL3Dv_mul_mass_row_sum {p : ℕ} (hp : 1 ≤ p) (d lamX lamY lamZ : ℝ)
    (r m l : Fin (p + 1)) :
    ((blockL3Dv p d lamX lamY lamZ *
        ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)) *ᵥ fun _ ↦ (1 : ℝ)) ((r, m), l) =
      gllRefWeights p l * gllRefWeights p m * gllRefWeights p r / 8 +
        lamX * (gllRefWeights p m * gllRefWeights p r / 4) * (if l = 0 then 1 else 0) +
        lamY * (gllRefWeights p l * gllRefWeights p r / 4) * (if m = 0 then 1 else 0) +
        lamZ * (gllRefWeights p l * gllRefWeights p m / 4) * (if r = 0 then 1 else 0) := by
  rw [blockL3Dv_mul_mass_mulVec hp]
  simp only [graphViscosity3D_apply, sub_self, mul_zero, Finset.sum_const_zero, add_zero, mul_one,
    sum_weight_mul_gllDiffMatrix hp]; ring

/-- Each 3D diagonal block with graph viscosity `d ≥ d_min(p)` is a nonsingular M-matrix
(Appendix C.1). -/
theorem blockL3Dv_mul_mass_isNonsingularMMatrix {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlamZ : 0 ≤ lamZ) (hd : graphViscosityMinCoeff p ≤ d) :
    (blockL3Dv p d lamX lamY lamZ *
      ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)).IsNonsingularMMatrix := by
  rw [isNonsingularMMatrix_iff_semi_positive
    (blockL3Dv_mul_mass_isZMatrix hp hlamX hlamY hlamZ hd)]
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun ⟨⟨r, m⟩, l⟩ ↦ ?_⟩
  rw [blockL3Dv_mul_mass_row_sum hp]
  have h1 := gllRefWeights_pos hp l; have h2 := gllRefWeights_pos hp m
  have h3 := gllRefWeights_pos hp r
  split_ifs <;> positivity

/-- Each 3D diagonal block with graph viscosity `d ≥ d_min(p)` is invertible (Appendix C.1). -/
theorem isUnit_blockL3Dv_mul_mass_of_minCoeff {p : ℕ} (hp : 1 ≤ p) {d lamX lamY lamZ : ℝ}
    (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlamZ : 0 ≤ lamZ) (hd : graphViscosityMinCoeff p ≤ d) :
    IsUnit (blockL3Dv p d lamX lamY lamZ *
      ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)) :=
  (isNonsingularMMatrix_iff_inverse_positive
    (blockL3Dv_mul_mass_isZMatrix hp hlamX hlamY hlamZ hd)).mp
    (blockL3Dv_mul_mass_isNonsingularMMatrix hp hlamX hlamY hlamZ hd) |>.1

/-- Under `d_{ijk} ≥ d_min(p)`, the global 3D linear system matrix `𝔸_{3d}` is a Z-matrix
(Appendix C.1). -/
theorem globalMatrix3D_isZMatrix {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] {p : ℕ}
    (hp : 1 ≤ p) {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    {d : Fin Nx → Fin Ny → Fin Nz → ℝ}
    (hlamX : ∀ i, 0 ≤ lamX i) (hlamY : ∀ j, 0 ≤ lamY j) (hlamZ : ∀ k, 0 ≤ lamZ k)
    (hd : ∀ i j k, graphViscosityMinCoeff p ≤ d i j k) :
    (globalMatrix3D p lamX lamY lamZ d).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro ⟨⟨⟨i, j⟩, k⟩, ⟨⟨r, m⟩, l⟩⟩ ⟨⟨⟨i', j'⟩, k'⟩, ⟨⟨r', m'⟩, l'⟩⟩ hne
  rw [globalMatrix3D_def, Matrix.of_apply]
  have hw := fun a ↦ (gllRefWeights_pos hp a).le
  have h1 : (if ((i, j), k) = ((i', j'), k') then
      (blockL3Dv p (d i j k) (lamX i) (lamY j) (lamZ k) *
        ((massMatrix1D p ⊗ₖ massMatrix1D p) ⊗ₖ massMatrix1D p)) ((r, m), l) ((r', m'), l')
    else 0) ≤ 0 := by
    by_cases hijk : ((i, j), k) = ((i', j'), k')
    · simp only [hijk, ↓reduceIte]
      exact (blockL3Dv_mul_mass_isZMatrix hp (hlamX i) (hlamY j) (hlamZ k)
        (hd i j k)).offDiag_nonpos (fun h ↦ hne (Prod.ext hijk h))
    · simp [hijk]
  have hite : ∀ {P : Prop} [Decidable P] {c : ℝ}, 0 ≤ c → 0 ≤ if P then c else 0 :=
    fun hc ↦ by split_ifs <;> linarith
  have hwl := hw l; have hwm := hw m; have hwr := hw r
  have hx := hlamX i; have hy := hlamY j; have hz := hlamZ k
  linarith [hite (P := ((i', j'), k') = ((i - 1, j), k) ∧ (r, m) = (r', m') ∧ l = 0 ∧
      l' = Fin.last p) (by positivity : 0 ≤ lamX i * (gllRefWeights p m * gllRefWeights p r / 4)),
    hite (P := ((i', j'), k') = ((i, j - 1), k) ∧ r = r' ∧ l = l' ∧ m = 0 ∧ m' = Fin.last p)
      (by positivity : 0 ≤ lamY j * (gllRefWeights p l * gllRefWeights p r / 4)),
    hite (P := ((i', j'), k') = ((i, j), k - 1) ∧ m = m' ∧ l = l' ∧ r = 0 ∧ r' = Fin.last p)
      (by positivity : 0 ≤ lamZ k * (gllRefWeights p l * gllRefWeights p m / 4))]

private theorem globalMatrix3D_mulVec_ones {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {p : ℕ} (hp : 1 ≤ p) (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (lamZ : Fin Nz → ℝ)
    (d : Fin Nx → Fin Ny → Fin Nz → ℝ) :
    globalMatrix3D p lamX lamY lamZ d *ᵥ (fun _ ↦ (1 : ℝ)) =
      globalMass3D p *ᵥ (fun _ ↦ (1 : ℝ)) := by
  refine (isDGSEM3DSolution_iff_globalMatrix3D hp lamX lamY lamZ d
    (fun _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1)).mp ?_
  rw [isDGSEM3DSolution_def]; intro i j k ⟨⟨r, m⟩, l⟩
  simp only [sub_self, mul_zero, zero_sub, graphViscosity3D_apply, Finset.sum_const_zero,
    add_zero, mul_one, sum_weight_mul_gllDiffMatrix hp]
  split_ifs <;> ring

/-- Under `d_{ijk} ≥ d_min(p)`, the global 3D linear system matrix `𝔸_{3d}` is strictly row
diagonally dominant (Appendix C.1). -/
theorem globalMatrix3D_strictlyRowDiagDominant {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {p : ℕ} (hp : 1 ≤ p) {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    {d : Fin Nx → Fin Ny → Fin Nz → ℝ}
    (hlamX : ∀ i, 0 ≤ lamX i) (hlamY : ∀ j, 0 ≤ lamY j) (hlamZ : ∀ k, 0 ≤ lamZ k)
    (hd : ∀ i j k, graphViscosityMinCoeff p ≤ d i j k)
    (row : ((Fin Nx × Fin Ny) × Fin Nz) × ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))) :
    ∑ c ∈ Finset.univ.erase row, |globalMatrix3D p lamX lamY lamZ d row c| <
      globalMatrix3D p lamX lamY lamZ d row row := by
  have hZ := globalMatrix3D_isZMatrix hp hlamX hlamY hlamZ hd
  have hrow := congrFun (globalMatrix3D_mulVec_ones hp lamX lamY lamZ d) row
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ row),
    globalMass3D_def, Matrix.mulVec_diagonal] at hrow
  simp only [mul_one] at hrow
  have hsum : ∑ c ∈ Finset.univ.erase row, |globalMatrix3D p lamX lamY lamZ d row c| =
      -∑ c ∈ Finset.univ.erase row, globalMatrix3D p lamX lamY lamZ d row c := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c hc ↦
      abs_of_nonpos (hZ.offDiag_nonpos (Finset.mem_erase.mp hc).1.symm)
  have hwl := gllRefWeights_pos hp row.2.2; have hwm := gllRefWeights_pos hp row.2.1.2
  have hwr := gllRefWeights_pos hp row.2.1.1
  linarith [show 0 < gllRefWeights p row.2.2 * gllRefWeights p row.2.1.2 *
    gllRefWeights p row.2.1.1 / 8 by positivity]

/-- Under `d_{ijk} ≥ d_min(p)`, the global 3D linear system matrix `𝔸_{3d}` is a nonsingular
M-matrix (Appendix C.1). -/
theorem globalMatrix3D_isNonsingularMMatrix {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {p : ℕ} (hp : 1 ≤ p) {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    {d : Fin Nx → Fin Ny → Fin Nz → ℝ}
    (hlamX : ∀ i, 0 ≤ lamX i) (hlamY : ∀ j, 0 ≤ lamY j) (hlamZ : ∀ k, 0 ≤ lamZ k)
    (hd : ∀ i j k, graphViscosityMinCoeff p ≤ d i j k) :
    (globalMatrix3D p lamX lamY lamZ d).IsNonsingularMMatrix :=
  isNonsingularMMatrix_of_strictlyRowDiagDominant
    (globalMatrix3D_isZMatrix hp hlamX hlamY hlamZ hd)
    (globalMatrix3D_strictlyRowDiagDominant hp hlamX hlamY hlamZ hd)

/-- Under the same condition `d_{ijk} ≥ d_min(p)` (`eq:cond_on_dij_for_M_matrix`) as in 2D, the 3D
implicit DGSEM scheme with graph viscosity preserves the discrete maximum principle on all nodal
DOFs and cell averages (Appendix C.1). -/
theorem dgsem3D_gv_mp {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] {p : ℕ} (hp : 1 ≤ p)
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    {d : Fin Nx → Fin Ny → Fin Nz → ℝ}
    {Un Un1 : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ}
    {m M : ℝ}
    (hlamX : ∀ i, 0 ≤ lamX i) (hlamY : ∀ j, 0 ≤ lamY j) (hlamZ : ∀ k, 0 ≤ lamZ k)
    (hd : ∀ i j k, graphViscosityMinCoeff p ≤ d i j k)
    (hsol : IsDGSEM3DSolution p lamX lamY lamZ d Un Un1)
    (hUn : ∀ i j k rml, Un i j k rml ∈ Set.Icc m M) :
    (∀ i j k rml, Un1 i j k rml ∈ Set.Icc m M) ∧
      (∀ i j k, cellAvg3D p (Un1 i j k) ∈ Set.Icc m M) := by
  have hM := globalMatrix3D_isNonsingularMMatrix hp hlamX hlamY hlamZ hd
  have heq := (isDGSEM3DSolution_iff_globalMatrix3D hp lamX lamY lamZ d Un Un1).mp hsol
  have hones := globalMatrix3D_mulVec_ones hp lamX lamY lamZ d
  have hw := fun a ↦ (gllRefWeights_pos hp a).le
  have hlin : ∀ (s c : ℝ), (∀ i j k rml, 0 ≤ s * Un i j k rml + c) →
      ∀ i j k rml, 0 ≤ s * Un1 i j k rml + c := fun s c h i j k rml ↦ by
    have hvec := hM.vec_nonneg_of_mulVec_nonneg (x := s • flatten3D Un1 + c • fun _ ↦ (1 : ℝ)) <| by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, heq, hones,
        ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
      intro row
      rw [Pi.zero_apply, globalMass3D_def, Matrix.mulVec_diagonal]
      have h1 := hw row.2.2; have h2 := hw row.2.1.2; have h3 := hw row.2.1.1
      have h4 := h row.1.1.1 row.1.1.2 row.1.2 row.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, flatten3D_apply]
      positivity
    simpa [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, flatten3D_apply]
      using hvec (((i, j), k), rml)
  have hlo : ∀ i j k rml, m ≤ Un1 i j k rml := fun i j k rml ↦ by
    linarith [hlin 1 (-m) (fun a b c x ↦ by linarith [(hUn a b c x).1]) i j k rml]
  have hhi : ∀ i j k rml, Un1 i j k rml ≤ M := fun i j k rml ↦ by
    linarith [hlin (-1) M (fun a b c x ↦ by linarith [(hUn a b c x).2]) i j k rml]
  refine ⟨fun i j k rml ↦ ⟨hlo i j k rml, hhi i j k rml⟩, fun i j k ↦ ?_⟩
  have hsum3D : ∑ rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
      gllRefWeights p rml.1.1 * gllRefWeights p rml.1.2 * gllRefWeights p rml.2 / 8 = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    simp_rw [show ∀ r m, ∑ l, gllRefWeights p r * gllRefWeights p m * gllRefWeights p l / 8 =
        (gllRefWeights p r / 2) * (gllRefWeights p m / 2) * ∑ l, gllRefWeights p l / 2 from
      fun r m ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring,
      sum_half_weights3D hp, mul_one, ← Finset.mul_sum, sum_half_weights3D hp, mul_one]
    exact sum_half_weights3D hp
  have hw3 : ∀ rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
      0 ≤ gllRefWeights p rml.1.1 * gllRefWeights p rml.1.2 * gllRefWeights p rml.2 / 8 :=
    fun rml ↦ by have h1 := hw rml.1.1; have h2 := hw rml.1.2; have h3 := hw rml.2; positivity
  exact ⟨by rw [cellAvg3D_def, ← one_mul m, ← hsum3D, Finset.sum_mul]
            exact Finset.sum_le_sum fun rml _ ↦ mul_le_mul_of_nonneg_left (hlo i j k rml) (hw3 rml),
         by rw [cellAvg3D_def, ← one_mul M, ← hsum3D, Finset.sum_mul]
            exact Finset.sum_le_sum fun rml _ ↦ mul_le_mul_of_nonneg_left (hhi i j k rml) (hw3 rml)⟩

/-! ### Appendix C.2: 3D Flux-Corrected Transport (FCT) Limiter (`app:3D_DGSEM_scheme`) -/

/-- Left-face (`x-`) 3D antidiffusive FCT flux `A_{ijk}^{(i-1)jk}` (Appendix C.2, corrected). -/
noncomputable def fctFlux3DLeft {Nx Ny Nz : ℕ} [NeZero Nx] (p : ℕ) (lamX : Fin Nx → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  lamX i * ∑ rm : Fin (p + 1) × Fin (p + 1),
    (gllRefWeights p rm.1 * gllRefWeights p rm.2 / 4) *
      (UHO (i - 1) j k (rm, Fin.last p) - ULO (i - 1) j k (rm, Fin.last p))

/-- Right-face (`x+`) 3D antidiffusive FCT flux `A_{ijk}^{(i+1)jk}` (Appendix C.2, corrected). -/
noncomputable def fctFlux3DRight {Nx Ny Nz : ℕ} (p : ℕ) (lamX : Fin Nx → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  lamX i * ∑ rm : Fin (p + 1) × Fin (p + 1),
    (gllRefWeights p rm.1 * gllRefWeights p rm.2 / 4) *
      (-UHO i j k (rm, Fin.last p) + ULO i j k (rm, Fin.last p))

/-- Bottom-face (`y-`) 3D antidiffusive FCT flux `A_{ijk}^{i(j-1)k}` (Appendix C.2, corrected). -/
noncomputable def fctFlux3DBottom {Nx Ny Nz : ℕ} [NeZero Ny] (p : ℕ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  lamY j * ∑ rl : Fin (p + 1) × Fin (p + 1),
    (gllRefWeights p rl.1 * gllRefWeights p rl.2 / 4) *
      (UHO i (j - 1) k ((rl.1, Fin.last p), rl.2) - ULO i (j - 1) k ((rl.1, Fin.last p), rl.2))

/-- Top-face (`y+`) 3D antidiffusive FCT flux `A_{ijk}^{i(j+1)k}` (Appendix C.2, corrected). -/
noncomputable def fctFlux3DTop {Nx Ny Nz : ℕ} (p : ℕ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  lamY j * ∑ rl : Fin (p + 1) × Fin (p + 1),
    (gllRefWeights p rl.1 * gllRefWeights p rl.2 / 4) *
      (-UHO i j k ((rl.1, Fin.last p), rl.2) + ULO i j k ((rl.1, Fin.last p), rl.2))

/-- Back-face (`z-`) 3D antidiffusive FCT flux `A_{ijk}^{ij(k-1)}` (Appendix C.2, corrected). -/
noncomputable def fctFlux3DBack {Nx Ny Nz : ℕ} [NeZero Nz] (p : ℕ) (lamZ : Fin Nz → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  lamZ k * ∑ ml : Fin (p + 1) × Fin (p + 1),
    (gllRefWeights p ml.1 * gllRefWeights p ml.2 / 4) *
      (UHO i j (k - 1) ((Fin.last p, ml.1), ml.2) - ULO i j (k - 1) ((Fin.last p, ml.1), ml.2))

/-- Front-face (`z+`) 3D antidiffusive FCT flux `A_{ijk}^{ij(k+1)}` (Appendix C.2, corrected). -/
noncomputable def fctFlux3DFront {Nx Ny Nz : ℕ} (p : ℕ) (lamZ : Fin Nz → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  lamZ k * ∑ ml : Fin (p + 1) × Fin (p + 1),
    (gllRefWeights p ml.1 * gllRefWeights p ml.2 / 4) *
      (-UHO i j k ((Fin.last p, ml.1), ml.2) + ULO i j k ((Fin.last p, ml.1), ml.2))

private theorem fctFlux_pair_eq (p : ℕ) (lam : ℝ)
    (fHO fLO gHO gLO : Fin (p + 1) → Fin (p + 1) → ℝ) :
    lam * ∑ ab : Fin (p + 1) × Fin (p + 1),
        (gllRefWeights p ab.1 * gllRefWeights p ab.2 / 4) * (gHO ab.1 ab.2 - gLO ab.1 ab.2) +
      lam * ∑ ab : Fin (p + 1) × Fin (p + 1),
        (gllRefWeights p ab.1 * gllRefWeights p ab.2 / 4) * (-fHO ab.1 ab.2 + fLO ab.1 ab.2) =
      (lam / 4) * ∑ a, ∑ b, gllRefWeights p a * gllRefWeights p b * (fLO a b - gLO a b) -
      (lam / 4) * ∑ a, ∑ b, gllRefWeights p a * gllRefWeights p b * (fHO a b - gHO a b) := by
  rw [← mul_add, ← Finset.sum_add_distrib, Fintype.sum_prod_type, ← mul_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Antidiffusive flux decomposition of `⟨u_{HO}⟩_{ijk} - ⟨u_{LO}⟩_{ijk}` in 3D (Appendix C.2). -/
theorem cellAvg3D_ho_sub_lo_eq_sum_fctFlux {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {p : ℕ} {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    {dLO : Fin Nx → Fin Ny → Fin Nz → ℝ}
    {Un UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ}
    (hHO : IsDGSEM3DSolution p lamX lamY lamZ (fun _ _ _ ↦ 0) Un UHO)
    (hLO : IsDGSEM3DSolution p lamX lamY lamZ dLO Un ULO)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    cellAvg3D p (UHO i j k) - cellAvg3D p (ULO i j k) =
      fctFlux3DLeft p lamX UHO ULO i j k + fctFlux3DRight p lamX UHO ULO i j k +
        fctFlux3DBottom p lamY UHO ULO i j k + fctFlux3DTop p lamY UHO ULO i j k +
        fctFlux3DBack p lamZ UHO ULO i j k + fctFlux3DFront p lamZ UHO ULO i j k := by
  have h1 := cellAvg3D_eq_of_isDGSEM3DSolution hHO i j k
  have h2 := cellAvg3D_eq_of_isDGSEM3DSolution hLO i j k
  have hx : fctFlux3DLeft p lamX UHO ULO i j k + fctFlux3DRight p lamX UHO ULO i j k = _ :=
    fctFlux_pair_eq p (lamX i) (fun r m ↦ UHO i j k ((r, m), Fin.last p))
      (fun r m ↦ ULO i j k ((r, m), Fin.last p)) (fun r m ↦ UHO (i - 1) j k ((r, m), Fin.last p))
      (fun r m ↦ ULO (i - 1) j k ((r, m), Fin.last p))
  have hy : fctFlux3DBottom p lamY UHO ULO i j k + fctFlux3DTop p lamY UHO ULO i j k = _ :=
    fctFlux_pair_eq p (lamY j) (fun r l ↦ UHO i j k ((r, Fin.last p), l))
      (fun r l ↦ ULO i j k ((r, Fin.last p), l)) (fun r l ↦ UHO i (j - 1) k ((r, Fin.last p), l))
      (fun r l ↦ ULO i (j - 1) k ((r, Fin.last p), l))
  have hz : fctFlux3DBack p lamZ UHO ULO i j k + fctFlux3DFront p lamZ UHO ULO i j k = _ :=
    fctFlux_pair_eq p (lamZ k) (fun m l ↦ UHO i j k ((Fin.last p, m), l))
      (fun m l ↦ ULO i j k ((Fin.last p, m), l)) (fun m l ↦ UHO i j (k - 1) ((Fin.last p, m), l))
      (fun m l ↦ ULO i j (k - 1) ((Fin.last p, m), l))
  linarith

/-- Lower bound margin `Q_{ijk}^- = m - ⟨u_{LO}⟩_{ijk}` (Appendix C.2). -/
noncomputable def fctQMinus3D {Nx Ny Nz : ℕ} (p : ℕ)
    (ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (m : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  m - cellAvg3D p (ULO i j k)

/-- Upper bound margin `Q_{ijk}^+ = M - ⟨u_{LO}⟩_{ijk}` (Appendix C.2). -/
noncomputable def fctQPlus3D {Nx Ny Nz : ℕ} (p : ℕ)
    (ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (M : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  M - cellAvg3D p (ULO i j k)

section FCT3D

variable {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] (p : ℕ)
variable (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (lamZ : Fin Nz → ℝ)
variable (UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)

/-- Sum of negative 3D antidiffusive fluxes `P_{ijk}^-` (Appendix C.2). -/
noncomputable def fctPMinus3D (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  min (fctFlux3DLeft p lamX UHO ULO i j k) 0 + min (fctFlux3DRight p lamX UHO ULO i j k) 0 +
    min (fctFlux3DBottom p lamY UHO ULO i j k) 0 + min (fctFlux3DTop p lamY UHO ULO i j k) 0 +
    min (fctFlux3DBack p lamZ UHO ULO i j k) 0 + min (fctFlux3DFront p lamZ UHO ULO i j k) 0

/-- Sum of positive 3D antidiffusive fluxes `P_{ijk}^+` (Appendix C.2). -/
noncomputable def fctPPlus3D (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  max (fctFlux3DLeft p lamX UHO ULO i j k) 0 + max (fctFlux3DRight p lamX UHO ULO i j k) 0 +
    max (fctFlux3DBottom p lamY UHO ULO i j k) 0 + max (fctFlux3DTop p lamY UHO ULO i j k) 0 +
    max (fctFlux3DBack p lamZ UHO ULO i j k) 0 + max (fctFlux3DFront p lamZ UHO ULO i j k) 0

/-- Lower 3D FCT cell limiter `l_{ijk}^-`, safely defined as `1` when `P_{ijk}^- = 0`. -/
noncomputable def fctLMinus3D (m : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  let P := fctPMinus3D p lamX lamY lamZ UHO ULO i j k
  if P = 0 then 1 else min 1 (fctQMinus3D p ULO m i j k / P)

/-- Upper 3D FCT cell limiter `l_{ijk}^+`, safely defined as `1` when `P_{ijk}^+ = 0`. -/
noncomputable def fctLPlus3D (M : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  let P := fctPPlus3D p lamX lamY lamZ UHO ULO i j k
  if P = 0 then 1 else min 1 (fctQPlus3D p ULO M i j k / P)

/-- Left-face 3D FCT edge weight `l_{ijk}^{(i-1)jk}` (Appendix C.2). -/
noncomputable def fctEdgeL3DLeft (m M : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  if fctFlux3DLeft p lamX UHO ULO i j k < 0 then
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m i j k)
      (fctLPlus3D p lamX lamY lamZ UHO ULO M (i - 1) j k)
  else
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m (i - 1) j k)
      (fctLPlus3D p lamX lamY lamZ UHO ULO M i j k)

/-- Right-face 3D FCT edge weight `l_{ijk}^{(i+1)jk}` (Appendix C.2). -/
noncomputable def fctEdgeL3DRight (m M : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  if fctFlux3DRight p lamX UHO ULO i j k < 0 then
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m i j k)
      (fctLPlus3D p lamX lamY lamZ UHO ULO M (i + 1) j k)
  else
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m (i + 1) j k)
      (fctLPlus3D p lamX lamY lamZ UHO ULO M i j k)

/-- Bottom-face 3D FCT edge weight `l_{ijk}^{i(j-1)k}` (Appendix C.2). -/
noncomputable def fctEdgeL3DBottom (m M : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  if fctFlux3DBottom p lamY UHO ULO i j k < 0 then
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m i j k)
      (fctLPlus3D p lamX lamY lamZ UHO ULO M i (j - 1) k)
  else
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m i (j - 1) k)
      (fctLPlus3D p lamX lamY lamZ UHO ULO M i j k)

/-- Top-face 3D FCT edge weight `l_{ijk}^{i(j+1)k}` (Appendix C.2). -/
noncomputable def fctEdgeL3DTop (m M : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  if fctFlux3DTop p lamY UHO ULO i j k < 0 then
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m i j k)
      (fctLPlus3D p lamX lamY lamZ UHO ULO M i (j + 1) k)
  else
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m i (j + 1) k)
      (fctLPlus3D p lamX lamY lamZ UHO ULO M i j k)

/-- Back-face 3D FCT edge weight `l_{ijk}^{ij(k-1)}` (Appendix C.2). -/
noncomputable def fctEdgeL3DBack (m M : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  if fctFlux3DBack p lamZ UHO ULO i j k < 0 then
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m i j k)
      (fctLPlus3D p lamX lamY lamZ UHO ULO M i j (k - 1))
  else
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m i j (k - 1))
      (fctLPlus3D p lamX lamY lamZ UHO ULO M i j k)

/-- Front-face 3D FCT edge weight `l_{ijk}^{ij(k+1)}` (Appendix C.2). -/
noncomputable def fctEdgeL3DFront (m M : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  if fctFlux3DFront p lamZ UHO ULO i j k < 0 then
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m i j k)
      (fctLPlus3D p lamX lamY lamZ UHO ULO M i j (k + 1))
  else
    min (fctLMinus3D p lamX lamY lamZ UHO ULO m i j (k + 1))
      (fctLPlus3D p lamX lamY lamZ UHO ULO M i j k)

/-- Explicit interface-limited 3D DOFs obtained from `UHO` and `ULO` (Appendix C.2). -/
noncomputable def fctLimitedDOF3D (m M : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) : ℝ :=
  UHO i j k rml +
    (if rml.2 = Fin.last p then
      (2 * lamX i / gllRefWeights p (Fin.last p)) *
        (1 - fctEdgeL3DRight p lamX lamY lamZ UHO ULO m M i j k) *
        (UHO i j k (rml.1, Fin.last p) - ULO i j k (rml.1, Fin.last p)) else 0) -
    (if rml.2 = 0 then
      (2 * lamX i / gllRefWeights p 0) *
        (1 - fctEdgeL3DLeft p lamX lamY lamZ UHO ULO m M i j k) *
        (UHO (i - 1) j k (rml.1, Fin.last p) - ULO (i - 1) j k (rml.1, Fin.last p)) else 0) +
    (if rml.1.2 = Fin.last p then
      (2 * lamY j / gllRefWeights p (Fin.last p)) *
        (1 - fctEdgeL3DTop p lamX lamY lamZ UHO ULO m M i j k) *
        (UHO i j k ((rml.1.1, Fin.last p), rml.2) - ULO i j k ((rml.1.1, Fin.last p), rml.2))
    else 0) -
    (if rml.1.2 = 0 then
      (2 * lamY j / gllRefWeights p 0) *
        (1 - fctEdgeL3DBottom p lamX lamY lamZ UHO ULO m M i j k) *
        (UHO i (j - 1) k ((rml.1.1, Fin.last p), rml.2) -
          ULO i (j - 1) k ((rml.1.1, Fin.last p), rml.2)) else 0) +
    (if rml.1.1 = Fin.last p then
      (2 * lamZ k / gllRefWeights p (Fin.last p)) *
        (1 - fctEdgeL3DFront p lamX lamY lamZ UHO ULO m M i j k) *
        (UHO i j k ((Fin.last p, rml.1.2), rml.2) - ULO i j k ((Fin.last p, rml.1.2), rml.2))
    else 0) -
    (if rml.1.1 = 0 then
      (2 * lamZ k / gllRefWeights p 0) *
        (1 - fctEdgeL3DBack p lamX lamY lamZ UHO ULO m M i j k) *
        (UHO i j (k - 1) ((Fin.last p, rml.1.2), rml.2) -
          ULO i j (k - 1) ((Fin.last p, rml.1.2), rml.2)) else 0)

end FCT3D

private theorem cellAvg3D_face_x (p : ℕ) (l0 : Fin (p + 1)) (c1 c2 : ℝ)
    (g : Fin (p + 1) × Fin (p + 1) → ℝ) (hne : gllRefWeights p l0 ≠ 0) :
    ∑ rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
      (gllRefWeights p rml.1.1 * gllRefWeights p rml.1.2 * gllRefWeights p rml.2 / 8) *
        (if rml.2 = l0 then (2 * c1 / gllRefWeights p l0) * c2 * g rml.1 else 0) =
    c2 * (c1 * ∑ rm : Fin (p + 1) × Fin (p + 1),
      (gllRefWeights p rm.1 * gllRefWeights p rm.2 / 4) * g rm) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rm _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hne]; ring

private theorem cellAvg3D_face_y (p : ℕ) (m0 : Fin (p + 1)) (c1 c2 : ℝ)
    (g : Fin (p + 1) × Fin (p + 1) → ℝ) (hne : gllRefWeights p m0 ≠ 0) :
    ∑ rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
      (gllRefWeights p rml.1.1 * gllRefWeights p rml.1.2 * gllRefWeights p rml.2 / 8) *
        (if rml.1.2 = m0 then
          (2 * c1 / gllRefWeights p m0) * c2 * g (rml.1.1, rml.2) else 0) =
    c2 * (c1 * ∑ rl : Fin (p + 1) × Fin (p + 1),
      (gllRefWeights p rl.1 * gllRefWeights p rl.2 / 4) * g rl) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hne]; ring

private theorem cellAvg3D_face_z (p : ℕ) (r0 : Fin (p + 1)) (c1 c2 : ℝ)
    (g : Fin (p + 1) × Fin (p + 1) → ℝ) (hne : gllRefWeights p r0 ≠ 0) :
    ∑ rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
      (gllRefWeights p rml.1.1 * gllRefWeights p rml.1.2 * gllRefWeights p rml.2 / 8) *
        (if rml.1.1 = r0 then
          (2 * c1 / gllRefWeights p r0) * c2 * g (rml.1.2, rml.2) else 0) =
    c2 * (c1 * ∑ ml : Fin (p + 1) × Fin (p + 1),
      (gllRefWeights p ml.1 * gllRefWeights p ml.2 / 4) * g ml) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hne]; ring

private theorem sum_neg_face3D (p : ℕ) (c : ℝ) (f g : Fin (p + 1) × Fin (p + 1) → ℝ) :
    c * ∑ ab, (gllRefWeights p ab.1 * gllRefWeights p ab.2 / 4) * (-f ab + g ab) =
      -(c * ∑ ab, (gllRefWeights p ab.1 * gllRefWeights p ab.2 / 4) * (f ab - g ab)) := by
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg (c * ·) (Finset.sum_congr rfl fun ab _ ↦ by ring)

/-- Cell average of the interface-limited 3D DOFs `fctLimitedDOF3D` recovers the 3D FCT
cell-average update (Appendix C.2). -/
theorem cellAvg3D_fctLimitedDOF3D {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] {p : ℕ}
    (hp : 1 ≤ p) {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    {dLO : Fin Nx → Fin Ny → Fin Nz → ℝ}
    {Un UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ}
    (hHO : IsDGSEM3DSolution p lamX lamY lamZ (fun _ _ _ ↦ 0) Un UHO)
    (hLO : IsDGSEM3DSolution p lamX lamY lamZ dLO Un ULO)
    (m M : ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    cellAvg3D p (fctLimitedDOF3D p lamX lamY lamZ UHO ULO m M i j k) =
      cellAvg3D p (ULO i j k) +
        fctEdgeL3DLeft p lamX lamY lamZ UHO ULO m M i j k * fctFlux3DLeft p lamX UHO ULO i j k +
        fctEdgeL3DRight p lamX lamY lamZ UHO ULO m M i j k * fctFlux3DRight p lamX UHO ULO i j k +
        fctEdgeL3DBottom p lamX lamY lamZ UHO ULO m M i j k *
          fctFlux3DBottom p lamY UHO ULO i j k +
        fctEdgeL3DTop p lamX lamY lamZ UHO ULO m M i j k * fctFlux3DTop p lamY UHO ULO i j k +
        fctEdgeL3DBack p lamX lamY lamZ UHO ULO m M i j k * fctFlux3DBack p lamZ UHO ULO i j k +
        fctEdgeL3DFront p lamX lamY lamZ UHO ULO m M i j k *
          fctFlux3DFront p lamZ UHO ULO i j k := by
  have hw0 := (gllRefWeights_pos hp 0).ne'
  have hwp := (gllRefWeights_pos hp (Fin.last p)).ne'
  have hho := cellAvg3D_ho_sub_lo_eq_sum_fctFlux hHO hLO i j k
  have hdist : ∀ a b c d e f g h : ℝ,
      a * (b + c - d + e - f + g - h) = a * b + a * c - a * d + a * e - a * f + a * g - a * h :=
    fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [cellAvg3D_def]; simp_rw [fctLimitedDOF3D, hdist]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [cellAvg3D_face_x p (Fin.last p) _ _ (fun rm ↦ UHO i j k (rm, Fin.last p) -
        ULO i j k (rm, Fin.last p)) hwp,
    cellAvg3D_face_x p 0 _ _ (fun rm ↦ UHO (i - 1) j k (rm, Fin.last p) -
        ULO (i - 1) j k (rm, Fin.last p)) hw0,
    cellAvg3D_face_y p (Fin.last p) _ _ (fun rl ↦ UHO i j k ((rl.1, Fin.last p), rl.2) -
        ULO i j k ((rl.1, Fin.last p), rl.2)) hwp,
    cellAvg3D_face_y p 0 _ _ (fun rl ↦ UHO i (j - 1) k ((rl.1, Fin.last p), rl.2) -
        ULO i (j - 1) k ((rl.1, Fin.last p), rl.2)) hw0,
    cellAvg3D_face_z p (Fin.last p) _ _ (fun ml ↦ UHO i j k ((Fin.last p, ml.1), ml.2) -
        ULO i j k ((Fin.last p, ml.1), ml.2)) hwp,
    cellAvg3D_face_z p 0 _ _ (fun ml ↦ UHO i j (k - 1) ((Fin.last p, ml.1), ml.2) -
        ULO i j (k - 1) ((Fin.last p, ml.1), ml.2)) hw0,
    ← cellAvg3D_def, ← fctFlux3DLeft, ← fctFlux3DBottom, ← fctFlux3DBack]
  rw [fctFlux3DRight, fctFlux3DTop, fctFlux3DFront, sum_neg_face3D, sum_neg_face3D,
    sum_neg_face3D] at hho ⊢; linarith

/-- Cell-average maximum principle for the 3D FCT limiter (Appendix C.2). -/
theorem cellAvg3D_fctLimitedDOF3D_mem_Icc {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {p : ℕ} (hp : 1 ≤ p) {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    {dLO : Fin Nx → Fin Ny → Fin Nz → ℝ}
    {Un UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ}
    {m M : ℝ}
    (hHO : IsDGSEM3DSolution p lamX lamY lamZ (fun _ _ _ ↦ 0) Un UHO)
    (hLO : IsDGSEM3DSolution p lamX lamY lamZ dLO Un ULO)
    (hULO : ∀ i j k, cellAvg3D p (ULO i j k) ∈ Set.Icc m M)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    cellAvg3D p (fctLimitedDOF3D p lamX lamY lamZ UHO ULO m M i j k) ∈ Set.Icc m M := by
  set Pm := fctPMinus3D p lamX lamY lamZ UHO ULO; set Pp := fctPPlus3D p lamX lamY lamZ UHO ULO
  set lm := fctLMinus3D p lamX lamY lamZ UHO ULO m; set lp := fctLPlus3D p lamX lamY lamZ UHO ULO M
  have hPneg : ∀ a b c, Pm a b c ≤ 0 := fun a b c ↦
    add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos
      (min_le_right _ _) (min_le_right _ _)) (min_le_right _ _))
      (min_le_right _ _)) (min_le_right _ _)) (min_le_right _ _)
  have hPpos : ∀ a b c, 0 ≤ Pp a b c := fun a b c ↦
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hlm : ∀ a b c, 0 ≤ lm a b c := fun a b c ↦ by
    dsimp [lm, fctLMinus3D]; split_ifs
    · norm_num
    · exact le_min (by norm_num) (div_nonneg_of_nonpos
        (by rw [fctQMinus3D]; linarith [(hULO a b c).1]) (hPneg a b c))
  have hlp : ∀ a b c, 0 ≤ lp a b c := fun a b c ↦ by
    dsimp [lp, fctLPlus3D]; split_ifs
    · norm_num
    · exact le_min (by norm_num) (div_nonneg
        (by rw [fctQPlus3D]; linarith [(hULO a b c).2]) (hPpos a b c))
  have hbd : ∀ a b c (A : ℝ), lm i j k * min A 0 ≤
      (if A < 0 then min (lm i j k) (lp a b c) else min (lm a b c) (lp i j k)) * A ∧
      (if A < 0 then min (lm i j k) (lp a b c) else min (lm a b c) (lp i j k)) * A ≤
        lp i j k * max A 0 := fun a b c A ↦ by
    split_ifs with hA
    · rw [min_eq_left hA.le, max_eq_right hA.le, mul_zero]
      exact ⟨mul_le_mul_of_nonpos_right (min_le_left _ _) hA.le,
        mul_nonpos_of_nonneg_of_nonpos (le_min (hlm i j k) (hlp a b c)) hA.le⟩
    · have hge := not_lt.mp hA; rw [min_eq_right hge, max_eq_left hge, mul_zero]
      exact ⟨mul_nonneg (le_min (hlm a b c) (hlp i j k)) hge,
        mul_le_mul_of_nonneg_right (min_le_right _ _) hge⟩
  have hQm : fctQMinus3D p ULO m i j k ≤ lm i j k * Pm i j k := by
    dsimp [lm, Pm, fctLMinus3D]; split_ifs with h0
    · rw [h0, mul_zero, fctQMinus3D]; linarith [(hULO i j k).1]
    · calc fctQMinus3D p ULO m i j k = (fctQMinus3D p ULO m i j k / Pm i j k) * Pm i j k :=
            (div_mul_cancel₀ _ h0).symm
        _ ≤ _ := mul_le_mul_of_nonpos_right (min_le_right 1 _) (hPneg i j k)
  have hQp : lp i j k * Pp i j k ≤ fctQPlus3D p ULO M i j k := by
    dsimp [lp, Pp, fctLPlus3D]; split_ifs with h0
    · rw [h0, mul_zero, fctQPlus3D]; linarith [(hULO i j k).2]
    · calc _ ≤ (fctQPlus3D p ULO M i j k / Pp i j k) * Pp i j k :=
            mul_le_mul_of_nonneg_right (min_le_right 1 _) (hPpos i j k)
        _ = fctQPlus3D p ULO M i j k := div_mul_cancel₀ _ h0
  rw [cellAvg3D_fctLimitedDOF3D hp hHO hLO, fctEdgeL3DLeft, fctEdgeL3DRight, fctEdgeL3DBottom,
    fctEdgeL3DTop, fctEdgeL3DBack, fctEdgeL3DFront]
  dsimp [Pm, fctPMinus3D, fctQMinus3D] at hQm; dsimp [Pp, fctPPlus3D, fctQPlus3D] at hQp
  exact ⟨by linarith [(hbd (i - 1) j k (fctFlux3DLeft p lamX UHO ULO i j k)).1,
      (hbd (i + 1) j k (fctFlux3DRight p lamX UHO ULO i j k)).1,
      (hbd i (j - 1) k (fctFlux3DBottom p lamY UHO ULO i j k)).1,
      (hbd i (j + 1) k (fctFlux3DTop p lamY UHO ULO i j k)).1,
      (hbd i j (k - 1) (fctFlux3DBack p lamZ UHO ULO i j k)).1,
      (hbd i j (k + 1) (fctFlux3DFront p lamZ UHO ULO i j k)).1, hQm],
    by linarith [(hbd (i - 1) j k (fctFlux3DLeft p lamX UHO ULO i j k)).2,
      (hbd (i + 1) j k (fctFlux3DRight p lamX UHO ULO i j k)).2,
      (hbd i (j - 1) k (fctFlux3DBottom p lamY UHO ULO i j k)).2,
      (hbd i (j + 1) k (fctFlux3DTop p lamY UHO ULO i j k)).2,
      (hbd i j (k - 1) (fctFlux3DBack p lamZ UHO ULO i j k)).2,
      (hbd i j (k + 1) (fctFlux3DFront p lamZ UHO ULO i j k)).2, hQp]⟩

private theorem fctEdgeL_symm_aux {l1 l2 F a1 a2 b1 b2 : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hF : F ≠ 0) :
    (if l1 * F < 0 then min a1 b2 else min a2 b1) =
      (if -(l2 * F) < 0 then min a2 b1 else min a1 b2) := by
  rcases lt_or_gt_of_ne hF with hlt | hgt
  · simp only [mul_neg_of_pos_of_neg hl1 hlt,
      not_lt.mpr (by linarith [mul_neg_of_pos_of_neg hl2 hlt] : 0 ≤ -(l2 * F)), ↓reduceIte]
  · simp only [not_lt.mpr (mul_pos hl1 hgt).le, neg_lt_zero.mpr (mul_pos hl2 hgt), ↓reduceIte]

/-- Symmetry of the `x`-interface 3D FCT edge weights whenever the interface flux is nonzero. -/
theorem fctEdgeL3D_symm_x {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] (p : ℕ)
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    (UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (m M : ℝ) (hlamX : ∀ i, 0 < lamX i) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz)
    (hne : ∑ rm : Fin (p + 1) × Fin (p + 1),
      (gllRefWeights p rm.1 * gllRefWeights p rm.2 / 4) *
        (UHO (i - 1) j k (rm, Fin.last p) - ULO (i - 1) j k (rm, Fin.last p)) ≠ 0) :
    fctEdgeL3DLeft p lamX lamY lamZ UHO ULO m M i j k =
      fctEdgeL3DRight p lamX lamY lamZ UHO ULO m M (i - 1) j k := by
  dsimp only [fctEdgeL3DLeft, fctEdgeL3DRight]
  rw [fctFlux3DLeft, fctFlux3DRight, sum_neg_face3D, sub_add_cancel]
  exact fctEdgeL_symm_aux (hlamX i) (hlamX (i - 1)) hne

/-- Symmetry of the `y`-interface 3D FCT edge weights whenever the interface flux is nonzero. -/
theorem fctEdgeL3D_symm_y {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] (p : ℕ)
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    (UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (m M : ℝ) (hlamY : ∀ j, 0 < lamY j) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz)
    (hne : ∑ rl : Fin (p + 1) × Fin (p + 1),
      (gllRefWeights p rl.1 * gllRefWeights p rl.2 / 4) *
        (UHO i (j - 1) k ((rl.1, Fin.last p), rl.2) -
          ULO i (j - 1) k ((rl.1, Fin.last p), rl.2)) ≠ 0) :
    fctEdgeL3DBottom p lamX lamY lamZ UHO ULO m M i j k =
      fctEdgeL3DTop p lamX lamY lamZ UHO ULO m M i (j - 1) k := by
  dsimp only [fctEdgeL3DBottom, fctEdgeL3DTop]
  rw [fctFlux3DBottom, fctFlux3DTop, sum_neg_face3D, sub_add_cancel]
  exact fctEdgeL_symm_aux (hlamY j) (hlamY (j - 1)) hne

/-- Symmetry of the `z`-interface 3D FCT edge weights whenever the interface flux is nonzero. -/
theorem fctEdgeL3D_symm_z {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] (p : ℕ)
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    (UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (m M : ℝ) (hlamZ : ∀ k, 0 < lamZ k) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz)
    (hne : ∑ ml : Fin (p + 1) × Fin (p + 1),
      (gllRefWeights p ml.1 * gllRefWeights p ml.2 / 4) *
        (UHO i j (k - 1) ((Fin.last p, ml.1), ml.2) -
          ULO i j (k - 1) ((Fin.last p, ml.1), ml.2)) ≠ 0) :
    fctEdgeL3DBack p lamX lamY lamZ UHO ULO m M i j k =
      fctEdgeL3DFront p lamX lamY lamZ UHO ULO m M i j (k - 1) := by
  dsimp only [fctEdgeL3DBack, fctEdgeL3DFront]
  rw [fctFlux3DBack, fctFlux3DFront, sum_neg_face3D, sub_add_cancel]
  exact fctEdgeL_symm_aux (hlamZ k) (hlamZ (k - 1)) hne

private theorem sum_telescoping_fct_axis {N : ℕ} [NeZero N] {d lam F lL lR : Fin N → ℝ}
    {c w : ℝ} (hd : ∀ a, 0 < d a) (hlam : ∀ a, lam a = c / d a)
    (hsym : c ≠ 0 → ∀ a, F (a - 1) ≠ 0 → lL a = lR (a - 1)) :
    ∑ a : Fin N, w * d a * (lL a * (lam a * F (a - 1)) + lR a * (-(lam a * F a))) = 0 := by
  by_cases hc : c = 0
  · refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [hlam a, hc]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hstep : ∀ a : Fin N, w * d a * (lL a * (lam a * F (a - 1))) =
      -(w * d (a - 1) * (lR (a - 1) * (-(lam (a - 1) * F (a - 1))))) := fun a ↦ by
    by_cases hF : F (a - 1) = 0
    · simp [hF]
    · rw [hsym hc a hF, hlam a, hlam (a - 1)]
      have h1 := (hd a).ne'; have h2 := (hd (a - 1)).ne'; field_simp [h1, h2]
  have hsh : ∑ a : Fin N, w * d (a - 1) * (lR (a - 1) * (-(lam (a - 1) * F (a - 1)))) =
      ∑ a : Fin N, w * d a * (lR a * (-(lam a * F a))) :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin N)) (fun a ↦ w * d a * (lR a * (-(lam a * F a))))
  simp_rw [hstep, Finset.sum_neg_distrib]; rw [hsh]; ring

private theorem sum_telescoping_lo_axis {N : ℕ} [NeZero N] {d lam g : Fin N → ℝ} {c w : ℝ}
    (hd : ∀ a, 0 < d a) (hlam : ∀ a, lam a = c / d a) :
    ∑ a : Fin N, w * d a * ((lam a / 4) * (g a - g (a - 1))) = 0 := by
  have hsh : ∑ a : Fin N, g (a - 1) = ∑ a : Fin N, g a :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin N)) g
  simp_rw [show ∀ a : Fin N, w * d a * ((lam a / 4) * (g a - g (a - 1))) =
      (w * c / 4) * (g a - g (a - 1)) from
    fun a ↦ by rw [hlam a]; have h1 := (hd a).ne'; field_simp [h1],
    ← Finset.mul_sum, Finset.sum_sub_distrib]; rw [hsh]; ring

/-- Volume-weighted 3D global conservation on arbitrary non-uniform Cartesian meshes:
`∑_{i,j,k} Δx_i Δy_j Δz_k ⟨u_h^{(n+1)}⟩_{ijk} = ∑_{i,j,k} Δx_i Δy_j Δz_k ⟨u_{LO}^{(n+1)}⟩_{ijk}`
and `∑_{i,j,k} Δx_i Δy_j Δz_k ⟨u_{LO}^{(n+1)}⟩_{ijk} = ∑_{i,j,k} Δx_i Δy_j Δz_k ⟨u_h^{(n)}⟩_{ijk}`
(Appendix C.2). -/
theorem sum_vol_cellAvg3D_fctLimitedDOF3D_eq {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {p : ℕ} (hp : 1 ≤ p) {dx : Fin Nx → ℝ} {dy : Fin Ny → ℝ} {dz : Fin Nz → ℝ}
    {cx cy cz dt : ℝ} {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {lamZ : Fin Nz → ℝ}
    {dLO : Fin Nx → Fin Ny → Fin Nz → ℝ}
    {Un UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ}
    (m M : ℝ) (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j) (hdz : ∀ k, 0 < dz k)
    (hcx : 0 ≤ cx) (hcy : 0 ≤ cy) (hcz : 0 ≤ cz) (hdt : 0 < dt)
    (hlamX : ∀ i, lamX i = cx * dt / dx i) (hlamY : ∀ j, lamY j = cy * dt / dy j)
    (hlamZ : ∀ k, lamZ k = cz * dt / dz k)
    (hHO : IsDGSEM3DSolution p lamX lamY lamZ (fun _ _ _ ↦ 0) Un UHO)
    (hLO : IsDGSEM3DSolution p lamX lamY lamZ dLO Un ULO) :
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin Nz,
      dx i * dy j * dz k * cellAvg3D p (fctLimitedDOF3D p lamX lamY lamZ UHO ULO m M i j k) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin Nz,
        dx i * dy j * dz k * cellAvg3D p (ULO i j k)) ∧
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin Nz,
      dx i * dy j * dz k * cellAvg3D p (ULO i j k) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin Nz,
        dx i * dy j * dz k * cellAvg3D p (Un i j k)) := by
  have hsub2 : ∀ (f g : Fin (p + 1) → Fin (p + 1) → ℝ),
      ∑ a, ∑ b, gllRefWeights p a * gllRefWeights p b * (f a b - g a b) =
        (∑ a, ∑ b, gllRefWeights p a * gllRefWeights p b * f a b) -
        (∑ a, ∑ b, gllRefWeights p a * gllRefWeights p b * g a b) := fun f g ↦ by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  constructor
  · have h6 : ∀ a b c d e f g h : ℝ,
        a * (b + c + d + e + f + g + h) = a * b + a * (c + d) + a * (e + f) + a * (g + h) :=
      fun _ _ _ _ _ _ _ _ ↦ by ring
    simp_rw [cellAvg3D_fctLimitedDOF3D hp hHO hLO, h6, Finset.sum_add_distrib]
    trans (∑ i, ∑ j, ∑ k, dx i * dy j * dz k * cellAvg3D p (ULO i j k)) + 0 + 0 + 0
    · congr 1
      · congr 1
        · congr 1
          rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [← sum_telescoping_fct_axis (d := dx) (lam := lamX) (w := dy j * dz k)
            (lL := fun i ↦ fctEdgeL3DLeft p lamX lamY lamZ UHO ULO m M i j k)
            (lR := fun i ↦ fctEdgeL3DRight p lamX lamY lamZ UHO ULO m M i j k)
            (F := fun i ↦ ∑ rm : Fin (p + 1) × Fin (p + 1),
              (gllRefWeights p rm.1 * gllRefWeights p rm.2 / 4) *
                (UHO i j k (rm, Fin.last p) - ULO i j k (rm, Fin.last p)))
            hdx hlamX (fun hne i hF ↦ fctEdgeL3D_symm_x p (lamY := lamY) (lamZ := lamZ)
              UHO ULO m M (fun i' ↦ hlamX i' ▸
                div_pos (lt_of_le_of_ne (mul_nonneg hcx hdt.le) (Ne.symm hne)) (hdx i')) i j k hF)]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [fctFlux3DLeft, fctFlux3DRight, sum_neg_face3D]; ring
        · refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [← sum_telescoping_fct_axis (d := dy) (lam := lamY) (w := dx i * dz k)
            (lL := fun j ↦ fctEdgeL3DBottom p lamX lamY lamZ UHO ULO m M i j k)
            (lR := fun j ↦ fctEdgeL3DTop p lamX lamY lamZ UHO ULO m M i j k)
            (F := fun j ↦ ∑ rl : Fin (p + 1) × Fin (p + 1),
              (gllRefWeights p rl.1 * gllRefWeights p rl.2 / 4) *
                (UHO i j k ((rl.1, Fin.last p), rl.2) - ULO i j k ((rl.1, Fin.last p), rl.2)))
            hdy hlamY (fun hne j hF ↦ fctEdgeL3D_symm_y p (lamX := lamX) (lamZ := lamZ)
              UHO ULO m M (fun j' ↦ hlamY j' ▸
                div_pos (lt_of_le_of_ne (mul_nonneg hcy hdt.le) (Ne.symm hne)) (hdy j')) i j k hF)]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [fctFlux3DBottom, fctFlux3DTop, sum_neg_face3D]; ring
      · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← sum_telescoping_fct_axis (d := dz) (lam := lamZ) (w := dx i * dy j)
          (F := fun k ↦ ∑ ml : Fin (p + 1) × Fin (p + 1),
            (gllRefWeights p ml.1 * gllRefWeights p ml.2 / 4) *
              (UHO i j k ((Fin.last p, ml.1), ml.2) - ULO i j k ((Fin.last p, ml.1), ml.2)))
          hdz hlamZ (fun hne k hF ↦ fctEdgeL3D_symm_z p (lamX := lamX) (lamY := lamY)
            UHO ULO m M (fun k' ↦ hlamZ k' ▸
              div_pos (lt_of_le_of_ne (mul_nonneg hcz hdt.le) (Ne.symm hne)) (hdz k')) i j k hF)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [fctFlux3DBack, fctFlux3DFront, sum_neg_face3D]
    · simp only [add_zero]
  · have h5 : ∀ a b c d e f : ℝ,
        a * (b - c + d + e + f) = a * b - a * c + a * d + a * e + a * f :=
      fun _ _ _ _ _ _ ↦ by ring
    have htot := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦
      Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦
        Finset.sum_eq_zero (s := Finset.univ) fun k _ ↦
          mul_eq_zero_of_right (dx i * dy j * dz k) (cellAvg3D_eq_of_isDGSEM3DSolution hLO i j k)
    simp_rw [h5] at htot; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at htot
    have hzero : (∑ i, ∑ j, ∑ k, dx i * dy j * dz k * cellAvg3D p (ULO i j k)) -
        (∑ i, ∑ j, ∑ k, dx i * dy j * dz k * cellAvg3D p (Un i j k)) + 0 + 0 + 0 = 0 := by
      refine Eq.trans ?_ htot; congr 1
      · congr 1
        · congr 1
          symm; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [← sum_telescoping_lo_axis (g := fun i ↦ ∑ r, ∑ m,
            gllRefWeights p r * gllRefWeights p m * ULO i j k ((r, m), Fin.last p))
            (w := dy j * dz k) hdx hlamX]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hsub2]; ring
        · symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [← sum_telescoping_lo_axis (g := fun j ↦ ∑ r, ∑ l,
            gllRefWeights p r * gllRefWeights p l * ULO i j k ((r, Fin.last p), l))
            (w := dx i * dz k) hdy hlamY]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hsub2]; ring
      · symm; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← sum_telescoping_lo_axis (g := fun k ↦ ∑ m, ∑ l,
          gllRefWeights p m * gllRefWeights p l * ULO i j k ((Fin.last p, m), l))
          (w := dx i * dy j) hdz hlamZ]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hsub2]
    linarith

/-- On a uniform 3D Cartesian mesh (`λ_{x_i} = lx ≥ 0`, `λ_{y_j} = ly ≥ 0`, `λ_{z_k} = lz ≥ 0`),
the 3D FCT antidiffusive fluxes are literally skew-symmetric and unweighted conservation holds
(Appendix C.2). -/
theorem sum_cellAvg3D_fctLimitedDOF3D_eq_uniform {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {p : ℕ} (hp : 1 ≤ p) {lx ly lz : ℝ} {dLO : Fin Nx → Fin Ny → Fin Nz → ℝ}
    {Un UHO ULO : Fin Nx → Fin Ny → Fin Nz → (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ}
    (m M : ℝ) (hlx : 0 ≤ lx) (hly : 0 ≤ ly) (hlz : 0 ≤ lz)
    (hHO : IsDGSEM3DSolution p (fun _ ↦ lx) (fun _ ↦ ly) (fun _ ↦ lz) (fun _ _ _ ↦ 0) Un UHO)
    (hLO : IsDGSEM3DSolution p (fun _ ↦ lx) (fun _ ↦ ly) (fun _ ↦ lz) dLO Un ULO) :
    (∀ i j k, fctFlux3DLeft p (fun _ ↦ lx) UHO ULO i j k =
      -fctFlux3DRight p (fun _ ↦ lx) UHO ULO (i - 1) j k) ∧
    (∀ i j k, fctFlux3DBottom p (fun _ ↦ ly) UHO ULO i j k =
      -fctFlux3DTop p (fun _ ↦ ly) UHO ULO i (j - 1) k) ∧
    (∀ i j k, fctFlux3DBack p (fun _ ↦ lz) UHO ULO i j k =
      -fctFlux3DFront p (fun _ ↦ lz) UHO ULO i j (k - 1)) ∧
    (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin Nz,
      cellAvg3D p (fctLimitedDOF3D p (fun _ ↦ lx) (fun _ ↦ ly) (fun _ ↦ lz) UHO ULO m M i j k) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin Nz, cellAvg3D p (Un i j k)) := by
  have hvol := sum_vol_cellAvg3D_fctLimitedDOF3D_eq hp (dx := fun _ ↦ 1) (dy := fun _ ↦ 1)
    (dz := fun _ ↦ 1) (cx := lx) (cy := ly) (cz := lz) (dt := 1) m M
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hlx hly hlz zero_lt_one
    (fun _ ↦ by ring) (fun _ ↦ by ring) (fun _ ↦ by ring) hHO hLO
  refine ⟨fun i j k ↦ ?_, fun i j k ↦ ?_, fun i j k ↦ ?_, ?_⟩
  · rw [fctFlux3DLeft, fctFlux3DRight, sum_neg_face3D, neg_neg]
  · rw [fctFlux3DBottom, fctFlux3DTop, sum_neg_face3D, neg_neg]
  · rw [fctFlux3DBack, fctFlux3DFront, sum_neg_face3D, neg_neg]
  · simpa only [one_mul] using hvol.1.trans hvol.2

/-! ### Erratum Counterexample: Missing Sign and CFL Factors in Appendix C.2 Printed Fluxes -/

private theorem gllDiffMatrix_one_apply3D (m k : Fin 2) :
    gllDiffMatrix 1 m k = if k = 0 then -(1 / 2 : ℝ) else 1 / 2 := by
  have hrow := sum_gllDiffMatrix_row 1 m; rw [Fin.sum_univ_two] at hrow
  have hlin := congrFun (gllDiffMatrix_mulVec_eval_poly (P := 1) (p := Polynomial.X) (by simp)) m
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gllRefNodes_zero 1,
    show (1 : Fin 2) = Fin.last 1 from rfl, gllRefNodes_last (P := 1) (by decide)] at hlin
  simp only [Polynomial.eval_X, Polynomial.derivative_X, Polynomial.eval_one] at hlin
  change gllDiffMatrix 1 m 0 * (-1) + gllDiffMatrix 1 m 1 * 1 = 1 at hlin
  fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide] <;> linarith

private theorem gllRefWeights_one3D (k : Fin 2) : gllRefWeights 1 k = 1 := by
  have h := gll_sbp_diag (p := 1) (by decide) k; rw [gllDiffMatrix_one_apply3D] at h
  match k with
  | 0 =>
    simp only [show (0 : Fin 2) ≠ Fin.last 1 by decide, ↓reduceIte, sub_zero, zero_add] at h
    linarith
  | 1 =>
    have h' : -(gllRefWeights 1 1 * (1 / 2 : ℝ) - 1) = 1 / 2 := by
      simpa [show (1 : Fin 2) = Fin.last 1 from rfl] using h
    linarith

/-- Genuine-carrier counterexample (`p = 1`, `Nx = 2`, `Ny = 1`, `Nz = 1`, uniform
`λ_x = λ_y = λ_z = 2`, `d_{LO} = 1 = d_min(1)`) showing that the literal unscaled, sign-flipped
printed 3D FCT flux formulas in Appendix C.2 (`A_{ijk}^{(i+1)jk, lit} = + ∑_{m,r} (ω_m ω_r / 4)
(UHO^{pmr}_{ijk} - ULO^{pmr}_{ijk})`, and analogously in `y` and `z`) fail the cell-average flux
balance identity `⟨u_{HO}⟩_{ijk} - ⟨u_{LO}⟩_{ijk} = ∑_{face} A_{ijk}^{face, lit}`, whereas the
sign- and CFL-corrected fluxes (`fctFlux3D*`) satisfy it identically. -/
theorem erratum_3D_fct_flux_missing_sign_cfl_counterexample :
    ∃ (Un UHO ULO : Fin 2 → Fin 1 → Fin 1 → (Fin 2 × Fin 2) × Fin 2 → ℝ),
      IsDGSEM3DSolution 1 (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ _ _ ↦ 0) Un UHO ∧
      IsDGSEM3DSolution 1 (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ _ _ ↦ 1) Un ULO ∧
      (let litRight (i : Fin 2) (j : Fin 1) (k : Fin 1) : ℝ :=
          ∑ rm : Fin 2 × Fin 2, (gllRefWeights 1 rm.1 * gllRefWeights 1 rm.2 / 4) *
            (UHO i j k (rm, Fin.last 1) - ULO i j k (rm, Fin.last 1))
        let litTop (i : Fin 2) (j : Fin 1) (k : Fin 1) : ℝ :=
          ∑ rl : Fin 2 × Fin 2, (gllRefWeights 1 rl.1 * gllRefWeights 1 rl.2 / 4) *
            (UHO i j k ((rl.1, Fin.last 1), rl.2) - ULO i j k ((rl.1, Fin.last 1), rl.2))
        let litFront (i : Fin 2) (j : Fin 1) (k : Fin 1) : ℝ :=
          ∑ ml : Fin 2 × Fin 2, (gllRefWeights 1 ml.1 * gllRefWeights 1 ml.2 / 4) *
            (UHO i j k ((Fin.last 1, ml.1), ml.2) - ULO i j k ((Fin.last 1, ml.1), ml.2))
        cellAvg3D 1 (UHO 0 0 0) - cellAvg3D 1 (ULO 0 0 0) ≠
          (-litRight (0 - 1) 0 0) + litRight 0 0 0 +
            (-litTop 0 (0 - 1) 0) + litTop 0 0 0 +
            (-litFront 0 0 (0 - 1)) + litFront 0 0 0) := by
  let Un : Fin 2 → Fin 1 → Fin 1 → (Fin 2 × Fin 2) × Fin 2 → ℝ :=
    fun i _ _ _ ↦ if i = 0 then 0 else 1
  let UHO : Fin 2 → Fin 1 → Fin 1 → (Fin 2 × Fin 2) × Fin 2 → ℝ := fun i _ _ rml ↦
    if i = 0 then (if rml.2 = 0 then 4 / 7 else 8 / 21) else if rml.2 = 0 then 3 / 7 else 13 / 21
  let ULO : Fin 2 → Fin 1 → Fin 1 → (Fin 2 × Fin 2) × Fin 2 → ℝ := fun i _ _ rml ↦
    if i = 0 then (if rml.2 = 0 then 20 / 41 else 16 / 41)
    else (if rml.2 = 0 then 21 / 41 else 25 / 41)
  refine ⟨Un, UHO, ULO, ?_, ?_, ?_⟩
  · rw [isDGSEM3DSolution_def]; intro i j k ⟨⟨r, m⟩, l⟩
    simp only [gllRefWeights_one3D, gllDiffMatrix_one_apply3D, graphViscosity3D_apply,
      show (Fin.last 1 : Fin 2) = 1 from rfl, zero_mul]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      fin_cases r <;> fin_cases m <;> fin_cases l <;> simp [Un, UHO] <;> norm_num
  · rw [isDGSEM3DSolution_def]; intro i j k ⟨⟨r, m⟩, l⟩
    simp only [gllRefWeights_one3D, gllDiffMatrix_one_apply3D, graphViscosity3D_apply,
      show (Fin.last 1 : Fin 2) = 1 from rfl]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      fin_cases r <;> fin_cases m <;> fin_cases l <;> simp [Un, ULO] <;> norm_num
  · dsimp only
    simp only [cellAvg3D_def, Fintype.sum_prod_type, gllRefWeights_one3D,
      show (Fin.last 1 : Fin 2) = 1 from rfl, show (0 : Fin 2) - 1 = 1 from rfl,
      show (0 : Fin 1) - 1 = 0 from rfl, UHO, ULO, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [Fin.isValue, Fin.succ_zero_eq_one, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    norm_num

end

end Papers.arxiv_2310_19521
