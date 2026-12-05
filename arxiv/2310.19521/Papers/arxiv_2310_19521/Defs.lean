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

public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Shared Definitions for Implicit DGSEM Maximum Principle and Block Inversion

This module defines the Gauss–Lobatto Lagrange basis, generalized differentiation matrices,
1D/2D/3D mass and diagonal-block operators, backward-Euler DGSEM schemes with and without graph
viscosity, and the Zhang–Shu linear scaling limiter on canonical `Mathlib` and `PaperLib`
carriers (`NumericalAnalysis.SummationByParts.gllRefNodes`,
`NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights`,
`NumericalAnalysis.SummationByParts.gllDiffMatrix`, and `Matrix.kronecker`).

## Main declarations
- `lagrangePoly`, `genDiffMatrix`, `massMatrix1D`, `weightVec`, `cellAvg1D`, `cellAvg2D`,
  `cellAvg3D`
- `calDMatrix`, `calLMatrix`, `blockL1D`, `sigmaCoeff`, `xiCoeff`, `SatisfiesMPPCond`
- `IsDGSEM1DSolution`, `IsDGSEM1DDirichletSolution`, `graphViscosity2D`, `IsDGSEM2DSolution`,
  `graphViscosity3D`, `IsDGSEM3DSolution`, `graphViscosityMinCoeff`
- `diffMatrix2D`, `diffMatrix3D`, `blockL2D`, `blockL2D0`, `blockL2Dv`,
  `blockL3D`, `blockL3D0`, `blockL3Dv`
- `linearScalingTheta`, `linearScalingLimiter`

## Source correspondence
- Section 2 (`sec:DGSEM_discr`): `eq:def_Lag_polynom`, `eq:GaussLobatto_quad`,
  `eq:nodalGL_diff_matrix`, `eq:nodalGL_generalized_matD`
- Section 3 (`sec:DGSEM_1D_fully_discr`): `eq:discr_DGSEM_lin`, `eq:cell-average`,
  `eq:discr_DGSEM_lin_vector_form`, `eq:def_calD`, `eq:coeffs_U_ip_n+1`, `eq:MPP_cond_i`,
  `eq:MPP_cond_ii`, `eq:1D_diag_blocks`, `rk:Dirichlet_BC`
- Section 4 (`sec:DGSEM_2D_fully_discr`): `eq:fully-discr_DGSEM_2d`,
  `eq:2D_discr_DGSEM_lin_vector_form`, `eq:DGSEM_cell_averaged_sol_2d`,
  `eq:2D_discr_DGSEM_with_GV_lin_vector_form`, `eq:2D_graph_viscosity`,
  `eq:graph_viscosity_compnentwise`, `eq:cond_on_dij_for_M_matrix`, `eq:L2d_mat_def`,
  `eq:2D_diag_block_with_graph_visc`, `eq:matL2d0_U_V`
- Section 5.1 (`sec:pos_limiter`): `eq:pos_limiter`
- Appendices A & C (`app:2D_difference_matrix`, `app:3D_DGSEM_scheme`):
  `eq:3D_discr_DGSEM_lin_vector_form`, `eq:3D_graph_viscosity`
  in `arXiv:2310.19521`.

## Formalization Notes
None in this definitions module.
-/

namespace Papers.arxiv_2310_19521

open scoped Matrix Kronecker Polynomial
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

public section

/-! ### Bridge between `SummationByParts` and `Quadrature` GLL carriers -/

/-- The reference GLL nodes `gllRefNodes p` coincide with `Quadrature.gaussLobattoNodes p`. -/
theorem gllRefNodes_eq_gaussLobattoNodes (p : ℕ) :
    gllRefNodes p = Quadrature.gaussLobattoNodes p := by
  ext k
  rw [gllRefNodes_apply, gllPhysNodes_apply, affineFromUnit_apply,
    Quadrature.gaussLobattoNodes_apply]
  ring

/-- The reference GLL weights `gllRefWeights p` coincide with `Quadrature.gaussLobattoWeights p`. -/
theorem gllRefWeights_eq_gaussLobattoWeights (p : ℕ) :
    gllRefWeights p = Quadrature.gaussLobattoWeights p := by
  ext k
  rw [gllRefWeights_apply, Quadrature.gaussLobattoWeights_apply]

/-! ### Lagrange basis, generalized differentiation, and mass matrices -/

/-- The `k`-th Lagrange basis polynomial `ℓ_k` associated to the `p + 1` reference Gauss–Lobatto
nodes `ξ_0 = -1 < ξ_1 < ⋯ < ξ_p = 1`. -/
noncomputable def lagrangePoly (p : ℕ) (k : Fin (p + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (gllRefNodes p) k

theorem lagrangePoly_def (p : ℕ) (k : Fin (p + 1)) :
    lagrangePoly p k = Lagrange.basis Finset.univ (gllRefNodes p) k := by rfl

/-- Generalized `α`-th order nodal differentiation matrix `D^{(α)}` with entries
`D^{(α)}_{k, l} = ℓ_l^{(α)}(ξ_k)`. -/
noncomputable def genDiffMatrix (p α : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun k l ↦ (Polynomial.derivative^[α] (lagrangePoly p l)).eval (gllRefNodes p k)

theorem genDiffMatrix_def (p α : ℕ) :
    genDiffMatrix p α =
      Matrix.of fun k l ↦ (Polynomial.derivative^[α] (lagrangePoly p l)).eval (gllRefNodes p k) :=
  by rfl

@[simp]
theorem genDiffMatrix_apply (p α : ℕ) (k l : Fin (p + 1)) :
    genDiffMatrix p α k l =
      (Polynomial.derivative^[α] (lagrangePoly p l)).eval (gllRefNodes p k) := by rfl

/-- The normalized reference GLL weight vector `ω_vec = (ω_0 / 2, ..., ω_p / 2)`, summing to `1`
for `p ≥ 1`. -/
noncomputable def weightVec (p : ℕ) : Fin (p + 1) → ℝ :=
  fun k ↦ gllRefWeights p k / 2

theorem weightVec_def (p : ℕ) :
    weightVec p = fun k ↦ gllRefWeights p k / 2 := by rfl

@[simp]
theorem weightVec_apply (p : ℕ) (k : Fin (p + 1)) :
    weightVec p k = gllRefWeights p k / 2 := by rfl

/-- The 1D reference mass matrix `M = (1/2) diag(ω_0, ..., ω_p)`. -/
noncomputable def massMatrix1D (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.diagonal (weightVec p)

theorem massMatrix1D_def (p : ℕ) :
    massMatrix1D p = Matrix.diagonal (weightVec p) := by rfl

@[simp]
theorem massMatrix1D_apply (p : ℕ) (k l : Fin (p + 1)) :
    massMatrix1D p k l = if k = l then gllRefWeights p k / 2 else 0 := by
  simp [massMatrix1D, Matrix.diagonal]

/-- 1D DGSEM cell average `⟨u⟩ = ∑_{k=0}^p (ω_k / 2) U^k`. -/
noncomputable def cellAvg1D (p : ℕ) (U : Fin (p + 1) → ℝ) : ℝ :=
  ∑ k : Fin (p + 1), (gllRefWeights p k / 2) * U k

theorem cellAvg1D_def (p : ℕ) (U : Fin (p + 1) → ℝ) :
    cellAvg1D p U = ∑ k : Fin (p + 1), (gllRefWeights p k / 2) * U k := by rfl

/-- 2D DGSEM cell average `⟨u⟩ = ∑_{k, l} (ω_k ω_l / 4) U^{k, l}`, using index order `(l, k)`
matching `(A ⊗ B)_{(l, k), (l', k')} = A_{l, l'} B_{k, k'}`. -/
noncomputable def cellAvg2D (p : ℕ) (U : Fin (p + 1) × Fin (p + 1) → ℝ) : ℝ :=
  ∑ lk : Fin (p + 1) × Fin (p + 1),
    (gllRefWeights p lk.1 * gllRefWeights p lk.2 / 4) * U lk

theorem cellAvg2D_def (p : ℕ) (U : Fin (p + 1) × Fin (p + 1) → ℝ) :
    cellAvg2D p U =
      ∑ lk : Fin (p + 1) × Fin (p + 1),
        (gllRefWeights p lk.1 * gllRefWeights p lk.2 / 4) * U lk := by rfl

/-- 3D DGSEM cell average `⟨u⟩ = ∑_{l, m, r} (ω_l ω_m ω_r / 8) U^{l, m, r}`, using index order
`((r, m), l)` matching `((A ⊗ B) ⊗ C)`. -/
noncomputable def cellAvg3D (p : ℕ)
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) : ℝ :=
  ∑ rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
    (gllRefWeights p rml.1.1 * gllRefWeights p rml.1.2 * gllRefWeights p rml.2 / 8) * U rml

theorem cellAvg3D_def (p : ℕ) (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    cellAvg3D p U =
      ∑ rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1),
        (gllRefWeights p rml.1.1 * gllRefWeights p rml.1.2 * gllRefWeights p rml.2 / 8) * U rml :=
  by rfl

/-! ### 1D operators, resolvent matrix `calD`, and MPP conditions -/

/-- The resolvent matrix `calD = ∑_{l=0}^p (2 λ Dᵀ)^l = (I - 2 λ Dᵀ)⁻¹`. -/
noncomputable def calDMatrix (p : ℕ) (lam : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  ∑ l ∈ Finset.range (p + 1), (2 * lam) ^ l • ((gllDiffMatrix p)ᵀ ^ l)

theorem calDMatrix_def (p : ℕ) (lam : ℝ) :
    calDMatrix p lam = ∑ l ∈ Finset.range (p + 1), (2 * lam) ^ l • ((gllDiffMatrix p)ᵀ ^ l) :=
  by rfl

/-- The rank-one upwind boundary operator `L_cal = Dᵀ - (1 / ω_p) e_p e_pᵀ`. -/
noncomputable def calLMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (gllDiffMatrix p)ᵀ -
    (gllRefWeights p (Fin.last p))⁻¹ •
      Matrix.vecMulVec (Pi.single (Fin.last p) (1 : ℝ)) (Pi.single (Fin.last p) (1 : ℝ))

theorem calLMatrix_def (p : ℕ) :
    calLMatrix p =
      (gllDiffMatrix p)ᵀ -
        (gllRefWeights p (Fin.last p))⁻¹ •
          Matrix.vecMulVec (Pi.single (Fin.last p) (1 : ℝ)) (Pi.single (Fin.last p) (1 : ℝ)) :=
  by rfl

@[simp]
theorem calLMatrix_apply (p : ℕ) (k l : Fin (p + 1)) :
    calLMatrix p k l =
      gllDiffMatrix p l k -
        if k = Fin.last p ∧ l = Fin.last p then (gllRefWeights p (Fin.last p))⁻¹ else 0 := by
  by_cases hk : k = Fin.last p <;> by_cases hl : l = Fin.last p <;>
    simp [calLMatrix, Matrix.vecMulVec_apply, hk, hl]

/-- The 1D diagonal block factor `L_{1d} = I - 2 λ L_cal`. -/
noncomputable def blockL1D (p : ℕ) (lam : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  1 - (2 * lam) • calLMatrix p

theorem blockL1D_def (p : ℕ) (lam : ℝ) :
    blockL1D p lam = 1 - (2 * lam) • calLMatrix p := by rfl

/-- The scalar denominator `σ^p = ω_p + 2 λ (calD_{p, p} - calD_{p, 0})`. -/
noncomputable def sigmaCoeff (p : ℕ) (lam : ℝ) : ℝ :=
  gllRefWeights p (Fin.last p) +
    2 * lam * (calDMatrix p lam (Fin.last p) (Fin.last p) - calDMatrix p lam (Fin.last p) 0)

theorem sigmaCoeff_def (p : ℕ) (lam : ℝ) :
    sigmaCoeff p lam =
      gllRefWeights p (Fin.last p) +
        2 * lam * (calDMatrix p lam (Fin.last p) (Fin.last p) - calDMatrix p lam (Fin.last p) 0) :=
  by rfl

/-- The scalar RHS combination `ξ^{p, n} = ∑_{l=0}^p ω_l calD_{p, l} U^l`. -/
noncomputable def xiCoeff (p : ℕ) (lam : ℝ) (U : Fin (p + 1) → ℝ) : ℝ :=
  ∑ l : Fin (p + 1), gllRefWeights p l * calDMatrix p lam (Fin.last p) l * U l

theorem xiCoeff_def (p : ℕ) (lam : ℝ) (U : Fin (p + 1) → ℝ) :
    xiCoeff p lam U =
      ∑ l : Fin (p + 1), gllRefWeights p l * calDMatrix p lam (Fin.last p) l * U l := by rfl

/-- The sufficient MPP conditions on a non-dimensional time step `λ`:
`σ^p > 0`, `calD_{p, 0} ≥ 0`, `σ^p - 2 λ (calD_{p, k} - calD_{p, 0}) ≥ 0`, and
`calD_{p, k} - calD_{p, 0} ≥ 0` for all `0 ≤ k ≤ p`. -/
def SatisfiesMPPCond (p : ℕ) (lam : ℝ) : Prop :=
  0 < sigmaCoeff p lam ∧
    0 ≤ calDMatrix p lam (Fin.last p) 0 ∧
    (∀ k : Fin (p + 1),
      0 ≤ gllRefWeights p (Fin.last p) +
        2 * lam * (calDMatrix p lam (Fin.last p) (Fin.last p) - calDMatrix p lam (Fin.last p) k)) ∧
    (∀ k : Fin (p + 1),
      0 ≤ calDMatrix p lam (Fin.last p) k - calDMatrix p lam (Fin.last p) 0)

theorem satisfiesMPPCond_def (p : ℕ) (lam : ℝ) :
    SatisfiesMPPCond p lam ↔
      0 < sigmaCoeff p lam ∧
        0 ≤ calDMatrix p lam (Fin.last p) 0 ∧
        (∀ k : Fin (p + 1),
          0 ≤ gllRefWeights p (Fin.last p) +
            2 * lam *
              (calDMatrix p lam (Fin.last p) (Fin.last p) - calDMatrix p lam (Fin.last p) k)) ∧
        (∀ k : Fin (p + 1),
          0 ≤ calDMatrix p lam (Fin.last p) k - calDMatrix p lam (Fin.last p) 0) := by rfl

/-- Strict version of `SatisfiesMPPCond` additionally requiring `0 < calD_{p, 0}`. -/
def SatisfiesStrictMPPCond (p : ℕ) (lam : ℝ) : Prop :=
  SatisfiesMPPCond p lam ∧ 0 < calDMatrix p lam (Fin.last p) 0

theorem satisfiesStrictMPPCond_def (p : ℕ) (lam : ℝ) :
    SatisfiesStrictMPPCond p lam ↔
      SatisfiesMPPCond p lam ∧ 0 < calDMatrix p lam (Fin.last p) 0 := by rfl

/-! ### Fully discrete backward-Euler DGSEM schemes (1D, 2D, 3D) -/

/-- Periodic 1D backward-Euler upwind DGSEM scheme (`eq:discr_DGSEM_lin`). -/
def IsDGSEM1DSolution {Nx : ℕ} [NeZero Nx] (p : ℕ) (lam : Fin Nx → ℝ)
    (Un Un1 : Fin Nx → Fin (p + 1) → ℝ) : Prop :=
  ∀ (i : Fin Nx) (k : Fin (p + 1)),
    (gllRefWeights p k / 2) * Un1 i k +
      lam i *
        (-∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * Un1 i l +
          (if k = Fin.last p then Un1 i (Fin.last p) else 0) -
          (if k = 0 then Un1 (i - 1) (Fin.last p) else 0)) =
      (gllRefWeights p k / 2) * Un i k

theorem isDGSEM1DSolution_def {Nx : ℕ} [NeZero Nx] (p : ℕ) (lam : Fin Nx → ℝ)
    (Un Un1 : Fin Nx → Fin (p + 1) → ℝ) :
    IsDGSEM1DSolution p lam Un Un1 ↔
      ∀ (i : Fin Nx) (k : Fin (p + 1)),
        (gllRefWeights p k / 2) * Un1 i k +
          lam i *
            (-∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * Un1 i l +
              (if k = Fin.last p then Un1 i (Fin.last p) else 0) -
              (if k = 0 then Un1 (i - 1) (Fin.last p) else 0)) =
          (gllRefWeights p k / 2) * Un i k := by rfl

/-- 1D backward-Euler upwind DGSEM scheme with inflow Dirichlet boundary value `g` at cell `0`
(`rk:Dirichlet_BC`). -/
def IsDGSEM1DDirichletSolution {Nx : ℕ} (p : ℕ) (lam : Fin Nx → ℝ) (g : ℝ)
    (Un Un1 : Fin Nx → Fin (p + 1) → ℝ) : Prop :=
  ∀ (i : Fin Nx) (k : Fin (p + 1)),
    let uInflow : ℝ := if _h : i.val = 0 then g else Un1 ⟨i.val - 1, by omega⟩ (Fin.last p)
    (gllRefWeights p k / 2) * Un1 i k +
      lam i *
        (-∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * Un1 i l +
          (if k = Fin.last p then Un1 i (Fin.last p) else 0) -
          (if k = 0 then uInflow else 0)) =
      (gllRefWeights p k / 2) * Un i k

theorem isDGSEM1DDirichletSolution_def {Nx : ℕ} (p : ℕ) (lam : Fin Nx → ℝ) (g : ℝ)
    (Un Un1 : Fin Nx → Fin (p + 1) → ℝ) :
    IsDGSEM1DDirichletSolution p lam g Un Un1 ↔
      ∀ (i : Fin Nx) (k : Fin (p + 1)),
        let uInflow : ℝ := if _h : i.val = 0 then g else Un1 ⟨i.val - 1, by omega⟩ (Fin.last p)
        (gllRefWeights p k / 2) * Un1 i k +
          lam i *
            (-∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * Un1 i l +
              (if k = Fin.last p then Un1 i (Fin.last p) else 0) -
              (if k = 0 then uInflow else 0)) =
          (gllRefWeights p k / 2) * Un i k := by rfl

/-- Componentwise 2D graph viscosity term `V_{ij}^{kl}` (`eq:graph_viscosity_compnentwise`),
using index `(l, k)` where `l` is the `y`-index and `k` is the `x`-index. -/
noncomputable def graphViscosity2D (p : ℕ) (d lamX lamY : ℝ)
    (U : Fin (p + 1) × Fin (p + 1) → ℝ) (lk : Fin (p + 1) × Fin (p + 1)) : ℝ :=
  d * (gllRefWeights p lk.2 * gllRefWeights p lk.1 / 2) *
    (lamX * ∑ m : Fin (p + 1), (gllRefWeights p m / 2) * (U lk - U (lk.1, m)) +
      lamY * ∑ m : Fin (p + 1), (gllRefWeights p m / 2) * (U lk - U (m, lk.2)))

theorem graphViscosity2D_def (p : ℕ) (d lamX lamY : ℝ) (U : Fin (p + 1) × Fin (p + 1) → ℝ) :
    graphViscosity2D p d lamX lamY U = fun lk ↦
      d * (gllRefWeights p lk.2 * gllRefWeights p lk.1 / 2) *
        (lamX * ∑ m : Fin (p + 1), (gllRefWeights p m / 2) * (U lk - U (lk.1, m)) +
          lamY * ∑ m : Fin (p + 1), (gllRefWeights p m / 2) * (U lk - U (m, lk.2))) := by rfl

@[simp]
theorem graphViscosity2D_apply (p : ℕ) (d lamX lamY : ℝ)
    (U : Fin (p + 1) × Fin (p + 1) → ℝ) (lk : Fin (p + 1) × Fin (p + 1)) :
    graphViscosity2D p d lamX lamY U lk =
      d * (gllRefWeights p lk.2 * gllRefWeights p lk.1 / 2) *
        (lamX * ∑ m : Fin (p + 1), (gllRefWeights p m / 2) * (U lk - U (lk.1, m)) +
          lamY * ∑ m : Fin (p + 1), (gllRefWeights p m / 2) * (U lk - U (m, lk.2))) := by rfl

/-- Periodic 2D backward-Euler upwind DGSEM scheme with graph viscosity `d`
(`eq:fully-discr_DGSEM_2d` when `d = 0`, `eq:2D_discr_DGSEM_with_GV_lin_vector_form` in general).
The element DOF index `(l, k)` stores the `y`-index `l` first and `x`-index `k` second. -/
def IsDGSEM2DSolution {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (d : Fin Nx → Fin Ny → ℝ)
    (Un Un1 : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ) : Prop :=
  ∀ (i : Fin Nx) (j : Fin Ny) (lk : Fin (p + 1) × Fin (p + 1)),
    (gllRefWeights p lk.2 * gllRefWeights p lk.1 / 4) * (Un1 i j lk - Un i j lk) -
      (gllRefWeights p lk.1 / 2) * lamX i *
        (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m lk.2 * Un1 i j (lk.1, m) -
          (if lk.2 = Fin.last p then Un1 i j (lk.1, Fin.last p) else 0) +
          (if lk.2 = 0 then Un1 (i - 1) j (lk.1, Fin.last p) else 0)) -
      (gllRefWeights p lk.2 / 2) * lamY j *
        (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m lk.1 * Un1 i j (m, lk.2) -
          (if lk.1 = Fin.last p then Un1 i j (Fin.last p, lk.2) else 0) +
          (if lk.1 = 0 then Un1 i (j - 1) (Fin.last p, lk.2) else 0)) +
      graphViscosity2D p (d i j) (lamX i) (lamY j) (Un1 i j) lk = 0

theorem isDGSEM2DSolution_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (d : Fin Nx → Fin Ny → ℝ)
    (Un Un1 : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ) :
    IsDGSEM2DSolution p lamX lamY d Un Un1 ↔
      ∀ (i : Fin Nx) (j : Fin Ny) (lk : Fin (p + 1) × Fin (p + 1)),
        (gllRefWeights p lk.2 * gllRefWeights p lk.1 / 4) * (Un1 i j lk - Un i j lk) -
          (gllRefWeights p lk.1 / 2) * lamX i *
            (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m lk.2 * Un1 i j (lk.1, m) -
              (if lk.2 = Fin.last p then Un1 i j (lk.1, Fin.last p) else 0) +
              (if lk.2 = 0 then Un1 (i - 1) j (lk.1, Fin.last p) else 0)) -
          (gllRefWeights p lk.2 / 2) * lamY j *
            (∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m lk.1 * Un1 i j (m, lk.2) -
              (if lk.1 = Fin.last p then Un1 i j (Fin.last p, lk.2) else 0) +
              (if lk.1 = 0 then Un1 i (j - 1) (Fin.last p, lk.2) else 0)) +
          graphViscosity2D p (d i j) (lamX i) (lamY j) (Un1 i j) lk = 0 := by rfl

/-- Componentwise 3D graph viscosity term `V_{ijk}^{lmr}` (`eq:3D_graph_viscosity`), using index
`((r, m), l)` where `r` is the `z`-index, `m` is the `y`-index, and `l` is the `x`-index. -/
noncomputable def graphViscosity3D (p : ℕ) (d lamX lamY lamZ : ℝ)
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) : ℝ :=
  d * (gllRefWeights p rml.2 * gllRefWeights p rml.1.2 * gllRefWeights p rml.1.1 / 4) *
    (lamX * ∑ q : Fin (p + 1), (gllRefWeights p q / 2) * (U rml - U (rml.1, q)) +
      lamY * ∑ q : Fin (p + 1), (gllRefWeights p q / 2) * (U rml - U ((rml.1.1, q), rml.2)) +
      lamZ * ∑ q : Fin (p + 1), (gllRefWeights p q / 2) * (U rml - U ((q, rml.1.2), rml.2)))

theorem graphViscosity3D_def (p : ℕ) (d lamX lamY lamZ : ℝ)
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    graphViscosity3D p d lamX lamY lamZ U = fun rml ↦
      d * (gllRefWeights p rml.2 * gllRefWeights p rml.1.2 * gllRefWeights p rml.1.1 / 4) *
        (lamX * ∑ q : Fin (p + 1), (gllRefWeights p q / 2) * (U rml - U (rml.1, q)) +
          lamY * ∑ q : Fin (p + 1),
            (gllRefWeights p q / 2) * (U rml - U ((rml.1.1, q), rml.2)) +
          lamZ * ∑ q : Fin (p + 1),
            (gllRefWeights p q / 2) * (U rml - U ((q, rml.1.2), rml.2))) := by rfl

@[simp]
theorem graphViscosity3D_apply (p : ℕ) (d lamX lamY lamZ : ℝ)
    (U : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ)
    (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) :
    graphViscosity3D p d lamX lamY lamZ U rml =
      d * (gllRefWeights p rml.2 * gllRefWeights p rml.1.2 * gllRefWeights p rml.1.1 / 4) *
        (lamX * ∑ q : Fin (p + 1), (gllRefWeights p q / 2) * (U rml - U (rml.1, q)) +
          lamY * ∑ q : Fin (p + 1),
            (gllRefWeights p q / 2) * (U rml - U ((rml.1.1, q), rml.2)) +
          lamZ * ∑ q : Fin (p + 1),
            (gllRefWeights p q / 2) * (U rml - U ((q, rml.1.2), rml.2))) := by rfl

/-- Periodic 3D backward-Euler upwind DGSEM scheme with graph viscosity `d`
(`eq:3D_discr_DGSEM_lin_vector_form`). -/
def IsDGSEM3DSolution {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (lamZ : Fin Nz → ℝ)
    (d : Fin Nx → Fin Ny → Fin Nz → ℝ)
    (Un Un1 : Fin Nx → Fin Ny → Fin Nz →
      (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) : Prop :=
  ∀ (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)),
    (gllRefWeights p rml.2 * gllRefWeights p rml.1.2 * gllRefWeights p rml.1.1 / 8) *
        (Un1 i j k rml - Un i j k rml) -
      (gllRefWeights p rml.1.2 * gllRefWeights p rml.1.1 / 4) * lamX i *
        (∑ q : Fin (p + 1), gllRefWeights p q * gllDiffMatrix p q rml.2 * Un1 i j k (rml.1, q) -
          (if rml.2 = Fin.last p then Un1 i j k (rml.1, Fin.last p) else 0) +
          (if rml.2 = 0 then Un1 (i - 1) j k (rml.1, Fin.last p) else 0)) -
      (gllRefWeights p rml.2 * gllRefWeights p rml.1.1 / 4) * lamY j *
        (∑ q : Fin (p + 1),
          gllRefWeights p q * gllDiffMatrix p q rml.1.2 * Un1 i j k ((rml.1.1, q), rml.2) -
          (if rml.1.2 = Fin.last p then Un1 i j k ((rml.1.1, Fin.last p), rml.2) else 0) +
          (if rml.1.2 = 0 then Un1 i (j - 1) k ((rml.1.1, Fin.last p), rml.2) else 0)) -
      (gllRefWeights p rml.2 * gllRefWeights p rml.1.2 / 4) * lamZ k *
        (∑ q : Fin (p + 1),
          gllRefWeights p q * gllDiffMatrix p q rml.1.1 * Un1 i j k ((q, rml.1.2), rml.2) -
          (if rml.1.1 = Fin.last p then Un1 i j k ((Fin.last p, rml.1.2), rml.2) else 0) +
          (if rml.1.1 = 0 then Un1 i j (k - 1) ((Fin.last p, rml.1.2), rml.2) else 0)) +
      graphViscosity3D p (d i j k) (lamX i) (lamY j) (lamZ k) (Un1 i j k) rml = 0

theorem isDGSEM3DSolution_def {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ) (lamZ : Fin Nz → ℝ)
    (d : Fin Nx → Fin Ny → Fin Nz → ℝ)
    (Un Un1 : Fin Nx → Fin Ny → Fin Nz →
      (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1) → ℝ) :
    IsDGSEM3DSolution p lamX lamY lamZ d Un Un1 ↔
      ∀ (i : Fin Nx) (j : Fin Ny) (k : Fin Nz)
        (rml : (Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)),
        (gllRefWeights p rml.2 * gllRefWeights p rml.1.2 * gllRefWeights p rml.1.1 / 8) *
            (Un1 i j k rml - Un i j k rml) -
          (gllRefWeights p rml.1.2 * gllRefWeights p rml.1.1 / 4) * lamX i *
            (∑ q : Fin (p + 1),
              gllRefWeights p q * gllDiffMatrix p q rml.2 * Un1 i j k (rml.1, q) -
              (if rml.2 = Fin.last p then Un1 i j k (rml.1, Fin.last p) else 0) +
              (if rml.2 = 0 then Un1 (i - 1) j k (rml.1, Fin.last p) else 0)) -
          (gllRefWeights p rml.2 * gllRefWeights p rml.1.1 / 4) * lamY j *
            (∑ q : Fin (p + 1),
              gllRefWeights p q * gllDiffMatrix p q rml.1.2 * Un1 i j k ((rml.1.1, q), rml.2) -
              (if rml.1.2 = Fin.last p then Un1 i j k ((rml.1.1, Fin.last p), rml.2) else 0) +
              (if rml.1.2 = 0 then Un1 i (j - 1) k ((rml.1.1, Fin.last p), rml.2) else 0)) -
          (gllRefWeights p rml.2 * gllRefWeights p rml.1.2 / 4) * lamZ k *
            (∑ q : Fin (p + 1),
              gllRefWeights p q * gllDiffMatrix p q rml.1.1 * Un1 i j k ((q, rml.1.2), rml.2) -
              (if rml.1.1 = Fin.last p then Un1 i j k ((Fin.last p, rml.1.2), rml.2) else 0) +
              (if rml.1.1 = 0 then Un1 i j (k - 1) ((Fin.last p, rml.1.2), rml.2) else 0)) +
          graphViscosity3D p (d i j k) (lamX i) (lamY j) (lamZ k) (Un1 i j k) rml = 0 := by rfl

/-- Minimum graph-viscosity coefficient `d_min(p) = 2 max_{0 ≤ k ≠ m ≤ p} (-D_{mk} / ω_k)`
for `p ≥ 1` (and `0` for `p = 0`) guaranteeing the M-matrix property
(`eq:cond_on_dij_for_M_matrix`). -/
noncomputable def graphViscosityMinCoeff (p : ℕ) : ℝ :=
  if h : 1 ≤ p then
    2 * (Finset.univ.filter fun km : Fin (p + 1) × Fin (p + 1) ↦ km.1 ≠ km.2).sup'
      (by
        refine ⟨(0, Fin.last p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro heq
        have h0 := congrArg Fin.val heq
        simp only [Fin.val_zero, Fin.val_last] at h0
        omega)
      (fun km ↦ -gllDiffMatrix p km.2 km.1 / gllRefWeights p km.1)
  else 0

theorem graphViscosityMinCoeff_le_iff {p : ℕ} (hp : 1 ≤ p) (d : ℝ) :
    graphViscosityMinCoeff p ≤ d ↔
      ∀ k m : Fin (p + 1), k ≠ m → 2 * (-gllDiffMatrix p m k / gllRefWeights p k) ≤ d := by
  simp only [graphViscosityMinCoeff, hp, ↓reduceDIte]
  constructor
  · intro hd k m hkm
    have hmem : (k, m) ∈
        Finset.univ.filter (fun km : Fin (p + 1) × Fin (p + 1) ↦ km.1 ≠ km.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩
    have hle := Finset.le_sup' (f := fun km : Fin (p + 1) × Fin (p + 1) ↦
      -gllDiffMatrix p km.2 km.1 / gllRefWeights p km.1) hmem
    linarith
  · intro h
    have hle := Finset.sup'_le
      (s := Finset.univ.filter (fun km : Fin (p + 1) × Fin (p + 1) ↦ km.1 ≠ km.2))
      (H := by
        refine ⟨(0, Fin.last p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro heq
        have h0 := congrArg Fin.val heq
        simp only [Fin.val_zero, Fin.val_last] at h0
        omega)
      (f := fun km : Fin (p + 1) × Fin (p + 1) ↦
        -gllDiffMatrix p km.2 km.1 / gllRefWeights p km.1)
      (a := d / 2)
      (fun km hkm ↦ by
        have hne : km.1 ≠ km.2 := (Finset.mem_filter.mp hkm).2
        linarith [h km.1 km.2 hne])
    linarith

/-! ### Multidimensional difference matrices and 2D/3D diagonal blocks -/

/-- 2D discrete difference matrix `D_{2d} = λ_x (I ⊗ D) + λ_y (D ⊗ I)`
(`app:2D_difference_matrix`). -/
noncomputable def diffMatrix2D (p : ℕ) (lamX lamY : ℝ) :
    Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) × Fin (p + 1)) ℝ :=
  lamX • ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ gllDiffMatrix p) +
    lamY • (gllDiffMatrix p ⊗ₖ (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ))

theorem diffMatrix2D_def (p : ℕ) (lamX lamY : ℝ) :
    diffMatrix2D p lamX lamY =
      lamX • ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ gllDiffMatrix p) +
        lamY • (gllDiffMatrix p ⊗ₖ (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)) := by rfl

/-- 3D discrete difference matrix `D_{3d} = λ_x (I ⊗ I ⊗ D) + λ_y (I ⊗ D ⊗ I) + λ_z (D ⊗ I ⊗ I)`
(`app:3D_DGSEM_scheme`). -/
noncomputable def diffMatrix3D (p : ℕ) (lamX lamY lamZ : ℝ) :
    Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
      ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) ℝ :=
  let I : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1
  lamX • ((I ⊗ₖ I) ⊗ₖ gllDiffMatrix p) +
    lamY • ((I ⊗ₖ gllDiffMatrix p) ⊗ₖ I) +
    lamZ • ((gllDiffMatrix p ⊗ₖ I) ⊗ₖ I)

theorem diffMatrix3D_def (p : ℕ) (lamX lamY lamZ : ℝ) :
    diffMatrix3D p lamX lamY lamZ =
      let I : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1
      lamX • ((I ⊗ₖ I) ⊗ₖ gllDiffMatrix p) +
        lamY • ((I ⊗ₖ gllDiffMatrix p) ⊗ₖ I) +
        lamZ • ((gllDiffMatrix p ⊗ₖ I) ⊗ₖ I) := by rfl

/-- 2D high-order diagonal block factor `L_{2d} = I ⊗ I - 2 λ_x (I ⊗ L_cal) - 2 λ_y (L_cal ⊗ I)`
(`eq:L2d_mat_def`). -/
noncomputable def blockL2D (p : ℕ) (lamX lamY : ℝ) :
    Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) × Fin (p + 1)) ℝ :=
  1 - (2 * lamX) • ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ calLMatrix p) -
    (2 * lamY) • (calLMatrix p ⊗ₖ (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ))

theorem blockL2D_def (p : ℕ) (lamX lamY : ℝ) :
    blockL2D p lamX lamY =
      1 - (2 * lamX) • ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ calLMatrix p) -
        (2 * lamY) • (calLMatrix p ⊗ₖ (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)) := by rfl

/-- Shifted 2D diagonal block factor `L_{2d}^0 = L_{2d} + 2 d (λ_x + λ_y) (I ⊗ I)`
(`eq:matL2d0_U_V-a`). -/
noncomputable def blockL2D0 (p : ℕ) (d lamX lamY : ℝ) :
    Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) × Fin (p + 1)) ℝ :=
  blockL2D p lamX lamY + (2 * d * (lamX + lamY)) • 1

theorem blockL2D0_def (p : ℕ) (d lamX lamY : ℝ) :
    blockL2D0 p d lamX lamY = blockL2D p lamX lamY + (2 * d * (lamX + lamY)) • 1 := by rfl

/-- 2D low-order diagonal block factor `L_{2d}^v` with graph viscosity
(`eq:2D_diag_block_with_graph_visc`). -/
noncomputable def blockL2Dv (p : ℕ) (d lamX lamY : ℝ) :
    Matrix (Fin (p + 1) × Fin (p + 1)) (Fin (p + 1) × Fin (p + 1)) ℝ :=
  let P : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.vecMulVec (weightVec p) (fun _ ↦ 1)
  blockL2D0 p d lamX lamY -
    (2 * d * lamX) • ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ P) -
    (2 * d * lamY) • (P ⊗ₖ (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ))

theorem blockL2Dv_def (p : ℕ) (d lamX lamY : ℝ) :
    blockL2Dv p d lamX lamY =
      let P : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.vecMulVec (weightVec p) (fun _ ↦ 1)
      blockL2D0 p d lamX lamY -
        (2 * d * lamX) • ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) ⊗ₖ P) -
        (2 * d * lamY) • (P ⊗ₖ (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)) := by rfl

/-- 3D high-order diagonal block factor `L_{3d}` (`app:3D_DGSEM_scheme`). -/
noncomputable def blockL3D (p : ℕ) (lamX lamY lamZ : ℝ) :
    Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
      ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) ℝ :=
  let I : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1
  1 - (2 * lamX) • ((I ⊗ₖ I) ⊗ₖ calLMatrix p) -
    (2 * lamY) • ((I ⊗ₖ calLMatrix p) ⊗ₖ I) -
    (2 * lamZ) • ((calLMatrix p ⊗ₖ I) ⊗ₖ I)

theorem blockL3D_def (p : ℕ) (lamX lamY lamZ : ℝ) :
    blockL3D p lamX lamY lamZ =
      let I : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1
      1 - (2 * lamX) • ((I ⊗ₖ I) ⊗ₖ calLMatrix p) -
        (2 * lamY) • ((I ⊗ₖ calLMatrix p) ⊗ₖ I) -
        (2 * lamZ) • ((calLMatrix p ⊗ₖ I) ⊗ₖ I) := by rfl

/-- Shifted 3D diagonal block factor `L_{3d}^0 = L_{3d} + 2 d (λ_x + λ_y + λ_z) (I ⊗ I ⊗ I)`
(`app:3D_DGSEM_scheme`). -/
noncomputable def blockL3D0 (p : ℕ) (d lamX lamY lamZ : ℝ) :
    Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
      ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) ℝ :=
  blockL3D p lamX lamY lamZ + (2 * d * (lamX + lamY + lamZ)) • 1

theorem blockL3D0_def (p : ℕ) (d lamX lamY lamZ : ℝ) :
    blockL3D0 p d lamX lamY lamZ =
      blockL3D p lamX lamY lamZ + (2 * d * (lamX + lamY + lamZ)) • 1 := by rfl

/-- 3D low-order diagonal block factor `L_{3d}^v` with graph viscosity (`app:3D_DGSEM_scheme`). -/
noncomputable def blockL3Dv (p : ℕ) (d lamX lamY lamZ : ℝ) :
    Matrix ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1))
      ((Fin (p + 1) × Fin (p + 1)) × Fin (p + 1)) ℝ :=
  let I : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1
  let P : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.vecMulVec (weightVec p) (fun _ ↦ 1)
  blockL3D0 p d lamX lamY lamZ -
    (2 * d * lamX) • ((I ⊗ₖ I) ⊗ₖ P) -
    (2 * d * lamY) • ((I ⊗ₖ P) ⊗ₖ I) -
    (2 * d * lamZ) • ((P ⊗ₖ I) ⊗ₖ I)

theorem blockL3Dv_def (p : ℕ) (d lamX lamY lamZ : ℝ) :
    blockL3Dv p d lamX lamY lamZ =
      let I : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1
      let P : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.vecMulVec (weightVec p) (fun _ ↦ 1)
      blockL3D0 p d lamX lamY lamZ -
        (2 * d * lamX) • ((I ⊗ₖ I) ⊗ₖ P) -
        (2 * d * lamY) • ((I ⊗ₖ P) ⊗ₖ I) -
        (2 * d * lamZ) • ((P ⊗ₖ I) ⊗ₖ I) := by rfl

/-! ### Zhang–Shu linear scaling limiter (`eq:pos_limiter`) -/

/-- The Zhang–Shu linear scaling parameter `θ_κ` (`eq:pos_limiter`) for a cell with normalized
positive quadrature weights `w` and nodal values `U`. -/
noncomputable def linearScalingTheta {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (m M : ℝ) (U : ι → ℝ) : ℝ :=
  let ubar : ℝ := ∑ k : ι, w k * U k
  let umax : ℝ := Finset.univ.sup' Finset.univ_nonempty U
  let umin : ℝ := Finset.univ.inf' Finset.univ_nonempty U
  let tMax : ℝ := if umax = ubar then 1 else |(M - ubar) / (umax - ubar)|
  let tMin : ℝ := if umin = ubar then 1 else |(m - ubar) / (umin - ubar)|
  min (min tMax tMin) 1

theorem linearScalingTheta_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (m M : ℝ) (U : ι → ℝ) :
    linearScalingTheta w m M U =
      let ubar : ℝ := ∑ k : ι, w k * U k
      let umax : ℝ := Finset.univ.sup' Finset.univ_nonempty U
      let umin : ℝ := Finset.univ.inf' Finset.univ_nonempty U
      let tMax : ℝ := if umax = ubar then 1 else |(M - ubar) / (umax - ubar)|
      let tMin : ℝ := if umin = ubar then 1 else |(m - ubar) / (umin - ubar)|
      min (min tMax tMin) 1 := by rfl

/-- The Zhang–Shu linear scaling limiter `Ũ_κ = θ_κ U_κ + (1 - θ_κ) ⟨u⟩_κ 1`
(`eq:pos_limiter`). -/
noncomputable def linearScalingLimiter {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (m M : ℝ) (U : ι → ℝ) (k : ι) : ℝ :=
  let ubar : ℝ := ∑ j : ι, w j * U j
  let θ : ℝ := linearScalingTheta w m M U
  θ * U k + (1 - θ) * ubar

theorem linearScalingLimiter_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (m M : ℝ) (U : ι → ℝ) :
    linearScalingLimiter w m M U = fun k ↦
      let ubar : ℝ := ∑ j : ι, w j * U j
      let θ : ℝ := linearScalingTheta w m M U
      θ * U k + (1 - θ) * ubar := by rfl

@[simp]
theorem linearScalingLimiter_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (m M : ℝ) (U : ι → ℝ) (k : ι) :
    linearScalingLimiter w m M U k =
      linearScalingTheta w m M U * U k +
        (1 - linearScalingTheta w m M U) * (∑ j : ι, w j * U j) := by rfl

end

end Papers.arxiv_2310_19521
