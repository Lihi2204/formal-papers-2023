module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, Filippo
   Zanetti, "A regularized Interior Point Method for sparse Optimal Transport on Graphs",
   arXiv:2307.05186, https://arxiv.org/abs/2307.05186v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Proximal-Stabilized Interior Point Method: Foundations and Inexact Newton System

Core definitions and foundational properties for the Proximal-Stabilized Interior Point Method
(PS-IPM) applied to Beckmann optimal transport on directed graphs, formalized from
`arXiv:2307.05186v1`:

1. **Beckmann optimal transport on a directed graph**: probability distributions
   `ProbabilityTheory.IsProbDist` (`probDist_sum_sub_eq_zero`), Beckmann feasibility
   `IsBeckmannFeasible` (linked to `IsQPStdPrimalFeasible`), linear transport objective
   `beckmannObj`, optimal Beckmann transport cost `beckmannOTCost`, oriented vertex–edge incidence
   matrix `graphIncMatrix`, and its zero-column-sum and flow-conservation identities.
2. **Regularized PPM(k) subproblem, KKT solutions, and natural residual**: regularized primal and
   dual residuals `ppmPrimalResidual` and `ppmDualResidual`, KKT optimality predicate
   `IsPPMSolution`, natural residual components `ppmNaturalResidualX` and `ppmNaturalResidualY`,
   and the exact equivalence between KKT solutions and vanishing of the natural residual.
3. **Regularized normal matrix, central-path neighbourhood, and inexact Newton system**:
   regularized diagonal scaling `regDiag`, regularized normal matrix `regNormalMatrix` with
   symmetry and unconditional positive definiteness (requiring no full row rank on `A`),
   infeasible central-path neighbourhood `InInfeasibleNbhd`, Newton right-hand sides `rhsDual`,
   `rhsPrimal`, `rhsComp`, `reducedRhsPrimal`, inexact Newton system `IsInexactNewtonStep`,
   exact reduction to the regularized normal equations `isInexactNewtonStep_iff_normal`, and
   unique solvability `existsUnique_isInexactNewtonStep`.
4. **Single-step algebraic progress identities**: affine progression of dual and primal residuals
   (`ppmDualResidual_step`, `ppmPrimalResidual_step`), linearized and quadratic complementarity
   product identities (`dotProduct_step_linear`, `dotProduct_step_quad`), and coordinatewise
   quadratic complementarity progress (`coord_step_quad`).
5. **Concrete `K₂` non-vacuity witness**: an explicit witness on `Fin 2` vertices and `Fin 1` edge
   jointly inhabiting `ProbabilityTheory.IsProbDist`, `IsBeckmannFeasible`, `InInfeasibleNbhd`,
   `IsInexactNewtonStep`, and positive definiteness of `regNormalMatrix`.

## Main declarations

- Beckmann OT on graphs: `Papers.arxiv_2307_05186.probDist_sum_sub_eq_zero`,
  `Papers.arxiv_2307_05186.IsBeckmannFeasible`,
  `Papers.arxiv_2307_05186.isBeckmannFeasible_iff_isQPStdPrimalFeasible`,
  `Papers.arxiv_2307_05186.beckmannObj`,
  `Papers.arxiv_2307_05186.beckmannOTCost`,
  `Papers.arxiv_2307_05186.graphIncMatrix`,
  `Papers.arxiv_2307_05186.sum_graphIncMatrix_col`,
  `Papers.arxiv_2307_05186.sum_mulVec_graphIncMatrix`.
- PPM(k) subproblem and natural residual: `Papers.arxiv_2307_05186.ppmPrimalResidual`,
  `Papers.arxiv_2307_05186.ppmDualResidual`,
  `Papers.arxiv_2307_05186.IsPPMSolution`,
  `Papers.arxiv_2307_05186.ppmNaturalResidualX`,
  `Papers.arxiv_2307_05186.ppmNaturalResidualY`,
  `Papers.arxiv_2307_05186.isPPMSolution_iff_ppmNaturalResidual_eq_zero`,
  `Papers.arxiv_2307_05186.ppmNaturalResidual_eq_zero_iff`,
  `Papers.arxiv_2307_05186.existsUnique_isPPMSolution`,
  `Papers.arxiv_2307_05186.IsPPMInnerStopSatisfied`,
  `Papers.arxiv_2307_05186.IsOuterStopSatisfied`.
- Regularized normal matrix, neighbourhood, and inexact Newton system:
  `Papers.arxiv_2307_05186.regDiag`,
  `Papers.arxiv_2307_05186.inv_ipmScalingInvDiag_add_smul_one`,
  `Papers.arxiv_2307_05186.posDef_regDiag`,
  `Papers.arxiv_2307_05186.regDiag_diag_pos`,
  `Papers.arxiv_2307_05186.regDiag_diag_lt_inv_rho`,
  `Papers.arxiv_2307_05186.regNormalMatrix`,
  `Papers.arxiv_2307_05186.regNormalMatrix_eq_mul_regDiag`,
  `Papers.arxiv_2307_05186.isSymm_regNormalMatrix`,
  `Papers.arxiv_2307_05186.posDef_regNormalMatrix`,
  `Papers.arxiv_2307_05186.InInfeasibleNbhd`,
  `Papers.arxiv_2307_05186.rhsDual`, `Papers.arxiv_2307_05186.rhsPrimal`,
  `Papers.arxiv_2307_05186.rhsComp`, `Papers.arxiv_2307_05186.reducedRhsPrimal`,
  `Papers.arxiv_2307_05186.IsInexactNewtonStep`,
  `Papers.arxiv_2307_05186.isInexactNewtonStep_iff_normal`,
  `Papers.arxiv_2307_05186.existsUnique_isInexactNewtonStep`.
- Single-step progress identities and witness:
  `Papers.arxiv_2307_05186.ppmDualResidual_step`,
  `Papers.arxiv_2307_05186.ppmPrimalResidual_step`,
  `Papers.arxiv_2307_05186.dotProduct_step_linear`,
  `Papers.arxiv_2307_05186.dotProduct_step_quad`,
  `Papers.arxiv_2307_05186.coord_step_quad`,
  `Papers.arxiv_2307_05186.exists_k2_psipm_witness`.

## Source correspondence

Corresponds to `arXiv:2307.05186v1`:
- Section 1: `probDist_sum_sub_eq_zero`, `IsBeckmannFeasible`,
  `isBeckmannFeasible_iff_isQPStdPrimalFeasible`, `beckmannObj`, `beckmannOTCost`, `graphIncMatrix`,
  `sum_graphIncMatrix_col`, `sum_mulVec_graphIncMatrix`.
- Section 2.1: `ppmPrimalResidual`, `ppmDualResidual`, `IsPPMSolution`,
  `ppmNaturalResidualX`, `ppmNaturalResidualY`, `isPPMSolution_iff_ppmNaturalResidual_eq_zero`,
  `ppmNaturalResidual_eq_zero_iff`, `existsUnique_isPPMSolution`.
- Section 2.2 (, –,
  , , ,
  ): `regDiag`, `inv_ipmScalingInvDiag_add_smul_one`,
  `posDef_regDiag`, `regDiag_diag_pos`, `regDiag_diag_lt_inv_rho`, `regNormalMatrix`,
  `regNormalMatrix_eq_mul_regDiag`, `isSymm_regNormalMatrix`, `posDef_regNormalMatrix`,
  `InInfeasibleNbhd`, `rhsDual`, `rhsPrimal`, `rhsComp`, `reducedRhsPrimal`,
  `IsInexactNewtonStep`, `isInexactNewtonStep_iff_normal`, `existsUnique_isInexactNewtonStep`.
- Section 3: `ppmDualResidual_step`, `ppmPrimalResidual_step`,
  `dotProduct_step_linear`, `dotProduct_step_quad`, `coord_step_quad`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2307_05186

open Optimization.InteriorPoint ProbabilityTheory

/-! ### 1. Beckmann Optimal Transport Problem on a Directed Graph -/

section BeckmannOT

/-- The difference of two probability distributions has total mass `0`. -/
theorem probDist_sum_sub_eq_zero {V : Type*} [Fintype V] {ρ₀ ρ₁ : V → ℝ}
    (h₀ : IsProbDist ρ₀) (h₁ : IsProbDist ρ₁) : ∑ v, (ρ₁ - ρ₀) v = 0 := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, h₁.sum_eq_one, h₀.sum_eq_one, sub_self]

/-- Primal feasibility for the Beckmann optimal transport problem: flow conservation
`A *ᵥ x = ρ₁ - ρ₀` and nonnegativity `0 ≤ x e` on every directed edge `e`. -/
def IsBeckmannFeasible {V E : Type*} [Fintype E] (A : Matrix V E ℝ) (ρ₀ ρ₁ : V → ℝ)
    (x : E → ℝ) : Prop :=
  A *ᵥ x = ρ₁ - ρ₀ ∧ ∀ e, 0 ≤ x e

/-- Definitional unfolding of `IsBeckmannFeasible`. -/
theorem isBeckmannFeasible_def {V E : Type*} [Fintype E] (A : Matrix V E ℝ) (ρ₀ ρ₁ : V → ℝ)
    (x : E → ℝ) :
    IsBeckmannFeasible A ρ₀ ρ₁ x = (A *ᵥ x = ρ₁ - ρ₀ ∧ ∀ e, 0 ≤ x e) := rfl

/-- Characterization of `IsBeckmannFeasible`. -/
@[simp, grind =] theorem isBeckmannFeasible_iff {V E : Type*} [Fintype E] {A : Matrix V E ℝ}
    {ρ₀ ρ₁ : V → ℝ} {x : E → ℝ} :
    IsBeckmannFeasible A ρ₀ ρ₁ x ↔ A *ᵥ x = ρ₁ - ρ₀ ∧ ∀ e, 0 ≤ x e := Iff.rfl

/-- A Beckmann feasible flow satisfies `A *ᵥ x = ρ₁ - ρ₀`. -/
theorem IsBeckmannFeasible.mulVec_eq {V E : Type*} [Fintype E] {A : Matrix V E ℝ}
    {ρ₀ ρ₁ : V → ℝ} {x : E → ℝ} (h : IsBeckmannFeasible A ρ₀ ρ₁ x) :
    A *ᵥ x = ρ₁ - ρ₀ := h.1

/-- Every edge flow of a Beckmann feasible vector is nonnegative. -/
theorem IsBeckmannFeasible.nonneg {V E : Type*} [Fintype E] {A : Matrix V E ℝ}
    {ρ₀ ρ₁ : V → ℝ} {x : E → ℝ} (h : IsBeckmannFeasible A ρ₀ ρ₁ x) (e : E) :
    0 ≤ x e := h.2 e

/-- Beckmann feasibility coincides with standard-form QP primal feasibility for right-hand side
`ρ₁ - ρ₀`. -/
theorem isBeckmannFeasible_iff_isQPStdPrimalFeasible {V E : Type*} [Fintype E]
    (A : Matrix V E ℝ) (ρ₀ ρ₁ : V → ℝ) (x : E → ℝ) :
    IsBeckmannFeasible A ρ₀ ρ₁ x ↔ IsQPStdPrimalFeasible A (ρ₁ - ρ₀) x := by
  rw [isBeckmannFeasible_iff, isQPStdPrimalFeasible_iff]

/-- Linear transport objective `c ⬝ᵥ x` for the Beckmann optimal transport problem. -/
def beckmannObj {E : Type*} [Fintype E] (c x : E → ℝ) : ℝ :=
  c ⬝ᵥ x

/-- Definitional unfolding of `beckmannObj`. -/
theorem beckmannObj_def {E : Type*} [Fintype E] (c x : E → ℝ) :
    beckmannObj c x = c ⬝ᵥ x := rfl

/-- The Beckmann objective vanishes at the zero flow. -/
@[simp, grind =] theorem beckmannObj_zero_right {E : Type*} [Fintype E] (c : E → ℝ) :
    beckmannObj c 0 = 0 := by
  simp [beckmannObj_def]

/-- The Beckmann objective equals the standard-form QP primal objective with `Q = 0`. -/
theorem beckmannObj_eq_qpStdPrimalObj {E : Type*} [Fintype E] (c x : E → ℝ) :
    beckmannObj c x = qpStdPrimalObj 0 c x := by
  rw [beckmannObj_def, qpStdPrimalObj_zero_matrix]

/-- Optimal Beckmann transport cost `inf { c ⬝ᵥ x | IsBeckmannFeasible A ρ₀ ρ₁ x }` on a graph
with incidence matrix `A`, source distribution `ρ₀`, target distribution `ρ₁`, and edge cost vector
`c` (guarded by `0 ≤ c` and feasibility when taking infima in `ℝ`). -/
noncomputable def beckmannOTCost {V E : Type*} [Fintype E] (A : Matrix V E ℝ) (ρ₀ ρ₁ : V → ℝ)
    (c : E → ℝ) : ℝ :=
  sInf { beckmannObj c x | x ∈ { x | IsBeckmannFeasible A ρ₀ ρ₁ x } }

/-- Definitional unfolding of `beckmannOTCost`. -/
theorem beckmannOTCost_def {V E : Type*} [Fintype E] (A : Matrix V E ℝ) (ρ₀ ρ₁ : V → ℝ)
    (c : E → ℝ) :
    beckmannOTCost A ρ₀ ρ₁ c =
      sInf { beckmannObj c x | x ∈ { x | IsBeckmannFeasible A ρ₀ ρ₁ x } } := rfl

/-- For nonnegative edge costs `0 ≤ c e`, the optimal Beckmann transport cost is bounded above by
the transport objective of every feasible flow `x`. -/
theorem beckmannOTCost_le_beckmannObj {V E : Type*} [Fintype E] {A : Matrix V E ℝ}
    {ρ₀ ρ₁ : V → ℝ} {c x : E → ℝ} (hc : ∀ e, 0 ≤ c e) (hx : IsBeckmannFeasible A ρ₀ ρ₁ x) :
    beckmannOTCost A ρ₀ ρ₁ c ≤ beckmannObj c x := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hc e) (hy.nonneg e)

/-- Oriented vertex–edge incidence matrix of a directed graph with endpoints `src, dst : E → V`:
entry `(v, e)` is `+1` if `v = dst e ≠ src e`, `-1` if `v = src e ≠ dst e`, and `0` otherwise. -/
def graphIncMatrix {V E : Type*} [DecidableEq V] (src dst : E → V) : Matrix V E ℝ :=
  Matrix.of fun v e ↦
    if v = dst e then (if v = src e then 0 else 1) else if v = src e then -1 else 0

/-- Definitional unfolding of `graphIncMatrix`. -/
theorem graphIncMatrix_def {V E : Type*} [DecidableEq V] (src dst : E → V) :
    graphIncMatrix src dst = Matrix.of fun v e ↦
      if v = dst e then (if v = src e then 0 else 1) else if v = src e then -1 else 0 := rfl

/-- Entry evaluation of `graphIncMatrix`. -/
@[simp, grind =] theorem graphIncMatrix_apply {V E : Type*} [DecidableEq V]
    (src dst : E → V) (v : V) (e : E) :
    graphIncMatrix src dst v e =
      if v = dst e then (if v = src e then 0 else 1) else if v = src e then -1 else 0 := rfl

/-- Every column of `graphIncMatrix src dst` sums to `0`. -/
theorem sum_graphIncMatrix_col {V E : Type*} [Fintype V] [DecidableEq V]
    (src dst : E → V) (e : E) :
    ∑ v, graphIncMatrix src dst v e = 0 := by
  by_cases h : dst e = src e
  · refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp only [graphIncMatrix_apply, h]
    split_ifs <;> rfl
  · have hsum : ∀ v : V, graphIncMatrix src dst v e =
        (if v = dst e then (1 : ℝ) else 0) + (if v = src e then (-1 : ℝ) else 0) := by
      intro v
      simp only [graphIncMatrix_apply]
      by_cases h1 : v = dst e
      · simp [h1, h]
      · by_cases h2 : v = src e
        · simp [h2, Ne.symm h]
        · simp [h1, h2]
    simp_rw [hsum]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- The entries of `graphIncMatrix src dst *ᵥ x` sum to `0` for every edge vector `x`. -/
theorem sum_mulVec_graphIncMatrix {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (x : E → ℝ) :
    ∑ v, (graphIncMatrix src dst *ᵥ x) v = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.sum_mul, sum_graphIncMatrix_col, zero_mul]

end BeckmannOT

/-! ### 2. Regularized PPM(k) Subproblem, KKT Solutions, and Natural Residual -/

section PPMSubproblem

variable {m n : Type*}

/-- Primal residual `A *ᵥ x + δ • (y - yk) - b` of the `k`-th regularized PPM subproblem. -/
def ppmPrimalResidual [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (δ : ℝ) (yk : m → ℝ)
    (x : n → ℝ) (y : m → ℝ) : m → ℝ :=
  A *ᵥ x + δ • (y - yk) - b

/-- Definitional unfolding of `ppmPrimalResidual`. -/
theorem ppmPrimalResidual_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (δ : ℝ) (yk : m → ℝ)
    (x : n → ℝ) (y : m → ℝ) :
    ppmPrimalResidual A b δ yk x y = A *ᵥ x + δ • (y - yk) - b := rfl

/-- Coordinatewise evaluation of `ppmPrimalResidual`. -/
@[simp, grind =] theorem ppmPrimalResidual_apply [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (δ : ℝ) (yk : m → ℝ) (x : n → ℝ) (y : m → ℝ) (i : m) :
    ppmPrimalResidual A b δ yk x y i = (A *ᵥ x) i + δ * (y i - yk i) - b i := rfl

/-- Dual residual `ρ • (x - xk) - Aᵀ *ᵥ y - s + c` of the `k`-th regularized PPM subproblem. -/
def ppmDualResidual [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (ρ : ℝ) (xk : n → ℝ)
    (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) : n → ℝ :=
  ρ • (x - xk) - Aᵀ *ᵥ y - s + c

/-- Definitional unfolding of `ppmDualResidual`. -/
theorem ppmDualResidual_def [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (ρ : ℝ) (xk : n → ℝ)
    (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) :
    ppmDualResidual A c ρ xk x y s = ρ • (x - xk) - Aᵀ *ᵥ y - s + c := rfl

/-- Coordinatewise evaluation of `ppmDualResidual`. -/
@[simp, grind =] theorem ppmDualResidual_apply [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ)
    (ρ : ℝ) (xk : n → ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) (j : n) :
    ppmDualResidual A c ρ xk x y s j = ρ * (x j - xk j) - (Aᵀ *ᵥ y) j - s j + c j := rfl

/-- KKT optimality conditions for a primal–dual triple `(x, y, s)` to solve the `k`-th regularized
PPM subproblem. -/
def IsPPMSolution [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) : Prop :=
  ppmPrimalResidual A b δ yk x y = 0 ∧
    ppmDualResidual A c ρ xk x y s = 0 ∧
    x ⬝ᵥ s = 0 ∧
    (∀ i, 0 ≤ x i) ∧
    (∀ i, 0 ≤ s i)

/-- Definitional unfolding of `IsPPMSolution`. -/
theorem isPPMSolution_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) :
    IsPPMSolution A b c ρ δ xk yk x y s =
      (ppmPrimalResidual A b δ yk x y = 0 ∧
        ppmDualResidual A c ρ xk x y s = 0 ∧
        x ⬝ᵥ s = 0 ∧
        (∀ i, 0 ≤ x i) ∧
        (∀ i, 0 ≤ s i)) := rfl

/-- Characterization of `IsPPMSolution`. -/
@[simp, grind =] theorem isPPMSolution_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} :
    IsPPMSolution A b c ρ δ xk yk x y s ↔
      ppmPrimalResidual A b δ yk x y = 0 ∧
        ppmDualResidual A c ρ xk x y s = 0 ∧
        x ⬝ᵥ s = 0 ∧
        (∀ i, 0 ≤ x i) ∧
        (∀ i, 0 ≤ s i) := Iff.rfl

/-- Primal residual vanishes for any solution of the PPM subproblem. -/
theorem IsPPMSolution.primalResidual_eq_zero [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} (h : IsPPMSolution A b c ρ δ xk yk x y s) :
    ppmPrimalResidual A b δ yk x y = 0 := h.1

/-- Dual residual vanishes for any solution of the PPM subproblem. -/
theorem IsPPMSolution.dualResidual_eq_zero [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} (h : IsPPMSolution A b c ρ δ xk yk x y s) :
    ppmDualResidual A c ρ xk x y s = 0 := h.2.1

/-- Complementarity product vanishes for any solution of the PPM subproblem. -/
theorem IsPPMSolution.dotProduct_eq_zero [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} (h : IsPPMSolution A b c ρ δ xk yk x y s) :
    x ⬝ᵥ s = 0 := h.2.2.1

/-- Primal coordinates are nonnegative for any solution of the PPM subproblem. -/
theorem IsPPMSolution.x_nonneg [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} (h : IsPPMSolution A b c ρ δ xk yk x y s) (i : n) :
    0 ≤ x i := h.2.2.2.1 i

/-- Dual slack coordinates are nonnegative for any solution of the PPM subproblem. -/
theorem IsPPMSolution.s_nonneg [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} (h : IsPPMSolution A b c ρ δ xk yk x y s) (i : n) :
    0 ≤ s i := h.2.2.2.2 i

/-- Primal component of the natural residual for the `k`-th regularized PPM subproblem. -/
def ppmNaturalResidualX [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (ρ : ℝ) (xk : n → ℝ)
    (x : n → ℝ) (y : m → ℝ) : n → ℝ :=
  fun i ↦ x i - max 0 (x i - (ρ * (x i - xk i) + c i - (Aᵀ *ᵥ y) i))

/-- Definitional unfolding of `ppmNaturalResidualX`. -/
theorem ppmNaturalResidualX_def [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (ρ : ℝ) (xk : n → ℝ)
    (x : n → ℝ) (y : m → ℝ) :
    ppmNaturalResidualX A c ρ xk x y =
      fun i ↦ x i - max 0 (x i - (ρ * (x i - xk i) + c i - (Aᵀ *ᵥ y) i)) := rfl

/-- Coordinatewise evaluation of `ppmNaturalResidualX`. -/
@[simp, grind =] theorem ppmNaturalResidualX_apply [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ)
    (ρ : ℝ) (xk : n → ℝ) (x : n → ℝ) (y : m → ℝ) (i : n) :
    ppmNaturalResidualX A c ρ xk x y i =
      x i - max 0 (x i - (ρ * (x i - xk i) + c i - (Aᵀ *ᵥ y) i)) := rfl

/-- Dual component of the natural residual for the `k`-th regularized PPM subproblem, coinciding
with `ppmPrimalResidual` because the projection onto `ℝ^m` is the identity. -/
def ppmNaturalResidualY [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (δ : ℝ) (yk : m → ℝ)
    (x : n → ℝ) (y : m → ℝ) : m → ℝ :=
  ppmPrimalResidual A b δ yk x y

/-- Definitional unfolding of `ppmNaturalResidualY`. -/
theorem ppmNaturalResidualY_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (δ : ℝ) (yk : m → ℝ)
    (x : n → ℝ) (y : m → ℝ) :
    ppmNaturalResidualY A b δ yk x y = ppmPrimalResidual A b δ yk x y := rfl

/-- Coordinatewise evaluation of `ppmNaturalResidualY`. -/
@[simp, grind =] theorem ppmNaturalResidualY_apply [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (δ : ℝ) (yk : m → ℝ) (x : n → ℝ) (y : m → ℝ) (i : m) :
    ppmNaturalResidualY A b δ yk x y i = (A *ᵥ x) i + δ * (y i - yk i) - b i := rfl

private theorem sub_max_zero_eq_zero_iff {a d : ℝ} :
    a - max 0 (a - d) = 0 ↔ 0 ≤ a ∧ 0 ≤ d ∧ a * d = 0 := by
  constructor
  · intro h
    have ha : a = max 0 (a - d) := sub_eq_zero.mp h
    have h0a : 0 ≤ a := ha ▸ le_max_left 0 (a - d)
    have h0d : 0 ≤ d := by
      have hle : a - d ≤ max 0 (a - d) := le_max_right 0 (a - d)
      linarith
    refine ⟨h0a, h0d, ?_⟩
    rcases le_or_gt (a - d) 0 with hle | hgt
    · rw [max_eq_left hle] at ha
      rw [ha, zero_mul]
    · rw [max_eq_right hgt.le] at ha
      have hd0 : d = 0 := by linarith
      rw [hd0, mul_zero]
  · rintro ⟨ha, hd, had⟩
    rcases mul_eq_zero.mp had with rfl | rfl
    · simp [max_eq_left (neg_nonpos.mpr hd)]
    · simp [max_eq_right ha]

/-- A triple `(x, y, s)` solves the `k`-th regularized PPM subproblem if and only if the natural
residual vanishes at `(x, y)` and `s = ρ • (x - xk) - Aᵀ *ᵥ y + c`. -/
theorem isPPMSolution_iff_ppmNaturalResidual_eq_zero [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} :
    IsPPMSolution A b c ρ δ xk yk x y s ↔
      ppmNaturalResidualX A c ρ xk x y = 0 ∧
        ppmNaturalResidualY A b δ yk x y = 0 ∧
        s = ρ • (x - xk) - Aᵀ *ᵥ y + c := by
  have hs_iff : ppmDualResidual A c ρ xk x y s = 0 ↔ s = ρ • (x - xk) - Aᵀ *ᵥ y + c := by
    constructor <;> intro h <;> ext i
    · have hi := congrFun h i
      simp only [ppmDualResidual_apply, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · have hi := congrFun h i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      simp only [ppmDualResidual_apply, Pi.zero_apply]
      linarith
  rw [isPPMSolution_iff, hs_iff, ppmNaturalResidualY_def]
  constructor
  · rintro ⟨hp, hs, hdot, hx, hsnn⟩
    refine ⟨?_, hp, hs⟩
    ext i
    simp only [ppmNaturalResidualX_apply, Pi.zero_apply]
    have hsi : s i = ρ * (x i - xk i) + c i - (Aᵀ *ᵥ y) i := by
      have hi := congrFun hs i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      linarith
    have hcoord : x i * s i = 0 := by
      have hsum : ∀ j ∈ (Finset.univ : Finset n), x j * s j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hx j) (hsnn j)).mp hdot
      exact hsum i (Finset.mem_univ i)
    rw [← hsi]
    exact sub_max_zero_eq_zero_iff.mpr ⟨hx i, hsnn i, hcoord⟩
  · rintro ⟨hrx, hp, hs⟩
    have hcoord : ∀ i, 0 ≤ x i ∧ 0 ≤ s i ∧ x i * s i = 0 := by
      intro i
      have hsi : s i = ρ * (x i - xk i) + c i - (Aᵀ *ᵥ y) i := by
        have hi := congrFun hs i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
        linarith
      have hi := congrFun hrx i
      simp only [ppmNaturalResidualX_apply, Pi.zero_apply, ← hsi] at hi
      exact sub_max_zero_eq_zero_iff.mp hi
    refine ⟨hp, hs, ?_, fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2.1⟩
    exact Finset.sum_eq_zero fun i _ ↦ (hcoord i).2.2

/-- The natural residual vanishes at `(x, y)` if and only if there exists a dual slack `s` such
that `(x, y, s)` solves the `k`-th regularized PPM subproblem. -/
theorem ppmNaturalResidual_eq_zero_iff [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} :
    ppmNaturalResidualX A c ρ xk x y = 0 ∧ ppmNaturalResidualY A b δ yk x y = 0 ↔
      ∃ s, IsPPMSolution A b c ρ δ xk yk x y s := by
  constructor
  · rintro ⟨hrx, hry⟩
    refine ⟨ρ • (x - xk) - Aᵀ *ᵥ y + c, ?_⟩
    exact isPPMSolution_iff_ppmNaturalResidual_eq_zero.mpr ⟨hrx, hry, rfl⟩
  · rintro ⟨s, hs⟩
    have h := isPPMSolution_iff_ppmNaturalResidual_eq_zero.mp hs
    exact ⟨h.1, h.2.1⟩

/-- Existence and uniqueness of the optimal primal–dual KKT solution `(xStar, yStar, sStar)` to
the regularized PPM subproblem whenever `0 < ρ` and `0 < δ`. -/
theorem existsUnique_isPPMSolution [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (xk : n → ℝ) (yk : m → ℝ) :
    ∃! sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      IsPPMSolution A b c ρ δ xk yk sol.1 sol.2.1 sol.2.2 := by
  classical
  let yOf : (n → ℝ) → (m → ℝ) := fun x ↦ yk + δ⁻¹ • (b - A *ᵥ x)
  let f : (n → ℝ) → ℝ := fun x ↦
    c ⬝ᵥ x + (ρ / 2) * ((x - xk) ⬝ᵥ (x - xk)) + (δ / 2) * (yOf x ⬝ᵥ yOf x)
  have hf_cont : Continuous f := by
    have hy_cont : ∀ v : m, Continuous (fun x : n → ℝ ↦ yOf x v) := fun v ↦ by
      simp only [yOf, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct]
      fun_prop
    simp only [f, dotProduct, Pi.sub_apply]
    fun_prop
  let C₀ : ℝ := ∑ i : n, ((ρ / 2) * xk i ^ 2 + (2 / ρ) * c i ^ 2)
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun i _ ↦ by positivity
  have hcoercive : ∀ x : n → ℝ, (ρ / 8) * (∑ i : n, x i ^ 2) - C₀ ≤ f x := fun x ↦ by
    have h1 : (ρ / 8) * (∑ i : n, x i ^ 2) - C₀ ≤
        c ⬝ᵥ x + (ρ / 2) * ((x - xk) ⬝ᵥ (x - xk)) := by
      simp only [C₀, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hid : (ρ / 2) * ((x i - xk i) * (x i - xk i)) + c i * x i +
          ((ρ / 2) * xk i ^ 2 + (2 / ρ) * c i ^ 2) - (ρ / 8) * x i ^ 2 =
          ρ * (x i / 2 - xk i) ^ 2 + (ρ / 8) * (x i + 4 * c i / ρ) ^ 2 := by
        field_simp [hρ.ne']; ring
      linarith [mul_nonneg hρ.le (sq_nonneg (x i / 2 - xk i)),
        mul_nonneg (by linarith : 0 ≤ ρ / 8) (sq_nonneg (x i + 4 * c i / ρ))]
    have h2 : 0 ≤ (δ / 2) * (yOf x ⬝ᵥ yOf x) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    dsimp only [f]
    linarith [h1, h2]
  let R : ℝ := Real.sqrt (8 / ρ * (|f 0| + C₀ + 1))
  have hR_arg : 0 < 8 / ρ * (|f 0| + C₀ + 1) := by positivity
  have hR_sq : R ^ 2 = 8 / ρ * (|f 0| + C₀ + 1) := Real.sq_sqrt hR_arg.le
  let S : Set (n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) R
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0_mem : (0 : n → ℝ) ∈ S := fun _ _ ↦ ⟨le_rfl, Real.sqrt_nonneg _⟩
  obtain ⟨xStar, hxS, hxMin⟩ := hS_comp.exists_isMinOn ⟨0, h0_mem⟩ hf_cont.continuousOn
  have hxStar_nn : ∀ i, 0 ≤ xStar i := fun i ↦ (hxS i (Set.mem_univ i)).1
  have hglobal : ∀ x : n → ℝ, (∀ i, 0 ≤ x i) → f xStar ≤ f x := fun x hx ↦ by
    by_cases hmem : x ∈ S
    · exact hxMin hmem
    · simp only [S, Set.mem_univ_pi, Set.mem_Icc, not_forall, not_and, not_le] at hmem
      obtain ⟨i₀, hi₀⟩ := hmem
      have hgt : R < x i₀ := hi₀ (hx i₀)
      have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
      have hsq_gt : R ^ 2 < x i₀ ^ 2 := by nlinarith
      have hsum_gt : R ^ 2 < ∑ i : n, x i ^ 2 :=
        lt_of_lt_of_le hsq_gt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
      have hmul : (ρ / 8) * R ^ 2 < (ρ / 8) * ∑ i : n, x i ^ 2 :=
        mul_lt_mul_of_pos_left hsum_gt (by positivity)
      have hval : (ρ / 8) * R ^ 2 = |f 0| + C₀ + 1 := by
        rw [hR_sq]; field_simp [hρ.ne']
      have hfx_gt : |f 0| + 1 < f x := by linarith [hcoercive x]
      exact (hxMin h0_mem).trans (by linarith [le_abs_self (f 0)])
  let yStar : m → ℝ := yOf xStar
  let sStar : n → ℝ := ρ • (xStar - xk) - Aᵀ *ᵥ yStar + c
  let eOf : n → (n → ℝ) := fun i j ↦ if j = i then 1 else 0
  have he_dot : ∀ (u : n → ℝ) (i : n), u ⬝ᵥ eOf i = u i := fun u i ↦ by
    simp [dotProduct, eOf]
  have hquad_var : ∀ (i : n) (t : ℝ),
      f (xStar + t • eOf i) - f xStar =
        t * sStar i + t ^ 2 * (ρ / 2 + (2 * δ)⁻¹ * ((A *ᵥ eOf i) ⬝ᵥ (A *ᵥ eOf i))) := by
    intro i t
    let e := eOf i
    have hce : c ⬝ᵥ e = c i := he_dot c i
    have hxe : (xStar - xk) ⬝ᵥ e = xStar i - xk i := he_dot (xStar - xk) i
    have hee : e ⬝ᵥ e = 1 := by simpa [e, eOf] using he_dot e i
    have hy_step : yOf (xStar + t • e) = yStar - (t * δ⁻¹) • (A *ᵥ e) := by
      ext v
      simp only [yOf, yStar, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_add, Matrix.mulVec_smul]
      ring
    have hAy : yStar ⬝ᵥ (A *ᵥ e) = (Aᵀ *ᵥ yStar) i := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact he_dot (Aᵀ *ᵥ yStar) i
    have hc_diff : c ⬝ᵥ (xStar + t • e) - c ⬝ᵥ xStar = t * c i := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hce]; ring
    have hx_diff : (xStar + t • e - xk) ⬝ᵥ (xStar + t • e - xk) -
        (xStar - xk) ⬝ᵥ (xStar - xk) = 2 * t * (xStar i - xk i) + t ^ 2 := by
      have hre : xStar + t • e - xk = (xStar - xk) + t • e := by ext j; simp; ring
      rw [hre, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, dotProduct_comm e (xStar - xk), hxe, hee]
      simp only [smul_eq_mul]; ring
    have hy_diff : yOf (xStar + t • e) ⬝ᵥ yOf (xStar + t • e) - yStar ⬝ᵥ yStar =
        -2 * t * δ⁻¹ * (Aᵀ *ᵥ yStar) i +
          t ^ 2 * δ⁻¹ ^ 2 * ((A *ᵥ e) ⬝ᵥ (A *ᵥ e)) := by
      rw [hy_step, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, dotProduct_comm (A *ᵥ e) yStar, hAy]
      simp only [smul_eq_mul]; ring
    have hcomb : f (xStar + t • e) - f xStar =
        (c ⬝ᵥ (xStar + t • e) - c ⬝ᵥ xStar) +
          (ρ / 2) * ((xStar + t • e - xk) ⬝ᵥ (xStar + t • e - xk) -
            (xStar - xk) ⬝ᵥ (xStar - xk)) +
          (δ / 2) * (yOf (xStar + t • e) ⬝ᵥ yOf (xStar + t • e) - yStar ⬝ᵥ yStar) := by
      simp only [f]; ring
    rw [hcomb, hc_diff, hx_diff, hy_diff]
    have hs_i : sStar i = ρ * (xStar i - xk i) - (Aᵀ *ᵥ yStar) i + c i := rfl
    rw [hs_i]
    field_simp [hδ.ne']; ring
  have ha_pos : ∀ i : n, 0 < ρ / 2 + (2 * δ)⁻¹ * ((A *ᵥ eOf i) ⬝ᵥ (A *ᵥ eOf i)) := fun i ↦ by
    have hdot_nn : 0 ≤ (A *ᵥ eOf i) ⬝ᵥ (A *ᵥ eOf i) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2 : 0 ≤ (2 * δ)⁻¹ * ((A *ᵥ eOf i) ⬝ᵥ (A *ᵥ eOf i)) :=
      mul_nonneg (inv_nonneg.mpr (by linarith)) hdot_nn
    linarith
  have hsStar_nn : ∀ i, 0 ≤ sStar i := fun i ↦ by
    by_contra hlt
    push Not at hlt
    set a := ρ / 2 + (2 * δ)⁻¹ * ((A *ᵥ eOf i) ⬝ᵥ (A *ᵥ eOf i))
    have ha : 0 < a := ha_pos i
    let t : ℝ := -sStar i / (2 * a)
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hlt) (by linarith)
    have hx_nn : ∀ j, 0 ≤ (xStar + t • eOf i) j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [eOf]; linarith [hxStar_nn j]
      · simp [eOf, hji, hxStar_nn j]
    have hdiff_neg : f (xStar + t • eOf i) - f xStar < 0 := by
      rw [hquad_var i t]
      have hid : t * sStar i + t ^ 2 * a = -(sStar i ^ 2) / (4 * a) := by
        simp only [t]; field_simp [ha.ne']; ring
      rw [hid]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hlt.ne)) (by linarith)
    linarith [hglobal _ hx_nn]
  have hcomp_zero : ∀ i, xStar i * sStar i = 0 := fun i ↦ by
    rcases eq_or_lt_of_le (hxStar_nn i) with hx0 | hxpos
    · rw [← hx0, zero_mul]
    · rcases eq_or_lt_of_le (hsStar_nn i) with hs0 | hspos
      · rw [← hs0, mul_zero]
      · exfalso
        set a := ρ / 2 + (2 * δ)⁻¹ * ((A *ᵥ eOf i) ⬝ᵥ (A *ᵥ eOf i))
        have ha : 0 < a := ha_pos i
        let t : ℝ := -min (xStar i) (sStar i / (2 * a))
        have hmin_pos : 0 < min (xStar i) (sStar i / (2 * a)) :=
          lt_min hxpos (div_pos hspos (by linarith))
        have ht_neg : t < 0 := neg_lt_zero.mpr hmin_pos
        have hx_ge : 0 ≤ xStar i + t := by linarith [min_le_left (xStar i) (sStar i / (2 * a))]
        have hx_nn : ∀ j, 0 ≤ (xStar + t • eOf i) j := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa [eOf] using hx_ge
          · simp [eOf, hji, hxStar_nn j]
        have hs_pos : 0 < sStar i + t * a := by
          have hle : min (xStar i) (sStar i / (2 * a)) ≤ sStar i / (2 * a) := min_le_right _ _
          have hta : -(sStar i / 2) ≤ t * a := by
            have := mul_le_mul_of_nonneg_right (show -(sStar i / (2 * a)) ≤ t by linarith) ha.le
            have hid : -(sStar i / (2 * a)) * a = -(sStar i / 2) := by field_simp [ha.ne']
            linarith
          linarith
        have hdiff_neg : f (xStar + t • eOf i) - f xStar < 0 := by
          rw [hquad_var i t, show t * sStar i + t ^ 2 * a = t * (sStar i + t * a) by ring]
          exact mul_neg_of_neg_of_pos ht_neg hs_pos
        linarith [hglobal _ hx_nn]
  have hsol : IsPPMSolution A b c ρ δ xk yk xStar yStar sStar := by
    rw [isPPMSolution_iff]
    refine ⟨?_, ?_, Finset.sum_eq_zero fun i _ ↦ hcomp_zero i, hxStar_nn, hsStar_nn⟩
    · ext v
      simp only [ppmPrimalResidual_apply, yStar, yOf, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      field_simp [hδ.ne']; ring
    · ext i; simp [ppmDualResidual_apply, sStar]
  refine ⟨(xStar, yStar, sStar), hsol, ?_⟩
  rintro ⟨x', y', s'⟩ hsol'
  dsimp only at hsol'
  have hid : ρ * ((x' - xStar) ⬝ᵥ (x' - xStar)) + δ * ((y' - yStar) ⬝ᵥ (y' - yStar)) =
      (x' - xStar) ⬝ᵥ (s' - sStar) := by
    have hp1 := hsol'.primalResidual_eq_zero
    have hp0 := hsol.primalResidual_eq_zero
    have hd1 := hsol'.dualResidual_eq_zero
    have hd0 := hsol.dualResidual_eq_zero
    have hp_diff : A *ᵥ (x' - xStar) + δ • (y' - yStar) = 0 := by
      ext v
      have h1 := congrFun hp1 v
      have h0 := congrFun hp0 v
      simp only [ppmPrimalResidual_apply, Pi.zero_apply] at h1 h0
      simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      linarith
    have hd_diff : ρ • (x' - xStar) - Aᵀ *ᵥ (y' - yStar) - (s' - sStar) = 0 := by
      ext i
      have h1 := congrFun hd1 i
      have h0 := congrFun hd0 i
      simp only [ppmDualResidual_apply, Pi.zero_apply] at h1 h0
      simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
    have hdot_d : (x' - xStar) ⬝ᵥ (ρ • (x' - xStar) - Aᵀ *ᵥ (y' - yStar) - (s' - sStar)) = 0 := by
      rw [hd_diff, dotProduct_zero]
    have hdot_p : (y' - yStar) ⬝ᵥ (A *ᵥ (x' - xStar) + δ • (y' - yStar)) = 0 := by
      rw [hp_diff, dotProduct_zero]
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdot_d
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot_p
    have hAT : (x' - xStar) ⬝ᵥ (Aᵀ *ᵥ (y' - yStar)) = (y' - yStar) ⬝ᵥ (A *ᵥ (x' - xStar)) := by
      rw [dotProduct_comm _ (Aᵀ *ᵥ _), Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
        dotProduct_comm]
    linarith
  have hcomp_le : (x' - xStar) ⬝ᵥ (s' - sStar) ≤ 0 := by
    have hexp : (x' - xStar) ⬝ᵥ (s' - sStar) =
        x' ⬝ᵥ s' + xStar ⬝ᵥ sStar - x' ⬝ᵥ sStar - xStar ⬝ᵥ s' := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
    have hx's : 0 ≤ x' ⬝ᵥ sStar :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hsol'.x_nonneg i) (hsol.s_nonneg i)
    have hxs' : 0 ≤ xStar ⬝ᵥ s' :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hsol.x_nonneg i) (hsol'.s_nonneg i)
    rw [hexp, hsol'.dotProduct_eq_zero, hsol.dotProduct_eq_zero]
    linarith
  have hx_eq : x' = xStar := by
    have hnn_y : 0 ≤ δ * ((y' - yStar) ⬝ᵥ (y' - yStar)) :=
      mul_nonneg hδ.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hle0 : (x' - xStar) ⬝ᵥ (x' - xStar) ≤ 0 := by nlinarith
    have h0 : vecNorm (x' - xStar) = 0 :=
      le_antisymm (le_of_sq_le_sq (by rw [vecNorm_sq]; simpa using hle0) le_rfl)
        (vecNorm_nonneg _)
    exact sub_eq_zero.mp (vecNorm_eq_zero_iff.mp h0)
  have hy_eq : y' = yStar := by
    have hnn_x : 0 ≤ ρ * ((x' - xStar) ⬝ᵥ (x' - xStar)) :=
      mul_nonneg hρ.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hle0 : (y' - yStar) ⬝ᵥ (y' - yStar) ≤ 0 := by nlinarith
    have h0 : vecNorm (y' - yStar) = 0 :=
      le_antisymm (le_of_sq_le_sq (by rw [vecNorm_sq]; simpa using hle0) le_rfl)
        (vecNorm_nonneg _)
    exact sub_eq_zero.mp (vecNorm_eq_zero_iff.mp h0)
  have hs_eq : s' = sStar := by
    have hd1 := (isPPMSolution_iff_ppmNaturalResidual_eq_zero.mp hsol').2.2
    have hd0 := (isPPMSolution_iff_ppmNaturalResidual_eq_zero.mp hsol).2.2
    rw [hd1, hd0, hx_eq, hy_eq]
  simp only [Prod.mk.injEq]
  exact ⟨hx_eq, hy_eq, hs_eq⟩

/-- Inner IPM stopping condition: the Euclidean norm of the
natural residual at `(x, y)` is strictly below `σᵣ ^ k / τ₁ * min 1 ‖(x, y) - (xk, yk)‖₂`. -/
def IsPPMInnerStopSatisfied [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ρ δ σr τ₁ : ℝ) (k : ℕ) (xk x : n → ℝ) (yk y : m → ℝ) : Prop :=
  Real.sqrt (ppmNaturalResidualX A c ρ xk x y ⬝ᵥ ppmNaturalResidualX A c ρ xk x y +
      ppmNaturalResidualY A b δ yk x y ⬝ᵥ ppmNaturalResidualY A b δ yk x y) <
    (σr ^ k / τ₁) * min 1 (Real.sqrt ((x - xk) ⬝ᵥ (x - xk) + (y - yk) ⬝ᵥ (y - yk)))

/-- Definitional unfolding of `IsPPMInnerStopSatisfied`. -/
theorem isPPMInnerStopSatisfied_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ρ δ σr τ₁ : ℝ) (k : ℕ) (xk x : n → ℝ) (yk y : m → ℝ) :
    IsPPMInnerStopSatisfied A b c ρ δ σr τ₁ k xk x yk y =
      (Real.sqrt (ppmNaturalResidualX A c ρ xk x y ⬝ᵥ ppmNaturalResidualX A c ρ xk x y +
          ppmNaturalResidualY A b δ yk x y ⬝ᵥ ppmNaturalResidualY A b δ yk x y) <
        (σr ^ k / τ₁) * min 1 (Real.sqrt ((x - xk) ⬝ᵥ (x - xk) + (y - yk) ⬝ᵥ (y - yk)))) :=
  rfl

/-- Outer PPM stopping criterion: dual `ℓ_∞` residual `≤ R * tol`,
primal `ℓ₁` residual `≤ R * tol`, and complementarity measure `max_i min |x_i s_i| |x_i| |s_i|`
at most `tol`, where `R = max ‖A‖_∞ (max ‖b‖_1 ‖c‖_1)`. -/
def IsOuterStopSatisfied [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (tol : ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) : Prop :=
  let infNormA :=
    if h : (Finset.univ : Finset m).Nonempty then
      Finset.univ.sup' h (fun i : m ↦ ∑ j : n, |A i j|)
    else 0
  let R := max infNormA (max (∑ i : m, |b i|) (∑ j : n, |c j|))
  (∀ j : n, |c j - (Aᵀ *ᵥ y) j - s j| ≤ R * tol) ∧
    (∑ i : m, |b i - (A *ᵥ x) i|) ≤ R * tol ∧
    ∀ j : n, min |x j * s j| (min |x j| |s j|) ≤ tol

/-- Definitional unfolding of `IsOuterStopSatisfied`. -/
theorem isOuterStopSatisfied_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (tol : ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) :
    IsOuterStopSatisfied A b c tol x y s =
      (let infNormA :=
        if h : (Finset.univ : Finset m).Nonempty then
          Finset.univ.sup' h (fun i : m ↦ ∑ j : n, |A i j|)
        else 0
      let R := max infNormA (max (∑ i : m, |b i|) (∑ j : n, |c j|))
      (∀ j : n, |c j - (Aᵀ *ᵥ y) j - s j| ≤ R * tol) ∧
        (∑ i : m, |b i - (A *ᵥ x) i|) ≤ R * tol ∧
        ∀ j : n, min |x j * s j| (min |x j| |s j|) ≤ tol) := rfl

end PPMSubproblem

/-! ### 3. Regularized Normal Matrix, Neighbourhood, and Inexact Newton System -/

section RegNormalAndNewton

variable {m n : Type*}

section RegDiag

variable [DecidableEq n]

/-- Regularized diagonal scaling matrix `(Θ⁻¹ + ρ I)⁻¹ = diagonal (fun i ↦ x i / (s i + ρ * x i))`.
-/
noncomputable def regDiag (ρ : ℝ) (x s : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun i ↦ x i / (s i + ρ * x i))

/-- Definitional unfolding of `regDiag`. -/
theorem regDiag_def (ρ : ℝ) (x s : n → ℝ) :
    regDiag ρ x s = Matrix.diagonal (fun i ↦ x i / (s i + ρ * x i)) := rfl

/-- Diagonal entry of `regDiag`. -/
@[simp, grind =] theorem regDiag_apply_same (ρ : ℝ) (x s : n → ℝ) (i : n) :
    regDiag ρ x s i i = x i / (s i + ρ * x i) := by
  simp [regDiag_def]

/-- Off-diagonal entry of `regDiag`. -/
@[simp, grind =] theorem regDiag_apply_ne (ρ : ℝ) (x s : n → ℝ) {i j : n} (hij : i ≠ j) :
    regDiag ρ x s i j = 0 := by
  simp [regDiag_def, hij]

/-- `regDiag ρ x s` is symmetric. -/
theorem isSymm_regDiag (ρ : ℝ) (x s : n → ℝ) : (regDiag ρ x s).IsSymm := by
  rw [regDiag_def]
  exact Matrix.isSymm_diagonal _

/-- Every diagonal entry of `regDiag ρ x s` is strictly positive when `0 < ρ` and `x, s > 0`. -/
theorem regDiag_diag_pos {ρ : ℝ} (hρ : 0 < ρ) {x s : n → ℝ} (hxs : ∀ i, 0 < x i ∧ 0 < s i)
    (i : n) : 0 < regDiag ρ x s i i := by
  rw [regDiag_apply_same]
  exact div_pos (hxs i).1 (add_pos (hxs i).2 (mul_pos hρ (hxs i).1))

/-- Every diagonal entry of `regDiag ρ x s` is strictly less than `1 / ρ` when `0 < ρ` and
`x, s > 0`. -/
theorem regDiag_diag_lt_inv_rho {ρ : ℝ} (hρ : 0 < ρ) {x s : n → ℝ}
    (hxs : ∀ i, 0 < x i ∧ 0 < s i) (i : n) :
    regDiag ρ x s i i < 1 / ρ := by
  rw [regDiag_apply_same]
  have hden : 0 < s i + ρ * x i := add_pos (hxs i).2 (mul_pos hρ (hxs i).1)
  rw [div_lt_div_iff₀ hden hρ]
  linarith [(hxs i).2]

/-- `regDiag ρ x s` is positive definite when `0 < ρ` and `x, s > 0`. -/
theorem posDef_regDiag {ρ : ℝ} (hρ : 0 < ρ) {x s : n → ℝ} (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    (regDiag ρ x s).PosDef := by
  rw [regDiag_def, Matrix.posDef_diagonal_iff]
  intro i
  simpa only [regDiag_apply_same] using regDiag_diag_pos hρ hxs i

/-- Product identity `(ipmScalingInvDiag x s + ρ • 1) * regDiag ρ x s = 1` when `0 < ρ` and
`x, s > 0`. -/
theorem ipmScalingInvDiag_add_smul_one_mul_regDiag [Fintype n] {ρ : ℝ} (hρ : 0 < ρ)
    {x s : n → ℝ} (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    (ipmScalingInvDiag x s + ρ • (1 : Matrix n n ℝ)) * regDiag ρ x s = 1 := by
  have hsum : ipmScalingInvDiag x s + ρ • (1 : Matrix n n ℝ) =
      Matrix.diagonal (fun i ↦ s i / x i + ρ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [ipmScalingInvDiag_def]
    · simp [ipmScalingInvDiag_def, hij]
  rw [hsum, regDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  have hxi : 0 < x i := (hxs i).1
  have hsi : 0 < s i := (hxs i).2
  field_simp

/-- The inverse of `ipmScalingInvDiag x s + ρ • 1` equals `regDiag ρ x s` when `0 < ρ` and
`x, s > 0`. -/
theorem inv_ipmScalingInvDiag_add_smul_one [Fintype n] {ρ : ℝ} (hρ : 0 < ρ)
    {x s : n → ℝ} (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    (ipmScalingInvDiag x s + ρ • (1 : Matrix n n ℝ))⁻¹ = regDiag ρ x s :=
  Matrix.inv_eq_right_inv (ipmScalingInvDiag_add_smul_one_mul_regDiag hρ hxs)

/-- `ipmScalingInvDiag x s + ρ • 1` is invertible when `0 < ρ` and `x, s > 0`. -/
theorem isUnit_ipmScalingInvDiag_add_smul_one [Fintype n] {ρ : ℝ} (hρ : 0 < ρ)
    {x s : n → ℝ} (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    IsUnit (ipmScalingInvDiag x s + ρ • (1 : Matrix n n ℝ)) := by
  have hsum : ipmScalingInvDiag x s + ρ • (1 : Matrix n n ℝ) =
      Matrix.diagonal (fun i ↦ s i / x i + ρ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [ipmScalingInvDiag_def]
    · simp [ipmScalingInvDiag_def, hij]
  have hpd : (ipmScalingInvDiag x s + ρ • (1 : Matrix n n ℝ)).PosDef := by
    rw [hsum, Matrix.posDef_diagonal_iff]
    intro i
    exact add_pos (div_pos (hxs i).2 (hxs i).1) hρ
  exact hpd.isUnit

end RegDiag

section RegNormalMatrix

variable [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Regularized normal-equations matrix `S_{ρ,δ} = A (Θ⁻¹ + ρ I)⁻¹ Aᵀ + δ I`. -/
noncomputable def regNormalMatrix (A : Matrix m n ℝ) (ρ δ : ℝ) (x s : n → ℝ) :
    Matrix m m ℝ :=
  A * (ipmScalingInvDiag x s + ρ • 1)⁻¹ * Aᵀ + δ • 1

/-- Definitional unfolding of `regNormalMatrix`. -/
theorem regNormalMatrix_def (A : Matrix m n ℝ) (ρ δ : ℝ) (x s : n → ℝ) :
    regNormalMatrix A ρ δ x s = A * (ipmScalingInvDiag x s + ρ • 1)⁻¹ * Aᵀ + δ • 1 := rfl

/-- Explicit diagonal form `A * regDiag ρ x s * Aᵀ + δ • 1` of `regNormalMatrix` when `0 < ρ` and
`x, s > 0`. -/
theorem regNormalMatrix_eq_mul_regDiag (A : Matrix m n ℝ) {ρ : ℝ} (δ : ℝ) {x s : n → ℝ}
    (hρ : 0 < ρ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    regNormalMatrix A ρ δ x s = A * regDiag ρ x s * Aᵀ + δ • 1 := by
  rw [regNormalMatrix_def, inv_ipmScalingInvDiag_add_smul_one hρ hxs]

/-- `regNormalMatrix A ρ δ x s` is symmetric. -/
theorem isSymm_regNormalMatrix (A : Matrix m n ℝ) (ρ δ : ℝ) (x s : n → ℝ) :
    (regNormalMatrix A ρ δ x s).IsSymm := by
  have hM : (ipmScalingInvDiag x s + ρ • (1 : Matrix n n ℝ)).IsSymm := by
    have h1 : (ρ • (1 : Matrix n n ℝ)).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
    exact (isSymm_ipmScalingInvDiag x s).add h1
  have hMinv : (ipmScalingInvDiag x s + ρ • (1 : Matrix n n ℝ))⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.eq]
  have hquad : (A * (ipmScalingInvDiag x s + ρ • 1)⁻¹ * Aᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hMinv.eq, Matrix.mul_assoc]
  have hshift : (δ • (1 : Matrix m m ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  rw [regNormalMatrix_def]
  exact hquad.add hshift

/-- `regNormalMatrix A ρ δ x s` is positive definite whenever `0 < ρ`, `0 < δ`, and `x, s > 0`,
with no full-row-rank requirement on `A`. -/
theorem posDef_regNormalMatrix [Finite m] (A : Matrix m n ℝ) {ρ δ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    (regNormalMatrix A ρ δ x s).PosDef := by
  rw [regNormalMatrix_eq_mul_regDiag A δ hρ hxs]
  have hD : (regDiag ρ x s).PosSemidef := (posDef_regDiag hρ hxs).posSemidef
  have hquad : (A * regDiag ρ x s * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD.mul_mul_conjTranspose_same A
  have hshift : (δ • (1 : Matrix m m ℝ)).PosDef := by
    have hdiag : δ • (1 : Matrix m m ℝ) = Matrix.diagonal (fun _ : m ↦ δ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    exact fun _ ↦ hδ
  exact hshift.posSemidef_add hquad

/-- `regNormalMatrix A ρ δ x s` is invertible whenever `0 < ρ`, `0 < δ`, and `x, s > 0`. -/
theorem isUnit_regNormalMatrix [Fintype m] (A : Matrix m n ℝ) {ρ δ : ℝ} {x s : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    IsUnit (regNormalMatrix A ρ δ x s) :=
  (posDef_regNormalMatrix A hρ hδ hxs).isUnit

end RegNormalMatrix

section Neighbourhood

variable [Fintype m] [Fintype n]

/-- Infeasible central-path neighbourhood $\mathcal{N}_k(\bar{\gamma}, \underline{\gamma},
\gamma_p, \gamma_d)$ for the `k`-th regularized PPM subproblem. -/
def InInfeasibleNbhd (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (ρ δ : ℝ)
    (xk : n → ℝ) (yk : m → ℝ) (γBar γUnder γP γD : ℝ)
    (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧
    (∀ i, 0 < s i) ∧
    (∀ i, γUnder * compMeasure x s ≤ x i * s i ∧ x i * s i ≤ γBar * compMeasure x s) ∧
    γP * vecNorm (ppmPrimalResidual A b δ yk x y) ≤ x ⬝ᵥ s ∧
    γD * vecNorm (ppmDualResidual A c ρ xk x y s) ≤ x ⬝ᵥ s

/-- Definitional unfolding of `InInfeasibleNbhd`. -/
theorem inInfeasibleNbhd_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (ρ δ : ℝ)
    (xk : n → ℝ) (yk : m → ℝ) (γBar γUnder γP γD : ℝ)
    (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) :
    InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s =
      ((∀ i, 0 < x i) ∧
        (∀ i, 0 < s i) ∧
        (∀ i, γUnder * compMeasure x s ≤ x i * s i ∧ x i * s i ≤ γBar * compMeasure x s) ∧
        γP * vecNorm (ppmPrimalResidual A b δ yk x y) ≤ x ⬝ᵥ s ∧
        γD * vecNorm (ppmDualResidual A c ρ xk x y s) ≤ x ⬝ᵥ s) := rfl

/-- Characterization of `InInfeasibleNbhd`. -/
@[simp, grind =] theorem inInfeasibleNbhd_iff {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} :
    InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s ↔
      (∀ i, 0 < x i) ∧
        (∀ i, 0 < s i) ∧
        (∀ i, γUnder * compMeasure x s ≤ x i * s i ∧ x i * s i ≤ γBar * compMeasure x s) ∧
        γP * vecNorm (ppmPrimalResidual A b δ yk x y) ≤ x ⬝ᵥ s ∧
        γD * vecNorm (ppmDualResidual A c ρ xk x y s) ≤ x ⬝ᵥ s := Iff.rfl

/-- Primal coordinates are strictly positive in `InInfeasibleNbhd`. -/
theorem InInfeasibleNbhd.x_pos {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ}
    {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) (i : n) : 0 < x i :=
  h.1 i

/-- Dual slack coordinates are strictly positive in `InInfeasibleNbhd`. -/
theorem InInfeasibleNbhd.s_pos {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ}
    {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) (i : n) : 0 < s i :=
  h.2.1 i

/-- Both primal and dual slack coordinates are strictly positive in `InInfeasibleNbhd`. -/
theorem InInfeasibleNbhd.xs_pos {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ}
    {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) (i : n) :
    0 < x i ∧ 0 < s i :=
  ⟨h.x_pos i, h.s_pos i⟩

/-- Lower complementarity bound in `InInfeasibleNbhd`. -/
theorem InInfeasibleNbhd.comp_lower {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ}
    {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) (i : n) :
    γUnder * compMeasure x s ≤ x i * s i :=
  (h.2.2.1 i).1

/-- Upper complementarity bound in `InInfeasibleNbhd`. -/
theorem InInfeasibleNbhd.comp_upper {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ}
    {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) (i : n) :
    x i * s i ≤ γBar * compMeasure x s :=
  (h.2.2.1 i).2

/-- Primal residual bound in `InInfeasibleNbhd`. -/
theorem InInfeasibleNbhd.primal_bound {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ}
    {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) :
    γP * vecNorm (ppmPrimalResidual A b δ yk x y) ≤ x ⬝ᵥ s :=
  h.2.2.2.1

/-- Dual residual bound in `InInfeasibleNbhd`. -/
theorem InInfeasibleNbhd.dual_bound {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ}
    {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) :
    γD * vecNorm (ppmDualResidual A c ρ xk x y s) ≤ x ⬝ᵥ s :=
  h.2.2.2.2

/-- On a nonempty primal index type, `x ⬝ᵥ s` is strictly positive in `InInfeasibleNbhd`. -/
theorem InInfeasibleNbhd.dotProduct_pos [Nonempty n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) :
    0 < x ⬝ᵥ s :=
  Finset.sum_pos (fun i _ ↦ mul_pos (h.x_pos i) (h.s_pos i)) Finset.univ_nonempty

/-- On a nonempty primal index type, `compMeasure x s` is strictly positive in
`InInfeasibleNbhd`. -/
theorem InInfeasibleNbhd.compMeasure_pos [Nonempty n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) :
    0 < compMeasure x s :=
  Optimization.InteriorPoint.compMeasure_pos h.x_pos h.s_pos

end Neighbourhood

section NewtonSystem

/-- Dual right-hand side `ξ_d = -(ppmDualResidual A c ρ xk x y s)` of the Newton system. -/
def rhsDual [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (ρ : ℝ) (xk x : n → ℝ)
    (y : m → ℝ) (s : n → ℝ) : n → ℝ :=
  -(ppmDualResidual A c ρ xk x y s)

/-- Definitional unfolding of `rhsDual`. -/
theorem rhsDual_def [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (ρ : ℝ) (xk x : n → ℝ)
    (y : m → ℝ) (s : n → ℝ) :
    rhsDual A c ρ xk x y s = -(ppmDualResidual A c ρ xk x y s) := rfl

/-- Coordinatewise evaluation of `rhsDual`. -/
@[simp, grind =] theorem rhsDual_apply [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (ρ : ℝ)
    (xk x : n → ℝ) (y : m → ℝ) (s : n → ℝ) (j : n) :
    rhsDual A c ρ xk x y s j = -(ρ * (x j - xk j) - (Aᵀ *ᵥ y) j - s j + c j) := rfl

/-- Primal right-hand side `ξ_p = -(ppmPrimalResidual A b δ yk x y)` of the Newton system. -/
def rhsPrimal [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (δ : ℝ) (yk : m → ℝ)
    (x : n → ℝ) (y : m → ℝ) : m → ℝ :=
  -(ppmPrimalResidual A b δ yk x y)

/-- Definitional unfolding of `rhsPrimal`. -/
theorem rhsPrimal_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (δ : ℝ) (yk : m → ℝ)
    (x : n → ℝ) (y : m → ℝ) :
    rhsPrimal A b δ yk x y = -(ppmPrimalResidual A b δ yk x y) := rfl

/-- Coordinatewise evaluation of `rhsPrimal`. -/
@[simp, grind =] theorem rhsPrimal_apply [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (δ : ℝ)
    (yk : m → ℝ) (x : n → ℝ) (y : m → ℝ) (i : m) :
    rhsPrimal A b δ yk x y i = -((A *ᵥ x) i + δ * (y i - yk i) - b i) := rfl

/-- Complementarity right-hand side `ξ_{μ,σ}(i) = σ * compMeasure x s - x i * s i` of the Newton
system. -/
noncomputable def rhsComp [Fintype n] (x s : n → ℝ) (σ : ℝ) : n → ℝ :=
  fun i ↦ σ * compMeasure x s - x i * s i

/-- Definitional unfolding of `rhsComp`. -/
theorem rhsComp_def [Fintype n] (x s : n → ℝ) (σ : ℝ) :
    rhsComp x s σ = fun i ↦ σ * compMeasure x s - x i * s i := rfl

/-- Coordinatewise evaluation of `rhsComp`. -/
@[simp, grind =] theorem rhsComp_apply [Fintype n] (x s : n → ℝ) (σ : ℝ) (i : n) :
    rhsComp x s σ i = σ * compMeasure x s - x i * s i := rfl

/-- `rhsComp x s σ` agrees with `compResidual x s σ (compMeasure x s)`. -/
theorem rhsComp_eq_compResidual [Fintype n] (x s : n → ℝ) (σ : ℝ) :
    rhsComp x s σ = compResidual x s σ (compMeasure x s) := rfl

/-- Reduced primal right-hand side `\bar{ξ}_p` for the regularized normal equations. -/
noncomputable def reducedRhsPrimal [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ)
    (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) (σ : ℝ) : m → ℝ :=
  rhsPrimal A b δ yk x y -
    A *ᵥ ((ipmScalingInvDiag x s + ρ • 1)⁻¹ *ᵥ
      ((fun i ↦ rhsComp x s σ i / x i) + rhsDual A c ρ xk x y s))

/-- Definitional unfolding of `reducedRhsPrimal`. -/
theorem reducedRhsPrimal_def [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ)
    (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) (σ : ℝ) :
    reducedRhsPrimal A b c ρ δ xk yk x y s σ =
      rhsPrimal A b δ yk x y -
        A *ᵥ ((ipmScalingInvDiag x s + ρ • 1)⁻¹ *ᵥ
          ((fun i ↦ rhsComp x s σ i / x i) + rhsDual A c ρ xk x y s)) := rfl

/-- Inexact Newton system for `(dx, dy, ds)` with primal-equation residual `ζ`. -/
def IsInexactNewtonStep [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ)
    (σ : ℝ) (ζ : m → ℝ) (dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) : Prop :=
  ρ • dx - Aᵀ *ᵥ dy - ds = rhsDual A c ρ xk x y s ∧
    A *ᵥ dx + δ • dy = rhsPrimal A b δ yk x y + ζ ∧
    ∀ i, s i * dx i + x i * ds i = rhsComp x s σ i

/-- Definitional unfolding of `IsInexactNewtonStep`. -/
theorem isInexactNewtonStep_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ)
    (σ : ℝ) (ζ : m → ℝ) (dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) :
    IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds =
      (ρ • dx - Aᵀ *ᵥ dy - ds = rhsDual A c ρ xk x y s ∧
        A *ᵥ dx + δ • dy = rhsPrimal A b δ yk x y + ζ ∧
        ∀ i, s i * dx i + x i * ds i = rhsComp x s σ i) := rfl

/-- Characterization of `IsInexactNewtonStep`. -/
@[simp, grind =] theorem isInexactNewtonStep_iff [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds ↔
      ρ • dx - Aᵀ *ᵥ dy - ds = rhsDual A c ρ xk x y s ∧
        A *ᵥ dx + δ • dy = rhsPrimal A b δ yk x y + ζ ∧
        ∀ i, s i * dx i + x i * ds i = rhsComp x s σ i := Iff.rfl

/-- Dual block equation of an inexact Newton step. -/
theorem IsInexactNewtonStep.dual_eq [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) :
    ρ • dx - Aᵀ *ᵥ dy - ds = rhsDual A c ρ xk x y s := h.1

/-- Primal block equation of an inexact Newton step. -/
theorem IsInexactNewtonStep.primal_eq [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) :
    A *ᵥ dx + δ • dy = rhsPrimal A b δ yk x y + ζ := h.2.1

/-- Complementarity block equation of an inexact Newton step. -/
theorem IsInexactNewtonStep.comp_eq [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) (i : n) :
    s i * dx i + x i * ds i = rhsComp x s σ i := h.2.2 i

private theorem isUnit_mulVec_eq_iff [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : IsUnit M) {u v : n → ℝ} : M *ᵥ u = v ↔ u = M⁻¹ *ᵥ v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  constructor <;> intro h
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Equivalence between the 3×3 inexact Newton system and the reduced regularized normal-equations
system together with explicit recovery formulas for `dx` and `ds`, when `0 < ρ` and `x, s > 0`. -/
theorem isInexactNewtonStep_iff_normal [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} (hρ : 0 < ρ) (hxs : ∀ i, 0 < x i ∧ 0 < s i)
    {σ : ℝ} {ζ : m → ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds ↔
      regNormalMatrix A ρ δ x s *ᵥ dy = reducedRhsPrimal A b c ρ δ xk yk x y s σ + ζ ∧
        dx = (ipmScalingInvDiag x s + ρ • 1)⁻¹ *ᵥ
          (Aᵀ *ᵥ dy + rhsDual A c ρ xk x y s + fun i ↦ rhsComp x s σ i / x i) ∧
        ds = fun i ↦ (rhsComp x s σ i - s i * dx i) / x i := by
  set M : Matrix n n ℝ := ipmScalingInvDiag x s + ρ • 1
  set ξd : n → ℝ := rhsDual A c ρ xk x y s
  set ξp : m → ℝ := rhsPrimal A b δ yk x y
  set ξc : n → ℝ := rhsComp x s σ
  set u : n → ℝ := fun i ↦ ξc i / x i
  have hM : IsUnit M := isUnit_ipmScalingInvDiag_add_smul_one hρ hxs
  have hcomp : (∀ i, s i * dx i + x i * ds i = ξc i) ↔
      ds = fun i ↦ (ξc i - s i * dx i) / x i := by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    have hxi : x i ≠ 0 := (hxs i).1.ne'
    constructor <;> intro h
    · field_simp; linarith
    · field_simp at h; linarith
  have hM_apply : ∀ i, (M *ᵥ dx) i = (s i / x i) * dx i + ρ * dx i := by
    intro i
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ipmScalingInvDiag_def, Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdual_of_ds (hds : ds = fun i ↦ (ξc i - s i * dx i) / x i) :
      ρ • dx - Aᵀ *ᵥ dy - ds = ξd ↔ dx = M⁻¹ *ᵥ (Aᵀ *ᵥ dy + ξd + u) := by
    rw [← isUnit_mulVec_eq_iff hM]
    constructor <;> intro h <;> ext i
    · have hi := congrFun h i
      have hxi : x i ≠ 0 := (hxs i).1.ne'
      simp only [hds, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hM_apply i]
      simp only [u, Pi.add_apply]
      have hsub : (ξc i - s i * dx i) / x i = ξc i / x i - (s i / x i) * dx i := by
        field_simp
      rw [hsub] at hi
      linarith
    · have hi := congrFun h i
      have hxi : x i ≠ 0 := (hxs i).1.ne'
      rw [hM_apply i] at hi
      simp only [u, Pi.add_apply] at hi
      simp only [hds, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hsub : (ξc i - s i * dx i) / x i = ξc i / x i - (s i / x i) * dx i := by
        field_simp
      rw [hsub]
      linarith
  have hprimal_of_dx (hdx : dx = M⁻¹ *ᵥ (Aᵀ *ᵥ dy + ξd + u)) :
      A *ᵥ dx + δ • dy = ξp + ζ ↔
        regNormalMatrix A ρ δ x s *ᵥ dy = reducedRhsPrimal A b c ρ δ xk yk x y s σ + ζ := by
    have hcalc : A *ᵥ dx + δ • dy =
        regNormalMatrix A ρ δ x s *ᵥ dy + A *ᵥ (M⁻¹ *ᵥ (u + ξd)) := by
      have hreorder : Aᵀ *ᵥ dy + ξd + u = Aᵀ *ᵥ dy + (u + ξd) := by
        ext i; simp only [Pi.add_apply]; ring
      rw [hdx, hreorder, Matrix.mulVec_add, Matrix.mulVec_add, regNormalMatrix_def,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
      ext i; simp only [Pi.add_apply]; ring
    rw [hcalc, reducedRhsPrimal_def]
    constructor <;> intro h <;> ext i
    · have hi := congrFun h i
      simp only [M, ξd, ξp, ξc, u, Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    · have hi := congrFun h i
      simp only [M, ξd, ξp, ξc, u, Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
  rw [isInexactNewtonStep_iff]
  constructor
  · rintro ⟨hd, hp, hc⟩
    have hds := hcomp.mp hc
    have hdx := (hdual_of_ds hds).mp hd
    exact ⟨(hprimal_of_dx hdx).mp hp, hdx, hds⟩
  · rintro ⟨hn, hdx, hds⟩
    exact ⟨(hdual_of_ds hds).mpr hdx, (hprimal_of_dx hdx).mpr hn, hcomp.mpr hds⟩

/-- Existence and uniqueness of the inexact Newton step for every primal residual perturbation `ζ`
whenever `0 < ρ`, `0 < δ`, and `x, s > 0`. -/
theorem existsUnique_isInexactNewtonStep [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) {ρ δ : ℝ} (xk : n → ℝ) (yk : m → ℝ)
    {x : n → ℝ} (y : m → ℝ) {s : n → ℝ} (σ : ℝ) (ζ : m → ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ i, 0 < x i ∧ 0 < s i) :
    ∃! sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ sol.1 sol.2.1 sol.2.2 := by
  classical
  have hS : IsUnit (regNormalMatrix A ρ δ x s) := isUnit_regNormalMatrix A hρ hδ hxs
  set dy : m → ℝ :=
    (regNormalMatrix A ρ δ x s)⁻¹ *ᵥ (reducedRhsPrimal A b c ρ δ xk yk x y s σ + ζ)
  set dx : n → ℝ :=
    (ipmScalingInvDiag x s + ρ • 1)⁻¹ *ᵥ
      (Aᵀ *ᵥ dy + rhsDual A c ρ xk x y s + fun i ↦ rhsComp x s σ i / x i)
  set ds : n → ℝ := fun i ↦ (rhsComp x s σ i - s i * dx i) / x i
  have hdy : regNormalMatrix A ρ δ x s *ᵥ dy = reducedRhsPrimal A b c ρ δ xk yk x y s σ + ζ :=
    (isUnit_mulVec_eq_iff hS).mpr rfl
  refine ⟨(dx, dy, ds),
    (isInexactNewtonStep_iff_normal hρ hxs).mpr ⟨hdy, rfl, rfl⟩, ?_⟩
  rintro ⟨dx', dy', ds'⟩ h'
  obtain ⟨hn', hdx', hds'⟩ := (isInexactNewtonStep_iff_normal hρ hxs).mp h'
  dsimp only at hn' hdx' hds'
  have hdy_eq : dy' = dy := (isUnit_mulVec_eq_iff hS).mp hn'
  have hdx_eq : dx' = dx := by rw [hdx', hdy_eq]
  have hds_eq : ds' = ds := by rw [hds', hdx_eq]
  simp only [Prod.mk.injEq]
  exact ⟨hdx_eq, hdy_eq, hds_eq⟩

end NewtonSystem

end RegNormalAndNewton

/-! ### 4. Single-Step Algebraic Progress Identities -/

section StepIdentities

variable {m n : Type*}

/-- Affine reduction of the dual PPM residual along an inexact Newton step of length `α`. -/
theorem ppmDualResidual_step [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) (α : ℝ) :
    ppmDualResidual A c ρ xk (x + α • dx) (y + α • dy) (s + α • ds) =
      (1 - α) • ppmDualResidual A c ρ xk x y s := by
  ext j
  have hd := congrFun h.dual_eq j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rhsDual_apply] at hd
  simp only [ppmDualResidual_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  linear_combination α * hd

/-- Affine progression of the primal PPM residual along an inexact Newton step of length `α`,
incorporating the primal inexactness perturbation `α • ζ`. -/
theorem ppmPrimalResidual_step [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) (α : ℝ) :
    ppmPrimalResidual A b δ yk (x + α • dx) (y + α • dy) =
      (1 - α) • ppmPrimalResidual A b δ yk x y + α • ζ := by
  ext i
  have hp := congrFun h.primal_eq i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rhsPrimal_apply] at hp
  simp only [ppmPrimalResidual_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  linear_combination α * hp

/-- Linearized complementarity step identity `s ⬝ᵥ dx + x ⬝ᵥ ds = (σ - 1) * (x ⬝ᵥ s)` on a
nonempty index type. -/
theorem dotProduct_step_linear [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) :
    s ⬝ᵥ dx + x ⬝ᵥ ds = (σ - 1) * (x ⬝ᵥ s) := by
  have hsum : s ⬝ᵥ dx + x ⬝ᵥ ds = ∑ i : n, rhsComp x s σ i := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ h.comp_eq i
  rw [hsum]
  simp only [rhsComp_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, compMeasure_eq_div]
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (Fintype.card n : ℝ) * (σ * ((x ⬝ᵥ s) / (Fintype.card n : ℝ))) - (x ⬝ᵥ s) =
    (σ - 1) * (x ⬝ᵥ s)
  field_simp

/-- Quadratic expansion of the total complementarity product `(x + α • dx) ⬝ᵥ (s + α • ds)` along
an inexact Newton step on a nonempty index type. -/
theorem dotProduct_step_quad [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) (α : ℝ) :
    (x + α • dx) ⬝ᵥ (s + α • ds) =
      (1 + α * (σ - 1)) * (x ⬝ᵥ s) + α ^ 2 * (dx ⬝ᵥ ds) := by
  have hlin := dotProduct_step_linear h
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm dx s]
  linear_combination α * hlin

/-- Coordinatewise quadratic expansion of `(x i + α * dx i) * (s i + α * ds i)` along an inexact
Newton step. -/
theorem coord_step_quad [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (h : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) (α : ℝ) (i : n) :
    (x i + α * dx i) * (s i + α * ds i) =
      (1 - α) * (x i * s i) + α * σ * compMeasure x s + α ^ 2 * (dx i * ds i) := by
  have hci := h.comp_eq i
  rw [rhsComp_apply] at hci
  linear_combination α * hci

end StepIdentities

/-! ### 5. Concrete `K₂` Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on the connected two-vertex graph `K₂` (`Fin 2` vertices, `Fin 1`
directed edge `0 → 1`) with `ρ = 1`, `δ = 1`, jointly satisfying `IsProbDist`,
`IsBeckmannFeasible`, `InInfeasibleNbhd`, `IsInexactNewtonStep`, and positive definiteness of
`regNormalMatrix`. -/
theorem exists_k2_psipm_witness :
    let src : Fin 1 → Fin 2 := fun _ ↦ 0
    let dst : Fin 1 → Fin 2 := fun _ ↦ 1
    let A : Matrix (Fin 2) (Fin 1) ℝ := graphIncMatrix src dst
    ∃ (ρ₀ ρ₁ : Fin 2 → ℝ) (c xk x s dx ds : Fin 1 → ℝ) (yk y dy ζ : Fin 2 → ℝ)
      (γBar γUnder γP γD σ : ℝ),
      IsProbDist ρ₀ ∧ IsProbDist ρ₁ ∧
        IsBeckmannFeasible A ρ₀ ρ₁ x ∧
        1 < γBar ∧ 0 < γUnder ∧ γUnder < 1 ∧ 0 < γP ∧ 0 < γD ∧ 0 < σ ∧ σ < 1 ∧
        InInfeasibleNbhd A (ρ₁ - ρ₀) c 1 1 xk yk γBar γUnder γP γD x y s ∧
        IsInexactNewtonStep A (ρ₁ - ρ₀) c 1 1 xk yk x y s σ ζ dx dy ds ∧
        (regNormalMatrix A 1 1 x s).PosDef := by
  dsimp only
  let src : Fin 1 → Fin 2 := fun _ ↦ 0
  let dst : Fin 1 → Fin 2 := fun _ ↦ 1
  let A : Matrix (Fin 2) (Fin 1) ℝ := graphIncMatrix src dst
  let ρ₀ : Fin 2 → ℝ := fun v ↦ if v = 0 then 1 else 0
  let ρ₁ : Fin 2 → ℝ := fun v ↦ if v = 1 then 1 else 0
  let c : Fin 1 → ℝ := fun _ ↦ 1
  let xk : Fin 1 → ℝ := fun _ ↦ 1
  let x : Fin 1 → ℝ := fun _ ↦ 1
  let s : Fin 1 → ℝ := fun _ ↦ 1
  let yk : Fin 2 → ℝ := 0
  let y : Fin 2 → ℝ := 0
  let dx : Fin 1 → ℝ := fun _ ↦ -(1 / 8 : ℝ)
  let ds : Fin 1 → ℝ := fun _ ↦ -(3 / 8 : ℝ)
  let dy : Fin 2 → ℝ := fun v ↦ if v = 0 then -(1 / 8 : ℝ) else (1 / 8 : ℝ)
  let ζ : Fin 2 → ℝ := 0
  refine ⟨ρ₀, ρ₁, c, xk, x, s, dx, ds, yk, y, dy, ζ, 2, 1 / 2, 1, 1, 1 / 2, ?_⟩
  have hρ₀ : IsProbDist ρ₀ :=
    isProbDist_iff.mpr ⟨fun v ↦ by fin_cases v <;> simp [ρ₀], by simp [ρ₀]⟩
  have hρ₁ : IsProbDist ρ₁ :=
    isProbDist_iff.mpr ⟨fun v ↦ by fin_cases v <;> simp [ρ₁], by simp [ρ₁]⟩
  have hAx : A *ᵥ x = ρ₁ - ρ₀ := by
    ext v
    fin_cases v <;> simp [A, src, dst, x, ρ₀, ρ₁, Matrix.mulVec, dotProduct]
  have hfeas : IsBeckmannFeasible A ρ₀ ρ₁ x := ⟨hAx, fun _ ↦ zero_le_one⟩
  have hprimal : ppmPrimalResidual A (ρ₁ - ρ₀) 1 yk x y = 0 := by
    ext v
    have hv := congrFun hAx v
    simp only [ppmPrimalResidual_apply, y, yk, Pi.zero_apply, mul_zero, add_zero, hv, sub_self]
  have hdual : ppmDualResidual A c 1 xk x y s = 0 := by
    ext j
    simp [ppmDualResidual_apply, x, xk, y, s, c]
  have hcomp : compMeasure x s = 1 := by
    rw [compMeasure_eq_div]
    simp [x, s, dotProduct]
  have hdot : x ⬝ᵥ s = 1 := by
    simp [x, s, dotProduct]
  have hnbhd : InInfeasibleNbhd A (ρ₁ - ρ₀) c 1 1 xk yk 2 (1 / 2) 1 1 x y s := by
    rw [inInfeasibleNbhd_iff, hprimal, hdual, vecNorm_zero, hcomp, hdot]
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun j ↦ ?_, ?_, ?_⟩
    · simp only [x, s]; norm_num
    · norm_num
    · norm_num
  have hnewton : IsInexactNewtonStep A (ρ₁ - ρ₀) c 1 1 xk yk x y s (1 / 2) ζ dx dy ds := by
    rw [isInexactNewtonStep_iff, rhsDual_def, rhsPrimal_def, hdual, hprimal, neg_zero]
    refine ⟨?_, ?_, ?_⟩
    · ext j
      fin_cases j
      simp [A, src, dst, dx, dy, ds, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · ext v
      fin_cases v <;>
        simp [A, src, dst, dx, dy, ζ, Matrix.mulVec, dotProduct]
    · intro j
      fin_cases j
      simp only [x, s, dx, ds, rhsComp_apply, hcomp]
      norm_num
  have hpd : (regNormalMatrix A 1 1 x s).PosDef :=
    posDef_regNormalMatrix A zero_lt_one zero_lt_one (fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩)
  refine ⟨hρ₀, hρ₁, hfeas, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hnbhd, hnewton, hpd⟩

end Witness

end Papers.arxiv_2307_05186
