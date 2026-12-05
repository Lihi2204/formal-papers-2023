module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15459.VariationalCore

import TauCeti.Analysis.Calculus.Gradient

/-!
# Weighted and Constant-Weight Euler–Lagrange Robin–Poisson BVPs

Boundary value problem predicates, projection API, constant-weight equivalence, and first-variation
functional for Section 2.1 and Section 2.4 of `arXiv:2303.15459`:

1. `IsWeightedRobinSolution` and its projection API.
2. `IsConstantRobinSolution` and its projection API.
3. Constant-weight equivalence (`isWeightedRobinSolution_const_iff`) and `weightedFirstVariation`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open MeasureTheory Set
open scoped Gradient InnerProductSpace Laplacian Matrix.Norms.Frobenius

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

/-! ### Weighted and constant-`α` Euler–Lagrange Robin–Poisson BVPs -/

section RobinPoissonBVP

/-- Spatially weighted Euler–Lagrange Robin–Poisson boundary value problem on a bounded open
connected Gauss–Green domain using the scalar normal-derivative Robin boundary condition
`(1 - α) mₖ + α ⟨∇ mₖ, n̂⟩ = (1 - α) bₖ + α ⟨pₖ, n̂⟩` with regularity, symmetry of `P`, and
strict weight bounds `0 < α < 1` on `closure D.interiorSet`. -/
def IsWeightedRobinSolution (D : GaussGreenBundle 2) (α : E2 → ℝ) (P : E2 → M2)
    (b m : E2 → E2) : Prop :=
  IsOpen D.interiorSet ∧
    Bornology.IsBounded D.interiorSet ∧
    IsConnected D.interiorSet ∧
    IsGaussGreenBoundaryDomain D.interiorSet D ∧
    ContDiffOn ℝ 2 m D.interiorSet ∧
    (∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 m x) ∧
    ContDiffOn ℝ 1 P D.interiorSet ∧
    ContinuousOn P (closure D.interiorSet) ∧
    (∀ x ∈ closure D.interiorSet, (P x).IsSymm) ∧
    ContDiffOn ℝ 1 α D.interiorSet ∧
    ContinuousOn α (closure D.interiorSet) ∧
    (∀ x ∈ closure D.interiorSet, 0 < α x ∧ α x < 1) ∧
    ContinuousOn b D.boundarySet ∧
    ∀ k : Fin 2,
      (∀ x ∈ D.interiorSet,
        ⟪gradient α x, gradient (fun y ↦ m y k) x⟫_ℝ + α x * Δ (fun y ↦ m y k) x =
          ⟪matCol (P x) k, gradient α x⟫_ℝ +
            α x * fderivDivergence (fun y ↦ matCol (P y) k) x) ∧
      (∀ x ∈ D.boundarySet,
        (1 - α x) * m x k + α x * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ =
          (1 - α x) * b x k + α x * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ)

/-- Unfolding equality for `IsWeightedRobinSolution`. -/
theorem isWeightedRobinSolution_def :
    IsWeightedRobinSolution = fun (D : GaussGreenBundle 2) (α : E2 → ℝ) (P : E2 → M2)
      (b m : E2 → E2) ↦
      IsOpen D.interiorSet ∧
        Bornology.IsBounded D.interiorSet ∧
        IsConnected D.interiorSet ∧
        IsGaussGreenBoundaryDomain D.interiorSet D ∧
        ContDiffOn ℝ 2 m D.interiorSet ∧
        (∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 m x) ∧
        ContDiffOn ℝ 1 P D.interiorSet ∧
        ContinuousOn P (closure D.interiorSet) ∧
        (∀ x ∈ closure D.interiorSet, (P x).IsSymm) ∧
        ContDiffOn ℝ 1 α D.interiorSet ∧
        ContinuousOn α (closure D.interiorSet) ∧
        (∀ x ∈ closure D.interiorSet, 0 < α x ∧ α x < 1) ∧
        ContinuousOn b D.boundarySet ∧
        ∀ k : Fin 2,
          (∀ x ∈ D.interiorSet,
            ⟪gradient α x, gradient (fun y ↦ m y k) x⟫_ℝ + α x * Δ (fun y ↦ m y k) x =
              ⟪matCol (P x) k, gradient α x⟫_ℝ +
                α x * fderivDivergence (fun y ↦ matCol (P y) k) x) ∧
          (∀ x ∈ D.boundarySet,
            (1 - α x) * m x k + α x * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ =
              (1 - α x) * b x k + α x * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ) := by
  funext D α P b m
  rw [IsWeightedRobinSolution]

/-- Logical characterization of `IsWeightedRobinSolution`. -/
theorem isWeightedRobinSolution_iff {D : GaussGreenBundle 2} {α : E2 → ℝ} {P : E2 → M2}
    {b m : E2 → E2} :
    IsWeightedRobinSolution D α P b m ↔
      IsOpen D.interiorSet ∧
        Bornology.IsBounded D.interiorSet ∧
        IsConnected D.interiorSet ∧
        IsGaussGreenBoundaryDomain D.interiorSet D ∧
        ContDiffOn ℝ 2 m D.interiorSet ∧
        (∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 m x) ∧
        ContDiffOn ℝ 1 P D.interiorSet ∧
        ContinuousOn P (closure D.interiorSet) ∧
        (∀ x ∈ closure D.interiorSet, (P x).IsSymm) ∧
        ContDiffOn ℝ 1 α D.interiorSet ∧
        ContinuousOn α (closure D.interiorSet) ∧
        (∀ x ∈ closure D.interiorSet, 0 < α x ∧ α x < 1) ∧
        ContinuousOn b D.boundarySet ∧
        ∀ k : Fin 2,
          (∀ x ∈ D.interiorSet,
            ⟪gradient α x, gradient (fun y ↦ m y k) x⟫_ℝ + α x * Δ (fun y ↦ m y k) x =
              ⟪matCol (P x) k, gradient α x⟫_ℝ +
                α x * fderivDivergence (fun y ↦ matCol (P y) k) x) ∧
          (∀ x ∈ D.boundarySet,
            (1 - α x) * m x k + α x * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ =
              (1 - α x) * b x k + α x * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ) := by
  rw [IsWeightedRobinSolution]

/-- The interior set of a weighted Robin–Poisson solution is open. -/
theorem IsWeightedRobinSolution.isOpen {D : GaussGreenBundle 2} {α : E2 → ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) : IsOpen D.interiorSet := h.1

/-- The interior set of a weighted Robin–Poisson solution is bounded. -/
theorem IsWeightedRobinSolution.isBounded {D : GaussGreenBundle 2} {α : E2 → ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) :
    Bornology.IsBounded D.interiorSet := h.2.1

/-- The interior set of a weighted Robin–Poisson solution is connected. -/
theorem IsWeightedRobinSolution.isConnected {D : GaussGreenBundle 2} {α : E2 → ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) : IsConnected D.interiorSet := h.2.2.1

/-- The domain of a weighted Robin–Poisson solution satisfies the Gauss–Green boundary package. -/
theorem IsWeightedRobinSolution.isGaussGreen {D : GaussGreenBundle 2} {α : E2 → ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) :
    IsGaussGreenBoundaryDomain D.interiorSet D := h.2.2.2.1

/-- The vector field `m` of a weighted Robin–Poisson solution is `C²` on `D.interiorSet`. -/
theorem IsWeightedRobinSolution.contDiffOn_m {D : GaussGreenBundle 2} {α : E2 → ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) :
    ContDiffOn ℝ 2 m D.interiorSet := h.2.2.2.2.1

/-- The vector field `m` of a weighted Robin–Poisson solution is `C¹` at every boundary point. -/
theorem IsWeightedRobinSolution.contDiffAt_m_boundary {D : GaussGreenBundle 2} {α : E2 → ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) :
    ∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 m x := h.2.2.2.2.2.1

/-- The matrix field `P` of a weighted Robin–Poisson solution is `C¹` on `D.interiorSet`. -/
theorem IsWeightedRobinSolution.contDiffOn_P {D : GaussGreenBundle 2} {α : E2 → ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) :
    ContDiffOn ℝ 1 P D.interiorSet := h.2.2.2.2.2.2.1

/-- The matrix field `P` of a weighted Robin–Poisson solution is continuous on
`closure D.interiorSet`. -/
theorem IsWeightedRobinSolution.continuousOn_P {D : GaussGreenBundle 2} {α : E2 → ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) :
    ContinuousOn P (closure D.interiorSet) := h.2.2.2.2.2.2.2.1

/-- The matrix field `P` of a weighted Robin–Poisson solution is symmetric on
`closure D.interiorSet`. -/
theorem IsWeightedRobinSolution.isSymm_P {D : GaussGreenBundle 2} {α : E2 → ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) :
    ∀ x ∈ closure D.interiorSet, (P x).IsSymm := h.2.2.2.2.2.2.2.2.1

/-- The weight `α` of a weighted Robin–Poisson solution is `C¹` on `D.interiorSet`. -/
theorem IsWeightedRobinSolution.contDiffOn_alpha {D : GaussGreenBundle 2} {α : E2 → ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) :
    ContDiffOn ℝ 1 α D.interiorSet := h.2.2.2.2.2.2.2.2.2.1

/-- The weight `α` of a weighted Robin–Poisson solution is continuous on
`closure D.interiorSet`. -/
theorem IsWeightedRobinSolution.continuousOn_alpha {D : GaussGreenBundle 2} {α : E2 → ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) :
    ContinuousOn α (closure D.interiorSet) := h.2.2.2.2.2.2.2.2.2.2.1

/-- The weight `α` of a weighted Robin–Poisson solution satisfies `0 < α x < 1` on
`closure D.interiorSet`. -/
theorem IsWeightedRobinSolution.alpha_bounds {D : GaussGreenBundle 2} {α : E2 → ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) :
    ∀ x ∈ closure D.interiorSet, 0 < α x ∧ α x < 1 := h.2.2.2.2.2.2.2.2.2.2.2.1

/-- The boundary datum `b` of a weighted Robin–Poisson solution is continuous on
`D.boundarySet`. -/
theorem IsWeightedRobinSolution.continuousOn_b {D : GaussGreenBundle 2} {α : E2 → ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m) :
    ContinuousOn b D.boundarySet := h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Pointwise interior Euler–Lagrange PDE for a weighted Robin–Poisson solution. -/
theorem IsWeightedRobinSolution.interior_pde {D : GaussGreenBundle 2} {α : E2 → ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m)
    (k : Fin 2) (x : E2) (hx : x ∈ D.interiorSet) :
    ⟪gradient α x, gradient (fun y ↦ m y k) x⟫_ℝ + α x * Δ (fun y ↦ m y k) x =
      ⟪matCol (P x) k, gradient α x⟫_ℝ +
        α x * fderivDivergence (fun y ↦ matCol (P y) k) x :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.2 k).1 x hx

/-- Pointwise Robin boundary condition for a weighted Robin–Poisson solution. -/
theorem IsWeightedRobinSolution.boundary_bc {D : GaussGreenBundle 2} {α : E2 → ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsWeightedRobinSolution D α P b m)
    (k : Fin 2) (x : E2) (hx : x ∈ D.boundarySet) :
    (1 - α x) * m x k + α x * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ =
      (1 - α x) * b x k + α x * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.2 k).2 x hx

/-- Constant-`α` Euler–Lagrange Robin–Poisson boundary value problem on a bounded open connected
Gauss–Green domain: `Δ mₖ = div pₖ` on `D.interiorSet`,
`(1 - α₀) mₖ + α₀ ⟨∇ mₖ, n̂⟩ = (1 - α₀) bₖ + α₀ ⟨pₖ, n̂⟩` on `D.boundarySet`, with regularity,
symmetry of `P`, and `0 < α₀ < 1`. -/
def IsConstantRobinSolution (D : GaussGreenBundle 2) (α₀ : ℝ) (P : E2 → M2)
    (b m : E2 → E2) : Prop :=
  IsOpen D.interiorSet ∧
    Bornology.IsBounded D.interiorSet ∧
    IsConnected D.interiorSet ∧
    IsGaussGreenBoundaryDomain D.interiorSet D ∧
    ContDiffOn ℝ 2 m D.interiorSet ∧
    (∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 m x) ∧
    ContDiffOn ℝ 1 P D.interiorSet ∧
    ContinuousOn P (closure D.interiorSet) ∧
    (∀ x ∈ closure D.interiorSet, (P x).IsSymm) ∧
    0 < α₀ ∧ α₀ < 1 ∧
    ContinuousOn b D.boundarySet ∧
    ∀ k : Fin 2,
      (∀ x ∈ D.interiorSet,
        Δ (fun y ↦ m y k) x = fderivDivergence (fun y ↦ matCol (P y) k) x) ∧
      (∀ x ∈ D.boundarySet,
        (1 - α₀) * m x k + α₀ * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ =
          (1 - α₀) * b x k + α₀ * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ)

/-- Unfolding equality for `IsConstantRobinSolution`. -/
theorem isConstantRobinSolution_def :
    IsConstantRobinSolution = fun (D : GaussGreenBundle 2) (α₀ : ℝ) (P : E2 → M2)
      (b m : E2 → E2) ↦
      IsOpen D.interiorSet ∧
        Bornology.IsBounded D.interiorSet ∧
        IsConnected D.interiorSet ∧
        IsGaussGreenBoundaryDomain D.interiorSet D ∧
        ContDiffOn ℝ 2 m D.interiorSet ∧
        (∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 m x) ∧
        ContDiffOn ℝ 1 P D.interiorSet ∧
        ContinuousOn P (closure D.interiorSet) ∧
        (∀ x ∈ closure D.interiorSet, (P x).IsSymm) ∧
        0 < α₀ ∧ α₀ < 1 ∧
        ContinuousOn b D.boundarySet ∧
        ∀ k : Fin 2,
          (∀ x ∈ D.interiorSet,
            Δ (fun y ↦ m y k) x = fderivDivergence (fun y ↦ matCol (P y) k) x) ∧
          (∀ x ∈ D.boundarySet,
            (1 - α₀) * m x k + α₀ * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ =
              (1 - α₀) * b x k + α₀ * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ) := by
  funext D α₀ P b m
  rw [IsConstantRobinSolution]

/-- Logical characterization of `IsConstantRobinSolution`. -/
theorem isConstantRobinSolution_iff {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} :
    IsConstantRobinSolution D α₀ P b m ↔
      IsOpen D.interiorSet ∧
        Bornology.IsBounded D.interiorSet ∧
        IsConnected D.interiorSet ∧
        IsGaussGreenBoundaryDomain D.interiorSet D ∧
        ContDiffOn ℝ 2 m D.interiorSet ∧
        (∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 m x) ∧
        ContDiffOn ℝ 1 P D.interiorSet ∧
        ContinuousOn P (closure D.interiorSet) ∧
        (∀ x ∈ closure D.interiorSet, (P x).IsSymm) ∧
        0 < α₀ ∧ α₀ < 1 ∧
        ContinuousOn b D.boundarySet ∧
        ∀ k : Fin 2,
          (∀ x ∈ D.interiorSet,
            Δ (fun y ↦ m y k) x = fderivDivergence (fun y ↦ matCol (P y) k) x) ∧
          (∀ x ∈ D.boundarySet,
            (1 - α₀) * m x k + α₀ * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ =
              (1 - α₀) * b x k + α₀ * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ) := by
  rw [IsConstantRobinSolution]

/-- The interior set of a constant-`α` Robin–Poisson solution is open. -/
theorem IsConstantRobinSolution.isOpen {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) : IsOpen D.interiorSet := h.1

/-- The interior set of a constant-`α` Robin–Poisson solution is bounded. -/
theorem IsConstantRobinSolution.isBounded {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) :
    Bornology.IsBounded D.interiorSet := h.2.1

/-- The interior set of a constant-`α` Robin–Poisson solution is connected. -/
theorem IsConstantRobinSolution.isConnected {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) :
    IsConnected D.interiorSet := h.2.2.1

/-- The domain of a constant-`α` Robin–Poisson solution satisfies the Gauss–Green boundary
package. -/
theorem IsConstantRobinSolution.isGaussGreen {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) :
    IsGaussGreenBoundaryDomain D.interiorSet D := h.2.2.2.1

/-- The vector field `m` of a constant-`α` Robin–Poisson solution is `C²` on `D.interiorSet`. -/
theorem IsConstantRobinSolution.contDiffOn_m {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) :
    ContDiffOn ℝ 2 m D.interiorSet := h.2.2.2.2.1

/-- The vector field `m` of a constant-`α` Robin–Poisson solution is `C¹` at every boundary
point. -/
theorem IsConstantRobinSolution.contDiffAt_m_boundary {D : GaussGreenBundle 2} {α₀ : ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) :
    ∀ x ∈ D.boundarySet, ContDiffAt ℝ 1 m x := h.2.2.2.2.2.1

/-- The matrix field `P` of a constant-`α` Robin–Poisson solution is `C¹` on `D.interiorSet`. -/
theorem IsConstantRobinSolution.contDiffOn_P {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) :
    ContDiffOn ℝ 1 P D.interiorSet := h.2.2.2.2.2.2.1

/-- The matrix field `P` of a constant-`α` Robin–Poisson solution is continuous on
`closure D.interiorSet`. -/
theorem IsConstantRobinSolution.continuousOn_P {D : GaussGreenBundle 2} {α₀ : ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) :
    ContinuousOn P (closure D.interiorSet) := h.2.2.2.2.2.2.2.1

/-- The matrix field `P` of a constant-`α` Robin–Poisson solution is symmetric on
`closure D.interiorSet`. -/
theorem IsConstantRobinSolution.isSymm_P {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) :
    ∀ x ∈ closure D.interiorSet, (P x).IsSymm := h.2.2.2.2.2.2.2.2.1

/-- Strict positivity `0 < α₀` of the constant weight in a constant-`α` Robin–Poisson
solution. -/
theorem IsConstantRobinSolution.alpha_pos {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) : 0 < α₀ :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Strict upper bound `α₀ < 1` of the constant weight in a constant-`α` Robin–Poisson
solution. -/
theorem IsConstantRobinSolution.alpha_lt_one {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) : α₀ < 1 :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- The boundary datum `b` of a constant-`α` Robin–Poisson solution is continuous on
`D.boundarySet`. -/
theorem IsConstantRobinSolution.continuousOn_b {D : GaussGreenBundle 2} {α₀ : ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) :
    ContinuousOn b D.boundarySet := h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Pointwise interior Poisson PDE for a constant-`α` Robin–Poisson solution. -/
theorem IsConstantRobinSolution.interior_pde {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m)
    (k : Fin 2) (x : E2) (hx : x ∈ D.interiorSet) :
    Δ (fun y ↦ m y k) x = fderivDivergence (fun y ↦ matCol (P y) k) x :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2 k).1 x hx

/-- Pointwise Robin boundary condition for a constant-`α` Robin–Poisson solution. -/
theorem IsConstantRobinSolution.boundary_bc {D : GaussGreenBundle 2} {α₀ : ℝ} {P : E2 → M2}
    {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m)
    (k : Fin 2) (x : E2) (hx : x ∈ D.boundarySet) :
    (1 - α₀) * m x k + α₀ * ⟪gradient (fun y ↦ m y k) x, D.outwardNormal x⟫_ℝ =
      (1 - α₀) * b x k + α₀ * ⟪matCol (P x) k, D.outwardNormal x⟫_ℝ :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2 k).2 x hx

private lemma gradient_const (c : ℝ) (x : E2) : gradient (fun _ : E2 ↦ c) x = 0 := by
  apply (InnerProductSpace.toDual ℝ E2).injective
  simp

/-- Every constant-`α` Robin–Poisson solution satisfies the weighted Robin–Poisson equations for
the constant weight `fun _ ↦ α₀`. -/
theorem isWeightedRobinSolution_const_of_isConstantRobinSolution {D : GaussGreenBundle 2} {α₀ : ℝ}
    {P : E2 → M2} {b m : E2 → E2} (h : IsConstantRobinSolution D α₀ P b m) :
    IsWeightedRobinSolution D (fun _ ↦ α₀) P b m := by
  refine ⟨h.isOpen, h.isBounded, h.isConnected, h.isGaussGreen, h.contDiffOn_m,
    h.contDiffAt_m_boundary, h.contDiffOn_P, h.continuousOn_P, h.isSymm_P,
    contDiff_const.contDiffOn, continuousOn_const, fun _ _ ↦ ⟨h.alpha_pos, h.alpha_lt_one⟩,
    h.continuousOn_b, fun k ↦ ⟨fun x hx ↦ ?_, h.boundary_bc k⟩⟩
  simp only [gradient_const, inner_zero_left, inner_zero_right, zero_add, h.interior_pde k x hx]

/-- Every constant-weight `IsWeightedRobinSolution D (fun _ ↦ α₀)` reduces equivalently to
`IsConstantRobinSolution D α₀` (strict positivity `0 < α₀` is forced on the connected domain). -/
theorem isWeightedRobinSolution_const_iff {D : GaussGreenBundle 2} {α₀ : ℝ}
    {P : E2 → M2} {b m : E2 → E2} :
    IsWeightedRobinSolution D (fun _ ↦ α₀) P b m ↔ IsConstantRobinSolution D α₀ P b m := by
  refine ⟨fun h ↦ ?_, isWeightedRobinSolution_const_of_isConstantRobinSolution⟩
  obtain ⟨x₀, hx₀⟩ := h.isConnected.nonempty
  obtain ⟨hα₀_pos, hα₀_lt⟩ := h.alpha_bounds x₀ (subset_closure hx₀)
  refine ⟨h.isOpen, h.isBounded, h.isConnected, h.isGaussGreen, h.contDiffOn_m,
    h.contDiffAt_m_boundary, h.contDiffOn_P, h.continuousOn_P, h.isSymm_P,
    hα₀_pos, hα₀_lt, h.continuousOn_b, fun k ↦ ⟨fun x hx ↦ ?_, h.boundary_bc k⟩⟩
  have hpt := h.interior_pde k x hx
  simp only [gradient_const, inner_zero_left, inner_zero_right, zero_add] at hpt
  exact mul_left_cancel₀ hα₀_pos.ne' hpt

/-- First variation `δJ(m, P, b, α; η)` of `weightedFunctionalJ` in direction `η`. -/
def weightedFirstVariation (D : GaussGreenBundle 2) (α : E2 → ℝ) (m : E2 → E2) (P : E2 → M2)
    (b η : E2 → E2) : ℝ :=
  (∫ x in D.interiorSet,
    α x * ∑ k : Fin 2,
      ⟪gradient (fun y ↦ m y k) x - matCol (P x) k, gradient (fun y ↦ η y k) x⟫_ℝ) +
    ∫ x in D.boundarySet, (1 - α x) * ⟪m x - b x, η x⟫_ℝ ∂D.boundaryMeasure

/-- Function-level unfolding equality for `weightedFirstVariation`. -/
theorem weightedFirstVariation_def :
    weightedFirstVariation = fun (D : GaussGreenBundle 2) (α : E2 → ℝ) (m : E2 → E2)
      (P : E2 → M2) (b η : E2 → E2) ↦
      (∫ x in D.interiorSet,
        α x * ∑ k : Fin 2,
          ⟪gradient (fun y ↦ m y k) x - matCol (P x) k, gradient (fun y ↦ η y k) x⟫_ℝ) +
        ∫ x in D.boundarySet, (1 - α x) * ⟪m x - b x, η x⟫_ℝ ∂D.boundaryMeasure := by
  funext D α m P b η
  rw [weightedFirstVariation]

/-- Pointwise evaluation formula for `weightedFirstVariation`. -/
@[simp, grind =]
theorem weightedFirstVariation_apply (D : GaussGreenBundle 2) (α : E2 → ℝ) (m : E2 → E2)
    (P : E2 → M2) (b η : E2 → E2) :
    weightedFirstVariation D α m P b η =
      (∫ x in D.interiorSet,
        α x * ∑ k : Fin 2,
          ⟪gradient (fun y ↦ m y k) x - matCol (P x) k, gradient (fun y ↦ η y k) x⟫_ℝ) +
        ∫ x in D.boundarySet, (1 - α x) * ⟪m x - b x, η x⟫_ℝ ∂D.boundaryMeasure := by
  rw [weightedFirstVariation]

end RobinPoissonBVP

end Papers.arxiv_2303_15459

end
