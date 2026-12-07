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

public import Papers.arxiv_2303_15459.HyperbolicJacobian
public import Papers.arxiv_2303_15459.HyperbolicMADefs

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# First-Order Hyperbolic Monge–Ampère System and Gradient Jacobian Identities

Identifies the `2 × 2` Jacobian matrix `jacobianMatrix2 (∇ u) x` with `mongeAmpereHessian u x`
and formulates the first-order hyperbolic Monge–Ampère system `IsFirstOrderHyperbolicMASystem`
for the gradient mapping `m = ∇ u` (`arXiv:2303.15459`), under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2303_15459.jacobianMatrix2_gradient_eq_mongeAmpereHessian`,
  `Papers.arxiv_2303_15459.jacobianMatrix2_gradient_isSymm`, and
  `Papers.arxiv_2303_15459.det_jacobianMatrix2_gradient`: identification of the Jacobian of
  `∇ u` with the Monge–Ampère Hessian and determinant.
* `Papers.arxiv_2303_15459.IsFirstOrderHyperbolicMASystem`,
  `Papers.arxiv_2303_15459.isFirstOrderHyperbolicMASystem_def`,
  `Papers.arxiv_2303_15459.isFirstOrderHyperbolicMASystem_iff`, and
  `Papers.arxiv_2303_15459.isFirstOrderHyperbolicMASystem_gradient_of_isHyperbolicMASolution`:
  first-order formulation and reduction from classical solutions `IsHyperbolicMASolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

/-! ### Jacobian matrix and first-order hyperbolic Monge–Ampère system -/

section FirstOrderSystem

/-- At a `C²` point `x`, the Jacobian matrix of `∇ u` equals
`PaperLib.PDE.mongeAmpereHessian u x`. -/
theorem jacobianMatrix2_gradient_eq_mongeAmpereHessian
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) :
    jacobianMatrix2 (gradient u) x = PaperLib.PDE.mongeAmpereHessian u x := by
  have hdiff : DifferentiableAt ℝ (gradient u) x :=
    (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  ext i j
  rw [jacobianMatrix2_apply_of_differentiableAt hdiff, TauCeti.fderiv_gradient,
    TauCeti.hessianOperator_single_apply hu, PaperLib.PDE.mongeAmpereHessian_apply]

/-- At a `C²` point `x`, the Jacobian matrix `jacobianMatrix2 (gradient u) x` is symmetric. -/
theorem jacobianMatrix2_gradient_isSymm
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) :
    (jacobianMatrix2 (gradient u) x).IsSymm := by
  rw [jacobianMatrix2_gradient_eq_mongeAmpereHessian hu]
  exact PaperLib.PDE.mongeAmpereHessian_isSymm hu

/-- At a point `x` where `∇ u` is differentiable,
`(jacobianMatrix2 (gradient u) x).det = PaperLib.PDE.mongeAmpereDet u x`. -/
@[simp]
theorem det_jacobianMatrix2_gradient
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hm : DifferentiableAt ℝ (gradient u) x) :
    (jacobianMatrix2 (gradient u) x).det = PaperLib.PDE.mongeAmpereDet u x := by
  rw [det_jacobianMatrix2 hm, PaperLib.PDE.mongeAmpereDet_apply]

/-- First-order hyperbolic Monge–Ampère system for the gradient mapping `m : ℝ² → ℝ²`:
`Ω` and `Y` are open and connected, `m` is `C¹` on `Ω` and continuous on `closure Ω` with
symmetric Jacobian matrix, `f x (m x) ≠ 0`, `det(Dm(x)) + f(x, m(x))² = 0` on `Ω`, and
`m '' frontier Ω = frontier Y`. -/
def IsFirstOrderHyperbolicMASystem
    (Ω Y : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ IsOpen Y ∧ IsConnected Y ∧
    ContDiffOn ℝ 1 m Ω ∧
    ContinuousOn m (closure Ω) ∧
    (∀ x ∈ Ω, (jacobianMatrix2 m x).IsSymm) ∧
    (∀ x ∈ Ω, f x (m x) ≠ 0) ∧
    (∀ x ∈ Ω, (jacobianMatrix2 m x).det + (f x (m x)) ^ 2 = 0) ∧
    m '' frontier Ω = frontier Y

/-- Unfolding equality for `IsFirstOrderHyperbolicMASystem`. -/
theorem isFirstOrderHyperbolicMASystem_def
    (Ω Y : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsFirstOrderHyperbolicMASystem Ω Y f m =
      (IsOpen Ω ∧ IsConnected Ω ∧ IsOpen Y ∧ IsConnected Y ∧
        ContDiffOn ℝ 1 m Ω ∧
        ContinuousOn m (closure Ω) ∧
        (∀ x ∈ Ω, (jacobianMatrix2 m x).IsSymm) ∧
        (∀ x ∈ Ω, f x (m x) ≠ 0) ∧
        (∀ x ∈ Ω, (jacobianMatrix2 m x).det + (f x (m x)) ^ 2 = 0) ∧
        m '' frontier Ω = frontier Y) := by
  rw [IsFirstOrderHyperbolicMASystem]

/-- Logical equivalence characterization of `IsFirstOrderHyperbolicMASystem`. -/
theorem isFirstOrderHyperbolicMASystem_iff
    (Ω Y : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsFirstOrderHyperbolicMASystem Ω Y f m ↔
      IsOpen Ω ∧ IsConnected Ω ∧ IsOpen Y ∧ IsConnected Y ∧
        ContDiffOn ℝ 1 m Ω ∧
        ContinuousOn m (closure Ω) ∧
        (∀ x ∈ Ω, (jacobianMatrix2 m x).IsSymm) ∧
        (∀ x ∈ Ω, f x (m x) ≠ 0) ∧
        (∀ x ∈ Ω, (jacobianMatrix2 m x).det + (f x (m x)) ^ 2 = 0) ∧
        m '' frontier Ω = frontier Y := by
  rw [IsFirstOrderHyperbolicMASystem]

/-- The gradient `m := ∇ u` of any `IsHyperbolicMASolution Ω Y f u` solves the first-order
hyperbolic Monge–Ampère system `IsFirstOrderHyperbolicMASystem Ω Y f (∇ u)`. -/
theorem isFirstOrderHyperbolicMASystem_gradient_of_isHyperbolicMASolution
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsHyperbolicMASolution Ω Y f u) :
    IsFirstOrderHyperbolicMASystem Ω Y f (gradient u) := by
  have hΩ : IsOpen Ω := hu.isOpen_source
  have hgrad_cont : ContinuousOn (gradient u) (closure Ω) := hu.continuousOn_gradient
  rw [isHyperbolicMASolution_iff] at hu
  obtain ⟨-, hconnΩ, hY, hconnY, hu_cd, -, hf_ne, hpde, hbc⟩ := hu
  rw [isFirstOrderHyperbolicMASystem_iff]
  refine ⟨hΩ, hconnΩ, hY, hconnY,
    fun x hx ↦ ((hu_cd.contDiffAt (hΩ.mem_nhds hx)).gradient_right (m := 1)
      le_rfl).contDiffWithinAt,
    hgrad_cont,
    fun x hx ↦ jacobianMatrix2_gradient_isSymm (hu_cd.contDiffAt (hΩ.mem_nhds hx)),
    hf_ne, fun x hx ↦ ?_, hbc⟩
  have hdiff : DifferentiableAt ℝ (gradient u) x :=
    ((hu_cd.contDiffAt (hΩ.mem_nhds hx)).gradient_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  simpa [det_jacobianMatrix2_gradient hdiff] using hpde x hx

end FirstOrderSystem

end Papers.arxiv_2303_15459
