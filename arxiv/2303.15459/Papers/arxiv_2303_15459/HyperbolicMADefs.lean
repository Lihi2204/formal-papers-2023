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

public import Papers.arxiv_2303_15459.HyperbolicChar
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import Mathlib.Analysis.Calculus.Gradient.Basic

import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Monge–Ampère Classical Solution Predicate and Pointwise Characteristic Roots

Foundational PDE solution predicate, regularity/boundary projections, transport boundary condition
characterizations, and Hessian-based hyperbolicity at `C²` points for the two-dimensional
hyperbolic Monge–Ampère equation (`arXiv:2303.15459`), under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2303_15459.IsHyperbolicMASolution`: classical solution predicate on open
  connected domains `Ω, Y ⊆ ℝ²` with `u ∈ C²(Ω)`, `C¹` regularity at every point of `frontier Ω`,
  `f(x, ∇ u(x)) ≠ 0`, `det(D²u(x)) + f(x, ∇ u(x))² = 0`, and `∇ u '' frontier Ω = frontier Y`,
  together with `IsHyperbolicMASolution.*` projections.
* `Papers.arxiv_2303_15459.transportBC_iff_forall_and_exists` and
  `Papers.arxiv_2303_15459.transportBC_iff_mapsTo_and_surjOn`: reformulations of the transport
  boundary condition.
* `Papers.arxiv_2303_15459.mongeAmpereDet_eq_hessian_entries`,
  `Papers.arxiv_2303_15459.hyperbolicMA_charRoots_at`, and
  `Papers.arxiv_2303_15459.IsHyperbolicMASolution.charRoots_at`: Hessian entry expansion and
  distinct real characteristic roots at interior solution points.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open Set

/-! ### Hyperbolic Monge–Ampère equation and transport boundary condition -/

section BasePDE

/-- A function `u : ℝ² → ℝ` is a classical solution of the two-dimensional hyperbolic
Monge–Ampère equation on `Ω` with right-hand side `f` and target domain `Y` if `Ω` and `Y` are
open and connected, `u` is `C²` on `Ω` and `C¹` at every point of `frontier Ω`,
`f x (∇ u x) ≠ 0` and `det D²u(x) + f(x, ∇ u(x))² = 0` on `Ω`, and `∇ u` maps the boundary
`frontier Ω` onto `frontier Y`. -/
def IsHyperbolicMASolution
    (Ω Y : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ IsOpen Y ∧ IsConnected Y ∧
    ContDiffOn ℝ 2 u Ω ∧
    (∀ x ∈ frontier Ω, ContDiffAt ℝ 1 u x) ∧
    (∀ x ∈ Ω, f x (gradient u x) ≠ 0) ∧
    (∀ x ∈ Ω, PaperLib.PDE.mongeAmpereDet u x + (f x (gradient u x)) ^ 2 = 0) ∧
    gradient u '' frontier Ω = frontier Y

/-- Unfolding equality for `IsHyperbolicMASolution`. -/
theorem isHyperbolicMASolution_def
    (Ω Y : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsHyperbolicMASolution Ω Y f u =
      (IsOpen Ω ∧ IsConnected Ω ∧ IsOpen Y ∧ IsConnected Y ∧
        ContDiffOn ℝ 2 u Ω ∧
        (∀ x ∈ frontier Ω, ContDiffAt ℝ 1 u x) ∧
        (∀ x ∈ Ω, f x (gradient u x) ≠ 0) ∧
        (∀ x ∈ Ω, PaperLib.PDE.mongeAmpereDet u x + (f x (gradient u x)) ^ 2 = 0) ∧
        gradient u '' frontier Ω = frontier Y) := by
  rw [IsHyperbolicMASolution]

/-- Logical equivalence characterization of `IsHyperbolicMASolution`. -/
theorem isHyperbolicMASolution_iff
    (Ω Y : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsHyperbolicMASolution Ω Y f u ↔
      IsOpen Ω ∧ IsConnected Ω ∧ IsOpen Y ∧ IsConnected Y ∧
        ContDiffOn ℝ 2 u Ω ∧
        (∀ x ∈ frontier Ω, ContDiffAt ℝ 1 u x) ∧
        (∀ x ∈ Ω, f x (gradient u x) ≠ 0) ∧
        (∀ x ∈ Ω, PaperLib.PDE.mongeAmpereDet u x + (f x (gradient u x)) ^ 2 = 0) ∧
        gradient u '' frontier Ω = frontier Y := by
  rw [IsHyperbolicMASolution]

/-- The source domain `Ω` of a classical hyperbolic Monge–Ampère solution is open. -/
theorem IsHyperbolicMASolution.isOpen_source
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u) : IsOpen Ω :=
  hsol.1

/-- The source domain `Ω` of a classical hyperbolic Monge–Ampère solution is connected. -/
theorem IsHyperbolicMASolution.isConnected_source
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u) : IsConnected Ω :=
  hsol.2.1

/-- The target domain `Y` of a classical hyperbolic Monge–Ampère solution is open. -/
theorem IsHyperbolicMASolution.isOpen_target
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u) : IsOpen Y :=
  hsol.2.2.1

/-- The target domain `Y` of a classical hyperbolic Monge–Ampère solution is connected. -/
theorem IsHyperbolicMASolution.isConnected_target
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u) : IsConnected Y :=
  hsol.2.2.2.1

/-- A classical hyperbolic Monge–Ampère solution is `C²` on the interior domain `Ω`. -/
theorem IsHyperbolicMASolution.contDiffOn_interior
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u) : ContDiffOn ℝ 2 u Ω :=
  hsol.2.2.2.2.1

/-- A classical hyperbolic Monge–Ampère solution is `C¹` at every point of `frontier Ω`. -/
theorem IsHyperbolicMASolution.contDiffAt_frontier
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier Ω) :
    ContDiffAt ℝ 1 u x :=
  hsol.2.2.2.2.2.1 x hx

/-- A classical hyperbolic Monge–Ampère solution is `C¹` at every point of `closure Ω`. -/
theorem IsHyperbolicMASolution.contDiffAt_closure
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    ContDiffAt ℝ 1 u x := by
  rw [closure_eq_interior_union_frontier, hsol.isOpen_source.interior_eq] at hx
  rcases hx with hxΩ | hxfr
  · exact (hsol.contDiffOn_interior.contDiffAt (hsol.isOpen_source.mem_nhds hxΩ)).of_le
      (by norm_num)
  · exact hsol.contDiffAt_frontier hxfr

/-- A classical hyperbolic Monge–Ampère solution is `C¹` on `closure Ω`. -/
theorem IsHyperbolicMASolution.contDiffOn_closure
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u) : ContDiffOn ℝ 1 u (closure Ω) :=
  fun _ hx ↦ (hsol.contDiffAt_closure hx).contDiffWithinAt

/-- A classical hyperbolic Monge–Ampère solution is differentiable at every boundary point. -/
theorem IsHyperbolicMASolution.differentiableAt_frontier
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier Ω) :
    DifferentiableAt ℝ u x :=
  (hsol.contDiffAt_frontier hx).differentiableAt_one

/-- A classical hyperbolic Monge–Ampère solution is differentiable at every point of
`closure Ω`. -/
theorem IsHyperbolicMASolution.differentiableAt_closure
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    DifferentiableAt ℝ u x :=
  (hsol.contDiffAt_closure hx).differentiableAt_one

/-- A classical hyperbolic Monge–Ampère solution is continuous on `closure Ω`. -/
theorem IsHyperbolicMASolution.continuousOn
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u) : ContinuousOn u (closure Ω) :=
  hsol.contDiffOn_closure.continuousOn

/-- The gradient `∇ u` of a classical hyperbolic Monge–Ampère solution is continuous on
`closure Ω`. -/
theorem IsHyperbolicMASolution.continuousOn_gradient
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u) : ContinuousOn (gradient u) (closure Ω) := by
  rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn
    fun _ hx ↦ ((hsol.contDiffAt_closure hx).continuousAt_fderiv one_ne_zero).continuousWithinAt

/-- The transport boundary condition `m '' frontier Ω = frontier Y` is equivalent to every
boundary point mapping into `frontier Y` together with surjectivity onto `frontier Y`. -/
theorem transportBC_iff_forall_and_exists
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    m '' frontier Ω = frontier Y ↔
      (∀ x ∈ frontier Ω, m x ∈ frontier Y) ∧
        (∀ y ∈ frontier Y, ∃ x ∈ frontier Ω, m x = y) := by
  rw [Set.Subset.antisymm_iff, Set.image_subset_iff]
  rfl

/-- Set-theoretic reformulation of the transport boundary condition as `MapsTo` and `SurjOn`. -/
theorem transportBC_iff_mapsTo_and_surjOn
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    m '' frontier Ω = frontier Y ↔
      Set.MapsTo m (frontier Ω) (frontier Y) ∧ Set.SurjOn m (frontier Ω) (frontier Y) :=
  transportBC_iff_forall_and_exists

end BasePDE

/-! ### Hessian expansion and pointwise hyperbolicity -/

section HessianCharacteristics

/-- At a `C²` point `x`, the two-dimensional Monge–Ampère determinant expands in terms of the
Hessian entries `r = H₀₀`, `s = H₀₁`, `t = H₁₁` as `r t - s²`. -/
theorem mongeAmpereDet_eq_hessian_entries {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    PaperLib.PDE.mongeAmpereDet u x =
      PaperLib.PDE.mongeAmpereHessian u x 0 0 * PaperLib.PDE.mongeAmpereHessian u x 1 1 -
        (PaperLib.PDE.mongeAmpereHessian u x 0 1) ^ 2 := by
  rw [← PaperLib.PDE.det_mongeAmpereHessian, Matrix.det_fin_two]
  have hsymm : PaperLib.PDE.mongeAmpereHessian u x 1 0 = PaperLib.PDE.mongeAmpereHessian u x 0 1 :=
    ((PaperLib.PDE.mongeAmpereHessian_isSymm hu).apply 1 0).symm
  rw [hsymm]
  ring

/-- Hyperbolicity at a `C²` point `x`: if `mongeAmpereDet u x + f² = 0` with `f ≠ 0`, then the
characteristic discriminant at `H := mongeAmpereHessian u x` equals `4 f² > 0`, and when
`H 1 1 ≠ 0` the characteristic quadratic has the two distinct real roots `(-H 0 1 ± f) / H 1 1`.
-/
theorem hyperbolicMA_charRoots_at {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {f : ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hpde : PaperLib.PDE.mongeAmpereDet u x + f ^ 2 = 0) (hf : f ≠ 0) :
    (let H := PaperLib.PDE.mongeAmpereHessian u x
    charDiscriminant (H 0 0) (H 0 1) (H 1 1) = 4 * f ^ 2 ∧
      0 < charDiscriminant (H 0 0) (H 0 1) (H 1 1) ∧
      (H 1 1 ≠ 0 →
        (-H 0 1 + f) / H 1 1 ≠ (-H 0 1 - f) / H 1 1 ∧
          ∀ μ : ℝ, charQuadratic (H 0 0) (H 0 1) (H 1 1) μ = 0 ↔
            μ = (-H 0 1 + f) / H 1 1 ∨ μ = (-H 0 1 - f) / H 1 1)) := by
  intro H
  have hsymm_eq : H 0 0 * H 1 1 - (H 0 1) ^ 2 + f ^ 2 = 0 := by
    rw [← mongeAmpereDet_eq_hessian_entries hu]
    exact hpde
  refine ⟨charDiscriminant_eq_four_f_sq hsymm_eq, charDiscriminant_pos_of_ne_zero hsymm_eq hf,
    fun ht ↦ ⟨charRoots_ne ht hf, charQuadratic_eq_zero_iff_roots hsymm_eq ht⟩⟩

/-- Any classical solution `IsHyperbolicMASolution Ω Y f u` is hyperbolic at every point `x ∈ Ω`,
with strictly positive characteristic discriminant `4 f(x, ∇ u(x))²` and two distinct real
characteristic slopes when `H₁₁ ≠ 0`. -/
theorem IsHyperbolicMASolution.charRoots_at
    {Ω Y : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsHyperbolicMASolution Ω Y f u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    (let H := PaperLib.PDE.mongeAmpereHessian u x
    let fx := f x (gradient u x)
    charDiscriminant (H 0 0) (H 0 1) (H 1 1) = 4 * fx ^ 2 ∧
      0 < charDiscriminant (H 0 0) (H 0 1) (H 1 1) ∧
      (H 1 1 ≠ 0 →
        (-H 0 1 + fx) / H 1 1 ≠ (-H 0 1 - fx) / H 1 1 ∧
          ∀ μ : ℝ, charQuadratic (H 0 0) (H 0 1) (H 1 1) μ = 0 ↔
            μ = (-H 0 1 + fx) / H 1 1 ∨ μ = (-H 0 1 - fx) / H 1 1)) := by
  have hΩ : IsOpen Ω := hsol.isOpen_source
  rw [isHyperbolicMASolution_iff] at hsol
  obtain ⟨-, -, -, -, hu_cd, -, hf_ne, hpde, -⟩ := hsol
  exact hyperbolicMA_charRoots_at (hu_cd.contDiffAt (hΩ.mem_nhds hx)) (hpde x hx) (hf_ne x hx)

end HessianCharacteristics

end Papers.arxiv_2303_15459
