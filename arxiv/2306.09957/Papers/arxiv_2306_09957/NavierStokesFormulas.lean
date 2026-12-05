module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Blomquist, Scott R. West, Adam L.
   Binswanger, Maxime Theillard, "Stable nodal projection method on octree grids",
   arXiv:2306.09957 (v1), https://arxiv.org/abs/2306.09957v1, DOI:
   https://doi.org/10.1016/j.jcp.2023.112695. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Analytical Formulas for the Nodal Projection Navier–Stokes Solver

Formalization under standard Lean axioms of the continuous vector-calculus identities, intermediate
velocity interface boundary condition, pressure reconstruction formula (with a non-degenerate
intended-domain witness), analytic Hodge decomposition test field, and exact two-dimensional
analytic vortex solution (together with its lifting to `TauCeti.PDE.IsClassicalNavierStokesOn`)
from Matthew Blomquist, Scott R. West, Adam L. Binswanger, and Maxime Theillard,
*Stable nodal projection method on octree grids* (`arXiv:2306.09957`,
`main.tex`). Variable-step SLBDF2 weights, RK2 midpoint
interpolation, and linear extrapolation formulas are formalized in
`Papers.arxiv_2306_09957.TemporalDiscretization`.

## Main declarations

- **Differential operators, boundary condition, and pressure reconstruction**:
  `Papers.arxiv_2306_09957.partialX`, `Papers.arxiv_2306_09957.partialY`,
  `Papers.arxiv_2306_09957.laplacian2D`, `Papers.arxiv_2306_09957.grad2D`,
  `Papers.arxiv_2306_09957.div2D`, `Papers.arxiv_2306_09957.vecLaplacian2D`,
  `Papers.arxiv_2306_09957.partialX_partialY_eq_partialY_partialX`,
  `Papers.arxiv_2306_09957.laplacian2D_partialX`,
  `Papers.arxiv_2306_09957.laplacian2D_partialY`,
  `Papers.arxiv_2306_09957.vecLaplacian2D_grad2D`,
  `Papers.arxiv_2306_09957.intermediateVelocity_bc_of_hodgeDecomp`,
  `Papers.arxiv_2306_09957.pressure_reconstruction_grad`,
  `Papers.arxiv_2306_09957.pressure_reconstruction`,
  `Papers.arxiv_2306_09957.pressure_reconstruction_witness`.
- **Analytic Hodge decomposition test field**:
  `Papers.arxiv_2306_09957.projTestVelocityStar`,
  `Papers.arxiv_2306_09957.projTestVelocityExact`,
  `Papers.arxiv_2306_09957.projTestHodgePotential`,
  `Papers.arxiv_2306_09957.div2D_projTestVelocityExact`,
  `Papers.arxiv_2306_09957.partialX_projTestHodgePotential`,
  `Papers.arxiv_2306_09957.partialY_projTestHodgePotential`,
  `Papers.arxiv_2306_09957.projTestVelocityStar_eq_add_grad2D`,
  `Papers.arxiv_2306_09957.partialX_projTestHodgePotential_zero`,
  `Papers.arxiv_2306_09957.partialX_projTestHodgePotential_pi`,
  `Papers.arxiv_2306_09957.partialY_projTestHodgePotential_zero`,
  `Papers.arxiv_2306_09957.partialY_projTestHodgePotential_pi`.
- **Exact two-dimensional analytic vortex solution to incompressible Navier–Stokes**:
  `Papers.arxiv_2306_09957.analyticVortexU`, `Papers.arxiv_2306_09957.analyticVortexV`,
  `Papers.arxiv_2306_09957.analyticVortexP`, `Papers.arxiv_2306_09957.analyticVortexFx`,
  `Papers.arxiv_2306_09957.analyticVortexFy`, `Papers.arxiv_2306_09957.div2D_analyticVortex`,
  `Papers.arxiv_2306_09957.analyticVortex_x_momentum`,
  `Papers.arxiv_2306_09957.analyticVortex_y_momentum`,
  `Papers.arxiv_2306_09957.isClassicalNavierStokesOn_analyticVortex`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.4 (`\label{sec:bcs}`, Eq. `\eqref{eq:bcustar}`, line 279):
  `intermediateVelocity_bc_of_hodgeDecomp`.
- Section 2.5 (`\label{sec:pressure_reconstruction}`, lines 294–318):
  `partialX`, `partialY`, `laplacian2D`, `grad2D`, `div2D`, `vecLaplacian2D`,
  `laplacian2D_partialX`, `laplacian2D_partialY`, `vecLaplacian2D_grad2D`,
  `pressure_reconstruction_grad`, `pressure_reconstruction`, and
  `pressure_reconstruction_witness`.
- Section 3.4.1 (lines 602–615):
  `projTestVelocityStar`, `projTestVelocityExact`, `projTestHodgePotential`,
  `div2D_projTestVelocityExact`, `projTestVelocityStar_eq_add_grad2D`, and the four homogeneous
  Neumann boundary conditions on $[0, \pi]^2$.
- Section 4.2.1 (`\label{sec:avortex}`, lines 789–801): `analyticVortexU`, `analyticVortexV`,
  `analyticVortexP`, `analyticVortexFx`, `analyticVortexFy`, `div2D_analyticVortex`,
  `analyticVortex_x_momentum`, `analyticVortex_y_momentum`, and
  `isClassicalNavierStokesOn_analyticVortex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_09957

open scoped ContDiff Laplacian Topology

/-! ### Two-dimensional differential operators, boundary condition, and pressure reconstruction -/

section SpatialOperators

/-- First partial derivative $\partial_x f(x, y)$ of a scalar function on $\mathbb{R}^2$. -/
def partialX (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := deriv (fun x ↦ f (x, z.2)) z.1

/-- Definitional equality for `partialX`. -/
lemma partialX_def (f : ℝ × ℝ → ℝ) : partialX f = fun z ↦ deriv (fun x ↦ f (x, z.2)) z.1 := by rfl

/-- Evaluation of `partialX` at a point `(x, y)`. -/
@[simp, grind =] lemma partialX_apply (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialX f z = deriv (fun x ↦ f (x, z.2)) z.1 := by rfl

/-- First partial derivative $\partial_y f(x, y)$ of a scalar function on $\mathbb{R}^2$. -/
def partialY (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := deriv (fun y ↦ f (z.1, y)) z.2

/-- Definitional equality for `partialY`. -/
lemma partialY_def (f : ℝ × ℝ → ℝ) : partialY f = fun z ↦ deriv (fun y ↦ f (z.1, y)) z.2 := by rfl

/-- Evaluation of `partialY` at a point `(x, y)`. -/
@[simp, grind =] lemma partialY_apply (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialY f z = deriv (fun y ↦ f (z.1, y)) z.2 := by rfl

/-- Two-dimensional scalar Laplacian $\Delta f = \partial_{xx} f + \partial_{yy} f$. -/
def laplacian2D (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partialX (partialX f) z + partialY (partialY f) z

/-- Definitional equality for `laplacian2D`. -/
lemma laplacian2D_def (f : ℝ × ℝ → ℝ) :
    laplacian2D f = fun z ↦ partialX (partialX f) z + partialY (partialY f) z := by rfl

/-- Evaluation of `laplacian2D` at a point. -/
@[simp, grind =] lemma laplacian2D_apply (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    laplacian2D f z = partialX (partialX f) z + partialY (partialY f) z := by rfl

/-- Two-dimensional gradient $\nabla f = (\partial_x f, \partial_y f)$ on $\mathbb{R}^2$. -/
def grad2D (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (partialX f z, partialY f z)

/-- Definitional equality for `grad2D`. -/
lemma grad2D_def (f : ℝ × ℝ → ℝ) : grad2D f = fun z ↦ (partialX f z, partialY f z) := by rfl

/-- Evaluation of `grad2D` at a point. -/
@[simp, grind =] lemma grad2D_apply (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    grad2D f z = (partialX f z, partialY f z) := by rfl

/-- Two-dimensional divergence $\nabla \cdot (u_1, u_2) = \partial_x u_1 + \partial_y u_2$. -/
def div2D (u : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  partialX (fun w ↦ (u w).1) z + partialY (fun w ↦ (u w).2) z

/-- Definitional equality for `div2D`. -/
lemma div2D_def (u : ℝ × ℝ → ℝ × ℝ) :
    div2D u = fun z ↦ partialX (fun w ↦ (u w).1) z + partialY (fun w ↦ (u w).2) z := by rfl

/-- Evaluation of `div2D` at a point. -/
@[simp, grind =] lemma div2D_apply (u : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    div2D u z = partialX (fun w ↦ (u w).1) z + partialY (fun w ↦ (u w).2) z := by rfl

/-- Componentwise two-dimensional vector Laplacian
$\Delta (u_1, u_2) = (\Delta u_1, \Delta u_2)$. -/
def vecLaplacian2D (u : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (laplacian2D (fun w ↦ (u w).1) z, laplacian2D (fun w ↦ (u w).2) z)

/-- Definitional equality for `vecLaplacian2D`. -/
lemma vecLaplacian2D_def (u : ℝ × ℝ → ℝ × ℝ) :
    vecLaplacian2D u = fun z ↦
      (laplacian2D (fun w ↦ (u w).1) z, laplacian2D (fun w ↦ (u w).2) z) := by rfl

/-- Evaluation of `vecLaplacian2D` at a point. -/
@[simp, grind =] lemma vecLaplacian2D_apply (u : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    vecLaplacian2D u z = (laplacian2D (fun w ↦ (u w).1) z, laplacian2D (fun w ↦ (u w).2) z) := by
  rfl

private lemma partialX_eq_fderiv {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z) :
    partialX f z = fderiv ℝ f z (1, 0) :=
  (hf.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

private lemma partialY_eq_fderiv {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z) :
    partialY f z = fderiv ℝ f z (0, 1) :=
  (hf.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv

private lemma contDiff_partialX {f : ℝ × ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ∞ω) f) :
    ContDiff ℝ m (partialX f) := by
  have heq : partialX f = fun z ↦ fderiv ℝ f z (1, 0) :=
    funext fun z ↦ partialX_eq_fderiv (hf.differentiable (by simp) z)
  rw [heq]; exact (hf.fderiv_right (le_refl _)).clm_apply contDiff_const

private lemma contDiff_partialY {f : ℝ × ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ∞ω) f) :
    ContDiff ℝ m (partialY f) := by
  have heq : partialY f = fun z ↦ fderiv ℝ f z (0, 1) :=
    funext fun z ↦ partialY_eq_fderiv (hf.differentiable (by simp) z)
  rw [heq]; exact (hf.fderiv_right (le_refl _)).clm_apply contDiff_const

private lemma partialX_add {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialX (fun w ↦ f w + g w) z = partialX f z + partialX g z := by
  rw [partialX_eq_fderiv (hf.fun_add hg), partialX_eq_fderiv hf, partialX_eq_fderiv hg,
    fderiv_fun_add hf hg]; rfl

private lemma partialY_add {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialY (fun w ↦ f w + g w) z = partialY f z + partialY g z := by
  rw [partialY_eq_fderiv (hf.fun_add hg), partialY_eq_fderiv hf, partialY_eq_fderiv hg,
    fderiv_fun_add hf hg]; rfl

private lemma laplacian2D_add {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : ℝ × ℝ) :
    laplacian2D (fun w ↦ f w + g w) z = laplacian2D f z + laplacian2D g z := by
  have hfd := hf.differentiable (by simp); have hgd := hg.differentiable (by simp)
  have hx : partialX (fun w ↦ f w + g w) = fun w ↦ partialX f w + partialX g w :=
    funext fun w ↦ partialX_add (hfd w) (hgd w)
  have hy : partialY (fun w ↦ f w + g w) = fun w ↦ partialY f w + partialY g w :=
    funext fun w ↦ partialY_add (hfd w) (hgd w)
  rw [laplacian2D_apply, hx, hy,
    partialX_add ((contDiff_partialX (m := 1) hf).differentiable_one z)
      ((contDiff_partialX (m := 1) hg).differentiable_one z),
    partialY_add ((contDiff_partialY (m := 1) hf).differentiable_one z)
      ((contDiff_partialY (m := 1) hg).differentiable_one z),
    laplacian2D_apply, laplacian2D_apply]; ring

private lemma laplacian2D_neg {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ × ℝ) :
    laplacian2D (fun w ↦ -f w) z = -laplacian2D f z := by
  have hfd := hf.differentiable (by simp)
  have hx : partialX (fun w ↦ -f w) = fun w ↦ -partialX f w := funext fun w ↦ by
    rw [partialX_eq_fderiv (hfd w).fun_neg, partialX_eq_fderiv (hfd w), fderiv_fun_neg]; rfl
  have hy : partialY (fun w ↦ -f w) = fun w ↦ -partialY f w := funext fun w ↦ by
    rw [partialY_eq_fderiv (hfd w).fun_neg, partialY_eq_fderiv (hfd w), fderiv_fun_neg]; rfl
  rw [laplacian2D_apply, hx, hy,
    partialX_eq_fderiv ((contDiff_partialX (m := 1) hf).differentiable_one z).fun_neg,
    partialY_eq_fderiv ((contDiff_partialY (m := 1) hf).differentiable_one z).fun_neg,
    fderiv_fun_neg, fderiv_fun_neg, neg_apply, neg_apply,
    ← partialX_eq_fderiv ((contDiff_partialX (m := 1) hf).differentiable_one z),
    ← partialY_eq_fderiv ((contDiff_partialY (m := 1) hf).differentiable_one z),
    laplacian2D_apply]; ring

private lemma laplacian2D_sub {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : ℝ × ℝ) :
    laplacian2D (fun w ↦ f w - g w) z = laplacian2D f z - laplacian2D g z := by
  have heq : (fun w ↦ f w - g w) = fun w ↦ f w + -g w := funext fun w ↦ sub_eq_add_neg _ _
  rw [heq, laplacian2D_add hf hg.neg z, laplacian2D_neg hg z, sub_eq_add_neg]

/-- Schwarz's theorem on mixed second partial derivatives for $C^2$ scalar functions on
$\mathbb{R}^2$. -/
theorem partialX_partialY_eq_partialY_partialX {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (z : ℝ × ℝ) :
    partialX (partialY φ) z = partialY (partialX φ) z := by
  have hd1 := hφ.differentiable (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have h1 : partialX (partialY φ) z = fderiv ℝ (fderiv ℝ φ) z (1, 0) (0, 1) := by
    rw [partialX_eq_fderiv ((contDiff_partialY (m := 1) hφ).differentiable_one z),
      show partialY φ = fun w ↦ fderiv ℝ φ w (0, 1) from
        funext fun w ↦ partialY_eq_fderiv (hd1 w),
      fderiv_clm_apply hd2 (differentiableAt_const _),
      (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) z).fderiv]
    simp
  have h2 : partialY (partialX φ) z = fderiv ℝ (fderiv ℝ φ) z (0, 1) (1, 0) := by
    rw [partialY_eq_fderiv ((contDiff_partialX (m := 1) hφ).differentiable_one z),
      show partialX φ = fun w ↦ fderiv ℝ φ w (1, 0) from
        funext fun w ↦ partialX_eq_fderiv (hd1 w),
      fderiv_clm_apply hd2 (differentiableAt_const _),
      (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) z).fderiv]
    simp
  rw [h1, h2, (hφ.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)]

/-- Commutation of the two-dimensional Laplacian with $\partial_x$ for $C^3$ functions. -/
theorem laplacian2D_partialX {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) :
    laplacian2D (partialX φ) = partialX (laplacian2D φ) := by
  have hy2 := contDiff_partialY (m := 2) hφ
  ext z
  rw [laplacian2D_apply,
    show partialY (partialX φ) = partialX (partialY φ) from
      funext fun w ↦ (partialX_partialY_eq_partialY_partialX (hφ.of_le (by norm_num)) w).symm,
    (partialX_partialY_eq_partialY_partialX hy2 z).symm, laplacian2D_def,
    partialX_add ((contDiff_partialX (m := 1) (contDiff_partialX (m := 2) hφ)).differentiable_one z)
      ((contDiff_partialY (m := 1) hy2).differentiable_one z)]

/-- Commutation of the two-dimensional Laplacian with $\partial_y$ for $C^3$ functions. -/
theorem laplacian2D_partialY {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) :
    laplacian2D (partialY φ) = partialY (laplacian2D φ) := by
  have hx2 := contDiff_partialX (m := 2) hφ
  ext z
  rw [laplacian2D_apply,
    show partialX (partialY φ) = partialY (partialX φ) from
      funext fun w ↦ partialX_partialY_eq_partialY_partialX (hφ.of_le (by norm_num)) w,
    partialX_partialY_eq_partialY_partialX hx2 z, laplacian2D_def,
    partialY_add ((contDiff_partialX (m := 1) hx2).differentiable_one z)
      ((contDiff_partialY (m := 1) (contDiff_partialY (m := 2) hφ)).differentiable_one z)]

/-- Commutation of the componentwise vector Laplacian with the gradient for $C^3$ scalar
potentials: $\Delta (\nabla \varphi) = \nabla (\Delta \varphi)$. -/
theorem vecLaplacian2D_grad2D {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) (z : ℝ × ℝ) :
    vecLaplacian2D (grad2D φ) z = grad2D (laplacian2D φ) z := by
  ext
  · exact congr_fun (laplacian2D_partialX hφ) z
  · exact congr_fun (laplacian2D_partialY hφ) z

/-- Boundary condition for the intermediate velocity field along the interface $\Gamma$ induced by
the Helmholtz–Hodge decomposition $u^* = u^{n+1} + \nabla \phi^{n+1}$ and Dirichlet condition
$u^{n+1}|_\Gamma = u_\Gamma$:
$u^*|_\Gamma = u_\Gamma + \nabla \phi^{n+1}|_\Gamma$. -/
theorem intermediateVelocity_bc_of_hodgeDecomp
    {uStar uNext uGamma : ℝ × ℝ → ℝ × ℝ} {φ : ℝ × ℝ → ℝ} {Γ : Set (ℝ × ℝ)}
    (hhodge : ∀ z ∈ Γ, uStar z = uNext z + grad2D φ z)
    (hbc : ∀ z ∈ Γ, uNext z = uGamma z) :
    ∀ z ∈ Γ, uStar z = uGamma z + grad2D φ z := fun z hz ↦ by
  rw [hhodge z hz, hbc z hz]

private lemma momentum_diff_solve {ρ μ Δt uS uP adv dS dN f φx p_x lapφx : ℝ}
    (hΔt : Δt ≠ 0) (hs : ρ * (Δt⁻¹ * (uS - uP) + adv) = μ * dS + f)
    (hn : ρ * (Δt⁻¹ * (uS - φx - uP) + adv) = -p_x + μ * dN + f) (hlap : dN = dS - lapφx) :
    p_x = ρ / Δt * φx - μ * lapφx := by
  rw [hlap] at hn
  have hsub : ρ * (Δt⁻¹ * (-φx)) = -p_x + μ * (-lapφx) := by linear_combination hn - hs
  have hmul : -(ρ * φx) = (-p_x + μ * (-lapφx)) * Δt := by
    calc -(ρ * φx) = ρ * (Δt⁻¹ * Δt * (-φx)) := by rw [inv_mul_cancel₀ hΔt, one_mul]; ring
      _ = ρ * (Δt⁻¹ * (-φx)) * Δt := by ring
      _ = (-p_x + μ * (-lapφx)) * Δt := congr_arg (· * Δt) hsub
  field_simp [hΔt]; linear_combination hmul

/-- Pressure gradient reconstruction from the discrete momentum steps and Helmholtz–Hodge
projection: $\nabla p = (\rho / \Delta t)\,\nabla \varphi - \mu\,\nabla(\Delta \varphi)$. -/
theorem pressure_reconstruction_grad
    {uStar uNext uPrev adv f : ℝ × ℝ → ℝ × ℝ} {φ p : ℝ × ℝ → ℝ} {ρ μ Δt : ℝ}
    (hΔt : Δt ≠ 0) (hφ : ContDiff ℝ 3 φ)
    (huStar₁ : ContDiff ℝ 2 (fun z ↦ (uStar z).1))
    (huStar₂ : ContDiff ℝ 2 (fun z ↦ (uStar z).2))
    (hmomStar : ∀ z,
      ρ • (Δt⁻¹ • (uStar z - uPrev z) + adv z) = μ • vecLaplacian2D uStar z + f z)
    (hhodge : ∀ z, uNext z = uStar z - grad2D φ z)
    (hmomNext : ∀ z,
      ρ • (Δt⁻¹ • (uNext z - uPrev z) + adv z) = -grad2D p z + μ • vecLaplacian2D uNext z + f z)
    (z : ℝ × ℝ) :
    grad2D p z = (ρ / Δt) • grad2D φ z - μ • grad2D (laplacian2D φ) z := by
  have h1 : (fun w ↦ (uNext w).1) = fun w ↦ (uStar w).1 - partialX φ w :=
    funext fun w ↦ by rw [hhodge w]; rfl
  have h2 : (fun w ↦ (uNext w).2) = fun w ↦ (uStar w).2 - partialY φ w :=
    funext fun w ↦ by rw [hhodge w]; rfl
  have hlap1 : laplacian2D (fun w ↦ (uNext w).1) z =
      laplacian2D (fun w ↦ (uStar w).1) z - partialX (laplacian2D φ) z := by
    rw [h1, laplacian2D_sub huStar₁ (contDiff_partialX (m := 2) hφ) z,
      congr_fun (laplacian2D_partialX hφ) z]
  have hlap2 : laplacian2D (fun w ↦ (uNext w).2) z =
      laplacian2D (fun w ↦ (uStar w).2) z - partialY (laplacian2D φ) z := by
    rw [h2, laplacian2D_sub huStar₂ (contDiff_partialY (m := 2) hφ) z,
      congr_fun (laplacian2D_partialY hφ) z]
  have hs1 := congr_arg Prod.fst (hmomStar z); have hs2 := congr_arg Prod.snd (hmomStar z)
  have hn1 := congr_arg Prod.fst (hmomNext z); have hn2 := congr_arg Prod.snd (hmomNext z)
  have hh1 := congr_arg Prod.fst (hhodge z); have hh2 := congr_arg Prod.snd (hhodge z)
  simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, Prod.smul_snd, Prod.snd_add,
    Prod.snd_sub, vecLaplacian2D_apply, grad2D_apply, Prod.fst_neg,
    Prod.snd_neg] at hs1 hs2 hn1 hn2 hh1 hh2
  rw [hh1] at hn1; rw [hh2] at hn2; rw [grad2D_apply, grad2D_apply, grad2D_apply]
  ext
  · simp only [Prod.fst_sub, Prod.smul_fst]; exact momentum_diff_solve hΔt hs1 hn1 hlap1
  · simp only [Prod.snd_sub, Prod.smul_snd]; exact momentum_diff_solve hΔt hs2 hn2 hlap2

/-- Pressure reconstruction theorem (gradient identity and potential recovery up to an additive
constant): if $u^*$, $u^{n+1} = u^* - \nabla \varphi$, and $p$ satisfy the intermediate and full
momentum equations, then
$\nabla p = (\rho / \Delta t)\,\nabla \varphi - \mu\,\nabla(\Delta \varphi)$
and there exists $C \in \mathbb{R}$ such that
$p(z) = (\rho / \Delta t)\,\varphi(z) - \mu\,\Delta \varphi(z) + C$ for all $z \in \mathbb{R}^2$. -/
theorem pressure_reconstruction
    {uStar uNext uPrev adv f : ℝ × ℝ → ℝ × ℝ} {φ p : ℝ × ℝ → ℝ} {ρ μ Δt : ℝ}
    (hΔt : Δt ≠ 0) (hφ : ContDiff ℝ 3 φ)
    (huStar₁ : ContDiff ℝ 2 (fun z ↦ (uStar z).1))
    (huStar₂ : ContDiff ℝ 2 (fun z ↦ (uStar z).2))
    (hp : ContDiff ℝ 1 p)
    (hmomStar : ∀ z,
      ρ • (Δt⁻¹ • (uStar z - uPrev z) + adv z) = μ • vecLaplacian2D uStar z + f z)
    (hhodge : ∀ z, uNext z = uStar z - grad2D φ z)
    (hmomNext : ∀ z,
      ρ • (Δt⁻¹ • (uNext z - uPrev z) + adv z) = -grad2D p z + μ • vecLaplacian2D uNext z + f z) :
    (∀ z : ℝ × ℝ, grad2D p z = (ρ / Δt) • grad2D φ z - μ • grad2D (laplacian2D φ) z) ∧
      ∃ C : ℝ, ∀ z : ℝ × ℝ, p z = (ρ / Δt) * φ z - μ * laplacian2D φ z + C := by
  have hgrad := pressure_reconstruction_grad hΔt hφ huStar₁ huStar₂ hmomStar hhodge hmomNext
  refine ⟨hgrad, ?_⟩
  let g : ℝ × ℝ → ℝ := fun z ↦ p z - ((ρ / Δt) * φ z - μ * laplacian2D φ z)
  have hφd := hφ.differentiable (by simp); have hpd := hp.differentiable_one
  have hlap1 : ContDiff ℝ 1 (laplacian2D φ) := by
    rw [laplacian2D_def]
    exact (contDiff_partialX (m := 1) (contDiff_partialX (m := 2) hφ)).add
      (contDiff_partialY (m := 1) (contDiff_partialY (m := 2) hφ))
  have hlapd := hlap1.differentiable_one
  have hgd : Differentiable ℝ g :=
    hpd.fun_sub ((hφd.const_mul (ρ / Δt)).fun_sub (hlapd.const_mul μ))
  have hf_dir : ∀ z v : ℝ × ℝ, fderiv ℝ g z v =
      fderiv ℝ p z v - ((ρ / Δt) * fderiv ℝ φ z v - μ * fderiv ℝ (laplacian2D φ) z v) := by
    intro z v
    have hd1 : DifferentiableAt ℝ (fun w ↦ (ρ / Δt) * φ w) z := (hφd z).const_mul _
    have hd2 : DifferentiableAt ℝ (fun w ↦ μ * laplacian2D φ w) z := (hlapd z).const_mul _
    change fderiv ℝ (fun w ↦ p w - ((ρ / Δt) * φ w - μ * laplacian2D φ w)) z v = _
    rw [fderiv_fun_sub (hpd z) (hd1.fun_sub hd2), sub_apply, fderiv_fun_sub hd1 hd2, sub_apply,
      fderiv_const_mul (hφd z) (ρ / Δt), fderiv_const_mul (hlapd z) μ]; rfl
  have hf_zero : ∀ z : ℝ × ℝ, fderiv ℝ g z = 0 := fun z ↦ by
    have hgx := congr_arg Prod.fst (hgrad z); have hgy := congr_arg Prod.snd (hgrad z)
    simp only [grad2D_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hgx hgy
    apply ContinuousLinearMap.ext; intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul, hf_dir, ← partialX_eq_fderiv (hpd z),
      ← partialX_eq_fderiv (hφd z), ← partialX_eq_fderiv (hlapd z), hf_dir,
      ← partialY_eq_fderiv (hpd z), ← partialY_eq_fderiv (hφd z),
      ← partialY_eq_fderiv (hlapd z), hgx, hgy]; simp
  refine ⟨g (0, 0), fun z ↦ ?_⟩
  have hconst := is_const_of_fderiv_eq_zero hgd hf_zero z (0, 0)
  dsimp only [g] at hconst ⊢; linarith

private lemma contDiff_sin_mul_cos :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ Real.sin z.1 * Real.cos z.2) :=
  (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)

private lemma contDiff_cos_mul_cos :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ Real.cos z.1 * Real.cos z.2) :=
  (Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)

private lemma contDiff_cos_mul_sin :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ Real.cos z.1 * Real.sin z.2) :=
  (Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)

private lemma contDiff_sin_mul_sin :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ Real.sin z.1 * Real.sin z.2) :=
  (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)

private lemma partialX_sin_mul_cos (z : ℝ × ℝ) :
    partialX (fun w ↦ Real.sin w.1 * Real.cos w.2) z = Real.cos z.1 * Real.cos z.2 := by
  rw [partialX_apply]; exact ((Real.hasDerivAt_sin z.1).mul_const (Real.cos z.2)).deriv

private lemma partialY_sin_mul_cos (z : ℝ × ℝ) :
    partialY (fun w ↦ Real.sin w.1 * Real.cos w.2) z = -(Real.sin z.1 * Real.sin z.2) := by
  rw [partialY_apply, ((Real.hasDerivAt_cos z.2).const_mul (Real.sin z.1)).deriv]; ring

private lemma deriv_deriv_sin (x : ℝ) : deriv (deriv Real.sin) x = -Real.sin x := by
  rw [Real.deriv_sin, Real.deriv_cos]

private lemma deriv_deriv_cos (x : ℝ) : deriv (deriv Real.cos) x = -Real.cos x := by
  have hd1 : deriv Real.cos = fun t ↦ -Real.sin t := funext fun t ↦ by rw [Real.deriv_cos]
  rw [hd1]; exact ((Real.hasDerivAt_sin x).neg).deriv

private lemma laplacian2D_mul_sep {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (1 + 1) f) (hg : ContDiff ℝ (1 + 1) g) (z : ℝ × ℝ) :
    laplacian2D (fun w : ℝ × ℝ ↦ f w.1 * g w.2) z =
      deriv (deriv f) z.1 * g z.2 + f z.1 * deriv (deriv g) z.2 := by
  have hf1 := hf.differentiable (by simp); have hg1 := hg.differentiable (by simp)
  have hf2 := hf.deriv'.differentiable one_ne_zero; have hg2 := hg.deriv'.differentiable one_ne_zero
  have hx : partialX (fun w : ℝ × ℝ ↦ f w.1 * g w.2) = fun w ↦ deriv f w.1 * g w.2 :=
    funext fun w ↦ by rw [partialX_apply]; exact ((hf1 w.1).hasDerivAt.mul_const (g w.2)).deriv
  have hy : partialY (fun w : ℝ × ℝ ↦ f w.1 * g w.2) = fun w ↦ f w.1 * deriv g w.2 :=
    funext fun w ↦ by rw [partialY_apply]; exact ((hg1 w.2).hasDerivAt.const_mul (f w.1)).deriv
  rw [laplacian2D_apply, hx, hy, partialX_apply, partialY_apply,
    ((hf2 z.1).hasDerivAt.mul_const (g z.2)).deriv, ((hg2 z.2).hasDerivAt.const_mul (f z.1)).deriv]

private lemma laplacian2D_sin_mul_cos (z : ℝ × ℝ) :
    laplacian2D (fun w ↦ Real.sin w.1 * Real.cos w.2) z = -2 * Real.sin z.1 * Real.cos z.2 := by
  rw [laplacian2D_mul_sep (Real.contDiff_sin.of_le le_top) (Real.contDiff_cos.of_le le_top),
    deriv_deriv_sin, deriv_deriv_cos]; ring

private lemma laplacian2D_cos_mul_cos (z : ℝ × ℝ) :
    laplacian2D (fun w ↦ Real.cos w.1 * Real.cos w.2) z = -2 * Real.cos z.1 * Real.cos z.2 := by
  rw [laplacian2D_mul_sep (Real.contDiff_cos.of_le le_top) (Real.contDiff_cos.of_le le_top),
    deriv_deriv_cos, deriv_deriv_cos]; ring

private lemma laplacian2D_neg_cos_mul_sin (z : ℝ × ℝ) :
    laplacian2D (fun w ↦ -(Real.cos w.1 * Real.sin w.2)) z = 2 * Real.cos z.1 * Real.sin z.2 := by
  rw [laplacian2D_neg (contDiff_cos_mul_sin.of_le le_top),
    laplacian2D_mul_sep (Real.contDiff_cos.of_le le_top) (Real.contDiff_sin.of_le le_top),
    deriv_deriv_cos, deriv_deriv_sin]; ring

private lemma laplacian2D_neg_sin_mul_sin (z : ℝ × ℝ) :
    laplacian2D (fun w ↦ -(Real.sin w.1 * Real.sin w.2)) z = 2 * Real.sin z.1 * Real.sin z.2 := by
  rw [laplacian2D_neg (contDiff_sin_mul_sin.of_le le_top),
    laplacian2D_mul_sep (Real.contDiff_sin.of_le le_top) (Real.contDiff_sin.of_le le_top),
    deriv_deriv_sin, deriv_deriv_sin]; ring

/-- Non-degenerate intended-domain witness satisfying every hypothesis of
`pressure_reconstruction` with nonzero additive pressure constant $C = 3$ and nontrivial
potential, velocities, pressure, and forcing. -/
theorem pressure_reconstruction_witness :
    ∃ (uStar uNext uPrev adv f : ℝ × ℝ → ℝ × ℝ) (φ p : ℝ × ℝ → ℝ) (ρ μ Δt C : ℝ),
      Δt ≠ 0 ∧ ContDiff ℝ 3 φ ∧ ContDiff ℝ 2 (fun z ↦ (uStar z).1) ∧
      ContDiff ℝ 2 (fun z ↦ (uStar z).2) ∧ ContDiff ℝ 1 p ∧
      (∀ z, ρ • (Δt⁻¹ • (uStar z - uPrev z) + adv z) = μ • vecLaplacian2D uStar z + f z) ∧
      (∀ z, uNext z = uStar z - grad2D φ z) ∧
      (∀ z, ρ • (Δt⁻¹ • (uNext z - uPrev z) + adv z) =
        -grad2D p z + μ • vecLaplacian2D uNext z + f z) ∧
      C ≠ 0 ∧ (∀ z, p z = (ρ / Δt) * φ z - μ * laplacian2D φ z + C) ∧
      φ ≠ 0 ∧ uStar ≠ 0 ∧ uNext ≠ 0 ∧ p ≠ 0 ∧ f ≠ 0 := by
  let ρ : ℝ := 1; let μ : ℝ := 1; let Δt : ℝ := 1 / 10; let C : ℝ := 3
  let φ : ℝ × ℝ → ℝ := fun z ↦ Real.sin z.1 * Real.cos z.2
  let uPrev : ℝ × ℝ → ℝ × ℝ := fun _ ↦ (0, 0); let adv : ℝ × ℝ → ℝ × ℝ := fun _ ↦ (0, 0)
  let uNext : ℝ × ℝ → ℝ × ℝ := fun z ↦ (Real.sin z.1 * Real.cos z.2, -Real.cos z.1 * Real.sin z.2)
  let uStar : ℝ × ℝ → ℝ × ℝ := fun z ↦ uNext z + grad2D φ z
  let p : ℝ × ℝ → ℝ := fun z ↦ 12 * Real.sin z.1 * Real.cos z.2 + 3
  let f : ℝ × ℝ → ℝ × ℝ := fun z ↦ (12 : ℝ) • uStar z
  have hgradφ : ∀ z : ℝ × ℝ,
      grad2D φ z = (Real.cos z.1 * Real.cos z.2, -(Real.sin z.1 * Real.sin z.2)) := fun z ↦ by
    rw [grad2D_apply, partialX_sin_mul_cos, partialY_sin_mul_cos]
  have huStar₁_eq : (fun z ↦ (uStar z).1) =
      fun z ↦ Real.sin z.1 * Real.cos z.2 + Real.cos z.1 * Real.cos z.2 :=
    funext fun z ↦ by simp only [uStar, uNext, hgradφ, Prod.fst_add]
  have huStar₂_eq : (fun z ↦ (uStar z).2) =
      fun z ↦ -(Real.cos z.1 * Real.sin z.2) + -(Real.sin z.1 * Real.sin z.2) :=
    funext fun z ↦ by simp only [uStar, uNext, hgradφ, Prod.snd_add]; ring
  have hlap_uStar : ∀ z, vecLaplacian2D uStar z = (-2 : ℝ) • uStar z := fun z ↦ by
    rw [vecLaplacian2D_apply, huStar₁_eq, huStar₂_eq,
      laplacian2D_add (contDiff_sin_mul_cos.of_le le_top) (contDiff_cos_mul_cos.of_le le_top),
      laplacian2D_add (contDiff_cos_mul_sin.neg.of_le le_top)
        (contDiff_sin_mul_sin.neg.of_le le_top),
      laplacian2D_sin_mul_cos, laplacian2D_cos_mul_cos,
      laplacian2D_neg_cos_mul_sin, laplacian2D_neg_sin_mul_sin]
    dsimp only [uStar, uNext]; rw [hgradφ]; ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
  have hlap_uNext : ∀ z, vecLaplacian2D uNext z = (-2 : ℝ) • uNext z := fun z ↦ by
    have huNext₂ : (fun w ↦ (uNext w).2) = fun w ↦ -(Real.cos w.1 * Real.sin w.2) :=
      funext fun w ↦ by simp only [uNext]; ring
    rw [vecLaplacian2D_apply]
    change (laplacian2D (fun w ↦ Real.sin w.1 * Real.cos w.2) z,
      laplacian2D (fun w ↦ (uNext w).2) z) = _
    rw [huNext₂, laplacian2D_sin_mul_cos, laplacian2D_neg_cos_mul_sin]; ext
    · simp only [uNext, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [uNext, Prod.smul_snd, smul_eq_mul]; ring
  have hgradp : ∀ z : ℝ × ℝ, grad2D p z = (12 : ℝ) • grad2D φ z := fun z ↦ by
    rw [grad2D_apply, partialX_apply, partialY_apply,
      (((Real.hasDerivAt_sin z.1).const_mul 12).mul_const (Real.cos z.2) |>.add_const 3).deriv,
      (((Real.hasDerivAt_cos z.2).const_mul (12 * Real.sin z.1)).add_const 3).deriv, hgradφ]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  refine ⟨uStar, uNext, uPrev, adv, f, φ, p, ρ, μ, Δt, C,
    by norm_num [Δt], contDiff_sin_mul_cos.of_le le_top,
    by rw [huStar₁_eq]; exact (contDiff_sin_mul_cos.add contDiff_cos_mul_cos).of_le le_top,
    by rw [huStar₂_eq]; exact (contDiff_cos_mul_sin.neg.add contDiff_sin_mul_sin.neg).of_le le_top,
    (((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).mul
      (Real.contDiff_cos.comp contDiff_snd)).add contDiff_const).of_le le_top,
    fun z ↦ ?_, fun z ↦ by simp only [uStar, add_sub_cancel_right], fun z ↦ ?_,
    by norm_num [C], fun z ↦ ?_,
    fun h ↦ by have h0 := congr_fun h (Real.pi / 2, 0); simp [φ] at h0,
    fun h ↦ by have h0 := congr_arg Prod.fst (congr_fun h (0, 0))
               dsimp only [uStar, uNext] at h0; rw [hgradφ] at h0; simp at h0,
    fun h ↦ by have h0 := congr_arg Prod.fst (congr_fun h (Real.pi / 2, 0)); simp [uNext] at h0,
    fun h ↦ by have h0 := congr_fun h (0, 0); simp [p] at h0,
    fun h ↦ by have h0 := congr_arg Prod.fst (congr_fun h (0, 0))
               dsimp only [f, uStar, uNext] at h0; rw [hgradφ] at h0; simp at h0⟩
  · rw [hlap_uStar]; ext <;>
      simp only [ρ, μ, Δt, uPrev, adv, f, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
      norm_num <;> ring
  · rw [hlap_uNext, hgradp]; ext <;>
      simp only [ρ, μ, Δt, uPrev, adv, f, uStar, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
        smul_eq_mul] <;>
      norm_num <;> ring
  · change p z = (ρ / Δt) * (Real.sin z.1 * Real.cos z.2) -
      μ * laplacian2D (fun w ↦ Real.sin w.1 * Real.cos w.2) z + C
    rw [laplacian2D_sin_mul_cos]; simp only [p, ρ, μ, Δt, C]; norm_num; ring

end SpatialOperators

/-! ### Analytic Hodge decomposition test field -/

section HodgeTestField

/-- Non-divergence-free test velocity field $u^*(x, y)$ on $\mathbb{R}^2$. -/
def projTestVelocityStar (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sin z.1 * Real.cos z.2 + z.1 * (Real.pi - z.1) * z.2 ^ 2 * (z.2 / 3 - Real.pi / 2),
    -Real.cos z.1 * Real.sin z.2 + z.2 * (Real.pi - z.2) * z.1 ^ 2 * (z.1 / 3 - Real.pi / 2))

/-- Definitional equality for `projTestVelocityStar`. -/
lemma projTestVelocityStar_def :
    projTestVelocityStar = fun z : ℝ × ℝ ↦
      (Real.sin z.1 * Real.cos z.2 + z.1 * (Real.pi - z.1) * z.2 ^ 2 * (z.2 / 3 - Real.pi / 2),
        -Real.cos z.1 * Real.sin z.2 +
          z.2 * (Real.pi - z.2) * z.1 ^ 2 * (z.1 / 3 - Real.pi / 2)) := by rfl

/-- Evaluation of `projTestVelocityStar` at a point. -/
@[simp, grind =] lemma projTestVelocityStar_apply (z : ℝ × ℝ) :
    projTestVelocityStar z =
      (Real.sin z.1 * Real.cos z.2 + z.1 * (Real.pi - z.1) * z.2 ^ 2 * (z.2 / 3 - Real.pi / 2),
        -Real.cos z.1 * Real.sin z.2 +
          z.2 * (Real.pi - z.2) * z.1 ^ 2 * (z.1 / 3 - Real.pi / 2)) := by rfl

/-- Exact divergence-free test velocity field $(\sin x \cos y, -\cos x \sin y)$. -/
def projTestVelocityExact (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sin z.1 * Real.cos z.2, -Real.cos z.1 * Real.sin z.2)

/-- Definitional equality for `projTestVelocityExact`. -/
lemma projTestVelocityExact_def :
    projTestVelocityExact = fun z : ℝ × ℝ ↦
      (Real.sin z.1 * Real.cos z.2, -Real.cos z.1 * Real.sin z.2) := by rfl

/-- Evaluation of `projTestVelocityExact` at a point. -/
@[simp, grind =] lemma projTestVelocityExact_apply (z : ℝ × ℝ) :
    projTestVelocityExact z = (Real.sin z.1 * Real.cos z.2, -Real.cos z.1 * Real.sin z.2) := by rfl

/-- Scalar Hodge potential
$\phi(x, y) = -x^2(x / 3 - \pi / 2)\, y^2(y / 3 - \pi / 2)$ for the test velocity field. -/
def projTestHodgePotential (z : ℝ × ℝ) : ℝ :=
  -(z.1 ^ 2 * (z.1 / 3 - Real.pi / 2)) * (z.2 ^ 2 * (z.2 / 3 - Real.pi / 2))

/-- Definitional equality for `projTestHodgePotential`. -/
lemma projTestHodgePotential_def :
    projTestHodgePotential = fun z : ℝ × ℝ ↦
      -(z.1 ^ 2 * (z.1 / 3 - Real.pi / 2)) * (z.2 ^ 2 * (z.2 / 3 - Real.pi / 2)) := by rfl

/-- Evaluation of `projTestHodgePotential` at a point. -/
@[simp, grind =] lemma projTestHodgePotential_apply (z : ℝ × ℝ) :
    projTestHodgePotential z =
      -(z.1 ^ 2 * (z.1 / 3 - Real.pi / 2)) * (z.2 ^ 2 * (z.2 / 3 - Real.pi / 2)) := by rfl

private lemma hasDerivAt_hodgeCubicPoly (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 * (s / 3 - Real.pi / 2)) (-(t * (Real.pi - t))) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (s / 3 - Real.pi / 2))
      (2 * t ^ (2 - 1) * (t / 3 - Real.pi / 2) + t ^ 2 * (1 / 3)) t := by
    refine (hasDerivAt_pow 2 t).mul ?_
    simpa using ((hasDerivAt_id t).div_const 3).sub_const (Real.pi / 2)
  convert hd using 1; ring

/-- The exact test velocity field `projTestVelocityExact` is divergence-free everywhere on
$\mathbb{R}^2$. -/
theorem div2D_projTestVelocityExact (z : ℝ × ℝ) : div2D projTestVelocityExact z = 0 := by
  have hdx := ((Real.hasDerivAt_sin z.1).mul_const (Real.cos z.2)).deriv
  have hdy := ((Real.hasDerivAt_sin z.2).const_mul (-Real.cos z.1)).deriv
  rw [div2D_apply, partialX_apply, partialY_apply, projTestVelocityExact_def]
  dsimp only; rw [hdx, hdy]; ring

/-- The $x$-partial derivative of `projTestHodgePotential` equals
$x(\pi - x) y^2(y / 3 - \pi / 2)$. -/
theorem partialX_projTestHodgePotential (z : ℝ × ℝ) :
    partialX projTestHodgePotential z =
      z.1 * (Real.pi - z.1) * z.2 ^ 2 * (z.2 / 3 - Real.pi / 2) := by
  have hd : HasDerivAt (fun x ↦ projTestHodgePotential (x, z.2))
      (-(-(z.1 * (Real.pi - z.1))) * (z.2 ^ 2 * (z.2 / 3 - Real.pi / 2))) z.1 := by
    simpa [projTestHodgePotential] using
      ((hasDerivAt_hodgeCubicPoly z.1).neg).mul_const (z.2 ^ 2 * (z.2 / 3 - Real.pi / 2))
  rw [partialX_apply, hd.deriv]; ring

/-- The $y$-partial derivative of `projTestHodgePotential` equals
$y(\pi - y) x^2(x / 3 - \pi / 2)$. -/
theorem partialY_projTestHodgePotential (z : ℝ × ℝ) :
    partialY projTestHodgePotential z =
      z.2 * (Real.pi - z.2) * z.1 ^ 2 * (z.1 / 3 - Real.pi / 2) := by
  have hd : HasDerivAt (fun y ↦ projTestHodgePotential (z.1, y))
      (-(z.1 ^ 2 * (z.1 / 3 - Real.pi / 2)) * -(z.2 * (Real.pi - z.2))) z.2 := by
    simpa [projTestHodgePotential] using
      (hasDerivAt_hodgeCubicPoly z.2).const_mul (-(z.1 ^ 2 * (z.1 / 3 - Real.pi / 2)))
  rw [partialY_apply, hd.deriv]; ring

/-- Exact Helmholtz–Hodge decomposition of the projection test velocity field:
`projTestVelocityStar z = projTestVelocityExact z + grad2D projTestHodgePotential z`. -/
theorem projTestVelocityStar_eq_add_grad2D (z : ℝ × ℝ) :
    projTestVelocityStar z = projTestVelocityExact z + grad2D projTestHodgePotential z := by
  ext <;> rw [projTestVelocityStar_apply, projTestVelocityExact_apply, grad2D_apply]
  · rw [partialX_projTestHodgePotential]; rfl
  · rw [partialY_projTestHodgePotential]; rfl

/-- Homogeneous Neumann boundary condition along $x = 0$: $\partial_x \phi(0, y) = 0$. -/
theorem partialX_projTestHodgePotential_zero (y : ℝ) :
    partialX projTestHodgePotential (0, y) = 0 := by rw [partialX_projTestHodgePotential]; simp

/-- Homogeneous Neumann boundary condition along $x = \pi$: $\partial_x \phi(\pi, y) = 0$. -/
theorem partialX_projTestHodgePotential_pi (y : ℝ) :
    partialX projTestHodgePotential (Real.pi, y) = 0 := by
      rw [partialX_projTestHodgePotential]; simp

/-- Homogeneous Neumann boundary condition along $y = 0$: $\partial_y \phi(x, 0) = 0$. -/
theorem partialY_projTestHodgePotential_zero (x : ℝ) :
    partialY projTestHodgePotential (x, 0) = 0 := by rw [partialY_projTestHodgePotential]; simp

/-- Homogeneous Neumann boundary condition along $y = \pi$: $\partial_y \phi(x, \pi) = 0$. -/
theorem partialY_projTestHodgePotential_pi (x : ℝ) :
    partialY projTestHodgePotential (x, Real.pi) = 0 := by
      rw [partialY_projTestHodgePotential]; simp

end HodgeTestField

/-! ### Exact analytic vortex solution to the 2D incompressible Navier–Stokes equations -/

section AnalyticVortex

/-- Horizontal velocity component $u(x, y, t) = \sin(x) \cos(y) \cos(t)$ of the exact
two-dimensional analytic vortex solution. -/
def analyticVortexU (x y t : ℝ) : ℝ := Real.sin x * Real.cos y * Real.cos t

/-- Definitional equality for `analyticVortexU`. -/
lemma analyticVortexU_def :
    analyticVortexU = fun x y t : ℝ ↦ Real.sin x * Real.cos y * Real.cos t := by rfl

/-- Evaluation of `analyticVortexU`. -/
@[simp, grind =] lemma analyticVortexU_apply (x y t : ℝ) :
    analyticVortexU x y t = Real.sin x * Real.cos y * Real.cos t := by rfl

/-- Vertical velocity component $v(x, y, t) = -\cos(x) \sin(y) \cos(t)$ of the exact
two-dimensional analytic vortex solution. -/
def analyticVortexV (x y t : ℝ) : ℝ := -(Real.cos x * Real.sin y * Real.cos t)

/-- Definitional equality for `analyticVortexV`. -/
lemma analyticVortexV_def :
    analyticVortexV = fun x y t : ℝ ↦ -(Real.cos x * Real.sin y * Real.cos t) := by rfl

/-- Evaluation of `analyticVortexV`. -/
@[simp, grind =] lemma analyticVortexV_apply (x y t : ℝ) :
    analyticVortexV x y t = -(Real.cos x * Real.sin y * Real.cos t) := by rfl

/-- Pressure field $p(x, y, t) = 0$ of the exact two-dimensional analytic vortex solution. -/
def analyticVortexP (_ _ _ : ℝ) : ℝ := 0

/-- Definitional equality for `analyticVortexP`. -/
lemma analyticVortexP_def : analyticVortexP = fun (_ _ _ : ℝ) ↦ (0 : ℝ) := by rfl

/-- Evaluation of `analyticVortexP`. -/
@[simp, grind =] lemma analyticVortexP_apply (x y t : ℝ) : analyticVortexP x y t = 0 := by rfl

/-- Horizontal forcing term
$f_x(\rho, \mu, x, y, t) = \sin(x)\cos(y)(2\mu\cos(t) - \rho\sin(t)) + \rho\cos^2(t)\sin(x)\cos(x)$
for the two-dimensional analytic vortex solution. -/
def analyticVortexFx (ρ μ x y t : ℝ) : ℝ :=
  Real.sin x * Real.cos y * (2 * μ * Real.cos t - ρ * Real.sin t) +
    ρ * Real.cos t ^ 2 * Real.sin x * Real.cos x

/-- Definitional equality for `analyticVortexFx`. -/
lemma analyticVortexFx_def :
    analyticVortexFx = fun ρ μ x y t : ℝ ↦
      Real.sin x * Real.cos y * (2 * μ * Real.cos t - ρ * Real.sin t) +
        ρ * Real.cos t ^ 2 * Real.sin x * Real.cos x := by rfl

/-- Evaluation of `analyticVortexFx`. -/
@[simp, grind =] lemma analyticVortexFx_apply (ρ μ x y t : ℝ) :
    analyticVortexFx ρ μ x y t =
      Real.sin x * Real.cos y * (2 * μ * Real.cos t - ρ * Real.sin t) +
        ρ * Real.cos t ^ 2 * Real.sin x * Real.cos x := by rfl

/-- Vertical forcing term
$f_y(\rho, \mu, x, y, t) = \cos(x)\sin(y)(\rho\sin(t) - 2\mu\cos(t)) + \rho\cos^2(t)\sin(y)\cos(y)$
for the two-dimensional analytic vortex solution. -/
def analyticVortexFy (ρ μ x y t : ℝ) : ℝ :=
  Real.cos x * Real.sin y * (ρ * Real.sin t - 2 * μ * Real.cos t) +
    ρ * Real.cos t ^ 2 * Real.sin y * Real.cos y

/-- Definitional equality for `analyticVortexFy`. -/
lemma analyticVortexFy_def :
    analyticVortexFy = fun ρ μ x y t : ℝ ↦
      Real.cos x * Real.sin y * (ρ * Real.sin t - 2 * μ * Real.cos t) +
        ρ * Real.cos t ^ 2 * Real.sin y * Real.cos y := by rfl

/-- Evaluation of `analyticVortexFy`. -/
@[simp, grind =] lemma analyticVortexFy_apply (ρ μ x y t : ℝ) :
    analyticVortexFy ρ μ x y t =
      Real.cos x * Real.sin y * (ρ * Real.sin t - 2 * μ * Real.cos t) +
        ρ * Real.cos t ^ 2 * Real.sin y * Real.cos y := by rfl

private lemma partialX_analyticVortexU (z : ℝ × ℝ) (t : ℝ) :
    partialX (fun w ↦ analyticVortexU w.1 w.2 t) z = Real.cos z.1 * Real.cos z.2 * Real.cos t := by
  rw [partialX_apply]
  exact (((Real.hasDerivAt_sin z.1).mul_const (Real.cos z.2)).mul_const (Real.cos t)).deriv

private lemma partialY_analyticVortexU (z : ℝ × ℝ) (t : ℝ) :
    partialY (fun w ↦ analyticVortexU w.1 w.2 t) z =
      -(Real.sin z.1 * Real.sin z.2 * Real.cos t) := by
  have hd : HasDerivAt (fun y ↦ analyticVortexU z.1 y t)
      (Real.sin z.1 * (-Real.sin z.2) * Real.cos t) z.2 :=
    ((Real.hasDerivAt_cos z.2).const_mul (Real.sin z.1)).mul_const (Real.cos t)
  rw [partialY_apply, hd.deriv]; ring

private lemma partialX_analyticVortexV (z : ℝ × ℝ) (t : ℝ) :
    partialX (fun w ↦ analyticVortexV w.1 w.2 t) z = Real.sin z.1 * Real.sin z.2 * Real.cos t := by
  have hd : HasDerivAt (fun x ↦ analyticVortexV x z.2 t)
      (-(-Real.sin z.1 * Real.sin z.2 * Real.cos t)) z.1 :=
    (((Real.hasDerivAt_cos z.1).mul_const (Real.sin z.2)).mul_const (Real.cos t)).neg
  rw [partialX_apply, hd.deriv]; ring

private lemma partialY_analyticVortexV (z : ℝ × ℝ) (t : ℝ) :
    partialY (fun w ↦ analyticVortexV w.1 w.2 t) z =
      -(Real.cos z.1 * Real.cos z.2 * Real.cos t) := by
  rw [partialY_apply]
  exact ((((Real.hasDerivAt_sin z.2).const_mul (Real.cos z.1)).mul_const (Real.cos t)).neg).deriv

/-- Exact pointwise incompressibility $\partial_x u + \partial_y v = 0$ of the analytic vortex
velocity field for all $(x, y, t) \in \mathbb{R}^3$. -/
theorem div2D_analyticVortex (x y t : ℝ) :
    div2D (fun z ↦ (analyticVortexU z.1 z.2 t, analyticVortexV z.1 z.2 t)) (x, y) = 0 := by
  rw [div2D_apply, partialX_analyticVortexU, partialY_analyticVortexV]; ring

/-- Exact $x$-momentum incompressible Navier–Stokes equation for the analytic vortex solution for
all $\rho, \mu, x, y, t \in \mathbb{R}$. -/
theorem analyticVortex_x_momentum (ρ μ x y t : ℝ) :
    ρ * (deriv (fun s ↦ analyticVortexU x y s) t +
        analyticVortexU x y t * partialX (fun z ↦ analyticVortexU z.1 z.2 t) (x, y) +
        analyticVortexV x y t * partialY (fun z ↦ analyticVortexU z.1 z.2 t) (x, y)) =
      -partialX (fun z ↦ analyticVortexP z.1 z.2 t) (x, y) +
        μ * laplacian2D (fun z ↦ analyticVortexU z.1 z.2 t) (x, y) +
        analyticVortexFx ρ μ x y t := by
  have hdt : deriv (fun s ↦ analyticVortexU x y s) t =
      -(Real.sin x * Real.cos y * Real.sin t) := by
    have hd : HasDerivAt (fun s ↦ analyticVortexU x y s)
        (Real.sin x * Real.cos y * (-Real.sin t)) t :=
      (Real.hasDerivAt_cos t).const_mul (Real.sin x * Real.cos y)
    rw [hd.deriv]; ring
  have hlap : laplacian2D (fun z ↦ analyticVortexU z.1 z.2 t) (x, y) =
      -2 * Real.sin x * Real.cos y * Real.cos t := by
    have heq : (fun z : ℝ × ℝ ↦ analyticVortexU z.1 z.2 t) =
        fun w ↦ (Real.cos t * Real.sin w.1) * Real.cos w.2 :=
      funext fun w ↦ by simp only [analyticVortexU_apply]; ring
    rw [heq, laplacian2D_mul_sep (contDiff_const.mul Real.contDiff_sin)
      (Real.contDiff_cos.of_le le_top), deriv_deriv_cos]
    have hd1 : deriv (fun ξ ↦ Real.cos t * Real.sin ξ) = fun ξ ↦ Real.cos t * Real.cos ξ :=
      funext fun ξ ↦ ((Real.hasDerivAt_sin ξ).const_mul (Real.cos t)).deriv
    rw [hd1, ((Real.hasDerivAt_cos x).const_mul (Real.cos t)).deriv]; ring
  have hpx : partialX (fun z ↦ analyticVortexP z.1 z.2 t) (x, y) = 0 := by
    simp [partialX_apply, analyticVortexP_apply]
  rw [hdt, partialX_analyticVortexU, partialY_analyticVortexU, hpx, hlap,
    analyticVortexU_apply, analyticVortexV_apply, analyticVortexFx_apply]
  linear_combination ρ * Real.sin x * Real.cos x * Real.cos t ^ 2 * Real.sin_sq_add_cos_sq y

/-- Exact $y$-momentum incompressible Navier–Stokes equation for the analytic vortex solution for
all $\rho, \mu, x, y, t \in \mathbb{R}$. -/
theorem analyticVortex_y_momentum (ρ μ x y t : ℝ) :
    ρ * (deriv (fun s ↦ analyticVortexV x y s) t +
        analyticVortexU x y t * partialX (fun z ↦ analyticVortexV z.1 z.2 t) (x, y) +
        analyticVortexV x y t * partialY (fun z ↦ analyticVortexV z.1 z.2 t) (x, y)) =
      -partialY (fun z ↦ analyticVortexP z.1 z.2 t) (x, y) +
        μ * laplacian2D (fun z ↦ analyticVortexV z.1 z.2 t) (x, y) +
        analyticVortexFy ρ μ x y t := by
  have hdt : deriv (fun s ↦ analyticVortexV x y s) t = Real.cos x * Real.sin y * Real.sin t := by
    have hd : HasDerivAt (fun s ↦ analyticVortexV x y s)
        (-(Real.cos x * Real.sin y * (-Real.sin t))) t :=
      ((Real.hasDerivAt_cos t).const_mul (Real.cos x * Real.sin y)).neg
    rw [hd.deriv]; ring
  have hlap : laplacian2D (fun z ↦ analyticVortexV z.1 z.2 t) (x, y) =
      2 * Real.cos x * Real.sin y * Real.cos t := by
    have heq : (fun z : ℝ × ℝ ↦ analyticVortexV z.1 z.2 t) =
        fun w ↦ (-Real.cos t * Real.cos w.1) * Real.sin w.2 :=
      funext fun w ↦ by simp only [analyticVortexV_apply]; ring
    rw [heq, laplacian2D_mul_sep (contDiff_const.mul Real.contDiff_cos)
      (Real.contDiff_sin.of_le le_top), deriv_deriv_sin]
    have hd1 : deriv (fun ξ ↦ -Real.cos t * Real.cos ξ) = fun ξ ↦ Real.cos t * Real.sin ξ :=
      funext fun ξ ↦ by rw [((Real.hasDerivAt_cos ξ).const_mul (-Real.cos t)).deriv]; ring
    rw [hd1, ((Real.hasDerivAt_sin x).const_mul (Real.cos t)).deriv]; ring
  have hpy : partialY (fun z ↦ analyticVortexP z.1 z.2 t) (x, y) = 0 := by
    simp [partialY_apply, analyticVortexP_apply]
  rw [hdt, partialX_analyticVortexV, partialY_analyticVortexV, hpy, hlap,
    analyticVortexU_apply, analyticVortexV_apply, analyticVortexFy_apply]
  linear_combination ρ * Real.sin y * Real.cos y * Real.cos t ^ 2 * Real.sin_sq_add_cos_sq x

private def lift2D (g : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := g (x.ofLp 0, x.ofLp 1)

private def liftVec2D (u₁ u₂ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![lift2D u₁ x, lift2D u₂ x]

private lemma liftVec2D_eq_smul_single (u₁ u₂ : ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    liftVec2D u₁ u₂ x = lift2D u₁ x • EuclideanSpace.single (0 : Fin 2) 1 +
      lift2D u₂ x • EuclideanSpace.single (1 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp [liftVec2D]

private lemma contDiff_liftVec2D {n : WithTop ℕ∞} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : ContDiff ℝ n u₁) (hu₂ : ContDiff ℝ n u₂) : ContDiff ℝ n (liftVec2D u₁ u₂) := by
  have hp : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 0, x.ofLp 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  rw [funext (liftVec2D_eq_smul_single u₁ u₂)]
  exact ((hu₁.comp hp).smul contDiff_const).add ((hu₂.comp hp).smul contDiff_const)

private lemma hasFDerivAt_lift2D {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (lift2D g)
      (partialX g (x.ofLp 0, x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        partialY g (x.ofLp 0, x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let z : ℝ × ℝ := (x.ofLp 0, x.ofLp 1)
  have hfn : lift2D g = g ∘ fun y ↦ (p₀ y, p₁ y) := rfl
  rw [hfn]
  convert (hg z).hasFDerivAt.comp x (p₀.hasFDerivAt.prodMk p₁.hasFDerivAt) using 1
  apply ContinuousLinearMap.ext; intro v
  have hv : (v.ofLp 0, v.ofLp 1) =
      v.ofLp 0 • ((1 : ℝ), (0 : ℝ)) + v.ofLp 1 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, smul_eq_mul, p₀, p₁]
  change partialX g z * v.ofLp 0 + partialY g z * v.ofLp 1 = fderiv ℝ g z (v.ofLp 0, v.ofLp 1)
  rw [hv, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    ← partialX_eq_fderiv (hg z), ← partialY_eq_fderiv (hg z), smul_eq_mul, smul_eq_mul]; ring

private lemma fderiv_liftVec2D {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : Differentiable ℝ u₁) (hu₂ : Differentiable ℝ u₂) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (liftVec2D u₁ u₂) x =
      (partialX u₁ (x.ofLp 0, x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          partialY u₁ (x.ofLp 0, x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single (0 : Fin 2) 1) +
      (partialX u₂ (x.ofLp 0, x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          partialY u₂ (x.ofLp 0, x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single (1 : Fin 2) 1) := by
  rw [funext (liftVec2D_eq_smul_single u₁ u₂)]
  exact (((hasFDerivAt_lift2D hu₁ x).smul_const _).add
    ((hasFDerivAt_lift2D hu₂ x).smul_const _)).fderiv

private lemma laplacian_liftVec2D {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (liftVec2D u₁ u₂) x =
      laplacian2D u₁ (x.ofLp 0, x.ofLp 1) • EuclideanSpace.single (0 : Fin 2) 1 +
        laplacian2D u₂ (x.ofLp 0, x.ofLp 1) • EuclideanSpace.single (1 : Fin 2) 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdf : DifferentiableAt ℝ (fderiv ℝ (liftVec2D u₁ u₂)) x :=
    ((contDiff_liftVec2D hu₁ hu₂).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf, Fin.sum_univ_two]
  have hb0 : b 0 = EuclideanSpace.single (0 : Fin 2) 1 := by ext i; fin_cases i <;> simp [b]
  have hb1 : b 1 = EuclideanSpace.single (1 : Fin 2) 1 := by ext i; fin_cases i <;> simp [b]
  have hu₁d := hu₁.differentiable (by simp); have hu₂d := hu₂.differentiable (by simp)
  have hdir0 : (fun y ↦ fderiv ℝ (liftVec2D u₁ u₂) y (b 0)) =
      liftVec2D (partialX u₁) (partialX u₂) := by
    ext y; rw [hb0, fderiv_liftVec2D hu₁d hu₂d y, liftVec2D_eq_smul_single]; simp [lift2D]
  have hdir1 : (fun y ↦ fderiv ℝ (liftVec2D u₁ u₂) y (b 1)) =
      liftVec2D (partialY u₁) (partialY u₂) := by
    ext y; rw [hb1, fderiv_liftVec2D hu₁d hu₂d y, liftVec2D_eq_smul_single]; simp [lift2D]
  rw [hdir0, hdir1,
    fderiv_liftVec2D (contDiff_partialX (m := 1) hu₁).differentiable_one
      (contDiff_partialX (m := 1) hu₂).differentiable_one x,
    fderiv_liftVec2D (contDiff_partialY (m := 1) hu₁).differentiable_one
      (contDiff_partialY (m := 1) hu₂).differentiable_one x, hb0, hb1]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, laplacian2D_apply]
  norm_num; module

/-- Exact lifting of the two-dimensional analytic vortex solution `(u, v, p)` from Section 4.2.1
(`sec:avortex`) to `EuclideanSpace ℝ (Fin 2)` satisfies the canonical classical incompressible
Navier–Stokes system `TauCeti.PDE.IsClassicalNavierStokesOn` on `ℝ × ℝ²` with kinematic viscosity
$\nu = \mu / \rho$ and body force $\rho^{-1} f$ whenever $\rho \neq 0$. -/
theorem isClassicalNavierStokesOn_analyticVortex {ρ μ : ℝ} (hρ : ρ ≠ 0) :
    TauCeti.PDE.IsClassicalNavierStokesOn (μ / ρ)
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2
        ![ρ⁻¹ * analyticVortexFx ρ μ (q.2.ofLp 0) (q.2.ofLp 1) q.1,
          ρ⁻¹ * analyticVortexFy ρ μ (q.2.ofLp 0) (q.2.ofLp 1) q.1])
      Set.univ Set.univ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2
        ![analyticVortexU (q.2.ofLp 0) (q.2.ofLp 1) q.1,
          analyticVortexV (q.2.ofLp 0) (q.2.ofLp 1) q.1])
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        analyticVortexP (q.2.ofLp 0) (q.2.ofLp 1) q.1) := by
  intro t _
  let u₁ : ℝ × ℝ → ℝ := fun z ↦ analyticVortexU z.1 z.2 t
  let u₂ : ℝ × ℝ → ℝ := fun z ↦ analyticVortexV z.1 z.2 t
  have hu₁_2 : ContDiff ℝ 2 u₁ :=
    (contDiff_sin_mul_cos.mul (contDiff_const (c := Real.cos t))).of_le le_top
  have hu₂_2 : ContDiff ℝ 2 u₂ :=
    ((contDiff_cos_mul_sin.mul (contDiff_const (c := Real.cos t))).neg).of_le le_top
  have hu₁_d := hu₁_2.differentiable (by simp); have hu₂_d := hu₂_2.differentiable (by simp)
  have hslice : (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2
      ![analyticVortexU (x.ofLp 0) (x.ofLp 1) t,
        analyticVortexV (x.ofLp 0) (x.ofLp 1) t]) = liftVec2D u₁ u₂ := rfl
  refine ⟨by rw [hslice]; exact (contDiff_liftVec2D hu₁_2 hu₂_2).contDiffOn,
    ⟨by
      rw [hslice]
      exact ((contDiff_liftVec2D hu₁_2 hu₂_2).differentiable (by simp)).differentiableOn,
      fun x _ ↦ ?_⟩, differentiableOn_const (0 : ℝ), fun x _ ↦ ?_⟩
  · rw [hslice, TauCeti.PDE.pointwiseDiv_apply, fderiv_liftVec2D hu₁_d hu₂_d x,
      ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.coe_smulRight,
      ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    norm_num
    exact div2D_analyticVortex (x.ofLp 0) (x.ofLp 1) t
  · let x₀ : ℝ := x.ofLp 0; let x₁ : ℝ := x.ofLp 1
    have htime : (fun s : ℝ ↦ WithLp.toLp 2
        ![analyticVortexU x₀ x₁ s, analyticVortexV x₀ x₁ s]) =
        fun s : ℝ ↦ analyticVortexU x₀ x₁ s • EuclideanSpace.single (0 : Fin 2) 1 +
          analyticVortexV x₀ x₁ s • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext s i; fin_cases i <;> simp
    have hdu : HasDerivAt (fun s : ℝ ↦ analyticVortexU x₀ x₁ s)
        (-(Real.sin x₀ * Real.cos x₁ * Real.sin t)) t := by
      rw [analyticVortexU_def]
      convert (Real.hasDerivAt_cos t).const_mul (Real.sin x₀ * Real.cos x₁) using 1; ring
    have hdv : HasDerivAt (fun s : ℝ ↦ analyticVortexV x₀ x₁ s)
        (Real.cos x₀ * Real.sin x₁ * Real.sin t) t := by
      rw [analyticVortexV_def]
      convert ((Real.hasDerivAt_cos t).const_mul (Real.cos x₀ * Real.sin x₁)).neg using 1; ring
    have hdt_vec : HasDerivAt
        (fun s : ℝ ↦ WithLp.toLp 2 ![analyticVortexU x₀ x₁ s, analyticVortexV x₀ x₁ s])
        (deriv (fun s ↦ analyticVortexU x₀ x₁ s) t • EuclideanSpace.single (0 : Fin 2) 1 +
          deriv (fun s ↦ analyticVortexV x₀ x₁ s) t • EuclideanSpace.single (1 : Fin 2) 1) t := by
      rw [htime, hdu.deriv, hdv.deriv]
      exact (hdu.smul_const (EuclideanSpace.single (0 : Fin 2) 1)).add
        (hdv.smul_const (EuclideanSpace.single (1 : Fin 2) 1))
    refine ⟨hdt_vec.differentiableAt, ?_⟩
    rw [hdt_vec.deriv, hslice, TauCeti.PDE.directionalConvection_apply,
      fderiv_liftVec2D hu₁_d hu₂_d x, laplacian_liftVec2D hu₁_2 hu₂_2 x]
    have hgp : gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0 := by simp [gradient]
    change _ + _ - (μ / ρ) • _ +
      gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x =
      WithLp.toLp 2 ![ρ⁻¹ * analyticVortexFx ρ μ x₀ x₁ t, ρ⁻¹ * analyticVortexFy ρ μ x₀ x₁ t]
    rw [hgp, add_zero]
    have hxmom := analyticVortex_x_momentum ρ μ x₀ x₁ t
    have hymom := analyticVortex_y_momentum ρ μ x₀ x₁ t
    have hpx0 : partialX (fun z ↦ analyticVortexP z.1 z.2 t) (x₀, x₁) = 0 := by
      simp [partialX_apply, analyticVortexP_apply]
    have hpy0 : partialY (fun z ↦ analyticVortexP z.1 z.2 t) (x₀, x₁) = 0 := by
      simp [partialY_apply, analyticVortexP_apply]
    rw [hpx0] at hxmom; rw [hpy0] at hymom
    have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (liftVec2D u₁ u₂ x) = u₁ (x₀, x₁) := rfl
    have hp1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (liftVec2D u₁ u₂ x) = u₂ (x₀, x₁) := rfl
    ext i; fin_cases i
    · simp only [Fin.zero_eta, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
        add_apply, smul_apply, hp0, hp1, PiLp.single_apply,
        smul_eq_mul, Matrix.cons_val_zero, ↓reduceIte, Fin.zero_ne_one,
        mul_one, mul_zero, add_zero]
      change deriv (fun s ↦ analyticVortexU x₀ x₁ s) t +
        (partialX (fun z ↦ analyticVortexU z.1 z.2 t) (x₀, x₁) * analyticVortexU x₀ x₁ t +
          partialY (fun z ↦ analyticVortexU z.1 z.2 t) (x₀, x₁) * analyticVortexV x₀ x₁ t) -
        μ / ρ * laplacian2D (fun z ↦ analyticVortexU z.1 z.2 t) (x₀, x₁) =
        ρ⁻¹ * analyticVortexFx ρ μ x₀ x₁ t
      rw [← inv_mul_cancel_left₀ hρ (deriv (fun s ↦ analyticVortexU x₀ x₁ s) t +
        (partialX (fun z ↦ analyticVortexU z.1 z.2 t) (x₀, x₁) * analyticVortexU x₀ x₁ t +
          partialY (fun z ↦ analyticVortexU z.1 z.2 t) (x₀, x₁) * analyticVortexV x₀ x₁ t) -
        μ / ρ * laplacian2D (fun z ↦ analyticVortexU z.1 z.2 t) (x₀, x₁))]
      congr 1; field_simp [hρ]; linear_combination hxmom
    · simp only [Fin.mk_one, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
        add_apply, smul_apply, hp0, hp1, PiLp.single_apply,
        smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero,
        mul_one, mul_zero, zero_add]
      change deriv (fun s ↦ analyticVortexV x₀ x₁ s) t +
        (partialX (fun z ↦ analyticVortexV z.1 z.2 t) (x₀, x₁) * analyticVortexU x₀ x₁ t +
          partialY (fun z ↦ analyticVortexV z.1 z.2 t) (x₀, x₁) * analyticVortexV x₀ x₁ t) -
        μ / ρ * laplacian2D (fun z ↦ analyticVortexV z.1 z.2 t) (x₀, x₁) =
        ρ⁻¹ * analyticVortexFy ρ μ x₀ x₁ t
      rw [← inv_mul_cancel_left₀ hρ (deriv (fun s ↦ analyticVortexV x₀ x₁ s) t +
        (partialX (fun z ↦ analyticVortexV z.1 z.2 t) (x₀, x₁) * analyticVortexU x₀ x₁ t +
          partialY (fun z ↦ analyticVortexV z.1 z.2 t) (x₀, x₁) * analyticVortexV x₀ x₁ t) -
        μ / ρ * laplacian2D (fun z ↦ analyticVortexV z.1 z.2 t) (x₀, x₁))]
      congr 1; field_simp [hρ]; linear_combination hymom

end AnalyticVortex

end Papers.arxiv_2306_09957
