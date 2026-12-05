module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Elliptic Operators, Semigroup Equivalence, and Adjoint Boundary Formulations

This module formalizes the second-order elliptic differential operators, parabolic and coupled
forward-backward stochastic differential equation (FBSDE) ansatz relations, semigroup eigenvalue
equivalences, Fokker--Planck formal adjoint, Robin/Neumann/Dirichlet boundary operators,
$d$-dimensional Green's second identity, and repaired Robin weak formulation from Sections 2 and 3
of `arXiv:2311.09456v2`.

## Main declarations

* `Papers.arxiv_2311_09456.diffusionMatrix`: symmetric positive semidefinite diffusion
  covariance $A = \sigma \sigma^{\top}$.
* `Papers.arxiv_2311_09456.ellipticGeneratorWithMatrix`,
  `Papers.arxiv_2311_09456.ellipticGenerator`: second-order linear elliptic generator
  $\mathcal{L}u = \langle \mu, \nabla u\rangle + \frac{1}{2}\mathrm{Tr}(A \nabla \nabla^{\top} u)$,
  bridge `ellipticGeneratorWithMatrix_eq_nonDivergenceOp` to `TauCeti.PDE.nonDivergenceOp`, and
  Brownian/Langevin specializations.
* `Papers.arxiv_2311_09456.parabolicPDEOp`,
  `Papers.arxiv_2311_09456.quasilinearParabolicPDEOp`,
  `Papers.arxiv_2311_09456.fbsdeValueProcess`,
  `Papers.arxiv_2311_09456.fbsdeGradientProcess`,
  `Papers.arxiv_2311_09456.deepBSDELoss`: parabolic operator, FBSDE ansatz, and DeepBSDE
  terminal loss nonnegativity and zero characterization.
* `Papers.arxiv_2311_09456.stationary_backward_parabolic_iff_eigenvalue`,
  `Papers.arxiv_2311_09456.exp_backward_parabolic_iff_eigenvalue`: stationary and exponential
  backward-parabolic characterizations of $\mathcal{L}\Psi = \lambda \Psi$.
* `Papers.arxiv_2311_09456.potentialShorthand`,
  `Papers.arxiv_2311_09456.fokkerPlanckAdjoint`,
  `Papers.arxiv_2311_09456.conormalVector`,
  `Papers.arxiv_2311_09456.robinBoundaryOp`: potential shorthand, Fokker--Planck formal adjoint
  $\mathcal{L}^*$, conormal vector $\gamma = \frac{1}{2} A \mathbf{n}$, Robin boundary operator,
  Neumann case, and Dirichlet scaling limit.
* `Papers.arxiv_2311_09456.greenFluxVector`,
  `Papers.arxiv_2311_09456.fderivDivergence_greenFluxVector`,
  `Papers.arxiv_2311_09456.adjointBoundaryOp`,
  `Papers.arxiv_2311_09456.integral_mul_fokkerPlanckAdjoint_eq`,
  `Papers.arxiv_2311_09456.repaired_robin_weak_formulation`: exact pointwise Green--Lagrange
  divergence identity, coadjoint boundary operator, $d$-dimensional Green's second identity on
  `MeasureTheory.GaussGreenBundle` (instantiated on Euclidean balls), and the repaired Robin weak
  identity.
* `Papers.arxiv_2311_09456.erratum_eq321_boundary_sign_counterexample`,
  `Papers.arxiv_2311_09456.erratum_eq321_variable_diffusion_bc_counterexample`: explicit
  counterexamples on $B(0, 1) \subset \mathbb{R}^3$.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Section 2, eqs. (2.1)--(2.3) -- `diffusionMatrix`,
  `ellipticGeneratorWithMatrix`, `ellipticGenerator`, `parabolicPDEOp`,
  `quasilinearParabolicPDEOp`.
* Section 2, eqs. (2.6), (2.11) -- `fbsdeValueProcess`,
  `fbsdeGradientProcess`, `deepBSDELoss`.
* Section 2, eqs. (2.12)--(2.15) --
  `stationary_backward_parabolic_iff_eigenvalue`, `exp_backward_parabolic_iff_eigenvalue`.
* Section 3, eqs. (3.1)--(3.6), (3.7)--(3.8) --
  `potentialShorthand`, `fokkerPlanckAdjoint`, `conormalVector`, `robinBoundaryOp`,
  `tendsto_dirichlet_limit_of_robinBoundaryOp`.
* Section 3, eqs. (3.21)--(3.22) -- `greenFluxVector`, `adjointBoundaryOp`,
  `integral_mul_fokkerPlanckAdjoint_eq`, `repaired_robin_weak_formulation`, and the two
  erratum counterexamples.

## Formalization Notes

In `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`), Section 3, eqs. (3.21)--(3.22) contain two
related discrepancies in the weak formulation for test functions $\phi \in C^2_{\partial D}$:
1. Even for constant identity diffusion $A = I_3$, zero drift $\mu = 0$, and $c = 0$ on
   $B(0, 1) \subset \mathbb{R}^3$, eq. (3.21) writes $+\int_{\partial D} \phi (g - c u)\,ds_x$
   on the right-hand side instead of $-\int_{\partial D} \phi (g - c u)\,ds_x$.
2. For variable diffusion $A(x)$, the formal adjoint boundary condition in eq. (3.21) replaces
   $\gamma$ by $\gamma' = \gamma - \alpha$ inside
   $\gamma' \cdot \nabla\phi - \mu^{\top}\mathbf{n}\phi = 0$, omitting the zeroth-order
   normal-divergence term $\frac{1}{2} \sum_{i,j} n_i \partial_j a_{ij}\,\phi$ present in the
   exact coadjoint boundary operator `adjointBoundaryOp`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric PaperLib.MeasureTheory Set
  Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2311_09456

/-! ### Section 1: Diffusion Covariance Matrix and Second-Order Elliptic Generator -/

section EllipticGenerator

variable {d : ℕ}

section DiffusionMatrixDefs
variable (σ : Matrix (Fin d) (Fin d) ℝ)

/-- Diffusion covariance matrix $A = \sigma \sigma^{\top}$ for $\sigma$ of size $d \times d$. -/
def diffusionMatrix : Matrix (Fin d) (Fin d) ℝ := σ * σᵀ

/-- Definitional unfolding of `diffusionMatrix`. -/
theorem diffusionMatrix_def : diffusionMatrix σ = σ * σᵀ := rfl

/-- Entrywise evaluation of `diffusionMatrix`. -/
@[simp, grind =]
theorem diffusionMatrix_apply (i j : Fin d) :
    diffusionMatrix σ i j = ∑ k : Fin d, σ i k * σ j k := by
  simp [diffusionMatrix, Matrix.mul_apply, Matrix.transpose_apply]

/-- The diffusion covariance matrix $\sigma \sigma^{\top}$ is symmetric. -/
theorem isSymm_diffusionMatrix : (diffusionMatrix σ).IsSymm := by ext i j; simp [mul_comm]

/-- The diffusion covariance matrix $\sigma \sigma^{\top}$ is positive semidefinite. -/
theorem posSemidef_diffusionMatrix : (diffusionMatrix σ).PosSemidef := by
  simpa [diffusionMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose σ

/-- Quadratic form of the diffusion covariance matrix:
$v^{\top} (\sigma \sigma^{\top} v) = \sum_{k} (\sigma^{\top} v)_k^2$. -/
theorem dotProduct_diffusionMatrix_mulVec (v : Fin d → ℝ) :
    v ⬝ᵥ (diffusionMatrix σ *ᵥ v) = ∑ k : Fin d, (σᵀ *ᵥ v) k ^ 2 := by
  rw [diffusionMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp [dotProduct, sq]

/-- Nonnegativity of the quadratic form $v^{\top} (\sigma \sigma^{\top} v) \ge 0$. -/
theorem dotProduct_diffusionMatrix_mulVec_nonneg (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ (diffusionMatrix σ *ᵥ v) := by
  rw [dotProduct_diffusionMatrix_mulVec]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end DiffusionMatrixDefs

/-- The diffusion covariance matrix of $\sigma = I_d$ is $I_d$. -/
@[simp]
theorem diffusionMatrix_one : diffusionMatrix (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [diffusionMatrix]

section GenDefs
variable (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Second-order linear elliptic generator on $\mathbb{R}^d$ parametrized by drift $\mu$ and
matrix field $A$:
$\mathcal{L}_{A, \mu} u(x) = \langle \mu(x), \nabla u(x) \rangle + \frac{1}{2} \sum_{i,j}
A(x)_{ij} \partial_i \partial_j u(x)$. -/
def ellipticGeneratorWithMatrix (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪μ x, gradient u x⟫_ℝ + (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
    A x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Function-level unfolding of `ellipticGeneratorWithMatrix`. -/
theorem ellipticGeneratorWithMatrix_def : ellipticGeneratorWithMatrix μ A u = fun x ↦
    ⟪μ x, gradient u x⟫_ℝ + (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, A x i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Pointwise evaluation of `ellipticGeneratorWithMatrix`. -/
@[simp, grind =]
theorem ellipticGeneratorWithMatrix_apply (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGeneratorWithMatrix μ A u x = ⟪μ x, gradient u x⟫_ℝ + (1 / 2 : ℝ) *
      ∑ i : Fin d, ∑ j : Fin d, A x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Second-order linear elliptic generator parametrized by drift $\mu$ and volatility $\sigma$:
$\mathcal{L} u = \mathcal{L}_{\sigma \sigma^{\top}, \mu} u$. -/
def ellipticGenerator (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ellipticGeneratorWithMatrix μ (fun y ↦ diffusionMatrix (σ y)) u x

/-- Function-level unfolding of `ellipticGenerator`. -/
theorem ellipticGenerator_def : ellipticGenerator μ σ u =
    ellipticGeneratorWithMatrix μ (fun y ↦ diffusionMatrix (σ y)) u := rfl

/-- Pointwise evaluation of `ellipticGenerator`. -/
@[simp, grind =]
theorem ellipticGenerator_apply (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGenerator μ σ u x =
      ellipticGeneratorWithMatrix μ (fun y ↦ diffusionMatrix (σ y)) u x := rfl

end GenDefs

private lemma gradient_eq_zero_const (k : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ k) x = 0 := by
  rw [gradient, fderiv_const_apply]; simp

private lemma fderiv_fderiv_const (k : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ fun _ : EuclideanSpace ℝ (Fin d) ↦ k) x = 0 := by
  rw [show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ k) = fun _ ↦ 0 from
    funext fun _ ↦ fderiv_const_apply k, fderiv_const_apply]

private lemma inner_gradient_eq_fderiv (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (v x : EuclideanSpace ℝ (Fin d)) : ⟪v, gradient u x⟫_ℝ = fderiv ℝ u x v := by
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

private lemma gradient_single_eq_fderiv (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient u x i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_eq_fderiv, real_inner_comm, EuclideanSpace.inner_single_right]; simp

section GenAPI
variable (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- Evaluating `ellipticGeneratorWithMatrix` on the zero function gives `0`. -/
theorem ellipticGeneratorWithMatrix_zero (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGeneratorWithMatrix μ A 0 x = 0 := by
  rw [ellipticGeneratorWithMatrix_apply, show (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 0
    from rfl, gradient_eq_zero_const 0 x, fderiv_fderiv_const 0 x]; simp

/-- Evaluating `ellipticGenerator` on the zero function gives `0`. -/
theorem ellipticGenerator_zero (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGenerator μ σ 0 x = 0 := ellipticGeneratorWithMatrix_zero μ _ x

/-- Evaluating `ellipticGeneratorWithMatrix` on a constant function gives `0`. -/
theorem ellipticGeneratorWithMatrix_const (k : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGeneratorWithMatrix μ A (fun _ ↦ k) x = 0 := by
  rw [ellipticGeneratorWithMatrix_apply, gradient_eq_zero_const, fderiv_fderiv_const]; simp

/-- Evaluating `ellipticGenerator` on a constant function gives `0`. -/
theorem ellipticGenerator_const (k : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGenerator μ σ (fun _ ↦ k) x = 0 := ellipticGeneratorWithMatrix_const μ _ k x

/-- Exact identification of `ellipticGeneratorWithMatrix` with `TauCeti.PDE.nonDivergenceOp` for
principal matrix $\frac{1}{2} A$, drift $\mu$, and zero potential. -/
theorem ellipticGeneratorWithMatrix_eq_nonDivergenceOp
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGeneratorWithMatrix μ A u x =
      TauCeti.PDE.nonDivergenceOp (fun y ↦ (1 / 2 : ℝ) • A y) μ 0 u x := by
  rw [ellipticGeneratorWithMatrix_apply, TauCeti.PDE.nonDivergenceOp_apply,
    inner_gradient_eq_fderiv]
  simp only [Pi.zero_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, mul_assoc,
    ← Finset.mul_sum]; ring

/-- Negation equivariance of `ellipticGeneratorWithMatrix`. -/
theorem ellipticGeneratorWithMatrix_neg (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGeneratorWithMatrix μ A (-u) x = -ellipticGeneratorWithMatrix μ A u x := by
  rw [ellipticGeneratorWithMatrix_eq_nonDivergenceOp,
    ellipticGeneratorWithMatrix_eq_nonDivergenceOp, TauCeti.PDE.nonDivergenceOp_neg]

/-- Negation equivariance of `ellipticGenerator`. -/
theorem ellipticGenerator_neg (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGenerator μ σ (-u) x = -ellipticGenerator μ σ u x :=
  ellipticGeneratorWithMatrix_neg μ _ u x

/-- Pointwise additivity of `ellipticGeneratorWithMatrix` for `C²` functions at `x`. -/
theorem ellipticGeneratorWithMatrix_add {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) :
    ellipticGeneratorWithMatrix μ A (u + w) x =
      ellipticGeneratorWithMatrix μ A u x + ellipticGeneratorWithMatrix μ A w x := by
  simp_rw [ellipticGeneratorWithMatrix_eq_nonDivergenceOp]
  exact TauCeti.PDE.nonDivergenceOp_add _ _ _ hu hw

/-- Pointwise additivity of `ellipticGenerator` for `C²` functions at `x`. -/
theorem ellipticGenerator_add {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) :
    ellipticGenerator μ σ (u + w) x = ellipticGenerator μ σ u x + ellipticGenerator μ σ w x :=
  ellipticGeneratorWithMatrix_add μ _ hu hw

/-- Pointwise scalar homogeneity of `ellipticGeneratorWithMatrix`. -/
theorem ellipticGeneratorWithMatrix_smul (r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGeneratorWithMatrix μ A (r • u) x = r * ellipticGeneratorWithMatrix μ A u x := by
  simp_rw [ellipticGeneratorWithMatrix_eq_nonDivergenceOp]
  exact TauCeti.PDE.nonDivergenceOp_smul _ _ _ r u x

/-- Pointwise scalar homogeneity of `ellipticGenerator`. -/
theorem ellipticGenerator_smul (r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGenerator μ σ (r • u) x = r * ellipticGenerator μ σ u x :=
  ellipticGeneratorWithMatrix_smul μ _ r u x

/-- Pointwise subtractivity of `ellipticGeneratorWithMatrix` for `C²` functions at `x`. -/
theorem ellipticGeneratorWithMatrix_sub {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) :
    ellipticGeneratorWithMatrix μ A (u - w) x =
      ellipticGeneratorWithMatrix μ A u x - ellipticGeneratorWithMatrix μ A w x := by
  simp_rw [ellipticGeneratorWithMatrix_eq_nonDivergenceOp]
  exact TauCeti.PDE.nonDivergenceOp_sub _ _ _ hu hw

/-- Pointwise subtractivity of `ellipticGenerator` for `C²` functions at `x`. -/
theorem ellipticGenerator_sub {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) :
    ellipticGenerator μ σ (u - w) x = ellipticGenerator μ σ u x - ellipticGenerator μ σ w x :=
  ellipticGeneratorWithMatrix_sub μ _ hu hw

end GenAPI

/-- Brownian specialization: for $\mu = 0$ and $\sigma = I_d$,
$\mathcal{L} u = \frac{1}{2} \Delta u$. -/
theorem ellipticGenerator_zero_one_eq_half_laplacian
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGenerator (fun _ ↦ 0) (fun _ ↦ 1) u x = (1 / 2 : ℝ) * Δ u x := by
  rw [ellipticGenerator_apply, ellipticGeneratorWithMatrix_apply]
  have hlap := TauCeti.PDE.nonDivergenceOp_one_zero_zero_eq_laplacian u x
  rw [TauCeti.PDE.nonDivergenceOp_apply] at hlap
  simp only [inner_zero_left, zero_add, diffusionMatrix_one, Pi.zero_apply, map_zero, zero_mul,
    add_zero] at hlap ⊢
  rw [← hlap]

/-- Langevin / Fokker--Planck drift specialization: for $\mu = \frac{1}{2} \nabla W$ and
$\sigma = I_d$, $\mathcal{L} u = \frac{1}{2} \Delta u + \frac{1}{2} \langle \nabla W, \nabla u
\rangle$. -/
theorem ellipticGenerator_half_gradient_one
    (W u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGenerator (fun y ↦ (1 / 2 : ℝ) • gradient W y) (fun _ ↦ 1) u x =
      (1 / 2 : ℝ) * Δ u x + (1 / 2 : ℝ) * ⟪gradient W x, gradient u x⟫_ℝ := by
  have h0 := ellipticGenerator_zero_one_eq_half_laplacian u x
  rw [ellipticGenerator_apply, ellipticGeneratorWithMatrix_apply] at h0 ⊢
  simp only [inner_zero_left, zero_add, diffusionMatrix_one] at h0
  rw [diffusionMatrix_one, h0, real_inner_smul_left]; ring

end EllipticGenerator

/-! ### Section 2: Parabolic PDE, Coupled FBSDE Ansatz, and Semigroup Equivalence -/

section ParabolicAndFBSDE

variable {d : ℕ}

section ParabolicDefs
variable (μ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Linear time-dependent backward parabolic PDE operator $(\partial_t + \mathcal{L}) u(t, x)$. -/
def parabolicPDEOp (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ u s x) t + ellipticGenerator (μ t) (σ t) (u t) x

/-- Function-level unfolding of `parabolicPDEOp`. -/
theorem parabolicPDEOp_def : parabolicPDEOp μ σ u =
    fun t x ↦ deriv (fun s ↦ u s x) t + ellipticGenerator (μ t) (σ t) (u t) x := rfl

/-- Pointwise evaluation of `parabolicPDEOp`. -/
@[simp, grind =]
theorem parabolicPDEOp_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : parabolicPDEOp μ σ u t x =
    deriv (fun s ↦ u s x) t + ellipticGenerator (μ t) (σ t) (u t) x := rfl

end ParabolicDefs

section QuasilinearDefs
variable
  (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Quasilinear backward parabolic PDE operator with state- and gradient-dependent drift
$\mu(t, x, u, \nabla u)$ and volatility $\sigma(t, x, u, \nabla u)$. -/
def quasilinearParabolicPDEOp (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  parabolicPDEOp (fun s y ↦ μ s y (u s y) (gradient (u s) y))
    (fun s y ↦ σ s y (u s y) (gradient (u s) y)) u t x

/-- Function-level unfolding of `quasilinearParabolicPDEOp`. -/
theorem quasilinearParabolicPDEOp_def : quasilinearParabolicPDEOp μ σ u = fun t x ↦ parabolicPDEOp
    (fun s y ↦ μ s y (u s y) (gradient (u s) y))
    (fun s y ↦ σ s y (u s y) (gradient (u s) y)) u t x := rfl

/-- Pointwise evaluation of `quasilinearParabolicPDEOp`. -/
@[simp, grind =]
theorem quasilinearParabolicPDEOp_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quasilinearParabolicPDEOp μ σ u t x =
      parabolicPDEOp (fun s y ↦ μ s y (u s y) (gradient (u s) y))
        (fun s y ↦ σ s y (u s y) (gradient (u s) y)) u t x := rfl

end QuasilinearDefs

section FBSDEDefs
variable {Ω : Type*} (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))

/-- Coupled FBSDE value process $Y_t(\omega) = u(t, X_t(\omega))$. -/
def fbsdeValueProcess (t : ℝ) (ω₀ : Ω) : ℝ := u t (X t ω₀)

/-- Function-level unfolding of `fbsdeValueProcess`. -/
theorem fbsdeValueProcess_def : fbsdeValueProcess u X = fun t ω₀ ↦ u t (X t ω₀) := rfl

/-- Pointwise evaluation of `fbsdeValueProcess`. -/
@[simp, grind =]
theorem fbsdeValueProcess_apply (t : ℝ) (ω₀ : Ω) :
    fbsdeValueProcess u X t ω₀ = u t (X t ω₀) := rfl

/-- Coupled FBSDE gradient process $Z_t(\omega) = \nabla u(t, X_t(\omega))$. -/
def fbsdeGradientProcess (t : ℝ) (ω₀ : Ω) : EuclideanSpace ℝ (Fin d) := gradient (u t) (X t ω₀)

/-- Function-level unfolding of `fbsdeGradientProcess`. -/
theorem fbsdeGradientProcess_def :
    fbsdeGradientProcess u X = fun t ω₀ ↦ gradient (u t) (X t ω₀) := rfl

/-- Pointwise evaluation of `fbsdeGradientProcess`. -/
@[simp, grind =]
theorem fbsdeGradientProcess_apply (t : ℝ) (ω₀ : Ω) :
    fbsdeGradientProcess u X t ω₀ = gradient (u t) (X t ω₀) := rfl

end FBSDEDefs

/-- Along a trajectory $(X_t, Y_t, Z_t)$ satisfying $Y_t = u(t, X_t)$ and $Z_t = \nabla u(t, X_t)$,
the quasilinear parabolic PDE residual evaluates directly in terms of $(Y_t, Z_t)$. -/
theorem quasilinearParabolicPDE_along_fbsde_ansatz {Ω : Type*}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ϕ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (Y : ℝ → Ω → ℝ) (Z : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (hY : ∀ t ω₀, Y t ω₀ = u t (X t ω₀)) (hZ : ∀ t ω₀, Z t ω₀ = gradient (u t) (X t ω₀))
    (hpde : ∀ t x, quasilinearParabolicPDEOp μ σ u t x = ϕ t x (u t x) (gradient (u t) x))
    (t : ℝ) (ω₀ : Ω) :
    deriv (fun s ↦ u s (X t ω₀)) t + ⟪μ t (X t ω₀) (Y t ω₀) (Z t ω₀), Z t ω₀⟫_ℝ +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        diffusionMatrix (σ t (X t ω₀) (Y t ω₀) (Z t ω₀)) i j * fderiv ℝ (fderiv ℝ (u t))
          (X t ω₀) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      ϕ t (X t ω₀) (Y t ω₀) (Z t ω₀) := by
  have h := hpde t (X t ω₀)
  rw [quasilinearParabolicPDEOp_apply, parabolicPDEOp_apply, ellipticGenerator_apply,
    ellipticGeneratorWithMatrix_apply] at h
  simpa [hY t ω₀, hZ t ω₀, add_assoc] using h

/-- If $u(T, \cdot) = g$, then `fbsdeValueProcess u X T ω₀ = g (X T ω₀)`. -/
theorem fbsdeValueProcess_terminal_eq {Ω : Type*} (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hterm : ∀ x, u T x = g x) (ω₀ : Ω) :
    fbsdeValueProcess u X T ω₀ = g (X T ω₀) := hterm (X T ω₀)

section LossDefs
variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
  (Y_N : Ω → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (X_T : Ω → EuclideanSpace ℝ (Fin d))

/-- DeepBSDE terminal loss $\mathbb{E}[\|Y_N - g(X_T)\|^2]$ with respect to $\mathbb{P}$. -/
def deepBSDELoss : ℝ := ∫ ω₀, ‖Y_N ω₀ - g (X_T ω₀)‖ ^ 2 ∂ℙ

/-- Definitional unfolding of `deepBSDELoss`. -/
theorem deepBSDELoss_def : deepBSDELoss ℙ Y_N g X_T = ∫ ω₀, ‖Y_N ω₀ - g (X_T ω₀)‖ ^ 2 ∂ℙ := rfl

/-- The DeepBSDE terminal loss is always nonnegative. -/
theorem deepBSDELoss_nonneg : 0 ≤ deepBSDELoss ℙ Y_N g X_T := integral_nonneg fun _ ↦ sq_nonneg _

/-- Under integrability of the squared terminal residual, `deepBSDELoss` vanishes if and only if
$Y_N = g(X_T)$ almost surely. -/
theorem deepBSDELoss_eq_zero_iff (hint : Integrable (fun ω₀ ↦ ‖Y_N ω₀ - g (X_T ω₀)‖ ^ 2) ℙ) :
    deepBSDELoss ℙ Y_N g X_T = 0 ↔ Y_N =ᵐ[ℙ] (fun ω₀ ↦ g (X_T ω₀)) := by
  rw [deepBSDELoss_def, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  refine ⟨fun h ↦ h.mono fun ω₀ hω ↦ ?_, fun h ↦ h.mono fun ω₀ hω ↦ ?_⟩
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  · simp [hω]

end LossDefs

/-- When $u(T, \cdot) = g$, `fbsdeValueProcess u X T` achieves zero DeepBSDE terminal loss. -/
theorem deepBSDELoss_eq_zero_of_terminal_ansatz {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℝ) (hterm : ∀ x, u T x = g x) :
    deepBSDELoss ℙ (fbsdeValueProcess u X T) g (X T) = 0 := by
  simp [deepBSDELoss, fbsdeValueProcess, hterm]

section SemigroupEquiv
variable (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (lam T t : ℝ)

/-- Stationary backward parabolic equivalence: for time-independent $(\mu, \sigma)$, the
stationary profile $u(t, x) = \Psi(x)$ solves $\partial_t u + \mathcal{L} u - \lambda u = 0$ with
$u(T, x) = \Psi(x)$ if and only if $\mathcal{L}\Psi(x) = \lambda \Psi(x)$. -/
theorem stationary_backward_parabolic_iff_eigenvalue (x : EuclideanSpace ℝ (Fin d)) :
    parabolicPDEOp (fun _ ↦ μ) (fun _ ↦ σ) (fun _ ↦ Ψ) t x - lam * Ψ x = 0 ∧
      (fun _ : ℝ ↦ Ψ) T x = Ψ x ↔ ellipticGenerator μ σ Ψ x = lam * Ψ x := by
  simp [parabolicPDEOp, deriv_const, sub_eq_zero]

/-- Global stationary backward parabolic equivalence across all $(t, x)$. -/
theorem stationary_backward_parabolic_forall_iff_eigenvalue :
    ((∀ t x, parabolicPDEOp (fun _ ↦ μ) (fun _ ↦ σ) (fun _ ↦ Ψ) t x - lam * Ψ x = 0) ∧
      ∀ x, (fun _ : ℝ ↦ Ψ) T x = Ψ x) ↔ ∀ x, ellipticGenerator μ σ Ψ x = lam * Ψ x := by
  refine ⟨fun ⟨h, _⟩ x ↦ (stationary_backward_parabolic_iff_eigenvalue μ σ Ψ lam T 0 x).mp
    ⟨h 0 x, rfl⟩, fun h ↦ ⟨fun t x ↦
    ((stationary_backward_parabolic_iff_eigenvalue μ σ Ψ lam T t x).mpr (h x)).1, fun _ ↦ rfl⟩⟩

private lemma deriv_exp_mul_sub_mul (val : ℝ) :
    deriv (fun s ↦ Real.exp (lam * (T - s)) * val) t =
      Real.exp (lam * (T - t)) * (-lam) * val := by
  have h1 : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := (hasDerivAt_id t).const_sub T
  have h2 : HasDerivAt (fun s : ℝ ↦ lam * (T - s)) (-lam) t :=
    (h1.const_mul lam).congr_deriv (mul_neg_one lam)
  exact (h2.exp.mul_const val).deriv

/-- Exponential backward-parabolic equivalence: for time-independent $(\mu, \sigma)$,
$w(t, x) = e^{\lambda(T - t)} \Psi(x)$ satisfies $\partial_t w + \mathcal{L} w = 0$ and
$w(T, x) = \Psi(x)$ if and only if $\mathcal{L}\Psi(x) = \lambda \Psi(x)$. -/
theorem exp_backward_parabolic_iff_eigenvalue (x : EuclideanSpace ℝ (Fin d)) :
    let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ Real.exp (lam * (T - s)) * Ψ y
    parabolicPDEOp (fun _ ↦ μ) (fun _ ↦ σ) w t x = 0 ∧ w T x = Ψ x ↔
      ellipticGenerator μ σ Ψ x = lam * Ψ x := by
  intro w
  have hterm : w T x = Ψ x := by simp [w]
  rw [parabolicPDEOp_apply, deriv_exp_mul_sub_mul, show w t = Real.exp (lam * (T - t)) • Ψ from rfl,
    ellipticGenerator_smul, show Real.exp (lam * (T - t)) * (-lam) * Ψ x +
      Real.exp (lam * (T - t)) * ellipticGenerator μ σ Ψ x =
      Real.exp (lam * (T - t)) * (ellipticGenerator μ σ Ψ x - lam * Ψ x) by ring,
    mul_eq_zero, or_iff_right (Real.exp_pos _).ne', sub_eq_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hterm⟩⟩

/-- Negated-exponent backward-parabolic equivalence: $w_-(t, x) = e^{-\lambda(T - t)} \Psi(x)$
satisfies $\partial_t w_- + \mathcal{L} w_- = 0$ and $w_-(T, x) = \Psi(x)$ if and only if
$\mathcal{L}\Psi(x) = -\lambda \Psi(x)$. -/
theorem exp_neg_backward_parabolic_iff_neg_eigenvalue (x : EuclideanSpace ℝ (Fin d)) :
    let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ Real.exp (-lam * (T - s)) * Ψ y
    parabolicPDEOp (fun _ ↦ μ) (fun _ ↦ σ) w t x = 0 ∧ w T x = Ψ x ↔
      ellipticGenerator μ σ Ψ x = -lam * Ψ x :=
  exp_backward_parabolic_iff_eigenvalue μ σ Ψ (-lam) T t x

/-- Forward-parabolic semigroup equivalence: $w_-(t, x) = e^{-\lambda(T - t)} \Psi(x)$
satisfies $\partial_t w_- - \mathcal{L} w_- = 0$ and $w_-(T, x) = \Psi(x)$ if and only if
$\mathcal{L}\Psi(x) = \lambda \Psi(x)$. -/
theorem exp_neg_forward_parabolic_iff_eigenvalue (x : EuclideanSpace ℝ (Fin d)) :
    let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ Real.exp (-lam * (T - s)) * Ψ y
    deriv (fun s ↦ w s x) t - ellipticGenerator μ σ (w t) x = 0 ∧ w T x = Ψ x ↔
      ellipticGenerator μ σ Ψ x = lam * Ψ x := by
  intro w
  have hterm : w T x = Ψ x := by simp [w]
  rw [show (fun s ↦ w s x) = fun s ↦ Real.exp (-lam * (T - s)) * Ψ x from rfl,
    deriv_exp_mul_sub_mul, show w t = Real.exp (-lam * (T - t)) • Ψ from rfl,
    ellipticGenerator_smul, show Real.exp (-lam * (T - t)) * (- -lam) * Ψ x -
      Real.exp (-lam * (T - t)) * ellipticGenerator μ σ Ψ x =
      Real.exp (-lam * (T - t)) * (lam * Ψ x - ellipticGenerator μ σ Ψ x) by ring,
    mul_eq_zero, or_iff_right (Real.exp_pos _).ne', sub_eq_zero, eq_comm]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hterm⟩⟩

end SemigroupEquiv

end ParabolicAndFBSDE

/-! ### Section 3: PDE Shorthand, Fokker--Planck Adjoint, and Robin Boundary Operators -/

section AdjointAndRobin

variable {d : ℕ}

section PotentialShorthand
variable (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (u : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Pointwise shorthand $v(x) = V(x, u(x), \nabla u(x))$ for the lower-order term. -/
def potentialShorthand (x : EuclideanSpace ℝ (Fin d)) : ℝ := V x (u x) (gradient u x)

/-- Function-level unfolding of `potentialShorthand`. -/
theorem potentialShorthand_def :
    potentialShorthand V u = fun x ↦ V x (u x) (gradient u x) := rfl

/-- Pointwise evaluation of `potentialShorthand`. -/
@[simp, grind =]
theorem potentialShorthand_apply (x : EuclideanSpace ℝ (Fin d)) :
    potentialShorthand V u x = V x (u x) (gradient u x) := rfl

end PotentialShorthand

section PDEShorthandEquiv
variable (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Equivalence between $\mathcal{L}_{A,\mu} u + V(x, u, \nabla u) = f(x, u)$ and
$\mathcal{L}_{A,\mu} u = f(x, u) - v(x)$. -/
theorem ellipticWithMatrixPDE_add_potential_iff_sub (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGeneratorWithMatrix μ A u x + V x (u x) (gradient u x) = f x (u x) ↔
      ellipticGeneratorWithMatrix μ A u x = f x (u x) - potentialShorthand V u x := by
  rw [potentialShorthand_apply, eq_sub_iff_add_eq]

/-- Equivalence between $\mathcal{L} u + V(x, u, \nabla u) = f(x, u)$ and
$\mathcal{L} u = f(x, u) - v(x)$. -/
theorem ellipticPDE_add_potential_iff_sub (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x) ↔
      ellipticGenerator μ σ u x = f x (u x) - potentialShorthand V u x :=
  ellipticWithMatrixPDE_add_potential_iff_sub μ _ V f u x

/-- Eigenvalue specialization $f(x, u) = \lambda u$ of the elliptic PDE shorthand equivalence. -/
theorem ellipticPDE_eigenvalue_iff (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticGenerator μ σ u x + V x (u x) (gradient u x) = lam * u x ↔
      ellipticGenerator μ σ u x = lam * u x - potentialShorthand V u x :=
  ellipticPDE_add_potential_iff_sub μ σ V (fun _ r ↦ lam * r) u x

end PDEShorthandEquiv

section FokkerPlanckDefs
variable (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- Fokker--Planck formal $L^2$-adjoint operator
$\mathcal{L}^* \phi(x) = \frac{1}{2} \sum_{i,j} \partial_j \partial_i (a_{ij} \phi)(x) -
\mathrm{div}(\phi \mu)(x)$. -/
def fokkerPlanckAdjoint (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, fderiv ℝ (fderiv ℝ (fun y ↦ A y i j * φ y)) x
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) -
    fderivDivergence (fun y ↦ φ y • μ y) x

/-- Function-level unfolding of `fokkerPlanckAdjoint`. -/
theorem fokkerPlanckAdjoint_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fokkerPlanckAdjoint μ A φ = fun x ↦ (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (fderiv ℝ (fun y ↦ A y i j * φ y)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1)) - fderivDivergence (fun y ↦ φ y • μ y) x := rfl

/-- Pointwise evaluation of `fokkerPlanckAdjoint`. -/
@[simp, grind =]
theorem fokkerPlanckAdjoint_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : fokkerPlanckAdjoint μ A φ x = (1 / 2 : ℝ) * (∑ i : Fin d,
    ∑ j : Fin d, fderiv ℝ (fderiv ℝ (fun y ↦ A y i j * φ y)) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1)) - fderivDivergence (fun y ↦ φ y • μ y) x := rfl

/-- Evaluating `fokkerPlanckAdjoint` on the zero test function gives `0`. -/
theorem fokkerPlanckAdjoint_zero (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckAdjoint μ A 0 x = 0 := by
  have h1 : (fun y ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ) y • μ y) = 0 := by ext y i; simp
  have hf0 : fderivDivergence (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
    rw [fderivDivergence_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) y j) = fun _ ↦ 0 from rfl, fderiv_const_apply]; simp
  rw [fokkerPlanckAdjoint_apply, h1, hf0, sub_zero]; simp

end FokkerPlanckDefs

/-- Constant-identity specialization: for $\mu = 0$ and $A = I_d$,
$\mathcal{L}^* \phi = \frac{1}{2} \Delta \phi$. -/
theorem fokkerPlanckAdjoint_zero_one_eq_half_laplacian
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckAdjoint (fun _ ↦ 0) (fun _ ↦ 1) φ x = (1 / 2 : ℝ) * Δ φ x := by
  have hdiv : fderivDivergence (fun y ↦ φ y • (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by
    rw [fderivDivergence_apply]; simp [fderiv_const_apply]
  have hsum : (∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (fderiv ℝ (fun y ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i j * φ y)) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) =
      ∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have h0 : (fun y : EuclideanSpace ℝ (Fin d) ↦
          (1 : Matrix (Fin d) (Fin d) ℝ) i j * φ y) = fun _ ↦ 0 := by
        ext y; simp [hji.symm]
      rw [h0, fderiv_fderiv_const]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hlap := TauCeti.PDE.nonDivergenceOp_one_zero_zero_eq_laplacian φ x
  rw [TauCeti.PDE.nonDivergenceOp_apply] at hlap
  have hlap_diag : ∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = Δ φ x := by
    simp only [Pi.zero_apply, map_zero, zero_mul, add_zero] at hlap
    rw [← hlap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [fokkerPlanckAdjoint_apply, hdiv, sub_zero, hsum, hlap_diag]

section ConormalAndRobin
variable (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Conormal vector field $\gamma(x) = \frac{1}{2} A(x) \mathbf{n}(x)$. -/
def conormalVector (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((1 / 2 : ℝ) • (A x *ᵥ WithLp.ofLp (n x)))

/-- Function-level unfolding of `conormalVector`. -/
theorem conormalVector_def :
    conormalVector A n = fun x ↦ WithLp.toLp 2 ((1 / 2 : ℝ) • (A x *ᵥ WithLp.ofLp (n x))) := rfl

/-- Coordinatewise evaluation of `conormalVector`. -/
@[simp, grind =]
theorem conormalVector_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    conormalVector A n x i = (1 / 2 : ℝ) * ∑ j : Fin d, A x i j * n x j := by
  simp [conormalVector, Matrix.mulVec, dotProduct]

/-- For $A = I_d$, `conormalVector` is $\frac{1}{2} \mathbf{n}$. -/
@[simp]
theorem conormalVector_one (x : EuclideanSpace ℝ (Fin d)) :
    conormalVector (fun _ ↦ 1) n x = (1 / 2 : ℝ) • n x := by
  ext i; simp [conormalVector_apply, Matrix.one_apply]

section RobinDefs
variable (c u : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Robin boundary operator $\Gamma(u)(x) = \langle \gamma(x), \nabla u(x) \rangle + c(x) u(x)$. -/
def robinBoundaryOp (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪conormalVector A n x, gradient u x⟫_ℝ + c x * u x

/-- Function-level unfolding of `robinBoundaryOp`. -/
theorem robinBoundaryOp_def :
    robinBoundaryOp A n c u = fun x ↦ ⟪conormalVector A n x, gradient u x⟫_ℝ + c x * u x := rfl

/-- Pointwise evaluation of `robinBoundaryOp`. -/
@[simp, grind =]
theorem robinBoundaryOp_apply (x : EuclideanSpace ℝ (Fin d)) :
    robinBoundaryOp A n c u x = ⟪conormalVector A n x, gradient u x⟫_ℝ + c x * u x := rfl

end RobinDefs

/-- Neumann specialization $c = 0$: $\Gamma(u)(x) = \langle \gamma(x), \nabla u(x) \rangle$. -/
theorem robinBoundaryOp_zero_c (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    robinBoundaryOp A n 0 u x = ⟪conormalVector A n x, gradient u x⟫_ℝ := by simp [robinBoundaryOp]

/-- Dirichlet scaling limit of the Robin boundary operator for fixed $u$:
$\lim_{N \to \infty} N^{-1} (\langle \gamma(x), \nabla u(x) \rangle + N u(x)) = u(x)$. -/
theorem tendsto_inv_mul_robinBoundaryOp (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * robinBoundaryOp A n (fun _ ↦ (N : ℝ)) u x)
      atTop (𝓝 (u x)) := by
  have hev : (fun N : ℕ ↦ (N : ℝ)⁻¹ * robinBoundaryOp A n (fun _ ↦ (N : ℝ)) u x) =ᶠ[atTop]
      fun N : ℕ ↦ (N : ℝ)⁻¹ * ⟪conormalVector A n x, gradient u x⟫_ℝ + u x := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [robinBoundaryOp_apply, mul_add, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  refine Tendsto.congr' hev.symm ?_
  simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
    ⟪conormalVector A n x, gradient u x⟫_ℝ).add tendsto_const_nhds

/-- Dirichlet scaling limit of Robin solutions: if $u_N$ satisfies
$\langle \gamma(x), \nabla u_N(x)\rangle + N u_N(x) = N g(x)$ with uniformly bounded conormal
derivatives $|\langle \gamma(x), \nabla u_N(x) \rangle| \le C$, then $u_N(x) \to g(x)$. -/
theorem tendsto_dirichlet_limit_of_robinBoundaryOp (u_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hbc : ∀ N : ℕ, robinBoundaryOp A n (fun _ ↦ (N : ℝ)) (u_seq N) x = (N : ℝ) * g x)
    (hbd : ∀ N : ℕ, |⟪conormalVector A n x, gradient (u_seq N) x⟫_ℝ| ≤ C) :
    Tendsto (fun N : ℕ ↦ u_seq N x) atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((max C 0) / ε)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN0_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hN)
  have hNeq : (N : ℝ) * (u_seq N x - g x) = -⟪conormalVector A n x, gradient (u_seq N) x⟫_ℝ := by
    have h := hbc N; rw [robinBoundaryOp_apply] at h; linarith
  rw [Real.dist_eq, show u_seq N x - g x = (N : ℝ)⁻¹ * (-⟪conormalVector A n x,
      gradient (u_seq N) x⟫_ℝ) by
    rw [← hNeq, ← mul_assoc, inv_mul_cancel₀ hN0_pos.ne', one_mul],
    abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hN0_pos)]
  have hdiv : (N : ℝ)⁻¹ * max C 0 < ε := (inv_mul_lt_iff₀ hN0_pos).mpr <| (div_lt_iff₀ hε).mp <|
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
  exact (mul_le_mul_of_nonneg_left ((hbd N).trans (le_max_left C 0))
    (inv_nonneg.mpr hN0_pos.le)).trans_lt hdiv

end ConormalAndRobin

end AdjointAndRobin

/-! ### Section 4: Green's Second Identity, Repaired Robin Weak Form, and Counterexamples -/

section GreenAndWeakFormulation

variable {d : ℕ}

section FluxAndPointwise
variable (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- Green flux vector field connecting $\phi \mathcal{L} u - u \mathcal{L}^* \phi$ to its
boundary pairing. -/
def greenFluxVector (u φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ (1 / 2 : ℝ) * φ x *
    (∑ j : Fin d, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1)) - (1 / 2 : ℝ) * u x *
      (∑ j : Fin d, fderiv ℝ (fun y ↦ A y i j * φ y) x (EuclideanSpace.single j 1)) +
    μ x i * u x * φ x

/-- Function-level unfolding of `greenFluxVector`. -/
theorem greenFluxVector_def (u φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    greenFluxVector μ A u φ = fun x ↦ WithLp.toLp 2 fun i : Fin d ↦ (1 / 2 : ℝ) * φ x *
      (∑ j : Fin d, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1)) - (1 / 2 : ℝ) * u x *
        (∑ j : Fin d, fderiv ℝ (fun y ↦ A y i j * φ y) x (EuclideanSpace.single j 1)) +
      μ x i * u x * φ x := rfl

/-- Coordinatewise evaluation of `greenFluxVector`. -/
@[simp, grind =]
theorem greenFluxVector_apply (u φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : greenFluxVector μ A u φ x i =
    (1 / 2 : ℝ) * φ x * (∑ j : Fin d, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1)) -
      (1 / 2 : ℝ) * u x * (∑ j : Fin d, fderiv ℝ (fun y ↦ A y i j * φ y) x
        (EuclideanSpace.single j 1)) + μ x i * u x * φ x := rfl

private lemma greenFlux_pointwise_alg {d : ℕ} (a : Fin d → Fin d → ℝ)
    (da : Fin d → Fin d → Fin d → ℝ) (ha : ∀ i j, a j i = a i j)
    (hda : ∀ i j k, da j i k = da i j k) (u0 φ0 : ℝ) (du dφ μ0 dμ : Fin d → ℝ)
    (d2u d2B : Fin d → Fin d → ℝ) :
    (∑ i : Fin d, ((1 / 2 : ℝ) * dφ i * (∑ j, a i j * du j) +
      (1 / 2 : ℝ) * φ0 * (∑ j, (a i j * d2u i j + du j * da i j i)) -
      (1 / 2 : ℝ) * du i * (∑ j, (a i j * dφ j + φ0 * da i j j)) -
      (1 / 2 : ℝ) * u0 * (∑ j, d2B i j) + φ0 * u0 * dμ i + φ0 * μ0 i * du i +
      u0 * μ0 i * dφ i)) =
    φ0 * (∑ i, μ0 i * du i + (1 / 2 : ℝ) * ∑ i, ∑ j, a i j * d2u i j) -
      u0 * ((1 / 2 : ℝ) * ∑ i, ∑ j, d2B i j - ∑ i, (φ0 * dμ i + μ0 i * dφ i)) := by
  have h1 : (∑ i, ∑ j, (1 / 2 : ℝ) * dφ i * (a i j * du j)) =
      ∑ i, ∑ j, (1 / 2 : ℝ) * du i * (a i j * dφ j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [ha i j]; ring
  have h2 : (∑ i, ∑ j, (1 / 2 : ℝ) * φ0 * (du j * da i j i)) =
      ∑ i, ∑ j, (1 / 2 : ℝ) * du i * (φ0 * da i j j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hda i j j]; ring
  have h3 : (∑ i, ∑ j, (1 / 2 : ℝ) * φ0 * (a i j * d2u i j)) =
      ∑ i, ∑ j, φ0 * ((1 / 2 : ℝ) * (a i j * d2u i j)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : (∑ i, ∑ j, (1 / 2 : ℝ) * u0 * d2B i j) = ∑ i, ∑ j, u0 * ((1 / 2 : ℝ) * d2B i j) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h5 : (∑ i, φ0 * u0 * dμ i) = ∑ i, u0 * (φ0 * dμ i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h6 : (∑ i, φ0 * μ0 i * du i) = ∑ i, φ0 * (μ0 i * du i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h7 : (∑ i, u0 * μ0 i * dφ i) = ∑ i, u0 * (μ0 i * dφ i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  linarith [h1, h2, h3, h4, h5, h6, h7]

/-- Exact pointwise Green--Lagrange divergence identity: when $A$ is symmetric near $x$,
$u, \phi, A$ are $C^2$ at $x$, and $\mu$ is differentiable at $x$,
$\mathrm{div}(\mathrm{greenFluxVector}\,\mu\,A\,u\,\phi)(x) =
\phi(x) \mathcal{L}_{A, \mu} u(x) - u(x) \mathcal{L}^* \phi(x)$. -/
theorem fderivDivergence_greenFluxVector (u φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x)
    (hA : ∀ i j : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i j) x)
    (hA_symm : ∀ᶠ y in 𝓝 x, (A y).IsSymm) (hμ : DifferentiableAt ℝ μ x) :
    fderivDivergence (greenFluxVector μ A u φ) x =
      φ x * ellipticGeneratorWithMatrix μ A u x - u x * fokkerPlanckAdjoint μ A φ x := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k 1
  have hu_diff := hu.differentiableAt two_ne_zero
  have hφ_diff := hφ.differentiableAt two_ne_zero
  have hA_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x :=
    fun i j ↦ (hA i j).differentiableAt two_ne_zero
  have hu_fd := (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hB_cd : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ A y i j * φ y) x := fun i j ↦ (hA i j).mul hφ
  have hB_fd : ∀ i j, DifferentiableAt ℝ (fderiv ℝ (fun y ↦ A y i j * φ y)) x :=
    fun i j ↦ ((hB_cd i j).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hμ_i : ∀ i, DifferentiableAt ℝ (fun y ↦ μ y i) x := fun i ↦ by
    rw [show (fun y ↦ μ y i) = (EuclideanSpace.proj i) ∘ μ from rfl]
    exact (EuclideanSpace.proj i).differentiableAt.comp x hμ
  have hterm1 : ∀ i, HasFDerivAt
      (fun y ↦ (1 / 2 : ℝ) * φ y * (∑ j : Fin d, A y i j * fderiv ℝ u y (e j)))
      (((1 / 2 : ℝ) • fderiv ℝ φ x).smulRight (∑ j : Fin d, A x i j * fderiv ℝ u x (e j)) +
        ((1 / 2 : ℝ) * φ x) • ∑ j : Fin d,
          (A x i j • (ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ u) x) +
            fderiv ℝ u x (e j) • fderiv ℝ (fun y ↦ A y i j) x)) x := fun i ↦
    ((hφ_diff.hasFDerivAt.const_mul (1 / 2 : ℝ)).fun_mul (HasFDerivAt.fun_sum fun j _ ↦
      (hA_diff i j).hasFDerivAt.fun_mul
        ((ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hu_fd.hasFDerivAt))).congr_fderiv
      (by ext v; simp [smul_smul]; ring)
  have hterm2 : ∀ i, HasFDerivAt
      (fun y ↦ (1 / 2 : ℝ) * u y * (∑ j : Fin d, fderiv ℝ (fun z ↦ A z i j * φ z) y (e j)))
      (((1 / 2 : ℝ) • fderiv ℝ u x).smulRight
          (∑ j : Fin d, fderiv ℝ (fun z ↦ A z i j * φ z) x (e j)) +
        ((1 / 2 : ℝ) * u x) • ∑ j : Fin d, (ContinuousLinearMap.apply ℝ ℝ (e j)).comp
          (fderiv ℝ (fderiv ℝ (fun z ↦ A z i j * φ z)) x)) x := fun i ↦
    ((hu_diff.hasFDerivAt.const_mul (1 / 2 : ℝ)).fun_mul (HasFDerivAt.fun_sum fun j _ ↦
      (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x
        (hB_fd i j).hasFDerivAt)).congr_fderiv (by ext v; simp [smul_smul]; ring)
  have hterm3 : ∀ i, HasFDerivAt (fun y ↦ μ y i * u y * φ y)
      ((φ x * u x) • fderiv ℝ (fun y ↦ μ y i) x + (φ x * μ x i) • fderiv ℝ u x +
        (u x * μ x i) • fderiv ℝ φ x) x := fun i ↦
    (((hμ_i i).hasFDerivAt.fun_mul hu_diff.hasFDerivAt).fun_mul
      hφ_diff.hasFDerivAt).congr_fderiv (by ext v; simp; ring)
  have hcomp_i : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ greenFluxVector μ A u φ y i) x (e i) =
        (1 / 2 : ℝ) * fderiv ℝ φ x (e i) * (∑ j, A x i j * fderiv ℝ u x (e j)) +
        (1 / 2 : ℝ) * φ x * (∑ j, (A x i j * fderiv ℝ (fderiv ℝ u) x (e i) (e j) +
          fderiv ℝ u x (e j) * fderiv ℝ (fun y ↦ A y i j) x (e i))) -
        (1 / 2 : ℝ) * fderiv ℝ u x (e i) *
          (∑ j, (A x i j * fderiv ℝ φ x (e j) + φ x * fderiv ℝ (fun y ↦ A y i j) x (e j))) -
        (1 / 2 : ℝ) * u x *
          (∑ j, fderiv ℝ (fderiv ℝ (fun z ↦ A z i j * φ z)) x (e j) (e i)) +
        φ x * u x * fderiv ℝ (fun y ↦ μ y i) x (e i) +
        φ x * μ x i * fderiv ℝ u x (e i) + u x * μ x i * fderiv ℝ φ x (e i) := fun i ↦ by
    rw [show (fun y ↦ greenFluxVector μ A u φ y i) =
        fun y ↦ ((1 / 2 : ℝ) * φ y * (∑ j, A y i j * fderiv ℝ u y (e j)) -
          (1 / 2 : ℝ) * u y * (∑ j, fderiv ℝ (fun z ↦ A z i j * φ z) y (e j))) +
          μ y i * u y * φ y from rfl, (((hterm1 i).fun_sub (hterm2 i)).fun_add (hterm3 i)).fderiv]
    have hB_fst : ∀ j, fderiv ℝ (fun z ↦ A z i j * φ z) x (e j) =
        A x i j * fderiv ℝ φ x (e j) + φ x * fderiv ℝ (fun y ↦ A y i j) x (e j) := fun j ↦ by
      rw [fderiv_fun_mul (hA_diff i j) hφ_diff]
      simp only [add_apply, smul_apply, smul_eq_mul]
    have hB_snd : ∀ j, fderiv ℝ (fderiv ℝ (fun z ↦ A z i j * φ z)) x (e i) (e j) =
        fderiv ℝ (fderiv ℝ (fun z ↦ A z i j * φ z)) x (e j) (e i) :=
      fun j ↦ ((hB_cd i j).isSymmSndFDerivAt (by simp)).eq (e i) (e j)
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul, hB_fst, hB_snd]
    ring
  have hA_symm_x : ∀ i j, A x j i = A x i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hA_symm.self_of_nhds
  have hA_deriv_symm : ∀ i j,
      fderiv ℝ (fun y ↦ A y j i) x = fderiv ℝ (fun y ↦ A y i j) x := fun i j ↦
    Filter.EventuallyEq.fderiv_eq <| hA_symm.mono fun y hy ↦ by
      simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hy
  have hdiv_μ : fderivDivergence (fun y ↦ φ y • μ y) x =
      ∑ i : Fin d, (φ x * fderiv ℝ (fun y ↦ μ y i) x (e i) + μ x i * fderiv ℝ φ x (e i)) := by
    rw [fderivDivergence_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ (φ y • μ y) i) = fun y ↦ φ y * μ y i from rfl,
      fderiv_fun_mul hφ_diff (hμ_i i)]
    simp only [add_apply, smul_apply, smul_eq_mul]; dsimp only [e]
  have hinner_μ : ⟪μ x, gradient u x⟫_ℝ = ∑ i : Fin d, μ x i * fderiv ℝ u x (e i) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, gradient_single_eq_fderiv, mul_comm]
  rw [fderivDivergence_apply, ellipticGeneratorWithMatrix_apply, fokkerPlanckAdjoint_apply,
    hdiv_μ, hinner_μ, Finset.sum_congr rfl fun i _ ↦ hcomp_i i]
  exact greenFlux_pointwise_alg (fun i j ↦ A x i j)
    (fun i j k ↦ fderiv ℝ (fun y ↦ A y i j) x (e k)) hA_symm_x
    (fun i j k ↦ congrArg (fun L ↦ L (e k)) (hA_deriv_symm i j)) (u x) (φ x)
    (fun i ↦ fderiv ℝ u x (e i)) (fun i ↦ fderiv ℝ φ x (e i)) (fun i ↦ μ x i)
    (fun i ↦ fderiv ℝ (fun y ↦ μ y i) x (e i))
    (fun i j ↦ fderiv ℝ (fderiv ℝ u) x (e i) (e j))
    (fun i j ↦ fderiv ℝ (fderiv ℝ (fun z ↦ A z i j * φ z)) x (e j) (e i))

/-- Exact coadjoint boundary operator $B^* \phi$ appearing in Green's second identity:
$B^* \phi(x) = \langle \gamma(x), \nabla \phi(x) \rangle +
(\frac{1}{2} \sum_{i,j} n_i(x) \partial_j a_{ij}(x) - \langle \mu(x), \mathbf{n}(x) \rangle)
\phi(x)$. -/
def adjointBoundaryOp (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪conormalVector A n x, gradient φ x⟫_ℝ + ((1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
    n x i * fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single j 1)) - ⟪μ x, n x⟫_ℝ) * φ x

/-- Function-level unfolding of `adjointBoundaryOp`. -/
theorem adjointBoundaryOp_def (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    adjointBoundaryOp μ A n φ = fun x ↦ ⟪conormalVector A n x, gradient φ x⟫_ℝ +
      ((1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        n x i * fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single j 1)) - ⟪μ x, n x⟫_ℝ) *
      φ x := rfl

/-- Pointwise evaluation of `adjointBoundaryOp`. -/
@[simp, grind =]
theorem adjointBoundaryOp_apply (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointBoundaryOp μ A n φ x = ⟪conormalVector A n x, gradient φ x⟫_ℝ +
      ((1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        n x i * fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single j 1)) - ⟪μ x, n x⟫_ℝ) *
      φ x := rfl

end FluxAndPointwise

/-- Specialization of `adjointBoundaryOp` for $\mu = 0$ and $A = I_d$. -/
theorem adjointBoundaryOp_zero_one (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointBoundaryOp (fun _ ↦ 0) (fun _ ↦ 1) n φ x = (1 / 2 : ℝ) * ⟪n x, gradient φ x⟫_ℝ := by
  simp [adjointBoundaryOp_apply, conormalVector_one, fderiv_const_apply]

private lemma greenFlux_boundary_alg {d : ℕ} (a : Fin d → Fin d → ℝ)
    (da : Fin d → Fin d → Fin d → ℝ) (u0 φ0 : ℝ) (n0 du dφ μ0 : Fin d → ℝ) :
    (∑ i : Fin d, n0 i * ((1 / 2 : ℝ) * φ0 * (∑ j, a i j * du j) -
      (1 / 2 : ℝ) * u0 * (∑ j, (a i j * dφ j + φ0 * da i j j)) + μ0 i * u0 * φ0)) =
    φ0 * ((1 / 2 : ℝ) * ∑ i, ∑ j, n0 i * (a i j * du j)) -
      u0 * ((1 / 2 : ℝ) * ∑ i, ∑ j, n0 i * (a i j * dφ j) +
        ((1 / 2 : ℝ) * (∑ i, ∑ j, n0 i * da i j j) - ∑ i, n0 i * μ0 i) * φ0) := by
  simp only [mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ show n0 i * ((1 / 2 : ℝ) *
      φ0 * (a i j * du j)) = φ0 * ((1 / 2 : ℝ) * (n0 i * (a i j * du j))) by ring,
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ show n0 i * ((1 / 2 : ℝ) *
      u0 * (a i j * dφ j)) = u0 * ((1 / 2 : ℝ) * (n0 i * (a i j * dφ j))) by ring,
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ show n0 i * ((1 / 2 : ℝ) *
      u0 * (φ0 * da i j j)) = u0 * ((1 / 2 : ℝ) * (n0 i * da i j j) * φ0) by ring,
    Finset.sum_congr rfl fun i _ ↦ show n0 i * (μ0 i * u0 * φ0) = u0 * (n0 i * μ0 i * φ0) by ring]
  ring

/-- Pointwise boundary flux pairing identity for symmetric $A(x)$:
$\langle \mathrm{greenFluxVector}\,\mu\,A\,u\,\phi(x), \mathbf{n}(x)\rangle =
\phi(x) \langle \gamma(x), \nabla u(x)\rangle - u(x) B^* \phi(x)$. -/
theorem inner_greenFluxVector_eq
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u φ : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hA_symm : (A x).IsSymm) (hA_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (hφ_diff : DifferentiableAt ℝ φ x) :
    ⟪greenFluxVector μ A u φ x, n x⟫_ℝ =
      φ x * ⟪conormalVector A n x, gradient u x⟫_ℝ - u x * adjointBoundaryOp μ A n φ x := by
  have hA_symm_x : ∀ i j, A x j i = A x i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hA_symm
  have hB_fst : ∀ i j, fderiv ℝ (fun y ↦ A y i j * φ y) x (EuclideanSpace.single j 1) =
      A x i j * fderiv ℝ φ x (EuclideanSpace.single j 1) +
        φ x * fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single j 1) := fun i j ↦ by
    rw [fderiv_fun_mul (hA_diff i j) hφ_diff]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hcon : ∀ w : EuclideanSpace ℝ (Fin d) → ℝ, ⟪conormalVector A n x, gradient w x⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        n x i * (A x i j * fderiv ℝ w x (EuclideanSpace.single j 1)) := fun w ↦ by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, conormalVector_apply, gradient_single_eq_fderiv,
      Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hA_symm_x i j]; ring
  have hμ_inner : ⟪μ x, n x⟫_ℝ = ∑ i : Fin d, n x i * μ x i := by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial]
  have hflux_i : ∀ i : Fin d, ⟪greenFluxVector μ A u φ x i, n x i⟫_ℝ =
      n x i * ((1 / 2 : ℝ) * φ x * (∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1)) -
        (1 / 2 : ℝ) * u x * (∑ j, (A x i j * fderiv ℝ φ x (EuclideanSpace.single j 1) +
          φ x * fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single j 1))) +
        μ x i * u x * φ x) := fun i ↦ by
    rw [RCLike.inner_apply, conj_trivial, greenFluxVector_apply,
      Finset.sum_congr rfl fun j _ ↦ hB_fst i j]
  rw [adjointBoundaryOp_apply, hcon u, hcon φ, hμ_inner, PiLp.inner_apply,
    Finset.sum_congr rfl fun i _ ↦ hflux_i i]
  exact greenFlux_boundary_alg (fun i j ↦ A x i j)
    (fun i j k ↦ fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single k 1)) (u x) (φ x)
    (fun i ↦ n x i) (fun i ↦ fderiv ℝ u x (EuclideanSpace.single i 1))
    (fun i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1)) (fun i ↦ μ x i)

private lemma contDiffOn_fderiv_single_apply {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 2 g W) (v : EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ g y v) W :=
  (hg.fderiv_of_isOpen hW (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const

private lemma contDiffOn_greenFluxVector
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u φ : EuclideanSpace ℝ (Fin d) → ℝ) {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    (hu : ContDiffOn ℝ 2 u W) (hφ : ContDiffOn ℝ 2 φ W)
    (hA : ∀ i j : Fin d, ContDiffOn ℝ 2 (fun y ↦ A y i j) W) (hμ : ContDiffOn ℝ 1 μ W) :
    ∀ i : Fin d, ContDiffOn ℝ 1 (fun y ↦ greenFluxVector μ A u φ y i) W := fun i ↦ by
  have hu1 := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hφ1 := hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  refine ContDiffOn.add (ContDiffOn.sub ?_ ?_) ?_
  · exact (contDiffOn_const.mul hφ1).mul (ContDiffOn.sum fun j _ ↦
      ((hA i j).of_le (by norm_num)).mul (contDiffOn_fderiv_single_apply hW hu _))
  · exact (contDiffOn_const.mul hu1).mul (ContDiffOn.sum fun j _ ↦
      contDiffOn_fderiv_single_apply hW ((hA i j).mul hφ) _)
  · exact (((EuclideanSpace.proj i).contDiff.comp_contDiffOn hμ).mul hu1).mul hφ1

private lemma integral_fderivDivergence_eq_boundary_of_contDiffOn
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hW : IsOpen W) (hΩW : closure Ω ⊆ W) {G : GaussGreenBundle d}
    (hG : IsGaussGreenBoundaryDomain Ω G) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, ContDiffOn ℝ 1 (fun y ↦ F y i) W) :
    ∫ y in Ω, fderivDivergence F y =
      ∫ y in frontier Ω, ⟪F y, G.outwardNormal y⟫_ℝ ∂G.boundaryMeasure := by
  have hdiv := integral_sum_fderiv_single_eq_boundary_integral_of_contDiffOn
    (V := ℝ) hΩm hΩb hW hΩW hG hF
  have h1 : (fun y ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ F y j) y (EuclideanSpace.single j 1)) =
      fderivDivergence F := by ext y; rw [fderivDivergence_apply]
  have h2 : (fun y ↦ ∑ j : Fin d, G.outwardNormal y j • F y j) =
      fun y ↦ ⟪F y, G.outwardNormal y⟫_ℝ := by
    ext y; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, smul_eq_mul, mul_comm]
  rw [h1, h2] at hdiv; exact hdiv.2.2

private lemma continuousOn_ellipticGeneratorWithMatrix
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    (hu : ContDiffOn ℝ 2 u W) (hA : ∀ i j : Fin d, ContDiffOn ℝ 2 (fun y ↦ A y i j) W)
    (hμ : ContDiffOn ℝ 1 μ W) :
    ContinuousOn (ellipticGeneratorWithMatrix μ A u) W := by
  rw [ellipticGeneratorWithMatrix_def]
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) W :=
    hu.fderiv_of_isOpen hW (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hgrad : ContinuousOn (gradient u) W :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      hu1.continuousOn
  refine (hμ.continuousOn.inner hgrad).add (continuousOn_const.mul
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_))
  exact (hA i j).continuousOn.mul
    (((hu1.fderiv_of_isOpen hW (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.clm_apply
      continuousOn_const).clm_apply continuousOn_const)

private lemma continuousOn_fokkerPlanckAdjoint
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 2 φ W) (hA : ∀ i j : Fin d, ContDiffOn ℝ 2 (fun y ↦ A y i j) W)
    (hμ : ContDiffOn ℝ 1 μ W) :
    ContinuousOn (fokkerPlanckAdjoint μ A φ) W := by
  rw [fokkerPlanckAdjoint_def]
  have h1 : ContinuousOn (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (fderiv ℝ (fun y ↦ A y i j * φ y)) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) W := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦ ?_)
    have hB2 := (((hA i j).mul hφ |>.fderiv_of_isOpen hW
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_of_isOpen hW
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    exact (hB2.clm_apply continuousOn_const).clm_apply continuousOn_const
  have h2 : ContinuousOn (fderivDivergence (fun y ↦ φ y • μ y)) W := by
    rw [fderivDivergence_def]; refine continuousOn_finsetSum _ fun j _ ↦ ?_
    have hφμ := (hφ.of_le (by norm_num)).mul ((EuclideanSpace.proj j).contDiff.comp_contDiffOn hμ)
    exact (hφμ.fderiv_of_isOpen hW
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.clm_apply continuousOn_const
  exact h1.sub h2

/-- **Green's Second Identity on a Gauss--Green domain** (local $C^2(W)$ version for an open
neighborhood $W \supseteq \overline{D}$):
$\int_D \phi \mathcal{L}_{A, \mu} u - \int_D u \mathcal{L}^* \phi =
\int_{\partial D} (\phi \langle \gamma, \nabla u \rangle - u B^* \phi) \, d\sigma$. -/
theorem integral_mul_fokkerPlanckAdjoint_eq_of_contDiffOn
    {G : GaussGreenBundle d} (hG : IsGaussGreenBoundaryDomain G.interiorSet G)
    (hGm : MeasurableSet G.interiorSet) (hGb : Bornology.IsBounded G.interiorSet)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hGW : closure G.interiorSet ⊆ W)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiffOn ℝ 2 u W) (hφ : ContDiffOn ℝ 2 φ W)
    (hA : ∀ i j : Fin d, ContDiffOn ℝ 2 (fun y ↦ A y i j) W)
    (hA_symm : ∀ y ∈ W, (A y).IsSymm) (hμ : ContDiffOn ℝ 1 μ W) :
    (∫ x in G.interiorSet, φ x * ellipticGeneratorWithMatrix μ A u x ∂G.interiorMeasure) -
        (∫ x in G.interiorSet, u x * fokkerPlanckAdjoint μ A φ x ∂G.interiorMeasure) =
      ∫ x in G.boundarySet,
        (φ x * ⟪conormalVector A G.outwardNormal x, gradient u x⟫_ℝ -
          u x * adjointBoundaryOp μ A G.outwardNormal φ x) ∂G.boundaryMeasure := by
  have hG' := isGaussGreenBoundaryDomain_iff.mp hG
  have hdiv := integral_fderivDivergence_eq_boundary_of_contDiffOn hGm hGb hW hGW hG
    (contDiffOn_greenFluxVector μ A u φ hW hu hφ hA hμ)
  have hvol_congr : EqOn (fderivDivergence (greenFluxVector μ A u φ))
      (fun x ↦ φ x * ellipticGeneratorWithMatrix μ A u x - u x * fokkerPlanckAdjoint μ A φ x)
      G.interiorSet := fun x hx ↦ by
    have hnh := hW.mem_nhds (hGW (subset_closure hx))
    exact fderivDivergence_greenFluxVector μ A u φ (hu.contDiffAt hnh) (hφ.contDiffAt hnh)
      (fun i j ↦ (hA i j).contDiffAt hnh) (eventually_of_mem hnh hA_symm)
      ((hμ.contDiffAt hnh).differentiableAt one_ne_zero)
  have hbd_congr : EqOn (fun x ↦ ⟪greenFluxVector μ A u φ x, G.outwardNormal x⟫_ℝ)
      (fun x ↦ φ x * ⟪conormalVector A G.outwardNormal x, gradient u x⟫_ℝ -
        u x * adjointBoundaryOp μ A G.outwardNormal φ x) (frontier G.interiorSet) := fun x hx ↦ by
    have hxW := hGW (frontier_subset_closure hx); have hnh := hW.mem_nhds hxW
    exact inner_greenFluxVector_eq μ A G.outwardNormal u φ (hA_symm x hxW)
      (fun i j ↦ ((hA i j).contDiffAt hnh).differentiableAt two_ne_zero)
      ((hφ.contDiffAt hnh).differentiableAt two_ne_zero)
  have h_int1 : IntegrableOn (fun x ↦ φ x * ellipticGeneratorWithMatrix μ A u x)
      G.interiorSet volume :=
    ((hφ.continuousOn.mul (continuousOn_ellipticGeneratorWithMatrix μ A u hW hu hA hμ)).mono
      hGW).integrableOn_compact (μ := volume) hGb.isCompact_closure |>.mono_set subset_closure
  have h_int2 : IntegrableOn (fun x ↦ u x * fokkerPlanckAdjoint μ A φ x) G.interiorSet volume :=
    ((hu.continuousOn.mul (continuousOn_fokkerPlanckAdjoint μ A φ hW hφ hA hμ)).mono
      hGW).integrableOn_compact (μ := volume) hGb.isCompact_closure |>.mono_set subset_closure
  rw [hG'.2.1, hG'.2.2.1, ← integral_sub h_int1 h_int2, ← setIntegral_congr_fun hGm hvol_congr,
    hdiv, setIntegral_congr_fun isClosed_frontier.measurableSet hbd_congr]

/-- **Green's Second Identity on a Gauss--Green domain** (global $C^2$ version). -/
theorem integral_mul_fokkerPlanckAdjoint_eq {G : GaussGreenBundle d}
    (hG : IsGaussGreenBoundaryDomain G.interiorSet G) (hGm : MeasurableSet G.interiorSet)
    (hGb : Bornology.IsBounded G.interiorSet)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u φ : EuclideanSpace ℝ (Fin d) → ℝ) (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hA : ∀ i j : Fin d, ContDiff ℝ 2 (fun y ↦ A y i j)) (hA_symm : ∀ y, (A y).IsSymm)
    (hμ : ContDiff ℝ 1 μ) :
    (∫ x in G.interiorSet, φ x * ellipticGeneratorWithMatrix μ A u x ∂G.interiorMeasure) -
        (∫ x in G.interiorSet, u x * fokkerPlanckAdjoint μ A φ x ∂G.interiorMeasure) =
      ∫ x in G.boundarySet, (φ x * ⟪conormalVector A G.outwardNormal x, gradient u x⟫_ℝ -
        u x * adjointBoundaryOp μ A G.outwardNormal φ x) ∂G.boundaryMeasure :=
  integral_mul_fokkerPlanckAdjoint_eq_of_contDiffOn hG hGm hGb isOpen_univ (subset_univ _) μ A u φ
    hu.contDiffOn hφ.contDiffOn (fun i j ↦ (hA i j).contDiffOn) (fun y _ ↦ hA_symm y) hμ.contDiffOn

/-- **Repaired Robin Weak Identity** (local $C^2(W)$ version for open $W \supseteq \overline{D}$):
if $\mathcal{L}_{A,\mu} u + V(x, u, \nabla u) = f(x, u)$ on $D$,
$\langle \gamma, \nabla u\rangle + c u = g$ on $\partial D$, and $B^* \phi = 0$ on $\partial D$,
then $\int_D u \mathcal{L}^* \phi = \int_D (f(x, u) - v(x)) \phi - \int_{\partial D} \phi (g - c
u) \, d\sigma$. -/
theorem repaired_robin_weak_formulation_of_contDiffOn {G : GaussGreenBundle d}
    (hG : IsGaussGreenBoundaryDomain G.interiorSet G) (hGm : MeasurableSet G.interiorSet)
    (hGb : Bornology.IsBounded G.interiorSet) {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsOpen W) (hGW : closure G.interiorSet ⊆ W)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (c g u φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiffOn ℝ 2 u W) (hφ : ContDiffOn ℝ 2 φ W)
    (hA : ∀ i j : Fin d, ContDiffOn ℝ 2 (fun y ↦ A y i j) W) (hA_symm : ∀ y ∈ W, (A y).IsSymm)
    (hμ : ContDiffOn ℝ 1 μ W) (hpde : ∀ x ∈ G.interiorSet,
      ellipticGeneratorWithMatrix μ A u x + V x (u x) (gradient u x) = f x (u x))
    (hrobin : ∀ x ∈ G.boundarySet, robinBoundaryOp A G.outwardNormal c u x = g x)
    (hadj : ∀ x ∈ G.boundarySet, adjointBoundaryOp μ A G.outwardNormal φ x = 0) :
    ∫ x in G.interiorSet, u x * fokkerPlanckAdjoint μ A φ x ∂G.interiorMeasure =
      (∫ x in G.interiorSet, (f x (u x) - potentialShorthand V u x) * φ x ∂G.interiorMeasure) -
        ∫ x in G.boundarySet, φ x * (g x - c x * u x) ∂G.boundaryMeasure := by
  have hG' := isGaussGreenBoundaryDomain_iff.mp hG
  have hgreen := integral_mul_fokkerPlanckAdjoint_eq_of_contDiffOn hG hGm hGb hW hGW μ A u φ
    hu hφ hA hA_symm hμ
  have hvol_eq : EqOn (fun x ↦ φ x * ellipticGeneratorWithMatrix μ A u x)
      (fun x ↦ (f x (u x) - potentialShorthand V u x) * φ x) G.interiorSet := fun x hx ↦ by
    dsimp only; rw [(ellipticWithMatrixPDE_add_potential_iff_sub μ A V f u x).mp (hpde x hx),
      mul_comm]
  have hbd_eq : EqOn (fun x ↦ φ x * ⟪conormalVector A G.outwardNormal x, gradient u x⟫_ℝ -
      u x * adjointBoundaryOp μ A G.outwardNormal φ x)
      (fun x ↦ φ x * (g x - c x * u x)) G.boundarySet := fun x hx ↦ by
    dsimp only; have hr := hrobin x hx; rw [robinBoundaryOp_apply] at hr
    rw [show ⟪conormalVector A G.outwardNormal x, gradient u x⟫_ℝ = g x - c x * u x by linarith,
      hadj x hx, mul_zero, sub_zero]
  rw [hG'.2.2.1, setIntegral_congr_fun hGm hvol_eq, ← hG'.2.2.1, hG'.2.1,
    setIntegral_congr_fun isClosed_frontier.measurableSet (hG'.2.1 ▸ hbd_eq), ← hG'.2.1] at hgreen
  linarith

/-- **Repaired Robin Weak Identity** (global $C^2$ version). -/
theorem repaired_robin_weak_formulation {G : GaussGreenBundle d}
    (hG : IsGaussGreenBoundaryDomain G.interiorSet G) (hGm : MeasurableSet G.interiorSet)
    (hGb : Bornology.IsBounded G.interiorSet)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (c g u φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hA : ∀ i j : Fin d, ContDiff ℝ 2 (fun y ↦ A y i j)) (hA_symm : ∀ y, (A y).IsSymm)
    (hμ : ContDiff ℝ 1 μ) (hpde : ∀ x ∈ G.interiorSet,
      ellipticGeneratorWithMatrix μ A u x + V x (u x) (gradient u x) = f x (u x))
    (hrobin : ∀ x ∈ G.boundarySet, robinBoundaryOp A G.outwardNormal c u x = g x)
    (hadj : ∀ x ∈ G.boundarySet, adjointBoundaryOp μ A G.outwardNormal φ x = 0) :
    ∫ x in G.interiorSet, u x * fokkerPlanckAdjoint μ A φ x ∂G.interiorMeasure =
      (∫ x in G.interiorSet, (f x (u x) - potentialShorthand V u x) * φ x ∂G.interiorMeasure) -
        ∫ x in G.boundarySet, φ x * (g x - c x * u x) ∂G.boundaryMeasure :=
  repaired_robin_weak_formulation_of_contDiffOn hG hGm hGb isOpen_univ (subset_univ _) μ A V f c g u
    φ hu.contDiffOn hφ.contDiffOn (fun i j ↦ (hA i j).contDiffOn) (fun y _ ↦ hA_symm y)
    hμ.contDiffOn hpde hrobin hadj

/-- Explicit Green's second identity instantiated on `MeasureTheory.ballGaussGreenBundle`. -/
theorem integral_mul_fokkerPlanckAdjoint_ball (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u φ : EuclideanSpace ℝ (Fin d) → ℝ) (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hA : ∀ i j : Fin d, ContDiff ℝ 2 (fun y ↦ A y i j)) (hA_symm : ∀ y, (A y).IsSymm)
    (hμ : ContDiff ℝ 1 μ) :
    let G := ballGaussGreenBundle d x₀ R
    (∫ x in G.interiorSet, φ x * ellipticGeneratorWithMatrix μ A u x ∂G.interiorMeasure) -
        (∫ x in G.interiorSet, u x * fokkerPlanckAdjoint μ A φ x ∂G.interiorMeasure) =
      ∫ x in G.boundarySet, (φ x * ⟪conormalVector A G.outwardNormal x, gradient u x⟫_ℝ -
        u x * adjointBoundaryOp μ A G.outwardNormal φ x) ∂G.boundaryMeasure :=
  integral_mul_fokkerPlanckAdjoint_eq
    ((ballGaussGreenBundle_interiorSet d x₀ R).symm ▸ isGaussGreenBoundaryDomain_ball hd x₀ hR)
    ((ballGaussGreenBundle_interiorSet d x₀ R).symm ▸ measurableSet_ball)
    ((ballGaussGreenBundle_interiorSet d x₀ R).symm ▸ isBounded_ball) μ A u φ hu hφ hA hA_symm hμ

/-- Repaired Robin weak formulation instantiated on `MeasureTheory.ballGaussGreenBundle`. -/
theorem repaired_robin_weak_formulation_ball (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (c g u φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hA : ∀ i j : Fin d, ContDiff ℝ 2 (fun y ↦ A y i j)) (hA_symm : ∀ y, (A y).IsSymm)
    (hμ : ContDiff ℝ 1 μ) (hpde : ∀ x ∈ (ballGaussGreenBundle d x₀ R).interiorSet,
      ellipticGeneratorWithMatrix μ A u x + V x (u x) (gradient u x) = f x (u x))
    (hrobin : ∀ x ∈ (ballGaussGreenBundle d x₀ R).boundarySet,
      robinBoundaryOp A (ballGaussGreenBundle d x₀ R).outwardNormal c u x = g x)
    (hadj : ∀ x ∈ (ballGaussGreenBundle d x₀ R).boundarySet,
      adjointBoundaryOp μ A (ballGaussGreenBundle d x₀ R).outwardNormal φ x = 0) :
    let G := ballGaussGreenBundle d x₀ R
    ∫ x in G.interiorSet, u x * fokkerPlanckAdjoint μ A φ x ∂G.interiorMeasure =
      (∫ x in G.interiorSet, (f x (u x) - potentialShorthand V u x) * φ x ∂G.interiorMeasure) -
        ∫ x in G.boundarySet, φ x * (g x - c x * u x) ∂G.boundaryMeasure :=
  repaired_robin_weak_formulation
    ((ballGaussGreenBundle_interiorSet d x₀ R).symm ▸ isGaussGreenBoundaryDomain_ball hd x₀ hR)
    ((ballGaussGreenBundle_interiorSet d x₀ R).symm ▸ measurableSet_ball)
    ((ballGaussGreenBundle_interiorSet d x₀ R).symm ▸ isBounded_ball)
    μ A V f c g u φ hu hφ hA hA_symm hμ hpde hrobin hadj

section PaperAdjoint3D
variable (μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
  (A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
  (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)

/-- Column-divergence vector $\alpha(x)$ on $\mathbb{R}^3$ with $j$-th component
$\alpha_j(x) = \sum_{i=0}^{2} \partial_i a_{ij}(x)$. -/
def paperAdjointAlphaVec3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    ∑ i : Fin 3, fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1)

/-- Function-level unfolding of `paperAdjointAlphaVec3D`. -/
theorem paperAdjointAlphaVec3D_def : paperAdjointAlphaVec3D A = fun x ↦
    WithLp.toLp 2 fun j : Fin 3 ↦
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) := rfl

/-- Coordinatewise evaluation of `paperAdjointAlphaVec3D`. -/
@[simp, grind =]
theorem paperAdjointAlphaVec3D_apply (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    paperAdjointAlphaVec3D A x j =
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single i 1) := rfl

/-- Adjoint boundary operator $\langle \gamma - \alpha, \nabla \phi \rangle -
\langle \mu, \mathbf{n} \rangle \phi$ on $\mathbb{R}^3$. -/
def paperAdjointBoundaryOp3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪conormalVector A n x - paperAdjointAlphaVec3D A x, gradient φ x⟫_ℝ - ⟪μ x, n x⟫_ℝ * φ x

/-- Function-level unfolding of `paperAdjointBoundaryOp3D`. -/
theorem paperAdjointBoundaryOp3D_def : paperAdjointBoundaryOp3D μ A n φ = fun x ↦
    ⟪conormalVector A n x - paperAdjointAlphaVec3D A x, gradient φ x⟫_ℝ - ⟪μ x, n x⟫_ℝ * φ x := rfl

/-- Pointwise evaluation of `paperAdjointBoundaryOp3D`. -/
@[simp, grind =]
theorem paperAdjointBoundaryOp3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    paperAdjointBoundaryOp3D μ A n φ x = ⟪conormalVector A n x - paperAdjointAlphaVec3D A x,
      gradient φ x⟫_ℝ - ⟪μ x, n x⟫_ℝ * φ x := rfl

end PaperAdjoint3D

private lemma isGaussGreenBoundaryDomain_unitBall3 :
    IsGaussGreenBoundaryDomain (ballGaussGreenBundle 3 0 1).interiorSet
      (ballGaussGreenBundle 3 0 1) :=
  (ballGaussGreenBundle_interiorSet 3 0 1).symm ▸
    isGaussGreenBoundaryDomain_ball (by norm_num : 1 ≤ 3) (0 : EuclideanSpace ℝ (Fin 3)) one_pos

/-- Counterexample to the boundary integral sign on $D = B(0, 1) \subset \mathbb{R}^3$: with
$\mu = 0$, $\sigma = I_3$, $c = 0$, $V = 0$, $u(x) = \|x\|^2$, $f \equiv 3$, $g \equiv 1$, and
$\phi \equiv 1$, all PDE and boundary hypotheses hold, the left-hand side is $0$, the repaired
minus-sign weak identity holds, and the plus-sign right-hand side is strictly positive. -/
theorem erratum_eq321_boundary_sign_counterexample :
    let G := ballGaussGreenBundle 3 0 1
    let μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let A := fun y ↦ diffusionMatrix (σ y)
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let V : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 3
    let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    IsGaussGreenBoundaryDomain G.interiorSet G ∧ (∀ y, (A y).IsSymm ∧ (A y).PosDef) ∧
      (∀ x ∈ G.interiorSet, ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x)) ∧
      (∀ x ∈ G.boundarySet, robinBoundaryOp A G.outwardNormal c u x = g x) ∧
      (∀ x ∈ G.boundarySet, adjointBoundaryOp μ A G.outwardNormal φ x = 0) ∧
      (∀ x ∈ G.boundarySet, paperAdjointBoundaryOp3D μ A G.outwardNormal φ x = 0) ∧
      (∫ x in G.interiorSet, u x * fokkerPlanckAdjoint μ A φ x ∂G.interiorMeasure = 0) ∧
      (0 < (∫ x in G.interiorSet,
          (f x (u x) - potentialShorthand V u x) * φ x ∂G.interiorMeasure) +
        ∫ x in G.boundarySet, φ x * (g x - c x * u x) ∂G.boundaryMeasure) ∧
      (∫ x in G.interiorSet, u x * fokkerPlanckAdjoint μ A φ x ∂G.interiorMeasure =
        (∫ x in G.interiorSet,
            (f x (u x) - potentialShorthand V u x) * φ x ∂G.interiorMeasure) -
          ∫ x in G.boundarySet, φ x * (g x - c x * u x) ∂G.boundaryMeasure) := by
  intro G μ σ A u φ V f c g
  have hA_eq : A = fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by ext y i j; simp [A, σ]
  have hpde : ∀ x ∈ G.interiorSet,
      ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x) := fun _ _ ↦ by
    rw [ellipticGenerator_zero_one_eq_half_laplacian, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin]; norm_num [V, f]
  have hgrad_u : ∀ x, gradient u x = (2 : ℝ) • x := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply]))).gradient
  have hrobin : ∀ x ∈ G.boundarySet, robinBoundaryOp A G.outwardNormal c u x = g x := fun x hx ↦ by
    have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp <| by
      simpa [G, frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero] using hx
    rw [robinBoundaryOp_apply, hA_eq, conormalVector_one, hgrad_u x]
    simp only [G, ballGaussGreenBundle_outwardNormal, sub_zero, hxnorm, inv_one, one_smul,
      c, g, zero_mul, add_zero]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hxnorm]; norm_num
  have hadj : ∀ x ∈ G.boundarySet, adjointBoundaryOp μ A G.outwardNormal φ x = 0 := fun _ _ ↦ by
    rw [hA_eq]; simp [μ, φ, gradient_eq_zero_const]
  have hLHS : ∫ x in G.interiorSet, u x * fokkerPlanckAdjoint μ A φ x ∂G.interiorMeasure = 0 := by
    have hfp : ∀ x, fokkerPlanckAdjoint μ A φ x = 0 := fun x ↦ by
      rw [hA_eq, fokkerPlanckAdjoint_zero_one_eq_half_laplacian]; simp [φ]
    rw [show (fun x ↦ u x * fokkerPlanckAdjoint μ A φ x) = fun _ ↦ 0 from
      funext fun x ↦ by rw [hfp x, mul_zero]]; simp
  have hrep := repaired_robin_weak_formulation_ball (by norm_num) 0 one_pos μ A V f c g u φ
    (contDiff_norm_sq ℝ) contDiff_const (fun i j ↦ by rw [hA_eq]; exact contDiff_const)
    (fun y ↦ isSymm_diffusionMatrix (σ y)) contDiff_const hpde hrobin hadj
  have hvol_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ 0 one_pos).ne' measure_ball_lt_top.ne
  have hbulk_pos : 0 < ∫ x in G.interiorSet,
      (f x (u x) - potentialShorthand V u x) * φ x ∂G.interiorMeasure := by
    have hfn : ∀ x, (f x (u x) - potentialShorthand V u x) * φ x = (3 : ℝ) :=
      fun _ ↦ by simp [f, V, φ]
    simp only [G, ballGaussGreenBundle_interiorSet, ballGaussGreenBundle_interiorMeasure, hfn,
      setIntegral_const, smul_eq_mul, Measure.real]; positivity
  refine ⟨isGaussGreenBoundaryDomain_unitBall3,
    fun y ↦ ⟨isSymm_diffusionMatrix (σ y), by rw [hA_eq]; exact Matrix.PosDef.one⟩, hpde,
    hrobin, hadj, fun _ _ ↦ by simp [μ, φ, gradient_eq_zero_const], hLHS, ?_, hrep⟩
  linarith [hbulk_pos, hrep, hLHS]

/-- Counterexample to the variable-diffusion adjoint boundary condition on
$D = B(0, 1) \subset \mathbb{R}^3$: with $\mu = 0$, $\sigma(x) = \sqrt{1 + \|x\|^2} I_3$,
$A(x) = (1 + \|x\|^2) I_3$, $c = 0$, $V = 0$, $u \equiv 1$, $f \equiv 0$, $g \equiv 0$, and
$\phi \equiv 1$, $\phi$ satisfies $\gamma' \cdot \nabla \phi - \mu^{\top}\mathbf{n}\phi = 0$ on
$\partial D$, yet $\int_D u \mathcal{L}^* \phi > 0$ while both signed right-hand sides equal $0$
(and the true coadjoint operator satisfies $B^* \phi = 1 \ne 0$ on $\partial D$). -/
theorem erratum_eq321_variable_diffusion_bc_counterexample :
    let G := ballGaussGreenBundle 3 0 1
    let μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun x ↦ Real.sqrt (1 + ‖x‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let A := fun y ↦ diffusionMatrix (σ y)
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let V : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 0
    let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    IsGaussGreenBoundaryDomain G.interiorSet G ∧ (∀ y, (A y).IsSymm ∧ (A y).PosDef) ∧
      (∀ x ∈ G.interiorSet, ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x)) ∧
      (∀ x ∈ G.boundarySet, robinBoundaryOp A G.outwardNormal c u x = g x) ∧
      (∀ x ∈ G.boundarySet, paperAdjointBoundaryOp3D μ A G.outwardNormal φ x = 0) ∧
      (∀ x ∈ G.boundarySet, adjointBoundaryOp μ A G.outwardNormal φ x = 1) ∧
      (0 < ∫ x in G.interiorSet, u x * fokkerPlanckAdjoint μ A φ x ∂G.interiorMeasure) ∧
      ((∫ x in G.interiorSet,
          (f x (u x) - potentialShorthand V u x) * φ x ∂G.interiorMeasure) +
        ∫ x in G.boundarySet, φ x * (g x - c x * u x) ∂G.boundaryMeasure = 0) ∧
      ((∫ x in G.interiorSet,
          (f x (u x) - potentialShorthand V u x) * φ x ∂G.interiorMeasure) -
        ∫ x in G.boundarySet, φ x * (g x - c x * u x) ∂G.boundaryMeasure = 0) := by
  intro G μ σ A u φ V f c g
  have hA_eq : ∀ y : EuclideanSpace ℝ (Fin 3),
      A y = (1 + ‖y‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := fun y ↦ by
    ext i j; have hnn : 0 ≤ 1 + ‖y‖ ^ 2 := by positivity
    simp only [A, σ, diffusionMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ite_mul, zero_mul, mul_ite, mul_zero]
    by_cases hij : i = j
    · subst hij; simp [← sq, Real.sq_sqrt hnn]
    · simp [hij]
  have hderiv_A : ∀ (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (fun y ↦ A y i j) x = if i = j then (2 • innerSL ℝ x) else 0 := fun i j x ↦ by
    by_cases hij : i = j
    · subst hij; rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ A y i i) = fun y ↦ 1 + ‖y‖ ^ 2 from
        funext fun y ↦ by simp [hA_eq y], fderiv_const_add, fderiv_norm_sq]; simp
    · rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ A y i j) = fun _ ↦ 0 from
        funext fun y ↦ by simp [hA_eq y, hij], fderiv_const_apply]; simp [hij]
  have hadj : ∀ x ∈ G.boundarySet, adjointBoundaryOp μ A G.outwardNormal φ x = 1 := fun x hx ↦ by
    have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp <| by
      simpa [G, frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero] using hx
    rw [adjointBoundaryOp_apply]; simp only [φ, μ, gradient_eq_zero_const, inner_zero_right,
      zero_add, inner_zero_left, sub_zero, mul_one]
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3,
        G.outwardNormal x i * fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single j 1)) =
        ∑ i : Fin 3, G.outwardNormal x i * (2 * x i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
      · simp [hderiv_A i i x, EuclideanSpace.inner_single_right]
      · exact fun j _ hji ↦ by simp [hderiv_A i j x, hji.symm]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    have hinner : ∑ i : Fin 3, G.outwardNormal x i * (2 * x i) = 2 := by
      have hn : G.outwardNormal x = x := by simp [G, ballGaussGreenBundle_outwardNormal, hxnorm]
      have hsq : ∑ i : Fin 3, x i * x i = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq x, PiLp.inner_apply]; simp [sq]
      rw [hn, show (∑ i : Fin 3, x i * (2 * x i)) = 2 * ∑ i : Fin 3, x i * x i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hsq, hxnorm]; norm_num
    rw [hsum, hinner]; norm_num
  have hfp : ∀ x, fokkerPlanckAdjoint μ A φ x = 3 := fun x ↦ by
    have hdiv : fderivDivergence (fun y ↦ φ y • μ y) x = 0 := by
      rw [fderivDivergence_apply]; simp [μ, fderiv_const_apply]
    have hd2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) • innerSL ℝ y) x =
        (2 : ℝ) • innerSL ℝ := by
      rw [fderiv_fun_const_smul (innerSL ℝ).differentiableAt (2 : ℝ), (innerSL ℝ).fderiv]
    have hterm : ∀ i : Fin 3, ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (fun y ↦ A y i j * φ y)) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) = 2 := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · have hd1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖y‖ ^ 2) = fun y ↦
            (2 : ℝ) • innerSL ℝ y := funext fun y ↦ by
          ext v; simp [fderiv_const_add, innerSL_apply_apply]
        rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ A y i i * φ y) = fun y ↦ 1 + ‖y‖ ^ 2 from
          funext fun y ↦ by simp [hA_eq y, φ], hd1, hd2, smul_apply, smul_apply,
          innerSL_apply_apply, EuclideanSpace.inner_single_right]; simp
      · exact fun j _ hji ↦ by
          rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ A y i j * φ y) = fun _ ↦ 0 from
            funext fun y ↦ by simp [hA_eq y, hji.symm], fderiv_fderiv_const]; simp
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [fokkerPlanckAdjoint_apply, hdiv, sub_zero, Finset.sum_congr rfl fun i _ ↦ hterm i]; norm_num
  have hLHS : 0 < ∫ x in G.interiorSet, u x * fokkerPlanckAdjoint μ A φ x ∂G.interiorMeasure := by
    have hvol_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ 0 one_pos).ne' measure_ball_lt_top.ne
    have hfn : ∀ x, u x * fokkerPlanckAdjoint μ A φ x = (3 : ℝ) := fun x ↦ by rw [hfp x]; simp [u]
    simp only [G, ballGaussGreenBundle_interiorSet, ballGaussGreenBundle_interiorMeasure, hfn,
      setIntegral_const, smul_eq_mul, Measure.real]; positivity
  refine ⟨isGaussGreenBoundaryDomain_unitBall3, fun y ↦ ⟨isSymm_diffusionMatrix (σ y),
      by rw [hA_eq y]; exact Matrix.PosDef.one.smul (by positivity)⟩,
    fun _ _ ↦ by simp [u, V, f],
    fun _ _ ↦ by simp [robinBoundaryOp_apply, u, c, g, gradient_eq_zero_const],
    fun _ _ ↦ by simp [μ, φ, gradient_eq_zero_const], hadj, hLHS, ?_, ?_⟩ <;> simp [f, V, g, c]

end GreenAndWeakFormulation

end Papers.arxiv_2311_09456

end
