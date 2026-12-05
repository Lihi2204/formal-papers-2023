module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Bünger, Roland Herzog, Andreas
   Naumann, and Martin Stoll, "Uncertainty Propagation of Initial Conditions in Thermal Models",
   arXiv:2306.12736 (v1), https://arxiv.org/abs/2306.12736. Original paper copyright (c) 2023
   Alexandra Bünger, Roland Herzog, Andreas Naumann, and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Uncertainty Propagation of Initial Conditions in Thermal Models

This module defines the mathematical objects underlying `arXiv:2306.12736v1` (*Uncertainty
Propagation of Initial Conditions in Thermal Models* by Alexandra Bünger, Roland Herzog, Andreas
Naumann, and Martin Stoll):

1. Multi-component coupled thermal finite-element Galerkin discretizations, assembling component
   and global block-diagonal mass matrices and coupled diffusion/Robin/interface stiffness matrices.
2. Mass-weighted inner products, continuous forward ODE trajectories, affine parameter-to-observable
   maps, and continuous adjoint sensitivity matrices via matrix exponentials.
3. Gaussian Bayesian inverse-problem operators: data misfit Hessian, posterior precision and
   covariance, MAP estimator, nodal variance, low-rank posterior approximation, and discrete
   Laplacian-like prior covariance and square-root operators.
4. All-at-once implicit-Euler space-time Kronecker operators, two-mode tensor-train representations,
   and alternating linear scheme (ALS) quadratic energy and local reduced linear systems.

## Main declarations

* `Papers.«arxiv-2306.12736».ThermalComponent`, `Papers.«arxiv-2306.12736».ThermalInterface`,
  `Papers.«arxiv-2306.12736».ThermalGalerkin`: multi-component coupled thermal Galerkin
  discretization and its assembled `massMatrix`, `physMassMatrix`, `coupledForm`, and
  `stiffnessMatrix`, together with symmetry, positive semidefiniteness, and positive definiteness
  theorems.
* `Papers.«arxiv-2306.12736».mInner`, `Papers.«arxiv-2306.12736».forwardStateHomog`,
  `Papers.«arxiv-2306.12736».forwardTrajectory`, `Papers.«arxiv-2306.12736».paramToObsMap`,
  `Papers.«arxiv-2306.12736».linearParamToObs`, `Papers.«arxiv-2306.12736».forcedObsOffset`,
  `Papers.«arxiv-2306.12736».adjointSensitivityMatrix`: weighted inner product, continuous forward
  evolution, parameter-to-observable map, and continuous adjoint sensitivities.
* `Papers.«arxiv-2306.12736».misfitHessian`, `Papers.«arxiv-2306.12736».postPrecision`,
  `Papers.«arxiv-2306.12736».postCov`, `Papers.«arxiv-2306.12736».mapEstimator`,
  `Papers.«arxiv-2306.12736».nodalVariance`, `Papers.«arxiv-2306.12736».lowRankPostApprox`,
  `Papers.«arxiv-2306.12736».laplacianEllipticOp`, `Papers.«arxiv-2306.12736».laplacianPriorCov`,
  `Papers.«arxiv-2306.12736».laplacianPriorSqrt`: Bayesian posterior covariance, low-rank
  approximation, and Laplacian-like prior operators.
* `Papers.«arxiv-2306.12736».bidiagTimeMat`, `Papers.«arxiv-2306.12736».e00Mat`,
  `Papers.«arxiv-2306.12736».allAtOnceStiffness`, `Papers.«arxiv-2306.12736».allAtOnceObs`,
  `Papers.«arxiv-2306.12736».allAtOnceInit`, `Papers.«arxiv-2306.12736».allAtOnceInput`,
  `Papers.«arxiv-2306.12736».twoModeTT`, `Papers.«arxiv-2306.12736».alsEnergy`,
  `Papers.«arxiv-2306.12736».alsReducedMatrix`, `Papers.«arxiv-2306.12736».alsReducedRHS`:
  space-time Kronecker operators, 2D tensor-train representation, and ALS local energy and
  normal-equation operators.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.12736v1`):
* `\label{sec:the_thermo_elastic_problem}`, `\label{eq:WLG:ACW}`, `\label{eq:mass_matrix}`,
  `\label{eq:DGL}`: `ThermalComponent`, `ThermalInterface`, `ThermalGalerkin`,
  `ThermalComponent.massMatrix`, `ThermalComponent.physMassMatrix`, `ThermalGalerkin.massMatrix`,
  `ThermalGalerkin.physMassMatrix`, `ThermalGalerkin.coupledForm`,
  `ThermalGalerkin.stiffnessMatrix`.
* `\label{eq:parameter_to_observables:continous}`, `\label{eq:sensitivity}`: `mInner`,
  `forwardStateHomog`, `forwardTrajectory`, `paramToObsMap`, `linearParamToObs`,
  `forcedObsOffset`, `adjointSensitivityMatrix`.
* `\label{eq:map}`, `\label{eq:post_covar}`, `\label{eq:post_variance}`,
  `\label{eq:gammaPostInverse}`, `\label{sec:prior_selection}`, `\label{eq:prior:discretePDE}`:
  `misfitHessian`, `postPrecision`, `postCov`, `mapEstimator`, `nodalVariance`,
  `lowRankPostApprox`, `laplacianEllipticOp`, `laplacianPriorCov`, `laplacianPriorSqrt`.
* `\label{eq:kronecker}`, `\label{eq:TT_representation}`, `\label{eq:energy}`,
  `\label{eq:local:system}`: `bidiagTimeMat`, `e00Mat`, `allAtOnceStiffness`, `allAtOnceObs`,
  `allAtOnceInit`, `allAtOnceInput`, `twoModeTT`, `alsEnergy`, `alsReducedMatrix`, `alsReducedRHS`.
-/

public section

open Matrix MeasureTheory
open scoped Kronecker RealInnerProductSpace

namespace Papers.arxiv_2306_12736

/-! ### 1. Multi-Component Coupled Thermal Galerkin Discretization -/

section ThermalGalerkin

/-- A single spatial thermal component $\Omega^{(i)}$ with $L^2(\Omega^{(i)})$ inner product space
`H`, trial space `V`, linear inclusion `ιL2 : V →ₗ[ℝ] H`, finite element basis `Φ : Fin dof → V`,
positive material parameters `ρ` and `cp`, symmetric positive semidefinite diffusion form
`diffForm`, and environmental Robin boundary trace `traceEnv : V →ₗ[ℝ] GEnv` with nonnegative heat
transfer coefficient `αEnv`. -/
structure ThermalComponent where
  /-- The $L^2(\Omega^{(i)})$ real Hilbert/inner product space for component $i$. -/
  H : Type*
  /-- Normed additive commutative group structure on `H`. -/
  [instNormedH : NormedAddCommGroup H]
  /-- Real inner product space structure on `H`. -/
  [instInnerH : InnerProductSpace ℝ H]
  /-- The finite-element trial module $V^{(i)}$. -/
  V : Type*
  /-- Additive commutative group structure on `V`. -/
  [instAddCommGroupV : AddCommGroup V]
  /-- Real module structure on `V`. -/
  [instModuleV : Module ℝ V]
  /-- Linear inclusion $V^{(i)} \to L^2(\Omega^{(i)})$. -/
  ιL2 : V →ₗ[ℝ] H
  /-- Number of spatial finite-element degrees of freedom $n_x^{(i)}$. -/
  dof : ℕ
  /-- Finite-element spatial basis $\{\varphi_k^{(i)}\}_{k=1}^{n_x^{(i)}}$. -/
  Φ : Fin dof → V
  /-- Linear independence of the component basis `Φ`. -/
  basisLI : LinearIndependent ℝ Φ
  /-- Injectivity of the $L^2$ inclusion `ιL2` restricted to `span ℝ (range Φ)`. -/
  injOnSpan : Function.Injective (ιL2.domRestrict (Submodule.span ℝ (Set.range Φ)))
  /-- Mass density $\rho^{(i)} > 0$. -/
  ρ : ℝ
  /-- Specific heat capacity $C_p^{(i)} > 0$. -/
  cp : ℝ
  /-- Positivity of density $\rho^{(i)}$. -/
  ρ_pos : 0 < ρ
  /-- Positivity of specific heat capacity $C_p^{(i)}$. -/
  cp_pos : 0 < cp
  /-- Symmetric positive semidefinite interior diffusion bilinear form. -/
  diffForm : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  /-- Symmetry of `diffForm`. -/
  diffForm_symm : ∀ u v : V, diffForm u v = diffForm v u
  /-- Positive semidefiniteness of `diffForm`. -/
  diffForm_nonneg : ∀ u : V, 0 ≤ diffForm u u
  /-- The boundary $L^2(\Gamma_{\mathrm{env}}^{(i)})$ real inner product space. -/
  GEnv : Type*
  /-- Normed additive commutative group structure on `GEnv`. -/
  [instNormedGEnv : NormedAddCommGroup GEnv]
  /-- Real inner product space structure on `GEnv`. -/
  [instInnerGEnv : InnerProductSpace ℝ GEnv]
  /-- Linear trace operator onto the environmental Robin boundary $\Gamma_{\mathrm{env}}^{(i)}$. -/
  traceEnv : V →ₗ[ℝ] GEnv
  /-- Environmental convective heat exchange coefficient $\alpha_{\mathrm{env}}^{(i)} \ge 0$. -/
  αEnv : ℝ
  /-- Nonnegativity of $\alpha_{\mathrm{env}}^{(i)}$. -/
  αEnv_nonneg : 0 ≤ αEnv

attribute [local instance] ThermalComponent.instNormedH ThermalComponent.instInnerH
  ThermalComponent.instAddCommGroupV ThermalComponent.instModuleV
  ThermalComponent.instNormedGEnv ThermalComponent.instInnerGEnv

/-- A thermal coupling interface $\Gamma_c^{(\ell)}$ between two components `left` and `right`,
equipped with an interface $L^2(\Gamma_c^{(\ell)})$ inner product space `G`, linear traces
`traceLeft` and `traceRight`, and nonnegative exchange coefficient `αCoupling`. -/
structure ThermalInterface {nComp : ℕ} (comp : Fin nComp → ThermalComponent) where
  /-- Index of the left thermal component incident to the interface. -/
  left : Fin nComp
  /-- Index of the right thermal component incident to the interface. -/
  right : Fin nComp
  /-- The interface $L^2(\Gamma_c)$ real inner product space. -/
  G : Type*
  /-- Normed additive commutative group structure on `G`. -/
  [instNormedG : NormedAddCommGroup G]
  /-- Real inner product space structure on `G`. -/
  [instInnerG : InnerProductSpace ℝ G]
  /-- Trace map from the left component trial space into `G`. -/
  traceLeft : (comp left).V →ₗ[ℝ] G
  /-- Trace map from the right component trial space into `G`. -/
  traceRight : (comp right).V →ₗ[ℝ] G
  /-- Symmetric interface heat exchange coefficient $\alpha^{(i, j)} \ge 0$. -/
  αCoupling : ℝ
  /-- Nonnegativity of the coupling exchange coefficient. -/
  αCoupling_nonneg : 0 ≤ αCoupling

attribute [local instance] ThermalInterface.instNormedG ThermalInterface.instInnerG

/-- A multi-component coupled thermal finite-element Galerkin discretization consisting of `nComp`
thermal components and `nIface` thermal coupling interfaces between them. -/
structure ThermalGalerkin where
  /-- Number of thermal machine components. -/
  nComp : ℕ
  /-- Number of internal thermal coupling interfaces. -/
  nIface : ℕ
  /-- Family of thermal components indexed by `Fin nComp`. -/
  comp : Fin nComp → ThermalComponent
  /-- Family of thermal coupling interfaces indexed by `Fin nIface`. -/
  iface : Fin nIface → ThermalInterface comp

namespace ThermalComponent

/-- Component $L^2$ Gram mass matrix $M^{(i)}_{kl} = \langle \iota\varphi_l^{(i)},
\iota\varphi_k^{(i)} \rangle_{L^2(\Omega^{(i)})}$. -/
noncomputable def massMatrix (c : ThermalComponent) : Matrix (Fin c.dof) (Fin c.dof) ℝ :=
  Matrix.gramMass c.ιL2 c.Φ

/-- Definitional unfolding of `massMatrix`. -/
theorem massMatrix_def (c : ThermalComponent) :
    c.massMatrix = Matrix.gramMass c.ιL2 c.Φ := by rfl

@[simp, grind =]
theorem massMatrix_apply (c : ThermalComponent) (k l : Fin c.dof) :
    c.massMatrix k l = ⟪c.ιL2 (c.Φ l), c.ιL2 (c.Φ k)⟫ := by rfl

/-- Symmetry of the component $L^2$ mass matrix `ThermalComponent.massMatrix`. -/
theorem isSymm_massMatrix (c : ThermalComponent) : c.massMatrix.IsSymm :=
  Matrix.isSymm_gramMass c.ιL2 c.Φ

/-- Symmetric positive definiteness of `ThermalComponent.massMatrix`. -/
theorem posDef_massMatrix (c : ThermalComponent) : c.massMatrix.PosDef :=
  Matrix.posDef_gramMass c.basisLI c.injOnSpan

/-- Component physical heat-capacity mass matrix
$\mathcal{M}^{(i)} = \rho^{(i)} C_p^{(i)} M^{(i)}$. -/
noncomputable def physMassMatrix (c : ThermalComponent) : Matrix (Fin c.dof) (Fin c.dof) ℝ :=
  (c.ρ * c.cp) • c.massMatrix

/-- Definitional unfolding of `physMassMatrix`. -/
theorem physMassMatrix_def (c : ThermalComponent) :
    c.physMassMatrix = (c.ρ * c.cp) • c.massMatrix := by rfl

@[simp, grind =]
theorem physMassMatrix_apply (c : ThermalComponent) (k l : Fin c.dof) :
    c.physMassMatrix k l = (c.ρ * c.cp) * c.massMatrix k l := by rfl

/-- Symmetry of the component physical mass matrix `ThermalComponent.physMassMatrix`. -/
theorem isSymm_physMassMatrix (c : ThermalComponent) : c.physMassMatrix.IsSymm :=
  c.isSymm_massMatrix.smul (c.ρ * c.cp)

/-- Symmetric positive definiteness of `ThermalComponent.physMassMatrix`. -/
theorem posDef_physMassMatrix (c : ThermalComponent) : c.physMassMatrix.PosDef :=
  c.posDef_massMatrix.smul (mul_pos c.ρ_pos c.cp_pos)

end ThermalComponent

namespace ThermalGalerkin

/-- Global spatial degree-of-freedom index type $\bigsqcup_i \mathrm{Fin}(n_x^{(i)})$. -/
abbrev Dof (g : ThermalGalerkin) : Type :=
  Σ i : Fin g.nComp, Fin (g.comp i).dof

/-- Global product trial space $\prod_i V^{(i)}$ of a multi-component thermal Galerkin
discretization. -/
abbrev GlobalTrial (g : ThermalGalerkin) : Type _ :=
  (i : Fin g.nComp) → (g.comp i).V

/-- Global block-diagonal $L^2$ mass matrix $M = \mathrm{blockDiag}(M^{(i)})$. -/
noncomputable def massMatrix (g : ThermalGalerkin) : Matrix g.Dof g.Dof ℝ :=
  Matrix.blockDiagonal' fun i ↦ (g.comp i).massMatrix

/-- Definitional unfolding of `massMatrix`. -/
theorem massMatrix_def (g : ThermalGalerkin) :
    g.massMatrix = Matrix.blockDiagonal' fun i ↦ (g.comp i).massMatrix := by rfl

@[simp, grind =]
theorem massMatrix_apply_same (g : ThermalGalerkin) (i : Fin g.nComp) (k l : Fin (g.comp i).dof) :
    g.massMatrix ⟨i, k⟩ ⟨i, l⟩ = (g.comp i).massMatrix k l := by
  rw [massMatrix_def, Matrix.blockDiagonal'_apply_eq]

@[simp, grind =]
theorem massMatrix_apply_ne (g : ThermalGalerkin) {i j : Fin g.nComp} (hij : i ≠ j)
    (k : Fin (g.comp i).dof) (l : Fin (g.comp j).dof) :
    g.massMatrix ⟨i, k⟩ ⟨j, l⟩ = 0 := by
  rw [massMatrix_def, Matrix.blockDiagonal'_apply_ne _ _ _ hij]

/-- Global block-diagonal physical heat-capacity mass matrix
$\mathcal{M} = \mathrm{blockDiag}(\mathcal{M}^{(i)})$. -/
noncomputable def physMassMatrix (g : ThermalGalerkin) : Matrix g.Dof g.Dof ℝ :=
  Matrix.blockDiagonal' fun i ↦ (g.comp i).physMassMatrix

/-- Definitional unfolding of `physMassMatrix`. -/
theorem physMassMatrix_def (g : ThermalGalerkin) :
    g.physMassMatrix = Matrix.blockDiagonal' fun i ↦ (g.comp i).physMassMatrix := by rfl

@[simp, grind =]
theorem physMassMatrix_apply_same (g : ThermalGalerkin) (i : Fin g.nComp)
    (k l : Fin (g.comp i).dof) :
    g.physMassMatrix ⟨i, k⟩ ⟨i, l⟩ = (g.comp i).physMassMatrix k l := by
  rw [physMassMatrix_def, Matrix.blockDiagonal'_apply_eq]

@[simp, grind =]
theorem physMassMatrix_apply_ne (g : ThermalGalerkin) {i j : Fin g.nComp} (hij : i ≠ j)
    (k : Fin (g.comp i).dof) (l : Fin (g.comp j).dof) :
    g.physMassMatrix ⟨i, k⟩ ⟨j, l⟩ = 0 := by
  rw [physMassMatrix_def, Matrix.blockDiagonal'_apply_ne _ _ _ hij]

private lemma isSymm_blockDiagonal' {ι : Type*} {n : ι → Type*} [DecidableEq ι]
    {A : ∀ i, Matrix (n i) (n i) ℝ} (hA : ∀ i, (A i).IsSymm) :
    (Matrix.blockDiagonal' A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
  congr 1; funext i; exact (hA i).eq

private lemma dotProduct_mulVec_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Fintype (n i)]
    (A : ∀ i, Matrix (n i) (n i) ℝ) (v : (Σ i, n i) → ℝ) :
    v ⬝ᵥ (Matrix.blockDiagonal' A *ᵥ v) =
      ∑ i : ι, (fun k ↦ v ⟨i, k⟩) ⬝ᵥ (A i *ᵥ fun k ↦ v ⟨i, k⟩) := by
  simp only [dotProduct, mulVec, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single i]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · exact fun j _ hji ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hji.symm, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma posDef_blockDiagonal' {ι : Type*} [Finite ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Finite (n i)]
    {A : ∀ i, Matrix (n i) (n i) ℝ} (hA : ∀ i, (A i).PosDef) :
    (Matrix.blockDiagonal' A).PosDef := by
  cases nonempty_fintype ι
  have _ : ∀ i, Fintype (n i) := fun i ↦ Fintype.ofFinite (n i)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_blockDiagonal' fun i ↦ (hA i).isHermitian.isSymm))
    fun v hv ↦ ?_
  rw [star_trivial, dotProduct_mulVec_blockDiagonal']
  have hex : ∃ i : ι, (fun k ↦ v ⟨i, k⟩) ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext fun ⟨i, k⟩ ↦ congrFun (h i) k)
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa [star_trivial] using (hA i).posSemidef.dotProduct_mulVec_nonneg (fun k ↦ v ⟨i, k⟩)
  · simpa [star_trivial] using (hA i₀).dotProduct_mulVec_pos hi₀

/-- Symmetry of the global $L^2$ mass matrix `ThermalGalerkin.massMatrix`. -/
theorem isSymm_massMatrix (g : ThermalGalerkin) : g.massMatrix.IsSymm :=
  isSymm_blockDiagonal' fun i ↦ (g.comp i).isSymm_massMatrix

/-- Symmetric positive definiteness of the global $L^2$ mass matrix
`ThermalGalerkin.massMatrix`. -/
theorem posDef_massMatrix (g : ThermalGalerkin) : g.massMatrix.PosDef :=
  posDef_blockDiagonal' fun i ↦ (g.comp i).posDef_massMatrix

/-- Symmetry of the global physical mass matrix `ThermalGalerkin.physMassMatrix`. -/
theorem isSymm_physMassMatrix (g : ThermalGalerkin) : g.physMassMatrix.IsSymm :=
  isSymm_blockDiagonal' fun i ↦ (g.comp i).isSymm_physMassMatrix

/-- Symmetric positive definiteness of the global physical mass matrix
`ThermalGalerkin.physMassMatrix`. -/
theorem posDef_physMassMatrix (g : ThermalGalerkin) : g.physMassMatrix.PosDef :=
  posDef_blockDiagonal' fun i ↦ (g.comp i).posDef_physMassMatrix

/-- Global basis vector `⟨i, k⟩ ↦ Pi.single i ((g.comp i).Φ k)` in `g.GlobalTrial`. -/
def globalBasis (g : ThermalGalerkin) (idx : g.Dof) : g.GlobalTrial :=
  Pi.single idx.1 ((g.comp idx.1).Φ idx.2)

/-- Definitional unfolding of `globalBasis`. -/
theorem globalBasis_def (g : ThermalGalerkin) (idx : g.Dof) :
    g.globalBasis idx = Pi.single idx.1 ((g.comp idx.1).Φ idx.2) := by rfl

@[simp, grind =]
theorem globalBasis_apply_same (g : ThermalGalerkin) (i : Fin g.nComp) (k : Fin (g.comp i).dof) :
    g.globalBasis ⟨i, k⟩ i = (g.comp i).Φ k := by
  rw [globalBasis_def, Pi.single_eq_same]

@[simp, grind =]
theorem globalBasis_apply_ne (g : ThermalGalerkin) {i j : Fin g.nComp} (hij : j ≠ i)
    (k : Fin (g.comp i).dof) :
    g.globalBasis ⟨i, k⟩ j = 0 := by
  rw [globalBasis_def, Pi.single_eq_of_ne hij]

/-- Linear independence of the global finite-element basis `ThermalGalerkin.globalBasis`. -/
theorem linearIndependent_globalBasis (g : ThermalGalerkin) :
    LinearIndependent ℝ g.globalBasis := by
  rw [Fintype.linearIndependent_iff]; intro c hc ⟨i, k⟩
  have hi : ∑ l : Fin (g.comp i).dof, c ⟨i, l⟩ • (g.comp i).Φ l = 0 := by
    have h0 := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sigma] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa [globalBasis_apply_same] using h0
    · exact fun j _ hji ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [globalBasis_apply_ne g hji.symm l, smul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_univ i) hnot
  exact Fintype.linearIndependent_iff.mp (g.comp i).basisLI (fun l ↦ c ⟨i, l⟩) hi k

/-- Coupled thermal bilinear form on `g.GlobalTrial`, summing per-component interior diffusion,
environmental Robin boundary exchange, and internal interface thermal coupling terms. -/
noncomputable def coupledForm (g : ThermalGalerkin) :
    g.GlobalTrial →ₗ[ℝ] g.GlobalTrial →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦
      (∑ i : Fin g.nComp,
        ((g.comp i).diffForm (u i) (v i) +
          (g.comp i).αEnv * ⟪(g.comp i).traceEnv (u i), (g.comp i).traceEnv (v i)⟫)) +
      ∑ e : Fin g.nIface,
        (g.iface e).αCoupling *
          ⟪(g.iface e).traceLeft (u (g.iface e).left) -
              (g.iface e).traceRight (u (g.iface e).right),
            (g.iface e).traceLeft (v (g.iface e).left) -
              (g.iface e).traceRight (v (g.iface e).right)⟫)
    (fun u₁ u₂ v ↦ by
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, add_sub_add_comm, inner_add_left,
        mul_add, Finset.sum_add_distrib]; ring)
    (fun r u v ↦ by
      simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, ← smul_sub,
        real_inner_smul_left]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun u v₁ v₂ ↦ by
      simp only [Pi.add_apply, map_add, add_sub_add_comm, inner_add_right, mul_add,
        Finset.sum_add_distrib]; ring)
    (fun r u v ↦ by
      simp only [Pi.smul_apply, map_smul, smul_eq_mul, ← smul_sub, real_inner_smul_right]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Definitional unfolding of `coupledForm`. -/
theorem coupledForm_def (g : ThermalGalerkin) (u v : g.GlobalTrial) :
    g.coupledForm u v =
      (∑ i : Fin g.nComp,
        ((g.comp i).diffForm (u i) (v i) +
          (g.comp i).αEnv * ⟪(g.comp i).traceEnv (u i), (g.comp i).traceEnv (v i)⟫)) +
      ∑ e : Fin g.nIface,
        (g.iface e).αCoupling *
          ⟪(g.iface e).traceLeft (u (g.iface e).left) -
              (g.iface e).traceRight (u (g.iface e).right),
            (g.iface e).traceLeft (v (g.iface e).left) -
              (g.iface e).traceRight (v (g.iface e).right)⟫ := by rfl

/-- Symmetry of the global coupled thermal bilinear form `ThermalGalerkin.coupledForm`. -/
theorem isSymm_coupledForm (g : ThermalGalerkin) (u v : g.GlobalTrial) :
    g.coupledForm u v = g.coupledForm v u := by
  rw [coupledForm_def, coupledForm_def]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [(g.comp i).diffForm_symm, real_inner_comm]
  · exact Finset.sum_congr rfl fun e _ ↦ by rw [real_inner_comm]

/-- Positive semidefiniteness of the global coupled thermal bilinear form
`ThermalGalerkin.coupledForm`. -/
theorem nonneg_coupledForm_self (g : ThermalGalerkin) (u : g.GlobalTrial) :
    0 ≤ g.coupledForm u u := by
  rw [coupledForm_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun e _ ↦ ?_)
  · exact add_nonneg ((g.comp i).diffForm_nonneg (u i))
      (mul_nonneg (g.comp i).αEnv_nonneg real_inner_self_nonneg)
  · exact mul_nonneg (g.iface e).αCoupling_nonneg real_inner_self_nonneg

/-- Global coupled thermal stiffness matrix $\mathcal{K}$ assembled from `g.coupledForm` and
`g.globalBasis`. -/
noncomputable def stiffnessMatrix (g : ThermalGalerkin) : Matrix g.Dof g.Dof ℝ :=
  Matrix.galerkinStiffness g.coupledForm g.globalBasis

/-- Definitional unfolding of `stiffnessMatrix`. -/
theorem stiffnessMatrix_def (g : ThermalGalerkin) :
    g.stiffnessMatrix = Matrix.galerkinStiffness g.coupledForm g.globalBasis := by rfl

@[simp, grind =]
theorem stiffnessMatrix_apply (g : ThermalGalerkin) (p q : g.Dof) :
    g.stiffnessMatrix p q = g.coupledForm (g.globalBasis q) (g.globalBasis p) := by rfl

/-- Symmetry of `ThermalGalerkin.stiffnessMatrix`. -/
theorem isSymm_stiffnessMatrix (g : ThermalGalerkin) : g.stiffnessMatrix.IsSymm :=
  Matrix.isSymm_galerkinStiffness g.globalBasis g.isSymm_coupledForm

/-- Positive semidefiniteness of `ThermalGalerkin.stiffnessMatrix`. -/
theorem posSemidef_stiffnessMatrix (g : ThermalGalerkin) : g.stiffnessMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr g.isSymm_stiffnessMatrix) fun c ↦ ?_
  rw [star_trivial, stiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness]
  exact g.nonneg_coupledForm_self _

/-- Symmetric positive definiteness of `ThermalGalerkin.stiffnessMatrix` when `g.coupledForm` is
strictly positive on nonzero elements of the discrete trial space
`Submodule.span ℝ (Set.range g.globalBasis)`. -/
theorem posDef_stiffnessMatrix_of_pos (g : ThermalGalerkin)
    (hpos : ∀ u : g.GlobalTrial, u ∈ Submodule.span ℝ (Set.range g.globalBasis) → u ≠ 0 →
      0 < g.coupledForm u u) :
    g.stiffnessMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr g.isSymm_stiffnessMatrix) fun c hc ↦ ?_
  rw [star_trivial, stiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness]
  have hmem : ∑ p : g.Dof, c p • g.globalBasis p ∈ Submodule.span ℝ (Set.range g.globalBasis) :=
    Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hne : ∑ p : g.Dof, c p • g.globalBasis p ≠ 0 :=
    fun hsum ↦ hc (funext fun p ↦ Fintype.linearIndependent_iff.mp g.linearIndependent_globalBasis
      c hsum p)
  exact hpos _ hmem hne

end ThermalGalerkin

end ThermalGalerkin

/-! ### 2. Weighted Inner Product & Continuous Forward/Adjoint Trajectories -/

section ContinuousDynamics

section WeightedInner

variable {n : Type*} [Fintype n]

/-- The matrix-weighted inner product $\langle u, v \rangle_M = u^{\mathsf{T}} M v$ on `n → ℝ`. -/
def mInner (M : Matrix n n ℝ) (u v : n → ℝ) : ℝ :=
  u ⬝ᵥ (M *ᵥ v)

/-- Definitional unfolding of `mInner`. -/
theorem mInner_def (M : Matrix n n ℝ) (u v : n → ℝ) :
    mInner M u v = u ⬝ᵥ (M *ᵥ v) := by rfl

@[simp, grind =]
theorem mInner_add_left (M : Matrix n n ℝ) (u₁ u₂ v : n → ℝ) :
    mInner M (u₁ + u₂) v = mInner M u₁ v + mInner M u₂ v := by
  simp [mInner_def, add_dotProduct]

@[simp, grind =]
theorem mInner_add_right (M : Matrix n n ℝ) (u v₁ v₂ : n → ℝ) :
    mInner M u (v₁ + v₂) = mInner M u v₁ + mInner M u v₂ := by
  simp [mInner_def, mulVec_add, dotProduct_add]

@[simp, grind =]
theorem mInner_smul_left (M : Matrix n n ℝ) (r : ℝ) (u v : n → ℝ) :
    mInner M (r • u) v = r * mInner M u v := by
  simp [mInner_def, smul_dotProduct]

@[simp, grind =]
theorem mInner_smul_right (M : Matrix n n ℝ) (r : ℝ) (u v : n → ℝ) :
    mInner M u (r • v) = r * mInner M u v := by
  simp [mInner_def, mulVec_smul, dotProduct_smul]

@[simp, grind =]
theorem mInner_zero_left (M : Matrix n n ℝ) (v : n → ℝ) :
    mInner M 0 v = 0 := by simp [mInner_def]

@[simp, grind =]
theorem mInner_zero_right (M : Matrix n n ℝ) (u : n → ℝ) :
    mInner M u 0 = 0 := by simp [mInner_def]

/-- Symmetry of `mInner M` when `M` is symmetric. -/
theorem mInner_symm {M : Matrix n n ℝ} (hM : M.IsSymm) (u v : n → ℝ) :
    mInner M u v = mInner M v u := by
  rw [mInner_def, mInner_def, hM.dotProduct_mulVec_comm]

/-- Nonnegativity of `mInner M u u` when `M` is positive semidefinite. -/
theorem mInner_self_nonneg {M : Matrix n n ℝ} (hM : M.PosSemidef) (u : n → ℝ) :
    0 ≤ mInner M u u := by
  simpa [mInner_def, star_trivial] using hM.dotProduct_mulVec_nonneg u

/-- Strict positivity of `mInner M u u` for nonzero `u` when `M` is positive definite. -/
theorem mInner_self_pos {M : Matrix n n ℝ} (hM : M.PosDef) {u : n → ℝ} (hu : u ≠ 0) :
    0 < mInner M u u := by
  simpa [mInner_def, star_trivial] using hM.dotProduct_mulVec_pos hu

end WeightedInner

section ForwardAndAdjoint

variable {nx ny nu : Type*} [Fintype nx] [DecidableEq nx]

/-- Homogeneous state transition matrix $\exp(-t \mathcal{M}^{-1}\mathcal{K})$ of the linear ODE
$\mathcal{M}\dot{x} = -\mathcal{K}x$. -/
noncomputable def forwardStateHomog (ℳ 𝒦 : Matrix nx nx ℝ) (t : ℝ) : Matrix nx nx ℝ :=
  NormedSpace.exp ((-t) • (ℳ⁻¹ * 𝒦))

/-- Definitional unfolding of `forwardStateHomog`. -/
theorem forwardStateHomog_def (ℳ 𝒦 : Matrix nx nx ℝ) (t : ℝ) :
    forwardStateHomog ℳ 𝒦 t = NormedSpace.exp ((-t) • (ℳ⁻¹ * 𝒦)) := by rfl

@[simp, grind =]
theorem forwardStateHomog_zero (ℳ 𝒦 : Matrix nx nx ℝ) :
    forwardStateHomog ℳ 𝒦 0 = 1 := by simp [forwardStateHomog_def]

/-- Linear part $F \in \mathbb{R}^{((n_t + 1) \times n_y) \times n_x}$ of the continuous
parameter-to-observable map, with block row $s$ equal to
$C \exp(-t_s \mathcal{M}^{-1}\mathcal{K})$. -/
noncomputable def linearParamToObs {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (tGrid : Fin (nt + 1) → ℝ) : Matrix (Fin (nt + 1) × ny) nx ℝ :=
  Matrix.of fun p j ↦ (C * forwardStateHomog ℳ 𝒦 (tGrid p.1)) p.2 j

/-- Definitional unfolding of `linearParamToObs`. -/
theorem linearParamToObs_def {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (tGrid : Fin (nt + 1) → ℝ) :
    linearParamToObs ℳ 𝒦 C tGrid =
      Matrix.of fun p j ↦ (C * forwardStateHomog ℳ 𝒦 (tGrid p.1)) p.2 j := by rfl

@[simp, grind =]
theorem linearParamToObs_apply {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (tGrid : Fin (nt + 1) → ℝ) (s : Fin (nt + 1)) (i : ny) (j : nx) :
    linearParamToObs ℳ 𝒦 C tGrid (s, i) j =
      (C * forwardStateHomog ℳ 𝒦 (tGrid s)) i j := by rfl

/-- Continuous adjoint sensitivity matrix $S(t) \in \mathbb{R}^{n_x \times n_y}$ solving the final
value problem $\mathcal{M}^{\mathsf{T}} \dot{S}(t) = \mathcal{K} S(t)$ with
$\mathcal{M}^{\mathsf{T}} S(T) = -C^{\mathsf{T}}$, given explicitly by
$S(t) = -\exp((t - T)(\mathcal{M}^{\mathsf{T}})^{-1}\mathcal{K}) (\mathcal{M}^{\mathsf{T}})^{-1}
C^{\mathsf{T}}$. -/
noncomputable def adjointSensitivityMatrix (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (T t : ℝ) : Matrix nx ny ℝ :=
  -(NormedSpace.exp ((t - T) • ((ℳᵀ)⁻¹ * 𝒦)) * (ℳᵀ)⁻¹ * Cᵀ)

/-- Definitional unfolding of `adjointSensitivityMatrix`. -/
theorem adjointSensitivityMatrix_def (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (T t : ℝ) :
    adjointSensitivityMatrix ℳ 𝒦 C T t =
      -(NormedSpace.exp ((t - T) • ((ℳᵀ)⁻¹ * 𝒦)) * (ℳᵀ)⁻¹ * Cᵀ) := by rfl

@[simp, grind =]
theorem adjointSensitivityMatrix_terminal (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (T : ℝ) :
    adjointSensitivityMatrix ℳ 𝒦 C T T = -((ℳᵀ)⁻¹ * Cᵀ) := by
  simp [adjointSensitivityMatrix_def]

section ForcedDynamics

variable [Fintype nu]

/-- Variation-of-constants trajectory $x(t; x_0)$ solving
$\mathcal{M}\dot{x}(t) = -\mathcal{K}x(t) + N u(t)$ with $x(0) = x_0$:
$x(t; x_0) = \exp(-t \mathcal{M}^{-1}\mathcal{K}) x_0 +
\int_0^t \exp(-(t - s)\mathcal{M}^{-1}\mathcal{K}) \mathcal{M}^{-1} N u(s)\,\mathrm{d}s$. -/
noncomputable def forwardTrajectory (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (u : ℝ → nu → ℝ) (x0 : nx → ℝ) (t : ℝ) : nx → ℝ :=
  forwardStateHomog ℳ 𝒦 t *ᵥ x0 +
    ∫ s in (0 : ℝ)..t, forwardStateHomog ℳ 𝒦 (t - s) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u s))

/-- Definitional unfolding of `forwardTrajectory`. -/
theorem forwardTrajectory_def (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (u : ℝ → nu → ℝ) (x0 : nx → ℝ) (t : ℝ) :
    forwardTrajectory ℳ 𝒦 N u x0 t =
      forwardStateHomog ℳ 𝒦 t *ᵥ x0 +
        ∫ s in (0 : ℝ)..t, forwardStateHomog ℳ 𝒦 (t - s) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u s)) := by rfl

@[simp, grind =]
theorem forwardTrajectory_zero (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (u : ℝ → nu → ℝ) (x0 : nx → ℝ) :
    forwardTrajectory ℳ 𝒦 N u x0 0 = x0 := by simp [forwardTrajectory_def]

/-- Continuous parameter-to-observable map $f : \mathbb{R}^{n_x} \to \mathbb{R}^{(n_t + 1) \times
n_y}$ stacking $y(t_s; x_0) = C x(t_s; x_0)$ over the measurement grid `tGrid`. -/
noncomputable def paramToObsMap {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (C : Matrix ny nx ℝ) (u : ℝ → nu → ℝ) (tGrid : Fin (nt + 1) → ℝ)
    (x0 : nx → ℝ) : Fin (nt + 1) × ny → ℝ :=
  fun p ↦ (C *ᵥ forwardTrajectory ℳ 𝒦 N u x0 (tGrid p.1)) p.2

/-- Definitional unfolding of `paramToObsMap`. -/
theorem paramToObsMap_def {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (C : Matrix ny nx ℝ) (u : ℝ → nu → ℝ) (tGrid : Fin (nt + 1) → ℝ)
    (x0 : nx → ℝ) :
    paramToObsMap ℳ 𝒦 N C u tGrid x0 =
      fun p ↦ (C *ᵥ forwardTrajectory ℳ 𝒦 N u x0 (tGrid p.1)) p.2 := by rfl

@[simp, grind =]
theorem paramToObsMap_apply {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (C : Matrix ny nx ℝ) (u : ℝ → nu → ℝ) (tGrid : Fin (nt + 1) → ℝ)
    (x0 : nx → ℝ) (s : Fin (nt + 1)) (j : ny) :
    paramToObsMap ℳ 𝒦 N C u tGrid x0 (s, j) =
      (C *ᵥ forwardTrajectory ℳ 𝒦 N u x0 (tGrid s)) j := by rfl

/-- Forced observation offset $f_0 = f(0) \in \mathbb{R}^{(n_t + 1) \times n_y}$ induced by the
input forcing $u$ with zero initial state. -/
noncomputable def forcedObsOffset {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (C : Matrix ny nx ℝ) (u : ℝ → nu → ℝ) (tGrid : Fin (nt + 1) → ℝ) :
    Fin (nt + 1) × ny → ℝ :=
  fun p ↦
    (C *ᵥ ∫ s in (0 : ℝ)..tGrid p.1,
      forwardStateHomog ℳ 𝒦 (tGrid p.1 - s) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u s))) p.2

/-- Definitional unfolding of `forcedObsOffset`. -/
theorem forcedObsOffset_def {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (C : Matrix ny nx ℝ) (u : ℝ → nu → ℝ) (tGrid : Fin (nt + 1) → ℝ) :
    forcedObsOffset ℳ 𝒦 N C u tGrid =
      fun p ↦
        (C *ᵥ ∫ s in (0 : ℝ)..tGrid p.1,
          forwardStateHomog ℳ 𝒦 (tGrid p.1 - s) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u s))) p.2 := by rfl

@[simp, grind =]
theorem forcedObsOffset_apply {nt : ℕ} (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ)
    (C : Matrix ny nx ℝ) (u : ℝ → nu → ℝ) (tGrid : Fin (nt + 1) → ℝ)
    (s : Fin (nt + 1)) (j : ny) :
    forcedObsOffset ℳ 𝒦 N C u tGrid (s, j) =
      (C *ᵥ ∫ τ in (0 : ℝ)..tGrid s,
        forwardStateHomog ℳ 𝒦 (tGrid s - τ) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u τ))) j := by rfl

/-- Affine decomposition $f(x_0) = F x_0 + f_0$ of the continuous parameter-to-observable map. -/
theorem paramToObsMap_eq_linearParamToObs_mulVec_add_forcedObsOffset {nt : ℕ}
    (ℳ 𝒦 : Matrix nx nx ℝ) (N : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (u : ℝ → nu → ℝ)
    (tGrid : Fin (nt + 1) → ℝ) (x0 : nx → ℝ) :
    paramToObsMap ℳ 𝒦 N C u tGrid x0 =
      linearParamToObs ℳ 𝒦 C tGrid *ᵥ x0 + forcedObsOffset ℳ 𝒦 N C u tGrid := by
  ext ⟨s, i⟩
  simp only [paramToObsMap_apply, forwardTrajectory_def, mulVec_add, Pi.add_apply,
    forcedObsOffset_apply]
  congr 1; rw [mulVec_mulVec]; simp [mulVec, dotProduct, linearParamToObs_apply]

end ForcedDynamics

end ForwardAndAdjoint

end ContinuousDynamics

/-! ### 3. Bayesian Posterior & Low-Rank Approximation Operators -/

section BayesianPosterior

section Misfit

variable {mo np : Type*} [Fintype mo] [DecidableEq mo]

/-- The data misfit Hessian
$\mathcal{H}_{\mathrm{misfit}} = F^{\mathsf{T}} \Gamma_{\mathrm{noise}}^{-1} F$. -/
noncomputable def misfitHessian (F : Matrix mo np ℝ) (Γnoise : Matrix mo mo ℝ) :
    Matrix np np ℝ :=
  Fᵀ * Γnoise⁻¹ * F

/-- Definitional unfolding of `misfitHessian`. -/
theorem misfitHessian_def (F : Matrix mo np ℝ) (Γnoise : Matrix mo mo ℝ) :
    misfitHessian F Γnoise = Fᵀ * Γnoise⁻¹ * F := by rfl

/-- Symmetry of `misfitHessian F Γnoise` when `Γnoise` is symmetric. -/
theorem isSymm_misfitHessian (F : Matrix mo np ℝ) {Γnoise : Matrix mo mo ℝ}
    (hΓ : Γnoise.IsSymm) : (misfitHessian F Γnoise).IsSymm := by
  rw [misfitHessian_def, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, hΓ.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `misfitHessian F Γnoise` when `Γnoise` is positive semidefinite. -/
theorem posSemidef_misfitHessian [Finite np] (F : Matrix mo np ℝ) {Γnoise : Matrix mo mo ℝ}
    (hΓ : Γnoise.PosSemidef) : (misfitHessian F Γnoise).PosSemidef := by
  cases nonempty_fintype np
  rw [misfitHessian_def]
  simpa [conjTranspose_eq_transpose_of_trivial] using hΓ.inv.conjTranspose_mul_mul_same F

end Misfit

section PosteriorAndMAP

variable {mo np : Type*} [Fintype mo] [DecidableEq mo] [Fintype np] [DecidableEq np]

/-- The posterior precision matrix $\Gamma_{\mathrm{post}}^{-1} =
\mathcal{H}_{\mathrm{misfit}} + \Gamma_{\mathrm{prior}}^{-1}$. -/
noncomputable def postPrecision (Γprior : Matrix np np ℝ) (F : Matrix mo np ℝ)
    (Γnoise : Matrix mo mo ℝ) : Matrix np np ℝ :=
  misfitHessian F Γnoise + Γprior⁻¹

/-- Definitional unfolding of `postPrecision`. -/
theorem postPrecision_def (Γprior : Matrix np np ℝ) (F : Matrix mo np ℝ)
    (Γnoise : Matrix mo mo ℝ) :
    postPrecision Γprior F Γnoise = misfitHessian F Γnoise + Γprior⁻¹ := by rfl

/-- Symmetry of `postPrecision Γprior F Γnoise` for symmetric `Γprior` and `Γnoise`. -/
theorem isSymm_postPrecision {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.IsSymm) (hnoise : Γnoise.IsSymm) (F : Matrix mo np ℝ) :
    (postPrecision Γprior F Γnoise).IsSymm := by
  rw [postPrecision_def]
  refine (isSymm_misfitHessian F hnoise).add ?_
  rw [Matrix.IsSymm, transpose_nonsing_inv, hprior.eq]

/-- Symmetric positive definiteness of `postPrecision Γprior F Γnoise` for positive definite
`Γprior` and positive semidefinite `Γnoise`. -/
theorem posDef_postPrecision {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosSemidef) (F : Matrix mo np ℝ) :
    (postPrecision Γprior F Γnoise).PosDef := by
  rw [postPrecision_def]
  exact hprior.inv.posSemidef_add (posSemidef_misfitHessian F hnoise)

/-- The Gaussian posterior covariance matrix
$\Gamma_{\mathrm{post}} = (F^{\mathsf{T}} \Gamma_{\mathrm{noise}}^{-1} F +
\Gamma_{\mathrm{prior}}^{-1})^{-1}$. -/
noncomputable def postCov (Γprior : Matrix np np ℝ) (F : Matrix mo np ℝ)
    (Γnoise : Matrix mo mo ℝ) : Matrix np np ℝ :=
  (postPrecision Γprior F Γnoise)⁻¹

/-- Definitional unfolding of `postCov`. -/
theorem postCov_def (Γprior : Matrix np np ℝ) (F : Matrix mo np ℝ) (Γnoise : Matrix mo mo ℝ) :
    postCov Γprior F Γnoise = (postPrecision Γprior F Γnoise)⁻¹ := by rfl

/-- Symmetry of `postCov Γprior F Γnoise` for symmetric `Γprior` and `Γnoise`. -/
theorem isSymm_postCov {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.IsSymm) (hnoise : Γnoise.IsSymm) (F : Matrix mo np ℝ) :
    (postCov Γprior F Γnoise).IsSymm := by
  rw [postCov_def, Matrix.IsSymm, transpose_nonsing_inv,
    (isSymm_postPrecision hprior hnoise F).eq]

/-- Symmetric positive definiteness of `postCov Γprior F Γnoise` for positive definite `Γprior`
and positive semidefinite `Γnoise`. -/
theorem posDef_postCov {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosSemidef) (F : Matrix mo np ℝ) :
    (postCov Γprior F Γnoise).PosDef := by
  rw [postCov_def]; exact (posDef_postPrecision hprior hnoise F).inv

/-- The Gaussian maximum a posteriori (MAP) estimator
$\bar{p}_{\mathrm{post}} = \Gamma_{\mathrm{post}}
(\Gamma_{\mathrm{prior}}^{-1}\bar{p}_{\mathrm{prior}} +
F^{\mathsf{T}}\Gamma_{\mathrm{noise}}^{-1}(y - f_0 - \bar{e}))$. -/
noncomputable def mapEstimator (Γprior : Matrix np np ℝ) (F : Matrix mo np ℝ)
    (Γnoise : Matrix mo mo ℝ) (pBar : np → ℝ) (y f0 eBar : mo → ℝ) : np → ℝ :=
  postCov Γprior F Γnoise *ᵥ
    (Γprior⁻¹ *ᵥ pBar + Fᵀ *ᵥ (Γnoise⁻¹ *ᵥ (y - f0 - eBar)))

/-- Definitional unfolding of `mapEstimator`. -/
theorem mapEstimator_def (Γprior : Matrix np np ℝ) (F : Matrix mo np ℝ)
    (Γnoise : Matrix mo mo ℝ) (pBar : np → ℝ) (y f0 eBar : mo → ℝ) :
    mapEstimator Γprior F Γnoise pBar y f0 eBar =
      postCov Γprior F Γnoise *ᵥ
        (Γprior⁻¹ *ᵥ pBar + Fᵀ *ᵥ (Γnoise⁻¹ *ᵥ (y - f0 - eBar))) := by rfl

end PosteriorAndMAP

section NodalAndLowRank

variable {np : Type*}

/-- Nodal variance $\mathrm{var}_k(\Gamma) = e_k^{\mathsf{T}} \Gamma e_k = \Gamma_{kk}$ extracted
from the diagonal of a covariance matrix `Γ`. -/
def nodalVariance (Γ : Matrix np np ℝ) (k : np) : ℝ :=
  Γ k k

/-- Definitional unfolding of `nodalVariance`. -/
theorem nodalVariance_def (Γ : Matrix np np ℝ) (k : np) :
    nodalVariance Γ k = Γ k k := by rfl

@[simp, grind =]
theorem nodalVariance_apply (Γ : Matrix np np ℝ) (k : np) :
    nodalVariance Γ k = Γ k k := by rfl

/-- Quadratic-form identity $\mathrm{var}_k(\Gamma) = e_k^{\mathsf{T}} \Gamma e_k$. -/
theorem nodalVariance_eq_mInner [Fintype np] [DecidableEq np] (Γ : Matrix np np ℝ) (k : np) :
    nodalVariance Γ k = mInner Γ (Pi.single k 1) (Pi.single k 1) := by
  rw [nodalVariance_def, mInner_def, mulVec_single_one, single_dotProduct, one_mul, col_apply]

/-- Nonnegativity of nodal variances for any positive semidefinite covariance matrix. -/
theorem nodalVariance_nonneg {Γ : Matrix np np ℝ} (hΓ : Γ.PosSemidef) (k : np) :
    0 ≤ nodalVariance Γ k := hΓ.diag_nonneg

/-- Strict positivity of nodal variances for any positive definite covariance matrix. -/
theorem nodalVariance_pos {Γ : Matrix np np ℝ} (hΓ : Γ.PosDef) (k : np) :
    0 < nodalVariance Γ k := hΓ.diag_pos

/-- Rank-`r` low-rank approximation of the posterior covariance matrix,
$\Gamma_{\mathrm{prior}} - V_r \mathrm{diag}(\lambda_j / (\lambda_j + 1)) V_r^{\mathsf{T}}$. -/
noncomputable def lowRankPostApprox {r : ℕ} (Γprior : Matrix np np ℝ)
    (Vr : Matrix np (Fin r) ℝ) (lam : Fin r → ℝ) : Matrix np np ℝ :=
  Γprior - Vr * diagonal (fun j ↦ lam j / (lam j + 1)) * Vrᵀ

/-- Definitional unfolding of `lowRankPostApprox`. -/
theorem lowRankPostApprox_def {r : ℕ} (Γprior : Matrix np np ℝ)
    (Vr : Matrix np (Fin r) ℝ) (lam : Fin r → ℝ) :
    lowRankPostApprox Γprior Vr lam =
      Γprior - Vr * diagonal (fun j ↦ lam j / (lam j + 1)) * Vrᵀ := by rfl

/-- Symmetry of `lowRankPostApprox` when `Γprior` is symmetric. -/
theorem isSymm_lowRankPostApprox {r : ℕ} {Γprior : Matrix np np ℝ} (hprior : Γprior.IsSymm)
    (Vr : Matrix np (Fin r) ℝ) (lam : Fin r → ℝ) :
    (lowRankPostApprox Γprior Vr lam).IsSymm := by
  rw [lowRankPostApprox_def, Matrix.IsSymm, transpose_sub, hprior.eq, transpose_mul, transpose_mul,
    transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- Discrete elliptic operator $A_h = a K + b M$ underlying the Laplacian-like prior covariance. -/
def laplacianEllipticOp (K M : Matrix np np ℝ) (a b : ℝ) : Matrix np np ℝ :=
  a • K + b • M

/-- Definitional unfolding of `laplacianEllipticOp`. -/
theorem laplacianEllipticOp_def (K M : Matrix np np ℝ) (a b : ℝ) :
    laplacianEllipticOp K M a b = a • K + b • M := by rfl

@[simp, grind =]
theorem laplacianEllipticOp_apply (K M : Matrix np np ℝ) (a b : ℝ) (i j : np) :
    laplacianEllipticOp K M a b i j = a * K i j + b * M i j := by rfl

/-- Symmetry of `laplacianEllipticOp K M a b` for symmetric `K` and `M`. -/
theorem isSymm_laplacianEllipticOp {K M : Matrix np np ℝ} (hK : K.IsSymm) (hM : M.IsSymm)
    (a b : ℝ) : (laplacianEllipticOp K M a b).IsSymm :=
  (hK.smul a).add (hM.smul b)

/-- Symmetric positive definiteness of `laplacianEllipticOp K M a b` when `K` is positive
semidefinite, `M` is positive definite, `0 ≤ a`, and `0 < b`. -/
theorem posDef_laplacianEllipticOp {K M : Matrix np np ℝ} (hK : K.PosSemidef) (hM : M.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (laplacianEllipticOp K M a b).PosDef := by
  rw [laplacianEllipticOp_def]; exact (hM.smul hb).posSemidef_add (hK.smul ha)

end NodalAndLowRank

section LaplacianPrior

variable {np : Type*} [Fintype np] [DecidableEq np]

/-- Laplacian-like prior covariance matrix $\Gamma_{\mathrm{prior}} = A_h^{-1} M A_h^{-1}$ with
$A_h = a K + b M$. -/
noncomputable def laplacianPriorCov (K M : Matrix np np ℝ) (a b : ℝ) : Matrix np np ℝ :=
  (laplacianEllipticOp K M a b)⁻¹ * M * (laplacianEllipticOp K M a b)⁻¹

/-- Definitional unfolding of `laplacianPriorCov`. -/
theorem laplacianPriorCov_def (K M : Matrix np np ℝ) (a b : ℝ) :
    laplacianPriorCov K M a b =
      (laplacianEllipticOp K M a b)⁻¹ * M * (laplacianEllipticOp K M a b)⁻¹ := by rfl

/-- Symmetry of `laplacianPriorCov K M a b` for symmetric `K` and `M`. -/
theorem isSymm_laplacianPriorCov {K M : Matrix np np ℝ} (hK : K.IsSymm) (hM : M.IsSymm)
    (a b : ℝ) : (laplacianPriorCov K M a b).IsSymm := by
  rw [laplacianPriorCov_def, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_nonsing_inv,
    (isSymm_laplacianEllipticOp hK hM a b).eq, hM.eq, Matrix.mul_assoc]

/-- Symmetric positive definiteness of `laplacianPriorCov K M a b` when `K` is positive
semidefinite, `M` is positive definite, `0 ≤ a`, and `0 < b`. -/
theorem posDef_laplacianPriorCov {K M : Matrix np np ℝ} (hK : K.PosSemidef) (hM : M.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (laplacianPriorCov K M a b).PosDef := by
  have hA : (laplacianEllipticOp K M a b).PosDef := posDef_laplacianEllipticOp hK hM ha hb
  have hAinv_symm : (laplacianEllipticOp K M a b)⁻¹.IsSymm := hA.inv.isHermitian.isSymm
  rw [laplacianPriorCov_def]
  have hconj : ((laplacianEllipticOp K M a b)⁻¹)ᴴ * M * (laplacianEllipticOp K M a b)⁻¹ =
      (laplacianEllipticOp K M a b)⁻¹ * M * (laplacianEllipticOp K M a b)⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, hAinv_symm.eq]
  rw [← hconj]; exact hM.conjTranspose_mul_mul_same hA.inv.mulVec_injective

/-- Explicit $M$-self-adjoint square root $\hat{\Gamma}_{\mathrm{prior}}^{1/2} = A_h^{-1} M$
of the parameter-space endomorphism $\hat{\Gamma}_{\mathrm{prior}} = \Gamma_{\mathrm{prior}} M$.
-/
noncomputable def laplacianPriorSqrt (K M : Matrix np np ℝ) (a b : ℝ) : Matrix np np ℝ :=
  (laplacianEllipticOp K M a b)⁻¹ * M

/-- Definitional unfolding of `laplacianPriorSqrt`. -/
theorem laplacianPriorSqrt_def (K M : Matrix np np ℝ) (a b : ℝ) :
    laplacianPriorSqrt K M a b = (laplacianEllipticOp K M a b)⁻¹ * M := by rfl

end LaplacianPrior

end BayesianPosterior

/-! ### 4. All-at-Once Kronecker & 2D Tensor-Train / ALS Operators -/

section AllAtOnceAndTT

/-- Lower bidiagonal time-stepping matrix $B \in \mathbb{R}^{n \times n}$ with `1` on the main
diagonal, `-1` on the first subdiagonal (`i.1 = j.1 + 1`), and `0` elsewhere. -/
def bidiagTimeMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.1 = j.1 + 1 then -1 else 0

/-- Definitional unfolding of `bidiagTimeMat`. -/
theorem bidiagTimeMat_def (n : ℕ) :
    bidiagTimeMat n =
      Matrix.of fun i j ↦ if i = j then 1 else if i.1 = j.1 + 1 then -1 else 0 := by rfl

@[simp, grind =]
theorem bidiagTimeMat_apply (n : ℕ) (i j : Fin n) :
    bidiagTimeMat n i j = if i = j then 1 else if i.1 = j.1 + 1 then -1 else 0 := by rfl

/-- Diagonal entry of `bidiagTimeMat n` equals `1`. -/
theorem bidiagTimeMat_apply_diag (n : ℕ) (i : Fin n) :
    bidiagTimeMat n i i = 1 := by simp [bidiagTimeMat_apply]

/-- First-subdiagonal entry of `bidiagTimeMat n` equals `-1`. -/
theorem bidiagTimeMat_apply_subdiag (n : ℕ) {i j : Fin n} (h : i.1 = j.1 + 1) :
    bidiagTimeMat n i j = -1 := by
  have hne : i ≠ j := fun heq ↦ by subst heq; omega
  simp [bidiagTimeMat_apply, hne, h]

/-- Rank-one initial-time selector matrix $I_0 \in \mathbb{R}^{n \times n}$ with `(0, 0)` entry
equal to `1` and all other entries equal to `0`. -/
def e00Mat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0

/-- Definitional unfolding of `e00Mat`. -/
theorem e00Mat_def (n : ℕ) :
    e00Mat n = Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem e00Mat_apply (n : ℕ) (i j : Fin n) :
    e00Mat n i j = if i.1 = 0 ∧ j.1 = 0 then 1 else 0 := by rfl

/-- Symmetry of `e00Mat n`. -/
theorem isSymm_e00Mat (n : ℕ) : (e00Mat n).IsSymm := by
  ext i j; simp [e00Mat_apply, and_comm]

/-- Positive semidefiniteness of `e00Mat n`. -/
theorem posSemidef_e00Mat (n : ℕ) : (e00Mat n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_e00Mat n)) fun v ↦ ?_
  rw [star_trivial]
  cases n with
  | zero => simp [dotProduct]
  | succ m =>
    have hval : v ⬝ᵥ (e00Mat (m + 1) *ᵥ v) = v 0 * v 0 := by
      simp only [dotProduct, mulVec, e00Mat_apply]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp
        · exact fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
        · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
      · exact fun i _ hi ↦ by simp [show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
      · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
    rw [hval]; exact mul_self_nonneg (v 0)

section AllAtOnceMatrices

variable {nx ny nu : Type*}

/-- All-at-once implicit-Euler space-time system matrix
$\mathbf{K} = \tau I_{n_t + 1} \otimes \mathcal{K} + B \otimes \mathcal{M}$. -/
def allAtOnceStiffness (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ) :
    Matrix (Fin (nt + 1) × nx) (Fin (nt + 1) × nx) ℝ :=
  τ • ((1 : Matrix (Fin (nt + 1)) (Fin (nt + 1)) ℝ) ⊗ₖ 𝒦) +
    bidiagTimeMat (nt + 1) ⊗ₖ ℳ

/-- Definitional unfolding of `allAtOnceStiffness`. -/
theorem allAtOnceStiffness_def (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ) :
    allAtOnceStiffness nt τ ℳ 𝒦 =
      τ • ((1 : Matrix (Fin (nt + 1)) (Fin (nt + 1)) ℝ) ⊗ₖ 𝒦) +
        bidiagTimeMat (nt + 1) ⊗ₖ ℳ := by rfl

@[simp, grind =]
theorem allAtOnceStiffness_apply (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ)
    (p q : Fin (nt + 1) × nx) :
    allAtOnceStiffness nt τ ℳ 𝒦 p q =
      τ * ((1 : Matrix (Fin (nt + 1)) (Fin (nt + 1)) ℝ) p.1 q.1 * 𝒦 p.2 q.2) +
        bidiagTimeMat (nt + 1) p.1 q.1 * ℳ p.2 q.2 := by rfl

/-- All-at-once space-time observation operator $\mathbf{C} = I_{n_t + 1} \otimes C$. -/
def allAtOnceObs (nt : ℕ) (C : Matrix ny nx ℝ) :
    Matrix (Fin (nt + 1) × ny) (Fin (nt + 1) × nx) ℝ :=
  (1 : Matrix (Fin (nt + 1)) (Fin (nt + 1)) ℝ) ⊗ₖ C

/-- Definitional unfolding of `allAtOnceObs`. -/
theorem allAtOnceObs_def (nt : ℕ) (C : Matrix ny nx ℝ) :
    allAtOnceObs nt C = (1 : Matrix (Fin (nt + 1)) (Fin (nt + 1)) ℝ) ⊗ₖ C := by rfl

@[simp, grind =]
theorem allAtOnceObs_apply (nt : ℕ) (C : Matrix ny nx ℝ)
    (p : Fin (nt + 1) × ny) (q : Fin (nt + 1) × nx) :
    allAtOnceObs nt C p q =
      (1 : Matrix (Fin (nt + 1)) (Fin (nt + 1)) ℝ) p.1 q.1 * C p.2 q.2 := by rfl

/-- All-at-once initial-value injection matrix
$\mathbf{M}_0 = I_0 \otimes (\tau \mathcal{K} + \mathcal{M})$. -/
def allAtOnceInit (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ) :
    Matrix (Fin (nt + 1) × nx) (Fin (nt + 1) × nx) ℝ :=
  e00Mat (nt + 1) ⊗ₖ (τ • 𝒦 + ℳ)

/-- Definitional unfolding of `allAtOnceInit`. -/
theorem allAtOnceInit_def (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ) :
    allAtOnceInit nt τ ℳ 𝒦 = e00Mat (nt + 1) ⊗ₖ (τ • 𝒦 + ℳ) := by rfl

@[simp, grind =]
theorem allAtOnceInit_apply (nt : ℕ) (τ : ℝ) (ℳ 𝒦 : Matrix nx nx ℝ)
    (p q : Fin (nt + 1) × nx) :
    allAtOnceInit nt τ ℳ 𝒦 p q =
      e00Mat (nt + 1) p.1 q.1 * (τ * 𝒦 p.2 q.2 + ℳ p.2 q.2) := by rfl

/-- All-at-once space-time input operator $\mathbf{N} = I_{n_t + 1} \otimes N$. -/
def allAtOnceInput (nt : ℕ) (N : Matrix nx nu ℝ) :
    Matrix (Fin (nt + 1) × nx) (Fin (nt + 1) × nu) ℝ :=
  (1 : Matrix (Fin (nt + 1)) (Fin (nt + 1)) ℝ) ⊗ₖ N

/-- Definitional unfolding of `allAtOnceInput`. -/
theorem allAtOnceInput_def (nt : ℕ) (N : Matrix nx nu ℝ) :
    allAtOnceInput nt N = (1 : Matrix (Fin (nt + 1)) (Fin (nt + 1)) ℝ) ⊗ₖ N := by rfl

@[simp, grind =]
theorem allAtOnceInput_apply (nt : ℕ) (N : Matrix nx nu ℝ)
    (p : Fin (nt + 1) × nx) (q : Fin (nt + 1) × nu) :
    allAtOnceInput nt N p q =
      (1 : Matrix (Fin (nt + 1)) (Fin (nt + 1)) ℝ) p.1 q.1 * N p.2 q.2 := by rfl

end AllAtOnceMatrices

section TensorTrainAndALS

/-- Two-dimensional tensor-train representation
$\mathbf{x} = \sum_{\alpha = 1}^{r} x_\alpha^{(1)} \otimes x_\alpha^{(2)}$ packaged as a
`TensorTrain.TTDecomposition 2 ![m, n] ![1, r, 1] ℝ`. -/
def twoModeTT {m n : ℕ} (r : ℕ) (x1 : Fin r → Fin m → ℝ) (x2 : Fin r → Fin n → ℝ) :
    TensorTrain.TTDecomposition 2 ![m, n] ![1, r, 1] ℝ where
  cores := fun
    | ⟨0, _⟩ => fun _ i α ↦ x1 α i
    | ⟨1, _⟩ => fun α j _ ↦ x2 α j

/-- Definitional unfolding of `twoModeTT`. -/
theorem twoModeTT_def {m n : ℕ} (r : ℕ) (x1 : Fin r → Fin m → ℝ) (x2 : Fin r → Fin n → ℝ) :
    twoModeTT r x1 x2 =
      { cores := fun
          | ⟨0, _⟩ => fun _ i α ↦ x1 α i
          | ⟨1, _⟩ => fun α j _ ↦ x2 α j } := by rfl

@[simp, grind =]
theorem twoModeTT_cores_zero {m n : ℕ} (r : ℕ) (x1 : Fin r → Fin m → ℝ)
    (x2 : Fin r → Fin n → ℝ) (a : Fin 1) (i : Fin m) (α : Fin r) :
    (twoModeTT r x1 x2).cores 0 a i α = x1 α i := by rfl

@[simp, grind =]
theorem twoModeTT_cores_one {m n : ℕ} (r : ℕ) (x1 : Fin r → Fin m → ℝ)
    (x2 : Fin r → Fin n → ℝ) (α : Fin r) (j : Fin n) (b : Fin 1) :
    (twoModeTT r x1 x2).cores 1 α j b = x2 α j := by rfl

/-- Left boundary rank of `![1, r, 1]` is nonzero. -/
instance instNeZeroTwoModeTTZero (r : ℕ) : NeZero (![1, r, 1] 0) := ⟨one_ne_zero⟩

/-- Right boundary rank of `![1, r, 1]` is nonzero. -/
instance instNeZeroTwoModeTTLast (r : ℕ) : NeZero (![1, r, 1] (Fin.last 2)) := ⟨one_ne_zero⟩

/-- Evaluating `twoModeTT r x1 x2` yields the rank-`r` sum
$\sum_{\alpha} x_\alpha^{(1)}(i_0) x_\alpha^{(2)}(i_1)$. -/
theorem twoModeTT_eval {m n : ℕ} (r : ℕ) (x1 : Fin r → Fin m → ℝ) (x2 : Fin r → Fin n → ℝ)
    (i : (p : Fin 2) → Fin (![m, n] p)) :
    (twoModeTT r x1 x2).eval i = ∑ α : Fin r, x1 α (i 0) * x2 α (i 1) := by
  rw [TensorTrain.TTDecomposition.eval_def]
  simp only [TensorTrain.TTDecomposition.prefixMat_succ,
    TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply,
    TensorTrain.TTDecomposition.slice_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

section ALSDefs

variable {N loc : Type*} [Fintype N]

/-- Quadratic energy functional $J(x) = x^{\mathsf{T}} K x - 2 x^{\mathsf{T}} b$ minimized by the
alternating linear scheme (ALS) for a symmetric linear system $K x = b$. -/
def alsEnergy (K : Matrix N N ℝ) (b x : N → ℝ) : ℝ :=
  x ⬝ᵥ (K *ᵥ x) - 2 * (x ⬝ᵥ b)

/-- Definitional unfolding of `alsEnergy`. -/
theorem alsEnergy_def (K : Matrix N N ℝ) (b x : N → ℝ) :
    alsEnergy K b x = x ⬝ᵥ (K *ᵥ x) - 2 * (x ⬝ᵥ b) := by rfl

/-- Reduced ALS system matrix $X_{\neq k}^{\mathsf{T}} K X_{\neq k}$ for updating the $k$-th
tensor-train core. -/
def alsReducedMatrix (K : Matrix N N ℝ) (Xne : Matrix N loc ℝ) : Matrix loc loc ℝ :=
  Xneᵀ * K * Xne

/-- Definitional unfolding of `alsReducedMatrix`. -/
theorem alsReducedMatrix_def (K : Matrix N N ℝ) (Xne : Matrix N loc ℝ) :
    alsReducedMatrix K Xne = Xneᵀ * K * Xne := by rfl

/-- Symmetry of `alsReducedMatrix K Xne` when `K` is symmetric. -/
theorem isSymm_alsReducedMatrix {K : Matrix N N ℝ} (hK : K.IsSymm) (Xne : Matrix N loc ℝ) :
    (alsReducedMatrix K Xne).IsSymm := by
  rw [alsReducedMatrix_def, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    hK.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `alsReducedMatrix K Xne` when `K` is positive semidefinite. -/
theorem posSemidef_alsReducedMatrix [Finite loc] {K : Matrix N N ℝ} (hK : K.PosSemidef)
    (Xne : Matrix N loc ℝ) : (alsReducedMatrix K Xne).PosSemidef := by
  cases nonempty_fintype loc; rw [alsReducedMatrix_def]
  simpa [conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same Xne

/-- Positive definiteness of `alsReducedMatrix K Xne` when `K` is positive definite and `Xne` has
injective action `Xne.mulVec`. -/
theorem posDef_alsReducedMatrix [Fintype loc] {K : Matrix N N ℝ} (hK : K.PosDef)
    {Xne : Matrix N loc ℝ} (hX : Function.Injective Xne.mulVec) :
    (alsReducedMatrix K Xne).PosDef := by
  rw [alsReducedMatrix_def]
  simpa [conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same hX

/-- Reduced ALS right-hand side $X_{\neq k}^{\mathsf{T}} b$ for updating the $k$-th tensor-train
core. -/
def alsReducedRHS (Xne : Matrix N loc ℝ) (b : N → ℝ) : loc → ℝ :=
  Xneᵀ *ᵥ b

/-- Definitional unfolding of `alsReducedRHS`. -/
theorem alsReducedRHS_def (Xne : Matrix N loc ℝ) (b : N → ℝ) :
    alsReducedRHS Xne b = Xneᵀ *ᵥ b := by rfl

/-- Reduction of the global energy functional along the core-insertion map $x = X_{\neq k} c$:
$J(X_{\neq k} c) = c^{\mathsf{T}} (X_{\neq k}^{\mathsf{T}} K X_{\neq k}) c -
2 c^{\mathsf{T}} (X_{\neq k}^{\mathsf{T}} b)$. -/
theorem alsEnergy_mulVec [Fintype loc] (K : Matrix N N ℝ) (Xne : Matrix N loc ℝ) (b : N → ℝ)
    (c : loc → ℝ) :
    alsEnergy K b (Xne *ᵥ c) =
      alsEnergy (alsReducedMatrix K Xne) (alsReducedRHS Xne b) c := by
  rw [alsEnergy_def, alsEnergy_def, alsReducedMatrix_def, alsReducedRHS_def]
  congr 1
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm (Xne *ᵥ c), dotProduct_mulVec,
      mulVec_transpose, dotProduct_comm]
  · congr 1
    rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]

end ALSDefs

end TensorTrainAndALS

end AllAtOnceAndTT

end Papers.arxiv_2306_12736
