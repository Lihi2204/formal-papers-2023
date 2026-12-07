module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishan Chand, Henrik Rosenberger, Benjamin
   Sanderse, "A pressure-free long-time stable reduced-order model for two-dimensional
   Rayleigh-B\'enard convection", arXiv:2307.11422 (v2), https://arxiv.org/abs/2307.11422v2, DOI:
   https://doi.org/10.1063/5.0168857. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Papers.arxiv_2307_11422.StaggeredFOM

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian

/-!
# Pressure-Free Energy-Stable POD-Galerkin ROM for 2D Rayleigh–Bénard Convection

Formalizes the weighted POD-Galerkin reduced-order model (ROM), the pressure-free property, the
retention of convective skew-symmetry and diffusive dissipativity, dimension-independent long-time
nonlinear energy stability via Grönwall bounds, and the POD error splitting from Sections 3–4 of
K. Chand, H. Rosenberger, and B. Sanderse (`arXiv:2307.11422v2`).

## Main declarations

- `RbcPodBasis`: $\Omega_V$- and $\Omega_\theta$-orthonormal POD bases $\Phi \in \mathbb{R}^{N_V
  \times M_V}$, $\Psi \in \mathbb{R}^{N_\theta \times M_\theta}$ (`Matrix.IsQOrthonormal`) with
  divergence-free velocity basis columns $M \Phi = 0$ (Section 3.1).
- `RbcPodBasis.pressure_proj_eq_zero`: $\Phi^\top G = 0$, rendering the POD-Galerkin ROM
  pressure-free (Section 3.1, Eq. 18).
- `RbcRom`: projected ROM operators $(\hat{C}_V, \hat{C}_\theta, \hat{D}_V, \hat{D}_\theta,
  \hat{A}, \hat{y}_A, \hat{y}_D)$ (`eqn:rom_mom_semidiscrete`–`eqn:rom_energy_semidiscrete`).
- `RbcRom.convV_skew`, `RbcRom.convT_skew`, `RbcRom.convV_energy_zero`, `RbcRom.convT_energy_zero`:
  exact preservation of momentum and temperature skew-symmetry upon projection (Section 3.2,
  Eqs. 19–22).
- `RbcRom.neg_diffV_posSemidef`, `RbcRom.neg_diffT_posSemidef`: exact preservation of viscous and
  thermal dissipativity (`Dynamics.congruence_posSemidef`).
- `RbcRom.IsSolution`, `RbcRom.kineticEnergy_hasDerivAt`, `RbcRom.internalEnergy_hasDerivAt`,
  `RbcRom.homogeneous_internalEnergy_antitone`, `RbcRom.totalEnergy_gronwall_bound`:
  dimension-independent long-time kinetic and thermal energy stability for all mode counts
  $M_V, M_\theta$ via Grönwall bounds.
- `pod_error_decomposition`, `pod_error_pythagorean`, `pod_best_approx_le_l2_error`: error
  splitting $V_r^n - V_h^n = (V_r^n - V_{\mathrm{best}}^n) + (V_{\mathrm{best}}^n - V_h^n)$
  and best-approximation optimality in the $\Omega_h$-norm (`\label{Eq:error_split}`, reusing
  `Matrix.IsQOrthonormal.qNorm_sub_qOrthProj_le`).

## Source correspondence

- `main_revision2_onefile.tex`:
  - Section 3.1 (`\label{eqn:ansatz}`, Eqs. 16–18): POD-Galerkin
    ansatz, $\Omega$-orthogonality, pressure-free elimination $\Phi^\top G = 0$, and projected ROM.
  - Section 3.2 (`\label{sec:ROM_stability}`, Eqs. 19–22): skew-symmetry retention and long-time
    nonlinear energy stability independent of ROM dimension.
  - Section 4.1: temporal vs. basis error
    decomposition and weighted best-approximation error.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_11422

open Matrix

/-- Weighted POD basis $(\Phi, \Psi)$ for velocity and temperature (`\label{eqn:ansatz}`–Eq. 16,
Section 3.1): $\Phi^\top \Omega_V \Phi = I$, $\Psi^\top \Omega_\theta \Psi = I$, and every POD
velocity mode is discretely divergence-free ($M \Phi = 0$). -/
@[ext]
structure RbcPodBasis {nV nP nT : Type*} [Fintype nV] [Fintype nP] [Fintype nT]
    (F : RbcSemiDiscreteFom nV nP nT) (mV mT : Type*)
    [Fintype mV] [Fintype mT] [DecidableEq mV] [DecidableEq mT] where
  /-- Velocity POD basis matrix $\Phi \in \mathbb{R}^{N_V \times M_V}$. -/
  phi : Matrix nV mV ℝ
  /-- Temperature POD basis matrix $\Psi \in \mathbb{R}^{N_\theta \times M_\theta}$. -/
  psi : Matrix nT mT ℝ
  /-- Weighted orthonormality $\Phi^\top \Omega_V \Phi = I$. -/
  phi_ortho : Matrix.IsQOrthonormal F.omegaV phi
  /-- Weighted orthonormality $\Psi^\top \Omega_\theta \Psi = I$. -/
  psi_ortho : Matrix.IsQOrthonormal F.omegaT psi
  /-- Divergence-free POD velocity modes $M \Phi = 0$ (inherited from divergence-free FOM
  snapshots). -/
  div_phi_eq_zero : F.divOp * phi = 0

namespace RbcPodBasis

section Properties

variable {nV nP nT mV mT : Type*}
variable [Fintype nV] [Fintype nP] [Fintype nT]
variable [Fintype mV] [Fintype mT] [DecidableEq mV] [DecidableEq mT]
variable {F : RbcSemiDiscreteFom nV nP nT} (B : RbcPodBasis F mV mT)

/-- Every reconstructed ROM velocity field $V_r = \Phi a$ is discretely divergence-free:
$M (\Phi a) = 0$ (Section 3.1). -/
theorem div_phi_mulVec (a : mV → ℝ) : F.divOp *ᵥ (B.phi *ᵥ a) = 0 := by
  rw [mulVec_mulVec, B.div_phi_eq_zero, zero_mulVec]

/-- Pressure-gradient elimination $\Phi^\top G = 0$ (Section 3.1): since $G = -M^\top$ and
$M \Phi = 0$, the pressure gradient term vanishes identically in the Galerkin projection. -/
theorem pressure_proj_eq_zero : B.phiᵀ * F.gradOp = 0 := by
  calc
    B.phiᵀ * F.gradOp = B.phiᵀ * (-F.divOpᵀ) := by rw [F.grad_eq_neg_div_transpose]
    _ = -(B.phiᵀ * F.divOpᵀ) := by rw [Matrix.mul_neg]
    _ = -(F.divOp * B.phi)ᵀ := by rw [Matrix.transpose_mul]
    _ = -(0 : Matrix nP mV ℝ)ᵀ := by rw [B.div_phi_eq_zero]
    _ = 0 := by simp

/-- Projected pressure gradient force on any pressure field $p_h$ vanishes:
$\Phi^\top (G p_h) = 0$. -/
theorem pressure_proj_mulVec (p : nP → ℝ) : B.phiᵀ *ᵥ (F.gradOp *ᵥ p) = 0 := by
  rw [mulVec_mulVec, B.pressure_proj_eq_zero, zero_mulVec]

/-- Velocity POD best-approximation projection $V_{\mathrm{best}} = \Phi \Phi^\top \Omega_V V_h$. -/
def bestApproxVel (V : nV → ℝ) : nV → ℝ :=
  Matrix.qOrthProj F.omegaV B.phi *ᵥ V

theorem bestApproxVel_def (V : nV → ℝ) :
    B.bestApproxVel V = Matrix.qOrthProj F.omegaV B.phi *ᵥ V := rfl

theorem bestApproxVel_eq_phi_mul (V : nV → ℝ) :
    B.bestApproxVel V = B.phi *ᵥ (B.phiᵀ *ᵥ (F.omegaV *ᵥ V)) := by
  rw [bestApproxVel, Matrix.qOrthProj_def, ← mulVec_mulVec, ← mulVec_mulVec]

/-- Total kinetic energy of reconstructed ROM velocity $\Phi a$ equals $\frac{1}{2} \|a\|_2^2$
via $\Phi^\top \Omega_V \Phi = I$. -/
theorem kineticEnergy_phi_mulVec (a : mV → ℝ) :
    F.kineticEnergy (B.phi *ᵥ a) = (1 / 2 : ℝ) * dotProduct a a := by
  rw [F.kineticEnergy_def, B.phi_ortho.qNormSq_mulVec]

/-- Total thermal energy of reconstructed ROM temperature $\Psi b$ equals $\frac{1}{2} \|b\|_2^2$
via $\Psi^\top \Omega_\theta \Psi = I$. -/
theorem internalEnergy_psi_mulVec (b : mT → ℝ) :
    F.internalEnergy (B.psi *ᵥ b) = (1 / 2 : ℝ) * dotProduct b b := by
  rw [F.internalEnergy_def, B.psi_ortho.qNormSq_mulVec]

end Properties

end RbcPodBasis

/-- Projected pressure-free POD-Galerkin reduced-order model (ROM) derived from a FOM `F` and
weighted POD basis `B` (`\label{eqn:rom_mom_semidiscrete}`, Section 3.1). -/
@[ext]
structure RbcRom {nV nP nT mV mT : Type*}
    [Fintype nV] [Fintype nP] [Fintype nT]
    [Fintype mV] [Fintype mT] [DecidableEq mV] [DecidableEq mT]
    (F : RbcSemiDiscreteFom nV nP nT) (B : RbcPodBasis F mV mT) where
  /-- Projected momentum convection matrix $\hat{C}_V(a) = \Phi^\top \tilde{C}_V(\Phi a) \Phi$. -/
  convVHat : (mV → ℝ) → Matrix mV mV ℝ
  /-- Projected temperature convection matrix $\hat{C}_\theta(a) =
  \Psi^\top \tilde{C}_\theta(\Phi a) \Psi$. -/
  convTHat : (mV → ℝ) → Matrix mT mT ℝ
  /-- Projected velocity diffusion matrix $\hat{D}_V = \Phi^\top D_V \Phi$. -/
  diffVHat : Matrix mV mV ℝ
  /-- Projected temperature diffusion matrix $\hat{D}_\theta = \Psi^\top D_\theta \Psi$. -/
  diffTHat : Matrix mT mT ℝ
  /-- Projected buoyancy coupling matrix $\hat{A} = \Phi^\top A \Psi$. -/
  buoyAvgHat : Matrix mV mT ℝ
  /-- Projected momentum boundary vector $\hat{y}_A = \Phi^\top y_A$. -/
  bcAHat : mV → ℝ
  /-- Projected thermal boundary vector $\hat{y}_D = \Psi^\top y_D$. -/
  bcDHat : mT → ℝ
  /-- Definition of $\hat{C}_V(a)$. -/
  convVHat_eq : ∀ a, convVHat a = B.phiᵀ * F.convV (B.phi *ᵥ a) * B.phi
  /-- Definition of $\hat{C}_\theta(a)$. -/
  convTHat_eq : ∀ a, convTHat a = B.psiᵀ * F.convT (B.phi *ᵥ a) * B.psi
  /-- Definition of $\hat{D}_V$. -/
  diffVHat_eq : diffVHat = B.phiᵀ * F.diffV * B.phi
  /-- Definition of $\hat{D}_\theta$. -/
  diffTHat_eq : diffTHat = B.psiᵀ * F.diffT * B.psi
  /-- Definition of $\hat{A}$. -/
  buoyAvgHat_eq : buoyAvgHat = B.phiᵀ * F.buoyAvg * B.psi
  /-- Definition of $\hat{y}_A$. -/
  bcAHat_eq : bcAHat = B.phiᵀ *ᵥ F.bcA
  /-- Definition of $\hat{y}_D$. -/
  bcDHat_eq : bcDHat = B.psiᵀ *ᵥ F.bcD

/-- Canonical POD-Galerkin ROM constructed directly by projecting `F` onto `B` (Section 3.1). -/
def RbcPodBasis.projectFom {nV nP nT mV mT : Type*}
    [Fintype nV] [Fintype nP] [Fintype nT]
    [Fintype mV] [Fintype mT] [DecidableEq mV] [DecidableEq mT]
    (F : RbcSemiDiscreteFom nV nP nT) (B : RbcPodBasis F mV mT) : RbcRom F B where
  convVHat a := B.phiᵀ * F.convV (B.phi *ᵥ a) * B.phi
  convTHat a := B.psiᵀ * F.convT (B.phi *ᵥ a) * B.psi
  diffVHat := B.phiᵀ * F.diffV * B.phi
  diffTHat := B.psiᵀ * F.diffT * B.psi
  buoyAvgHat := B.phiᵀ * F.buoyAvg * B.psi
  bcAHat := B.phiᵀ *ᵥ F.bcA
  bcDHat := B.psiᵀ *ᵥ F.bcD
  convVHat_eq _ := rfl
  convTHat_eq _ := rfl
  diffVHat_eq := rfl
  diffTHat_eq := rfl
  buoyAvgHat_eq := rfl
  bcAHat_eq := rfl
  bcDHat_eq := rfl

namespace RbcRom

section StabilityStructure

variable {nV nP nT mV mT : Type*}
variable [Fintype nV] [Fintype nP] [Fintype nT]
variable [Fintype mV] [Fintype mT] [DecidableEq mV] [DecidableEq mT]
variable {F : RbcSemiDiscreteFom nV nP nT} {B : RbcPodBasis F mV mT} (R : RbcRom F B)

/-- Skew-symmetry of projected momentum convection (`\label{sec:ROM_stability}`, Eq. 19):
$(\Phi^\top \tilde{C}_V(\Phi a) \Phi)^\top = -\Phi^\top \tilde{C}_V(\Phi a) \Phi$ for all
reduced states $a \in \mathbb{R}^{M_V}$. -/
theorem convV_skew (a : mV → ℝ) : (R.convVHat a)ᵀ = -(R.convVHat a) := by
  rw [R.convVHat_eq a]
  exact Dynamics.congruence_skewSymm (F.convV_skew (B.phi *ᵥ a) (B.div_phi_mulVec a)) B.phi

/-- Zero kinetic-energy contribution of projected momentum convection
$a^\top \hat{C}_V(a) a = 0$ (`\label{sec:ROM_stability}`, Eq. 20). -/
theorem convV_energy_zero (a : mV → ℝ) :
    dotProduct a (R.convVHat a *ᵥ a) = 0 :=
  dotProduct_mulVec_zero_of_skew (R.convV_skew a) a

/-- Skew-symmetry of projected temperature convection (`\label{sec:ROM_stability}`, Eq. 21):
$(\Psi^\top \tilde{C}_\theta(\Phi a) \Psi)^\top = -\Psi^\top \tilde{C}_\theta(\Phi a) \Psi$
for all $a \in \mathbb{R}^{M_V}$. -/
theorem convT_skew (a : mV → ℝ) : (R.convTHat a)ᵀ = -(R.convTHat a) := by
  rw [R.convTHat_eq a]
  exact Dynamics.congruence_skewSymm (F.convT_skew (B.phi *ᵥ a) (B.div_phi_mulVec a)) B.psi

/-- Zero thermal-variance contribution of projected temperature convection
$b^\top \hat{C}_\theta(a) b = 0$ (`\label{sec:ROM_stability}`, Eq. 22). -/
theorem convT_energy_zero (a : mV → ℝ) (b : mT → ℝ) :
    dotProduct b (R.convTHat a *ᵥ b) = 0 :=
  dotProduct_mulVec_zero_of_skew (R.convT_skew a) b

/-- Preservation of viscous dissipativity under Galerkin projection: $-\hat{D}_V \succeq 0$. -/
theorem neg_diffV_posSemidef : (-R.diffVHat).PosSemidef := by
  have h : -R.diffVHat = B.phiᵀ * (-F.diffV) * B.phi := by
    rw [R.diffVHat_eq]
    simp [Matrix.mul_neg, Matrix.neg_mul]
  rw [h]
  exact Dynamics.congruence_posSemidef F.neg_diffV_posSemidef B.phi

/-- Non-positivity of projected viscous quadratic form $a^\top \hat{D}_V a \le 0$. -/
theorem diffV_nonpos (a : mV → ℝ) : dotProduct a (R.diffVHat *ᵥ a) ≤ 0 := by
  have h := R.neg_diffV_posSemidef.dotProduct_mulVec_nonneg a
  simp only [star_trivial, neg_mulVec, dotProduct_neg] at h
  linarith

/-- Preservation of thermal dissipativity under Galerkin projection:
$-\hat{D}_\theta \succeq 0$. -/
theorem neg_diffT_posSemidef : (-R.diffTHat).PosSemidef := by
  have h : -R.diffTHat = B.psiᵀ * (-F.diffT) * B.psi := by
    rw [R.diffTHat_eq]
    simp [Matrix.mul_neg, Matrix.neg_mul]
  rw [h]
  exact Dynamics.congruence_posSemidef F.neg_diffT_posSemidef B.psi

/-- Non-positivity of projected thermal diffusion quadratic form
$b^\top \hat{D}_\theta b \le 0$. -/
theorem diffT_nonpos (b : mT → ℝ) : dotProduct b (R.diffTHat *ᵥ b) ≤ 0 := by
  have h := R.neg_diffT_posSemidef.dotProduct_mulVec_nonneg b
  simp only [star_trivial, neg_mulVec, dotProduct_neg] at h
  linarith

/-- Reduced kinetic energy $K_r(a) = \frac{1}{2} \|a\|_2^2 = K_h(\Phi a)$. -/
noncomputable def kineticEnergy (_R : RbcRom F B) (a : mV → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct a a

theorem kineticEnergy_def (a : mV → ℝ) :
    R.kineticEnergy a = (1 / 2 : ℝ) * dotProduct a a := rfl

theorem kineticEnergy_nonneg (a : mV → ℝ) : 0 ≤ R.kineticEnergy a :=
  mul_nonneg (by norm_num) (dotProduct_self_star_nonneg a)

/-- Reduced thermal energy $\Theta_r(b) = \frac{1}{2} \|b\|_2^2 = \Theta_h(\Psi b)$. -/
noncomputable def internalEnergy (_R : RbcRom F B) (b : mT → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct b b

theorem internalEnergy_def (b : mT → ℝ) :
    R.internalEnergy b = (1 / 2 : ℝ) * dotProduct b b := rfl

theorem internalEnergy_nonneg (b : mT → ℝ) : 0 ≤ R.internalEnergy b :=
  mul_nonneg (by norm_num) (dotProduct_self_star_nonneg b)

/-- Operator norm squared bound for the projected buoyancy matrix $\hat{A}$:
$|a^\top (\hat{A} b)| \le \|\hat{A}\|_F \|a\|_2 \|b\|_2$, via Cauchy–Schwarz. -/
noncomputable def buoyBound : ℝ :=
  Real.sqrt (∑ i : mV, ∑ j : mT, R.buoyAvgHat i j ^ 2)

theorem buoyBound_nonneg : 0 ≤ R.buoyBound :=
  Real.sqrt_nonneg _

theorem abs_dotProduct_buoyAvgHat_le (a : mV → ℝ) (b : mT → ℝ) :
    |dotProduct a (R.buoyAvgHat *ᵥ b)| ≤
      R.buoyBound * Real.sqrt (dotProduct a a) * Real.sqrt (dotProduct b b) := by
  have h_cs_outer :
      |∑ i : mV, a i * (R.buoyAvgHat *ᵥ b) i| ≤
        Real.sqrt (∑ i : mV, a i ^ 2) * Real.sqrt (∑ i : mV, (R.buoyAvgHat *ᵥ b) i ^ 2) := by
    have hsq :
        (∑ i : mV, a i * (R.buoyAvgHat *ᵥ b) i) ^ 2 ≤
          (∑ i : mV, a i ^ 2) * (∑ i : mV, (R.buoyAvgHat *ᵥ b) i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (R.buoyAvgHat *ᵥ b)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at hsqrt
    exact hsqrt
  have h_row_sq : ∀ i : mV,
      (R.buoyAvgHat *ᵥ b) i ^ 2 ≤ (∑ j : mT, R.buoyAvgHat i j ^ 2) * dotProduct b b := by
    intro i
    have hrow := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ R.buoyAvgHat i j) b
    simpa [mulVec, dotProduct, pow_two] using hrow
  have h_sum_row :
      ∑ i : mV, (R.buoyAvgHat *ᵥ b) i ^ 2 ≤ R.buoyBound ^ 2 * dotProduct b b := by
    have h_sq_bound : R.buoyBound ^ 2 = ∑ i : mV, ∑ j : mT, R.buoyAvgHat i j ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [h_sq_bound, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ h_row_sq i
  have h_sqrt_row :
      Real.sqrt (∑ i : mV, (R.buoyAvgHat *ᵥ b) i ^ 2) ≤
        R.buoyBound * Real.sqrt (dotProduct b b) := by
    have h1 := Real.sqrt_le_sqrt h_sum_row
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq R.buoyBound_nonneg] at h1
    exact h1
  have h_dot_a : dotProduct a a = ∑ i : mV, a i ^ 2 := by
    simp [dotProduct, sq]
  calc
    |dotProduct a (R.buoyAvgHat *ᵥ b)|
        = |∑ i : mV, a i * (R.buoyAvgHat *ᵥ b) i| := by rfl
    _ ≤ Real.sqrt (∑ i : mV, a i ^ 2) * Real.sqrt (∑ i : mV, (R.buoyAvgHat *ᵥ b) i ^ 2) :=
        h_cs_outer
    _ ≤ Real.sqrt (∑ i : mV, a i ^ 2) * (R.buoyBound * Real.sqrt (dotProduct b b)) :=
        mul_le_mul_of_nonneg_left h_sqrt_row (Real.sqrt_nonneg _)
    _ = R.buoyBound * Real.sqrt (dotProduct a a) * Real.sqrt (dotProduct b b) := by
        rw [h_dot_a]; ring

end StabilityStructure

section DynamicsAndStability

variable {nV nP nT mV mT : Type*}
variable [Fintype nV] [Fintype nP] [Fintype nT]
variable [Fintype mV] [Fintype mT] [DecidableEq mV] [DecidableEq mT]
variable {F : RbcSemiDiscreteFom nV nP nT} {B : RbcPodBasis F mV mT}
variable (R : RbcRom F B) (params : RbcParameters)

/-- Pressure-free POD-Galerkin ROM ODE system:
- $\frac{da}{dt} = -\hat{C}_V(a) a + \sqrt{\mathrm{Pr}/\mathrm{Ra}}\,\hat{D}_V a +
  (\hat{A} b + \hat{y}_A)$,
- $\frac{db}{dt} = -\hat{C}_\theta(a) b + \frac{1}{\sqrt{\mathrm{Pr}\,\mathrm{Ra}}}\,
  (\hat{D}_\theta b + \hat{y}_D)$. -/
structure IsSolution (a a' : ℝ → mV → ℝ) (b b' : ℝ → mT → ℝ) (I : Set ℝ) : Prop where
  /-- Time-differentiability of velocity modal coefficients $a(t)$. -/
  hasDerivAt_a : ∀ t ∈ I, ∀ i, HasDerivAt (fun s ↦ a s i) (a' t i) t
  /-- Time-differentiability of temperature modal coefficients $b(t)$. -/
  hasDerivAt_b : ∀ t ∈ I, ∀ j, HasDerivAt (fun s ↦ b s j) (b' t j) t
  /-- Projected pressure-free momentum equation. -/
  momentum : ∀ t ∈ I, a' t =
    -(R.convVHat (a t) *ᵥ a t) + params.viscCoeff • (R.diffVHat *ᵥ a t) +
      (R.buoyAvgHat *ᵥ b t + R.bcAHat)
  /-- Projected temperature equation. -/
  energy : ∀ t ∈ I, b' t =
    -(R.convTHat (a t) *ᵥ b t) + params.diffCoeff • (R.diffTHat *ᵥ b t + R.bcDHat)

private lemma hasDerivAt_half_dot_self {ι : Type*} [Fintype ι]
    {x x' : ℝ → ι → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (x' t i) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * dotProduct (x s) (x s))
      (dotProduct (x t) (x' t)) t := by
  classical
  have h1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Matrix.qNormSq (1 : Matrix ι ι ℝ) (x s))
      (dotProduct (x t) ((1 : Matrix ι ι ℝ) *ᵥ x' t)) t :=
    hasDerivAt_half_qNormSq (Matrix.isHermitian_one (n := ι)) hx
  simpa [Matrix.qNormSq_one, one_mulVec] using h1

/-- Exact ROM kinetic-energy balance (Section 3.2): projected convective terms cancel identically
so $\frac{d}{dt}\left(\frac{1}{2}\|a\|_2^2\right) = \sqrt{\mathrm{Pr}/\mathrm{Ra}}\,a^\top
\hat{D}_V a + a^\top (\hat{A} b + \hat{y}_A)$. -/
theorem kineticEnergy_hasDerivAt {a a' : ℝ → mV → ℝ} {b b' : ℝ → mT → ℝ} {I : Set ℝ}
    (hsol : R.IsSolution params a a' b b' I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ R.kineticEnergy (a s))
      (params.viscCoeff * dotProduct (a t) (R.diffVHat *ᵥ a t) +
        dotProduct (a t) (R.buoyAvgHat *ᵥ b t + R.bcAHat)) t := by
  have h_deriv := hasDerivAt_half_dot_self (hsol.hasDerivAt_a t ht)
  have h_eq : dotProduct (a t) (a' t) =
      params.viscCoeff * dotProduct (a t) (R.diffVHat *ᵥ a t) +
        dotProduct (a t) (R.buoyAvgHat *ᵥ b t + R.bcAHat) := by
    rw [hsol.momentum t ht]
    have hc := R.convV_energy_zero (a t)
    simp only [dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    rw [hc]
    ring
  simpa [kineticEnergy, h_eq] using h_deriv

/-- Exact ROM thermal-energy balance (Section 3.2): projected convective terms cancel identically
so $\frac{d}{dt}\left(\frac{1}{2}\|b\|_2^2\right) = \frac{1}{\sqrt{\mathrm{Pr}\,\mathrm{Ra}}}\,
b^\top (\hat{D}_\theta b + \hat{y}_D)$. -/
theorem internalEnergy_hasDerivAt {a a' : ℝ → mV → ℝ} {b b' : ℝ → mT → ℝ} {I : Set ℝ}
    (hsol : R.IsSolution params a a' b b' I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ R.internalEnergy (b s))
      (params.diffCoeff *
        (dotProduct (b t) (R.diffTHat *ᵥ b t) + dotProduct (b t) R.bcDHat)) t := by
  have h_deriv := hasDerivAt_half_dot_self (hsol.hasDerivAt_b t ht)
  have h_eq : dotProduct (b t) (b' t) =
      params.diffCoeff * (dotProduct (b t) (R.diffTHat *ᵥ b t) + dotProduct (b t) R.bcDHat) := by
    rw [hsol.energy t ht]
    have hc := R.convT_energy_zero (a t) (b t)
    simp only [dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    rw [hc]
    ring
  simpa [internalEnergy, h_eq] using h_deriv

private lemma abs_dotProduct_le_sqrt_mul {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |dotProduct x y| ≤ Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
  have hsq : (∑ i : ι, x i * y i) ^ 2 ≤ (∑ i : ι, x i ^ 2) * (∑ i : ι, y i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsqrt
  simpa [dotProduct, sq] using hsqrt

private lemma sqrt_dot_mul_le_energy_add_one {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |dotProduct x y| ≤ (1 / 2 : ℝ) * dotProduct x x + (1 / 2 : ℝ) * dotProduct y y := by
  have h_cs := abs_dotProduct_le_sqrt_mul x y
  have h_am := two_mul_le_add_sq (Real.sqrt (dotProduct x x)) (Real.sqrt (dotProduct y y))
  have hx0 : 0 ≤ dotProduct x x := dotProduct_self_star_nonneg x
  have hy0 : 0 ≤ dotProduct y y := dotProduct_self_star_nonneg y
  rw [Real.sq_sqrt hx0, Real.sq_sqrt hy0] at h_am
  linarith

private lemma liminf_slope_lt_of_hasDerivAt {f : ℝ → ℝ} {f' t r : ℝ}
    (hd : HasDerivAt f f' t) (hr : f' < r) :
    ∃ᶠ z in nhdsWithin t (Set.Ioi t), (z - t)⁻¹ * (f z - f t) < r := by
  have h_slope : Filter.Tendsto (fun z ↦ (z - t)⁻¹ * (f z - f t))
      (nhdsWithin t (Set.Ioi t)) (nhds f') := by
    have h1 := hd.hasDerivWithinAt (s := Set.Ici t)
    rw [hasDerivWithinAt_iff_tendsto_slope] at h1
    have h2 : nhdsWithin t (Set.Ioi t) ≤ nhdsWithin t (Set.Ici t \ {t}) := by
      refine nhdsWithin_mono t ?_
      intro z hz
      exact ⟨le_of_lt hz, ne_of_gt hz⟩
    have h_eq : slope f t = fun z ↦ (z - t)⁻¹ * (f z - f t) := by
      ext z
      simp [slope, vsub_eq_sub, smul_eq_mul]
    rw [← h_eq]
    exact h1.mono_left h2
  exact (h_slope.eventually (gt_mem_nhds hr)).frequently

/-- Total ROM energy $E_r(a, b) = K_r(a) + \Theta_r(b) = \frac{1}{2}(\|a\|_2^2 + \|b\|_2^2)$. -/
noncomputable def totalEnergy (a : mV → ℝ) (b : mT → ℝ) : ℝ :=
  R.kineticEnergy a + R.internalEnergy b

theorem totalEnergy_def (a : mV → ℝ) (b : mT → ℝ) :
    R.totalEnergy a b = R.kineticEnergy a + R.internalEnergy b := rfl

theorem totalEnergy_nonneg (a : mV → ℝ) (b : mT → ℝ) : 0 ≤ R.totalEnergy a b :=
  add_nonneg (R.kineticEnergy_nonneg a) (R.internalEnergy_nonneg b)

/-- Dimension-independent Grönwall growth rate for the combined energy $E_r(t)$:
$\kappa = 2 \|\hat{A}\|_F + 1 + \frac{1}{\sqrt{\mathrm{Pr}\,\mathrm{Ra}}}$ (bounding buoyancy
and inhomogeneous Dirichlet work). -/
noncomputable def energyGrowthRate : ℝ :=
  2 * R.buoyBound + 1 + params.diffCoeff

/-- Dimension-independent forcing constant for boundary terms $\hat{y}_A, \hat{y}_D$. -/
noncomputable def boundaryForcingBound : ℝ :=
  (1 / 2 : ℝ) * dotProduct R.bcAHat R.bcAHat +
    params.diffCoeff * ((1 / 2 : ℝ) * dotProduct R.bcDHat R.bcDHat)

/-- Long-time monotonicity of homogeneous thermal energy (Section 3.2):
for any modal dimension $M_\theta$ and any finite interval $[0, T]$, when $\hat{y}_D = 0$, the
reduced thermal energy $\Theta_r(t)$ is non-increasing: $\Theta_r(t) \le \Theta_r(0)$. -/
theorem homogeneous_internalEnergy_antitone {a a' : ℝ → mV → ℝ} {b b' : ℝ → mT → ℝ}
    {T : ℝ} (hsol : R.IsSolution params a a' b b' (Set.Icc 0 T))
    (hbc : R.bcDHat = 0) :
    ∀ t ∈ Set.Icc 0 T, R.internalEnergy (b t) ≤ R.internalEnergy (b 0) := by
  have hderiv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt (fun s ↦ R.internalEnergy (b s))
        (params.diffCoeff * dotProduct (b t) (R.diffTHat *ᵥ b t)) t := by
    intro t ht
    have hd := R.internalEnergy_hasDerivAt params hsol (Set.Ico_subset_Icc_self ht)
    simpa [hbc] using hd
  have hcont : ContinuousOn (fun s ↦ R.internalEnergy (b s)) (Set.Icc 0 T) := by
    intro t ht
    exact (R.internalEnergy_hasDerivAt params hsol ht).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Set.Ico 0 T,
      params.diffCoeff * dotProduct (b t) (R.diffTHat *ᵥ b t) ≤
        0 * R.internalEnergy (b t) + 0 := by
    intro t _
    have hdiss := mul_nonpos_of_nonneg_of_nonpos params.diffCoeff_nonneg (R.diffT_nonpos (b t))
    linarith
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hcont
    (fun t ht r hr ↦ liminf_slope_lt_of_hasDerivAt (hderiv t ht) hr) le_rfl hbound
  intro t ht
  simpa [gronwallBound_K0] using hgron t ht

/-- Dimension-independent Grönwall energy bound for the full non-isothermal pressure-free ROM
(Section 3.2): on $[0, T]$, the combined modal energy $E_r(t) = K_r(t) + \Theta_r(t)$ satisfies
$E_r(t) \le \mathrm{gronwallBound}(E_r(0), \kappa, \varepsilon, t)$, proving unconditional
absence of finite-time blow-up for every mode count $M_V, M_\theta$. -/
theorem totalEnergy_gronwall_bound {a a' : ℝ → mV → ℝ} {b b' : ℝ → mT → ℝ}
    {T : ℝ} (hsol : R.IsSolution params a a' b b' (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      R.totalEnergy (a t) (b t) ≤
        gronwallBound (R.totalEnergy (a 0) (b 0)) (R.energyGrowthRate params)
          (R.boundaryForcingBound params) t := by
  let E := fun s ↦ R.totalEnergy (a s) (b s)
  let E' := fun t ↦
    params.viscCoeff * dotProduct (a t) (R.diffVHat *ᵥ a t) +
      dotProduct (a t) (R.buoyAvgHat *ᵥ b t + R.bcAHat) +
      params.diffCoeff * (dotProduct (b t) (R.diffTHat *ᵥ b t) + dotProduct (b t) R.bcDHat)
  have hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (E' t) t := fun t ht ↦
    (R.kineticEnergy_hasDerivAt params hsol ht).add (R.internalEnergy_hasDerivAt params hsol ht)
  have hcont : ContinuousOn E (Set.Icc 0 T) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Set.Ico 0 T,
      E' t ≤ R.energyGrowthRate params * E t + R.boundaryForcingBound params := by
    intro t _
    have hdv : params.viscCoeff * dotProduct (a t) (R.diffVHat *ᵥ a t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos params.viscCoeff_nonneg (R.diffV_nonpos (a t))
    have hdt : params.diffCoeff * dotProduct (b t) (R.diffTHat *ᵥ b t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos params.diffCoeff_nonneg (R.diffT_nonpos (b t))
    have h_buoy : |dotProduct (a t) (R.buoyAvgHat *ᵥ b t)| ≤
        R.buoyBound * (dotProduct (a t) (a t) + dotProduct (b t) (b t)) := by
      have h1 := R.abs_dotProduct_buoyAvgHat_le (a t) (b t)
      have h_am := two_mul_le_add_sq (Real.sqrt (dotProduct (a t) (a t)))
        (Real.sqrt (dotProduct (b t) (b t)))
      have ha_sq : Real.sqrt (dotProduct (a t) (a t)) ^ 2 = dotProduct (a t) (a t) :=
        Real.sq_sqrt (dotProduct_self_star_nonneg (a t))
      have hb_sq : Real.sqrt (dotProduct (b t) (b t)) ^ 2 = dotProduct (b t) (b t) :=
        Real.sq_sqrt (dotProduct_self_star_nonneg (b t))
      rw [ha_sq, hb_sq] at h_am
      have h_half : Real.sqrt (dotProduct (a t) (a t)) * Real.sqrt (dotProduct (b t) (b t)) ≤
          dotProduct (a t) (a t) + dotProduct (b t) (b t) := by
        have h_nonneg : 0 ≤ dotProduct (a t) (a t) + dotProduct (b t) (b t) :=
          add_nonneg (dotProduct_self_star_nonneg _) (dotProduct_self_star_nonneg _)
        linarith
      calc
        |dotProduct (a t) (R.buoyAvgHat *ᵥ b t)|
            ≤ R.buoyBound * (Real.sqrt (dotProduct (a t) (a t)) *
                Real.sqrt (dotProduct (b t) (b t))) := by
              simpa [mul_assoc] using h1
        _ ≤ R.buoyBound * (dotProduct (a t) (a t) + dotProduct (b t) (b t)) :=
            mul_le_mul_of_nonneg_left h_half R.buoyBound_nonneg
    have h_bcA := sqrt_dot_mul_le_energy_add_one (a t) R.bcAHat
    have h_bcD := sqrt_dot_mul_le_energy_add_one (b t) R.bcDHat
    have h_a_le : dotProduct (a t) (a t) + dotProduct (b t) (b t) = 2 * E t := by
      simp [E, totalEnergy, kineticEnergy, internalEnergy]; ring
    have h_a_only : (1 / 2 : ℝ) * dotProduct (a t) (a t) ≤ E t := by
      change R.kineticEnergy (a t) ≤ R.kineticEnergy (a t) + R.internalEnergy (b t)
      exact le_add_of_nonneg_right (R.internalEnergy_nonneg (b t))
    have h_b_only : params.diffCoeff * ((1 / 2 : ℝ) * dotProduct (b t) (b t)) ≤
        params.diffCoeff * E t := by
      refine mul_le_mul_of_nonneg_left ?_ params.diffCoeff_nonneg
      change R.internalEnergy (b t) ≤ R.kineticEnergy (a t) + R.internalEnergy (b t)
      exact le_add_of_nonneg_left (R.kineticEnergy_nonneg (a t))
    have h_buoy_le : dotProduct (a t) (R.buoyAvgHat *ᵥ b t) ≤ 2 * R.buoyBound * E t := by
      calc
        dotProduct (a t) (R.buoyAvgHat *ᵥ b t)
            ≤ |dotProduct (a t) (R.buoyAvgHat *ᵥ b t)| := le_abs_self _
        _ ≤ R.buoyBound * (dotProduct (a t) (a t) + dotProduct (b t) (b t)) := h_buoy
        _ = 2 * R.buoyBound * E t := by rw [h_a_le]; ring
    have h_bcA_le : dotProduct (a t) R.bcAHat ≤
        E t + (1 / 2 : ℝ) * dotProduct R.bcAHat R.bcAHat := by
      linarith [le_abs_self (dotProduct (a t) R.bcAHat)]
    have h_bcD_le : params.diffCoeff * dotProduct (b t) R.bcDHat ≤
        params.diffCoeff * E t +
          params.diffCoeff * ((1 / 2 : ℝ) * dotProduct R.bcDHat R.bcDHat) := by
      have h1 : dotProduct (b t) R.bcDHat ≤
          (1 / 2 : ℝ) * dotProduct (b t) (b t) + (1 / 2 : ℝ) * dotProduct R.bcDHat R.bcDHat :=
        le_trans (le_abs_self _) h_bcD
      have h2 := mul_le_mul_of_nonneg_left h1 params.diffCoeff_nonneg
      linarith [h_b_only]
    have h_split_E' :
        E' t =
          params.viscCoeff * dotProduct (a t) (R.diffVHat *ᵥ a t) +
            dotProduct (a t) (R.buoyAvgHat *ᵥ b t) + dotProduct (a t) R.bcAHat +
            params.diffCoeff * dotProduct (b t) (R.diffTHat *ᵥ b t) +
            params.diffCoeff * dotProduct (b t) R.bcDHat := by
      simp only [E', dotProduct_add, mul_add]
      ring
    rw [h_split_E', energyGrowthRate, boundaryForcingBound]
    linarith
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hcont
    (fun t ht r hr ↦ liminf_slope_lt_of_hasDerivAt (hderiv t (Set.Ico_subset_Icc_self ht)) hr)
    le_rfl hbound
  intro t ht
  simpa [E, sub_zero] using hgron t ht

end DynamicsAndStability

end RbcRom

section ErrorAnalysis

variable {nV nP nT mV mT : Type*}
variable [Fintype nV] [Fintype nP] [Fintype nT]
variable [Fintype mV] [Fintype mT] [DecidableEq mV] [DecidableEq mT]

/-- POD error decomposition:
$V_r^n - V_h^n = (V_r^n - V_{\mathrm{best}}^n) + (V_{\mathrm{best}}^n - V_h^n)$, separating the
temporal integration error from the basis projection error. -/
theorem pod_error_decomposition (F : RbcSemiDiscreteFom nV nP nT) (B : RbcPodBasis F mV mT)
    (V_r V_h : nV → ℝ) :
    V_r - V_h = (V_r - B.bestApproxVel V_h) + (B.bestApproxVel V_h - V_h) := by
  ext i
  simp [sub_add_sub_cancel]

/-- Pythagorean identity for the $\Omega_V$-norm of the POD error (`\label{Eq:error_split}`–
`\label{Eq:bestapprox}`): $\|V_r - V_h\|_{\Omega_V}^2 = \|V_r - V_{\mathrm{best}}\|_{\Omega_V}^2
+ \|V_{\mathrm{best}} - V_h\|_{\Omega_V}^2$ when $V_r = \Phi a$. -/
theorem pod_error_pythagorean (F : RbcSemiDiscreteFom nV nP nT) (B : RbcPodBasis F mV mT)
    (a : mV → ℝ) (V_h : nV → ℝ) :
    Matrix.qNormSq F.omegaV (B.phi *ᵥ a - V_h) =
      Matrix.qNormSq F.omegaV (B.bestApproxVel V_h - V_h) +
        Matrix.qNormSq F.omegaV (B.bestApproxVel V_h - B.phi *ᵥ a) := by
  rw [← Matrix.qNormSq_neg F.omegaV (B.phi *ᵥ a - V_h)]
  rw [← Matrix.qNormSq_neg F.omegaV (B.bestApproxVel V_h - V_h)]
  simp only [neg_sub]
  rw [RbcPodBasis.bestApproxVel_def]
  have hpyth := B.phi_ortho.qNormSq_pythagorean F.omegaV_posDef.isHermitian V_h a
  simpa [neg_sub] using hpyth

/-- Best-approximation optimality in the $\Omega_V$-norm:
$\|V_{\mathrm{best}} - V_h\|_{\Omega_V} \le \|V_r - V_h\|_{\Omega_V}$ whenever $V_r = \Phi a$. -/
theorem pod_best_approx_norm_le (F : RbcSemiDiscreteFom nV nP nT)
    (B : RbcPodBasis F mV mT) (a : mV → ℝ) (V_h : nV → ℝ) :
    Matrix.qNorm F.omegaV (B.bestApproxVel V_h - V_h) ≤
      Matrix.qNorm F.omegaV (B.phi *ᵥ a - V_h) := by
  rw [← Matrix.qNorm_neg F.omegaV (B.bestApproxVel V_h - V_h)]
  rw [← Matrix.qNorm_neg F.omegaV (B.phi *ᵥ a - V_h)]
  simp only [neg_sub]
  rw [RbcPodBasis.bestApproxVel_def]
  exact B.phi_ortho.qNorm_sub_qOrthProj_le F.omegaV_posDef.posSemidef V_h a

/-- Normalized best-approximation optimality in the $\Omega_V$-norm:
$\epsilon_{\mathrm{best}}^V \le L_2^V$ whenever $V_r = \Phi a$ lies in the POD subspace and the
reference velocity $V_{\mathrm{ref}}$ is nonzero. -/
theorem pod_best_approx_le_l2_error (F : RbcSemiDiscreteFom nV nP nT)
    (B : RbcPodBasis F mV mT) (a : mV → ℝ) (V_h : nV → ℝ) {V_ref : nV → ℝ}
    (hVref : V_ref ≠ 0) :
    Matrix.qNorm F.omegaV (B.bestApproxVel V_h - V_h) / Matrix.qNorm F.omegaV V_ref ≤
      Matrix.qNorm F.omegaV (B.phi *ᵥ a - V_h) / Matrix.qNorm F.omegaV V_ref := by
  have hpos : 0 < Matrix.qNorm F.omegaV V_ref := Matrix.qNorm_pos F.omegaV_posDef hVref
  exact div_le_div_of_nonneg_right (pod_best_approx_norm_le F B a V_h) hpos.le

end ErrorAnalysis

section StaggeredRomWitness

/-- Non-vacuous $2 \times 2$ staggered-grid FOM + 1-mode divergence-free POD-Galerkin ROM
witness demonstrating joint satisfiability of `RbcSemiDiscreteFom`, `RbcPodBasis`, and
`RbcRom` on an actual 2D staggered grid with $u_{i+1/2, 0}$ nonzero horizontal circulation
and $M \Phi = 0$. -/
noncomputable def staggeredRomWitness :
    Sigma fun F : RbcSemiDiscreteFom (StaggeredVelIdx 2 2) (StaggeredCellIdx 2 2)
        (StaggeredCellIdx 2 2) ↦
      Sigma fun B : RbcPodBasis F (Fin 1) (Fin 1) ↦ RbcRom F B := by
  let F := staggeredFomOperators 2 2 1 1 zero_lt_one zero_lt_one
  let phiMat : Matrix (StaggeredVelIdx 2 2) (Fin 1) ℝ :=
    Matrix.of fun vel _ ↦
      match vel with
      | Sum.inl (_, j) => if j = 0 then 1 / Real.sqrt 2 else 0
      | Sum.inr _ => 0
  let psiMat : Matrix (StaggeredCellIdx 2 2) (Fin 1) ℝ :=
    Matrix.of fun cell _ ↦
      if cell.2 = 0 then 1 / Real.sqrt 2 else 0
  have h_inv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [h2]
    norm_num
  have hphi_ortho : Matrix.IsQOrthonormal F.omegaV phiMat := by
    rw [Matrix.isQOrthonormal_def]
    ext i j; fin_cases i; fin_cases j
    simp only [F, staggeredFomOperators_omegaV, Matrix.mul_apply, Matrix.transpose_apply,
      staggeredVolumeMatrix_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [phiMat, h_inv_sq]
  have hpsi_ortho : Matrix.IsQOrthonormal F.omegaT psiMat := by
    rw [Matrix.isQOrthonormal_def]
    ext i j; fin_cases i; fin_cases j
    simp only [F, staggeredFomOperators_omegaT, Matrix.mul_apply, Matrix.transpose_apply,
      staggeredVolumeMatrix_apply, Fintype.sum_prod_type]
    simp [psiMat, h_inv_sq]
  have hdiv_phi : F.divOp * phiMat = 0 := by
    ext cell k; fin_cases k
    rcases cell with ⟨cx, cy⟩
    fin_cases cx <;> fin_cases cy <;>
      · simp only [F, staggeredFomOperators_divOp, Matrix.mul_apply, Matrix.zero_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [phiMat, Matrix.of_apply, staggeredDivMatrix_apply_inl,
          staggeredDivMatrix_apply_inr]
        norm_num
  let B : RbcPodBasis F (Fin 1) (Fin 1) :=
    { phi := phiMat
      psi := psiMat
      phi_ortho := hphi_ortho
      psi_ortho := hpsi_ortho
      div_phi_eq_zero := hdiv_phi }
  exact ⟨F, B, B.projectFom F⟩

/-- Joint dynamical non-vacuity witness: on the $2 \times 2$ staggered-grid ROM
`staggeredRomWitness`, for any `params : RbcParameters` (e.g., `steadyRegime`) and horizon `T`,
an explicit non-trivial exponentially decaying velocity/temperature trajectory satisfies
`RbcRom.IsSolution` with nonzero initial energy (`bcDHat = 0`), witnessing both
`homogeneous_internalEnergy_antitone` and `totalEnergy_gronwall_bound`. -/
theorem staggeredRomWitness_isSolution (params : RbcParameters) (T : ℝ) :
    let a : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-params.viscCoeff * t)
    let a' : ℝ → Fin 1 → ℝ := fun t _ ↦ -params.viscCoeff * Real.exp (-params.viscCoeff * t)
    let b : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-params.diffCoeff * t)
    let b' : ℝ → Fin 1 → ℝ := fun t _ ↦ -params.diffCoeff * Real.exp (-params.diffCoeff * t)
    staggeredRomWitness.2.2.IsSolution params a a' b b' (Set.Icc 0 T) ∧
      staggeredRomWitness.2.2.bcDHat = 0 ∧
      0 < staggeredRomWitness.2.2.totalEnergy (a 0) (b 0) := by
  intro a a' b b'
  have h_omegaV : staggeredRomWitness.1.omegaV = 1 := by
    ext i j
    change staggeredVolumeMatrix (StaggeredVelIdx 2 2) 1 1 i j = (1 : Matrix _ _ ℝ) i j
    simp [staggeredVolumeMatrix_apply, Matrix.one_apply]
  have h_omegaT : staggeredRomWitness.1.omegaT = 1 := by
    ext i j
    change staggeredVolumeMatrix (StaggeredCellIdx 2 2) 1 1 i j = (1 : Matrix _ _ ℝ) i j
    simp [staggeredVolumeMatrix_apply, Matrix.one_apply]
  have hphiT_phi : staggeredRomWitness.2.1.phiᵀ * staggeredRomWitness.2.1.phi = 1 := by
    have h := (Matrix.isQOrthonormal_def staggeredRomWitness.1.omegaV
      staggeredRomWitness.2.1.phi).mp staggeredRomWitness.2.1.phi_ortho
    rw [h_omegaV, Matrix.mul_one] at h
    exact h
  have hpsiT_psi : staggeredRomWitness.2.1.psiᵀ * staggeredRomWitness.2.1.psi = 1 := by
    have h := (Matrix.isQOrthonormal_def staggeredRomWitness.1.omegaT
      staggeredRomWitness.2.1.psi).mp staggeredRomWitness.2.1.psi_ortho
    rw [h_omegaT, Matrix.mul_one] at h
    exact h
  have h_diffV : staggeredRomWitness.2.2.diffVHat = -1 := by
    have hd : staggeredRomWitness.1.diffV = -1 := rfl
    rw [staggeredRomWitness.2.2.diffVHat_eq, hd]
    simp [Matrix.mul_neg, Matrix.neg_mul, hphiT_phi]
  have h_diffT : staggeredRomWitness.2.2.diffTHat = -1 := by
    have hd : staggeredRomWitness.1.diffT = -1 := rfl
    rw [staggeredRomWitness.2.2.diffTHat_eq, hd]
    simp [Matrix.mul_neg, Matrix.neg_mul, hpsiT_psi]
  have h_convV : ∀ v, staggeredRomWitness.2.2.convVHat v = 0 := fun v ↦ by
    have hc : staggeredRomWitness.1.convV (staggeredRomWitness.2.1.phi *ᵥ v) = 0 := rfl
    rw [staggeredRomWitness.2.2.convVHat_eq v, hc]
    simp
  have h_convT : ∀ v, staggeredRomWitness.2.2.convTHat v = 0 := fun v ↦ by
    have hc : staggeredRomWitness.1.convT (staggeredRomWitness.2.1.phi *ᵥ v) = 0 := rfl
    rw [staggeredRomWitness.2.2.convTHat_eq v, hc]
    simp
  have h_buoy : staggeredRomWitness.2.2.buoyAvgHat = 0 := by
    rw [staggeredRomWitness.2.2.buoyAvgHat_eq]
    ext i j; fin_cases i; fin_cases j
    have h1 : ∀ u c, staggeredRomWitness.1.buoyAvg (Sum.inl u) c = 0 := fun _ _ ↦ rfl
    have h2 : ∀ v, staggeredRomWitness.2.1.phi (Sum.inr v) 0 = 0 := fun _ ↦ rfl
    simp [Matrix.mul_apply, Fintype.sum_sum_type, h1, h2]
  have h_bcA : staggeredRomWitness.2.2.bcAHat = 0 := by
    have ha : staggeredRomWitness.1.bcA = 0 := rfl
    rw [staggeredRomWitness.2.2.bcAHat_eq, ha, mulVec_zero]
  have h_bcD : staggeredRomWitness.2.2.bcDHat = 0 := by
    have hd : staggeredRomWitness.1.bcD = 0 := rfl
    rw [staggeredRomWitness.2.2.bcDHat_eq, hd, mulVec_zero]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h_bcD, ?_⟩
  · intro t _ _
    simpa [a, a', mul_comm] using ((hasDerivAt_id t).const_mul (-params.viscCoeff)).exp
  · intro t _ _
    simpa [b, b', mul_comm] using ((hasDerivAt_id t).const_mul (-params.diffCoeff)).exp
  · intro t _; ext i
    simp [h_convV, h_diffV, h_buoy, h_bcA, a, a', neg_mulVec, one_mulVec]
  · intro t _; ext j
    simp [h_convT, h_diffT, h_bcD, b, b', neg_mulVec, one_mulVec]
  · simp [RbcRom.totalEnergy, RbcRom.kineticEnergy, RbcRom.internalEnergy, a, b, dotProduct]

end StaggeredRomWitness

end Papers.arxiv_2307_11422
