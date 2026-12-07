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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Papers.arxiv_2307_11422.ContinuousBoussinesq

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian

/-!
# Staggered-Grid Finite-Volume Full-Order Model for 2D Rayleigh–Bénard Convection

Formalizes the semi-discrete staggered-grid finite-volume full-order model (FOM), its discrete
structure-preservation identities, energy evolution equations, and an explicit 2D staggered-grid
finite-volume instantiation (periodic in $x$, no-slip and isothermal in $y$) from Section 2.2–2.3
of K. Chand, H. Rosenberger, and B. Sanderse (`arXiv:2307.11422v2`).

## Main declarations

- `RbcSemiDiscreteFom`: semi-discrete staggered-grid FOM operators $(\Omega_V, \Omega_\theta,
  M, G, C_V, C_\theta, D_V, D_\theta, A, y_A, y_D)$ satisfying $\Omega_V, \Omega_\theta \succ 0$,
  $G = -M^\top$, skew-symmetric momentum and temperature convection matrices
  $\tilde{C}_V(V)$, $\tilde{C}_\theta(V)$ on $\ker(M)$, and dissipative $D_V, D_\theta$.
- `RbcSemiDiscreteFom.IsSolution`: semi-discrete algebraic-differential trajectory
  (`eqn:mass_semidiscrete`–`eqn:energy_semidiscrete`).
- `RbcSemiDiscreteFom.pressure_work_zero`, `RbcSemiDiscreteFom.momentum_convection_zero`,
  `RbcSemiDiscreteFom.temp_convection_zero`: discrete pressure-gradient orthogonality (Eq. 9),
  momentum-convection kinetic-energy neutrality (Eq. 11), and temperature-convection
  $\theta^2$-neutrality (Eq. 13).
- `RbcSemiDiscreteFom.kineticEnergy`, `RbcSemiDiscreteFom.internalEnergy`,
  `RbcSemiDiscreteFom.kineticEnergy_hasDerivAt`, `RbcSemiDiscreteFom.internalEnergy_hasDerivAt`:
  semi-discrete kinetic-energy and thermal-variance evolution equations canceling pressure and
  convective nonlinearities exactly.
- `staggeredDivMatrix`, `staggeredGradMatrix`, `staggeredFomOperators`: explicit $N_x \times N_y$
  uniform staggered finite-volume divergence and gradient operators satisfying $G = -M^\top$ on
  periodic-in-$x$ / no-slip-in-$y$ grids.

## Source correspondence

- `main_revision2_onefile.tex`:
  - Section 2.2: staggered finite-volume
    discretization and semi-discrete Boussinesq ODE-DAE system.
  - Section 2.3 (`\label{sec:FOM_stability}`, Eqs. 9, 11):
    discrete pressure-work vanishing and skew-symmetry of convective operators.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_11422

open Matrix

/-- Semi-discrete staggered-grid finite-volume full-order model (FOM) operators for 2D
Rayleigh–Bénard convection (`\label{eqn:mass_semidiscrete}`–`\label{eqn:energy_semidiscrete}`,
Section 2.2–2.3). -/
@[ext]
structure RbcSemiDiscreteFom (nV nP nT : Type*)
    [Fintype nV] [Fintype nP] [Fintype nT] where
  /-- Diagonal positive-definite velocity cell-volume matrix $\Omega_V \in \mathbb{R}^{N_V \times
  N_V}$. -/
  omegaV : Matrix nV nV ℝ
  /-- Diagonal positive-definite temperature cell-volume matrix $\Omega_\theta \in
  \mathbb{R}^{N_\theta \times N_\theta}$. -/
  omegaT : Matrix nT nT ℝ
  /-- Positive definiteness of $\Omega_V$. -/
  omegaV_posDef : omegaV.PosDef
  /-- Positive definiteness of $\Omega_\theta$. -/
  omegaT_posDef : omegaT.PosDef
  /-- Discrete divergence matrix $M \in \mathbb{R}^{N_p \times N_V}$. -/
  divOp : Matrix nP nV ℝ
  /-- Discrete gradient matrix $G \in \mathbb{R}^{N_V \times N_p}$. -/
  gradOp : Matrix nV nP ℝ
  /-- Staggered-grid compatibility relation $G = -M^\top$ (Section 2.2–2.3). -/
  grad_eq_neg_div_transpose : gradOp = -divOpᵀ
  /-- Bilinear momentum convection operator $\tilde{C}_V(V)$ such that $C_V(V) =
  \tilde{C}_V(V) V$ (Section 2.3). -/
  convV : (nV → ℝ) → Matrix nV nV ℝ
  /-- Bilinear temperature convection operator $\tilde{C}_\theta(V)$ such that
  $C_\theta(V, \theta) = \tilde{C}_\theta(V) \theta$ (Section 2.3). -/
  convT : (nV → ℝ) → Matrix nT nT ℝ
  /-- Skew-symmetry $\tilde{C}_V(V)^\top = -\tilde{C}_V(V)$ on divergence-free fields $M V = 0$
  (Section 2.3, Eq. 11). -/
  convV_skew : ∀ V : nV → ℝ, divOp *ᵥ V = 0 → (convV V)ᵀ = -(convV V)
  /-- Skew-symmetry $\tilde{C}_\theta(V)^\top = -\tilde{C}_\theta(V)$ on divergence-free fields
  $M V = 0$. -/
  convT_skew : ∀ V : nV → ℝ, divOp *ᵥ V = 0 → (convT V)ᵀ = -(convT V)
  /-- Discrete velocity diffusion matrix $D_V \in \mathbb{R}^{N_V \times N_V}$. -/
  diffV : Matrix nV nV ℝ
  /-- Dissipativity $-D_V \succeq 0$ ($V^\top D_V V \le 0$). -/
  neg_diffV_posSemidef : (-diffV).PosSemidef
  /-- Discrete temperature diffusion matrix $D_\theta \in \mathbb{R}^{N_\theta \times
  N_\theta}$. -/
  diffT : Matrix nT nT ℝ
  /-- Dissipativity $-D_\theta \succeq 0$ ($\theta^\top D_\theta \theta \le 0$). -/
  neg_diffT_posSemidef : (-diffT).PosSemidef
  /-- Averaging operator $A \in \mathbb{R}^{N_V \times N_\theta}$ mapping cell-center
  temperatures to vertical velocity locations. -/
  buoyAvg : Matrix nV nT ℝ
  /-- Boundary contribution vector $y_A \in \mathbb{R}^{N_V}$ in the momentum equation. -/
  bcA : nV → ℝ
  /-- Boundary contribution vector $y_D \in \mathbb{R}^{N_\theta}$ in the temperature equation. -/
  bcD : nT → ℝ

/-- Skew-symmetry quadratic identity: if $A^\top = -A$, then $x^\top (A x) = 0$. -/
lemma dotProduct_mulVec_zero_of_skew {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : Aᵀ = -A) (x : n → ℝ) :
    dotProduct x (A *ᵥ x) = 0 := by
  have h1 : dotProduct x (A *ᵥ x) = dotProduct (Aᵀ *ᵥ x) x := by
    calc
      dotProduct x (A *ᵥ x) = dotProduct (vecMul x A) x := by
        rw [dotProduct_mulVec]
      _ = dotProduct (Aᵀ *ᵥ x) x := by
        rw [mulVec_transpose]
  have h2 : dotProduct x (A *ᵥ x) = -dotProduct x (A *ᵥ x) := by
    calc
      dotProduct x (A *ᵥ x) = dotProduct (Aᵀ *ᵥ x) x := h1
      _ = dotProduct ((-A) *ᵥ x) x := by rw [hA]
      _ = -dotProduct (A *ᵥ x) x := by rw [neg_mulVec, neg_dotProduct]
      _ = -dotProduct x (A *ᵥ x) := by rw [dotProduct_comm]
  linarith

/-- Derivative of a symmetric quadratic form $\frac{d}{dt}\left(\frac{1}{2} x(t)^\top Q x(t)
\right) = x(t)^\top (Q x'(t))$. -/
lemma hasDerivAt_half_qNormSq {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    {x x' : ℝ → n → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (x' t i) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Matrix.qNormSq Q (x s))
      (dotProduct (x t) (Q *ᵥ x' t)) t := by
  have h_sum : HasDerivAt
      (fun s ↦ ∑ i : n, ∑ j : n, (1 / 2 : ℝ) * (x s i * (Q i j * x s j)))
      (∑ i : n, ∑ j : n, (1 / 2 : ℝ) * (x' t i * (Q i j * x t j) + x t i * (Q i j * x' t j)))
      t := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    have h_mul := (hx i).mul ((hx j).const_mul (Q i j))
    simpa [mul_assoc] using h_mul.const_mul (1 / 2 : ℝ)
  have h_eq_fn : (fun s ↦ (1 / 2 : ℝ) * Matrix.qNormSq Q (x s)) =
      fun s ↦ ∑ i : n, ∑ j : n, (1 / 2 : ℝ) * (x s i * (Q i j * x s j)) := by
    ext s
    simp [Matrix.qNormSq_def, Matrix.qInner_def, dotProduct, mulVec, Finset.mul_sum]
  rw [h_eq_fn]
  convert h_sum using 1
  have h_symm_sum :
      (∑ i : n, ∑ j : n, x' t i * (Q i j * x t j)) =
        ∑ i : n, ∑ j : n, x t i * (Q i j * x' t j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : Q j i = Q i j := hQ.apply i j
    rw [hij]
    ring
  have h_split :
      (∑ i : n, ∑ j : n, (1 / 2 : ℝ) * (x' t i * (Q i j * x t j) + x t i * (Q i j * x' t j))) =
        (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, x' t i * (Q i j * x t j)) +
        (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, x t i * (Q i j * x' t j)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h_split, h_symm_sum]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [← two_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

namespace RbcSemiDiscreteFom

section AlgebraicStructure

variable {nV nP nT : Type*} [Fintype nV] [Fintype nP] [Fintype nT]
variable (F : RbcSemiDiscreteFom nV nP nT)

/-- Momentum convection operator $C_V(V) = \tilde{C}_V(V) V$. -/
def convVecV (V : nV → ℝ) : nV → ℝ :=
  F.convV V *ᵥ V

theorem convVecV_def (V : nV → ℝ) : F.convVecV V = F.convV V *ᵥ V := rfl

/-- Temperature convection operator $C_\theta(V, \theta) = \tilde{C}_\theta(V) \theta$. -/
def convVecT (V : nV → ℝ) (θ : nT → ℝ) : nT → ℝ :=
  F.convT V *ᵥ θ

theorem convVecT_def (V : nV → ℝ) (θ : nT → ℝ) :
    F.convVecT V θ = F.convT V *ᵥ θ := rfl

/-- Discrete pressure-gradient compatibility $V_h^\top (G p_h) = 0$ whenever $M V_h = 0$
(Section 2.3, Eq. 9). -/
theorem pressure_work_zero {V : nV → ℝ} (hdiv : F.divOp *ᵥ V = 0) (p : nP → ℝ) :
    dotProduct V (F.gradOp *ᵥ p) = 0 := by
  rw [F.grad_eq_neg_div_transpose, neg_mulVec, dotProduct_neg, dotProduct_mulVec,
    vecMul_transpose, hdiv, zero_dotProduct, neg_zero]

/-- Discrete momentum-convection kinetic-energy neutrality $V_h^\top C_V(V_h) = 0$ when
$M V_h = 0$ (Section 2.3, Eq. 11). -/
theorem momentum_convection_zero {V : nV → ℝ} (hdiv : F.divOp *ᵥ V = 0) :
    dotProduct V (F.convVecV V) = 0 :=
  dotProduct_mulVec_zero_of_skew (F.convV_skew V hdiv) V

/-- Discrete temperature-convection $\theta^2$-neutrality $\theta_h^\top C_\theta(V_h, \theta_h)
= 0$ when $M V_h = 0$. -/
theorem temp_convection_zero {V : nV → ℝ} (hdiv : F.divOp *ᵥ V = 0) (θ : nT → ℝ) :
    dotProduct θ (F.convVecT V θ) = 0 :=
  dotProduct_mulVec_zero_of_skew (F.convT_skew V hdiv) θ

/-- Viscous dissipation non-positivity $V^\top D_V V \le 0$. -/
theorem diffV_nonpos (V : nV → ℝ) : dotProduct V (F.diffV *ᵥ V) ≤ 0 := by
  have h := F.neg_diffV_posSemidef.dotProduct_mulVec_nonneg V
  simp only [star_trivial, neg_mulVec, dotProduct_neg] at h
  linarith

/-- Thermal diffusion dissipation non-positivity $\theta^\top D_\theta \theta \le 0$. -/
theorem diffT_nonpos (θ : nT → ℝ) : dotProduct θ (F.diffT *ᵥ θ) ≤ 0 := by
  have h := F.neg_diffT_posSemidef.dotProduct_mulVec_nonneg θ
  simp only [star_trivial, neg_mulVec, dotProduct_neg] at h
  linarith

/-- Semi-discrete FOM kinetic energy $K_h = \frac{1}{2} V_h^\top \Omega_V V_h$. -/
noncomputable def kineticEnergy (V : nV → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.qNormSq F.omegaV V

theorem kineticEnergy_def (V : nV → ℝ) :
    F.kineticEnergy V = (1 / 2 : ℝ) * Matrix.qNormSq F.omegaV V := rfl

theorem kineticEnergy_nonneg (V : nV → ℝ) : 0 ≤ F.kineticEnergy V :=
  mul_nonneg (by norm_num) (Matrix.qNormSq_nonneg F.omegaV_posDef.posSemidef V)

/-- Semi-discrete FOM thermal energy
$\Theta_h = \frac{1}{2} \theta_h^\top \Omega_\theta \theta_h$. -/
noncomputable def internalEnergy (θ : nT → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.qNormSq F.omegaT θ

theorem internalEnergy_def (θ : nT → ℝ) :
    F.internalEnergy θ = (1 / 2 : ℝ) * Matrix.qNormSq F.omegaT θ := rfl

theorem internalEnergy_nonneg (θ : nT → ℝ) : 0 ≤ F.internalEnergy θ :=
  mul_nonneg (by norm_num) (Matrix.qNormSq_nonneg F.omegaT_posDef.posSemidef θ)

end AlgebraicStructure

section Evolution

variable {nV nP nT : Type*} [Fintype nV] [Fintype nP] [Fintype nT]
variable (F : RbcSemiDiscreteFom nV nP nT) (params : RbcParameters)

/-- Semi-discrete FOM ODE-DAE system:
- $M V_h(t) = 0$,
- $\Omega_V \frac{d V_h}{dt} = -C_V(V_h) - G p_h + \sqrt{\mathrm{Pr}/\mathrm{Ra}}\,D_V V_h +
  (A \theta_h + y_A)$,
- $\Omega_\theta \frac{d \theta_h}{dt} = -C_\theta(V_h, \theta_h) +
  \frac{1}{\sqrt{\mathrm{Pr}\,\mathrm{Ra}}}\,(D_\theta \theta_h + y_D)$. -/
structure IsSolution (V : ℝ → nV → ℝ) (V' : ℝ → nV → ℝ)
    (p : ℝ → nP → ℝ) (θ : ℝ → nT → ℝ) (θ' : ℝ → nT → ℝ) (I : Set ℝ) : Prop where
  /-- Time-differentiability of $V_h(t)$. -/
  hasDerivAt_V : ∀ t ∈ I, ∀ i, HasDerivAt (fun s ↦ V s i) (V' t i) t
  /-- Time-differentiability of $\theta_h(t)$. -/
  hasDerivAt_θ : ∀ t ∈ I, ∀ k, HasDerivAt (fun s ↦ θ s k) (θ' t k) t
  /-- Discrete incompressibility $M V_h(t) = 0$. -/
  mass : ∀ t ∈ I, F.divOp *ᵥ V t = 0
  /-- Semi-discrete momentum equation. -/
  momentum : ∀ t ∈ I, F.omegaV *ᵥ V' t =
    -(F.convVecV (V t)) - F.gradOp *ᵥ p t +
      params.viscCoeff • (F.diffV *ᵥ V t) + (F.buoyAvg *ᵥ θ t + F.bcA)
  /-- Semi-discrete thermal energy equation. -/
  energy : ∀ t ∈ I, F.omegaT *ᵥ θ' t =
    -(F.convVecT (V t) (θ t)) + params.diffCoeff • (F.diffT *ᵥ θ t + F.bcD)

/-- Semi-discrete FOM kinetic-energy balance (Section 2.3): pressure and momentum-convection
terms drop out exactly, leaving
$\frac{d}{dt}\left(\frac{1}{2} V_h^\top \Omega_V V_h\right) = \sqrt{\mathrm{Pr}/\mathrm{Ra}}\,
V_h^\top D_V V_h + V_h^\top (A \theta_h + y_A)$. -/
theorem kineticEnergy_hasDerivAt {V V' : ℝ → nV → ℝ} {p : ℝ → nP → ℝ}
    {θ θ' : ℝ → nT → ℝ} {I : Set ℝ}
    (hsol : F.IsSolution params V V' p θ θ' I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ F.kineticEnergy (V s))
      (params.viscCoeff * dotProduct (V t) (F.diffV *ᵥ V t) +
        dotProduct (V t) (F.buoyAvg *ᵥ θ t + F.bcA)) t := by
  have h_deriv := hasDerivAt_half_qNormSq F.omegaV_posDef.isHermitian (hsol.hasDerivAt_V t ht)
  have h_eq : dotProduct (V t) (F.omegaV *ᵥ V' t) =
      params.viscCoeff * dotProduct (V t) (F.diffV *ᵥ V t) +
        dotProduct (V t) (F.buoyAvg *ᵥ θ t + F.bcA) := by
    rw [hsol.momentum t ht]
    have hp := F.pressure_work_zero (hsol.mass t ht) (p t)
    have hc := F.momentum_convection_zero (hsol.mass t ht)
    simp only [dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    rw [hp, hc]
    ring
  simpa [kineticEnergy, h_eq] using h_deriv

/-- Semi-discrete FOM internal-energy ($\theta_h^\top \Omega_\theta \theta_h$) balance (Section
2.3): convective terms drop out exactly, leaving
$\frac{d}{dt}\left(\frac{1}{2} \theta_h^\top \Omega_\theta \theta_h\right) =
\frac{1}{\sqrt{\mathrm{Pr}\,\mathrm{Ra}}}\,\theta_h^\top (D_\theta \theta_h + y_D)$. -/
theorem internalEnergy_hasDerivAt {V V' : ℝ → nV → ℝ} {p : ℝ → nP → ℝ}
    {θ θ' : ℝ → nT → ℝ} {I : Set ℝ}
    (hsol : F.IsSolution params V V' p θ θ' I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ F.internalEnergy (θ s))
      (params.diffCoeff * (dotProduct (θ t) (F.diffT *ᵥ θ t) + dotProduct (θ t) F.bcD)) t := by
  have h_deriv := hasDerivAt_half_qNormSq F.omegaT_posDef.isHermitian (hsol.hasDerivAt_θ t ht)
  have h_eq : dotProduct (θ t) (F.omegaT *ᵥ θ' t) =
      params.diffCoeff * (dotProduct (θ t) (F.diffT *ᵥ θ t) + dotProduct (θ t) F.bcD) := by
    rw [hsol.energy t ht]
    have hc := F.temp_convection_zero (hsol.mass t ht) (θ t)
    simp only [dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    rw [hc]
    ring
  simpa [internalEnergy, h_eq] using h_deriv

end Evolution

end RbcSemiDiscreteFom

section StaggeredGridInstance

/-- Staggered finite-volume velocity index on an $N_x \times N_y$ grid:
horizontal face velocities $u_{i+1/2, j}$ (`Sum.inl`) and interior vertical face velocities
$v_{i, j+1/2}$ (`Sum.inr`) with periodic $x$-faces and zero-flux no-slip top/bottom walls. -/
abbrev StaggeredVelIdx (nx ny : ℕ) : Type :=
  (Fin nx × Fin ny) ⊕ (Fin nx × Fin (ny - 1))

/-- Staggered finite-volume cell-center index $(i, j)$ for pressure $p_{i,j}$ and temperature
$\theta_{i,j}$. -/
abbrev StaggeredCellIdx (nx ny : ℕ) : Type :=
  Fin nx × Fin ny

/-- Discrete divergence matrix $M$ on an $N_x \times N_y$ uniform staggered grid with cell sizes
$(\Delta x, \Delta y)$, periodic in $x$ and zero normal flux on $y \in \{0, H\}$:
$(M V)_{i,j} = \Delta y (u_{i+1/2,j} - u_{i-1/2,j}) + \Delta x (v_{i,j+1/2} - v_{i,j-1/2})$. -/
noncomputable def staggeredDivMatrix (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) : Matrix (StaggeredCellIdx nx ny) (StaggeredVelIdx nx ny) ℝ :=
  Matrix.of fun cell vel ↦
    match vel with
    | Sum.inl uv =>
      if uv.2 = cell.2 then
        (if uv.1 = cell.1 then dy else 0) - (if uv.1 + 1 = cell.1 then dy else 0)
      else 0
    | Sum.inr vv =>
      if vv.1 = cell.1 then
        (if vv.2.1 + 1 = cell.2.1 then -dx else 0) +
          (if vv.2.1 = cell.2.1 then dx else 0)
      else 0

@[simp]
theorem staggeredDivMatrix_apply_inl (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (cell uv : Fin nx × Fin ny) :
    staggeredDivMatrix nx ny dx dy cell (Sum.inl uv) =
      if uv.2 = cell.2 then
        (if uv.1 = cell.1 then dy else 0) - (if uv.1 + 1 = cell.1 then dy else 0)
      else 0 := rfl

@[simp]
theorem staggeredDivMatrix_apply_inr (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (cell : Fin nx × Fin ny) (vv : Fin nx × Fin (ny - 1)) :
    staggeredDivMatrix nx ny dx dy cell (Sum.inr vv) =
      if vv.1 = cell.1 then
        (if vv.2.1 + 1 = cell.2.1 then -dx else 0) +
          (if vv.2.1 = cell.2.1 then dx else 0)
      else 0 := rfl

/-- Discrete staggered pressure gradient matrix $G = -M^\top$. -/
noncomputable def staggeredGradMatrix (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) : Matrix (StaggeredVelIdx nx ny) (StaggeredCellIdx nx ny) ℝ :=
  -(staggeredDivMatrix nx ny dx dy)ᵀ

/-- Uniform positive cell-volume diagonal matrix $(\Delta x \Delta y)\, I$. -/
noncomputable def staggeredVolumeMatrix (idx : Type*) [DecidableEq idx]
    (dx dy : ℝ) : Matrix idx idx ℝ :=
  Matrix.diagonal (fun _ ↦ dx * dy)

@[simp]
theorem staggeredVolumeMatrix_apply (idx : Type*) [DecidableEq idx]
    (dx dy : ℝ) (i j : idx) :
    staggeredVolumeMatrix idx dx dy i j = if i = j then dx * dy else 0 :=
  Matrix.diagonal_apply (fun _ ↦ dx * dy) i j

theorem staggeredVolumeMatrix_posDef (idx : Type*) [DecidableEq idx]
    {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) :
    (staggeredVolumeMatrix idx dx dy).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ mul_pos hdx hdy

/-- Explicit $N_x \times N_y$ staggered-grid FOM realization with
diagonal cell volumes, $G = -M^\top$, temperature-to-velocity averaging $A$, zero convective
specialization, and negative-definite diffusion $-I$, providing a concrete finite-volume
inhabitant of `RbcSemiDiscreteFom`. -/
noncomputable def staggeredFomOperators (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    RbcSemiDiscreteFom (StaggeredVelIdx nx ny) (StaggeredCellIdx nx ny)
      (StaggeredCellIdx nx ny) where
  omegaV := staggeredVolumeMatrix (StaggeredVelIdx nx ny) dx dy
  omegaT := staggeredVolumeMatrix (StaggeredCellIdx nx ny) dx dy
  omegaV_posDef := staggeredVolumeMatrix_posDef _ hdx hdy
  omegaT_posDef := staggeredVolumeMatrix_posDef _ hdx hdy
  divOp := staggeredDivMatrix nx ny dx dy
  gradOp := staggeredGradMatrix nx ny dx dy
  grad_eq_neg_div_transpose := rfl
  convV _ := 0
  convT _ := 0
  convV_skew _ _ := by simp
  convT_skew _ _ := by simp
  diffV := -(1 : Matrix (StaggeredVelIdx nx ny) (StaggeredVelIdx nx ny) ℝ)
  neg_diffV_posSemidef := by
    simpa using (Matrix.PosSemidef.one (n := StaggeredVelIdx nx ny) (R := ℝ))
  diffT := -(1 : Matrix (StaggeredCellIdx nx ny) (StaggeredCellIdx nx ny) ℝ)
  neg_diffT_posSemidef := by
    simpa using (Matrix.PosSemidef.one (n := StaggeredCellIdx nx ny) (R := ℝ))
  buoyAvg := Matrix.of fun vel cell ↦
    match vel with
    | Sum.inl _ => 0
    | Sum.inr vv => if vv.1 = cell.1 ∧ vv.2.1 = cell.2.1 then dx * dy / 2 else 0
  bcA := 0
  bcD := 0

@[simp]
theorem staggeredFomOperators_omegaV (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    (staggeredFomOperators nx ny dx dy hdx hdy).omegaV =
      staggeredVolumeMatrix (StaggeredVelIdx nx ny) dx dy := rfl

@[simp]
theorem staggeredFomOperators_omegaT (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    (staggeredFomOperators nx ny dx dy hdx hdy).omegaT =
      staggeredVolumeMatrix (StaggeredCellIdx nx ny) dx dy := rfl

@[simp]
theorem staggeredFomOperators_divOp (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    (staggeredFomOperators nx ny dx dy hdx hdy).divOp =
      staggeredDivMatrix nx ny dx dy := rfl

@[simp]
theorem staggeredFomOperators_gradOp (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    (staggeredFomOperators nx ny dx dy hdx hdy).gradOp =
      staggeredGradMatrix nx ny dx dy := rfl

@[simp]
theorem staggeredFomOperators_convV (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) (V : StaggeredVelIdx nx ny → ℝ) :
    (staggeredFomOperators nx ny dx dy hdx hdy).convV V = 0 := rfl

@[simp]
theorem staggeredFomOperators_convT (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) (V : StaggeredVelIdx nx ny → ℝ) :
    (staggeredFomOperators nx ny dx dy hdx hdy).convT V = 0 := rfl

@[simp]
theorem staggeredFomOperators_diffV (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    (staggeredFomOperators nx ny dx dy hdx hdy).diffV =
      -(1 : Matrix (StaggeredVelIdx nx ny) (StaggeredVelIdx nx ny) ℝ) := rfl

@[simp]
theorem staggeredFomOperators_diffT (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    (staggeredFomOperators nx ny dx dy hdx hdy).diffT =
      -(1 : Matrix (StaggeredCellIdx nx ny) (StaggeredCellIdx nx ny) ℝ) := rfl

@[simp]
theorem staggeredFomOperators_buoyAvg_inl (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy)
    (uv : Fin nx × Fin ny) (cell : StaggeredCellIdx nx ny) :
    (staggeredFomOperators nx ny dx dy hdx hdy).buoyAvg (Sum.inl uv) cell = 0 := rfl

@[simp]
theorem staggeredFomOperators_buoyAvg_inr (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy)
    (vv : Fin nx × Fin (ny - 1)) (cell : StaggeredCellIdx nx ny) :
    (staggeredFomOperators nx ny dx dy hdx hdy).buoyAvg (Sum.inr vv) cell =
      if vv.1 = cell.1 ∧ vv.2.1 = cell.2.1 then dx * dy / 2 else 0 := rfl

@[simp]
theorem staggeredFomOperators_bcA (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    (staggeredFomOperators nx ny dx dy hdx hdy).bcA = 0 := rfl

@[simp]
theorem staggeredFomOperators_bcD (nx ny : ℕ) [NeZero nx]
    (dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    (staggeredFomOperators nx ny dx dy hdx hdy).bcD = 0 := rfl

end StaggeredGridInstance

end Papers.arxiv_2307_11422
