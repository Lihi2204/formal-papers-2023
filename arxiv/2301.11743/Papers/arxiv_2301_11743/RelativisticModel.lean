module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Pellhammer, "Oscillating Shock
   Profiles in Relativistic Fluid Dynamics", arXiv:2301.11743, https://arxiv.org/abs/2301.11743v1,
   DOI: https://doi.org/10.1007/978-3-031-55260-1_26. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Wave.LorentzianEnergyMomentum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Relativistic Pure-Radiation BDN Fluid Model, Standing Shock Reduction, and Euler Hyperbolicity

This module formalizes the relativistic pure-radiation fluid model, standing-shock planar
reduction, flux/dissipation linearization matrices, and 1D inviscid Euler hyperbolicity from
Sections 1 and 2 of Valentin Pellhammer, *Oscillating Shock Profiles in Relativistic Fluid
Dynamics* (`arXiv:2301.11743v1`, `OscillatingShocks.tex`):

1. **Four-dimensional Bemfica–Disconzi–Noronha (BDN) pure-radiation fluid equations**
   (`\eqref{PDE}`–`\eqref{sharpCausal}`): Minkowski metric `TauCeti.minkowskiDual 3`,
   future-pointing timelike Godunov state predicate `isTimelikeGodunov4`, ideal energy-momentum
   tensor `idealEMT4` for radiation pressure $p(\theta) = \frac{1}{3}\theta^4$, four-rank
   dissipation tensor `dissipationTensor4` built from `bVisc4`, `b1Tensor4`, and `b2Tensor4`,
   subluminality `IsSubluminalBDN`, sharp causality `IsSharplyCausalBDN`, and 4D dissipative
   shock profiles `IsDissipativeShockProfile4`.
2. **Standing-wave reduction to the planar dynamical system**
   (`\eqref{profileEquation2}`–`\eqref{odeSystem2}`): planar state domain `isTimelikeGodunov2`,
   temperature `temp2` and four-velocity `(velU2, velV2)` satisfying `velU2 ^ 2 - velV2 ^ 2 = 1`,
   exact 4D-to-2D contraction along standing front $\xi = (0, 1, 0, 0)$, dimensionless viscosity
   ratio `causalEps`, dissipation matrix `bSharpMat`, and flux vector `fluxVec`.
3. **Dissipation determinant and flux linearization**: determinant of `bSharpMat`, Jacobian
   `fderiv` of `fluxVec` in terms of `linMatA`, determinant of `linMatA`, and exact trace and
   determinant formulas for `bSharpMat⁻¹ * linMatA`.
4. **1D relativistic pure-radiation Euler conserved density and characteristic speeds**: lowered
   time-flux vector `eulerConservedVec`, its Jacobian matrix `eulerTimeMatA0`, strict
   hyperbolicity via the characteristic speeds `eulerCharSpeedMinus < eulerCharSpeedPlus`, and
   exact factorization of $\det(A(\psi) - \lambda A_0(\psi))$.

## Main declarations

* `minkowskiMetric`, `isTimelikeGodunov4`, `minkowskiInner4`, `temp4`, `fourVel4`,
  `radiationPressure`, `idealEMT4`, `spatialProj4`, `bVisc4`, `b1Tensor4`, `b2Tensor4`,
  `dissipationTensor4`, `IsSubluminalBDN`, `IsSharplyCausalBDN`, `IsDissipativeShockProfile4`.
* `isTimelikeGodunov2`, `embedPlanar4`, `standingNormal4`, `temp2`, `velU2`, `velV2`,
  `velU2_sq_sub_velV2_sq`, `causalEps`, `isSharplyCausalBDN_iff`, `bViscMat`, `b1Mat`, `b2Mat`,
  `bSharpMat`, `fluxVec`.
* `det_bSharpMat`, `linMatA`, `det_linMatA`, `trace_adjugate_bSharpMat_mul_linMatA`,
  `trace_bSharpMat_inv_mul_linMatA`, `det_bSharpMat_inv_mul_linMatA`, `hasFDerivAt_fluxVec`.
* `eulerConservedVec`, `lowered_idealEMT4_time_embedPlanar4_eq`, `eulerTimeMatA0`,
  `det_eulerTimeMatA0`, `hasFDerivAt_eulerConservedVec`, `eulerCharSpeedMinus`,
  `eulerCharSpeedPlus`, `eulerCharSpeedMinus_lt_eulerCharSpeedPlus`,
  `det_linMatA_sub_smul_eulerTimeMatA0`, `det_linMatA_sub_smul_eulerTimeMatA0_eq_zero_iff`,
  `eulerCharSpeedMinus_mul_eulerCharSpeedPlus`, `eulerCharSpeedMinus_add_eulerCharSpeedPlus`.

## Source correspondence

* `OscillatingShocks.tex`:
  - Section 1 (`\eqref{PDE}`–`\eqref{sharpCausal}`): `idealEMT4`, `dissipationTensor4`,
    `IsSubluminalBDN`, `IsSharplyCausalBDN`, `IsDissipativeShockProfile4`.
  - Section 2 (`\eqref{profileEquation2}`–`\eqref{odeSystem2}`): `isTimelikeGodunov2`, `temp2`,
    `velU2`, `velV2`, `causalEps`, `bSharpMat`, `fluxVec`.
  - Section 2 (`\eqref{linearization}` and matrix identities): `det_bSharpMat`, `linMatA`,
    `det_linMatA`, `trace_adjugate_bSharpMat_mul_linMatA`, `trace_bSharpMat_inv_mul_linMatA`,
    `det_bSharpMat_inv_mul_linMatA`, `hasFDerivAt_fluxVec`.
  - 1D inviscid Euler hyperbolicity: `eulerConservedVec`, `eulerTimeMatA0`,
    `eulerCharSpeedMinus`, `eulerCharSpeedPlus`, `det_linMatA_sub_smul_eulerTimeMatA0`.

## Formalization Notes

* In `OscillatingShocks.tex` (`\eqref{defEps}`, line 204), the
  dimensionless parameter is printed as $\varepsilon := \frac{4\nu}{3\mu}$; consistency with
  `\eqref{sharpCausal}`, `\eqref{odeSystem2}`, and $0 < \varepsilon \le 1$ requires
  $\varepsilon := \frac{4\eta}{3\mu}$ (formalized as `causalEps`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology

namespace Papers.arxiv_2301_11743

/-! ### 1. Four-Dimensional BDN Pure-Radiation Fluid Model (Section 1) -/

section FourDimensionalModel

/-- Canonical four-dimensional Minkowski metric $g^{\alpha\beta} = \mathrm{diag}(-1, 1, 1, 1)$
from `TauCeti.minkowskiDual 3`. -/
def minkowskiMetric : Fin 4 → Fin 4 → ℝ :=
  TauCeti.minkowskiDual 3

/-- Definitional unfolding of `minkowskiMetric`. -/
theorem minkowskiMetric_def : minkowskiMetric = TauCeti.minkowskiDual 3 := rfl

@[simp, grind =]
theorem minkowskiMetric_zero_zero : minkowskiMetric 0 0 = -1 := by
  simp [minkowskiMetric_def]

@[simp, grind =]
theorem minkowskiMetric_one_one : minkowskiMetric 1 1 = 1 :=
  TauCeti.minkowskiDual_succ_succ (0 : Fin 3)

@[simp, grind =]
theorem minkowskiMetric_two_two : minkowskiMetric 2 2 = 1 :=
  TauCeti.minkowskiDual_succ_succ (1 : Fin 3)

@[simp, grind =]
theorem minkowskiMetric_three_three : minkowskiMetric 3 3 = 1 :=
  TauCeti.minkowskiDual_succ_succ (2 : Fin 3)

@[simp, grind =]
theorem minkowskiMetric_of_ne {α β : Fin 4} (h : α ≠ β) : minkowskiMetric α β = 0 := by
  simp [minkowskiMetric_def, h]

/-- Minkowski inner product $g_{\alpha\beta} u^\alpha w^\beta = -u^0 w^0 + \sum_{i=1}^3 u^i w^i$
on $\mathbb{R}^4$. -/
def minkowskiInner4 (u w : Fin 4 → ℝ) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, minkowskiMetric α β * u α * w β

/-- Expanded coordinate formula for `minkowskiInner4`. -/
theorem minkowskiInner4_eq (u w : Fin 4 → ℝ) :
    minkowskiInner4 u w = -u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 := by
  simp only [minkowskiInner4, Fin.sum_univ_four, minkowskiMetric_zero_zero, minkowskiMetric_one_one,
    minkowskiMetric_two_two, minkowskiMetric_three_three,
    minkowskiMetric_of_ne (by decide : (0 : Fin 4) ≠ 1),
    minkowskiMetric_of_ne (by decide : (0 : Fin 4) ≠ 2),
    minkowskiMetric_of_ne (by decide : (0 : Fin 4) ≠ 3),
    minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 0),
    minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 2),
    minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 3),
    minkowskiMetric_of_ne (by decide : (2 : Fin 4) ≠ 0),
    minkowskiMetric_of_ne (by decide : (2 : Fin 4) ≠ 1),
    minkowskiMetric_of_ne (by decide : (2 : Fin 4) ≠ 3),
    minkowskiMetric_of_ne (by decide : (3 : Fin 4) ≠ 0),
    minkowskiMetric_of_ne (by decide : (3 : Fin 4) ≠ 1),
    minkowskiMetric_of_ne (by decide : (3 : Fin 4) ≠ 2)]
  ring

/-- Future-pointing timelike domain of Godunov variables $\psi = (\psi^0, \psi^1, \psi^2, \psi^3)$:
$\psi^0 > 0$ and $(\psi^1)^2 + (\psi^2)^2 + (\psi^3)^2 < (\psi^0)^2$. -/
def isTimelikeGodunov4 (ψ : Fin 4 → ℝ) : Prop :=
  0 < ψ 0 ∧ (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2 < ψ 0 ^ 2)

/-- Characterization of `isTimelikeGodunov4`. -/
@[simp, grind =]
theorem isTimelikeGodunov4_iff (ψ : Fin 4 → ℝ) :
    isTimelikeGodunov4 ψ ↔ 0 < ψ 0 ∧ (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2 < ψ 0 ^ 2) := Iff.rfl

theorem neg_minkowskiInner4_pos_of_isTimelikeGodunov4 {ψ : Fin 4 → ℝ}
    (hψ : isTimelikeGodunov4 ψ) : 0 < -minkowskiInner4 ψ ψ := by
  rw [minkowskiInner4_eq]
  linarith [hψ.2]

/-- Fluid temperature $\theta = (-\psi_\gamma \psi^\gamma)^{-1/2}$ in four-dimensional Godunov
variables. -/
def temp4 (ψ : Fin 4 → ℝ) : ℝ :=
  (Real.sqrt (-minkowskiInner4 ψ ψ))⁻¹

/-- Definitional formula for `temp4`. -/
theorem temp4_def (ψ : Fin 4 → ℝ) : temp4 ψ = (Real.sqrt (-minkowskiInner4 ψ ψ))⁻¹ := rfl

theorem temp4_pos {ψ : Fin 4 → ℝ} (hψ : isTimelikeGodunov4 ψ) : 0 < temp4 ψ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (neg_minkowskiInner4_pos_of_isTimelikeGodunov4 hψ))

/-- Normalized four-velocity $u^\alpha = \theta \psi^\alpha$. -/
def fourVel4 (ψ : Fin 4 → ℝ) (α : Fin 4) : ℝ :=
  temp4 ψ * ψ α

/-- Definitional formula for `fourVel4`. -/
theorem fourVel4_def (ψ : Fin 4 → ℝ) (α : Fin 4) : fourVel4 ψ α = temp4 ψ * ψ α := rfl

/-- Unit timelike normalization $g_{\alpha\beta} u^\alpha u^\beta = -1$ of the four-velocity. -/
theorem minkowskiInner4_fourVel4 {ψ : Fin 4 → ℝ} (hψ : isTimelikeGodunov4 ψ) :
    minkowskiInner4 (fourVel4 ψ) (fourVel4 ψ) = -1 := by
  have hpos := neg_minkowskiInner4_pos_of_isTimelikeGodunov4 hψ
  have hne : minkowskiInner4 ψ ψ ≠ 0 := by linarith
  have hsq : Real.sqrt (-minkowskiInner4 ψ ψ) ^ 2 = -minkowskiInner4 ψ ψ :=
    Real.sq_sqrt hpos.le
  calc minkowskiInner4 (fourVel4 ψ) (fourVel4 ψ)
    _ = temp4 ψ ^ 2 * minkowskiInner4 ψ ψ := by
        simp only [minkowskiInner4_eq, fourVel4_def]
        ring
    _ = ((Real.sqrt (-minkowskiInner4 ψ ψ)) ^ 2)⁻¹ * minkowskiInner4 ψ ψ := by
        rw [temp4_def, inv_pow]
    _ = (-minkowskiInner4 ψ ψ)⁻¹ * minkowskiInner4 ψ ψ := by
        rw [hsq]
    _ = -1 := by
        field_simp [hne]

/-- Pure-radiation equation of state $p(\theta) = \frac{1}{3} \theta^4$. -/
def radiationPressure (θ : ℝ) : ℝ :=
  (1 / 3 : ℝ) * θ ^ 4

/-- Definitional formula for `radiationPressure`. -/
theorem radiationPressure_def (θ : ℝ) : radiationPressure θ = (1 / 3 : ℝ) * θ ^ 4 := rfl

/-- Ideal pure-radiation energy-momentum tensor
$T^{\alpha\beta} = \theta^3 p'(\theta) \psi^\alpha \psi^\beta + p(\theta) g^{\alpha\beta}
= \frac{4}{3}\theta^4 u^\alpha u^\beta + \frac{1}{3}\theta^4 g^{\alpha\beta}$. -/
def idealEMT4 (ψ : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  (4 / 3 : ℝ) * temp4 ψ ^ 4 * fourVel4 ψ α * fourVel4 ψ β +
    radiationPressure (temp4 ψ) * minkowskiMetric α β

/-- Spatial orthogonal projector $\Pi^{\alpha\beta} = u^\alpha u^\beta + g^{\alpha\beta}$. -/
def spatialProj4 (ψ : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  fourVel4 ψ α * fourVel4 ψ β + minkowskiMetric α β

/-- Shear-viscosity tensor $B_{\mathrm{visc}}^{\alpha\beta\gamma\delta} =
\Pi^{\alpha\gamma}\Pi^{\beta\delta} + \Pi^{\alpha\delta}\Pi^{\beta\gamma}
- \frac{2}{3}\Pi^{\alpha\beta}\Pi^{\gamma\delta}$. -/
def bVisc4 (ψ : Fin 4 → ℝ) (α β γ δ : Fin 4) : ℝ :=
  spatialProj4 ψ α γ * spatialProj4 ψ β δ +
    spatialProj4 ψ α δ * spatialProj4 ψ β γ -
    (2 / 3 : ℝ) * spatialProj4 ψ α β * spatialProj4 ψ γ δ

/-- Causal bulk/energy tensor $B_1^{\alpha\beta\gamma\delta} =
(3 u^\alpha u^\beta + \Pi^{\alpha\beta})(3 u^\gamma u^\delta + \Pi^{\gamma\delta})$. -/
def b1Tensor4 (ψ : Fin 4 → ℝ) (α β γ δ : Fin 4) : ℝ :=
  (3 * fourVel4 ψ α * fourVel4 ψ β + spatialProj4 ψ α β) *
    (3 * fourVel4 ψ γ * fourVel4 ψ δ + spatialProj4 ψ γ δ)

/-- Causal momentum-relaxation tensor $B_2^{\alpha\beta\gamma\delta} =
g_{\epsilon\rho}(u^\alpha \Pi^{\beta\epsilon} + u^\beta \Pi^{\alpha\epsilon})
(u^\gamma \Pi^{\delta\rho} + u^\delta \Pi^{\gamma\rho})$. -/
def b2Tensor4 (ψ : Fin 4 → ℝ) (α β γ δ : Fin 4) : ℝ :=
  ∑ ε : Fin 4, minkowskiMetric ε ε *
    (fourVel4 ψ α * spatialProj4 ψ β ε + fourVel4 ψ β * spatialProj4 ψ α ε) *
    (fourVel4 ψ γ * spatialProj4 ψ δ ε + fourVel4 ψ δ * spatialProj4 ψ γ ε)

/-- Total BDN four-rank dissipation tensor
$B^{\alpha\beta\gamma\delta} = \eta B_{\mathrm{visc}}^{\alpha\beta\gamma\delta}
- \mu B_1^{\alpha\beta\gamma\delta} - \nu B_2^{\alpha\beta\gamma\delta}$. -/
def dissipationTensor4 (η μ ν : ℝ) (ψ : Fin 4 → ℝ) (α β γ δ : Fin 4) : ℝ :=
  η * bVisc4 ψ α β γ δ - μ * b1Tensor4 ψ α β γ δ - ν * b2Tensor4 ψ α β γ δ

/-- Subluminality condition `\eqref{luminal}` for positive BDN parameters $(\eta, \mu, \nu)$:
$\mu \ge \frac{4}{3}\eta$ and $\nu \le \left(\frac{1}{3\eta} - \frac{1}{9\mu}\right)^{-1}$. -/
def IsSubluminalBDN (η μ ν : ℝ) : Prop :=
  0 < η ∧ 0 < μ ∧ 0 < ν ∧
    (4 / 3 : ℝ) * η ≤ μ ∧
    ν ≤ (1 / (3 * η) - 1 / (9 * μ))⁻¹

/-- Sharp causality condition `\eqref{sharpCausal}` for positive BDN parameters $(\eta, \mu, \nu)$:
$\mu \ge \frac{4}{3}\eta$ and $\nu = \left(\frac{1}{3\eta} - \frac{1}{9\mu}\right)^{-1}$. -/
def IsSharplyCausalBDN (η μ ν : ℝ) : Prop :=
  0 < η ∧ 0 < μ ∧ 0 < ν ∧
    (4 / 3 : ℝ) * η ≤ μ ∧
    ν = (1 / (3 * η) - 1 / (9 * μ))⁻¹

theorem IsSharplyCausalBDN.toSubluminal {η μ ν : ℝ} (h : IsSharplyCausalBDN η μ ν) :
    IsSubluminalBDN η μ ν :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.le⟩

/-- Unit spacelike shock-normal condition $\xi^\beta \xi_\beta = 1$ (`\eqref{shockWave}`). -/
def IsUnitSpacelike4 (ξ : Fin 4 → ℝ) : Prop :=
  minkowskiInner4 ξ ξ = 1

/-- Normal flux $q^\alpha(\psi) = \xi_\beta T^{\alpha\beta}(\psi)$ across a shock front with
unit spacelike normal $\xi$. -/
def normalFlux4 (ξ ψ : Fin 4 → ℝ) (α : Fin 4) : ℝ :=
  ∑ β : Fin 4, minkowskiMetric β β * ξ β * idealEMT4 ψ α β

/-- A global smooth heteroclinic dissipative shock profile
$\tilde{\psi} : \mathbb{R} \to \mathbb{R}^4$ connecting end-states $\psi_-$ and $\psi_+$ along
unit spacelike direction $\xi$ (`\eqref{endStates}`–`\eqref{profileEquation}`). -/
def IsDissipativeShockProfile4 (η μ ν : ℝ) (ξ ψ_minus ψ_plus : Fin 4 → ℝ)
    (ψ : ℝ → Fin 4 → ℝ) : Prop :=
  IsUnitSpacelike4 ξ ∧
    (∀ z : ℝ, isTimelikeGodunov4 (ψ z)) ∧
    Tendsto ψ atBot (𝓝 ψ_minus) ∧
    Tendsto ψ atTop (𝓝 ψ_plus) ∧
    (∀ α : Fin 4, normalFlux4 ξ ψ_plus α = normalFlux4 ξ ψ_minus α) ∧
    ∀ z : ℝ, DifferentiableAt ℝ ψ z ∧
      ∀ α : Fin 4,
        (∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          minkowskiMetric β β * ξ β * minkowskiMetric δ δ * ξ δ *
            dissipationTensor4 η μ ν (ψ z) α β γ δ *
            (minkowskiMetric γ γ * deriv (fun s ↦ ψ s γ) z)) =
        normalFlux4 ξ (ψ z) α - normalFlux4 ξ ψ_minus α

end FourDimensionalModel

/-! ### 2. Standing Shock Reduction and Planar Dynamical System (Section 2) -/

section PlanarReduction

/-- Planar Godunov state space
$\Psi = \{\psi = (\psi^0, \psi^1) \in \mathbb{R}^2 : \psi^0 > |\psi^1|\}$. -/
def isTimelikeGodunov2 (ψ : Fin 2 → ℝ) : Prop :=
  |ψ 1| < ψ 0

/-- Characterization of `isTimelikeGodunov2`. -/
@[simp, grind =]
theorem isTimelikeGodunov2_iff (ψ : Fin 2 → ℝ) :
    isTimelikeGodunov2 ψ ↔ |ψ 1| < ψ 0 := Iff.rfl

theorem zero_lt_first_of_isTimelikeGodunov2 {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) :
    0 < ψ 0 :=
  lt_of_le_of_lt (abs_nonneg (ψ 1)) hψ

theorem sub_sq_pos_of_isTimelikeGodunov2 {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) :
    0 < ψ 0 ^ 2 - ψ 1 ^ 2 := by
  have habs : |ψ 1| < |ψ 0| := by
    rwa [abs_of_pos (zero_lt_first_of_isTimelikeGodunov2 hψ)]
  have hsq : ψ 1 ^ 2 < ψ 0 ^ 2 := sq_lt_sq.mpr habs
  linarith

/-- Embedding of planar Godunov state $(\psi^0, \psi^1)$ into four-dimensional state
$(\psi^0, \psi^1, 0, 0)$ with $\psi^2 = \psi^3 = 0$. -/
def embedPlanar4 (ψ : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![ψ 0, ψ 1, 0, 0]

@[simp, grind =]
theorem embedPlanar4_zero (ψ : Fin 2 → ℝ) : embedPlanar4 ψ 0 = ψ 0 := rfl

@[simp, grind =]
theorem embedPlanar4_one (ψ : Fin 2 → ℝ) : embedPlanar4 ψ 1 = ψ 1 := rfl

@[simp, grind =]
theorem embedPlanar4_two (ψ : Fin 2 → ℝ) : embedPlanar4 ψ 2 = 0 := rfl

@[simp, grind =]
theorem embedPlanar4_three (ψ : Fin 2 → ℝ) : embedPlanar4 ψ 3 = 0 := rfl

theorem isTimelikeGodunov4_embedPlanar4_iff (ψ : Fin 2 → ℝ) :
    isTimelikeGodunov4 (embedPlanar4 ψ) ↔ isTimelikeGodunov2 ψ := by
  rw [isTimelikeGodunov4_iff, isTimelikeGodunov2_iff]
  simp only [embedPlanar4_zero, embedPlanar4_one, embedPlanar4_two, embedPlanar4_three,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  constructor
  · rintro ⟨h0, hsq⟩
    have habs : |ψ 1| < |ψ 0| := sq_lt_sq.mp hsq
    rwa [abs_of_pos h0] at habs
  · intro h
    have h0 : 0 < ψ 0 := lt_of_le_of_lt (abs_nonneg _) h
    refine ⟨h0, sq_lt_sq.mpr ?_⟩
    rwa [abs_of_pos h0]

/-- Standing shock front unit spacelike normal $\xi = (0, 1, 0, 0)$. -/
def standingNormal4 : Fin 4 → ℝ :=
  ![0, 1, 0, 0]

theorem isUnitSpacelike4_standingNormal4 : IsUnitSpacelike4 standingNormal4 := by
  simp [IsUnitSpacelike4, minkowskiInner4_eq, standingNormal4]

/-- Planar fluid temperature $\theta = ((\psi^0)^2 - (\psi^1)^2)^{-1/2}$ (`\eqref{FormulasV}`). -/
def temp2 (ψ : Fin 2 → ℝ) : ℝ :=
  (Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2))⁻¹

/-- Definitional formula for `temp2`. -/
theorem temp2_def (ψ : Fin 2 → ℝ) : temp2 ψ = (Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2))⁻¹ := rfl

theorem temp2_pos {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) : 0 < temp2 ψ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (sub_sq_pos_of_isTimelikeGodunov2 hψ))

theorem temp4_embedPlanar4 (ψ : Fin 2 → ℝ) : temp4 (embedPlanar4 ψ) = temp2 ψ := by
  simp only [temp4_def, temp2_def, minkowskiInner4_eq, embedPlanar4_zero, embedPlanar4_one,
    embedPlanar4_two, embedPlanar4_three]
  congr 2
  ring

/-- Planar temporal velocity component $u = u^0 = \theta \psi^0$ (`\eqref{FormulasV}`). -/
def velU2 (ψ : Fin 2 → ℝ) : ℝ :=
  temp2 ψ * ψ 0

/-- Planar spatial velocity component $v = u^1 = \theta \psi^1$ (`\eqref{FormulasV}`). -/
def velV2 (ψ : Fin 2 → ℝ) : ℝ :=
  temp2 ψ * ψ 1

/-- Definitional formula for `velU2`. -/
theorem velU2_def (ψ : Fin 2 → ℝ) : velU2 ψ = temp2 ψ * ψ 0 := rfl

/-- Definitional formula for `velV2`. -/
theorem velV2_def (ψ : Fin 2 → ℝ) : velV2 ψ = temp2 ψ * ψ 1 := rfl

theorem velU2_pos {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) : 0 < velU2 ψ :=
  mul_pos (temp2_pos hψ) (zero_lt_first_of_isTimelikeGodunov2 hψ)

/-- Lorentzian velocity identity $u^2 - v^2 = 1$ (equivalently $u^2 = 1 + v^2$) on $\Psi$. -/
theorem velU2_sq_sub_velV2_sq {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) :
    velU2 ψ ^ 2 - velV2 ψ ^ 2 = 1 := by
  have hpos := sub_sq_pos_of_isTimelikeGodunov2 hψ
  simp only [velU2_def, velV2_def, temp2_def]
  have hsq : Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ^ 2 = ψ 0 ^ 2 - ψ 1 ^ 2 := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  linarith

theorem velU2_sq_eq_one_add_velV2_sq {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) :
    velU2 ψ ^ 2 = 1 + velV2 ψ ^ 2 := by
  linarith [velU2_sq_sub_velV2_sq hψ]

/-- Dimensionless sharply-causal viscosity ratio $\varepsilon = \frac{4\eta}{3\mu} \in (0, 1]$
(`README.md#formalization-notes` note on `\eqref{defEps}`). -/
def causalEps (η μ : ℝ) : ℝ :=
  (4 * η) / (3 * μ)

/-- Definitional formula for `causalEps`. -/
theorem causalEps_def (η μ : ℝ) : causalEps η μ = (4 * η) / (3 * μ) := rfl

/-- Exact equivalence between sharp causality `\eqref{sharpCausal}` for positive parameters
$(\eta, \mu, \nu)$ and $\varepsilon = \frac{4\eta}{3\mu} \in (0, 1]$ with
$\frac{\nu}{\mu} = \frac{9\varepsilon}{4 - \varepsilon}$. -/
theorem isSharplyCausalBDN_iff {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    IsSharplyCausalBDN η μ ν ↔
      causalEps η μ ∈ Set.Ioc 0 1 ∧
        ν / μ = 9 * causalEps η μ / (4 - causalEps η μ) := by
  have hε_pos : 0 < causalEps η μ := by
    rw [causalEps_def]
    positivity
  constructor
  · rintro ⟨_, _, _, hmu_ge, hnu_eq⟩
    have hε_le : causalEps η μ ≤ 1 := by
      rw [causalEps_def, div_le_one (by positivity)]
      linarith
    have h4sub : 4 - causalEps η μ ≠ 0 := by linarith
    have h4sub' : 4 - 4 * η / (3 * μ) ≠ 0 := by rw [← causalEps_def]; exact h4sub
    have hdenom : 3 * μ - η ≠ 0 := by linarith
    have hinv_eq : (1 / (3 * η) - 1 / (9 * μ))⁻¹ = 9 * η * μ / (3 * μ - η) := by
      have hdiff : 1 / (3 * η) - 1 / (9 * μ) = (3 * μ - η) / (9 * η * μ) := by
        field_simp [hη.ne', hμ.ne']
        ring
      rw [hdiff, inv_div]
    refine ⟨⟨hε_pos, hε_le⟩, ?_⟩
    rw [hnu_eq, hinv_eq, causalEps_def]
    field_simp [hμ.ne', hdenom, h4sub']
  · rintro ⟨⟨_, hε_le⟩, hratio⟩
    have hmu_ge : (4 / 3 : ℝ) * η ≤ μ := by
      rw [causalEps_def, div_le_one (by positivity)] at hε_le
      linarith
    have h4sub : 4 - causalEps η μ ≠ 0 := by linarith
    have h4sub' : 4 - 4 * η / (3 * μ) ≠ 0 := by rw [← causalEps_def]; exact h4sub
    have hdenom : 3 * μ - η ≠ 0 := by linarith
    have hinv_eq : (1 / (3 * η) - 1 / (9 * μ))⁻¹ = 9 * η * μ / (3 * μ - η) := by
      have hdiff : 1 / (3 * η) - 1 / (9 * μ) = (3 * μ - η) / (9 * η * μ) := by
        field_simp [hη.ne', hμ.ne']
        ring
      rw [hdiff, inv_div]
    refine ⟨hη, hμ, hν, hmu_ge, ?_⟩
    have hnu : ν = (9 * causalEps η μ / (4 - causalEps η μ)) * μ :=
      (div_eq_iff hμ.ne').mp hratio
    rw [hnu, hinv_eq, causalEps_def]
    field_simp [hμ.ne', hdenom, h4sub']

/-- Counterexample to the printed formula $\varepsilon = \frac{4\nu}{3\mu}$ in `\eqref{defEps}`
(line 204 of `OscillatingShocks.tex`): at the sonic sharply causal parameters
$(\eta, \mu, \nu) = (1, 4/3, 4)$, `IsSharplyCausalBDN` holds, whereas $\frac{4\nu}{3\mu} = 4
\notin (0, 1]$ and $4 - \frac{4\nu}{3\mu} = 0$, while `causalEps 1 (4 / 3) = 1 ∈ (0, 1]` and
$\nu / \mu = 9\,\mathrm{causalEps}(1, 4/3) / (4 - \mathrm{causalEps}(1, 4/3))$
(`README.md#formalization-notes`). -/
theorem defEps_counterexample :
    IsSharplyCausalBDN 1 (4 / 3) 4 ∧
    (4 * (4 : ℝ)) / (3 * (4 / 3)) ∉ Set.Ioc 0 1 ∧
    4 - (4 * (4 : ℝ)) / (3 * (4 / 3)) = 0 ∧
    causalEps 1 (4 / 3) ∈ Set.Ioc 0 1 ∧
    (4 : ℝ) / (4 / 3) = 9 * causalEps 1 (4 / 3) / (4 - causalEps 1 (4 / 3)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_,
    by norm_num, ?_, ?_⟩
  · simp only [Set.mem_Ioc, not_and_or, not_lt, not_le]
    right
    norm_num
  · rw [causalEps_def]
    norm_num
  · rw [causalEps_def]
    norm_num

/-- Planar shear-viscosity matrix $B_{\mathrm{visc}}(\psi)$ (`\eqref{odeSystem2}`). -/
def bViscMat (ψ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := velU2 ψ
  let v := velV2 ψ
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then u ^ 2 * v ^ 2 else -u ^ 3 * v)
    else (if j = 0 then -u ^ 3 * v else u ^ 4)

/-- Planar causal bulk matrix $B_1(\psi)$ (`\eqref{odeSystem2}`). -/
def b1Mat (ψ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := velU2 ψ
  let v := velV2 ψ
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 16 * u ^ 2 * v ^ 2 else -4 * u * v * (4 * v ^ 2 + 1))
    else (if j = 0 then -4 * u * v * (4 * v ^ 2 + 1) else (4 * v ^ 2 + 1) ^ 2)

/-- Planar causal momentum-relaxation matrix $B_2(\psi)$ (`\eqref{odeSystem2}`). -/
def b2Mat (ψ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := velU2 ψ
  let v := velV2 ψ
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (u ^ 2 + v ^ 2) ^ 2 else -2 * (u ^ 2 + v ^ 2) * u * v)
    else (if j = 0 then -2 * (u ^ 2 + v ^ 2) * u * v else 4 * u ^ 2 * v ^ 2)

/-- Reduced planar dissipation matrix
$B^\#(\psi, \varepsilon) = \varepsilon B_{\mathrm{visc}}(\psi) - B_1(\psi)
- \frac{9\varepsilon}{4 - \varepsilon} B_2(\psi)$ (`\eqref{odeSystem2}`). -/
def bSharpMat (ψ : Fin 2 → ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ε • bViscMat ψ - b1Mat ψ - (9 * ε / (4 - ε)) • b2Mat ψ

@[simp, grind =]
theorem bSharpMat_zero_zero (ψ : Fin 2 → ℝ) (ε : ℝ) :
    bSharpMat ψ ε 0 0 =
      ε * velU2 ψ ^ 2 * velV2 ψ ^ 2 - 16 * velU2 ψ ^ 2 * velV2 ψ ^ 2 -
        (9 * ε / (4 - ε)) * (velU2 ψ ^ 2 + velV2 ψ ^ 2) ^ 2 := by
  simp [bSharpMat, bViscMat, b1Mat, b2Mat]; ring

@[simp, grind =]
theorem bSharpMat_zero_one (ψ : Fin 2 → ℝ) (ε : ℝ) :
    bSharpMat ψ ε 0 1 =
      -ε * velU2 ψ ^ 3 * velV2 ψ + 4 * velU2 ψ * velV2 ψ * (4 * velV2 ψ ^ 2 + 1) +
        (9 * ε / (4 - ε)) * (2 * (velU2 ψ ^ 2 + velV2 ψ ^ 2) * velU2 ψ * velV2 ψ) := by
  simp [bSharpMat, bViscMat, b1Mat, b2Mat]; ring

@[simp, grind =]
theorem bSharpMat_one_zero (ψ : Fin 2 → ℝ) (ε : ℝ) :
    bSharpMat ψ ε 1 0 = bSharpMat ψ ε 0 1 := by
  simp [bSharpMat, bViscMat, b1Mat, b2Mat]

@[simp, grind =]
theorem bSharpMat_one_one (ψ : Fin 2 → ℝ) (ε : ℝ) :
    bSharpMat ψ ε 1 1 =
      ε * velU2 ψ ^ 4 - (4 * velV2 ψ ^ 2 + 1) ^ 2 -
        (9 * ε / (4 - ε)) * (4 * velU2 ψ ^ 2 * velV2 ψ ^ 2) := by
  simp [bSharpMat, bViscMat, b1Mat, b2Mat]

/-- Planar flux vector $F(\psi, q) = \begin{pmatrix} -\frac{4}{3}\theta^4 v u + q^0 \\
\theta^4(\frac{4}{3}v^2 + \frac{1}{3}) - q^1 \end{pmatrix}$ (`\eqref{odeSystem2}`). -/
def fluxVec (ψ : Fin 2 → ℝ) (q0 q1 : ℝ) : Fin 2 → ℝ :=
  ![-(4 / 3 : ℝ) * temp2 ψ ^ 4 * velV2 ψ * velU2 ψ + q0,
    temp2 ψ ^ 4 * ((4 / 3 : ℝ) * velV2 ψ ^ 2 + (1 / 3 : ℝ)) - q1]

@[simp, grind =]
theorem fluxVec_zero (ψ : Fin 2 → ℝ) (q0 q1 : ℝ) :
    fluxVec ψ q0 q1 0 = -(4 / 3 : ℝ) * temp2 ψ ^ 4 * velV2 ψ * velU2 ψ + q0 := rfl

@[simp, grind =]
theorem fluxVec_one (ψ : Fin 2 → ℝ) (q0 q1 : ℝ) :
    fluxVec ψ q0 q1 1 = temp2 ψ ^ 4 * ((4 / 3 : ℝ) * velV2 ψ ^ 2 + (1 / 3 : ℝ)) - q1 := rfl

/-- Exact 4D-to-2D standing-shock flux identity: for $\xi = (0, 1, 0, 0)$ and
$\psi_4 = (\psi^0, \psi^1, 0, 0)$, the lowered residual
$g_{\alpha\alpha}(T^{\alpha 1}(\psi_4) - q^\alpha)$ equals `fluxVec ψ q0 q1 α` for
$\alpha \in \{0, 1\}$ and vanishes for $\alpha \in \{2, 3\}$. -/
theorem lowered_normalFlux4_embedPlanar4_eq (ψ : Fin 2 → ℝ) (q0 q1 : ℝ) :
    let q4 : Fin 4 → ℝ := ![q0, q1, 0, 0]
    (minkowskiMetric 0 0 * (normalFlux4 standingNormal4 (embedPlanar4 ψ) 0 - q4 0) =
        fluxVec ψ q0 q1 0) ∧
      (minkowskiMetric 1 1 * (normalFlux4 standingNormal4 (embedPlanar4 ψ) 1 - q4 1) =
        fluxVec ψ q0 q1 1) ∧
      (normalFlux4 standingNormal4 (embedPlanar4 ψ) 2 - q4 2 = 0) ∧
      (normalFlux4 standingNormal4 (embedPlanar4 ψ) 3 - q4 3 = 0) := by
  intro q4
  have hθ : temp4 (embedPlanar4 ψ) = temp2 ψ := temp4_embedPlanar4 ψ
  have hu0 : fourVel4 (embedPlanar4 ψ) 0 = velU2 ψ := by
    simp [fourVel4_def, velU2_def, hθ]
  have hu1 : fourVel4 (embedPlanar4 ψ) 1 = velV2 ψ := by
    simp [fourVel4_def, velV2_def, hθ]
  have hu2 : fourVel4 (embedPlanar4 ψ) 2 = 0 := by simp [fourVel4_def]
  have hu3 : fourVel4 (embedPlanar4 ψ) 3 = 0 := by simp [fourVel4_def]
  have hflux : ∀ α : Fin 4,
      normalFlux4 standingNormal4 (embedPlanar4 ψ) α = idealEMT4 (embedPlanar4 ψ) α 1 := by
    intro α
    simp [normalFlux4, Fin.sum_univ_four, standingNormal4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hflux 0]
    simp [idealEMT4, radiationPressure_def, hθ, hu0, hu1, fluxVec_zero, q4]
    ring
  · rw [hflux 1]
    simp [idealEMT4, radiationPressure_def, hθ, hu1, fluxVec_one, q4]
    ring
  · rw [hflux 2]
    simp [idealEMT4, hu2, q4]
  · rw [hflux 3]
    simp [idealEMT4, hu3, q4]

private lemma standing_contraction_eq (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (w : Fin 2 → ℝ) (α : Fin 4) :
    (∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
      minkowskiMetric β β * standingNormal4 β * minkowskiMetric δ δ * standingNormal4 δ *
        T α β γ δ * (minkowskiMetric γ γ * embedPlanar4 w γ)) =
      T α 1 0 1 * (-w 0) + T α 1 1 1 * w 1 := by
  simp [Fin.sum_univ_four, standingNormal4, embedPlanar4]

private lemma mulVec_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    (M *ᵥ w) 0 = M 0 0 * w 0 + M 0 1 * w 1 ∧
      (M *ᵥ w) 1 = M 1 0 * w 0 + M 1 1 * w 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma b2Tensor4_eq (ψ : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    b2Tensor4 ψ α β γ δ =
      -(fourVel4 ψ α * spatialProj4 ψ β 0 + fourVel4 ψ β * spatialProj4 ψ α 0) *
          (fourVel4 ψ γ * spatialProj4 ψ δ 0 + fourVel4 ψ δ * spatialProj4 ψ γ 0) +
        (fourVel4 ψ α * spatialProj4 ψ β 1 + fourVel4 ψ β * spatialProj4 ψ α 1) *
          (fourVel4 ψ γ * spatialProj4 ψ δ 1 + fourVel4 ψ δ * spatialProj4 ψ γ 1) +
        (fourVel4 ψ α * spatialProj4 ψ β 2 + fourVel4 ψ β * spatialProj4 ψ α 2) *
          (fourVel4 ψ γ * spatialProj4 ψ δ 2 + fourVel4 ψ δ * spatialProj4 ψ γ 2) +
        (fourVel4 ψ α * spatialProj4 ψ β 3 + fourVel4 ψ β * spatialProj4 ψ α 3) *
          (fourVel4 ψ γ * spatialProj4 ψ δ 3 + fourVel4 ψ δ * spatialProj4 ψ γ 3) := by
  simp only [b2Tensor4, Fin.sum_univ_four, minkowskiMetric_zero_zero, minkowskiMetric_one_one,
    minkowskiMetric_two_two, minkowskiMetric_three_three]
  ring

/-- Exact 4D-to-2D standing-shock dissipation contraction: under sharp causality
`IsSharplyCausalBDN`, for $\xi = (0, 1, 0, 0)$ and $\psi_4 = (\psi^0, \psi^1, 0, 0)$, the 4D
dissipation contraction on tangential variations $w_4 = (w^0, w^1, 0, 0)$ equals
$\mu (B^\#(\psi, \varepsilon) w)_\alpha$ for $\alpha \in \{0, 1\}$ and vanishes for
$\alpha \in \{2, 3\}$. -/
theorem dissipationTensor4_embedPlanar4_eq {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν)
    (hcausal : IsSharplyCausalBDN η μ ν) {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ)
    (w : Fin 2 → ℝ) :
    let w4 := embedPlanar4 w
    let lhs (α : Fin 4) := ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
      minkowskiMetric β β * standingNormal4 β * minkowskiMetric δ δ * standingNormal4 δ *
        dissipationTensor4 η μ ν (embedPlanar4 ψ) α β γ δ * (minkowskiMetric γ γ * w4 γ)
    minkowskiMetric 0 0 * lhs 0 = μ * (bSharpMat ψ (causalEps η μ) *ᵥ w) 0 ∧
      minkowskiMetric 1 1 * lhs 1 = μ * (bSharpMat ψ (causalEps η μ) *ᵥ w) 1 ∧
      lhs 2 = 0 ∧
      lhs 3 = 0 := by
  intro w4 lhs
  obtain ⟨⟨_, hε_le⟩, hratio⟩ := (isSharplyCausalBDN_iff hη hμ hν).mp hcausal
  set ε := causalEps η μ
  have h4sub : 4 - ε ≠ 0 := by linarith
  have hθ : temp4 (embedPlanar4 ψ) = temp2 ψ := temp4_embedPlanar4 ψ
  have hu0 : fourVel4 (embedPlanar4 ψ) 0 = velU2 ψ := by simp [fourVel4_def, velU2_def, hθ]
  have hu1 : fourVel4 (embedPlanar4 ψ) 1 = velV2 ψ := by simp [fourVel4_def, velV2_def, hθ]
  have hu2 : fourVel4 (embedPlanar4 ψ) 2 = 0 := by simp [fourVel4_def]
  have hu3 : fourVel4 (embedPlanar4 ψ) 3 = 0 := by simp [fourVel4_def]
  have huv : velU2 ψ ^ 2 = 1 + velV2 ψ ^ 2 := velU2_sq_eq_one_add_velV2_sq hψ
  have huv3 : velU2 ψ ^ 3 = velU2 ψ * (1 + velV2 ψ ^ 2) := by
    linear_combination velU2 ψ * huv
  have huv4 : velU2 ψ ^ 4 = (1 + velV2 ψ ^ 2) ^ 2 := by
    linear_combination (velU2 ψ ^ 2 + 1 + velV2 ψ ^ 2) * huv
  have hη_eq : η = (3 / 4 : ℝ) * μ * ε := by
    dsimp [ε]; rw [causalEps_def]; field_simp [hμ.ne']
  have hν_eq : ν = (9 * ε / (4 - ε)) * μ :=
    (div_eq_iff hμ.ne').mp hratio
  have hred : ∀ α : Fin 4,
      lhs α = dissipationTensor4 η μ ν (embedPlanar4 ψ) α 1 0 1 * (-w 0) +
        dissipationTensor4 η μ ν (embedPlanar4 ψ) α 1 1 1 * w 1 :=
    standing_contraction_eq (dissipationTensor4 η μ ν (embedPlanar4 ψ)) w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hred 0, (mulVec_fin2 _ _).1]
    dsimp only [dissipationTensor4, bVisc4, b1Tensor4]
    rw [b2Tensor4_eq, b2Tensor4_eq]
    dsimp only [spatialProj4]
    rw [hu0, hu1, hu2, hu3, bSharpMat_zero_zero, bSharpMat_zero_one, hη_eq, hν_eq]
    simp only [minkowskiMetric_zero_zero, minkowskiMetric_one_one,
      minkowskiMetric_of_ne (by decide : (0 : Fin 4) ≠ 1),
      minkowskiMetric_of_ne (by decide : (0 : Fin 4) ≠ 2),
      minkowskiMetric_of_ne (by decide : (0 : Fin 4) ≠ 3),
      minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 0),
      minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 2),
      minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 3)]
    field_simp [h4sub]
    ring_nf
    rw [huv4, huv3, huv]
    ring
  · rw [hred 1, (mulVec_fin2 _ _).2]
    dsimp only [dissipationTensor4, bVisc4, b1Tensor4]
    rw [b2Tensor4_eq, b2Tensor4_eq]
    dsimp only [spatialProj4]
    rw [hu0, hu1, hu2, hu3, bSharpMat_one_zero, bSharpMat_zero_one, bSharpMat_one_one, hη_eq, hν_eq]
    simp only [minkowskiMetric_zero_zero, minkowskiMetric_one_one,
      minkowskiMetric_of_ne (by decide : (0 : Fin 4) ≠ 1),
      minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 0),
      minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 2),
      minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 3)]
    field_simp [h4sub]
    ring_nf
    rw [huv4, huv3, huv]
    ring
  · rw [hred 2]
    simp only [dissipationTensor4, bVisc4, b1Tensor4, b2Tensor4_eq, spatialProj4, hu2, hu3,
      minkowskiMetric_of_ne (by decide : (2 : Fin 4) ≠ 0),
      minkowskiMetric_of_ne (by decide : (2 : Fin 4) ≠ 1),
      minkowskiMetric_of_ne (by decide : (2 : Fin 4) ≠ 3),
      minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 2),
      minkowskiMetric_of_ne (by decide : (0 : Fin 4) ≠ 2)]
    ring
  · rw [hred 3]
    simp only [dissipationTensor4, bVisc4, b1Tensor4, b2Tensor4_eq, spatialProj4, hu2, hu3,
      minkowskiMetric_of_ne (by decide : (3 : Fin 4) ≠ 0),
      minkowskiMetric_of_ne (by decide : (3 : Fin 4) ≠ 1),
      minkowskiMetric_of_ne (by decide : (3 : Fin 4) ≠ 2),
      minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 3),
      minkowskiMetric_of_ne (by decide : (0 : Fin 4) ≠ 3)]
    ring

end PlanarReduction

/-! ### 3. Dissipation Determinant and Flux Linearization -/

section LinearizationMatrices

/-- Determinant of the reduced planar dissipation matrix $B^\#(\psi, \varepsilon)$
(, line 257):
$\det B^\#(\psi, \varepsilon) =
\frac{9\varepsilon((8 + \varepsilon)v^2 + \varepsilon - 1)}{\varepsilon - 4}$. -/
theorem det_bSharpMat {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) {ε : ℝ} (hε : ε ≠ 4) :
    (bSharpMat ψ ε).det =
      9 * ε * ((8 + ε) * velV2 ψ ^ 2 + ε - 1) / (ε - 4) := by
  have huv : velU2 ψ ^ 2 = 1 + velV2 ψ ^ 2 := velU2_sq_eq_one_add_velV2_sq hψ
  have huv4 : velU2 ψ ^ 4 = (1 + velV2 ψ ^ 2) ^ 2 := by
    calc velU2 ψ ^ 4 = (velU2 ψ ^ 2) ^ 2 := by ring
      _ = (1 + velV2 ψ ^ 2) ^ 2 := by rw [huv]
  have h4sub : 4 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  have hsub4 : ε - 4 ≠ 0 := sub_ne_zero.mpr hε
  rw [Matrix.det_fin_two, bSharpMat_zero_zero, bSharpMat_one_zero, bSharpMat_zero_one,
    bSharpMat_one_one]
  field_simp [h4sub, hsub4]
  rw [huv4, huv]
  ring

/-- Scaled linearization matrix $A(\psi) = \begin{pmatrix} v(6v^2 + 5) & -u(6v^2 + 1) \\
-u(6v^2 + 1) & 3v(2v^2 + 1) \end{pmatrix}$ (`\eqref{linearization}`, line 295). -/
def linMatA (ψ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := velU2 ψ
  let v := velV2 ψ
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then v * (6 * v ^ 2 + 5) else -u * (6 * v ^ 2 + 1))
    else (if j = 0 then -u * (6 * v ^ 2 + 1) else 3 * v * (2 * v ^ 2 + 1))

/-- Determinant of $A(\psi)$: $\det A(\psi) = 2 v^2 - 1$ (line 314). -/
theorem det_linMatA {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) :
    (linMatA ψ).det = 2 * velV2 ψ ^ 2 - 1 := by
  have huv : velU2 ψ ^ 2 = 1 + velV2 ψ ^ 2 := velU2_sq_eq_one_add_velV2_sq hψ
  simp only [linMatA, Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, one_ne_zero]
  linear_combination -(6 * velV2 ψ ^ 2 + 1) ^ 2 * huv

/-- Trace of $\mathrm{adj}(B^\#(\psi, \varepsilon)) A(\psi)$ (line 318):
$\mathrm{tr}(\mathrm{adj}(B^\#(\psi, \varepsilon)) A(\psi)) =
\frac{3v}{\varepsilon - 4}((8 + \varepsilon^2)v^2 + \varepsilon^2 - 6\varepsilon - 4)$. -/
theorem trace_adjugate_bSharpMat_mul_linMatA {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ)
    {ε : ℝ} (hε : ε ≠ 4) :
    ((bSharpMat ψ ε).adjugate * linMatA ψ).trace =
      3 * velV2 ψ * ((8 + ε ^ 2) * velV2 ψ ^ 2 + ε ^ 2 - 6 * ε - 4) / (ε - 4) := by
  have huv : velU2 ψ ^ 2 = 1 + velV2 ψ ^ 2 := velU2_sq_eq_one_add_velV2_sq hψ
  have huv4 : velU2 ψ ^ 4 = (1 + velV2 ψ ^ 2) ^ 2 := by
    calc velU2 ψ ^ 4 = (velU2 ψ ^ 2) ^ 2 := by ring
      _ = (1 + velV2 ψ ^ 2) ^ 2 := by rw [huv]
  have h4sub : 4 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  have hsub4 : ε - 4 ≠ 0 := sub_ne_zero.mpr hε
  have hb00 : bSharpMat ψ ε 0 0 =
      ε * velU2 ψ ^ 2 * velV2 ψ ^ 2 - 16 * velU2 ψ ^ 2 * velV2 ψ ^ 2 -
        (9 * ε / (4 - ε)) * (velU2 ψ ^ 2 + velV2 ψ ^ 2) ^ 2 := by
    simp [bSharpMat, bViscMat, b1Mat, b2Mat]; ring
  have hb01 : bSharpMat ψ ε 0 1 =
      -ε * velU2 ψ ^ 3 * velV2 ψ + 4 * velU2 ψ * velV2 ψ * (4 * velV2 ψ ^ 2 + 1) +
        (9 * ε / (4 - ε)) * (2 * (velU2 ψ ^ 2 + velV2 ψ ^ 2) * velU2 ψ * velV2 ψ) := by
    simp [bSharpMat, bViscMat, b1Mat, b2Mat]; ring
  have hb10 : bSharpMat ψ ε 1 0 = bSharpMat ψ ε 0 1 := by
    simp [bSharpMat, bViscMat, b1Mat, b2Mat]
  have hb11 : bSharpMat ψ ε 1 1 =
      ε * velU2 ψ ^ 4 - (4 * velV2 ψ ^ 2 + 1) ^ 2 -
        (9 * ε / (4 - ε)) * (4 * velU2 ψ ^ 2 * velV2 ψ ^ 2) := by
    simp [bSharpMat, bViscMat, b1Mat, b2Mat]
  have ha00 : linMatA ψ 0 0 = velV2 ψ * (6 * velV2 ψ ^ 2 + 5) := by simp [linMatA]
  have ha01 : linMatA ψ 0 1 = -velU2 ψ * (6 * velV2 ψ ^ 2 + 1) := by simp [linMatA]
  have ha10 : linMatA ψ 1 0 = -velU2 ψ * (6 * velV2 ψ ^ 2 + 1) := by simp [linMatA]
  have ha11 : linMatA ψ 1 1 = 3 * velV2 ψ * (2 * velV2 ψ ^ 2 + 1) := by simp [linMatA]
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Matrix.adjugate_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hb00, hb01, hb10, hb11, ha00, ha01, ha10, ha11]
  field_simp [h4sub, hsub4]
  rw [huv4, huv]
  ring

/-- Trace of $B^\#(\psi, \varepsilon)^{-1} A(\psi)$ (, line 266). -/
theorem trace_bSharpMat_inv_mul_linMatA {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ)
    {ε : ℝ} (hε : ε ≠ 4) (hdet : (bSharpMat ψ ε).det ≠ 0) :
    ((bSharpMat ψ ε)⁻¹ * linMatA ψ).trace =
      -3 * velV2 ψ * ((8 + ε ^ 2) * velV2 ψ ^ 2 + ε ^ 2 - 6 * ε - 4) /
        ((4 - ε) * (bSharpMat ψ ε).det) := by
  have hinv : (bSharpMat ψ ε)⁻¹ = (bSharpMat ψ ε).det⁻¹ • (bSharpMat ψ ε).adjugate :=
    Matrix.inv_eq_right_inv (by
      rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul])
  rw [hinv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_adjugate_bSharpMat_mul_linMatA hψ hε]
  have h4sub : 4 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  have hsub4 : ε - 4 ≠ 0 := sub_ne_zero.mpr hε
  field_simp [h4sub, hsub4, hdet]
  ring

/-- Determinant of $B^\#(\psi, \varepsilon)^{-1} A(\psi)$ (, line 262). -/
theorem det_bSharpMat_inv_mul_linMatA {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) (ε : ℝ) :
    ((bSharpMat ψ ε)⁻¹ * linMatA ψ).det = (2 * velV2 ψ ^ 2 - 1) / (bSharpMat ψ ε).det := by
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, det_linMatA hψ, Ring.inverse_eq_inv]
  ring

/-- Fr\'echet differentiability and Jacobian matrix of `fluxVec` on $\Psi$:
$DF(\psi) = \frac{4}{3} \theta(\psi)^5 A(\psi)$ (`\eqref{linearization}`). -/
theorem hasFDerivAt_fluxVec {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) (q0 q1 : ℝ) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ fluxVec x q0 q1)
      (((4 / 3 : ℝ) * temp2 ψ ^ 5) • (linMatA ψ).mulVecLin.toContinuousLinearMap) ψ := by
  have hopen : IsOpen {x : Fin 2 → ℝ | 0 < x 0 ^ 2 - x 1 ^ 2} :=
    isOpen_lt continuous_const ((continuous_apply 0).pow 2 |>.sub ((continuous_apply 1).pow 2))
  have hpos_ψ : 0 < ψ 0 ^ 2 - ψ 1 ^ 2 := sub_sq_pos_of_isTimelikeGodunov2 hψ
  have hnhds : ∀ᶠ x in 𝓝 ψ, 0 < x 0 ^ 2 - x 1 ^ 2 := hopen.mem_nhds hpos_ψ
  have hrew : (fun x : Fin 2 → ℝ ↦ fluxVec x q0 q1) =ᶠ[𝓝 ψ]
      fun x : Fin 2 → ℝ ↦
        ![-(4 / 3 : ℝ) * x 0 * x 1 * ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ))) + q0,
          ((4 / 3 : ℝ) * x 1 ^ 2 + (1 / 3 : ℝ) * (x 0 ^ 2 - x 1 ^ 2)) *
            ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ))) - q1] := by
    filter_upwards [hnhds] with x hx
    have hsq : Real.sqrt (x 0 ^ 2 - x 1 ^ 2) ^ 2 = x 0 ^ 2 - x 1 ^ 2 := Real.sq_sqrt hx.le
    have hne : Real.sqrt (x 0 ^ 2 - x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hθ6 : temp2 x ^ 6 = (x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ)) := by
      have h3 : (x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ)) = ((x 0 ^ 2 - x 1 ^ 2) ^ 3)⁻¹ := by
        rw [show (-(3 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
          _root_.zpow_neg, zpow_ofNat]
      rw [h3, temp2_def, inv_pow, show Real.sqrt (x 0 ^ 2 - x 1 ^ 2) ^ 6 =
        (Real.sqrt (x 0 ^ 2 - x 1 ^ 2) ^ 2) ^ 3 by ring, hsq]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, fluxVec_zero, velV2_def, velU2_def, Matrix.cons_val_zero]
      have : -(4 / 3 : ℝ) * temp2 x ^ 4 * (temp2 x * x 1) * (temp2 x * x 0) + q0 =
          -(4 / 3 : ℝ) * x 0 * x 1 * temp2 x ^ 6 + q0 := by ring
      rw [this, hθ6]
    · simp only [Fin.mk_one, fluxVec_one, velV2_def, Matrix.cons_val_one, Matrix.cons_val_zero]
      have : temp2 x ^ 4 * ((4 / 3 : ℝ) * (temp2 x * x 1) ^ 2 + (1 / 3 : ℝ)) - q1 =
          temp2 x ^ 6 * ((4 / 3 : ℝ) * x 1 ^ 2 + (1 / 3 : ℝ) * (temp2 x ^ 2)⁻¹) - q1 := by
        have hθ_ne : temp2 x ≠ 0 := inv_ne_zero hne
        field_simp [hθ_ne]
      have hθ2_inv : (temp2 x ^ 2)⁻¹ = x 0 ^ 2 - x 1 ^ 2 := by
        rw [temp2_def, inv_pow, inv_inv, hsq]
      rw [this, hθ6, hθ2_inv]
      ring
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  let dq : (Fin 2 → ℝ) →L[ℝ] ℝ := (2 * ψ 0) • p0 - (2 * ψ 1) • p1
  let dr : (Fin 2 → ℝ) →L[ℝ] ℝ := (-(3 : ℝ) * (ψ 0 ^ 2 - ψ 1 ^ 2) ^ (-(3 : ℝ) - 1)) • dq
  let d0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (-(4 / 3 : ℝ) * ψ 0 * ψ 1) • dr +
      ((ψ 0 ^ 2 - ψ 1 ^ 2) ^ (-(3 : ℝ))) •
        ((-(4 / 3 : ℝ) * ψ 0) • p1 + ψ 1 • ((-(4 / 3 : ℝ)) • p0))
  let d1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ((4 / 3 : ℝ) * ψ 1 ^ 2 + (1 / 3 : ℝ) * (ψ 0 ^ 2 - ψ 1 ^ 2)) • dr +
      ((ψ 0 ^ 2 - ψ 1 ^ 2) ^ (-(3 : ℝ))) •
        ((4 / 3 : ℝ) • ((2 : ℝ) * ψ 1) • p1 + (1 / 3 : ℝ) • dq)
  have hx0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) p0 ψ := p0.hasFDerivAt
  have hx1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) p1 ψ := p1.hasFDerivAt
  have hq_diff : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 - x 1 ^ 2) dq ψ := by
    convert (hx0.pow 2).sub (hx1.pow 2) using 1
    ext w
    dsimp [dq, p0, p1]
    simp [two_mul, sub_eq_add_neg]
  have hrpow : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ))) dr ψ :=
    hq_diff.rpow_const (Or.inl hpos_ψ.ne')
  have hd0 : HasFDerivAt
      (fun x : Fin 2 → ℝ ↦ -(4 / 3 : ℝ) * x 0 * x 1 * ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ))) + q0)
      d0 ψ := by
    convert (((((hx0.const_mul (-(4 / 3 : ℝ))).mul hx1).mul hrpow).add_const q0)) using 1
  have hd1 : HasFDerivAt
      (fun x : Fin 2 → ℝ ↦
        ((4 / 3 : ℝ) * x 1 ^ 2 + (1 / 3 : ℝ) * (x 0 ^ 2 - x 1 ^ 2)) *
          ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ))) - q1)
      d1 ψ := by
    convert (((((hx1.pow 2).const_mul (4 / 3 : ℝ)).add (hq_diff.const_mul (1 / 3 : ℝ))).mul
      hrpow).sub_const q1) using 1
    ext w
    dsimp [d1, dr, dq, p0, p1]
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, pow_one]
    ring
  have hpi : HasFDerivAt
      (fun x : Fin 2 → ℝ ↦
        ![-(4 / 3 : ℝ) * x 0 * x 1 * ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ))) + q0,
          ((4 / 3 : ℝ) * x 1 ^ 2 + (1 / 3 : ℝ) * (x 0 ^ 2 - x 1 ^ 2)) *
            ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ))) - q1])
      (ContinuousLinearMap.pi ![d0, d1]) ψ := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
  refine (hpi.congr_of_eventuallyEq hrew).congr_fderiv ?_
  ext w i
  have hsq : Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ^ 2 = ψ 0 ^ 2 - ψ 1 ^ 2 := Real.sq_sqrt hpos_ψ.le
  have hne : Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_ψ).ne'
  have hr3 : (ψ 0 ^ 2 - ψ 1 ^ 2) ^ (-(3 : ℝ)) = temp2 ψ ^ 6 := by
    rw [show (-(3 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg,
      zpow_ofNat, temp2_def, inv_pow, show Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ^ 6 =
        (Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ^ 2) ^ 3 by ring, hsq]
  have hr4 : (ψ 0 ^ 2 - ψ 1 ^ 2) ^ (-(3 : ℝ) - 1) = temp2 ψ ^ 8 := by
    rw [show (-(3 : ℝ) - 1) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg,
      zpow_ofNat, temp2_def, inv_pow, show Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ^ 8 =
        (Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ^ 2) ^ 4 by ring, hsq]
  have hdiff_eq : ψ 0 ^ 2 - ψ 1 ^ 2 = (temp2 ψ ^ 2)⁻¹ := by
    rw [temp2_def, inv_pow, inv_inv, hsq]
  have hθ_ne : temp2 ψ ≠ 0 := inv_ne_zero hne
  have hθ_rel : ψ 0 ^ 2 * temp2 ψ ^ 2 - ψ 1 ^ 2 * temp2 ψ ^ 2 = 1 := by
    rw [← sub_mul, hdiff_eq, inv_mul_cancel₀ (pow_ne_zero 2 hθ_ne)]
  have ha00 : linMatA ψ 0 0 = velV2 ψ * (6 * velV2 ψ ^ 2 + 5) := by simp [linMatA]
  have ha01 : linMatA ψ 0 1 = -velU2 ψ * (6 * velV2 ψ ^ 2 + 1) := by simp [linMatA]
  have ha10 : linMatA ψ 1 0 = -velU2 ψ * (6 * velV2 ψ ^ 2 + 1) := by simp [linMatA]
  have ha11 : linMatA ψ 1 1 = 3 * velV2 ψ * (2 * velV2 ψ ^ 2 + 1) := by simp [linMatA]
  fin_cases i
  · simp only [Fin.zero_eta, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, d0, dr, dq, p0, p1,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ha00, ha01, velU2_def, velV2_def, smul_eq_mul, hr3, hr4]
    field_simp [hθ_ne]
    linear_combination 6 * ψ 1 * w 0 * hθ_rel
  · dsimp only [Fin.mk_one, d1, dr, dq]
    rw [hr3, hr4, hdiff_eq]
    simp only [ContinuousLinearMap.pi_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      p0, p1, add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ha10, ha11, velU2_def, velV2_def, smul_eq_mul]
    field_simp [hθ_ne]
    ring

end LinearizationMatrices

/-! ### 4. 1D Relativistic Pure-Radiation Euler Conserved Density and Characteristic Speeds -/

section EulerHyperbolicity

/-- Lowered time-flux (conserved density) vector
$F_0(\psi) = \begin{pmatrix} -\theta^4(\frac{4}{3}v^2 + 1) \\
\frac{4}{3}\theta^4 u v \end{pmatrix}$ of the 1D relativistic pure-radiation Euler system. -/
def eulerConservedVec (ψ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-temp2 ψ ^ 4 * ((4 / 3 : ℝ) * velV2 ψ ^ 2 + 1),
    (4 / 3 : ℝ) * temp2 ψ ^ 4 * velU2 ψ * velV2 ψ]

@[simp, grind =]
theorem eulerConservedVec_zero (ψ : Fin 2 → ℝ) :
    eulerConservedVec ψ 0 = -temp2 ψ ^ 4 * ((4 / 3 : ℝ) * velV2 ψ ^ 2 + 1) := rfl

@[simp, grind =]
theorem eulerConservedVec_one (ψ : Fin 2 → ℝ) :
    eulerConservedVec ψ 1 = (4 / 3 : ℝ) * temp2 ψ ^ 4 * velU2 ψ * velV2 ψ := rfl

/-- Exact 4D-to-2D time-flux identity: for $\psi_4 = (\psi^0, \psi^1, 0, 0)$ with
`isTimelikeGodunov2 ψ`, the lowered time components $g_{\alpha\alpha} T^{\alpha 0}(\psi_4)$
agree with `eulerConservedVec ψ α` for $\alpha \in \{0, 1\}$. -/
theorem lowered_idealEMT4_time_embedPlanar4_eq {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) :
    minkowskiMetric 0 0 * idealEMT4 (embedPlanar4 ψ) 0 0 = eulerConservedVec ψ 0 ∧
      minkowskiMetric 1 1 * idealEMT4 (embedPlanar4 ψ) 1 0 = eulerConservedVec ψ 1 := by
  have hθ : temp4 (embedPlanar4 ψ) = temp2 ψ := temp4_embedPlanar4 ψ
  have hu0 : fourVel4 (embedPlanar4 ψ) 0 = velU2 ψ := by simp [fourVel4_def, velU2_def, hθ]
  have hu1 : fourVel4 (embedPlanar4 ψ) 1 = velV2 ψ := by simp [fourVel4_def, velV2_def, hθ]
  have huv : velU2 ψ ^ 2 = 1 + velV2 ψ ^ 2 := velU2_sq_eq_one_add_velV2_sq hψ
  refine ⟨?_, ?_⟩
  · simp only [idealEMT4, radiationPressure_def, minkowskiMetric_zero_zero, hθ, hu0,
      eulerConservedVec_zero]
    linear_combination -(4 / 3 : ℝ) * temp2 ψ ^ 4 * huv
  · simp only [idealEMT4, radiationPressure_def, minkowskiMetric_one_one,
      minkowskiMetric_of_ne (by decide : (1 : Fin 4) ≠ 0), hθ, hu0, hu1, eulerConservedVec_one]
    ring

/-- Scaled temporal Jacobian matrix
$A_0(\psi) = \begin{pmatrix} 3u(2v^2 + 1) & -v(6v^2 + 5) \\
-v(6v^2 + 5) & u(6v^2 + 1) \end{pmatrix}$ of `eulerConservedVec`. -/
def eulerTimeMatA0 (ψ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := velU2 ψ
  let v := velV2 ψ
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 3 * u * (2 * v ^ 2 + 1) else -v * (6 * v ^ 2 + 5))
    else (if j = 0 then -v * (6 * v ^ 2 + 5) else u * (6 * v ^ 2 + 1))

/-- Determinant of $A_0(\psi)$: $\det A_0(\psi) = 2 v^2 + 3$. -/
theorem det_eulerTimeMatA0 {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) :
    (eulerTimeMatA0 ψ).det = 2 * velV2 ψ ^ 2 + 3 := by
  have huv : velU2 ψ ^ 2 = 1 + velV2 ψ ^ 2 := velU2_sq_eq_one_add_velV2_sq hψ
  simp only [eulerTimeMatA0, Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, one_ne_zero]
  linear_combination 3 * (2 * velV2 ψ ^ 2 + 1) * (6 * velV2 ψ ^ 2 + 1) * huv

/-- Fr\'echet differentiability and Jacobian matrix of `eulerConservedVec` on $\Psi$:
$DF_0(\psi) = \frac{4}{3} \theta(\psi)^5 A_0(\psi)$. -/
theorem hasFDerivAt_eulerConservedVec {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) :
    HasFDerivAt eulerConservedVec
      (((4 / 3 : ℝ) * temp2 ψ ^ 5) • (eulerTimeMatA0 ψ).mulVecLin.toContinuousLinearMap) ψ := by
  have hopen : IsOpen {x : Fin 2 → ℝ | 0 < x 0 ^ 2 - x 1 ^ 2} :=
    isOpen_lt continuous_const ((continuous_apply 0).pow 2 |>.sub ((continuous_apply 1).pow 2))
  have hpos_ψ : 0 < ψ 0 ^ 2 - ψ 1 ^ 2 := sub_sq_pos_of_isTimelikeGodunov2 hψ
  have hnhds : ∀ᶠ x in 𝓝 ψ, 0 < x 0 ^ 2 - x 1 ^ 2 := hopen.mem_nhds hpos_ψ
  have hrew : eulerConservedVec =ᶠ[𝓝 ψ]
      fun x : Fin 2 → ℝ ↦
        ![-((x 0 ^ 2 + (1 / 3 : ℝ) * x 1 ^ 2) * ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ)))),
          (4 / 3 : ℝ) * x 0 * x 1 * ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ)))] := by
    filter_upwards [hnhds] with x hx
    have hsq : Real.sqrt (x 0 ^ 2 - x 1 ^ 2) ^ 2 = x 0 ^ 2 - x 1 ^ 2 := Real.sq_sqrt hx.le
    have hne : Real.sqrt (x 0 ^ 2 - x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hθ6 : temp2 x ^ 6 = (x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ)) := by
      have h3 : (x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ)) = ((x 0 ^ 2 - x 1 ^ 2) ^ 3)⁻¹ := by
        rw [show (-(3 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
          _root_.zpow_neg, zpow_ofNat]
      rw [h3, temp2_def, inv_pow, show Real.sqrt (x 0 ^ 2 - x 1 ^ 2) ^ 6 =
        (Real.sqrt (x 0 ^ 2 - x 1 ^ 2) ^ 2) ^ 3 by ring, hsq]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, eulerConservedVec_zero, velV2_def, Matrix.cons_val_zero]
      have hθ_ne : temp2 x ≠ 0 := inv_ne_zero hne
      have hθ2_inv : (temp2 x ^ 2)⁻¹ = x 0 ^ 2 - x 1 ^ 2 := by
        rw [temp2_def, inv_pow, inv_inv, hsq]
      have : -temp2 x ^ 4 * ((4 / 3 : ℝ) * (temp2 x * x 1) ^ 2 + 1) =
          -(temp2 x ^ 6 * ((4 / 3 : ℝ) * x 1 ^ 2 + (temp2 x ^ 2)⁻¹)) := by
        field_simp [hθ_ne]
      rw [this, hθ6, hθ2_inv]
      ring
    · simp only [Fin.mk_one, eulerConservedVec_one, velU2_def, velV2_def, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      have : (4 / 3 : ℝ) * temp2 x ^ 4 * (temp2 x * x 0) * (temp2 x * x 1) =
          (4 / 3 : ℝ) * x 0 * x 1 * temp2 x ^ 6 := by ring
      rw [this, hθ6]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  let dq : (Fin 2 → ℝ) →L[ℝ] ℝ := (2 * ψ 0) • p0 - (2 * ψ 1) • p1
  let dr : (Fin 2 → ℝ) →L[ℝ] ℝ := (-(3 : ℝ) * (ψ 0 ^ 2 - ψ 1 ^ 2) ^ (-(3 : ℝ) - 1)) • dq
  let d0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    -(((ψ 0 ^ 2 + (1 / 3 : ℝ) * ψ 1 ^ 2) • dr) +
      ((ψ 0 ^ 2 - ψ 1 ^ 2) ^ (-(3 : ℝ))) •
        ((2 * ψ 0) • p0 + ((1 / 3 : ℝ) * (2 * ψ 1)) • p1))
  let d1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ((4 / 3 : ℝ) * ψ 0 * ψ 1) • dr +
      ((ψ 0 ^ 2 - ψ 1 ^ 2) ^ (-(3 : ℝ))) •
        (((4 / 3 : ℝ) * ψ 0) • p1 + ψ 1 • ((4 / 3 : ℝ) • p0))
  have hx0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) p0 ψ := p0.hasFDerivAt
  have hx1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) p1 ψ := p1.hasFDerivAt
  have hq_diff : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 - x 1 ^ 2) dq ψ := by
    convert (hx0.pow 2).sub (hx1.pow 2) using 1
    ext w
    dsimp [dq, p0, p1]
    simp [two_mul, sub_eq_add_neg]
  have hrpow : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ))) dr ψ :=
    hq_diff.rpow_const (Or.inl hpos_ψ.ne')
  have hd0 : HasFDerivAt
      (fun x : Fin 2 → ℝ ↦
        -((x 0 ^ 2 + (1 / 3 : ℝ) * x 1 ^ 2) * ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ)))))
      d0 ψ := by
    convert ((((hx0.pow 2).add ((hx1.pow 2).const_mul (1 / 3 : ℝ))).mul hrpow).neg) using 1
    ext w
    dsimp [d0, dr, dq, p0, p1]
    simp only [neg_apply, add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, pow_one]
    ring
  have hd1 : HasFDerivAt
      (fun x : Fin 2 → ℝ ↦ (4 / 3 : ℝ) * x 0 * x 1 * ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ))))
      d1 ψ := by
    convert (((hx0.const_mul (4 / 3 : ℝ)).mul hx1).mul hrpow) using 1
  have hpi : HasFDerivAt
      (fun x : Fin 2 → ℝ ↦
        ![-((x 0 ^ 2 + (1 / 3 : ℝ) * x 1 ^ 2) * ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ)))),
          (4 / 3 : ℝ) * x 0 * x 1 * ((x 0 ^ 2 - x 1 ^ 2) ^ (-(3 : ℝ)))])
      (ContinuousLinearMap.pi ![d0, d1]) ψ := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
  refine (hpi.congr_of_eventuallyEq hrew).congr_fderiv ?_
  ext w i
  have hsq : Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ^ 2 = ψ 0 ^ 2 - ψ 1 ^ 2 := Real.sq_sqrt hpos_ψ.le
  have hne : Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_ψ).ne'
  have hr3 : (ψ 0 ^ 2 - ψ 1 ^ 2) ^ (-(3 : ℝ)) = temp2 ψ ^ 6 := by
    rw [show (-(3 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg,
      zpow_ofNat, temp2_def, inv_pow, show Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ^ 6 =
        (Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ^ 2) ^ 3 by ring, hsq]
  have hr4 : (ψ 0 ^ 2 - ψ 1 ^ 2) ^ (-(3 : ℝ) - 1) = temp2 ψ ^ 8 := by
    rw [show (-(3 : ℝ) - 1) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg,
      zpow_ofNat, temp2_def, inv_pow, show Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ^ 8 =
        (Real.sqrt (ψ 0 ^ 2 - ψ 1 ^ 2) ^ 2) ^ 4 by ring, hsq]
  have hdiff_eq : ψ 0 ^ 2 - ψ 1 ^ 2 = (temp2 ψ ^ 2)⁻¹ := by
    rw [temp2_def, inv_pow, inv_inv, hsq]
  have hθ_ne : temp2 ψ ≠ 0 := inv_ne_zero hne
  have hθ_rel : ψ 0 ^ 2 * temp2 ψ ^ 2 - ψ 1 ^ 2 * temp2 ψ ^ 2 = 1 := by
    rw [← sub_mul, hdiff_eq, inv_mul_cancel₀ (pow_ne_zero 2 hθ_ne)]
  have ha00 : eulerTimeMatA0 ψ 0 0 = 3 * velU2 ψ * (2 * velV2 ψ ^ 2 + 1) := by
    simp [eulerTimeMatA0]
  have ha01 : eulerTimeMatA0 ψ 0 1 = -velV2 ψ * (6 * velV2 ψ ^ 2 + 5) := by
    simp [eulerTimeMatA0]
  have ha10 : eulerTimeMatA0 ψ 1 0 = -velV2 ψ * (6 * velV2 ψ ^ 2 + 5) := by
    simp [eulerTimeMatA0]
  have ha11 : eulerTimeMatA0 ψ 1 1 = velU2 ψ * (6 * velV2 ψ ^ 2 + 1) := by
    simp [eulerTimeMatA0]
  fin_cases i
  · dsimp only [Fin.zero_eta, d0, dr, dq]
    rw [hr3, hr4]
    simp only [ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, p0, p1, neg_apply, add_apply,
      sub_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ha00, ha01, velU2_def, velV2_def, smul_eq_mul]
    field_simp [hθ_ne]
    linear_combination (18 * ψ 0 * w 0 - 18 * ψ 1 * w 1) * hθ_rel
  · dsimp only [Fin.mk_one, d1, dr, dq]
    rw [hr3, hr4]
    simp only [ContinuousLinearMap.pi_apply, Matrix.cons_val_one, Matrix.cons_val_zero, p0, p1,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ha10, ha11, velU2_def, velV2_def, smul_eq_mul]
    field_simp [hθ_ne]
    linear_combination -6 * ψ 1 * w 0 * hθ_rel

/-- Smaller characteristic speed $\lambda_-(\psi) = \frac{2uv - \sqrt{3}}{2v^2 + 3}$ of the 1D
relativistic pure-radiation Euler system. -/
def eulerCharSpeedMinus (ψ : Fin 2 → ℝ) : ℝ :=
  (2 * velU2 ψ * velV2 ψ - Real.sqrt 3) / (2 * velV2 ψ ^ 2 + 3)

/-- Larger characteristic speed $\lambda_+(\psi) = \frac{2uv + \sqrt{3}}{2v^2 + 3}$ of the 1D
relativistic pure-radiation Euler system. -/
def eulerCharSpeedPlus (ψ : Fin 2 → ℝ) : ℝ :=
  (2 * velU2 ψ * velV2 ψ + Real.sqrt 3) / (2 * velV2 ψ ^ 2 + 3)

/-- Definitional formula for `eulerCharSpeedMinus`. -/
theorem eulerCharSpeedMinus_def (ψ : Fin 2 → ℝ) :
    eulerCharSpeedMinus ψ = (2 * velU2 ψ * velV2 ψ - Real.sqrt 3) / (2 * velV2 ψ ^ 2 + 3) := rfl

/-- Definitional formula for `eulerCharSpeedPlus`. -/
theorem eulerCharSpeedPlus_def (ψ : Fin 2 → ℝ) :
    eulerCharSpeedPlus ψ = (2 * velU2 ψ * velV2 ψ + Real.sqrt 3) / (2 * velV2 ψ ^ 2 + 3) := rfl

/-- Strict hyperbolicity: $\lambda_-(\psi) < \lambda_+(\psi)$ for every state $\psi$. -/
theorem eulerCharSpeedMinus_lt_eulerCharSpeedPlus (ψ : Fin 2 → ℝ) :
    eulerCharSpeedMinus ψ < eulerCharSpeedPlus ψ := by
  rw [eulerCharSpeedMinus_def, eulerCharSpeedPlus_def]
  have hden : 0 < 2 * velV2 ψ ^ 2 + 3 := by positivity
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact div_lt_div_of_pos_right (by linarith) hden

/-- Product of the characteristic speeds:
$\lambda_-(\psi) \lambda_+(\psi) = \frac{2 v^2 - 1}{2 v^2 + 3}$. -/
theorem eulerCharSpeedMinus_mul_eulerCharSpeedPlus {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ) :
    eulerCharSpeedMinus ψ * eulerCharSpeedPlus ψ =
      (2 * velV2 ψ ^ 2 - 1) / (2 * velV2 ψ ^ 2 + 3) := by
  rw [eulerCharSpeedMinus_def, eulerCharSpeedPlus_def]
  have hden : 2 * velV2 ψ ^ 2 + 3 ≠ 0 := by positivity
  have huv : velU2 ψ ^ 2 = 1 + velV2 ψ ^ 2 := velU2_sq_eq_one_add_velV2_sq hψ
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hden]
  calc (2 * velU2 ψ * velV2 ψ - Real.sqrt 3) * (2 * velU2 ψ * velV2 ψ + Real.sqrt 3)
    _ = 4 * velU2 ψ ^ 2 * velV2 ψ ^ 2 - Real.sqrt 3 ^ 2 := by ring
    _ = 4 * (1 + velV2 ψ ^ 2) * velV2 ψ ^ 2 - 3 := by rw [huv, hs]
    _ = (2 * velV2 ψ ^ 2 + 3) * (2 * velV2 ψ ^ 2 - 1) := by ring

/-- Sum of the characteristic speeds:
$\lambda_-(\psi) + \lambda_+(\psi) = \frac{4 u v}{2 v^2 + 3}$. -/
theorem eulerCharSpeedMinus_add_eulerCharSpeedPlus (ψ : Fin 2 → ℝ) :
    eulerCharSpeedMinus ψ + eulerCharSpeedPlus ψ =
      (4 * velU2 ψ * velV2 ψ) / (2 * velV2 ψ ^ 2 + 3) := by
  rw [eulerCharSpeedMinus_def, eulerCharSpeedPlus_def]
  have hden : 2 * velV2 ψ ^ 2 + 3 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Characteristic polynomial factorization:
$\det(A(\psi) - \lambda A_0(\psi)) =
  (2 v^2 + 3)(\lambda - \lambda_-(\psi))(\lambda - \lambda_+(\psi))$. -/
theorem det_linMatA_sub_smul_eulerTimeMatA0 {ψ : Fin 2 → ℝ} (hψ : isTimelikeGodunov2 ψ)
    (lam : ℝ) :
    (linMatA ψ - lam • eulerTimeMatA0 ψ).det =
      (2 * velV2 ψ ^ 2 + 3) * (lam - eulerCharSpeedMinus ψ) * (lam - eulerCharSpeedPlus ψ) := by
  have huv : velU2 ψ ^ 2 = 1 + velV2 ψ ^ 2 := velU2_sq_eq_one_add_velV2_sq hψ
  have hden : 2 * velV2 ψ ^ 2 + 3 ≠ 0 := by positivity
  have hprod := eulerCharSpeedMinus_mul_eulerCharSpeedPlus hψ
  have hsum := eulerCharSpeedMinus_add_eulerCharSpeedPlus ψ
  have hrhs :
      (2 * velV2 ψ ^ 2 + 3) * (lam - eulerCharSpeedMinus ψ) * (lam - eulerCharSpeedPlus ψ) =
        (2 * velV2 ψ ^ 2 + 3) * lam ^ 2 - 4 * velU2 ψ * velV2 ψ * lam + (2 * velV2 ψ ^ 2 - 1) := by
    calc (2 * velV2 ψ ^ 2 + 3) * (lam - eulerCharSpeedMinus ψ) * (lam - eulerCharSpeedPlus ψ)
      _ = (2 * velV2 ψ ^ 2 + 3) *
            (lam ^ 2 - (eulerCharSpeedMinus ψ + eulerCharSpeedPlus ψ) * lam +
              eulerCharSpeedMinus ψ * eulerCharSpeedPlus ψ) := by ring
      _ = (2 * velV2 ψ ^ 2 + 3) *
            (lam ^ 2 - ((4 * velU2 ψ * velV2 ψ) / (2 * velV2 ψ ^ 2 + 3)) * lam +
              (2 * velV2 ψ ^ 2 - 1) / (2 * velV2 ψ ^ 2 + 3)) := by rw [hsum, hprod]
      _ = (2 * velV2 ψ ^ 2 + 3) * lam ^ 2 - 4 * velU2 ψ * velV2 ψ * lam +
            (2 * velV2 ψ ^ 2 - 1) := by
          field_simp [hden]
  rw [hrhs]
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, linMatA,
    eulerTimeMatA0, Matrix.of_apply, ↓reduceIte, one_ne_zero]
  linear_combination
    (3 * lam ^ 2 * (2 * velV2 ψ ^ 2 + 1) * (6 * velV2 ψ ^ 2 + 1) -
      (6 * velV2 ψ ^ 2 + 1) ^ 2) * huv

/-- Generalized eigenvalue characterization: $\det(A(\psi) - \lambda A_0(\psi)) = 0$ if and only
if $\lambda = \lambda_-(\psi)$ or $\lambda = \lambda_+(\psi)$. -/
theorem det_linMatA_sub_smul_eulerTimeMatA0_eq_zero_iff {ψ : Fin 2 → ℝ}
    (hψ : isTimelikeGodunov2 ψ) (lam : ℝ) :
    (linMatA ψ - lam • eulerTimeMatA0 ψ).det = 0 ↔
      lam = eulerCharSpeedMinus ψ ∨ lam = eulerCharSpeedPlus ψ := by
  rw [det_linMatA_sub_smul_eulerTimeMatA0 hψ lam]
  have hden : 2 * velV2 ψ ^ 2 + 3 ≠ 0 := by positivity
  simp [hden, sub_eq_zero]

end EulerHyperbolicity

end Papers.arxiv_2301_11743

end
