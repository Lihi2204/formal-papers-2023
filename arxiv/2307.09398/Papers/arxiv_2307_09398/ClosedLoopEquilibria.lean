module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Denis Vettoretti, Adolfo Anta, and
Florian Dörfler, "Grid-Forming Hybrid Angle Control: Behavior, Stability, Variants and
Verification", arXiv:2307.09398, https://arxiv.org/abs/2307.09398. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Grid-Forming Hybrid Angle Control: Closed-Loop Dynamics and Equilibria

This module formalizes the closed-loop five-dimensional state-space dynamics in rotating
$dq$-coordinates and the analytical characterization of stationary operating points for a
grid-connected dc-ac power converter under grid-forming hybrid angle control (HAC), proportional-
integral dc voltage control, and feedforward ac voltage control.

## Main declarations

- `HybridAngleControl.GridConnectedConverter`: parameter bundle for a two-level grid-connected
  converter under PI dc voltage control, feedforward ac modulation, and hybrid angle control,
  together with `GridConnectedConverter.withFeedforwardMod`.
- `HybridAngleControl.mkState`: constructor for the five-dimensional state
  $x = (\delta, \zeta, v_{\mathrm{dc}}, i_d, i_q) \in \mathbb{R}^5$ on `EuclideanSpace ℝ (Fin 5)`.
- `HybridAngleControl.closedLoopField`: nonlinear closed-loop vector field in rotating
  $dq$-coordinates, together with smoothness (`contDiff_closedLoopField`), continuity
  (`continuous_closedLoopField`), local Lipschitz regularity (`locallyLipschitz_closedLoopField`),
  and equivalence with the five steady-state algebraic equations
  (`closedLoopField_eq_zero_iff_steadyState`).
- `HybridAngleControl.GridConnectedConverter.equilibriumAt` and
  `HybridAngleControl.GridConnectedConverter.desiredEquilibrium`: closed-form equilibria indexed
  by the relative angle $\delta$, periodicity under shifts by $2\pi k$ ($k \in \mathbb{Z}$),
  complete equilibrium classification (`closedLoopField_eq_zero_iff`), and steady-state balance
  identities.
- `HybridAngleControl.erratum_equilibria3_discrepancy` and
  `HybridAngleControl.erratum_equilibria3_sign_counterexample`: discrepancy formula and concrete
  positive-parameter witness for the sign of the $i_q^\star \sin \delta^\star$ term in the
  source formula for $\zeta^\star$.

## Source correspondence

Formalizes Section 3.1 ("Closed-loop system formulation") and Section 3.2 ("Analytical derivation
of equilibria") of `arXiv:2307.09398`:
- `TSG-eq:feedforward AC voltage control`: `GridConnectedConverter.withFeedforwardMod`
- `TSG-eq:CL system` (`TSG-eq:CL system1`–`TSG-eq:CL system5`): `closedLoopField`
- `TSG-eq:SS system` (`TSG-eq:SS system1`–`TSG-eq:SS system5`):
  `closedLoopField_eq_zero_iff_steadyState`
- `TSG-eq:equilibria` (`TSG-eq:equilibria1`–`TSG-eq:equilibria5`): `steadyStateId`,
  `steadyStateIq`, `steadyStateZeta`, `equilibriumAt`, `closedLoopField_eq_zero_iff`
- `TSG-eq:desired equilibrium`: `desiredEquilibrium`, `closedLoopField_desiredEquilibrium`

## Formalization Notes

In `TSG-eq:equilibria3` (`arXiv:2307.09398`), the closed-form expression for the steady-state
integrator state $\zeta^\star$ is printed with $- i_q^\star \sin \delta^\star$ inside the
parentheses multiplying $-\mu$, whereas solving the dc-link steady-state equation
`TSG-eq:SS system3`,
$-\kappa_i \zeta^\star - G_{\mathrm{dc}} v_{\mathrm{dc}}^\star -
\mu (i_d^\star \cos \delta^\star + i_q^\star \sin \delta^\star) = 0$,
yields $+ i_q^\star \sin \delta^\star$. Evaluating the closed-loop vector field at the printed
expression leaves a residual of $-2 \mu i_q^\star \sin \delta^\star / C_{\mathrm{dc}}$ in the
dc-voltage equation (`erratum_equilibria3_discrepancy`), which is nonzero for concrete strictly
positive physical and control parameters (`erratum_equilibria3_sign_counterexample`). The
repaired formula `GridConnectedConverter.steadyStateZeta` satisfies the steady-state system
identically.
-/

@[expose] public section

namespace HybridAngleControl

/-- Physical and control parameters of a two-level dc-ac power converter connected to a stiff
three-phase ac grid under PI dc voltage control, feedforward ac modulation, and grid-forming
hybrid angle control. -/
@[ext]
structure GridConnectedConverter where
  /-- DC-link capacitance $C_{\mathrm{dc}}$. -/
  cDc : ℝ
  /-- DC-side conductance $G_{\mathrm{dc}}$ modeling dc-link losses. -/
  gDc : ℝ
  /-- AC-side output filter inductance $L$. -/
  inductance : ℝ
  /-- Equivalent series resistance $R$ of the output filter inductance. -/
  resistance : ℝ
  /-- Nominal stiff-grid angular frequency $\omega_0$. -/
  omega0 : ℝ
  /-- Direct-axis stiff-grid voltage $v_{g,d}$ in the grid-aligned $dq$-frame. -/
  vGd : ℝ
  /-- Reference dc-link voltage $v_{\mathrm{dc},r}$. -/
  vDcRef : ℝ
  /-- Reference converter-grid relative angle $\delta_r$. -/
  deltaRef : ℝ
  /-- Modulation signal amplitude $\mu$. -/
  modAmp : ℝ
  /-- Proportional gain $\kappa_p$ of the dc voltage PI controller. -/
  kP : ℝ
  /-- Integral gain $\kappa_i$ of the dc voltage PI controller. -/
  kI : ℝ
  /-- DC matching gain $\kappa_{\mathrm{dc}}$ of the hybrid angle controller. -/
  kDc : ℝ
  /-- AC synchronization gain $\kappa_{\mathrm{ac}}$ of the hybrid angle controller. -/
  kAc : ℝ

namespace GridConnectedConverter

/-- Set the modulation signal amplitude $\mu$ to the feedforward ac voltage control law
$\mu = v_r / v_{\mathrm{dc},r}$. -/
noncomputable def withFeedforwardMod (p : GridConnectedConverter) (vRef : ℝ) :
    GridConnectedConverter :=
  { p with modAmp := vRef / p.vDcRef }

lemma withFeedforwardMod_def (p : GridConnectedConverter) (vRef : ℝ) :
    p.withFeedforwardMod vRef = { p with modAmp := vRef / p.vDcRef } := rfl

@[simp] lemma withFeedforwardMod_cDc (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).cDc = p.cDc := rfl

@[simp] lemma withFeedforwardMod_gDc (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).gDc = p.gDc := rfl

@[simp] lemma withFeedforwardMod_inductance (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).inductance = p.inductance := rfl

@[simp] lemma withFeedforwardMod_resistance (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).resistance = p.resistance := rfl

@[simp] lemma withFeedforwardMod_omega0 (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).omega0 = p.omega0 := rfl

@[simp] lemma withFeedforwardMod_vGd (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).vGd = p.vGd := rfl

@[simp] lemma withFeedforwardMod_vDcRef (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).vDcRef = p.vDcRef := rfl

@[simp] lemma withFeedforwardMod_deltaRef (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).deltaRef = p.deltaRef := rfl

@[simp] lemma withFeedforwardMod_modAmp (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).modAmp = vRef / p.vDcRef := rfl

@[simp] lemma withFeedforwardMod_kP (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).kP = p.kP := rfl

@[simp] lemma withFeedforwardMod_kI (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).kI = p.kI := rfl

@[simp] lemma withFeedforwardMod_kDc (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).kDc = p.kDc := rfl

@[simp] lemma withFeedforwardMod_kAc (p : GridConnectedConverter) (vRef : ℝ) :
    (p.withFeedforwardMod vRef).kAc = p.kAc := rfl

end GridConnectedConverter

/-- Construct a five-dimensional converter state vector
$x = (\delta, \zeta, v_{\mathrm{dc}}, i_d, i_q)$ in `EuclideanSpace ℝ (Fin 5)`. -/
def mkState (δ ζ vDc iD iQ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![δ, ζ, vDc, iD, iQ]

lemma mkState_def (δ ζ vDc iD iQ : ℝ) :
    mkState δ ζ vDc iD iQ = WithLp.toLp 2 ![δ, ζ, vDc, iD, iQ] := rfl

@[simp] lemma mkState_zero (δ ζ vDc iD iQ : ℝ) : mkState δ ζ vDc iD iQ 0 = δ := rfl

@[simp] lemma mkState_one (δ ζ vDc iD iQ : ℝ) : mkState δ ζ vDc iD iQ 1 = ζ := rfl

@[simp] lemma mkState_two (δ ζ vDc iD iQ : ℝ) : mkState δ ζ vDc iD iQ 2 = vDc := rfl

@[simp] lemma mkState_three (δ ζ vDc iD iQ : ℝ) : mkState δ ζ vDc iD iQ 3 = iD := rfl

@[simp] lemma mkState_four (δ ζ vDc iD iQ : ℝ) : mkState δ ζ vDc iD iQ 4 = iQ := rfl

@[simp] lemma mkState_eta (x : EuclideanSpace ℝ (Fin 5)) :
    mkState (x 0) (x 1) (x 2) (x 3) (x 4) = x := by
  ext i
  fin_cases i <;> rfl

lemma mkState_eq_iff (δ₁ ζ₁ vDc₁ iD₁ iQ₁ δ₂ ζ₂ vDc₂ iD₂ iQ₂ : ℝ) :
    mkState δ₁ ζ₁ vDc₁ iD₁ iQ₁ = mkState δ₂ ζ₂ vDc₂ iD₂ iQ₂ ↔
      δ₁ = δ₂ ∧ ζ₁ = ζ₂ ∧ vDc₁ = vDc₂ ∧ iD₁ = iD₂ ∧ iQ₁ = iQ₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) h
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 1) h
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) h
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 3) h
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 4) h
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- Nonlinear closed-loop vector field in rotating $dq$-coordinates for the five-dimensional state
$x = (\delta, \zeta, v_{\mathrm{dc}}, i_d, i_q) \in \mathbb{R}^5$. -/
noncomputable def closedLoopField (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  mkState
    (p.kDc * (x 2 - p.vDcRef) - p.kAc * Real.sin ((x 0 - p.deltaRef) / 2))
    (x 2 - p.vDcRef)
    ((-p.kP * (x 2 - p.vDcRef) - p.kI * x 1 - p.gDc * x 2 -
      p.modAmp * (x 3 * Real.cos (x 0) + x 4 * Real.sin (x 0))) / p.cDc)
    ((p.modAmp * x 2 * Real.cos (x 0) - p.resistance * x 3 -
      p.inductance * p.omega0 * x 4 - p.vGd) / p.inductance)
    ((p.modAmp * x 2 * Real.sin (x 0) - p.resistance * x 4 +
      p.inductance * p.omega0 * x 3) / p.inductance)

lemma closedLoopField_def (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    closedLoopField p x =
      mkState
        (p.kDc * (x 2 - p.vDcRef) - p.kAc * Real.sin ((x 0 - p.deltaRef) / 2))
        (x 2 - p.vDcRef)
        ((-p.kP * (x 2 - p.vDcRef) - p.kI * x 1 - p.gDc * x 2 -
          p.modAmp * (x 3 * Real.cos (x 0) + x 4 * Real.sin (x 0))) / p.cDc)
        ((p.modAmp * x 2 * Real.cos (x 0) - p.resistance * x 3 -
          p.inductance * p.omega0 * x 4 - p.vGd) / p.inductance)
        ((p.modAmp * x 2 * Real.sin (x 0) - p.resistance * x 4 +
          p.inductance * p.omega0 * x 3) / p.inductance) := rfl

@[simp] lemma closedLoopField_zero (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    closedLoopField p x 0 =
      p.kDc * (x 2 - p.vDcRef) - p.kAc * Real.sin ((x 0 - p.deltaRef) / 2) := rfl

@[simp] lemma closedLoopField_one (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    closedLoopField p x 1 = x 2 - p.vDcRef := rfl

@[simp] lemma closedLoopField_two (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    closedLoopField p x 2 =
      (-p.kP * (x 2 - p.vDcRef) - p.kI * x 1 - p.gDc * x 2 -
        p.modAmp * (x 3 * Real.cos (x 0) + x 4 * Real.sin (x 0))) / p.cDc := rfl

@[simp] lemma closedLoopField_three (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    closedLoopField p x 3 =
      (p.modAmp * x 2 * Real.cos (x 0) - p.resistance * x 3 -
        p.inductance * p.omega0 * x 4 - p.vGd) / p.inductance := rfl

@[simp] lemma closedLoopField_four (p : GridConnectedConverter) (x : EuclideanSpace ℝ (Fin 5)) :
    closedLoopField p x 4 =
      (p.modAmp * x 2 * Real.sin (x 0) - p.resistance * x 4 +
        p.inductance * p.omega0 * x 3) / p.inductance := rfl

/-- The closed-loop vector field is $C^\infty$ on `EuclideanSpace ℝ (Fin 5)`. -/
theorem contDiff_closedLoopField (p : GridConnectedConverter) :
    ContDiff ℝ (⊤ : ℕ∞) (closedLoopField p) := by
  have hcoord : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 5) ↦ x j) :=
    fun j ↦ contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (i := j)
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  have h3 := hcoord 3
  have h4 := hcoord 4
  have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 5) ↦ Real.cos (x 0)) :=
    Real.contDiff_cos.comp h0
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 5) ↦ Real.sin (x 0)) :=
    Real.contDiff_sin.comp h0
  rw [contDiff_piLp (p := 2)]
  intro i
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 5) ↦
      p.kDc * (x 2 - p.vDcRef) - p.kAc * Real.sin ((x 0 - p.deltaRef) / 2))
    exact (contDiff_const.mul (h2.sub contDiff_const)).sub
      (contDiff_const.mul (Real.contDiff_sin.comp ((h0.sub contDiff_const).div_const 2)))
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 5) ↦ x 2 - p.vDcRef)
    exact h2.sub contDiff_const
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 5) ↦
      (-p.kP * (x 2 - p.vDcRef) - p.kI * x 1 - p.gDc * x 2 -
        p.modAmp * (x 3 * Real.cos (x 0) + x 4 * Real.sin (x 0))) / p.cDc)
    exact ((((contDiff_const.mul (h2.sub contDiff_const)).sub (contDiff_const.mul h1)).sub
      (contDiff_const.mul h2)).sub
      (contDiff_const.mul ((h3.mul hcos).add (h4.mul hsin)))).div_const p.cDc
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 5) ↦
      (p.modAmp * x 2 * Real.cos (x 0) - p.resistance * x 3 -
        p.inductance * p.omega0 * x 4 - p.vGd) / p.inductance)
    exact (((((contDiff_const.mul h2).mul hcos).sub (contDiff_const.mul h3)).sub
      (contDiff_const.mul h4)).sub contDiff_const).div_const p.inductance
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 5) ↦
      (p.modAmp * x 2 * Real.sin (x 0) - p.resistance * x 4 +
        p.inductance * p.omega0 * x 3) / p.inductance)
    exact ((((contDiff_const.mul h2).mul hsin).sub (contDiff_const.mul h4)).add
      (contDiff_const.mul h3)).div_const p.inductance

/-- The closed-loop vector field is continuous on `EuclideanSpace ℝ (Fin 5)`. -/
theorem continuous_closedLoopField (p : GridConnectedConverter) :
    Continuous (closedLoopField p) :=
  (contDiff_closedLoopField p).continuous

/-- The closed-loop vector field is locally Lipschitz on `EuclideanSpace ℝ (Fin 5)`. -/
theorem locallyLipschitz_closedLoopField (p : GridConnectedConverter) :
    LocallyLipschitz (closedLoopField p) :=
  ((contDiff_closedLoopField p).of_le (by simp)).locallyLipschitz

/-- A state $x \in \mathbb{R}^5$ is a zero of `closedLoopField p` if and only if it satisfies the
five algebraic steady-state equations, assuming $C_{\mathrm{dc}} \neq 0$ and $L \neq 0$. -/
theorem closedLoopField_eq_zero_iff_steadyState (p : GridConnectedConverter)
    (hcDc : p.cDc ≠ 0) (hL : p.inductance ≠ 0) (x : EuclideanSpace ℝ (Fin 5)) :
    closedLoopField p x = 0 ↔
      (p.kDc * (x 2 - p.vDcRef) - p.kAc * Real.sin ((x 0 - p.deltaRef) / 2) = 0 ∧
        x 2 - p.vDcRef = 0 ∧
        -p.kP * (x 2 - p.vDcRef) - p.kI * x 1 - p.gDc * x 2 -
          p.modAmp * (x 3 * Real.cos (x 0) + x 4 * Real.sin (x 0)) = 0 ∧
        p.modAmp * x 2 * Real.cos (x 0) - p.resistance * x 3 -
          p.inductance * p.omega0 * x 4 - p.vGd = 0 ∧
        p.modAmp * x 2 * Real.sin (x 0) - p.resistance * x 4 +
          p.inductance * p.omega0 * x 3 = 0) := by
  have hzero : (0 : EuclideanSpace ℝ (Fin 5)) = mkState 0 0 0 0 0 := by
    ext i
    fin_cases i <;> rfl
  rw [closedLoopField_def, hzero, mkState_eq_iff]
  simp only [div_eq_zero_iff, hcDc, hL, or_false]

namespace GridConnectedConverter

/-- Squared ac filter impedance magnitude $R^2 + (L \omega_0)^2$. -/
def impedanceDenom (p : GridConnectedConverter) : ℝ :=
  p.resistance ^ 2 + (p.inductance * p.omega0) ^ 2

lemma impedanceDenom_def (p : GridConnectedConverter) :
    p.impedanceDenom = p.resistance ^ 2 + (p.inductance * p.omega0) ^ 2 := rfl

/-- The squared filter impedance magnitude is strictly positive whenever $R > 0$. -/
theorem impedanceDenom_pos_of_resistance_pos (p : GridConnectedConverter)
    (hR : 0 < p.resistance) : 0 < p.impedanceDenom := by
  rw [impedanceDenom_def]
  positivity

/-- Closed-form steady-state direct-axis current $i_d^\star(\delta)$ as a function of the relative
angle $\delta$. -/
noncomputable def steadyStateId (p : GridConnectedConverter) (δ : ℝ) : ℝ :=
  (p.modAmp * p.vDcRef * (p.resistance * Real.cos δ - p.inductance * p.omega0 * Real.sin δ) -
    p.resistance * p.vGd) / p.impedanceDenom

lemma steadyStateId_def (p : GridConnectedConverter) (δ : ℝ) :
    p.steadyStateId δ =
      (p.modAmp * p.vDcRef * (p.resistance * Real.cos δ - p.inductance * p.omega0 * Real.sin δ) -
        p.resistance * p.vGd) / p.impedanceDenom := rfl

/-- Closed-form steady-state quadrature-axis current $i_q^\star(\delta)$ as a function of the
relative angle $\delta$. -/
noncomputable def steadyStateIq (p : GridConnectedConverter) (δ : ℝ) : ℝ :=
  (p.modAmp * p.vDcRef * (p.inductance * p.omega0 * Real.cos δ + p.resistance * Real.sin δ) -
    p.inductance * p.omega0 * p.vGd) / p.impedanceDenom

lemma steadyStateIq_def (p : GridConnectedConverter) (δ : ℝ) :
    p.steadyStateIq δ =
      (p.modAmp * p.vDcRef * (p.inductance * p.omega0 * Real.cos δ + p.resistance * Real.sin δ) -
        p.inductance * p.omega0 * p.vGd) / p.impedanceDenom := rfl

/-- Closed-form steady-state dc-voltage integrator coordinate $\zeta^\star(\delta)$ solving the
dc-link balance equation at relative angle $\delta$. -/
noncomputable def steadyStateZeta (p : GridConnectedConverter) (δ : ℝ) : ℝ :=
  (-p.gDc * p.vDcRef -
    p.modAmp * (p.steadyStateId δ * Real.cos δ + p.steadyStateIq δ * Real.sin δ)) / p.kI

lemma steadyStateZeta_def (p : GridConnectedConverter) (δ : ℝ) :
    p.steadyStateZeta δ =
      (-p.gDc * p.vDcRef -
        p.modAmp * (p.steadyStateId δ * Real.cos δ + p.steadyStateIq δ * Real.sin δ)) / p.kI := rfl

/-- Closed-form steady-state operating point indexed by the relative angle $\delta$. -/
noncomputable def equilibriumAt (p : GridConnectedConverter) (δ : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  mkState δ (p.steadyStateZeta δ) p.vDcRef (p.steadyStateId δ) (p.steadyStateIq δ)

lemma equilibriumAt_def (p : GridConnectedConverter) (δ : ℝ) :
    p.equilibriumAt δ =
      mkState δ (p.steadyStateZeta δ) p.vDcRef (p.steadyStateId δ) (p.steadyStateIq δ) := rfl

@[simp] lemma equilibriumAt_zero (p : GridConnectedConverter) (δ : ℝ) :
    p.equilibriumAt δ 0 = δ := rfl

@[simp] lemma equilibriumAt_one (p : GridConnectedConverter) (δ : ℝ) :
    p.equilibriumAt δ 1 = p.steadyStateZeta δ := rfl

@[simp] lemma equilibriumAt_two (p : GridConnectedConverter) (δ : ℝ) :
    p.equilibriumAt δ 2 = p.vDcRef := rfl

@[simp] lemma equilibriumAt_three (p : GridConnectedConverter) (δ : ℝ) :
    p.equilibriumAt δ 3 = p.steadyStateId δ := rfl

@[simp] lemma equilibriumAt_four (p : GridConnectedConverter) (δ : ℝ) :
    p.equilibriumAt δ 4 = p.steadyStateIq δ := rfl

/-- Desired stationary operating point $x^\star$ corresponding to the reference angle
$\delta^\star = \delta_r$. -/
noncomputable def desiredEquilibrium (p : GridConnectedConverter) : EuclideanSpace ℝ (Fin 5) :=
  p.equilibriumAt p.deltaRef

lemma desiredEquilibrium_def (p : GridConnectedConverter) :
    p.desiredEquilibrium = p.equilibriumAt p.deltaRef := rfl

@[simp] lemma desiredEquilibrium_zero (p : GridConnectedConverter) :
    p.desiredEquilibrium 0 = p.deltaRef := rfl

@[simp] lemma desiredEquilibrium_one (p : GridConnectedConverter) :
    p.desiredEquilibrium 1 = p.steadyStateZeta p.deltaRef := rfl

@[simp] lemma desiredEquilibrium_two (p : GridConnectedConverter) :
    p.desiredEquilibrium 2 = p.vDcRef := rfl

@[simp] lemma desiredEquilibrium_three (p : GridConnectedConverter) :
    p.desiredEquilibrium 3 = p.steadyStateId p.deltaRef := rfl

@[simp] lemma desiredEquilibrium_four (p : GridConnectedConverter) :
    p.desiredEquilibrium 4 = p.steadyStateIq p.deltaRef := rfl

private lemma cos_add_two_pi_mul_int (δ : ℝ) (k : ℤ) :
    Real.cos (δ + 2 * Real.pi * k) = Real.cos δ := by
  rw [show δ + 2 * Real.pi * k = δ + (k : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

private lemma sin_add_two_pi_mul_int (δ : ℝ) (k : ℤ) :
    Real.sin (δ + 2 * Real.pi * k) = Real.sin δ := by
  rw [show δ + 2 * Real.pi * k = δ + (k : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]

/-- Periodicity of $i_d^\star(\delta)$ under shifts by integer multiples of $2\pi$. -/
theorem steadyStateId_add_int_mul_two_pi (p : GridConnectedConverter) (δ : ℝ) (k : ℤ) :
    p.steadyStateId (δ + 2 * Real.pi * k) = p.steadyStateId δ := by
  rw [steadyStateId_def, steadyStateId_def, cos_add_two_pi_mul_int, sin_add_two_pi_mul_int]

/-- Periodicity of $i_d^\star(\delta)$ under shifts by $2\pi$. -/
theorem steadyStateId_add_two_pi (p : GridConnectedConverter) (δ : ℝ) :
    p.steadyStateId (δ + 2 * Real.pi) = p.steadyStateId δ := by
  simpa using p.steadyStateId_add_int_mul_two_pi δ 1

/-- Periodicity of $i_q^\star(\delta)$ under shifts by integer multiples of $2\pi$. -/
theorem steadyStateIq_add_int_mul_two_pi (p : GridConnectedConverter) (δ : ℝ) (k : ℤ) :
    p.steadyStateIq (δ + 2 * Real.pi * k) = p.steadyStateIq δ := by
  rw [steadyStateIq_def, steadyStateIq_def, cos_add_two_pi_mul_int, sin_add_two_pi_mul_int]

/-- Periodicity of $i_q^\star(\delta)$ under shifts by $2\pi$. -/
theorem steadyStateIq_add_two_pi (p : GridConnectedConverter) (δ : ℝ) :
    p.steadyStateIq (δ + 2 * Real.pi) = p.steadyStateIq δ := by
  simpa using p.steadyStateIq_add_int_mul_two_pi δ 1

/-- Periodicity of $\zeta^\star(\delta)$ under shifts by integer multiples of $2\pi$. -/
theorem steadyStateZeta_add_int_mul_two_pi (p : GridConnectedConverter) (δ : ℝ) (k : ℤ) :
    p.steadyStateZeta (δ + 2 * Real.pi * k) = p.steadyStateZeta δ := by
  rw [steadyStateZeta_def, steadyStateZeta_def,
    p.steadyStateId_add_int_mul_two_pi δ k, p.steadyStateIq_add_int_mul_two_pi δ k,
    cos_add_two_pi_mul_int, sin_add_two_pi_mul_int]

/-- Periodicity of $\zeta^\star(\delta)$ under shifts by $2\pi$. -/
theorem steadyStateZeta_add_two_pi (p : GridConnectedConverter) (δ : ℝ) :
    p.steadyStateZeta (δ + 2 * Real.pi) = p.steadyStateZeta δ := by
  simpa using p.steadyStateZeta_add_int_mul_two_pi δ 1

end GridConnectedConverter

private lemma steadyState_id_balance_at (p : GridConnectedConverter) (hZ : p.impedanceDenom ≠ 0)
    (δ : ℝ) :
    p.modAmp * p.vDcRef * Real.cos δ - p.resistance * p.steadyStateId δ -
      p.inductance * p.omega0 * p.steadyStateIq δ - p.vGd = 0 := by
  rw [GridConnectedConverter.steadyStateId_def, GridConnectedConverter.steadyStateIq_def]
  field_simp [hZ]
  rw [GridConnectedConverter.impedanceDenom_def]
  ring

private lemma steadyState_iq_balance_at (p : GridConnectedConverter) (hZ : p.impedanceDenom ≠ 0)
    (δ : ℝ) :
    p.modAmp * p.vDcRef * Real.sin δ - p.resistance * p.steadyStateIq δ +
      p.inductance * p.omega0 * p.steadyStateId δ = 0 := by
  rw [GridConnectedConverter.steadyStateId_def, GridConnectedConverter.steadyStateIq_def]
  field_simp [hZ]
  rw [GridConnectedConverter.impedanceDenom_def]
  ring

private lemma steadyState_dc_balance_at (p : GridConnectedConverter) (hkI : p.kI ≠ 0) (δ : ℝ) :
    -p.kI * p.steadyStateZeta δ - p.gDc * p.vDcRef -
      p.modAmp * (p.steadyStateId δ * Real.cos δ + p.steadyStateIq δ * Real.sin δ) = 0 := by
  rw [GridConnectedConverter.steadyStateZeta_def]
  field_simp [hkI]
  ring

/-- DC-link steady-state power balance at the desired equilibrium $x^\star$. -/
theorem steadyState_dc_balance (p : GridConnectedConverter) (hkI : p.kI ≠ 0) :
    -p.kI * (p.desiredEquilibrium 1) - p.gDc * p.vDcRef -
      p.modAmp * (p.desiredEquilibrium 3 * Real.cos p.deltaRef +
        p.desiredEquilibrium 4 * Real.sin p.deltaRef) = 0 := by
  simpa using steadyState_dc_balance_at p hkI p.deltaRef

/-- Direct-axis ac current steady-state balance at the desired equilibrium $x^\star$. -/
theorem steadyState_id_balance (p : GridConnectedConverter) (hZ : p.impedanceDenom ≠ 0) :
    p.modAmp * p.vDcRef * Real.cos p.deltaRef - p.resistance * (p.desiredEquilibrium 3) -
      p.inductance * p.omega0 * (p.desiredEquilibrium 4) - p.vGd = 0 := by
  simpa using steadyState_id_balance_at p hZ p.deltaRef

/-- Quadrature-axis ac current steady-state balance at the desired equilibrium $x^\star$. -/
theorem steadyState_iq_balance (p : GridConnectedConverter) (hZ : p.impedanceDenom ≠ 0) :
    p.modAmp * p.vDcRef * Real.sin p.deltaRef - p.resistance * (p.desiredEquilibrium 4) +
      p.inductance * p.omega0 * (p.desiredEquilibrium 3) = 0 := by
  simpa using steadyState_iq_balance_at p hZ p.deltaRef

/-- Complete classification of equilibria of the closed-loop system: under non-vanishing
$C_{\mathrm{dc}}$, $L$, $R^2 + (L \omega_0)^2$, $\kappa_i$, and $\kappa_{\mathrm{ac}}$, the
zeros of `closedLoopField p` are precisely `p.equilibriumAt (p.deltaRef + 2 * Real.pi * k)` for
$k \in \mathbb{Z}$. -/
theorem closedLoopField_eq_zero_iff (p : GridConnectedConverter)
    (hcDc : p.cDc ≠ 0) (hL : p.inductance ≠ 0) (hZ : p.impedanceDenom ≠ 0)
    (hkI : p.kI ≠ 0) (hkAc : p.kAc ≠ 0) (x : EuclideanSpace ℝ (Fin 5)) :
    closedLoopField p x = 0 ↔ ∃ k : ℤ, x = p.equilibriumAt (p.deltaRef + 2 * Real.pi * k) := by
  rw [closedLoopField_eq_zero_iff_steadyState p hcDc hL x]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have hv : x 2 = p.vDcRef := sub_eq_zero.mp h1
    have hsin0 : Real.sin ((x 0 - p.deltaRef) / 2) = 0 := by
      rw [h1, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h0
      exact h0.resolve_left hkAc
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hδ : x 0 = p.deltaRef + 2 * Real.pi * k := by linarith
    have hid : x 3 = p.steadyStateId (x 0) := by
      rw [GridConnectedConverter.steadyStateId_def, GridConnectedConverter.impedanceDenom_def]
      have hZ' : p.resistance ^ 2 + (p.inductance * p.omega0) ^ 2 ≠ 0 := hZ
      rw [eq_div_iff hZ']
      have hcomb :
          p.resistance * (p.modAmp * x 2 * Real.cos (x 0) - p.resistance * x 3 -
              p.inductance * p.omega0 * x 4 - p.vGd) -
          p.inductance * p.omega0 * (p.modAmp * x 2 * Real.sin (x 0) - p.resistance * x 4 +
              p.inductance * p.omega0 * x 3) = 0 := by
        rw [h3, h4]; ring
      rw [hv] at hcomb
      linarith
    have hiq : x 4 = p.steadyStateIq (x 0) := by
      rw [GridConnectedConverter.steadyStateIq_def, GridConnectedConverter.impedanceDenom_def]
      have hZ' : p.resistance ^ 2 + (p.inductance * p.omega0) ^ 2 ≠ 0 := hZ
      rw [eq_div_iff hZ']
      have hcomb :
          p.inductance * p.omega0 * (p.modAmp * x 2 * Real.cos (x 0) - p.resistance * x 3 -
              p.inductance * p.omega0 * x 4 - p.vGd) +
          p.resistance * (p.modAmp * x 2 * Real.sin (x 0) - p.resistance * x 4 +
              p.inductance * p.omega0 * x 3) = 0 := by
        rw [h3, h4]; ring
      rw [hv] at hcomb
      linarith
    have hζ : x 1 = p.steadyStateZeta (x 0) := by
      rw [GridConnectedConverter.steadyStateZeta_def, eq_div_iff hkI]
      rw [h1, hv, hid, hiq] at h2
      linarith
    refine ⟨k, ?_⟩
    rw [← mkState_eta x, GridConnectedConverter.equilibriumAt_def, mkState_eq_iff]
    refine ⟨hδ, ?_, hv, ?_, ?_⟩
    · rw [hζ, hδ]
    · rw [hid, hδ]
    · rw [hiq, hδ]
  · rintro ⟨k, rfl⟩
    have hsin : Real.sin ((p.deltaRef + 2 * Real.pi * k - p.deltaRef) / 2) = 0 := by
      rw [show (p.deltaRef + 2 * Real.pi * k - p.deltaRef) / 2 = (k : ℝ) * Real.pi by ring]
      exact Real.sin_int_mul_pi k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [GridConnectedConverter.equilibriumAt_zero, GridConnectedConverter.equilibriumAt_two,
        hsin]
      ring
    · simp
    · simp only [GridConnectedConverter.equilibriumAt_zero,
        GridConnectedConverter.equilibriumAt_one, GridConnectedConverter.equilibriumAt_two,
        GridConnectedConverter.equilibriumAt_three, GridConnectedConverter.equilibriumAt_four]
      linarith [steadyState_dc_balance_at p hkI (p.deltaRef + 2 * Real.pi * k)]
    · simp only [GridConnectedConverter.equilibriumAt_zero,
        GridConnectedConverter.equilibriumAt_two, GridConnectedConverter.equilibriumAt_three,
        GridConnectedConverter.equilibriumAt_four]
      exact steadyState_id_balance_at p hZ (p.deltaRef + 2 * Real.pi * k)
    · simp only [GridConnectedConverter.equilibriumAt_zero,
        GridConnectedConverter.equilibriumAt_two, GridConnectedConverter.equilibriumAt_three,
        GridConnectedConverter.equilibriumAt_four]
      exact steadyState_iq_balance_at p hZ (p.deltaRef + 2 * Real.pi * k)

/-- The desired equilibrium $x^\star$ is an equilibrium of the closed-loop system whenever
$R^2 + (L \omega_0)^2 \neq 0$ and $\kappa_i \neq 0$. -/
theorem closedLoopField_desiredEquilibrium (p : GridConnectedConverter)
    (hZ : p.impedanceDenom ≠ 0) (hkI : p.kI ≠ 0) :
    closedLoopField p p.desiredEquilibrium = 0 := by
  have hzero : (0 : EuclideanSpace ℝ (Fin 5)) = mkState 0 0 0 0 0 := by
    ext i
    fin_cases i <;> rfl
  rw [closedLoopField_def, hzero, mkState_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · have hdc := steadyState_dc_balance p hkI
    have hnum : -p.kP * (p.desiredEquilibrium 2 - p.vDcRef) - p.kI * p.desiredEquilibrium 1 -
        p.gDc * p.desiredEquilibrium 2 -
        p.modAmp * (p.desiredEquilibrium 3 * Real.cos (p.desiredEquilibrium 0) +
          p.desiredEquilibrium 4 * Real.sin (p.desiredEquilibrium 0)) = 0 := by
      simpa using hdc
    rw [hnum, zero_div]
  · have hid := steadyState_id_balance p hZ
    have hnum : p.modAmp * p.desiredEquilibrium 2 * Real.cos (p.desiredEquilibrium 0) -
        p.resistance * p.desiredEquilibrium 3 -
        p.inductance * p.omega0 * p.desiredEquilibrium 4 - p.vGd = 0 := by
      simpa using hid
    rw [hnum, zero_div]
  · have hiq := steadyState_iq_balance p hZ
    have hnum : p.modAmp * p.desiredEquilibrium 2 * Real.sin (p.desiredEquilibrium 0) -
        p.resistance * p.desiredEquilibrium 4 +
        p.inductance * p.omega0 * p.desiredEquilibrium 3 = 0 := by
      simpa using hiq
    rw [hnum, zero_div]

namespace GridConnectedConverter

/-- Literal expression for $\zeta^\star(\delta)$ as printed in `TSG-eq:equilibria3`, containing
the minus sign before $i_q^\star \sin \delta^\star$. -/
noncomputable def paperSteadyStateZeta (p : GridConnectedConverter) (δ : ℝ) : ℝ :=
  (-p.gDc * p.vDcRef -
    p.modAmp * (p.steadyStateId δ * Real.cos δ - p.steadyStateIq δ * Real.sin δ)) / p.kI

lemma paperSteadyStateZeta_def (p : GridConnectedConverter) (δ : ℝ) :
    p.paperSteadyStateZeta δ =
      (-p.gDc * p.vDcRef -
        p.modAmp * (p.steadyStateId δ * Real.cos δ - p.steadyStateIq δ * Real.sin δ)) / p.kI :=
  rfl

/-- Candidate equilibrium formed with the literal printed expression `paperSteadyStateZeta` at
$\delta^\star = \delta_r$. -/
noncomputable def paperDesiredEquilibrium (p : GridConnectedConverter) :
    EuclideanSpace ℝ (Fin 5) :=
  mkState p.deltaRef (p.paperSteadyStateZeta p.deltaRef) p.vDcRef
    (p.steadyStateId p.deltaRef) (p.steadyStateIq p.deltaRef)

lemma paperDesiredEquilibrium_def (p : GridConnectedConverter) :
    p.paperDesiredEquilibrium =
      mkState p.deltaRef (p.paperSteadyStateZeta p.deltaRef) p.vDcRef
        (p.steadyStateId p.deltaRef) (p.steadyStateIq p.deltaRef) := rfl

@[simp] lemma paperDesiredEquilibrium_zero (p : GridConnectedConverter) :
    p.paperDesiredEquilibrium 0 = p.deltaRef := rfl

@[simp] lemma paperDesiredEquilibrium_one (p : GridConnectedConverter) :
    p.paperDesiredEquilibrium 1 = p.paperSteadyStateZeta p.deltaRef := rfl

@[simp] lemma paperDesiredEquilibrium_two (p : GridConnectedConverter) :
    p.paperDesiredEquilibrium 2 = p.vDcRef := rfl

@[simp] lemma paperDesiredEquilibrium_three (p : GridConnectedConverter) :
    p.paperDesiredEquilibrium 3 = p.steadyStateId p.deltaRef := rfl

@[simp] lemma paperDesiredEquilibrium_four (p : GridConnectedConverter) :
    p.paperDesiredEquilibrium 4 = p.steadyStateIq p.deltaRef := rfl

end GridConnectedConverter

/-- Residual in the dc-link voltage dynamics when evaluating `closedLoopField p` at the literal
printed expression `p.paperDesiredEquilibrium`. -/
theorem erratum_equilibria3_discrepancy (p : GridConnectedConverter)
    (hcDc : p.cDc ≠ 0) (hkI : p.kI ≠ 0) :
    closedLoopField p p.paperDesiredEquilibrium 2 =
      -(2 * p.modAmp * p.steadyStateIq p.deltaRef * Real.sin p.deltaRef) / p.cDc := by
  simp only [closedLoopField_two, GridConnectedConverter.paperDesiredEquilibrium_zero,
    GridConnectedConverter.paperDesiredEquilibrium_one,
    GridConnectedConverter.paperDesiredEquilibrium_two,
    GridConnectedConverter.paperDesiredEquilibrium_three,
    GridConnectedConverter.paperDesiredEquilibrium_four,
    GridConnectedConverter.paperSteadyStateZeta_def, sub_self, mul_zero, zero_sub]
  field_simp [hcDc, hkI]
  ring

/-- Concrete non-degenerate grid-connected converter parameter witness with all physical and
control parameters strictly positive and $\delta_r = \pi / 2$. -/
noncomputable def exampleConverter : GridConnectedConverter where
  cDc := 1
  gDc := 1
  inductance := 1
  resistance := 1
  omega0 := 1
  vGd := 1
  vDcRef := 1
  deltaRef := Real.pi / 2
  modAmp := 2
  kP := 1
  kI := 1
  kDc := 1
  kAc := 100

lemma exampleConverter_def :
    exampleConverter =
      { cDc := 1, gDc := 1, inductance := 1, resistance := 1, omega0 := 1, vGd := 1,
        vDcRef := 1, deltaRef := Real.pi / 2, modAmp := 2, kP := 1, kI := 1, kDc := 1,
        kAc := 100 } := rfl

@[simp] lemma exampleConverter_cDc : exampleConverter.cDc = 1 := rfl
@[simp] lemma exampleConverter_gDc : exampleConverter.gDc = 1 := rfl
@[simp] lemma exampleConverter_inductance : exampleConverter.inductance = 1 := rfl
@[simp] lemma exampleConverter_resistance : exampleConverter.resistance = 1 := rfl
@[simp] lemma exampleConverter_omega0 : exampleConverter.omega0 = 1 := rfl
@[simp] lemma exampleConverter_vGd : exampleConverter.vGd = 1 := rfl
@[simp] lemma exampleConverter_vDcRef : exampleConverter.vDcRef = 1 := rfl
@[simp] lemma exampleConverter_deltaRef : exampleConverter.deltaRef = Real.pi / 2 := rfl
@[simp] lemma exampleConverter_modAmp : exampleConverter.modAmp = 2 := rfl
@[simp] lemma exampleConverter_kP : exampleConverter.kP = 1 := rfl
@[simp] lemma exampleConverter_kI : exampleConverter.kI = 1 := rfl
@[simp] lemma exampleConverter_kDc : exampleConverter.kDc = 1 := rfl
@[simp] lemma exampleConverter_kAc : exampleConverter.kAc = 100 := rfl

/-- Concrete strictly-positive-parameter counterexample showing that the literal printed
expression `paperDesiredEquilibrium` fails to be an equilibrium of `closedLoopField`, whereas
the repaired `desiredEquilibrium` is an exact equilibrium. -/
theorem erratum_equilibria3_sign_counterexample :
    (0 < exampleConverter.cDc ∧ 0 < exampleConverter.gDc ∧ 0 < exampleConverter.inductance ∧
      0 < exampleConverter.resistance ∧ 0 < exampleConverter.omega0 ∧ 0 < exampleConverter.vGd ∧
      0 < exampleConverter.vDcRef ∧ 0 < exampleConverter.deltaRef ∧ 0 < exampleConverter.modAmp ∧
      0 < exampleConverter.kP ∧ 0 < exampleConverter.kI ∧ 0 < exampleConverter.kDc ∧
      0 < exampleConverter.kAc) ∧
    exampleConverter.steadyStateId exampleConverter.deltaRef = -3 / 2 ∧
    exampleConverter.steadyStateIq exampleConverter.deltaRef = 1 / 2 ∧
    closedLoopField exampleConverter exampleConverter.paperDesiredEquilibrium ≠ 0 ∧
    closedLoopField exampleConverter exampleConverter.desiredEquilibrium = 0 := by
  have hid : exampleConverter.steadyStateId exampleConverter.deltaRef = -3 / 2 := by
    rw [GridConnectedConverter.steadyStateId_def, GridConnectedConverter.impedanceDenom_def]
    simp only [exampleConverter_modAmp, exampleConverter_vDcRef, exampleConverter_resistance,
      exampleConverter_inductance, exampleConverter_omega0, exampleConverter_vGd,
      exampleConverter_deltaRef, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have hiq : exampleConverter.steadyStateIq exampleConverter.deltaRef = 1 / 2 := by
    rw [GridConnectedConverter.steadyStateIq_def, GridConnectedConverter.impedanceDenom_def]
    simp only [exampleConverter_modAmp, exampleConverter_vDcRef, exampleConverter_resistance,
      exampleConverter_inductance, exampleConverter_omega0, exampleConverter_vGd,
      exampleConverter_deltaRef, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have hpos :
      0 < exampleConverter.cDc ∧ 0 < exampleConverter.gDc ∧ 0 < exampleConverter.inductance ∧
      0 < exampleConverter.resistance ∧ 0 < exampleConverter.omega0 ∧ 0 < exampleConverter.vGd ∧
      0 < exampleConverter.vDcRef ∧ 0 < exampleConverter.deltaRef ∧ 0 < exampleConverter.modAmp ∧
      0 < exampleConverter.kP ∧ 0 < exampleConverter.kI ∧ 0 < exampleConverter.kDc ∧
      0 < exampleConverter.kAc := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Real.pi_pos]
  have hpaper : closedLoopField exampleConverter exampleConverter.paperDesiredEquilibrium ≠ 0 := by
    intro h0
    have h2 : closedLoopField exampleConverter exampleConverter.paperDesiredEquilibrium 2 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) h0
    rw [erratum_equilibria3_discrepancy exampleConverter (by simp) (by simp)] at h2
    rw [hiq] at h2
    simp [Real.sin_pi_div_two] at h2
  have hdes : closedLoopField exampleConverter exampleConverter.desiredEquilibrium = 0 := by
    apply closedLoopField_desiredEquilibrium
    · exact ne_of_gt (exampleConverter.impedanceDenom_pos_of_resistance_pos (by simp))
    · simp
  exact ⟨hpos, hid, hiq, hpaper, hdes⟩

end HybridAngleControl
