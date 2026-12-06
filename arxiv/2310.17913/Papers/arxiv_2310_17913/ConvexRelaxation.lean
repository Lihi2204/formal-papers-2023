module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Isfakul Anam, Tuyen Vu, "An Advanced
   Fuel Efficiency Optimization Model with Fractional Programming", arXiv:2310.17913,
   https://arxiv.org/abs/2310.17913. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.PolarLift
public import Papers.arxiv_2310_17913.NetworkModel
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Jabr SOCP Power-Flow Relaxation and Taylor Angle Linearization

Formalizes Section 2.3 (Equations (22)–(28)) of Md Isfakul
Anam and Tuyen Vu, *An Advanced Fuel Efficiency Optimization Model with Fractional Programming*
(`arXiv:2310.17913`).

## Main declarations

- `Papers.arxiv_2310_17913.SocpDispatch`: multi-period lifted SOCP dispatch variables
  $(P_g, Q_g, u, W_R, W_I, \theta, E_b, P_b^r)$ with $u_i^t = (V_i^t)^2 / \sqrt{2}$,
  $W_{R_{ik}}^t = V_i^t V_k^t \cos \theta_{ik}^t$, and
  $W_{I_{ik}}^t = V_i^t V_k^t \sin \theta_{ik}^t$.
- `Papers.arxiv_2310_17913.liftedActiveInjection`,
  `Papers.arxiv_2310_17913.liftedReactiveInjection`,
  `Papers.arxiv_2310_17913.liftedLineActiveFlow`,
  `Papers.arxiv_2310_17913.liftedLineReactiveFlow`: linear bus power injections and line flows in
  lifted coordinates (Equations (22)–(25)).
- `Papers.arxiv_2310_17913.IsRotatedSocConeBound`: hyperbolic rotated second-order cone
  inequality $W_{R_{ik}}^2 + W_{I_{ik}}^2 \le 2 u_i u_k$ with $u_i, u_k \ge 0$ (Equation (26)).
- `Papers.arxiv_2310_17913.IsAngleArctanExact`: exact arctangent phase-angle recovery relation
  $\theta_{ik} = \arctan(W_{I_{ik}} / W_{R_{ik}})$ (Equation (27)).
- `Papers.arxiv_2310_17913.IsTaylorAngleLinearized`: first-order Taylor linearization of
  Equation (27) around $(W_{R_{ik}}^{(q)}, W_{I_{ik}}^{(q)})$ (Equation (28)).
- `Papers.arxiv_2310_17913.IsSocpRelaxedFeasible`: full convexified SOCP power-flow and ESS
  feasibility predicate combining Equations (2), (3), (6)–(15), (22)–(26), and (28).
- `Papers.arxiv_2310_17913.liftAcDispatch`,
  `Papers.arxiv_2310_17913.acFeasible_implies_socpRelaxed`: exact polar-to-lifted map and
  soundness theorem showing every feasible AC dispatch lifts to a feasible SOCP dispatch.
- `Papers.arxiv_2310_17913.isRotatedSocConeBound_iff_polarLiftVec_mem`: exact equivalence between
  `IsRotatedSocConeBound` and membership in `ProperCone.rotatedSecondOrderCone`.
- `Papers.arxiv_2310_17913.hasFDerivAt_arctan_div`,
  `Papers.arxiv_2310_17913.taylorAngleLinearized_iff_firstOrderTaylor`: Fréchet derivative of
  $(W_R, W_I) \mapsto \arctan(W_I / W_R)$ and proof of the Euler constant-shift cancellation
  yielding Equation (28).
- `Papers.arxiv_2310_17913.socpRelaxedFeasible_nonempty_witness`: non-vacuity witness for
  `IsSocpRelaxedFeasible` with active ESS charging/discharging.

## Source correspondence

Corresponds to `main.tex` Section 2.3, Equations (22)–(28).

## Formalization Notes

In Equations (22)–(23), the off-diagonal summation index is written $k \in B$; following standard
Jabr SOCP formulations, the sum ranges over $k \in B \setminus \{i\}$ (`Finset.univ.erase i`) so
that diagonal terms are not double-counted. In Equation (28), $W_{i_{ik}}$ is a typo for
$W_{I_{ik}}$, and `IsSocpRelaxedFeasible` expresses Equation (8) in the lifted squared-voltage
variables $(V_i^{\min})^2 / \sqrt{2} \le u_i^t \le (V_i^{\max})^2 / \sqrt{2}$.
-/

public section

namespace Papers.arxiv_2310_17913

/-! ### 1. Lifted SOCP dispatch variables and Equations (22)–(28) -/

/-- Multi-period decision variables for the Jabr SOCP convex relaxation of the AC-OPF + ESS
model, replacing polar bus voltages $(V_i^t, \theta_i^t)$ with lifted variables
$u_i^t = (V_i^t)^2 / \sqrt{2}$, $W_{R_{ik}}^t$, and $W_{I_{ik}}^t$. -/
@[ext]
structure SocpDispatch (nB nG nS horizon : ℕ) where
  /-- Generator real power output $P_{i,g}^t$. -/
  genActive : Fin (horizon + 1) → Fin nG → ℝ
  /-- Generator reactive power output $Q_{i,g}^t$. -/
  genReactive : Fin (horizon + 1) → Fin nG → ℝ
  /-- Scaled squared bus voltage magnitude $u_i^t = (V_i^t)^2 / \sqrt{2}$. -/
  voltageSqScaled : Fin (horizon + 1) → Fin nB → ℝ
  /-- Real part of lifted cross-voltage product $W_{R_{ik}}^t$. -/
  crossReal : Fin (horizon + 1) → Fin nB → Fin nB → ℝ
  /-- Imaginary part of lifted cross-voltage product $W_{I_{ik}}^t$. -/
  crossImag : Fin (horizon + 1) → Fin nB → Fin nB → ℝ
  /-- Bus voltage phase angle $\theta_i^t$. -/
  angle : Fin (horizon + 1) → Fin nB → ℝ
  /-- Stored energy $E_{i,b}^t$ at the end of period $t$. -/
  essEnergy : Fin (horizon + 1) → Fin nS → ℝ
  /-- ESS net output power $P_{i,b}^{r,t}$ (positive when discharging). -/
  essPower : Fin (horizon + 1) → Fin nS → ℝ

/-- **Equation (22)**: linearized active power injection in lifted SOCP coordinates,
$P_{i,\mathrm{inj}}^t = \sqrt{2} u_i^t G_{ii} + \sum_{k \ne i} (G_{ik} W_{R_{ik}}^t +
B_{ik} W_{I_{ik}}^t)$. -/
@[expose] noncomputable def liftedActiveInjection {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) : ℝ :=
  √2 * sd.voltageSqScaled t i * grid.conductance i i +
    ∑ k ∈ Finset.univ.erase i,
      (grid.conductance i k * sd.crossReal t i k + grid.susceptance i k * sd.crossImag t i k)

lemma liftedActiveInjection_def {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon) :
    liftedActiveInjection grid sd = fun t i ↦
      √2 * sd.voltageSqScaled t i * grid.conductance i i +
        ∑ k ∈ Finset.univ.erase i,
          (grid.conductance i k * sd.crossReal t i k + grid.susceptance i k * sd.crossImag t i k) :=
  rfl

@[simp, grind =]
lemma liftedActiveInjection_apply {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) :
    liftedActiveInjection grid sd t i =
      √2 * sd.voltageSqScaled t i * grid.conductance i i +
        ∑ k ∈ Finset.univ.erase i,
          (grid.conductance i k * sd.crossReal t i k + grid.susceptance i k * sd.crossImag t i k) :=
  rfl

/-- **Equation (23)**: linearized reactive power injection in lifted SOCP coordinates,
$Q_{i,\mathrm{inj}}^t = -\sqrt{2} u_i^t B_{ii} + \sum_{k \ne i} (G_{ik} W_{I_{ik}}^t -
B_{ik} W_{R_{ik}}^t)$. -/
@[expose] noncomputable def liftedReactiveInjection {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) : ℝ :=
  -√2 * sd.voltageSqScaled t i * grid.susceptance i i +
    ∑ k ∈ Finset.univ.erase i,
      (grid.conductance i k * sd.crossImag t i k - grid.susceptance i k * sd.crossReal t i k)

lemma liftedReactiveInjection_def {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon) :
    liftedReactiveInjection grid sd = fun t i ↦
      -√2 * sd.voltageSqScaled t i * grid.susceptance i i +
        ∑ k ∈ Finset.univ.erase i,
          (grid.conductance i k * sd.crossImag t i k - grid.susceptance i k * sd.crossReal t i k) :=
  rfl

@[simp, grind =]
lemma liftedReactiveInjection_apply {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) :
    liftedReactiveInjection grid sd t i =
      -√2 * sd.voltageSqScaled t i * grid.susceptance i i +
        ∑ k ∈ Finset.univ.erase i,
          (grid.conductance i k * sd.crossImag t i k - grid.susceptance i k * sd.crossReal t i k) :=
  rfl

/-- **Equation (24)**: linearized branch active power flow from bus `i` to bus `k`,
$P_{ik}^t = \sqrt{2} u_i^t G_{ik} - (G_{ik} W_{R_{ik}}^t + B_{ik} W_{I_{ik}}^t)$. -/
@[expose] noncomputable def liftedLineActiveFlow {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i k : Fin nB) : ℝ :=
  √2 * sd.voltageSqScaled t i * grid.conductance i k -
    (grid.conductance i k * sd.crossReal t i k + grid.susceptance i k * sd.crossImag t i k)

lemma liftedLineActiveFlow_def {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon) :
    liftedLineActiveFlow grid sd = fun t i k ↦
      √2 * sd.voltageSqScaled t i * grid.conductance i k -
        (grid.conductance i k * sd.crossReal t i k + grid.susceptance i k * sd.crossImag t i k) :=
  rfl

@[simp, grind =]
lemma liftedLineActiveFlow_apply {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i k : Fin nB) :
    liftedLineActiveFlow grid sd t i k =
      √2 * sd.voltageSqScaled t i * grid.conductance i k -
        (grid.conductance i k * sd.crossReal t i k + grid.susceptance i k * sd.crossImag t i k) :=
  rfl

/-- **Equation (25)**: linearized branch reactive power flow from bus `i` to bus `k`,
$Q_{ik}^t = -\sqrt{2} u_i^t B_{ik} + (B_{ik} W_{R_{ik}}^t - G_{ik} W_{I_{ik}}^t)$. -/
@[expose] noncomputable def liftedLineReactiveFlow {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i k : Fin nB) : ℝ :=
  -√2 * sd.voltageSqScaled t i * grid.susceptance i k +
    (grid.susceptance i k * sd.crossReal t i k - grid.conductance i k * sd.crossImag t i k)

lemma liftedLineReactiveFlow_def {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon) :
    liftedLineReactiveFlow grid sd = fun t i k ↦
      -√2 * sd.voltageSqScaled t i * grid.susceptance i k +
        (grid.susceptance i k * sd.crossReal t i k - grid.conductance i k * sd.crossImag t i k) :=
  rfl

@[simp, grind =]
lemma liftedLineReactiveFlow_apply {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (sd : SocpDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i k : Fin nB) :
    liftedLineReactiveFlow grid sd t i k =
      -√2 * sd.voltageSqScaled t i * grid.susceptance i k +
        (grid.susceptance i k * sd.crossReal t i k - grid.conductance i k * sd.crossImag t i k) :=
  rfl

/-- **Equation (26)**: rotated second-order cone relaxation bound
$0 \le u_i^t \wedge 0 \le u_k^t \wedge (W_{R_{ik}}^t)^2 + (W_{I_{ik}}^t)^2 \le 2 u_i^t u_k^t$. -/
@[expose] def IsRotatedSocConeBound {nB nG nS horizon : ℕ}
    (sd : SocpDispatch nB nG nS horizon) (t : Fin (horizon + 1)) (i k : Fin nB) : Prop :=
  0 ≤ sd.voltageSqScaled t i ∧ 0 ≤ sd.voltageSqScaled t k ∧
    (sd.crossReal t i k) ^ 2 + (sd.crossImag t i k) ^ 2 ≤
      2 * sd.voltageSqScaled t i * sd.voltageSqScaled t k

/-- **Equation (27)**: exact nonlinear phase-angle recovery relation
$\theta_i^t - \theta_k^t = \arctan(W_{I_{ik}}^t / W_{R_{ik}}^t)$. -/
@[expose] noncomputable def IsAngleArctanExact {nB nG nS horizon : ℕ}
    (sd : SocpDispatch nB nG nS horizon) (t : Fin (horizon + 1)) (i k : Fin nB) : Prop :=
  sd.angle t i - sd.angle t k = Real.arctan (sd.crossImag t i k / sd.crossReal t i k)

/-- **Equation (28)**: first-order Taylor linearization of Equation (27) around a reference point
$(W_{R_{ik}}^{(q)}, W_{I_{ik}}^{(q)})$. -/
@[expose] noncomputable def IsTaylorAngleLinearized {nB nG nS horizon : ℕ}
    (sd : SocpDispatch nB nG nS horizon) (t : Fin (horizon + 1)) (i k : Fin nB)
    (wR0 wI0 : ℝ) : Prop :=
  Real.arctan (wI0 / wR0) =
    (sd.angle t i - sd.angle t k) +
      (wI0 / (wR0 ^ 2 + wI0 ^ 2)) * sd.crossReal t i k -
      (wR0 / (wR0 ^ 2 + wI0 ^ 2)) * sd.crossImag t i k

/-- Full convexified SOCP-OPF + ESS feasibility predicate combining Equations (2), (3), (6)–(15),
(22)–(26), and (28) with lifted squared-voltage bounds
$(V_i^{\min})^2 / \sqrt{2} \le u_i^t \le (V_i^{\max})^2 / \sqrt{2}$. -/
@[expose] def IsSocpRelaxedFeasible {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon)
    (wR0 wI0 : Fin (horizon + 1) → Fin nB → Fin nB → ℝ)
    (sd : SocpDispatch nB nG nS horizon) : Prop :=
  (∀ t i, liftedActiveInjection grid sd t i =
    (∑ g : Fin nG with grid.genBus g = i, sd.genActive t g) +
    (∑ s : Fin nS with grid.essBus s = i, sd.essPower t s) - grid.activeLoad t i) ∧
  (∀ t i, liftedReactiveInjection grid sd t i =
    (∑ g : Fin nG with grid.genBus g = i, sd.genReactive t g) - grid.reactiveLoad t i) ∧
  (∀ t g, (grid.generators g).minActive ≤ sd.genActive t g ∧
    sd.genActive t g ≤ (grid.generators g).maxActive) ∧
  (∀ t g, (grid.generators g).minReactive ≤ sd.genReactive t g ∧
    sd.genReactive t g ≤ (grid.generators g).maxReactive) ∧
  (∀ t i, (grid.minVoltage i) ^ 2 / √2 ≤ sd.voltageSqScaled t i ∧
    sd.voltageSqScaled t i ≤ (grid.maxVoltage i) ^ 2 / √2) ∧
  (∀ t i, grid.minAngle i ≤ sd.angle t i ∧ sd.angle t i ≤ grid.maxAngle i) ∧
  (∀ t i k, -grid.lineActiveLimit i k ≤ liftedLineActiveFlow grid sd t i k ∧
    liftedLineActiveFlow grid sd t i k ≤ grid.lineActiveLimit i k) ∧
  (∀ t i k, -grid.lineReactiveLimit i k ≤ liftedLineReactiveFlow grid sd t i k ∧
    liftedLineReactiveFlow grid sd t i k ≤ grid.lineReactiveLimit i k) ∧
  (∀ (t : ℕ) (ht : t + 1 < horizon + 1) (g : Fin nG),
    -(grid.generators g).downRamp ≤
        sd.genActive ⟨t + 1, ht⟩ g - sd.genActive ⟨t, Nat.lt_of_succ_lt ht⟩ g ∧
      sd.genActive ⟨t + 1, ht⟩ g - sd.genActive ⟨t, Nat.lt_of_succ_lt ht⟩ g ≤
        (grid.generators g).upRamp) ∧
  (∀ s, sd.essEnergy ⟨0, Nat.zero_lt_succ horizon⟩ s =
    grid.initialEnergy s -
      (grid.storages s).efficiency * sd.essPower ⟨0, Nat.zero_lt_succ horizon⟩ s * grid.timeStep) ∧
  (∀ (t : ℕ) (ht : t + 1 < horizon + 1) (s : Fin nS),
    sd.essEnergy ⟨t + 1, ht⟩ s =
      sd.essEnergy ⟨t, Nat.lt_of_succ_lt ht⟩ s -
        (grid.storages s).efficiency * sd.essPower ⟨t + 1, ht⟩ s * grid.timeStep) ∧
  (∀ t s, -(grid.storages s).maxCharge ≤ sd.essPower t s ∧
    sd.essPower t s ≤ (grid.storages s).maxDischarge) ∧
  (∀ s, ∑ t : Fin (horizon + 1), sd.essPower t s = 0) ∧
  (∀ t s, (grid.storages s).minSoc ≤ (grid.storages s).stateOfCharge (sd.essEnergy t s) ∧
    (grid.storages s).stateOfCharge (sd.essEnergy t s) ≤ (grid.storages s).maxSoc) ∧
  (∀ t i k, IsRotatedSocConeBound sd t i k) ∧
  (∀ t i k, IsTaylorAngleLinearized sd t i k (wR0 t i k) (wI0 t i k))

/-! ### 2. Exact polar-to-lifted soundness and rotated SOC cone equivalence -/

/-- Canonical polar-to-rectangular Jabr lifting mapping an `AcDispatch` trajectory
$(P_g, Q_g, V, \theta, E_b, P_b^r)$ to `SocpDispatch` coordinates via
$u_i^t = (V_i^t)^2 / \sqrt{2}$, $W_{R_{ik}}^t = V_i^t V_k^t \cos(\theta_i^t - \theta_k^t)$, and
$W_{I_{ik}}^t = V_i^t V_k^t \sin(\theta_i^t - \theta_k^t)$. -/
@[expose] noncomputable def liftAcDispatch {nB nG nS horizon : ℕ}
    (d : AcDispatch nB nG nS horizon) : SocpDispatch nB nG nS horizon where
  genActive := d.genActive
  genReactive := d.genReactive
  voltageSqScaled t i := (d.voltage t i) ^ 2 / √2
  crossReal t i k := d.voltage t i * d.voltage t k * Real.cos (d.angle t i - d.angle t k)
  crossImag t i k := d.voltage t i * d.voltage t k * Real.sin (d.angle t i - d.angle t k)
  angle := d.angle
  essEnergy := d.essEnergy
  essPower := d.essPower

@[simp, grind =]
lemma liftAcDispatch_voltageSqScaled {nB nG nS horizon : ℕ}
    (d : AcDispatch nB nG nS horizon) (t : Fin (horizon + 1)) (i : Fin nB) :
    (liftAcDispatch d).voltageSqScaled t i = (d.voltage t i) ^ 2 / √2 := rfl

@[simp, grind =]
lemma liftAcDispatch_crossReal {nB nG nS horizon : ℕ}
    (d : AcDispatch nB nG nS horizon) (t : Fin (horizon + 1)) (i k : Fin nB) :
    (liftAcDispatch d).crossReal t i k =
      d.voltage t i * d.voltage t k * Real.cos (d.angle t i - d.angle t k) := rfl

@[simp, grind =]
lemma liftAcDispatch_crossImag {nB nG nS horizon : ℕ}
    (d : AcDispatch nB nG nS horizon) (t : Fin (horizon + 1)) (i k : Fin nB) :
    (liftAcDispatch d).crossImag t i k =
      d.voltage t i * d.voltage t k * Real.sin (d.angle t i - d.angle t k) := rfl

private lemma sqrt_two_mul_div_sqrt_two (x : ℝ) : √2 * (x / √2) = x :=
  mul_div_cancel₀ x (by positivity)

/-- Exact equivalence between the lifted active power injection (Equation (22)) on
`liftAcDispatch d` and the nonlinear AC active power injection (Equation (4)). -/
theorem liftedActiveInjection_liftAcDispatch {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) :
    liftedActiveInjection grid (liftAcDispatch d) t i = acActiveInjection grid d t i := by
  have h :
      √2 * ((d.voltage t i) ^ 2 / √2) * grid.conductance i i +
          ∑ k ∈ Finset.univ.erase i,
            (grid.conductance i k *
                (d.voltage t i * d.voltage t k * Real.cos (d.angle t i - d.angle t k)) +
              grid.susceptance i k *
                (d.voltage t i * d.voltage t k * Real.sin (d.angle t i - d.angle t k))) =
        ∑ k : Fin nB, d.voltage t i * d.voltage t k *
          (grid.conductance i k * Real.cos (d.angle t i - d.angle t k) +
            grid.susceptance i k * Real.sin (d.angle t i - d.angle t k)) := by
    rw [sqrt_two_mul_div_sqrt_two, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [sq]
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact h

/-- Exact equivalence between the lifted reactive power injection (Equation (23)) on
`liftAcDispatch d` and the nonlinear AC reactive power injection (Equation (5)). -/
theorem liftedReactiveInjection_liftAcDispatch {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) :
    liftedReactiveInjection grid (liftAcDispatch d) t i = acReactiveInjection grid d t i := by
  have h :
      -√2 * ((d.voltage t i) ^ 2 / √2) * grid.susceptance i i +
          ∑ k ∈ Finset.univ.erase i,
            (grid.conductance i k *
                (d.voltage t i * d.voltage t k * Real.sin (d.angle t i - d.angle t k)) -
              grid.susceptance i k *
                (d.voltage t i * d.voltage t k * Real.cos (d.angle t i - d.angle t k))) =
        ∑ k : Fin nB, d.voltage t i * d.voltage t k *
          (grid.conductance i k * Real.sin (d.angle t i - d.angle t k) -
            grid.susceptance i k * Real.cos (d.angle t i - d.angle t k)) := by
    rw [show -√2 * ((d.voltage t i) ^ 2 / √2) = -(√2 * ((d.voltage t i) ^ 2 / √2)) by ring,
      sqrt_two_mul_div_sqrt_two, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [sq]
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact h

/-- Exact equivalence between the lifted line active power flow (Equation (24)) on
`liftAcDispatch d` and `acBranchActiveFlow`. -/
theorem liftedLineActiveFlow_liftAcDispatch {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i k : Fin nB) :
    liftedLineActiveFlow grid (liftAcDispatch d) t i k = acBranchActiveFlow grid d t i k := by
  have h :
      √2 * ((d.voltage t i) ^ 2 / √2) * grid.conductance i k -
          (grid.conductance i k *
              (d.voltage t i * d.voltage t k * Real.cos (d.angle t i - d.angle t k)) +
            grid.susceptance i k *
              (d.voltage t i * d.voltage t k * Real.sin (d.angle t i - d.angle t k))) =
        (d.voltage t i) ^ 2 * grid.conductance i k -
          d.voltage t i * d.voltage t k *
            (grid.conductance i k * Real.cos (d.angle t i - d.angle t k) +
              grid.susceptance i k * Real.sin (d.angle t i - d.angle t k)) := by
    rw [sqrt_two_mul_div_sqrt_two]
    ring
  exact h

/-- Exact equivalence between the lifted line reactive power flow (Equation (25)) on
`liftAcDispatch d` and `acBranchReactiveFlow`. -/
theorem liftedLineReactiveFlow_liftAcDispatch {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i k : Fin nB) :
    liftedLineReactiveFlow grid (liftAcDispatch d) t i k = acBranchReactiveFlow grid d t i k := by
  have h :
      -√2 * ((d.voltage t i) ^ 2 / √2) * grid.susceptance i k +
          (grid.susceptance i k *
              (d.voltage t i * d.voltage t k * Real.cos (d.angle t i - d.angle t k)) -
            grid.conductance i k *
              (d.voltage t i * d.voltage t k * Real.sin (d.angle t i - d.angle t k))) =
        -(d.voltage t i) ^ 2 * grid.susceptance i k +
          d.voltage t i * d.voltage t k *
            (grid.susceptance i k * Real.cos (d.angle t i - d.angle t k) -
              grid.conductance i k * Real.sin (d.angle t i - d.angle t k)) := by
    rw [show -√2 * ((d.voltage t i) ^ 2 / √2) = -(√2 * ((d.voltage t i) ^ 2 / √2)) by ring,
      sqrt_two_mul_div_sqrt_two]
    ring
  exact h

/-- **Exact quadratic manifold identity**: on `liftAcDispatch d`, the rotated second-order cone
bound (Equation (26)) holds with exact equality
$(W_{R_{ik}}^t)^2 + (W_{I_{ik}}^t)^2 = 2 u_i^t u_k^t$. -/
theorem liftAcDispatch_cross_sq_add_sq {nB nG nS horizon : ℕ}
    (d : AcDispatch nB nG nS horizon) (t : Fin (horizon + 1)) (i k : Fin nB) :
    ((liftAcDispatch d).crossReal t i k) ^ 2 + ((liftAcDispatch d).crossImag t i k) ^ 2 =
      2 * (liftAcDispatch d).voltageSqScaled t i * (liftAcDispatch d).voltageSqScaled t k := by
  have hpolar :=
    ProperCone.polarLiftCos_sq_add_polarLiftSin_sq
      (d.voltage t i) (d.voltage t k) (d.angle t i) (d.angle t k)
  simp only [ProperCone.polarLiftCos_apply, ProperCone.polarLiftSin_apply,
    ProperCone.polarLiftDiag_apply, neg_sq] at hpolar
  simp only [liftAcDispatch_crossReal, liftAcDispatch_crossImag, liftAcDispatch_voltageSqScaled]
  rw [hpolar]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc
    (d.voltage t i) ^ 2 * (d.voltage t k) ^ 2
        = (d.voltage t i) ^ 2 * (d.voltage t k) ^ 2 * (2 / (√2 : ℝ) ^ 2) := by
          rw [hsq2]; ring
    _ = 2 * ((d.voltage t i) ^ 2 / √2) * ((d.voltage t k) ^ 2 / √2) := by ring

/-- Every lifted AC dispatch satisfies the rotated second-order cone bound (Equation (26)). -/
theorem liftAcDispatch_isRotatedSocConeBound {nB nG nS horizon : ℕ}
    (d : AcDispatch nB nG nS horizon) (t : Fin (horizon + 1)) (i k : Fin nB) :
    IsRotatedSocConeBound (liftAcDispatch d) t i k :=
  ⟨div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _),
    div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _),
    (liftAcDispatch_cross_sq_add_sq d t i k).le⟩

/-- **Exact arctangent angle recovery (Equation (27))**: whenever bus voltages are strictly
positive and $\theta_i^t - \theta_k^t \in (-\pi / 2, \pi / 2)$, the lifted cross terms recover
$\theta_i^t - \theta_k^t = \arctan(W_{I_{ik}}^t / W_{R_{ik}}^t)$ identically. -/
theorem liftAcDispatch_isAngleArctanExact {nB nG nS horizon : ℕ}
    (d : AcDispatch nB nG nS horizon) (t : Fin (horizon + 1)) (i k : Fin nB)
    (hvi : 0 < d.voltage t i) (hvk : 0 < d.voltage t k)
    (hθ : d.angle t i - d.angle t k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    IsAngleArctanExact (liftAcDispatch d) t i k := by
  change d.angle t i - d.angle t k =
    Real.arctan ((liftAcDispatch d).crossImag t i k / (liftAcDispatch d).crossReal t i k)
  rw [liftAcDispatch_crossImag, liftAcDispatch_crossReal,
    mul_div_mul_left _ _ (mul_ne_zero hvi.ne' hvk.ne'), ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan hθ.1 hθ.2]

/-- **Conic equivalence for Equation (26)**: `IsRotatedSocConeBound sd t i k` holds if and only if
`ProperCone.polarLiftVec (sd.crossReal t i k) (sd.crossImag t i k) (√2 * sd.voltageSqScaled t i)
(√2 * sd.voltageSqScaled t k)` belongs to `ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem isRotatedSocConeBound_iff_polarLiftVec_mem {nB nG nS horizon : ℕ}
    (sd : SocpDispatch nB nG nS horizon) (t : Fin (horizon + 1)) (i k : Fin nB) :
    IsRotatedSocConeBound sd t i k ↔
      ProperCone.polarLiftVec (sd.crossReal t i k) (sd.crossImag t i k)
          (√2 * sd.voltageSqScaled t i) (√2 * sd.voltageSqScaled t k) ∈
        ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [IsRotatedSocConeBound, ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff]
  have hrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hprod :
      (√2 * sd.voltageSqScaled t i) * (√2 * sd.voltageSqScaled t k) =
        2 * sd.voltageSqScaled t i * sd.voltageSqScaled t k := by
    calc
      (√2 * sd.voltageSqScaled t i) * (√2 * sd.voltageSqScaled t k)
          = (√2) ^ 2 * sd.voltageSqScaled t i * sd.voltageSqScaled t k := by ring
      _ = 2 * sd.voltageSqScaled t i * sd.voltageSqScaled t k := by rw [hsq2]
  rw [mul_nonneg_iff_of_pos_left hrt2, mul_nonneg_iff_of_pos_left hrt2, hprod]

/-- **SOCP relaxation soundness**: every AC-feasible dispatch `d` with nonnegative minimum
voltage limits, strictly positive bus voltages, and phase-angle differences in
$(-\pi / 2, \pi / 2)$ lifts via `liftAcDispatch` to a feasible solution of the SOCP relaxation
linearized at the AC cross-voltage point $(W_{R_{ik}}^t, W_{I_{ik}}^t)$. -/
theorem acFeasible_implies_socpRelaxed {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (hfeas : IsAcFeasible grid d) (hvmin : ∀ i, 0 ≤ grid.minVoltage i)
    (hvpos : ∀ t i, 0 < d.voltage t i)
    (hθ : ∀ t i k, d.angle t i - d.angle t k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    IsSocpRelaxedFeasible grid
      (fun t i k ↦ (liftAcDispatch d).crossReal t i k)
      (fun t i k ↦ (liftAcDispatch d).crossImag t i k)
      (liftAcDispatch d) := by
  obtain ⟨hpbal, hqbal, hpgen, hqgen, hvlim, hθlim, hpline, hqline, hramp, hess0, hessstep,
    hesspow, hesssum, hesssoc⟩ := hfeas
  have hrt2 : 0 ≤ (√2 : ℝ) := Real.sqrt_nonneg 2
  refine ⟨?_, ?_, hpgen, hqgen, ?_, hθlim, ?_, ?_, hramp, hess0, hessstep, hesspow, hesssum,
    hesssoc, fun t i k ↦ liftAcDispatch_isRotatedSocConeBound d t i k, ?_⟩
  · intro t i
    rw [liftedActiveInjection_liftAcDispatch]
    exact hpbal t i
  · intro t i
    rw [liftedReactiveInjection_liftAcDispatch]
    exact hqbal t i
  · intro t i
    obtain ⟨hlo, hhi⟩ := hvlim t i
    exact ⟨div_le_div_of_nonneg_right ((sq_le_sq₀ (hvmin i) (hvpos t i).le).mpr hlo) hrt2,
      div_le_div_of_nonneg_right
        ((sq_le_sq₀ (hvpos t i).le (((hvmin i).trans hlo).trans hhi)).mpr hhi) hrt2⟩
  · intro t i k
    rw [liftedLineActiveFlow_liftAcDispatch]
    exact hpline t i k
  · intro t i k
    rw [liftedLineReactiveFlow_liftAcDispatch]
    exact hqline t i k
  · intro t i k
    have hexact :
        (liftAcDispatch d).angle t i - (liftAcDispatch d).angle t k =
          Real.arctan ((liftAcDispatch d).crossImag t i k / (liftAcDispatch d).crossReal t i k) :=
      liftAcDispatch_isAngleArctanExact d t i k (hvpos t i) (hvpos t k) (hθ t i k)
    change Real.arctan ((liftAcDispatch d).crossImag t i k / (liftAcDispatch d).crossReal t i k) =
      _
    rw [← hexact]
    ring

/-! ### 3. Fréchet derivative of `arctan (W_I / W_R)` and Taylor linearization (Equation (28)) -/

/-- Continuous linear map representing the Fréchet derivative of
$(W_R, W_I) \mapsto \arctan(W_I / W_R)$ at $(w_{R0}, w_{I0})$, sending $(\Delta W_R, \Delta W_I)$ to
$-\frac{w_{I0}}{w_{R0}^2 + w_{I0}^2} \Delta W_R + \frac{w_{R0}}{w_{R0}^2 + w_{I0}^2} \Delta W_I$. -/
@[expose] noncomputable def arctanDivFDeriv (wR0 wI0 : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  -(wI0 / (wR0 ^ 2 + wI0 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (wR0 / (wR0 ^ 2 + wI0 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma arctanDivFDeriv_def (wR0 wI0 : ℝ) :
    arctanDivFDeriv wR0 wI0 =
      -(wI0 / (wR0 ^ 2 + wI0 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (wR0 / (wR0 ^ 2 + wI0 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ := rfl

@[simp, grind =]
lemma arctanDivFDeriv_apply (wR0 wI0 ΔwR ΔwI : ℝ) :
    arctanDivFDeriv wR0 wI0 (ΔwR, ΔwI) =
      -(wI0 / (wR0 ^ 2 + wI0 ^ 2)) * ΔwR + (wR0 / (wR0 ^ 2 + wI0 ^ 2)) * ΔwI := by
  simp [arctanDivFDeriv]

/-- **Euler homogeneity cancellation**: because $(W_R, W_I) \mapsto \arctan(W_I / W_R)$ is
positively homogeneous of degree zero, evaluating its Fréchet derivative at $(w_{R0}, w_{I0})$ on
the basepoint vector $(w_{R0}, w_{I0})$ yields zero identically. -/
theorem arctanDivFDeriv_self_eq_zero (wR0 wI0 : ℝ) :
    arctanDivFDeriv wR0 wI0 (wR0, wI0) = 0 := by
  simp only [arctanDivFDeriv_apply]
  ring

/-- **Multivariable Fréchet derivative of `(wR, wI) ↦ Real.arctan (wI / wR)`**: for `wR0 ≠ 0`,
the map `p ↦ Real.arctan (p.2 / p.1)` is Fréchet differentiable at `(wR0, wI0)` with derivative
`arctanDivFDeriv wR0 wI0`. -/
theorem hasFDerivAt_arctan_div {wR0 wI0 : ℝ} (hwR0 : wR0 ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ Real.arctan (p.2 / p.1))
      (arctanDivFDeriv wR0 wI0) (wR0, wI0) := by
  have hinv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ p.1⁻¹)
        ((-(wR0 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (wR0, wI0) :=
    (hasDerivAt_inv hwR0).comp_hasFDerivAt (wR0, wI0) hasFDerivAt_fst
  have hdiv :
      HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 / p.1)
        (wI0 • ((-(wR0 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          wR0⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (wR0, wI0) := by
    simpa only [div_eq_mul_inv] using hasFDerivAt_snd.fun_mul hinv
  refine hdiv.arctan.congr_fderiv ?_
  have hden : wR0 ^ 2 + wI0 ^ 2 ≠ 0 := by positivity
  ext <;> simp [arctanDivFDeriv] <;> field_simp

/-- **First-order Taylor characterization of Equation (28)**: `IsTaylorAngleLinearized` is
equivalent to the exact first-order Taylor expansion
$\theta_i^t - \theta_k^t = \arctan(w_{I0} / w_{R0}) + D\arctan(\cdot / \cdot)(w_{R0}, w_{I0})
(W_{R_{ik}}^t - w_{R0}, W_{I_{ik}}^t - w_{I0})$, via cancellation of the constant shift
$D\arctan(\cdot / \cdot)(w_{R0}, w_{I0})(w_{R0}, w_{I0}) = 0$. -/
theorem taylorAngleLinearized_iff_firstOrderTaylor {nB nG nS horizon : ℕ}
    (sd : SocpDispatch nB nG nS horizon) (t : Fin (horizon + 1)) (i k : Fin nB)
    (wR0 wI0 : ℝ) :
    IsTaylorAngleLinearized sd t i k wR0 wI0 ↔
      sd.angle t i - sd.angle t k =
        Real.arctan (wI0 / wR0) +
          arctanDivFDeriv wR0 wI0 (sd.crossReal t i k - wR0, sd.crossImag t i k - wI0) := by
  have hshift :
      -(wI0 / (wR0 ^ 2 + wI0 ^ 2)) * (sd.crossReal t i k - wR0) +
          (wR0 / (wR0 ^ 2 + wI0 ^ 2)) * (sd.crossImag t i k - wI0) =
        -(wI0 / (wR0 ^ 2 + wI0 ^ 2)) * sd.crossReal t i k +
          (wR0 / (wR0 ^ 2 + wI0 ^ 2)) * sd.crossImag t i k := by
    ring
  simp only [IsTaylorAngleLinearized, arctanDivFDeriv_apply, hshift]
  constructor <;> intro h <;> linarith

/-- **Intended-domain non-vacuity witness**: lifting an explicit 1-bus, 1-generator, 1-ESS,
2-period AC dispatch with active storage charging/discharging yields a feasible solution to the
Jabr SOCP relaxation `IsSocpRelaxedFeasible`. -/
theorem socpRelaxedFeasible_nonempty_witness :
    ∃ (grid : PowerGrid 1 1 1 1) (wR0 wI0 : Fin 2 → Fin 1 → Fin 1 → ℝ)
      (sd : SocpDispatch 1 1 1 1),
      0 < grid.fuelDensity ∧ 0 < grid.timeStep ∧ IsSocpRelaxedFeasible grid wR0 wI0 sd := by
  let gUnit : GeneratorUnit :=
    { basePower := 10, coeffA := -1 / 10, coeffB := 3 / 10, coeffC := 1 / 5,
      minActive := 0, maxActive := 10, minReactive := -5, maxReactive := 5,
      downRamp := 5, upRamp := 5 }
  let sUnit : StorageUnit :=
    { capacity := 10, maxCharge := 5, maxDischarge := 5, efficiency := 1,
      minSoc := 1 / 5, maxSoc := 4 / 5 }
  let grid : PowerGrid 1 1 1 1 :=
    { conductance := fun _ _ ↦ 0, susceptance := fun _ _ ↦ 0,
      lineActiveLimit := fun _ _ ↦ 10, lineReactiveLimit := fun _ _ ↦ 10,
      minVoltage := fun _ ↦ 9 / 10, maxVoltage := fun _ ↦ 11 / 10,
      minAngle := fun _ ↦ -1, maxAngle := fun _ ↦ 1,
      generators := fun _ ↦ gUnit, genBus := fun _ ↦ 0,
      storages := fun _ ↦ sUnit, essBus := fun _ ↦ 0, initialEnergy := fun _ ↦ 5,
      activeLoad := fun t _ ↦ if t = 0 then 2 else 4, reactiveLoad := fun _ _ ↦ 0,
      fuelDensity := 1, timeStep := 1 }
  let d : AcDispatch 1 1 1 1 :=
    { genActive := fun _ _ ↦ 3, genReactive := fun _ _ ↦ 0,
      voltage := fun _ _ ↦ 1, angle := fun _ _ ↦ 0,
      essEnergy := fun t _ ↦ if t = 0 then 6 else 5,
      essPower := fun t _ ↦ if t = 0 then -1 else 1 }
  have hfeas : IsAcFeasible grid d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t i; rw [← liftedActiveInjection_liftAcDispatch]
      fin_cases t <;> fin_cases i <;> simp [grid, d] <;> norm_num
    · intro t i; rw [← liftedReactiveInjection_liftAcDispatch]
      fin_cases t <;> fin_cases i <;> simp [grid, d]
    · intro t g; fin_cases t <;> fin_cases g <;> simp [grid, d, gUnit] <;> norm_num
    · intro t g; fin_cases t <;> fin_cases g <;> simp [grid, d, gUnit]
    · intro t i; fin_cases t <;> fin_cases i <;> simp [grid, d] <;> norm_num
    · intro t i; fin_cases t <;> fin_cases i <;> simp [grid, d]
    · intro t i k; rw [← liftedLineActiveFlow_liftAcDispatch]
      fin_cases t <;> fin_cases i <;> fin_cases k <;> simp [grid, d]
    · intro t i k; rw [← liftedLineReactiveFlow_liftAcDispatch]
      fin_cases t <;> fin_cases i <;> fin_cases k <;> simp [grid, d]
    · intro t ht g; have ht0 : t = 0 := by omega
      subst ht0; fin_cases g; simp [grid, d, gUnit]
    · intro s; fin_cases s; simp [grid, d]; norm_num
    · intro t ht s; have ht0 : t = 0 := by omega
      subst ht0; fin_cases s; simp [grid, d]; norm_num
    · intro t s; fin_cases t <;> fin_cases s <;> simp [grid, d, sUnit] <;> norm_num
    · intro s; fin_cases s; simp [d]
    · intro t s; fin_cases t <;> fin_cases s <;> simp [grid, d, sUnit] <;> norm_num
  refine ⟨grid, (fun t i k ↦ (liftAcDispatch d).crossReal t i k),
    (fun t i k ↦ (liftAcDispatch d).crossImag t i k), liftAcDispatch d,
    by norm_num [grid], by norm_num [grid], ?_⟩
  exact acFeasible_implies_socpRelaxed grid d hfeas
    (fun i ↦ by fin_cases i; simp [grid]; norm_num)
    (fun t i ↦ by fin_cases t <;> fin_cases i <;> simp [d])
    (fun t i k ↦ by
      fin_cases t <;> fin_cases i <;> fin_cases k <;>
        simp [d, Set.mem_Ioo, Real.pi_pos])

end Papers.arxiv_2310_17913
