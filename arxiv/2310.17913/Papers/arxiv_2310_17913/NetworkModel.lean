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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Fuel Efficiency AC Optimal Power Flow Model with Energy Storage

Formalizes Section 2.1 (Equations (1)–(15)) of Md Isfakul
Anam and Tuyen Vu, *An Advanced Fuel Efficiency Optimization Model with Fractional Programming*
(`arXiv:2310.17913`).

## Main declarations

- `Papers.arxiv_2310_17913.GeneratorUnit`: thermal generator unit with quadratic per-unit
  efficiency curve $\eta_{i,g}(p) = a_i p^2 + b_i p + c_i$, active/reactive bounds, and ramp limits.
- `Papers.arxiv_2310_17913.StorageUnit`: energy storage unit with energy capacity, charge and
  discharge power bounds, round-trip/conversion efficiency $\eta_b$, and state-of-charge limits.
- `Papers.arxiv_2310_17913.PowerGrid`: multi-period AC power network with conductance/susceptance
  matrices $(G, B)$, thermal line limits, voltage/angle bounds, generator/ESS bus attachments,
  fuel energy density $\alpha$, time step $\Delta t$, and demand schedules.
- `Papers.arxiv_2310_17913.AcDispatch`: multi-period dispatch trajectory
  $(P_g, Q_g, V, \theta, E_b, P_b^r)$.
- `Papers.arxiv_2310_17913.fuelConsumption`: total sum-of-ratios fuel consumption objective
  (Equation (1)).
- `Papers.arxiv_2310_17913.IsAcFeasible`: full nonconvex AC power flow, operational limit, and
  energy storage feasibility predicate (Equations (2)–(15)).
- `Papers.arxiv_2310_17913.concaveOn_generatorEfficiency`: concavity of $\eta_{i,g}$ for
  $a_i \le 0$.
- `Papers.arxiv_2310_17913.ess_energy_telescope`: cyclic energy conservation across the
  planning horizon induced by Equations (12) and (14).
- `Papers.arxiv_2310_17913.acFeasible_nonempty_witness`: non-vacuity witness constructing an
  explicit AC-feasible multi-period dispatch with strictly positive fuel consumption.

## Source correspondence

Corresponds to `main.tex` Section 2.1, Equations (1)–(15).

## Formalization Notes

In Equation (5), the reactive power injection formula is
written with $+ B_{ik} \cos \theta_{ik}$; in accordance with standard AC power flow and Equation
(23), `acReactiveInjection` uses
$G_{ik} \sin \theta_{ik} - B_{ik} \cos \theta_{ik}$ (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2310_17913

/-! ### 1. Generator, storage, and AC network specifications -/

/-- A thermal generating unit with base power `basePower`, quadratic per-unit efficiency
coefficients `(coeffA, coeffB, coeffC)`, active and reactive power limits, and ramp-rate bounds. -/
@[ext]
structure GeneratorUnit where
  /-- Base power rating $P_{i,b} > 0$ (MW). -/
  basePower : ℝ
  /-- Quadratic efficiency coefficient $a_i$. -/
  coeffA : ℝ
  /-- Linear efficiency coefficient $b_i$. -/
  coeffB : ℝ
  /-- Constant efficiency coefficient $c_i$. -/
  coeffC : ℝ
  /-- Minimum real power limit $P_{i,g}^{\min}$ (MW). -/
  minActive : ℝ
  /-- Maximum real power limit $P_{i,g}^{\max}$ (MW). -/
  maxActive : ℝ
  /-- Minimum reactive power limit $Q_{i,g}^{\min}$ (MVAr). -/
  minReactive : ℝ
  /-- Maximum reactive power limit $Q_{i,g}^{\max}$ (MVAr). -/
  maxReactive : ℝ
  /-- Maximum downward ramp limit $DR_i$ (MW/step). -/
  downRamp : ℝ
  /-- Maximum upward ramp limit $UR_i$ (MW/step). -/
  upRamp : ℝ

/-- Per-unit active power output $p_{i,g} = P_{i,g} / P_{i,b}$ of a generator unit. -/
@[expose] noncomputable def GeneratorUnit.perUnitOutput (g : GeneratorUnit) (p : ℝ) : ℝ :=
  p / g.basePower

lemma GeneratorUnit.perUnitOutput_def (g : GeneratorUnit) :
    g.perUnitOutput = fun p : ℝ ↦ p / g.basePower := rfl

@[simp, grind =]
lemma GeneratorUnit.perUnitOutput_apply (g : GeneratorUnit) (p : ℝ) :
    g.perUnitOutput p = p / g.basePower := rfl

/-- Generator efficiency $\eta_{i,g}(P) = a_i (P / P_{i,b})^2 + b_i (P / P_{i,b}) + c_i$
as a function of real power output $P$. -/
@[expose] noncomputable def GeneratorUnit.efficiency (g : GeneratorUnit) (p : ℝ) : ℝ :=
  g.coeffA * (g.perUnitOutput p) ^ 2 + g.coeffB * g.perUnitOutput p + g.coeffC

lemma GeneratorUnit.efficiency_def (g : GeneratorUnit) :
    g.efficiency = fun p : ℝ ↦
      g.coeffA * (p / g.basePower) ^ 2 + g.coeffB * (p / g.basePower) + g.coeffC := rfl

@[simp, grind =]
lemma GeneratorUnit.efficiency_apply (g : GeneratorUnit) (p : ℝ) :
    g.efficiency p =
      g.coeffA * (p / g.basePower) ^ 2 + g.coeffB * (p / g.basePower) + g.coeffC := rfl

/-- Instantaneous fuel-rate ratio $P / \eta_{i,g}(P)$ entering Equation (1). -/
@[expose] noncomputable def GeneratorUnit.fuelRateRatio (g : GeneratorUnit) (p : ℝ) : ℝ :=
  p / g.efficiency p

lemma GeneratorUnit.fuelRateRatio_def (g : GeneratorUnit) :
    g.fuelRateRatio = fun p : ℝ ↦ p / g.efficiency p := rfl

@[simp, grind =]
lemma GeneratorUnit.fuelRateRatio_apply (g : GeneratorUnit) (p : ℝ) :
    g.fuelRateRatio p = p / g.efficiency p := rfl

/-- Concavity of `GeneratorUnit.efficiency` on any convex set `s` whenever `g.coeffA ≤ 0`. -/
theorem concaveOn_generatorEfficiency (g : GeneratorUnit) (ha : g.coeffA ≤ 0)
    {s : Set ℝ} (hs : Convex ℝ s) : ConcaveOn ℝ s g.efficiency := by
  refine ⟨hs, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hu' : u = 1 - v := by linarith
  subst hu'
  have hdiff :
      g.efficiency ((1 - v) * x + v * y) - ((1 - v) * g.efficiency x + v * g.efficiency y) =
        (-g.coeffA) * ((1 - v) * v) * ((x - y) / g.basePower) ^ 2 := by
    simp only [GeneratorUnit.efficiency_apply]
    ring
  have hnonneg : 0 ≤ (-g.coeffA) * ((1 - v) * v) * ((x - y) / g.basePower) ^ 2 := by
    have ha' : 0 ≤ -g.coeffA := neg_nonneg.mpr ha
    positivity
  change (1 - v) * g.efficiency x + v * g.efficiency y ≤ g.efficiency ((1 - v) * x + v * y)
  linarith

/-- Nonnegativity of `GeneratorUnit.fuelRateRatio` whenever `0 ≤ p` and `0 < g.efficiency p`. -/
theorem GeneratorUnit.fuelRateRatio_nonneg (g : GeneratorUnit) {p : ℝ} (hp : 0 ≤ p)
    (heff : 0 < g.efficiency p) : 0 ≤ g.fuelRateRatio p := by
  rw [GeneratorUnit.fuelRateRatio_apply g p]
  exact div_nonneg hp heff.le

/-- An energy storage system (ESS) unit with energy capacity, charge/discharge rate bounds,
efficiency $\eta_b$, and state-of-charge limits. -/
@[ext]
structure StorageUnit where
  /-- Rated energy capacity $E_{i,b}^{\max} > 0$ (MWh). -/
  capacity : ℝ
  /-- Maximum charging power limit $P_i^{C,\max} \ge 0$ (MW). -/
  maxCharge : ℝ
  /-- Maximum discharging power limit $P_i^{D,\max} \ge 0$ (MW). -/
  maxDischarge : ℝ
  /-- Energy conversion efficiency factor $\eta_b > 0$. -/
  efficiency : ℝ
  /-- Minimum state-of-charge fraction $SOC_i^{\min}$. -/
  minSoc : ℝ
  /-- Maximum state-of-charge fraction $SOC_i^{\max}$. -/
  maxSoc : ℝ

/-- State of charge $SOC_i = E_{i,b} / E_{i,b}^{\max}$ of an ESS unit. -/
@[expose] noncomputable def StorageUnit.stateOfCharge (s : StorageUnit) (energy : ℝ) : ℝ :=
  energy / s.capacity

lemma StorageUnit.stateOfCharge_def (s : StorageUnit) :
    s.stateOfCharge = fun energy : ℝ ↦ energy / s.capacity := rfl

@[simp, grind =]
lemma StorageUnit.stateOfCharge_apply (s : StorageUnit) (energy : ℝ) :
    s.stateOfCharge energy = energy / s.capacity := rfl

/-- Multi-period AC power network specification with `nB` buses, `nG` generators, `nS` ESS units,
and `horizon + 1` time periods $t \in \{0, \dots, T\}$. -/
@[ext]
structure PowerGrid (nB nG nS horizon : ℕ) where
  /-- Bus conductance matrix $G_{ik}$. -/
  conductance : Fin nB → Fin nB → ℝ
  /-- Bus susceptance matrix $B_{ik}$. -/
  susceptance : Fin nB → Fin nB → ℝ
  /-- Symmetric line thermal real-power limit $P_{ik}^{\max}$. -/
  lineActiveLimit : Fin nB → Fin nB → ℝ
  /-- Symmetric line thermal reactive-power limit $Q_{ik}^{\max}$. -/
  lineReactiveLimit : Fin nB → Fin nB → ℝ
  /-- Minimum bus voltage magnitude $V_i^{\min}$. -/
  minVoltage : Fin nB → ℝ
  /-- Maximum bus voltage magnitude $V_i^{\max}$. -/
  maxVoltage : Fin nB → ℝ
  /-- Minimum bus voltage phase angle $\theta_i^{\min}$. -/
  minAngle : Fin nB → ℝ
  /-- Maximum bus voltage phase angle $\theta_i^{\max}$. -/
  maxAngle : Fin nB → ℝ
  /-- Generator unit specification for each generator $i \in \{0, \dots, N_g - 1\}$. -/
  generators : Fin nG → GeneratorUnit
  /-- Bus index to which generator $i$ is connected. -/
  genBus : Fin nG → Fin nB
  /-- ESS unit specification for each storage unit $i \in \{0, \dots, N_s - 1\}$. -/
  storages : Fin nS → StorageUnit
  /-- Bus index to which storage unit $i$ is connected. -/
  essBus : Fin nS → Fin nB
  /-- Initial stored energy $E_{i,b}^{\mathrm{init}}$ prior to period $t = 0$. -/
  initialEnergy : Fin nS → ℝ
  /-- Active load demand $P_{i,l}^t$ at time $t$ and bus $i$. -/
  activeLoad : Fin (horizon + 1) → Fin nB → ℝ
  /-- Reactive load demand $Q_{i,l}^t$ at time $t$ and bus $i$. -/
  reactiveLoad : Fin (horizon + 1) → Fin nB → ℝ
  /-- Fuel energy density $\alpha > 0$ (MWh/L). -/
  fuelDensity : ℝ
  /-- Time step duration $\Delta t > 0$ (h). -/
  timeStep : ℝ

/-! ### 2. Multi-period AC dispatch variables, objective, and feasibility -/

/-- Multi-period decision variables for the AC-OPF + ESS fuel minimization model. -/
@[ext]
structure AcDispatch (nB nG nS horizon : ℕ) where
  /-- Generator real power output $P_{i,g}^t$. -/
  genActive : Fin (horizon + 1) → Fin nG → ℝ
  /-- Generator reactive power output $Q_{i,g}^t$. -/
  genReactive : Fin (horizon + 1) → Fin nG → ℝ
  /-- Bus voltage magnitude $V_i^t$. -/
  voltage : Fin (horizon + 1) → Fin nB → ℝ
  /-- Bus voltage angle $\theta_i^t$. -/
  angle : Fin (horizon + 1) → Fin nB → ℝ
  /-- Stored energy $E_{i,b}^t$ at the end of period $t$. -/
  essEnergy : Fin (horizon + 1) → Fin nS → ℝ
  /-- ESS net output power $P_{i,b}^{r,t}$ (positive when discharging). -/
  essPower : Fin (horizon + 1) → Fin nS → ℝ

/-- **Equation (1)**: total sum-of-ratios fuel consumption
$f = \frac{1}{\alpha} \sum_{t=0}^T \sum_{i \in N_g}
\frac{P_{i,g}^t}{\eta_{i,g}(P_{i,g}^t)} \Delta t$. -/
@[expose] noncomputable def fuelConsumption {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon) : ℝ :=
  (1 / grid.fuelDensity) *
    ∑ t : Fin (horizon + 1), ∑ i : Fin nG,
      (grid.generators i).fuelRateRatio (d.genActive t i) * grid.timeStep

lemma fuelConsumption_def {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon) :
    fuelConsumption grid d =
      (1 / grid.fuelDensity) *
        ∑ t : Fin (horizon + 1), ∑ i : Fin nG,
          (grid.generators i).fuelRateRatio (d.genActive t i) * grid.timeStep := rfl

/-- Nonnegativity of total fuel consumption when $\alpha > 0$, $\Delta t > 0$, $P_{i,g}^t \ge 0$,
and $\eta_{i,g}(P_{i,g}^t) > 0$. -/
theorem fuelConsumption_nonneg {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (hα : 0 < grid.fuelDensity) (hdt : 0 ≤ grid.timeStep)
    (hp : ∀ t i, 0 ≤ d.genActive t i)
    (heff : ∀ t i, 0 < (grid.generators i).efficiency (d.genActive t i)) :
    0 ≤ fuelConsumption grid d := by
  rw [fuelConsumption_def]
  refine mul_nonneg (one_div_nonneg.mpr hα.le) (Finset.sum_nonneg fun t _ ↦ ?_)
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg ((grid.generators i).fuelRateRatio_nonneg (hp t i) (heff t i)) hdt

/-- **Equation (4)**: AC active power injection
$P_{i,\mathrm{inj}}^t = \sum_{k \in B} V_i^t V_k^t (G_{ik} \cos(\theta_i^t - \theta_k^t) +
B_{ik} \sin(\theta_i^t - \theta_k^t))$. -/
@[expose] noncomputable def acActiveInjection {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) : ℝ :=
  ∑ k : Fin nB, d.voltage t i * d.voltage t k *
    (grid.conductance i k * Real.cos (d.angle t i - d.angle t k) +
      grid.susceptance i k * Real.sin (d.angle t i - d.angle t k))

/-- **Equation (5) (corrected reactive sign)**: AC reactive power injection
$Q_{i,\mathrm{inj}}^t = \sum_{k \in B} V_i^t V_k^t (G_{ik} \sin(\theta_i^t - \theta_k^t) -
B_{ik} \cos(\theta_i^t - \theta_k^t))$. -/
@[expose] noncomputable def acReactiveInjection {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) : ℝ :=
  ∑ k : Fin nB, d.voltage t i * d.voltage t k *
    (grid.conductance i k * Real.sin (d.angle t i - d.angle t k) -
      grid.susceptance i k * Real.cos (d.angle t i - d.angle t k))

/-- Branch active power flow from bus `i` to bus `k` at time `t`. -/
@[expose] noncomputable def acBranchActiveFlow {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i k : Fin nB) : ℝ :=
  (d.voltage t i) ^ 2 * grid.conductance i k -
    d.voltage t i * d.voltage t k *
      (grid.conductance i k * Real.cos (d.angle t i - d.angle t k) +
        grid.susceptance i k * Real.sin (d.angle t i - d.angle t k))

/-- Branch reactive power flow from bus `i` to bus `k` at time `t`. -/
@[expose] noncomputable def acBranchReactiveFlow {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i k : Fin nB) : ℝ :=
  -(d.voltage t i) ^ 2 * grid.susceptance i k +
    d.voltage t i * d.voltage t k *
      (grid.susceptance i k * Real.cos (d.angle t i - d.angle t k) -
        grid.conductance i k * Real.sin (d.angle t i - d.angle t k))

/-- Full AC-OPF + ESS feasibility predicate encoding Equations (2)–(15). -/
@[expose] def IsAcFeasible {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon) : Prop :=
  -- Eq. (2): active power balance at every bus and time step
  (∀ t i, acActiveInjection grid d t i =
    (∑ g : Fin nG with grid.genBus g = i, d.genActive t g) +
    (∑ s : Fin nS with grid.essBus s = i, d.essPower t s) - grid.activeLoad t i) ∧
  -- Eq. (3): reactive power balance at every bus and time step
  (∀ t i, acReactiveInjection grid d t i =
    (∑ g : Fin nG with grid.genBus g = i, d.genReactive t g) - grid.reactiveLoad t i) ∧
  -- Eq. (6): generator real power bounds
  (∀ t g, (grid.generators g).minActive ≤ d.genActive t g ∧
    d.genActive t g ≤ (grid.generators g).maxActive) ∧
  -- Eq. (7): generator reactive power bounds
  (∀ t g, (grid.generators g).minReactive ≤ d.genReactive t g ∧
    d.genReactive t g ≤ (grid.generators g).maxReactive) ∧
  -- Eq. (8): bus voltage magnitude bounds
  (∀ t i, grid.minVoltage i ≤ d.voltage t i ∧ d.voltage t i ≤ grid.maxVoltage i) ∧
  -- Eq. (9): bus voltage angle bounds
  (∀ t i, grid.minAngle i ≤ d.angle t i ∧ d.angle t i ≤ grid.maxAngle i) ∧
  -- Eq. (10): line real power flow limits
  (∀ t i k, -grid.lineActiveLimit i k ≤ acBranchActiveFlow grid d t i k ∧
    acBranchActiveFlow grid d t i k ≤ grid.lineActiveLimit i k) ∧
  -- Eq. (10.1): line reactive power flow limits
  (∀ t i k, -grid.lineReactiveLimit i k ≤ acBranchReactiveFlow grid d t i k ∧
    acBranchReactiveFlow grid d t i k ≤ grid.lineReactiveLimit i k) ∧
  -- Eq. (11): generator ramp-rate limits across consecutive time steps
  (∀ (t : ℕ) (ht : t + 1 < horizon + 1) (g : Fin nG),
    -(grid.generators g).downRamp ≤
        d.genActive ⟨t + 1, ht⟩ g - d.genActive ⟨t, Nat.lt_of_succ_lt ht⟩ g ∧
      d.genActive ⟨t + 1, ht⟩ g - d.genActive ⟨t, Nat.lt_of_succ_lt ht⟩ g ≤
        (grid.generators g).upRamp) ∧
  -- Eq. (12): ESS inter-temporal energy balance
  (∀ s, d.essEnergy ⟨0, Nat.zero_lt_succ horizon⟩ s =
    grid.initialEnergy s -
      (grid.storages s).efficiency * d.essPower ⟨0, Nat.zero_lt_succ horizon⟩ s * grid.timeStep) ∧
  (∀ (t : ℕ) (ht : t + 1 < horizon + 1) (s : Fin nS),
    d.essEnergy ⟨t + 1, ht⟩ s =
      d.essEnergy ⟨t, Nat.lt_of_succ_lt ht⟩ s -
        (grid.storages s).efficiency * d.essPower ⟨t + 1, ht⟩ s * grid.timeStep) ∧
  -- Eq. (13): ESS charging and discharging power bounds
  (∀ t s, -(grid.storages s).maxCharge ≤ d.essPower t s ∧
    d.essPower t s ≤ (grid.storages s).maxDischarge) ∧
  -- Eq. (14): zero net ESS power over the planning horizon
  (∀ s, ∑ t : Fin (horizon + 1), d.essPower t s = 0) ∧
  -- Eq. (15): ESS state-of-charge limits
  (∀ t s, (grid.storages s).minSoc ≤ (grid.storages s).stateOfCharge (d.essEnergy t s) ∧
    (grid.storages s).stateOfCharge (d.essEnergy t s) ≤ (grid.storages s).maxSoc)

/-! ### 3. Energy storage conservation and non-vacuity witness -/

/-- **Cyclic ESS energy conservation**: Equations (12) and (14) imply that the terminal energy
$E_{i,b}^T$ at the end of the horizon equals the initial energy $E_{i,b}^{\mathrm{init}}$. -/
theorem ess_energy_telescope {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (h0 : ∀ s, d.essEnergy ⟨0, Nat.zero_lt_succ horizon⟩ s =
      grid.initialEnergy s -
        (grid.storages s).efficiency * d.essPower ⟨0, Nat.zero_lt_succ horizon⟩ s * grid.timeStep)
    (hstep : ∀ (t : ℕ) (ht : t + 1 < horizon + 1) (s : Fin nS),
      d.essEnergy ⟨t + 1, ht⟩ s =
        d.essEnergy ⟨t, Nat.lt_of_succ_lt ht⟩ s -
          (grid.storages s).efficiency * d.essPower ⟨t + 1, ht⟩ s * grid.timeStep)
    (hsum : ∀ s, ∑ t : Fin (horizon + 1), d.essPower t s = 0) (s : Fin nS) :
    d.essEnergy ⟨horizon, Nat.lt_succ_self horizon⟩ s = grid.initialEnergy s := by
  have hprefix : ∀ (k : ℕ) (hk : k < horizon + 1),
      d.essEnergy ⟨k, hk⟩ s =
        grid.initialEnergy s -
          (grid.storages s).efficiency * grid.timeStep *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (horizon + 1) ↦ j.1 ≤ k), d.essPower j s := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hset : Finset.univ.filter (fun j : Fin (horizon + 1) ↦ j.1 ≤ 0) = {⟨0, hk⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [h0 s, hset, Finset.sum_singleton]
      ring
    | succ m ih =>
      intro hk
      have hm : m < horizon + 1 := Nat.lt_of_succ_lt hk
      have hsplit :
          Finset.univ.filter (fun j : Fin (horizon + 1) ↦ j.1 ≤ m + 1) =
            insert ⟨m + 1, hk⟩
              (Finset.univ.filter (fun j : Fin (horizon + 1) ↦ j.1 ≤ m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem :
          ⟨m + 1, hk⟩ ∉ Finset.univ.filter (fun j : Fin (horizon + 1) ↦ j.1 ≤ m) := by
        simp
      rw [hstep m hk s, ih hm, hsplit, Finset.sum_insert hnotmem]
      ring
  have hall :
      Finset.univ.filter (fun j : Fin (horizon + 1) ↦ j.1 ≤ horizon) = Finset.univ := by
    ext j
    simp [Nat.le_of_lt_succ j.2]
  rw [hprefix horizon (Nat.lt_succ_self horizon), hall, hsum s, mul_zero, sub_zero]

/-- **Intended-domain non-vacuity witness**: a 2-bus, 2-generator, 1-ESS, 2-period AC network
with strictly positive fuel consumption and active ESS charging/discharging admits an
AC-feasible dispatch satisfying all Equations (1)–(15). -/
theorem acFeasible_nonempty_witness :
    ∃ (grid : PowerGrid 2 2 1 1) (d : AcDispatch 2 2 1 1),
      0 < grid.fuelDensity ∧ 0 < grid.timeStep ∧ IsAcFeasible grid d ∧
        0 < fuelConsumption grid d := by
  let gUnit : GeneratorUnit :=
    { basePower := 10, coeffA := -1 / 10, coeffB := 3 / 10, coeffC := 1 / 5,
      minActive := 0, maxActive := 10, minReactive := -5, maxReactive := 5,
      downRamp := 5, upRamp := 5 }
  let sUnit : StorageUnit :=
    { capacity := 10, maxCharge := 5, maxDischarge := 5, efficiency := 1,
      minSoc := 1 / 5, maxSoc := 4 / 5 }
  let grid : PowerGrid 2 2 1 1 :=
    { conductance := fun _ _ ↦ 0,
      susceptance := fun _ _ ↦ 0,
      lineActiveLimit := fun _ _ ↦ 10,
      lineReactiveLimit := fun _ _ ↦ 10,
      minVoltage := fun _ ↦ 9 / 10,
      maxVoltage := fun _ ↦ 11 / 10,
      minAngle := fun _ ↦ -1,
      maxAngle := fun _ ↦ 1,
      generators := fun _ ↦ gUnit,
      genBus := fun i ↦ i,
      storages := fun _ ↦ sUnit,
      essBus := fun _ ↦ 0,
      initialEnergy := fun _ ↦ 5,
      activeLoad := fun t i ↦
        if i = 0 then (if t = 0 then 2 else 4) else 3,
      reactiveLoad := fun _ _ ↦ 0,
      fuelDensity := 1,
      timeStep := 1 }
  let d : AcDispatch 2 2 1 1 :=
    { genActive := fun _ _ ↦ 3,
      genReactive := fun _ _ ↦ 0,
      voltage := fun _ _ ↦ 1,
      angle := fun _ _ ↦ 0,
      essEnergy := fun t _ ↦ if t = 0 then 6 else 5,
      essPower := fun t _ ↦ if t = 0 then -1 else 1 }
  have hcard0 : (Finset.univ.filter (fun g : Fin 2 ↦ g = 0)).card = 1 := by decide
  have hcard1 : (Finset.univ.filter (fun g : Fin 2 ↦ g = 1)).card = 1 := by decide
  refine ⟨grid, d, by norm_num [grid], by norm_num [grid], ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t i
      fin_cases t <;> fin_cases i <;>
        simp [grid, d, acActiveInjection, hcard0, hcard1] <;> norm_num
    · intro t i
      fin_cases t <;> fin_cases i <;>
        simp [grid, d, acReactiveInjection]
    · intro t g
      fin_cases t <;> fin_cases g <;> simp [grid, d, gUnit] <;> norm_num
    · intro t g
      fin_cases t <;> fin_cases g <;> simp [grid, d, gUnit]
    · intro t i
      fin_cases t <;> fin_cases i <;> simp [grid, d] <;> norm_num
    · intro t i
      fin_cases t <;> fin_cases i <;> simp [grid, d]
    · intro t i k
      fin_cases t <;> fin_cases i <;> fin_cases k <;>
        simp [grid, d, acBranchActiveFlow]
    · intro t i k
      fin_cases t <;> fin_cases i <;> fin_cases k <;>
        simp [grid, d, acBranchReactiveFlow]
    · intro t ht g
      have ht0 : t = 0 := by omega
      subst ht0
      fin_cases g <;> simp [grid, d, gUnit]
    · intro s
      fin_cases s
      simp [grid, d]
      norm_num
    · intro t ht s
      have ht0 : t = 0 := by omega
      subst ht0
      fin_cases s
      simp [grid, d]
      norm_num
    · intro t s
      fin_cases t <;> fin_cases s <;> simp [grid, d, sUnit] <;> norm_num
    · intro s
      fin_cases s
      simp [d]
    · intro t s
      fin_cases t <;> fin_cases s <;> simp [grid, d, sUnit] <;> norm_num
  · simp [fuelConsumption, grid, d, gUnit]
    norm_num

end Papers.arxiv_2310_17913
