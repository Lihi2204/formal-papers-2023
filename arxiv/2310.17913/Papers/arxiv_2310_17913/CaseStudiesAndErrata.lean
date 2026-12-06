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

public import PaperLib.Optimization.Fractional.HyperbolicCut
public import Papers.arxiv_2310_17913.NetworkModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Case Studies and Formalization-Note Counterexamples

Formalizes Section 4 (Tables I–II) and compiling discrepancy
counterexamples for Sections 2.1–2.2 of Md Isfakul Anam and Tuyen Vu, *An Advanced Fuel Efficiency
Optimization Model with Fractional Programming* (`arXiv:2310.17913`).

## Main declarations

- `Papers.arxiv_2310_17913.atgGeneratorUnit`: Table I auxiliary gas turbine generator (ATG,
  rated capacity $4.7\text{ MW}$, coefficients $a_i = -0.133$, $b_i = 0.311$, $c_i = 0.174$).
- `Papers.arxiv_2310_17913.mtgGeneratorUnit`: Table I main gas turbine generator (MTG,
  rated capacity $35\text{ MW}$, coefficients $a_i = -0.133$, $b_i = 0.311$, $c_i = 0.204$).
- `Papers.arxiv_2310_17913.atgGeneratorUnit_efficiency_pos`,
  `Papers.arxiv_2310_17913.mtgGeneratorUnit_efficiency_pos`: strict positivity of the ATG and MTG
  efficiency curves across their respective operating intervals $[0, 4.7]$ and $[0, 35]$.
- `Papers.arxiv_2310_17913.mtg_sub_atg_perUnit_efficiency`,
  `Papers.arxiv_2310_17913.atg_higher_efficiency_at_atg_rated_power`: exact $0.030$ per-unit
  efficiency offset and physical crossover at $P = 4.7\text{ MW}$, where
  $\eta_{\mathrm{ATG}}(4.7) = 0.352 > \eta_{\mathrm{MTG}}(4.7)$.
- `Papers.arxiv_2310_17913.mvacStorageUnit`, `Papers.arxiv_2310_17913.ieee30StorageUnit`,
  `Papers.arxiv_2310_17913.ieee118StorageUnit`: Table II energy storage system parameters for the
  notional 12-bus MVAC ship, IEEE 30-bus, and IEEE 118-bus test systems.
- `Papers.arxiv_2310_17913.mvac_four_gen_dispatch_feasible`: feasible 4-generator (2 ATG + 2 MTG)
  and ESS dispatch witness with exact rational fuel consumption.
- `Papers.arxiv_2310_17913.erratum_eq18_product_vs_ratio`,
  `Papers.arxiv_2310_17913.erratum_eq18_zero_numerator_unattained`,
  `Papers.arxiv_2310_17913.erratum_eq5_reactive_sign_mismatch`: compiling counterexamples
  documenting source discrepancies in Equations (18)–(19) and Equation (5).

## Source correspondence

Corresponds to `main.tex` Section 4, Table I, and Table II, together with Sections 2.1–2.2.

## Formalization notes

1. In Equations (18)–(19), the second quadratic auxiliary term is written
   $\beta_i (B_i(x))^2$ (and $\beta_i \eta_{i,g}^2$) rather than $\beta_i / (B_i(x))^2$, which
   infimizes to the product $A_i(x) B_i(x)$ rather than the ratio $A_i(x) / B_i(x)$
   (`erratum_eq18_product_vs_ratio`).
2. In Equation (18), $A_i(x) \ge 0$ is permitted alongside $(\zeta, \beta) > 0$,
   $\zeta_i \beta_i \ge 1$, so when $A_i(x) = 0$ and $B_i(x) > 0$ the infimum $0$ is never
   attained on $(0, \infty)^2$ (`erratum_eq18_zero_numerator_unattained`).
3. In Equation (5), the reactive injection is printed with
   $+ B_{ik} \cos \theta_{ik}$ instead of $- B_{ik} \cos \theta_{ik}$, contradicting Equation (23)
   (`erratum_eq5_reactive_sign_mismatch`).
-/

public section

namespace Papers.arxiv_2310_17913

open PaperLib

/-! ### 1. Table I generator specifications and efficiency crossover (Section 4.1) -/

/-- **Table I**: Auxiliary Gas Turbine Generator (ATG) unit for the
notional 12-bus MVAC ship system (`basePower = 4.7` MW, $a_i = -0.133$, $b_i = 0.311$,
$c_i = 0.174$). -/
@[expose] noncomputable def atgGeneratorUnit : GeneratorUnit where
  basePower := 47 / 10
  coeffA := -133 / 1000
  coeffB := 311 / 1000
  coeffC := 174 / 1000
  minActive := 0
  maxActive := 47 / 10
  minReactive := -3
  maxReactive := 3
  downRamp := 47 / 10
  upRamp := 47 / 10

/-- **Table I**: Main Gas Turbine Generator (MTG) unit for the
notional 12-bus MVAC ship system (`basePower = 35` MW, $a_i = -0.133$, $b_i = 0.311$,
$c_i = 0.204$). -/
@[expose] noncomputable def mtgGeneratorUnit : GeneratorUnit where
  basePower := 35
  coeffA := -133 / 1000
  coeffB := 311 / 1000
  coeffC := 204 / 1000
  minActive := 0
  maxActive := 35
  minReactive := -20
  maxReactive := 20
  downRamp := 35
  upRamp := 35

/-- Per-unit efficiency polynomial of `atgGeneratorUnit` evaluated at `u * (47 / 10)`. -/
theorem atgGeneratorUnit_efficiency_at_perUnit (u : ℝ) :
    atgGeneratorUnit.efficiency (u * (47 / 10)) =
      (-133 / 1000) * u ^ 2 + (311 / 1000) * u + (174 / 1000) := by
  simp only [GeneratorUnit.efficiency_apply, atgGeneratorUnit]
  have hdiv : u * (47 / 10) / (47 / 10) = u := by norm_num
  rw [hdiv]

/-- Per-unit efficiency polynomial of `mtgGeneratorUnit` evaluated at `u * 35`. -/
theorem mtgGeneratorUnit_efficiency_at_perUnit (u : ℝ) :
    mtgGeneratorUnit.efficiency (u * 35) =
      (-133 / 1000) * u ^ 2 + (311 / 1000) * u + (204 / 1000) := by
  simp only [GeneratorUnit.efficiency_apply, mtgGeneratorUnit]
  have hdiv : u * 35 / 35 = u := by norm_num
  rw [hdiv]

/-- Strict positivity of `atgGeneratorUnit.efficiency` on its entire active operating interval
$[0, 4.7]$ MW. -/
theorem atgGeneratorUnit_efficiency_pos {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (47 / 10)) :
    0 < atgGeneratorUnit.efficiency p := by
  rcases hp with ⟨hp0, hp1⟩
  have heq : p = (p / (47 / 10)) * (47 / 10) := by norm_num
  rw [heq, atgGeneratorUnit_efficiency_at_perUnit]
  set u := p / (47 / 10)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  nlinarith

/-- Strict positivity of `mtgGeneratorUnit.efficiency` on its entire active operating interval
$[0, 35]$ MW. -/
theorem mtgGeneratorUnit_efficiency_pos {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 35) :
    0 < mtgGeneratorUnit.efficiency p := by
  rcases hp with ⟨hp0, hp1⟩
  have heq : p = (p / 35) * 35 := by norm_num
  rw [heq, mtgGeneratorUnit_efficiency_at_perUnit]
  set u := p / 35
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  nlinarith

/-- At identical per-unit loading $u$, `mtgGeneratorUnit` exceeds `atgGeneratorUnit` in efficiency
by a constant $0.030$ ($3 / 100$). -/
theorem mtg_sub_atg_perUnit_efficiency (u : ℝ) :
    mtgGeneratorUnit.efficiency (u * 35) -
      atgGeneratorUnit.efficiency (u * (47 / 10)) = 3 / 100 := by
  rw [mtgGeneratorUnit_efficiency_at_perUnit, atgGeneratorUnit_efficiency_at_perUnit]
  ring

/-- Exact full-load efficiency of `atgGeneratorUnit` at $P = 4.7\text{ MW}$:
$\eta_{\mathrm{ATG}}(4.7) = 0.352$ ($352 / 1000$). -/
theorem atgGeneratorUnit_efficiency_at_rated :
    atgGeneratorUnit.efficiency (47 / 10) = 352 / 1000 := by
  simp only [GeneratorUnit.efficiency_apply, atgGeneratorUnit]
  norm_num

/-- **Physical dispatch crossover (Section 4.1)**: at equal physical active power
$P = 4.7\text{ MW}$ (full ATG load vs. $13.4\%$ MTG load), `atgGeneratorUnit` achieves strictly
higher efficiency ($0.352 > 0.24336\dots$) and lower fuel-rate ratio $P / \eta(P)$ than
`mtgGeneratorUnit`. -/
theorem atg_higher_efficiency_at_atg_rated_power :
    mtgGeneratorUnit.efficiency (47 / 10) < atgGeneratorUnit.efficiency (47 / 10) ∧
      atgGeneratorUnit.fuelRateRatio (47 / 10) < mtgGeneratorUnit.fuelRateRatio (47 / 10) := by
  have hatg : atgGeneratorUnit.efficiency (47 / 10) = 352 / 1000 :=
    atgGeneratorUnit_efficiency_at_rated
  have hmtg : mtgGeneratorUnit.efficiency (47 / 10) = 29812153 / 122500000 := by
    simp only [GeneratorUnit.efficiency_apply, mtgGeneratorUnit]
    norm_num
  refine ⟨by rw [hatg, hmtg]; norm_num, ?_⟩
  simp only [GeneratorUnit.fuelRateRatio_apply, hatg, hmtg]
  norm_num

/-! ### 2. Table II ESS specifications and 4-generator MVAC feasibility witness -/

/-- **Table II**: Energy storage unit for the notional 12-bus MVAC ship
system (capacity $2.2\text{ MWh}$, charge/discharge limit $10\text{ MW}$, minimum SOC $20\%$). -/
@[expose] noncomputable def mvacStorageUnit : StorageUnit where
  capacity := 22 / 10
  maxCharge := 10
  maxDischarge := 10
  efficiency := 1
  minSoc := 1 / 5
  maxSoc := 1

/-- **Table II**: Energy storage unit for the modified IEEE 30-bus
system (capacity $15\text{ MWh}$, charge/discharge limit $5\text{ MW}$, minimum SOC $20\%$). -/
@[expose] noncomputable def ieee30StorageUnit : StorageUnit where
  capacity := 15
  maxCharge := 5
  maxDischarge := 5
  efficiency := 1
  minSoc := 1 / 5
  maxSoc := 1

/-- **Table II**: Energy storage unit for the modified IEEE 118-bus
system (capacity $15\text{ MWh}$, charge/discharge limit $5\text{ MW}$, minimum SOC $20\%$). -/
@[expose] noncomputable def ieee118StorageUnit : StorageUnit where
  capacity := 15
  maxCharge := 5
  maxDischarge := 5
  efficiency := 1
  minSoc := 1 / 5
  maxSoc := 1

/-- Concrete 4-bus, 4-generator (2 ATG + 2 MTG), 1-ESS, 2-period MVAC test network constructed
from Table I (`atgGeneratorUnit`, `mtgGeneratorUnit`) and Table II (`mvacStorageUnit`). -/
@[expose] noncomputable def mvacFourGenGrid : PowerGrid 4 4 1 1 where
  conductance := fun _ _ ↦ 0
  susceptance := fun _ _ ↦ 0
  lineActiveLimit := fun _ _ ↦ 20
  lineReactiveLimit := fun _ _ ↦ 20
  minVoltage := fun _ ↦ 9 / 10
  maxVoltage := fun _ ↦ 11 / 10
  minAngle := fun _ ↦ -1
  maxAngle := fun _ ↦ 1
  generators := ![atgGeneratorUnit, atgGeneratorUnit, mtgGeneratorUnit, mtgGeneratorUnit]
  genBus := fun i ↦ i
  storages := fun _ ↦ mvacStorageUnit
  essBus := fun _ ↦ 0
  initialEnergy := fun _ ↦ 11 / 10
  activeLoad := fun t i ↦
    if i = 0 then (if t = 0 then 21 / 5 else 26 / 5)
    else if i = 1 then 47 / 10
    else 7
  reactiveLoad := fun _ _ ↦ 0
  fuelDensity := 1
  timeStep := 1

/-- Concrete 2-period dispatch on `mvacFourGenGrid` scheduling both ATGs at full capacity
$4.7\text{ MW}$, both MTGs at $7\text{ MW}$, and cycling `mvacStorageUnit` ($-0.5\text{ MW}$
charging at $t = 0$, $+0.5\text{ MW}$ discharging at $t = 1$). -/
@[expose] noncomputable def mvacFourGenDispatch : AcDispatch 4 4 1 1 where
  genActive := fun _ g ↦ if g.1 < 2 then 47 / 10 else 7
  genReactive := fun _ _ ↦ 0
  voltage := fun _ _ ↦ 1
  angle := fun _ _ ↦ 0
  essEnergy := fun t _ ↦ if t = 0 then 8 / 5 else 11 / 10
  essPower := fun t _ ↦ if t = 0 then -(1 / 2) else 1 / 2

private lemma acActiveInjection_eq {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) :
    acActiveInjection grid d t i =
      ∑ k : Fin nB, d.voltage t i * d.voltage t k *
        (grid.conductance i k * Real.cos (d.angle t i - d.angle t k) +
          grid.susceptance i k * Real.sin (d.angle t i - d.angle t k)) := rfl

private lemma acReactiveInjection_eq {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) :
    acReactiveInjection grid d t i =
      ∑ k : Fin nB, d.voltage t i * d.voltage t k *
        (grid.conductance i k * Real.sin (d.angle t i - d.angle t k) -
          grid.susceptance i k * Real.cos (d.angle t i - d.angle t k)) := rfl

private lemma acBranchActiveFlow_eq {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i k : Fin nB) :
    acBranchActiveFlow grid d t i k =
      (d.voltage t i) ^ 2 * grid.conductance i k -
        d.voltage t i * d.voltage t k *
          (grid.conductance i k * Real.cos (d.angle t i - d.angle t k) +
            grid.susceptance i k * Real.sin (d.angle t i - d.angle t k)) := rfl

private lemma acBranchReactiveFlow_eq {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i k : Fin nB) :
    acBranchReactiveFlow grid d t i k =
      -(d.voltage t i) ^ 2 * grid.susceptance i k +
        d.voltage t i * d.voltage t k *
          (grid.susceptance i k * Real.cos (d.angle t i - d.angle t k) -
            grid.conductance i k * Real.sin (d.angle t i - d.angle t k)) := rfl

/-- **Section 4.1 4-generator MVAC feasibility and fuel witness**: `mvacFourGenDispatch` satisfies
all AC-OPF and ESS constraints (`IsAcFeasible`) on `mvacFourGenGrid` (incorporating 2 ATGs, 2 MTGs,
and `mvacStorageUnit`) and attains exact total fuel consumption `11531675 / 71742`. -/
theorem mvac_four_gen_dispatch_feasible :
    ∃ (grid : PowerGrid 4 4 1 1) (d : AcDispatch 4 4 1 1),
      grid.generators 0 = atgGeneratorUnit ∧
      grid.generators 1 = atgGeneratorUnit ∧
      grid.generators 2 = mtgGeneratorUnit ∧
      grid.generators 3 = mtgGeneratorUnit ∧
      grid.storages 0 = mvacStorageUnit ∧
      IsAcFeasible grid d ∧
      fuelConsumption grid d = 11531675 / 71742 := by
  refine ⟨mvacFourGenGrid, mvacFourGenDispatch, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t i
      rw [acActiveInjection_eq]
      fin_cases t <;> fin_cases i <;>
        simp [mvacFourGenGrid, mvacFourGenDispatch, Finset.sum_filter] <;>
        norm_num
    · intro t i
      rw [acReactiveInjection_eq]
      fin_cases t <;> fin_cases i <;>
        simp [mvacFourGenGrid, mvacFourGenDispatch]
    · intro t g
      fin_cases t <;> fin_cases g <;>
        simp [mvacFourGenGrid, mvacFourGenDispatch, atgGeneratorUnit, mtgGeneratorUnit] <;>
        norm_num
    · intro t g
      fin_cases t <;> fin_cases g <;>
        simp [mvacFourGenGrid, mvacFourGenDispatch, atgGeneratorUnit, mtgGeneratorUnit]
    · intro t i
      fin_cases t <;> fin_cases i <;>
        simp [mvacFourGenGrid, mvacFourGenDispatch] <;> norm_num
    · intro t i
      fin_cases t <;> fin_cases i <;>
        simp [mvacFourGenGrid, mvacFourGenDispatch]
    · intro t i k
      rw [acBranchActiveFlow_eq]
      fin_cases t <;> fin_cases i <;> fin_cases k <;>
        simp [mvacFourGenGrid, mvacFourGenDispatch]
    · intro t i k
      rw [acBranchReactiveFlow_eq]
      fin_cases t <;> fin_cases i <;> fin_cases k <;>
        simp [mvacFourGenGrid, mvacFourGenDispatch]
    · intro t ht g
      have ht0 : t = 0 := by omega
      subst ht0
      fin_cases g <;>
        simp [mvacFourGenGrid, mvacFourGenDispatch, atgGeneratorUnit, mtgGeneratorUnit] <;>
        norm_num
    · intro s
      fin_cases s
      simp [mvacFourGenGrid, mvacFourGenDispatch, mvacStorageUnit]
      norm_num
    · intro t ht s
      have ht0 : t = 0 := by omega
      subst ht0
      fin_cases s
      simp [mvacFourGenGrid, mvacFourGenDispatch, mvacStorageUnit]
      norm_num
    · intro t s
      fin_cases t <;> fin_cases s <;>
        simp [mvacFourGenGrid, mvacFourGenDispatch, mvacStorageUnit] <;> norm_num
    · intro s
      fin_cases s
      simp [mvacFourGenDispatch]
    · intro t s
      fin_cases t <;> fin_cases s <;>
        simp [mvacFourGenGrid, mvacFourGenDispatch, mvacStorageUnit] <;> norm_num
  · rw [fuelConsumption_def]
    simp [mvacFourGenGrid, mvacFourGenDispatch, Fin.sum_univ_four,
      GeneratorUnit.fuelRateRatio_apply, GeneratorUnit.efficiency_apply,
      atgGeneratorUnit, mtgGeneratorUnit]
    norm_num

/-! ### 3. Compiling source-errata counterexamples (Sections 2.1–2.2) -/

/-- **Erratum 1 counterexample (Equations (18)–(19))**: evaluating the uninverted quadratic
auxiliary objective $\frac{1}{2}(\zeta A^2 + \beta B^2)$ at its hyperbolic minimizer
$(\zeta^*, \beta^*) = (B / A, A / B)$ yields the product $A \cdot B$ rather than the ratio
$A / B$. Specifically:
1. For $A \equiv 1$ and $B \equiv 2$, `hyperbolicAuxTerm` at `(optAuxZeta, optAuxBeta)` equals `2`
   whereas $A / B = 1 / 2$;
2. For `atgGeneratorUnit` at $P = 4.7\text{ MW}$ with $\eta = \eta_{\mathrm{ATG}}(4.7)$,
   $\frac{1}{2}(\zeta P^2 + \beta \eta^2)$ at $(\zeta, \beta) = (\eta / P, P / \eta)$ equals
   $P \cdot \eta = 1034 / 625 \ne 1175 / 88 = P / \eta$. -/
theorem erratum_eq18_product_vs_ratio :
    let A : Unit → Fin 1 → ℝ := fun _ _ ↦ 1
    let B : Unit → Fin 1 → ℝ := fun _ _ ↦ 2
    Optimization.hyperbolicAuxTerm (A () 0) (B () 0)
        (Optimization.optAuxZeta (A () 0) (B () 0))
        (Optimization.optAuxBeta (A () 0) (B () 0)) = 2 ∧
      A () 0 / B () 0 = 1 / 2 ∧
      (2 : ℝ) ≠ 1 / 2 ∧
      let P : ℝ := 47 / 10
      let η : ℝ := atgGeneratorUnit.efficiency P
      Optimization.hyperbolicAuxTerm P η
          (Optimization.optAuxZeta P η) (Optimization.optAuxBeta P η) = P * η ∧
        P * η ≠ atgGeneratorUnit.fuelRateRatio P := by
  dsimp only
  have hatg : atgGeneratorUnit.efficiency (47 / 10) = 352 / 1000 :=
    atgGeneratorUnit_efficiency_at_rated
  refine ⟨?_, by norm_num, by norm_num, ?_, ?_⟩
  · simp [Optimization.hyperbolicAuxTerm_apply, Optimization.optAuxZeta_apply,
      Optimization.optAuxBeta_apply]
    norm_num
  · rw [hatg]
    simp [Optimization.hyperbolicAuxTerm_apply, Optimization.optAuxZeta_apply,
      Optimization.optAuxBeta_apply]
    norm_num
  · rw [GeneratorUnit.fuelRateRatio_apply, hatg]
    norm_num

/-- **Erratum 2 counterexample (Equation (18) boundary attainment)**: when $A = 0$ and $B = 1$
(satisfying $A \ge 0$ convex and $B > 0$ concave), every strictly positive pair $(\zeta, \beta)$
with $1 \le \zeta \beta$ yields `0 < Optimization.hyperbolicAuxTerm 0 1 ζ β`, so the infimum
$0 = 0 / 1$ is never attained on $(0, \infty)^2$. -/
theorem erratum_eq18_zero_numerator_unattained :
    ∀ {ζ β : ℝ}, 0 < ζ → 0 < β → 1 ≤ ζ * β →
      0 < Optimization.hyperbolicAuxTerm 0 1 ζ β := by
  intro ζ β _ hβ _
  simp only [Optimization.hyperbolicAuxTerm_apply]
  linarith

/-- Raw reactive power injection expression as written in Equation (5) with
$+ B_{ik} \cos(\theta_i - \theta_k)$. -/
@[expose] noncomputable def sourceEq5ReactiveInjection {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) : ℝ :=
  ∑ k : Fin nB, d.voltage t i * d.voltage t k *
    (grid.conductance i k * Real.sin (d.angle t i - d.angle t k) +
      grid.susceptance i k * Real.cos (d.angle t i - d.angle t k))

lemma sourceEq5ReactiveInjection_def {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon) :
    sourceEq5ReactiveInjection grid d = fun t i ↦
      ∑ k : Fin nB, d.voltage t i * d.voltage t k *
        (grid.conductance i k * Real.sin (d.angle t i - d.angle t k) +
          grid.susceptance i k * Real.cos (d.angle t i - d.angle t k)) := rfl

@[simp, grind =]
lemma sourceEq5ReactiveInjection_apply {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (t : Fin (horizon + 1)) (i : Fin nB) :
    sourceEq5ReactiveInjection grid d t i =
      ∑ k : Fin nB, d.voltage t i * d.voltage t k *
        (grid.conductance i k * Real.sin (d.angle t i - d.angle t k) +
          grid.susceptance i k * Real.cos (d.angle t i - d.angle t k)) := rfl

/-- **Erratum 3 counterexample (Equation (5) vs. Equation (23) reactive sign)**: on a 2-bus
network with $V_0 = V_1 = 1$, $\theta_0 = \theta_1 = 0$, $G = 0$, and $B_{0,1} = 1$, the source's
Equation (5) expression evaluates to `1`, whereas `acReactiveInjection` (consistent with Equation
(23) at $W_{R,01} = V_0 V_1 \cos(\theta_0 - \theta_1) = 1$, $W_{I,01} = 0$) evaluates to `-1`. -/
theorem erratum_eq5_reactive_sign_mismatch :
    ∃ (grid : PowerGrid 2 0 0 0) (d : AcDispatch 2 0 0 0),
      d.voltage 0 0 = 1 ∧ d.voltage 0 1 = 1 ∧
      d.angle 0 0 = 0 ∧ d.angle 0 1 = 0 ∧
      grid.conductance = (fun _ _ ↦ 0) ∧
      grid.susceptance 0 1 = 1 ∧
      sourceEq5ReactiveInjection grid d 0 0 = 1 ∧
      acReactiveInjection grid d 0 0 = -1 ∧
      sourceEq5ReactiveInjection grid d 0 0 ≠ acReactiveInjection grid d 0 0 := by
  let grid : PowerGrid 2 0 0 0 :=
    { conductance := fun _ _ ↦ 0,
      susceptance := fun i k ↦ if i = 0 ∧ k = 1 then 1 else 0,
      lineActiveLimit := fun _ _ ↦ 10,
      lineReactiveLimit := fun _ _ ↦ 10,
      minVoltage := fun _ ↦ 9 / 10,
      maxVoltage := fun _ ↦ 11 / 10,
      minAngle := fun _ ↦ -1,
      maxAngle := fun _ ↦ 1,
      generators := fun i ↦ Fin.elim0 i,
      genBus := fun i ↦ Fin.elim0 i,
      storages := fun i ↦ Fin.elim0 i,
      essBus := fun i ↦ Fin.elim0 i,
      initialEnergy := fun i ↦ Fin.elim0 i,
      activeLoad := fun _ _ ↦ 0,
      reactiveLoad := fun _ _ ↦ 0,
      fuelDensity := 1,
      timeStep := 1 }
  let d : AcDispatch 2 0 0 0 :=
    { genActive := fun _ i ↦ Fin.elim0 i,
      genReactive := fun _ i ↦ Fin.elim0 i,
      voltage := fun _ _ ↦ 1,
      angle := fun _ _ ↦ 0,
      essEnergy := fun _ i ↦ Fin.elim0 i,
      essPower := fun _ i ↦ Fin.elim0 i }
  refine ⟨grid, d, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [sourceEq5ReactiveInjection, grid, d]
  · rw [acReactiveInjection_eq]
    simp [grid, d]
  · rw [acReactiveInjection_eq]
    simp [sourceEq5ReactiveInjection, grid, d]
    norm_num

end Papers.arxiv_2310_17913
