module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Janus, Bogumil Ulanicki, and
   Kegong Diao, "Optimal Scheduling of Variable Speed Pumps using Mixed Integer Linear
   Programming - Towards an Automated Approach", arXiv:2309.04715 (v1),
   https://arxiv.org/abs/2309.04715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_04715.PowerAndPipeLinearization
public import Papers.arxiv_2309_04715.PumpCharacteristicLinearization

import CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin

/-!
# Complete MILP Assembly, Symmetry Breaking, Tank Bounds, and Global Optimum Attainment

This module formalizes Section 2.3 (`milp_scheduling_manuscript.tex:584–686`) of Janus,
Ulanicki, and Diao (`arXiv:2309.04715v1`), assembling the complete mixed-integer linear program
for optimal variable-speed pump (VSP) scheduling:
1. Total pumping electricity cost objective (`totalPumpingCost`);
2. Equal-pump group symmetry-breaking constraints (`IsPumpGroupSymmetryBroken`), exact search-space
   cardinality reduction from `2 ^ m` to `m + 1`, and global optimality preservation under station
   unit permutations;
3. Tank head box bounds (`IsTankHeadBounded`) and terminal
   tank level enforcement (`IsFinalTankLevelEnforced`);
4. Exact constraint-count formulas for Table 1 (`table1EqualityCount`) and Table 2
(`table2InequalityCount`);
5. Coupled network MILP feasibility (`WaterNetworkMILPConfig`, `WaterNetworkMILPState`,
   `WaterNetworkMILPConfig.IsFeasible`), global minimum attainment without artificial
   connection-head box bounds (`WaterNetworkMILPConfig.exists_isMinOn`), and a joint non-vacuity
   witness.

## Main declarations

- **Objective and station symmetry breaking**:
  `totalPumpingCost`, `totalPumpingCost_nonneg`, `totalPumpingCost_le_of_le`,
  `IsPumpGroupSymmetryBroken`, `isPumpGroupSymmetryBroken_iff_forall_nonDecr`,
  `card_stationBinaryStates_eq_two_pow`, `card_stationSymmBrokenStates_eq_succ`,
  `card_stationSymmBrokenStates_lt`, `exists_isPumpGroupSymmetryBroken_optimal`.
- **Tank bounds and Table 1–2 constraint counts**:
  `IsTankHeadBounded`, `IsFinalTankLevelEnforced`, `isFinalTankLevelEnforced_iff_inflow_le`,
  `table1EqualityCount`, `table2InequalityCount`.
- **Complete network MILP assembly & global optimum**:
  `WaterNetworkMILPConfig`, `WaterNetworkMILPState`, `WaterNetworkMILPConfig.objective`,
  `WaterNetworkMILPConfig.IsFeasible`, `WaterNetworkMILPConfig.exists_isMinOn`,
  `waterNetworkMILP_oneTank_witness`.

## Source correspondence

Corresponds to `milp_scheduling_manuscript.tex`
(`arXiv:2309.04715v1`):
- Subsection 2.3.1 (`Objective`, Eq. (31), line 593).
- Subsection 2.3.2 (`Symmetry Breaking` & `Enforcing tank levels`, lines 604–627, Eqs. (32)–(33)).
- Tables 1 and 2 (lines 628–672).
- Subsection 2.3.3 (`Lower and upper bounds on decision variables`, lines 673–686, Eqs. (34)–(35)).

## Formalization Notes

See `README.md` (`## Formalization Notes`) for the terminal tank-level inequality direction in
Eq. (33) (`milp_scheduling_manuscript.tex:622–625`) and the Fourier–Motzkin projection used in
`WaterNetworkMILPConfig.exists_isMinOn`.
-/

public section

open Matrix

namespace Papers.arxiv_2309_04715

/-! ### 1. Total Pumping Cost Objective -/

section Objective

/-- Total electricity pumping cost `TC = ∑_{k} ∑_{j ∈ E_pump} P_j(k) * T(k) * Δt` across a
`K`-step horizon (Eq. (31), line 593). -/
@[expose] def totalPumpingCost {K : ℕ} {E_pump : Type*} [Fintype E_pump]
    (tariff : Fin K → ℝ) (dt : ℝ) (power : Fin K → E_pump → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ j : E_pump, power k j * tariff k * dt

lemma totalPumpingCost_def {K : ℕ} {E_pump : Type*} [Fintype E_pump]
    (tariff : Fin K → ℝ) (dt : ℝ) (power : Fin K → E_pump → ℝ) :
    totalPumpingCost tariff dt power =
      ∑ k : Fin K, ∑ j : E_pump, power k j * tariff k * dt := rfl

@[simp, grind =]
lemma totalPumpingCost_apply {K : ℕ} {E_pump : Type*} [Fintype E_pump]
    (tariff : Fin K → ℝ) (dt : ℝ) (power : Fin K → E_pump → ℝ) :
    totalPumpingCost tariff dt power =
      ∑ k : Fin K, ∑ j : E_pump, power k j * tariff k * dt := rfl

/-- When `0 ≤ dt`, `0 ≤ tariff k`, and `0 ≤ power k j` for all `k` and `j`, `totalPumpingCost` is
nonnegative. -/
theorem totalPumpingCost_nonneg {K : ℕ} {E_pump : Type*} [Fintype E_pump]
    {tariff : Fin K → ℝ} {dt : ℝ} {power : Fin K → E_pump → ℝ}
    (hdt : 0 ≤ dt) (htariff : ∀ k : Fin K, 0 ≤ tariff k)
    (hpower : ∀ (k : Fin K) (j : E_pump), 0 ≤ power k j) :
    0 ≤ totalPumpingCost tariff dt power := by
  rw [totalPumpingCost_apply]
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hpower k j) (htariff k)) hdt

/-- Pointwise comparison of pump power schedules yields monotonicity of `totalPumpingCost` when
`0 ≤ dt` and `0 ≤ tariff k`. -/
theorem totalPumpingCost_le_of_le {K : ℕ} {E_pump : Type*} [Fintype E_pump]
    {tariff : Fin K → ℝ} {dt : ℝ} {power₁ power₂ : Fin K → E_pump → ℝ}
    (hdt : 0 ≤ dt) (htariff : ∀ k : Fin K, 0 ≤ tariff k)
    (hle : ∀ (k : Fin K) (j : E_pump), power₁ k j ≤ power₂ k j) :
    totalPumpingCost tariff dt power₁ ≤ totalPumpingCost tariff dt power₂ := by
  simp only [totalPumpingCost_apply]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hle k j) (htariff k)) hdt

end Objective

/-! ### 2. Equal-Pump Group Symmetry Breaking -/

section SymmetryBreaking

/-- Adjacent-pump priority symmetry-breaking constraint for a group of `m` identical parallel pumps
across `K` time steps (Eq. (32), line 616):
`-n_{j+1}(k) + n_j(k) ≤ 0` for all `k : Fin K` and `j : Fin (m - 1)`. -/
@[expose] def IsPumpGroupSymmetryBroken {K m : ℕ} (n : Fin K → Fin m → ℝ) : Prop :=
  ∀ (k : Fin K) (j : Fin (m - 1)),
    -n k ⟨j.val + 1, by omega⟩ + n k ⟨j.val, by omega⟩ ≤ 0

lemma isPumpGroupSymmetryBroken_def {K m : ℕ} (n : Fin K → Fin m → ℝ) :
    IsPumpGroupSymmetryBroken n =
      (∀ (k : Fin K) (j : Fin (m - 1)),
        -n k ⟨j.val + 1, by omega⟩ + n k ⟨j.val, by omega⟩ ≤ 0) := rfl

@[simp, grind =]
lemma isPumpGroupSymmetryBroken_iff {K m : ℕ} {n : Fin K → Fin m → ℝ} :
    IsPumpGroupSymmetryBroken n ↔
      ∀ (k : Fin K) (j : Fin (m - 1)),
        -n k ⟨j.val + 1, by omega⟩ + n k ⟨j.val, by omega⟩ ≤ 0 := Iff.rfl

/-- For binary pump status vectors `n : Fin K → Fin m → ℝ`, `IsPumpGroupSymmetryBroken n` holds if
and only if `n k` is a monotone non-decreasing binary chain (`Optimization.IsNonDecrBinaryChain`)
at every time step `k : Fin K`. -/
theorem isPumpGroupSymmetryBroken_iff_forall_nonDecr {K m : ℕ} {n : Fin K → Fin m → ℝ}
    (hbin : ∀ k : Fin K, Optimization.IsBinaryVec (n k)) :
    IsPumpGroupSymmetryBroken n ↔
      ∀ k : Fin K, Optimization.IsNonDecrBinaryChain (n k) := by
  rw [isPumpGroupSymmetryBroken_iff]
  refine ⟨fun h k ↦ Optimization.isNonDecrBinaryChain_iff_succ.mpr ⟨hbin k, h k⟩,
    fun h k ↦ (Optimization.isNonDecrBinaryChain_iff_succ.mp (h k)).2⟩

/-- Total number of unrestricted binary ON/OFF combinations for a station of `m` pumps at a single
time step is `2 ^ m` (line 618). -/
theorem card_stationBinaryStates_eq_two_pow (m : ℕ) :
    (Optimization.binaryVecFinset m).card = 2 ^ m :=
  Optimization.card_binaryVecFinset m

/-- Adding the symmetry-breaking inequalities `-n_{j+1}(k) + n_j(k) ≤ 0` reduces the single-step
discrete state space for a station of `m` identical pumps to `m + 1` states (line 618). -/
theorem card_stationSymmBrokenStates_eq_succ (m : ℕ) :
    (Optimization.nonDecrBinaryFinset m).card = m + 1 :=
  Optimization.card_nonDecrBinaryFinset m

/-- For every multi-pump station (`2 ≤ m`), `m + 1 < 2 ^ m`. -/
theorem card_stationSymmBrokenStates_lt {m : ℕ} (hm : 2 ≤ m) :
    (Optimization.nonDecrBinaryFinset m).card < (Optimization.binaryVecFinset m).card :=
  Optimization.card_nonDecrBinaryFinset_lt_binaryVecFinset hm

/-- **Global optimality preservation under station symmetry breaking.** For any time step `k`
where a feasible set `Feas` and objective `obj` over per-pump state tuples `u : Fin m → α` are
invariant under permutations of the `m` interchangeable pumps (`Optimization.IsClassPermInvariant`),
every optimal solution can be permuted into one whose binary statuses satisfy
`Optimization.IsNonDecrBinaryChain` while preserving feasibility and the global minimum. -/
theorem exists_isPumpGroupSymmetryBroken_optimal {m : ℕ} {α : Type*}
    {Feas : (Fin m → α) → Prop} {obj : (Fin m → α) → ℝ}
    (hInv : Optimization.IsClassPermInvariant (fun _ : Fin m ↦ ()) Feas obj)
    (statusOf : α → ℝ) {u : Fin m → α} (hu : Feas u)
    (hbin : Optimization.IsBinaryVec (statusOf ∘ u))
    (hMin : IsMinOn obj {v | Feas v} u) :
    ∃ π : Equiv.Perm (Fin m), Feas (u ∘ π) ∧
      Optimization.IsNonDecrBinaryChain (statusOf ∘ (u ∘ π)) ∧
      obj (u ∘ π) = obj u ∧
      IsMinOn obj {v | Feas v ∧ Optimization.IsNonDecrBinaryChain (statusOf ∘ v)} (u ∘ π) := by
  obtain ⟨π, hFeas, hChain, hObj, _, hMinSB⟩ :=
    Optimization.isMinOn_isNonDecrBinaryChain_comp_of_permInvariant hInv statusOf hu hbin hMin
  exact ⟨π, hFeas, hChain, hObj, hMinSB⟩

end SymmetryBreaking

/-! ### 3. Tank Level Bounds, Final Tank Enforcement, and Table 1–2 Counts -/

section TankBoundsAndCounts

/-- Tank head box-bound constraints `h_{t,min}^j(k) ≤ h_t^j(k) ≤ h_{t,max}^j(k)` across all time
steps `k : Fin K` and tanks `j : V_tank` (`milp_scheduling_manuscript.tex:679`, Eq. (34)). -/
@[expose] def IsTankHeadBounded {K : ℕ} {V_tank : Type*}
    (hMin hMax hTank : Fin K → V_tank → ℝ) : Prop :=
  ∀ (k : Fin K) (j : V_tank), hMin k j ≤ hTank k j ∧ hTank k j ≤ hMax k j

lemma isTankHeadBounded_def {K : ℕ} {V_tank : Type*}
    (hMin hMax hTank : Fin K → V_tank → ℝ) :
    IsTankHeadBounded hMin hMax hTank =
      (∀ (k : Fin K) (j : V_tank), hMin k j ≤ hTank k j ∧ hTank k j ≤ hMax k j) := rfl

@[simp, grind =]
lemma isTankHeadBounded_iff {K : ℕ} {V_tank : Type*}
    {hMin hMax hTank : Fin K → V_tank → ℝ} :
    IsTankHeadBounded hMin hMax hTank ↔
      ∀ (k : Fin K) (j : V_tank), hMin k j ≤ hTank k j ∧ hTank k j ≤ hMax k j := Iff.rfl

/-- Terminal-minus-initial tank level enforcement constraint
`h_{t,j}(K - 1) - h_{t,j}(0) ≤ δ_{h_{t,j}}` (Eq. (33), `milp_scheduling_manuscript.tex:625`). -/
@[expose] def IsFinalTankLevelEnforced {K : ℕ} {V_tank : Type*} (hK : 0 < K)
    (delta : V_tank → ℝ) (hTank : Fin K → V_tank → ℝ) : Prop :=
  ∀ j : V_tank, hTank ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ j - hTank ⟨0, hK⟩ j ≤ delta j

lemma isFinalTankLevelEnforced_def {K : ℕ} {V_tank : Type*} (hK : 0 < K)
    (delta : V_tank → ℝ) (hTank : Fin K → V_tank → ℝ) :
    IsFinalTankLevelEnforced hK delta hTank =
      (∀ j : V_tank, hTank ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ j - hTank ⟨0, hK⟩ j ≤ delta j) := rfl

@[simp, grind =]
lemma isFinalTankLevelEnforced_iff {K : ℕ} {V_tank : Type*} {hK : 0 < K}
    {delta : V_tank → ℝ} {hTank : Fin K → V_tank → ℝ} :
    IsFinalTankLevelEnforced hK delta hTank ↔
      ∀ j : V_tank, hTank ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ j - hTank ⟨0, hK⟩ j ≤ delta j :=
  Iff.rfl

/-- **Cumulative tank-inflow characterization of `IsFinalTankLevelEnforced`.** Under discrete-time
tank mass balance `IsTankDynamics` with positive tank cross-sectional area `0 < aTank j`,
`IsFinalTankLevelEnforced hK delta hTank` holds if and only if cumulative net inflow into each tank
`j` over `k > 0` is bounded above by `aTank j * delta j`. -/
theorem isFinalTankLevelEnforced_iff_inflow_le {K : ℕ} {V_tank : Type*} {hK : 0 < K}
    {aTank hInit delta : V_tank → ℝ} {hTank qTank : Fin K → V_tank → ℝ}
    (haTank : ∀ j : V_tank, 0 < aTank j)
    (hdyn : ∀ j : V_tank,
      IsTankDynamics hK (aTank j) (hInit j) (fun k ↦ hTank k j) (fun k ↦ qTank k j)) :
    IsFinalTankLevelEnforced hK delta hTank ↔
      ∀ j : V_tank,
        (∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ 0 < m.val), qTank m j) ≤ aTank j * delta j := by
  rw [isFinalTankLevelEnforced_iff]
  refine forall_congr' fun j ↦ ?_
  rw [(hdyn j).last_sub_first, one_div, inv_mul_le_iff₀ (haTank j)]

/-- Total number of equality constraints in Table 1 (`milp_scheduling_manuscript.tex:638–646`):
`n_n K` nodal mass-balance + `n_t K` tank head-flow + `3 n_p K` pipe segment equalities
+ `3 n_{pump} K` pump segment equalities. -/
@[expose] def table1EqualityCount (n_n n_t n_p n_pump K : ℕ) : ℕ :=
  n_n * K + n_t * K + n_p * K + n_p * K + n_p * K + n_pump * K + n_pump * K + n_pump * K

/-- Simplified closed form `(n_n + n_t + 3 * n_p + 3 * n_pump) * K` for Table 1. -/
theorem table1EqualityCount_eq (n_n n_t n_p n_pump K : ℕ) :
    table1EqualityCount n_n n_t n_p n_pump K = (n_n + n_t + 3 * n_p + 3 * n_pump) * K := by
  unfold table1EqualityCount; ring

/-- Total number of inequality constraints in Table 2 (`milp_scheduling_manuscript.tex:659–668`):
`(2 + 2 + 4 + 4 + 2 + 12) n_{pump} K + 3 n_p K + n_{groups}(n_{eq,pumps} - 1) K + n_t`. -/
@[expose] def table2InequalityCount (n_p n_pump n_groups n_eq_pumps n_t K : ℕ) : ℕ :=
  2 * n_pump * K + 2 * n_pump * K + 3 * n_p * K + 4 * n_pump * K +
    4 * n_pump * K + 2 * n_pump * K + 12 * n_pump * K +
    n_groups * (n_eq_pumps - 1) * K + n_t

/-- Simplified closed form `(26 * n_pump + 3 * n_p + n_groups * (n_eq_pumps - 1)) * K + n_t` for
Table 2. -/
theorem table2InequalityCount_eq (n_p n_pump n_groups n_eq_pumps n_t K : ℕ) :
    table2InequalityCount n_p n_pump n_groups n_eq_pumps n_t K =
      (26 * n_pump + 3 * n_p + n_groups * (n_eq_pumps - 1)) * K + n_t := by
  unfold table2InequalityCount; ring

end TankBoundsAndCounts

/-! ### 4. Complete Coupled Network MILP Formulation and Global Optimum Attainment -/

section CoupledNetworkMILP

/-- Complete parameter specification of a variable-speed pump water distribution network MILP
over a discrete time horizon `K > 0`, with connection nodes
`V_c`, fixed-head reservoirs `V_res`, dynamic storage tanks `V_tank`, pipes `E_pipe`, and
variable-speed pumps `E_pump`. -/
structure WaterNetworkMILPConfig (K : ℕ) (V_c V_res V_tank E_pipe E_pump : Type*) where
  /-- Positivity of the discrete time horizon `K > 0`. -/
  hK : 0 < K
  /-- Upstream node map `E_pipe ⊕ E_pump → V_c ⊕ (V_res ⊕ V_tank)`. -/
  fromNode : E_pipe ⊕ E_pump → V_c ⊕ (V_res ⊕ V_tank)
  /-- Downstream node map `E_pipe ⊕ E_pump → V_c ⊕ (V_res ⊕ V_tank)`. -/
  toNode : E_pipe ⊕ E_pump → V_c ⊕ (V_res ⊕ V_tank)
  /-- Fixed hydraulic head profile `h_{res}(k, r)` at reservoirs `r : V_res`. -/
  hRes : Fin K → V_res → ℝ
  /-- Hydraulic resistance `R_e` of each pipe `e : E_pipe`. -/
  rPipe : E_pipe → ℝ
  /-- Symmetric 3-segment piecewise-linear flow breakpoints of each pipe `e : E_pipe`. -/
  bpPipe : E_pipe → PipeBreakpoints
  /-- Five-vertex polyhedral VSP geometry of each pump `j : E_pump`. -/
  vspGeom : E_pump → VSPGeometry
  /-- Big-`U_{pump}` head-gain constant for each pump `j : E_pump`. -/
  uPump : E_pump → ℝ
  /-- Big-`U_{power}` power-linearization constant for each pump `j : E_pump`. -/
  uPower : E_pump → ℝ
  /-- Cubic pump power coefficient `a₃` for each pump `j : E_pump`. -/
  a3 : E_pump → ℝ
  /-- Quadratic pump power coefficient `a₂` for each pump `j : E_pump`. -/
  a2 : E_pump → ℝ
  /-- Linear pump power coefficient `a₁` for each pump `j : E_pump`. -/
  a1 : E_pump → ℝ
  /-- Constant pump power coefficient `a₀` for each pump `j : E_pump`. -/
  a0 : E_pump → ℝ
  /-- Nominal flow linearization coordinate `q₀` for each pump `j : E_pump`. -/
  q0 : E_pump → ℝ
  /-- Nominal relative speed linearization coordinate `s₀` for each pump `j : E_pump`. -/
  s0 : E_pump → ℝ
  /-- Cross-sectional tank surface area `A_{t,v}` for each storage tank `v : V_tank`. -/
  aTank : V_tank → ℝ
  /-- Initial tank hydraulic head `h_{t,init,v}` for each storage tank `v : V_tank`. -/
  hTankInit : V_tank → ℝ
  /-- Lower tank head bound `h_{t,min}(k, v)`. -/
  hTankMin : Fin K → V_tank → ℝ
  /-- Upper tank head bound `h_{t,max}(k, v)`. -/
  hTankMax : Fin K → V_tank → ℝ
  /-- Terminal-minus-initial tank level allowance `δ_{h_{t,v}}`. -/
  deltaTank : V_tank → ℝ
  /-- Nodal water demand profile `d(k, v)` at connection nodes `v : V_c`. -/
  demand : Fin K → V_c → ℝ
  /-- Electricity tariff profile `T(k)` across time steps `k : Fin K`. -/
  tariff : Fin K → ℝ
  /-- Discrete time step duration `Δt`. -/
  dt : ℝ

/-- Complete decision-variable state vector `x` of the VSP water distribution network MILP across
`K` time steps (Section 2 & Subsection 2.3, `milp_scheduling_manuscript.tex:273–278`). -/
structure WaterNetworkMILPState (K : ℕ) (V_c V_tank E_pipe E_pump : Type*) where
  /-- Pipe flows `q_e(k)`. -/
  qPipe : Fin K → E_pipe → ℝ
  /-- Pump flows `q_j(k)`. -/
  qPump : Fin K → E_pump → ℝ
  /-- Connection node hydraulic heads `h_c(k)`. -/
  hConn : Fin K → V_c → ℝ
  /-- Tank hydraulic heads `h_t(k)`. -/
  hTank : Fin K → V_tank → ℝ
  /-- Linearized pump power consumptions `P_j(k)`. -/
  pPump : Fin K → E_pump → ℝ
  /-- Binary pump ON/OFF statuses `n_j(k) ∈ {0, 1}`. -/
  nPump : Fin K → E_pump → ℝ
  /-- Relative pump speeds `s_j(k)`. -/
  sPump : Fin K → E_pump → ℝ
  /-- Disaggregated pipe segment flows `ww_{e,i}(k)`. -/
  wwPipe : Fin K → E_pipe → Fin 3 → ℝ
  /-- Binary pipe segment selectors `BB_{e,i}(k) ∈ {0, 1}`. -/
  bbPipe : Fin K → E_pipe → Fin 3 → ℝ
  /-- Binary VSP characteristic segment selectors `AA_{j,i}(k) ∈ {0, 1}`. -/
  aaPump : Fin K → E_pump → Fin 4 → ℝ
  /-- Disaggregated VSP segment speeds `ss_{j,i}(k)`. -/
  ssPump : Fin K → E_pump → Fin 4 → ℝ
  /-- Disaggregated VSP segment flows `qq_{j,i}(k)`. -/
  qqPump : Fin K → E_pump → Fin 4 → ℝ

namespace WaterNetworkMILPConfig

section Objective

variable {K : ℕ} {V_c V_res V_tank E_pipe E_pump : Type*} [Fintype E_pump]

/-- Total pumping electricity cost `totalPumpingCost cfg.tariff cfg.dt st.pPump` of a state `st`. -/
@[expose] def objective (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump) : ℝ :=
  totalPumpingCost cfg.tariff cfg.dt st.pPump

lemma objective_def (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump) :
    cfg.objective st = totalPumpingCost cfg.tariff cfg.dt st.pPump := rfl

@[simp, grind =]
lemma objective_apply (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump) :
    cfg.objective st = totalPumpingCost cfg.tariff cfg.dt st.pPump := rfl

end Objective

section Feasibility

variable {K : ℕ} {V_c V_res V_tank E_pipe E_pump : Type*}
  [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
  [Fintype V_c] [Fintype V_res] [Fintype V_tank]
  [Fintype E_pipe] [Fintype E_pump]

/-- **Complete coupled VSP network MILP feasibility predicate (Subsection 2.3, Tables 1 & 2,
Eqs. (4), (9)–(10), (16)–(30), (33)–(35), `milp_scheduling_manuscript.tex:584–686`).**
A state `st` is MILP-feasible for `cfg` if and only if:
1. nodal mass balance holds at all connection nodes (`IsNodalMassBalance`);
2. discrete-time tank dynamics hold for every storage tank `v : V_tank` (`IsTankDynamics`);
3. every pipe `e : E_pipe` at every step `k` satisfies the 3-segment piecewise-linear MILP system
   (`IsLinearizedPipeStep`);
4. every pump `j : E_pump` at every step `k` satisfies the perspective-homogenized 4-facet VSP
   MILP system (`IsLinearizedVSPStep`);
5. every pump `j : E_pump` at every step `k` satisfies the Big-`U_{power}` status-gated power
   linearization (`IsPumpPowerBigU`);
6. tank heads satisfy box bounds (`IsTankHeadBounded`) and terminal tank level enforcement
   (`IsFinalTankLevelEnforced`). -/
@[expose] def IsFeasible (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump) : Prop :=
  IsNodalMassBalance (connIncidence cfg.fromNode cfg.toNode)
      (fun k ↦ Sum.elim (st.qPipe k) (st.qPump k)) cfg.demand ∧
    (∀ v : V_tank,
      IsTankDynamics cfg.hK (cfg.aTank v) (cfg.hTankInit v)
        (fun k ↦ st.hTank k v)
        (fun k ↦ (fixedIncidence cfg.fromNode cfg.toNode *ᵥ
          Sum.elim (st.qPipe k) (st.qPump k)) (Sum.inr v))) ∧
    (∀ (k : Fin K) (e : E_pipe),
      IsLinearizedPipeStep (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 (st.qPipe k e)
        (nodeHead (st.hConn k) (Sum.elim (cfg.hRes k) (st.hTank k)) (cfg.fromNode (Sum.inl e)))
        (nodeHead (st.hConn k) (Sum.elim (cfg.hRes k) (st.hTank k)) (cfg.toNode (Sum.inl e)))
        (st.wwPipe k e) (st.bbPipe k e)) ∧
    (∀ (k : Fin K) (j : E_pump),
      IsLinearizedVSPStep (cfg.vspGeom j) (cfg.uPump j)
        (st.nPump k j) (st.sPump k j) (st.qPump k j)
        (nodeHead (st.hConn k) (Sum.elim (cfg.hRes k) (st.hTank k)) (cfg.toNode (Sum.inr j)) -
          nodeHead (st.hConn k) (Sum.elim (cfg.hRes k) (st.hTank k)) (cfg.fromNode (Sum.inr j)))
        (st.aaPump k j) (st.ssPump k j) (st.qqPump k j)) ∧
    (∀ (k : Fin K) (j : E_pump),
      IsPumpPowerBigU (cfg.uPower j)
        (linPumpPowerFlowCoeff (cfg.a3 j) (cfg.a2 j) (cfg.a1 j) (cfg.q0 j) (cfg.s0 j))
        (linPumpPowerSpeedCoeff (cfg.a2 j) (cfg.a1 j) (cfg.a0 j) (cfg.q0 j) (cfg.s0 j))
        (linPumpPowerIntercept (cfg.a3 j) (cfg.a2 j) (cfg.a1 j) (cfg.a0 j) (cfg.q0 j) (cfg.s0 j))
        (st.nPump k j) (st.qPump k j) (st.sPump k j) (st.pPump k j)) ∧
    IsTankHeadBounded cfg.hTankMin cfg.hTankMax st.hTank ∧
    IsFinalTankLevelEnforced cfg.hK cfg.deltaTank st.hTank

/-- **Global conservation of water mass in any MILP-feasible network schedule.** At every time
step `k`, total net inflow into reservoirs and storage tanks plus total connection-node demand
equals `0`. -/
theorem IsFeasible.global_flow_conservation
    {cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump}
    {st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump}
    (hfeas : cfg.IsFeasible st) (k : Fin K) :
    (∑ v : V_res ⊕ V_tank,
      (fixedIncidence cfg.fromNode cfg.toNode *ᵥ
        Sum.elim (st.qPipe k) (st.qPump k)) v) +
      (∑ v : V_c, cfg.demand k v) = 0 :=
  sum_fixedIncidence_mulVec_add_sum_demand_eq_zero hfeas.1 k

omit [Fintype V_c] [Fintype V_res] [Fintype V_tank] in
/-- **Automatic binary integrality of all discrete variables (`nPump`, `bbPipe`, `aaPump`) in any
MILP-feasible schedule (Subsection 2.3.3, Eq. (35), `milp_scheduling_manuscript.tex:683`).** -/
theorem IsFeasible.all_discrete_binary
    {cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump}
    {st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump}
    (hfeas : cfg.IsFeasible st) (k : Fin K) :
    (∀ j : E_pump, Optimization.IsBinary (st.nPump k j)) ∧
      (∀ e : E_pipe, Optimization.IsBinaryVec (st.bbPipe k e)) ∧
      (∀ j : E_pump, Optimization.IsBinaryVec (st.aaPump k j)) :=
  ⟨fun j ↦ (hfeas.2.2.2.2.1 k j).isBinary,
   fun e ↦ (hfeas.2.2.1 k e).1,
   fun j ↦ (hfeas.2.2.2.1 k j).1.2.1⟩

end Feasibility

end WaterNetworkMILPConfig

section GlobalOptimum

variable {K : ℕ} {V_c V_res V_tank E_pipe E_pump : Type*}

private abbrev ZCoord (K : ℕ) (V_tank E_pipe E_pump : Type*) :=
  (Fin K × E_pipe) ⊕ (Fin K × E_pump) ⊕ (Fin K × V_tank) ⊕
  (Fin K × E_pump) ⊕ (Fin K × E_pump) ⊕ (Fin K × E_pump) ⊕
  (Fin K × E_pipe × Fin 3) ⊕ (Fin K × E_pipe × Fin 3) ⊕
  (Fin K × E_pump × Fin 4) ⊕ (Fin K × E_pump × Fin 4) ⊕ (Fin K × E_pump × Fin 4)

namespace ZCoord

private abbrev qPipe (k : Fin K) (e : E_pipe) : ZCoord K V_tank E_pipe E_pump :=
  Sum.inl (k, e)

private abbrev qPump (k : Fin K) (j : E_pump) : ZCoord K V_tank E_pipe E_pump :=
  Sum.inr (Sum.inl (k, j))

private abbrev hTank (k : Fin K) (v : V_tank) : ZCoord K V_tank E_pipe E_pump :=
  Sum.inr (Sum.inr (Sum.inl (k, v)))

private abbrev pPump (k : Fin K) (j : E_pump) : ZCoord K V_tank E_pipe E_pump :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j))))

private abbrev nPump (k : Fin K) (j : E_pump) : ZCoord K V_tank E_pipe E_pump :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j)))))

private abbrev sPump (k : Fin K) (j : E_pump) : ZCoord K V_tank E_pipe E_pump :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j))))))

private abbrev wwPipe (k : Fin K) (e : E_pipe) (i : Fin 3) : ZCoord K V_tank E_pipe E_pump :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, e, i)))))))

private abbrev bbPipe (k : Fin K) (e : E_pipe) (i : Fin 3) : ZCoord K V_tank E_pipe E_pump :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, e, i))))))))

private abbrev aaPump (k : Fin K) (j : E_pump) (i : Fin 4) : ZCoord K V_tank E_pipe E_pump :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j, i)))))))))

private abbrev ssPump (k : Fin K) (j : E_pump) (i : Fin 4) : ZCoord K V_tank E_pipe E_pump :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inl (k, j, i))))))))))

private abbrev qqPump (k : Fin K) (j : E_pump) (i : Fin 4) : ZCoord K V_tank E_pipe E_pump :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr (k, j, i))))))))))

end ZCoord

private def toZVec
    (st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump) :
    ZCoord K V_tank E_pipe E_pump → ℝ
  | Sum.inl (k, e) => st.qPipe k e
  | Sum.inr (Sum.inl (k, j)) => st.qPump k j
  | Sum.inr (Sum.inr (Sum.inl (k, v))) => st.hTank k v
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j)))) => st.pPump k j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j))))) => st.nPump k j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j)))))) => st.sPump k j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, e, i))))))) =>
      st.wwPipe k e i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, e, i)))))))) =>
      st.bbPipe k e i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inl (k, j, i))))))))) =>
      st.aaPump k j i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inl (k, j, i)))))))))) =>
      st.ssPump k j i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (k, j, i)))))))))) =>
      st.qqPump k j i

private def toYVec
    (st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump) :
    Fin K × V_c → ℝ :=
  fun p ↦ st.hConn p.1 p.2

private def ofZY
    (z : ZCoord K V_tank E_pipe E_pump → ℝ) (y : Fin K × V_c → ℝ) :
    WaterNetworkMILPState K V_c V_tank E_pipe E_pump where
  qPipe k e := z (ZCoord.qPipe k e)
  qPump k j := z (ZCoord.qPump k j)
  hConn k v := y (k, v)
  hTank k v := z (ZCoord.hTank k v)
  pPump k j := z (ZCoord.pPump k j)
  nPump k j := z (ZCoord.nPump k j)
  sPump k j := z (ZCoord.sPump k j)
  wwPipe k e i := z (ZCoord.wwPipe k e i)
  bbPipe k e i := z (ZCoord.bbPipe k e i)
  aaPump k j i := z (ZCoord.aaPump k j i)
  ssPump k j i := z (ZCoord.ssPump k j i)
  qqPump k j i := z (ZCoord.qqPump k j i)

private lemma ofZY_toZVec_toYVec (st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump) :
    ofZY (toZVec st) (toYVec st) = st := by
  cases st; rfl

private def zLo (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump) :
    ZCoord K V_tank E_pipe E_pump → ℝ
  | Sum.inl (_, e) => -3 * (|(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|)
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl (k, v))) => cfg.hTankMin k v
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, j)))))) =>
      -4 * (|(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, e, _))))))) =>
      -(|(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inl _)))))))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inl (_, j, _)))))))))) =>
      -(|(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr _))))))))) => 0

private noncomputable def zHi (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump) :
    ZCoord K V_tank E_pipe E_pump → ℝ
  | Sum.inl (_, e) => 3 * (|(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|)
  | Sum.inr (Sum.inl (_, j)) => 4 * |(cfg.vspGeom j).qMax|
  | Sum.inr (Sum.inr (Sum.inl (k, v))) => cfg.hTankMax k v
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, j)))) => |cfg.uPower j|
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, j)))))) =>
      4 * (|(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, e, _))))))) =>
      |(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inl _)))))))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inl (_, j, _)))))))))) =>
      |(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (_, j, _)))))))))) =>
      |(cfg.vspGeom j).qMax|

private def IsFeasibleZ
    [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [Fintype E_pipe] [Fintype E_pump]
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (z : ZCoord K V_tank E_pipe E_pump → ℝ) : Prop :=
  IsNodalMassBalance (connIncidence cfg.fromNode cfg.toNode)
      (fun k ↦ Sum.elim (fun e ↦ z (ZCoord.qPipe k e)) (fun j ↦ z (ZCoord.qPump k j)))
      cfg.demand ∧
    (∀ v : V_tank,
      IsTankDynamics cfg.hK (cfg.aTank v) (cfg.hTankInit v)
        (fun k ↦ z (ZCoord.hTank k v))
        (fun k ↦ (fixedIncidence cfg.fromNode cfg.toNode *ᵥ
          Sum.elim (fun e ↦ z (ZCoord.qPipe k e)) (fun j ↦ z (ZCoord.qPump k j))) (Sum.inr v))) ∧
    (∀ (k : Fin K) (e : E_pipe),
      Optimization.IsBinaryVec (fun i ↦ z (ZCoord.bbPipe k e i)) ∧
        (∀ i : Fin 3,
          z (ZCoord.bbPipe k e i) * pipeSegLower (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i ≤
              z (ZCoord.wwPipe k e i) ∧
            z (ZCoord.wwPipe k e i) ≤
              z (ZCoord.bbPipe k e i) * pipeSegUpper (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i) ∧
        z (ZCoord.qPipe k e) - ∑ i : Fin 3, z (ZCoord.wwPipe k e i) = 0 ∧
        (∑ i : Fin 3, z (ZCoord.bbPipe k e i)) - 1 = 0) ∧
    (∀ (k : Fin K) (j : E_pump),
      IsVSPSegmentBox (cfg.vspGeom j) (z (ZCoord.nPump k j)) (z (ZCoord.sPump k j))
        (z (ZCoord.qPump k j)) (fun i ↦ z (ZCoord.aaPump k j i))
        (fun i ↦ z (ZCoord.ssPump k j i)) (fun i ↦ z (ZCoord.qqPump k j i)) ∧
        IsHomogenizedVSPDomain (cfg.vspGeom j)
          (fun i ↦ z (ZCoord.aaPump k j i)) (fun i ↦ z (ZCoord.qqPump k j i))
          (fun i ↦ z (ZCoord.ssPump k j i))) ∧
    (∀ (k : Fin K) (j : E_pump),
      IsPumpPowerBigU (cfg.uPower j)
        (linPumpPowerFlowCoeff (cfg.a3 j) (cfg.a2 j) (cfg.a1 j) (cfg.q0 j) (cfg.s0 j))
        (linPumpPowerSpeedCoeff (cfg.a2 j) (cfg.a1 j) (cfg.a0 j) (cfg.q0 j) (cfg.s0 j))
        (linPumpPowerIntercept (cfg.a3 j) (cfg.a2 j) (cfg.a1 j) (cfg.a0 j) (cfg.q0 j) (cfg.s0 j))
        (z (ZCoord.nPump k j)) (z (ZCoord.qPump k j))
        (z (ZCoord.sPump k j)) (z (ZCoord.pPump k j))) ∧
    IsTankHeadBounded cfg.hTankMin cfg.hTankMax (fun k v ↦ z (ZCoord.hTank k v)) ∧
    IsFinalTankLevelEnforced cfg.hK cfg.deltaTank (fun k v ↦ z (ZCoord.hTank k v))

private lemma isClosed_isBinary_apply {α : Type*} (c : α) :
    IsClosed {x : α → ℝ | Optimization.IsBinary (x c)} := by
  have heq : {x : α → ℝ | Optimization.IsBinary (x c)} =
      {x : α → ℝ | x c = 0} ∪ {x : α → ℝ | x c = 1} := by
    ext x; exact Optimization.isBinary_iff (x c)
  rw [heq]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))

private lemma continuous_sumElim_zFlow (k : Fin K) (u : E_pipe ⊕ E_pump) :
    Continuous fun z : ZCoord K V_tank E_pipe E_pump → ℝ ↦
      Sum.elim (fun e ↦ z (ZCoord.qPipe k e)) (fun j ↦ z (ZCoord.qPump k j)) u := by
  rcases u with e | j
  · exact continuous_apply (ZCoord.qPipe k e)
  · exact continuous_apply (ZCoord.qPump k j)

private lemma isClosed_feasibleZ
    [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [Fintype E_pipe] [Fintype E_pump]
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump) :
    IsClosed {z : ZCoord K V_tank E_pipe E_pump → ℝ | IsFeasibleZ cfg z} := by
  unfold IsFeasibleZ
  simp only [isNodalMassBalance_iff, isTankDynamics_iff, isVSPSegmentBox_iff,
    isHomogenizedVSPDomain_iff, isPumpPowerBigU_iff, isTankHeadBounded_iff,
    isFinalTankLevelEnforced_iff, Optimization.isBinaryVec_iff,
    Set.ofPred_and, Set.ofPred_forall]
  have hflow : ∀ (k : Fin K) (u : E_pipe ⊕ E_pump),
      Continuous fun z : ZCoord K V_tank E_pipe E_pump → ℝ ↦
        Sum.elim (fun e ↦ z (ZCoord.qPipe k e)) (fun j ↦ z (ZCoord.qPump k j)) u :=
    fun k u ↦ continuous_sumElim_zFlow (V_tank := V_tank) (E_pipe := E_pipe) (E_pump := E_pump) k u
  refine IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))))
  · refine isClosed_iInter fun k ↦ ?_
    have heq : {z : ZCoord K V_tank E_pipe E_pump → ℝ |
        connIncidence cfg.fromNode cfg.toNode *ᵥ
          (fun u ↦ Sum.elim (fun e ↦ z (ZCoord.qPipe k e)) (fun j ↦ z (ZCoord.qPump k j)) u) =
        cfg.demand k} =
        ⋂ v : V_c, {z | (connIncidence cfg.fromNode cfg.toNode *ᵥ
          (fun u ↦ Sum.elim (fun e ↦ z (ZCoord.qPipe k e)) (fun j ↦ z (ZCoord.qPump k j)) u)) v =
          cfg.demand k v} := by
      ext z; simp [funext_iff]
    rw [heq]
    refine isClosed_iInter fun v ↦ isClosed_eq ?_ continuous_const
    simp only [mulVec, dotProduct]; fun_prop
  · refine isClosed_iInter fun v ↦ IsClosed.inter
      (isClosed_eq (continuous_apply (ZCoord.hTank ⟨0, cfg.hK⟩ v)) continuous_const)
      (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply (ZCoord.hTank k v)) ?_)
    simp only [mulVec, dotProduct]; fun_prop
  · refine isClosed_iInter fun k ↦ isClosed_iInter fun e ↦
      IsClosed.inter (isClosed_iInter fun i ↦ isClosed_isBinary_apply (ZCoord.bbPipe k e i))
        (IsClosed.inter (isClosed_iInter fun i ↦
            IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
              (isClosed_le (by fun_prop) (by fun_prop)))
          (IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
            (isClosed_eq (by fun_prop) (by fun_prop))))
  · refine isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ IsClosed.inter ?_ ?_
    · refine IsClosed.inter (isClosed_isBinary_apply (ZCoord.nPump k j))
        (IsClosed.inter (isClosed_iInter fun i ↦ isClosed_isBinary_apply (ZCoord.aaPump k j i))
          (IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
            (IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
              (IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
                (IsClosed.inter
                  (isClosed_iInter fun i ↦
                    IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
                      (isClosed_le (by fun_prop) (by fun_prop)))
                  (isClosed_iInter fun i ↦
                    IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
                      (isClosed_le (by fun_prop) (by fun_prop))))))))
    · refine isClosed_iInter fun i ↦ isClosed_iInter fun r ↦ ?_
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun k ↦ isClosed_iInter fun j ↦
      IsClosed.inter (isClosed_isBinary_apply (ZCoord.nPump k j))
        (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
          (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
            (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
              (isClosed_le (by fun_prop) (by fun_prop)))))
  · exact isClosed_iInter fun k ↦ isClosed_iInter fun v ↦
      IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
        (isClosed_le (by fun_prop) (by fun_prop))
  · exact isClosed_iInter fun v ↦ isClosed_le (by fun_prop) (by fun_prop)

private lemma mem_zBox_of_isFeasibleZ
    [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [Fintype E_pipe] [Fintype E_pump]
    {cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump}
    {z : ZCoord K V_tank E_pipe E_pump → ℝ}
    (hz : IsFeasibleZ cfg z) :
    z ∈ Set.pi Set.univ (fun c ↦ Set.Icc (zLo cfg c) (zHi cfg c)) := by
  intro c _
  have hww : ∀ (k : Fin K) (e : E_pipe) (i : Fin 3),
      z (ZCoord.wwPipe k e i) ∈ Set.Icc
        (-(|(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|))
        (|(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|) := by
    intro k e i
    obtain ⟨hbb, hbox, _, _⟩ := hz.2.2.1 k e
    obtain ⟨hwl, hwu⟩ := hbox i
    have hbi := hbb i
    have hq1 : -|(cfg.bpPipe e).q1| ≤ (cfg.bpPipe e).q1 ∧
        (cfg.bpPipe e).q1 ≤ |(cfg.bpPipe e).q1| := ⟨neg_abs_le _, le_abs_self _⟩
    have hq2 : -|(cfg.bpPipe e).q2| ≤ (cfg.bpPipe e).q2 ∧
        (cfg.bpPipe e).q2 ≤ |(cfg.bpPipe e).q2| := ⟨neg_abs_le _, le_abs_self _⟩
    have hnonneg : 0 ≤ |(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2| := by positivity
    obtain hb0 | hb1 := (Optimization.isBinary_iff (z (ZCoord.bbPipe k e i))).mp hbi
    · rw [hb0, zero_mul] at hwl; rw [hb0, zero_mul] at hwu
      exact ⟨by linarith, by linarith⟩
    · rw [hb1, one_mul] at hwl; rw [hb1, one_mul] at hwu
      fin_cases i
      · change pipeSegLower _ _ 0 ≤ _ at hwl; change _ ≤ pipeSegUpper _ _ 0 at hwu
        rw [pipeSegLower_zero] at hwl; rw [pipeSegUpper_zero] at hwu
        exact ⟨by linarith, by linarith⟩
      · change pipeSegLower _ _ 1 ≤ _ at hwl; change _ ≤ pipeSegUpper _ _ 1 at hwu
        rw [pipeSegLower_one] at hwl; rw [pipeSegUpper_one] at hwu
        exact ⟨by linarith, by linarith⟩
      · change pipeSegLower _ _ 2 ≤ _ at hwl; change _ ≤ pipeSegUpper _ _ 2 at hwu
        rw [pipeSegLower_two] at hwl; rw [pipeSegUpper_two] at hwu
        exact ⟨by linarith, by linarith⟩
  have hss : ∀ (k : Fin K) (j : E_pump) (i : Fin 4),
      z (ZCoord.ssPump k j i) ∈ Set.Icc
        (-(|(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|))
        (|(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|) := by
    intro k j i
    obtain ⟨⟨_, haa, _, _, _, hb_ss, _⟩, _⟩ := hz.2.2.2.1 k j
    obtain ⟨hsl, hsu⟩ := hb_ss i
    have hai := haa i
    have hs1 : -|(cfg.vspGeom j).sMin| ≤ (cfg.vspGeom j).sMin ∧
        (cfg.vspGeom j).sMin ≤ |(cfg.vspGeom j).sMin| := ⟨neg_abs_le _, le_abs_self _⟩
    have hs2 : -|(cfg.vspGeom j).sMax| ≤ (cfg.vspGeom j).sMax ∧
        (cfg.vspGeom j).sMax ≤ |(cfg.vspGeom j).sMax| := ⟨neg_abs_le _, le_abs_self _⟩
    have hnonneg : 0 ≤ |(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax| := by positivity
    dsimp only at hai hsl hsu
    obtain ha0 | ha1 := (Optimization.isBinary_iff (z (ZCoord.aaPump k j i))).mp hai
    · rw [ha0, zero_mul] at hsl; rw [ha0, zero_mul] at hsu
      exact ⟨by linarith, by linarith⟩
    · rw [ha1, one_mul] at hsl; rw [ha1, one_mul] at hsu
      exact ⟨by linarith, by linarith⟩
  have hqq : ∀ (k : Fin K) (j : E_pump) (i : Fin 4),
      z (ZCoord.qqPump k j i) ∈ Set.Icc 0 |(cfg.vspGeom j).qMax| := by
    intro k j i
    obtain ⟨⟨_, haa, _, _, _, _, hb_qq⟩, _⟩ := hz.2.2.2.1 k j
    obtain ⟨hql, hqu⟩ := hb_qq i
    have hai := haa i
    dsimp only at hai hql hqu
    obtain ha0 | ha1 := (Optimization.isBinary_iff (z (ZCoord.aaPump k j i))).mp hai
    · rw [ha0, zero_mul] at hqu; exact ⟨hql, hqu.trans (abs_nonneg _)⟩
    · rw [ha1, one_mul] at hqu; exact ⟨hql, hqu.trans (le_abs_self _)⟩
  rcases c with ⟨k, e⟩ | ⟨k, j⟩ | ⟨k, v⟩ | ⟨k, j⟩ | ⟨k, j⟩ | ⟨k, j⟩ |
      ⟨k, e, i⟩ | ⟨k, e, i⟩ | ⟨k, j, i⟩ | ⟨k, j, i⟩ | ⟨k, j, i⟩
  · obtain ⟨_, _, hsum, _⟩ := hz.2.2.1 k e
    have hqeq : z (ZCoord.qPipe k e) = ∑ i : Fin 3, z (ZCoord.wwPipe k e i) := sub_eq_zero.mp hsum
    simp only [zLo, zHi, Set.mem_Icc, hqeq, Fin.sum_univ_three]
    have h0 := hww k e 0; have h1 := hww k e 1; have h2 := hww k e 2
    exact ⟨by linarith [h0.1, h1.1, h2.1], by linarith [h0.2, h1.2, h2.2]⟩
  · obtain ⟨⟨_, _, _, hsum, _, _, _⟩, _⟩ := hz.2.2.2.1 k j
    have hqeq : z (ZCoord.qPump k j) = ∑ i : Fin 4, z (ZCoord.qqPump k j i) := sub_eq_zero.mp hsum
    simp only [zLo, zHi, Set.mem_Icc, hqeq, Fin.sum_univ_four]
    have h0 := hqq k j 0; have h1 := hqq k j 1; have h2 := hqq k j 2; have h3 := hqq k j 3
    exact ⟨by linarith [h0.1, h1.1, h2.1, h3.1], by linarith [h0.2, h1.2, h2.2, h3.2]⟩
  · exact hz.2.2.2.2.2.1 k v
  · obtain ⟨hn, _, _, hp0, hpu⟩ := hz.2.2.2.2.1 k j
    simp only [zLo, zHi, Set.mem_Icc]
    obtain hn0 | hn1 := (Optimization.isBinary_iff (z (ZCoord.nPump k j))).mp hn
    · rw [hn0, zero_mul] at hpu; exact ⟨hp0, hpu.trans (abs_nonneg _)⟩
    · rw [hn1, one_mul] at hpu; exact ⟨hp0, hpu.trans (le_abs_self _)⟩
  · have hn := (hz.2.2.2.2.1 k j).isBinary
    exact ⟨hn.nonneg, hn.le_one⟩
  · obtain ⟨⟨_, _, hsum, _, _, _, _⟩, _⟩ := hz.2.2.2.1 k j
    have hseq : z (ZCoord.sPump k j) = ∑ i : Fin 4, z (ZCoord.ssPump k j i) := sub_eq_zero.mp hsum
    simp only [zLo, zHi, Set.mem_Icc, hseq, Fin.sum_univ_four]
    have h0 := hss k j 0; have h1 := hss k j 1; have h2 := hss k j 2; have h3 := hss k j 3
    exact ⟨by linarith [h0.1, h1.1, h2.1, h3.1], by linarith [h0.2, h1.2, h2.2, h3.2]⟩
  · exact hww k e i
  · have hb := (hz.2.2.1 k e).1 i
    exact ⟨hb.nonneg, hb.le_one⟩
  · have ha := (hz.2.2.2.1 k j).1.2.1 i
    exact ⟨ha.nonneg, ha.le_one⟩
  · exact hss k j i
  · exact hqq k j i

private def nodeYCoeff [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    (u : V_c ⊕ (V_res ⊕ V_tank)) (v : V_c) : ℝ :=
  if u = Sum.inl v then 1 else 0

private def nodeTankCoeff [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    (u : V_c ⊕ (V_res ⊕ V_tank)) (v : V_tank) : ℝ :=
  if u = Sum.inr (Sum.inr v) then 1 else 0

private def nodeResVal (hRes : V_res → ℝ) (u : V_c ⊕ (V_res ⊕ V_tank)) : ℝ :=
  match u with
  | Sum.inr (Sum.inl r) => hRes r
  | _ => 0

private lemma nodeHead_decomp [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [Fintype V_c] [Fintype V_tank]
    (y : V_c → ℝ) (hRes : V_res → ℝ) (hTank : V_tank → ℝ) (u : V_c ⊕ (V_res ⊕ V_tank)) :
    nodeHead y (Sum.elim hRes hTank) u =
      (∑ v : V_c, nodeYCoeff u v * y v) +
        (∑ v : V_tank, nodeTankCoeff u v * hTank v) + nodeResVal hRes u := by
  rcases u with v₀ | r₀ | v₀
  · simp [nodeHead_inl, nodeYCoeff, nodeTankCoeff, nodeResVal]
  · simp [nodeHead_inr, nodeYCoeff, nodeTankCoeff, nodeResVal]
  · simp [nodeHead_inr, nodeYCoeff, nodeTankCoeff, nodeResVal]

private abbrev ConnRow (K : ℕ) (E_pipe E_pump : Type*) :=
  (Fin K × E_pipe × Fin 2) ⊕ (Fin K × E_pump × Fin 2)

private def sgnVal : Fin 2 → ℝ := ![1, -1]

private def connMatA [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump) :
    Matrix (ConnRow K E_pipe E_pump) (Fin K × V_c) ℝ :=
  Matrix.of fun r p ↦ match r with
    | Sum.inl (k, e, sgn) =>
        if p.1 = k then sgnVal sgn *
          (nodeYCoeff (cfg.fromNode (Sum.inl e)) p.2 -
            nodeYCoeff (cfg.toNode (Sum.inl e)) p.2)
        else 0
    | Sum.inr (k, j, sgn) =>
        if p.1 = k then sgnVal sgn *
          (nodeYCoeff (cfg.toNode (Sum.inr j)) p.2 -
            nodeYCoeff (cfg.fromNode (Sum.inr j)) p.2)
        else 0

private noncomputable def connMatB [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [DecidableEq E_pipe] [DecidableEq E_pump]
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump) :
    Matrix (ConnRow K E_pipe E_pump) (ZCoord K V_tank E_pipe E_pump) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (k, e, sgn), Sum.inr (Sum.inr (Sum.inl (k', v))) =>
        if k' = k then sgnVal sgn *
          (nodeTankCoeff (cfg.fromNode (Sum.inl e)) v -
            nodeTankCoeff (cfg.toNode (Sum.inl e)) v)
        else 0
    | Sum.inl (k, e, sgn),
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', e', i))))))) =>
        if k' = k ∧ e' = e then
          -sgnVal sgn * pipeSegSlope (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i
        else 0
    | Sum.inl (k, e, sgn),
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', e', i)))))))) =>
        if k' = k ∧ e' = e then
          -sgnVal sgn * pipeSegIntercept (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i
        else 0
    | Sum.inr (k, j, sgn), Sum.inr (Sum.inr (Sum.inl (k', v))) =>
        if k' = k then sgnVal sgn *
          (nodeTankCoeff (cfg.toNode (Sum.inr j)) v -
            nodeTankCoeff (cfg.fromNode (Sum.inr j)) v)
        else 0
    | Sum.inr (k, j, sgn),
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inl (k', j', i)))))))))) =>
        if k' = k ∧ j' = j then -sgnVal sgn * vspPlaneSpeedCoeff (cfg.vspGeom j) i else 0
    | Sum.inr (k, j, sgn),
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (k', j', i)))))))))) =>
        if k' = k ∧ j' = j then -sgnVal sgn * vspPlaneFlowCoeff (cfg.vspGeom j) i else 0
    | Sum.inr (k, j, sgn),
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inl (k', j', i))))))))) =>
        if k' = k ∧ j' = j then -sgnVal sgn * vspPlaneInterceptCoeff (cfg.vspGeom j) i else 0
    | Sum.inr (k, j, _), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', j'))))) =>
        if k' = k ∧ j' = j then cfg.uPump j else 0
    | _, _ => 0

private def connRhs (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump) :
    ConnRow K E_pipe E_pump → ℝ
  | Sum.inl (k, e, sgn) =>
      sgnVal sgn *
        (nodeResVal (cfg.hRes k) (cfg.toNode (Sum.inl e)) -
          nodeResVal (cfg.hRes k) (cfg.fromNode (Sum.inl e)))
  | Sum.inr (k, j, sgn) =>
      cfg.uPump j + sgnVal sgn *
        (nodeResVal (cfg.hRes k) (cfg.fromNode (Sum.inr j)) -
          nodeResVal (cfg.hRes k) (cfg.toNode (Sum.inr j)))

private lemma connMat_mulVec_pipe
    [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [DecidableEq E_pipe] [DecidableEq E_pump]
    [Fintype V_c] [Fintype V_tank] [Fintype E_pipe] [Fintype E_pump]
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (z : ZCoord K V_tank E_pipe E_pump → ℝ) (y : Fin K × V_c → ℝ)
    (k : Fin K) (e : E_pipe) (sgn : Fin 2) :
    (connMatA cfg *ᵥ y + connMatB cfg *ᵥ z) (Sum.inl (k, e, sgn)) -
        connRhs cfg (Sum.inl (k, e, sgn)) =
      sgnVal sgn *
        ((nodeHead (fun v ↦ y (k, v)) (Sum.elim (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)))
            (cfg.fromNode (Sum.inl e)) -
          nodeHead (fun v ↦ y (k, v)) (Sum.elim (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)))
            (cfg.toNode (Sum.inl e))) -
          ∑ i : Fin 3,
            (pipeSegSlope (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i *
                z (ZCoord.wwPipe k e i) +
              pipeSegIntercept (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i *
                z (ZCoord.bbPipe k e i))) := by
  have hA : (connMatA cfg *ᵥ y) (Sum.inl (k, e, sgn)) =
      sgnVal sgn *
        ((∑ v : V_c, nodeYCoeff (cfg.fromNode (Sum.inl e)) v * y (k, v)) -
          (∑ v : V_c, nodeYCoeff (cfg.toNode (Sum.inl e)) v * y (k, v))) := by
    simp only [mulVec, dotProduct, connMatA, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  have hB : (connMatB cfg *ᵥ z) (Sum.inl (k, e, sgn)) =
      sgnVal sgn *
        ((∑ v : V_tank, nodeTankCoeff (cfg.fromNode (Sum.inl e)) v * z (ZCoord.hTank k v)) -
          (∑ v : V_tank, nodeTankCoeff (cfg.toNode (Sum.inl e)) v * z (ZCoord.hTank k v)) -
          ∑ i : Fin 3,
            (pipeSegSlope (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i *
                z (ZCoord.wwPipe k e i) +
              pipeSegIntercept (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i *
                z (ZCoord.bbPipe k e i))) := by
    change (∑ c : ZCoord K V_tank E_pipe E_pump, connMatB cfg (Sum.inl (k, e, sgn)) c * z c) = _
    simp only [Fintype.sum_sum_type, connMatB, Matrix.of_apply,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    simp only [Fintype.sum_prod_type]
    have hT : (∑ x : Fin K, ∑ y_1 : V_tank,
        (if x = k then
          sgnVal sgn *
            (nodeTankCoeff (cfg.fromNode (Sum.inl e)) y_1 -
              nodeTankCoeff (cfg.toNode (Sum.inl e)) y_1)
        else 0) * z (ZCoord.hTank x y_1)) =
        sgnVal sgn *
          ((∑ v : V_tank, nodeTankCoeff (cfg.fromNode (Sum.inl e)) v * z (ZCoord.hTank k v)) -
            (∑ v : V_tank, nodeTankCoeff (cfg.toNode (Sum.inl e)) v * z (ZCoord.hTank k v))) := by
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
    have hW : (∑ x : Fin K, ∑ y_1 : E_pipe, ∑ i : Fin 3,
        (if x = k ∧ y_1 = e then
          -sgnVal sgn * pipeSegSlope (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i
        else 0) * z (ZCoord.wwPipe x y_1 i)) =
        -sgnVal sgn * ∑ i : Fin 3,
          pipeSegSlope (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i *
            z (ZCoord.wwPipe k e i) := by
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (by simp),
        Finset.sum_eq_single e (fun y_1 _ hy ↦ by simp [hy]) (by simp)]
      simp only [and_self, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    have hBb : (∑ x : Fin K, ∑ y_1 : E_pipe, ∑ i : Fin 3,
        (if x = k ∧ y_1 = e then
          -sgnVal sgn * pipeSegIntercept (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i
        else 0) * z (ZCoord.bbPipe x y_1 i)) =
        -sgnVal sgn * ∑ i : Fin 3,
          pipeSegIntercept (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i *
            z (ZCoord.bbPipe k e i) := by
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (by simp),
        Finset.sum_eq_single e (fun y_1 _ hy ↦ by simp [hy]) (by simp)]
      simp only [and_self, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    rw [hT, hW, hBb, Finset.sum_add_distrib]
    ring
  rw [Pi.add_apply, hA, hB, connRhs,
    nodeHead_decomp (fun v ↦ y (k, v)) (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)) _,
    nodeHead_decomp (fun v ↦ y (k, v)) (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)) _]
  ring

private lemma connMat_mulVec_pump
    [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [DecidableEq E_pipe] [DecidableEq E_pump]
    [Fintype V_c] [Fintype V_tank] [Fintype E_pipe] [Fintype E_pump]
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (z : ZCoord K V_tank E_pipe E_pump → ℝ) (y : Fin K × V_c → ℝ)
    (k : Fin K) (j : E_pump) (sgn : Fin 2) :
    (connMatA cfg *ᵥ y + connMatB cfg *ᵥ z) (Sum.inr (k, j, sgn)) -
        connRhs cfg (Sum.inr (k, j, sgn)) =
      sgnVal sgn *
        ((nodeHead (fun v ↦ y (k, v)) (Sum.elim (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)))
            (cfg.toNode (Sum.inr j)) -
          nodeHead (fun v ↦ y (k, v)) (Sum.elim (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)))
            (cfg.fromNode (Sum.inr j))) -
          ∑ i : Fin 4,
            (vspPlaneSpeedCoeff (cfg.vspGeom j) i * z (ZCoord.ssPump k j i) +
              vspPlaneFlowCoeff (cfg.vspGeom j) i * z (ZCoord.qqPump k j i) +
              vspPlaneInterceptCoeff (cfg.vspGeom j) i * z (ZCoord.aaPump k j i))) -
        (1 - z (ZCoord.nPump k j)) * cfg.uPump j := by
  have hA : (connMatA cfg *ᵥ y) (Sum.inr (k, j, sgn)) =
      sgnVal sgn *
        ((∑ v : V_c, nodeYCoeff (cfg.toNode (Sum.inr j)) v * y (k, v)) -
          (∑ v : V_c, nodeYCoeff (cfg.fromNode (Sum.inr j)) v * y (k, v))) := by
    simp only [mulVec, dotProduct, connMatA, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  have hB : (connMatB cfg *ᵥ z) (Sum.inr (k, j, sgn)) =
      sgnVal sgn *
        ((∑ v : V_tank, nodeTankCoeff (cfg.toNode (Sum.inr j)) v * z (ZCoord.hTank k v)) -
          (∑ v : V_tank, nodeTankCoeff (cfg.fromNode (Sum.inr j)) v * z (ZCoord.hTank k v)) -
          ∑ i : Fin 4,
            (vspPlaneSpeedCoeff (cfg.vspGeom j) i * z (ZCoord.ssPump k j i) +
              vspPlaneFlowCoeff (cfg.vspGeom j) i * z (ZCoord.qqPump k j i) +
              vspPlaneInterceptCoeff (cfg.vspGeom j) i * z (ZCoord.aaPump k j i))) +
        cfg.uPump j * z (ZCoord.nPump k j) := by
    change (∑ c : ZCoord K V_tank E_pipe E_pump, connMatB cfg (Sum.inr (k, j, sgn)) c * z c) = _
    simp only [Fintype.sum_sum_type, connMatB, Matrix.of_apply,
      zero_mul, Finset.sum_const_zero, zero_add]
    simp only [Fintype.sum_prod_type]
    have hT : (∑ x : Fin K, ∑ y_1 : V_tank,
        (if x = k then
          sgnVal sgn *
            (nodeTankCoeff (cfg.toNode (Sum.inr j)) y_1 -
              nodeTankCoeff (cfg.fromNode (Sum.inr j)) y_1)
        else 0) * z (ZCoord.hTank x y_1)) =
        sgnVal sgn *
          ((∑ v : V_tank, nodeTankCoeff (cfg.toNode (Sum.inr j)) v * z (ZCoord.hTank k v)) -
            (∑ v : V_tank, nodeTankCoeff (cfg.fromNode (Sum.inr j)) v *
              z (ZCoord.hTank k v))) := by
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
    have hN : (∑ x : Fin K, ∑ y_1 : E_pump,
        (if x = k ∧ y_1 = j then cfg.uPump j else 0) * z (ZCoord.nPump x y_1)) =
        cfg.uPump j * z (ZCoord.nPump k j) := by
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (by simp),
        Finset.sum_eq_single j (fun y_1 _ hy ↦ by simp [hy]) (by simp)]
      simp
    have hS : (∑ x : Fin K, ∑ y_1 : E_pump, ∑ i : Fin 4,
        (if x = k ∧ y_1 = j then
          -sgnVal sgn * vspPlaneSpeedCoeff (cfg.vspGeom j) i
        else 0) * z (ZCoord.ssPump x y_1 i)) =
        -sgnVal sgn * ∑ i : Fin 4,
          vspPlaneSpeedCoeff (cfg.vspGeom j) i * z (ZCoord.ssPump k j i) := by
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (by simp),
        Finset.sum_eq_single j (fun y_1 _ hy ↦ by simp [hy]) (by simp)]
      simp only [and_self, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    have hQ : (∑ x : Fin K, ∑ y_1 : E_pump, ∑ i : Fin 4,
        (if x = k ∧ y_1 = j then
          -sgnVal sgn * vspPlaneFlowCoeff (cfg.vspGeom j) i
        else 0) * z (ZCoord.qqPump x y_1 i)) =
        -sgnVal sgn * ∑ i : Fin 4,
          vspPlaneFlowCoeff (cfg.vspGeom j) i * z (ZCoord.qqPump k j i) := by
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (by simp),
        Finset.sum_eq_single j (fun y_1 _ hy ↦ by simp [hy]) (by simp)]
      simp only [and_self, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    have hAa : (∑ x : Fin K, ∑ y_1 : E_pump, ∑ i : Fin 4,
        (if x = k ∧ y_1 = j then
          -sgnVal sgn * vspPlaneInterceptCoeff (cfg.vspGeom j) i
        else 0) * z (ZCoord.aaPump x y_1 i)) =
        -sgnVal sgn * ∑ i : Fin 4,
          vspPlaneInterceptCoeff (cfg.vspGeom j) i * z (ZCoord.aaPump k j i) := by
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (by simp),
        Finset.sum_eq_single j (fun y_1 _ hy ↦ by simp [hy]) (by simp)]
      simp only [and_self, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    rw [hT, hN, hS, hQ, hAa, Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  rw [Pi.add_apply, hA, hB, connRhs,
    nodeHead_decomp (fun v ↦ y (k, v)) (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)) _,
    nodeHead_decomp (fun v ↦ y (k, v)) (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)) _]
  ring

private lemma isFeasible_ofZY_iff
    [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [DecidableEq E_pipe] [DecidableEq E_pump]
    [Fintype V_c] [Fintype V_tank]
    [Fintype E_pipe] [Fintype E_pump]
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (z : ZCoord K V_tank E_pipe E_pump → ℝ) (y : Fin K × V_c → ℝ) :
    cfg.IsFeasible (ofZY z y) ↔
      IsFeasibleZ cfg z ∧ connMatA cfg *ᵥ y + connMatB cfg *ᵥ z ≤ connRhs cfg := by
  have hpipe_iff : ∀ (k : Fin K) (e : E_pipe),
      (∀ sgn : Fin 2,
        (connMatA cfg *ᵥ y + connMatB cfg *ᵥ z) (Sum.inl (k, e, sgn)) ≤
          connRhs cfg (Sum.inl (k, e, sgn))) ↔
      (nodeHead (fun v ↦ y (k, v)) (Sum.elim (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)))
          (cfg.fromNode (Sum.inl e)) -
        nodeHead (fun v ↦ y (k, v)) (Sum.elim (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)))
          (cfg.toNode (Sum.inl e))) -
        ∑ i : Fin 3,
          (pipeSegSlope (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i *
              z (ZCoord.wwPipe k e i) +
            pipeSegIntercept (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2 i *
              z (ZCoord.bbPipe k e i)) = 0 := by
    intro k e
    have h0 := connMat_mulVec_pipe cfg z y k e 0
    have h1 := connMat_mulVec_pipe cfg z y k e 1
    simp only [sgnVal, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul] at h0 h1
    constructor
    · intro h
      have h0' := sub_nonpos.mpr (h 0)
      have h1' := sub_nonpos.mpr (h 1)
      linarith
    · intro heq sgn
      match sgn with
      | 0 => linarith [h0, heq]
      | 1 => linarith [h1, heq]
  have hpump_iff : ∀ (k : Fin K) (j : E_pump),
      (∀ sgn : Fin 2,
        (connMatA cfg *ᵥ y + connMatB cfg *ᵥ z) (Sum.inr (k, j, sgn)) ≤
          connRhs cfg (Sum.inr (k, j, sgn))) ↔
      IsVSPHeadBigM (cfg.vspGeom j) (cfg.uPump j) (z (ZCoord.nPump k j))
        (nodeHead (fun v ↦ y (k, v)) (Sum.elim (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)))
            (cfg.toNode (Sum.inr j)) -
          nodeHead (fun v ↦ y (k, v)) (Sum.elim (cfg.hRes k) (fun v ↦ z (ZCoord.hTank k v)))
            (cfg.fromNode (Sum.inr j)))
        (fun i ↦ z (ZCoord.aaPump k j i)) (fun i ↦ z (ZCoord.ssPump k j i))
        (fun i ↦ z (ZCoord.qqPump k j i)) := by
    intro k j
    have h0 := connMat_mulVec_pump cfg z y k j 0
    have h1 := connMat_mulVec_pump cfg z y k j 1
    simp only [sgnVal, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul] at h0 h1
    rw [isVSPHeadBigM_iff]
    constructor
    · intro h
      have h0' := sub_nonpos.mpr (h 0)
      have h1' := sub_nonpos.mpr (h 1)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩ sgn
      match sgn with
      | 0 => linarith [h0, hhi]
      | 1 => linarith [h1, hlo]
  constructor
  · rintro ⟨hmb, htank, hpipe, hpump, hpow, hhb, hfin⟩
    refine ⟨⟨hmb, htank, ?_, ?_, hpow, hhb, hfin⟩, ?_⟩
    · intro k e
      obtain ⟨hb, hbox, hq, hsb, _⟩ := hpipe k e
      exact ⟨hb, hbox, hq, hsb⟩
    · intro k j
      obtain ⟨hbox, _, hdom⟩ := hpump k j
      exact ⟨hbox, hdom⟩
    · rintro (⟨k, e, sgn⟩ | ⟨k, j, sgn⟩)
      · exact (hpipe_iff k e).mpr (hpipe k e).2.2.2.2 sgn
      · exact (hpump_iff k j).mpr (hpump k j).2.1 sgn
  · rintro ⟨⟨hmb, htank, hpipe, hpump, hpow, hhb, hfin⟩, hconn⟩
    refine ⟨hmb, htank, ?_, ?_, hpow, hhb, hfin⟩
    · intro k e
      obtain ⟨hb, hbox, hq, hsb⟩ := hpipe k e
      exact ⟨hb, hbox, hq, hsb, (hpipe_iff k e).mp (fun sgn ↦ hconn (Sum.inl (k, e, sgn)))⟩
    · intro k j
      obtain ⟨hbox, hdom⟩ := hpump k j
      exact ⟨hbox, (hpump_iff k j).mp (fun sgn ↦ hconn (Sum.inr (k, j, sgn))), hdom⟩

/-- **Existence of a global MILP optimum for the assembled water network.** Whenever the coupled
network MILP feasible set is nonempty, `cfg.objective` attains its global minimum on the feasible
set (without any auxiliary box bounds on connection-node heads `hConn`, which are projected out via
Fourier–Motzkin elimination). -/
theorem WaterNetworkMILPConfig.exists_isMinOn
    [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [Finite V_c] [Finite V_res] [Finite V_tank] [Fintype E_pipe] [Fintype E_pump]
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (hne : {st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump | cfg.IsFeasible st}.Nonempty) :
    ∃ st_star ∈ {st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump | cfg.IsFeasible st},
      IsMinOn cfg.objective
        {st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump | cfg.IsFeasible st} st_star := by
  classical
  let : Fintype V_c := Fintype.ofFinite V_c
  let : Fintype V_res := Fintype.ofFinite V_res
  let : Fintype V_tank := Fintype.ofFinite V_tank
  obtain ⟨ρ, _, T, _, _, hproj⟩ :=
    Matrix.FourierMotzkin.exists_projection (connMatA cfg) (connMatB cfg) (connRhs cfg)
  let Sproj : Set (ZCoord K V_tank E_pipe E_pump → ℝ) :=
    {z | ∃ y : Fin K × V_c → ℝ, cfg.IsFeasible (ofZY z y)}
  have hSproj_eq : Sproj =
      {z | IsFeasibleZ cfg z} ∩ {z | (T * connMatB cfg) *ᵥ z ≤ T *ᵥ connRhs cfg} := by
    ext z
    simp only [Sproj, Set.mem_inter_iff, Set.mem_ofPred_eq, isFeasible_ofZY_iff, exists_and_left]
    rw [hproj]
  have hclosed_fm : IsClosed {z : ZCoord K V_tank E_pipe E_pump → ℝ |
      (T * connMatB cfg) *ᵥ z ≤ T *ᵥ connRhs cfg} := by
    have heq : {z : ZCoord K V_tank E_pipe E_pump → ℝ |
        (T * connMatB cfg) *ᵥ z ≤ T *ᵥ connRhs cfg} =
        ⋂ r : ρ, {z | ((T * connMatB cfg) *ᵥ z) r ≤ (T *ᵥ connRhs cfg) r} := by
      ext z; simp [Pi.le_def]
    rw [heq]
    refine isClosed_iInter fun r ↦ isClosed_le ?_ continuous_const
    simp only [mulVec, dotProduct]
    fun_prop
  have hcomp_box : IsCompact
      (Set.pi Set.univ fun c : ZCoord K V_tank E_pipe E_pump ↦
        Set.Icc (zLo cfg c) (zHi cfg c)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcomp_Z : IsCompact {z : ZCoord K V_tank E_pipe E_pump → ℝ | IsFeasibleZ cfg z} :=
    hcomp_box.of_isClosed_subset (isClosed_feasibleZ cfg)
      fun _ hz ↦ mem_zBox_of_isFeasibleZ hz
  have hcomp_proj : IsCompact Sproj := by
    rw [hSproj_eq]
    exact hcomp_Z.inter_right hclosed_fm
  obtain ⟨st0, hst0⟩ := hne
  have hne_proj : Sproj.Nonempty :=
    ⟨toZVec st0, toYVec st0, by simpa [ofZY_toZVec_toYVec] using hst0⟩
  let objZ : (ZCoord K V_tank E_pipe E_pump → ℝ) → ℝ :=
    fun z ↦ ∑ k : Fin K, ∑ j : E_pump, z (ZCoord.pPump k j) * cfg.tariff k * cfg.dt
  have hcont_obj : Continuous objZ := by fun_prop
  obtain ⟨z_star, hz_star, hmin⟩ := hcomp_proj.exists_isMinOn hne_proj hcont_obj.continuousOn
  obtain ⟨y_star, hy_star⟩ := hz_star
  refine ⟨ofZY z_star y_star, hy_star, fun st hst ↦ ?_⟩
  have hmem : toZVec st ∈ Sproj := ⟨toYVec st, by simpa [ofZY_toZVec_toYVec] using hst⟩
  simpa [objZ, WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply, ofZY, toZVec] using
    hmin hmem

end GlobalOptimum

end CoupledNetworkMILP

/-! ### 5. Intended-Domain Non-Vacuity Witness for the Assembled Network MILP -/

section AssembledMILPWitness

/-- **Intended-domain non-vacuity witness for `WaterNetworkMILPConfig.IsFeasible`.** Constructs a
complete 2-step (`K = 2`) variable-speed pump water distribution network with `1` connection node
(demand node `0_c`), `1` fixed-head reservoir (`0_res`, head `200` m), `1` cylindrical storage
tank (`0_tank`, diameter `15` m, initial head `275` m), `1` pipe (`0_tank → 0_c` with symmetric
breakpoints `(q₁, q₂) = (1, 10)`), and `1` variable-speed pump (`0_res → 0_c` using
`ulanickiVSPBenchmark` at nominal point `(5, 1)`), verifying that all equality, inequality,
box-bound, terminal tank-level, and binary integrality constraints are jointly satisfied with
strictly positive pumping cost. -/
theorem waterNetworkMILP_oneTank_witness :
    let cfg : WaterNetworkMILPConfig 2 (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
      { hK := by decide
        fromNode := fun e ↦ match e with
          | Sum.inl _ => Sum.inr (Sum.inr 0)
          | Sum.inr _ => Sum.inr (Sum.inl 0)
        toNode := fun _ ↦ Sum.inl 0
        hRes := fun _ _ ↦ 200
        rPipe := fun _ ↦ 1 / 10
        bpPipe := fun _ ↦ { q1 := 1, q2 := 10 }
        vspGeom := fun _ ↦ ulanickiVSPBenchmark
        uPump := fun _ ↦ 200
        uPower := fun _ ↦ 500
        a3 := fun _ ↦ 0
        a2 := fun _ ↦ 0
        a1 := fun _ ↦ 1
        a0 := fun _ ↦ 10
        q0 := fun _ ↦ 5
        s0 := fun _ ↦ 1
        aTank := fun _ ↦ cylindricalTankArea 15
        hTankInit := fun _ ↦ 275
        hTankMin := fun _ _ ↦ 190
        hTankMax := fun _ _ ↦ 300
        deltaTank := fun _ ↦ 1
        demand := fun _ _ ↦ 5
        tariff := ![1, 2]
        dt := 1 }
    let st : WaterNetworkMILPState 2 (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
      { qPipe := fun _ _ ↦ 0
        qPump := fun _ _ ↦ 5
        hConn := fun _ _ ↦ 275
        hTank := fun _ _ ↦ 275
        pPump := fun _ _ ↦ 15
        nPump := fun _ _ ↦ 1
        sPump := fun _ _ ↦ 1
        wwPipe := fun _ _ ↦ ![0, 0, 0]
        bbPipe := fun _ _ ↦ ![0, 1, 0]
        aaPump := fun _ _ ↦ ![1, 0, 0, 0]
        ssPump := fun _ _ ↦ ![1, 0, 0, 0]
        qqPump := fun _ _ ↦ ![5, 0, 0, 0] }
    cfg.IsFeasible st ∧ cfg.objective st = 45 := by
  intro cfg st
  have hdd := ulanickiVSPBenchmark_plane_coeffs.2.1 0
  have hee := ulanickiVSPBenchmark_plane_coeffs.2.2.1 0
  have hff := ulanickiVSPBenchmark_plane_coeffs.2.2.2 0
  have hqMax := ulanickiVSPBenchmark_plane_coeffs.1
  have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [isNodalMassBalance_iff]
    intro k; ext v; fin_cases v
    simp [cfg, st, mulVec, dotProduct, Fintype.sum_sum_type,
      connIncidence_apply, ElectricalNetwork.directedIncidenceMatrix_apply]
  · intro v; fin_cases v
    rw [isTankDynamics_iff]
    refine ⟨by simp [cfg, st], fun k hk ↦ ?_⟩
    simp [cfg, st, mulVec, dotProduct, Fintype.sum_sum_type,
      fixedIncidence_apply, ElectricalNetwork.directedIncidenceMatrix_apply]
  · intro k e; fin_cases e
    rw [isLinearizedPipeStep_iff]
    refine ⟨?_, ?_, by rw [Fin.sum_univ_three]; norm_num [st],
      by rw [Fin.sum_univ_three]; norm_num [st], ?_⟩
    · rw [Optimization.isBinaryVec_iff]
      intro i; rw [Optimization.isBinary_iff]; fin_cases i <;> simp [st]
    · intro i; fin_cases i <;>
        norm_num [cfg, st, pipeSegLower_zero, pipeSegUpper_zero,
          pipeSegLower_one, pipeSegUpper_one, pipeSegLower_two, pipeSegUpper_two]
    · rw [Fin.sum_univ_three]
      simp only [cfg, st, nodeHead_inl, nodeHead_inr, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, pipeSegIntercept_one]
      ring
  · intro k j; fin_cases j
    rw [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff,
      isHomogenizedVSPDomain_iff]
    refine ⟨⟨Optimization.isBinary_one, ?_, by rw [Fin.sum_univ_four]; norm_num [st],
      by rw [Fin.sum_univ_four]; norm_num [st], by rw [Fin.sum_univ_four]; norm_num [st],
      fun i ↦ by
        fin_cases i <;>
          norm_num [cfg, st, ulanickiVSPBenchmark_sMin, ulanickiVSPBenchmark_sMax],
      fun i ↦ by
        change 0 ≤ st.qqPump k 0 i ∧ st.qqPump k 0 i ≤ st.aaPump k 0 i * ulanickiVSPBenchmark.qMax
        rw [hqMax]; fin_cases i <;> norm_num [st]⟩, ⟨?_, ?_⟩, fun i r ↦ ?_⟩
    · rw [Optimization.isBinaryVec_iff]
      intro i
      match i with
      | ⟨0, _⟩ => exact Optimization.isBinary_one
      | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exact Optimization.isBinary_zero
      | ⟨_ + 4, h⟩ => omega
    · rw [Fin.sum_univ_four]
      simp only [cfg, st, nodeHead_inl, nodeHead_inr, Sum.elim_inl, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hdd, hee, hff]
      norm_num
    · rw [Fin.sum_univ_four]
      simp only [cfg, st, nodeHead_inl, nodeHead_inr, Sum.elim_inl, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hdd, hee, hff]
      norm_num
    · by_cases hi0 : i = 0
      · subst hi0
        have hmem0 : (![(5 : ℝ), 1] : Fin 2 → ℝ) ∈
            convexHull ℝ {vspNomProj ulanickiVSPBenchmark,
              vspBoundaryProj ulanickiVSPBenchmark 0,
              vspBoundaryProj ulanickiVSPBenchmark (nextSeg 0)} := by
          have heq : (![(5 : ℝ), 1] : Fin 2 → ℝ) = vspNomProj ulanickiVSPBenchmark := by
            ext c; fin_cases c <;> rfl
          rw [heq]
          exact subset_convexHull ℝ _ (Or.inl rfl)
        have hpoly0 := (vspTriDomainMat_mulVec_add_offset_le_zero_iff
          isWellFormed_ulanickiVSPBenchmark 0 ![5, 1]).mpr hmem0 r
        simpa [cfg, st] using hpoly0
      · fin_cases i
        · contradiction
        all_goals simp [cfg, st, hv0, Matrix.mulVec_zero]
  · intro k j; fin_cases j
    rw [isPumpPowerBigU_iff]
    refine ⟨Optimization.isBinary_one, ?_, ?_, by norm_num [st], by norm_num [cfg, st]⟩ <;>
    · simp only [cfg, st, linPumpPowerFlowCoeff_apply, linPumpPowerSpeedCoeff_apply,
        linPumpPowerIntercept_apply]
      norm_num
  · intro k v; fin_cases k <;> fin_cases v <;> norm_num [cfg, st]
  · intro v; fin_cases v; norm_num [cfg, st]
  · simp only [WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, cfg, st, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end AssembledMILPWitness

end Papers.arxiv_2309_04715
