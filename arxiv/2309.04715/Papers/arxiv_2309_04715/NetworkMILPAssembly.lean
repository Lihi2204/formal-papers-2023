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

/-!
# Complete MILP Assembly, Symmetry Breaking, Tank Bounds, and Global Optimum Attainment

This module formalizes Section 2.3 (`\label{subsec:milp_formulation}`, lines 584–686) of Janus,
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
   `WaterNetworkMILPConfig.IsFeasible`), coordinate box compactness, global minimum attainment
   (`WaterNetworkMILPConfig.exists_isMinOn`), and a joint non-vacuity witness.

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
- Subsection 2.3.1 (`Objective`, line 593).
- Subsection 2.3.2 (`\label{subsubsec:symmetry_breaking}`, lines 604–627, Eqs.
  `\label{eq:pump_symmetry_constraint}`).
- Tables 1 and 2 (`\label{tab:equality_constraints}`,
  lines 628–672).
- Subsection 2.3.3 (`\label{subsubsec:lower_upper_bounds}`, lines 673–686).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2309_04715

/-! ### 1. Total Pumping Cost Objective -/

section Objective

/-- Total electricity pumping cost `TC = ∑_{k} ∑_{j ∈ E_pump} P_j(k) * T(k) * Δt` across a
`K`-step horizon (`\label{eq:total_cost}`, line 593). -/
def totalPumpingCost {K : ℕ} {E_pump : Type*} [Fintype E_pump]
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
across `K` time steps (`\label{eq:pump_symmetry_constraint}`, line 616):
`-n_{j+1}(k) + n_j(k) ≤ 0` for all `k : Fin K` and `j : Fin (m - 1)`. -/
def IsPumpGroupSymmetryBroken {K m : ℕ} (n : Fin K → Fin m → ℝ) : Prop :=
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
steps `k : Fin K` and tanks `j : V_tank` (`\label{subsubsec:lower_upper_bounds}`, Eq. (33)). -/
def IsTankHeadBounded {K : ℕ} {V_tank : Type*}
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
`h_{t,j}(K - 1) - h_{t,j}(0) ≤ δ_{h_{t,j}}` (`\label{eq:final_tank_level}`, line 625). -/
def IsFinalTankLevelEnforced {K : ℕ} {V_tank : Type*} (hK : 0 < K)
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

/-- Total number of equality constraints in Table 1 (`\label{tab:equality_constraints}`, lines
638–646): `n_n K` nodal mass-balance + `n_t K` tank head-flow + `3 n_p K` pipe segment equalities
+ `3 n_{pump} K` pump segment equalities. -/
def table1EqualityCount (n_n n_t n_p n_pump K : ℕ) : ℕ :=
  n_n * K + n_t * K + n_p * K + n_p * K + n_p * K + n_pump * K + n_pump * K + n_pump * K

/-- Simplified closed form `(n_n + n_t + 3 * n_p + 3 * n_pump) * K` for Table 1. -/
theorem table1EqualityCount_eq (n_n n_t n_p n_pump K : ℕ) :
    table1EqualityCount n_n n_t n_p n_pump K = (n_n + n_t + 3 * n_p + 3 * n_pump) * K := by
  unfold table1EqualityCount; ring

/-- Total number of inequality constraints in Table 2 (`\label{tab:inequality_constraints}`, lines
659–668): `(2 + 2 + 4 + 4 + 2 + 12) n_{pump} K + 3 n_p K + n_{groups}(n_{eq,pumps} - 1) K + n_t`. -/
def table2InequalityCount (n_p n_pump n_groups n_eq_pumps n_t K : ℕ) : ℕ :=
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
`K` time steps (`\label{subsec:milp_formulation}`, lines 273–278). -/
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
def objective (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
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

/-- **Complete coupled VSP network MILP feasibility predicate (`\label{subsec:milp_formulation}`,
Tables 1 & 2, Eqs. (4), (9)–(10), (15)–(30), (32)–(33)).** A state `st` is MILP-feasible for
`cfg` if and only if:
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
def IsFeasible (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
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
MILP-feasible schedule (`\label{subsubsec:lower_upper_bounds}`, Eq. (30)).** -/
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

private inductive MILPCoord (K : ℕ) (V_c V_tank E_pipe E_pump : Type*) where
  | qPipe : Fin K → E_pipe → MILPCoord K V_c V_tank E_pipe E_pump
  | qPump : Fin K → E_pump → MILPCoord K V_c V_tank E_pipe E_pump
  | hConn : Fin K → V_c → MILPCoord K V_c V_tank E_pipe E_pump
  | hTank : Fin K → V_tank → MILPCoord K V_c V_tank E_pipe E_pump
  | pPump : Fin K → E_pump → MILPCoord K V_c V_tank E_pipe E_pump
  | nPump : Fin K → E_pump → MILPCoord K V_c V_tank E_pipe E_pump
  | sPump : Fin K → E_pump → MILPCoord K V_c V_tank E_pipe E_pump
  | wwPipe : Fin K → E_pipe → Fin 3 → MILPCoord K V_c V_tank E_pipe E_pump
  | bbPipe : Fin K → E_pipe → Fin 3 → MILPCoord K V_c V_tank E_pipe E_pump
  | aaPump : Fin K → E_pump → Fin 4 → MILPCoord K V_c V_tank E_pipe E_pump
  | ssPump : Fin K → E_pump → Fin 4 → MILPCoord K V_c V_tank E_pipe E_pump
  | qqPump : Fin K → E_pump → Fin 4 → MILPCoord K V_c V_tank E_pipe E_pump

private def milpCoordEquiv (K : ℕ) (V_c V_tank E_pipe E_pump : Type*) :
    MILPCoord K V_c V_tank E_pipe E_pump ≃
      (Fin K × E_pipe) ⊕ (Fin K × E_pump) ⊕ (Fin K × V_c) ⊕ (Fin K × V_tank) ⊕
      (Fin K × E_pump) ⊕ (Fin K × E_pump) ⊕ (Fin K × E_pump) ⊕
      (Fin K × E_pipe × Fin 3) ⊕ (Fin K × E_pipe × Fin 3) ⊕
      (Fin K × E_pump × Fin 4) ⊕ (Fin K × E_pump × Fin 4) ⊕ (Fin K × E_pump × Fin 4) where
  toFun
    | .qPipe k e => Sum.inl (k, e)
    | .qPump k j => Sum.inr (Sum.inl (k, j))
    | .hConn k v => Sum.inr (Sum.inr (Sum.inl (k, v)))
    | .hTank k v => Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, v))))
    | .pPump k j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j)))))
    | .nPump k j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j))))))
    | .sPump k j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j)))))))
    | .wwPipe k e i =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, e, i))))))))
    | .bbPipe k e i =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inl (k, e, i)))))))))
    | .aaPump k j i =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inl (k, j, i))))))))))
    | .ssPump k j i =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j, i)))))))))))
    | .qqPump k j i =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j, i)))))))))))
  invFun
    | Sum.inl (k, e) => .qPipe k e
    | Sum.inr (Sum.inl (k, j)) => .qPump k j
    | Sum.inr (Sum.inr (Sum.inl (k, v))) => .hConn k v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, v)))) => .hTank k v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j))))) => .pPump k j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j)))))) => .nPump k j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j))))))) => .sPump k j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, e, i)))))))) =>
        .wwPipe k e i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl (k, e, i))))))))) =>
        .bbPipe k e i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inl (k, j, i)))))))))) =>
        .aaPump k j i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, j, i))))))))))) =>
        .ssPump k j i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j, i))))))))))) =>
        .qqPump k j i
  left_inv c := by cases c <;> rfl
  right_inv x := by
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

private def toCoordVec
    (st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump) :
    MILPCoord K V_c V_tank E_pipe E_pump → ℝ
  | .qPipe k e => st.qPipe k e
  | .qPump k j => st.qPump k j
  | .hConn k v => st.hConn k v
  | .hTank k v => st.hTank k v
  | .pPump k j => st.pPump k j
  | .nPump k j => st.nPump k j
  | .sPump k j => st.sPump k j
  | .wwPipe k e i => st.wwPipe k e i
  | .bbPipe k e i => st.bbPipe k e i
  | .aaPump k j i => st.aaPump k j i
  | .ssPump k j i => st.ssPump k j i
  | .qqPump k j i => st.qqPump k j i

private def ofCoordVec
    (x : MILPCoord K V_c V_tank E_pipe E_pump → ℝ) :
    WaterNetworkMILPState K V_c V_tank E_pipe E_pump where
  qPipe k e := x (.qPipe k e)
  qPump k j := x (.qPump k j)
  hConn k v := x (.hConn k v)
  hTank k v := x (.hTank k v)
  pPump k j := x (.pPump k j)
  nPump k j := x (.nPump k j)
  sPump k j := x (.sPump k j)
  wwPipe k e i := x (.wwPipe k e i)
  bbPipe k e i := x (.bbPipe k e i)
  aaPump k j i := x (.aaPump k j i)
  ssPump k j i := x (.ssPump k j i)
  qqPump k j i := x (.qqPump k j i)

private lemma ofCoordVec_toCoordVec (st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump) :
    ofCoordVec (toCoordVec st) = st := by
  cases st; rfl

private def coordLo (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (hConnMin : Fin K → V_c → ℝ) : MILPCoord K V_c V_tank E_pipe E_pump → ℝ
  | .qPipe _ e => -3 * (|(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|)
  | .qPump _ _ => 0
  | .hConn k v => hConnMin k v
  | .hTank k v => cfg.hTankMin k v
  | .pPump _ _ => 0
  | .nPump _ _ => 0
  | .sPump _ j => -4 * (|(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|)
  | .wwPipe _ e _ => -(|(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|)
  | .bbPipe _ _ _ => 0
  | .aaPump _ _ _ => 0
  | .ssPump _ j _ => -(|(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|)
  | .qqPump _ _ _ => 0

private noncomputable def coordHi (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (hConnMax : Fin K → V_c → ℝ) : MILPCoord K V_c V_tank E_pipe E_pump → ℝ
  | .qPipe _ e => 3 * (|(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|)
  | .qPump _ j => 4 * |(cfg.vspGeom j).qMax|
  | .hConn k v => hConnMax k v
  | .hTank k v => cfg.hTankMax k v
  | .pPump _ j => |cfg.uPower j|
  | .nPump _ _ => 1
  | .sPump _ j => 4 * (|(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|)
  | .wwPipe _ e _ => |(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|
  | .bbPipe _ _ _ => 1
  | .aaPump _ _ _ => 1
  | .ssPump _ j _ => |(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|
  | .qqPump _ j _ => |(cfg.vspGeom j).qMax|

private lemma isClosed_isBinary_apply {α : Type*} (c : α) :
    IsClosed {x : α → ℝ | Optimization.IsBinary (x c)} := by
  have heq : {x : α → ℝ | Optimization.IsBinary (x c)} =
      {x : α → ℝ | x c = 0} ∪ {x : α → ℝ | x c = 1} := by
    ext x; exact Optimization.isBinary_iff (x c)
  rw [heq]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))

private lemma continuous_nodeHead_ofCoordVec
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (k : Fin K) (u : V_c ⊕ (V_res ⊕ V_tank)) :
    Continuous fun x : MILPCoord K V_c V_tank E_pipe E_pump → ℝ ↦
      nodeHead ((ofCoordVec x).hConn k) (Sum.elim (cfg.hRes k) ((ofCoordVec x).hTank k)) u := by
  rcases u with v | r | v
  · exact continuous_apply (MILPCoord.hConn k v)
  · exact continuous_const
  · exact continuous_apply (MILPCoord.hTank k v)

private lemma continuous_sumElim_flow (k : Fin K) (u : E_pipe ⊕ E_pump) :
    Continuous fun x : MILPCoord K V_c V_tank E_pipe E_pump → ℝ ↦
      Sum.elim (fun e ↦ x (.qPipe k e)) (fun j ↦ x (.qPump k j)) u := by
  rcases u with e | j
  · exact continuous_apply (MILPCoord.qPipe k e)
  · exact continuous_apply (MILPCoord.qPump k j)

private lemma isClosed_pipeStepVec
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (k : Fin K) (e : E_pipe) :
    IsClosed {x : MILPCoord K V_c V_tank E_pipe E_pump → ℝ |
      IsLinearizedPipeStep (cfg.rPipe e) (cfg.bpPipe e).q1 (cfg.bpPipe e).q2
        ((ofCoordVec x).qPipe k e)
        (nodeHead ((ofCoordVec x).hConn k) (Sum.elim (cfg.hRes k) ((ofCoordVec x).hTank k))
          (cfg.fromNode (Sum.inl e)))
        (nodeHead ((ofCoordVec x).hConn k) (Sum.elim (cfg.hRes k) ((ofCoordVec x).hTank k))
          (cfg.toNode (Sum.inl e)))
        ((ofCoordVec x).wwPipe k e) ((ofCoordVec x).bbPipe k e)} := by
  simp only [isLinearizedPipeStep_iff, Optimization.isBinaryVec_iff, ofCoordVec,
    Set.ofPred_and, Set.ofPred_forall]
  have hf := continuous_nodeHead_ofCoordVec cfg k (cfg.fromNode (Sum.inl e))
  have ht := continuous_nodeHead_ofCoordVec cfg k (cfg.toNode (Sum.inl e))
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun i ↦ isClosed_isBinary_apply (MILPCoord.bbPipe k e i)
  · exact isClosed_iInter fun i ↦
      IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
        (isClosed_le (by fun_prop) (by fun_prop))
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_eq (hf.sub ht) (by fun_prop)

private lemma isClosed_vspStepVec
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (k : Fin K) (j : E_pump) :
    IsClosed {x : MILPCoord K V_c V_tank E_pipe E_pump → ℝ |
      IsLinearizedVSPStep (cfg.vspGeom j) (cfg.uPump j)
        ((ofCoordVec x).nPump k j) ((ofCoordVec x).sPump k j) ((ofCoordVec x).qPump k j)
        (nodeHead ((ofCoordVec x).hConn k) (Sum.elim (cfg.hRes k) ((ofCoordVec x).hTank k))
            (cfg.toNode (Sum.inr j)) -
          nodeHead ((ofCoordVec x).hConn k) (Sum.elim (cfg.hRes k) ((ofCoordVec x).hTank k))
            (cfg.fromNode (Sum.inr j)))
        ((ofCoordVec x).aaPump k j) ((ofCoordVec x).ssPump k j) ((ofCoordVec x).qqPump k j)} := by
  simp only [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff,
    isHomogenizedVSPDomain_iff, Optimization.isBinaryVec_iff, ofCoordVec,
    Set.ofPred_and, Set.ofPred_forall]
  have ht := continuous_nodeHead_ofCoordVec cfg k (cfg.toNode (Sum.inr j))
  have hf := continuous_nodeHead_ofCoordVec cfg k (cfg.fromNode (Sum.inr j))
  have hdh : Continuous fun x : MILPCoord K V_c V_tank E_pipe E_pump → ℝ ↦
      (nodeHead ((ofCoordVec x).hConn k) (Sum.elim (cfg.hRes k) ((ofCoordVec x).hTank k))
          (cfg.toNode (Sum.inr j)) -
        nodeHead ((ofCoordVec x).hConn k) (Sum.elim (cfg.hRes k) ((ofCoordVec x).hTank k))
          (cfg.fromNode (Sum.inr j))) -
        ∑ i : Fin 4,
          (vspPlaneSpeedCoeff (cfg.vspGeom j) i * x (.ssPump k j i) +
            vspPlaneFlowCoeff (cfg.vspGeom j) i * x (.qqPump k j i) +
            vspPlaneInterceptCoeff (cfg.vspGeom j) i * x (.aaPump k j i)) :=
    (ht.sub hf).sub (by fun_prop)
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))))
    · exact isClosed_isBinary_apply (MILPCoord.nPump k j)
    · exact isClosed_iInter fun i ↦ isClosed_isBinary_apply (MILPCoord.aaPump k j i)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i ↦
        IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
          (isClosed_le (by fun_prop) (by fun_prop))
    · exact isClosed_iInter fun i ↦
        IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
          (isClosed_le (by fun_prop) (by fun_prop))
  · exact IsClosed.inter (isClosed_le (by fun_prop) hdh) (isClosed_le hdh (by fun_prop))
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun r ↦ ?_
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact isClosed_le (by fun_prop) (by fun_prop)

private lemma isClosed_feasibleVec
    [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [Finite V_c] [Finite V_res] [Finite V_tank] [Fintype E_pipe] [Fintype E_pump]
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (hConnMin hConnMax : Fin K → V_c → ℝ) :
    IsClosed {x : MILPCoord K V_c V_tank E_pipe E_pump → ℝ |
      cfg.IsFeasible (ofCoordVec x) ∧
        hConnMin ≤ (ofCoordVec x).hConn ∧ (ofCoordVec x).hConn ≤ hConnMax} := by
  have : Fintype V_c := Classical.choice (nonempty_fintype V_c)
  have : Fintype V_res := Classical.choice (nonempty_fintype V_res)
  have : Fintype V_tank := Classical.choice (nonempty_fintype V_tank)
  unfold WaterNetworkMILPConfig.IsFeasible
  simp only [isNodalMassBalance_iff, isTankDynamics_iff, isPumpPowerBigU_iff,
    isTankHeadBounded_iff, isFinalTankLevelEnforced_iff, Pi.le_def, funext_iff,
    Set.ofPred_and, Set.ofPred_forall]
  have hflow : ∀ (k : Fin K) (u : E_pipe ⊕ E_pump),
      Continuous fun x : MILPCoord K V_c V_tank E_pipe E_pump → ℝ ↦
        Sum.elim (fun e ↦ x (.qPipe k e)) (fun j ↦ x (.qPump k j)) u :=
    fun k u ↦ continuous_sumElim_flow
      (V_c := V_c) (V_tank := V_tank) (E_pipe := E_pipe) (E_pump := E_pump) k u
  refine IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))))
    (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun k ↦ isClosed_iInter fun v ↦ isClosed_eq ?_ continuous_const
    simp only [mulVec, dotProduct, ofCoordVec]
    fun_prop
  · refine isClosed_iInter fun v ↦ IsClosed.inter
      (isClosed_eq (continuous_apply (MILPCoord.hTank ⟨0, cfg.hK⟩ v)) continuous_const)
      (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply (MILPCoord.hTank k v)) ?_)
    simp only [mulVec, dotProduct, ofCoordVec]
    fun_prop
  · exact isClosed_iInter fun k ↦ isClosed_iInter fun e ↦ isClosed_pipeStepVec cfg k e
  · exact isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ isClosed_vspStepVec cfg k j
  · simp only [ofCoordVec]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun j ↦
      IsClosed.inter (isClosed_isBinary_apply (MILPCoord.nPump k j))
        (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
          (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
            (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
              (isClosed_le (by fun_prop) (by fun_prop)))))
  · simp only [ofCoordVec]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun v ↦
      IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
        (isClosed_le (by fun_prop) (by fun_prop))
  · simp only [ofCoordVec]
    exact isClosed_iInter fun v ↦ isClosed_le (by fun_prop) (by fun_prop)
  · simp only [ofCoordVec]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun v ↦ isClosed_le (by fun_prop) (by fun_prop)
  · simp only [ofCoordVec]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun v ↦ isClosed_le (by fun_prop) (by fun_prop)

private lemma mem_coordBox_of_isFeasible
    [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [Fintype E_pipe] [Fintype E_pump]
    {cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump}
    {hConnMin hConnMax : Fin K → V_c → ℝ}
    {x : MILPCoord K V_c V_tank E_pipe E_pump → ℝ}
    (hx : cfg.IsFeasible (ofCoordVec x) ∧
      hConnMin ≤ (ofCoordVec x).hConn ∧ (ofCoordVec x).hConn ≤ hConnMax) :
    x ∈ Set.pi Set.univ
      (fun c ↦ Set.Icc (coordLo cfg hConnMin c) (coordHi cfg hConnMax c)) := by
  intro c _
  rcases hx with ⟨hfeas, hloC, hhiC⟩
  have hww : ∀ (k : Fin K) (e : E_pipe) (i : Fin 3),
      x (.wwPipe k e i) ∈ Set.Icc
        (-(|(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|))
        (|(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2|) := by
    intro k e i
    obtain ⟨hbb, hbox, _, _, _⟩ := hfeas.2.2.1 k e
    obtain ⟨hwl, hwu⟩ := hbox i
    have hbi := hbb i
    dsimp [ofCoordVec] at hbi hwl hwu
    have hq1 : -|(cfg.bpPipe e).q1| ≤ (cfg.bpPipe e).q1 ∧
        (cfg.bpPipe e).q1 ≤ |(cfg.bpPipe e).q1| := ⟨neg_abs_le _, le_abs_self _⟩
    have hq2 : -|(cfg.bpPipe e).q2| ≤ (cfg.bpPipe e).q2 ∧
        (cfg.bpPipe e).q2 ≤ |(cfg.bpPipe e).q2| := ⟨neg_abs_le _, le_abs_self _⟩
    have hnonneg : 0 ≤ |(cfg.bpPipe e).q1| + |(cfg.bpPipe e).q2| := by positivity
    obtain hb0 | hb1 := (Optimization.isBinary_iff (x (.bbPipe k e i))).mp hbi
    · rw [hb0, zero_mul] at hwl
      rw [hb0, zero_mul] at hwu
      exact ⟨by linarith, by linarith⟩
    · rw [hb1, one_mul] at hwl
      rw [hb1, one_mul] at hwu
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
      x (.ssPump k j i) ∈ Set.Icc
        (-(|(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|))
        (|(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax|) := by
    intro k j i
    obtain ⟨⟨_, haa, _, _, _, hb_ss, _⟩, _, _⟩ := hfeas.2.2.2.1 k j
    obtain ⟨hsl, hsu⟩ := hb_ss i
    have hai := haa i
    dsimp [ofCoordVec] at hai hsl hsu
    have hs1 : -|(cfg.vspGeom j).sMin| ≤ (cfg.vspGeom j).sMin ∧
        (cfg.vspGeom j).sMin ≤ |(cfg.vspGeom j).sMin| := ⟨neg_abs_le _, le_abs_self _⟩
    have hs2 : -|(cfg.vspGeom j).sMax| ≤ (cfg.vspGeom j).sMax ∧
        (cfg.vspGeom j).sMax ≤ |(cfg.vspGeom j).sMax| := ⟨neg_abs_le _, le_abs_self _⟩
    have hnonneg : 0 ≤ |(cfg.vspGeom j).sMin| + |(cfg.vspGeom j).sMax| := by positivity
    obtain ha0 | ha1 := (Optimization.isBinary_iff (x (.aaPump k j i))).mp hai
    · rw [ha0, zero_mul] at hsl
      rw [ha0, zero_mul] at hsu
      exact ⟨by linarith, by linarith⟩
    · rw [ha1, one_mul] at hsl
      rw [ha1, one_mul] at hsu
      exact ⟨by linarith, by linarith⟩
  have hqq : ∀ (k : Fin K) (j : E_pump) (i : Fin 4),
      x (.qqPump k j i) ∈ Set.Icc 0 |(cfg.vspGeom j).qMax| := by
    intro k j i
    obtain ⟨⟨_, haa, _, _, _, _, hb_qq⟩, _, _⟩ := hfeas.2.2.2.1 k j
    obtain ⟨hql, hqu⟩ := hb_qq i
    have hai := haa i
    dsimp [ofCoordVec] at hai hql hqu
    obtain ha0 | ha1 := (Optimization.isBinary_iff (x (.aaPump k j i))).mp hai
    · rw [ha0, zero_mul] at hqu
      exact ⟨hql, hqu.trans (abs_nonneg _)⟩
    · rw [ha1, one_mul] at hqu
      exact ⟨hql, hqu.trans (le_abs_self _)⟩
  cases c with
  | qPipe k e =>
      obtain ⟨_, _, hsum, _, _⟩ := hfeas.2.2.1 k e
      dsimp [ofCoordVec] at hsum
      have hqeq : x (.qPipe k e) = ∑ i : Fin 3, x (.wwPipe k e i) := sub_eq_zero.mp hsum
      simp only [coordLo, coordHi, Set.mem_Icc, hqeq, Fin.sum_univ_three]
      have h0 := hww k e 0; have h1 := hww k e 1; have h2 := hww k e 2
      exact ⟨by linarith [h0.1, h1.1, h2.1], by linarith [h0.2, h1.2, h2.2]⟩
  | qPump k j =>
      obtain ⟨⟨_, _, _, hsum, _, _, _⟩, _, _⟩ := hfeas.2.2.2.1 k j
      dsimp [ofCoordVec] at hsum
      have hqeq : x (.qPump k j) = ∑ i : Fin 4, x (.qqPump k j i) := sub_eq_zero.mp hsum
      simp only [coordLo, coordHi, Set.mem_Icc, hqeq, Fin.sum_univ_four]
      have h0 := hqq k j 0; have h1 := hqq k j 1; have h2 := hqq k j 2; have h3 := hqq k j 3
      exact ⟨by linarith [h0.1, h1.1, h2.1, h3.1], by linarith [h0.2, h1.2, h2.2, h3.2]⟩
  | hConn k v => exact ⟨hloC k v, hhiC k v⟩
  | hTank k v => exact hfeas.2.2.2.2.2.1 k v
  | pPump k j =>
      obtain ⟨hn, _, _, hp0, hpu⟩ := hfeas.2.2.2.2.1 k j
      dsimp [ofCoordVec] at hn hp0 hpu
      simp only [coordLo, coordHi, Set.mem_Icc]
      obtain hn0 | hn1 := (Optimization.isBinary_iff (x (.nPump k j))).mp hn
      · rw [hn0, zero_mul] at hpu
        exact ⟨hp0, hpu.trans (abs_nonneg _)⟩
      · rw [hn1, one_mul] at hpu
        exact ⟨hp0, hpu.trans (le_abs_self _)⟩
  | nPump k j =>
      have hn := (hfeas.2.2.2.2.1 k j).isBinary
      dsimp [ofCoordVec] at hn
      exact ⟨hn.nonneg, hn.le_one⟩
  | sPump k j =>
      obtain ⟨⟨_, _, hsum, _, _, _, _⟩, _, _⟩ := hfeas.2.2.2.1 k j
      dsimp [ofCoordVec] at hsum
      have hseq : x (.sPump k j) = ∑ i : Fin 4, x (.ssPump k j i) := sub_eq_zero.mp hsum
      simp only [coordLo, coordHi, Set.mem_Icc, hseq, Fin.sum_univ_four]
      have h0 := hss k j 0; have h1 := hss k j 1; have h2 := hss k j 2; have h3 := hss k j 3
      exact ⟨by linarith [h0.1, h1.1, h2.1, h3.1], by linarith [h0.2, h1.2, h2.2, h3.2]⟩
  | wwPipe k e i => exact hww k e i
  | bbPipe k e i =>
      have hb := (hfeas.2.2.1 k e).1 i
      dsimp [ofCoordVec] at hb
      exact ⟨hb.nonneg, hb.le_one⟩
  | aaPump k j i =>
      have ha := (hfeas.2.2.2.1 k j).1.2.1 i
      dsimp [ofCoordVec] at ha
      exact ⟨ha.nonneg, ha.le_one⟩
  | ssPump k j i => exact hss k j i
  | qqPump k j i => exact hqq k j i

/-- **Existence of a global MILP optimum for the assembled water network.** Whenever the coupled
network MILP feasible set intersected with finite connection-node head box bounds
`hConnMin ≤ st.hConn ≤ hConnMax` is nonempty, `cfg.objective` attains its global minimum on this
feasible set. -/
theorem WaterNetworkMILPConfig.exists_isMinOn
    [DecidableEq V_c] [DecidableEq V_res] [DecidableEq V_tank]
    [Finite V_c] [Finite V_res] [Finite V_tank] [Fintype E_pipe] [Fintype E_pump]
    (cfg : WaterNetworkMILPConfig K V_c V_res V_tank E_pipe E_pump)
    (hConnMin hConnMax : Fin K → V_c → ℝ)
    (hne : {st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump |
      cfg.IsFeasible st ∧ hConnMin ≤ st.hConn ∧ st.hConn ≤ hConnMax}.Nonempty) :
    ∃ st_star ∈ {st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump |
      cfg.IsFeasible st ∧ hConnMin ≤ st.hConn ∧ st.hConn ≤ hConnMax},
      IsMinOn cfg.objective
        {st : WaterNetworkMILPState K V_c V_tank E_pipe E_pump |
          cfg.IsFeasible st ∧ hConnMin ≤ st.hConn ∧ st.hConn ≤ hConnMax}
        st_star := by
  have : Fintype V_c := Classical.choice (nonempty_fintype V_c)
  have : Fintype V_res := Classical.choice (nonempty_fintype V_res)
  have : Fintype V_tank := Classical.choice (nonempty_fintype V_tank)
  have : Fintype (MILPCoord K V_c V_tank E_pipe E_pump) :=
    Fintype.ofEquiv _ (milpCoordEquiv K V_c V_tank E_pipe E_pump).symm
  let Svec : Set (MILPCoord K V_c V_tank E_pipe E_pump → ℝ) :=
    {x | cfg.IsFeasible (ofCoordVec x) ∧
      hConnMin ≤ (ofCoordVec x).hConn ∧ (ofCoordVec x).hConn ≤ hConnMax}
  have hcomp_box : IsCompact
      (Set.pi Set.univ fun c : MILPCoord K V_c V_tank E_pipe E_pump ↦
        Set.Icc (coordLo cfg hConnMin c) (coordHi cfg hConnMax c)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcomp : IsCompact Svec :=
    hcomp_box.of_isClosed_subset (isClosed_feasibleVec cfg hConnMin hConnMax)
      fun _ hx ↦ mem_coordBox_of_isFeasible hx
  obtain ⟨st0, hst0⟩ := hne
  have hne_vec : Svec.Nonempty :=
    ⟨toCoordVec st0, by simpa [Svec, ofCoordVec_toCoordVec] using hst0⟩
  let objVec : (MILPCoord K V_c V_tank E_pipe E_pump → ℝ) → ℝ :=
    fun x ↦ ∑ k : Fin K, ∑ j : E_pump, x (.pPump k j) * cfg.tariff k * cfg.dt
  have hcont_obj : Continuous objVec := by fun_prop
  obtain ⟨x_star, hx_star, hmin⟩ := hcomp.exists_isMinOn hne_vec hcont_obj.continuousOn
  refine ⟨ofCoordVec x_star, hx_star, fun st hst ↦ ?_⟩
  have hmem : toCoordVec st ∈ Svec := by simpa [Svec, ofCoordVec_toCoordVec] using hst
  simpa [objVec, WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply,
    ofCoordVec, toCoordVec] using hmin hmem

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
