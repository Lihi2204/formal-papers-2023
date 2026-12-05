module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Filippi, Gianfranco Guastaroba,
   Lorenzo Peirano, and M. Grazia Speranza, "Incorporating time-dependent demand patterns in the
   optimal location of capacitated charging stations", arXiv:2301.05077 (v1),
   https://arxiv.org/abs/2301.05077v1. Original paper copyright (c) 2023 Carlo Filippi,
   Gianfranco Guastaroba, Lorenzo Peirano, and M. Grazia Speranza, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Single-Period Capacitated Charging Station Location Model (`SP-CFL`)

This module formalizes the shared network parameters, urban zone partitions, deployment
constraints, and single-period mixed-integer linear programming model (`SP-CFL`) for electric
vehicle charging station location over finite sets of demand nodes `I`, potential station locations
`J`, charger types `K`, and urban zones `L`.

## Main declarations

- `Papers.arxiv_2301_05077.ChargingNetwork`: Capacitated charging network parameters comprising
  demand-to-station travel distances, fixed station opening costs, per-charger installation costs,
  per-type and total station charger capacities, urban zone partitions of stations and demand
  nodes, and minimum zone charger-type shares.
- `Papers.arxiv_2301_05077.ChargingNetwork.zoneStations`,
  `Papers.arxiv_2301_05077.ChargingNetwork.zoneDemandNodes`: Zone fibers partitioning potential
  stations and demand nodes across urban zones (`pairwiseDisjoint_zoneStations`,
  `sum_zoneStations_eq_sum`, `pairwiseDisjoint_zoneDemandNodes`, `sum_zoneDemandNodes_eq_sum`).
- `Papers.arxiv_2301_05077.IsNonnegCosts`, `Papers.arxiv_2301_05077.infraCost`,
  `Papers.arxiv_2301_05077.IsDeploymentFeasible`: Cost nonnegativity, total opening and charger
  installation cost, and shared binary/integer deployment constraints across station capacities and
  zone charger-type shares.
- `Papers.arxiv_2301_05077.totalSPDemand`, `Papers.arxiv_2301_05077.spAvgDist`,
  `Papers.arxiv_2301_05077.spObjective`, `Papers.arxiv_2301_05077.IsSPFeasible`,
  `Papers.arxiv_2301_05077.IsSPOptimal`: Objective and MILP feasibility and optimality predicates
  for the single-period location model `SP-CFL`.
- `Papers.arxiv_2301_05077.IsSPFeasibleWithoutVUB`,
  `Papers.arxiv_2301_05077.IsSPLPRelaxFeasible`,
  `Papers.arxiv_2301_05077.IsSPLPRelaxWithoutVUB`: Variable-upper-bound (`x ≤ y`) redundancy in
  the MILP under positive node demands (`isSPFeasible_iff_withoutVUB_of_pos_demand`), failure of
  redundancy at zero demand (`exists_withoutVUB_not_isSPFeasible_of_zero_demand`), and strict
  polyhedral tightening of the continuous LP relaxation (`exists_spLPRelaxWithoutVUB_not_withVUB`).
- `Papers.arxiv_2301_05077.IsSPFeasible.totalSPDemand_le_sum_capacity`: Aggregate throughput
  bound showing total single-period demand never exceeds total installed horizon charging capacity.

## Source correspondence

- Problem parameters and shared decision variables: `\label{sec:Models}` (Section 3, lines 303–342)
  of `arXiv:2301.05077v1`.
- Single-period MILP `SP-CFL`: `\label{sec:SP-CFLP}` (Section 3.1, lines 343–412), objective
  `\label{M4:OF}`, constraints `\label{M4:C1}`–`\label{M4:C7}`, and LP relaxation comparison for
  `\label{M4:C5}` (lines 407–409).
- Aggregate capacity inequality: `\label{eq:total-sum}` (Section 4, lines 510–517).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05077

/-! ### Capacitated Charging Network and Urban Zone Partition -/

/-- Parameters of a capacitated electric vehicle charging station network over demand nodes `I`,
potential station locations `J`, charger types `K`, and urban zones `L`. -/
@[ext]
structure ChargingNetwork (I J K L : Type*) where
  /-- Travel distance `c i j` from demand node `i` to potential station `j`. -/
  travelDist : I → J → ℝ
  /-- Fixed cost `F j` of opening station `j`, excluding charger installation costs. -/
  openCost : J → ℝ
  /-- Cost `f j k` of installing one charger of type `k` at station `j`. -/
  installCost : J → K → ℝ
  /-- Maximum number `u j k` of chargers of type `k` that can be installed at station `j`. -/
  maxTypeChargers : J → K → ℕ
  /-- Maximum total number `u j` of chargers across all types at station `j`. -/
  maxTotalChargers : J → ℕ
  /-- Urban zone containing potential station `j`. -/
  stationZone : J → L
  /-- Urban zone containing demand node `i`. -/
  demandZone : I → L
  /-- Minimum required fraction `ρ ℓ k` of chargers in zone `ℓ` that are of type `k`. -/
  minZoneShare : L → K → ℝ

section ZonePartition

variable {I J K L : Type*}

/-- Finite set `A_ℓ` of potential stations belonging to urban zone `ℓ`. -/
noncomputable def ChargingNetwork.zoneStations [Fintype J]
    (net : ChargingNetwork I J K L) (ℓ : L) : Finset J :=
  @Finset.filter J (fun j ↦ net.stationZone j = ℓ) (fun _ ↦ Classical.propDecidable _) Finset.univ

theorem ChargingNetwork.zoneStations_def [Fintype J]
    (net : ChargingNetwork I J K L) (ℓ : L) :
    net.zoneStations ℓ =
      @Finset.filter J (fun j ↦ net.stationZone j = ℓ)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  rfl

@[simp, grind =]
theorem ChargingNetwork.mem_zoneStations_iff [Fintype J]
    (net : ChargingNetwork I J K L) (ℓ : L) (j : J) :
    j ∈ net.zoneStations ℓ ↔ net.stationZone j = ℓ := by
  simp [ChargingNetwork.zoneStations]

/-- Station sets associated with distinct urban zones are pairwise disjoint. -/
theorem ChargingNetwork.pairwiseDisjoint_zoneStations [Fintype J]
    (net : ChargingNetwork I J K L) :
    (Set.univ : Set L).PairwiseDisjoint net.zoneStations := by
  intro ℓ₁ _ ℓ₂ _ hne
  change Disjoint (net.zoneStations ℓ₁) (net.zoneStations ℓ₂)
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_zoneStations_iff] at hj₁ hj₂
  exact hne (hj₁.symm.trans hj₂)

/-- The urban zone station sets cover all potential station locations. -/
theorem ChargingNetwork.iUnion_coe_zoneStations [Fintype J]
    (net : ChargingNetwork I J K L) :
    (⋃ ℓ : L, (net.zoneStations ℓ : Set J)) = Set.univ := by
  ext j
  simp

/-- Summing a station quantity across all zones reproduces the sum over all stations. -/
theorem ChargingNetwork.sum_zoneStations_eq_sum {M : Type*} [AddCommMonoid M]
    [Fintype J] [Fintype L]
    (net : ChargingNetwork I J K L) (g : J → M) :
    (∑ ℓ : L, ∑ j ∈ net.zoneStations ℓ, g j) = ∑ j : J, g j := by
  classical
  have hcov : (Finset.univ : Finset L).biUnion net.zoneStations = Finset.univ := by
    ext j
    simp
  rw [← Finset.sum_biUnion, hcov]
  intro ℓ₁ _ ℓ₂ _ hne
  exact net.pairwiseDisjoint_zoneStations (Set.mem_univ ℓ₁) (Set.mem_univ ℓ₂) hne

/-- Finite set of demand nodes belonging to urban zone `ℓ`. -/
noncomputable def ChargingNetwork.zoneDemandNodes [Fintype I]
    (net : ChargingNetwork I J K L) (ℓ : L) : Finset I :=
  @Finset.filter I (fun i ↦ net.demandZone i = ℓ) (fun _ ↦ Classical.propDecidable _) Finset.univ

theorem ChargingNetwork.zoneDemandNodes_def [Fintype I]
    (net : ChargingNetwork I J K L) (ℓ : L) :
    net.zoneDemandNodes ℓ =
      @Finset.filter I (fun i ↦ net.demandZone i = ℓ)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  rfl

@[simp, grind =]
theorem ChargingNetwork.mem_zoneDemandNodes_iff [Fintype I]
    (net : ChargingNetwork I J K L) (ℓ : L) (i : I) :
    i ∈ net.zoneDemandNodes ℓ ↔ net.demandZone i = ℓ := by
  simp [ChargingNetwork.zoneDemandNodes]

/-- Demand-node sets associated with distinct urban zones are pairwise disjoint. -/
theorem ChargingNetwork.pairwiseDisjoint_zoneDemandNodes [Fintype I]
    (net : ChargingNetwork I J K L) :
    (Set.univ : Set L).PairwiseDisjoint net.zoneDemandNodes := by
  intro ℓ₁ _ ℓ₂ _ hne
  change Disjoint (net.zoneDemandNodes ℓ₁) (net.zoneDemandNodes ℓ₂)
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_zoneDemandNodes_iff] at hi₁ hi₂
  exact hne (hi₁.symm.trans hi₂)

/-- Summing a demand-node quantity across all zones reproduces the sum over all demand nodes. -/
theorem ChargingNetwork.sum_zoneDemandNodes_eq_sum {M : Type*} [AddCommMonoid M]
    [Fintype I] [Fintype L]
    (net : ChargingNetwork I J K L) (g : I → M) :
    (∑ ℓ : L, ∑ i ∈ net.zoneDemandNodes ℓ, g i) = ∑ i : I, g i := by
  classical
  have hcov : (Finset.univ : Finset L).biUnion net.zoneDemandNodes = Finset.univ := by
    ext i
    simp
  rw [← Finset.sum_biUnion, hcov]
  intro ℓ₁ _ ℓ₂ _ hne
  exact net.pairwiseDisjoint_zoneDemandNodes (Set.mem_univ ℓ₁) (Set.mem_univ ℓ₂) hne

/-- Nonnegativity of travel distances, station opening costs, and charger installation costs. -/
def IsNonnegCosts (net : ChargingNetwork I J K L) : Prop :=
  (∀ i j, 0 ≤ net.travelDist i j) ∧
    (∀ j, 0 ≤ net.openCost j) ∧
    (∀ j k, 0 ≤ net.installCost j k)

theorem isNonnegCosts_def (net : ChargingNetwork I J K L) :
    IsNonnegCosts net =
      ((∀ i j, 0 ≤ net.travelDist i j) ∧
        (∀ j, 0 ≤ net.openCost j) ∧
        (∀ j k, 0 ≤ net.installCost j k)) := by
  rfl

@[simp, grind =]
theorem isNonnegCosts_iff (net : ChargingNetwork I J K L) :
    IsNonnegCosts net ↔
      (∀ i j, 0 ≤ net.travelDist i j) ∧
        (∀ j, 0 ≤ net.openCost j) ∧
        (∀ j k, 0 ≤ net.installCost j k) := by
  rfl

end ZonePartition

/-! ### Shared Infrastructure Cost and Station Deployment Constraints -/

section Deployment

variable {I J K L : Type*} [Fintype J] [Fintype K]

/-- Total infrastructure deployment cost combining fixed station opening costs and charger
installation costs. -/
def infraCost (net : ChargingNetwork I J K L) (z : J → ℕ) (y : J → K → ℕ) : ℝ :=
  (∑ j : J, net.openCost j * (z j : ℝ)) +
    ∑ j : J, ∑ k : K, net.installCost j k * (y j k : ℝ)

theorem infraCost_def (net : ChargingNetwork I J K L) (z : J → ℕ) (y : J → K → ℕ) :
    infraCost net z y =
      (∑ j : J, net.openCost j * (z j : ℝ)) +
        ∑ j : J, ∑ k : K, net.installCost j k * (y j k : ℝ) := by
  rfl

@[simp, grind =]
theorem infraCost_zero (net : ChargingNetwork I J K L) :
    infraCost net 0 0 = 0 := by
  simp [infraCost]

/-- Under nonnegative opening and installation costs, total infrastructure cost is nonnegative. -/
theorem infraCost_nonneg {net : ChargingNetwork I J K L} (hcost : IsNonnegCosts net)
    (z : J → ℕ) (y : J → K → ℕ) :
    0 ≤ infraCost net z y := by
  rcases hcost with ⟨_, hopen, hinst⟩
  apply add_nonneg
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hopen j) (Nat.cast_nonneg (z j))
  · exact Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hinst j k) (Nat.cast_nonneg (y j k))

/-- Shared binary station-opening and integer charger-installation feasibility constraints:
binary opening variables `z_j ∈ {0, 1}`, per-type station capacity `y_{jk} ≤ u_{jk} z_j`, total
station capacity `∑_k y_{jk} ≤ u_j z_j`, and zone charger-type minimum share constraints
`ρ_{ℓk} ∑_{j ∈ A_ℓ} ∑_{k'} y_{jk'} ≤ ∑_{j ∈ A_ℓ} y_{jk}`. -/
def IsDeploymentFeasible
    (net : ChargingNetwork I J K L) (z : J → ℕ) (y : J → K → ℕ) : Prop :=
  (∀ j, z j = 0 ∨ z j = 1) ∧
    (∀ j k, y j k ≤ net.maxTypeChargers j k * z j) ∧
    (∀ j, (∑ k : K, y j k) ≤ net.maxTotalChargers j * z j) ∧
    (∀ ℓ k, net.minZoneShare ℓ k *
      (∑ j ∈ net.zoneStations ℓ, ∑ k' : K, (y j k' : ℝ)) ≤
        ∑ j ∈ net.zoneStations ℓ, (y j k : ℝ))

theorem isDeploymentFeasible_def
    (net : ChargingNetwork I J K L) (z : J → ℕ) (y : J → K → ℕ) :
    IsDeploymentFeasible net z y =
      ((∀ j, z j = 0 ∨ z j = 1) ∧ (∀ j k, y j k ≤ net.maxTypeChargers j k * z j) ∧
        (∀ j, (∑ k : K, y j k) ≤ net.maxTotalChargers j * z j) ∧
        (∀ ℓ k, net.minZoneShare ℓ k * (∑ j ∈ net.zoneStations ℓ, ∑ k' : K, (y j k' : ℝ)) ≤
          ∑ j ∈ net.zoneStations ℓ, (y j k : ℝ))) := by rfl

@[simp, grind =]
theorem isDeploymentFeasible_iff
    (net : ChargingNetwork I J K L) (z : J → ℕ) (y : J → K → ℕ) :
    IsDeploymentFeasible net z y ↔
      (∀ j, z j = 0 ∨ z j = 1) ∧ (∀ j k, y j k ≤ net.maxTypeChargers j k * z j) ∧
        (∀ j, (∑ k : K, y j k) ≤ net.maxTotalChargers j * z j) ∧
        (∀ ℓ k, net.minZoneShare ℓ k * (∑ j ∈ net.zoneStations ℓ, ∑ k' : K, (y j k' : ℝ)) ≤
          ∑ j ∈ net.zoneStations ℓ, (y j k : ℝ)) := by rfl

/-- Every feasible deployment installs zero chargers at an unopened station `z j = 0`. -/
theorem IsDeploymentFeasible.chargers_eq_zero_of_closed
    {net : ChargingNetwork I J K L} {z : J → ℕ} {y : J → K → ℕ}
    (hdep : IsDeploymentFeasible net z y) {j : J} (hz : z j = 0) (k : K) :
    y j k = 0 := by
  have hle := hdep.2.1 j k
  rw [hz, mul_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- At any feasible deployment, each charger count at station `j` is at most
`maxTypeChargers j k`. -/
theorem IsDeploymentFeasible.chargers_le_maxTypeChargers
    {net : ChargingNetwork I J K L} {z : J → ℕ} {y : J → K → ℕ}
    (hdep : IsDeploymentFeasible net z y) (j : J) (k : K) :
    y j k ≤ net.maxTypeChargers j k := by
  rcases hdep.1 j with hz | hz
  · simp [hdep.chargers_eq_zero_of_closed hz k]
  · simpa [hz] using hdep.2.1 j k

/-- At any feasible deployment, total chargers at station `j` are bounded by `maxTotalChargers`. -/
theorem IsDeploymentFeasible.sum_chargers_le_maxTotalChargers
    {net : ChargingNetwork I J K L} {z : J → ℕ} {y : J → K → ℕ}
    (hdep : IsDeploymentFeasible net z y) (j : J) :
    (∑ k : K, y j k) ≤ net.maxTotalChargers j := by
  rcases hdep.1 j with hz | hz
  · have hzero : ∀ k, y j k = 0 := hdep.chargers_eq_zero_of_closed hz
    simp [hzero]
  · simpa [hz] using hdep.2.2.1 j

/-- Whenever at least one charger is installed in zone `ℓ`, the minimum zone shares across all
charger types in zone `ℓ` sum to at most `1`. -/
theorem IsDeploymentFeasible.sum_minZoneShare_le_one
    {net : ChargingNetwork I J K L} {z : J → ℕ} {y : J → K → ℕ}
    (hdep : IsDeploymentFeasible net z y) {ℓ : L}
    (hpos : 0 < ∑ j ∈ net.zoneStations ℓ, ∑ k : K, y j k) :
    (∑ k : K, net.minZoneShare ℓ k) ≤ 1 := by
  let S : ℝ := ∑ j ∈ net.zoneStations ℓ, ∑ k' : K, (y j k' : ℝ)
  have hS_pos : 0 < S := by
    have hcast : (0 : ℝ) < ((∑ j ∈ net.zoneStations ℓ, ∑ k : K, y j k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hpos
    simpa [S, Nat.cast_sum] using hcast
  have hsum : (∑ k : K, net.minZoneShare ℓ k) * S ≤ S := by
    rw [Finset.sum_mul]
    calc
      ∑ k : K, net.minZoneShare ℓ k * S
          ≤ ∑ k : K, ∑ j ∈ net.zoneStations ℓ, (y j k : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ hdep.2.2.2 ℓ k
      _ = S := by
            dsimp [S]
            rw [Finset.sum_comm]
  exact le_of_mul_le_mul_right (by simpa using hsum) hS_pos

end Deployment

/-! ### Single-Period Model `SP-CFL` and LP Relaxation Comparison -/

section SinglePeriod

variable {I J K L : Type*}

/-- Total single-period charging demand across all demand nodes. -/
def totalSPDemand [Fintype I] (d : I → ℝ) : ℝ :=
  ∑ i : I, d i

theorem totalSPDemand_def [Fintype I] (d : I → ℝ) :
    totalSPDemand d = ∑ i : I, d i := by
  rfl

@[simp, grind =]
theorem totalSPDemand_zero [Fintype I] :
    totalSPDemand (0 : I → ℝ) = 0 := by
  simp [totalSPDemand]

/-- Total single-period demand is nonnegative when every node demand is nonnegative. -/
theorem totalSPDemand_nonneg [Fintype I] {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    0 ≤ totalSPDemand d :=
  Finset.sum_nonneg fun i _ ↦ hd i

/-- Average travel distance per unit of demand in the single-period model. -/
noncomputable def spAvgDist [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (x : I → J → K → ℝ) : ℝ :=
  (∑ i : I, d i * ∑ j : J, net.travelDist i j * ∑ k : K, x i j k) / totalSPDemand d

theorem spAvgDist_def [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (x : I → J → K → ℝ) :
    spAvgDist net d x =
      (∑ i : I, d i * ∑ j : J, net.travelDist i j * ∑ k : K, x i j k) / totalSPDemand d := by
  rfl

/-- Single-period average travel distance is nonnegative under nonnegative travel distances,
demands, and assignment fractions. -/
theorem spAvgDist_nonneg [Fintype I] [Fintype J] [Fintype K]
    {net : ChargingNetwork I J K L} (hcost : IsNonnegCosts net)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i)
    {x : I → J → K → ℝ} (hx : ∀ i j k, 0 ≤ x i j k) :
    0 ≤ spAvgDist net d x := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) <|
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hcost.1 i j) <|
        Finset.sum_nonneg fun k _ ↦ hx i j k
  · exact totalSPDemand_nonneg hd

/-- Objective function of the single-period charging location model `SP-CFL` with trade-off
weight `lam`. -/
noncomputable def spObjective [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (lam : ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) : ℝ :=
  lam * spAvgDist net d x + (1 - lam) * infraCost net z y

theorem spObjective_def [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (lam : ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    spObjective net d lam z y x =
      lam * spAvgDist net d x + (1 - lam) * infraCost net z y := by
  rfl

/-- For `lam ∈ [0, 1]`, nonnegative costs and demands, and nonnegative assignments, the
single-period objective is nonnegative. -/
theorem spObjective_nonneg [Fintype I] [Fintype J] [Fintype K]
    {net : ChargingNetwork I J K L} (hcost : IsNonnegCosts net)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (z : J → ℕ) (y : J → K → ℕ)
    {x : I → J → K → ℝ} (hx : ∀ i j k, 0 ≤ x i j k) :
    0 ≤ spObjective net d lam z y x := by
  apply add_nonneg
  · exact mul_nonneg hlam0 (spAvgDist_nonneg hcost hd hx)
  · exact mul_nonneg (sub_nonneg.mpr hlam1) (infraCost_nonneg hcost z y)

/-- Feasibility predicate for the single-period MILP `SP-CFL`, combining shared deployment
constraints with unit-box assignment fractions `x_{ijk} ∈ [0, 1]`, full demand satisfaction
`∑_{j,k} x_{ijk} = 1`, charger throughput capacity `∑_i d_i x_{ijk} ≤ p_k y_{jk}`, and variable
upper bounds `x_{ijk} ≤ y_{jk}`. -/
def IsSPFeasible [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) : Prop :=
  IsDeploymentFeasible net z y ∧
    (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
    (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
    (∀ j k, ∑ i : I, d i * x i j k ≤ p k * (y j k : ℝ)) ∧
    (∀ i j k, x i j k ≤ (y j k : ℝ))

theorem isSPFeasible_def [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    IsSPFeasible net d p z y x =
      (IsDeploymentFeasible net z y ∧ (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
        (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
        (∀ j k, ∑ i : I, d i * x i j k ≤ p k * (y j k : ℝ)) ∧
        (∀ i j k, x i j k ≤ (y j k : ℝ))) := by rfl

@[simp, grind =]
theorem isSPFeasible_iff [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    IsSPFeasible net d p z y x ↔
      IsDeploymentFeasible net z y ∧ (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
        (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
        (∀ j k, ∑ i : I, d i * x i j k ≤ p k * (y j k : ℝ)) ∧
        (∀ i j k, x i j k ≤ (y j k : ℝ)) := by rfl

/-- Single-period MILP feasibility predicate omitting the variable-upper-bound inequalities
`x_{ijk} ≤ y_{jk}`. -/
def IsSPFeasibleWithoutVUB [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) : Prop :=
  IsDeploymentFeasible net z y ∧ (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
    (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
    (∀ j k, ∑ i : I, d i * x i j k ≤ p k * (y j k : ℝ))

theorem isSPFeasibleWithoutVUB_def [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    IsSPFeasibleWithoutVUB net d p z y x =
      (IsDeploymentFeasible net z y ∧ (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
        (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
        (∀ j k, ∑ i : I, d i * x i j k ≤ p k * (y j k : ℝ))) := by rfl

@[simp, grind =]
theorem isSPFeasibleWithoutVUB_iff [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    IsSPFeasibleWithoutVUB net d p z y x ↔
      IsDeploymentFeasible net z y ∧ (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
        (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
        (∀ j k, ∑ i : I, d i * x i j k ≤ p k * (y j k : ℝ)) := by rfl

/-- Every `SP-CFL` feasible solution satisfies the formulation without variable upper bounds. -/
theorem IsSPFeasible.withoutVUB [Fintype I] [Fintype J] [Fintype K]
    {net : ChargingNetwork I J K L} {d : I → ℝ} {p : K → ℝ}
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net d p z y x) :
    IsSPFeasibleWithoutVUB net d p z y x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- When every demand node has strictly positive demand `0 < d i`, the variable-upper-bound
inequalities `x_{ijk} ≤ y_{jk}` are redundant in the integer formulation `SP-CFL`. -/
theorem isSPFeasible_iff_withoutVUB_of_pos_demand
    [Fintype I] [Fintype J] [Fintype K]
    {net : ChargingNetwork I J K L} {d : I → ℝ} (hd : ∀ i, 0 < d i)
    {p : K → ℝ} {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ} :
    IsSPFeasible net d p z y x ↔ IsSPFeasibleWithoutVUB net d p z y x := by
  constructor
  · exact IsSPFeasible.withoutVUB
  · rintro ⟨hdep, hbox, hsum, hcap⟩
    refine ⟨hdep, hbox, hsum, hcap, fun i j k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (y j k) with hy0 | hypos
    · have hle0 : ∑ i' : I, d i' * x i' j k ≤ 0 := by
        simpa [hy0] using hcap j k
      have hnonneg : ∀ i' ∈ (Finset.univ : Finset I), 0 ≤ d i' * x i' j k := fun i' _ ↦
        mul_nonneg (le_of_lt (hd i')) (hbox i' j k).1
      have hsum0 : ∑ i' : I, d i' * x i' j k = 0 :=
        le_antisymm hle0 (Finset.sum_nonneg hnonneg)
      have hterm0 : d i * x i j k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
      have hx0 : x i j k = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hd i))
      simp [hx0, hy0]
    · have hy1 : (1 : ℝ) ≤ (y j k : ℝ) := by exact_mod_cast hypos
      exact (hbox i j k).2.trans hy1

private def unitNetwork (I J K : Type*) (c : ℝ) : ChargingNetwork I J K (Fin 1) where
  travelDist := fun _ _ ↦ c
  openCost := fun _ ↦ 1
  installCost := fun _ _ ↦ 1
  maxTypeChargers := fun _ _ ↦ 1
  maxTotalChargers := fun _ ↦ 1
  stationZone := fun _ ↦ 0
  demandZone := fun _ ↦ 0
  minZoneShare := fun _ _ ↦ 0

/-- When a demand node has zero demand, omitting `x_{ijk} ≤ y_{jk}` strictly enlarges the integer
feasible set by allowing positive assignment fractions to unopened stations. -/
theorem exists_withoutVUB_not_isSPFeasible_of_zero_demand :
    ∃ (net : ChargingNetwork (Fin 1) (Fin 2) (Fin 1) (Fin 1))
      (d : Fin 1 → ℝ) (p : Fin 1 → ℝ)
      (z : Fin 2 → ℕ) (y : Fin 2 → Fin 1 → ℕ) (x : Fin 1 → Fin 2 → Fin 1 → ℝ),
      (∀ i, 0 ≤ d i) ∧ (∀ k, 0 < p k) ∧
      IsSPFeasibleWithoutVUB net d p z y x ∧ ¬ IsSPFeasible net d p z y x := by
  let net := unitNetwork (Fin 1) (Fin 2) (Fin 1) 0
  let d : Fin 1 → ℝ := fun _ ↦ 0
  let p : Fin 1 → ℝ := fun _ ↦ 1
  let z : Fin 2 → ℕ := fun j ↦ if j = 0 then 0 else 1
  let y : Fin 2 → Fin 1 → ℕ := fun j _ ↦ if j = 0 then 0 else 1
  let x : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ j _ ↦ if j = 0 then 1 else 0
  refine ⟨net, d, p, z, y, x, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp [z]
    · intro j k
      fin_cases j <;> fin_cases k <;> simp [net, unitNetwork, z, y]
    · intro j
      fin_cases j <;> simp [net, unitNetwork, z, y]
    · intro ℓ k
      fin_cases ℓ; fin_cases k
      dsimp only [net, unitNetwork]
      rw [zero_mul]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    · intro i j k
      fin_cases i; fin_cases j <;> fin_cases k <;> simp [x]
    · intro i
      fin_cases i
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      simp [huniv, x]
    · intro j k
      fin_cases j <;> fin_cases k <;> simp [d, p, y]
  · intro hfeas
    have hvub := hfeas.2.2.2.2 0 0 0
    norm_num [x, y] at hvub

/-- Continuous Linear Programming (LP) relaxation of `SP-CFL` including the variable-upper-bound
inequalities `x_{ijk} ≤ y_{jk}`, over fractional opening variables `zR : J → ℝ` and fractional
charger counts `yR : J → K → ℝ`. -/
def IsSPLPRelaxFeasible [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (zR : J → ℝ) (yR : J → K → ℝ) (x : I → J → K → ℝ) : Prop :=
  (∀ j, 0 ≤ zR j ∧ zR j ≤ 1) ∧
    (∀ j k, 0 ≤ yR j k ∧ yR j k ≤ (net.maxTypeChargers j k : ℝ) * zR j) ∧
    (∀ j, (∑ k : K, yR j k) ≤ (net.maxTotalChargers j : ℝ) * zR j) ∧
    (∀ ℓ k, net.minZoneShare ℓ k *
      (∑ j ∈ net.zoneStations ℓ, ∑ k' : K, yR j k') ≤
        ∑ j ∈ net.zoneStations ℓ, yR j k) ∧
    (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
    (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
    (∀ j k, ∑ i : I, d i * x i j k ≤ p k * yR j k) ∧
    (∀ i j k, x i j k ≤ yR j k)

theorem isSPLPRelaxFeasible_def [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (zR : J → ℝ) (yR : J → K → ℝ) (x : I → J → K → ℝ) :
    IsSPLPRelaxFeasible net d p zR yR x =
      ((∀ j, 0 ≤ zR j ∧ zR j ≤ 1) ∧
        (∀ j k, 0 ≤ yR j k ∧ yR j k ≤ (net.maxTypeChargers j k : ℝ) * zR j) ∧
        (∀ j, (∑ k : K, yR j k) ≤ (net.maxTotalChargers j : ℝ) * zR j) ∧
        (∀ ℓ k, net.minZoneShare ℓ k * (∑ j ∈ net.zoneStations ℓ, ∑ k' : K, yR j k') ≤
          ∑ j ∈ net.zoneStations ℓ, yR j k) ∧
        (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧ (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
        (∀ j k, ∑ i : I, d i * x i j k ≤ p k * yR j k) ∧ (∀ i j k, x i j k ≤ yR j k)) := by rfl

@[simp, grind =]
theorem isSPLPRelaxFeasible_iff [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (zR : J → ℝ) (yR : J → K → ℝ) (x : I → J → K → ℝ) :
    IsSPLPRelaxFeasible net d p zR yR x ↔
      (∀ j, 0 ≤ zR j ∧ zR j ≤ 1) ∧
        (∀ j k, 0 ≤ yR j k ∧ yR j k ≤ (net.maxTypeChargers j k : ℝ) * zR j) ∧
        (∀ j, (∑ k : K, yR j k) ≤ (net.maxTotalChargers j : ℝ) * zR j) ∧
        (∀ ℓ k, net.minZoneShare ℓ k * (∑ j ∈ net.zoneStations ℓ, ∑ k' : K, yR j k') ≤
          ∑ j ∈ net.zoneStations ℓ, yR j k) ∧
        (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧ (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
        (∀ j k, ∑ i : I, d i * x i j k ≤ p k * yR j k) ∧ (∀ i j k, x i j k ≤ yR j k) := by rfl

/-- Continuous LP relaxation of `SP-CFL` omitting the variable-upper-bound inequalities
`x_{ijk} ≤ y_{jk}`. -/
def IsSPLPRelaxWithoutVUB [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (zR : J → ℝ) (yR : J → K → ℝ) (x : I → J → K → ℝ) : Prop :=
  (∀ j, 0 ≤ zR j ∧ zR j ≤ 1) ∧
    (∀ j k, 0 ≤ yR j k ∧ yR j k ≤ (net.maxTypeChargers j k : ℝ) * zR j) ∧
    (∀ j, (∑ k : K, yR j k) ≤ (net.maxTotalChargers j : ℝ) * zR j) ∧
    (∀ ℓ k, net.minZoneShare ℓ k * (∑ j ∈ net.zoneStations ℓ, ∑ k' : K, yR j k') ≤
      ∑ j ∈ net.zoneStations ℓ, yR j k) ∧
    (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧ (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
    (∀ j k, ∑ i : I, d i * x i j k ≤ p k * yR j k)

theorem isSPLPRelaxWithoutVUB_def [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (zR : J → ℝ) (yR : J → K → ℝ) (x : I → J → K → ℝ) :
    IsSPLPRelaxWithoutVUB net d p zR yR x =
      ((∀ j, 0 ≤ zR j ∧ zR j ≤ 1) ∧
        (∀ j k, 0 ≤ yR j k ∧ yR j k ≤ (net.maxTypeChargers j k : ℝ) * zR j) ∧
        (∀ j, (∑ k : K, yR j k) ≤ (net.maxTotalChargers j : ℝ) * zR j) ∧
        (∀ ℓ k, net.minZoneShare ℓ k * (∑ j ∈ net.zoneStations ℓ, ∑ k' : K, yR j k') ≤
          ∑ j ∈ net.zoneStations ℓ, yR j k) ∧
        (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧ (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
        (∀ j k, ∑ i : I, d i * x i j k ≤ p k * yR j k)) := by rfl

@[simp, grind =]
theorem isSPLPRelaxWithoutVUB_iff [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ)
    (zR : J → ℝ) (yR : J → K → ℝ) (x : I → J → K → ℝ) :
    IsSPLPRelaxWithoutVUB net d p zR yR x ↔
      (∀ j, 0 ≤ zR j ∧ zR j ≤ 1) ∧
        (∀ j k, 0 ≤ yR j k ∧ yR j k ≤ (net.maxTypeChargers j k : ℝ) * zR j) ∧
        (∀ j, (∑ k : K, yR j k) ≤ (net.maxTotalChargers j : ℝ) * zR j) ∧
        (∀ ℓ k, net.minZoneShare ℓ k * (∑ j ∈ net.zoneStations ℓ, ∑ k' : K, yR j k') ≤
          ∑ j ∈ net.zoneStations ℓ, yR j k) ∧
        (∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧ (∀ i, ∑ j : J, ∑ k : K, x i j k = 1) ∧
        (∀ j k, ∑ i : I, d i * x i j k ≤ p k * yR j k) := by rfl

/-- Every MILP-feasible `SP-CFL` solution embeds into the continuous LP relaxation. -/
theorem IsSPFeasible.toLPRelax [Fintype I] [Fintype J] [Fintype K]
    {net : ChargingNetwork I J K L} {d : I → ℝ} {p : K → ℝ}
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net d p z y x) :
    IsSPLPRelaxFeasible net d p (fun j ↦ (z j : ℝ)) (fun j k ↦ (y j k : ℝ)) x := by
  rcases h with ⟨⟨hz, hytype, hytot, hzone⟩, hbox, hsum, hcap, hvub⟩
  refine ⟨fun j ↦ ⟨Nat.cast_nonneg _, ?_⟩, fun j k ↦ ⟨Nat.cast_nonneg _, ?_⟩,
    fun j ↦ ?_, hzone, hbox, hsum, hcap, hvub⟩
  · rcases hz j with h0 | h1
    · simp [h0]
    · simp [h1]
  · dsimp only
    exact_mod_cast hytype j k
  · dsimp only
    exact_mod_cast hytot j

/-- Every point of the LP relaxation with `x_{ijk} ≤ y_{jk}` belongs to the LP relaxation without
those inequalities. -/
theorem IsSPLPRelaxFeasible.withoutVUB [Fintype I] [Fintype J] [Fintype K]
    {net : ChargingNetwork I J K L} {d : I → ℝ} {p : K → ℝ}
    {zR : J → ℝ} {yR : J → K → ℝ} {x : I → J → K → ℝ}
    (h : IsSPLPRelaxFeasible net d p zR yR x) :
    IsSPLPRelaxWithoutVUB net d p zR yR x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- Even under strictly positive node demands and charger throughputs, the LP relaxation with
`x_{ijk} ≤ y_{jk}` is strictly tighter than the LP relaxation without `x_{ijk} ≤ y_{jk}`. -/
theorem exists_spLPRelaxWithoutVUB_not_withVUB :
    ∃ (net : ChargingNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (d : Fin 1 → ℝ) (p : Fin 1 → ℝ)
      (zR : Fin 1 → ℝ) (yR : Fin 1 → Fin 1 → ℝ) (x : Fin 1 → Fin 1 → Fin 1 → ℝ),
      (∀ i, 0 < d i) ∧ (∀ k, 0 < p k) ∧
      IsSPLPRelaxWithoutVUB net d p zR yR x ∧
      ¬ IsSPLPRelaxFeasible net d p zR yR x := by
  let net := unitNetwork (Fin 1) (Fin 1) (Fin 1) 1
  let d : Fin 1 → ℝ := fun _ ↦ 1
  let p : Fin 1 → ℝ := fun _ ↦ 4
  let zR : Fin 1 → ℝ := fun _ ↦ 1
  let yR : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 4
  let x : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  refine ⟨net, d, p, zR, yR, x, fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, ?_, ?_⟩
  · refine ⟨fun j ↦ ?_, fun j k ↦ ?_, fun j ↦ ?_, fun ℓ k ↦ ?_,
      fun i j k ↦ ?_, fun i ↦ ?_, fun j k ↦ ?_⟩
    · fin_cases j; simp [zR]
    · fin_cases j; fin_cases k; norm_num [net, unitNetwork, zR, yR]
    · fin_cases j; norm_num [net, unitNetwork, zR, yR]
    · fin_cases ℓ; fin_cases k; simp [net, unitNetwork, yR]
    · fin_cases i; fin_cases j; fin_cases k; simp [x]
    · fin_cases i; simp [x]
    · fin_cases j; fin_cases k; norm_num [d, p, yR, x]
  · intro hfeas
    have hvub := hfeas.2.2.2.2.2.2.2 0 0 0
    norm_num [x, yR] at hvub

/-- Global optimality predicate for the single-period MILP `SP-CFL`. -/
def IsSPOptimal [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ) (lam : ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) : Prop :=
  IsSPFeasible net d p z y x ∧
    ∀ z' y' x', IsSPFeasible net d p z' y' x' →
      spObjective net d lam z y x ≤ spObjective net d lam z' y' x'

theorem isSPOptimal_def [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ) (lam : ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    IsSPOptimal net d p lam z y x =
      (IsSPFeasible net d p z y x ∧
        ∀ z' y' x', IsSPFeasible net d p z' y' x' →
          spObjective net d lam z y x ≤ spObjective net d lam z' y' x') := by
  rfl

@[simp, grind =]
theorem isSPOptimal_iff [Fintype I] [Fintype J] [Fintype K]
    (net : ChargingNetwork I J K L) (d : I → ℝ) (p : K → ℝ) (lam : ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    IsSPOptimal net d p lam z y x ↔
      IsSPFeasible net d p z y x ∧
        ∀ z' y' x', IsSPFeasible net d p z' y' x' →
          spObjective net d lam z y x ≤ spObjective net d lam z' y' x' := by
  rfl

/-- Under full demand assignment, total single-period demand equals total weighted assigned demand
across all nodes. -/
theorem IsSPFeasible.totalSPDemand_eq_sum_assigned
    [Fintype I] [Fintype J] [Fintype K]
    {net : ChargingNetwork I J K L} {d : I → ℝ} {p : K → ℝ}
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net d p z y x) :
    totalSPDemand d = ∑ i : I, d i * ∑ j : J, ∑ k : K, x i j k := by
  simp [totalSPDemand, h.2.2.1]

/-- Under full demand assignment, total single-period demand equals total demand summed over all
stations and charger types. -/
theorem IsSPFeasible.totalSPDemand_eq_sum_station_type
    [Fintype I] [Fintype J] [Fintype K]
    {net : ChargingNetwork I J K L} {d : I → ℝ} {p : K → ℝ}
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net d p z y x) :
    totalSPDemand d = ∑ j : J, ∑ k : K, ∑ i : I, d i * x i j k := by
  rw [h.totalSPDemand_eq_sum_assigned]
  have h1 : (∑ i : I, d i * ∑ j : J, ∑ k : K, x i j k) =
      ∑ i : I, ∑ j : J, ∑ k : K, d i * x i j k := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  rw [h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

/-- For every feasible `SP-CFL` solution, total single-period demand is at most the aggregate
installed horizon charging capacity `∑_{j,k} p_k y_{jk}`. -/
theorem IsSPFeasible.totalSPDemand_le_sum_capacity
    [Fintype I] [Fintype J] [Fintype K]
    {net : ChargingNetwork I J K L} {d : I → ℝ} {p : K → ℝ}
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net d p z y x) :
    totalSPDemand d ≤ ∑ j : J, ∑ k : K, p k * (y j k : ℝ) := by
  rw [h.totalSPDemand_eq_sum_station_type]
  exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ h.2.2.2.1 j k

end SinglePeriod

end Papers.arxiv_2301_05077
