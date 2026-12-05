module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Montemanni, Mauro Dell'Amico,
   Andrea Corsini, "Parallel drone scheduling vehicle routing problems with collective drones",
   arXiv:2307.03523, https://arxiv.org/abs/2307.03523. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SubtourElimination.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

/-!
# Problem Definitions for Parallel Drone Scheduling Vehicle Routing with Collective Drones

Formalizes the problem data, combinatorial schedules, and makespan objective for the Parallel Drone
Scheduling Traveling Salesman Problem with Collective Drones (PDSTSP-c) and its multi-truck
generalization, the Parallel Drone Scheduling Vehicle Routing Problem with Collective Drones
(PDSVRP-c), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03523.ProblemInstance`: problem data over a finite customer set `C` with
  depot `none : Option C`, truck-only customer subset `truckOnly` ($\mathcal{C}_{\mathcal{T}}$),
  drone fleet size `numDrones` ($m$), truck fleet size `numTrucks` ($s$), metric truck travel
  times `truckTime` ($t_{ij}$), feasible collective drone team bounds `minDrones` ($q_j$) and
  `maxDrones` ($p_j$), and collective drone round-trip mission durations `droneTime` ($\tau^k_j$).
- `Papers.arxiv_2307_03523.droneEligible`, `Papers.arxiv_2307_03523.IsSingleTruck`:
  drone-eligible customer set $\mathcal{C}_{\mathcal{F}} = \mathcal{C} \setminus
  \mathcal{C}_{\mathcal{T}}$ and single-truck PDSTSP-c predicate ($s = 1$).
- `Papers.arxiv_2307_03523.IsDroneNode`, `Papers.arxiv_2307_03523.droneNodes`:
  collective-drone network vertex membership predicate and finite vertex set
  $\mathcal{C}_{\mathcal{F}} \cup \{0\}$.
- `Papers.arxiv_2307_03523.truckRouteDuration`: truck tour duration defined via
  `Optimization.tourArcFlow`, with nonnegativity and path-sum decomposition lemmas.
- `Papers.arxiv_2307_03523.Schedule`: feasible combinatorial truck-and-collective-drone schedule
  with disjoint duplicate-free truck routes, exact customer partition between trucks and drone
  teams, collective team size matching, and non-overlapping synchronized drone missions.
- `Papers.arxiv_2307_03523.Schedule.makespan`: schedule completion time $\alpha$, with
  nonnegativity, lower-bound, and universal upper-bound characterization lemmas.
- `Papers.arxiv_2307_03523.figureOneInstance`, `Papers.arxiv_2307_03523.figureOneSchedule`:
  concrete 8-customer single-truck, 3-drone PDSTSP-c instance and feasible collective-drone
  schedule.

## Source correspondence

Corresponds to `PDSTSP-c404.tex` (`arXiv:2307.03523v1`):
- Figure 1: illustrative 8-customer PDSTSP-c example.
- Section 2.1: PDSTSP-c problem description.
- Section 3.1: PDSVRP-c multi-truck problem description.
-/

public section

namespace Papers.arxiv_2307_03523

open PaperLib

/-- Problem data for the Parallel Drone Scheduling Vehicle Routing Problem with Collective Drones
(PDSVRP-c), specializing to PDSTSP-c when `numTrucks = 1`.

The depot is represented by `none : Option C` and each customer `j : C` by `some j : Option C`.
Customers in `truckOnly` ($\mathcal{C}_{\mathcal{T}}$) cannot be served by drones; each remaining
customer `j ∉ truckOnly` ($\mathcal{C}_{\mathcal{F}}$) can be served by any team of `k` coupled
drones with `minDrones j ≤ k ≤ maxDrones j` in round-trip time `droneTime j k`. -/
structure ProblemInstance (C : Type*) [Fintype C] where
  /-- Set of customers $\mathcal{C}_{\mathcal{T}}$ that must be served by a truck. -/
  truckOnly : Set C
  /-- Number $m$ of homogeneous drones stationed at the depot. -/
  numDrones : ℕ
  /-- Number $s$ of homogeneous trucks stationed at the depot. -/
  numTrucks : ℕ
  /-- Truck travel times $t_{uv}$ on $V = \{0\} \cup \mathcal{C}$ (`none` is the depot $0$). -/
  truckTime : Option C → Option C → ℝ
  /-- Minimum collective drone team size $q_j$ required to serve customer $j$. -/
  minDrones : C → ℕ
  /-- Maximum collective drone team size $p_j$ allowed to serve customer $j$. -/
  maxDrones : C → ℕ
  /-- Round-trip drone mission duration $\tau^k_j$ for customer $j$ with $k$ coupled drones. -/
  droneTime : C → ℕ → ℝ
  /-- Truck travel times are nonnegative. -/
  truckTime_nonneg : ∀ u v, 0 ≤ truckTime u v
  /-- Zero truck travel time from any vertex to itself. -/
  truckTime_self : ∀ u, truckTime u u = 0
  /-- Triangle inequality $t_{uw} \le t_{uv} + t_{vw}$ for truck travel times. -/
  truckTime_triangle : ∀ u v w, truckTime u w ≤ truckTime u v + truckTime v w
  /-- Every drone-eligible customer has a valid nonempty interval $[q_j, p_j] \subseteq [1, m]$. -/
  droneBounds_valid :
    ∀ j ∉ truckOnly, 1 ≤ minDrones j ∧ minDrones j ≤ maxDrones j ∧ maxDrones j ≤ numDrones
  /-- Collective drone mission durations are nonnegative on every feasible team size. -/
  droneTime_nonneg :
    ∀ j ∉ truckOnly, ∀ k ∈ Finset.Icc (minDrones j) (maxDrones j), 0 ≤ droneTime j k

/-- The set $\mathcal{C}_{\mathcal{F}} = \mathcal{C} \setminus \mathcal{C}_{\mathcal{T}}$ of
customers eligible to be served by a collective drone team. -/
def droneEligible {C : Type*} [Fintype C] (inst : ProblemInstance C) : Set C :=
  inst.truckOnlyᶜ

/-- Definitional unfolding of `droneEligible`. -/
theorem droneEligible_def {C : Type*} [Fintype C] (inst : ProblemInstance C) :
    droneEligible inst = inst.truckOnlyᶜ := by
  unfold droneEligible
  rfl

/-- Membership in `droneEligible inst` characterizes customers outside `inst.truckOnly`. -/
@[simp]
theorem mem_droneEligible_iff {C : Type*} [Fintype C] (inst : ProblemInstance C) (j : C) :
    j ∈ droneEligible inst ↔ j ∉ inst.truckOnly := by
  rw [droneEligible_def]
  rfl

/-- Predicate identifying single-truck PDSTSP-c instances ($s = 1$). -/
def IsSingleTruck {C : Type*} [Fintype C] (inst : ProblemInstance C) : Prop :=
  inst.numTrucks = 1

/-- Definitional unfolding of `IsSingleTruck`. -/
theorem isSingleTruck_def {C : Type*} [Fintype C] (inst : ProblemInstance C) :
    IsSingleTruck inst = (inst.numTrucks = 1) := by
  unfold IsSingleTruck
  rfl

/-- `IsSingleTruck inst` holds if and only if `inst.numTrucks = 1`. -/
@[simp]
theorem isSingleTruck_iff {C : Type*} [Fintype C] (inst : ProblemInstance C) :
    IsSingleTruck inst ↔ inst.numTrucks = 1 := by
  rw [isSingleTruck_def]

/-- Vertex membership predicate for the collective-drone flow network
$\mathcal{C}_{\mathcal{F}} \cup \{0\}$: the depot `none` and every drone-eligible customer
`some j` with `j ∉ inst.truckOnly`. -/
def IsDroneNode {C : Type*} [Fintype C] (inst : ProblemInstance C) (a : Option C) : Prop :=
  ∀ j, a = some j → j ∉ inst.truckOnly

/-- Definitional unfolding of `IsDroneNode`. -/
theorem isDroneNode_def {C : Type*} [Fintype C] (inst : ProblemInstance C) (a : Option C) :
    IsDroneNode inst a = (∀ j, a = some j → j ∉ inst.truckOnly) := by
  unfold IsDroneNode
  rfl

/-- Characterization of `IsDroneNode` via customer projections. -/
@[grind =]
theorem isDroneNode_iff {C : Type*} [Fintype C] (inst : ProblemInstance C) (a : Option C) :
    IsDroneNode inst a ↔ ∀ j, a = some j → j ∉ inst.truckOnly := by
  rw [isDroneNode_def]

/-- The depot `none` always belongs to the collective-drone flow network. -/
@[simp]
theorem isDroneNode_none {C : Type*} [Fintype C] (inst : ProblemInstance C) :
    IsDroneNode inst none := by
  simp [isDroneNode_iff]

/-- A customer vertex `some j` belongs to the collective-drone flow network iff
`j ∉ inst.truckOnly`. -/
@[simp]
theorem isDroneNode_some_iff {C : Type*} [Fintype C] (inst : ProblemInstance C) (j : C) :
    IsDroneNode inst (some j) ↔ j ∉ inst.truckOnly := by
  simp [isDroneNode_iff]

/-- The finite set of vertices $\mathcal{C}_{\mathcal{F}} \cup \{0\}$ in the drone network. -/
noncomputable def droneNodes {C : Type*} [Fintype C] (inst : ProblemInstance C) :
    Finset (Option C) :=
  @Finset.filter (Option C) (IsDroneNode inst) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `droneNodes`. -/
theorem droneNodes_def {C : Type*} [Fintype C] (inst : ProblemInstance C) :
    droneNodes inst =
      @Finset.filter (Option C) (IsDroneNode inst) (Classical.decPred _) Finset.univ := by
  unfold droneNodes
  rfl

/-- Membership in `droneNodes inst` characterizes `IsDroneNode inst a`. -/
@[simp, grind =]
theorem mem_droneNodes_iff {C : Type*} [Fintype C] (inst : ProblemInstance C) (a : Option C) :
    a ∈ droneNodes inst ↔ IsDroneNode inst a := by
  rw [droneNodes_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ a, h⟩⟩

/-- Total duration of a closed truck tour `0 → L[0] → … → L[k - 1] → 0`, equal to `0` when `L`
is empty and `∑ a, ∑ b, inst.truckTime a b * Optimization.tourArcFlow L a b` otherwise. -/
noncomputable def truckRouteDuration {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (L : List C) : ℝ :=
  match L with
  | [] => 0
  | _ :: _ =>
      ∑ a : Option C, ∑ b : Option C,
        inst.truckTime a b * Optimization.tourArcFlow L a b

/-- Definitional unfolding of `truckRouteDuration`. -/
theorem truckRouteDuration_def {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (L : List C) :
    truckRouteDuration inst L =
      match L with
      | [] => 0
      | _ :: _ =>
          ∑ a : Option C, ∑ b : Option C,
            inst.truckTime a b * Optimization.tourArcFlow L a b := by
  unfold truckRouteDuration
  rfl

/-- An empty truck route has duration `0`. -/
@[simp]
theorem truckRouteDuration_nil {C : Type*} [Fintype C] (inst : ProblemInstance C) :
    truckRouteDuration inst [] = 0 := by
  rw [truckRouteDuration_def]

/-- On any nonempty customer sequence `L`, `truckRouteDuration inst L` equals the arc-flow weighted
sum of truck travel times. -/
theorem truckRouteDuration_of_ne_nil {C : Type*} [Fintype C]
    (inst : ProblemInstance C) {L : List C} (hne : L ≠ []) :
    truckRouteDuration inst L =
      ∑ a : Option C, ∑ b : Option C,
        inst.truckTime a b * Optimization.tourArcFlow L a b := by
  rw [truckRouteDuration_def]
  cases L with
  | nil => exact (hne rfl).elim
  | cons _ _ => rfl

/-- Every truck route has nonnegative total travel duration. -/
theorem truckRouteDuration_nonneg {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (L : List C) :
    0 ≤ truckRouteDuration inst L := by
  cases L with
  | nil => simp
  | cons x xs =>
      rw [truckRouteDuration_of_ne_nil inst (List.cons_ne_nil x xs)]
      refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
      exact mul_nonneg (inst.truckTime_nonneg a b) (Optimization.isBinary_tourArcFlow _ a b).nonneg

/-- Path-sum decomposition of `truckRouteDuration inst L` for a nonempty duplicate-free route `L`:
depot-to-first-customer time, consecutive customer leg times, and last-customer-to-depot time. -/
theorem truckRouteDuration_eq_path_sum {C : Type*} [Fintype C]
    (inst : ProblemInstance C) {L : List C} (hne : L ≠ []) (hnd : L.Nodup) :
    truckRouteDuration inst L =
      inst.truckTime none (some (L.head hne)) +
        (∑ k ∈ Finset.range (L.length - 1),
          if hk : k + 1 < L.length then
            inst.truckTime (some L[k]) (some L[k + 1])
          else 0) +
        inst.truckTime (some (L.getLast hne)) none := by
  rw [truckRouteDuration_of_ne_nil inst hne,
    Optimization.sum_tourArcFlow_weight_split hne hnd inst.truckTime]

/-- Closed-walk decomposition of `truckRouteDuration inst L` along `Optimization.tourNodes L` for
any nonempty duplicate-free customer sequence `L`. -/
theorem truckRouteDuration_eq_tourNodes_sum {C : Type*} [Fintype C]
    (inst : ProblemInstance C) {L : List C} (hne : L ≠ []) (hnd : L.Nodup) :
    truckRouteDuration inst L =
      ∑ k ∈ Finset.range (L.length + 1),
        if hk : k + 1 < (Optimization.tourNodes L).length then
          inst.truckTime
            ((Optimization.tourNodes L)[k]'(by omega))
            ((Optimization.tourNodes L)[k + 1]'hk)
        else 0 := by
  rw [truckRouteDuration_of_ne_nil inst hne,
    Optimization.sum_tourArcFlow_weight hnd inst.truckTime]

/-- Duration of a single-customer truck route `[i]` is `t_{0,i} + t_{i,0}`. -/
theorem truckRouteDuration_singleton {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (i : C) :
    truckRouteDuration inst [i] =
      inst.truckTime none (some i) + inst.truckTime (some i) none := by
  rw [truckRouteDuration_eq_path_sum inst (List.cons_ne_nil i []) (List.nodup_singleton i)]
  simp

/-- Duration of a two-customer truck route `[i, j]` (`i ≠ j`) is `t_{0,i} + t_{i,j} + t_{j,0}`. -/
theorem truckRouteDuration_pair {C : Type*} [Fintype C]
    (inst : ProblemInstance C) {i j : C} (hij : i ≠ j) :
    truckRouteDuration inst [i, j] =
      inst.truckTime none (some i) +
        inst.truckTime (some i) (some j) +
        inst.truckTime (some j) none := by
  have hnd : [i, j].Nodup := by simp [hij]
  rw [truckRouteDuration_eq_path_sum inst (List.cons_ne_nil i [j]) hnd]
  simp

/-- Feasible combinatorial schedule for a PDSVRP-c (or PDSTSP-c) instance `inst`.

Each truck `r : Fin inst.numTrucks` executes an elementary tour `truckRoute r` starting and ending
at the depot (empty if unused). Each customer `j : C` is either visited by a unique truck
(`droneTeamSize j = 0`) or served by a synchronized team of `droneTeamSize j ∈ [q_j, p_j]` drones
completing at time `completionTime j ≥ τ^{k_j}_j`, with no individual drone overlapping across two
distinct missions. -/
structure Schedule {C : Type*} [Fintype C] (inst : ProblemInstance C) where
  /-- Ordered customer tour assigned to each truck `r` (empty if the truck stays at the depot). -/
  truckRoute : Fin inst.numTrucks → List C
  /-- Collective drone team size `k_j` serving customer `j` (`0` if served by a truck). -/
  droneTeamSize : C → ℕ
  /-- Assignment indicator: `droneAssigned d j = true` iff drone `d` participates in mission `j`. -/
  droneAssigned : Fin inst.numDrones → C → Bool
  /-- Service completion time `T_j` of customer `j`. -/
  completionTime : C → ℝ
  /-- Each truck visits every customer on its route at most once. -/
  truckRoute_nodup : ∀ r, (truckRoute r).Nodup
  /-- Distinct trucks visit disjoint sets of customers. -/
  truckRoute_disjoint : ∀ r₁ r₂, r₁ ≠ r₂ → List.Disjoint (truckRoute r₁) (truckRoute r₂)
  /-- Every truck-only customer `j ∈ truckOnly` is served by some truck. -/
  truckOnly_served : ∀ j ∈ inst.truckOnly, ∃ r, j ∈ truckRoute r
  /-- Exact partition between truck service (`droneTeamSize j = 0`) and valid collective drone
  service (`j ∉ truckOnly` and `minDrones j ≤ droneTeamSize j ≤ maxDrones j`). -/
  customer_partition :
    ∀ j : C,
      ((∃ r, j ∈ truckRoute r) ↔ droneTeamSize j = 0) ∧
        (droneTeamSize j ≠ 0 →
          j ∉ inst.truckOnly ∧
            inst.minDrones j ≤ droneTeamSize j ∧
            droneTeamSize j ≤ inst.maxDrones j)
  /-- The number of drones assigned to customer `j` equals `droneTeamSize j`. -/
  droneAssigned_count :
    ∀ j : C, (Finset.univ.filter fun d ↦ droneAssigned d j = true).card = droneTeamSize j
  /-- Service completion times are nonnegative. -/
  completionTime_nonneg : ∀ j : C, 0 ≤ completionTime j
  /-- Any drone-served customer completes no earlier than its collective mission duration. -/
  completionTime_ge_droneTime :
    ∀ j : C, droneTeamSize j ≠ 0 → inst.droneTime j (droneTeamSize j) ≤ completionTime j
  /-- Synchronization and non-overlap: any drone `d` serving distinct customers `i ≠ j` executes
  their round-trip missions sequentially without time overlap. -/
  drone_sync_nonoverlap :
    ∀ d : Fin inst.numDrones, ∀ i j : C, i ≠ j →
      droneAssigned d i = true → droneAssigned d j = true →
      completionTime i + inst.droneTime j (droneTeamSize j) ≤ completionTime j ∨
        completionTime j + inst.droneTime i (droneTeamSize i) ≤ completionTime i

namespace Schedule

/-- If customer `j` is visited by a truck route, its collective drone team size is `0`. -/
theorem droneTeamSize_eq_zero_of_mem_truckRoute {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {r : Fin inst.numTrucks} {j : C}
    (hj : j ∈ sched.truckRoute r) :
    sched.droneTeamSize j = 0 :=
  (sched.customer_partition j).1.mp ⟨r, hj⟩

/-- Every truck-only customer has `droneTeamSize j = 0`. -/
theorem droneTeamSize_eq_zero_of_mem_truckOnly {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {j : C} (hj : j ∈ inst.truckOnly) :
    sched.droneTeamSize j = 0 := by
  obtain ⟨r, hr⟩ := sched.truckOnly_served j hj
  exact sched.droneTeamSize_eq_zero_of_mem_truckRoute hr

/-- If `sched.droneTeamSize j ≠ 0`, then no truck visits customer `j`. -/
theorem not_mem_truckRoute_of_droneTeamSize_ne_zero {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {j : C}
    (hj : sched.droneTeamSize j ≠ 0) (r : Fin inst.numTrucks) :
    j ∉ sched.truckRoute r := fun hr ↦
  hj (sched.droneTeamSize_eq_zero_of_mem_truckRoute hr)

/-- Any customer visited by two truck routes is visited by the same truck. -/
theorem unique_truckRoute {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {r₁ r₂ : Fin inst.numTrucks} {j : C}
    (h₁ : j ∈ sched.truckRoute r₁) (h₂ : j ∈ sched.truckRoute r₂) :
    r₁ = r₂ := by
  by_contra hne
  exact sched.truckRoute_disjoint r₁ r₂ hne h₁ h₂

/-- Schedule makespan $\alpha$: the maximum of `0`, all truck route durations, and all active
collective drone mission completion times. -/
noncomputable def makespan {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) : ℝ :=
  max
    (Finset.univ.fold max (0 : ℝ) fun r : Fin inst.numTrucks ↦
      truckRouteDuration inst (sched.truckRoute r))
    ((Finset.univ.filter fun j : C ↦ sched.droneTeamSize j ≠ 0).fold max (0 : ℝ) fun j ↦
      sched.completionTime j)

/-- Definitional unfolding of `Schedule.makespan`. -/
theorem makespan_def {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) :
    sched.makespan =
      max
        (Finset.univ.fold max (0 : ℝ) fun r : Fin inst.numTrucks ↦
          truckRouteDuration inst (sched.truckRoute r))
        ((Finset.univ.filter fun j : C ↦ sched.droneTeamSize j ≠ 0).fold max (0 : ℝ) fun j ↦
          sched.completionTime j) := by
  unfold makespan
  rfl

/-- The makespan of any schedule is nonnegative. -/
theorem makespan_nonneg {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) :
    0 ≤ sched.makespan := by
  rw [makespan_def]
  exact le_max_of_le_left ((Finset.le_fold_max 0).mpr (Or.inl le_rfl))

/-- Every truck route duration is bounded above by the schedule makespan. -/
theorem truckRouteDuration_le_makespan {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (r : Fin inst.numTrucks) :
    truckRouteDuration inst (sched.truckRoute r) ≤ sched.makespan := by
  rw [makespan_def]
  exact le_max_of_le_left
    ((Finset.le_fold_max _).mpr (Or.inr ⟨r, Finset.mem_univ r, le_rfl⟩))

/-- Every drone-served customer completion time is bounded above by the schedule makespan. -/
theorem completionTime_le_makespan {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {j : C}
    (hj : sched.droneTeamSize j ≠ 0) :
    sched.completionTime j ≤ sched.makespan := by
  rw [makespan_def]
  exact le_max_of_le_right
    ((Finset.le_fold_max _).mpr
      (Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, le_rfl⟩))

/-- Any nonnegative real `M` bounding all truck route durations and all active drone mission
completion times is an upper bound on `sched.makespan`. -/
theorem makespan_le {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {M : ℝ} (hM : 0 ≤ M)
    (htruck : ∀ r : Fin inst.numTrucks, truckRouteDuration inst (sched.truckRoute r) ≤ M)
    (hdrone : ∀ j : C, sched.droneTeamSize j ≠ 0 → sched.completionTime j ≤ M) :
    sched.makespan ≤ M := by
  rw [makespan_def]
  refine max_le ?_ ?_
  · exact (Finset.fold_max_le M).mpr ⟨hM, fun r _ ↦ htruck r⟩
  · exact (Finset.fold_max_le M).mpr ⟨hM, fun j hj ↦ hdrone j (Finset.mem_filter.mp hj).2⟩

end Schedule

/-- Concrete 8-customer PDSTSP-c instance (`C = Fin 8`, `numTrucks = 1`, `numDrones = 3`) with
0-indexed customer `j : Fin 8` representing customer `j + 1` and `truckOnly = {1, 2}` (customers 2
and 3). -/
noncomputable def figureOneInstance : ProblemInstance (Fin 8) where
  truckOnly := {⟨1, by omega⟩, ⟨2, by omega⟩}
  numDrones := 3
  numTrucks := 1
  truckTime u v := if u = v then 0 else 1
  minDrones _ := 1
  maxDrones _ := 3
  droneTime _ _ := 1
  truckTime_nonneg u v := by
    split_ifs <;> norm_num
  truckTime_self _ := by
    simp
  truckTime_triangle u v w := by
    split_ifs <;> simp_all
  droneBounds_valid _ _ := by
    omega
  droneTime_nonneg _ _ _ _ := by
    norm_num

/-- `figureOneInstance` is a single-truck PDSTSP-c instance (`numTrucks = 1`). -/
theorem isSingleTruck_figureOneInstance : IsSingleTruck figureOneInstance := by
  rw [isSingleTruck_def]
  rfl

private def figOneTeamSize (j : Fin 8) : ℕ :=
  match j.1 with
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 3

private def figOneAssigned (d : Fin 3) (j : Fin 8) : Bool :=
  match d.1, j.1 with
  | 0, 7 | 0, 3 | 0, 0 => true
  | 1, 7 | 1, 3 | 1, 6 => true
  | 2, 7 | 2, 4 | 2, 5 => true
  | _, _ => false

private def figOneCompletionTime (j : Fin 8) : ℝ :=
  match j.1 with
  | 7 => 1
  | 3 => 2
  | 4 => 2
  | 0 => 3
  | 5 => 3
  | 6 => 3
  | _ => 0

private lemma figOneAssigned_cases {d : Fin 3} {j : Fin 8}
    (hd : figOneAssigned d j = true) :
    (d.1 = 0 ∧ (j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 7)) ∨
      (d.1 = 1 ∧ (j.1 = 3 ∨ j.1 = 6 ∨ j.1 = 7)) ∨
      (d.1 = 2 ∧ (j.1 = 4 ∨ j.1 = 5 ∨ j.1 = 7)) := by
  fin_cases d <;> fin_cases j <;> simp_all [figOneAssigned]

private lemma mem_figOneTruckOnly_iff (j : Fin 8) :
    j ∈ figureOneInstance.truckOnly ↔ j.1 = 1 ∨ j.1 = 2 := by
  simp only [figureOneInstance, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]

/-- Feasible collective-drone schedule for `figureOneInstance`: the single truck executes route
`[1, 2]` (tour `(0, 2, 3, 0)`), all three drones execute a 3-drone mission on customer `7`,
drones `0` and `1` execute a 2-drone mission on customer `3`, and customers `0, 4, 5, 6` are served
by single-drone missions. -/
noncomputable def figureOneSchedule : Schedule figureOneInstance where
  truckRoute _ := [⟨1, by omega⟩, ⟨2, by omega⟩]
  droneTeamSize := figOneTeamSize
  droneAssigned := figOneAssigned
  completionTime := figOneCompletionTime
  truckRoute_nodup _ := by
    decide
  truckRoute_disjoint r₁ r₂ hne := by
    fin_cases r₁
    fin_cases r₂
    exact (hne rfl).elim
  truckOnly_served j hj := by
    refine ⟨⟨0, by decide⟩, ?_⟩
    rw [mem_figOneTruckOnly_iff] at hj
    fin_cases j <;> simp_all
  customer_partition j := by
    rw [mem_figOneTruckOnly_iff]
    change ((∃ _ : Fin 1, j ∈ [⟨1, by omega⟩, ⟨2, by omega⟩]) ↔ figOneTeamSize j = 0) ∧
      (figOneTeamSize j ≠ 0 →
        ¬ (j.1 = 1 ∨ j.1 = 2) ∧ 1 ≤ figOneTeamSize j ∧ figOneTeamSize j ≤ 3)
    fin_cases j <;> decide
  droneAssigned_count j := by
    fin_cases j <;> decide
  completionTime_nonneg j := by
    fin_cases j <;> norm_num [figOneCompletionTime]
  completionTime_ge_droneTime j hj := by
    change (1 : ℝ) ≤ figOneCompletionTime j
    fin_cases j <;> simp [figOneTeamSize] at hj <;> norm_num [figOneCompletionTime]
  drone_sync_nonoverlap d i j hij hdi hdj := by
    have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    change figOneCompletionTime i + 1 ≤ figOneCompletionTime j ∨
      figOneCompletionTime j + 1 ≤ figOneCompletionTime i
    rcases figOneAssigned_cases hdi with ⟨hd0, hi⟩ | ⟨hd1, hi⟩ | ⟨hd2, hi⟩ <;>
      rcases figOneAssigned_cases hdj with ⟨hd0', hj⟩ | ⟨hd1', hj⟩ | ⟨hd2', hj⟩ <;>
      try omega
    · rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> try omega
      all_goals
        simp only [figOneCompletionTime, hi, hj]
        norm_num
    · rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> try omega
      all_goals
        simp only [figOneCompletionTime, hi, hj]
        norm_num
    · rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> try omega
      all_goals
        simp only [figOneCompletionTime, hi, hj]
        norm_num

/-- The makespan of `figureOneSchedule` is `3`. -/
theorem figureOneSchedule_makespan : figureOneSchedule.makespan = 3 := by
  let r0 : Fin figureOneInstance.numTrucks := ⟨0, by decide⟩
  have htruck :
      truckRouteDuration figureOneInstance (figureOneSchedule.truckRoute r0) = 3 := by
    change truckRouteDuration figureOneInstance [⟨1, by omega⟩, ⟨2, by omega⟩] = 3
    rw [truckRouteDuration_pair figureOneInstance (by decide)]
    simp [figureOneInstance]
    norm_num
  apply le_antisymm
  · refine figureOneSchedule.makespan_le (by norm_num) ?_ ?_
    · intro r
      fin_cases r
      exact le_of_eq htruck
    · intro j _
      fin_cases j <;> simp only [figureOneSchedule, figOneCompletionTime] <;> norm_num
  · calc (3 : ℝ)
        = truckRouteDuration figureOneInstance (figureOneSchedule.truckRoute r0) :=
          htruck.symm
      _ ≤ figureOneSchedule.makespan :=
          figureOneSchedule.truckRouteDuration_le_makespan r0

end Papers.arxiv_2307_03523
