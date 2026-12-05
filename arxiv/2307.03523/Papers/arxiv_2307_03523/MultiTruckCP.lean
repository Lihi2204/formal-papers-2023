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

public import Papers.arxiv_2307_03523.Defs
public import PaperLib.Optimization.Combinatorial.SubtourElimination.DantzigFulkersonJohnson

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multi-Truck Constraint Programming Models `(CP2)` and `(CP3)` for PDSVRP-c

Formalizes the two Constraint Programming formulations for the Parallel Drone Scheduling Vehicle
Routing Problem with Collective Drones (PDSVRP-c) introduced in Sections 3.2 and 3.3 of
`arXiv:2307.03523`, together with the valid inequality `(16)` and the
combinatorial schedule soundness embedding for `(CP3)`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03523.CP2Solution`, `Papers.arxiv_2307_03523.IsCP2Feasible`:
  2-indices CP formulation `(CP2)` (`(1b)`–`(18b)`, compiled `(17)`–`(33)`).
- `Papers.arxiv_2307_03523.CP3Solution`, `Papers.arxiv_2307_03523.IsCP3Feasible`:
  3-indices CP formulation `(CP3)` (`(1c)`–`(18c)`, compiled `(34)`–`(50)`).
- `Papers.arxiv_2307_03523.valid_inequality_cp2`,
  `Papers.arxiv_2307_03523.valid_inequality_cp3`:
  validity of the collective-drone workload inequality `(16)`.
- `Papers.arxiv_2307_03523.schedule_to_cp3_feasible`:
  feasibility of every combinatorial schedule `sched : Schedule inst` in `(CP3)` with
  `alpha = sched.makespan`.
- `Papers.arxiv_2307_03523.literal_4c_forces_double_service`,
  `Papers.arxiv_2307_03523.literal_6ac_diagonal_infeasible`:
  counterexample witnesses for equations `(4c)` and `(6ac)` of `(CP3)`.

## Source correspondence

Corresponds to `PDSTSP-c404.tex` (`arXiv:2307.03523`):
- Section 2.3 (`\label{sva}`, line 187): validity of inequality `(16)` for PDSVRP-c.
- Section 3.2 (`\label{vrp2}`, equations `(1b)`–`(18b)` / `(17)`–`(33)` and line 233): 2-indices
  CP model `(CP2)`.
- Section 3.3 (`\label{vrp3}`, equations `(1c)`–`(18c)` / `(34)`–`(50)`): 3-indices CP model
  `(CP3)`.

## Formalization Notes

1. In equation `(4c)` of Section 3.3,
   $\sum_{k=1}^s (1 - w^k_{jj}) = \sum_{q_j \le k \le p_j} z^k_j$ omits the complement `1 -` on
   the right-hand side (`1 - \sum z^k_j`), which would force every drone-eligible customer to be
   served by both a truck and drones or by neither (`literal_4c_forces_double_service`).
2. In equation `(6ac)` of Section 3.3, $w^k_{ij} \le 1 - w^k_{00}$ is stated
   for all $i, j \in \mathcal{C}$ without $i \neq j$, whose diagonal instances $i = j$ force
   $1 = w^k_{jj} \le 0$ whenever truck $k$ stays unused (`literal_6ac_diagonal_infeasible`).
-/

public section

namespace Papers.arxiv_2307_03523

open PaperLib

/-- Feasibility predicate for the shared collective-drone flow, capacity, conservation,
precedence-activation, arrival-time, and variable-domain constraints over `IsDroneNode inst`. -/
def DroneFlowFeasible {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (z : C → ℕ → ℝ)
    (y f : Option C → Option C → ℝ) (T : Option C → ℝ) (alpha : ℝ) : Prop :=
  (∑ j : C,
    @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _) (f none (some j)) 0 ≤
      (inst.numDrones : ℝ)) ∧
  (∀ j ∉ inst.truckOnly,
    (∑ a : Option C,
      @ite ℝ (IsDroneNode inst a ∧ a ≠ some j) (Classical.propDecidable _) (f a (some j)) 0) =
      ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), (k : ℝ) * z j k) ∧
  (∀ b : Option C, IsDroneNode inst b →
    (∑ a : Option C,
      @ite ℝ (IsDroneNode inst a ∧ a ≠ b) (Classical.propDecidable _) (f a b) 0) =
    ∑ c : Option C,
      @ite ℝ (IsDroneNode inst c ∧ c ≠ b) (Classical.propDecidable _) (f b c) 0) ∧
  (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
    f a b ≤ (inst.numDrones : ℝ) * y a b) ∧
  (∀ a : Option C, ∀ j ∉ inst.truckOnly, IsDroneNode inst a → a ≠ some j →
    y a (some j) = 1 →
    T a +
      (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), inst.droneTime j k * z j k) ≤
      T (some j)) ∧
  (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
    0 ≤ f a b ∧ f a b ≤ (inst.numDrones : ℝ)) ∧
  (∀ j ∉ inst.truckOnly, ∀ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
    Optimization.IsBinary (z j k)) ∧
  (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
    Optimization.IsBinary (y a b)) ∧
  (∀ v : Option C, IsDroneNode inst v → 0 ≤ T v) ∧
  0 ≤ alpha

/-- Definitional unfolding of `DroneFlowFeasible`. -/
theorem droneFlowFeasible_def {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (z : C → ℕ → ℝ)
    (y f : Option C → Option C → ℝ) (T : Option C → ℝ) (alpha : ℝ) :
    DroneFlowFeasible inst z y f T alpha =
      ((∑ j : C,
        @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _) (f none (some j)) 0 ≤
          (inst.numDrones : ℝ)) ∧
      (∀ j ∉ inst.truckOnly,
        (∑ a : Option C,
          @ite ℝ (IsDroneNode inst a ∧ a ≠ some j) (Classical.propDecidable _) (f a (some j)) 0) =
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), (k : ℝ) * z j k) ∧
      (∀ b : Option C, IsDroneNode inst b →
        (∑ a : Option C,
          @ite ℝ (IsDroneNode inst a ∧ a ≠ b) (Classical.propDecidable _) (f a b) 0) =
        ∑ c : Option C,
          @ite ℝ (IsDroneNode inst c ∧ c ≠ b) (Classical.propDecidable _) (f b c) 0) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        f a b ≤ (inst.numDrones : ℝ) * y a b) ∧
      (∀ a : Option C, ∀ j ∉ inst.truckOnly, IsDroneNode inst a → a ≠ some j →
        y a (some j) = 1 →
        T a +
          (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), inst.droneTime j k * z j k) ≤
          T (some j)) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        0 ≤ f a b ∧ f a b ≤ (inst.numDrones : ℝ)) ∧
      (∀ j ∉ inst.truckOnly, ∀ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        Optimization.IsBinary (z j k)) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        Optimization.IsBinary (y a b)) ∧
      (∀ v : Option C, IsDroneNode inst v → 0 ≤ T v) ∧
      0 ≤ alpha) := by
  unfold DroneFlowFeasible; rfl

/-- Characterization of `DroneFlowFeasible`. -/
@[simp, grind =]
theorem droneFlowFeasible_iff {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {z : C → ℕ → ℝ}
    {y f : Option C → Option C → ℝ} {T : Option C → ℝ} {alpha : ℝ} :
    DroneFlowFeasible inst z y f T alpha ↔
      (∑ j : C,
        @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _) (f none (some j)) 0 ≤
          (inst.numDrones : ℝ)) ∧
      (∀ j ∉ inst.truckOnly,
        (∑ a : Option C,
          @ite ℝ (IsDroneNode inst a ∧ a ≠ some j) (Classical.propDecidable _) (f a (some j)) 0) =
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), (k : ℝ) * z j k) ∧
      (∀ b : Option C, IsDroneNode inst b →
        (∑ a : Option C,
          @ite ℝ (IsDroneNode inst a ∧ a ≠ b) (Classical.propDecidable _) (f a b) 0) =
        ∑ c : Option C,
          @ite ℝ (IsDroneNode inst c ∧ c ≠ b) (Classical.propDecidable _) (f b c) 0) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        f a b ≤ (inst.numDrones : ℝ) * y a b) ∧
      (∀ a : Option C, ∀ j ∉ inst.truckOnly, IsDroneNode inst a → a ≠ some j →
        y a (some j) = 1 →
        T a +
          (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), inst.droneTime j k * z j k) ≤
          T (some j)) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        0 ≤ f a b ∧ f a b ≤ (inst.numDrones : ℝ)) ∧
      (∀ j ∉ inst.truckOnly, ∀ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        Optimization.IsBinary (z j k)) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        Optimization.IsBinary (y a b)) ∧
      (∀ v : Option C, IsDroneNode inst v → 0 ≤ T v) ∧
      0 ≤ alpha := by
  rw [droneFlowFeasible_def]

/-- Decision variables for the 2-indices Constraint Programming formulation of PDSVRP-c. -/
@[ext]
structure CP2Solution (C : Type*) where
  /-- Truck arc and customer-loop indicator variables $x_{uv}$ on $V = \{0\} \cup \mathcal{C}$. -/
  x : Option C → Option C → ℝ
  /-- Collective drone team-size indicator variables $z^k_j$ for customer $j$ and $k$ drones. -/
  z : C → ℕ → ℝ
  /-- Drone mission precedence indicator variables $y_{uv}$ on
  $\{0\} \cup \mathcal{C}_{\mathcal{F}}$. -/
  y : Option C → Option C → ℝ
  /-- Continuous drone fleet flow variables $f_{uv}$ on $\{0\} \cup \mathcal{C}_{\mathcal{F}}$. -/
  f : Option C → Option C → ℝ
  /-- Unified service-start / completion time variables $\overline{T}_v$ on $V$. -/
  tBar : Option C → ℝ
  /-- Makespan variable $\alpha$ denoting return completion time of all vehicles. -/
  alpha : ℝ

/-- Feasibility predicate for a 2-indices multi-truck CP solution `sol` relative to `inst`,
enforcing return-time and drone-completion makespan bounds, customer partitioning, multiple-circuit
truck degree balance and DFJ subtour elimination, truck fleet capacity `numTrucks`, truck arrival
propagation, shared collective drone flow constraints `DroneFlowFeasible`, and nonnegativity of
`sol.tBar`. -/
def IsCP2Feasible {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sol : CP2Solution C) : Prop :=
  (∀ j : C,
    sol.tBar (some j) + inst.truckTime (some j) none * sol.x (some j) none ≤ sol.alpha) ∧
  (∀ j ∉ inst.truckOnly, sol.tBar (some j) ≤ sol.alpha) ∧
  (∀ j ∉ inst.truckOnly,
    sol.x (some j) (some j) =
      ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) ∧
  (∀ j ∈ inst.truckOnly, sol.x (some j) (some j) = 0) ∧
  (∀ j ∉ inst.truckOnly, Optimization.IsBinary (sol.x (some j) (some j))) ∧
  (∀ j : C,
    (∑ b : Option C,
      @ite ℝ (some j ≠ b) (Classical.propDecidable _) (sol.x (some j) b) 0) =
      1 - sol.x (some j) (some j)) ∧
  (∀ j : C,
    (∑ a : Option C,
      @ite ℝ (a ≠ some j) (Classical.propDecidable _) (sol.x a (some j)) 0) =
      1 - sol.x (some j) (some j)) ∧
  ((∑ a : Option C,
      @ite ℝ (a ≠ none) (Classical.propDecidable _) (sol.x a none) 0) =
    ∑ b : Option C,
      @ite ℝ (none ≠ b) (Classical.propDecidable _) (sol.x none b) 0) ∧
  (∀ H : Finset C, H.Nonempty →
    ∑ i ∈ H, ∑ j ∈ H,
      @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol.x (some i) (some j)) 0 ≤
        (H.card : ℝ) - 1) ∧
  (∑ j : C, sol.x none (some j) ≤ (inst.numTrucks : ℝ)) ∧
  (∀ a : Option C, ∀ j : C, a ≠ some j → sol.x a (some j) = 1 →
    sol.tBar a + inst.truckTime a (some j) ≤ sol.tBar (some j)) ∧
  (∀ a b : Option C, Optimization.IsBinary (sol.x a b)) ∧
  DroneFlowFeasible inst sol.z sol.y sol.f sol.tBar sol.alpha ∧
  (∀ v : Option C, 0 ≤ sol.tBar v)

/-- Definitional unfolding of `IsCP2Feasible`. -/
theorem isCP2Feasible_def {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sol : CP2Solution C) :
    IsCP2Feasible inst sol =
      ((∀ j : C,
        sol.tBar (some j) + inst.truckTime (some j) none * sol.x (some j) none ≤ sol.alpha) ∧
      (∀ j ∉ inst.truckOnly, sol.tBar (some j) ≤ sol.alpha) ∧
      (∀ j ∉ inst.truckOnly,
        sol.x (some j) (some j) =
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) ∧
      (∀ j ∈ inst.truckOnly, sol.x (some j) (some j) = 0) ∧
      (∀ j ∉ inst.truckOnly, Optimization.IsBinary (sol.x (some j) (some j))) ∧
      (∀ j : C,
        (∑ b : Option C,
          @ite ℝ (some j ≠ b) (Classical.propDecidable _) (sol.x (some j) b) 0) =
          1 - sol.x (some j) (some j)) ∧
      (∀ j : C,
        (∑ a : Option C,
          @ite ℝ (a ≠ some j) (Classical.propDecidable _) (sol.x a (some j)) 0) =
          1 - sol.x (some j) (some j)) ∧
      ((∑ a : Option C,
          @ite ℝ (a ≠ none) (Classical.propDecidable _) (sol.x a none) 0) =
        ∑ b : Option C,
          @ite ℝ (none ≠ b) (Classical.propDecidable _) (sol.x none b) 0) ∧
      (∀ H : Finset C, H.Nonempty →
        ∑ i ∈ H, ∑ j ∈ H,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol.x (some i) (some j)) 0 ≤
            (H.card : ℝ) - 1) ∧
      (∑ j : C, sol.x none (some j) ≤ (inst.numTrucks : ℝ)) ∧
      (∀ a : Option C, ∀ j : C, a ≠ some j → sol.x a (some j) = 1 →
        sol.tBar a + inst.truckTime a (some j) ≤ sol.tBar (some j)) ∧
      (∀ a b : Option C, Optimization.IsBinary (sol.x a b)) ∧
      DroneFlowFeasible inst sol.z sol.y sol.f sol.tBar sol.alpha ∧
      (∀ v : Option C, 0 ≤ sol.tBar v)) := by
  unfold IsCP2Feasible; rfl

/-- Characterization of `IsCP2Feasible`. -/
@[simp, grind =]
theorem isCP2Feasible_iff {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol : CP2Solution C} :
    IsCP2Feasible inst sol ↔
      (∀ j : C,
        sol.tBar (some j) + inst.truckTime (some j) none * sol.x (some j) none ≤ sol.alpha) ∧
      (∀ j ∉ inst.truckOnly, sol.tBar (some j) ≤ sol.alpha) ∧
      (∀ j ∉ inst.truckOnly,
        sol.x (some j) (some j) =
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) ∧
      (∀ j ∈ inst.truckOnly, sol.x (some j) (some j) = 0) ∧
      (∀ j ∉ inst.truckOnly, Optimization.IsBinary (sol.x (some j) (some j))) ∧
      (∀ j : C,
        (∑ b : Option C,
          @ite ℝ (some j ≠ b) (Classical.propDecidable _) (sol.x (some j) b) 0) =
          1 - sol.x (some j) (some j)) ∧
      (∀ j : C,
        (∑ a : Option C,
          @ite ℝ (a ≠ some j) (Classical.propDecidable _) (sol.x a (some j)) 0) =
          1 - sol.x (some j) (some j)) ∧
      ((∑ a : Option C,
          @ite ℝ (a ≠ none) (Classical.propDecidable _) (sol.x a none) 0) =
        ∑ b : Option C,
          @ite ℝ (none ≠ b) (Classical.propDecidable _) (sol.x none b) 0) ∧
      (∀ H : Finset C, H.Nonempty →
        ∑ i ∈ H, ∑ j ∈ H,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol.x (some i) (some j)) 0 ≤
            (H.card : ℝ) - 1) ∧
      (∑ j : C, sol.x none (some j) ≤ (inst.numTrucks : ℝ)) ∧
      (∀ a : Option C, ∀ j : C, a ≠ some j → sol.x a (some j) = 1 →
        sol.tBar a + inst.truckTime a (some j) ≤ sol.tBar (some j)) ∧
      (∀ a b : Option C, Optimization.IsBinary (sol.x a b)) ∧
      DroneFlowFeasible inst sol.z sol.y sol.f sol.tBar sol.alpha ∧
      (∀ v : Option C, 0 ≤ sol.tBar v) := by
  rw [isCP2Feasible_def]

/-- Decision variables for the 3-indices Constraint Programming formulation of PDSVRP-c. -/
@[ext]
structure CP3Solution (C : Type*) (s : ℕ) where
  /-- Per-truck arc and vertex-skip indicator variables $w^r_{uv}$ for truck $r$ on $V$. -/
  w : Fin s → Option C → Option C → ℝ
  /-- Collective drone team-size indicator variables $z^k_j$ for customer $j$ and $k$ drones. -/
  z : C → ℕ → ℝ
  /-- Drone mission precedence indicator variables $y_{uv}$ on
  $\{0\} \cup \mathcal{C}_{\mathcal{F}}$. -/
  y : Option C → Option C → ℝ
  /-- Continuous drone fleet flow variables $f_{uv}$ on $\{0\} \cup \mathcal{C}_{\mathcal{F}}$. -/
  f : Option C → Option C → ℝ
  /-- Drone mission completion time variables $T_v$ on $\{0\} \cup \mathcal{C}_{\mathcal{F}}$. -/
  T : Option C → ℝ
  /-- Makespan variable $\alpha$ denoting return completion time of all vehicles. -/
  alpha : ℝ

/-- Feasibility predicate for a 3-indices multi-truck CP solution `sol` relative to `inst`,
enforcing per-truck tour-duration and drone-completion makespan bounds, repaired truck-versus-drone
partition on $\mathcal{C}_{\mathcal{F}}$, unique truck assignment on $\mathcal{C}_{\mathcal{T}}$,
per-truck optional-loop DFJ tour flows, off-diagonal idle-truck arc exclusion, binary `w`, and
shared collective drone flow constraints `DroneFlowFeasible`. -/
def IsCP3Feasible {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sol : CP3Solution C inst.numTrucks) : Prop :=
  (∀ r : Fin inst.numTrucks,
    (∑ a : Option C, ∑ b : Option C,
      @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol.w r a b) 0) ≤
      sol.alpha) ∧
  (∀ j ∉ inst.truckOnly, sol.T (some j) ≤ sol.alpha) ∧
  (∀ j ∉ inst.truckOnly,
    (∑ r : Fin inst.numTrucks, (1 - sol.w r (some j) (some j))) =
      1 - ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) ∧
  (∀ j ∈ inst.truckOnly,
    (∑ r : Fin inst.numTrucks, sol.w r (some j) (some j)) = (inst.numTrucks : ℝ) - 1) ∧
  (∀ r : Fin inst.numTrucks,
    Optimization.IsDFJTourFlow
      (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.w r a b) 0)
      (fun a ↦ 1 - sol.w r a a)) ∧
  (∀ r : Fin inst.numTrucks, ∀ i j : C, i ≠ j →
    sol.w r (some i) (some j) ≤ 1 - sol.w r none none) ∧
  (∀ r : Fin inst.numTrucks, ∀ a b : Option C, Optimization.IsBinary (sol.w r a b)) ∧
  DroneFlowFeasible inst sol.z sol.y sol.f sol.T sol.alpha

/-- Definitional unfolding of `IsCP3Feasible`. -/
theorem isCP3Feasible_def {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sol : CP3Solution C inst.numTrucks) :
    IsCP3Feasible inst sol =
      ((∀ r : Fin inst.numTrucks,
        (∑ a : Option C, ∑ b : Option C,
          @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol.w r a b) 0) ≤
          sol.alpha) ∧
      (∀ j ∉ inst.truckOnly, sol.T (some j) ≤ sol.alpha) ∧
      (∀ j ∉ inst.truckOnly,
        (∑ r : Fin inst.numTrucks, (1 - sol.w r (some j) (some j))) =
          1 - ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) ∧
      (∀ j ∈ inst.truckOnly,
        (∑ r : Fin inst.numTrucks, sol.w r (some j) (some j)) = (inst.numTrucks : ℝ) - 1) ∧
      (∀ r : Fin inst.numTrucks,
        Optimization.IsDFJTourFlow
          (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.w r a b) 0)
          (fun a ↦ 1 - sol.w r a a)) ∧
      (∀ r : Fin inst.numTrucks, ∀ i j : C, i ≠ j →
        sol.w r (some i) (some j) ≤ 1 - sol.w r none none) ∧
      (∀ r : Fin inst.numTrucks, ∀ a b : Option C, Optimization.IsBinary (sol.w r a b)) ∧
      DroneFlowFeasible inst sol.z sol.y sol.f sol.T sol.alpha) := by
  unfold IsCP3Feasible; rfl

/-- Characterization of `IsCP3Feasible`. -/
@[simp, grind =]
theorem isCP3Feasible_iff {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol : CP3Solution C inst.numTrucks} :
    IsCP3Feasible inst sol ↔
      (∀ r : Fin inst.numTrucks,
        (∑ a : Option C, ∑ b : Option C,
          @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol.w r a b) 0) ≤
          sol.alpha) ∧
      (∀ j ∉ inst.truckOnly, sol.T (some j) ≤ sol.alpha) ∧
      (∀ j ∉ inst.truckOnly,
        (∑ r : Fin inst.numTrucks, (1 - sol.w r (some j) (some j))) =
          1 - ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) ∧
      (∀ j ∈ inst.truckOnly,
        (∑ r : Fin inst.numTrucks, sol.w r (some j) (some j)) = (inst.numTrucks : ℝ) - 1) ∧
      (∀ r : Fin inst.numTrucks,
        Optimization.IsDFJTourFlow
          (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.w r a b) 0)
          (fun a ↦ 1 - sol.w r a a)) ∧
      (∀ r : Fin inst.numTrucks, ∀ i j : C, i ≠ j →
        sol.w r (some i) (some j) ≤ 1 - sol.w r none none) ∧
      (∀ r : Fin inst.numTrucks, ∀ a b : Option C, Optimization.IsBinary (sol.w r a b)) ∧
      DroneFlowFeasible inst sol.z sol.y sol.f sol.T sol.alpha := by
  rw [isCP3Feasible_def]

/-! ### Shared Binary and Classical Indicator Helpers -/

private lemma cite_pos {P : Prop} (h : P) (x : ℝ) :
    @ite ℝ P (Classical.propDecidable _) x 0 = x :=
  (@ite_eq_left_iff ℝ P (Classical.propDecidable _) x 0).mpr fun hn ↦ (hn h).elim

private lemma cite_neg {P : Prop} (h : ¬ P) (x : ℝ) :
    @ite ℝ P (Classical.propDecidable _) x 0 = 0 :=
  (@ite_eq_right_iff ℝ P (Classical.propDecidable _) x 0).mpr fun hp ↦ (h hp).elim

private lemma cite_sum {α : Type*} (s : Finset α) (P : Prop) (g : α → ℝ) :
    @ite ℝ P (Classical.propDecidable _) (∑ d ∈ s, g d) 0 =
    ∑ d ∈ s, @ite ℝ P (Classical.propDecidable _) (g d) 0 := by
  by_cases hP : P
  · simp [cite_pos hP]
  · simp [cite_neg hP]

private lemma isBinary_sum_of_le_one {α : Type*} (s : Finset α) {g : α → ℝ}
    (hg : ∀ a ∈ s, Optimization.IsBinary (g a)) (hle : ∑ a ∈ s, g a ≤ 1) :
    Optimization.IsBinary (∑ a ∈ s, g a) := by
  classical
  have hrew : ∑ a ∈ s, g a = ((s.filter fun a ↦ g a = 1).card : ℝ) := by
    have h1 : ∑ a ∈ s, g a = ∑ a ∈ s, (if g a = 1 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun a ha ↦ by
        rcases hg a ha with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
    rw [h1, Finset.sum_boole]
  rw [hrew] at hle ⊢
  have hc : (s.filter fun a ↦ g a = 1).card ≤ 1 := by exact_mod_cast hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1 <;>
    [simp [h0, Optimization.isBinary_iff]; simp [h1, Optimization.isBinary_iff]]

private lemma existsUnique_of_sum_binary_eq_one {α : Type*} [Fintype α] {g : α → ℝ}
    (hg : ∀ a, Optimization.IsBinary (g a)) (hsum : ∑ a : α, g a = 1) : ∃! a : α, g a = 1 := by
  classical
  have hex : ∃ a : α, g a = 1 := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero fun a (_ : a ∈ Finset.univ) ↦ (hg a).eq_zero_of_ne_one (hall a)]
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  by_contra hne
  have hle := Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)
  have hge := Finset.single_le_sum (fun x _ ↦ (hg x).nonneg)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩)
  linarith

/-! ### Valid Inequality `(16)` for `(CP2)` and `(CP3)` -/

private noncomputable def activeDroneFlow {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (f : Option C → Option C → ℝ) (a b : Option C) : ℝ :=
  @ite ℝ (IsDroneNode inst a ∧ IsDroneNode inst b ∧ a ≠ b) (Classical.propDecidable _) (f a b) 0

private lemma valid_inequality_drone_flow {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {z : C → ℕ → ℝ} {y f : Option C → Option C → ℝ}
    {T : Option C → ℝ} {alpha : ℝ}
    (h3 : ∀ j ∉ inst.truckOnly, T (some j) ≤ alpha)
    (hdf : DroneFlowFeasible inst z y f T alpha) :
    (∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
      (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        (k : ℝ) * inst.droneTime j k * z j k) 0) ≤ (inst.numDrones : ℝ) * alpha := by
  rw [droneFlowFeasible_iff] at hdf
  rcases hdf with ⟨h7, h8, h9, h10, h12, h13, h16, h17, h18, halpha⟩
  have hstep1 :
      (∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
        (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
          (k : ℝ) * inst.droneTime j k * z j k) 0) ≤
      ∑ j : C, ∑ a : Option C, activeDroneFlow inst f a (some j) * (T (some j) - T a) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j ∉ inst.truckOnly
    · rw [cite_pos hj]
      have hjNode : IsDroneNode inst (some j) := (isDroneNode_some_iff inst j).mpr hj
      set I := Finset.Icc (inst.minDrones j) (inst.maxDrones j)
      have htau_nn : ∀ k ∈ I, 0 ≤ inst.droneTime j k * z j k := fun k hk ↦
        mul_nonneg (inst.droneTime_nonneg j hj k hk) (h16 j hj k hk).nonneg
      have hquad :
          (∑ k ∈ I, (k : ℝ) * inst.droneTime j k * z j k) ≤
          (∑ k ∈ I, (k : ℝ) * z j k) * (∑ k' ∈ I, inst.droneTime j k' * z j k') := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk ↦ ?_
        calc (k : ℝ) * inst.droneTime j k * z j k
              = ((k : ℝ) * (z j k * z j k)) * inst.droneTime j k := by
                  rw [(h16 j hj k hk).mul_self]; ring
          _ = ((k : ℝ) * z j k) * (inst.droneTime j k * z j k) := by ring
          _ ≤ ((k : ℝ) * z j k) * (∑ k' ∈ I, inst.droneTime j k' * z j k') :=
              mul_le_mul_of_nonneg_left (Finset.single_le_sum htau_nn hk)
                (mul_nonneg (Nat.cast_nonneg k) (h16 j hj k hk).nonneg)
      rw [← h8 j hj, Finset.sum_mul] at hquad
      refine hquad.trans (Finset.sum_le_sum fun a _ ↦ ?_)
      dsimp only [activeDroneFlow]
      by_cases ha : IsDroneNode inst a ∧ a ≠ some j
      · rw [cite_pos ha, cite_pos ⟨ha.1, hjNode, ha.2⟩]
        have hf0 : 0 ≤ f a (some j) := (h13 a (some j) ha.1 hjNode ha.2).1
        rcases eq_or_lt_of_le hf0 with hfeq | hflt
        · simp [← hfeq]
        · have hy1 : y a (some j) = 1 := by
            rcases h17 a (some j) ha.1 hjNode ha.2 with hy0 | hy1
            · exfalso; have hle := h10 a (some j) ha.1 hjNode ha.2
              rw [hy0, mul_zero] at hle; linarith
            · exact hy1
          exact mul_le_mul_of_nonneg_left (by linarith [h12 a j hj ha.1 ha.2 hy1]) hf0
      · rw [cite_neg ha, cite_neg (fun hact ↦ ha ⟨hact.1, hact.2.2⟩), zero_mul]; simp
    · rw [cite_neg hj]
      exact Finset.sum_nonneg fun a _ ↦ by
        dsimp only [activeDroneFlow]
        rw [cite_neg (fun hact ↦ hj ((isDroneNode_some_iff inst j).mp hact.2.1))]; simp
  have htel :
      (∑ j : C, ∑ a : Option C, activeDroneFlow inst f a (some j) * (T (some j) - T a)) =
      ∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
        (f (some j) none * (T (some j) - T none)) 0 := by
    have h0 : ∑ b : Option C, ∑ a : Option C, activeDroneFlow inst f a b * (T b - T a) = 0 := by
      have hsub : (∑ b : Option C, ∑ a : Option C, activeDroneFlow inst f a b * (T b - T a)) =
          (∑ b : Option C, ∑ a : Option C, activeDroneFlow inst f a b * T b) -
          ∑ b : Option C, ∑ a : Option C, activeDroneFlow inst f a b * T a := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ mul_sub _ _ _
      rw [hsub, sub_eq_zero]
      have hswap : (∑ b : Option C, ∑ a : Option C, activeDroneFlow inst f a b * T a) =
          ∑ a : Option C, ∑ b : Option C, activeDroneFlow inst f a b * T a := Finset.sum_comm
      rw [hswap]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have hv : IsDroneNode inst v →
            (∑ a : Option C, activeDroneFlow inst f a v) =
            ∑ b : Option C, activeDroneFlow inst f v b := fun hdg ↦ by
          have hcons := h9 v hdg
          refine Eq.trans ?_ (Eq.trans hcons ?_)
          · exact Finset.sum_congr rfl fun a _ ↦ by
              by_cases ha : IsDroneNode inst a ∧ a ≠ v
              · dsimp only [activeDroneFlow]
                rw [cite_pos ha, cite_pos ⟨ha.1, hdg, ha.2⟩]
              · dsimp only [activeDroneFlow]
                rw [cite_neg ha,
                  cite_neg (fun h : IsDroneNode inst a ∧ IsDroneNode inst v ∧ a ≠ v ↦
                    ha ⟨h.1, h.2.2⟩)]
          · exact Finset.sum_congr rfl fun b _ ↦ by
              by_cases hb : IsDroneNode inst b ∧ b ≠ v
              · dsimp only [activeDroneFlow]
                rw [cite_pos hb, cite_pos ⟨hdg, hb.1, hb.2.symm⟩]
              · dsimp only [activeDroneFlow]
                rw [cite_neg hb,
                  cite_neg (fun h : IsDroneNode inst v ∧ IsDroneNode inst b ∧ v ≠ b ↦
                    hb ⟨h.2.1, h.2.2.symm⟩)]
        by_cases hdg : IsDroneNode inst v
        · rw [hv hdg]
        · have hleft : ∑ a : Option C, activeDroneFlow inst f a v = 0 :=
            Finset.sum_eq_zero fun a _ ↦ cite_neg (fun h ↦ hdg h.2.1) _
          have hright : ∑ b : Option C, activeDroneFlow inst f v b = 0 :=
            Finset.sum_eq_zero fun b _ ↦ cite_neg (fun h ↦ hdg h.1) _
          rw [hleft, hright]
    rw [Fintype.sum_option] at h0
    have hneg : (∑ j : C, ∑ a : Option C, activeDroneFlow inst f a (some j) * (T (some j) - T a)) =
        ∑ a : Option C, activeDroneFlow inst f a none * (T a - T none) := by
      have hrew : (∑ a : Option C, activeDroneFlow inst f a none * (T a - T none)) =
          -(∑ a : Option C, activeDroneFlow inst f a none * (T none - T a)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      linarith
    rw [hneg, Fintype.sum_option]
    have hnone : activeDroneFlow inst f none none = 0 := by
      dsimp only [activeDroneFlow]; exact cite_neg (fun h ↦ h.2.2 rfl) _
    simp only [hnone, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [activeDroneFlow]
      by_cases hj : j ∉ inst.truckOnly
      · rw [cite_pos ⟨(isDroneNode_some_iff inst j).mpr hj, isDroneNode_none inst, by simp⟩,
          cite_pos hj]
      · rw [cite_neg (fun h ↦ hj ((isDroneNode_some_iff inst j).mp h.1)), cite_neg hj, zero_mul]
  have hcons0 :
      (∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _) (f (some j) none) 0) =
      ∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _) (f none (some j)) 0 := by
    have h0 := h9 none (isDroneNode_none inst); rw [Fintype.sum_option, Fintype.sum_option] at h0
    have hnone0 : @ite ℝ (IsDroneNode inst none ∧ (none : Option C) ≠ none)
        (Classical.propDecidable _) (f none none) 0 = 0 := cite_neg (fun h ↦ h.2 rfl) _
    rw [hnone0, zero_add, zero_add] at h0
    have hl : (∑ j : C, @ite ℝ (IsDroneNode inst (some j) ∧ (some j : Option C) ≠ none)
        (Classical.propDecidable _) (f (some j) none) 0) =
        ∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _) (f (some j) none) 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j ∉ inst.truckOnly
        · rw [cite_pos ⟨(isDroneNode_some_iff inst j).mpr hj, by simp⟩, cite_pos hj]
        · rw [cite_neg (fun h ↦ hj ((isDroneNode_some_iff inst j).mp h.1)), cite_neg hj]
    have hr : (∑ j : C, @ite ℝ (IsDroneNode inst (some j) ∧ (some j : Option C) ≠ none)
        (Classical.propDecidable _) (f none (some j)) 0) =
        ∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _) (f none (some j)) 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j ∉ inst.truckOnly
        · rw [cite_pos ⟨(isDroneNode_some_iff inst j).mpr hj, by simp⟩, cite_pos hj]
        · rw [cite_neg (fun h ↦ hj ((isDroneNode_some_iff inst j).mp h.1)), cite_neg hj]
    rw [← hl, ← hr, h0]
  calc (∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
        (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
          (k : ℝ) * inst.droneTime j k * z j k) 0)
      ≤ ∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
          (f (some j) none * (T (some j) - T none)) 0 := hstep1.trans htel.le
    _ ≤ ∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
          (f (some j) none * alpha) 0 := Finset.sum_le_sum fun j _ ↦ by
          by_cases hj : j ∉ inst.truckOnly
          · rw [cite_pos hj, cite_pos hj]
            have hTdiff : T (some j) - T none ≤ alpha := by
              linarith [h18 none (isDroneNode_none inst), h3 j hj]
            exact mul_le_mul_of_nonneg_left hTdiff
              (h13 (some j) none ((isDroneNode_some_iff inst j).mpr hj)
                (isDroneNode_none inst) (by simp)).1
          · rw [cite_neg hj, cite_neg hj]
    _ = (∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
          (f (some j) none) 0) * alpha := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by
            by_cases hj : j ∉ inst.truckOnly
            · rw [cite_pos hj, cite_pos hj]
            · rw [cite_neg hj, cite_neg hj, zero_mul]
    _ = (∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
          (f none (some j)) 0) * alpha := by rw [hcons0]
    _ ≤ (inst.numDrones : ℝ) * alpha := mul_le_mul_of_nonneg_right h7 halpha

/-- Total collective drone effort $\sum_{j \in \mathcal{C}_{\mathcal{F}}} \sum_{k=q_j}^{p_j}
k \tau^k_j z^k_j$ is bounded above by $m \alpha$ for any feasible 2-indices multi-truck CP
solution `sol`. -/
theorem valid_inequality_cp2 {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol : CP2Solution C} (h : IsCP2Feasible inst sol) :
    (∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
      (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        (k : ℝ) * inst.droneTime j k * sol.z j k) 0) ≤ (inst.numDrones : ℝ) * sol.alpha := by
  rw [isCP2Feasible_iff] at h
  rcases h with ⟨_, h3, _, _, _, _, _, _, _, _, _, _, hdf, _⟩
  exact valid_inequality_drone_flow h3 hdf

/-- Total collective drone effort $\sum_{j \in \mathcal{C}_{\mathcal{F}}} \sum_{k=q_j}^{p_j}
k \tau^k_j z^k_j$ is bounded above by $m \alpha$ for any feasible 3-indices multi-truck CP
solution `sol`. -/
theorem valid_inequality_cp3 {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol : CP3Solution C inst.numTrucks} (h : IsCP3Feasible inst sol) :
    (∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
      (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        (k : ℝ) * inst.droneTime j k * sol.z j k) 0) ≤ (inst.numDrones : ℝ) * sol.alpha := by
  rw [isCP3Feasible_iff] at h
  exact valid_inequality_drone_flow h.2.1 h.2.2.2.2.2.2.2

/-! ### Schedule Feasibility in `(CP3)` -/

private noncomputable def droneMissionLe {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (i j : C) : Prop :=
  sched.completionTime i < sched.completionTime j ∨
    (sched.completionTime i = sched.completionTime j ∧
      (-inst.droneTime i (sched.droneTeamSize i) < -inst.droneTime j (sched.droneTeamSize j) ∨
        (-inst.droneTime i (sched.droneTeamSize i) = -inst.droneTime j (sched.droneTeamSize j) ∧
          Fintype.equivFin C i ≤ Fintype.equivFin C j)))

private lemma droneMissionLe_trans {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {i j k : C}
    (hij : droneMissionLe sched i j) (hjk : droneMissionLe sched j k) :
    droneMissionLe sched i k := by
  rcases hij with h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩ <;>
    rcases hjk with h1' | ⟨he1', h2' | ⟨he2', h3'⟩⟩
  · exact Or.inl (lt_trans h1 h1')
  · exact Or.inl (he1' ▸ h1)
  · exact Or.inl (he1' ▸ h1)
  · exact Or.inl (he1 ▸ h1')
  · exact Or.inr ⟨he1.trans he1', Or.inl (lt_trans h2 h2')⟩
  · exact Or.inr ⟨he1.trans he1', Or.inl (he2' ▸ h2)⟩
  · exact Or.inl (he1 ▸ h1')
  · exact Or.inr ⟨he1.trans he1', Or.inl (he2 ▸ h2')⟩
  · exact Or.inr ⟨he1.trans he1', Or.inr ⟨he2.trans he2', le_trans h3 h3'⟩⟩

private lemma droneMissionLe_antisymm {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {i j : C}
    (hij : droneMissionLe sched i j) (hji : droneMissionLe sched j i) : i = j := by
  rcases hij with h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩ <;>
    rcases hji with h1' | ⟨he1', h2' | ⟨he2', h3'⟩⟩ <;> try linarith
  exact (Fintype.equivFin C).injective (le_antisymm h3 h3')

private lemma droneMissionLe_total {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (i j : C) :
    droneMissionLe sched i j ∨ droneMissionLe sched j i := by
  rcases lt_trichotomy (sched.completionTime i) (sched.completionTime j) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy (-inst.droneTime i (sched.droneTeamSize i))
        (-inst.droneTime j (sched.droneTeamSize j)) with hlt2 | heq2 | hgt2
    · exact Or.inl (Or.inr ⟨heq, Or.inl hlt2⟩)
    · rcases le_total (Fintype.equivFin C i) (Fintype.equivFin C j) with h3 | h3
      · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨heq2, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, Or.inr ⟨heq2.symm, h3⟩⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, Or.inl hgt2⟩)
  · exact Or.inr (Or.inl hgt)

private noncomputable def droneMissionList {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (d : Fin inst.numDrones) : List C :=
  @Finset.sort C
    (@Finset.filter C (fun j : C ↦ sched.droneAssigned d j = true) (Classical.decPred _)
      Finset.univ)
    (droneMissionLe sched) (Classical.decRel _) ⟨fun _ _ _ ↦ droneMissionLe_trans sched⟩
    ⟨fun _ _ ↦ droneMissionLe_antisymm sched⟩ ⟨droneMissionLe_total sched⟩

private lemma droneMissionList_nodup {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (d : Fin inst.numDrones) :
    (droneMissionList sched d).Nodup := by
  classical
  have : IsTrans C (droneMissionLe sched) := ⟨fun _ _ _ ↦ droneMissionLe_trans sched⟩
  have : Std.Antisymm (droneMissionLe sched) := ⟨fun _ _ ↦ droneMissionLe_antisymm sched⟩
  have : Std.Total (droneMissionLe sched) := ⟨droneMissionLe_total sched⟩
  exact Finset.sort_nodup _ _

private lemma mem_droneMissionList_iff {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (d : Fin inst.numDrones) (j : C) :
    j ∈ droneMissionList sched d ↔ sched.droneAssigned d j = true := by
  rw [droneMissionList, @Finset.mem_sort]; simp

private lemma droneTeamSize_ne_zero_of_mem_droneMissionList {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {d : Fin inst.numDrones} {j : C}
    (hj : j ∈ droneMissionList sched d) : sched.droneTeamSize j ≠ 0 := by
  rw [mem_droneMissionList_iff] at hj; rw [← sched.droneAssigned_count j]
  exact Finset.card_ne_zero.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hj⟩⟩

private lemma not_mem_truckOnly_of_mem_droneMissionList {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {d : Fin inst.numDrones} {j : C}
    (hj : j ∈ droneMissionList sched d) : j ∉ inst.truckOnly :=
  ((sched.customer_partition j).2 (droneTeamSize_ne_zero_of_mem_droneMissionList sched hj)).1

private lemma droneMissionList_arc_sync {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {d : Fin inst.numDrones}
    {a : Option C} {j : C} (ha : a ≠ some j)
    (harc : Optimization.IsTourArc (droneMissionList sched d) a (some j)) :
    j ∉ inst.truckOnly ∧ sched.droneTeamSize j ≠ 0 ∧
      (match a with | none => 0 | some i => sched.completionTime i) +
        inst.droneTime j (sched.droneTeamSize j) ≤ sched.completionTime j := by
  classical
  have : IsTrans C (droneMissionLe sched) := ⟨fun _ _ _ ↦ droneMissionLe_trans sched⟩
  have : Std.Antisymm (droneMissionLe sched) := ⟨fun _ _ ↦ droneMissionLe_antisymm sched⟩
  have : Std.Total (droneMissionLe sched) := ⟨droneMissionLe_total sched⟩
  have hjmem : j ∈ droneMissionList sched d := harc.mem_right_some
  have hjcf : j ∉ inst.truckOnly := not_mem_truckOnly_of_mem_droneMissionList sched hjmem
  have hjk : sched.droneTeamSize j ≠ 0 := droneTeamSize_ne_zero_of_mem_droneMissionList sched hjmem
  refine ⟨hjcf, hjk, ?_⟩
  cases a with
  | none => simp only [zero_add]; exact sched.completionTime_ge_droneTime j hjk
  | some i =>
      have himem : i ∈ droneMissionList sched d := harc.mem_left_some
      have hicf : i ∉ inst.truckOnly := not_mem_truckOnly_of_mem_droneMissionList sched himem
      have hik : sched.droneTeamSize i ≠ 0 :=
        droneTeamSize_ne_zero_of_mem_droneMissionList sched himem
      have hi_nn : 0 ≤ inst.droneTime i (sched.droneTeamSize i) := by
        have hb := (sched.customer_partition i).2 hik
        exact inst.droneTime_nonneg i hicf _ (Finset.mem_Icc.mpr ⟨hb.2.1, hb.2.2⟩)
      have hj_nn : 0 ≤ inst.droneTime j (sched.droneTeamSize j) := by
        have hb := (sched.customer_partition j).2 hjk
        exact inst.droneTime_nonneg j hjcf _ (Finset.mem_Icc.mpr ⟨hb.2.1, hb.2.2⟩)
      obtain ⟨k, hk, hi_eq, hj_eq⟩ := Optimization.isTourArc_some_some_iff_getElem.mp harc
      have hpair : (droneMissionList sched d).Pairwise (droneMissionLe sched) :=
        Finset.pairwise_sort _ _
      have hle : droneMissionLe sched i j := by
        rw [← hi_eq, ← hj_eq]
        exact List.pairwise_iff_getElem.mp hpair k (k + 1) (by omega) hk (by omega)
      have hsync := sched.drone_sync_nonoverlap d i j (fun h ↦ ha (congrArg some h))
        ((mem_droneMissionList_iff sched d i).mp himem)
        ((mem_droneMissionList_iff sched d j).mp hjmem)
      rcases hle with hlt | ⟨heqT, hdlt | ⟨hdeq, _⟩⟩ <;> rcases hsync with h1 | h2 <;> linarith

private noncomputable def scheduleToCP3 {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) : CP3Solution C inst.numTrucks where
  w r a b :=
    if sched.truckRoute r = [] then @ite ℝ (a = b) (Classical.propDecidable _) 1 0
    else match a, b with
      | none, none => 0
      | none, some j => Optimization.tourArcFlow (sched.truckRoute r) none (some j)
      | some i, none => Optimization.tourArcFlow (sched.truckRoute r) (some i) none
      | some i, some j =>
          @ite ℝ (i = j) (Classical.propDecidable _)
            (@ite ℝ (i ∈ sched.truckRoute r) (Classical.propDecidable _) 0 1)
            (Optimization.tourArcFlow (sched.truckRoute r) (some i) (some j))
  z j k := @ite ℝ (j ∉ inst.truckOnly ∧ sched.droneTeamSize j = k) (Classical.propDecidable _) 1 0
  y a b := @ite ℝ (∃ d : Fin inst.numDrones, Optimization.IsTourArc (droneMissionList sched d) a b)
    (Classical.propDecidable _) 1 0
  f a b := ∑ d : Fin inst.numDrones, Optimization.tourArcFlow (droneMissionList sched d) a b
  T a := match a with
    | none => 0
    | some j => @ite ℝ (sched.droneTeamSize j ≠ 0) (Classical.propDecidable _)
        (sched.completionTime j) 0
  alpha := sched.makespan

private lemma scheduleToCP3_w_off_diag {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (r : Fin inst.numTrucks) :
    (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) ((scheduleToCP3 sched).w r a b) 0) =
    if sched.truckRoute r = [] then 0 else Optimization.tourArcFlow (sched.truckRoute r) := by
  funext a b; dsimp only [scheduleToCP3]
  by_cases hnil : sched.truckRoute r = []
  · simp only [hnil, ↓reduceIte, Pi.zero_apply]
    by_cases hab : a ≠ b
    · rw [cite_pos hab]; simp [hab]
    · exact cite_neg hab _
  · simp only [hnil, ↓reduceIte]
    by_cases hab : a ≠ b
    · rw [cite_pos hab]
      cases a <;> cases b <;> try rfl
      · exact (hab rfl).elim
      · rename_i i j; have hij : i ≠ j := fun h ↦ hab (congrArg some h)
        dsimp only; exact (@ite_eq_right_iff ℝ (i = j) (Classical.propDecidable _) _ _).mpr
          fun h ↦ (hij h).elim
    · rw [cite_neg hab]; push Not at hab; subst hab
      exact (Optimization.tourArcFlow_self hnil (sched.truckRoute_nodup r) a).symm

private lemma scheduleToCP3_w_diag {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (r : Fin inst.numTrucks) :
    (fun a ↦ 1 - (scheduleToCP3 sched).w r a a) =
    if sched.truckRoute r = [] then 0
    else fun a ↦ match a with
      | none => 1
      | some j => @ite ℝ (j ∈ sched.truckRoute r) (Classical.propDecidable _) 1 0 := by
  funext a; dsimp only [scheduleToCP3]
  by_cases hnil : sched.truckRoute r = []
  · simp only [hnil, ↓reduceIte, Pi.zero_apply, sub_self]
  · simp only [hnil, ↓reduceIte]
    cases a with
    | none => simp
    | some j =>
        by_cases hj : j ∈ sched.truckRoute r <;> simp [hj]

private lemma scheduleToCP3_droneFlow_consv {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (b : Option C) :
    (∑ a : Option C, @ite ℝ (IsDroneNode inst a ∧ a ≠ b) (Classical.propDecidable _)
      ((scheduleToCP3 sched).f a b) 0) =
    ∑ c : Option C, @ite ℝ (IsDroneNode inst c ∧ c ≠ b) (Classical.propDecidable _)
      ((scheduleToCP3 sched).f b c) 0 := by
  dsimp only [scheduleToCP3]
  have hpull1 :
      (∑ a : Option C, @ite ℝ (IsDroneNode inst a ∧ a ≠ b) (Classical.propDecidable _)
        (∑ d : Fin inst.numDrones, Optimization.tourArcFlow (droneMissionList sched d) a b) 0) =
      ∑ d : Fin inst.numDrones, ∑ a : Option C,
        @ite ℝ (IsDroneNode inst a ∧ a ≠ b) (Classical.propDecidable _)
          (Optimization.tourArcFlow (droneMissionList sched d) a b) 0 :=
    (Finset.sum_congr rfl fun a _ ↦ cite_sum _ _ _).trans Finset.sum_comm
  have hpull2 :
      (∑ c : Option C, @ite ℝ (IsDroneNode inst c ∧ c ≠ b) (Classical.propDecidable _)
        (∑ d : Fin inst.numDrones, Optimization.tourArcFlow (droneMissionList sched d) b c) 0) =
      ∑ d : Fin inst.numDrones, ∑ c : Option C,
        @ite ℝ (IsDroneNode inst c ∧ c ≠ b) (Classical.propDecidable _)
          (Optimization.tourArcFlow (droneMissionList sched d) b c) 0 :=
    (Finset.sum_congr rfl fun c _ ↦ cite_sum _ _ _).trans Finset.sum_comm
  rw [hpull1, hpull2]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  set L := droneMissionList sched d; have hnd := droneMissionList_nodup sched d
  have hin :
      (∑ a : Option C, @ite ℝ (IsDroneNode inst a ∧ a ≠ b) (Classical.propDecidable _)
        (Optimization.tourArcFlow L a b) 0) =
      ∑ a : Option C,
        @ite ℝ (a ≠ b) (Classical.propDecidable _) (Optimization.tourArcFlow L a b) 0 :=
    Finset.sum_congr rfl fun a _ ↦ by
      by_cases ha : a ≠ b
      · by_cases hdg : IsDroneNode inst a
        · rw [cite_pos ⟨hdg, ha⟩, cite_pos ha]
        · rw [cite_neg (fun h ↦ hdg h.1), cite_pos ha]
          symm; rw [Optimization.tourArcFlow_eq_zero_iff]; intro harc; refine hdg ?_
          cases a with
          | none => exact isDroneNode_none inst
          | some i =>
            exact (isDroneNode_some_iff inst i).mpr
              (not_mem_truckOnly_of_mem_droneMissionList sched harc.mem_left_some)
      · rw [cite_neg (fun h ↦ ha h.2), cite_neg ha]
  have hout :
      (∑ c : Option C, @ite ℝ (IsDroneNode inst c ∧ c ≠ b) (Classical.propDecidable _)
        (Optimization.tourArcFlow L b c) 0) =
      ∑ c : Option C,
        @ite ℝ (b ≠ c) (Classical.propDecidable _) (Optimization.tourArcFlow L b c) 0 :=
    Finset.sum_congr rfl fun c _ ↦ by
      by_cases hc : b ≠ c
      · by_cases hdg : IsDroneNode inst c
        · rw [cite_pos ⟨hdg, hc.symm⟩, cite_pos hc]
        · rw [cite_neg (fun h ↦ hdg h.1), cite_pos hc]
          symm; rw [Optimization.tourArcFlow_eq_zero_iff]; intro harc; refine hdg ?_
          cases c with
          | none => exact isDroneNode_none inst
          | some k =>
            exact (isDroneNode_some_iff inst k).mpr
              (not_mem_truckOnly_of_mem_droneMissionList sched harc.mem_right_some)
      · rw [cite_neg (fun h ↦ hc h.2.symm), cite_neg hc]
  rw [hin, hout]; by_cases hnil : L = []
  · rw [hnil]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ≠ b
    · rw [cite_pos hx, cite_pos hx.symm]
      have h1 : Optimization.tourArcFlow ([] : List C) x b = 0 :=
        Optimization.tourArcFlow_eq_zero_iff.mpr fun h ↦ by
          rw [Optimization.isTourArc_nil_iff] at h; exact hx (h.1.trans h.2.symm)
      have h2 : Optimization.tourArcFlow ([] : List C) b x = 0 :=
        Optimization.tourArcFlow_eq_zero_iff.mpr fun h ↦ by
          rw [Optimization.isTourArc_nil_iff] at h; exact hx (h.2.trans h.1.symm)
      rw [h1, h2]
    · rw [cite_neg hx, cite_neg (fun h ↦ hx h.symm)]
  · have hdfj := Optimization.isDFJTourFlow_tourArcFlow hnil hnd
    have h1 : (∑ a : Option C, @ite ℝ (a ≠ b) (Classical.propDecidable _)
        (Optimization.tourArcFlow L a b) 0) = ∑ a : Option C, Optimization.tourArcFlow L a b :=
      Finset.sum_congr rfl fun a _ ↦ by
        by_cases ha : a ≠ b
        · exact cite_pos ha _
        · rw [cite_neg ha]; push Not at ha; subst ha
          exact (Optimization.tourArcFlow_self hnil hnd a).symm
    have h2 : (∑ c : Option C, @ite ℝ (b ≠ c) (Classical.propDecidable _)
        (Optimization.tourArcFlow L b c) 0) = ∑ c : Option C, Optimization.tourArcFlow L b c :=
      Finset.sum_congr rfl fun c _ ↦ by
        by_cases hc : b ≠ c
        · exact cite_pos hc _
        · rw [cite_neg hc]; push Not at hc; subst hc
          exact (Optimization.tourArcFlow_self hnil hnd b).symm
    rw [h1, h2, hdfj.sum_in_eq b, hdfj.sum_out_eq b]

/-- Every combinatorial PDSVRP-c schedule `sched : Schedule inst` admits a feasible 3-indices
multi-truck CP solution with makespan `sol.alpha = sched.makespan`. -/
theorem schedule_to_cp3_feasible {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) :
    ∃ sol : CP3Solution C inst.numTrucks, IsCP3Feasible inst sol ∧ sol.alpha = sched.makespan := by
  classical
  refine ⟨scheduleToCP3 sched, ?_, rfl⟩
  rw [isCP3Feasible_iff]
  have h6c : ∀ r : Fin inst.numTrucks,
      Optimization.IsDFJTourFlow
        (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) ((scheduleToCP3 sched).w r a b) 0)
        (fun a ↦ 1 - (scheduleToCP3 sched).w r a a) := by
    intro r; rw [scheduleToCP3_w_off_diag, scheduleToCP3_w_diag]
    by_cases hnil : sched.truckRoute r = []
    · simp only [hnil, ↓reduceIte]; exact Optimization.isDFJTourFlow_zero
    · simp only [hnil, ↓reduceIte]
      exact Optimization.isDFJTourFlow_tourArcFlow hnil (sched.truckRoute_nodup r)
  have hsum_truck : ∀ j : C,
      (∑ r : Fin inst.numTrucks, (1 - (scheduleToCP3 sched).w r (some j) (some j))) =
      @ite ℝ (∃ r : Fin inst.numTrucks, j ∈ sched.truckRoute r)
        (Classical.propDecidable _) 1 0 := by
    intro j
    have hterm : ∀ r : Fin inst.numTrucks,
        1 - (scheduleToCP3 sched).w r (some j) (some j) =
        @ite ℝ (j ∈ sched.truckRoute r) (Classical.propDecidable _) 1 0 := fun r ↦ by
      rw [congrFun (scheduleToCP3_w_diag sched r) (some j)]
      by_cases hnil : sched.truckRoute r = []
      · simp [hnil]
      · simp only [hnil, ↓reduceIte]
    simp_rw [hterm]
    by_cases hex : ∃ r : Fin inst.numTrucks, j ∈ sched.truckRoute r
    · rw [cite_pos hex]; obtain ⟨r₀, hr₀⟩ := hex; rw [Finset.sum_eq_single r₀]
      · exact cite_pos hr₀ _
      · intro r _ hrne; exact cite_neg (fun h ↦ hrne (sched.unique_truckRoute h hr₀)) _
      · intro hm; exact (hm (Finset.mem_univ r₀)).elim
    · rw [cite_neg hex]
      exact Finset.sum_eq_zero fun r _ ↦ cite_neg (fun h ↦ hex ⟨r, h⟩) _
  refine ⟨?_, ?_, ?_, ?_, h6c, ?_, ?_, ?_⟩
  · intro r
    have hrew :
        (∑ a : Option C, ∑ b : Option C,
          @ite ℝ (a ≠ b) (Classical.propDecidable _)
            (inst.truckTime a b * (scheduleToCP3 sched).w r a b) 0) =
        truckRouteDuration inst (sched.truckRoute r) := by
      have hterm : ∀ a b : Option C,
          (@ite ℝ (a ≠ b) (Classical.propDecidable _)
            (inst.truckTime a b * (scheduleToCP3 sched).w r a b) 0) =
          inst.truckTime a b *
            ((if sched.truckRoute r = [] then 0
              else Optimization.tourArcFlow (sched.truckRoute r)) a b) := fun a b ↦ by
        rw [← congrFun (congrFun (scheduleToCP3_w_off_diag sched r) a) b]
        by_cases hab : a ≠ b
        · rw [cite_pos hab, cite_pos hab]
        · rw [cite_neg hab, cite_neg hab, mul_zero]
      simp_rw [hterm]
      by_cases hnil : sched.truckRoute r = []
      · simp [hnil]
      · simp only [hnil, ↓reduceIte]; rw [truckRouteDuration_of_ne_nil inst hnil]
    rw [hrew]; exact sched.truckRouteDuration_le_makespan r
  · intro j _; dsimp only [scheduleToCP3]
    split_ifs with hk0
    · exact sched.completionTime_le_makespan hk0
    · exact sched.makespan_nonneg
  · intro j hj; rw [hsum_truck j]
    have hz :
        (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), (scheduleToCP3 sched).z j k) =
        @ite ℝ (sched.droneTeamSize j ≠ 0) (Classical.propDecidable _) 1 0 := by
      dsimp only [scheduleToCP3]
      split_ifs with hk0
      · have hb := (sched.customer_partition j).2 hk0
        rw [Finset.sum_eq_single (sched.droneTeamSize j)]
        · exact cite_pos ⟨hj, rfl⟩ _
        · intro k _ hkne; exact cite_neg (fun h ↦ hkne h.2.symm) _
        · intro hm; exact (hm (Finset.mem_Icc.mpr ⟨hb.2.1, hb.2.2⟩)).elim
      · exact Finset.sum_eq_zero fun k hk ↦ by
          have hb := (inst.droneBounds_valid j hj).1; have hm := Finset.mem_Icc.mp hk
          exact cite_neg (fun h ↦ by omega) _
    rw [hz]; have hpart := (sched.customer_partition j).1
    by_cases h1 : ∃ r : Fin inst.numTrucks, j ∈ sched.truckRoute r <;>
      by_cases h2 : sched.droneTeamSize j ≠ 0 <;>
      simp_all
  · intro j hj
    have h1 :
        (∑ r : Fin inst.numTrucks, (1 - (scheduleToCP3 sched).w r (some j) (some j))) = 1 := by
      rw [hsum_truck j]; exact cite_pos (sched.truckOnly_served j hj) _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1; linarith
  · intro r i j hij
    have hne : (some i : Option C) ≠ some j := fun h ↦ hij (Option.some.inj h)
    calc (scheduleToCP3 sched).w r (some i) (some j)
        = @ite ℝ ((some i : Option C) ≠ some j) (Classical.propDecidable _)
            ((scheduleToCP3 sched).w r (some i) (some j)) 0 := (cite_pos hne _).symm
      _ ≤ ∑ b : Option C,
            @ite ℝ ((some i : Option C) ≠ b) (Classical.propDecidable _)
              ((scheduleToCP3 sched).w r (some i) b) 0 :=
          Finset.single_le_sum
            (fun b _ ↦ ((h6c r).isBinary (some i) b).nonneg) (Finset.mem_univ (some j))
      _ = 1 - (scheduleToCP3 sched).w r (some i) (some i) := (h6c r).sum_out_eq (some i)
      _ ≤ 1 - (scheduleToCP3 sched).w r none none := (h6c r).u_some_le_u_none i
  · intro r a b; dsimp only [scheduleToCP3]
    split_ifs with hnil hab
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero
    · cases a <;> cases b
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_tourArcFlow _ _ _
      · exact Optimization.isBinary_tourArcFlow _ _ _
      · dsimp only; split_ifs
        · exact Optimization.isBinary_zero
        · exact Optimization.isBinary_one
        · exact Optimization.isBinary_tourArcFlow _ _ _
  · rw [droneFlowFeasible_iff]
    refine ⟨?_, ?_, fun b _ ↦ scheduleToCP3_droneFlow_consv sched b, ?_, ?_, ?_, ?_, ?_, ?_,
      sched.makespan_nonneg⟩
    · dsimp only [scheduleToCP3]
      have hpull0 :
          (∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
            (∑ d : Fin inst.numDrones,
              Optimization.tourArcFlow (droneMissionList sched d) none (some j)) 0) =
          ∑ d : Fin inst.numDrones, ∑ j : C,
            @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
              (Optimization.tourArcFlow (droneMissionList sched d) none (some j)) 0 :=
        (Finset.sum_congr rfl fun j _ ↦ cite_sum _ _ _).trans Finset.sum_comm
      rw [hpull0]
      calc (∑ d : Fin inst.numDrones,
            ∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
              (Optimization.tourArcFlow (droneMissionList sched d) none (some j)) 0)
          ≤ ∑ d : Fin inst.numDrones, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d _ ↦ ?_
            have hnd := droneMissionList_nodup sched d
            calc (∑ j : C, @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _)
                  (Optimization.tourArcFlow (droneMissionList sched d) none (some j)) 0)
                ≤ ∑ j : C, Optimization.tourArcFlow (droneMissionList sched d) none (some j) :=
                  Finset.sum_le_sum fun j _ ↦ by
                    by_cases hj : j ∉ inst.truckOnly
                    · rw [cite_pos hj]
                    · rw [cite_neg hj]
                      exact (Optimization.isBinary_tourArcFlow _ _ _).nonneg
              _ ≤ ∑ b : Option C, Optimization.tourArcFlow (droneMissionList sched d) none b := by
                  rw [Fintype.sum_option]
                  linarith [(Optimization.isBinary_tourArcFlow
                    (droneMissionList sched d) none none).nonneg]
              _ = 1 := by
                  by_cases hnil : droneMissionList sched d = []
                  · rw [hnil, Fintype.sum_option]
                    have h0 : Optimization.tourArcFlow ([] : List C) none none = 1 :=
                      Optimization.tourArcFlow_eq_one_iff.mpr
                        (Optimization.isTourArc_nil_iff.mpr ⟨rfl, rfl⟩)
                    have hs : ∀ j : C, Optimization.tourArcFlow ([] : List C) none (some j) = 0 :=
                      fun j ↦ Optimization.tourArcFlow_eq_zero_iff.mpr fun h ↦ by
                        rw [Optimization.isTourArc_nil_iff] at h; nomatch h.2
                    simp [h0, hs]
                  · exact (Optimization.isDFJTourFlow_tourArcFlow hnil hnd).sum_out_eq none
        _ = (inst.numDrones : ℝ) := by simp
    · intro j hj
      have hkz :
          (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
            (k : ℝ) * (scheduleToCP3 sched).z j k) = (sched.droneTeamSize j : ℝ) := by
        dsimp only [scheduleToCP3]; by_cases hk0 : sched.droneTeamSize j = 0
        · simp only [hk0, Nat.cast_zero]; exact Finset.sum_eq_zero fun k hk ↦ by
            have hb := (inst.droneBounds_valid j hj).1; have hm := Finset.mem_Icc.mp hk
            simp [show 0 ≠ k by omega]
        · have hb := (sched.customer_partition j).2 hk0
          rw [Finset.sum_eq_single (sched.droneTeamSize j)]
          · rw [cite_pos ⟨hj, rfl⟩, mul_one]
          · intro k _ hkne; rw [cite_neg (fun h ↦ hkne h.2.symm), mul_zero]
          · intro hm; exact (hm (Finset.mem_Icc.mpr ⟨hb.2.1, hb.2.2⟩)).elim
      rw [hkz]; dsimp only [scheduleToCP3]
      have hpull :
          (∑ a : Option C,
            @ite ℝ (IsDroneNode inst a ∧ a ≠ some j) (Classical.propDecidable _)
              (∑ d : Fin inst.numDrones,
                Optimization.tourArcFlow (droneMissionList sched d) a (some j)) 0) =
          ∑ d : Fin inst.numDrones, ∑ a : Option C,
            @ite ℝ (IsDroneNode inst a ∧ a ≠ some j) (Classical.propDecidable _)
              (Optimization.tourArcFlow (droneMissionList sched d) a (some j)) 0 :=
        (Finset.sum_congr rfl fun a _ ↦ cite_sum _ _ _).trans Finset.sum_comm
      rw [hpull]
      have hd_eq : ∀ d : Fin inst.numDrones,
          (∑ a : Option C, @ite ℝ (IsDroneNode inst a ∧ a ≠ some j) (Classical.propDecidable _)
            (Optimization.tourArcFlow (droneMissionList sched d) a (some j)) 0) =
          @ite ℝ (sched.droneAssigned d j = true) (Classical.propDecidable _) 1 0 := fun d ↦ by
        have hnd := droneMissionList_nodup sched d
        have hfull :
            (∑ a : Option C, @ite ℝ (IsDroneNode inst a ∧ a ≠ some j) (Classical.propDecidable _)
              (Optimization.tourArcFlow (droneMissionList sched d) a (some j)) 0) =
            ∑ a : Option C, Optimization.tourArcFlow (droneMissionList sched d) a (some j) :=
          Finset.sum_congr rfl fun a _ ↦ by
            by_cases ha : IsDroneNode inst a ∧ a ≠ some j
            · exact cite_pos ha _
            · rw [cite_neg ha]; symm; rw [Optimization.tourArcFlow_eq_zero_iff]
              intro harc; refine ha ⟨?_, harc.ne (fun hnil ↦ by
                have hm := harc.mem_right_some; rw [hnil] at hm; simp at hm) hnd⟩
              cases a with
              | none => exact isDroneNode_none inst
              | some i =>
                exact (isDroneNode_some_iff inst i).mpr
                  (not_mem_truckOnly_of_mem_droneMissionList sched harc.mem_left_some)
        rw [hfull, Optimization.sum_tourArcFlow_in_some hnd j]
        by_cases hda : sched.droneAssigned d j = true <;> simp [hda, mem_droneMissionList_iff]
      simp_rw [hd_eq]; rw [← sched.droneAssigned_count j, ← Finset.sum_boole]
      exact Finset.sum_congr rfl fun d _ ↦ by
        by_cases hda : sched.droneAssigned d j = true <;> simp [hda]
    · intro a b _ _ _; dsimp only [scheduleToCP3]
      by_cases hex : ∃ d : Fin inst.numDrones, Optimization.IsTourArc (droneMissionList sched d) a b
      · rw [cite_pos hex, mul_one]
        calc (∑ d : Fin inst.numDrones, Optimization.tourArcFlow (droneMissionList sched d) a b)
            ≤ ∑ d : Fin inst.numDrones, (1 : ℝ) :=
              Finset.sum_le_sum fun d _ ↦ (Optimization.isBinary_tourArcFlow _ a b).le_one
          _ = (inst.numDrones : ℝ) := by simp
      · rw [cite_neg hex, mul_zero]
        exact le_of_eq (Finset.sum_eq_zero fun d _ ↦
          Optimization.tourArcFlow_eq_zero_iff.mpr fun h ↦ hex ⟨d, h⟩)
    · intro a j hj _ ha hy1; dsimp only [scheduleToCP3] at hy1 ⊢
      by_cases hex : ∃ d : Fin inst.numDrones,
          Optimization.IsTourArc (droneMissionList sched d) a (some j)
      · obtain ⟨d, harc⟩ := hex
        obtain ⟨_, hjk, hsync⟩ := droneMissionList_arc_sync sched ha harc
        have hb := (sched.customer_partition j).2 hjk
        have htau :
            (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
              inst.droneTime j k * (@ite ℝ (j ∉ inst.truckOnly ∧ sched.droneTeamSize j = k)
                (Classical.propDecidable _) 1 0)) = inst.droneTime j (sched.droneTeamSize j) := by
          rw [Finset.sum_eq_single (sched.droneTeamSize j)]
          · rw [cite_pos ⟨hj, rfl⟩, mul_one]
          · intro k _ hkne; rw [cite_neg (fun h ↦ hkne h.2.symm), mul_zero]
          · intro hm; exact (hm (Finset.mem_Icc.mpr ⟨hb.2.1, hb.2.2⟩)).elim
        rw [htau]
        cases a with
        | none => dsimp only; rw [cite_pos hjk]; exact hsync
        | some i =>
            have hik : sched.droneTeamSize i ≠ 0 :=
              droneTeamSize_ne_zero_of_mem_droneMissionList sched harc.mem_left_some
            dsimp only; rw [cite_pos hik, cite_pos hjk]; exact hsync
      · rw [cite_neg hex] at hy1; norm_num at hy1
    · intro a b _ _ _; dsimp only [scheduleToCP3]
      refine ⟨Finset.sum_nonneg fun d _ ↦ (Optimization.isBinary_tourArcFlow _ a b).nonneg, ?_⟩
      calc (∑ d : Fin inst.numDrones, Optimization.tourArcFlow (droneMissionList sched d) a b)
          ≤ ∑ d : Fin inst.numDrones, (1 : ℝ) :=
            Finset.sum_le_sum fun d _ ↦ (Optimization.isBinary_tourArcFlow _ a b).le_one
        _ = (inst.numDrones : ℝ) := by simp
    · intro j _ k _; dsimp only [scheduleToCP3]; split_ifs <;>
        [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
    · intro a b _ _ _; dsimp only [scheduleToCP3]; split_ifs <;>
        [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
    · intro v _; dsimp only [scheduleToCP3]
      cases v with
      | none => exact le_rfl
      | some j =>
          by_cases hk0 : sched.droneTeamSize j = 0 <;> simp [hk0, sched.completionTime_nonneg]

/-! ### Source discrepancy witnesses for literal `(4c)` and literal `(6ac)` -/

private noncomputable def oneCustOneTruckInst : ProblemInstance (Fin 1) where
  truckOnly := ∅
  numDrones := 1
  numTrucks := 1
  truckTime u v := if u = v then 0 else 1
  minDrones _ := 1
  maxDrones _ := 1
  droneTime _ _ := 1
  truckTime_nonneg u v := by split_ifs <;> norm_num
  truckTime_self _ := by simp
  truckTime_triangle u v w := by split_ifs <;> simp_all
  droneBounds_valid _ _ := by omega
  droneTime_nonneg _ _ _ _ := by norm_num

private noncomputable def oneCustTwoTrucksInst : ProblemInstance (Fin 1) where
  truckOnly := ∅
  numDrones := 1
  numTrucks := 2
  truckTime u v := if u = v then 0 else 1
  minDrones _ := 1
  maxDrones _ := 1
  droneTime _ _ := 1
  truckTime_nonneg u v := by split_ifs <;> norm_num
  truckTime_self _ := by simp
  truckTime_triangle u v w := by split_ifs <;> simp_all
  droneBounds_valid _ _ := by omega
  droneTime_nonneg _ _ _ _ := by norm_num

/-- Counterexample showing that equating $\sum_{r} (1 - w^r_{jj})$ directly to
$\sum_{q_j \le k \le p_j} z^k_j$ (without the complement `1 -` on the right-hand side) forces
truck service and drone service at customer `0` to agree rather than partitioning them: on
`C = Fin 1`, `numTrucks = 1`, `numDrones = 1`, every binary `(w, z)` satisfying that equality
forces `1 - w 0 (some 0) (some 0) = z 0 1`, ruling out both pure truck-only (`z 0 1 = 0`) and
pure drone-only (`w 0 (some 0) (some 0) = 1`) service. -/
theorem literal_4c_forces_double_service :
    ∃ inst : ProblemInstance (Fin 1),
      inst.numTrucks = 1 ∧ inst.numDrones = 1 ∧ inst.truckOnly = ∅ ∧
      (∀ (w : Fin 1 → Option (Fin 1) → Option (Fin 1) → ℝ) (z : Fin 1 → ℕ → ℝ),
        (∀ r a b, Optimization.IsBinary (w r a b)) →
        (∀ k ∈ Finset.Icc (inst.minDrones 0) (inst.maxDrones 0), Optimization.IsBinary (z 0 k)) →
        (∑ r : Fin 1, (1 - w r (some 0) (some 0))) =
          ∑ k ∈ Finset.Icc (inst.minDrones 0) (inst.maxDrones 0), z 0 k →
        1 - w 0 (some 0) (some 0) = z 0 1 ∧
          ¬ ((w 0 (some 0) (some 0) = 0 ∧ z 0 1 = 0) ∨
            (w 0 (some 0) (some 0) = 1 ∧ z 0 1 = 1))) := by
  refine ⟨oneCustOneTruckInst, rfl, rfl, rfl, fun w z _ _ h4c_lit ↦ ?_⟩
  have heq : 1 - w 0 (some 0) (some 0) = z 0 1 := by
    simpa [oneCustOneTruckInst] using h4c_lit
  exact ⟨heq, fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith⟩

/-- Counterexample showing that imposing $w^r_{ij} \le 1 - w^r_{00}$ for all $i, j \in \mathcal{C}$
(including the diagonal $i = j$) is incompatible with leaving any truck unused when customers exist:
on a 1-customer, 2-truck, 1-drone instance (`C = Fin 1`, `numTrucks = 2`, `numDrones = 1`) that
admits a valid `Schedule`, every binary `w` satisfying per-truck DFJ tour flow and the unrestricted
inequality $w^r_{ij} \le 1 - w^r_{00}$ forces `w r none none = 0` and `w r (some 0) (some 0) = 0`
for both trucks `r`. -/
theorem literal_6ac_diagonal_infeasible :
    ∃ inst : ProblemInstance (Fin 1),
      inst.numTrucks = 2 ∧ inst.numDrones = 1 ∧ inst.truckOnly = ∅ ∧
      Nonempty (Schedule inst) ∧
      (∀ w : Fin 2 → Option (Fin 1) → Option (Fin 1) → ℝ,
        (∀ r a b, Optimization.IsBinary (w r a b)) →
        (∀ r, Optimization.IsDFJTourFlow
          (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) (w r a b) 0)
          (fun a ↦ 1 - w r a a)) →
        (∀ r, ∀ i j : Fin 1, w r (some i) (some j) ≤ 1 - w r none none) →
        ∀ r : Fin 2, w r none none = 0 ∧ w r (some 0) (some 0) = 0) := by
  let sched : Schedule oneCustTwoTrucksInst :=
    { truckRoute := fun r ↦ if r.1 = 0 then [0] else []
      droneTeamSize := fun _ ↦ 0
      droneAssigned := fun _ _ ↦ false
      completionTime := fun _ ↦ 0
      truckRoute_nodup := fun r ↦ by split_ifs <;> decide
      truckRoute_disjoint := fun r₁ r₂ hne ↦ by
        fin_cases r₁ <;> fin_cases r₂
        · exact (hne rfl).elim
        · simp
        · simp
        · exact (hne rfl).elim
      truckOnly_served := fun j hj ↦ by simp [oneCustTwoTrucksInst] at hj
      customer_partition := fun j ↦ by
        fin_cases j
        refine ⟨⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨0, by decide⟩, by simp⟩⟩, fun h0 ↦ (h0 rfl).elim⟩
      droneAssigned_count := fun j ↦ by fin_cases j; decide
      completionTime_nonneg := fun _ ↦ le_rfl
      completionTime_ge_droneTime := fun _ h0 ↦ (h0 rfl).elim
      drone_sync_nonoverlap := fun _ _ _ _ h1 _ ↦ by simp at h1 }
  refine ⟨oneCustTwoTrucksInst, rfl, rfl, rfl, Nonempty.intro sched,
    fun w hw_bin h6c h6ac_lit r ↦ ?_⟩
  have hdiag := h6ac_lit r 0 0
  rcases hw_bin r none none with h0 | h1
  · rcases hw_bin r (some 0) (some 0) with hs0 | hs1
    · exact ⟨h0, hs0⟩
    · exfalso
      have hsum := (h6c r).sum_out_eq (some 0)
      rw [hs1, sub_self, Fintype.sum_option] at hsum
      have hn0 : w r (some 0) none = 0 := by
        have hpos1 : 0 ≤ ∑ i : Fin 1,
            @ite ℝ ((some 0 : Option (Fin 1)) ≠ some i) (Classical.propDecidable _)
              (w r (some 0) (some i)) 0 :=
          Finset.sum_nonneg fun i _ ↦ by
            by_cases hi : (some 0 : Option (Fin 1)) ≠ some i
            · rw [cite_pos hi]; exact (hw_bin r (some 0) (some i)).nonneg
            · rw [cite_neg hi]
        have hn_nn : 0 ≤ w r (some 0) none := (hw_bin r (some 0) none).nonneg
        rw [cite_pos (by simp)] at hsum
        linarith
      have htot := (h6c r).sum_in_eq none
      have h2 : ∑ a : Option (Fin 1),
          @ite ℝ (a ≠ none) (Classical.propDecidable _) (w r a none) 0 = 1 - w r none none := htot
      rw [Fintype.sum_option, Fin.sum_univ_one] at h2
      have hself : @ite ℝ ((none : Option (Fin 1)) ≠ none) (Classical.propDecidable _)
          (w r none none) 0 = 0 := cite_neg (fun h ↦ h rfl) _
      have hs0n : @ite ℝ ((some (0 : Fin 1) : Option (Fin 1)) ≠ none) (Classical.propDecidable _)
          (w r (some 0) none) 0 = w r (some 0) none := cite_pos (by simp) _
      rw [hself, hs0n, zero_add] at h2
      linarith
  · exfalso
    have hnone : w r (some 0) (some 0) = 1 := by
      have hu := (h6c r).u_some_le_u_none 0
      rcases hw_bin r (some 0) (some 0) with hs0 | hs1 <;> linarith
    linarith

end Papers.arxiv_2307_03523
