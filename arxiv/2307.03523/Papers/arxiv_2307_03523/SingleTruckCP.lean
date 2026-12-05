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
# Single-Truck Constraint Programming Model and Valid Inequality for PDSTSP-c

Formalizes Section 2.2 (`\label{tspmodel}`, model `(CP1)`, constraints `(1a)`–`(18a)`, compiled
equations `(1)`–`(15)`) and Section 2.3 (`\label{sva}`, valid inequality `(16)` / `\label{va}`) of
`arXiv:2307.03523` for the Parallel Drone Scheduling Traveling Salesman Problem with Collective
Drones (PDSTSP-c), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03523.CP1Solution`: decision-variable tuple `(x, z, y, f, T, alpha)` of the
  single-truck Constraint Programming model `(CP1)`.
- `Papers.arxiv_2307_03523.IsCP1Feasible`: feasibility predicate encoding constraints
  `(2a)`–`(18a)` of `(CP1)`, including optional-loop `Circuit` subtour elimination via
  `Optimization.IsDFJTourFlow`.
- `Papers.arxiv_2307_03523.valid_inequality_cp1`: proof of valid inequality `(16)` (`\label{va}`,
  $m \alpha \ge \sum_{j \in \mathcal{C}_{\mathcal{F}}} \sum_{k=q_j}^{p_j} k \tau^k_j z^k_j$)
  for every feasible `(CP1)` solution.
- `Papers.arxiv_2307_03523.schedule_to_cp1_feasible`: construction mapping any single-truck
  combinatorial `Schedule inst` to a feasible `CP1Solution C` with `alpha = sched.makespan`.
- `Papers.arxiv_2307_03523.cp1_feasible_truckRoute_exists`: unique duplicate-free truck route
  extraction from any feasible `(CP1)` solution.
- `Papers.arxiv_2307_03523.exists_waiting_time_slack_witness`: concrete 3-drone, 3-customer
  instance demonstrating that valid inequality `(16)` yields lower bound `32 / 3` whereas every
  feasible `Schedule` has `makespan ≥ 12 > 32 / 3` due to multi-drone synchronization.

## Source correspondence

Corresponds to `PDSTSP-c404.tex` (`arXiv:2307.03523`):
- Section 2.2: model `(CP1)` and constraints `(1a)`–`(18a)` (`(1)`–`(15)`).
- Section 2.3: valid inequality `(16)` and synchronization slack
  remark.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03523

open PaperLib

/-- Decision-variable tuple `(x, z, y, f, T, alpha)` for the single-truck Constraint Programming
formulation of PDSTSP-c. -/
@[ext]
structure CP1Solution (C : Type*) where
  /-- Truck tour routing binary variables $x_{ij}$ on $V = \{0\} \cup \mathcal{C}$ (`none` is
  depot $0$; diagonal $x_{jj} = 1$ indicates customer $j$ is skipped by the truck). -/
  x : Option C → Option C → ℝ
  /-- Collective drone team-size selection binary variables $z^k_j$ for customer $j$ and team
  size $k$. -/
  z : C → ℕ → ℝ
  /-- Drone schedule precedence indicator variables $y_{ij}$ on drone-network vertices. -/
  y : Option C → Option C → ℝ
  /-- Continuous flow variables $f_{ij}$ counting drones serving $i$ right before $j$. -/
  f : Option C → Option C → ℝ
  /-- Drone mission completion time variables $T_j$ ($T_{\mathrm{none}} = T_0$ is depot
  availability). -/
  T : Option C → ℝ
  /-- Makespan variable $\alpha$ bounding all truck and drone completion times. -/
  alpha : ℝ

/-- Feasibility predicate for a single-truck Constraint Programming solution `sol` relative to
`inst`, enforcing makespan bounds, truck-versus-drone customer partitioning, optional-loop
DFJ truck tour flow on `{a ↦ 1 - sol.x a a}`, collective drone flow capacities and conservation on
`IsDroneNode inst`, precedence arrival propagation, and variable domain constraints. -/
def IsCP1Feasible {C : Type*} [Fintype C] (inst : ProblemInstance C) (sol : CP1Solution C) : Prop :=
  (∑ a : Option C, ∑ b : Option C,
    @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol.x a b) 0 ≤ sol.alpha) ∧
  (∀ j ∉ inst.truckOnly, sol.T (some j) ≤ sol.alpha) ∧
  (∀ j ∉ inst.truckOnly, sol.x (some j) (some j) =
    ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) ∧
  (∀ j ∈ inst.truckOnly, sol.x (some j) (some j) = 0) ∧
  (∀ j ∉ inst.truckOnly, Optimization.IsBinary (sol.x (some j) (some j))) ∧
  Optimization.IsBinary (sol.x none none) ∧
  Optimization.IsDFJTourFlow
    (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.x a b) 0)
    (fun a ↦ 1 - sol.x a a) ∧
  (∑ j ∈ @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _) Finset.univ,
    sol.f none (some j) ≤ (inst.numDrones : ℝ)) ∧
  (∀ j ∉ inst.truckOnly,
    ∑ a ∈ @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ some j)
        (Classical.decPred _) Finset.univ, sol.f a (some j) =
      ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), (k : ℝ) * sol.z j k) ∧
  (∀ v : Option C, IsDroneNode inst v →
    ∑ a ∈ @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ v)
        (Classical.decPred _) Finset.univ, sol.f a v =
      ∑ b ∈ @Finset.filter (Option C) (fun b ↦ IsDroneNode inst b ∧ b ≠ v)
        (Classical.decPred _) Finset.univ, sol.f v b) ∧
  (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
    sol.f a b ≤ (inst.numDrones : ℝ) * sol.y a b) ∧
  (∀ a : Option C, ∀ j : C, IsDroneNode inst a → j ∉ inst.truckOnly → a ≠ some j →
    sol.y a (some j) = 1 →
    sol.T a + ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
      inst.droneTime j k * sol.z j k ≤ sol.T (some j)) ∧
  (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
    0 ≤ sol.f a b ∧ sol.f a b ≤ (inst.numDrones : ℝ)) ∧
  (∀ a b : Option C, Optimization.IsBinary (sol.x a b)) ∧
  (∀ j ∉ inst.truckOnly, ∀ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
    Optimization.IsBinary (sol.z j k)) ∧
  (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
    Optimization.IsBinary (sol.y a b)) ∧
  0 ≤ sol.alpha ∧ (∀ a : Option C, IsDroneNode inst a → 0 ≤ sol.T a)

/-- Definitional unfolding of `IsCP1Feasible`. -/
theorem isCP1Feasible_def {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sol : CP1Solution C) :
    IsCP1Feasible inst sol =
      ((∑ a : Option C, ∑ b : Option C,
        @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol.x a b) 0 ≤ sol.alpha) ∧
      (∀ j ∉ inst.truckOnly, sol.T (some j) ≤ sol.alpha) ∧
      (∀ j ∉ inst.truckOnly, sol.x (some j) (some j) =
        ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) ∧
      (∀ j ∈ inst.truckOnly, sol.x (some j) (some j) = 0) ∧
      (∀ j ∉ inst.truckOnly, Optimization.IsBinary (sol.x (some j) (some j))) ∧
      Optimization.IsBinary (sol.x none none) ∧
      Optimization.IsDFJTourFlow
        (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.x a b) 0)
        (fun a ↦ 1 - sol.x a a) ∧
      (∑ j ∈ @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _) Finset.univ,
        sol.f none (some j) ≤ (inst.numDrones : ℝ)) ∧
      (∀ j ∉ inst.truckOnly,
        ∑ a ∈ @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ some j)
            (Classical.decPred _) Finset.univ, sol.f a (some j) =
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), (k : ℝ) * sol.z j k) ∧
      (∀ v : Option C, IsDroneNode inst v →
        ∑ a ∈ @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ v)
            (Classical.decPred _) Finset.univ, sol.f a v =
          ∑ b ∈ @Finset.filter (Option C) (fun b ↦ IsDroneNode inst b ∧ b ≠ v)
            (Classical.decPred _) Finset.univ, sol.f v b) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        sol.f a b ≤ (inst.numDrones : ℝ) * sol.y a b) ∧
      (∀ a : Option C, ∀ j : C, IsDroneNode inst a → j ∉ inst.truckOnly → a ≠ some j →
        sol.y a (some j) = 1 →
        sol.T a + ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
          inst.droneTime j k * sol.z j k ≤ sol.T (some j)) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        0 ≤ sol.f a b ∧ sol.f a b ≤ (inst.numDrones : ℝ)) ∧
      (∀ a b : Option C, Optimization.IsBinary (sol.x a b)) ∧
      (∀ j ∉ inst.truckOnly, ∀ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        Optimization.IsBinary (sol.z j k)) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        Optimization.IsBinary (sol.y a b)) ∧
      0 ≤ sol.alpha ∧ (∀ a : Option C, IsDroneNode inst a → 0 ≤ sol.T a)) := by
  unfold IsCP1Feasible; rfl

/-- Characterization of `IsCP1Feasible`. -/
@[simp, grind =]
theorem isCP1Feasible_iff {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol : CP1Solution C} :
    IsCP1Feasible inst sol ↔
      (∑ a : Option C, ∑ b : Option C,
        @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol.x a b) 0 ≤ sol.alpha) ∧
      (∀ j ∉ inst.truckOnly, sol.T (some j) ≤ sol.alpha) ∧
      (∀ j ∉ inst.truckOnly, sol.x (some j) (some j) =
        ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) ∧
      (∀ j ∈ inst.truckOnly, sol.x (some j) (some j) = 0) ∧
      (∀ j ∉ inst.truckOnly, Optimization.IsBinary (sol.x (some j) (some j))) ∧
      Optimization.IsBinary (sol.x none none) ∧
      Optimization.IsDFJTourFlow
        (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.x a b) 0)
        (fun a ↦ 1 - sol.x a a) ∧
      (∑ j ∈ @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _) Finset.univ,
        sol.f none (some j) ≤ (inst.numDrones : ℝ)) ∧
      (∀ j ∉ inst.truckOnly,
        ∑ a ∈ @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ some j)
            (Classical.decPred _) Finset.univ, sol.f a (some j) =
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), (k : ℝ) * sol.z j k) ∧
      (∀ v : Option C, IsDroneNode inst v →
        ∑ a ∈ @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ v)
            (Classical.decPred _) Finset.univ, sol.f a v =
          ∑ b ∈ @Finset.filter (Option C) (fun b ↦ IsDroneNode inst b ∧ b ≠ v)
            (Classical.decPred _) Finset.univ, sol.f v b) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        sol.f a b ≤ (inst.numDrones : ℝ) * sol.y a b) ∧
      (∀ a : Option C, ∀ j : C, IsDroneNode inst a → j ∉ inst.truckOnly → a ≠ some j →
        sol.y a (some j) = 1 →
        sol.T a + ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
          inst.droneTime j k * sol.z j k ≤ sol.T (some j)) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        0 ≤ sol.f a b ∧ sol.f a b ≤ (inst.numDrones : ℝ)) ∧
      (∀ a b : Option C, Optimization.IsBinary (sol.x a b)) ∧
      (∀ j ∉ inst.truckOnly, ∀ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        Optimization.IsBinary (sol.z j k)) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        Optimization.IsBinary (sol.y a b)) ∧
      0 ≤ sol.alpha ∧ (∀ a : Option C, IsDroneNode inst a → 0 ≤ sol.T a) := by
  rw [isCP1Feasible_def]

/-! ### Valid inequality `(16)` -/

private lemma binary_sum_le_one_prod {S : Finset ℕ} {z : ℕ → ℝ}
    (hz : ∀ k ∈ S, Optimization.IsBinary (z k)) (hsum : ∑ k ∈ S, z k ≤ 1)
    (a b : ℕ → ℝ) :
    (∑ k ∈ S, a k * z k) * (∑ k ∈ S, b k * z k) = ∑ k ∈ S, a k * b k * z k := by
  classical
  have h1 : (∑ k ∈ S, a k * z k) * (∑ k' ∈ S, b k' * z k') =
      ∑ k ∈ S, ∑ k' ∈ S, (a k * b k') * (z k * z k') := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by ring
  rw [h1]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_eq_single k]
  · rw [(hz k hk).mul_self]
  · intro k' hk' hne
    rcases hz k hk with h0 | h1
    · simp [h0]
    · rcases hz k' hk' with h0' | h1'
      · simp [h0']
      · exfalso
        have hpair := Finset.add_le_sum (fun i hi ↦ (hz i hi).nonneg) hk hk' hne.symm
        linarith
  · intro hnot; exact (hnot hk).elim

private lemma sum_droneCustomers_eq {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (g : Option C → ℝ) :
    (∑ j ∈ @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _) Finset.univ,
      g (some j)) =
    ∑ v ∈ @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ none)
      (Classical.decPred _) Finset.univ, g v := by
  classical
  refine Finset.sum_bij (fun (j : C) _ ↦ (some j : Option C)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j ∉ inst.truckOnly := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj |>.2
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, (isDroneNode_some_iff inst j).mpr hj', Option.some_ne_none j⟩
  · intro _ _ _ _ heq; exact Option.some.inj heq
  · intro v hv
    obtain ⟨_, hnode, hne⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv
    cases v with
    | none => exact (hne rfl).elim
    | some j =>
      exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ j, (isDroneNode_some_iff inst j).mp hnode⟩, rfl⟩
  · intro _ _; rfl

/-- Total collective drone-hours $\sum_{j \in \mathcal{C}_{\mathcal{F}}}
\sum_{k=q_j}^{p_j} k \tau^k_j z^k_j$ cannot exceed $m \alpha$ for any feasible single-truck CP
solution `sol`. -/
theorem valid_inequality_cp1 {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol : CP1Solution C}
    (h : IsCP1Feasible inst sol) :
    ∑ j ∈ @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _) Finset.univ,
      ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        (k : ℝ) * inst.droneTime j k * sol.z j k ≤
      (inst.numDrones : ℝ) * sol.alpha := by
  classical
  rw [isCP1Feasible_iff] at h
  obtain ⟨_, h3a, h4a, _, h6b, _, _, h7a, h8a, h9a, h10a, h12a, h13a, _, h16a, h17a,
    halpha0, hT0⟩ := h
  let VF : Finset (Option C) := Finset.univ.filter (fun a ↦ IsDroneNode inst a)
  let CF : Finset C :=
    @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _) Finset.univ
  have hcons : ∑ a ∈ VF, ∑ b ∈ VF, (if a ≠ b then sol.f a b * (sol.T b - sol.T a) else 0) = 0 := by
    have hsplit :
        (∑ a ∈ VF, ∑ b ∈ VF, (if a ≠ b then sol.f a b * (sol.T b - sol.T a) else 0)) =
        (∑ a ∈ VF, ∑ b ∈ VF, (if a ≠ b then sol.f a b * sol.T b else 0)) -
          (∑ a ∈ VF, ∑ b ∈ VF, (if a ≠ b then sol.f a b * sol.T a else 0)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
    rw [hsplit, Finset.sum_comm]
    have hfirst :
        (∑ b ∈ VF, ∑ a ∈ VF, (if a ≠ b then sol.f a b * sol.T b else 0)) =
        ∑ v ∈ VF,
          (∑ a ∈ @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ v)
              (Classical.decPred _) Finset.univ, sol.f a v) * sol.T v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul]; congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext a; simp [VF]
    have hsecond :
        (∑ a ∈ VF, ∑ b ∈ VF, (if a ≠ b then sol.f a b * sol.T a else 0)) =
        ∑ v ∈ VF,
          (∑ b ∈ @Finset.filter (Option C) (fun b ↦ IsDroneNode inst b ∧ b ≠ v)
              (Classical.decPred _) Finset.univ, sol.f v b) * sol.T v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul]; congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b; simp only [VF, Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
    rw [hfirst, hsecond, sub_eq_zero]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [h9a v (Finset.mem_filter.mp hv).2]
  have harc_bound : ∀ a ∈ VF, ∀ b ∈ VF,
      (if a ≠ b then
        match b with
        | none => -sol.alpha * sol.f a none
        | some j => sol.f a (some j) *
            ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
              inst.droneTime j k * sol.z j k
      else 0) ≤
      (if a ≠ b then sol.f a b * (sol.T b - sol.T a) else 0) := by
    intro a ha b hb
    have haNode : IsDroneNode inst a := (Finset.mem_filter.mp ha).2
    have hbNode : IsDroneNode inst b := (Finset.mem_filter.mp hb).2
    split_ifs with hab
    · have hf0 : 0 ≤ sol.f a b := (h13a a b haNode hbNode hab).1
      cases b with
      | none =>
        have hTnone : 0 ≤ sol.T none := hT0 none (isDroneNode_none inst)
        cases a with
        | none => exact (hab rfl).elim
        | some i =>
          have hTa : sol.T (some i) ≤ sol.alpha := h3a i ((isDroneNode_some_iff inst i).mp haNode)
          nlinarith
      | some j =>
        have hj : j ∉ inst.truckOnly := (isDroneNode_some_iff inst j).mp hbNode
        rcases eq_or_lt_of_le hf0 with hfzero | hfpos
        · simp [← hfzero]
        · have hypos : 0 < (inst.numDrones : ℝ) * sol.y a (some j) :=
            lt_of_lt_of_le hfpos (h10a a (some j) haNode hbNode hab)
          have hy1 : sol.y a (some j) = 1 :=
            (h17a a (some j) haNode hbNode hab).eq_one_of_ne_zero fun hy0 ↦ by
              rw [hy0, mul_zero] at hypos; exact lt_irrefl 0 hypos
          have hTstep := h12a a j haNode hj hab hy1
          nlinarith
    · exact le_rfl
  have hsum_le :
      (∑ a ∈ VF, ∑ b ∈ VF,
        (if a ≠ b then
          match b with
          | none => -sol.alpha * sol.f a none
          | some j => sol.f a (some j) *
              ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
                inst.droneTime j k * sol.z j k
        else 0)) ≤ 0 := by
    conv_rhs => rw [← hcons]
    exact Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ harc_bound a ha b hb
  rw [Finset.sum_comm] at hsum_le
  have hnone_mem : none ∈ VF := Finset.mem_filter.mpr ⟨Finset.mem_univ none, isDroneNode_none inst⟩
  rw [← Finset.add_sum_erase VF _ hnone_mem] at hsum_le
  have herase_eq : VF.erase none =
      @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ none)
        (Classical.decPred _) Finset.univ := by ext v; simp [VF, and_comm]
  rw [herase_eq, ← sum_droneCustomers_eq inst] at hsum_le
  have hdepot_term :
      (∑ a ∈ VF, (if a ≠ none then -sol.alpha * sol.f a none else 0)) =
      -sol.alpha * ∑ j ∈ CF, sol.f none (some j) := by
    have hset : VF.filter (fun a ↦ a ≠ none) =
        @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ none)
          (Classical.decPred _) Finset.univ := by ext a; simp [VF]
    rw [← Finset.sum_filter, hset, ← Finset.mul_sum, h9a none (isDroneNode_none inst),
      ← sum_droneCustomers_eq inst]
  have hcust_term :
      (∑ j ∈ CF, ∑ a ∈ VF,
        (if a ≠ some j then sol.f a (some j) *
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
            inst.droneTime j k * sol.z j k
        else 0)) =
      ∑ j ∈ CF, ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        (k : ℝ) * inst.droneTime j k * sol.z j k := by
    refine Finset.sum_congr rfl fun j hjCF ↦ ?_
    have hj : j ∉ inst.truckOnly :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hjCF |>.2
    have hset : VF.filter (fun a ↦ a ≠ some j) =
        @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ some j)
          (Classical.decPred _) Finset.univ := by ext a; simp [VF]
    rw [← Finset.sum_filter, hset, ← Finset.sum_mul, h8a j hj]
    have hsum_le1 : ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k ≤ 1 := by
      rw [← h4a j hj]; exact (h6b j hj).le_one
    exact binary_sum_le_one_prod (h16a j hj) hsum_le1 (fun k ↦ (k : ℝ)) (fun k ↦ inst.droneTime j k)
  rw [hdepot_term, hcust_term] at hsum_le
  have h7a' : ∑ j ∈ CF, sol.f none (some j) ≤ (inst.numDrones : ℝ) := h7a
  have hbound_depot :
      sol.alpha * ∑ j ∈ CF, sol.f none (some j) ≤ (inst.numDrones : ℝ) * sol.alpha := by
    calc sol.alpha * ∑ j ∈ CF, sol.f none (some j)
        ≤ sol.alpha * (inst.numDrones : ℝ) := mul_le_mul_of_nonneg_left h7a' halpha0
      _ = (inst.numDrones : ℝ) * sol.alpha := mul_comm _ _
  change ∑ j ∈ CF, _ ≤ _
  linarith

/-! ### Unique truck route extraction from `(CP1)` -/

/-- Unique duplicate-free truck route reconstruction from any feasible single-truck CP solution:
there exists a unique list `L : List C` with `L.Nodup` containing every `j ∈ inst.truckOnly`,
matching `j ∈ L ↔ sol.x (some j) (some j) = 0` and `sol.x a b = Optimization.tourArcFlow L a b`
for `a ≠ b`, and satisfying `truckRouteDuration inst L ≤ sol.alpha`. -/
theorem cp1_feasible_truckRoute_exists {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol : CP1Solution C}
    (h : IsCP1Feasible inst sol) :
    ∃! L : List C,
      L.Nodup ∧
      (∀ j ∈ inst.truckOnly, j ∈ L) ∧
      (∀ j : C, j ∈ L ↔ sol.x (some j) (some j) = 0) ∧
      (∀ a b : Option C, a ≠ b → sol.x a b = Optimization.tourArcFlow L a b) ∧
      truckRouteDuration inst L =
        ∑ a : Option C, ∑ b : Option C,
          @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol.x a b) 0 ∧
      truckRouteDuration inst L ≤ sol.alpha := by
  classical
  rw [isCP1Feasible_iff] at h
  obtain ⟨h2a, _, _, h6a_to, _, h6a_none, h6a_dfj, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  let x' : Option C → Option C → ℝ :=
    fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.x a b) 0
  let u' : Option C → ℝ := fun a ↦ 1 - sol.x a a
  rcases h6a_none with hxnone0 | hxnone1
  · have hunone : u' none = 1 := by simp [u', hxnone0]
    obtain ⟨L, ⟨hLne, hLnd, hx_eq, hu_eq⟩, _⟩ := h6a_dfj.existsUnique_tourList hunone
    have hmem_iff : ∀ j : C, j ∈ L ↔ sol.x (some j) (some j) = 0 := by
      intro j
      have huj := congrFun hu_eq (some j); dsimp only [u'] at huj
      split_ifs at huj with hjL
      · exact ⟨fun _ ↦ by linarith, fun _ ↦ hjL⟩
      · exact ⟨fun hmem ↦ (hjL hmem).elim, fun hx0 ↦ by linarith⟩
    have harc_eq : ∀ a b : Option C, a ≠ b → sol.x a b = Optimization.tourArcFlow L a b :=
      fun a b hab ↦ by simpa [x', hab] using congrFun (congrFun hx_eq a) b
    have hdur_eq :
        truckRouteDuration inst L =
          ∑ a : Option C, ∑ b : Option C,
            @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol.x a b) 0 := by
      rw [truckRouteDuration_of_ne_nil inst hLne]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a ≠ b
      · simp [hab, harc_eq a b hab]
      · push Not at hab; subst hab; simp [inst.truckTime_self]
    refine ⟨L, ⟨hLnd, fun j hj ↦ (hmem_iff j).mpr (h6a_to j hj), hmem_iff, harc_eq, hdur_eq,
      hdur_eq ▸ h2a⟩, ?_⟩
    rintro L' ⟨hL'nd, _, hmem', harc', _, _⟩
    have hL'ne : L' ≠ [] := by
      intro hnil
      obtain ⟨j, hjL⟩ := List.exists_mem_of_ne_nil L hLne
      have hjL' : j ∈ L' := (hmem' j).mpr ((hmem_iff j).mp hjL)
      simp [hnil] at hjL'
    have hx_eq' : x' = Optimization.tourArcFlow L' := by
      funext a b; by_cases hab : a ≠ b
      · simp [x', hab, harc' a b hab]
      · push Not at hab; subst hab; simp [x', Optimization.tourArcFlow_self hL'ne hL'nd]
    exact (Optimization.tourArcFlow_eq_iff hL'ne hL'nd hLne hLnd).mp (hx_eq'.symm.trans hx_eq)
  · have hunone : u' none = 0 := by simp [u', hxnone1]
    obtain ⟨hx0, hu0⟩ := h6a_dfj.eq_zero_of_u_none_eq_zero hunone
    have hxsome1 : ∀ j : C, sol.x (some j) (some j) = 1 := fun j ↦ by
      have huj : u' (some j) = 0 := congrFun hu0 (some j); dsimp only [u'] at huj; linarith
    have harc0 : ∀ a b : Option C, a ≠ b → sol.x a b = 0 :=
      fun a b hab ↦ by simpa [x', hab] using congrFun (congrFun hx0 a) b
    have hdur0 :
        truckRouteDuration inst [] =
          ∑ a : Option C, ∑ b : Option C,
            @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol.x a b) 0 := by
      rw [truckRouteDuration_nil]; symm
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hab : a ≠ b <;> simp [hab, harc0]
    refine ⟨[], ⟨List.nodup_nil, ?_, ?_, ?_, hdur0, hdur0 ▸ h2a⟩, ?_⟩
    · intro j hj; linarith [h6a_to j hj, hxsome1 j]
    · intro j; simp [hxsome1 j]
    · intro a b hab
      rw [harc0 a b hab, eq_comm, Optimization.tourArcFlow_eq_zero_iff]
      intro harc; obtain ⟨rfl, rfl⟩ := Optimization.isTourArc_nil_iff.mp harc; exact hab rfl
    · rintro L' ⟨_, _, hmem', _, _, _⟩
      cases L' with
      | nil => rfl
      | cons j _ => have hx0' := (hmem' j).mp (List.mem_cons_self ..); linarith [hxsome1 j]

/-! ### Embedding of single-truck combinatorial schedules into `(CP1)` -/

private def droneKeyLe {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (i j : C) : Prop :=
  sched.completionTime i < sched.completionTime j ∨
    (sched.completionTime i = sched.completionTime j ∧
      (-inst.droneTime i (sched.droneTeamSize i) < -inst.droneTime j (sched.droneTeamSize j) ∨
        (-inst.droneTime i (sched.droneTeamSize i) = -inst.droneTime j (sched.droneTeamSize j) ∧
          Fintype.equivFin C i ≤ Fintype.equivFin C j)))

private lemma droneKeyLe_trans {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {i j k : C}
    (hij : droneKeyLe sched i j) (hjk : droneKeyLe sched j k) :
    droneKeyLe sched i k := by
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

private lemma droneKeyLe_antisymm {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {i j : C}
    (hij : droneKeyLe sched i j) (hji : droneKeyLe sched j i) :
    i = j := by
  rcases hij with h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩ <;>
    rcases hji with h1' | ⟨he1', h2' | ⟨he2', h3'⟩⟩ <;> try linarith
  exact (Fintype.equivFin C).injective (le_antisymm h3 h3')

private lemma droneKeyLe_total {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (i j : C) :
    droneKeyLe sched i j ∨ droneKeyLe sched j i := by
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

private lemma drone_sync_of_droneKeyLe {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) {d : Fin inst.numDrones}
    {i j : C} (hij : i ≠ j)
    (hdi : sched.droneAssigned d i = true) (hdj : sched.droneAssigned d j = true)
    (hle : droneKeyLe sched i j) :
    sched.completionTime i + inst.droneTime j (sched.droneTeamSize j) ≤ sched.completionTime j := by
  have hki_ne : sched.droneTeamSize i ≠ 0 := by
    rw [← sched.droneAssigned_count i]
    exact Finset.card_ne_zero.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdi⟩⟩
  have hkj_ne : sched.droneTeamSize j ≠ 0 := by
    rw [← sched.droneAssigned_count j]
    exact Finset.card_ne_zero.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdj⟩⟩
  obtain ⟨hi_el, hi_lo, hi_hi⟩ := (sched.customer_partition i).2 hki_ne
  obtain ⟨hj_el, hj_lo, hj_hi⟩ := (sched.customer_partition j).2 hkj_ne
  have hti0 := inst.droneTime_nonneg i hi_el _ (Finset.mem_Icc.mpr ⟨hi_lo, hi_hi⟩)
  have htj0 := inst.droneTime_nonneg j hj_el _ (Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩)
  rcases sched.drone_sync_nonoverlap d i j hij hdi hdj with hok | hrev
  · exact hok
  · rcases hle with hlt | ⟨_, hrest⟩
    · linarith
    · have htj_le_ti :
          inst.droneTime j (sched.droneTeamSize j) ≤ inst.droneTime i (sched.droneTeamSize i) := by
        rcases hrest with hlt2 | ⟨heq2, _⟩ <;> linarith
      linarith

private noncomputable def droneSortedSeq {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (d : Fin inst.numDrones) : List C :=
  @Finset.sort C
    (@Finset.filter C (fun j : C ↦ sched.droneAssigned d j = true)
      (Classical.decPred _) Finset.univ)
    (droneKeyLe sched) (Classical.decRel _) ⟨fun _ _ _ ↦ droneKeyLe_trans sched⟩
    ⟨fun _ _ ↦ droneKeyLe_antisymm sched⟩ ⟨droneKeyLe_total sched⟩

private lemma droneSortedSeq_nodup {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (d : Fin inst.numDrones) :
    (droneSortedSeq sched d).Nodup := by
  classical
  have : IsTrans C (droneKeyLe sched) := ⟨fun _ _ _ ↦ droneKeyLe_trans sched⟩
  have : Std.Antisymm (droneKeyLe sched) := ⟨fun _ _ ↦ droneKeyLe_antisymm sched⟩
  have : Std.Total (droneKeyLe sched) := ⟨droneKeyLe_total sched⟩
  exact Finset.sort_nodup _ _

private lemma mem_droneSortedSeq_iff {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (d : Fin inst.numDrones) (j : C) :
    j ∈ droneSortedSeq sched d ↔ sched.droneAssigned d j = true := by
  rw [droneSortedSeq, @Finset.mem_sort]
  simp

private lemma droneSortedSeq_sorted {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) (d : Fin inst.numDrones) :
    (droneSortedSeq sched d).Pairwise (droneKeyLe sched) := by
  classical
  have : IsTrans C (droneKeyLe sched) := ⟨fun _ _ _ ↦ droneKeyLe_trans sched⟩
  have : Std.Antisymm (droneKeyLe sched) := ⟨fun _ _ ↦ droneKeyLe_antisymm sched⟩
  have : Std.Total (droneKeyLe sched) := ⟨droneKeyLe_total sched⟩
  exact Finset.pairwise_sort _ _

/-- Every combinatorial schedule `sched : Schedule inst` of a single-truck PDSTSP-c instance
(`IsSingleTruck inst`) induces a feasible single-truck CP solution `sol` with
`sol.alpha = sched.makespan`. -/
theorem schedule_to_cp1_feasible {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (htruck : IsSingleTruck inst) (sched : Schedule inst) :
    ∃ sol : CP1Solution C, IsCP1Feasible inst sol ∧ sol.alpha = sched.makespan := by
  classical
  have htrucks1 : inst.numTrucks = 1 := (isSingleTruck_iff inst).mp htruck
  let r0 : Fin inst.numTrucks := ⟨0, by omega⟩
  let L : List C := sched.truckRoute r0
  have hLnd : L.Nodup := sched.truckRoute_nodup r0
  have hmem_L_iff : ∀ j : C, j ∈ L ↔ sched.droneTeamSize j = 0 := fun j ↦ by
    rw [← (sched.customer_partition j).1]
    refine ⟨fun hj ↦ ⟨r0, hj⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    have hrr0 : r = r0 := Fin.ext (by omega)
    rwa [hrr0] at hr
  let usesArc : Fin inst.numDrones → Option C → Option C → Prop :=
    fun d a b ↦ droneSortedSeq sched d ≠ [] ∧ Optimization.IsTourArc (droneSortedSeq sched d) a b
  let sol : CP1Solution C :=
    { x := fun a b ↦
        if a ≠ b then Optimization.tourArcFlow L a b
        else match a with
          | none => if L = [] then 1 else 0
          | some j => if sched.droneTeamSize j = 0 then 0 else 1
      z := fun j k ↦ if sched.droneTeamSize j = k ∧ k ≠ 0 then 1 else 0
      y := fun a b ↦ if ∃ d : Fin inst.numDrones, usesArc d a b then 1 else 0
      f := fun a b ↦ ((Finset.univ.filter fun d : Fin inst.numDrones ↦ usesArc d a b).card : ℝ)
      T := fun a ↦ match a with
        | none => 0
        | some j => if sched.droneTeamSize j = 0 then 0 else sched.completionTime j
      alpha := sched.makespan }
  have hseq_ne_of_mem : ∀ {d : Fin inst.numDrones} {j : C},
      j ∈ droneSortedSeq sched d → droneSortedSeq sched d ≠ [] := fun hj hnil ↦ by simp [hnil] at hj
  have hmem_seq_props : ∀ {d : Fin inst.numDrones} {j : C},
      j ∈ droneSortedSeq sched d → sched.droneTeamSize j ≠ 0 ∧ j ∉ inst.truckOnly := by
    intro d j hj
    have hd := (mem_droneSortedSeq_iff sched d j).mp hj
    have hk_ne : sched.droneTeamSize j ≠ 0 := by
      rw [← sched.droneAssigned_count j]
      exact Finset.card_ne_zero.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩
    exact ⟨hk_ne, ((sched.customer_partition j).2 hk_ne).1⟩
  have huses_droneNode : ∀ {d : Fin inst.numDrones} {a b : Option C},
      usesArc d a b → IsDroneNode inst a ∧ IsDroneNode inst b ∧ a ≠ b := by
    rintro d a b ⟨hne, harc⟩
    refine ⟨?_, ?_, harc.ne hne (droneSortedSeq_nodup sched d)⟩
    · rw [isDroneNode_iff]; intro i hi; subst hi; exact (hmem_seq_props harc.mem_left_some).2
    · rw [isDroneNode_iff]; intro j hj; subst hj; exact (hmem_seq_props harc.mem_right_some).2
  have hsum_z_mul : ∀ (j : C) (_ : j ∉ inst.truckOnly) (g : ℕ → ℝ),
      ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), g k * sol.z j k =
        if sched.droneTeamSize j = 0 then 0 else g (sched.droneTeamSize j) := by
    intro j hj g
    split_ifs with hk0
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 := le_trans (inst.droneBounds_valid j hj).1 (Finset.mem_Icc.mp hk).1
      have hne : ¬ (sched.droneTeamSize j = k ∧ k ≠ 0) := by omega
      simp [sol, hne]
    · obtain ⟨_, hlo, hhi⟩ := (sched.customer_partition j).2 hk0
      rw [Finset.sum_eq_single (sched.droneTeamSize j)]
      · simp [sol, hk0]
      · intro k _ hne; simp [sol, hne.symm]
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)).elim
  have hcard_uses_eq_sum : ∀ (d : Fin inst.numDrones) (hseq : droneSortedSeq sched d ≠ [])
      (v : Option C),
      ((@Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ v)
          (Classical.decPred _) Finset.univ |>.filter fun a ↦ usesArc d a v).card : ℝ) =
        ∑ a : Option C, Optimization.tourArcFlow (droneSortedSeq sched d) a v ∧
      ((@Finset.filter (Option C) (fun b ↦ IsDroneNode inst b ∧ b ≠ v)
          (Classical.decPred _) Finset.univ |>.filter fun b ↦ usesArc d v b).card : ℝ) =
        ∑ b : Option C, Optimization.tourArcFlow (droneSortedSeq sched d) v b := by
    intro d hseq v
    constructor
    · rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases harc : Optimization.IsTourArc (droneSortedSeq sched d) a v
        · simp only [usesArc, eq_true hseq, eq_true harc, and_self, ↓reduceIte, Nat.cast_one,
            Optimization.tourArcFlow_eq_one_iff.mpr harc]
        · simp only [usesArc, harc, and_false, ↓reduceIte, CharP.cast_eq_zero,
            Optimization.tourArcFlow_eq_zero_iff.mpr harc]
      · intro a _ ha_not
        by_cases harc : Optimization.IsTourArc (droneSortedSeq sched d) a v
        · exfalso; obtain ⟨haNode, _, hne⟩ := huses_droneNode ⟨hseq, harc⟩
          exact ha_not ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_univ a, haNode, hne⟩)
        · simp [Optimization.tourArcFlow_eq_zero_iff.mpr harc]
    · rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases harc : Optimization.IsTourArc (droneSortedSeq sched d) v b
        · simp only [usesArc, eq_true hseq, eq_true harc, and_self, ↓reduceIte, Nat.cast_one,
            Optimization.tourArcFlow_eq_one_iff.mpr harc]
        · simp only [usesArc, harc, and_false, ↓reduceIte, CharP.cast_eq_zero,
            Optimization.tourArcFlow_eq_zero_iff.mpr harc]
      · intro b _ hb_not
        by_cases harc : Optimization.IsTourArc (droneSortedSeq sched d) v b
        · exfalso; obtain ⟨_, hbNode, hne⟩ := huses_droneNode ⟨hseq, harc⟩
          exact hb_not ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_univ b, hbNode, hne.symm⟩)
        · simp [Optimization.tourArcFlow_eq_zero_iff.mpr harc]
  refine ⟨sol, ?_, rfl⟩
  rw [isCP1Feasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2a)
    by_cases hLnil : L = []
    · have hzero :
          (∑ a : Option C, ∑ b : Option C,
            @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol.x a b) 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hab : a ≠ b
        · have hnot : ¬ Optimization.IsTourArc L a b := by
            rw [hLnil, Optimization.isTourArc_nil_iff]; rintro ⟨rfl, rfl⟩; exact hab rfl
          simp [sol, hab, Optimization.tourArcFlow_eq_zero_iff.mpr hnot]
        · simp [hab]
      rw [hzero]; exact sched.makespan_nonneg
    · have heq :
          (∑ a : Option C, ∑ b : Option C,
            @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol.x a b) 0) =
          truckRouteDuration inst L := by
        rw [truckRouteDuration_of_ne_nil inst hLnil]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hab : a ≠ b
        · simp [sol, hab]
        · push Not at hab; subst hab; simp [inst.truckTime_self]
      rw [heq]; exact sched.truckRouteDuration_le_makespan r0
  · -- (3a)
    intro j _; dsimp only [sol]; split_ifs with hk0
    · exact sched.makespan_nonneg
    · exact sched.completionTime_le_makespan hk0
  · -- (4a)
    intro j hj; have hz := hsum_z_mul j hj (fun _ ↦ (1 : ℝ)); simp only [one_mul] at hz
    rw [hz]; simp [sol]
  · -- (6a) truckOnly diagonal = 0
    intro j hj; simp [sol, sched.droneTeamSize_eq_zero_of_mem_truckOnly hj]
  · -- (6a) droneEligible diagonal binary
    intro j _; dsimp only [sol]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    split_ifs <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one]
  · -- (6a) depot diagonal binary
    dsimp only [sol]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact Optimization.isBinary_ite _
  · -- (6a) DFJ tour flow
    by_cases hLnil : L = []
    · have hx'_eq :
          (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.x a b) 0) = 0 := by
        funext a b; by_cases hab : a ≠ b
        · have hnot : ¬ Optimization.IsTourArc L a b := by
            rw [hLnil, Optimization.isTourArc_nil_iff]; rintro ⟨rfl, rfl⟩; exact hab rfl
          simp [sol, hab, Optimization.tourArcFlow_eq_zero_iff.mpr hnot]
        · simp [hab]
      have hu'_eq : (fun a ↦ 1 - sol.x a a) = 0 := by
        funext a; cases a with
        | none => simp [sol, hLnil]
        | some j =>
          have hk_ne : sched.droneTeamSize j ≠ 0 := fun hk0 ↦ by
            have := (hmem_L_iff j).mpr hk0; simp [hLnil] at this
          simp [sol, hk_ne]
      rw [hx'_eq, hu'_eq]; exact Optimization.isDFJTourFlow_zero
    · have hx'_eq :
          (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.x a b) 0) =
            Optimization.tourArcFlow L := by
        funext a b; by_cases hab : a ≠ b
        · simp [sol, hab]
        · push Not at hab; subst hab; simp [Optimization.tourArcFlow_self hLnil hLnd]
      have hu'_eq :
          (fun a ↦ 1 - sol.x a a) =
            fun a ↦ match a with
              | none => 1
              | some i => @ite ℝ (i ∈ L) (Classical.propDecidable _) 1 0 := by
        funext a; cases a with
        | none => simp [sol, hLnil]
        | some j =>
          dsimp only [sol]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases hjL : j ∈ L
          · simp [(hmem_L_iff j).mp hjL, hjL]
          · have hk_ne : sched.droneTeamSize j ≠ 0 := fun hk0 ↦ hjL ((hmem_L_iff j).mpr hk0)
            simp [hk_ne, hjL]
      rw [hx'_eq, hu'_eq]; exact Optimization.isDFJTourFlow_tourArcFlow hLnil hLnd
  · -- (7a)
    let CF := @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _) Finset.univ
    have hswap :
        (∑ j ∈ CF, sol.f none (some j)) =
        ∑ d : Fin inst.numDrones, ((CF.filter fun j ↦ usesArc d none (some j)).card : ℝ) := by
      simp only [sol, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    change ∑ j ∈ CF, sol.f none (some j) ≤ (inst.numDrones : ℝ)
    rw [hswap]
    have hle1 : ∀ d ∈ (Finset.univ : Finset (Fin inst.numDrones)),
        ((CF.filter fun j ↦ usesArc d none (some j)).card : ℝ) ≤ 1 := by
      intro d _
      by_cases hseq : droneSortedSeq sched d = []
      · have hemp : CF.filter (fun j ↦ usesArc d none (some j)) = ∅ := by
          ext j; simp [usesArc, hseq]
        simp [hemp]
      · have hsub : CF.filter (fun j ↦ usesArc d none (some j)) ⊆
            {(droneSortedSeq sched d).head hseq} := by
          intro j hj; have harc := (Finset.mem_filter.mp hj).2.2
          rw [Optimization.isTourArc_none_left_iff_of_ne_nil hseq] at harc
          exact Finset.mem_singleton.mpr (Option.some.inj harc)
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    calc (∑ d : Fin inst.numDrones, ((CF.filter fun j ↦ usesArc d none (some j)).card : ℝ))
        ≤ ∑ _d : Fin inst.numDrones, (1 : ℝ) := Finset.sum_le_sum hle1
      _ = (inst.numDrones : ℝ) := by simp
  · -- (8a)
    intro j hj
    rw [hsum_z_mul j hj (fun k ↦ (k : ℝ))]
    have hite_eq :
        (if sched.droneTeamSize j = 0 then (0 : ℝ) else (sched.droneTeamSize j : ℝ)) =
          (sched.droneTeamSize j : ℝ) := by split_ifs with hk0 <;> simp [hk0]
    rw [hite_eq]
    let VF_j := @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ some j)
      (Classical.decPred _) Finset.univ
    have hswap :
        (∑ a ∈ VF_j, sol.f a (some j)) =
        ∑ d : Fin inst.numDrones, ((VF_j.filter fun a ↦ usesArc d a (some j)).card : ℝ) := by
      simp only [sol, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    change ∑ a ∈ VF_j, sol.f a (some j) = (sched.droneTeamSize j : ℝ)
    rw [hswap, ← sched.droneAssigned_count j, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hdj : sched.droneAssigned d j = true
    · have hj_seq : j ∈ droneSortedSeq sched d := (mem_droneSortedSeq_iff sched d j).mpr hdj
      rw [(hcard_uses_eq_sum d (hseq_ne_of_mem hj_seq) (some j)).1,
        Optimization.sum_tourArcFlow_in_some (droneSortedSeq_nodup sched d) j]
      simp [hj_seq, hdj]
    · have hemp : VF_j.filter (fun a ↦ usesArc d a (some j)) = ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ ⟨_, harc⟩; exact hdj ((mem_droneSortedSeq_iff sched d j).mp harc.mem_right_some)
      simp [hemp, hdj]
  · -- (9a)
    intro v _
    let VF_v := @Finset.filter (Option C) (fun a ↦ IsDroneNode inst a ∧ a ≠ v)
      (Classical.decPred _) Finset.univ
    have hswap_in :
        (∑ a ∈ VF_v, sol.f a v) =
        ∑ d : Fin inst.numDrones, ((VF_v.filter fun a ↦ usesArc d a v).card : ℝ) := by
      simp only [sol, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    have hswap_out :
        (∑ b ∈ VF_v, sol.f v b) =
        ∑ d : Fin inst.numDrones, ((VF_v.filter fun b ↦ usesArc d v b).card : ℝ) := by
      simp only [sol, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    change ∑ a ∈ VF_v, sol.f a v = ∑ b ∈ VF_v, sol.f v b
    rw [hswap_in, hswap_out]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hseq : droneSortedSeq sched d = []
    · have hemp1 : VF_v.filter (fun a ↦ usesArc d a v) = ∅ := by ext a; simp [usesArc, hseq]
      have hemp2 : VF_v.filter (fun b ↦ usesArc d v b) = ∅ := by ext b; simp [usesArc, hseq]
      simp [hemp1, hemp2]
    · have hdfj := Optimization.isDFJTourFlow_tourArcFlow hseq (droneSortedSeq_nodup sched d)
      obtain ⟨hin_eq, hout_eq⟩ := hcard_uses_eq_sum d hseq v
      rw [hin_eq, hout_eq, hdfj.sum_in_eq v, hdfj.sum_out_eq v]
  · -- (10a)
    intro a b _ _ _; dsimp only [sol]; split_ifs with hex
    · rw [mul_one]; exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    · have hemp : (Finset.univ.filter fun d : Fin inst.numDrones ↦ usesArc d a b) = ∅ := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact fun hd ↦ hex ⟨d, hd⟩
      simp [hemp]
  · -- (12a)
    intro a j _ hj _ hy1
    rw [hsum_z_mul j hj (fun k ↦ inst.droneTime j k)]
    have hex : ∃ d : Fin inst.numDrones, usesArc d a (some j) := by
      dsimp only [sol] at hy1; split_ifs at hy1 with hex
      · exact hex
      · norm_num at hy1
    obtain ⟨d, _, harc⟩ := hex
    have hj_seq : j ∈ droneSortedSeq sched d := harc.mem_right_some
    have hdj : sched.droneAssigned d j = true := (mem_droneSortedSeq_iff sched d j).mp hj_seq
    have hkj_ne : sched.droneTeamSize j ≠ 0 := (hmem_seq_props hj_seq).1
    cases a with
    | none =>
      simp only [sol, hkj_ne, ↓reduceIte, zero_add]
      exact sched.completionTime_ge_droneTime j hkj_ne
    | some i =>
      have hi_seq : i ∈ droneSortedSeq sched d := harc.mem_left_some
      have hdi : sched.droneAssigned d i = true := (mem_droneSortedSeq_iff sched d i).mp hi_seq
      have hki_ne : sched.droneTeamSize i ≠ 0 := (hmem_seq_props hi_seq).1
      obtain ⟨k, hk, hki, hkj⟩ := Optimization.isTourArc_some_some_iff_getElem.mp harc
      have hpw := List.pairwise_iff_getElem.mp (droneSortedSeq_sorted sched d)
      have hkey_le : droneKeyLe sched i j := by
        rw [← hki, ← hkj]; exact hpw k (k + 1) (by omega) hk (by omega)
      have hij_ne : i ≠ j := by
        rw [← hki, ← hkj]
        exact (List.Nodup.getElem_inj_iff (droneSortedSeq_nodup sched d)).ne.mpr (by omega)
      simp only [sol, hki_ne, hkj_ne, ↓reduceIte]
      exact drone_sync_of_droneKeyLe sched hij_ne hdi hdj hkey_le
  · -- (13a)
    intro a b _ _ _; dsimp only [sol]
    refine ⟨Nat.cast_nonneg _, ?_⟩; exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  · -- (15a)
    intro a b; dsimp only [sol]
    by_cases hab : a ≠ b
    · simp only [ite_eq_left_iff.mpr fun hn ↦ (hn hab).elim]
      exact Optimization.isBinary_tourArcFlow L a b
    · simp only [ite_eq_right_iff.mpr fun hp ↦ (hab hp).elim]
      cases a with
      | none => exact Optimization.isBinary_ite _
      | some j =>
          dsimp only
          by_cases h0 : sched.droneTeamSize j = 0
          · simp only [ite_eq_left_iff.mpr fun hn ↦ (hn h0).elim]; exact Optimization.isBinary_zero
          · simp only [ite_eq_right_iff.mpr fun hp ↦ (h0 hp).elim]; exact Optimization.isBinary_one
  · -- (16a)
    intro j _ k _; dsimp only [sol]; exact Optimization.isBinary_ite _
  · -- (17a)
    intro a b _ _ _; dsimp only [sol]; exact Optimization.isBinary_ite _
  · -- (18a) alpha ≥ 0
    exact sched.makespan_nonneg
  · -- (18a) T a ≥ 0
    intro a _; cases a with
    | none => exact le_rfl
    | some j => dsimp only [sol]; split_ifs <;> [exact le_rfl; exact sched.completionTime_nonneg j]

/-! ### Multi-drone synchronization waiting-time slack witness -/

private noncomputable def waitingSlackInstance : ProblemInstance (Fin 3) where
  truckOnly := ∅
  numDrones := 3
  numTrucks := 1
  truckTime u v := if u = v then 0 else 12
  minDrones _ := 2
  maxDrones _ := 2
  droneTime j _ := if j.1 = 2 then 4 else 6
  truckTime_nonneg u v := by split_ifs <;> norm_num
  truckTime_self _ := by simp
  truckTime_triangle u v w := by split_ifs <;> simp_all
  droneBounds_valid _ _ := by omega
  droneTime_nonneg j _ _ _ := by split_ifs <;> norm_num

/-- Multi-drone synchronization waiting-time gap: there exists a 3-drone, 3-customer single-truck
PDSTSP-c instance (`Fin 3`, `numDrones = 3`, `numTrucks = 1`) where the workload lower bound
$\frac{1}{m} \sum_j \sum_k k \tau^k_j z^k_j$ equals `32 / 3` when all three customers are served by
drones, while every feasible combinatorial `Schedule` has `makespan ≥ 12 > 32 / 3` because any two
2-drone missions out of `3` drones must share at least one drone and execute sequentially. -/
theorem exists_waiting_time_slack_witness :
    ∃ inst : ProblemInstance (Fin 3),
      inst.numDrones = 3 ∧
      IsSingleTruck inst ∧
      (∀ z : Fin 3 → ℕ → ℝ,
        (∀ j : Fin 3,
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), z j k = 1) →
        (∑ j : Fin 3,
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
            (k : ℝ) * inst.droneTime j k * z j k) / (inst.numDrones : ℝ) = 32 / 3) ∧
      (∀ sched : Schedule inst, (12 : ℝ) ≤ sched.makespan) ∧
      (32 / 3 : ℝ) < 12 := by
  refine ⟨waitingSlackInstance, rfl, (isSingleTruck_iff waitingSlackInstance).mpr rfl,
    ?_, ?_, by norm_num⟩
  · intro z hz
    have hj0 : z 0 2 = 1 := by simpa [waitingSlackInstance] using hz 0
    have hj1 : z 1 2 = 1 := by simpa [waitingSlackInstance] using hz 1
    have hj2 : z 2 2 = 1 := by simpa [waitingSlackInstance] using hz 2
    rw [Fin.sum_univ_three]
    simp only [waitingSlackInstance, Finset.Icc_self, Finset.sum_singleton]
    rw [hj0, hj1, hj2]; norm_num
  · intro sched
    let r0 : Fin waitingSlackInstance.numTrucks := ⟨0, by decide⟩
    cases hL : sched.truckRoute r0 with
    | cons c cs =>
      have hdur : (24 : ℝ) ≤ truckRouteDuration waitingSlackInstance (sched.truckRoute r0) := by
        rw [hL, truckRouteDuration_eq_path_sum waitingSlackInstance (List.cons_ne_nil c cs)
          (hL ▸ sched.truckRoute_nodup r0)]
        have hsum_nonneg :
            0 ≤ ∑ k ∈ Finset.range ((c :: cs).length - 1),
              if hk : k + 1 < (c :: cs).length then
                waitingSlackInstance.truckTime (some (c :: cs)[k]) (some (c :: cs)[k + 1])
              else 0 := by
          refine Finset.sum_nonneg fun k _ ↦ ?_
          split_ifs <;> [exact waitingSlackInstance.truckTime_nonneg _ _; exact le_rfl]
        have hhead : waitingSlackInstance.truckTime none
            (some ((c :: cs).head (List.cons_ne_nil c cs))) = 12 := by simp [waitingSlackInstance]
        have hlast : waitingSlackInstance.truckTime
            (some ((c :: cs).getLast (List.cons_ne_nil c cs))) none = 12 := by
          simp [waitingSlackInstance]
        linarith
      linarith [sched.truckRouteDuration_le_makespan r0]
    | nil =>
      let c0 : Fin 3 := ⟨0, by decide⟩
      let c1 : Fin 3 := ⟨1, by decide⟩
      have hno_truck : ∀ j : Fin 3, ¬ ∃ r, j ∈ sched.truckRoute r := fun j ⟨r, hr⟩ ↦ by
        have hr1 : r.1 < 1 := by
          have hlt := r.2
          dsimp [waitingSlackInstance] at hlt
          exact hlt
        have hr_eq : r = r0 := Fin.ext (by dsimp [r0]; omega)
        rw [hr_eq, hL] at hr; simp at hr
      have hk0 : sched.droneTeamSize c0 = 2 := by
        obtain ⟨_, hlo, hhi⟩ := (sched.customer_partition c0).2
          (fun h0 ↦ hno_truck c0 ((sched.customer_partition c0).1.mpr h0))
        dsimp [waitingSlackInstance] at hlo hhi; omega
      have hk1 : sched.droneTeamSize c1 = 2 := by
        obtain ⟨_, hlo, hhi⟩ := (sched.customer_partition c1).2
          (fun h0 ↦ hno_truck c1 ((sched.customer_partition c1).1.mpr h0))
        dsimp [waitingSlackInstance] at hlo hhi; omega
      let A0 := Finset.univ.filter fun d : Fin 3 ↦ sched.droneAssigned d c0 = true
      let A1 := Finset.univ.filter fun d : Fin 3 ↦ sched.droneAssigned d c1 = true
      have hA0 : A0.card = 2 := (sched.droneAssigned_count c0).trans hk0
      have hA1 : A1.card = 2 := (sched.droneAssigned_count c1).trans hk1
      have hunion : (A0 ∪ A1).card ≤ 3 := (Finset.card_le_univ _).trans (by simp)
      have hinter_pos : 0 < (A0 ∩ A1).card := by
        have h := Finset.card_union_add_card_inter A0 A1; omega
      obtain ⟨d, hd_inter⟩ := Finset.card_pos.mp hinter_pos
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hd_inter
      have ht0 : (6 : ℝ) ≤ sched.completionTime c0 := by
        simpa [waitingSlackInstance, hk0, c0] using sched.completionTime_ge_droneTime c0 (by omega)
      have ht1 : (6 : ℝ) ≤ sched.completionTime c1 := by
        simpa [waitingSlackInstance, hk1, c1] using sched.completionTime_ge_droneTime c1 (by omega)
      have hm0 : sched.completionTime c0 ≤ sched.makespan :=
        sched.completionTime_le_makespan (by omega)
      have hm1 : sched.completionTime c1 ≤ sched.makespan :=
        sched.completionTime_le_makespan (by omega)
      rcases sched.drone_sync_nonoverlap d c0 c1 (by decide) hd_inter.1.2 hd_inter.2.2 with
        h01 | h10
      · have hstep : sched.completionTime c0 + 6 ≤ sched.completionTime c1 := by
          simpa [waitingSlackInstance, hk1, c1] using h01
        linarith
      · have hstep : sched.completionTime c1 + 6 ≤ sched.completionTime c0 := by
          simpa [waitingSlackInstance, hk0, c0] using h10
        linarith

end Papers.arxiv_2307_03523
