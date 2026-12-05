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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three-Index Mixed-Integer Linear Programming Model for PDSVRP-c

Formalizes Section 3.4 (`\label{milp_vrp3}`, 3-index MILP model `(MILP)`, equations
`(milp:1)`–`(milp:13)`, compiled `(51)`–`(66)` together with inherited collective drone flow
conservation constraints `(7c)`–`(9c)`), valid inequality `(16)`, combinatorial
schedule soundness, and Section 3.4.1 (`\label{sepa}`, exact cycle separation of
Dantzig–Fulkerson–Johnson subtour elimination cuts) for `arXiv:2307.03523` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03523.MILPSolution`: decision-variable tuple `(w, u, z, y, f, T, alpha)`.
- `Papers.arxiv_2307_03523.IsMILPFeasible`: feasibility predicate encoding `(milp:2)`–`(milp:13)`
  with split directed degree conservation repairing `(milp:7)`, inherited drone flow constraints
  `(7c)`–`(9c)`, and binary depot activation `u r none ∈ {0, 1}` completing `(milp:11bis)`.
- `Papers.arxiv_2307_03523.literal_milp7_allows_non_circuit`: erratum witness on `C = Fin 2`,
  `s = 1` for the literal combined-sum equation `(milp:7)`.
- `Papers.arxiv_2307_03523.literal_milp_omitting_drone_flow_violates_va`: counterexample witness
  showing that omitting `(7c)`–`(9c)` from `(MILP)` violates valid inequality `(16)`.
- `Papers.arxiv_2307_03523.literal_milp11bis_allows_multi_depot_loops`: counterexample witness
  showing that restricting `(milp:11bis)` to customers without `u r none ∈ {0, 1}` allows a single
  truck to take multiple disjoint depot-to-depot loops.
- `Papers.arxiv_2307_03523.valid_inequality_milp`: proof of valid inequality `(16)`.
- `Papers.arxiv_2307_03523.schedule_to_milp_feasible`: feasibility of `Schedule inst` in `(MILP)`.
- `Papers.arxiv_2307_03523.milp_subtour_separation_exact`: exact cycle-separation theorem for
  `(milp:SEC)`.

## Source correspondence

Corresponds to `PDSTSP-c404.tex` (`arXiv:2307.03523`):
- Section 2.3 (`\label{sva}`, line 187): validity of inequality `(16)` for PDSVRP-c.
- Section 3.4 (`\label{milp_vrp3}`, equations `(milp:1)`–`(milp:13)` / `(51)`–`(66)`): 3-index
  MILP model `(MILP)` and exact subtour cut separation.

## Formalization Notes

1. In equation `(milp:7)` of Section 3.4,
   $\sum_{i \in V, i \neq j} w^k_{ij} + \sum_{l \in V, l \neq j} w^k_{jl} = 2 u^h_j$ contains two
   discrepancies: (a) a superscript typo $u^h_j$ in place of $u^k_j$, and (b) combining incoming
   and outgoing truck arcs into a single degree sum $2 u^k_j$ instead of enforcing separate directed
   in-degree $\sum_{i \neq j} w^k_{ij} = u^k_j$ and out-degree $\sum_{l \neq j} w^k_{jl} = u^k_j$
   conservation (`literal_milp7_allows_non_circuit`).
2. The displayed `(MILP)` system `(milp:1)`–`(milp:13)` omits the collective drone flow capacity,
   inflow-team-size matching, and flow conservation constraints inherited from `(7c)`–`(9c)` of
   `(CP3)`, without which inequality `(16)` fails even for valid instances
   (`literal_milp_omitting_drone_flow_violates_va`).
3. Equation `(milp:11bis)` restricts the binary domain $u^k_j \in \{0; 1\}$ to $j \in \mathcal{C}$
   and omits the depot activation variable $u^k_0 \in \{0; 1\}$, without which a single truck can
   execute multiple disjoint depot loops with $u^k_0 \ge 2$ while satisfying all other constraints
   including directed `(milp:7)` and `(milp:SEC)` (`literal_milp11bis_allows_multi_depot_loops`).
-/

public section

namespace Papers.arxiv_2307_03523

open PaperLib

/-- Decision-variable tuple for the 3-index MILP formulation of PDSVRP-c over customer type `C`
and truck fleet size `s`. -/
@[ext]
structure MILPSolution (C : Type*) (s : ℕ) where
  /-- Directed truck arc variables `w r a b` ($w^r_{ab} \in \{0, 1\}$). -/
  w : Fin s → Option C → Option C → ℝ
  /-- Vertex visit/activation variables `u r v` ($u^r_v \in \{0, 1\}$). -/
  u : Fin s → Option C → ℝ
  /-- Collective drone team assignment variables `z j k` ($z^k_j \in \{0, 1\}$). -/
  z : C → ℕ → ℝ
  /-- Drone mission precedence indicator `y a b` ($y_{ab} \in \{0, 1\}$). -/
  y : Option C → Option C → ℝ
  /-- Drone team flow variables `f a b` ($f_{ab} \in [0, m]$). -/
  f : Option C → Option C → ℝ
  /-- Service completion time variables `T a` ($T_a \ge 0$). -/
  T : Option C → ℝ
  /-- Makespan variable `alpha` ($\alpha$). -/
  alpha : ℝ

/-- Feasibility predicate for a 3-index MILP solution `sol` relative to `inst` and big-M constant
`bigM`, enforcing per-truck tour-duration and drone-completion makespan bounds, customer
partitioning, depot-activation bounds, split directed in-degree and out-degree conservation,
DFJ subtour cuts on nonempty customer subsets, collective drone flow capacities and conservation
on `droneNodes inst`, precedence big-M arrival propagation, and binary/nonnegativity variable
domains on `Option C`. -/
def IsMILPFeasible {C : Type*} [Fintype C] (inst : ProblemInstance C) (bigM : ℝ)
    (sol : MILPSolution C inst.numTrucks) : Prop :=
  (∀ r : Fin inst.numTrucks, ∑ a : Option C,
    ∑ b ∈ @Finset.filter (Option C) (fun b ↦ b ≠ a) (Classical.decPred _) Finset.univ,
      inst.truckTime a b * sol.w r a b ≤ sol.alpha) ∧
  (∀ j : C, j ∉ inst.truckOnly → sol.T (some j) ≤ sol.alpha) ∧
  (∀ j : C, j ∉ inst.truckOnly → (∑ r : Fin inst.numTrucks, sol.u r (some j)) +
    (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) = 1) ∧
  (∀ j : C, j ∈ inst.truckOnly → ∑ r : Fin inst.numTrucks, sol.u r (some j) = 1) ∧
  (∀ r : Fin inst.numTrucks, ∀ j : C, sol.u r (some j) ≤ sol.u r none) ∧
  (∀ r : Fin inst.numTrucks, ∀ v : Option C,
    ∑ a ∈ @Finset.filter (Option C) (fun a ↦ a ≠ v) (Classical.decPred _) Finset.univ,
      sol.w r a v = sol.u r v) ∧
  (∀ r : Fin inst.numTrucks, ∀ v : Option C,
    ∑ b ∈ @Finset.filter (Option C) (fun b ↦ b ≠ v) (Classical.decPred _) Finset.univ,
      sol.w r v b = sol.u r v) ∧
  (∀ r : Fin inst.numTrucks, ∀ H : Finset C, H.Nonempty → ∑ i ∈ H, ∑ j ∈ H,
    @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol.w r (some i) (some j)) 0 ≤
      (H.card : ℝ) - 1) ∧
  (∑ j ∈ @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _) Finset.univ,
    sol.f none (some j) ≤ (inst.numDrones : ℝ)) ∧
  (∀ j : C, j ∉ inst.truckOnly →
    ∑ a ∈ @Finset.filter (Option C) (fun a ↦ a ≠ some j) (Classical.decPred _) (droneNodes inst),
      sol.f a (some j) =
      ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), (k : ℝ) * sol.z j k) ∧
  (∀ v : Option C, IsDroneNode inst v →
    (∑ a ∈ @Finset.filter (Option C) (fun a ↦ a ≠ v) (Classical.decPred _) (droneNodes inst),
      sol.f a v) =
    (∑ b ∈ @Finset.filter (Option C) (fun b ↦ b ≠ v) (Classical.decPred _) (droneNodes inst),
      sol.f v b)) ∧
  (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
    sol.f a b ≤ (inst.numDrones : ℝ) * sol.y a b ∧ sol.y a b ≤ sol.f a b) ∧
  (∀ a : Option C, IsDroneNode inst a → ∀ j : C, j ∉ inst.truckOnly → a ≠ some j →
    sol.T a + ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
      inst.droneTime j k * sol.z j k ≤ sol.T (some j) + bigM * (1 - sol.y a (some j))) ∧
  (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
    0 ≤ sol.f a b ∧ sol.f a b ≤ (inst.numDrones : ℝ)) ∧
  (∀ r : Fin inst.numTrucks, ∀ a b : Option C, a ≠ b → Optimization.IsBinary (sol.w r a b)) ∧
  (∀ j : C, j ∉ inst.truckOnly →
    ∀ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), Optimization.IsBinary (sol.z j k)) ∧
  (∀ r : Fin inst.numTrucks, ∀ v : Option C, Optimization.IsBinary (sol.u r v)) ∧
  (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
    Optimization.IsBinary (sol.y a b)) ∧
  (∀ a : Option C, IsDroneNode inst a → 0 ≤ sol.T a) ∧ 0 ≤ sol.alpha

/-- Characterization of `IsMILPFeasible`. -/
@[simp, grind =]
theorem isMILPFeasible_iff {C : Type*} [Fintype C] (inst : ProblemInstance C) (bigM : ℝ)
    (sol : MILPSolution C inst.numTrucks) :
    IsMILPFeasible inst bigM sol ↔
      (∀ r : Fin inst.numTrucks, ∑ a : Option C,
        ∑ b ∈ @Finset.filter (Option C) (fun b ↦ b ≠ a) (Classical.decPred _) Finset.univ,
          inst.truckTime a b * sol.w r a b ≤ sol.alpha) ∧
      (∀ j : C, j ∉ inst.truckOnly → sol.T (some j) ≤ sol.alpha) ∧
      (∀ j : C, j ∉ inst.truckOnly → (∑ r : Fin inst.numTrucks, sol.u r (some j)) +
        (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) = 1) ∧
      (∀ j : C, j ∈ inst.truckOnly → ∑ r : Fin inst.numTrucks, sol.u r (some j) = 1) ∧
      (∀ r : Fin inst.numTrucks, ∀ j : C, sol.u r (some j) ≤ sol.u r none) ∧
      (∀ r : Fin inst.numTrucks, ∀ v : Option C,
        ∑ a ∈ @Finset.filter (Option C) (fun a ↦ a ≠ v) (Classical.decPred _) Finset.univ,
          sol.w r a v = sol.u r v) ∧
      (∀ r : Fin inst.numTrucks, ∀ v : Option C,
        ∑ b ∈ @Finset.filter (Option C) (fun b ↦ b ≠ v) (Classical.decPred _) Finset.univ,
          sol.w r v b = sol.u r v) ∧
      (∀ r : Fin inst.numTrucks, ∀ H : Finset C, H.Nonempty → ∑ i ∈ H, ∑ j ∈ H,
        @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol.w r (some i) (some j)) 0 ≤
          (H.card : ℝ) - 1) ∧
      (∑ j ∈ @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _) Finset.univ,
        sol.f none (some j) ≤ (inst.numDrones : ℝ)) ∧
      (∀ j : C, j ∉ inst.truckOnly →
        ∑ a ∈ @Finset.filter (Option C) (fun a ↦ a ≠ some j) (Classical.decPred _)
          (droneNodes inst), sol.f a (some j) =
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), (k : ℝ) * sol.z j k) ∧
      (∀ v : Option C, IsDroneNode inst v →
        (∑ a ∈ @Finset.filter (Option C) (fun a ↦ a ≠ v) (Classical.decPred _) (droneNodes inst),
          sol.f a v) =
        (∑ b ∈ @Finset.filter (Option C) (fun b ↦ b ≠ v) (Classical.decPred _) (droneNodes inst),
          sol.f v b)) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        sol.f a b ≤ (inst.numDrones : ℝ) * sol.y a b ∧ sol.y a b ≤ sol.f a b) ∧
      (∀ a : Option C, IsDroneNode inst a → ∀ j : C, j ∉ inst.truckOnly → a ≠ some j →
        sol.T a + ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
          inst.droneTime j k * sol.z j k ≤ sol.T (some j) + bigM * (1 - sol.y a (some j))) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        0 ≤ sol.f a b ∧ sol.f a b ≤ (inst.numDrones : ℝ)) ∧
      (∀ r : Fin inst.numTrucks, ∀ a b : Option C, a ≠ b → Optimization.IsBinary (sol.w r a b)) ∧
      (∀ j : C, j ∉ inst.truckOnly →
        ∀ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), Optimization.IsBinary (sol.z j k)) ∧
      (∀ r : Fin inst.numTrucks, ∀ v : Option C, Optimization.IsBinary (sol.u r v)) ∧
      (∀ a b : Option C, IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        Optimization.IsBinary (sol.y a b)) ∧
      (∀ a : Option C, IsDroneNode inst a → 0 ≤ sol.T a) ∧ 0 ≤ sol.alpha := by
  unfold IsMILPFeasible; rfl

private lemma sum_filter_ne_eq_sum {α : Type*} [Fintype α]
    {f : α → ℝ} {v : α} (hv0 : f v = 0) :
    ∑ a ∈ @Finset.filter α (fun a ↦ a ≠ v) (Classical.decPred _) Finset.univ, f a =
      ∑ a : α, f a := by
  classical
  have hfilt : @Finset.filter α (fun a ↦ a ≠ v) (Classical.decPred _) Finset.univ =
      Finset.univ.erase v := by ext a; simp
  rw [hfilt, ← Finset.sum_erase_add Finset.univ f (Finset.mem_univ v), hv0, add_zero]

private lemma sum_erase_eq_sum_of_self_zero {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → ℝ} {v : α} (hv0 : f v = 0) :
    ∑ a ∈ Finset.univ.erase v, f a = ∑ a : α, f a := by
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ v), hv0, add_zero]

private lemma sum_filter_ne_finset {α : Type*} (f : α → ℝ) (S : Finset α) (v : α) :
    (∑ a ∈ @Finset.filter α (fun a ↦ a ≠ v) (Classical.decPred _) S, f a) =
      ∑ a ∈ S, @ite ℝ (a ≠ v) (Classical.propDecidable _) (f a) 0 := by
  classical
  rw [Finset.sum_filter]

/-! ### Source discrepancy witnesses for `(milp:7)`, omitted drone flows, and `(milp:11bis)` -/

/-- Counterexample demonstrating that summing incoming and outgoing truck arcs into
$\sum_{a \neq v} w^0_{av} + \sum_{b \neq v} w^0_{vb} = 2 u^0_v$ together with all DFJ subtour
elimination cuts does not force directed flow conservation or a directed circuit.

On `C = Fin 2` and `s = 1`, activating the arcs `none → some 0`, `some 1 → none`, and
`some 1 → some 0` with `u 0 none = u 0 (some 0) = u 0 (some 1) = 1` satisfies the combined degree
sum `2` at every vertex and every nonempty DFJ cut, yet has in-degree `2` and out-degree `0` at
`some 0` and cannot equal `Optimization.tourArcFlow L` for any route `L`. -/
theorem literal_milp7_allows_non_circuit :
    ∃ (w : Fin 1 → Option (Fin 2) → Option (Fin 2) → ℝ)
      (u : Fin 1 → Option (Fin 2) → ℝ),
      (∀ a b : Option (Fin 2), Optimization.IsBinary (w 0 a b)) ∧
      (∀ a : Option (Fin 2), w 0 a a = 0) ∧
      (∀ v : Option (Fin 2), u 0 v = 1) ∧
      (∀ v : Option (Fin 2), (∑ a ≠ v, w 0 a v) + (∑ b ≠ v, w 0 v b) = 2 * u 0 v) ∧
      (∀ H : Finset (Fin 2), H.Nonempty →
        ∑ i ∈ H, ∑ j ∈ H,
          (if i ≠ j then w 0 (some i) (some j) else 0) ≤ (H.card : ℝ) - 1) ∧
      (∑ a ≠ (some (0 : Fin 2)), w 0 a (some 0) = 2 ∧
        ∑ b ≠ (some (0 : Fin 2)), w 0 (some 0) b = 0) ∧
      (¬ ∃ L : List (Fin 2), w 0 = Optimization.tourArcFlow L) := by
  let x : Option (Fin 2) → Option (Fin 2) → ℝ := fun a b ↦
    if (a = none ∧ b = some 0) ∨ (a = some 1 ∧ b = none) ∨
        (a = some 1 ∧ b = some 0) then 1 else 0
  let w : Fin 1 → Option (Fin 2) → Option (Fin 2) → ℝ := fun _ ↦ x
  let u : Fin 1 → Option (Fin 2) → ℝ := fun _ _ ↦ 1
  have hx_diag : ∀ a : Option (Fin 2), x a a = 0 := fun a ↦ by
    rcases a with _ | i; · simp [x]
    · fin_cases i <;> simp [x]
  refine ⟨w, u, fun _ _ ↦ Optimization.isBinary_ite _, hx_diag, fun _ ↦ rfl, fun v ↦ ?_,
    fun H hH ↦ ?_, ⟨?_, ?_⟩, fun ⟨L, hL⟩ ↦ ?_⟩
  · dsimp only [w, u]
    rw [sum_erase_eq_sum_of_self_zero (f := fun a ↦ x a v) (hx_diag v),
      sum_erase_eq_sum_of_self_zero (f := fun b ↦ x v b) (hx_diag v), mul_one]
    rcases v with _ | i
    · simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x]
    · fin_cases i <;> · simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x]
  · dsimp only [w]; have hle2 : H.card ≤ 2 := by simpa using H.card_le_univ
    rcases Nat.lt_or_eq_of_le hle2 with hlt2 | heq2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show H.card = 1 by have := hH.card_pos; omega); simp
    · rw [Finset.eq_univ_of_card H (by simpa using heq2), Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; norm_num [x]
  · dsimp only [w]; rw [sum_erase_eq_sum_of_self_zero (f := fun a ↦ x a (some 0)) (hx_diag _)]
    simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x]
  · dsimp only [w]; rw [sum_erase_eq_sum_of_self_zero (f := fun b ↦ x (some 0) b) (hx_diag _)]
    simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x]
  · have harc10 : Optimization.tourArcFlow L (some 1) (some 0) = 1 := by
      rw [← congrFun (congrFun hL (some 1)) (some 0)]; simp [w, x]
    obtain ⟨k, hk, _, hk0⟩ := Optimization.isTourArc_some_some_iff_getElem.mp
      (Optimization.tourArcFlow_eq_one_iff.mp harc10)
    have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hex_out : ∃ b : Option (Fin 2), Optimization.IsTourArc L (some 0) b := by
      by_cases hk2 : k + 2 < L.length
      · exact ⟨some L[k + 2],
          Optimization.isTourArc_some_some_iff_getElem.mpr ⟨k + 1, hk2, hk0, rfl⟩⟩
      · refine ⟨none, (Optimization.isTourArc_none_right_iff_of_ne_nil hne).mpr ?_⟩
        rw [List.getLast_eq_getElem]; simp [show L.length - 1 = k + 1 by omega, hk0]
    obtain ⟨b, hb⟩ := hex_out
    have h1 := Optimization.tourArcFlow_eq_one_iff.mpr hb
    rw [← congrFun (congrFun hL (some 0)) b] at h1
    rcases b with _ | i; · simp [w, x] at h1
    · fin_cases i <;> simp [w, x] at h1

/-- Counterexample showing that the literal 3-index MILP constraints without the inherited
collective drone flow capacity, inflow-team-size matching, and conservation constraints admit a
feasible solution with `alpha = 0` that violates the workload lower bound
$\sum_{j \in \mathcal{C}_{\mathcal{F}}} \sum_{k=q_j}^{p_j} k \tau^k_j z^k_j \le m \alpha$.

On `C = Fin 1`, `numTrucks = 1`, `numDrones = 1`, `truckOnly = ∅`, and `droneTime 0 1 = 5`, setting
`w = 0`, `u = 0`, `z 0 1 = 1`, `y = 0`, `f = 0`, `T = 0`, `alpha = 0`, and `bigM = 5` satisfies all
literal MILP inequalities (with directed degree balance and binary `u 0 none`), yet yields
workload `5 > 0 = 1 * alpha`. -/
theorem literal_milp_omitting_drone_flow_violates_va :
    ∃ (inst : ProblemInstance (Fin 1)) (bigM : ℝ) (sol : MILPSolution (Fin 1) inst.numTrucks),
      (∀ r : Fin inst.numTrucks, ∑ a : Option (Fin 1),
        ∑ b ∈ @Finset.filter (Option (Fin 1)) (fun b ↦ b ≠ a) (Classical.decPred _) Finset.univ,
          inst.truckTime a b * sol.w r a b ≤ sol.alpha) ∧
      (∀ j : Fin 1, j ∉ inst.truckOnly → sol.T (some j) ≤ sol.alpha) ∧
      (∀ j : Fin 1, j ∉ inst.truckOnly → (∑ r : Fin inst.numTrucks, sol.u r (some j)) +
        (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) = 1) ∧
      (∀ j : Fin 1, j ∈ inst.truckOnly → ∑ r : Fin inst.numTrucks, sol.u r (some j) = 1) ∧
      (∀ r : Fin inst.numTrucks, ∀ j : Fin 1, sol.u r (some j) ≤ sol.u r none) ∧
      (∀ r : Fin inst.numTrucks, ∀ v : Option (Fin 1),
        ∑ a ∈ @Finset.filter (Option (Fin 1)) (fun a ↦ a ≠ v) (Classical.decPred _) Finset.univ,
          sol.w r a v = sol.u r v) ∧
      (∀ r : Fin inst.numTrucks, ∀ v : Option (Fin 1),
        ∑ b ∈ @Finset.filter (Option (Fin 1)) (fun b ↦ b ≠ v) (Classical.decPred _) Finset.univ,
          sol.w r v b = sol.u r v) ∧
      (∀ r : Fin inst.numTrucks, ∀ H : Finset (Fin 1), H.Nonempty → ∑ i ∈ H, ∑ j ∈ H,
        @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol.w r (some i) (some j)) 0 ≤
          (H.card : ℝ) - 1) ∧
      (∀ a b : Option (Fin 1), IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        sol.f a b ≤ (inst.numDrones : ℝ) * sol.y a b ∧ sol.y a b ≤ sol.f a b) ∧
      (∀ a : Option (Fin 1), IsDroneNode inst a → ∀ j : Fin 1, j ∉ inst.truckOnly → a ≠ some j →
        sol.T a + ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
          inst.droneTime j k * sol.z j k ≤ sol.T (some j) + bigM * (1 - sol.y a (some j))) ∧
      (∀ a b : Option (Fin 1), IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        0 ≤ sol.f a b ∧ sol.f a b ≤ (inst.numDrones : ℝ)) ∧
      (∀ r : Fin inst.numTrucks, ∀ a b : Option (Fin 1), a ≠ b →
        Optimization.IsBinary (sol.w r a b)) ∧
      (∀ j : Fin 1, j ∉ inst.truckOnly →
        ∀ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
          Optimization.IsBinary (sol.z j k)) ∧
      (∀ r : Fin inst.numTrucks, ∀ v : Option (Fin 1), Optimization.IsBinary (sol.u r v)) ∧
      (∀ a b : Option (Fin 1), IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        Optimization.IsBinary (sol.y a b)) ∧
      (∀ a : Option (Fin 1), IsDroneNode inst a → 0 ≤ sol.T a) ∧
      0 ≤ sol.alpha ∧
      (inst.numDrones : ℝ) * sol.alpha <
        ∑ j ∈ @Finset.filter (Fin 1) (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _)
          Finset.univ,
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
            (k : ℝ) * inst.droneTime j k * sol.z j k := by
  let inst : ProblemInstance (Fin 1) :=
    { truckOnly := ∅
      numDrones := 1
      numTrucks := 1
      truckTime := fun u v ↦ if u = v then 0 else 1
      minDrones := fun _ ↦ 1
      maxDrones := fun _ ↦ 1
      droneTime := fun _ _ ↦ 5
      truckTime_nonneg := fun u v ↦ by split_ifs <;> norm_num
      truckTime_self := fun _ ↦ by simp
      truckTime_triangle := fun u v w ↦ by split_ifs <;> simp_all
      droneBounds_valid := fun _ _ ↦ by omega
      droneTime_nonneg := fun _ _ _ _ ↦ by norm_num }
  let sol : MILPSolution (Fin 1) inst.numTrucks :=
    { w := fun _ _ _ ↦ 0
      u := fun _ _ ↦ 0
      z := fun _ _ ↦ 1
      y := fun _ _ ↦ 0
      f := fun _ _ ↦ 0
      T := fun _ ↦ 0
      alpha := 0 }
  refine ⟨inst, 5, sol, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    le_rfl, ?_⟩
  · intro r; simp [sol]
  · intro j _; simp [sol]
  · intro j _; fin_cases j; simp [inst, sol]
  · intro j hj; simp [inst] at hj
  · intro r j; simp [sol]
  · intro r v; simp [sol]
  · intro r v; simp [sol]
  · intro r H hH
    have hcard : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH.card_pos
    have h0 : ∑ i ∈ H, ∑ j ∈ H,
        @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol.w r (some i) (some j)) 0 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [sol]
    rw [h0]; linarith
  · intro _ _ _ _ _; simp [sol]
  · intro a _ j _ _; fin_cases j; simp [inst, sol]
  · intro _ _ _ _ _; simp [inst, sol]
  · intro _ _ _ _; exact Optimization.isBinary_zero
  · intro _ _ _ _; exact Optimization.isBinary_one
  · intro _ _; exact Optimization.isBinary_zero
  · intro _ _ _ _ _; exact Optimization.isBinary_zero
  · intro _ _; exact le_rfl
  · simp only [inst, sol, Finset.filter_true_of_mem (by simp : ∀ x : Fin 1, x ∈ (Finset.univ :
      Finset (Fin 1)) → x ∉ (∅ : Set (Fin 1))), Fin.sum_univ_one, Finset.Icc_self,
      Finset.sum_singleton, Nat.cast_one]
    norm_num

/-- Counterexample demonstrating that restricting vertex activation binary domains to customers
$j \in \mathcal{C}$ without requiring `u r none ∈ {0, 1}` allows a single truck to execute two
disjoint depot-to-depot loops (`none → 0 → none` and `none → 1 → none`) with `u 0 none = 2`
while satisfying all other MILP constraints (including directed degree conservation, DFJ cuts, and
inherited drone flow conservation).

On `C = Fin 2`, `numTrucks = 1`, `numDrones = 1`, `truckOnly = ∅`, and unit travel times, this
solution satisfies every literal MILP inequality and `u 0 (some j) ∈ {0, 1}`, yet `w 0` cannot
equal `Optimization.tourArcFlow L` for any single closed tour `L`. -/
theorem literal_milp11bis_allows_multi_depot_loops :
    ∃ (inst : ProblemInstance (Fin 2)) (bigM : ℝ) (sol : MILPSolution (Fin 2) inst.numTrucks),
      inst.numTrucks = 1 ∧
      (∀ r : Fin inst.numTrucks, ∑ a : Option (Fin 2),
        ∑ b ∈ @Finset.filter (Option (Fin 2)) (fun b ↦ b ≠ a) (Classical.decPred _) Finset.univ,
          inst.truckTime a b * sol.w r a b ≤ sol.alpha) ∧
      (∀ j : Fin 2, j ∉ inst.truckOnly → sol.T (some j) ≤ sol.alpha) ∧
      (∀ j : Fin 2, j ∉ inst.truckOnly → (∑ r : Fin inst.numTrucks, sol.u r (some j)) +
        (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol.z j k) = 1) ∧
      (∀ j : Fin 2, j ∈ inst.truckOnly → ∑ r : Fin inst.numTrucks, sol.u r (some j) = 1) ∧
      (∀ r : Fin inst.numTrucks, ∀ j : Fin 2, sol.u r (some j) ≤ sol.u r none) ∧
      (∀ r : Fin inst.numTrucks, ∀ v : Option (Fin 2),
        ∑ a ∈ @Finset.filter (Option (Fin 2)) (fun a ↦ a ≠ v) (Classical.decPred _) Finset.univ,
          sol.w r a v = sol.u r v) ∧
      (∀ r : Fin inst.numTrucks, ∀ v : Option (Fin 2),
        ∑ b ∈ @Finset.filter (Option (Fin 2)) (fun b ↦ b ≠ v) (Classical.decPred _) Finset.univ,
          sol.w r v b = sol.u r v) ∧
      (∀ r : Fin inst.numTrucks, ∀ H : Finset (Fin 2), H.Nonempty → ∑ i ∈ H, ∑ j ∈ H,
        @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol.w r (some i) (some j)) 0 ≤
          (H.card : ℝ) - 1) ∧
      (∑ j ∈ @Finset.filter (Fin 2) (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _)
        Finset.univ, sol.f none (some j) ≤ (inst.numDrones : ℝ)) ∧
      (∀ j : Fin 2, j ∉ inst.truckOnly →
        ∑ a ∈ @Finset.filter (Option (Fin 2)) (fun a ↦ a ≠ some j) (Classical.decPred _)
          (droneNodes inst), sol.f a (some j) =
          ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), (k : ℝ) * sol.z j k) ∧
      (∀ v : Option (Fin 2), IsDroneNode inst v →
        (∑ a ∈ @Finset.filter (Option (Fin 2)) (fun a ↦ a ≠ v) (Classical.decPred _)
          (droneNodes inst), sol.f a v) =
        (∑ b ∈ @Finset.filter (Option (Fin 2)) (fun b ↦ b ≠ v) (Classical.decPred _)
          (droneNodes inst), sol.f v b)) ∧
      (∀ a b : Option (Fin 2), IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        sol.f a b ≤ (inst.numDrones : ℝ) * sol.y a b ∧ sol.y a b ≤ sol.f a b) ∧
      (∀ a : Option (Fin 2), IsDroneNode inst a → ∀ j : Fin 2, j ∉ inst.truckOnly → a ≠ some j →
        sol.T a + ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
          inst.droneTime j k * sol.z j k ≤ sol.T (some j) + bigM * (1 - sol.y a (some j))) ∧
      (∀ a b : Option (Fin 2), IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        0 ≤ sol.f a b ∧ sol.f a b ≤ (inst.numDrones : ℝ)) ∧
      (∀ r : Fin inst.numTrucks, ∀ a b : Option (Fin 2), a ≠ b →
        Optimization.IsBinary (sol.w r a b)) ∧
      (∀ j : Fin 2, j ∉ inst.truckOnly →
        ∀ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
          Optimization.IsBinary (sol.z j k)) ∧
      (∀ r : Fin inst.numTrucks, ∀ j : Fin 2, Optimization.IsBinary (sol.u r (some j))) ∧
      (∀ a b : Option (Fin 2), IsDroneNode inst a → IsDroneNode inst b → a ≠ b →
        Optimization.IsBinary (sol.y a b)) ∧
      (∀ a : Option (Fin 2), IsDroneNode inst a → 0 ≤ sol.T a) ∧
      0 ≤ sol.alpha ∧
      (∀ r : Fin inst.numTrucks, sol.u r none = 2) ∧
      (∀ r : Fin inst.numTrucks, ¬ ∃ L : List (Fin 2), sol.w r = Optimization.tourArcFlow L) := by
  classical
  let inst : ProblemInstance (Fin 2) :=
    { truckOnly := ∅
      numDrones := 1
      numTrucks := 1
      truckTime := fun u v ↦ if u = v then 0 else 1
      minDrones := fun _ ↦ 1
      maxDrones := fun _ ↦ 1
      droneTime := fun _ _ ↦ 1
      truckTime_nonneg := fun u v ↦ by split_ifs <;> norm_num
      truckTime_self := fun _ ↦ by simp
      truckTime_triangle := fun u v w ↦ by split_ifs <;> simp_all
      droneBounds_valid := fun _ _ ↦ by omega
      droneTime_nonneg := fun _ _ _ _ ↦ by norm_num }
  let wArc : Option (Fin 2) → Option (Fin 2) → ℝ := fun a b ↦
    match a, b with
    | none, some _ => 1
    | some _, none => 1
    | _, _ => 0
  let uVec : Option (Fin 2) → ℝ := fun v ↦
    match v with
    | none => 2
    | some _ => 1
  let sol : MILPSolution (Fin 2) inst.numTrucks :=
    { w := fun _ ↦ wArc
      u := fun _ ↦ uVec
      z := fun _ _ ↦ 0
      y := fun _ _ ↦ 0
      f := fun _ _ ↦ 0
      T := fun _ ↦ 0
      alpha := 4 }
  refine ⟨inst, 1, sol, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, by norm_num [sol], fun _ ↦ rfl, fun r ⟨L, hL⟩ ↦ ?_⟩
  · intro r
    simp only [sol, Finset.sum_filter, Fintype.sum_option, Fin.sum_univ_two]
    norm_num [inst, wArc]
  · intro _ _; simp [sol]
  · intro j _; fin_cases j <;> simp [inst, sol, uVec]
  · intro j hj; simp [inst] at hj
  · intro r j; fin_cases j <;> norm_num [sol, uVec]
  · intro r v
    rcases v with _ | j
    · simp only [sol, uVec, Finset.sum_filter, Fintype.sum_option, Fin.sum_univ_two]
      norm_num [wArc]
    · fin_cases j <;>
        · simp only [sol, uVec, Finset.sum_filter, Fintype.sum_option, Fin.sum_univ_two]
          norm_num [wArc]
  · intro r v
    rcases v with _ | j
    · simp only [sol, uVec, Finset.sum_filter, Fintype.sum_option, Fin.sum_univ_two]
      norm_num [wArc]
    · fin_cases j <;>
        · simp only [sol, uVec, Finset.sum_filter, Fintype.sum_option, Fin.sum_univ_two]
          norm_num [wArc]
  · intro r H hH
    have hcard : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH.card_pos
    have h0 : ∑ i ∈ H, ∑ j ∈ H,
        @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol.w r (some i) (some j)) 0 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        split_ifs <;> simp [sol, wArc]
    rw [h0]; linarith
  · simp [sol]
  · intro j _; simp [inst, sol]
  · intro v _; simp [sol]
  · intro _ _ _ _ _; simp [sol]
  · intro a _ j _ _; fin_cases j <;> norm_num [inst, sol]
  · intro _ _ _ _ _; simp [inst, sol]
  · intro _ a b _
    rcases a with _ | i <;> rcases b with _ | j
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero
  · intro _ _ _ _; exact Optimization.isBinary_zero
  · intro _ _; exact Optimization.isBinary_one
  · intro _ _ _ _ _; exact Optimization.isBinary_zero
  · intro _ _; exact le_rfl
  · have hsum_w : (∑ b : Option (Fin 2), sol.w r none b) = 2 := by
      simp only [sol, Fintype.sum_option, Fin.sum_univ_two]; norm_num [wArc]
    have hsum_L : (∑ b : Option (Fin 2), Optimization.tourArcFlow L none b) ≤ 1 := by
      by_cases hLnil : L = []
      · have hrew : (fun b : Option (Fin 2) ↦ Optimization.tourArcFlow L none b) =
            fun b ↦ if b = none then (1 : ℝ) else 0 := by
          funext b; rcases b with _ | j
          · simp only [↓reduceIte, Optimization.tourArcFlow_eq_one_iff]
            exact hLnil ▸ Optimization.isTourArc_nil_iff.mpr ⟨rfl, rfl⟩
          · simp only [reduceCtorEq, ↓reduceIte, Optimization.tourArcFlow_eq_zero_iff]
            intro harc; rw [hLnil, Optimization.isTourArc_nil_iff] at harc; nomatch harc.2
        simp [hrew]
      · have hrew : (fun b : Option (Fin 2) ↦ Optimization.tourArcFlow L none b) =
            fun b ↦ if b = some (L.head hLnil) then (1 : ℝ) else 0 := by
          funext b; split_ifs with hb
          · subst hb
            rw [Optimization.tourArcFlow_eq_one_iff,
              Optimization.isTourArc_none_left_iff_of_ne_nil hLnil]
          · rw [Optimization.tourArcFlow_eq_zero_iff,
              Optimization.isTourArc_none_left_iff_of_ne_nil hLnil]
            exact hb
        simp [hrew]
    have heq_sum : (∑ b : Option (Fin 2), sol.w r none b) =
        ∑ b : Option (Fin 2), Optimization.tourArcFlow L none b := by rw [hL]
    linarith

/-! ### Valid inequality `(16)` -/

private lemma sum_mul_eq_mul_of_sum_binary_le_one {I : Finset ℕ} {a b z : ℕ → ℝ}
    (hz_bin : ∀ k ∈ I, Optimization.IsBinary (z k)) (hz_le : ∑ k ∈ I, z k ≤ 1) :
    ∑ k ∈ I, a k * b k * z k = (∑ k ∈ I, a k * z k) * (∑ k ∈ I, b k * z k) := by
  by_cases hex : ∃ k₀ ∈ I, z k₀ = 1
  · obtain ⟨k₀, hk₀I, hzk₀⟩ := hex
    have hother : ∀ k ∈ I, k ≠ k₀ → z k = 0 := fun k hkI hne ↦
      (hz_bin k hkI).eq_zero_of_ne_one fun h1 ↦ by
        have hle := Finset.single_le_sum
          (fun k' hk' ↦ (hz_bin k' (Finset.mem_of_mem_erase hk')).nonneg)
          (Finset.mem_erase.mpr ⟨hne, hkI⟩)
        linarith [Finset.add_sum_erase I z hk₀I]
    have collapse : ∀ c : ℕ → ℝ, ∑ k ∈ I, c k * z k = c k₀ := fun c ↦ by
      rw [Finset.sum_eq_single k₀ (fun k hkI hne ↦ by simp [hother k hkI hne])
        (fun hnot ↦ (hnot hk₀I).elim), hzk₀, mul_one]
    rw [collapse (fun k ↦ a k * b k), collapse a, collapse b]
  · push Not at hex
    have h0 : ∀ c : ℕ → ℝ, ∑ k ∈ I, c k * z k = 0 := fun c ↦
      Finset.sum_eq_zero fun k hk ↦ by simp [(hz_bin k hk).eq_zero_of_ne_one (hex k hk)]
    rw [h0 (fun k ↦ a k * b k), h0 a, h0 b, zero_mul]

/-- For any feasible 3-index MILP solution `sol`, the total collective drone-flight effort
$\sum_{j \in \mathcal{C}_{\mathcal{F}}} \sum_{q_j \le k \le p_j} k \tau^k_j z^k_j$ is bounded above
by $m \alpha$. -/
theorem valid_inequality_milp {C : Type*} [Fintype C] (inst : ProblemInstance C) (bigM : ℝ)
    {sol : MILPSolution C inst.numTrucks} (hfeas : IsMILPFeasible inst bigM sol) :
    ∑ j ∈ @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _) Finset.univ,
      ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        (k : ℝ) * inst.droneTime j k * sol.z j k ≤
      (inst.numDrones : ℝ) * sol.alpha := by
  obtain ⟨_, halpha_T, hpart_cf, _, _, _, _, _, hf_depot, hf_in, hf_cons, hfy, hbigM, hf_dom,
    _, hz_bin, hu_bin, hy_bin, hT_nonneg, halpha_nonneg⟩ := hfeas
  let V_F : Finset (Option C) := droneNodes inst
  let C_F : Finset C :=
    @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _) Finset.univ
  have hmem_CF : ∀ j : C, j ∈ C_F ↔ j ∉ inst.truckOnly := fun j ↦ by
    dsimp only [C_F]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ j, h⟩⟩
  let D : C → ℝ := fun j ↦
    ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), inst.droneTime j k * sol.z j k
  have hsum_le_diff :
      ∑ j ∈ C_F, ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        (k : ℝ) * inst.droneTime j k * sol.z j k ≤
      ∑ j ∈ C_F, ∑ a ∈ V_F,
        @ite ℝ (a ≠ some j) (Classical.propDecidable _)
          (sol.f a (some j) * (sol.T (some j) - sol.T a)) 0 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' : j ∉ inst.truckOnly := (hmem_CF j).mp hj
    have hu_nonneg : 0 ≤ ∑ r : Fin inst.numTrucks, sol.u r (some j) :=
      Finset.sum_nonneg fun r _ ↦ (hu_bin r (some j)).nonneg
    have hterm : ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        (k : ℝ) * inst.droneTime j k * sol.z j k =
        (∑ a ∈ V_F, @ite ℝ (a ≠ some j) (Classical.propDecidable _) (sol.f a (some j)) 0) *
          D j := by
      dsimp only [V_F]
      rw [← sum_filter_ne_finset (fun a ↦ sol.f a (some j)) (droneNodes inst) (some j), hf_in j hj']
      exact sum_mul_eq_mul_of_sum_binary_le_one (fun k hk ↦ hz_bin j hj' k hk)
        (by linarith [hpart_cf j hj'])
    rw [hterm, Finset.sum_mul]; refine Finset.sum_le_sum fun a haVF ↦ ?_
    by_cases hne : a = some j
    · subst hne; simp
    · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      have haNode : IsDroneNode inst a := (mem_droneNodes_iff inst a).mp haVF
      have hjNode : IsDroneNode inst (some j) := (isDroneNode_some_iff inst j).mpr hj'
      obtain ⟨hf_le_my, _⟩ := hfy a (some j) haNode hjNode hne
      have hf_nonneg : 0 ≤ sol.f a (some j) := (hf_dom a (some j) haNode hjNode hne).1
      rcases hy_bin a (some j) haNode hjNode hne with hy0 | hy1
      · rw [hy0, mul_zero] at hf_le_my; simp [le_antisymm hf_le_my hf_nonneg]
      · have hsync := hbigM a haNode j hj' hne; rw [hy1, sub_self, mul_zero, add_zero] at hsync
        exact mul_le_mul_of_nonneg_left (by linarith) hf_nonneg
  let g : Option C → Option C → ℝ := fun a b ↦
    @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.f a b * (sol.T b - sol.T a)) 0
  have htel : ∑ v ∈ V_F, ∑ a ∈ V_F, g a v = 0 := by
    have hsub : (∑ a ∈ V_F, ∑ b ∈ V_F, g a b) =
        (∑ a ∈ V_F, ∑ b ∈ V_F,
          @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.f a b * sol.T b) 0) -
        (∑ a ∈ V_F, ∑ b ∈ V_F,
          @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.f a b * sol.T a) 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp [g]; split_ifs <;> ring
    have h1 : (∑ a ∈ V_F, ∑ b ∈ V_F,
          @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.f a b * sol.T b) 0) =
        ∑ v ∈ V_F,
          (∑ a ∈ V_F, @ite ℝ (a ≠ v) (Classical.propDecidable _) (sol.f a v) 0) * sol.T v := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by by_cases hav : a = v <;> simp [hav]
    have h2 : (∑ a ∈ V_F, ∑ b ∈ V_F,
          @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol.f a b * sol.T a) 0) =
        ∑ v ∈ V_F,
          (∑ b ∈ V_F, @ite ℝ (b ≠ v) (Classical.propDecidable _) (sol.f v b) 0) * sol.T v :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ ↦ by
          by_cases hvb : v ≠ b
          · simp [hvb, hvb.symm]
          · simp [hvb, show ¬ b ≠ v from fun h ↦ hvb h.symm]
    rw [Finset.sum_comm, hsub, h1, h2]
    have heq : (∑ v ∈ V_F,
          (∑ a ∈ V_F, @ite ℝ (a ≠ v) (Classical.propDecidable _) (sol.f a v) 0) * sol.T v) =
        ∑ v ∈ V_F,
          (∑ b ∈ V_F, @ite ℝ (b ≠ v) (Classical.propDecidable _) (sol.f v b) 0) * sol.T v :=
      Finset.sum_congr rfl fun v hv ↦ by
        dsimp only [V_F]
        rw [← sum_filter_ne_finset (fun a ↦ sol.f a v) (droneNodes inst) v,
          ← sum_filter_ne_finset (fun b ↦ sol.f v b) (droneNodes inst) v,
          hf_cons v ((mem_droneNodes_iff inst v).mp hv)]
    linarith
  have hVF_split : ∀ (h : Option C → ℝ), ∑ v ∈ V_F, h v = h none + ∑ j ∈ C_F, h (some j) := by
    intro h; classical
    rw [← Finset.add_sum_erase V_F h ((mem_droneNodes_iff inst none).mpr (isDroneNode_none inst))]
    congr 1; symm
    refine Finset.sum_bij (fun j _ ↦ some j)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨Option.some_ne_none j,
        (mem_droneNodes_iff inst (some j)).mpr
          ((isDroneNode_some_iff inst j).mpr ((hmem_CF j).mp hj))⟩)
      (fun _ _ _ _ hEq ↦ Option.some.inj hEq) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hv_ne, hvVF⟩ := Finset.mem_erase.mp hv
    rcases v with _ | j; · exact (hv_ne rfl).elim
    · exact ⟨j, (hmem_CF j).mpr ((isDroneNode_some_iff inst j).mp
        ((mem_droneNodes_iff inst (some j)).mp hvVF)), rfl⟩
  have hsum_eq_return :
      (∑ j ∈ C_F, ∑ a ∈ V_F,
        @ite ℝ (a ≠ some j) (Classical.propDecidable _)
          (sol.f a (some j) * (sol.T (some j) - sol.T a)) 0) =
      ∑ j ∈ C_F, sol.f (some j) none * (sol.T (some j) - sol.T none) := by
    have hsplit_tel := hVF_split (fun v ↦ ∑ a ∈ V_F, g a v)
    have hnone_col : ∑ a ∈ V_F, g a none =
        ∑ j ∈ C_F, sol.f (some j) none * (sol.T none - sol.T (some j)) := by
      rw [hVF_split (fun a ↦ g a none)]; simp [g]
    have hneg : (∑ j ∈ C_F, sol.f (some j) none * (sol.T (some j) - sol.T none)) =
        -(∑ j ∈ C_F, sol.f (some j) none * (sol.T none - sol.T (some j))) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit_tel, hnone_col] at htel; linarith
  have hT0 : 0 ≤ sol.T none := hT_nonneg none (isDroneNode_none inst)
  have hreturn_le :
      (∑ j ∈ C_F, sol.f (some j) none * (sol.T (some j) - sol.T none)) ≤
      (∑ j ∈ C_F, sol.f (some j) none) * sol.alpha := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' : j ∉ inst.truckOnly := (hmem_CF j).mp hj
    have hf_nonneg : 0 ≤ sol.f (some j) none :=
      (hf_dom (some j) none ((isDroneNode_some_iff inst j).mpr hj') (isDroneNode_none inst)
        (Option.some_ne_none j)).1
    exact mul_le_mul_of_nonneg_left (by linarith [halpha_T j hj']) hf_nonneg
  have hreturn_eq_out : ∑ j ∈ C_F, sol.f (some j) none = ∑ j ∈ C_F, sol.f none (some j) := by
    have hcons0 := hf_cons none (isDroneNode_none inst)
    rw [sum_filter_ne_finset (fun a ↦ sol.f a none) (droneNodes inst) none,
      sum_filter_ne_finset (fun b ↦ sol.f none b) (droneNodes inst) none,
      hVF_split (fun a ↦ @ite ℝ (a ≠ none) (Classical.propDecidable _) (sol.f a none) 0),
      hVF_split (fun b ↦ @ite ℝ (b ≠ none) (Classical.propDecidable _) (sol.f none b) 0)] at hcons0
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Option.some_ne_none,
      not_false_eq_true] at hcons0
    exact hcons0
  calc ∑ j ∈ C_F, ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        (k : ℝ) * inst.droneTime j k * sol.z j k
      ≤ ∑ j ∈ C_F, ∑ a ∈ V_F,
          @ite ℝ (a ≠ some j) (Classical.propDecidable _)
            (sol.f a (some j) * (sol.T (some j) - sol.T a)) 0 := hsum_le_diff
    _ = ∑ j ∈ C_F, sol.f (some j) none * (sol.T (some j) - sol.T none) := hsum_eq_return
    _ ≤ (∑ j ∈ C_F, sol.f (some j) none) * sol.alpha := hreturn_le
    _ = (∑ j ∈ C_F, sol.f none (some j)) * sol.alpha := by rw [hreturn_eq_out]
    _ ≤ (inst.numDrones : ℝ) * sol.alpha := mul_le_mul_of_nonneg_right hf_depot halpha_nonneg

/-! ### Schedule-to-MILP soundness embedding -/

private noncomputable def missionLt {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) (i j : C) : Prop :=
  sched.completionTime i < sched.completionTime j ∨
    (sched.completionTime i = sched.completionTime j ∧
      inst.droneTime j (sched.droneTeamSize j) < inst.droneTime i (sched.droneTeamSize i)) ∨
    (sched.completionTime i = sched.completionTime j ∧
      inst.droneTime i (sched.droneTeamSize i) = inst.droneTime j (sched.droneTeamSize j) ∧
      Fintype.equivFin C i < Fintype.equivFin C j)

private noncomputable def missionLe {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) (i j : C) : Prop :=
  missionLt inst sched i j ∨ i = j

private lemma stdIrrefl_missionLt {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) : Std.Irrefl (missionLt inst sched) where
  irrefl i h := by rcases h with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩ <;> exact lt_irrefl _ ‹_›

private lemma isTrans_missionLt {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) : IsTrans C (missionLt inst sched) where
  trans i j k hij hjk := by
    rcases hij with h1 | ⟨he1, h2⟩ | ⟨he1, hd1, hi1⟩ <;>
      rcases hjk with h1' | ⟨he1', h2'⟩ | ⟨he1', hd1', hi1'⟩
    · exact Or.inl (lt_trans h1 h1')
    · exact Or.inl (he1' ▸ h1)
    · exact Or.inl (he1' ▸ h1)
    · exact Or.inl (he1.symm ▸ h1')
    · exact Or.inr (Or.inl ⟨he1.trans he1', lt_trans h2' h2⟩)
    · exact Or.inr (Or.inl ⟨he1.trans he1', hd1' ▸ h2⟩)
    · exact Or.inl (he1.symm ▸ h1')
    · exact Or.inr (Or.inl ⟨he1.trans he1', hd1.symm ▸ h2'⟩)
    · exact Or.inr (Or.inr ⟨he1.trans he1', hd1.trans hd1', lt_trans hi1 hi1'⟩)

private lemma isTrans_missionLe {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) : IsTrans C (missionLe inst sched) where
  trans i j k hij hjk := by
    rcases hij with h1 | rfl
    · rcases hjk with h2 | rfl
      · exact Or.inl ((isTrans_missionLt inst sched).trans i j k h1 h2)
      · exact Or.inl h1
    · exact hjk

private lemma stdAntisymm_missionLe {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) :
    Std.Antisymm (missionLe inst sched) where
  antisymm i j hij hji := by
    rcases hij with h1 | rfl
    · rcases hji with h2 | rfl
      · exact False.elim ((stdIrrefl_missionLt inst sched).irrefl i
          ((isTrans_missionLt inst sched).trans i j i h1 h2))
      · rfl
    · rfl

private lemma stdTotal_missionLe {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) :
    Std.Total (missionLe inst sched) where
  total i j := by
    rcases lt_trichotomy (sched.completionTime i) (sched.completionTime j) with h1 | he1 | h1'
    · exact Or.inl (Or.inl (Or.inl h1))
    · rcases lt_trichotomy (inst.droneTime j (sched.droneTeamSize j))
          (inst.droneTime i (sched.droneTeamSize i)) with h2 | hd1 | h2'
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨he1, h2⟩)))
      · rcases lt_trichotomy (Fintype.equivFin C i) (Fintype.equivFin C j) with h3 | hi1 | h3'
        · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨he1, hd1.symm, h3⟩)))
        · exact Or.inl (Or.inr ((Fintype.equivFin C).injective hi1))
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨he1.symm, hd1, h3'⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨he1.symm, h2'⟩)))
    · exact Or.inr (Or.inl (Or.inl h1'))

private lemma droneTeamSize_ne_zero_of_droneAssigned {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sched : Schedule inst} {d : Fin inst.numDrones} {j : C}
    (hd : sched.droneAssigned d j = true) : sched.droneTeamSize j ≠ 0 := by
  have hcard := sched.droneAssigned_count j
  have hpos : 0 < (Finset.univ.filter (fun d' ↦ sched.droneAssigned d' j = true)).card :=
    Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩
  omega

private lemma droneTime_nonneg_of_droneAssigned {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sched : Schedule inst} {d : Fin inst.numDrones} {j : C}
    (hd : sched.droneAssigned d j = true) : 0 ≤ inst.droneTime j (sched.droneTeamSize j) := by
  obtain ⟨hj, hlo, hhi⟩ :=
    (sched.customer_partition j).2 (droneTeamSize_ne_zero_of_droneAssigned hd)
  exact inst.droneTime_nonneg j hj _ (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)

private lemma completionTime_add_droneTime_le_of_missionLt {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sched : Schedule inst} {d : Fin inst.numDrones}
    {i j : C} (hdi : sched.droneAssigned d i = true) (hdj : sched.droneAssigned d j = true)
    (hlt : missionLt inst sched i j) :
    sched.completionTime i + inst.droneTime j (sched.droneTeamSize j) ≤ sched.completionTime j := by
  have hij : i ≠ j := fun h ↦ (stdIrrefl_missionLt inst sched).irrefl i (h ▸ hlt)
  have hti := droneTime_nonneg_of_droneAssigned hdi
  have htj := droneTime_nonneg_of_droneAssigned hdj
  rcases sched.drone_sync_nonoverlap d i j hij hdi hdj with h1 | h2
  · exact h1
  · rcases hlt with h1 | ⟨he1, h2'⟩ | ⟨he1, hd1, _⟩ <;> linarith

private noncomputable def droneRoute {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) (d : Fin inst.numDrones) : List C :=
  @Finset.sort C
    (@Finset.filter C (fun j ↦ sched.droneAssigned d j = true) (Classical.decPred _) Finset.univ)
    (missionLe inst sched) (Classical.decRel _) (isTrans_missionLe inst sched)
    (stdAntisymm_missionLe inst sched) (stdTotal_missionLe inst sched)

private lemma mem_droneRoute_iff {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) (d : Fin inst.numDrones) (j : C) :
    j ∈ droneRoute inst sched d ↔ sched.droneAssigned d j = true := by
  unfold droneRoute; rw [Finset.mem_sort, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ j, h⟩⟩

private lemma nodup_droneRoute {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) (d : Fin inst.numDrones) :
    (droneRoute inst sched d).Nodup := by
  unfold droneRoute
  exact @Finset.sort_nodup _
    (@Finset.filter C (fun j ↦ sched.droneAssigned d j = true) (Classical.decPred _) Finset.univ)
    (missionLe inst sched) (Classical.decRel _)
    (isTrans_missionLe inst sched) (stdAntisymm_missionLe inst sched)
    (stdTotal_missionLe inst sched)

private lemma missionLt_of_isTourArc_droneRoute {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sched : Schedule inst} {d : Fin inst.numDrones} {i j : C}
    (harc : Optimization.IsTourArc (droneRoute inst sched d) (some i) (some j)) :
    missionLt inst sched i j := by
  have hsorted : (droneRoute inst sched d).Pairwise (missionLe inst sched) := by
    unfold droneRoute
    exact @Finset.pairwise_sort _
      (@Finset.filter C (fun j ↦ sched.droneAssigned d j = true) (Classical.decPred _) Finset.univ)
      (missionLe inst sched) (Classical.decRel _)
      (isTrans_missionLe inst sched) (stdAntisymm_missionLe inst sched)
      (stdTotal_missionLe inst sched)
  obtain ⟨k, hk, hi, hj⟩ := Optimization.isTourArc_some_some_iff_getElem.mp harc
  have hle : missionLe inst sched i j := by
    rw [← hi, ← hj]; exact List.pairwise_iff_getElem.mp hsorted k (k + 1) (by omega) hk (by omega)
  rcases hle with hlt | rfl
  · exact hlt
  · exact absurd ((List.Nodup.getElem_inj_iff (nodup_droneRoute inst sched d)).mp
      (hi.trans hj.symm)) (by omega)

private lemma sum_Icc_indicator_eq {C : Type*} [Fintype C] (inst : ProblemInstance C)
    (sched : Schedule inst) {j : C} (hj : j ∉ inst.truckOnly) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
      w k * if sched.droneTeamSize j = k then (1 : ℝ) else 0) =
    if sched.droneTeamSize j = 0 then 0 else w (sched.droneTeamSize j) := by
  split_ifs with h0
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_ge1 : 1 ≤ k := le_trans (inst.droneBounds_valid j hj).1 (Finset.mem_Icc.mp hk).1
    simp [h0, show 0 ≠ k by omega]
  · obtain ⟨_, hlo, hhi⟩ := (sched.customer_partition j).2 h0
    rw [Finset.sum_eq_single (sched.droneTeamSize j)
      (fun k _ hne ↦ by simp [hne.symm])
      (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)).elim)]; simp

private noncomputable def scheduleToMILP {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) : MILPSolution C inst.numTrucks where
  w r a b :=
    if sched.truckRoute r = [] then 0 else Optimization.tourArcFlow (sched.truckRoute r) a b
  u r v :=
    if sched.truckRoute r = [] then 0
    else match v with
      | none => 1
      | some j => @ite ℝ (j ∈ sched.truckRoute r) (Classical.propDecidable _) 1 0
  z j k := if sched.droneTeamSize j = k then 1 else 0
  f a b := ∑ d : Fin inst.numDrones,
    if droneRoute inst sched d = [] then 0
    else Optimization.tourArcFlow (droneRoute inst sched d) a b
  y a b :=
    @ite ℝ ((0 : ℝ) < ∑ d : Fin inst.numDrones,
      if droneRoute inst sched d = [] then 0
      else Optimization.tourArcFlow (droneRoute inst sched d) a b)
      (Classical.propDecidable _) 1 0
  T v := match v with
    | none => 0
    | some j => if sched.droneTeamSize j = 0 then 0 else sched.completionTime j
  alpha := sched.makespan

/-- Every feasible combinatorial schedule `sched : Schedule inst` induces a feasible solution to
the 3-index MILP formulation with `alpha = sched.makespan` whenever `bigM` is at least
`sched.makespan + inst.droneTime j k` for all `j ∉ inst.truckOnly` and `k ∈ [q_j, p_j]`. -/
theorem schedule_to_milp_feasible {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sched : Schedule inst) {bigM : ℝ}
    (hbigM : ∀ j ∉ inst.truckOnly, ∀ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
      sched.makespan + inst.droneTime j k ≤ bigM) :
    ∃ sol : MILPSolution C inst.numTrucks,
      sol.alpha = sched.makespan ∧ IsMILPFeasible inst bigM sol := by
  classical
  let sol := scheduleToMILP inst sched
  refine ⟨sol, rfl, ?_⟩
  have hDFJ_truck : ∀ r : Fin inst.numTrucks, Optimization.IsDFJTourFlow (sol.w r) (sol.u r) := by
    intro r; dsimp only [sol, scheduleToMILP]; split_ifs with hnil
    · exact Optimization.isDFJTourFlow_zero
    · exact Optimization.isDFJTourFlow_tourArcFlow hnil (sched.truckRoute_nodup r)
  have hDFJ_drone : ∀ d : Fin inst.numDrones,
      Optimization.IsDFJTourFlow
        (fun a b ↦ if droneRoute inst sched d = [] then 0
          else Optimization.tourArcFlow (droneRoute inst sched d) a b)
        (fun v ↦ if droneRoute inst sched d = [] then 0
          else match v with
            | none => 1
            | some j => @ite ℝ (j ∈ droneRoute inst sched d) (Classical.propDecidable _) 1 0) := by
    intro d; split_ifs with hnil
    · exact Optimization.isDFJTourFlow_zero
    · exact Optimization.isDFJTourFlow_tourArcFlow hnil (nodup_droneRoute inst sched d)
  have hu_some_eq : ∀ r : Fin inst.numTrucks, ∀ j : C,
      sol.u r (some j) = if j ∈ sched.truckRoute r then 1 else 0 := fun r j ↦ by
    dsimp only [sol, scheduleToMILP]; split_ifs <;> simp_all
  have hu_sum : ∀ j : C,
      ∑ r : Fin inst.numTrucks, sol.u r (some j) =
        if ∃ r, j ∈ sched.truckRoute r then 1 else 0 := by
    intro j; simp only [hu_some_eq, Finset.sum_boole]
    split_ifs with hex
    · obtain ⟨r₀, hr₀⟩ := hex
      have hcard1 : (Finset.univ.filter fun r : Fin inst.numTrucks ↦ j ∈ sched.truckRoute r).card =
          1 := Finset.card_eq_one.mpr ⟨r₀, Finset.ext fun r ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hr ↦ sched.unique_truckRoute hr hr₀, fun h ↦ h ▸ hr₀⟩⟩
      rw [hcard1]; norm_num
    · have hcard0 : (Finset.univ.filter fun r : Fin inst.numTrucks ↦ j ∈ sched.truckRoute r).card =
          0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun r _ hr ↦ hex ⟨r, hr⟩
      rw [hcard0]; norm_num
  have hf_term_not_drone : ∀ d : Fin inst.numDrones, ∀ a b : Option C,
      ¬ IsDroneNode inst a ∨ ¬ IsDroneNode inst b →
      (if droneRoute inst sched d = [] then (0 : ℝ)
        else Optimization.tourArcFlow (droneRoute inst sched d) a b) = 0 := by
    intro d a b hnot; split_ifs with hnil
    · rfl
    · rw [Optimization.tourArcFlow_eq_zero_iff]; intro harc
      rcases hnot with ha | hb
      · rcases a with _ | i; · exact ha (isDroneNode_none inst)
        · have hiL := (mem_droneRoute_iff inst sched d i).mp harc.mem_left_some
          exact ha ((isDroneNode_some_iff inst i).mpr
            ((sched.customer_partition i).2 (droneTeamSize_ne_zero_of_droneAssigned hiL)).1)
      · rcases b with _ | j; · exact hb (isDroneNode_none inst)
        · have hjL := (mem_droneRoute_iff inst sched d j).mp harc.mem_right_some
          exact hb ((isDroneNode_some_iff inst j).mpr
            ((sched.customer_partition j).2 (droneTeamSize_ne_zero_of_droneAssigned hjL)).1)
  have hf_diag : ∀ v : Option C, sol.f v v = 0 := fun v ↦ by
    dsimp only [sol, scheduleToMILP]; refine Finset.sum_eq_zero fun d _ ↦ ?_
    split_ifs with hnil; · rfl
    · exact Optimization.tourArcFlow_self hnil (nodup_droneRoute inst sched d) v
  have hf_sum_filter_aux : ∀ (g : Option C → ℝ) (hg : ∀ a, ¬ IsDroneNode inst a → g a = 0)
      (v : Option C), g v = 0 →
      (∑ a ∈ @Finset.filter (Option C) (fun a ↦ a ≠ v) (Classical.decPred _)
        (droneNodes inst), g a) = ∑ a : Option C, g a := by
    intro g hg v hgv; rw [Finset.sum_filter]
    have hsub : (∑ a ∈ droneNodes inst,
        @ite ℝ (a ≠ v) (Classical.propDecidable _) (g a) 0) =
        ∑ a : Option C, @ite ℝ (a ≠ v) (Classical.propDecidable _) (g a) 0 :=
      Finset.sum_subset (Finset.subset_univ _) fun a _ haVF ↦ by
        split_ifs
        · exact hg a (fun h ↦ haVF ((mem_droneNodes_iff inst a).mpr h))
        · rfl
    rw [hsub, ← Finset.sum_erase_add Finset.univ
      (fun a ↦ @ite ℝ (a ≠ v) (Classical.propDecidable _) (g a) 0) (Finset.mem_univ v)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
    rw [← Finset.sum_erase_add Finset.univ g (Finset.mem_univ v), hgv, add_zero]
    exact Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
  have hf_sum_in : ∀ v : Option C,
      (∑ a ∈ @Finset.filter (Option C) (fun a ↦ a ≠ v) (Classical.decPred _)
        (droneNodes inst), sol.f a v) = ∑ a : Option C, sol.f a v := fun v ↦
    hf_sum_filter_aux (fun a ↦ sol.f a v) (fun a ha ↦ by
      dsimp only [sol, scheduleToMILP]
      exact Finset.sum_eq_zero fun d _ ↦ hf_term_not_drone d a v (Or.inl ha)) v (hf_diag v)
  have hf_sum_out : ∀ v : Option C,
      (∑ b ∈ @Finset.filter (Option C) (fun b ↦ b ≠ v) (Classical.decPred _)
        (droneNodes inst), sol.f v b) = ∑ b : Option C, sol.f v b := fun v ↦
    hf_sum_filter_aux (fun b ↦ sol.f v b) (fun b hb ↦ by
      dsimp only [sol, scheduleToMILP]
      exact Finset.sum_eq_zero fun d _ ↦ hf_term_not_drone d v b (Or.inr hb)) v (hf_diag v)
  have hf_nonneg : ∀ a b : Option C, 0 ≤ sol.f a b := fun a b ↦ by
    dsimp only [sol, scheduleToMILP]; refine Finset.sum_nonneg fun d _ ↦ ?_
    split_ifs; · exact le_rfl
    · exact (Optimization.isBinary_tourArcFlow _ _ _).nonneg
  have hf_le_m : ∀ a b : Option C, sol.f a b ≤ (inst.numDrones : ℝ) := fun a b ↦ by
    dsimp only [sol, scheduleToMILP]
    rw [show (inst.numDrones : ℝ) = ∑ _ : Fin inst.numDrones, (1 : ℝ) by simp]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    split_ifs; · exact zero_le_one
    · exact (Optimization.isBinary_tourArcFlow _ _ _).le_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    sched.makespan_nonneg⟩
  -- (milp:2)
  · intro r; by_cases hnil : sched.truckRoute r = []
    · have h0 : ∀ a b : Option C, sol.w r a b = 0 := fun a b ↦ by simp [sol, scheduleToMILP, hnil]
      simp only [h0, mul_zero, Finset.sum_const_zero]; exact sched.makespan_nonneg
    · have hsum_eq : (∑ a : Option C,
          ∑ b ∈ @Finset.filter (Option C) (fun b ↦ b ≠ a) (Classical.decPred _) Finset.univ,
            inst.truckTime a b * sol.w r a b) = truckRouteDuration inst (sched.truckRoute r) := by
        rw [truckRouteDuration_of_ne_nil inst hnil]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hba : b = a
        · subst hba; simp [inst.truckTime_self]
        · simp [hba, sol, scheduleToMILP, hnil]
      rw [hsum_eq]; exact sched.truckRouteDuration_le_makespan r
  -- (milp:3)
  · intro j _; dsimp only [sol, scheduleToMILP]; split_ifs with h0
    · exact sched.makespan_nonneg
    · exact sched.completionTime_le_makespan h0
  -- (milp:4)
  · intro j hj; rw [hu_sum j]; dsimp only [sol, scheduleToMILP]
    have h1 := sum_Icc_indicator_eq inst sched hj (fun _ ↦ (1 : ℝ))
    simp only [one_mul] at h1; rw [h1]; have hpart := (sched.customer_partition j).1
    split_ifs with hex h0 h0'
    · norm_num
    · exact absurd (hpart.mp hex) h0
    · exact absurd (hpart.mpr h0') hex
    · norm_num
  -- (milp:5)
  · intro j hj; rw [hu_sum j]; simp [sched.truckOnly_served j hj]
  -- (milp:6)
  · intro r j; exact (hDFJ_truck r).u_some_le_u_none j
  -- (milp:7) in-degree and out-degree
  · intro r v
    rw [sum_filter_ne_eq_sum (f := fun a ↦ sol.w r a v) ((hDFJ_truck r).self_eq_zero v),
      (hDFJ_truck r).sum_in_eq v]
  · intro r v
    rw [sum_filter_ne_eq_sum (f := fun b ↦ sol.w r v b) ((hDFJ_truck r).self_eq_zero v),
      (hDFJ_truck r).sum_out_eq v]
  -- (milp:SEC)
  · intro r H hH; exact (hDFJ_truck r).dfj_cut hH
  -- (7c)
  · have hsub : (∑ j ∈ @Finset.filter C (fun j ↦ j ∉ inst.truckOnly) (Classical.decPred _)
        Finset.univ, sol.f none (some j)) ≤ ∑ b : Option C, sol.f none b := by
      rw [Finset.sum_filter]
      have h1 : (∑ j : C,
          @ite ℝ (j ∉ inst.truckOnly) (Classical.propDecidable _) (sol.f none (some j)) 0) ≤
          ∑ j : C, sol.f none (some j) :=
        Finset.sum_le_sum fun j _ ↦ by by_cases hj : j ∉ inst.truckOnly <;> simp [hj, hf_nonneg]
      have h2 : (∑ j : C, sol.f none (some j)) ≤ ∑ b : Option C, sol.f none b := by
        rw [Fintype.sum_option]; linarith [hf_nonneg none none]
      exact h1.trans h2
    have hout_le : ∑ b : Option C, sol.f none b ≤ (inst.numDrones : ℝ) := by
      dsimp only [sol, scheduleToMILP]; rw [Finset.sum_comm]
      rw [show (inst.numDrones : ℝ) = ∑ _ : Fin inst.numDrones, (1 : ℝ) by simp]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [(hDFJ_drone d).sum_out_eq none]; split_ifs; · exact zero_le_one
      · exact le_rfl
    exact hsub.trans hout_le
  -- (8c)
  · intro j hj; rw [hf_sum_in (some j)]
    have hlhs : ∑ a : Option C, sol.f a (some j) = (sched.droneTeamSize j : ℝ) := by
      dsimp only [sol, scheduleToMILP]; rw [Finset.sum_comm]
      have hstep : (∑ d : Fin inst.numDrones, ∑ a : Option C,
          if droneRoute inst sched d = [] then 0
          else Optimization.tourArcFlow (droneRoute inst sched d) a (some j)) =
          ∑ d : Fin inst.numDrones, if sched.droneAssigned d j = true then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [(hDFJ_drone d).sum_in_eq (some j)]
        by_cases hnil : droneRoute inst sched d = []
        · have hass : ¬ sched.droneAssigned d j = true := by
            rw [← mem_droneRoute_iff inst sched d j, hnil]; simp
          simp [hnil, hass]
        · by_cases hmem : j ∈ droneRoute inst sched d
          · simp [hnil, hmem, (mem_droneRoute_iff inst sched d j).mp hmem]
          · have hass : ¬ sched.droneAssigned d j = true := by
              rw [← mem_droneRoute_iff inst sched d j]; exact hmem
            simp [hnil, hmem, hass]
      rw [hstep, Finset.sum_boole, sched.droneAssigned_count j]
    rw [hlhs]; dsimp only [sol, scheduleToMILP]
    rw [sum_Icc_indicator_eq inst sched hj (fun k ↦ (k : ℝ))]; split_ifs with h0
    · simp [h0]
    · rfl
  -- (9c)
  · intro v _; rw [hf_sum_in v, hf_sum_out v]
    dsimp only [sol, scheduleToMILP]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [(hDFJ_drone d).sum_in_eq v, (hDFJ_drone d).sum_out_eq v]
  -- (milp:8)
  · intro a b _ _ _
    have hfn := hf_nonneg a b; have hfm := hf_le_m a b
    dsimp only [sol, scheduleToMILP] at hfn hfm ⊢
    split_ifs with hpos
    · rw [mul_one]; refine ⟨hfm, ?_⟩
      by_contra hlt1; push Not at hlt1
      have hsum0 : (∑ d : Fin inst.numDrones,
          if droneRoute inst sched d = [] then 0
          else Optimization.tourArcFlow (droneRoute inst sched d) a b) = 0 := by
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        have hbin_d : Optimization.IsBinary (if droneRoute inst sched d = [] then 0
            else Optimization.tourArcFlow (droneRoute inst sched d) a b) := by
          split_ifs; · exact Optimization.isBinary_zero
          · exact Optimization.isBinary_tourArcFlow _ _ _
        rcases hbin_d with h0 | h1
        · exact h0
        · exfalso
          have hle_sum := Finset.single_le_sum
            (f := fun d' : Fin inst.numDrones ↦ if droneRoute inst sched d' = [] then (0 : ℝ)
              else Optimization.tourArcFlow (droneRoute inst sched d') a b)
            (fun d' _ ↦ by
              split_ifs; · exact le_rfl
              · exact (Optimization.isBinary_tourArcFlow _ _ _).nonneg)
            (Finset.mem_univ d)
          linarith
      linarith
    · push Not at hpos; simp [le_antisymm hpos hfn]
  -- (milp:9)
  · intro a _ j hj _
    have hD : ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j),
        inst.droneTime j k * sol.z j k =
        if sched.droneTeamSize j = 0 then 0 else inst.droneTime j (sched.droneTeamSize j) := by
      dsimp only [sol, scheduleToMILP]; exact sum_Icc_indicator_eq inst sched hj (inst.droneTime j)
    rw [hD]
    by_cases hy1 : sol.y a (some j) = 1
    · rw [hy1, sub_self, mul_zero, add_zero]
      have hf_pos : 0 < sol.f a (some j) := by
        dsimp only [sol, scheduleToMILP] at hy1 ⊢
        split_ifs at hy1 with hpos; · exact hpos
        · norm_num at hy1
      have hex_d : ∃ d : Fin inst.numDrones,
          droneRoute inst sched d ≠ [] ∧
          Optimization.IsTourArc (droneRoute inst sched d) a (some j) := by
        by_contra hnone; push Not at hnone
        have hf0 : sol.f a (some j) = 0 := by
          dsimp only [sol, scheduleToMILP]
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          split_ifs with hnil; · rfl
          · exact Optimization.tourArcFlow_eq_zero_iff.mpr (hnone d hnil)
        linarith
      obtain ⟨d, _, harc⟩ := hex_d
      have hdj : sched.droneAssigned d j = true :=
        (mem_droneRoute_iff inst sched d j).mp harc.mem_right_some
      have htj0 : sched.droneTeamSize j ≠ 0 := droneTeamSize_ne_zero_of_droneAssigned hdj
      have hTj : sol.T (some j) = sched.completionTime j := by simp [sol, scheduleToMILP, htj0]
      rw [hTj, ite_eq_right_iff.mpr (fun h ↦ (htj0 h).elim)]
      rcases a with _ | i
      · have hT0 : sol.T none = 0 := rfl
        rw [hT0, zero_add]; exact sched.completionTime_ge_droneTime j htj0
      · have hdi : sched.droneAssigned d i = true :=
          (mem_droneRoute_iff inst sched d i).mp harc.mem_left_some
        have hti0 : sched.droneTeamSize i ≠ 0 := droneTeamSize_ne_zero_of_droneAssigned hdi
        have hTi : sol.T (some i) = sched.completionTime i := by simp [sol, scheduleToMILP, hti0]
        rw [hTi]; exact completionTime_add_droneTime_le_of_missionLt hdi hdj
          (missionLt_of_isTourArc_droneRoute harc)
    · have hy0 : sol.y a (some j) = 0 := by
        dsimp only [sol, scheduleToMILP] at hy1 ⊢
        split_ifs at hy1 ⊢; · exact (hy1 rfl).elim
        · rfl
      rw [hy0, sub_zero, mul_one]
      have hTa_le : sol.T a ≤ sched.makespan := by
        rcases a with _ | i; · exact sched.makespan_nonneg
        · dsimp only [sol, scheduleToMILP]; split_ifs with h0; · exact sched.makespan_nonneg
          · exact sched.completionTime_le_makespan h0
      have hTj_nonneg : 0 ≤ sol.T (some j) := by
        dsimp only [sol, scheduleToMILP]; split_ifs; · exact le_rfl
        · exact sched.completionTime_nonneg j
      have hstep_le :
          (if sched.droneTeamSize j = 0 then (0 : ℝ)
            else inst.droneTime j (sched.droneTeamSize j)) ≤ bigM - sched.makespan := by
        split_ifs with h0
        · obtain ⟨_, hlo, _⟩ := inst.droneBounds_valid j hj
          have hmem : inst.minDrones j ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j) :=
            Finset.mem_Icc.mpr ⟨le_rfl, hlo⟩
          have ht0 := inst.droneTime_nonneg j hj _ hmem
          linarith [hbigM j hj (inst.minDrones j) hmem]
        · obtain ⟨_, hlo, hhi⟩ := (sched.customer_partition j).2 h0
          have hmem : sched.droneTeamSize j ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j) :=
            Finset.mem_Icc.mpr ⟨hlo, hhi⟩
          linarith [hbigM j hj (sched.droneTeamSize j) hmem]
      linarith
  -- (milp:10)–(milp:13)
  · intro a b _ _ _; exact ⟨hf_nonneg a b, hf_le_m a b⟩
  · intro r a b _; exact (hDFJ_truck r).isBinary a b
  · intro j _ k _; exact Optimization.isBinary_ite _
  · intro r v; exact (hDFJ_truck r).isBinary_u v
  · intro a b _ _ _; exact Optimization.isBinary_ite _
  · intro a _; rcases a with _ | j; · exact le_rfl
    · dsimp only [sol, scheduleToMILP]; split_ifs; · exact le_rfl
      · exact sched.completionTime_nonneg j

/-! ### Exact cycle separation of DFJ subtour cuts -/

private lemma sum_dfj_ite_eq_classical {N : Type*} [DecidableEq N] (H : Finset N)
    (x : Option N → Option N → ℝ) :
    (∑ i ∈ H, ∑ j ∈ H, if i ≠ j then x (some i) (some j) else 0) =
      ∑ i ∈ H, ∑ j ∈ H,
        @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases hij : i = j <;> simp [hij]

/-- Exact cycle-separation characterization of the Dantzig–Fulkerson–Johnson subtour elimination
inequalities: for any `(w, u)` satisfying binary loopless arcs, binary depot activation `u r none`,
customer activation bounds `0 ≤ u r (some j) ≤ u r none`, and split directed in-degree and
out-degree conservation, the subtour cuts hold for all trucks `r` and all nonempty customer subsets
`H` if and only if for every truck `r`, the induced customer digraph
`{ Adj i j := sol.w r (some i) (some j) = 1 }` contains no directed cycle; moreover, any directed
cycle `cyc : List C` in that induced digraph yields a nonempty subset `H := cyc.toFinset` violating
the corresponding subtour cut. -/
theorem milp_subtour_separation_exact {C : Type*} [Fintype C] [DecidableEq C]
    (inst : ProblemInstance C) (sol : MILPSolution C inst.numTrucks)
    (hbin : ∀ r : Fin inst.numTrucks, ∀ a b : Option C, Optimization.IsBinary (sol.w r a b))
    (hdiag : ∀ r : Fin inst.numTrucks, ∀ a : Option C, sol.w r a a = 0)
    (hunone : ∀ r : Fin inst.numTrucks, Optimization.IsBinary (sol.u r none))
    (hubd : ∀ r : Fin inst.numTrucks, ∀ j : C,
      0 ≤ sol.u r (some j) ∧ sol.u r (some j) ≤ sol.u r none)
    (hin : ∀ r : Fin inst.numTrucks, ∀ v : Option C, ∑ a ≠ v, sol.w r a v = sol.u r v)
    (hout : ∀ r : Fin inst.numTrucks, ∀ v : Option C, ∑ b ≠ v, sol.w r v b = sol.u r v) :
    ((∀ r : Fin inst.numTrucks, ∀ H : Finset C, H.Nonempty →
        ∑ i ∈ H, ∑ j ∈ H,
          (if i ≠ j then sol.w r (some i) (some j) else 0) ≤ (H.card : ℝ) - 1) ↔
      ∀ r : Fin inst.numTrucks, ¬ ∃ cyc : List C,
        ({ Adj := fun i j ↦ sol.w r (some i) (some j) = 1 } : Digraph C).IsDirectedCycle cyc) ∧
    (∀ r : Fin inst.numTrucks, ∀ cyc : List C,
      ({ Adj := fun i j ↦ sol.w r (some i) (some j) = 1 } : Digraph C).IsDirectedCycle cyc →
        cyc.toFinset.Nonempty ∧
        (cyc.toFinset.card : ℝ) - 1 <
          ∑ i ∈ cyc.toFinset, ∑ j ∈ cyc.toFinset,
            (if i ≠ j then sol.w r (some i) (some j) else 0)) := by
  have hsep : ∀ r : Fin inst.numTrucks,
      ((¬ ∀ H : Finset C, H.Nonempty →
          ∑ i ∈ H, ∑ j ∈ H,
            (if i ≠ j then sol.w r (some i) (some j) else 0) ≤ (H.card : ℝ) - 1) ↔
        ∃ cyc : List C,
          ({ Adj := fun i j ↦ sol.w r (some i) (some j) = 1 } : Digraph C).IsDirectedCycle cyc) ∧
      (∀ cyc : List C,
        ({ Adj := fun i j ↦ sol.w r (some i) (some j) = 1 } : Digraph C).IsDirectedCycle cyc →
          cyc.toFinset.Nonempty ∧
          (cyc.toFinset.card : ℝ) - 1 <
            ∑ i ∈ cyc.toFinset, ∑ j ∈ cyc.toFinset,
              (if i ≠ j then sol.w r (some i) (some j) else 0)) := by
    intro r
    have hout_full : ∀ a : Option C, ∑ b : Option C, sol.w r a b = sol.u r a := fun a ↦ by
      rw [← sum_erase_eq_sum_of_self_zero (f := fun b ↦ sol.w r a b) (hdiag r a), hout r a]
    have hin_full : ∀ b : Option C, ∑ a : Option C, sol.w r a b = sol.u r b := fun b ↦ by
      rw [← sum_erase_eq_sum_of_self_zero (f := fun a ↦ sol.w r a b) (hdiag r b), hin r b]
    have hbase := Optimization.exists_subtour_cycle_of_not_dfj
      (hbin r) (hdiag r) (hunone r) (hubd r) hout_full hin_full
    refine ⟨?_, fun cyc hcyc ↦ ?_⟩
    · simp only [sum_dfj_ite_eq_classical]; exact hbase.1
    · obtain ⟨hne, hlt⟩ := hbase.2 cyc hcyc
      rw [sum_dfj_ite_eq_classical]; exact ⟨hne, hlt⟩
  refine ⟨⟨fun hcut r hex ↦ ((hsep r).1.mpr hex) (hcut r),
    fun hnocyc r ↦ by_contra fun hnot ↦ hnocyc r ((hsep r).1.mp hnot)⟩,
    fun r cyc hcyc ↦ (hsep r).2 cyc hcyc⟩

end Papers.arxiv_2307_03523
