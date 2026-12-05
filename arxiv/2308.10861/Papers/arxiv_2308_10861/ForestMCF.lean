module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farah Ben Naoum, Christophe Godin, Romain
   Azaïs, "Characterization of random walks on space of unordered trees using efficient metric
   simulation", arXiv:2308.10861, https://arxiv.org/abs/2308.10861. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow
public import Papers.arxiv_2308_10861.ZhangDP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Minimum-Cost Flow Formulation of Forest Mappings and Problem A (`arXiv:2308.10861`, §3.1–3.2)

Formalizes Zhang's bipartite minimum-cost maximum flow (MCF) network (`main.tex:311-335`) on top of
`CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow`, proves exact equivalence with
`minForestMappingCost`, establishes the flow-cost parity invariant, and proves exactness of
single-step negative-cycle-canceling re-optimization for **Problem A** (`main.tex:457-458,
512-534`), including all five cases of `main.tex:515-529`.

## Main definitions

* `ForestNode`: vertex set `{s, t, θ} ∪ V₀ ∪ V_h` of the bipartite forest-matching network.
* `forestCostNetwork`: exact MCF `CostNetwork (ForestNode m n) ℤ` (`main.tex:311-335`).
* `toForestMapping`, `ofForestMapping`: exact correspondence with maximum-cardinality forest
  mappings.
* `castFlow`, `solveProblemA`: single-pass negative-cycle-canceling re-optimizer for Problem A
  using `CostNetwork.findNegCycleOrPotential` and `Flow.cancelCycle`.

## Main results

* `isMinCost_iff_totalCost_eq_minForestMappingCost`: minimum-cost flows on `forestCostNetwork`
  achieve exact cost `minForestMappingCost`.
* `forestFlow_totalCost_mod_two`: every feasible flow has cost congruent modulo `2` to
  `∑ wL + ∑ wR` whenever pairwise costs preserve parity.
* `problemA_case_dec`, `problemA_case1b`, `problemA_case2bi`, `problemA_case2bii`: all five
  optimality cases of `main.tex:515-529`.
* `solveProblemA_isMinCost`, `solveProblemA_trees_isMinCost`: exact optimality after at most one
  negative-cycle cancellation.
-/

public section

namespace Papers.arxiv_2308_10861

open Cslib.Algorithms.Lean.MaxFlow

/-! ### 1. Bipartite Matching Network Vertices and CostNetwork (`main.tex:311-335`) -/

/-- Vertex set of the bipartite MCF graph matching forests of sizes `m` and `n`
(`main.tex:311-315`): source `src`, sink `snk`, empty-tree node `theta`, left forest `left i`,
and right forest `right j`. -/
inductive ForestNode (m n : ℕ) : Type
  | src
  | snk
  | left (i : Fin m)
  | right (j : Fin n)
  | theta
  deriving @[expose] DecidableEq

/-- Exhaustive duplicate-free list of all vertices in `ForestNode m n`. -/
@[expose] def forestNodeList (m n : ℕ) : List (ForestNode m n) :=
  .src :: .snk :: .theta ::
    ((List.finRange m).map ForestNode.left ++ (List.finRange n).map ForestNode.right)

theorem mem_forestNodeList (m n : ℕ) (v : ForestNode m n) : v ∈ forestNodeList m n := by
  cases v with
  | src => simp [forestNodeList]
  | snk => simp [forestNodeList]
  | theta => simp [forestNodeList]
  | left i =>
    simp only [forestNodeList, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, trivial, rfl⟩)))
  | right j =>
    simp only [forestNodeList, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trivial, rfl⟩)))

theorem nodup_forestNodeList (m n : ℕ) : (forestNodeList m n).Nodup := by
  unfold forestNodeList
  have hL : ((List.finRange m).map (@ForestNode.left m n)).Nodup :=
    (List.nodup_finRange m).map fun _ _ h => by injection h
  have hR : ((List.finRange n).map (@ForestNode.right m n)).Nodup :=
    (List.nodup_finRange n).map fun _ _ h => by injection h
  have hLR : ((List.finRange m).map (@ForestNode.left m n) ++
      (List.finRange n).map (@ForestNode.right m n)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hL, hR, ?_⟩
    intro a ha b hb h
    rw [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    cases h
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_, hLR⟩ <;> simp

/-- Computable `Fintype` instance on `ForestNode m n`. -/
instance instFintypeForestNode (m n : ℕ) : Fintype (ForestNode m n) where
  elems := ⟨forestNodeList m n, nodup_forestNodeList m n⟩
  complete := mem_forestNodeList m n

private theorem sum_finRange_map {M : Type*} [AddCommMonoid M] {n : ℕ} (g : Fin n → M) :
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
  change _ = (Finset.mk (List.finRange n : Multiset (Fin n)) (List.nodup_finRange n)).sum g
  simp [Finset.sum]

/-- Expand any sum over `ForestNode m n` into `src`, `snk`, `theta`, left, and right sums. -/
theorem sum_forestNode {M : Type*} [AddCommMonoid M] {m n : ℕ} (g : ForestNode m n → M) :
    (∑ v : ForestNode m n, g v) =
      g .src + g .snk + g .theta + (∑ i : Fin m, g (.left i)) + (∑ j : Fin n, g (.right j)) := by
  have h1 : (∑ v : ForestNode m n, g v) = ((forestNodeList m n).map g).sum := by
    change (Finset.mk (forestNodeList m n : Multiset (ForestNode m n))
      (nodup_forestNodeList m n)).sum g = _
    simp [Finset.sum]
  rw [h1]
  simp only [forestNodeList, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, sum_finRange_map]
  ac_rfl

/-- Bipartite minimum-cost maximum-flow network for forest mapping (`main.tex:311-335`).
Supply at `src` and demand at `snk` equal `max m n`; `theta` is placed on the smaller side
(connected to `snk` when `n < m`, connected from `src` when `m < n`, disconnected when `m = n`). -/
@[expose] def forestCostNetwork {m n : ℕ}
    (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ) (wR : Fin n → ℕ) :
    CostNetwork (ForestNode m n) ℤ where
  cap u v :=
    match u, v with
    | .src, .left _ => 1
    | .src, .theta => if m < n then n - m else 0
    | .left _, .right _ => 1
    | .left _, .theta => if n < m then 1 else 0
    | .theta, .right _ => if m < n then 1 else 0
    | .right _, .snk => 1
    | .theta, .snk => if n < m then m - n else 0
    | _, _ => 0
  cost u v :=
    match u, v with
    | .left i, .right j => (d i j : ℤ)
    | .left i, .theta => (wL i : ℤ)
    | .theta, .right j => (wR j : ℤ)
    | _, _ => 0
  balance v :=
    match v with
    | .src => (max m n : ℤ)
    | .snk => -(max m n : ℤ)
    | _ => 0

theorem forestCostNetwork_cap {m n : ℕ} (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ)
    (wR : Fin n → ℕ) (u v : ForestNode m n) :
    (forestCostNetwork d wL wR).cap u v =
      match u, v with
      | .src, .left _ => 1
      | .src, .theta => if m < n then n - m else 0
      | .left _, .right _ => 1
      | .left _, .theta => if n < m then 1 else 0
      | .theta, .right _ => if m < n then 1 else 0
      | .right _, .snk => 1
      | .theta, .snk => if n < m then m - n else 0
      | _, _ => 0 :=
  rfl

theorem forestCostNetwork_cost {m n : ℕ} (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ)
    (wR : Fin n → ℕ) (u v : ForestNode m n) :
    (forestCostNetwork d wL wR).cost u v =
      match u, v with
      | .left i, .right j => (d i j : ℤ)
      | .left i, .theta => (wL i : ℤ)
      | .theta, .right j => (wR j : ℤ)
      | _, _ => 0 :=
  rfl

theorem forestCostNetwork_balance {m n : ℕ} (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ)
    (wR : Fin n → ℕ) (v : ForestNode m n) :
    (forestCostNetwork d wL wR).balance v =
      match v with
      | .src => (max m n : ℤ)
      | .snk => -(max m n : ℤ)
      | _ => 0 :=
  rfl

/-! ### 2. Structural Properties of Feasible Flows -/

private theorem forestFlow_zero_of_cap_zero {m n : ℕ}
    {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) {u v : ForestNode m n}
    (h : (forestCostNetwork d wL wR).cap u v = 0) : f u v = 0 := by
  have := f.le_cap u v
  omega

theorem forestFlow_le_one_left_right {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ}
    {wR : Fin n → ℕ} (f : (forestCostNetwork d wL wR).Flow) (i : Fin m) (j : Fin n) :
    f (.left i) (.right j) ≤ 1 :=
  f.le_cap (.left i) (.right j)

theorem forestFlow_left_theta_le {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ}
    {wR : Fin n → ℕ} (f : (forestCostNetwork d wL wR).Flow) (i : Fin m) :
    f (.left i) .theta ≤ if n < m then 1 else 0 :=
  f.le_cap (.left i) .theta

theorem forestFlow_theta_right_le {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ}
    {wR : Fin n → ℕ} (f : (forestCostNetwork d wL wR).Flow) (j : Fin n) :
    f .theta (.right j) ≤ if m < n then 1 else 0 :=
  f.le_cap .theta (.right j)

theorem forestFlow_left_theta_zero_of_le {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ}
    {wR : Fin n → ℕ} (f : (forestCostNetwork d wL wR).Flow) (h : m ≤ n) (i : Fin m) :
    f (.left i) .theta = 0 := by
  have hle := forestFlow_left_theta_le f i
  have hnot : ¬ n < m := by omega
  simp only [hnot, ↓reduceIte] at hle
  omega

theorem forestFlow_theta_right_zero_of_le {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ}
    {wR : Fin n → ℕ} (f : (forestCostNetwork d wL wR).Flow) (h : n ≤ m) (j : Fin n) :
    f .theta (.right j) = 0 := by
  have hle := forestFlow_theta_right_le f j
  have hnot : ¬ m < n := by omega
  simp only [hnot, ↓reduceIte] at hle
  omega

theorem forestFlow_src_left {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) (i : Fin m) : f .src (.left i) = 1 := by
  have hbal := f.balance_eq .src
  simp only [sum_forestNode, forestCostNetwork] at hbal
  have hz_in : ∀ u : ForestNode m n, f u .src = 0 := fun u => by
    cases u <;> exact forestFlow_zero_of_cap_zero f rfl
  have hz_t : f .src .snk = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz_r : ∀ j : Fin n, f .src (.right j) = 0 := fun j => forestFlow_zero_of_cap_zero f rfl
  simp only [hz_in, hz_t, hz_r, Nat.cast_zero, Finset.sum_const_zero, add_zero, zero_add,
    sub_zero] at hbal
  have hth : f .src .theta ≤ if m < n then n - m else 0 := f.le_cap .src .theta
  have hle : ∀ k : Fin m, f .src (.left k) ≤ 1 := fun k => f.le_cap .src (.left k)
  have hsum_le : (∑ k : Fin m, f .src (.left k)) ≤ m := by
    calc (∑ k : Fin m, f .src (.left k))
        ≤ ∑ _ : Fin m, (1 : ℕ) := Finset.sum_le_sum fun k _ => hle k
      _ = m := by simp
  have hsum_eq_int : ((f .src .theta + ∑ k : Fin m, f .src (.left k) : ℕ) : ℤ) = (max m n : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_sum] using hbal
  have hsum_nat : f .src .theta + ∑ k : Fin m, f .src (.left k) = max m n := by omega
  have hsum_eq : (∑ k : Fin m, f .src (.left k)) = ∑ _ : Fin m, (1 : ℕ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    split_ifs at hth <;> omega
  exact (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum_eq i (Finset.mem_univ i)

theorem forestFlow_src_theta {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) : f .src .theta = if m < n then n - m else 0 := by
  have hbal := f.balance_eq .src
  simp only [sum_forestNode, forestCostNetwork] at hbal
  have hz_in : ∀ u : ForestNode m n, f u .src = 0 := fun u => by
    cases u <;> exact forestFlow_zero_of_cap_zero f rfl
  have hz_t : f .src .snk = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz_r : ∀ j : Fin n, f .src (.right j) = 0 := fun j => forestFlow_zero_of_cap_zero f rfl
  have hL : ∀ i : Fin m, f .src (.left i) = 1 := forestFlow_src_left f
  simp only [hz_in, hz_t, hz_r, hL, Nat.cast_zero, Nat.cast_one, Finset.sum_const_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, add_zero,
    zero_add, sub_zero] at hbal
  split_ifs <;> omega

theorem forestFlow_right_snk {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) (j : Fin n) : f (.right j) .snk = 1 := by
  have hbal := f.balance_eq .snk
  simp only [sum_forestNode, forestCostNetwork] at hbal
  have hz_out : ∀ w : ForestNode m n, f .snk w = 0 := fun w => by
    cases w <;> exact forestFlow_zero_of_cap_zero f rfl
  have hz_s : f .src .snk = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz_l : ∀ i : Fin m, f (.left i) .snk = 0 := fun i => forestFlow_zero_of_cap_zero f rfl
  simp only [hz_out, hz_s, hz_l, Nat.cast_zero, Finset.sum_const_zero, add_zero, zero_add,
    zero_sub] at hbal
  have hth : f .theta .snk ≤ if n < m then m - n else 0 := f.le_cap .theta .snk
  have hle : ∀ k : Fin n, f (.right k) .snk ≤ 1 := fun k => f.le_cap (.right k) .snk
  have hsum_le : (∑ k : Fin n, f (.right k) .snk) ≤ n := by
    calc (∑ k : Fin n, f (.right k) .snk)
        ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum fun k _ => hle k
      _ = n := by simp
  have hsum_eq_int : -((f .theta .snk + ∑ k : Fin n, f (.right k) .snk : ℕ) : ℤ) =
      -(max m n : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_sum] using hbal
  have hsum_nat : f .theta .snk + ∑ k : Fin n, f (.right k) .snk = max m n := by omega
  have hsum_eq : (∑ k : Fin n, f (.right k) .snk) = ∑ _ : Fin n, (1 : ℕ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    split_ifs at hth <;> omega
  exact (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum_eq j (Finset.mem_univ j)

theorem forestFlow_theta_snk {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) : f .theta .snk = if n < m then m - n else 0 := by
  have hbal := f.balance_eq .snk
  simp only [sum_forestNode, forestCostNetwork] at hbal
  have hz_out : ∀ w : ForestNode m n, f .snk w = 0 := fun w => by
    cases w <;> exact forestFlow_zero_of_cap_zero f rfl
  have hz_s : f .src .snk = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz_l : ∀ i : Fin m, f (.left i) .snk = 0 := fun i => forestFlow_zero_of_cap_zero f rfl
  have hR : ∀ j : Fin n, f (.right j) .snk = 1 := forestFlow_right_snk f
  simp only [hz_out, hz_s, hz_l, hR, Nat.cast_zero, Nat.cast_one, Finset.sum_const_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, add_zero,
    zero_add, zero_sub] at hbal
  split_ifs <;> omega

theorem forestFlow_left_sum {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) (i : Fin m) :
    (∑ j : Fin n, f (.left i) (.right j)) + f (.left i) .theta = 1 := by
  have hbal := f.balance_eq (.left i)
  simp only [sum_forestNode, forestCostNetwork] at hbal
  have hz1 : f (.left i) .src = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz2 : f (.left i) .snk = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz3 : ∀ k : Fin m, f (.left i) (.left k) = 0 := fun _ => forestFlow_zero_of_cap_zero f rfl
  have hz4 : f .snk (.left i) = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz5 : f .theta (.left i) = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz6 : ∀ k : Fin m, f (.left k) (.left i) = 0 := fun _ => forestFlow_zero_of_cap_zero f rfl
  have hz7 : ∀ j : Fin n, f (.right j) (.left i) = 0 := fun _ => forestFlow_zero_of_cap_zero f rfl
  have hsrc : f .src (.left i) = 1 := forestFlow_src_left f i
  simp only [hz1, hz2, hz3, hz4, hz5, hz6, hz7, hsrc, Nat.cast_zero, Nat.cast_one,
    Finset.sum_const_zero, add_zero, zero_add] at hbal
  have : ((f (.left i) .theta + ∑ j : Fin n, f (.left i) (.right j) : ℕ) : ℤ) = 1 := by
    simpa [Nat.cast_add, Nat.cast_sum] using sub_eq_zero.mp hbal
  omega

theorem forestFlow_right_sum {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) (j : Fin n) :
    (∑ i : Fin m, f (.left i) (.right j)) + f .theta (.right j) = 1 := by
  have hbal := f.balance_eq (.right j)
  simp only [sum_forestNode, forestCostNetwork] at hbal
  have hz1 : f (.right j) .src = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz2 : f (.right j) .theta = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz3 : ∀ i : Fin m, f (.right j) (.left i) = 0 := fun _ => forestFlow_zero_of_cap_zero f rfl
  have hz4 : ∀ k : Fin n, f (.right j) (.right k) = 0 := fun _ => forestFlow_zero_of_cap_zero f rfl
  have hz5 : f .src (.right j) = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz6 : f .snk (.right j) = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz7 : ∀ k : Fin n, f (.right k) (.right j) = 0 := fun _ => forestFlow_zero_of_cap_zero f rfl
  have hsnk : f (.right j) .snk = 1 := forestFlow_right_snk f j
  simp only [hz1, hz2, hz3, hz4, hz5, hz6, hz7, hsnk, Nat.cast_zero, Nat.cast_one,
    Finset.sum_const_zero, add_zero, zero_add] at hbal
  have : ((f .theta (.right j) + ∑ i : Fin m, f (.left i) (.right j) : ℕ) : ℤ) = 1 := by
    simpa [Nat.cast_add, Nat.cast_sum] using (sub_eq_zero.mp hbal).symm
  omega

theorem forestFlow_theta_balance {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) :
    (∑ i : Fin m, f (.left i) .theta) = (if n < m then m - n else 0) ∧
    (∑ j : Fin n, f .theta (.right j)) = (if m < n then n - m else 0) := by
  have hbal := f.balance_eq .theta
  simp only [sum_forestNode, forestCostNetwork] at hbal
  have hz1 : f .theta .src = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz2 : f .theta .theta = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz3 : ∀ i : Fin m, f .theta (.left i) = 0 := fun _ => forestFlow_zero_of_cap_zero f rfl
  have hz4 : f .snk .theta = 0 := forestFlow_zero_of_cap_zero f rfl
  have hz5 : ∀ j : Fin n, f (.right j) .theta = 0 := fun _ => forestFlow_zero_of_cap_zero f rfl
  have hst := forestFlow_src_theta f
  have hts := forestFlow_theta_snk f
  simp only [hz1, hz2, hz3, hz4, hz5, hst, hts, Nat.cast_zero, Finset.sum_const_zero, add_zero,
    zero_add] at hbal
  by_cases hlt : n < m
  · have hR0 : ∀ j : Fin n, f .theta (.right j) = 0 :=
      forestFlow_theta_right_zero_of_le f (by omega)
    simp only [hlt, ↓reduceIte, show ¬ m < n by omega, hR0, Nat.cast_zero, Finset.sum_const_zero,
      add_zero, zero_add] at hbal ⊢
    have : ((∑ i : Fin m, f (.left i) .theta : ℕ) : ℤ) = ((m - n : ℕ) : ℤ) := by
      simpa [Nat.cast_sum] using (sub_eq_zero.mp hbal).symm
    exact ⟨by omega, by simp⟩
  · have hL0 : ∀ i : Fin m, f (.left i) .theta = 0 :=
      forestFlow_left_theta_zero_of_le f (by omega)
    simp only [hlt, ↓reduceIte, hL0, Nat.cast_zero, Finset.sum_const_zero, add_zero,
      zero_add] at hbal ⊢
    have : ((∑ j : Fin n, f .theta (.right j) : ℕ) : ℤ) =
        ((if m < n then n - m else 0 : ℕ) : ℤ) := by
      simpa [Nat.cast_sum] using sub_eq_zero.mp hbal
    exact ⟨by simp, by omega⟩

/-- Explicit total-cost formula for any feasible flow on `forestCostNetwork`. -/
theorem forestFlow_totalCost_eq {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) :
    f.totalCost =
      (∑ i : Fin m, ∑ j : Fin n, (f (.left i) (.right j) : ℤ) * (d i j : ℤ)) +
      (∑ i : Fin m, (f (.left i) .theta : ℤ) * (wL i : ℤ)) +
      (∑ j : Fin n, (f .theta (.right j) : ℤ) * (wR j : ℤ)) := by
  unfold CostNetwork.Flow.totalCost
  simp only [sum_forestNode, forestCostNetwork, nsmul_eq_mul, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, Finset.sum_add_distrib]
  ring

/-! ### 3. Exact Equivalence Between MCF Flows and Forest Mappings (`main.tex:311-340`) -/

/-- Extract the underlying valid `ForestMapping m n` from any feasible flow on `forestCostNetwork`.
-/
@[expose] def toForestMapping {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) : ForestMapping m n where
  pairs := Finset.univ.filter fun p : Fin m × Fin n => f (.left p.1) (.right p.2) = 1
  one_to_one := by
    rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    constructor
    · intro hi; dsimp only at hi; subst hi
      by_contra hne
      have hsum := forestFlow_left_sum f i₁
      have h2le : f (.left i₁) (.right j₁) + f (.left i₁) (.right j₂) ≤
          ∑ j : Fin n, f (.left i₁) (.right j) := by
        have hs := Finset.sum_le_sum_of_subset (f := fun j => f (.left i₁) (.right j))
          (Finset.subset_univ ({j₁, j₂} : Finset (Fin n)))
        rwa [Finset.sum_pair hne] at hs
      omega
    · intro hj; dsimp only at hj; subst hj
      by_contra hne
      have hsum := forestFlow_right_sum f j₁
      have h2le : f (.left i₁) (.right j₁) + f (.left i₂) (.right j₁) ≤
          ∑ i : Fin m, f (.left i) (.right j₁) := by
        have hs := Finset.sum_le_sum_of_subset (f := fun i => f (.left i) (.right j₁))
          (Finset.subset_univ ({i₁, i₂} : Finset (Fin m)))
        rwa [Finset.sum_pair hne] at hs
      omega

theorem forestFlow_unmatchedLeft_iff {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ}
    {wR : Fin n → ℕ} (f : (forestCostNetwork d wL wR).Flow) (i : Fin m) :
    i ∈ (toForestMapping f).unmatchedLeft ↔ f (.left i) .theta = 1 := by
  have hsum := forestFlow_left_sum f i
  have hcap : ∀ j : Fin n, f (.left i) (.right j) ≤ 1 := forestFlow_le_one_left_right f i
  rw [ForestMapping.mem_unmatchedLeft_iff]
  simp only [toForestMapping, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h0 : ∑ j : Fin n, f (.left i) (.right j) = 0 :=
      Finset.sum_eq_zero fun j _ => by have := hcap j; have := h j; omega
    omega
  · intro h j hj
    have hge : f (.left i) (.right j) ≤ ∑ k : Fin n, f (.left i) (.right k) :=
      Finset.single_le_sum (f := fun k => f (.left i) (.right k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

theorem forestFlow_unmatchedRight_iff {m n : ℕ} {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ}
    {wR : Fin n → ℕ} (f : (forestCostNetwork d wL wR).Flow) (j : Fin n) :
    j ∈ (toForestMapping f).unmatchedRight ↔ f .theta (.right j) = 1 := by
  have hsum := forestFlow_right_sum f j
  have hcap : ∀ i : Fin m, f (.left i) (.right j) ≤ 1 := fun i => forestFlow_le_one_left_right f i j
  rw [ForestMapping.mem_unmatchedRight_iff]
  simp only [toForestMapping, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h0 : ∑ i : Fin m, f (.left i) (.right j) = 0 :=
      Finset.sum_eq_zero fun i _ => by have := hcap i; have := h i; omega
    omega
  · intro h i hi
    have hge : f (.left i) (.right j) ≤ ∑ k : Fin m, f (.left k) (.right j) :=
      Finset.single_le_sum (f := fun k => f (.left k) (.right j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Any feasible flow on `forestCostNetwork` has exact cost equal to the `ForestMapping.cost` of
`toForestMapping f`. -/
theorem totalCost_eq_toForestMapping_cost {m n : ℕ} {d : Fin m → Fin n → ℕ}
    {wL : Fin m → ℕ} {wR : Fin n → ℕ} (f : (forestCostNetwork d wL wR).Flow) :
    f.totalCost = ((toForestMapping f).cost d wL wR : ℤ) := by
  rw [forestFlow_totalCost_eq]
  have hP : (∑ i : Fin m, ∑ j : Fin n, (f (.left i) (.right j) : ℤ) * (d i j : ℤ)) =
      ((∑ p ∈ (toForestMapping f).pairs, d p.1 p.2 : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Fintype.sum_prod_type']
    simp only [toForestMapping]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hle := forestFlow_le_one_left_right f p.1 p.2
    by_cases h1 : f (.left p.1) (.right p.2) = 1
    · simp [h1]
    · have h0 : f (.left p.1) (.right p.2) = 0 := by omega
      simp [h0]
  have hL : (∑ i : Fin m, (f (.left i) .theta : ℤ) * (wL i : ℤ)) =
      ((∑ i ∈ (toForestMapping f).unmatchedLeft, wL i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    have hfilt : (toForestMapping f).unmatchedLeft =
        Finset.univ.filter fun i : Fin m => f (.left i) .theta = 1 := by
      ext i; simp [forestFlow_unmatchedLeft_iff]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle := forestFlow_left_theta_le f i
    have hle1 : f (.left i) .theta ≤ 1 := by
      by_cases hnm : n < m <;> simp only [hnm, ↓reduceIte] at hle <;> omega
    by_cases h1 : f (.left i) .theta = 1
    · simp [h1]
    · have h0 : f (.left i) .theta = 0 := by omega
      simp [h0]
  have hR : (∑ j : Fin n, (f .theta (.right j) : ℤ) * (wR j : ℤ)) =
      ((∑ j ∈ (toForestMapping f).unmatchedRight, wR j : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    have hfilt : (toForestMapping f).unmatchedRight =
        Finset.univ.filter fun j : Fin n => f .theta (.right j) = 1 := by
      ext j; simp [forestFlow_unmatchedRight_iff]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle := forestFlow_theta_right_le f j
    have hle1 : f .theta (.right j) ≤ 1 := by
      by_cases hmn : m < n <;> simp only [hmn, ↓reduceIte] at hle <;> omega
    by_cases h1 : f .theta (.right j) = 1
    · simp [h1]
    · have h0 : f .theta (.right j) = 0 := by omega
      simp [h0]
  rw [hP, hL, hR]
  simp only [ForestMapping.cost_eq, Nat.cast_add]

theorem mem_toForestMapping_pairs_iff {m n : ℕ} {d : Fin m → Fin n → ℕ}
    {wL : Fin m → ℕ} {wR : Fin n → ℕ} (f : (forestCostNetwork d wL wR).Flow)
    (i : Fin m) (j : Fin n) :
    (i, j) ∈ (toForestMapping f).pairs ↔ f (.left i) (.right j) = 1 := by
  simp [toForestMapping]

/-- Construct a feasible flow on `forestCostNetwork` from any maximum-cardinality forest mapping
(`M.pairs.card = min m n`). -/
@[expose] def ofForestMapping {m n : ℕ} (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ) (wR : Fin n → ℕ)
    (M : ForestMapping m n) (hcard : M.pairs.card = min m n) :
    (forestCostNetwork d wL wR).Flow where
  toFun u v :=
    match u, v with
    | .src, .left _ => 1
    | .src, .theta => if m < n then n - m else 0
    | .left i, .right j => if (i, j) ∈ M.pairs then 1 else 0
    | .left i, .theta => if i ∈ M.unmatchedLeft then 1 else 0
    | .theta, .right j => if j ∈ M.unmatchedRight then 1 else 0
    | .right _, .snk => 1
    | .theta, .snk => if n < m then m - n else 0
    | _, _ => 0
  le_cap u v := by
    have hLcard := M.card_pairs_add_unmatchedLeft
    have hRcard := M.card_pairs_add_unmatchedRight
    cases u with
    | src =>
      cases v <;> simp only [forestCostNetwork] <;> exact le_rfl
    | snk =>
      cases v <;> simp only [forestCostNetwork] <;> exact le_rfl
    | left i =>
      cases v with
      | right j =>
        simp only [forestCostNetwork]; split_ifs <;> omega
      | theta =>
        simp only [forestCostNetwork]
        by_cases hi : i ∈ M.unmatchedLeft
        · simp only [hi, ↓reduceIte]
          by_cases hnm : n < m
          · simp [hnm]
          · have h0 : M.unmatchedLeft.card = 0 := by omega
            have hempty := Finset.card_eq_zero.mp h0
            rw [hempty] at hi; simp at hi
        · simp [hi]
      | _ => simp only [forestCostNetwork]; exact le_rfl
    | right j =>
      cases v <;> simp only [forestCostNetwork] <;> exact le_rfl
    | theta =>
      cases v with
      | right j =>
        simp only [forestCostNetwork]
        by_cases hj : j ∈ M.unmatchedRight
        · simp only [hj, ↓reduceIte]
          by_cases hmn : m < n
          · simp [hmn]
          · have h0 : M.unmatchedRight.card = 0 := by omega
            have hempty := Finset.card_eq_zero.mp h0
            rw [hempty] at hj; simp at hj
        · simp [hj]
      | snk => simp only [forestCostNetwork]; exact le_rfl
      | _ => simp only [forestCostNetwork]; exact le_rfl
  balance_eq v := by
    have hLcard := M.card_pairs_add_unmatchedLeft
    have hRcard := M.card_pairs_add_unmatchedRight
    cases v with
    | src =>
      simp only [sum_forestNode, forestCostNetwork, Nat.cast_zero, Nat.cast_one,
        Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, add_zero, zero_add, sub_zero]
      split_ifs <;> omega
    | snk =>
      simp only [sum_forestNode, forestCostNetwork, Nat.cast_zero, Nat.cast_one,
        Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, add_zero, zero_add, zero_sub]
      split_ifs <;> omega
    | left i =>
      simp only [sum_forestNode, forestCostNetwork, Nat.cast_zero, Nat.cast_one,
        Finset.sum_const_zero, add_zero, zero_add]
      by_cases hi : i ∈ M.unmatchedLeft
      · have h0 : ∑ j : Fin n, ((if (i, j) ∈ M.pairs then 1 else 0 : ℕ) : ℤ) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            simp [(M.mem_unmatchedLeft_iff i).mp hi j]
        rw [h0]; simp [hi]
      · rw [ForestMapping.mem_unmatchedLeft_iff] at hi
        push Not at hi
        obtain ⟨j₀, hj₀⟩ := hi
        have h1 : ∑ j : Fin n, ((if (i, j) ∈ M.pairs then 1 else 0 : ℕ) : ℤ) = 1 := by
          rw [Finset.sum_eq_single j₀]
          · simp [hj₀]
          · intro j _ hne
            have hnot : (i, j) ∉ M.pairs := fun hmem =>
              hne ((M.one_to_one (i, j) hmem (i, j₀) hj₀).mp rfl)
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        have hnoti : i ∉ M.unmatchedLeft := fun h => (M.mem_unmatchedLeft_iff i).mp h j₀ hj₀
        rw [h1]; simp [hnoti]
    | right j =>
      simp only [sum_forestNode, forestCostNetwork, Nat.cast_zero, Nat.cast_one,
        Finset.sum_const_zero, add_zero, zero_add]
      by_cases hj : j ∈ M.unmatchedRight
      · have h0 : ∑ i : Fin m, ((if (i, j) ∈ M.pairs then 1 else 0 : ℕ) : ℤ) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            simp [(M.mem_unmatchedRight_iff j).mp hj i]
        rw [h0]; simp [hj]
      · rw [ForestMapping.mem_unmatchedRight_iff] at hj
        push Not at hj
        obtain ⟨i₀, hi₀⟩ := hj
        have h1 : ∑ i : Fin m, ((if (i, j) ∈ M.pairs then 1 else 0 : ℕ) : ℤ) = 1 := by
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro i _ hne
            have hnot : (i, j) ∉ M.pairs := fun hmem =>
              hne ((M.one_to_one (i, j) hmem (i₀, j) hi₀).mpr rfl)
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have hnotj : j ∉ M.unmatchedRight := fun h => (M.mem_unmatchedRight_iff j).mp h i₀ hi₀
        rw [h1]; simp [hnotj]
    | theta =>
      simp only [sum_forestNode, forestCostNetwork, Nat.cast_zero, Finset.sum_const_zero,
        add_zero, zero_add]
      have hsumL : ∑ i : Fin m, ((if i ∈ M.unmatchedLeft then 1 else 0 : ℕ) : ℤ) =
          (M.unmatchedLeft.card : ℤ) := by
        simp
      have hsumR : ∑ j : Fin n, ((if j ∈ M.unmatchedRight then 1 else 0 : ℕ) : ℤ) =
          (M.unmatchedRight.card : ℤ) := by
        simp
      rw [hsumL, hsumR]
      split_ifs <;> omega

theorem totalCost_ofForestMapping {m n : ℕ} (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ)
    (wR : Fin n → ℕ) (M : ForestMapping m n) (hcard : M.pairs.card = min m n) :
    (ofForestMapping d wL wR M hcard).totalCost = (M.cost d wL wR : ℤ) := by
  rw [totalCost_eq_toForestMapping_cost]
  congr 1
  have hEq : toForestMapping (ofForestMapping d wL wR M hcard) = M := by
    ext ⟨i, j⟩
    simp [toForestMapping, ofForestMapping]
  rw [hEq]

/-- **Exact MCF–Forest Mapping Equivalence** (`main.tex:311-340`): whenever `d i j ≤ wL i + wR j`
for all `(i, j)`, a feasible flow `f` on `forestCostNetwork d wL wR` has minimum cost if and only
if `f.totalCost = (minForestMappingCost d wL wR : ℤ)`. -/
theorem isMinCost_iff_totalCost_eq_minForestMappingCost {m n : ℕ}
    {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (hle : ∀ i j, d i j ≤ wL i + wR j) (f : (forestCostNetwork d wL wR).Flow) :
    f.IsMinCost ↔ f.totalCost = (minForestMappingCost d wL wR : ℤ) := by
  have hge : ∀ g : (forestCostNetwork d wL wR).Flow,
      (minForestMappingCost d wL wR : ℤ) ≤ g.totalCost := fun g => by
    rw [totalCost_eq_toForestMapping_cost]
    exact Int.ofNat_le.mpr (minForestMappingCost_le d wL wR (toForestMapping g))
  obtain ⟨M₀, hM₀⟩ := exists_minForestMapping d wL wR
  obtain ⟨M₁, hcard₁, hle₁⟩ := ForestMapping.exists_maxCard_le_cost d wL wR hle M₀
  have hopt₁ : M₁.cost d wL wR = minForestMappingCost d wL wR :=
    le_antisymm (hle₁.trans (le_of_eq hM₀)) (minForestMappingCost_le d wL wR M₁)
  let f₁ := ofForestMapping d wL wR M₁ hcard₁
  have hf₁ : f₁.totalCost = (minForestMappingCost d wL wR : ℤ) := by
    rw [totalCost_ofForestMapping, hopt₁]
  constructor
  · intro hmin
    exact le_antisymm (hf₁ ▸ hmin f₁) (hge f)
  · intro heq g
    rw [heq]; exact hge g

/-- **Flow-Cost Parity Invariant**: whenever `d i j % 2 = (wL i + wR j) % 2` for all `(i, j)`
(as holds for CUTED distances on subtrees), EVERY feasible flow on `forestCostNetwork` has the
same total-cost parity `∑ wL + ∑ wR (mod 2)`. -/
theorem forestFlow_totalCost_mod_two {m n : ℕ}
    {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    (hpar : ∀ i j, d i j % 2 = (wL i + wR j) % 2)
    (f : (forestCostNetwork d wL wR).Flow) :
    f.totalCost % 2 = (((∑ i : Fin m, wL i) + (∑ j : Fin n, wR j) : ℕ) : ℤ) % 2 := by
  rw [totalCost_eq_toForestMapping_cost]
  set M := toForestMapping f
  have hsum_mod : ∀ (s : Finset (Fin m × Fin n)) (a b : Fin m × Fin n → ℕ),
      (∀ x ∈ s, a x % 2 = b x % 2) → (∑ x ∈ s, a x) % 2 = (∑ x ∈ s, b x) % 2 := by
    intro s a b hab
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have h1 := hab x (Finset.mem_insert_self x t)
      have h2 := ih fun y hy => hab y (Finset.mem_insert_of_mem hy)
      omega
  have hp_mod : (∑ p ∈ M.pairs, d p.1 p.2) % 2 = (∑ p ∈ M.pairs, (wL p.1 + wR p.2)) % 2 :=
    hsum_mod M.pairs (fun p : Fin m × Fin n => d p.1 p.2)
      (fun p : Fin m × Fin n => wL p.1 + wR p.2) fun p _ => hpar p.1 p.2
  have hpartL := M.sum_matched_add_unmatchedLeft wL
  have hpartR := M.sum_matched_add_unmatchedRight wR
  have hnat : M.cost d wL wR % 2 = ((∑ i : Fin m, wL i) + (∑ j : Fin n, wR j)) % 2 := by
    simp only [ForestMapping.cost_eq]
    rw [Finset.sum_add_distrib] at hp_mod
    omega
  exact_mod_cast hnat

theorem ofForestMapping_left_right {m n : ℕ} (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ)
    (wR : Fin n → ℕ) (M : ForestMapping m n) (hcard : M.pairs.card = min m n)
    (i : Fin m) (j : Fin n) :
    ofForestMapping d wL wR M hcard (.left i) (.right j) = if (i, j) ∈ M.pairs then 1 else 0 :=
  rfl

/-! ### 4. Problem A: Single-Column Cost Perturbation and 1-Step Cycle Cancellation -/

/-- Reinterpret a feasible flow on a forest network whose arc costs changed without changing
capacities or balances (Problem A, `main.tex:457-458`). -/
@[expose] def castFlow {m n : ℕ}
    {d d' : Fin m → Fin n → ℕ} {wL wL' : Fin m → ℕ} {wR wR' : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) : (forestCostNetwork d' wL' wR').Flow where
  toFun := f.toFun
  le_cap := f.le_cap
  balance_eq := f.balance_eq

@[simp] theorem castFlow_apply {m n : ℕ}
    {d d' : Fin m → Fin n → ℕ} {wL wL' : Fin m → ℕ} {wR wR' : Fin n → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) (u v : ForestNode m n) :
    (castFlow (d' := d') (wL' := wL') (wR' := wR') f) u v = f u v := rfl

/-- Exact cost change when only column `j₀` (edges `(left i, right j₀)` and `(theta, right j₀)`)
changes cost. -/
theorem totalCost_castFlow_sub_single_col {m n : ℕ}
    {d d' : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR wR' : Fin n → ℕ}
    (j₀ : Fin n) (hd_other : ∀ i j, j ≠ j₀ → d' i j = d i j)
    (hwR_other : ∀ j, j ≠ j₀ → wR' j = wR j)
    (f : (forestCostNetwork d wL wR).Flow) :
    (castFlow (d' := d') (wL' := wL) (wR' := wR') f).totalCost - f.totalCost =
      (∑ i : Fin m, (f (.left i) (.right j₀) : ℤ) * ((d' i j₀ : ℤ) - (d i j₀ : ℤ))) +
      (f .theta (.right j₀) : ℤ) * ((wR' j₀ : ℤ) - (wR j₀ : ℤ)) := by
  rw [forestFlow_totalCost_eq, forestFlow_totalCost_eq]
  simp only [castFlow_apply]
  have h1 : (∑ i : Fin m, ∑ j : Fin n, (f (.left i) (.right j) : ℤ) * (d' i j : ℤ)) -
      (∑ i : Fin m, ∑ j : Fin n, (f (.left i) (.right j) : ℤ) * (d i j : ℤ)) =
      ∑ i : Fin m, (f (.left i) (.right j₀) : ℤ) * ((d' i j₀ : ℤ) - (d i j₀ : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
    · ring
    · intro j _ hne; rw [hd_other i j hne]; ring
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have h2 : (∑ j : Fin n, (f .theta (.right j) : ℤ) * (wR' j : ℤ)) -
      (∑ j : Fin n, (f .theta (.right j) : ℤ) * (wR j : ℤ)) =
      (f .theta (.right j₀) : ℤ) * ((wR' j₀ : ℤ) - (wR j₀ : ℤ)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
    · ring
    · intro j _ hne; rw [hwR_other j hne]; ring
    · intro h; exact absurd (Finset.mem_univ j₀) h
  linarith

/-- Under a `±1` single-column cost perturbation, EVERY feasible flow changes cost by either `-1`
or `+1` (`main.tex:513`). -/
theorem totalCost_castFlow_step_pm_one {m n : ℕ}
    {d d' : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR wR' : Fin n → ℕ}
    (j₀ : Fin n) (hd_other : ∀ i j, j ≠ j₀ → d' i j = d i j)
    (hwR_other : ∀ j, j ≠ j₀ → wR' j = wR j)
    (hd_pm : ∀ i, (d' i j₀ : ℤ) - (d i j₀ : ℤ) = 1 ∨ (d' i j₀ : ℤ) - (d i j₀ : ℤ) = -1)
    (hwR_pm : (wR' j₀ : ℤ) - (wR j₀ : ℤ) = 1 ∨ (wR' j₀ : ℤ) - (wR j₀ : ℤ) = -1)
    (f : (forestCostNetwork d wL wR).Flow) :
    (castFlow (d' := d') (wL' := wL) (wR' := wR') f).totalCost - f.totalCost = 1 ∨
    (castFlow (d' := d') (wL' := wL) (wR' := wR') f).totalCost - f.totalCost = -1 := by
  rw [totalCost_castFlow_sub_single_col j₀ hd_other hwR_other]
  have hsum := forestFlow_right_sum f j₀
  by_cases hth : f .theta (.right j₀) = 1
  · have h0 : ∀ i : Fin m, f (.left i) (.right j₀) = 0 := fun i => by
      have hle : f (.left i) (.right j₀) ≤ ∑ k : Fin m, f (.left k) (.right j₀) :=
        Finset.single_le_sum (f := fun k => f (.left k) (.right j₀))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    simp [hth, h0, hwR_pm]
  · have hth_le : f .theta (.right j₀) ≤ 1 := by
      have h := forestFlow_theta_right_le f j₀
      by_cases hmn : m < n <;> simp only [hmn, ↓reduceIte] at h <;> omega
    have hth0 : f .theta (.right j₀) = 0 := by omega
    have hsum1 : ∑ i : Fin m, f (.left i) (.right j₀) = 1 := by omega
    have hpos : ∃ i₀ : Fin m, f (.left i₀) (.right j₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ i : Fin m, f (.left i) (.right j₀) = 0 := Finset.sum_eq_zero fun i _ => hall i
      omega
    obtain ⟨i₀, hi₀⟩ := hpos
    have hi₀_le : f (.left i₀) (.right j₀) ≤ 1 := forestFlow_le_one_left_right f i₀ j₀
    have hi₀_eq : f (.left i₀) (.right j₀) = 1 := by omega
    have hother : ∀ i : Fin m, i ≠ i₀ → f (.left i) (.right j₀) = 0 := fun i hne => by
      have h2le : f (.left i) (.right j₀) + f (.left i₀) (.right j₀) ≤
          ∑ k : Fin m, f (.left k) (.right j₀) := by
        have hs := Finset.sum_le_sum_of_subset (f := fun k => f (.left k) (.right j₀))
          (Finset.subset_univ ({i, i₀} : Finset (Fin m)))
        rwa [Finset.sum_pair hne] at hs
      omega
    rw [Finset.sum_eq_single i₀]
    · simp [hth0, hi₀_eq, hd_pm i₀]
    · intro i _ hne; simp [hother i hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-- **Problem A Cost-Gap Bound**: transporting an optimal flow `f` across a `±1` single-column
perturbation yields a feasible flow within cost `2` of optimal (`main.tex:515-532`). -/
theorem problemA_cost_gap_le_two {m n : ℕ}
    {d d' : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR wR' : Fin n → ℕ}
    (j₀ : Fin n) (hd_other : ∀ i j, j ≠ j₀ → d' i j = d i j)
    (hwR_other : ∀ j, j ≠ j₀ → wR' j = wR j)
    (hd_pm : ∀ i, (d' i j₀ : ℤ) - (d i j₀ : ℤ) = 1 ∨ (d' i j₀ : ℤ) - (d i j₀ : ℤ) = -1)
    (hwR_pm : (wR' j₀ : ℤ) - (wR j₀ : ℤ) = 1 ∨ (wR' j₀ : ℤ) - (wR j₀ : ℤ) = -1)
    {f : (forestCostNetwork d wL wR).Flow} (hf : f.IsMinCost)
    (g : (forestCostNetwork d' wL wR').Flow) :
    (castFlow (d' := d') (wL' := wL) (wR' := wR') f).totalCost ≤ g.totalCost + 2 := by
  have h1 := totalCost_castFlow_step_pm_one j₀ hd_other hwR_other hd_pm hwR_pm f
  let g0 : (forestCostNetwork d wL wR).Flow := castFlow g
  have h2 := totalCost_castFlow_step_pm_one j₀ hd_other hwR_other hd_pm hwR_pm g0
  have hg : castFlow (d' := d') (wL' := wL) (wR' := wR') g0 = g := by ext u v; rfl
  rw [hg] at h2
  have hmin := hf g0
  omega

/-- **Problem A, Case 1a / Case 2a** (`main.tex:517, 523`): if `f` is optimal at step `h` and its
saturated incoming arc at `j₀` decreases in cost by `1`, then `f` remains optimal at step `h+1`. -/
theorem problemA_case_dec {m n : ℕ}
    {d d' : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR wR' : Fin n → ℕ}
    (j₀ : Fin n) (hd_other : ∀ i j, j ≠ j₀ → d' i j = d i j)
    (hwR_other : ∀ j, j ≠ j₀ → wR' j = wR j)
    (hd_pm : ∀ i, (d' i j₀ : ℤ) - (d i j₀ : ℤ) = 1 ∨ (d' i j₀ : ℤ) - (d i j₀ : ℤ) = -1)
    (hwR_pm : (wR' j₀ : ℤ) - (wR j₀ : ℤ) = 1 ∨ (wR' j₀ : ℤ) - (wR j₀ : ℤ) = -1)
    {f : (forestCostNetwork d wL wR).Flow} (hf : f.IsMinCost)
    (hdec : (castFlow (d' := d') (wL' := wL) (wR' := wR') f).totalCost - f.totalCost = -1) :
    (castFlow (d' := d') (wL' := wL) (wR' := wR') f).IsMinCost := by
  intro g
  let g0 : (forestCostNetwork d wL wR).Flow := castFlow g
  have h2 := totalCost_castFlow_step_pm_one j₀ hd_other hwR_other hd_pm hwR_pm g0
  have hg : castFlow (d' := d') (wL' := wL) (wR' := wR') g0 = g := by ext u v; rfl
  rw [hg] at h2
  have hmin := hf g0
  omega

/-- **Problem A, Case 1b** (`main.tex:518`): if `f` is the UNIQUE minimal flow at step `h`
and costs preserve parity, then even when `f`'s incoming arc cost at `j₀` increments by `+1`,
`f` remains optimal at step `h+1` (because every non-optimal flow had cost `≥ f.totalCost + 2`). -/
theorem problemA_case1b {m n : ℕ}
    {d d' : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR wR' : Fin n → ℕ}
    (j₀ : Fin n) (hd_other : ∀ i j, j ≠ j₀ → d' i j = d i j)
    (hwR_other : ∀ j, j ≠ j₀ → wR' j = wR j)
    (hd_pm : ∀ i, (d' i j₀ : ℤ) - (d i j₀ : ℤ) = 1 ∨ (d' i j₀ : ℤ) - (d i j₀ : ℤ) = -1)
    (hwR_pm : (wR' j₀ : ℤ) - (wR j₀ : ℤ) = 1 ∨ (wR' j₀ : ℤ) - (wR j₀ : ℤ) = -1)
    (hpar : ∀ i j, d i j % 2 = (wL i + wR j) % 2)
    {f : (forestCostNetwork d wL wR).Flow}
    (huniq : ∀ g : (forestCostNetwork d wL wR).Flow, g ≠ f → f.totalCost < g.totalCost) :
    (castFlow (d' := d') (wL' := wL) (wR' := wR') f).IsMinCost := by
  intro g
  let g0 : (forestCostNetwork d wL wR).Flow := castFlow g
  have hg : castFlow (d' := d') (wL' := wL) (wR' := wR') g0 = g := by ext u v; rfl
  by_cases heq : g0 = f
  · subst heq; rw [hg]
  · have hlt := huniq g0 heq
    have hp1 := forestFlow_totalCost_mod_two hpar f
    have hp2 := forestFlow_totalCost_mod_two hpar g0
    have h1 := totalCost_castFlow_step_pm_one j₀ hd_other hwR_other hd_pm hwR_pm f
    have h2 := totalCost_castFlow_step_pm_one j₀ hd_other hwR_other hd_pm hwR_pm g0
    rw [hg] at h2
    omega

/-- **Problem A, Case 2b.i** (`main.tex:526`): if every optimal flow `f'` at step `h` has its
incoming arc cost at `j₀` incremented by `+1`, then `f` remains optimal at step `h+1`. -/
theorem problemA_case2bi {m n : ℕ}
    {d d' : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR wR' : Fin n → ℕ}
    (j₀ : Fin n) (hd_other : ∀ i j, j ≠ j₀ → d' i j = d i j)
    (hwR_other : ∀ j, j ≠ j₀ → wR' j = wR j)
    (hd_pm : ∀ i, (d' i j₀ : ℤ) - (d i j₀ : ℤ) = 1 ∨ (d' i j₀ : ℤ) - (d i j₀ : ℤ) = -1)
    (hwR_pm : (wR' j₀ : ℤ) - (wR j₀ : ℤ) = 1 ∨ (wR' j₀ : ℤ) - (wR j₀ : ℤ) = -1)
    (hpar : ∀ i j, d i j % 2 = (wL i + wR j) % 2)
    {f : (forestCostNetwork d wL wR).Flow} (hf : f.IsMinCost)
    (hall_inc : ∀ f' : (forestCostNetwork d wL wR).Flow, f'.IsMinCost →
      (castFlow (d' := d') (wL' := wL) (wR' := wR') f').totalCost - f'.totalCost = 1) :
    (castFlow (d' := d') (wL' := wL) (wR' := wR') f).IsMinCost := by
  intro g
  let g0 : (forestCostNetwork d wL wR).Flow := castFlow g
  have hg : castFlow (d' := d') (wL' := wL) (wR' := wR') g0 = g := by ext u v; rfl
  have hf_inc := hall_inc f hf
  by_cases hopt : g0.IsMinCost
  · have hg_inc := hall_inc g0 hopt
    rw [hg] at hg_inc
    have heq : g0.totalCost = f.totalCost := le_antisymm (hopt f) (hf g0)
    omega
  · have hlt : f.totalCost < g0.totalCost := by
      by_contra hle
      have hge := hf g0
      have heq : g0.totalCost = f.totalCost := by omega
      exact hopt (fun h => heq ▸ hf h)
    have hp1 := forestFlow_totalCost_mod_two hpar f
    have hp2 := forestFlow_totalCost_mod_two hpar g0
    have h2 := totalCost_castFlow_step_pm_one j₀ hd_other hwR_other hd_pm hwR_pm g0
    rw [hg] at h2
    omega

/-- **Problem A, Case 2b.ii** (`main.tex:527`): if `f` and `f'` are optimal at step `h`, `f`
increments by `+1`, and `f'` decrements by `-1`, then `f'` is optimal at step `h+1` with cost
`(castFlow f).totalCost - 2`. -/
theorem problemA_case2bii {m n : ℕ}
    {d d' : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR wR' : Fin n → ℕ}
    (j₀ : Fin n) (hd_other : ∀ i j, j ≠ j₀ → d' i j = d i j)
    (hwR_other : ∀ j, j ≠ j₀ → wR' j = wR j)
    (hd_pm : ∀ i, (d' i j₀ : ℤ) - (d i j₀ : ℤ) = 1 ∨ (d' i j₀ : ℤ) - (d i j₀ : ℤ) = -1)
    (hwR_pm : (wR' j₀ : ℤ) - (wR j₀ : ℤ) = 1 ∨ (wR' j₀ : ℤ) - (wR j₀ : ℤ) = -1)
    {f f' : (forestCostNetwork d wL wR).Flow} (hf : f.IsMinCost) (hf' : f'.IsMinCost)
    (hf_inc : (castFlow (d' := d') (wL' := wL) (wR' := wR') f).totalCost - f.totalCost = 1)
    (hf'_dec : (castFlow (d' := d') (wL' := wL) (wR' := wR') f').totalCost - f'.totalCost = -1) :
    (castFlow (d' := d') (wL' := wL) (wR' := wR') f').IsMinCost ∧
    (castFlow (d' := d') (wL' := wL) (wR' := wR') f').totalCost =
      (castFlow (d' := d') (wL' := wL) (wR' := wR') f).totalCost - 2 := by
  refine ⟨problemA_case_dec j₀ hd_other hwR_other hd_pm hwR_pm hf' hf'_dec, ?_⟩
  have heq : f'.totalCost = f.totalCost := le_antisymm (hf' f) (hf f')
  omega

/-- Executable Problem A solver: runs Bellman–Ford (`CostNetwork.findNegCycleOrPotential`) at most
once and cancels a single negative residual cycle if one exists. -/
@[expose] def solveProblemA {m n : ℕ}
    (N : CostNetwork (ForestNode m n) ℤ) (f : N.Flow) : N.Flow :=
  match h : N.findNegCycleOrPotential (forestNodeList m n) f with
  | Sum.inr _ => f
  | Sum.inl cyc =>
    have hcyc : f.IsResCycle cyc := by
      have hspec := N.findNegCycleOrPotential_spec (mem_forestNodeList m n) f
      rw [h] at hspec
      exact hspec.1
    f.cancelCycle cyc hcyc (f.cycleBottleneck cyc) (fun _ ha => f.cycleBottleneck_le ha)

/-- **Correctness of Single-Step Problem A Re-Optimization**: starting from an optimal flow `f` on
the step-`h` network, at most one negative-cycle cancellation (`solveProblemA`) produces an exact
minimum-cost flow on the step-`(h+1)` network. -/
theorem solveProblemA_isMinCost {m n : ℕ}
    {d d' : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR wR' : Fin n → ℕ}
    (j₀ : Fin n) (hd_other : ∀ i j, j ≠ j₀ → d' i j = d i j)
    (hwR_other : ∀ j, j ≠ j₀ → wR' j = wR j)
    (hd_pm : ∀ i, (d' i j₀ : ℤ) - (d i j₀ : ℤ) = 1 ∨ (d' i j₀ : ℤ) - (d i j₀ : ℤ) = -1)
    (hwR_pm : (wR' j₀ : ℤ) - (wR j₀ : ℤ) = 1 ∨ (wR' j₀ : ℤ) - (wR j₀ : ℤ) = -1)
    (hpar' : ∀ i j, d' i j % 2 = (wL i + wR' j) % 2)
    {f : (forestCostNetwork d wL wR).Flow} (hf : f.IsMinCost) :
    (solveProblemA (forestCostNetwork d' wL wR')
      (castFlow (d' := d') (wL' := wL) (wR' := wR') f)).IsMinCost := by
  let N' := forestCostNetwork d' wL wR'
  let f0 : N'.Flow := castFlow f
  change (solveProblemA N' f0).IsMinCost
  unfold solveProblemA
  have hspec := N'.findNegCycleOrPotential_spec (mem_forestNodeList m n) f0
  split
  · rename_i π hfind
    rw [hfind] at hspec
    exact CostNetwork.isMinCost_of_compSlackness hspec
  · rename_i cyc hfind
    rw [hfind] at hspec
    obtain ⟨hcyc, hneg⟩ := hspec
    have hδ_pos : 0 < f0.cycleBottleneck cyc :=
      f0.cycleBottleneck_pos (CostNetwork.Flow.isResCycle_ne_nil hcyc)
        (fun a ha => CostNetwork.Flow.pos_resCap_of_mem_isResCycle hcyc ha)
    have hlt := f0.totalCost_cancelCycle_lt hcyc hδ_pos (fun _ ha => f0.cycleBottleneck_le ha) hneg
    set f1 := f0.cancelCycle cyc hcyc (f0.cycleBottleneck cyc)
      (fun _ ha => f0.cycleBottleneck_le ha)
    have hp0 := forestFlow_totalCost_mod_two hpar' f0
    have hp1 := forestFlow_totalCost_mod_two hpar' f1
    intro g
    have hgap : f0.totalCost ≤ g.totalCost + 2 :=
      problemA_cost_gap_le_two j₀ hd_other hwR_other hd_pm hwR_pm hf g
    omega

/-- Tree-forest specialization of `solveProblemA_isMinCost`: when subtree `F₂ j₀` undergoes a single
elementary edit operation `OneStepEdit`, `solveProblemA` yields an exact optimal flow for
`zhangFM`. -/
theorem solveProblemA_trees_isMinCost {m n : ℕ}
    (F₁ : Fin m → OTree) (F₂ F₂' : Fin n → OTree) (j₀ : Fin n)
    (hother : ∀ j, j ≠ j₀ → F₂' j = F₂ j)
    (hstep : OneStepEdit (F₂ j₀).toUnordered (F₂' j₀).toUnordered)
    {f : (forestCostNetwork (fun i j => zhangDist (F₁ i) (F₂ j))
      (fun i => (F₁ i).size) (fun j => (F₂ j).size)).Flow}
    (hf : f.IsMinCost) :
    (solveProblemA
      (forestCostNetwork (fun i j => zhangDist (F₁ i) (F₂' j))
        (fun i => (F₁ i).size) (fun j => (F₂' j).size))
      (castFlow f)).IsMinCost := by
  have hd_other : ∀ i j, j ≠ j₀ → zhangDist (F₁ i) (F₂' j) = zhangDist (F₁ i) (F₂ j) :=
    fun i j hj => by rw [hother j hj]
  have hwR_other : ∀ j, j ≠ j₀ → (F₂' j).size = (F₂ j).size :=
    fun j hj => by rw [hother j hj]
  have hsz_diff : (F₂' j₀).size = (F₂ j₀).size + 1 ∨ (F₂' j₀).size + 1 = (F₂ j₀).size := by
    simpa [OTree.size_toUnordered] using oneStepEdit_size_diff hstep
  have hwR_pm : ((F₂' j₀).size : ℤ) - ((F₂ j₀).size : ℤ) = 1 ∨
      ((F₂' j₀).size : ℤ) - ((F₂ j₀).size : ℤ) = -1 := by omega
  have hd_pm : ∀ i, (zhangDist (F₁ i) (F₂' j₀) : ℤ) - (zhangDist (F₁ i) (F₂ j₀) : ℤ) = 1 ∨
      (zhangDist (F₁ i) (F₂' j₀) : ℤ) - (zhangDist (F₁ i) (F₂ j₀) : ℤ) = -1 := by
    intro i
    have hd1 : cutedDist (F₂ j₀).toUnordered (F₂' j₀).toUnordered = 1 :=
      cutedDist_eq_one_iff.mpr hstep
    have hd2 : cutedDist (F₂' j₀).toUnordered (F₂ j₀).toUnordered = 1 := by
      rw [cutedDist_symm]; exact hd1
    have ht1 := cutedDist_triangle (F₁ i).toUnordered (F₂ j₀).toUnordered (F₂' j₀).toUnordered
    have ht2 := cutedDist_triangle (F₁ i).toUnordered (F₂' j₀).toUnordered (F₂ j₀).toUnordered
    rw [← zhangDist_eq_cutedDist, ← zhangDist_eq_cutedDist, hd1] at ht1
    rw [← zhangDist_eq_cutedDist, ← zhangDist_eq_cutedDist, hd2] at ht2
    have hm1 := zhangDist_mod_two (F₁ i) (F₂ j₀)
    have hm2 := zhangDist_mod_two (F₁ i) (F₂' j₀)
    omega
  exact solveProblemA_isMinCost j₀ hd_other hwR_other hd_pm hwR_pm
    (fun i j => zhangDist_mod_two (F₁ i) (F₂' j)) hf

end Papers.arxiv_2308_10861
