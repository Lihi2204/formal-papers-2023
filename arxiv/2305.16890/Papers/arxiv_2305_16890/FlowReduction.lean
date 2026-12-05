module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16890.Defs
public import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bipartite Min-Cost Flow Reduction for Constrained and Balanced Clustering

This module formalizes the min-cost flow reductions used in **Theorem 1** (`thm:meta`,
`main.tex:344-354`), **Theorem 8** (`thm:applicationbalanced`, `main.tex:485-507, 610-697`), and
**Algorithm 1** (`algo:cluster`, `main.tex:635-646`), directly bridging to the upstream
`CslibFrontier` minimum-cost flow framework (`Cslib.Algorithms.Lean.MaxFlow.CostNetwork`).

## Main definitions

* `Papers.arxiv_2305_16890.BalancedFlowVertex`: bipartite network vertex set `S ⊕ Fin k ⊕ Unit`
  of cardinality `|S| + k + 1`.
* `Papers.arxiv_2305_16890.balancedCostNetwork`: concrete
  `Cslib.Algorithms.Lean.MaxFlow.CostNetwork` encoding lower/upper cluster-size constraints
  `l_i ≤ ∑_{s ∈ S} σ(s, i) ≤ u_i` and exact client supply `∑_i σ(s, i) = v(s)`.

## Main results

* `Papers.arxiv_2305_16890.balancedFlow_bijection`: exact cost-preserving correspondence between
  feasible `CostNetwork.Flow`s on `balancedCostNetwork` and feasible integer balanced assignments.
* `Papers.arxiv_2305_16890.balancedFlow_minCost_exists`: applying
  `Cslib.Algorithms.Lean.MaxFlow.CostNetwork.exists_isMinCost_of_feasible` yields a minimum-cost
  optimal assignment certified by complementary slackness (`CostNetwork.CompSlackness`).
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal

/-- Vertex set `S ⊕ Fin k ⊕ Unit` for the bipartite min-cost flow network on a weighted subset
`S` and `k` centers (`|V| = |S| + k + 1`). -/
abbrev BalancedFlowVertex {𝒳 : Type*} (S : Finset 𝒳) (k : ℕ) :=
  { s : 𝒳 // s ∈ S } ⊕ Fin k ⊕ Unit

/-- Client node constructor in `BalancedFlowVertex`. -/
@[expose] def bfvClient {𝒳 : Type*} {S : Finset 𝒳} {k : ℕ} (s : { s : 𝒳 // s ∈ S }) :
    BalancedFlowVertex S k :=
  Sum.inl s

/-- Cluster node constructor in `BalancedFlowVertex`. -/
@[expose] def bfvCluster {𝒳 : Type*} {S : Finset 𝒳} {k : ℕ} (i : Fin k) :
    BalancedFlowVertex S k :=
  Sum.inr (Sum.inl i)

/-- Sink node in `BalancedFlowVertex`. -/
@[expose] def bfvSink {𝒳 : Type*} {S : Finset 𝒳} {k : ℕ} : BalancedFlowVertex S k :=
  Sum.inr (Sum.inr ())

theorem card_balancedFlowVertex {𝒳 : Type*} (S : Finset 𝒳) (k : ℕ) :
    Fintype.card (BalancedFlowVertex S k) = S.card + k + 1 := by
  simp [BalancedFlowVertex, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, add_assoc]

/-- Concrete `Cslib.Algorithms.Lean.MaxFlow.CostNetwork` encoding balanced clustering assignment
with integer client supplies `v : 𝒳 → ℕ`, integer assignment costs `c : 𝒳 → Fin k → ℤ`, and
cluster lower/upper bounds `l u : Fin k → ℕ` (`main.tex:502, 633, 641`). -/
def balancedCostNetwork {𝒳 : Type*} {k : ℕ} (S : Finset 𝒳) (v : 𝒳 → ℕ)
    (c : 𝒳 → Fin k → ℤ) (l u : Fin k → ℕ) :
    Cslib.Algorithms.Lean.MaxFlow.CostNetwork (BalancedFlowVertex S k) ℤ where
  cap
    | Sum.inl s, Sum.inr (Sum.inl _) => v s.1
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr ()) => u i - l i
    | _, _ => 0
  cost
    | Sum.inl s, Sum.inr (Sum.inl i) => c s.1 i
    | _, _ => 0
  balance
    | Sum.inl s => (v s.1 : ℤ)
    | Sum.inr (Sum.inl i) => -(l i : ℤ)
    | Sum.inr (Sum.inr ()) => -((∑ s ∈ S, (v s : ℤ)) - ∑ i : Fin k, (l i : ℤ))

/-- Helper: decomposing a sum over `BalancedFlowVertex S k` into clients, clusters, and sink. -/
private theorem sum_balancedFlowVertex {𝒳 : Type*} {S : Finset 𝒳} {k : ℕ}
    {M : Type*} [AddCommMonoid M] (f : BalancedFlowVertex S k → M) :
    ∑ x : BalancedFlowVertex S k, f x =
      (∑ s : { s : 𝒳 // s ∈ S }, f (bfvClient s)) +
      (∑ i : Fin k, f (bfvCluster i)) + f bfvSink := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), ← add_assoc]
  rfl

/-- Integer-valued feasible balanced assignment on `(S, v)` respecting cluster bounds `l, u`. -/
def IsNatBalancedAssignment {𝒳 : Type*} {k : ℕ} (S : Finset 𝒳) (v : 𝒳 → ℕ)
    (l u : Fin k → ℕ) (σ : 𝒳 → Fin k → ℕ) : Prop :=
  (∀ s ∈ S, ∑ i : Fin k, σ s i = v s) ∧
  (∀ i : Fin k, l i ≤ ∑ s ∈ S, σ s i ∧ ∑ s ∈ S, σ s i ≤ u i)

theorem isNatBalancedAssignment_iff {𝒳 : Type*} {k : ℕ} {S : Finset 𝒳} {v : 𝒳 → ℕ}
    {l u : Fin k → ℕ} {σ : 𝒳 → Fin k → ℕ} :
    IsNatBalancedAssignment S v l u σ ↔
      (∀ s ∈ S, ∑ i : Fin k, σ s i = v s) ∧
      (∀ i : Fin k, l i ≤ ∑ s ∈ S, σ s i ∧ ∑ s ∈ S, σ s i ≤ u i) := by rfl

/-- Convert a feasible `CostNetwork.Flow` on `balancedCostNetwork` into an integer assignment
`σ : 𝒳 → Fin k → ℕ`. -/
def flowToAssignment {𝒳 : Type*} [DecidableEq 𝒳] {k : ℕ} {S : Finset 𝒳} {v : 𝒳 → ℕ}
    {c : 𝒳 → Fin k → ℤ} {l u : Fin k → ℕ}
    (f : (balancedCostNetwork S v c l u).Flow) : 𝒳 → Fin k → ℕ :=
  fun x i ↦ if hx : x ∈ S then f (bfvClient ⟨x, hx⟩) (bfvCluster i) else 0

/-- Convert a feasible integer balanced assignment `σ` into a `CostNetwork.Flow` on
`balancedCostNetwork`. -/
def assignmentToFlow {𝒳 : Type*} {k : ℕ} {S : Finset 𝒳} {v : 𝒳 → ℕ}
    {c : 𝒳 → Fin k → ℤ} {l u : Fin k → ℕ} (σ : 𝒳 → Fin k → ℕ)
    (hσ : IsNatBalancedAssignment S v l u σ) :
    (balancedCostNetwork S v c l u).Flow where
  toFun
    | Sum.inl s, Sum.inr (Sum.inl i) => σ s.1 i
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr ()) => (∑ s ∈ S, σ s i) - l i
    | _, _ => 0
  le_cap a b := by
    rcases a with s | (i | ⟨⟩) <;> rcases b with s' | (i' | ⟨⟩) <;>
      simp only [balancedCostNetwork, le_refl]
    · have hsum := hσ.1 s.1 s.2
      calc
        σ s.1 i' ≤ ∑ j : Fin k, σ s.1 j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i')
        _ = v s.1 := hsum
    · have hhi := (hσ.2 i).2
      omega
  balance_eq a := by
    rcases a with s | (i | ⟨⟩)
    · -- Client vertex `s`
      rw [sum_balancedFlowVertex, sum_balancedFlowVertex]
      simp only [bfvClient, bfvCluster, bfvSink, Nat.cast_zero, Finset.sum_const_zero, add_zero,
        zero_add, sub_zero, balancedCostNetwork]
      rw [← Nat.cast_sum, hσ.1 s.1 s.2]
    · -- Cluster vertex `i`
      rw [sum_balancedFlowVertex, sum_balancedFlowVertex]
      simp only [bfvClient, bfvCluster, bfvSink, Nat.cast_zero, Finset.sum_const_zero, add_zero,
        zero_add, balancedCostNetwork]
      have hlo := (hσ.2 i).1
      have hsum_coe : ∑ s : { s : 𝒳 // s ∈ S }, (σ s.1 i : ℤ) = ∑ s ∈ S, (σ s i : ℤ) :=
        Finset.sum_coe_sort S fun x ↦ (σ x i : ℤ)
      rw [hsum_coe, Nat.cast_sub hlo, Nat.cast_sum]
      ring
    · -- Sink vertex
      rw [sum_balancedFlowVertex, sum_balancedFlowVertex]
      simp only [bfvClient, bfvCluster, bfvSink, Nat.cast_zero, Finset.sum_const_zero, add_zero,
        zero_add, zero_sub, balancedCostNetwork]
      have hsum_eq : ∑ i : Fin k, (((∑ s ∈ S, σ s i) - l i : ℕ) : ℤ) =
          (∑ s ∈ S, (v s : ℤ)) - ∑ i : Fin k, (l i : ℤ) := by
        have hpt : ∀ i : Fin k, (((∑ s ∈ S, σ s i) - l i : ℕ) : ℤ) =
            (∑ s ∈ S, (σ s i : ℤ)) - (l i : ℤ) := fun i ↦ by
          rw [Nat.cast_sub (hσ.2 i).1, Nat.cast_sum]
        rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_sub_distrib, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [← Nat.cast_sum, hσ.1 s hs]
      rw [hsum_eq]

/-- Every `CostNetwork.Flow` on `balancedCostNetwork` (with `l i ≤ u i`) has zero flow on all
non-bipartite arcs, satisfies `IsNatBalancedAssignment`, and has
`totalCost = ∑ s ∈ S, ∑ i, σ s i * c s i`. -/
theorem flowToAssignment_spec {𝒳 : Type*} [DecidableEq 𝒳] {k : ℕ} {S : Finset 𝒳} {v : 𝒳 → ℕ}
    {c : 𝒳 → Fin k → ℤ} {l u : Fin k → ℕ} (hlu : ∀ i : Fin k, l i ≤ u i)
    (f : (balancedCostNetwork S v c l u).Flow) :
    IsNatBalancedAssignment S v l u (flowToAssignment f) ∧
    f.totalCost = ∑ s ∈ S, ∑ i : Fin k, (flowToAssignment f s i : ℤ) * c s i := by
  have hzero_cc : ∀ s s' : { s : 𝒳 // s ∈ S }, f (bfvClient s) (bfvClient s') = 0 := fun s s' ↦
    Nat.eq_zero_of_le_zero (f.le_cap (bfvClient s) (bfvClient s'))
  have hzero_cs : ∀ s : { s : 𝒳 // s ∈ S }, f (bfvClient s) bfvSink = 0 := fun s ↦
    Nat.eq_zero_of_le_zero (f.le_cap (bfvClient s) bfvSink)
  have hzero_kc : ∀ (i : Fin k) (s : { s : 𝒳 // s ∈ S }), f (bfvCluster i) (bfvClient s) = 0 :=
    fun i s ↦ Nat.eq_zero_of_le_zero (f.le_cap (bfvCluster i) (bfvClient s))
  have hzero_kk : ∀ i j : Fin k, f (bfvCluster i) (bfvCluster j) = 0 := fun i j ↦
    Nat.eq_zero_of_le_zero (f.le_cap (bfvCluster i) (bfvCluster j))
  have hzero_sc : ∀ s : { s : 𝒳 // s ∈ S }, f bfvSink (bfvClient s) = 0 := fun s ↦
    Nat.eq_zero_of_le_zero (f.le_cap bfvSink (bfvClient s))
  have hzero_sk : ∀ i : Fin k, f bfvSink (bfvCluster i) = 0 := fun i ↦
    Nat.eq_zero_of_le_zero (f.le_cap bfvSink (bfvCluster i))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs
    have hbal := f.balance_eq (bfvClient ⟨s, hs⟩)
    rw [sum_balancedFlowVertex, sum_balancedFlowVertex] at hbal
    change (∑ s', (f (bfvClient ⟨s, hs⟩) (bfvClient s') : ℤ)) +
        (∑ i, (f (bfvClient ⟨s, hs⟩) (bfvCluster i) : ℤ)) +
        (f (bfvClient ⟨s, hs⟩) bfvSink : ℤ) -
        ((∑ s', (f (bfvClient s') (bfvClient ⟨s, hs⟩) : ℤ)) +
          (∑ i, (f (bfvCluster i) (bfvClient ⟨s, hs⟩) : ℤ)) +
          (f bfvSink (bfvClient ⟨s, hs⟩) : ℤ)) = (v s : ℤ) at hbal
    simp only [hzero_cc, hzero_cs, hzero_kc, hzero_sc, Nat.cast_zero, Finset.sum_const_zero,
      add_zero, zero_add, sub_zero] at hbal
    have hnat : ∑ i : Fin k, f (bfvClient ⟨s, hs⟩) (bfvCluster i) = v s := by
      exact_mod_cast hbal
    simpa only [flowToAssignment, hs, ↓reduceDIte] using hnat
  · intro i
    have hbal := f.balance_eq (bfvCluster i)
    rw [sum_balancedFlowVertex, sum_balancedFlowVertex] at hbal
    change (∑ s, (f (bfvCluster i) (bfvClient s) : ℤ)) +
        (∑ j, (f (bfvCluster i) (bfvCluster j) : ℤ)) +
        (f (bfvCluster i) bfvSink : ℤ) -
        ((∑ s, (f (bfvClient s) (bfvCluster i) : ℤ)) +
          (∑ j, (f (bfvCluster j) (bfvCluster i) : ℤ)) +
          (f bfvSink (bfvCluster i) : ℤ)) = -(l i : ℤ) at hbal
    simp only [hzero_kc, hzero_kk, hzero_sk, Nat.cast_zero, Finset.sum_const_zero, add_zero,
      zero_add] at hbal
    have hcap : f (bfvCluster i) bfvSink ≤ u i - l i := f.le_cap (bfvCluster i) bfvSink
    have hsum_eq : ∑ s ∈ S, (flowToAssignment f s i : ℤ) =
        ∑ s : { s : 𝒳 // s ∈ S }, (f (bfvClient s) (bfvCluster i) : ℤ) := by
      rw [← Finset.sum_coe_sort S fun x ↦ (flowToAssignment f x i : ℤ)]
      refine Finset.sum_congr rfl fun s _ ↦ by simp [flowToAssignment, s.2]
    have hnat_eq : ((∑ s ∈ S, flowToAssignment f s i : ℕ) : ℤ) =
        ((l i + f (bfvCluster i) bfvSink : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Nat.cast_add, hsum_eq]
      linarith
    have hnat : ∑ s ∈ S, flowToAssignment f s i = l i + f (bfvCluster i) bfvSink :=
      Int.ofNat.inj hnat_eq
    have hli := hlu i
    omega
  · unfold Cslib.Algorithms.Lean.MaxFlow.CostNetwork.Flow.totalCost
    rw [sum_balancedFlowVertex]
    simp_rw [sum_balancedFlowVertex]
    simp only [balancedCostNetwork, bfvClient, bfvCluster, bfvSink, smul_zero,
      Finset.sum_const_zero, add_zero, zero_add, nsmul_eq_mul]
    rw [← Finset.sum_coe_sort S fun s ↦ ∑ i : Fin k, (flowToAssignment f s i : ℤ) * c s i]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [flowToAssignment, bfvClient, bfvCluster, s.2]

theorem assignmentToFlow_totalCost {𝒳 : Type*} {k : ℕ} {S : Finset 𝒳} {v : 𝒳 → ℕ}
    {c : 𝒳 → Fin k → ℤ} {l u : Fin k → ℕ} {σ : 𝒳 → Fin k → ℕ}
    (hσ : IsNatBalancedAssignment S v l u σ) :
    (assignmentToFlow (c := c) σ hσ).totalCost = ∑ s ∈ S, ∑ i : Fin k, (σ s i : ℤ) * c s i := by
  unfold Cslib.Algorithms.Lean.MaxFlow.CostNetwork.Flow.totalCost
  rw [sum_balancedFlowVertex]
  simp_rw [sum_balancedFlowVertex]
  simp only [assignmentToFlow, balancedCostNetwork, bfvClient, bfvCluster, bfvSink, smul_zero,
    Finset.sum_const_zero, add_zero, zero_add, nsmul_eq_mul]
  exact Finset.sum_coe_sort S fun s ↦ ∑ i : Fin k, (σ s i : ℤ) * c s i

/-- **Exact Min-Cost Flow Optimality via `Cslib.Algorithms.Lean.MaxFlow.CostNetwork`**:
Whenever a feasible integer balanced assignment exists on `(S, v, l, u)`, `balancedCostNetwork`
admits a minimum-cost flow `f` (certified by complementary slackness `CostNetwork.CompSlackness`
via `exists_isMinCost_of_feasible`) whose extracted assignment `flowToAssignment f` achieves the
exact minimum balanced assignment cost over all feasible integer assignments. Setting `l = u = Γ`
specializes to the fixed-target transportation problem in Theorem 1 (`thm:meta`). -/
theorem balancedFlow_minCost_exists {𝒳 : Type*} [DecidableEq 𝒳] {k : ℕ} (S : Finset 𝒳)
    (v : 𝒳 → ℕ) (c : 𝒳 → Fin k → ℤ) (l u : Fin k → ℕ)
    (hfeas : ∃ σ, IsNatBalancedAssignment S v l u σ) :
    ∃ (f : (balancedCostNetwork S v c l u).Flow) (π : BalancedFlowVertex S k → ℤ),
      f.IsMinCost ∧
      (balancedCostNetwork S v c l u).CompSlackness f π ∧
      IsNatBalancedAssignment S v l u (flowToAssignment f) ∧
      ∀ σ, IsNatBalancedAssignment S v l u σ →
        ∑ s ∈ S, ∑ i : Fin k, (flowToAssignment f s i : ℤ) * c s i ≤
          ∑ s ∈ S, ∑ i : Fin k, (σ s i : ℤ) * c s i := by
  obtain ⟨σ₀, hσ₀⟩ := hfeas
  have hlu : ∀ i : Fin k, l i ≤ u i := fun i ↦ (hσ₀.2 i).1.trans (hσ₀.2 i).2
  obtain ⟨f, π, hf_min, hf_cs⟩ :=
    Cslib.Algorithms.Lean.MaxFlow.CostNetwork.exists_isMinCost_of_feasible
      ⟨assignmentToFlow (c := c) σ₀ hσ₀⟩
  have hspec := flowToAssignment_spec hlu f
  refine ⟨f, π, hf_min, hf_cs, hspec.1, fun σ hσ ↦ ?_⟩
  rw [← hspec.2, ← assignmentToFlow_totalCost (c := c) hσ]
  exact hf_min (assignmentToFlow (c := c) σ hσ)

end Papers.arxiv_2305_16890
