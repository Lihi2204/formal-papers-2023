module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mendes Oulamara, Alex Auvolat, "An
   algorithm for geo-distributed and redundant storage in Garage", arXiv:2302.13798,
   https://arxiv.org/abs/2302.13798. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

/-!
# Core Definitions for Garage Geo-Distributed Storage Assignment (`arXiv:2302.13798`)

This module defines the mathematical model of the Garage cluster layout problem from
Mendes Oulamara and Alex Auvolat, *"An algorithm for geo-distributed and redundant storage in
Garage"* (`arXiv:2302.13798`, Sections 1.1–1.2 and 2.1–2.3):

## Main definitions

* `Papers.arxiv_2302_13798.Cluster`: storage cluster parameters (`cap`, `zone`, replication
  factor `rhoN`, and scattering factor `rhoZ` satisfying `1 ≤ rhoZ ≤ rhoN`).
* `Papers.arxiv_2302_13798.nodeLoad`, `Cluster.IsRealizable`,
  `Cluster.IsOptimalPartitionSize`: partition load per node, realizability at partition size `s`,
  and optimal integer partition size `s*` (`\eqref{eq:optimal}`, Section 1.2).
* `Papers.arxiv_2302_13798.assignmentDist`: symmetric-difference transfer load `d(α, α')`
  (Section 1.2).
* `Papers.arxiv_2302_13798.Vertex`, `Cluster.flowNetwork`, `Cluster.restrictedNetwork`:
  layered flow network `G(s)` (Section 2.1) and restricted network `G_{|α'}` (Section 2.2),
  instantiating `Cslib.Algorithms.Lean.MaxFlow.Network`.
* `Cluster.assignmentOfFlow`, `Cluster.MatchesAssignment`: correspondence between flows in `G(s)`
  and partition assignments.
* `Cluster.transferCost`, `Cluster.resGraphWeight`, `Cluster.cycleWeight`, `Cluster.flowDist`,
  `Cluster.flowFlowDist`, `Cluster.IsResidualSimpleCycle`, `Cluster.pushCycle`,
  `TransferMinOutput`: residual weighted graph `G_f` and unit cycle augmentation `f + γ`
  (Section 2.3).
-/

public section

namespace Papers.arxiv_2302_13798

open Finset
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Cluster Parameters, Realizability, and Transfer Distance -/

/-- A Garage storage cluster with node type `Node`, zone type `Zone`, and partition type `Part`,
equipped with nonnegative integer node capacities `cap`, node-to-zone mapping `zone`, replication
factor `rhoN`, and scattering factor `rhoZ` satisfying `1 ≤ rhoZ ≤ rhoN` (`main.tex`, Section 1.1).
-/
@[ext]
structure Cluster (Node Zone Part : Type*) where
  /-- Storage capacity `c_n ≥ 0` of each node `n` in integer units. -/
  cap : Node → ℕ
  /-- Zone `z_n ∈ Z` to which each node `n` belongs. -/
  zone : Node → Zone
  /-- Replication factor `ρ_N`. -/
  rhoN : ℕ
  /-- Scattering factor `ρ_Z`. -/
  rhoZ : ℕ
  /-- Standing hypothesis `1 ≤ ρ_Z`. -/
  one_le_rhoZ : 1 ≤ rhoZ
  /-- Standing hypothesis `ρ_Z ≤ ρ_N`. -/
  rhoZ_le_rhoN : rhoZ ≤ rhoN

/-- Number `p_n` of partitions assigned to node `n` under assignment `α` (`main.tex`, Section 1.2).
-/
def nodeLoad {Node Part : Type*} [Fintype Part] [DecidableEq Node]
    (α : Part → Finset Node) (n : Node) : ℕ :=
  (Finset.univ.filter fun p : Part ↦ n ∈ α p).card

theorem nodeLoad_eq_sum {Node Part : Type*} [Fintype Part] [DecidableEq Node]
    (α : Part → Finset Node) (n : Node) :
    nodeLoad α n = ∑ p : Part, if n ∈ α p then 1 else 0 := by
  simp [nodeLoad, Finset.card_filter]

theorem sum_nodeLoad {Node Part : Type*} [Fintype Node] [Fintype Part] [DecidableEq Node]
    (α : Part → Finset Node) :
    ∑ n : Node, nodeLoad α n = ∑ p : Part, (α p).card := by
  simp_rw [nodeLoad_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp

/-- An assignment `α : Part → Finset Node` is realizable with partition size `s` in cluster `C`
if every partition is assigned to exactly `C.rhoN` distinct nodes spanning at least `C.rhoZ`
distinct zones, and every node `n` stores at most `C.cap n / s` partitions (`p_n · s ≤ c_n`). -/
def Cluster.IsRealizable {Node Zone Part : Type*} [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone]
    (C : Cluster Node Zone Part) (s : ℕ) (α : Part → Finset Node) : Prop :=
  (∀ p : Part, (α p).card = C.rhoN) ∧
    (∀ p : Part, C.rhoZ ≤ ((α p).image C.zone).card) ∧
    (∀ n : Node, nodeLoad α n * s ≤ C.cap n)

theorem Cluster.isRealizable_iff {Node Zone Part : Type*} [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone]
    (C : Cluster Node Zone Part) (s : ℕ) (α : Part → Finset Node) :
    C.IsRealizable s α ↔
      (∀ p : Part, (α p).card = C.rhoN) ∧
        (∀ p : Part, C.rhoZ ≤ ((α p).image C.zone).card) ∧
        (∀ n : Node, nodeLoad α n * s ≤ C.cap n) := by rfl

theorem Cluster.isRealizable_iff_div {Node Zone Part : Type*} [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone]
    (C : Cluster Node Zone Part) {s : ℕ} (hs : 0 < s) (α : Part → Finset Node) :
    C.IsRealizable s α ↔
      (∀ p : Part, (α p).card = C.rhoN) ∧
        (∀ p : Part, C.rhoZ ≤ ((α p).image C.zone).card) ∧
        (∀ n : Node, nodeLoad α n ≤ C.cap n / s) := by
  simp only [Cluster.IsRealizable, Nat.le_div_iff_mul_le hs]

theorem Cluster.isRealizable_iff_opt_bound {Node Zone Part : Type*} [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone]
    (C : Cluster Node Zone Part) (s : ℕ) (α : Part → Finset Node) :
    C.IsRealizable s α ↔
      (∀ p : Part, (α p).card = C.rhoN) ∧
        (∀ p : Part, C.rhoZ ≤ ((α p).image C.zone).card) ∧
        (∀ n : Node, 0 < nodeLoad α n → s ≤ C.cap n / nodeLoad α n) := by
  constructor
  · rintro ⟨hrep, hscat, hcap⟩
    refine ⟨hrep, hscat, fun n hn ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le hn).mpr (by simpa [Nat.mul_comm] using hcap n)
  · rintro ⟨hrep, hscat, hcap⟩
    refine ⟨hrep, hscat, fun n ↦ ?_⟩
    by_cases hn : nodeLoad α n = 0
    · simp [hn]
    · have hpos : 0 < nodeLoad α n := Nat.pos_of_ne_zero hn
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hpos).mp (hcap n hpos)

/-- `s` is the optimal positive integer partition size `s*` for cluster `C` (`main.tex`, Section
1.2 `(OPT)` and Section 2.1): `0 < s`, some assignment is realizable at `s`, and no assignment is
realizable at any strictly larger size. -/
def Cluster.IsOptimalPartitionSize {Node Zone Part : Type*} [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone]
    (C : Cluster Node Zone Part) (s : ℕ) : Prop :=
  0 < s ∧ (∃ α : Part → Finset Node, C.IsRealizable s α) ∧
    ∀ s' : ℕ, (∃ α : Part → Finset Node, C.IsRealizable s' α) → s' ≤ s

theorem Cluster.isOptimalPartitionSize_iff {Node Zone Part : Type*} [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone]
    (C : Cluster Node Zone Part) (s : ℕ) :
    C.IsOptimalPartitionSize s ↔
      0 < s ∧ (∃ α : Part → Finset Node, C.IsRealizable s α) ∧
        ∀ s' : ℕ, (∃ α : Part → Finset Node, C.IsRealizable s' α) → s' ≤ s := by rfl

/-- Symmetric-difference transfer distance `d(α, α') := #{(n, p) ∈ N × P | n ∈ α_p △ α'_p}`
between two partition assignments (`main.tex`, Section 1.2). -/
def assignmentDist {Node Part : Type*} [Fintype Part] [DecidableEq Node]
    (α α' : Part → Finset Node) : ℕ :=
  ∑ p : Part, (symmDiff (α p) (α' p)).card

theorem assignmentDist_eq_sum {Node Part : Type*} [Fintype Part] [DecidableEq Node]
    (α α' : Part → Finset Node) :
    assignmentDist α α' = ∑ p : Part, (symmDiff (α p) (α' p)).card := by
  rfl

theorem assignmentDist_eq_card_pairs {Node Part : Type*} [Fintype Node] [Fintype Part]
    [DecidableEq Node] (α α' : Part → Finset Node) :
    assignmentDist α α' =
      (Finset.univ.filter fun np : Node × Part ↦ np.1 ∈ symmDiff (α np.2) (α' np.2)).card := by
  classical
  simp only [assignmentDist, Finset.card_filter]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

@[simp]
theorem assignmentDist_self {Node Part : Type*} [Fintype Part] [DecidableEq Node]
    (α : Part → Finset Node) : assignmentDist α α = 0 := by
  simp [assignmentDist]

theorem assignmentDist_comm {Node Part : Type*} [Fintype Part] [DecidableEq Node]
    (α α' : Part → Finset Node) : assignmentDist α α' = assignmentDist α' α := by
  simp [assignmentDist, symmDiff_comm]

theorem assignmentDist_le_two_mul_of_card_eq {Node Part : Type*} [Fintype Part] [DecidableEq Node]
    {α α' : Part → Finset Node} {r : ℕ}
    (hα : ∀ p, (α p).card = r) (hα' : ∀ p, (α' p).card = r) :
    assignmentDist α α' ≤ 2 * r * Fintype.card Part := by
  calc assignmentDist α α'
      = ∑ p : Part, (symmDiff (α p) (α' p)).card := rfl
    _ ≤ ∑ _p : Part, (2 * r) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hsub : symmDiff (α p) (α' p) ⊆ α p ∪ α' p := by
          intro x hx
          rcases Finset.mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ h2
        have hp := hα p
        have hp' := hα' p
        calc (symmDiff (α p) (α' p)).card
            ≤ (α p ∪ α' p).card := Finset.card_le_card hsub
          _ ≤ (α p).card + (α' p).card := Finset.card_union_le _ _
          _ = 2 * r := by omega
    _ = 2 * r * Fintype.card Part := by
        simp [Nat.mul_comm]

/-! ### Flow Network `G(s)` and Restricted Network `G_{|α'}` -/

/-- Vertices of the layered flow graph `G(s)` (`main.tex`, Section 2.1): source `s`, sink `t`,
partition vertices `p+` and `p-`, partition-zone vertices `x_{p,z}`, and node vertices `n`. -/
inductive Vertex (Node Zone Part : Type*) where
  /-- Source vertex `s`. -/
  | source
  /-- Sink vertex `t`. -/
  | sink
  /-- Positive partition vertex `p+` enforcing scattering across zones. -/
  | partPos (p : Part)
  /-- Overflow partition vertex `p-` carrying the remaining `ρ_N - ρ_Z` replicas. -/
  | partNeg (p : Part)
  /-- Intermediate partition-zone vertex `x_{p,z}`. -/
  | partZone (p : Part) (z : Zone)
  /-- Storage node vertex `n`. -/
  | node (n : Node)

instance instDecidableEqVertex {Node Zone Part : Type*}
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part] :
    DecidableEq (Vertex Node Zone Part)
  | .source, .source => isTrue rfl
  | .sink, .sink => isTrue rfl
  | .partPos p₁, .partPos p₂ =>
      if h : p₁ = p₂ then isTrue (h ▸ rfl) else isFalse fun hc ↦ h (Vertex.partPos.inj hc)
  | .partNeg p₁, .partNeg p₂ =>
      if h : p₁ = p₂ then isTrue (h ▸ rfl) else isFalse fun hc ↦ h (Vertex.partNeg.inj hc)
  | .partZone p₁ z₁, .partZone p₂ z₂ =>
      if hp : p₁ = p₂ then
        if hz : z₁ = z₂ then isTrue (hp ▸ hz ▸ rfl)
        else isFalse fun hc ↦ hz (Vertex.partZone.inj hc).2
      else isFalse fun hc ↦ hp (Vertex.partZone.inj hc).1
  | .node n₁, .node n₂ =>
      if h : n₁ = n₂ then isTrue (h ▸ rfl) else isFalse fun hc ↦ h (Vertex.node.inj hc)
  | .source, .sink | .source, .partPos _ | .source, .partNeg _
  | .source, .partZone _ _ | .source, .node _
  | .sink, .source | .sink, .partPos _ | .sink, .partNeg _
  | .sink, .partZone _ _ | .sink, .node _
  | .partPos _, .source | .partPos _, .sink | .partPos _, .partNeg _
  | .partPos _, .partZone _ _ | .partPos _, .node _
  | .partNeg _, .source | .partNeg _, .sink | .partNeg _, .partPos _
  | .partNeg _, .partZone _ _ | .partNeg _, .node _
  | .partZone _ _, .source | .partZone _ _, .sink | .partZone _ _, .partPos _
  | .partZone _ _, .partNeg _ | .partZone _ _, .node _
  | .node _, .source | .node _, .sink | .node _, .partPos _
  | .node _, .partNeg _ | .node _, .partZone _ _ =>
      isFalse fun hc ↦ nomatch hc

/-- Equivalence decomposing `Vertex Node Zone Part` into standard sum and product types for
canonical `Fintype` and cardinality lemmas. -/
def vertexEquivSum (Node Zone Part : Type*) :
    Vertex Node Zone Part ≃
      (Unit ⊕ Unit) ⊕ (Part ⊕ Part) ⊕ ((Part × Zone) ⊕ Node) where
  toFun
    | .source => Sum.inl (Sum.inl ())
    | .sink => Sum.inl (Sum.inr ())
    | .partPos p => Sum.inr (Sum.inl (Sum.inl p))
    | .partNeg p => Sum.inr (Sum.inl (Sum.inr p))
    | .partZone p z => Sum.inr (Sum.inr (Sum.inl (p, z)))
    | .node n => Sum.inr (Sum.inr (Sum.inr n))
  invFun
    | Sum.inl (Sum.inl ()) => .source
    | Sum.inl (Sum.inr ()) => .sink
    | Sum.inr (Sum.inl (Sum.inl p)) => .partPos p
    | Sum.inr (Sum.inl (Sum.inr p)) => .partNeg p
    | Sum.inr (Sum.inr (Sum.inl (p, z))) => .partZone p z
    | Sum.inr (Sum.inr (Sum.inr n)) => .node n
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with (⟨⟩ | ⟨⟩) | (p | p) | (⟨p, z⟩ | n) <;> rfl

instance instFintypeVertex {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part] :
    Fintype (Vertex Node Zone Part) :=
  Fintype.ofEquiv _ (vertexEquivSum Node Zone Part).symm

theorem card_vertex {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part] :
    Fintype.card (Vertex Node Zone Part) =
      2 + 2 * Fintype.card Part + Fintype.card Part * Fintype.card Zone + Fintype.card Node := by
  have h := Fintype.card_congr (vertexEquivSum Node Zone Part)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit] at h
  omega

/-- Helper sum splitting a sum over `Vertex Node Zone Part` into its six vertex classes. -/
theorem sum_vertex {Node Zone Part M : Type*} [Fintype Node] [Fintype Zone] [Fintype Part]
    [AddCommMonoid M] (g : Vertex Node Zone Part → M) :
    ∑ v : Vertex Node Zone Part, g v =
      g .source + g .sink +
        (∑ p : Part, g (.partPos p)) +
        (∑ p : Part, g (.partNeg p)) +
        (∑ p : Part, ∑ z : Zone, g (.partZone p z)) +
        (∑ n : Node, g (.node n)) := by
  rw [← (vertexEquivSum Node Zone Part).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, vertexEquivSum,
    Equiv.coe_fn_symm_mk]
  abel

/-- Layer index `0..4` of each vertex in the 5-layer DAG `G(s)`. -/
def vertexLayer {Node Zone Part : Type*} : Vertex Node Zone Part → ℕ
  | .source => 0
  | .partPos _ => 1
  | .partNeg _ => 1
  | .partZone _ _ => 2
  | .node _ => 3
  | .sink => 4

@[simp]
theorem vertexLayer_source {Node Zone Part : Type*} :
    vertexLayer (.source : Vertex Node Zone Part) = 0 := by rfl

@[simp]
theorem vertexLayer_partPos {Node Zone Part : Type*} (p : Part) :
    vertexLayer (.partPos p : Vertex Node Zone Part) = 1 := by rfl

@[simp]
theorem vertexLayer_partNeg {Node Zone Part : Type*} (p : Part) :
    vertexLayer (.partNeg p : Vertex Node Zone Part) = 1 := by rfl

@[simp]
theorem vertexLayer_partZone {Node Zone Part : Type*} (p : Part) (z : Zone) :
    vertexLayer (.partZone p z : Vertex Node Zone Part) = 2 := by rfl

@[simp]
theorem vertexLayer_node {Node Zone Part : Type*} (n : Node) :
    vertexLayer (.node n : Vertex Node Zone Part) = 3 := by rfl

@[simp]
theorem vertexLayer_sink {Node Zone Part : Type*} :
    vertexLayer (.sink : Vertex Node Zone Part) = 4 := by rfl

theorem vertexLayer_le_four {Node Zone Part : Type*} (v : Vertex Node Zone Part) :
    vertexLayer v ≤ 4 := by
  cases v <;> simp [vertexLayer]

/-- Arc capacity function of `G(s)` (`main.tex`, Section 2.1). -/
def Cluster.flowCap {Node Zone Part : Type*} [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) :
    Vertex Node Zone Part → Vertex Node Zone Part → ℕ
  | .source, .partPos _ => C.rhoZ
  | .source, .partNeg _ => C.rhoN - C.rhoZ
  | .partPos p, .partZone p' _ => if p = p' then 1 else 0
  | .partNeg p, .partZone p' _ => if p = p' then C.rhoN - C.rhoZ else 0
  | .partZone _ z, .node n => if C.zone n = z then 1 else 0
  | .node n, .sink => C.cap n / s
  | _, _ => 0

/-- The flow network `G(s)` from Section 2.1 (`main.tex`, lines 142–155), represented as a
`Cslib.Algorithms.Lean.MaxFlow.Network`. -/
def Cluster.flowNetwork {Node Zone Part : Type*} [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) : Network (Vertex Node Zone Part) where
  cap := C.flowCap s
  s := .source
  t := .sink

@[simp]
theorem Cluster.flowNetwork_s {Node Zone Part : Type*} [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) :
    (C.flowNetwork s).s = .source := by rfl

@[simp]
theorem Cluster.flowNetwork_t {Node Zone Part : Type*} [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) :
    (C.flowNetwork s).t = .sink := by rfl

@[simp]
theorem Cluster.flowNetwork_cap_source_partPos {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ) (p : Part) :
    (C.flowNetwork s).cap .source (.partPos p) = C.rhoZ := by rfl

@[simp]
theorem Cluster.flowNetwork_cap_source_partNeg {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ) (p : Part) :
    (C.flowNetwork s).cap .source (.partNeg p) = C.rhoN - C.rhoZ := by rfl

@[simp]
theorem Cluster.flowNetwork_cap_partPos_partZone {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    (p p' : Part) (z : Zone) :
    (C.flowNetwork s).cap (.partPos p) (.partZone p' z) = if p = p' then 1 else 0 := by rfl

@[simp]
theorem Cluster.flowNetwork_cap_partNeg_partZone {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    (p p' : Part) (z : Zone) :
    (C.flowNetwork s).cap (.partNeg p) (.partZone p' z) =
      if p = p' then C.rhoN - C.rhoZ else 0 := by rfl

@[simp]
theorem Cluster.flowNetwork_cap_partZone_node {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    (p : Part) (z : Zone) (n : Node) :
    (C.flowNetwork s).cap (.partZone p z) (.node n) = if C.zone n = z then 1 else 0 := by rfl

@[simp]
theorem Cluster.flowNetwork_cap_node_sink {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ) (n : Node) :
    (C.flowNetwork s).cap (.node n) .sink = C.cap n / s := by rfl

theorem Cluster.flowNetwork_cap_eq_zero_into_source {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    (u : Vertex Node Zone Part) :
    (C.flowNetwork s).cap u .source = 0 := by
  cases u <;> rfl

theorem Cluster.flowNetwork_cap_eq_zero_out_sink {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    (v : Vertex Node Zone Part) :
    (C.flowNetwork s).cap .sink v = 0 := by
  cases v <;> rfl

theorem Cluster.vertexLayer_step_of_cap_pos {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    {u v : Vertex Node Zone Part} (h : 0 < (C.flowNetwork s).cap u v) :
    vertexLayer v = vertexLayer u + 1 := by
  cases u <;> cases v <;>
    simp [Cluster.flowNetwork, Cluster.flowCap, vertexLayer] at h ⊢

theorem Cluster.flowNetwork_cap_eq_zero_of_layer_ne {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    {u v : Vertex Node Zone Part} (h : vertexLayer v ≠ vertexLayer u + 1) :
    (C.flowNetwork s).cap u v = 0 := by
  by_contra hne
  exact h (C.vertexLayer_step_of_cap_pos s (Nat.pos_of_ne_zero hne))

theorem Cluster.flow_eq_zero_of_layer_ne {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    {u v : Vertex Node Zone Part} (h : vertexLayer v ≠ vertexLayer u + 1) :
    f u v = 0 :=
  Nat.eq_zero_of_le_zero ((f.le_cap u v).trans_eq (C.flowNetwork_cap_eq_zero_of_layer_ne s h))

theorem Cluster.flowNetwork_cap_pos_cases {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    {u v : Vertex Node Zone Part} (h : 0 < (C.flowNetwork s).cap u v) :
    (∃ p, u = .source ∧ v = .partPos p) ∨
    (∃ p, u = .source ∧ v = .partNeg p) ∨
    (∃ p z, u = .partPos p ∧ v = .partZone p z) ∨
    (∃ p z, u = .partNeg p ∧ v = .partZone p z) ∨
    (∃ p n, u = .partZone p (C.zone n) ∧ v = .node n) ∨
    (∃ n, u = .node n ∧ v = .sink) := by
  cases u <;> cases v <;> simp only [Cluster.flowNetwork, Cluster.flowCap] at h
  case source.partPos p => exact Or.inl ⟨p, rfl, rfl⟩
  case source.partNeg p => exact Or.inr (Or.inl ⟨p, rfl, rfl⟩)
  case partPos.partZone p p' z =>
    split_ifs at h with hp
    · subst hp; exact Or.inr (Or.inr (Or.inl ⟨p, z, rfl, rfl⟩))
    · omega
  case partNeg.partZone p p' z =>
    split_ifs at h with hp
    · subst hp; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, z, rfl, rfl⟩)))
    · omega
  case partZone.node p z n =>
    split_ifs at h with hz
    · subst hz; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, n, rfl, rfl⟩))))
    · omega
  case node.sink n => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, rfl, rfl⟩))))
  all_goals omega

theorem Cluster.flowNetwork_cap_partNeg_eq_zero_of_eq {Node Zone Part : Type*}
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    (heq : C.rhoZ = C.rhoN) (p : Part) :
    (∀ v, (C.flowNetwork s).cap (.partNeg p) v = 0) ∧
      (∀ u, (C.flowNetwork s).cap u (.partNeg p) = 0) := by
  constructor
  · intro v; cases v <;> simp [Cluster.flowNetwork, Cluster.flowCap, heq]
  · intro u; cases u <;> simp [Cluster.flowNetwork, Cluster.flowCap, heq]

/-- Construct a feasible flow on `C.flowNetwork s` directly from its six layer-arc flow maps,
automatically zeroing all non-network pairs without exposing `Cluster.flowCap`. -/
def Cluster.mkFlow {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ)
    (fSPos : Part → ℕ) (fSNeg : Part → ℕ)
    (fPosZ : Part → Zone → ℕ) (fNegZ : Part → Zone → ℕ)
    (fZN : Part → Node → ℕ) (fNT : Node → ℕ)
    (hSPos : ∀ p, fSPos p ≤ C.rhoZ)
    (hSNeg : ∀ p, fSNeg p ≤ C.rhoN - C.rhoZ)
    (hPosZ : ∀ p z, fPosZ p z ≤ 1)
    (hNegZ : ∀ p z, fNegZ p z ≤ C.rhoN - C.rhoZ)
    (hZN : ∀ p n, fZN p n ≤ 1)
    (hNT : ∀ n, fNT n ≤ C.cap n / s)
    (hConsPos : ∀ p, fSPos p = ∑ z : Zone, fPosZ p z)
    (hConsNeg : ∀ p, fSNeg p = ∑ z : Zone, fNegZ p z)
    (hConsZone : ∀ p z, fPosZ p z + fNegZ p z =
      ∑ n : Node, if C.zone n = z then fZN p n else 0)
    (hConsNode : ∀ n, ∑ p : Part, fZN p n = fNT n) :
    (C.flowNetwork s).Flow where
  toFun
    | .source, .partPos p => fSPos p
    | .source, .partNeg p => fSNeg p
    | .partPos p, .partZone p' z => if p = p' then fPosZ p z else 0
    | .partNeg p, .partZone p' z => if p = p' then fNegZ p z else 0
    | .partZone p z, .node n => if C.zone n = z then fZN p n else 0
    | .node n, .sink => fNT n
    | _, _ => 0
  le_cap u v := by
    cases u <;> cases v <;> simp only [Cluster.flowNetwork, Cluster.flowCap]
    case source.partPos p => exact hSPos p
    case source.partNeg p => exact hSNeg p
    case partPos.partZone p p' z =>
      split_ifs
      · exact hPosZ p z
      · exact le_rfl
    case partNeg.partZone p p' z =>
      split_ifs
      · exact hNegZ p z
      · exact le_rfl
    case partZone.node p z n =>
      split_ifs
      · exact hZN p n
      · exact le_rfl
    case node.sink n => exact hNT n
    all_goals exact Nat.zero_le _
  conserve v hvs hvt := by
    cases v with
    | source => exact absurd rfl hvs
    | sink => exact absurd rfl hvt
    | partPos p =>
      rw [sum_vertex, sum_vertex]
      simp only [Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [Ne.symm hqp])
        (fun h ↦ absurd (Finset.mem_univ p) h)]
      simpa using hConsPos p
    | partNeg p =>
      rw [sum_vertex, sum_vertex]
      simp only [Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [Ne.symm hqp])
        (fun h ↦ absurd (Finset.mem_univ p) h)]
      simpa using hConsNeg p
    | partZone p z =>
      rw [sum_vertex, sum_vertex]
      simp only [Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [hqp])
        (fun h ↦ absurd (Finset.mem_univ p) h),
        Finset.sum_eq_single p (fun q _ hqp ↦ by simp [hqp])
        (fun h ↦ absurd (Finset.mem_univ p) h)]
      simpa using hConsZone p z
    | node n =>
      rw [sum_vertex, sum_vertex]
      simp only [Finset.sum_const_zero, add_zero, zero_add]
      have hinner : ∀ p : Part,
          (∑ z : Zone, if C.zone n = z then fZN p n else 0) = fZN p n := fun p ↦ by
        rw [Finset.sum_eq_single (C.zone n) (fun z _ hz ↦ by simp [Ne.symm hz])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      simp_rw [hinner]
      exact hConsNode n

@[simp]
theorem Cluster.mkFlow_source_partPos {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    {fSPos fSNeg fPosZ fNegZ fZN fNT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10} (p : Part) :
    C.mkFlow s fSPos fSNeg fPosZ fNegZ fZN fNT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      .source (.partPos p) = fSPos p := by rfl

@[simp]
theorem Cluster.mkFlow_source_partNeg {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    {fSPos fSNeg fPosZ fNegZ fZN fNT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10} (p : Part) :
    C.mkFlow s fSPos fSNeg fPosZ fNegZ fZN fNT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      .source (.partNeg p) = fSNeg p := by rfl

@[simp]
theorem Cluster.mkFlow_partPos_partZone {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    {fSPos fSNeg fPosZ fNegZ fZN fNT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10}
    (p p' : Part) (z : Zone) :
    C.mkFlow s fSPos fSNeg fPosZ fNegZ fZN fNT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      (.partPos p) (.partZone p' z) = if p = p' then fPosZ p z else 0 := by rfl

@[simp]
theorem Cluster.mkFlow_partNeg_partZone {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    {fSPos fSNeg fPosZ fNegZ fZN fNT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10}
    (p p' : Part) (z : Zone) :
    C.mkFlow s fSPos fSNeg fPosZ fNegZ fZN fNT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      (.partNeg p) (.partZone p' z) = if p = p' then fNegZ p z else 0 := by rfl

@[simp]
theorem Cluster.mkFlow_partZone_node {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part] (C : Cluster Node Zone Part) (s : ℕ)
    {fSPos fSNeg fPosZ fNegZ fZN fNT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10}
    (p : Part) (z : Zone) (n : Node) :
    C.mkFlow s fSPos fSNeg fPosZ fNegZ fZN fNT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      (.partZone p z) (.node n) = if C.zone n = z then fZN p n else 0 := by rfl

/-- Restricted arc capacity function of `G_{|α'}` (`main.tex`, Section 2.2): keeps only
`(x_{p,z}, n)` arcs where `n ∈ α' p`. -/
def Cluster.restrictedCap {Node Zone Part : Type*}
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) (α' : Part → Finset Node) :
    Vertex Node Zone Part → Vertex Node Zone Part → ℕ
  | .partZone p z, .node n => if C.zone n = z ∧ n ∈ α' p then 1 else 0
  | u, v => C.flowCap s u v

/-- The restricted flow network `G_{|α'}` from Section 2.2 (`main.tex`, line 220). -/
def Cluster.restrictedNetwork {Node Zone Part : Type*}
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) (α' : Part → Finset Node) :
    Network (Vertex Node Zone Part) where
  cap := C.restrictedCap s α'
  s := .source
  t := .sink

@[simp]
theorem Cluster.restrictedNetwork_s {Node Zone Part : Type*}
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) (α' : Part → Finset Node) :
    (C.restrictedNetwork s α').s = .source := by rfl

@[simp]
theorem Cluster.restrictedNetwork_t {Node Zone Part : Type*}
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) (α' : Part → Finset Node) :
    (C.restrictedNetwork s α').t = .sink := by rfl

theorem Cluster.restrictedCap_le_flowCap {Node Zone Part : Type*}
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) (α' : Part → Finset Node)
    (u v : Vertex Node Zone Part) :
    (C.restrictedNetwork s α').cap u v ≤ (C.flowNetwork s).cap u v := by
  cases u <;> cases v <;>
    simp only [Cluster.restrictedNetwork, Cluster.flowNetwork, Cluster.restrictedCap,
      Cluster.flowCap]
  case partZone.node p z n =>
    by_cases hz : C.zone n = z <;> by_cases hn : n ∈ α' p <;> simp [hz, hn]
  all_goals exact le_rfl

/-! ### Flow-to-Assignment Correspondence -/

/-- Reconstruct the partition assignment `α` from a flow `f` in `G(s)` by collecting all nodes `n`
whose arc `(x_{p, z_n}, n)` carries positive (unit) flow (`main.tex`, Section 2.1). -/
def Cluster.assignmentOfFlow {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow) :
    Part → Finset Node :=
  fun p ↦ Finset.univ.filter fun n : Node ↦ f (.partZone p (C.zone n)) (.node n) = 1

theorem Cluster.mem_assignmentOfFlow_iff {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow) (p : Part) (n : Node) :
    n ∈ C.assignmentOfFlow f p ↔ f (.partZone p (C.zone n)) (.node n) = 1 := by
  simp [Cluster.assignmentOfFlow]

theorem Cluster.flow_partZone_node_le_one {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (p : Part) (z : Zone) (n : Node) :
    f (.partZone p z) (.node n) ≤ 1 := by
  have h := f.le_cap (.partZone p z) (.node n)
  simp only [Cluster.flowNetwork_cap_partZone_node] at h
  split_ifs at h <;> omega

theorem Cluster.card_assignmentOfFlow_eq_sum {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow) (p : Part) :
    (C.assignmentOfFlow f p).card = ∑ n : Node, f (.partZone p (C.zone n)) (.node n) := by
  simp only [Cluster.assignmentOfFlow, Finset.card_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hle := C.flow_partZone_node_le_one f p (C.zone n) n
  split_ifs with h1 <;> omega

/-- Flow `f` matches assignment `α` iff the saturated `(x_{p,z}, n)` arcs in `f` are exactly those
with `z = z_n` and `n ∈ α p` (`main.tex`, Proposition 1). -/
def Cluster.MatchesAssignment {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α : Part → Finset Node) : Prop :=
  ∀ p : Part, ∀ z : Zone, ∀ n : Node,
    f (.partZone p z) (.node n) = 1 ↔ z = C.zone n ∧ n ∈ α p

theorem Cluster.matchesAssignment_iff {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α : Part → Finset Node) :
    C.MatchesAssignment f α ↔
      ∀ p : Part, ∀ z : Zone, ∀ n : Node,
        f (.partZone p z) (.node n) = 1 ↔ z = C.zone n ∧ n ∈ α p := by rfl

theorem Cluster.matchesAssignment_iff_assignmentOfFlow_eq {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α : Part → Finset Node) :
    C.MatchesAssignment f α ↔ C.assignmentOfFlow f = α := by
  constructor
  · intro h
    funext p
    ext n
    simp [Cluster.mem_assignmentOfFlow_iff, h p (C.zone n) n]
  · intro h p z n
    subst h
    by_cases hz : z = C.zone n
    · subst hz
      simp [Cluster.mem_assignmentOfFlow_iff]
    · have h0 : f (.partZone p z) (.node n) = 0 := by
        have hle := f.le_cap (.partZone p z) (.node n)
        simp only [Cluster.flowNetwork_cap_partZone_node, Ne.symm hz, ↓reduceIte] at hle
        exact Nat.eq_zero_of_le_zero hle
      simp [hz, h0]

theorem Cluster.flow_partZone_node_eq_zero_of_ne_zone {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (p : Part) {z : Zone} {n : Node} (hz : C.zone n ≠ z) :
    f (.partZone p z) (.node n) = 0 := by
  have h := f.le_cap (.partZone p z) (.node n)
  simp only [Cluster.flowNetwork_cap_partZone_node, hz, ↓reduceIte] at h
  exact Nat.eq_zero_of_le_zero h

/-! ### Residual Weighted Graph `G_f`, Transfer Cost, and Cycle Augmentation -/

/-- Static per-unit arc cost on `G(s)` encoding transfer load relative to reference assignment `α'`:
an arc `(x_{p, z_n}, n)` has cost `-1` if `n ∈ α' p` and `+1` if `n ∉ α' p`; all other arcs have
cost `0`. Its residual cost equals the paper's residual weight `w` in `G_f` (Section 2.3). -/
def Cluster.transferCost {Node Zone Part : Type*}
    [DecidableEq Node] [DecidableEq Zone]
    (C : Cluster Node Zone Part) (α' : Part → Finset Node) :
    Vertex Node Zone Part → Vertex Node Zone Part → ℤ
  | .partZone p z, .node n => if C.zone n = z then (if n ∈ α' p then -1 else 1) else 0
  | _, _ => 0

@[simp]
theorem Cluster.transferCost_partZone_node {Node Zone Part : Type*}
    [DecidableEq Node] [DecidableEq Zone]
    (C : Cluster Node Zone Part) (α' : Part → Finset Node) (p : Part) (z : Zone) (n : Node) :
    C.transferCost α' (.partZone p z) (.node n) =
      if C.zone n = z then (if n ∈ α' p then -1 else 1) else 0 := by rfl

theorem Cluster.flowCost_transferCost_eq_sum {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α' : Part → Finset Node) :
    f.flowCost (C.transferCost α') =
      ∑ p : Part, ∑ n : Node,
        (f (.partZone p (C.zone n)) (.node n) : ℤ) * (if n ∈ α' p then (-1 : ℤ) else 1) := by
  unfold Network.Flow.flowCost
  rw [sum_vertex]
  have hzero :
      (∑ v : Vertex Node Zone Part, f .source v • C.transferCost α' .source v) = 0 ∧
      (∑ v : Vertex Node Zone Part, f .sink v • C.transferCost α' .sink v) = 0 ∧
      (∀ p, ∑ v : Vertex Node Zone Part, f (.partPos p) v • C.transferCost α' (.partPos p) v =
        0) ∧
      (∀ p, ∑ v : Vertex Node Zone Part, f (.partNeg p) v • C.transferCost α' (.partNeg p) v =
        0) ∧
      (∀ n, ∑ v : Vertex Node Zone Part, f (.node n) v • C.transferCost α' (.node n) v = 0) :=
    ⟨by simp [Cluster.transferCost], by simp [Cluster.transferCost],
     fun _ ↦ by simp [Cluster.transferCost], fun _ ↦ by simp [Cluster.transferCost],
     fun _ ↦ by simp [Cluster.transferCost]⟩
  simp only [hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2.1, hzero.2.2.2.2,
    Finset.sum_const_zero, add_zero, zero_add]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinner : ∀ z : Zone,
      (∑ v : Vertex Node Zone Part,
        f (.partZone p z) v • C.transferCost α' (.partZone p z) v) =
        ∑ n : Node,
          (f (.partZone p z) (.node n) : ℤ) *
            (if C.zone n = z then (if n ∈ α' p then (-1 : ℤ) else 1) else 0) := by
    intro z
    rw [sum_vertex]
    simp [Cluster.transferCost]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single (C.zone n) (fun z _ hz ↦ by simp [Ne.symm hz])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- The cost network `(G(s), transferCost C α')` with fixed flow value `val`, reusing
`Cslib.Algorithms.Lean.MaxFlow.CostNetwork.ofNetwork`. -/
def Cluster.transferCostNetwork {Node Zone Part : Type*}
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) (α' : Part → Finset Node) (val : ℤ) :
    CostNetwork (Vertex Node Zone Part) ℤ :=
  CostNetwork.ofNetwork (C.flowNetwork s) (C.transferCost α') val

theorem Cluster.transferCostNetwork_eq {Node Zone Part : Type*}
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) (α' : Part → Finset Node) (val : ℤ) :
    C.transferCostNetwork s α' val =
      CostNetwork.ofNetwork (C.flowNetwork s) (C.transferCost α') val := by rfl

/-- Distance `d(f, α')` between a flow `f` in `G(s)` and a reference assignment `α'`
(`main.tex`, Section 2.3, line 244): number of pairs `(p, n)` whose `(x_{p, z_n}, n)` arc status
differs from membership `n ∈ α' p`. -/
def Cluster.flowDist {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α' : Part → Finset Node) : ℕ :=
  assignmentDist (C.assignmentOfFlow f) α'

theorem Cluster.flowDist_eq_assignmentDist {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α' : Part → Finset Node) :
    C.flowDist f α' = assignmentDist (C.assignmentOfFlow f) α' := by rfl

/-- Distance `d(f, f')` between two flows `f` (in `G(s)`) and `f'` (in `G(s')`): number of arcs
`(x_{p, z_n}, n)` saturated in exactly one of `f` and `f'` (`main.tex`, Section 2.3, footnote 3).
-/
def Cluster.flowFlowDist {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s s' : ℕ}
    (f : (C.flowNetwork s).Flow) (f' : (C.flowNetwork s').Flow) : ℕ :=
  C.flowDist f (C.assignmentOfFlow f')

theorem Cluster.flowFlowDist_eq {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s s' : ℕ}
    (f : (C.flowNetwork s).Flow) (f' : (C.flowNetwork s').Flow) :
    C.flowFlowDist f f' = C.flowDist f (C.assignmentOfFlow f') := by rfl

/-- Explicit residual arc weight `w` in `G_f` from `main.tex`, Section 2.3 (lines 248–252):
`-1` on forward `(x_{p,z}, n)` or reverse `(n, x_{p,z})` arcs saturated in exactly one of `f, α'`;
`+1` on those arcs saturated in both or neither of `f, α'`; and `0` on all other arcs. -/
def Cluster.resGraphWeight {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α' : Part → Finset Node) (a : ResArc (Vertex Node Zone Part)) : ℤ :=
  match a with
  | ⟨.partZone p z, .node n, true⟩ =>
      if C.zone n = z then
        if (f (.partZone p z) (.node n) = 1) ≠ (n ∈ α' p) then -1 else 1
      else 0
  | ⟨.node n, .partZone p z, false⟩ =>
      if C.zone n = z then
        if (f (.partZone p z) (.node n) = 1) ≠ (n ∈ α' p) then -1 else 1
      else 0
  | _ => 0

theorem Cluster.resGraphWeight_eq_resCost {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α' : Part → Finset Node) {a : ResArc (Vertex Node Zone Part)}
    (ha : 0 < (f.toCostFlow (C.transferCost α')).resCap a) :
    C.resGraphWeight f α' a = (C.transferCostNetwork s α' f.value).resCost a := by
  rcases a with ⟨u, v, b⟩
  cases b with
  | true =>
    have hlt : f u v < (C.flowNetwork s).cap u v := by
      simp only [CostNetwork.Flow.resCap, Network.Flow.toCostFlow,
        Network.Flow.toCostFlowOfVal_apply, CostNetwork.ofNetwork, ↓reduceIte] at ha
      omega
    cases u <;> cases v <;>
      simp only [Cluster.resGraphWeight, Cluster.transferCostNetwork, CostNetwork.resCost,
        CostNetwork.ofNetwork, Cluster.transferCost, ↓reduceIte]
    case partZone.node p z n =>
      simp only [Cluster.flowNetwork_cap_partZone_node] at hlt
      by_cases hzn : C.zone n = z
      · simp only [hzn, ↓reduceIte] at hlt ⊢
        have hf0 : f (.partZone p z) (.node n) = 0 := by omega
        by_cases hn : n ∈ α' p <;> simp [hf0, hn]
      · simp [hzn] at hlt
  | false =>
    have hpos : 0 < f v u := by
      simpa [CostNetwork.Flow.resCap, Network.Flow.toCostFlow] using ha
    cases u <;> cases v <;>
      simp only [Cluster.resGraphWeight, Cluster.transferCostNetwork, CostNetwork.resCost,
        CostNetwork.ofNetwork, Cluster.transferCost, Bool.false_eq_true, ↓reduceIte, neg_zero]
    case node.partZone n p z =>
      have hle := f.le_cap (.partZone p z) (.node n)
      simp only [Cluster.flowNetwork_cap_partZone_node] at hle
      by_cases hzn : C.zone n = z
      · simp only [hzn, ↓reduceIte] at hle ⊢
        have hf1 : f (.partZone p z) (.node n) = 1 := by omega
        by_cases hn : n ∈ α' p <;> simp [hf1, hn]
      · simp [hzn] at hle
        omega

theorem Cluster.exists_node_of_resGraphWeight_ne_zero {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α' : Part → Finset Node) {a : ResArc (Vertex Node Zone Part)}
    (hne : C.resGraphWeight f α' a ≠ 0) :
    (∃ n : Node, a.src = .node n) ∨ (∃ n : Node, a.dst = .node n) := by
  rcases a with ⟨u, v, b⟩
  cases b with
  | true =>
    cases u <;> cases v <;> simp [Cluster.resGraphWeight] at hne
    exact Or.inr ⟨_, rfl⟩
  | false =>
    cases u <;> cases v <;> simp [Cluster.resGraphWeight] at hne
    exact Or.inl ⟨_, rfl⟩

/-- Total weight `w(γ)` of a list of residual arcs `γ` in `G_f` (`main.tex`, Section 2.3). -/
def Cluster.cycleWeight {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α' : Part → Finset Node) (γ : List (ResArc (Vertex Node Zone Part))) : ℤ :=
  (γ.map (C.resGraphWeight f α')).sum

theorem Cluster.cycleWeight_eq_sum_map {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α' : Part → Finset Node) (γ : List (ResArc (Vertex Node Zone Part))) :
    C.cycleWeight f α' γ = (γ.map (C.resGraphWeight f α')).sum := by rfl

theorem Cluster.cycleWeight_eq_zero_of_forall_zero {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (α' : Part → Finset Node) {γ : List (ResArc (Vertex Node Zone Part))}
    (h0 : ∀ a ∈ γ, C.resGraphWeight f α' a = 0) :
    C.cycleWeight f α' γ = 0 := by
  rw [Cluster.cycleWeight_eq_sum_map, List.map_congr_left (g := fun _ ↦ (0 : ℤ)) h0]
  simp

/-- Residual arc weight `w` in `G_f` with respect to a reference flow `f'`. -/
def Cluster.resGraphWeightOfFlow {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s s' : ℕ}
    (f : (C.flowNetwork s).Flow) (f' : (C.flowNetwork s').Flow)
    (a : ResArc (Vertex Node Zone Part)) : ℤ :=
  C.resGraphWeight f (C.assignmentOfFlow f') a

/-- Total weight `w(γ)` of a cycle `γ` in `G_f` with respect to a reference flow `f'`. -/
def Cluster.cycleWeightOfFlow {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s s' : ℕ}
    (f : (C.flowNetwork s).Flow) (f' : (C.flowNetwork s').Flow)
    (γ : List (ResArc (Vertex Node Zone Part))) : ℤ :=
  C.cycleWeight f (C.assignmentOfFlow f') γ

theorem Cluster.cycleWeightOfFlow_eq {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s s' : ℕ}
    (f : (C.flowNetwork s).Flow) (f' : (C.flowNetwork s').Flow)
    (γ : List (ResArc (Vertex Node Zone Part))) :
    C.cycleWeightOfFlow f f' γ = C.cycleWeight f (C.assignmentOfFlow f') γ := by rfl

/-- A residual walk in `G_f` from `u` to `v` (using zero-cost embedding into `CostNetwork`). -/
def Cluster.IsResidualWalk {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (u v : Vertex Node Zone Part) (arcs : List (ResArc (Vertex Node Zone Part))) : Prop :=
  (f.toCostFlow (fun _ _ ↦ (0 : ℤ))).IsResWalk u v arcs

@[simp]
theorem Cluster.isResidualWalk_nil_iff {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (u v : Vertex Node Zone Part) :
    C.IsResidualWalk f u v [] ↔ u = v := by rfl

theorem Cluster.isResidualWalk_cons_iff {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (u v : Vertex Node Zone Part) (a : ResArc (Vertex Node Zone Part))
    (rest : List (ResArc (Vertex Node Zone Part))) :
    C.IsResidualWalk f u v (a :: rest) ↔
      a.src = u ∧ 0 < (f.toCostFlow (fun _ _ ↦ (0 : ℤ))).resCap a ∧
        C.IsResidualWalk f a.dst v rest := by rfl

theorem Cluster.isResidualWalk_fwd_cons {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    {u w v : Vertex Node Zone Part} {rest : List (ResArc (Vertex Node Zone Part))}
    (hlt : f u w < (C.flowNetwork s).cap u w) (hrest : C.IsResidualWalk f w v rest) :
    C.IsResidualWalk f u v (⟨u, w, true⟩ :: rest) :=
  ⟨rfl, by simp [CostNetwork.Flow.resCap, Network.Flow.toCostFlow, CostNetwork.ofNetwork]; omega,
    hrest⟩

theorem Cluster.isResidualWalk_bwd_cons {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    {u w v : Vertex Node Zone Part} {rest : List (ResArc (Vertex Node Zone Part))}
    (hpos : 0 < f w u) (hrest : C.IsResidualWalk f w v rest) :
    C.IsResidualWalk f u v (⟨u, w, false⟩ :: rest) :=
  ⟨rfl, by simpa [CostNetwork.Flow.resCap, Network.Flow.toCostFlow] using hpos, hrest⟩

/-- A simple directed path in `G_f` from `u` to `v`: a residual walk whose visited vertices
`arcs.map ResArc.src ++ [v]` are pairwise distinct. -/
def Cluster.IsResidualSimplePath {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (u v : Vertex Node Zone Part) (arcs : List (ResArc (Vertex Node Zone Part))) : Prop :=
  C.IsResidualWalk f u v arcs ∧ (arcs.map ResArc.src ++ [v]).Nodup

theorem Cluster.isResidualSimplePath_iff {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (u v : Vertex Node Zone Part) (arcs : List (ResArc (Vertex Node Zone Part))) :
    C.IsResidualSimplePath f u v arcs ↔
      C.IsResidualWalk f u v arcs ∧ (arcs.map ResArc.src ++ [v]).Nodup := by rfl

/-- A simple directed cycle `γ` in `G_f` (`main.tex`, Section 2.3): nonempty closed residual walk
with pairwise distinct vertices. -/
def Cluster.IsResidualSimpleCycle {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (γ : List (ResArc (Vertex Node Zone Part))) : Prop :=
  (f.toCostFlow (fun _ _ ↦ (0 : ℤ))).IsResCycle γ

theorem Cluster.isResidualSimpleCycle_nil_iff {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow) :
    C.IsResidualSimpleCycle f [] ↔ False := by rfl

theorem Cluster.isResidualSimpleCycle_cons_iff {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (a : ResArc (Vertex Node Zone Part)) (rest : List (ResArc (Vertex Node Zone Part))) :
    C.IsResidualSimpleCycle f (a :: rest) ↔
      C.IsResidualWalk f a.src a.src (a :: rest) ∧ ((a :: rest).map ResArc.src).Nodup := by rfl

theorem Cluster.isResidualWalk_iff_toCostFlow {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (cost : Vertex Node Zone Part → Vertex Node Zone Part → ℤ)
    {u v : Vertex Node Zone Part} {arcs : List (ResArc (Vertex Node Zone Part))} :
    C.IsResidualWalk f u v arcs ↔ (f.toCostFlow cost).IsResWalk u v arcs := by
  induction arcs generalizing u with
  | nil => rfl
  | cons a rest ih =>
    simp only [Cluster.IsResidualWalk, CostNetwork.Flow.IsResWalk] at ih ⊢
    have hcap : (f.toCostFlow (fun _ _ ↦ (0 : ℤ))).resCap a = (f.toCostFlow cost).resCap a := by
      cases a.isFwd <;> rfl
    rw [hcap, ih]

theorem Cluster.isResidualSimpleCycle_iff_toCostFlow {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (cost : Vertex Node Zone Part → Vertex Node Zone Part → ℤ)
    {γ : List (ResArc (Vertex Node Zone Part))} :
    C.IsResidualSimpleCycle f γ ↔ (f.toCostFlow cost).IsResCycle γ := by
  cases γ with
  | nil => rfl
  | cons a rest =>
    simp only [Cluster.IsResidualSimpleCycle, CostNetwork.Flow.IsResCycle]
    rw [← C.isResidualWalk_iff_toCostFlow f cost]
    rfl

/-- Push one unit of flow around a simple cycle `γ` in `G_f`, yielding the flow `f + γ` on `G(s)`
(`main.tex`, Section 2.3, line 254). -/
def Cluster.pushCycle {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (γ : List (ResArc (Vertex Node Zone Part))) (hγ : C.IsResidualSimpleCycle f γ) :
    (C.flowNetwork s).Flow :=
  ((f.toCostFlow (fun _ _ ↦ (0 : ℤ))).cancelCycle γ hγ 1 fun _ ha ↦
    Nat.succ_le_of_lt (CostNetwork.Flow.pos_resCap_of_mem_isResCycle hγ ha)).toNetworkFlow

theorem Cluster.pushCycle_value {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (γ : List (ResArc (Vertex Node Zone Part))) (hγ : C.IsResidualSimpleCycle f γ) :
    (C.pushCycle f γ hγ).value = f.value := by
  simp [Cluster.pushCycle, Cluster.flowNetwork]

theorem Cluster.pushCycle_flowCost {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} (f : (C.flowNetwork s).Flow)
    (cost : Vertex Node Zone Part → Vertex Node Zone Part → ℤ)
    (γ : List (ResArc (Vertex Node Zone Part))) (hγ : C.IsResidualSimpleCycle f γ)
    (hγ' : (f.toCostFlow cost).IsResCycle γ)
    (h1 : ∀ a ∈ γ, 1 ≤ (f.toCostFlow cost).resCap a) :
    (C.pushCycle f γ hγ).flowCost cost =
      ((f.toCostFlow cost).cancelCycle γ hγ' 1 h1).totalCost := by
  rfl

theorem Cluster.pushCycle_isMaxFlow {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) {s : ℕ} {f : (C.flowNetwork s).Flow}
    (hf : f.IsMaxFlow) (γ : List (ResArc (Vertex Node Zone Part)))
    (hγ : C.IsResidualSimpleCycle f γ) :
    (C.pushCycle f γ hγ).IsMaxFlow := by
  intro g
  rw [C.pushCycle_value f γ hγ]
  exact hf g

/-- Output of **Algorithm 3 (`Minimize Transfer Load`)**: an optimal maximum flow, certifying
complementary-slackness potentials, and the number of negative-cycle cancellations performed. -/
structure TransferMinOutput {Node Zone Part : Type*}
    [Fintype Node] [Fintype Zone] [Fintype Part]
    [DecidableEq Zone] [DecidableEq Part]
    (C : Cluster Node Zone Part) (s : ℕ) where
  /-- Optimal flow minimizing transfer distance `d(·, α')`. -/
  flow : (C.flowNetwork s).Flow
  /-- Complementary-slackness potentials certifying optimality. -/
  potential : Vertex Node Zone Part → ℤ
  /-- Number of negative-cycle cancellation iterations executed. -/
  cancellations : ℕ

end Papers.arxiv_2302_13798
