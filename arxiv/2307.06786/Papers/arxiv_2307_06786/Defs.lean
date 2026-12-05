module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathleen O'Hara, Dennis Stanton, "Notes for
   Neighborly Partitions", arXiv:2307.06786v1, https://arxiv.org/abs/2307.06786v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.NumberTheory.QSeries.AndrewsBivariate

/-!
# Definitions and Examples for Neighborly Partitions (`arXiv:2307.06786`, §§2–4)

This module formalizes the foundational definitions and examples of Kathleen O'Hara and Dennis
Stanton, *Notes for Neighborly Partitions* (`arXiv:2307.06786`):

1. **Definition 2.1 (`IsNeighborlyPartition`, `NeighborlyPair`)**: neighborly integer partitions
   on `Nat.Partition N` (multiplicities at most `2` and every part within distance `1` of another
   part) and their canonical ordered-pair representation `λ = (μ₁, μ₂)` of distinct partitions with
   `μ₂ ⊆ μ₁`, together with the singleton property (`main.tex:117`) and **Example 2.2**.
2. **Definition 2.3 (`GraphVertex`, `partitionGraph`)**: the simple graph `G_λ` of a neighborly
   partition `λ = (μ₁, μ₂)` with backbone edges along consecutive runs of `μ₁` and hanging edges
   connecting equal parts between `μ₁` and `μ₂`, together with **Example 2.4**.
3. **Definition 2.5 (`vertexSpanningEdgeSets`, `graphSignature`)**: vertex-spanning forests
   `VS(G_λ)` and the signed sum `signature(G_λ) = ∑_{H ∈ VS(G_λ)} (-1)^{#edges(H)}`, together with
   **Example 2.6**.
4. **Definition 2.7 (`chainMu1`, `chainGraph`, `chainSign`)**: the chain partition
   `λ_n = (1, 2, …, n + 1)` whose graph `G_{λ_n}` is a chain with `n` edges and signature `B_n`.
5. **Definition 2.13 (`runsOf`, `sigChainList`, `sigComponent`, `sigMultiset`)**: the runs
   (connected components) of `μ₁`, the component signature multiset `SIG(c)`, and the total
   signature multiset `SIG(G_λ)`, together with **Example 2.14** (`\label{examnotneigh}`) and
   **Remark 2.15**.
6. **Definitions 3.1 & 3.3 (`IsAdmissible`, `partitionSign`)**: admissible neighborly partitions
   (no element of `SIG(G_λ)` divisible by `3`) and their sign `(-1)^{t + s}`, together with
   **Example 3.2** and **Example 3.5** (`N = 8`).
7. **Definition 4.1 (`admNeighborlyWithParts`, `gfParts`, `gfBivariate`)**: the generating function
   `GF_n(q)` for signed admissible neighborly partitions with `n` parts and the bivariate
   generating function `GF(x, q) = ∑_{n=0}^∞ GF_n(q) x^n`.
-/

public section

namespace Papers.arxiv_2307_06786

open scoped BigOperators PowerSeries

/-! ## §2.1 Neighborly Partitions and the Ordered-Pair Representation -/

/-- **Definition 2.1 (`main.tex:97-101`)**: An integer partition `p : Nat.Partition N` is
**neighborly** if every part has multiplicity at most `2` and for every part `x ∈ p.parts`, there
is another part `y ∈ p.parts.erase x` (at a distinct index) with `|x - y| ≤ 1`. -/
def IsNeighborlyPartition {N : ℕ} (p : Nat.Partition N) : Prop :=
  (∀ x, Multiset.count x p.parts ≤ 2) ∧
  (∀ x ∈ p.parts, ∃ y ∈ p.parts.erase x, y ≤ x + 1 ∧ x ≤ y + 1)

/-- Definitional expansion of `IsNeighborlyPartition`. -/
theorem isNeighborlyPartition_def {N : ℕ} (p : Nat.Partition N) :
    IsNeighborlyPartition p ↔
      (∀ x, Multiset.count x p.parts ≤ 2) ∧
      (∀ x ∈ p.parts, ∃ y ∈ p.parts.erase x, y ≤ x + 1 ∧ x ≤ y + 1) := by
  rfl

/-- **Ordered-pair predicate (`main.tex:103-105, 117`)**: A pair `(mu1, mu2)` of finite sets of
natural numbers represents a neighborly partition `λ = (μ₁, μ₂)` if `μ₁` consists of positive
parts, `μ₂ ⊆ μ₁`, and every singleton run in `μ₁` (i.e., `x ∈ μ₁` with `x - 1 ∉ μ₁` and
`x + 1 ∉ μ₁`) belongs to `μ₂`. -/
@[expose]
def IsNeighborlyPairData (mu1 mu2 : Finset ℕ) : Prop :=
  (∀ x ∈ mu1, 0 < x) ∧
  mu2 ⊆ mu1 ∧
  (∀ x ∈ mu1, x - 1 ∉ mu1 → x + 1 ∉ mu1 → x ∈ mu2)

/-- Decidability of `IsNeighborlyPairData`. -/
instance instDecidableIsNeighborlyPairData (mu1 mu2 : Finset ℕ) :
    Decidable (IsNeighborlyPairData mu1 mu2) :=
  inferInstanceAs (Decidable ((∀ x ∈ mu1, 0 < x) ∧ mu2 ⊆ mu1 ∧
    (∀ x ∈ mu1, x - 1 ∉ mu1 → x + 1 ∉ mu1 → x ∈ mu2)))

/-- Definitional expansion of `IsNeighborlyPairData`. -/
@[simp] theorem isNeighborlyPairData_iff (mu1 mu2 : Finset ℕ) :
    IsNeighborlyPairData mu1 mu2 ↔
      (∀ x ∈ mu1, 0 < x) ∧
      mu2 ⊆ mu1 ∧
      (∀ x ∈ mu1, x - 1 ∉ mu1 → x + 1 ∉ mu1 → x ∈ mu2) := by
  rfl

/-- **Ordered-pair representation of a neighborly partition (`main.tex:103-105`)**:
`λ = (μ₁, μ₂)` where `μ₁` is a distinct partition (parts of multiplicity `≥ 1`) and `μ₂ ⊆ μ₁` is
a distinct partition (parts of multiplicity `2`). -/
@[ext]
structure NeighborlyPair where
  /-- Distinct parts occurring with multiplicity at least `1` (`μ₁`). -/
  mu1 : Finset ℕ
  /-- Distinct parts occurring with multiplicity `2` (`μ₂`). -/
  mu2 : Finset ℕ
  /-- Every part in `μ₁` is positive. -/
  pos_mu1 : ∀ x ∈ mu1, 0 < x
  /-- `μ₂` is a subset of `μ₁`. -/
  mu2_subset : mu2 ⊆ mu1
  /-- Singleton run condition (`main.tex:117`): if `x ∈ μ₁` has neither `x - 1 ∈ μ₁` nor
  `x + 1 ∈ μ₁`, then `x ∈ μ₂`. -/
  singleton_mem_mu2 : ∀ x ∈ mu1, x - 1 ∉ mu1 → x + 1 ∉ mu1 → x ∈ mu2
  deriving DecidableEq

/-- Every part of `μ₂` in a `NeighborlyPair` is positive. -/
theorem NeighborlyPair.pos_mu2 (p : NeighborlyPair) {x : ℕ} (hx : x ∈ p.mu2) : 0 < x :=
  p.pos_mu1 x (p.mu2_subset hx)

/-- `0` is never in `p.mu1`. -/
@[simp] theorem NeighborlyPair.zero_notMem_mu1 (p : NeighborlyPair) : 0 ∉ p.mu1 :=
  fun h ↦ Nat.lt_irrefl 0 (p.pos_mu1 0 h)

/-- `0` is never in `p.mu2`. -/
@[simp] theorem NeighborlyPair.zero_notMem_mu2 (p : NeighborlyPair) : 0 ∉ p.mu2 :=
  fun h ↦ Nat.lt_irrefl 0 (p.pos_mu2 h)

/-- A `NeighborlyPair` satisfies `IsNeighborlyPairData`. -/
theorem NeighborlyPair.isNeighborlyPairData (p : NeighborlyPair) :
    IsNeighborlyPairData p.mu1 p.mu2 :=
  ⟨p.pos_mu1, p.mu2_subset, p.singleton_mem_mu2⟩

/-- The multiset of all parts of `p = (μ₁, μ₂)`. -/
@[expose]
def NeighborlyPair.partsMultiset (p : NeighborlyPair) : Multiset ℕ :=
  p.mu1.val + p.mu2.val

/-- Definitional formula for `NeighborlyPair.partsMultiset`. -/
theorem NeighborlyPair.partsMultiset_def (p : NeighborlyPair) :
    p.partsMultiset = p.mu1.val + p.mu2.val := by
  rfl

/-- The total number of parts of `p = (μ₁, μ₂)` (`|μ₁| + |μ₂|`). -/
@[expose]
def NeighborlyPair.numParts (p : NeighborlyPair) : ℕ :=
  p.mu1.card + p.mu2.card

/-- Definitional formula for `NeighborlyPair.numParts`. -/
@[simp] theorem NeighborlyPair.numParts_def (p : NeighborlyPair) :
    p.numParts = p.mu1.card + p.mu2.card := by
  rfl

/-- The sum of all parts `|λ|` of `p = (μ₁, μ₂)`. -/
@[expose]
def NeighborlyPair.weight (p : NeighborlyPair) : ℕ :=
  (∑ x ∈ p.mu1, x) + ∑ x ∈ p.mu2, x

/-- Definitional formula for `NeighborlyPair.weight`. -/
@[simp] theorem NeighborlyPair.weight_def (p : NeighborlyPair) :
    p.weight = (∑ x ∈ p.mu1, x) + ∑ x ∈ p.mu2, x := by
  rfl

/-- The empty neighborly partition `λ = (∅, ∅)`. -/
@[expose]
def NeighborlyPair.empty : NeighborlyPair where
  mu1 := ∅
  mu2 := ∅
  pos_mu1 := by simp
  mu2_subset := Finset.Subset.refl _
  singleton_mem_mu2 := by simp

@[simp] theorem NeighborlyPair.empty_mu1 : NeighborlyPair.empty.mu1 = ∅ := by rfl
@[simp] theorem NeighborlyPair.empty_mu2 : NeighborlyPair.empty.mu2 = ∅ := by rfl
theorem NeighborlyPair.empty_numParts : NeighborlyPair.empty.numParts = 0 := by rfl
theorem NeighborlyPair.empty_weight : NeighborlyPair.empty.weight = 0 := by rfl

/-- Conversion from `p : NeighborlyPair` to `Nat.Partition p.weight`. -/
def NeighborlyPair.toPartition (p : NeighborlyPair) : Nat.Partition p.weight where
  parts := p.partsMultiset
  parts_pos {x} hx := by
    rw [partsMultiset_def, Multiset.mem_add] at hx
    exact hx.elim (p.pos_mu1 x) (fun h ↦ p.pos_mu2 h)
  parts_sum := by
    rw [partsMultiset_def, Multiset.sum_add, weight_def]
    simp only [Finset.sum, Multiset.map_id']

@[simp] theorem NeighborlyPair.toPartition_parts (p : NeighborlyPair) :
    p.toPartition.parts = p.mu1.val + p.mu2.val := by
  rfl

/-- Every `NeighborlyPair` gives a neighborly `Nat.Partition` (`IsNeighborlyPartition`). -/
theorem NeighborlyPair.isNeighborlyPartition_toPartition (p : NeighborlyPair) :
    IsNeighborlyPartition p.toPartition := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [toPartition_parts, Multiset.count_add]
    have h1 : Multiset.count x p.mu1.val ≤ 1 := Multiset.nodup_iff_count_le_one.mp p.mu1.nodup x
    have h2 : Multiset.count x p.mu2.val ≤ 1 := Multiset.nodup_iff_count_le_one.mp p.mu2.nodup x
    omega
  · rw [toPartition_parts, Multiset.mem_add] at hx
    have hx1 : x ∈ p.mu1 := hx.elim id (fun h ↦ p.mu2_subset h)
    by_cases hprev : x - 1 ∈ p.mu1
    · refine ⟨x - 1, ?_, by omega, by omega⟩
      have hne : x - 1 ≠ x := by have := p.pos_mu1 x hx1; omega
      rw [toPartition_parts, Multiset.mem_erase_of_ne hne, Multiset.mem_add]
      exact Or.inl hprev
    · by_cases hnext : x + 1 ∈ p.mu1
      · refine ⟨x + 1, ?_, by omega, by omega⟩
        rw [toPartition_parts, Multiset.mem_erase_of_ne (by omega), Multiset.mem_add]
        exact Or.inl hnext
      · have hx2 : x ∈ p.mu2 := p.singleton_mem_mu2 x hx1 hprev hnext
        refine ⟨x, ?_, by omega, by omega⟩
        have hc1 : 1 ≤ Multiset.count x p.mu1.val := Multiset.count_pos.mpr hx1
        have hc2 : 1 ≤ Multiset.count x p.mu2.val := Multiset.count_pos.mpr hx2
        rw [toPartition_parts, ← Multiset.count_pos, Multiset.count_erase_self,
          Multiset.count_add]
        omega

/-- Conversion from a neighborly `Nat.Partition N` to `NeighborlyPair`. -/
def NeighborlyPair.ofPartition {N : ℕ} (π : Nat.Partition N) (h : IsNeighborlyPartition π) :
    NeighborlyPair where
  mu1 := π.parts.toFinset
  mu2 := π.parts.toFinset.filter fun x ↦ 2 ≤ Multiset.count x π.parts
  pos_mu1 x hx := π.parts_pos (Multiset.mem_toFinset.mp hx)
  mu2_subset := Finset.filter_subset _ _
  singleton_mem_mu2 x hx1 hprev hnext := by
    rw [Finset.mem_filter]
    refine ⟨hx1, ?_⟩
    obtain ⟨y, hy, hyle, hxle⟩ := h.2 x (Multiset.mem_toFinset.mp hx1)
    have hy_mem : y ∈ π.parts.toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hy)
    have hyx : y = x := by
      have : y = x - 1 ∨ y = x ∨ y = x + 1 := by omega
      rcases this with rfl | rfl | rfl
      · exact False.elim (hprev hy_mem)
      · rfl
      · exact False.elim (hnext hy_mem)
    subst hyx
    have hc : 0 < Multiset.count y (π.parts.erase y) := Multiset.count_pos.mpr hy
    rw [Multiset.count_erase_self] at hc
    omega

/-- **Example 2.2 (`main.tex:106-111`)**: The neighborly partition
`λ = (1, 2, 3, 3, 6, 6, 8, 8, 9, 9, 14, 14)` corresponds to the pair
`((1, 2, 3, 6, 8, 9, 14), (3, 6, 8, 9, 14))`. -/
@[expose]
def example2_2Pair : NeighborlyPair where
  mu1 := {1, 2, 3, 6, 8, 9, 14}
  mu2 := {3, 6, 8, 9, 14}
  pos_mu1 := by decide
  mu2_subset := by decide
  singleton_mem_mu2 := by decide

theorem example2_2Pair_numParts : example2_2Pair.numParts = 12 := by decide

theorem example2_2Pair_weight : example2_2Pair.weight = 83 := by decide

/-! ## §2.2 The Graph `G_λ` and Vertex Spanning Forests -/

/-- The vertex type of the graph `G_λ` for `(μ₁, μ₂)`: `Sum.inl x` is the backbone vertex for
`x ∈ μ₁`, and `Sum.inr y` is the hanging vertex for `y ∈ μ₂`. -/
abbrev GraphVertex (mu1 mu2 : Finset ℕ) : Type :=
  {x : ℕ // x ∈ mu1} ⊕ {y : ℕ // y ∈ mu2}

/-- Backbone adjacency in `G_λ` (`main.tex:122-124`): consecutive parts in runs of `μ₁`. -/
@[expose]
def IsBackboneAdj {mu1 mu2 : Finset ℕ} (u v : GraphVertex mu1 mu2) : Prop :=
  ∃ (x y : {x : ℕ // x ∈ mu1}),
    u = Sum.inl x ∧ v = Sum.inl y ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)

/-- Hanging-edge adjacency in `G_λ` (`main.tex:124-125`): edge between equal parts in `μ₁` and
`μ₂`. -/
@[expose]
def IsHangingAdj {mu1 mu2 : Finset ℕ} (u v : GraphVertex mu1 mu2) : Prop :=
  (∃ (x : {x : ℕ // x ∈ mu1}) (y : {y : ℕ // y ∈ mu2}),
    u = Sum.inl x ∧ v = Sum.inr y ∧ x.1 = y.1) ∨
  (∃ (x : {y : ℕ // y ∈ mu2}) (y : {x : ℕ // x ∈ mu1}),
    u = Sum.inr x ∧ v = Sum.inl y ∧ x.1 = y.1)

instance instDecidableIsBackboneAdj {mu1 mu2 : Finset ℕ} (u v : GraphVertex mu1 mu2) :
    Decidable (IsBackboneAdj u v) :=
  inferInstanceAs (Decidable (∃ (x y : {x : ℕ // x ∈ mu1}),
    u = Sum.inl x ∧ v = Sum.inl y ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1)))

instance instDecidableIsHangingAdj {mu1 mu2 : Finset ℕ} (u v : GraphVertex mu1 mu2) :
    Decidable (IsHangingAdj u v) :=
  inferInstanceAs (Decidable ((∃ (x : {x : ℕ // x ∈ mu1}) (y : {y : ℕ // y ∈ mu2}),
    u = Sum.inl x ∧ v = Sum.inr y ∧ x.1 = y.1) ∨
  (∃ (x : {y : ℕ // y ∈ mu2}) (y : {x : ℕ // x ∈ mu1}),
    u = Sum.inr x ∧ v = Sum.inl y ∧ x.1 = y.1)))

/-- **Definition 2.3 (`main.tex:122-125`)**: The simple graph `G_λ` of `λ = (μ₁, μ₂)` with
backbone edges along consecutive parts of `μ₁` and hanging edges between equal parts in `μ₁` and
`μ₂`. -/
@[expose]
def partitionGraph (mu1 mu2 : Finset ℕ) : SimpleGraph (GraphVertex mu1 mu2) where
  Adj u v := IsBackboneAdj u v ∨ IsHangingAdj u v
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨x, y, rfl, rfl, hxy⟩ | (⟨x, y, rfl, rfl, hxy⟩ | ⟨x, y, rfl, rfl, hxy⟩)
    · exact Or.inl ⟨y, x, rfl, rfl, hxy.symm⟩
    · exact Or.inr (Or.inr ⟨y, x, rfl, rfl, hxy.symm⟩)
    · exact Or.inr (Or.inl ⟨y, x, rfl, rfl, hxy.symm⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨x, y, hu, hv, hxy⟩ | (⟨x, y, hu, hv, _⟩ | ⟨x, y, hu, hv, _⟩)
    · cases hu.symm.trans hv; omega
    · exact Sum.inl_ne_inr (hu.symm.trans hv)
    · exact Sum.inr_ne_inl (hu.symm.trans hv)⟩

instance instDecidableRelPartitionGraphAdj (mu1 mu2 : Finset ℕ) :
    DecidableRel (partitionGraph mu1 mu2).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (IsBackboneAdj u v ∨ IsHangingAdj u v))

@[simp] theorem partitionGraph_adj {mu1 mu2 : Finset ℕ} (u v : GraphVertex mu1 mu2) :
    (partitionGraph mu1 mu2).Adj u v ↔ IsBackboneAdj u v ∨ IsHangingAdj u v := by
  rfl

/-- **Definition 2.5 (`main.tex:145-151`)**: The finite set `VS(G)` of vertex-spanning edge sets
of an acyclic graph `G : SimpleGraph V`, consisting of all edge subsets `E ⊆ G.edgeFinset` such
that every vertex `v : V` is incident to at least one edge `e ∈ E`. -/
@[expose]
def vertexSpanningEdgeSets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter fun E ↦ ∀ v : V, ∃ e ∈ E, v ∈ e

@[simp] theorem mem_vertexSpanningEdgeSets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {E : Finset (Sym2 V)} :
    E ∈ vertexSpanningEdgeSets G ↔ E ⊆ G.edgeFinset ∧ ∀ v : V, ∃ e ∈ E, v ∈ e := by
  rw [vertexSpanningEdgeSets, Finset.mem_filter, Finset.mem_powerset]

/-- **Definition 2.5 (`main.tex:145-151`)**: The **signature** of a graph `G`,
`signature(G) = ∑_{H ∈ VS(G)} (-1)^{#edges(H)}`. -/
@[expose]
def graphSignature {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  ∑ E ∈ vertexSpanningEdgeSets G, (-1 : ℤ) ^ E.card

/-- Definitional formula for `graphSignature`. -/
theorem graphSignature_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphSignature G = ∑ E ∈ vertexSpanningEdgeSets G, (-1 : ℤ) ^ E.card := by
  rfl

/-- The signature of the graph `G_λ` associated to a neighborly pair `λ = (μ₁, μ₂)`. -/
@[expose]
def NeighborlyPair.signature (p : NeighborlyPair) : ℤ :=
  graphSignature (partitionGraph p.mu1 p.mu2)

/-- Definitional formula for `NeighborlyPair.signature`. -/
@[simp] theorem NeighborlyPair.signature_def (p : NeighborlyPair) :
    p.signature = graphSignature (partitionGraph p.mu1 p.mu2) := by
  rfl

/-- **Definition 2.7 (`main.tex:161-162`)**: The distinct part set `λ_n = {1, 2, …, n + 1}` whose
graph `G_{λ_n}` is a chain with `n` edges. -/
@[expose]
def chainMu1 (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 (n + 1)

/-- The chain graph `G_{λ_n}` with `n` edges and `n + 1` vertices (`main.tex:161-162`). -/
@[expose]
def chainGraph (n : ℕ) : SimpleGraph (GraphVertex (chainMu1 n) ∅) :=
  partitionGraph (chainMu1 n) ∅

instance instDecidableRelChainGraphAdj (n : ℕ) :
    DecidableRel (chainGraph n).Adj :=
  instDecidableRelPartitionGraphAdj (chainMu1 n) ∅

/-- The signature `B_n = signature(G_{λ_n})` of a chain with `n` edges (`main.tex:168`). -/
@[expose]
def chainSign (n : ℕ) : ℤ :=
  graphSignature (chainGraph n)

/-- Definitional formula for `chainSign`. -/
theorem chainSign_def (n : ℕ) : chainSign n = graphSignature (chainGraph n) := by
  rfl

/-- **Example 2.6 (`main.tex:153-157`)**: For `λ = (1, 2, 3, 4)` (a chain with `3` edges), there
are `2` vertex-spanning forests and `signature(G_λ) = (-1)^3 + (-1)^2 = 0`. -/
theorem example2_6_chain3 :
    (vertexSpanningEdgeSets (chainGraph 3)).card = 2 ∧ chainSign 3 = 0 := by
  decide

/-! ## §2.3 Runs (Connected Components) and the Signature Multiset `SIG(G_λ)` -/

/-- Strictly increasing list of elements of a finite set `s : Finset ℕ`. -/
@[expose]
def sortedList (s : Finset ℕ) : List ℕ :=
  (List.range (s.sup id + 1)).filter (· ∈ s)

@[simp] theorem mem_sortedList {s : Finset ℕ} {x : ℕ} :
    x ∈ sortedList s ↔ x ∈ s := by
  rw [sortedList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h ↦ h.2, fun hx ↦ ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hx), hx⟩⟩

@[simp] theorem sortedList_empty : sortedList ∅ = [] := by rfl

/-- Auxiliary function extracting contiguous runs `(k, cur)` from a sorted list of natural
numbers. -/
@[expose]
def extendRun (k cur : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(k, cur)]
  | x :: xs =>
    if x = cur + 1 then extendRun k x xs
    else (k, cur) :: extendRun x x xs

/-- Extracts maximal contiguous runs `(k, n)` from a sorted list of distinct natural numbers. -/
@[expose]
def runsOfSorted : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => extendRun x x xs

/-- The list of maximal contiguous runs `(k, n)` of `μ₁` in increasing order. -/
@[expose]
def runsOf (mu1 : Finset ℕ) : List (ℕ × ℕ) :=
  runsOfSorted (sortedList mu1)

/-- Definitional formula for `runsOf`. -/
theorem runsOf_def (mu1 : Finset ℕ) : runsOf mu1 = runsOfSorted (sortedList mu1) := by
  rfl

@[simp] theorem runsOf_empty : runsOf ∅ = [] := by rfl

/-- **Example 2.4 runs (`main.tex:114-116, 127-141`)**: For `μ₁ = (1, 2, 3, 6, 8, 9, 14)`, the runs
are `1 ↔ 2 ↔ 3`, `6`, `8 ↔ 9`, and `14`. -/
theorem example2_4_runs :
    runsOf example2_2Pair.mu1 = [(1, 3), (6, 6), (8, 9), (14, 14)] := by
  decide

/-- Auxiliary list of chain edge counts `[a₂ - a₁ + 2, …, a_s - a_{s-1} + 2, n - a_s + 1]`
inside a connected component `[k, n]` starting from `prev = a₁` (`main.tex:257`). -/
@[expose]
def sigChainAux (prev n : ℕ) : List ℕ → List ℕ
  | [] => [n - prev + 1]
  | next :: rest => (next - prev + 2) :: sigChainAux next n rest

/-- List of chain edge counts in a connected component `c = ((k, …, n), (a₁, …, a_s))`
(`Definition 2.13, main.tex:252-262`):
- if `s = 0` (`a = []`), `[n - k]`;
- if `s ≥ 1` (`a = [a₁, …, a_s]`),
  `[a₁ - k + 1, a₂ - a₁ + 2, …, a_s - a_{s-1} + 2, n - a_s + 1]`. -/
@[expose]
def sigChainList (k n : ℕ) : List ℕ → List ℕ
  | [] => [n - k]
  | a1 :: rest => (a1 - k + 1) :: sigChainAux a1 n rest

@[simp] theorem sigChainList_nil (k n : ℕ) : sigChainList k n [] = [n - k] := by rfl

@[simp] theorem sigChainList_cons (k n a1 : ℕ) (rest : List ℕ) :
    sigChainList k n (a1 :: rest) = (a1 - k + 1) :: sigChainAux a1 n rest := by
  rfl

@[simp] theorem sigChainAux_nil (prev n : ℕ) : sigChainAux prev n [] = [n - prev + 1] := by rfl

@[simp] theorem sigChainAux_cons (prev n next : ℕ) (rest : List ℕ) :
    sigChainAux prev n (next :: rest) = (next - prev + 2) :: sigChainAux next n rest := by
  rfl

/-- The sorted list of `μ₂`-parts lying in the interval `[k, n]`. -/
@[expose]
def mu2InRun (mu2 : Finset ℕ) (k n : ℕ) : List ℕ :=
  (List.range' k (n + 1 - k)).filter (· ∈ mu2)

/-- **Definition 2.13 (`main.tex:252-262`)**: The **signature multiset** `SIG(c)` of a connected
component `c` spanning the run `[k, n]` with hanging parts `μ₂ ∩ [k, n]`. -/
@[expose]
def sigComponent (mu2 : Finset ℕ) (k n : ℕ) : Multiset ℕ :=
  Multiset.ofList (sigChainList k n (mu2InRun mu2 k n))

/-- The ordered list of all subchain lengths across all connected components of `G_λ`. -/
@[expose]
def sigList (mu1 mu2 : Finset ℕ) : List ℕ :=
  (runsOf mu1).flatMap fun c ↦ sigChainList c.1 c.2 (mu2InRun mu2 c.1 c.2)

/-- **Definition 2.13 (`main.tex:263-265`)**: The **signature multiset** `SIG(G_λ)` of a
neighborly partition `λ = (μ₁, μ₂)`, defined as the multiset union over all connected components
of the individual signature multisets `SIG(c)`. -/
@[expose]
def sigMultiset (mu1 mu2 : Finset ℕ) : Multiset ℕ :=
  Multiset.ofList (sigList mu1 mu2)

/-- Definitional formula for `sigMultiset`. -/
theorem sigMultiset_def (mu1 mu2 : Finset ℕ) :
    sigMultiset mu1 mu2 = Multiset.ofList (sigList mu1 mu2) := by
  rfl

@[simp] theorem sigList_empty (mu2 : Finset ℕ) : sigList ∅ mu2 = [] := by rfl

@[simp] theorem sigMultiset_empty (mu2 : Finset ℕ) : sigMultiset ∅ mu2 = 0 := by rfl

/-- **Example 2.14 (`\label{examnotneigh}`, `main.tex:267-288`)**: For
`λ = ((2, 4, 5, 6, 7, 10, 12, 13, 14), (2, 4, 6, 10, 14))`, the connected components have signature
lists `[1, 1]`, `[1, 4, 2]`, `[1, 1]`, `[3, 1]`, and `SIG(G_λ) = {1, 1, 1, 4, 2, 1, 1, 3, 1}`. -/
@[expose]
def example2_14Pair : NeighborlyPair where
  mu1 := {2, 4, 5, 6, 7, 10, 12, 13, 14}
  mu2 := {2, 4, 6, 10, 14}
  pos_mu1 := by decide
  mu2_subset := by decide
  singleton_mem_mu2 := by decide

theorem example2_14_sigList :
    sigList example2_14Pair.mu1 example2_14Pair.mu2 = [1, 1, 1, 4, 2, 1, 1, 3, 1] := by
  decide

/-! ## §3 Admissible Neighborly Partitions and `sign(λ)` -/

/-- **Definition 3.1 (`main.tex:320-322`)**: A neighborly partition `λ = (μ₁, μ₂)` is
**admissible** if `SIG(G_λ)` contains no elements congruent to `0` modulo `3`. -/
@[expose]
def IsAdmissiblePairData (mu1 mu2 : Finset ℕ) : Prop :=
  IsNeighborlyPairData mu1 mu2 ∧ ∀ x ∈ sigList mu1 mu2, x % 3 ≠ 0

instance instDecidableIsAdmissiblePairData (mu1 mu2 : Finset ℕ) :
    Decidable (IsAdmissiblePairData mu1 mu2) :=
  inferInstanceAs (Decidable (IsNeighborlyPairData mu1 mu2 ∧ ∀ x ∈ sigList mu1 mu2, x % 3 ≠ 0))

/-- **Definition 3.1 (`main.tex:320-322`)** on `NeighborlyPair`: `p` is admissible if no element
of `SIG(G_p)` is a multiple of `3`. -/
@[expose]
def NeighborlyPair.IsAdmissible (p : NeighborlyPair) : Prop :=
  ∀ x ∈ sigList p.mu1 p.mu2, x % 3 ≠ 0

instance NeighborlyPair.instDecidableIsAdmissible (p : NeighborlyPair) :
    Decidable p.IsAdmissible :=
  inferInstanceAs (Decidable (∀ x ∈ sigList p.mu1 p.mu2, x % 3 ≠ 0))

@[simp] theorem NeighborlyPair.isAdmissible_iff (p : NeighborlyPair) :
    p.IsAdmissible ↔ ∀ x ∈ sigList p.mu1 p.mu2, x % 3 ≠ 0 := by
  rfl

theorem NeighborlyPair.isAdmissible_empty : NeighborlyPair.empty.IsAdmissible := by
  simp [NeighborlyPair.IsAdmissible, NeighborlyPair.empty]

/-- **Example 3.2 (`main.tex:324-326`)**: The neighborly partition in Example 2.14 is not
admissible (since `3 ∈ SIG(G_λ)`). -/
theorem example3_2_not_admissible : ¬ example2_14Pair.IsAdmissible := by
  decide

/-- The number `t` of elements `x ∈ SIG(G_λ)` such that `x ≡ 1 (mod 3)`
(`main.tex:304-305, 336-337`). -/
@[expose]
def countOneModThree (mu1 mu2 : Finset ℕ) : ℕ :=
  (sigList mu1 mu2).countP fun x ↦ x % 3 == 1

/-- **Definition 3.3 (`main.tex:331-338`)**: The **sign** of a neighborly partition `λ = (μ₁, μ₂)`,
`sign(λ) = (-1)^{t + s}` where `t` is the number of elements `x ∈ SIG(G_λ)` with `x ≡ 1 (mod 3)`
and `s = |μ₂|`. -/
@[expose]
def partitionSignData (mu1 mu2 : Finset ℕ) : ℤ :=
  (-1 : ℤ) ^ (countOneModThree mu1 mu2 + mu2.card)

/-- **Definition 3.3 (`main.tex:331-338`)** on `NeighborlyPair`. -/
@[expose]
def NeighborlyPair.sign (p : NeighborlyPair) : ℤ :=
  partitionSignData p.mu1 p.mu2

/-- Definitional formula for `NeighborlyPair.sign`. -/
@[simp] theorem NeighborlyPair.sign_def (p : NeighborlyPair) :
    p.sign = (-1 : ℤ) ^ (countOneModThree p.mu1 p.mu2 + p.mu2.card) := by
  rfl

theorem NeighborlyPair.sign_empty : NeighborlyPair.empty.sign = 1 := by rfl

/-! ## §4 Generating Functions `GF_n(q)` and `GF(x, q)` -/

/-- Auxiliary finite set of pairs `(mu1, mu2)` representing neighborly partitions of weight `N`. -/
@[expose]
def neighborlyPairDataOfWeight (N : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((Finset.Icc 1 N).powerset.filter fun mu1 ↦ ∑ x ∈ mu1, x ≤ N).biUnion fun mu1 ↦
    (mu1.powerset.filter fun mu2 ↦
      (∑ x ∈ mu1, x) + (∑ x ∈ mu2, x) = N ∧ IsNeighborlyPairData mu1 mu2).map
      ⟨fun mu2 ↦ (mu1, mu2), fun _ _ h ↦ (Prod.mk.injEq _ _ _ _ ▸ h).2⟩

@[simp] theorem mem_neighborlyPairDataOfWeight {N : ℕ} {pair : Finset ℕ × Finset ℕ} :
    pair ∈ neighborlyPairDataOfWeight N ↔
      (∑ x ∈ pair.1, x) + (∑ x ∈ pair.2, x) = N ∧ IsNeighborlyPairData pair.1 pair.2 := by
  rcases pair with ⟨mu1, mu2⟩
  simp only [neighborlyPairDataOfWeight, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_powerset, Finset.mem_map]
  constructor
  · rintro ⟨mu1', _, mu2', ⟨_, hsum, hdata⟩, hpair⟩
    cases hpair
    exact ⟨hsum, hdata⟩
  · rintro ⟨hsum, hdata⟩
    refine ⟨mu1, ⟨?_, by omega⟩, mu2, ⟨hdata.2.1, hsum, hdata⟩, rfl⟩
    intro x hx
    rw [Finset.mem_Icc]
    refine ⟨hdata.1 x hx, ?_⟩
    have hle : x ≤ ∑ y ∈ mu1, y := Finset.single_le_sum (fun y _ ↦ Nat.zero_le y) hx
    omega

/-- The finite set of all neighborly partitions `λ = (μ₁, μ₂)` of weight `N`. -/
@[expose]
def neighborlyOfWeight (N : ℕ) : Finset NeighborlyPair :=
  (neighborlyPairDataOfWeight N).attach.map
    ⟨fun ⟨pair, hmem⟩ ↦
      have h : IsNeighborlyPairData pair.1 pair.2 :=
        (mem_neighborlyPairDataOfWeight.mp hmem).2
      ⟨pair.1, pair.2, h.1, h.2.1, h.2.2⟩,
      fun ⟨⟨a1, a2⟩, _⟩ ⟨⟨b1, b2⟩, _⟩ h ↦ by
        cases h
        rfl⟩

@[simp] theorem mem_neighborlyOfWeight {N : ℕ} {p : NeighborlyPair} :
    p ∈ neighborlyOfWeight N ↔ p.weight = N := by
  simp only [neighborlyOfWeight, Finset.mem_map, Finset.mem_attach, true_and,
    Subtype.exists, mem_neighborlyPairDataOfWeight, Prod.exists]
  constructor
  · rintro ⟨mu1, mu2, ⟨hsum, _⟩, rfl⟩
    exact hsum
  · intro hw
    exact ⟨p.mu1, p.mu2, ⟨hw, p.isNeighborlyPairData⟩, rfl⟩

/-- The finite set of all neighborly partitions `λ = (μ₁, μ₂)` with `n` parts and weight `N`. -/
@[expose]
def neighborlyWithPartsAndWeight (n N : ℕ) : Finset NeighborlyPair :=
  (neighborlyOfWeight N).filter fun p ↦ p.numParts = n

/-- Membership characterization for `neighborlyWithPartsAndWeight n N`. -/
@[simp] theorem mem_neighborlyWithPartsAndWeight {n N : ℕ} {p : NeighborlyPair} :
    p ∈ neighborlyWithPartsAndWeight n N ↔ p.numParts = n ∧ p.weight = N := by
  rw [neighborlyWithPartsAndWeight, Finset.mem_filter, mem_neighborlyOfWeight, and_comm]

/-- The finite set of all admissible neighborly partitions of weight `N`. -/
@[expose]
def admNeighborlyOfWeight (N : ℕ) : Finset NeighborlyPair :=
  (neighborlyOfWeight N).filter NeighborlyPair.IsAdmissible

@[simp] theorem mem_admNeighborlyOfWeight {N : ℕ} {p : NeighborlyPair} :
    p ∈ admNeighborlyOfWeight N ↔ p.weight = N ∧ p.IsAdmissible := by
  rw [admNeighborlyOfWeight, Finset.mem_filter, mem_neighborlyOfWeight]

/-- The finite set of all admissible neighborly partitions `λ = (μ₁, μ₂)` with `n` parts and
weight `N`. -/
@[expose]
def admNeighborlyWithParts (n N : ℕ) : Finset NeighborlyPair :=
  (admNeighborlyOfWeight N).filter fun p ↦ p.numParts = n

@[simp] theorem mem_admNeighborlyWithParts {n N : ℕ} {p : NeighborlyPair} :
    p ∈ admNeighborlyWithParts n N ↔ p.numParts = n ∧ p.weight = N ∧ p.IsAdmissible := by
  rw [admNeighborlyWithParts, Finset.mem_filter, mem_admNeighborlyOfWeight]
  tauto

/-- **Example 3.5 (`main.tex:350-358`)**: For `N = 8`, there are `4` admissible neighborly
partitions, two with positive sign (`+1`) and two with negative sign (`-1`), so the signed sum of
coefficients at `q^8` is `0`. -/
theorem example3_5_weight8 :
    (admNeighborlyOfWeight 8).card = 4 ∧
    ((admNeighborlyOfWeight 8).filter fun p ↦ p.sign = 1).card = 2 ∧
    ((admNeighborlyOfWeight 8).filter fun p ↦ p.sign = -1).card = 2 ∧
    (∑ p ∈ admNeighborlyOfWeight 8, p.sign) = 0 := by
  decide

/-- **Definition 4.1 (`main.tex:370-375`)**: The generating function `GF_n(q) ∈ R⟦X⟧` for all
signed admissible neighborly partitions with `n` parts. -/
def gfParts (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun N ↦ ∑ p ∈ admNeighborlyWithParts n N, (p.sign : R)

/-- Definitional formula for `gfParts`. -/
theorem gfParts_def (R : Type*) [CommRing R] (n : ℕ) :
    gfParts R n = PowerSeries.mk fun N ↦ ∑ p ∈ admNeighborlyWithParts n N, (p.sign : R) := by
  rfl

/-- Coefficient extraction for `gfParts`. -/
@[simp] theorem coeff_gfParts (R : Type*) [CommRing R] (n N : ℕ) :
    PowerSeries.coeff N (gfParts R n) = ∑ p ∈ admNeighborlyWithParts n N, (p.sign : R) :=
  PowerSeries.coeff_mk N _

/-- **Bivariate generating function `GF(x, q)` (`Theorem 4.3, main.tex:395`)** in
`(Polynomial R)⟦X⟧`, where `X` is `q` and `C Polynomial.X` is `x`. -/
noncomputable def gfBivariate (R : Type*) [CommRing R] : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun N ↦
    ∑ n ∈ Finset.range (N + 1), Polynomial.monomial n (PowerSeries.coeff N (gfParts R n))

/-- Definitional formula for `gfBivariate`. -/
theorem gfBivariate_def (R : Type*) [CommRing R] :
    gfBivariate R = PowerSeries.mk fun N ↦
      ∑ n ∈ Finset.range (N + 1), Polynomial.monomial n (PowerSeries.coeff N (gfParts R n)) := by
  rfl

/-- Coefficient extraction for `gfBivariate`. -/
@[simp] theorem coeff_gfBivariate (R : Type*) [CommRing R] (N : ℕ) :
    PowerSeries.coeff N (gfBivariate R) =
      ∑ n ∈ Finset.range (N + 1), Polynomial.monomial n (PowerSeries.coeff N (gfParts R n)) :=
  PowerSeries.coeff_mk N _

/-- **Signed univariate generating function (`Proposition 3.4, main.tex:345`)** for all signed
admissible neighborly partitions in `R⟦X⟧`. -/
def gfAdmissible (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun N ↦ ∑ p ∈ admNeighborlyOfWeight N, (p.sign : R)

/-- Definitional formula for `gfAdmissible`. -/
theorem gfAdmissible_def (R : Type*) [CommRing R] :
    gfAdmissible R = PowerSeries.mk fun N ↦ ∑ p ∈ admNeighborlyOfWeight N, (p.sign : R) := by
  rfl

@[simp] theorem coeff_gfAdmissible (R : Type*) [CommRing R] (N : ℕ) :
    PowerSeries.coeff N (gfAdmissible R) = ∑ p ∈ admNeighborlyOfWeight N, (p.sign : R) :=
  PowerSeries.coeff_mk N _

end Papers.arxiv_2307_06786

end
