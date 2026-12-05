module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Trevyn Larson, Sarah Jones,
   Ray W. Simmonds, András Gyenis, Andrew Lucas, "Symplectic geometry and circuit quantization",
   arXiv:2304.08531 (v1), https://arxiv.org/abs/2304.08531, DOI:
   https://doi.org/10.1103/PRXQuantum.5.020309. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08531.CanonicalReduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite Circuit Constructors, Subgraph APIs, and Two-Node Benchmark Helpers

This module collects finite-graph circuit constructors, public `Fintype` and `capOrientation`
reduction lemmas, topological invariant verification helpers, and canonical two-node parallel
circuit constructors used across the worked examples and benchmarks of
Andrew Osborne, Trevyn Larson, Sarah Jones, Ray W. Simmonds, András Gyenis, and Andrew Lucas,
*"Symplectic geometry and circuit quantization"* (`arXiv:2304.08531v1`), under standard Lean
axioms.

## Main declarations

* Finite circuit multigraph constructors and API lemmas:
  `Papers.«arxiv-2304.08531».finCircuitGraph`,
  `Papers.«arxiv-2304.08531».finCircuitOrientation`,
  `Papers.«arxiv-2304.08531».finCircuit`,
  `Papers.«arxiv-2304.08531».finIncidenceMatrix`,
  `Papers.«arxiv-2304.08531».finCapVertEquiv`,
  `Papers.«arxiv-2304.08531».finCapEdgeEquivLt`.
* Orientation restriction and spanning-forest evaluation API:
  `Papers.«arxiv-2304.08531».capOrientation_coe_tail`,
  `Papers.«arxiv-2304.08531».capOrientation_coe_head`,
  `Papers.«arxiv-2304.08531».capOrientation_restrict_coe_tail`,
  `Papers.«arxiv-2304.08531».capOrientation_restrict_coe_head`,
  `Papers.«arxiv-2304.08531».walkChain_cast`,
  `Papers.«arxiv-2304.08531».isPath_cast`,
  `Papers.«arxiv-2304.08531».fundPathMatrix_eq_one_of_parallel_link`,
  `Papers.«arxiv-2304.08531».fundPathMatrix_self_forest`,
  `Papers.«arxiv-2304.08531».fundPathMatrix_ne_forest`.
* Connectedness, spanning-forest, and topological-invariant verification helpers:
  `Papers.«arxiv-2304.08531».connected_finCircuitGraph_of_root`,
  `Papers.«arxiv-2304.08531».reach_all_of_root`,
  `Papers.«arxiv-2304.08531».finCircuit_invariants_of_buckets`,
  `Papers.«arxiv-2304.08531».finCircuit_invariants_of_cap_connected`,
  `Papers.«arxiv-2304.08531».finCircuit_invariants_of_single_islands`,
  `Papers.«arxiv-2304.08531».isSpanningForest_restrict_of_bucket`,
  `Papers.«arxiv-2304.08531».finCircuit_capIncidenceMatrix_eq`.
* Two-node parallel-branch helpers:
  `Papers.«arxiv-2304.08531».twoNodeTail`,
  `Papers.«arxiv-2304.08531».twoNodeHead`,
  `Papers.«arxiv-2304.08531».twoNodeGraph_connected`,
  `Papers.«arxiv-2304.08531».twoNodeSingleCapCircuit`,
  `Papers.«arxiv-2304.08531».twoNodeSingleCapCircuit_capIncidenceMatrix`,
  `Papers.«arxiv-2304.08531».twoNodeSingleCapCircuit_invariants`,
  `Papers.«arxiv-2304.08531».twoNodeSingleCapCircuit_reduction_m2`,
  `Papers.«arxiv-2304.08531».twoNodeSingleCapCircuit_reduction_m3`.

## Source correspondence

* Supports Sections 1.1, 2.5, 4.1–4.6, and Appendix B of `arXiv:2304.08531v1`.
-/

@[expose] public section

open Set Function Matrix
open scoped Graph

namespace Papers.arxiv_2304_08531

/-! ### Helper Constructors and Finite-Graph Reduction Lemmas -/

section Helpers

/-- Directed multigraph on `Fin n` with `Fin m` branches determined by `tail` and `head`. -/
def finCircuitGraph {n m : ℕ} (tail head : Fin m → Fin n) : Graph (Fin n) (Fin m) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = tail e ∧ y = head e) ∨ (x = head e ∧ y = tail e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
    (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨tail e, head e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

theorem finCircuitGraph_def {n m : ℕ} (tail head : Fin m → Fin n) :
    finCircuitGraph tail head =
      { vertexSet := Set.univ
        edgeSet := Set.univ
        IsLink := fun e x y ↦ (x = tail e ∧ y = head e) ∨ (x = head e ∧ y = tail e)
        isLink_symm := (finCircuitGraph tail head).isLink_symm
        eq_or_eq_of_isLink_of_isLink := (finCircuitGraph tail head).eq_or_eq_of_isLink_of_isLink
        edge_mem_iff_exists_isLink := (finCircuitGraph tail head).edge_mem_iff_exists_isLink
        left_mem_of_isLink := (finCircuitGraph tail head).left_mem_of_isLink } := rfl

@[simp]
theorem finCircuitGraph_vertexSet {n m : ℕ} (tail head : Fin m → Fin n) :
    V(finCircuitGraph tail head) = Set.univ := rfl

@[simp]
theorem finCircuitGraph_edgeSet {n m : ℕ} (tail head : Fin m → Fin n) :
    E(finCircuitGraph tail head) = Set.univ := rfl

@[simp]
theorem finCircuitGraph_isLink {n m : ℕ} (tail head : Fin m → Fin n) (e : Fin m)
    (x y : Fin n) :
    (finCircuitGraph tail head).IsLink e x y ↔
      (x = tail e ∧ y = head e) ∨ (x = head e ∧ y = tail e) := Iff.rfl

/-- `Fintype` instance on vertices of `finCircuitGraph tail head`. -/
instance instFintypeVertexFinCircuitGraph {n m : ℕ} (tail head : Fin m → Fin n) :
    Fintype V(finCircuitGraph tail head) :=
  Fintype.ofEquiv (Fin n) (Equiv.Set.univ (Fin n)).symm

/-- `Fintype` instance on edges of `finCircuitGraph tail head`. -/
instance instFintypeEdgeFinCircuitGraph {n m : ℕ} (tail head : Fin m → Fin n) :
    Fintype E(finCircuitGraph tail head) :=
  Fintype.ofEquiv (Fin m) (Equiv.Set.univ (Fin m)).symm

/-- Canonical branch orientation on `finCircuitGraph tail head`. -/
def finCircuitOrientation {n m : ℕ} (tail head : Fin m → Fin n) :
    (finCircuitGraph tail head).Orientation where
  tail e := ⟨tail e, trivial⟩
  head e := ⟨head e, trivial⟩
  isLink _ := Or.inl ⟨rfl, rfl⟩

@[simp]
theorem finCircuitOrientation_tail {n m : ℕ} (tail head : Fin m → Fin n)
    (e : E(finCircuitGraph tail head)) :
    ((finCircuitOrientation tail head).tail e : Fin n) = tail e.1 := rfl

@[simp]
theorem finCircuitOrientation_head {n m : ℕ} (tail head : Fin m → Fin n)
    (e : E(finCircuitGraph tail head)) :
    ((finCircuitOrientation tail head).head e : Fin n) = head e.1 := rfl

/-- Connected circuit on `Fin n` nodes and `Fin m` branches with capacitive branch set
`capEdges`. -/
def finCircuit {n m : ℕ} (tail head : Fin m → Fin n) (capEdges : Set (Fin m))
    (hconn : (finCircuitGraph tail head).Connected) : Circuit (Fin n) (Fin m) where
  graph := finCircuitGraph tail head
  orientation := finCircuitOrientation tail head
  capEdges := capEdges
  capEdges_subset _ _ := trivial
  connected := hconn

theorem finCircuit_def {n m : ℕ} (tail head : Fin m → Fin n) (capEdges : Set (Fin m))
    (hconn : (finCircuitGraph tail head).Connected) :
    finCircuit tail head capEdges hconn =
      { graph := finCircuitGraph tail head
        orientation := finCircuitOrientation tail head
        capEdges := capEdges
        capEdges_subset := fun _ _ ↦ trivial
        connected := hconn } := rfl

@[simp]
theorem finCircuit_graph {n m : ℕ} (tail head : Fin m → Fin n) (capEdges : Set (Fin m))
    (hconn : (finCircuitGraph tail head).Connected) :
    (finCircuit tail head capEdges hconn).graph = finCircuitGraph tail head := rfl

@[simp]
theorem finCircuit_orientation {n m : ℕ} (tail head : Fin m → Fin n) (capEdges : Set (Fin m))
    (hconn : (finCircuitGraph tail head).Connected) :
    (finCircuit tail head capEdges hconn).orientation = finCircuitOrientation tail head := rfl

@[simp]
theorem finCircuit_capEdges {n m : ℕ} (tail head : Fin m → Fin n) (capEdges : Set (Fin m))
    (hconn : (finCircuitGraph tail head).Connected) :
    (finCircuit tail head capEdges hconn).capEdges = capEdges := rfl

@[simp]
theorem finCircuit_indEdges_iff {n m : ℕ} (tail head : Fin m → Fin n) (capEdges : Set (Fin m))
    (hconn : (finCircuitGraph tail head).Connected) (e : Fin m) :
    e ∈ (finCircuit tail head capEdges hconn).indEdges ↔ e ∉ capEdges := by
  rw [Circuit.indEdges_def, finCircuit_graph, finCircuit_capEdges, finCircuitGraph_edgeSet]
  simp

@[simp]
theorem finCircuit_capSubgraph_isLink {n m : ℕ} (tail head : Fin m → Fin n)
    (capEdges : Set (Fin m)) (hconn : (finCircuitGraph tail head).Connected)
    (e : Fin m) (x y : Fin n) :
    (finCircuit tail head capEdges hconn).capSubgraph.IsLink e x y ↔
      e ∈ capEdges ∧ ((x = tail e ∧ y = head e) ∨ (x = head e ∧ y = tail e)) := by
  rw [Circuit.capSubgraph_def, Graph.restrict_isLink]
  simp

@[simp]
theorem finCircuit_indSubgraph_isLink {n m : ℕ} (tail head : Fin m → Fin n)
    (capEdges : Set (Fin m)) (hconn : (finCircuitGraph tail head).Connected)
    (e : Fin m) (x y : Fin n) :
    (finCircuit tail head capEdges hconn).indSubgraph.IsLink e x y ↔
      e ∉ capEdges ∧ ((x = tail e ∧ y = head e) ∨ (x = head e ∧ y = tail e)) := by
  rw [Circuit.indSubgraph_def, Graph.restrict_isLink]
  simp

/-- Directed branch-to-node incidence matrix $A_{ev} \in \{-1, 0, 1\}$ on `Fin m × Fin n`. -/
def finIncidenceMatrix {n m : ℕ} (tail head : Fin m → Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun e v ↦ (if head e = v then (1 : ℝ) else 0) - (if tail e = v then 1 else 0)

theorem finIncidenceMatrix_def {n m : ℕ} (tail head : Fin m → Fin n) :
    finIncidenceMatrix tail head =
      Matrix.of fun e v ↦ (if head e = v then (1 : ℝ) else 0) - (if tail e = v then 1 else 0) :=
  rfl

@[simp]
theorem finIncidenceMatrix_apply {n m : ℕ} (tail head : Fin m → Fin n) (e : Fin m) (v : Fin n) :
    finIncidenceMatrix tail head e v =
      (if head e = v then (1 : ℝ) else 0) - (if tail e = v then 1 else 0) := rfl

private lemma finIncidenceMatrix_mulVec_apply {n m : ℕ} (tail head : Fin m → Fin n)
    (φ : Fin n → ℝ) (e : Fin m) :
    (finIncidenceMatrix tail head *ᵥ φ) e = φ (head e) - φ (tail e) := by
  classical
  simp only [finIncidenceMatrix_apply, Matrix.mulVec, dotProduct, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Dot product of branch charges with capacitive branch voltage drops `(A_C *ᵥ φ_dot)`. -/
theorem dotProduct_submatrix_finIncidenceMatrix_mulVec {n m nC : ℕ}
    (tail head : Fin m → Fin n) (capIdx : Fin nC → Fin m)
    (q : Fin nC → ℝ) (φ_dot : Fin n → ℝ) :
    q ⬝ᵥ ((finIncidenceMatrix tail head).submatrix capIdx id *ᵥ φ_dot) =
      ∑ i : Fin nC, q i * (φ_dot (head (capIdx i)) - φ_dot (tail (capIdx i))) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ((finIncidenceMatrix tail head).submatrix capIdx id *ᵥ φ_dot) i =
      (finIncidenceMatrix tail head *ᵥ φ_dot) (capIdx i) := by simp [Matrix.mulVec, dotProduct]
  rw [hrow, finIncidenceMatrix_mulVec_apply]

/-- Single-capacitor special case of `dotProduct_submatrix_finIncidenceMatrix_mulVec`. -/
theorem dotProduct_unit_submatrix_finIncidenceMatrix_mulVec {n m : ℕ}
    (tail head : Fin m → Fin n) (e₀ : Fin m) (q : Unit → ℝ) (φ_dot : Fin n → ℝ) :
    q ⬝ᵥ ((finIncidenceMatrix tail head).submatrix (fun _ : Unit ↦ e₀) id *ᵥ φ_dot) =
      q () * (φ_dot (head e₀) - φ_dot (tail e₀)) := by
  rw [dotProduct, Fintype.sum_unique]
  have hrow : ((finIncidenceMatrix tail head).submatrix (fun _ : Unit ↦ e₀) id *ᵥ φ_dot) () =
      (finIncidenceMatrix tail head *ᵥ φ_dot) e₀ := by simp [Matrix.mulVec, dotProduct]
  rw [hrow, finIncidenceMatrix_mulVec_apply]

/-- Evaluation of `(finIncidenceMatrix tail head *ᵥ φ) e` as `φ (head e) - φ (tail e)`. -/
theorem finIncidenceMatrix_mulVec_eq {n m : ℕ} (tail head : Fin m → Fin n)
    (φ : Fin n → ℝ) (e : Fin m) :
    (finIncidenceMatrix tail head *ᵥ φ) e = φ (head e) - φ (tail e) :=
  finIncidenceMatrix_mulVec_apply tail head φ e

private lemma card_componentPartition_eq {n m k : ℕ} (H : Graph (Fin n) (Fin m))
    (hV : V(H) = Set.univ) [Fintype H.componentPartition]
    (bucket : Fin n → Fin k) (rep : Fin k → Fin n)
    (hrep : ∀ i, bucket (rep i) = i)
    (hreach : ∀ a b : Fin n, H.Reachable a b ↔ bucket a = bucket b) :
    Fintype.card H.componentPartition = k := by
  let island : Fin k → Set (Fin n) := fun i ↦ {x : Fin n | bucket x = i}
  have hcomp_set : H.componentPartition = Set.range island := by
    ext S
    simp only [Graph.mem_componentPartition_iff, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨K, rfl⟩
      obtain ⟨x, hx⟩ := K.property.nonempty
      refine ⟨bucket x, ?_⟩
      rw [K.eq_connectedComponentOf hx]; ext y
      rw [Graph.mem_vertexSet_connectedComponentOf_iff (G := H)]
      simp only [island, Set.mem_ofPred_eq, hreach, eq_comm]
    · rintro ⟨i, rfl⟩
      refine ⟨H.connectedComponentOf (rep i) (by rw [hV]; trivial), ?_⟩
      ext y
      rw [Graph.mem_vertexSet_connectedComponentOf_iff (G := H)]
      simp only [island, Set.mem_ofPred_eq, hreach, hrep, eq_comm]
  have hinj : Function.Injective island := fun i j hEq ↦ by
    have hj : rep i ∈ island j := hEq ▸ (hrep i : rep i ∈ island i)
    exact (hrep i).symm.trans hj
  let fIsl : Fin k ≃ H.componentPartition :=
    Equiv.ofBijective (fun i ↦ ⟨island i, hcomp_set ▸ Set.mem_range_self i⟩)
      ⟨fun i j h ↦ hinj (congrArg Subtype.val h), fun S ↦ by
        obtain ⟨i, hi⟩ : ∃ i, island i = S.1 := by simpa [hcomp_set] using S.2
        exact ⟨i, Subtype.ext hi⟩⟩
  rw [← Fintype.card_congr fIsl, Fintype.card_fin]

private lemma card_indShuntedIslands_eq {n m k : ℕ} (C : Circuit (Fin n) (Fin m))
    [Fintype V(C.graph)] (hV : V(C.graph) = Set.univ)
    (bucket : Fin n → Fin k) (rep : Fin k → Fin n)
    (hrep : ∀ i, bucket (rep i) = i)
    (hreach : ∀ a b : Fin n, C.capSubgraph.Reachable a b ↔ bucket a = bucket b) :
    Fintype.card C.indShuntedIslands = k :=
  @card_componentPartition_eq n m k C.capSubgraph (C.vertexSet_capSubgraph.trans hV)
    C.instFintypeIndShuntedIslands bucket rep hrep hreach

private lemma card_capShuntedIslands_eq {n m k : ℕ} (C : Circuit (Fin n) (Fin m))
    [Fintype V(C.graph)] (hV : V(C.graph) = Set.univ)
    (bucket : Fin n → Fin k) (rep : Fin k → Fin n)
    (hrep : ∀ i, bucket (rep i) = i)
    (hreach : ∀ a b : Fin n, C.indSubgraph.Reachable a b ↔ bucket a = bucket b) :
    Fintype.card C.capShuntedIslands = k :=
  @card_componentPartition_eq n m k C.indSubgraph (C.vertexSet_indSubgraph.trans hV)
    C.instFintypeCapShuntedIslands bucket rep hrep hreach

/-- Connectedness of `finCircuitGraph tail head` from reachability from a root node. -/
theorem connected_finCircuitGraph_of_root {n m : ℕ} (tail head : Fin m → Fin n)
    (root : Fin n) (hroot : ∀ z : Fin n, (finCircuitGraph tail head).Reachable root z) :
    (finCircuitGraph tail head).Connected :=
  Graph.connected_iff_forall_reachable.mpr
    ⟨⟨root, Set.mem_univ root⟩, fun x y _ _ ↦ (hroot x).symm.trans (hroot y)⟩

/-- All-pair reachability characterization from single-root reachability. -/
theorem reach_all_of_root {n m : ℕ} (H : Graph (Fin n) (Fin m))
    (root : Fin n) (hroot : ∀ z : Fin n, H.Reachable root z) (a b : Fin n) :
    H.Reachable a b ↔ (0 : Fin 1) = 0 :=
  ⟨fun _ ↦ rfl, fun _ ↦ (hroot a).symm.trans (hroot b)⟩

/-- Exact circuit topological invariants from explicit component bucket maps. -/
theorem finCircuit_invariants_of_buckets {n m nC kInd kCap : ℕ}
    (C : Circuit (Fin n) (Fin m)) [Fintype V(C.graph)] [Fintype E(C.graph)]
    (hV : V(C.graph) = Set.univ) (eCap : Fin nC ≃ E(C.capSubgraph))
    (bucketCap : Fin n → Fin kInd) (repCap : Fin kInd → Fin n)
    (hrepCap : ∀ i, bucketCap (repCap i) = i)
    (hreachCap : ∀ a b : Fin n, C.capSubgraph.Reachable a b ↔ bucketCap a = bucketCap b)
    (bucketInd : Fin n → Fin kCap) (repInd : Fin kCap → Fin n)
    (hrepInd : ∀ i, bucketInd (repInd i) = i)
    (hreachInd : ∀ a b : Fin n, C.indSubgraph.Reachable a b ↔ bucketInd a = bucketInd b)
    (hle : kInd ≤ n) (hcyc_le : n ≤ nC + kInd) :
    Fintype.card C.indShuntedIslands = kInd ∧
      Matrix.rank (C.capIncidenceMatrix ℝ) = n - kInd ∧
      C.capCycleRank = nC + kInd - n ∧
      C.capGenus = (nC : ℤ) - (n : ℤ) + 1 ∧
      Fintype.card C.capShuntedIslands = kCap := by
  have hVcard : Fintype.card V(C.graph) = n := by
    calc Fintype.card V(C.graph)
      _ = Fintype.card (Set.univ : Set (Fin n)) :=
          Fintype.card_congr ⟨fun v ↦ ⟨v.1, hV ▸ v.2⟩,
            fun v ↦ ⟨v.1, hV.symm ▸ v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      _ = Fintype.card (Fin n) := Fintype.card_congr (Equiv.Set.univ (Fin n))
      _ = n := Fintype.card_fin n
  have hE : Fintype.card E(C.capSubgraph) = nC := by
    rw [← Fintype.card_congr eCap, Fintype.card_fin]
  have hind := card_indShuntedIslands_eq C hV bucketCap repCap hrepCap hreachCap
  have hrk := C.rank_capIncidenceMatrix_eq
  have hcyc := C.capCycleRank_eq
  refine ⟨hind, by omega, by omega, by rw [C.capGenus_def, hE, hVcard],
    card_capShuntedIslands_eq C hV bucketInd repInd hrepInd hreachInd⟩

/-- Exact circuit topological invariants when `C.capSubgraph` is connected. -/
theorem finCircuit_invariants_of_cap_connected {n m nC kCap : ℕ}
    (C : Circuit (Fin n) (Fin m)) [Fintype V(C.graph)] [Fintype E(C.graph)]
    (hV : V(C.graph) = Set.univ) (eCap : Fin nC ≃ E(C.capSubgraph))
    (rootCap : Fin n) (hrootCap : ∀ z : Fin n, C.capSubgraph.Reachable rootCap z)
    (bucketInd : Fin n → Fin kCap) (repInd : Fin kCap → Fin n)
    (hrepInd : ∀ i, bucketInd (repInd i) = i)
    (hreachInd : ∀ a b : Fin n, C.indSubgraph.Reachable a b ↔ bucketInd a = bucketInd b)
    (hle : 1 ≤ n) (hcyc_le : n ≤ nC + 1) :
    Fintype.card C.indShuntedIslands = 1 ∧
      Matrix.rank (C.capIncidenceMatrix ℝ) = n - 1 ∧
      C.capCycleRank = nC + 1 - n ∧
      C.capGenus = (nC : ℤ) - (n : ℤ) + 1 ∧
      Fintype.card C.capShuntedIslands = kCap :=
  finCircuit_invariants_of_buckets C hV eCap (fun _ ↦ ⟨0, by omega⟩) (fun _ ↦ ⟨0, by omega⟩)
    (fun i ↦ by fin_cases i; rfl) (reach_all_of_root _ rootCap hrootCap)
    bucketInd repInd hrepInd hreachInd hle hcyc_le

/-- Exact circuit topological invariants when both `capSubgraph` and `indSubgraph` are connected. -/
theorem finCircuit_invariants_of_single_islands {n m nC : ℕ}
    (C : Circuit (Fin n) (Fin m)) [Fintype V(C.graph)] [Fintype E(C.graph)]
    (hV : V(C.graph) = Set.univ) (eCap : Fin nC ≃ E(C.capSubgraph))
    (rootCap : Fin n) (hrootCap : ∀ z : Fin n, C.capSubgraph.Reachable rootCap z)
    (rootInd : Fin n) (hrootInd : ∀ z : Fin n, C.indSubgraph.Reachable rootInd z)
    (hle : 1 ≤ n) (hcyc_le : n ≤ nC + 1) :
    Fintype.card C.indShuntedIslands = 1 ∧
      Matrix.rank (C.capIncidenceMatrix ℝ) = n - 1 ∧
      C.capCycleRank = nC + 1 - n ∧
      C.capGenus = (nC : ℤ) - (n : ℤ) + 1 ∧
      Fintype.card C.capShuntedIslands = 1 :=
  finCircuit_invariants_of_cap_connected C hV eCap rootCap hrootCap
    (fun _ ↦ ⟨0, by omega⟩) (fun _ ↦ ⟨0, by omega⟩)
    (fun i ↦ by fin_cases i; rfl) (reach_all_of_root _ rootInd hrootInd) hle hcyc_le

/-- Tail vertex value of `C.capOrientation` agrees with `C.orientation`. -/
theorem capOrientation_coe_tail {α β : Type*} (C : Circuit α β) (e : E(C.capSubgraph)) :
    (C.capOrientation.tail e : α) =
      (C.orientation.tail ⟨e.1, C.graph.restrict_le.edgeSet_mono e.2⟩ : α) :=
  Graph.Orientation.coe_restrict_tail C.orientation C.graph.restrict_le e

/-- Head vertex value of `C.capOrientation` agrees with `C.orientation`. -/
theorem capOrientation_coe_head {α β : Type*} (C : Circuit α β) (e : E(C.capSubgraph)) :
    (C.capOrientation.head e : α) =
      (C.orientation.head ⟨e.1, C.graph.restrict_le.edgeSet_mono e.2⟩ : α) :=
  Graph.Orientation.coe_restrict_head C.orientation C.graph.restrict_le e

/-- Tail vertex value of `C.capOrientation.restrict hF` agrees with `C.orientation`. -/
theorem capOrientation_restrict_coe_tail {α β : Type*} (C : Circuit α β) {F : Graph α β}
    (hF : F ≤ C.capSubgraph) (e : E(F)) :
    ((C.capOrientation.restrict hF).tail e : α) =
      (C.orientation.tail
        ⟨e.1, C.graph.restrict_le.edgeSet_mono (hF.edgeSet_mono e.2)⟩ : α) := by
  rw [Graph.Orientation.coe_restrict_tail]
  exact capOrientation_coe_tail C ⟨e.1, hF.edgeSet_mono e.2⟩

/-- Head vertex value of `C.capOrientation.restrict hF` agrees with `C.orientation`. -/
theorem capOrientation_restrict_coe_head {α β : Type*} (C : Circuit α β) {F : Graph α β}
    (hF : F ≤ C.capSubgraph) (e : E(F)) :
    ((C.capOrientation.restrict hF).head e : α) =
      (C.orientation.head
        ⟨e.1, C.graph.restrict_le.edgeSet_mono (hF.edgeSet_mono e.2)⟩ : α) := by
  rw [Graph.Orientation.coe_restrict_head]
  exact capOrientation_coe_head C ⟨e.1, hF.edgeSet_mono e.2⟩

/-- Transporting walk endpoints preserves `walkChain`. -/
theorem walkChain_cast {α β : Type*} {G : Graph α β} [DecidableEq β] (o : G.Orientation)
    {u v u' v' : α} (hu : u = u') (hv : v = v') (p : G.Walk u v) :
    walkChain o (hu ▸ hv ▸ p) = walkChain o p := by
  subst hu; subst hv; rfl

/-- Transporting walk endpoints preserves `IsPath`. -/
theorem isPath_cast {α β : Type*} {G : Graph α β} {u v u' v' : α}
    (hu : u = u') (hv : v = v') {p : G.Walk u v} (hp : p.IsPath) :
    (hu ▸ hv ▸ p).IsPath := by
  subst hu; subst hv; exact hp

/-- Spanning forest verification for `G.restrict S` via component buckets and edge count. -/
theorem isSpanningForest_restrict_of_bucket {n m k : ℕ} (G : Graph (Fin n) (Fin m))
    (hV : V(G) = Set.univ) (S : Set (Fin m)) [Fintype E(G.restrict S)]
    (hcard : Fintype.card E(G.restrict S) + k = n)
    (bucket : Fin n → Fin k) (rep : Fin k → Fin n) (hrep : ∀ i, bucket (rep i) = i)
    (hreachF : ∀ a b : Fin n, (G.restrict S).Reachable a b ↔ bucket a = bucket b)
    (hreachG : ∀ a b : Fin n, G.Reachable a b ↔ bucket a = bucket b) :
    (G.restrict S).IsSpanningForest G := by
  classical
  have hVF : V(G.restrict S) = Set.univ := by rw [G.vertexSet_restrict S, hV]
  have _ : Fintype V(G.restrict S) :=
    Fintype.ofEquiv (Fin n) ⟨fun x ↦ ⟨x, by rw [hVF]; trivial⟩,
      fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have _ : Finite V(G.restrict S) := Finite.of_fintype _
  have _ : Finite E(G.restrict S) := Finite.of_fintype _
  have _ : Fintype (G.restrict S).componentPartition :=
    (G.restrict S).isVertexPartition_componentPartition.finite.fintype
  have hcompCount : (G.restrict S).componentCount = k := by
    rw [← (G.restrict S).ncard_componentPartition, Set.ncard_eq_toFinset_card',
      Set.toFinset_card, card_componentPartition_eq (G.restrict S) hVF bucket rep hrep hreachF]
  have hVcard : V(G.restrict S).ncard = n := by rw [hVF, Set.ncard_univ, Nat.card_fin]
  have hEcard : E(G.restrict S).ncard = Fintype.card E(G.restrict S) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hcyc : (G.restrict S).cyclomaticNumber = 0 := by
    have hadd := (G.restrict S).ncard_vertexSet_add_cyclomaticNumber; omega
  rw [Graph.isSpanningForest_def]
  exact ⟨G.restrict_isSpanningSubgraph S,
    Graph.cyclomaticNumber_eq_zero_iff_isForest.mp hcyc,
    fun x y ↦ (hreachF x y).trans (hreachG x y).symm⟩

/-- Matrix submatrix identification for `finCircuit.capIncidenceMatrix`. -/
theorem finCircuit_capIncidenceMatrix_eq {n m nC : ℕ}
    (tail head : Fin m → Fin n) (capEdges : Set (Fin m))
    (hconn : (finCircuitGraph tail head).Connected) (capIdx : Fin nC → Fin m)
    (eCap : Fin nC ≃ E((finCircuit tail head capEdges hconn).capSubgraph))
    (heCap : ∀ i, (eCap i).1 = capIdx i)
    (eVert : Fin n ≃ V((finCircuit tail head capEdges hconn).capSubgraph))
    (heVert : ∀ v, (eVert v).1 = v) (M : Matrix (Fin nC) (Fin n) ℝ)
    (hM : ∀ i v,
      (if head (capIdx i) = v then (1 : ℝ) else 0) -
        (if tail (capIdx i) = v then 1 else 0) = M i v) :
    ((finCircuit tail head capEdges hconn).capIncidenceMatrix ℝ).submatrix eCap eVert = M := by
  ext i v
  simp only [Matrix.submatrix_apply, Circuit.capIncidenceMatrix_apply]
  have hhead : ((finCircuit tail head capEdges hconn).capOrientation.head (eCap i) = eVert v) ↔
      head (capIdx i) = v := by
    rw [Subtype.ext_iff, heVert v, capOrientation_coe_head]
    change head (eCap i).1 = v ↔ head (capIdx i) = v; rw [heCap i]
  have htail : ((finCircuit tail head capEdges hconn).capOrientation.tail (eCap i) = eVert v) ↔
      tail (capIdx i) = v := by
    rw [Subtype.ext_iff, heVert v, capOrientation_coe_tail]
    change tail (eCap i).1 = v ↔ tail (capIdx i) = v; rw [heCap i]
  simp only [hhead, htail]; exact hM i v

/-- Canonical vertex equivalence `Fin n ≃ V((finCircuit tail head capEdges hconn).capSubgraph)`. -/
def finCapVertEquiv {n m : ℕ} (tail head : Fin m → Fin n) (capEdges : Set (Fin m))
    (hconn : (finCircuitGraph tail head).Connected) :
    Fin n ≃ V((finCircuit tail head capEdges hconn).capSubgraph) where
  toFun v := ⟨v, trivial⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical capacitive branch equivalence
`Fin nC ≃ E((finCircuit tail head {e | e.1 < nC} hconn).capSubgraph)`. -/
def finCapEdgeEquivLt {n m nC : ℕ} (tail head : Fin m → Fin n) (hnC : nC ≤ m)
    (hconn : (finCircuitGraph tail head).Connected) :
    Fin nC ≃ E((finCircuit tail head {e : Fin m | e.1 < nC} hconn).capSubgraph) where
  toFun i := ⟨⟨i.1, lt_of_lt_of_le i.2 hnC⟩, ⟨trivial, i.2⟩⟩
  invFun e := ⟨e.1.1, e.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Entry `fundPathMatrix C hF e f = 1` when `f` is parallel to `e` with matching orientation. -/
theorem fundPathMatrix_eq_one_of_parallel_link {α β : Type*} [DecidableEq β]
    (C : Circuit α β) {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (e : E(C.capSubgraph)) (f : E(F))
    (hlink : F.IsLink f.1 (C.capOrientation.tail e).1 (C.capOrientation.head e).1)
    (hne : (C.capOrientation.tail e).1 ≠ (C.capOrientation.head e).1)
    (hdir : (C.capOrientation.tail ⟨f.1, hF.le.edgeSet_mono f.2⟩).1 =
      (C.capOrientation.tail e).1) :
    fundPathMatrix C hF e f = 1 := by
  classical
  have hpath : fundPath C hF e = hlink.toWalk :=
    fundPath_eq_of_isPath C hF e (hlink.isPath_toWalk_iff.mpr hne)
  rw [fundPathMatrix_def]; dsimp only
  rw [hpath, Graph.IsLink.toWalk_eq_cons, walkChain_cons, walkChain_nil, add_zero]
  let oF := C.capOrientation.restrict hF.le
  let f' : E(F) := ⟨f.1, hlink.edge_mem⟩
  have ht' : (oF.tail f' : α) = (C.capOrientation.tail e).1 :=
    (Graph.Orientation.coe_restrict_tail C.capOrientation hF.le f').trans hdir
  have hh' : (oF.head f' : α) = (C.capOrientation.head e).1 := by
    rcases (oF.isLink f').eq_and_eq_or_eq_and_eq hlink with ⟨_, hh⟩ | ⟨ht, _⟩
    · exact hh
    · exact absurd (ht.symm.trans ht').symm hne
  have hfeq : (⟨f.1, hlink.edge_mem⟩ : E(F)) = f := Subtype.ext rfl
  split_ifs with hcond
  · rw [hfeq]; simp [Pi.single_eq_same]
  · exact absurd ⟨ht', hh'⟩ hcond

/-- Diagonal entry `fundPathMatrix C hF e f = 1` for a forest edge `e` matching `f`. -/
theorem fundPathMatrix_self_forest {α β : Type*} [DecidableEq β]
    (C : Circuit α β) {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (e : E(C.capSubgraph)) (f : E(F)) (he : e = ⟨f.1, hF.le.edgeSet_mono f.2⟩) :
    fundPathMatrix C hF e f = 1 := by
  subst he
  have h := fundPathMatrix_of_mem_forest C hF f f
  split_ifs at h with hEq
  · exact h
  · exact absurd rfl hEq

/-- Off-diagonal entry `fundPathMatrix C hF e f = 0` for a forest edge `e` distinct from `f`. -/
theorem fundPathMatrix_ne_forest {α β : Type*} [DecidableEq β]
    (C : Circuit α β) {F : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (e : E(C.capSubgraph)) (f' f : E(F))
    (he : e = ⟨f'.1, hF.le.edgeSet_mono f'.2⟩) (hne : f'.1 ≠ f.1) :
    fundPathMatrix C hF e f = 0 := by
  subst he
  have h := fundPathMatrix_of_mem_forest C hF f' f
  split_ifs at h with hEq
  · exact absurd (congrArg Subtype.val hEq) hne
  · exact h

end Helpers

/-! ### Two-Node Single-Capacitive-Branch Circuit Helpers (Sections 4.2–4.4) -/

section TwoNodeHelpers

/-- Tail incidence map `fun _ : Fin m ↦ 0` for two-node parallel-branch circuits. -/
def twoNodeTail (m : ℕ) : Fin m → Fin 2 := fun _ ↦ 0

theorem twoNodeTail_def (m : ℕ) : twoNodeTail m = fun _ : Fin m ↦ 0 := rfl

@[simp]
theorem twoNodeTail_apply (m : ℕ) (e : Fin m) : twoNodeTail m e = 0 := rfl

/-- Head incidence map `fun _ : Fin m ↦ 1` for two-node parallel-branch circuits. -/
def twoNodeHead (m : ℕ) : Fin m → Fin 2 := fun _ ↦ 1

theorem twoNodeHead_def (m : ℕ) : twoNodeHead m = fun _ : Fin m ↦ 1 := rfl

@[simp]
theorem twoNodeHead_apply (m : ℕ) (e : Fin m) : twoNodeHead m e = 1 := rfl

/-- Connectedness of the two-node multigraph whenever `1 ≤ m`. -/
theorem twoNodeGraph_connected {m : ℕ} (hm : 1 ≤ m) :
    (finCircuitGraph (twoNodeTail m) (twoNodeHead m)).Connected := by
  refine connected_finCircuitGraph_of_root _ _ 0 fun z ↦ ?_
  fin_cases z
  · exact Graph.Reachable.refl (Set.mem_univ 0)
  · exact Graph.IsLink.reachable (G := finCircuitGraph (twoNodeTail m) (twoNodeHead m))
      (e := ⟨0, hm⟩) (Or.inl ⟨rfl, rfl⟩)

/-- Canonical two-node, `m`-branch circuit with `e₀ : 0 → 1` capacitive and
`e₁, ..., e_{m-1} : 0 → 1` inductive. -/
def twoNodeSingleCapCircuit (m : ℕ) (hm : 1 ≤ m) : Circuit (Fin 2) (Fin m) :=
  finCircuit (twoNodeTail m) (twoNodeHead m) {e : Fin m | e.1 < 1} (twoNodeGraph_connected hm)

theorem twoNodeSingleCapCircuit_def (m : ℕ) (hm : 1 ≤ m) :
    twoNodeSingleCapCircuit m hm =
      finCircuit (twoNodeTail m) (twoNodeHead m) {e : Fin m | e.1 < 1}
        (twoNodeGraph_connected hm) := rfl

@[simp]
theorem twoNodeSingleCapCircuit_indEdges_iff (m : ℕ) (hm : 1 ≤ m) (e : Fin m) :
    e ∈ (twoNodeSingleCapCircuit m hm).indEdges ↔ ¬ e.1 < 1 := by
  rw [twoNodeSingleCapCircuit_def, finCircuit_indEdges_iff]
  rfl

/-- `Fintype` instance on vertices of `twoNodeSingleCapCircuit`. -/
instance instFintypeVertexTwoNodeSingleCapCircuit (m : ℕ) (hm : 1 ≤ m) :
    Fintype V((twoNodeSingleCapCircuit m hm).graph) :=
  Fintype.ofEquiv (Fin 2) (Equiv.Set.univ (Fin 2)).symm

/-- `Fintype` instance on edges of `twoNodeSingleCapCircuit`. -/
instance instFintypeEdgeTwoNodeSingleCapCircuit (m : ℕ) (hm : 1 ≤ m) :
    Fintype E((twoNodeSingleCapCircuit m hm).graph) :=
  Fintype.ofEquiv (Fin m) (Equiv.Set.univ (Fin m)).symm

/-- Capacitive incidence matrix $\begin{pmatrix} -1 & 1 \end{pmatrix}$ for
`twoNodeSingleCapCircuit`. -/
theorem twoNodeSingleCapCircuit_capIncidenceMatrix {m : ℕ} (hm : 1 ≤ m) :
    ((twoNodeSingleCapCircuit m hm).capIncidenceMatrix ℝ).submatrix
        (finCapEdgeEquivLt (twoNodeTail m) (twoNodeHead m) hm (twoNodeGraph_connected hm))
        (finCapVertEquiv (twoNodeTail m) (twoNodeHead m) {e : Fin m | e.1 < 1}
          (twoNodeGraph_connected hm)) =
      Matrix.of ![![(-1 : ℝ), 1]] := by
  refine finCircuit_capIncidenceMatrix_eq (twoNodeTail m) (twoNodeHead m) {e : Fin m | e.1 < 1}
    (twoNodeGraph_connected hm) (fun _ ↦ ⟨0, hm⟩)
    (finCapEdgeEquivLt (twoNodeTail m) (twoNodeHead m) hm (twoNodeGraph_connected hm))
    (fun i ↦ by fin_cases i; rfl)
    (finCapVertEquiv (twoNodeTail m) (twoNodeHead m) {e : Fin m | e.1 < 1}
      (twoNodeGraph_connected hm))
    (fun _ ↦ rfl) _ ?_
  intro i v; fin_cases i; fin_cases v <;> norm_num [twoNodeHead_apply, twoNodeTail_apply]

/-- Topological invariants of `twoNodeSingleCapCircuit` when `2 ≤ m`. -/
theorem twoNodeSingleCapCircuit_invariants {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 ≤ m) :
    Fintype.card (twoNodeSingleCapCircuit m hm1).indShuntedIslands = 1 ∧
      Matrix.rank ((twoNodeSingleCapCircuit m hm1).capIncidenceMatrix ℝ) = 1 ∧
      (twoNodeSingleCapCircuit m hm1).capCycleRank = 0 ∧
      (twoNodeSingleCapCircuit m hm1).capGenus = 0 ∧
      Fintype.card (twoNodeSingleCapCircuit m hm1).capShuntedIslands = 1 := by
  refine finCircuit_invariants_of_single_islands (twoNodeSingleCapCircuit m hm1) rfl
    (finCapEdgeEquivLt (twoNodeTail m) (twoNodeHead m) hm1 (twoNodeGraph_connected hm1))
    0 (fun z ↦ ?_) 0 (fun z ↦ ?_) (by decide) (by decide)
  · fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (G := (twoNodeSingleCapCircuit m hm1).capSubgraph)
        (e := ⟨0, hm1⟩) ⟨(finCapEdgeEquivLt (twoNodeTail m) (twoNodeHead m) hm1
          (twoNodeGraph_connected hm1) 0).2.2, Or.inl ⟨rfl, rfl⟩⟩
  · fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (G := (twoNodeSingleCapCircuit m hm1).indSubgraph)
        (e := ⟨1, hm2⟩) ⟨(twoNodeSingleCapCircuit_indEdges_iff m hm1 ⟨1, hm2⟩).mpr (by simp),
          Or.inl ⟨rfl, rfl⟩⟩

/-- Generic energy and Lagrangian reduction for `twoNodeSingleCapCircuit 2`. -/
theorem twoNodeSingleCapCircuit_reduction_m2 (E_C E_I : ℝ → ℝ)
    (q : Unit → ℝ) (φ φ_dot : Fin 2 → ℝ) :
    let A := finIncidenceMatrix (twoNodeTail 2) (twoNodeHead 2)
    let capIdx : Unit → Fin 2 := fun _ ↦ 0
    let indIdx : Unit → Fin 2 := fun _ ↦ 1
    let Q := q ()
    let Φ := φ 1 - φ 0
    totalCircuitEnergy A indIdx (fun _ x ↦ E_C x) (fun _ x ↦ E_I x) q φ =
      E_C Q + E_I Φ ∧
    circuitLagrangian A capIdx indIdx (fun _ x ↦ E_C x) (fun _ x ↦ E_I x) q φ φ_dot =
      Q * (φ_dot 1 - φ_dot 0) - (E_C Q + E_I Φ) := by
  intro A capIdx indIdx Q Φ
  have hind : (A *ᵥ φ) 1 = Φ := by rw [finIncidenceMatrix_mulVec_apply]; rfl
  have hetot : totalCircuitEnergy A indIdx (fun _ x ↦ E_C x) (fun _ x ↦ E_I x) q φ =
      E_C Q + E_I Φ := by
    rw [totalCircuitEnergy_def, Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit)]
    simp only [indIdx, hind, Q]
  have hkin : q ⬝ᵥ (A.submatrix capIdx id *ᵥ φ_dot) = Q * (φ_dot 1 - φ_dot 0) :=
    dotProduct_unit_submatrix_finIncidenceMatrix_mulVec (twoNodeTail 2) (twoNodeHead 2) 0 q φ_dot
  refine ⟨hetot, ?_⟩
  rw [circuitLagrangian_def, hetot, hkin]; ring

/-- Generic energy and Lagrangian reduction for `twoNodeSingleCapCircuit 3`. -/
theorem twoNodeSingleCapCircuit_reduction_m3 (E_C E_I1 E_I2 : ℝ → ℝ)
    (q : Unit → ℝ) (φ φ_dot : Fin 2 → ℝ) :
    let A := finIncidenceMatrix (twoNodeTail 3) (twoNodeHead 3)
    let capIdx : Unit → Fin 3 := fun _ ↦ 0
    let indIdx : Fin 2 → Fin 3 := fun i ↦ ⟨i.1 + 1, by omega⟩
    let Q := q ()
    let Φ := φ 1 - φ 0
    totalCircuitEnergy A indIdx (fun _ x ↦ E_C x) (fun i x ↦ ![E_I1, E_I2] i x) q φ =
      E_C Q + E_I1 Φ + E_I2 Φ ∧
    circuitLagrangian A capIdx indIdx (fun _ x ↦ E_C x) (fun i x ↦ ![E_I1, E_I2] i x) q φ φ_dot =
      Q * (φ_dot 1 - φ_dot 0) - (E_C Q + E_I1 Φ + E_I2 Φ) := by
  intro A capIdx indIdx Q Φ
  have hind0 : (A *ᵥ φ) ⟨(0 : Fin 2).1 + 1, by omega⟩ = Φ := by
    rw [finIncidenceMatrix_mulVec_apply]; rfl
  have hind1 : (A *ᵥ φ) ⟨(1 : Fin 2).1 + 1, by omega⟩ = Φ := by
    rw [finIncidenceMatrix_mulVec_apply]; rfl
  have hetot : totalCircuitEnergy A indIdx (fun _ x ↦ E_C x)
      (fun i x ↦ ![E_I1, E_I2] i x) q φ = E_C Q + E_I1 Φ + E_I2 Φ := by
    rw [totalCircuitEnergy_def, Fintype.sum_unique (ι := Unit), Fin.sum_univ_two]
    simp only [indIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hind0, hind1, Q]
    ring
  have hkin : q ⬝ᵥ (A.submatrix capIdx id *ᵥ φ_dot) = Q * (φ_dot 1 - φ_dot 0) :=
    dotProduct_unit_submatrix_finIncidenceMatrix_mulVec (twoNodeTail 3) (twoNodeHead 3) 0 q φ_dot
  refine ⟨hetot, ?_⟩
  rw [circuitLagrangian_def, hetot, hkin]; ring

end TwoNodeHelpers

end Papers.arxiv_2304_08531
