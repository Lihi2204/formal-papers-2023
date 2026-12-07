module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
public import Papers.arxiv_2309_01632.Problem

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Reduction from Directed Hamiltonian Cycle to Decision Cell Selection

This module constructs the polynomial-time reduction `dirHamCycleToDCS` from
`Cslib.Complexity.DirHamCycle` to `DCSLanguage` (and `DCSGradientFreeLanguage`), establishes its
structural graph and flow properties (including divergence-freeness of the constructed flow), and
proves native multitape polynomial-time computability `computableInPolyTime_dirHamCycleToDCS`.

## Main definitions

- `Papers.arxiv_2309_01632.redPathLen`, `Papers.arxiv_2309_01632.redStride`,
  `Papers.arxiv_2309_01632.redVid`: gadget dimensions and injective vertex numbering.
- `Papers.arxiv_2309_01632.redGraph`, `Papers.arxiv_2309_01632.redFlow`,
  `Papers.arxiv_2309_01632.dirHamCycleToDCS`: the polynomial-time reduction to `DCSInstance`.
- `Papers.arxiv_2309_01632.redOrientation`: canonical reference orientation matching `redEdges`.

## Main results

- `redGraph_adj_iff`: exact six-case adjacency characterization of `(redGraph D).induced`.
- `redFlow_apply`: exact coordinate evaluation of the constructed single flow.
- `dirHamCycleToDCS_isGradientFree`: every reduced instance is gradient-free (`B₁ f = 0`).
- `computableInPolyTime_dirHamCycleToDCS`: `dirHamCycleToDCS` runs in native polynomial time.
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section ReductionDefinitions

/-- Path length `M(m) = (m + 1)^2` for each vertex gadget in the `DirHamCycle → DCS` reduction. -/
@[expose] def redPathLen (m : ℕ) : ℕ := (m + 1) * (m + 1)

/-- Explicit formula for `redPathLen m`. -/
theorem redPathLen_eq (m : ℕ) : redPathLen m = (m + 1) * (m + 1) := by
  rfl

/-- Vertex stride `S(m) = M(m) + 1` separating vertex gadgets in the vertex numbering. -/
@[expose] def redStride (m : ℕ) : ℕ := redPathLen m + 1

/-- Vertex identifier `vid(m, i, t) = i * S(m) + t` for the `t`-th node on the `i`-th gadget. -/
@[expose] def redVid (m i t : ℕ) : ℕ := i * redStride m + t

/-- Vertex list `0, 1, ..., m * S(m) - 1` of the reduced graph. -/
def redVertices (D : Cslib.Complexity.Graph) : List ℕ :=
  let m := D.distinctVertices.length
  List.range (m * redStride m)

/-- Path edges `(vid(i, t), vid(i, t + 1))` for all `i < m` and `t < M(m)`. -/
def redPathEdges (D : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let m := D.distinctVertices.length
  (List.range m).flatMap fun i ↦
    (List.range (redPathLen m)).map fun t ↦ (redVid m i t, redVid m i (t + 1))

/-- Return edges `(vid(i, M(m)), vid(i, 0))` closing each vertex gadget into a cycle. -/
def redReturnEdges (D : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let m := D.distinctVertices.length
  (List.range m).map fun i ↦ (redVid m i (redPathLen m), redVid m i 0)

/-- Connecting edges `(vid(i, M(m)), vid(j, 0))` for distinct `i ≠ j` with `(V[i], V[j]) ∈ E(D)`. -/
def redConnEdges (D : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let V := D.distinctVertices
  let m := V.length
  (List.range m).flatMap fun i ↦
    ((List.range m).filter fun j ↦
      (i != j) && D.arcBool (V.getD i 0) (V.getD j 0)).map fun j ↦
        (redVid m i (redPathLen m), redVid m j 0)

/-- All oriented edges of the reduced graph: path edges, return edges, then connecting edges. -/
def redEdges (D : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  redPathEdges D ++ redReturnEdges D ++ redConnEdges D

/-- The reduced undirected graph (with oriented reference edge list) for `D`. -/
def redGraph (D : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  ⟨redVertices D, redEdges D⟩

/-- The single rational edge flow for the reduced instance: `1` on all path and return edges,
`0` on all connecting edges. -/
def redFlow (D : Cslib.Complexity.Graph) : List ℚ :=
  let m := D.distinctVertices.length
  List.replicate (m * redPathLen m + m) (1 : ℚ) ++ List.replicate (redConnEdges D).length (0 : ℚ)

/-- Trivial gradient-free NO-instance of `DCS` (`loss = 0`, threshold `0`). -/
def dcsNoInstance : DCSInstance := ⟨⟨[], []⟩, [], 0, 0⟩

/-- Trivial gradient-free YES-instance of `DCS` (`loss = 0 < 1`). -/
def dcsYesInstance : DCSInstance := ⟨⟨[], []⟩, [], 0, 1⟩

/-- **Polynomial-time reduction from Directed Hamiltonian Cycle to Decision Cell Selection**:
handles `|V| = 0` and `|V| = 1` directly, and for `|V| = m ≥ 2` maps `D` to
`(redGraph D, [redFlow D], 1, m + 1)`. -/
def dirHamCycleToDCS (D : Cslib.Complexity.Graph) : DCSInstance :=
  let V := D.distinctVertices
  let m := V.length
  if m == 0 then dcsNoInstance
  else if m == 1 then
    if D.arcBool (V.getD 0 0) (V.getD 0 0) then dcsYesInstance else dcsNoInstance
  else
    ⟨redGraph D, [redFlow D], 1, ((m + 1 : ℕ) : ℚ)⟩

end ReductionDefinitions

section StructuralProperties

/-- `redPathLen m ≥ 9` whenever `2 ≤ m`. -/
theorem nine_le_redPathLen {m : ℕ} (hm : 2 ≤ m) : 9 ≤ redPathLen m := by
  unfold redPathLen
  nlinarith

/-- `redStride m` is always positive. -/
theorem redStride_pos (m : ℕ) : 0 < redStride m := by
  unfold redStride
  omega

/-- `redPathLen m < redStride m`. -/
theorem redPathLen_lt_redStride (m : ℕ) : redPathLen m < redStride m :=
  Nat.lt_succ_self _

/-- Any index `t < redPathLen m` satisfies `t < redStride m`. -/
theorem lt_redStride_of_lt_redPathLen {m t : ℕ} (ht : t < redPathLen m) : t < redStride m :=
  Nat.lt_succ_of_lt ht

/-- Any index `t < redPathLen m` satisfies `t + 1 < redStride m`. -/
theorem succ_lt_redStride {m t : ℕ} (ht : t < redPathLen m) : t + 1 < redStride m :=
  Nat.succ_lt_succ ht

/-- Decoding the block index `i` from `redVid m i t`. -/
theorem redVid_div {m i t : ℕ} (ht : t < redStride m) :
    redVid m i t / redStride m = i := by
  unfold redVid
  rw [mul_comm, Nat.mul_add_div (redStride_pos m), Nat.div_eq_of_lt ht, add_zero]

/-- Decoding the position `t` from `redVid m i t`. -/
theorem redVid_mod {m i t : ℕ} (ht : t < redStride m) :
    redVid m i t % redStride m = t := by
  unfold redVid
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-- `redVid m` is injective on `ℕ × Fin (redStride m)`. -/
theorem redVid_inj {m i₁ i₂ t₁ t₂ : ℕ}
    (ht₁ : t₁ < redStride m) (ht₂ : t₂ < redStride m)
    (h : redVid m i₁ t₁ = redVid m i₂ t₂) : i₁ = i₂ ∧ t₁ = t₂ := by
  constructor
  · have := congrArg (· / redStride m) h
    rwa [redVid_div ht₁, redVid_div ht₂] at this
  · have := congrArg (· % redStride m) h
    rwa [redVid_mod ht₁, redVid_mod ht₂] at this

/-- Every gadget vertex `redVid m i t` with `i < m` and `t < redStride m` lies in
`redVertices D`. -/
theorem redVid_lt {m i t : ℕ} (hi : i < m) (ht : t < redStride m) :
    redVid m i t < m * redStride m := by
  unfold redVid
  have h1 : (i + 1) * redStride m ≤ m * redStride m := Nat.mul_le_mul_right _ hi
  have h2 : i * redStride m + t < (i + 1) * redStride m := by
    rw [Nat.add_mul, one_mul]
    omega
  exact lt_of_lt_of_le h2 h1

/-- Membership in `(redGraph D).vertices`. -/
theorem mem_redGraph_vertices_iff (D : Cslib.Complexity.Graph) (v : ℕ) :
    v ∈ (redGraph D).vertices ↔
      v < D.distinctVertices.length * redStride D.distinctVertices.length := by
  simp [redGraph, redVertices]

/-- Every vertex in `redGraph D` has a canonical `(i, t)` decomposition. -/
theorem eq_redVid_div_mod {m v : ℕ} (hv : v < m * redStride m) :
    v / redStride m < m ∧ v % redStride m < redStride m ∧
      v = redVid m (v / redStride m) (v % redStride m) := by
  have hS : 0 < redStride m := redStride_pos m
  refine ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt v hS, ?_⟩
  unfold redVid
  rw [mul_comm]
  exact (Nat.div_add_mod v (redStride m)).symm

/-- Length of `redPathEdges D`. -/
theorem length_redPathEdges (D : Cslib.Complexity.Graph) :
    (redPathEdges D).length =
      D.distinctVertices.length * redPathLen D.distinctVertices.length := by
  simp [redPathEdges, List.length_flatMap, List.sum_replicate]

/-- Length of `redReturnEdges D`. -/
theorem length_redReturnEdges (D : Cslib.Complexity.Graph) :
    (redReturnEdges D).length = D.distinctVertices.length := by
  simp [redReturnEdges]

/-- Membership in `redPathEdges D`. -/
theorem mem_redPathEdges_iff (D : Cslib.Complexity.Graph) (e : ℕ × ℕ) :
    e ∈ redPathEdges D ↔
      ∃ i < D.distinctVertices.length, ∃ t < redPathLen D.distinctVertices.length,
        e = (redVid D.distinctVertices.length i t, redVid D.distinctVertices.length i (t + 1)) := by
  simp only [redPathEdges, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, t, ht, rfl⟩
    exact ⟨i, hi, t, ht, rfl⟩
  · rintro ⟨i, hi, t, ht, rfl⟩
    exact ⟨i, hi, t, ht, rfl⟩

/-- Membership in `redReturnEdges D`. -/
theorem mem_redReturnEdges_iff (D : Cslib.Complexity.Graph) (e : ℕ × ℕ) :
    e ∈ redReturnEdges D ↔
      ∃ i < D.distinctVertices.length,
        e = (redVid D.distinctVertices.length i (redPathLen D.distinctVertices.length),
          redVid D.distinctVertices.length i 0) := by
  simp only [redReturnEdges, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

/-- Membership in `redConnEdges D`. -/
theorem mem_redConnEdges_iff (D : Cslib.Complexity.Graph) (e : ℕ × ℕ) :
    e ∈ redConnEdges D ↔
      ∃ i < D.distinctVertices.length, ∃ j < D.distinctVertices.length,
        i ≠ j ∧ (D.distinctVertices.getD i 0, D.distinctVertices.getD j 0) ∈ D.edges ∧
        e = (redVid D.distinctVertices.length i (redPathLen D.distinctVertices.length),
          redVid D.distinctVertices.length j 0) := by
  simp only [redConnEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, bne_iff_ne, ne_eq, Cslib.Complexity.Graph.arcBool_eq_true_iff]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hne, harc⟩, rfl⟩
    exact ⟨i, hi, j, hj, hne, harc, rfl⟩
  · rintro ⟨i, hi, j, hj, hne, harc, rfl⟩
    exact ⟨i, hi, j, ⟨hj, hne, harc⟩, rfl⟩

/-- Membership in `(redGraph D).edges`. -/
theorem mem_redEdges_iff (D : Cslib.Complexity.Graph) (e : ℕ × ℕ) :
    e ∈ (redGraph D).edges ↔ e ∈ redPathEdges D ∨ e ∈ redReturnEdges D ∨ e ∈ redConnEdges D := by
  simp [redGraph, redEdges]

/-- `redPathEdges D` has no duplicate entries. -/
theorem nodup_redPathEdges (D : Cslib.Complexity.Graph) : (redPathEdges D).Nodup := by
  unfold redPathEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · refine List.Nodup.map (fun t₁ t₂ h ↦ ?_) List.nodup_range
    have h1 := congrArg Prod.fst h
    unfold redVid at h1
    omega
  · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} hi₁ hi₂ hne ↦ ?_) List.nodup_range
    intro e he₁ he₂
    simp only [List.mem_map, List.mem_range] at he₁ he₂
    obtain ⟨t₁, ht₁, rfl⟩ := he₁
    obtain ⟨t₂, ht₂, hEq⟩ := he₂
    have h1 := congrArg Prod.fst hEq
    exact hne (redVid_inj (lt_redStride_of_lt_redPathLen ht₂)
      (lt_redStride_of_lt_redPathLen ht₁) h1).1.symm

/-- `redReturnEdges D` has no duplicate entries. -/
theorem nodup_redReturnEdges (D : Cslib.Complexity.Graph) : (redReturnEdges D).Nodup := by
  unfold redReturnEdges
  refine List.Nodup.map (fun i₁ i₂ h ↦ ?_) List.nodup_range
  have h1 := congrArg Prod.snd h
  exact (redVid_inj (redStride_pos _) (redStride_pos _) h1).1

/-- `redConnEdges D` has no duplicate entries. -/
theorem nodup_redConnEdges (D : Cslib.Complexity.Graph) : (redConnEdges D).Nodup := by
  unfold redConnEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · refine List.Nodup.map (fun j₁ j₂ h ↦ ?_) (List.Nodup.filter _ List.nodup_range)
    have h2 := congrArg Prod.snd h
    exact (redVid_inj (redStride_pos _) (redStride_pos _) h2).1
  · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} hi₁ hi₂ hne ↦ ?_) List.nodup_range
    intro e he₁ he₂
    simp only [List.mem_map, List.mem_filter, List.mem_range] at he₁ he₂
    obtain ⟨j₁, -, rfl⟩ := he₁
    obtain ⟨j₂, -, hEq⟩ := he₂
    have h1 := congrArg Prod.fst hEq
    have hlt : redPathLen D.distinctVertices.length < redStride D.distinctVertices.length := by
      unfold redStride; omega
    exact hne (redVid_inj hlt hlt h1).1.symm

/-- When `2 ≤ m`, no edge of `redEdges D` appears in reverse, and all three edge classes are
pairwise disjoint. -/
theorem redEdges_no_reverse {D : Cslib.Complexity.Graph}
    (hm : 2 ≤ D.distinctVertices.length) {a b : ℕ}
    (h1 : (a, b) ∈ (redGraph D).edges) (h2 : (b, a) ∈ (redGraph D).edges) : False := by
  have hM : 9 ≤ redPathLen D.distinctVertices.length := nine_le_redPathLen hm
  have hltM : redPathLen D.distinctVertices.length < redStride D.distinctVertices.length :=
    redPathLen_lt_redStride _
  have h0 : 0 < redStride D.distinctVertices.length := redStride_pos _
  have hclass : ∀ x y, (x, y) ∈ (redGraph D).edges →
      (x / redStride D.distinctVertices.length = y / redStride D.distinctVertices.length ∧
        y % redStride D.distinctVertices.length = x % redStride D.distinctVertices.length + 1) ∨
      (x % redStride D.distinctVertices.length = redPathLen D.distinctVertices.length ∧
        y % redStride D.distinctVertices.length = 0) := by
    intro x y hxy
    rw [mem_redEdges_iff] at hxy
    rcases hxy with hp | hr | hc
    · rw [mem_redPathEdges_iff] at hp
      obtain ⟨i, -, t, ht, hEq⟩ := hp
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have ht1 := lt_redStride_of_lt_redPathLen ht
      have ht2 := succ_lt_redStride ht
      left
      rw [redVid_div ht1, redVid_div ht2, redVid_mod ht1, redVid_mod ht2]
      exact ⟨rfl, rfl⟩
    · rw [mem_redReturnEdges_iff] at hr
      obtain ⟨i, -, hEq⟩ := hr
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      right
      rw [redVid_mod hltM, redVid_mod h0]
      exact ⟨rfl, rfl⟩
    · rw [mem_redConnEdges_iff] at hc
      obtain ⟨i, -, j, -, -, -, hEq⟩ := hc
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      right
      rw [redVid_mod hltM, redVid_mod h0]
      exact ⟨rfl, rfl⟩
  rcases hclass a b h1 with ⟨_, hba⟩ | ⟨ha, hb⟩ <;>
    rcases hclass b a h2 with ⟨_, hab⟩ | ⟨hb', ha'⟩ <;> omega

/-- When `2 ≤ m`, `(redGraph D).edges` has no duplicate entries. -/
theorem nodup_redEdges {D : Cslib.Complexity.Graph} (hm : 2 ≤ D.distinctVertices.length) :
    (redGraph D).edges.Nodup := by
  have hM : 9 ≤ redPathLen D.distinctVertices.length := nine_le_redPathLen hm
  have hltM : redPathLen D.distinctVertices.length < redStride D.distinctVertices.length :=
    redPathLen_lt_redStride _
  have h0 : 0 < redStride D.distinctVertices.length := redStride_pos _
  have hPR : List.Disjoint (redPathEdges D) (redReturnEdges D) := by
    intro e hp hr
    rw [mem_redPathEdges_iff] at hp
    rw [mem_redReturnEdges_iff] at hr
    obtain ⟨i, -, t, ht, rfl⟩ := hp
    obtain ⟨j, -, hEq⟩ := hr
    have h2 := congrArg Prod.snd hEq
    have := (redVid_inj (succ_lt_redStride ht) h0 h2).2
    omega
  have hPC : List.Disjoint (redPathEdges D) (redConnEdges D) := by
    intro e hp hc
    rw [mem_redPathEdges_iff] at hp
    rw [mem_redConnEdges_iff] at hc
    obtain ⟨i, -, t, ht, rfl⟩ := hp
    obtain ⟨i', -, j', -, -, -, hEq⟩ := hc
    have h2 := congrArg Prod.snd hEq
    have := (redVid_inj (succ_lt_redStride ht) h0 h2).2
    omega
  have hRC : List.Disjoint (redReturnEdges D) (redConnEdges D) := by
    intro e hr hc
    rw [mem_redReturnEdges_iff] at hr
    rw [mem_redConnEdges_iff] at hc
    obtain ⟨i, -, rfl⟩ := hr
    obtain ⟨i', -, j', -, hne, -, hEq⟩ := hc
    have hi := (redVid_inj hltM hltM (congrArg Prod.fst hEq)).1
    have hj := (redVid_inj h0 h0 (congrArg Prod.snd hEq)).1
    exact hne (hi.symm.trans hj)
  change (redPathEdges D ++ redReturnEdges D ++ redConnEdges D).Nodup
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨nodup_redPathEdges D, nodup_redReturnEdges D,
    fun a ha b hb hab ↦ hPR ha (hab ▸ hb)⟩, nodup_redConnEdges D, ?_⟩
  intro a ha b hb hab
  subst hab
  rcases List.mem_append.mp ha with hp | hr
  · exact hPC hp hb
  · exact hRC hr hb

/-- Every edge of `(redGraph D).induced` corresponds to a unique oriented edge in
`(redGraph D).edges` when `2 ≤ m`. -/
theorem exists_mem_redEdges_of_edgeSet {D : Cslib.Complexity.Graph}
    (e : (redGraph D).induced.edgeSet) :
    ∃ d : (redGraph D).induced.Dart,
      d.edge = e.1 ∧ (d.fst.val, d.snd.val) ∈ (redGraph D).edges := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, Cslib.Complexity.Graph.induced_adj,
      Cslib.Complexity.Graph.toSimpleGraph_adj] at hs
    rcases hs.2 with h1 | h2
    · refine ⟨⟨(u, v), ?_⟩, rfl, h1⟩
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
      exact ⟨hs.1, Or.inl h1⟩
    · refine ⟨⟨(v, u), ?_⟩, Sym2.eq_swap, h2⟩
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
      exact ⟨Ne.symm hs.1, Or.inl h2⟩

/-- The canonical reference orientation on `(redGraph D).induced` matching the orientation of
`(redGraph D).edges`. -/
noncomputable def redOrientation (D : Cslib.Complexity.Graph) :
    EdgeOrientation (redGraph D).induced where
  dart e := (exists_mem_redEdges_of_edgeSet e).choose
  dart_edge e := (exists_mem_redEdges_of_edgeSet e).choose_spec.1

/-- Every reference dart of `redOrientation D` appears in `(redGraph D).edges`. -/
theorem redOrientation_mem_edges (D : Cslib.Complexity.Graph)
    (e : (redGraph D).induced.edgeSet) :
    (((redOrientation D).dart e).fst.val, ((redOrientation D).dart e).snd.val) ∈
      (redGraph D).edges :=
  (exists_mem_redEdges_of_edgeSet e).choose_spec.2

/-- Exact evaluation of `orientedFlowOfList` on `(redGraph D, redFlow D)` under `redOrientation D`:
`1` on path and return edges, `0` on connecting edges. -/
theorem redFlow_apply {D : Cslib.Complexity.Graph} (hm : 2 ≤ D.distinctVertices.length)
    (e : (redGraph D).induced.edgeSet) :
    let d := (redOrientation D).dart e
    orientedFlowOfList (redGraph D) (redOrientation D) (redFlow D) e =
      if (d.fst.val, d.snd.val) ∈ redPathEdges D ∨ (d.fst.val, d.snd.val) ∈ redReturnEdges D
      then 1 else 0 := by
  classical
  dsimp only
  set d := (redOrientation D).dart e with hd
  have hmem : (d.fst.val, d.snd.val) ∈ (redGraph D).edges := redOrientation_mem_edges D e
  obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem hmem
  have hnodup : (redGraph D).edges.Nodup := nodup_redEdges hm
  have hnorev : (d.snd.val, d.fst.val) ∉ (redGraph D).edges :=
    fun hrev ↦ redEdges_no_reverse hm hmem hrev
  rw [orientedFlowOfList_apply, ← hd]
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (redGraph D).edges.length)]
  · simp only [Fin.getElem_fin, hkEq, ↓reduceIte]
    have hlenPR : (redPathEdges D ++ redReturnEdges D).length =
        D.distinctVertices.length * redPathLen D.distinctVertices.length +
        D.distinctVertices.length := by
      rw [List.length_append, length_redPathEdges, length_redReturnEdges]
    have hlenE : (redGraph D).edges.length =
        (D.distinctVertices.length * redPathLen D.distinctVertices.length +
          D.distinctVertices.length) + (redConnEdges D).length := by
      change (redPathEdges D ++ redReturnEdges D ++ redConnEdges D).length = _
      rw [List.length_append, hlenPR]
    by_cases hPR : (d.fst.val, d.snd.val) ∈ redPathEdges D ∨
        (d.fst.val, d.snd.val) ∈ redReturnEdges D
    · simp only [hPR, ↓reduceIte]
      have hklt : k < D.distinctVertices.length * redPathLen D.distinctVertices.length +
          D.distinctVertices.length := by
        by_contra hge
        push Not at hge
        have hmemC : (d.fst.val, d.snd.val) ∈ redConnEdges D := by
          rw [← hkEq]
          have hget : (redGraph D).edges[k]'hk =
              (redConnEdges D)[k - (redPathEdges D ++ redReturnEdges D).length]'(by omega) := by
            change (redPathEdges D ++ redReturnEdges D ++ redConnEdges D)[k]'hk = _
            exact List.getElem_append_right (by omega)
          rw [hget]
          exact List.getElem_mem _
        have hnodup' := hnodup
        change (redPathEdges D ++ redReturnEdges D ++ redConnEdges D).Nodup at hnodup'
        have hdisj := (List.nodup_append.mp hnodup').2.2
        exact hdisj _ (List.mem_append.mpr hPR) _ hmemC rfl
      have hgetF : (redFlow D).getD k 0 = 1 := by
        unfold redFlow
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem
            (by simp only [List.length_append, List.length_replicate]; omega),
          Option.getD_some,
          List.getElem_append_left (by simp only [List.length_replicate]; omega),
          List.getElem_replicate]
      rw [hgetF, Rat.cast_one]
    · simp only [hPR, ↓reduceIte]
      have hkge : D.distinctVertices.length * redPathLen D.distinctVertices.length +
          D.distinctVertices.length ≤ k := by
        by_contra hlt
        push Not at hlt
        have hmemPR : (d.fst.val, d.snd.val) ∈ redPathEdges D ++ redReturnEdges D := by
          rw [← hkEq]
          have hget : (redGraph D).edges[k]'hk =
              (redPathEdges D ++ redReturnEdges D)[k]'(by omega) := by
            change (redPathEdges D ++ redReturnEdges D ++ redConnEdges D)[k]'hk = _
            exact List.getElem_append_left (by omega)
          rw [hget]
          exact List.getElem_mem _
        exact hPR (List.mem_append.mp hmemPR)
      have hgetF : (redFlow D).getD k 0 = 0 := by
        unfold redFlow
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem
            (by simp only [List.length_append, List.length_replicate]; omega),
          Option.getD_some,
          List.getElem_append_right (by simp only [List.length_replicate]; omega),
          List.getElem_replicate]
      rw [hgetF, Rat.cast_zero]
  · intro i _ hi
    have hne1 : (redGraph D).edges[i.val] ≠ (d.fst.val, d.snd.val) := by
      intro heq
      rw [← hkEq] at heq
      have hidx : i = ⟨k, hk⟩ := List.nodup_iff_injective_getElem.mp hnodup (by simpa using heq)
      exact hi hidx
    have hne2 : (redGraph D).edges[i.val] ≠ (d.snd.val, d.fst.val) := by
      intro heq
      exact hnorev (heq ▸ List.getElem_mem i.isLt)
    simp [hne1, hne2]
  · intro h
    exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin (redGraph D).edges.length)) h

/-- Vertex constructor in `(redGraph D).induced` for `i < m` and `t < redStride m`. -/
def redVertex (D : Cslib.Complexity.Graph) {i t : ℕ}
    (hi : i < D.distinctVertices.length) (ht : t < redStride D.distinctVertices.length) :
    {v // v ∈ (redGraph D).vertices} :=
  ⟨redVid D.distinctVertices.length i t,
    (mem_redGraph_vertices_iff D _).mpr (redVid_lt hi ht)⟩

/-- Numeric identifier of `redVertex D hi ht`. -/
theorem redVertex_val (D : Cslib.Complexity.Graph) {i t : ℕ}
    (hi : i < D.distinctVertices.length) (ht : t < redStride D.distinctVertices.length) :
    (redVertex D hi ht).val = redVid D.distinctVertices.length i t := by
  rfl

/-- Forward path edge adjacency in `(redGraph D).induced`. -/
theorem redGraph_adj_path {D : Cslib.Complexity.Graph}
    {i t : ℕ} (hi : i < D.distinctVertices.length)
    (ht : t < redPathLen D.distinctVertices.length) :
    (redGraph D).induced.Adj
      (redVertex D hi (lt_redStride_of_lt_redPathLen ht))
      (redVertex D hi (succ_lt_redStride ht)) := by
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  refine ⟨?_, Or.inl ?_⟩
  · change redVid D.distinctVertices.length i t ≠ redVid D.distinctVertices.length i (t + 1)
    unfold redVid
    omega
  · rw [mem_redEdges_iff]
    exact Or.inl ((mem_redPathEdges_iff D _).mpr ⟨i, hi, t, ht, rfl⟩)

/-- Return edge adjacency in `(redGraph D).induced`. -/
theorem redGraph_adj_return {D : Cslib.Complexity.Graph}
    (hm : 2 ≤ D.distinctVertices.length) {i : ℕ} (hi : i < D.distinctVertices.length) :
    (redGraph D).induced.Adj
      (redVertex D hi (redPathLen_lt_redStride _))
      (redVertex D hi (redStride_pos _)) := by
  have hM : 9 ≤ redPathLen D.distinctVertices.length := nine_le_redPathLen hm
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  refine ⟨?_, Or.inl ?_⟩
  · change redVid D.distinctVertices.length i (redPathLen D.distinctVertices.length) ≠
      redVid D.distinctVertices.length i 0
    unfold redVid
    omega
  · rw [mem_redEdges_iff]
    exact Or.inr (Or.inl ((mem_redReturnEdges_iff D _).mpr ⟨i, hi, rfl⟩))

/-- Connecting edge adjacency in `(redGraph D).induced`. -/
theorem redGraph_adj_conn {D : Cslib.Complexity.Graph}
    {i j : ℕ} (hi : i < D.distinctVertices.length) (hj : j < D.distinctVertices.length)
    (hne : i ≠ j) (harc : (D.distinctVertices.getD i 0, D.distinctVertices.getD j 0) ∈ D.edges) :
    (redGraph D).induced.Adj
      (redVertex D hi (redPathLen_lt_redStride _))
      (redVertex D hj (redStride_pos _)) := by
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  refine ⟨?_, Or.inl ?_⟩
  · intro heq
    exact hne (redVid_inj (redPathLen_lt_redStride _) (redStride_pos _) heq).1
  · rw [mem_redEdges_iff]
    exact Or.inr (Or.inr ((mem_redConnEdges_iff D _).mpr ⟨i, hi, j, hj, hne, harc, rfl⟩))

/-- Exact six-case adjacency characterization in `(redGraph D).induced`. -/
theorem redGraph_adj_iff {D : Cslib.Complexity.Graph}
    {i j t s : ℕ}
    (hi : i < D.distinctVertices.length) (hj : j < D.distinctVertices.length)
    (ht : t < redStride D.distinctVertices.length) (hs : s < redStride D.distinctVertices.length) :
    (redGraph D).induced.Adj (redVertex D hi ht) (redVertex D hj hs) ↔
      (i = j ∧ s = t + 1) ∨
      (i = j ∧ t = s + 1) ∨
      (i = j ∧ t = redPathLen D.distinctVertices.length ∧ s = 0) ∨
      (i = j ∧ t = 0 ∧ s = redPathLen D.distinctVertices.length) ∨
      (i ≠ j ∧ t = redPathLen D.distinctVertices.length ∧ s = 0 ∧
        (D.distinctVertices.getD i 0, D.distinctVertices.getD j 0) ∈ D.edges) ∨
      (i ≠ j ∧ t = 0 ∧ s = redPathLen D.distinctVertices.length ∧
        (D.distinctVertices.getD j 0, D.distinctVertices.getD i 0) ∈ D.edges) := by
  have hltM : redPathLen D.distinctVertices.length < redStride D.distinctVertices.length :=
    redPathLen_lt_redStride _
  have h0 : 0 < redStride D.distinctVertices.length := redStride_pos _
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨-, hmem | hmem⟩
    · rw [mem_redEdges_iff] at hmem
      rcases hmem with hp | hr | hc
      · rw [mem_redPathEdges_iff] at hp
        obtain ⟨i', -, t', ht', hEq⟩ := hp
        have h1 := redVid_inj ht (lt_redStride_of_lt_redPathLen ht') (congrArg Prod.fst hEq)
        have h2 := redVid_inj hs (succ_lt_redStride ht') (congrArg Prod.snd hEq)
        exact Or.inl ⟨h1.1.trans h2.1.symm, by omega⟩
      · rw [mem_redReturnEdges_iff] at hr
        obtain ⟨i', -, hEq⟩ := hr
        have h1 := redVid_inj ht hltM (congrArg Prod.fst hEq)
        have h2 := redVid_inj hs h0 (congrArg Prod.snd hEq)
        exact Or.inr (Or.inr (Or.inl ⟨h1.1.trans h2.1.symm, h1.2, h2.2⟩))
      · rw [mem_redConnEdges_iff] at hc
        obtain ⟨i', -, j', -, hne, harc, hEq⟩ := hc
        obtain ⟨rfl, ht1⟩ := redVid_inj ht hltM (congrArg Prod.fst hEq)
        obtain ⟨rfl, hs2⟩ := redVid_inj hs h0 (congrArg Prod.snd hEq)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, ht1, hs2, harc⟩))))
    · rw [mem_redEdges_iff] at hmem
      rcases hmem with hp | hr | hc
      · rw [mem_redPathEdges_iff] at hp
        obtain ⟨i', -, t', ht', hEq⟩ := hp
        have h1 := redVid_inj hs (lt_redStride_of_lt_redPathLen ht') (congrArg Prod.fst hEq)
        have h2 := redVid_inj ht (succ_lt_redStride ht') (congrArg Prod.snd hEq)
        exact Or.inr (Or.inl ⟨h2.1.trans h1.1.symm, by omega⟩)
      · rw [mem_redReturnEdges_iff] at hr
        obtain ⟨i', -, hEq⟩ := hr
        have h1 := redVid_inj hs hltM (congrArg Prod.fst hEq)
        have h2 := redVid_inj ht h0 (congrArg Prod.snd hEq)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2.1.trans h1.1.symm, h2.2, h1.2⟩)))
      · rw [mem_redConnEdges_iff] at hc
        obtain ⟨i', -, j', -, hne, harc, hEq⟩ := hc
        obtain ⟨rfl, hs1⟩ := redVid_inj hs hltM (congrArg Prod.fst hEq)
        obtain ⟨rfl, ht2⟩ := redVid_inj ht h0 (congrArg Prod.snd hEq)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Ne.symm hne, ht2, hs1, harc⟩))))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨hne, rfl, rfl, harc⟩ | ⟨hne, rfl, rfl, harc⟩)
    · refine ⟨by change redVid _ i t ≠ redVid _ i (t + 1); unfold redVid; omega, Or.inl ?_⟩
      rw [mem_redEdges_iff]
      exact Or.inl ((mem_redPathEdges_iff D _).mpr
        ⟨i, hi, t, by unfold redStride at hs; omega, rfl⟩)
    · refine ⟨by change redVid _ i (s + 1) ≠ redVid _ i s; unfold redVid; omega, Or.inr ?_⟩
      rw [mem_redEdges_iff]
      exact Or.inl ((mem_redPathEdges_iff D _).mpr
        ⟨i, hi, s, by unfold redStride at ht; omega, rfl⟩)
    · refine ⟨by
        change redVid _ i (redPathLen _) ≠ redVid _ i 0
        unfold redVid redPathLen; nlinarith, Or.inl ?_⟩
      rw [mem_redEdges_iff]
      exact Or.inr (Or.inl ((mem_redReturnEdges_iff D _).mpr ⟨i, hi, rfl⟩))
    · refine ⟨by
        change redVid _ i 0 ≠ redVid _ i (redPathLen _)
        unfold redVid redPathLen; nlinarith, Or.inr ?_⟩
      rw [mem_redEdges_iff]
      exact Or.inr (Or.inl ((mem_redReturnEdges_iff D _).mpr ⟨i, hi, rfl⟩))
    · refine ⟨fun heq ↦ hne (redVid_inj hltM h0 heq).1, Or.inl ?_⟩
      rw [mem_redEdges_iff]
      exact Or.inr (Or.inr ((mem_redConnEdges_iff D _).mpr ⟨i, hi, j, hj, hne, harc, rfl⟩))
    · refine ⟨fun heq ↦ hne (redVid_inj h0 hltM heq).1, Or.inr ?_⟩
      rw [mem_redEdges_iff]
      exact Or.inr (Or.inr ((mem_redConnEdges_iff D _).mpr ⟨j, hj, i, hi, Ne.symm hne, harc, rfl⟩))

/-- The elementary cycle `P_i ∪ {r_i}` on the `i`-th vertex gadget of `redGraph D`. -/
def baseGadgetCycle {D : Cslib.Complexity.Graph} (hm : 2 ≤ D.distinctVertices.length)
    (i : Fin D.distinctVertices.length) : OrientedSimpleCycle (redGraph D).induced where
  verts := (List.finRange (redStride D.distinctVertices.length)).map
    fun t ↦ redVertex D i.isLt t.isLt
  length_ge_three := by
    have hM := nine_le_redPathLen hm
    simp only [List.length_map, List.length_finRange, redStride]
    omega
  nodup := by
    refine List.Nodup.map (fun t₁ t₂ h ↦ ?_) (List.nodup_finRange _)
    have hval := congrArg Subtype.val h
    exact Fin.ext (redVid_inj t₁.isLt t₂.isLt hval).2
  adj_cycle k := by
    have hS : redStride D.distinctVertices.length = redPathLen D.distinctVertices.length + 1 := rfl
    have hk : k.val < redStride D.distinctVertices.length := by simpa using k.isLt
    simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange, List.length_map,
      List.length_finRange]
    rw [redGraph_adj_iff]
    simp only [Fin.val_cast]
    by_cases hlast : k.val = redPathLen D.distinctVertices.length
    · have hmod : (k.val + 1) % redStride D.distinctVertices.length = 0 := by
        rw [hlast, ← hS, Nat.mod_self]
      exact Or.inr (Or.inr (Or.inl ⟨trivial, hlast, hmod⟩))
    · have hmod : (k.val + 1) % redStride D.distinctVertices.length = k.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      exact Or.inl ⟨trivial, hmod⟩

/-- The reduced flow equals the sum of the boundary vectors of the `m` disjoint gadget cycles
`baseGadgetCycle hm i`, so it is automatically gradient-free (`B₁ f = 0`). -/
theorem redFlow_eq_sum_baseGadgetCycle {D : Cslib.Complexity.Graph}
    (hm : 2 ≤ D.distinctVertices.length) :
    orientedFlowOfList (redGraph D) (redOrientation D) (redFlow D) =
      ∑ i : Fin D.distinctVertices.length,
        (baseGadgetCycle hm i).boundaryVec (redOrientation D) := by
  classical
  have hM : 9 ≤ redPathLen D.distinctVertices.length := nine_le_redPathLen hm
  have hS : redStride D.distinctVertices.length = redPathLen D.distinctVertices.length + 1 := rfl
  ext e
  rw [redFlow_apply hm e, WithLp.ofLp_sum, Finset.sum_apply]
  set d := (redOrientation D).dart e
  have hmem : (d.fst.val, d.snd.val) ∈ (redGraph D).edges := redOrientation_mem_edges D e
  have hstep_val : ∀ (i : Fin D.distinctVertices.length)
      (k : Fin (baseGadgetCycle hm i).verts.length),
      ((baseGadgetCycle hm i).stepDart k).fst.val =
        redVid D.distinctVertices.length i.val k.val ∧
      ((baseGadgetCycle hm i).stepDart k).snd.val =
        redVid D.distinctVertices.length i.val
          ((k.val + 1) % redStride D.distinctVertices.length) := by
    intro i k
    rw [(baseGadgetCycle hm i).stepDart_fst, (baseGadgetCycle hm i).stepDart_snd]
    have hlen : (baseGadgetCycle hm i).verts.length = redStride D.distinctVertices.length := by
      simp [baseGadgetCycle]
    have hk : k.val < redStride D.distinctVertices.length := hlen ▸ k.isLt
    have h1 : (baseGadgetCycle hm i).verts[k.val] = redVertex D i.isLt hk := by
      simp [baseGadgetCycle]
    have h2 : (baseGadgetCycle hm i).verts[((baseGadgetCycle hm i).nextIdx k).val] =
        redVertex D i.isLt (Nat.mod_lt (k.val + 1) (redStride_pos _)) := by
      simp only [OrientedSimpleCycle.val_nextIdx]
      simp [baseGadgetCycle]
    exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  rw [mem_redEdges_iff] at hmem
  rcases hmem with hp | hr | hc
  · simp only [hp, true_or, ↓reduceIte]
    rw [mem_redPathEdges_iff] at hp
    obtain ⟨i₀, hi₀, t₀, ht₀, hEq⟩ := hp
    symm
    rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
    · have hklt : t₀ < (baseGadgetCycle hm ⟨i₀, hi₀⟩).verts.length := by
        simp only [baseGadgetCycle, List.length_map, List.length_finRange]
        exact lt_trans ht₀ (redPathLen_lt_redStride _)
      have hdart : (baseGadgetCycle hm ⟨i₀, hi₀⟩).stepDart ⟨t₀, hklt⟩ = d := by
        have hst := hstep_val ⟨i₀, hi₀⟩ ⟨t₀, hklt⟩
        have hmod : (t₀ + 1) % redStride D.distinctVertices.length = t₀ + 1 :=
          Nat.mod_eq_of_lt (succ_lt_redStride ht₀)
        rw [hmod] at hst
        apply SimpleGraph.Dart.ext
        apply Prod.ext <;> apply Subtype.ext
        · exact hst.1.trans (congrArg Prod.fst hEq).symm
        · exact hst.2.trans (congrArg Prod.snd hEq).symm
      exact (baseGadgetCycle hm ⟨i₀, hi₀⟩).boundaryVec_apply_of_stepDart_eq (redOrientation D) hdart
    · intro i _ hne
      refine (baseGadgetCycle hm i).boundaryVec_apply_of_not_mem (redOrientation D) fun k heq ↦ ?_
      have hst := hstep_val i k
      have hk : k.val < redStride D.distinctVertices.length := by
        simpa [baseGadgetCycle] using k.isLt
      have h1 : s(((baseGadgetCycle hm i).stepDart k).fst.val,
          ((baseGadgetCycle hm i).stepDart k).snd.val) = s(d.fst.val, d.snd.val) := by
        have hs : s(((baseGadgetCycle hm i).stepDart k).fst,
            ((baseGadgetCycle hm i).stepDart k).snd) = s(d.fst, d.snd) := by
          have := congrArg Subtype.val heq
          exact this.trans ((redOrientation D).dart_edge e).symm
        exact congrArg (Sym2.map Subtype.val) hs
      rw [hst.1, hst.2, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2] at h1
      rcases Sym2.eq_iff.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hne (Fin.ext (redVid_inj hk (lt_redStride_of_lt_redPathLen ht₀) ha).1)
      · exact hne (Fin.ext (redVid_inj hk (succ_lt_redStride ht₀) ha).1)
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hr, or_true, ↓reduceIte]
    rw [mem_redReturnEdges_iff] at hr
    obtain ⟨i₀, hi₀, hEq⟩ := hr
    symm
    rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
    · have hklt : redPathLen D.distinctVertices.length <
          (baseGadgetCycle hm ⟨i₀, hi₀⟩).verts.length := by
        simp [baseGadgetCycle, redStride]
      have hdart : (baseGadgetCycle hm ⟨i₀, hi₀⟩).stepDart
          ⟨redPathLen D.distinctVertices.length, hklt⟩ = d := by
        have hst := hstep_val ⟨i₀, hi₀⟩ ⟨redPathLen D.distinctVertices.length, hklt⟩
        have hmod : (redPathLen D.distinctVertices.length + 1) %
            redStride D.distinctVertices.length = 0 := by rw [← hS, Nat.mod_self]
        rw [hmod] at hst
        apply SimpleGraph.Dart.ext
        apply Prod.ext <;> apply Subtype.ext
        · exact hst.1.trans (congrArg Prod.fst hEq).symm
        · exact hst.2.trans (congrArg Prod.snd hEq).symm
      exact (baseGadgetCycle hm ⟨i₀, hi₀⟩).boundaryVec_apply_of_stepDart_eq (redOrientation D) hdart
    · intro i _ hne
      refine (baseGadgetCycle hm i).boundaryVec_apply_of_not_mem (redOrientation D) fun k heq ↦ ?_
      have hst := hstep_val i k
      have hk : k.val < redStride D.distinctVertices.length := by
        simpa [baseGadgetCycle] using k.isLt
      have h1 : s(((baseGadgetCycle hm i).stepDart k).fst.val,
          ((baseGadgetCycle hm i).stepDart k).snd.val) = s(d.fst.val, d.snd.val) := by
        have hs : s(((baseGadgetCycle hm i).stepDart k).fst,
            ((baseGadgetCycle hm i).stepDart k).snd) = s(d.fst, d.snd) := by
          have := congrArg Subtype.val heq
          exact this.trans ((redOrientation D).dart_edge e).symm
        exact congrArg (Sym2.map Subtype.val) hs
      rw [hst.1, hst.2, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2] at h1
      rcases Sym2.eq_iff.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hne (Fin.ext (redVid_inj hk (redPathLen_lt_redStride _) ha).1)
      · exact hne (Fin.ext (redVid_inj hk (redStride_pos _) ha).1)
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hnotPR : ¬ ((d.fst.val, d.snd.val) ∈ redPathEdges D ∨
        (d.fst.val, d.snd.val) ∈ redReturnEdges D) := by
      have hnodup := nodup_redEdges hm
      change (redPathEdges D ++ redReturnEdges D ++ redConnEdges D).Nodup at hnodup
      have hdisj := (List.nodup_append.mp hnodup).2.2
      exact fun h ↦ hdisj _ (List.mem_append.mpr h) _ hc rfl
    simp only [hnotPR, ↓reduceIte]
    rw [mem_redConnEdges_iff] at hc
    obtain ⟨i₀, -, j₀, -, hneij, -, hEq⟩ := hc
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine (baseGadgetCycle hm i).boundaryVec_apply_of_not_mem (redOrientation D) fun k heq ↦ ?_
    have hst := hstep_val i k
    have hk : k.val < redStride D.distinctVertices.length := by
      simpa [baseGadgetCycle] using k.isLt
    have hkn : (k.val + 1) % redStride D.distinctVertices.length <
        redStride D.distinctVertices.length := Nat.mod_lt _ (redStride_pos _)
    have h1 : s(((baseGadgetCycle hm i).stepDart k).fst.val,
        ((baseGadgetCycle hm i).stepDart k).snd.val) = s(d.fst.val, d.snd.val) := by
      have hs : s(((baseGadgetCycle hm i).stepDart k).fst,
          ((baseGadgetCycle hm i).stepDart k).snd) = s(d.fst, d.snd) := by
        have := congrArg Subtype.val heq
        exact this.trans ((redOrientation D).dart_edge e).symm
      exact congrArg (Sym2.map Subtype.val) hs
    rw [hst.1, hst.2, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2] at h1
    rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hi1 := (redVid_inj hk (redPathLen_lt_redStride _) ha).1
      have hi2 := (redVid_inj hkn (redStride_pos _) hb).1
      exact hneij (hi1.symm.trans hi2)
    · have hi1 := (redVid_inj hk (redStride_pos _) ha).1
      have hi2 := (redVid_inj hkn (redPathLen_lt_redStride _) hb).1
      exact hneij (hi2.symm.trans hi1)

/-- Every reduced instance `dirHamCycleToDCS D` is gradient-free (`B₁ f = 0`, `main.tex:224`). -/
theorem dirHamCycleToDCS_isGradientFree (D : Cslib.Complexity.Graph) :
    (dirHamCycleToDCS D).IsGradientFree := by
  unfold dirHamCycleToDCS
  dsimp only
  split_ifs with h0 h1 harc
  · rw [DCSInstance.isGradientFree_iff_of_orientation _ (EdgeOrientation.arbitrary _)]
    intro f hf
    rw [DCSInstance.toFlows_eq] at hf
    simp only [dcsNoInstance, List.map_nil] at hf
    cases hf
  · rw [DCSInstance.isGradientFree_iff_of_orientation _ (EdgeOrientation.arbitrary _)]
    intro f hf
    rw [DCSInstance.toFlows_eq] at hf
    simp only [dcsYesInstance, List.map_nil] at hf
    cases hf
  · rw [DCSInstance.isGradientFree_iff_of_orientation _ (EdgeOrientation.arbitrary _)]
    intro f hf
    rw [DCSInstance.toFlows_eq] at hf
    simp only [dcsNoInstance, List.map_nil] at hf
    cases hf
  · have hm : 2 ≤ D.distinctVertices.length := by
      simp only [beq_iff_eq] at h0 h1
      omega
    rw [DCSInstance.isGradientFree_iff_of_orientation _ (redOrientation D)]
    intro f hf
    rw [DCSInstance.toFlows_eq] at hf
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    rw [redFlow_eq_sum_baseGadgetCycle hm, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    ext v
    have hv := congrFun (CellComplex2.boundaryMatrix1_mulVec_boundaryVec (redOrientation D)
      (baseGadgetCycle hm i)) v
    rw [boundaryLin1_apply]
    simpa [Matrix.mulVec, dotProduct] using hv

/-- `dcsNoInstance` is a NO-instance of `DCSLanguage`. -/
theorem dcsNoInstance_not_mem_DCSLanguage : dcsNoInstance ∉ DCSLanguage := by
  rw [mem_DCSLanguage_iff_of_orientation _ (EdgeOrientation.arbitrary _), cellSelectionFeasible_iff]
  rintro ⟨C, -, hloss⟩
  rw [DCSInstance.toFlows_eq] at hloss
  simp only [dcsNoInstance, List.map_nil, Rat.cast_zero] at hloss
  exact not_lt_of_ge (cellComplexLoss_nonneg C []) hloss

/-- `dcsYesInstance` is a YES-instance of `DCSLanguage`. -/
theorem dcsYesInstance_mem_DCSLanguage : dcsYesInstance ∈ DCSLanguage := by
  rw [mem_DCSLanguage_iff_of_orientation _ (EdgeOrientation.arbitrary _), cellSelectionFeasible_iff]
  refine ⟨CellComplex2.skeleton _ _, by
    simp [CellComplex2.skeleton_cells, dcsYesInstance], ?_⟩
  rw [DCSInstance.toFlows_eq]
  have hflows : dcsYesInstance.flows = [] := rfl
  have hthr : (dcsYesInstance.threshold : ℝ) = 1 := by simp [dcsYesInstance]
  rw [hflows, List.map_nil, cellComplexLoss_nil, hthr]
  norm_num

/-- Value of `dirHamCycleToDCS D` when `D` has no vertices. -/
theorem dirHamCycleToDCS_of_length_zero {D : Cslib.Complexity.Graph}
    (h0 : D.distinctVertices.length = 0) :
    dirHamCycleToDCS D = dcsNoInstance := by
  unfold dirHamCycleToDCS
  simp [h0]

/-- Value of `dirHamCycleToDCS D` when `D` has one vertex with a self-loop. -/
theorem dirHamCycleToDCS_of_length_one_arc {D : Cslib.Complexity.Graph}
    (h1 : D.distinctVertices.length = 1)
    (harc : (D.distinctVertices.getD 0 0, D.distinctVertices.getD 0 0) ∈ D.edges) :
    dirHamCycleToDCS D = dcsYesInstance := by
  unfold dirHamCycleToDCS
  have hget : D.distinctVertices.getD 0 0 = D.distinctVertices[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hget] at harc
  simp [h1, harc]

/-- Value of `dirHamCycleToDCS D` when `D` has one vertex without a self-loop. -/
theorem dirHamCycleToDCS_of_length_one_not_arc {D : Cslib.Complexity.Graph}
    (h1 : D.distinctVertices.length = 1)
    (harc : (D.distinctVertices.getD 0 0, D.distinctVertices.getD 0 0) ∉ D.edges) :
    dirHamCycleToDCS D = dcsNoInstance := by
  unfold dirHamCycleToDCS
  have hget : D.distinctVertices.getD 0 0 = D.distinctVertices[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hget] at harc
  simp [h1, harc]

/-- Value of `dirHamCycleToDCS D` when `D` has at least two distinct vertices. -/
theorem dirHamCycleToDCS_of_two_le {D : Cslib.Complexity.Graph}
    (hm : 2 ≤ D.distinctVertices.length) :
    dirHamCycleToDCS D =
      ⟨redGraph D, [redFlow D], 1, ((D.distinctVertices.length + 1 : ℕ) : ℚ)⟩ := by
  unfold dirHamCycleToDCS
  have h0 : D.distinctVertices.length ≠ 0 := by omega
  have h1 : D.distinctVertices.length ≠ 1 := by omega
  simp [h0, h1]

end StructuralProperties

section PolynomialTime

private theorem computableInPolyTime_range_unary :
    ComputableInPolyTime List.range encUnary (encList encUnary) := by
  have hrep : ComputableInPolyTime (fun n : ℕ ↦ List.replicate n false) encUnary
      (encList encBool) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.id') (.const false)
  have hzip : ComputableInPolyTime (fun n : ℕ ↦ (List.replicate n false).zipIdx) encUnary
      (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp' hrep
  have hmap : ComputableInPolyTime (fun n : ℕ ↦ ((List.replicate n false).zipIdx).map Prod.snd)
      encUnary (encList encUnary) :=
    (ComputableInPolyTime.mapWith (encP := encBool) (encA := encPair encBool encUnary)
      (encB := encUnary) (f := fun p ↦ p.2.2) (par := fun _ ↦ false)
      (by fun_prop) (.const false) hzip)
  have heq : (fun n : ℕ ↦ ((List.replicate n false).zipIdx).map Prod.snd) = List.range := by
    funext n
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rwa [heq] at hmap

private theorem computableInPolyTime_redVertices :
    ComputableInPolyTime redVertices encGraph (encList encNat) := by
  have hm : ComputableInPolyTime (fun D : Cslib.Complexity.Graph ↦ D.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp'
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hS : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦ redStride D.distinctVertices.length)
      encGraph encUnary := by
    unfold redStride redPathLen
    have hm1 := unary_add' hm (.const 1)
    exact unary_add' (unary_mul' hm1 hm1) (.const 1)
  have hN : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦
        D.distinctVertices.length * redStride D.distinctVertices.length)
      encGraph encUnary :=
    unary_mul' hm hS
  have hrange : ComputableInPolyTime redVertices encGraph (encList encUnary) :=
    computableInPolyTime_range_unary.comp' hN
  exact ComputableInPolyTime.mapWith (encP := encBool) (encA := encUnary) (encB := encNat)
    (f := fun p : Bool × ℕ ↦ p.2) (par := fun _ ↦ false)
    (unary_to_binary.comp' (by fun_prop)) (.const false) hrange |> fun h ↦ by
      simpa using h

private lemma computableInPolyTime_distinctVertices_len :
    ComputableInPolyTime (fun D : Cslib.Complexity.Graph ↦ D.distinctVertices.length)
      encGraph encUnary :=
  (ComputableInPolyTime.length_list encNat).comp'
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices

private lemma computableInPolyTime_range_distinctVertices :
    ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦ List.range D.distinctVertices.length)
      encGraph (encList encUnary) :=
  computableInPolyTime_range_unary.comp' computableInPolyTime_distinctVertices_len

private theorem computableInPolyTime_redPathEdges :
    ComputableInPolyTime redPathEdges encGraph (encList (encPair encNat encNat)) := by
  have hm := computableInPolyTime_distinctVertices_len
  have hrangeM := computableInPolyTime_range_distinctVertices
  have hinner : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        (List.range (redPathLen p.1.distinctVertices.length)).map fun t ↦
          (redVid p.1.distinctVertices.length p.2 t,
            redVid p.1.distinctVertices.length p.2 (t + 1)))
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
    have hm' : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ p.1.distinctVertices.length)
        (encPair encGraph encUnary) encUnary := hm.comp' (by fun_prop)
    have hM' : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ redPathLen p.1.distinctVertices.length)
        (encPair encGraph encUnary) encUnary := by
      unfold redPathLen
      have h1 := unary_add' hm' (.const 1)
      exact unary_mul' h1 h1
    have hList : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          List.range (redPathLen p.1.distinctVertices.length))
        (encPair encGraph encUnary) (encList encUnary) :=
      computableInPolyTime_range_unary.comp' hM'
    have hEdge : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          (redVid q.1.1.distinctVertices.length q.1.2 q.2,
            redVid q.1.1.distinctVertices.length q.1.2 (q.2 + 1)))
        (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat) := by
      have hm'' : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.length)
          (encPair (encPair encGraph encUnary) encUnary) encUnary :=
        hm.comp' (by fun_prop)
      have hS'' : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            redStride q.1.1.distinctVertices.length)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by
        unfold redStride redPathLen
        have h1 := unary_add' hm'' (.const 1)
        exact unary_add' (unary_mul' h1 h1) (.const 1)
      have hi'' : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have ht'' : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hv1 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            redVid q.1.1.distinctVertices.length q.1.2 q.2)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        unary_to_binary.comp' (unary_add' (unary_mul' hi'' hS'') ht'')
      have hv2 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            redVid q.1.1.distinctVertices.length q.1.2 (q.2 + 1))
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        unary_to_binary.comp'
          (unary_add' (unary_mul' hi'' hS'') (unary_add' ht'' (.const 1)))
      exact hv1.prod hv2
    exact ComputableInPolyTime.mapWith hEdge (ComputableInPolyTime.id') hList
  exact ComputableInPolyTime.flatMapWithInput hrangeM hinner

private theorem computableInPolyTime_redReturnEdges :
    ComputableInPolyTime redReturnEdges encGraph (encList (encPair encNat encNat)) := by
  have hm := computableInPolyTime_distinctVertices_len
  have hrangeM := computableInPolyTime_range_distinctVertices
  have hEdge : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        (redVid p.1.distinctVertices.length p.2 (redPathLen p.1.distinctVertices.length),
          redVid p.1.distinctVertices.length p.2 0))
      (encPair encGraph encUnary) (encPair encNat encNat) := by
    have hm' : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ p.1.distinctVertices.length)
        (encPair encGraph encUnary) encUnary := hm.comp' (by fun_prop)
    have hM' : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ redPathLen p.1.distinctVertices.length)
        (encPair encGraph encUnary) encUnary := by
      unfold redPathLen
      have h1 := unary_add' hm' (.const 1)
      exact unary_mul' h1 h1
    have hS' : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ redStride p.1.distinctVertices.length)
        (encPair encGraph encUnary) encUnary := unary_add' hM' (.const 1)
    have hi' : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ p.2)
        (encPair encGraph encUnary) encUnary := by fun_prop
    have hv1 : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          redVid p.1.distinctVertices.length p.2 (redPathLen p.1.distinctVertices.length))
        (encPair encGraph encUnary) encNat :=
      unary_to_binary.comp' (unary_add' (unary_mul' hi' hS') hM')
    have hv2 : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          redVid p.1.distinctVertices.length p.2 0)
        (encPair encGraph encUnary) encNat :=
      unary_to_binary.comp' (unary_add' (unary_mul' hi' hS') (.const 0))
    exact hv1.prod hv2
  exact ComputableInPolyTime.mapWith hEdge (ComputableInPolyTime.id') hrangeM

private theorem computableInPolyTime_redConnEdges :
    ComputableInPolyTime redConnEdges encGraph (encList (encPair encNat encNat)) := by
  have hm := computableInPolyTime_distinctVertices_len
  have hrangeM := computableInPolyTime_range_distinctVertices
  have hinner : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        ((List.range p.1.distinctVertices.length).filter fun j ↦
          (p.2 != j) &&
            p.1.arcBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0)).map
          fun j ↦
            (redVid p.1.distinctVertices.length p.2 (redPathLen p.1.distinctVertices.length),
              redVid p.1.distinctVertices.length j 0))
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
    have hrangeP : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ List.range p.1.distinctVertices.length)
        (encPair encGraph encUnary) (encList encUnary) :=
      hrangeM.comp' (by fun_prop)
    have hTest : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          (q.1.2 != q.2) &&
            q.1.1.arcBool (q.1.1.distinctVertices.getD q.1.2 0)
              (q.1.1.distinctVertices.getD q.2 0))
        (encPair (encPair encGraph encUnary) encUnary) encBool := by
      have hG : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
      have hV : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices)
          (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
        Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp' hG
      have hi : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hj : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hne : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.2 != q.2)
          (encPair (encPair encGraph encUnary) encUnary) encBool :=
        ComputableInPolyTime.bne hi hj
      have hVi : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.1.2 0)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput hV hi 0
      have hVj : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.2 0)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput hV hj 0
      have harc : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            q.1.1.arcBool (q.1.1.distinctVertices.getD q.1.2 0)
              (q.1.1.distinctVertices.getD q.2 0))
          (encPair (encPair encGraph encUnary) encUnary) encBool :=
        Cslib.Complexity.Graph.computableInPolyTime_arcBool.comp' ((hG.prod hVi).prod hVj)
      exact ComputableInPolyTime.bool_and' hne harc
    have hFiltered : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          (List.range p.1.distinctVertices.length).filter fun j ↦
            (p.2 != j) &&
              p.1.arcBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
        (encPair encGraph encUnary) (encList encUnary) :=
      ComputableInPolyTime.filterWithInput hrangeP hTest
    have hEdge : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          (redVid q.1.1.distinctVertices.length q.1.2
              (redPathLen q.1.1.distinctVertices.length),
            redVid q.1.1.distinctVertices.length q.2 0))
        (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat) := by
      have hm'' : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.length)
          (encPair (encPair encGraph encUnary) encUnary) encUnary :=
        hm.comp' (by fun_prop)
      have hM'' : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            redPathLen q.1.1.distinctVertices.length)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by
        unfold redPathLen
        have h1 := unary_add' hm'' (.const 1)
        exact unary_mul' h1 h1
      have hS'' : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            redStride q.1.1.distinctVertices.length)
          (encPair (encPair encGraph encUnary) encUnary) encUnary :=
        unary_add' hM'' (.const 1)
      have hi'' : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hj'' : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hv1 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            redVid q.1.1.distinctVertices.length q.1.2
              (redPathLen q.1.1.distinctVertices.length))
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        unary_to_binary.comp' (unary_add' (unary_mul' hi'' hS'') hM'')
      have hv2 : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            redVid q.1.1.distinctVertices.length q.2 0)
          (encPair (encPair encGraph encUnary) encUnary) encNat :=
        unary_to_binary.comp' (unary_add' (unary_mul' hj'' hS'') (.const 0))
      exact hv1.prod hv2
    exact ComputableInPolyTime.mapWith hEdge (ComputableInPolyTime.id') hFiltered
  exact ComputableInPolyTime.flatMapWithInput hrangeM hinner

private theorem computableInPolyTime_redGraph :
    ComputableInPolyTime redGraph encGraph encGraph := by
  unfold redGraph redEdges
  have hE : ComputableInPolyTime
      (fun D ↦ redPathEdges D ++ redReturnEdges D ++ redConnEdges D)
      encGraph (encList (encPair encNat encNat)) :=
    listAppend' (listAppend' computableInPolyTime_redPathEdges computableInPolyTime_redReturnEdges)
      computableInPolyTime_redConnEdges
  exact encGraph_mk_polyTime computableInPolyTime_redVertices hE

private theorem computableInPolyTime_redFlow :
    ComputableInPolyTime redFlow encGraph (encList encRat) := by
  unfold redFlow
  have hm : ComputableInPolyTime (fun D : Cslib.Complexity.Graph ↦ D.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp'
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hM : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦ redPathLen D.distinctVertices.length)
      encGraph encUnary := by
    unfold redPathLen
    have h1 := unary_add' hm (.const 1)
    exact unary_mul' h1 h1
  have hcnt1 : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦
        D.distinctVertices.length * redPathLen D.distinctVertices.length +
        D.distinctVertices.length)
      encGraph encUnary :=
    unary_add' (unary_mul' hm hM) hm
  have hcnt2 : ComputableInPolyTime (fun D : Cslib.Complexity.Graph ↦ (redConnEdges D).length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp'
      computableInPolyTime_redConnEdges
  exact listAppend'
    (ComputableInPolyTime.replicate hcnt1 (.const (1 : ℚ)))
    (ComputableInPolyTime.replicate hcnt2 (.const (0 : ℚ)))

/-- The reduction `dirHamCycleToDCS` is computable in native multitape polynomial time. -/
theorem computableInPolyTime_dirHamCycleToDCS :
    ComputableInPolyTime dirHamCycleToDCS encGraph encDCSInstance := by
  have hm : ComputableInPolyTime (fun D : Cslib.Complexity.Graph ↦ D.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp'
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hc0 : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦ D.distinctVertices.length == 0)
      encGraph encBool := unary_beq hm (.const 0)
  have hc1 : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦ D.distinctVertices.length == 1)
      encGraph encBool := unary_beq hm (.const 1)
  have hv0 : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦ D.distinctVertices.getD 0 0)
      encGraph encNat :=
    ComputableInPolyTime.listGetDWithInput
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices (.const 0) 0
  have harc0 : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦
        D.arcBool (D.distinctVertices.getD 0 0) (D.distinctVertices.getD 0 0))
      encGraph encBool :=
    Cslib.Complexity.Graph.computableInPolyTime_arcBool.comp'
      (((ComputableInPolyTime.id').prod hv0).prod hv0)
  have hbranch1 : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦
        if D.arcBool (D.distinctVertices.getD 0 0) (D.distinctVertices.getD 0 0)
        then dcsYesInstance else dcsNoInstance)
      encGraph encDCSInstance :=
    ComputableInPolyTime.ite' harc0 (.const dcsYesInstance) (.const dcsNoInstance)
  have hflows : ComputableInPolyTime (fun D : Cslib.Complexity.Graph ↦ [redFlow D])
      encGraph (encList (encList encRat)) :=
    (ComputableInPolyTime.cons (encList encRat)).comp'
      (computableInPolyTime_redFlow.prod (.const []))
  have hthr : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦ ((D.distinctVertices.length + 1 : ℕ) : ℚ))
      encGraph encRat :=
    ComputableInPolyTime.rat_natCast.comp' (unary_to_binary.comp' (unary_add' hm (.const 1)))
  have hbranch2 : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦
        DCSInstance.mk (redGraph D) [redFlow D] 1 ((D.distinctVertices.length + 1 : ℕ) : ℚ))
      encGraph encDCSInstance :=
    computableInPolyTime_dcsInstance_mk computableInPolyTime_redGraph hflows (.const 1) hthr
  have hinner : ComputableInPolyTime
      (fun D : Cslib.Complexity.Graph ↦
        if D.distinctVertices.length == 1 then
          if D.arcBool (D.distinctVertices.getD 0 0) (D.distinctVertices.getD 0 0)
          then dcsYesInstance else dcsNoInstance
        else
          DCSInstance.mk (redGraph D) [redFlow D] 1 ((D.distinctVertices.length + 1 : ℕ) : ℚ))
      encGraph encDCSInstance :=
    ComputableInPolyTime.ite' hc1 hbranch1 hbranch2
  exact ComputableInPolyTime.ite' hc0 (.const dcsNoInstance) hinner

end PolynomialTime

end Papers.arxiv_2309_01632
