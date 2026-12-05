module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Computable Instance Representations and Polynomial-Time Primitives

This module defines concrete, multi-tape Turing machine encodable representations of edge-weighted
and node-weighted planar Directed Steiner Tree / Multi-Rooted Directed Steiner Tree instances
(`NatMRDSTInstance`, `NatNodeWeightedMRDSTInstance`, and recursive working subinstances `WorkInst`),
together with polynomial-time list, deduplication, bitmask, and node-to-edge reduction primitives
certified under `Turing.MultiTapeTM.ComputableInPolyTime`.

## Main definitions

* `Papers.arxiv_2302_04747.NatMRDSTInstance`, `Papers.arxiv_2302_04747.encNatMRDSTInstance`:
  computable MR-DST instance with binary-encoded non-negative integer edge costs.
* `Papers.arxiv_2302_04747.NatNodeWeightedMRDSTInstance`,
  `Papers.arxiv_2302_04747.encNatNodeWeightedMRDSTInstance`: computable node-weighted MR-DST
  instance and its graph-preserving reduction `toNatEdgeWeighted`.
* `Papers.arxiv_2302_04747.WorkEdge`, `Papers.arxiv_2302_04747.WorkInst`,
  `Papers.arxiv_2302_04747.encWorkInst`: recursive subinstance carrying original edge IDs.
* `Papers.arxiv_2302_04747.memNat`, `Papers.arxiv_2302_04747.dedupNat`,
  `Papers.arxiv_2302_04747.orMask`, `Papers.arxiv_2302_04747.maskOfIds`,
  `Papers.arxiv_2302_04747.maskCost`, `Papers.arxiv_2302_04747.pickCheaperMask`.

## Main results

* `Papers.arxiv_2302_04747.computableInPolyTime_toNatEdgeWeighted`: the graph-preserving
  node-weighted to edge-weighted reduction runs in polynomial time.
* `Papers.arxiv_2302_04747.computableInPolyTime_dedupNat`,
  `Papers.arxiv_2302_04747.computableInPolyTime_orMask`,
  `Papers.arxiv_2302_04747.computableInPolyTime_maskOfIds`,
  `Papers.arxiv_2302_04747.computableInPolyTime_maskCost`,
  `Papers.arxiv_2302_04747.computableInPolyTime_pickCheaperMask`.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open scoped Cslib.Complexity List

/-! ### Encoding-Length Helpers -/

/-- Upper bound on the framed list encoding length from a uniform bound on element encodings. -/
theorem length_encList_le_of_forall {α : Type} (enc : α ↪ List Bool) (l : List α) {B : ℕ}
    (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  calc (l.map fun a => 2 * (enc a).length + 1).sum
      ≤ (l.map fun a => 2 * (enc a).length + 1).length • (2 * B + 1) :=
        List.sum_le_length_nsmul _ _ fun n hn => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
          have := hB a ha
          omega
    _ = l.length * (2 * B + 1) := by simp [smul_eq_mul]

/-- Every element of a list has encoded length bounded by the encoded length of the list. -/
theorem length_enc_le_of_mem_encList {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) :
    (enc a).length ≤ (encList enc l).length := by
  have h1 : (enc a).length ≤ (l.map fun x => (enc x).length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem ha)
  exact h1.trans (sum_length_le_length_encList enc l)

/-- A sublist of `l` has encoded list length at most that of `l`. -/
theorem length_encList_le_of_sublist {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁ <+ l₂) :
    (encList enc l₁).length ≤ (encList enc l₂).length := by
  simp only [length_encList]
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- The binary encoding length of a natural number equals its `Nat.size`. -/
theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  change n.bits.length = n.size
  exact Nat.size_eq_bits_len n

/-- Binary encoding length is monotone in the natural number. -/
theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  exact Nat.size_le_size h

/-- Every natural number has `encNat` length at most `n`. -/
theorem length_encNat_le_self (n : ℕ) : (encNat n).length ≤ n := by
  rw [length_encNat_eq_size]
  exact Nat.size_le_self n

/-! ### Basic List & Bitmask Primitives -/

/-- Boolean membership test on `List ℕ`. -/
@[expose] def memNat (v : ℕ) (xs : List ℕ) : Bool :=
  xs.any fun x => x == v

/-- Specification of `memNat`. -/
theorem memNat_eq_true_iff (v : ℕ) (xs : List ℕ) : memNat v xs = true ↔ v ∈ xs := by
  simp only [memNat, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ hx, fun hv => ⟨v, hv, rfl⟩⟩

/-- `memNat` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_memNat :
    ComputableInPolyTime (fun p : ℕ × List ℕ => memNat p.1 p.2)
      (encPair encNat (encList encNat)) encBool := by
  unfold memNat
  polytime

/-- Order-preserving deduplication of a list of naturals. -/
@[expose] def dedupNat (xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => if memNat x acc then acc else acc ++ [x]) []

/-- Membership invariant for `dedupNat`. -/
private theorem mem_dedupNat_aux (xs acc : List ℕ) (v : ℕ) :
    v ∈ xs.foldl (fun a x => if memNat x a then a else a ++ [x]) acc ↔ v ∈ acc ∨ v ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    split_ifs with h
    · have hy : y ∈ acc := (memNat_eq_true_iff y acc).mp h
      rw [ih]
      constructor
      · rintro (ha | hb); exacts [Or.inl ha, Or.inr (Or.inr hb)]
      · rintro (ha | rfl | hb); exacts [Or.inl ha, Or.inl hy, Or.inr hb]
    · rw [ih]
      simp only [List.mem_append, List.mem_singleton]
      tauto

/-- `dedupNat` preserves membership. -/
theorem mem_dedupNat (xs : List ℕ) (v : ℕ) : v ∈ dedupNat xs ↔ v ∈ xs := by
  simpa [dedupNat] using mem_dedupNat_aux xs [] v

/-- `dedupNat` produces a duplicate-free list. -/
theorem nodup_dedupNat (xs : List ℕ) : (dedupNat xs).Nodup := by
  have hgen : ∀ (ys acc : List ℕ), acc.Nodup →
      (ys.foldl (fun a x => if memNat x a then a else a ++ [x]) acc).Nodup := by
    intro ys
    induction ys with
    | nil => intro acc hacc; exact hacc
    | cons y ys ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      split_ifs with h
      · exact ih acc hacc
      · refine ih (acc ++ [y]) ?_
        rw [List.nodup_append]
        refine ⟨hacc, List.nodup_singleton y, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        intro hab
        subst hab
        exact h ((memNat_eq_true_iff a acc).mpr ha)
  exact hgen xs [] List.nodup_nil

/-- Every prefix state of `dedupNat` is a sublist of the input list, bounding its encoding size. -/
private theorem dedupNat_aux_sublist (xs acc : List ℕ) :
    xs.foldl (fun a x => if memNat x a then a else a ++ [x]) acc <+ acc ++ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    split_ifs with h
    · exact (ih acc).trans (List.Sublist.append_left (List.sublist_cons_self y ys) acc)
    · simpa [List.append_assoc] using ih (acc ++ [y])

/-- `dedupNat` does not increase list length. -/
theorem length_dedupNat_le (xs : List ℕ) : (dedupNat xs).length ≤ xs.length := by
  simpa [dedupNat] using (dedupNat_aux_sublist xs []).length_le

/-- `dedupNat` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dedupNat :
    ComputableInPolyTime dedupNat (encList encNat) (encList encNat) := by
  unfold dedupNat
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × ℕ => if memNat p.2 p.1 then p.1 else p.1 ++ [p.2])
      (encPair (encList encNat) encNat) (encList encNat) := by
    polytime
  exact ComputableInPolyTime.foldl' (encIn := encList encNat) (encA := encNat)
    (encB := encList encNat) (encL := encList encNat)
    ComputableInPolyTime.id' (ComputableInPolyTime.const []) hstep
    (B := fun xs => (encList encNat xs).length)
    PolyBounded.self
    (fun xs i _ => by
      have hsub1 := dedupNat_aux_sublist (xs.take i) []
      simp only [List.nil_append] at hsub1
      exact length_encList_le_of_sublist encNat (hsub1.trans (List.take_sublist i xs)))

/-- Pointwise OR of two Boolean edge bitmasks of equal length. -/
@[expose] def orMask (a b : List Bool) : List Bool :=
  (List.range a.length).map fun i => a.getD i false || b.getD i false

/-- Length of `orMask a b` equals `a.length`. -/
@[simp] theorem length_orMask (a b : List Bool) : (orMask a b).length = a.length := by
  simp [orMask]

/-- Bitwise specification of `orMask`. -/
theorem getD_orMask (a b : List Bool) {i : ℕ} (hi : i < a.length) :
    (orMask a b).getD i false = (a.getD i false || b.getD i false) := by
  simp [orMask, hi]

/-- `orMask` is computable in polynomial time on `encBits`. -/
@[fun_prop]
theorem computableInPolyTime_orMask :
    ComputableInPolyTime (fun p : List Bool × List Bool => orMask p.1 p.2)
      (encPair encBits encBits) encBits := by
  unfold orMask
  have hlist : ComputableInPolyTime (fun p : List Bool × List Bool => List.range p.1.length)
      (encPair encBits encBits) (encList encUnary) := by
    polytime
  have hbody : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => q.1.1.getD q.2 false || q.1.2.getD q.2 false)
      (encPair (encPair encBits encBits) encUnary) encBool := by
    polytime
  exact ComputableInPolyTime.mapToBitsWithInput hlist hbody

/-- Construct a Boolean bitmask of length `m` setting bit `i` iff `i ∈ ids`. -/
@[expose] def maskOfIds (m : ℕ) (ids : List ℕ) : List Bool :=
  (List.range m).map fun i => memNat i ids

/-- Length of `maskOfIds m ids` equals `m`. -/
@[simp] theorem length_maskOfIds (m : ℕ) (ids : List ℕ) : (maskOfIds m ids).length = m := by
  simp [maskOfIds]

/-- Bitwise specification of `maskOfIds`. -/
theorem getD_maskOfIds (m : ℕ) (ids : List ℕ) {i : ℕ} (hi : i < m) :
    (maskOfIds m ids).getD i false = memNat i ids := by
  simp [maskOfIds, hi]

/-- `maskOfIds` is computable in polynomial time when `m` is given in unary. -/
@[fun_prop]
theorem computableInPolyTime_maskOfIds :
    ComputableInPolyTime (fun p : ℕ × List ℕ => maskOfIds p.1 p.2)
      (encPair encUnary (encList encNat)) encBits := by
  unfold maskOfIds
  have hlist : ComputableInPolyTime (fun p : ℕ × List ℕ => List.range p.1)
      (encPair encUnary (encList encNat)) (encList encUnary) := by
    polytime
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ => memNat q.2 q.1.2)
      (encPair (encPair encUnary (encList encNat)) encUnary) encBool :=
    computableInPolyTime_memNat.comp
      ((ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd (encPair encUnary (encList encNat)) encUnary)).prod
        ((ComputableInPolyTime.snd encUnary (encList encNat)).comp
          (ComputableInPolyTime.fst (encPair encUnary (encList encNat)) encUnary)))
  exact ComputableInPolyTime.mapToBitsWithInput hlist hbody

/-- Total natural-number cost of edges selected by a bitmask `mask` under `costs : List ℕ`. -/
@[expose] def maskCost (costs : List ℕ) (mask : List Bool) : ℕ :=
  ((costs.zipIdx).map fun p => if mask.getD p.2 false then p.1 else 0).sum

/-- `maskCost` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_maskCost :
    ComputableInPolyTime (fun p : List ℕ × List Bool => maskCost p.1 p.2)
      (encPair (encList encNat) encBits) encNat := by
  unfold maskCost
  have hmap : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        (p.1.zipIdx).map fun q => if p.2.getD q.2 false then q.1 else 0)
      (encPair (encList encNat) encBits) (encList encNat) := by
    have hzip : ComputableInPolyTime (fun p : List ℕ × List Bool => p.1.zipIdx)
        (encPair (encList encNat) encBits) (encList (encPair encNat encUnary)) :=
      (ComputableInPolyTime.zipIdx encNat).comp
        (ComputableInPolyTime.fst (encList encNat) encBits)
    have hbody : ComputableInPolyTime
        (fun q : (List ℕ × List Bool) × (ℕ × ℕ) =>
          if q.1.2.getD q.2.2 false then q.2.1 else 0)
        (encPair (encPair (encList encNat) encBits) (encPair encNat encUnary)) encNat := by
      polytime
    exact ComputableInPolyTime.mapWithInput hzip hbody
  exact ComputableInPolyTime.binary_sum.comp hmap

/-- Pick the cheaper non-`none` Boolean edge bitmask under `costs : List ℕ`. -/
@[expose] def pickCheaperMask (costs : List ℕ) (s₁ s₂ : Option (List Bool)) : Option (List Bool) :=
  s₁.elim s₂ fun m₁ =>
    s₂.elim (some m₁) fun m₂ =>
      if maskCost costs m₁ ≤ maskCost costs m₂ then some m₁ else some m₂

/-- `pickCheaperMask` with `none` on the left returns the right option. -/
theorem pickCheaperMask_none_left (costs : List ℕ) (s₂ : Option (List Bool)) :
    pickCheaperMask costs none s₂ = s₂ := rfl

/-- `pickCheaperMask` with `some m₁` and `none` returns `some m₁`. -/
theorem pickCheaperMask_some_none (costs : List ℕ) (m₁ : List Bool) :
    pickCheaperMask costs (some m₁) none = some m₁ := rfl

/-- `pickCheaperMask` on two `some` masks picks the cheaper one. -/
theorem pickCheaperMask_some_some (costs : List ℕ) (m₁ m₂ : List Bool) :
    pickCheaperMask costs (some m₁) (some m₂) =
      if maskCost costs m₁ ≤ maskCost costs m₂ then some m₁ else some m₂ := rfl

/-- `pickCheaperMask` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_pickCheaperMask :
    ComputableInPolyTime
      (fun p : (List ℕ × Option (List Bool)) × Option (List Bool) =>
        pickCheaperMask p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encOption encBits)) (encOption encBits))
      (encOption encBits) := by
  unfold pickCheaperMask
  polytime

/-- Convert a Boolean edge bitmask of length `G.edges.length` into a `Finset`. -/
def maskToFinset (G : Graph) (mask : List Bool) : Finset (Fin G.edges.length) :=
  Finset.univ.filter fun e => mask.getD e.val false = true

/-- Membership in `maskToFinset`. -/
theorem mem_maskToFinset {G : Graph} {mask : List Bool} {e : Fin G.edges.length} :
    e ∈ maskToFinset G mask ↔ mask.getD e.val false = true := by
  simp [maskToFinset]

/-- `maskCost` matches `edgeSetCost` for natural-number edge costs. -/
theorem maskCost_eq_edgeSetCost (G : Graph) (costs : List ℕ) (hlen : costs.length = G.edges.length)
    (mask : List Bool) :
    (maskCost costs mask : ℝ) =
      edgeSetCost (G := G) (fun e => (costs.getD e.val 0 : ℝ)) (maskToFinset G mask) := by
  rw [edgeSetCost_eq_sum]
  have hnat : maskCost costs mask =
      ∑ e ∈ maskToFinset G mask, costs.getD e.val 0 := by
    unfold maskCost
    have hsum_range : ∀ (l : List ℕ) (k : ℕ),
        ((l.zipIdx k).map fun p => if mask.getD p.2 false then p.1 else 0).sum =
          ∑ i ∈ Finset.range l.length,
            if mask.getD (k + i) false then l.getD i 0 else 0 := by
      intro l
      induction l with
      | nil => intro k; simp
      | cons a as ih =>
        intro k
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
          Finset.sum_range_succ', add_zero, List.getD_cons_zero, List.getD_cons_succ]
        rw [ih (k + 1), add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show k + 1 + i = k + (i + 1) by omega]
    rw [hsum_range costs 0]
    simp only [zero_add]
    rw [hlen, ← Fin.sum_univ_eq_sum_range (fun i =>
      if mask.getD i false = true then costs.getD i 0 else 0)]
    rw [← Finset.sum_filter]
    rfl
  rw [hnat, Nat.cast_sum]

/-! ### Concrete Computable Instance Structures and Encodings -/

/-- A concrete computable MR-DST instance with binary-encoded non-negative integer edge costs. -/
structure NatMRDSTInstance where
  /-- Underlying directed multigraph. -/
  graph : Graph
  /-- Non-negative integer edge costs aligned with `graph.edges`. -/
  costs : List ℕ
  /-- Root vertex labels. -/
  roots : List ℕ
  /-- Terminal vertex labels. -/
  terminals : List ℕ
  deriving DecidableEq, Repr

/-- Standard framed tuple encoding of `NatMRDSTInstance`. -/
enc_structure encNatMRDSTInstance : NatMRDSTInstance where
  graph : encGraph,
  costs : (encList encNat),
  roots : (encList encNat),
  terminals : (encList encNat)

/-- Well-formedness of a computable `NatMRDSTInstance`. -/
@[expose] def NatMRDSTInstance.WellFormed (I : NatMRDSTInstance) : Prop :=
  ValidGraph I.graph ∧
  I.costs.length = I.graph.edges.length ∧
  (∀ r ∈ I.roots, r ∈ I.graph.vertices) ∧
  I.roots ≠ [] ∧
  (∀ t ∈ I.terminals, t ∈ I.graph.vertices) ∧
  (∀ r ∈ I.roots, r ∉ I.terminals)

/-- Interpret a well-formed `NatMRDSTInstance` as a mathematical `MRDSTInstance`. -/
@[expose] def NatMRDSTInstance.toMRDSTInstance (I : NatMRDSTInstance) (hwf : I.WellFormed) :
    MRDSTInstance where
  graph := I.graph
  cost e := (I.costs.getD e.val 0 : ℝ)
  cost_nonneg _ := Nat.cast_nonneg _
  valid := hwf.1
  roots := I.roots.toFinset
  roots_sub r hr := hwf.2.2.1 r (List.mem_toFinset.mp hr)
  roots_nonempty := by
    cases hr : I.roots with
    | nil => exact (hwf.2.2.2.1 hr).elim
    | cons r rs => exact ⟨r, List.mem_toFinset.mpr (by simp)⟩
  terminals := I.terminals.toFinset
  terminals_sub t ht := hwf.2.2.2.2.1 t (List.mem_toFinset.mp ht)
  disjoint_roots_terminals := by
    rw [Finset.disjoint_left]
    intro r hr ht
    exact hwf.2.2.2.2.2 r (List.mem_toFinset.mp hr) (List.mem_toFinset.mp ht)

/-- Underlying graph of `NatMRDSTInstance.toMRDSTInstance`. -/
theorem NatMRDSTInstance.toMRDSTInstance_graph (I : NatMRDSTInstance) (hwf : I.WellFormed) :
    (I.toMRDSTInstance hwf).graph = I.graph := rfl

/-- Edge cost function of `NatMRDSTInstance.toMRDSTInstance`. -/
theorem NatMRDSTInstance.toMRDSTInstance_cost (I : NatMRDSTInstance) (hwf : I.WellFormed)
    (e : Fin I.graph.edges.length) :
    (I.toMRDSTInstance hwf).cost e = (I.costs.getD e.val 0 : ℝ) := rfl

/-- Root set of `NatMRDSTInstance.toMRDSTInstance`. -/
theorem NatMRDSTInstance.toMRDSTInstance_roots (I : NatMRDSTInstance) (hwf : I.WellFormed) :
    (I.toMRDSTInstance hwf).roots = I.roots.toFinset := rfl

/-- Terminal set of `NatMRDSTInstance.toMRDSTInstance`. -/
theorem NatMRDSTInstance.toMRDSTInstance_terminals (I : NatMRDSTInstance) (hwf : I.WellFormed) :
    (I.toMRDSTInstance hwf).terminals = I.terminals.toFinset := rfl

/-- Association-list lookup returning `0` when absent. -/
@[expose] def lookupNat (tbl : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (tbl.find? fun p => p.1 == v).elim 0 Prod.snd

/-- `lookupNat` on an empty association list returns `0`. -/
theorem lookupNat_nil (v : ℕ) : lookupNat [] v = 0 := rfl

/-- `lookupNat` on a cons association list checks the head key first. -/
theorem lookupNat_cons (k c : ℕ) (rest : List (ℕ × ℕ)) (v : ℕ) :
    lookupNat ((k, c) :: rest) v = if k = v then c else lookupNat rest v := by
  unfold lookupNat
  simp only [List.find?_cons]
  by_cases h : k = v
  · subst h; simp
  · simp [beq_eq_false_iff_ne.mpr h, h]

/-- `lookupNat` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lookupNat :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => lookupNat p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold lookupNat
  polytime

/-- A concrete computable node-weighted MR-DST instance with binary-encoded non-negative integer
node costs stored as a vertex-to-cost association list (defaulting to `0` for unlisted nodes). -/
structure NatNodeWeightedMRDSTInstance where
  /-- Underlying directed multigraph. -/
  graph : Graph
  /-- Non-negative integer node costs `(vertex, cost)`. -/
  nodeCosts : List (ℕ × ℕ)
  /-- Root vertex labels. -/
  roots : List ℕ
  /-- Terminal vertex labels. -/
  terminals : List ℕ
  deriving DecidableEq, Repr

/-- Standard framed tuple encoding of `NatNodeWeightedMRDSTInstance`. -/
enc_structure encNatNodeWeightedMRDSTInstance : NatNodeWeightedMRDSTInstance where
  graph : encGraph,
  nodeCosts : (encList (encPair encNat encNat)),
  roots : (encList encNat),
  terminals : (encList encNat)

/-- Well-formedness of a computable `NatNodeWeightedMRDSTInstance`. -/
@[expose] def NatNodeWeightedMRDSTInstance.WellFormed (I : NatNodeWeightedMRDSTInstance) : Prop :=
  ValidGraph I.graph ∧
  (∀ r ∈ I.roots, r ∈ I.graph.vertices) ∧
  I.roots ≠ [] ∧
  (∀ t ∈ I.terminals, t ∈ I.graph.vertices) ∧
  (∀ r ∈ I.roots, r ∉ I.terminals)

/-- Interpret a well-formed `NatNodeWeightedMRDSTInstance` as a mathematical
`NodeWeightedMRDSTInstance`. -/
@[expose] def NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance
    (I : NatNodeWeightedMRDSTInstance) (hwf : I.WellFormed) : NodeWeightedMRDSTInstance where
  graph := I.graph
  nodeCost v := (lookupNat I.nodeCosts v : ℝ)
  nodeCost_nonneg _ := Nat.cast_nonneg _
  valid := hwf.1
  roots := I.roots.toFinset
  roots_sub r hr := hwf.2.1 r (List.mem_toFinset.mp hr)
  roots_nonempty := by
    cases hr : I.roots with
    | nil => exact (hwf.2.2.1 hr).elim
    | cons r rs => exact ⟨r, List.mem_toFinset.mpr (by simp)⟩
  terminals := I.terminals.toFinset
  terminals_sub t ht := hwf.2.2.2.1 t (List.mem_toFinset.mp ht)
  disjoint_roots_terminals := by
    rw [Finset.disjoint_left]
    intro r hr ht
    exact hwf.2.2.2.2 r (List.mem_toFinset.mp hr) (List.mem_toFinset.mp ht)

/-- Underlying graph of `NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance`. -/
theorem NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance_graph
    (I : NatNodeWeightedMRDSTInstance) (hwf : I.WellFormed) :
    (I.toNodeWeightedMRDSTInstance hwf).graph = I.graph := rfl

/-- Node cost function of `NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance`. -/
theorem NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance_nodeCost
    (I : NatNodeWeightedMRDSTInstance) (hwf : I.WellFormed) (v : ℕ) :
    (I.toNodeWeightedMRDSTInstance hwf).nodeCost v = (lookupNat I.nodeCosts v : ℝ) := rfl

/-- Root set of `NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance`. -/
theorem NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance_roots
    (I : NatNodeWeightedMRDSTInstance) (hwf : I.WellFormed) :
    (I.toNodeWeightedMRDSTInstance hwf).roots = I.roots.toFinset := rfl

/-- Terminal set of `NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance`. -/
theorem NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance_terminals
    (I : NatNodeWeightedMRDSTInstance) (hwf : I.WellFormed) :
    (I.toNodeWeightedMRDSTInstance hwf).terminals = I.terminals.toFinset := rfl

/-- Computable graph-preserving reduction from node-weighted MR-DST to edge-weighted MR-DST. -/
@[expose] def NatNodeWeightedMRDSTInstance.toNatEdgeWeighted
    (I : NatNodeWeightedMRDSTInstance) : NatMRDSTInstance where
  graph := I.graph
  costs := I.graph.edges.map fun e =>
    if memNat e.2 I.roots || memNat e.2 I.terminals then 0 else lookupNat I.nodeCosts e.2
  roots := I.roots
  terminals := I.terminals

/-- `toNatEdgeWeighted` preserves well-formedness. -/
theorem NatNodeWeightedMRDSTInstance.wellFormed_toNatEdgeWeighted
    {I : NatNodeWeightedMRDSTInstance} (hwf : I.WellFormed) :
    I.toNatEdgeWeighted.WellFormed :=
  ⟨hwf.1, by simp [NatNodeWeightedMRDSTInstance.toNatEdgeWeighted], hwf.2⟩

/-- `toNatEdgeWeighted` agrees identically with `NodeWeightedMRDSTInstance.toEdgeWeighted`. -/
theorem NatNodeWeightedMRDSTInstance.toMRDSTInstance_toNatEdgeWeighted
    (I : NatNodeWeightedMRDSTInstance) (hwf : I.WellFormed) :
    I.toNatEdgeWeighted.toMRDSTInstance (I.wellFormed_toNatEdgeWeighted hwf) =
      (I.toNodeWeightedMRDSTInstance hwf).toEdgeWeighted := by
  refine MRDSTInstance.ext rfl (heq_of_eq ?_) rfl rfl
  funext ⟨i, hi⟩
  dsimp only [NatMRDSTInstance.toMRDSTInstance, NatNodeWeightedMRDSTInstance.toNatEdgeWeighted,
    NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance]
  rw [NodeWeightedMRDSTInstance.toEdgeWeighted_cost]
  have hlt : i < I.graph.edges.length := hi
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map]
  simp only [Bool.or_eq_true, memNat_eq_true_iff, Finset.mem_union, List.mem_toFinset]
  change ((if (I.graph.edges[i]'hlt).2 ∈ I.roots ∨ (I.graph.edges[i]'hlt).2 ∈ I.terminals then
      0 else lookupNat I.nodeCosts (I.graph.edges[i]'hlt).2 : ℕ) : ℝ) =
    if (I.graph.edges[i]'hlt).2 ∈ I.roots ∨ (I.graph.edges[i]'hlt).2 ∈ I.terminals then 0
    else (lookupNat I.nodeCosts (I.graph.edges[i]'hlt).2 : ℝ)
  by_cases h : (I.graph.edges[i]'hlt).2 ∈ I.roots ∨ (I.graph.edges[i]'hlt).2 ∈ I.terminals
  · simp [h]
  · simp [h]

/-- The graph-preserving node-weighted to edge-weighted reduction is computable in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_toNatEdgeWeighted :
    ComputableInPolyTime NatNodeWeightedMRDSTInstance.toNatEdgeWeighted
      encNatNodeWeightedMRDSTInstance encNatMRDSTInstance := by
  unfold NatNodeWeightedMRDSTInstance.toNatEdgeWeighted
  polytime

/-- A working directed edge `((u, v), (cost, origId))` carrying its original edge index in the
top-level input graph. -/
abbrev WorkEdge := (ℕ × ℕ) × (ℕ × ℕ)

/-- Standard framed encoding of `WorkEdge`. -/
abbrev encWorkEdge : WorkEdge ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encNat encNat)

/-- Encoded length of a `WorkEdge` bounds each of its four natural-number components. -/
theorem length_encWorkEdge_ge (e : WorkEdge) :
    (encNat e.1.1).length ≤ (encWorkEdge e).length ∧
    (encNat e.1.2).length ≤ (encWorkEdge e).length ∧
    (encNat e.2.1).length ≤ (encWorkEdge e).length ∧
    (encNat e.2.2).length ≤ (encWorkEdge e).length := by
  simp only [encWorkEdge, length_encPair]
  omega

/-- A recursive working subinstance carrying deduplicated vertices, active edges tagged with
original edge IDs, active roots, active terminals, and the current integer cost estimate. -/
structure WorkInst where
  /-- Deduplicated vertices of the current subinstance. -/
  verts : List ℕ
  /-- Active edges `((u, v), (cost, origId))`. -/
  edges : List WorkEdge
  /-- Active root vertices. -/
  roots : List ℕ
  /-- Active terminal vertices. -/
  terminals : List ℕ
  /-- Current integer estimate `est`. -/
  est : ℕ
  deriving DecidableEq, Repr

/-- Standard framed tuple encoding of `WorkInst`. -/
enc_structure encWorkInst : WorkInst where
  verts : (encList encNat),
  edges : (encList encWorkEdge),
  roots : (encList encNat),
  terminals : (encList encNat),
  est : encNat

/-- Underlying directed multigraph of a `WorkInst`. -/
@[expose] def WorkInst.toGraph (w : WorkInst) : Graph :=
  ⟨w.verts, w.edges.map Prod.fst⟩

/-- Vertex list of `w.toGraph`. -/
theorem WorkInst.toGraph_vertices (w : WorkInst) : w.toGraph.vertices = w.verts := rfl

/-- Edge list of `w.toGraph`. -/
theorem WorkInst.toGraph_edges (w : WorkInst) : w.toGraph.edges = w.edges.map Prod.fst := rfl

/-- Edge count of `w.toGraph`. -/
theorem WorkInst.toGraph_edges_length (w : WorkInst) :
    w.toGraph.edges.length = w.edges.length := List.length_map _

/-- Well-formedness of a `WorkInst`. -/
@[expose] def WorkInst.WellFormed (w : WorkInst) : Prop :=
  w.verts.Nodup ∧
  (∀ e ∈ w.edges, e.1.1 ∈ w.verts ∧ e.1.2 ∈ w.verts) ∧
  (∀ r ∈ w.roots, r ∈ w.verts) ∧
  w.roots ≠ [] ∧
  w.roots.Nodup ∧
  (∀ t ∈ w.terminals, t ∈ w.verts) ∧
  w.terminals.Nodup ∧
  (∀ r ∈ w.roots, r ∉ w.terminals)

/-- Interpret a well-formed `WorkInst` as a mathematical `MRDSTInstance`. -/
@[expose] def WorkInst.toMRDSTInstance (w : WorkInst) (hw : w.WellFormed) : MRDSTInstance where
  graph := w.toGraph
  cost e := ((w.edges[e.val]'(by simpa [WorkInst.toGraph] using e.isLt)).2.1 : ℝ)
  cost_nonneg _ := Nat.cast_nonneg _
  valid := by
    rw [validGraph_iff]
    intro p hp
    simp only [WorkInst.toGraph, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact hw.2.1 e he
  roots := w.roots.toFinset
  roots_sub r hr := hw.2.2.1 r (List.mem_toFinset.mp hr)
  roots_nonempty := by
    cases hr : w.roots with
    | nil => exact (hw.2.2.2.1 hr).elim
    | cons r rs => exact ⟨r, List.mem_toFinset.mpr (by simp)⟩
  terminals := w.terminals.toFinset
  terminals_sub t ht := hw.2.2.2.2.2.1 t (List.mem_toFinset.mp ht)
  disjoint_roots_terminals := by
    rw [Finset.disjoint_left]
    intro r hr ht
    exact hw.2.2.2.2.2.2.2 r (List.mem_toFinset.mp hr) (List.mem_toFinset.mp ht)

/-- Underlying graph of `WorkInst.toMRDSTInstance`. -/
theorem WorkInst.toMRDSTInstance_graph (w : WorkInst) (hw : w.WellFormed) :
    (w.toMRDSTInstance hw).graph = w.toGraph := rfl

/-- Vertex list of `(w.toMRDSTInstance hw).graph`. -/
theorem WorkInst.toMRDSTInstance_vertices (w : WorkInst) (hw : w.WellFormed) :
    (w.toMRDSTInstance hw).graph.vertices = w.verts := rfl

/-- Edge list of `(w.toMRDSTInstance hw).graph`. -/
theorem WorkInst.toMRDSTInstance_edges (w : WorkInst) (hw : w.WellFormed) :
    (w.toMRDSTInstance hw).graph.edges = w.edges.map Prod.fst := rfl

/-- Edge count of `(w.toMRDSTInstance hw).graph`. -/
theorem WorkInst.toMRDSTInstance_edges_length (w : WorkInst) (hw : w.WellFormed) :
    (w.toMRDSTInstance hw).graph.edges.length = w.edges.length := List.length_map _

/-- Indexed edge lookup in `(w.toMRDSTInstance hw).graph`. -/
theorem WorkInst.toMRDSTInstance_edges_getElem (w : WorkInst) (hw : w.WellFormed)
    (i : ℕ) (hi : i < (w.toMRDSTInstance hw).graph.edges.length) :
    (w.toMRDSTInstance hw).graph.edges[i] =
      (w.edges[i]'(by rw [← WorkInst.toMRDSTInstance_edges_length w hw]; exact hi)).1 :=
  List.getElem_map _

/-- Edge cost function of `WorkInst.toMRDSTInstance`. -/
theorem WorkInst.toMRDSTInstance_cost (w : WorkInst) (hw : w.WellFormed)
    (e : Fin (w.toMRDSTInstance hw).graph.edges.length) :
    (w.toMRDSTInstance hw).cost e =
      ((w.edges[e.val]'(by rw [← WorkInst.toGraph_edges_length]; exact e.isLt)).2.1 : ℝ) := rfl

/-- Root set of `WorkInst.toMRDSTInstance`. -/
theorem WorkInst.toMRDSTInstance_roots (w : WorkInst) (hw : w.WellFormed) :
    (w.toMRDSTInstance hw).roots = w.roots.toFinset := rfl

/-- Terminal set of `WorkInst.toMRDSTInstance`. -/
theorem WorkInst.toMRDSTInstance_terminals (w : WorkInst) (hw : w.WellFormed) :
    (w.toMRDSTInstance hw).terminals = w.terminals.toFinset := rfl

end Papers.arxiv_2302_04747
