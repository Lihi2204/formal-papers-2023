module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Model
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.Linarith

/-!
# Binary Encoding of Grid-Robot Instances and Syntactic Validity

This module defines the standard binary-encoded decision-problem carrier `GridInstance` for
modular-robot collision-avoidance problems (`arXiv:2305.01015`, Section 4) and links it to
`Cslib.Complexity`:

* `GridInstance` and `encGridInstance : GridInstance ↪ List Bool`: standard binary encoding of
  module grid coordinates (`encIntBin`), adjacency edges, coupling count, and scheduled operations;
* `GridInstance.Valid`, `GridInstance.checkValid`, `GridInstance.toShape`,
  `GridInstance.toOpSystem`: exact syntactic validity predicate, polynomial-time validator, and
  canonical semantic conversion to `Shape` and `OpSystem`;
* `DiscreteCollisionFreeSet`, `DiscreteCollisionFreeHorizExpConstSet`,
  `ContinuousCollisionFreeSet`, `ContinuousCollisionFreeHorizSet`: formal decision-problem sets.
-/

namespace Papers.arxiv_2305_01015

open Turing.MultiTapeTM

public section

/-! ### Concrete finite instance representation and standard binary encoding -/

/-- Concrete finite representation of a modular-robot instance `(S, ops)`:
`n = positions.length` modules at integer coordinates `positions`, undirected adjacency edges
`edges`, coupling count `numCouplings`, and scheduled operations `((u, v), (isExpand, c))`. -/
@[ext]
structure GridInstance where
  /-- Integer grid positions `(x, y) ∈ ℤ × ℤ` of the `n = positions.length` modules. -/
  positions : List (ℤ × ℤ)
  /-- Undirected connectivity edges `(u, v)` between indices `0 ≤ u, v < n`. -/
  edges : List (ℕ × ℕ)
  /-- Number of coupling groups `k`. -/
  numCouplings : ℕ
  /-- Scheduled operations `((u, v), (isExpand, c))` (`isExpand = true` for `.expand`, `false` for
  `.contract`, coupling group `c < numCouplings`). -/
  ops : List ((ℕ × ℕ) × (Bool × ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of a list of integer grid positions. -/
abbrev encGridPosList : List (ℤ × ℤ) ↪ List Bool :=
  encList (encPair encIntBin encIntBin)

/-- Binary encoding of a list of undirected edges. -/
abbrev encEdgeList : List (ℕ × ℕ) ↪ List Bool :=
  encList (encPair encNat encNat)

/-- Binary encoding of a list of scheduled operations. -/
abbrev encOpList : List ((ℕ × ℕ) × (Bool × ℕ)) ↪ List Bool :=
  encList (encPair (encPair encNat encNat) (encPair encBool encNat))

/-- Formula for `encOpList`. -/
theorem encOpList_eq :
    encOpList = encList (encPair (encPair encNat encNat) (encPair encBool encNat)) := rfl

/-- Standard binary encoding of a `GridInstance`. -/
enc_structure encGridInstance : GridInstance where
  positions : encGridPosList,
  edges : encEdgeList,
  numCouplings : encNat,
  ops : encOpList

attribute [local fun_prop] encGridInstance_positions_polyTime encGridInstance_edges_polyTime
  encGridInstance_numCouplings_polyTime encGridInstance_ops_polyTime encGridInstance_mk_polyTime

/-! ### Basic graph/operation queries on `GridInstance` -/

/-- Boolean test for whether two integer grid cells are orthogonally adjacent
(`L₁` distance `1`). -/
@[expose] def gridAdjBool (p q : ℤ × ℤ) : Bool :=
  decide ((p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1)

/-- Characterization of `gridAdjBool`. -/
theorem gridAdjBool_eq_true_iff (p q : ℤ × ℤ) :
    gridAdjBool p q = true ↔ (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 := by
  simp [gridAdjBool]

/-- Formula for `gridAdjBool`. -/
theorem gridAdjBool_eq (p q : ℤ × ℤ) :
    gridAdjBool p q = decide ((p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1) := rfl

/-- Boolean test for whether `{u, v}` is an undirected edge listed in `inst.edges` with `u ≠ v`. -/
@[expose] def GridInstance.adjBool (inst : GridInstance) (u v : ℕ) : Bool :=
  (u != v) && inst.edges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

/-- Characterization of `GridInstance.adjBool`. -/
theorem GridInstance.adjBool_eq (inst : GridInstance) (u v : ℕ) :
    inst.adjBool u v =
      ((u != v) && inst.edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) :=
  rfl

/-- One BFS reachability relaxation step on a fixed-length `Bool` vector of length
`inst.positions.length`. -/
@[expose] def GridInstance.reachStep (inst : GridInstance) (reach : List Bool) : List Bool :=
  reach.zipIdx.map fun p =>
    p.1 || inst.edges.any (fun e =>
      (e.1 == p.2 && reach.getD e.2 false) || (e.2 == p.2 && reach.getD e.1 false))

/-- Formula for `GridInstance.reachStep`. -/
theorem GridInstance.reachStep_eq (inst : GridInstance) (reach : List Bool) :
    inst.reachStep reach = reach.zipIdx.map fun p =>
      p.1 || inst.edges.any (fun e =>
        (e.1 == p.2 && reach.getD e.2 false) || (e.2 == p.2 && reach.getD e.1 false)) := rfl

/-- Initial reachability vector marking only anchor vertex `0`. -/
@[expose] def GridInstance.reachInit (inst : GridInstance) : List Bool :=
  true :: List.replicate (inst.positions.length - 1) false

/-- Formula for `GridInstance.reachInit`. -/
theorem GridInstance.reachInit_eq (inst : GridInstance) :
    inst.reachInit = true :: List.replicate (inst.positions.length - 1) false := rfl

/-- Reachability vector after `n = inst.positions.length` relaxation steps from vertex `0`. -/
@[expose] def GridInstance.reachVec (inst : GridInstance) : List Bool :=
  (inst.reachStep)^[inst.positions.length] inst.reachInit

/-- Formula for `GridInstance.reachVec`. -/
theorem GridInstance.reachVec_eq (inst : GridInstance) :
    inst.reachVec = (inst.reachStep)^[inst.positions.length] inst.reachInit := rfl

/-- Boolean test for whether `inst` encodes a valid connected grid shape and valid node-disjoint
operation system. -/
@[expose] def GridInstance.checkValid (inst : GridInstance) : Bool :=
  let n := inst.positions.length
  let posNonEmpty := decide (0 < n)
  let posNodup := inst.positions.all fun p => decide (inst.positions.count p = 1)
  let edgesOk := inst.edges.all fun e =>
    decide (e.1 < n) && decide (e.2 < n) && (e.1 != e.2) &&
      gridAdjBool (inst.positions.getD e.1 (0, 0)) (inst.positions.getD e.2 (0, 0))
  let connOk := inst.reachVec.all id
  let opsInRange := inst.ops.all fun o =>
    decide (o.1.1 < n) && decide (o.1.2 < n) && inst.adjBool o.1.1 o.1.2 &&
      decide (o.2.2 < inst.numCouplings)
  let opsDisjoint := inst.positions.zipIdx.all fun p =>
    decide ((inst.ops.filter fun o => o.1.1 == p.2 || o.1.2 == p.2).length ≤ 1)
  posNonEmpty && posNodup && edgesOk && connOk && opsInRange && opsDisjoint

/-- Semantic validity predicate for `GridInstance`. -/
@[expose] def GridInstance.Valid (inst : GridInstance) : Prop :=
  inst.checkValid = true

/-- Equivalence between `GridInstance.Valid` and `checkValid = true`. -/
theorem GridInstance.valid_iff_checkValid (inst : GridInstance) :
    inst.Valid ↔ inst.checkValid = true := Iff.rfl

/-- Construct `GridInstance.Valid` from its six structural invariants. -/
theorem GridInstance.valid_of_parts (inst : GridInstance)
    (h1 : 0 < inst.positions.length)
    (h2 : ∀ p ∈ inst.positions, inst.positions.count p = 1)
    (h3 : ∀ e ∈ inst.edges, e.1 < inst.positions.length ∧ e.2 < inst.positions.length ∧
      e.1 ≠ e.2 ∧
      gridAdjBool (inst.positions.getD e.1 (0, 0)) (inst.positions.getD e.2 (0, 0)) = true)
    (h4 : ∀ b ∈ inst.reachVec, b = true)
    (h5 : ∀ o ∈ inst.ops, o.1.1 < inst.positions.length ∧ o.1.2 < inst.positions.length ∧
      inst.adjBool o.1.1 o.1.2 = true ∧ o.2.2 < inst.numCouplings)
    (h6 : ∀ p ∈ inst.positions.zipIdx,
      (inst.ops.filter fun o => o.1.1 == p.2 || o.1.2 == p.2).length ≤ 1) :
    inst.Valid := by
  unfold GridInstance.Valid GridInstance.checkValid
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, id_eq]
  exact ⟨⟨⟨⟨⟨h1, h2⟩, fun e he => let ⟨a, b, c, d⟩ := h3 e he; ⟨⟨⟨a, b⟩, c⟩, d⟩⟩, h4⟩,
    fun o ho => let ⟨a, b, c, d⟩ := h5 o ho; ⟨⟨⟨a, b⟩, c⟩, d⟩⟩, h6⟩

/-- Look up the operation entry `((u', v'), (isExp, c))` on undirected edge `{u, v}`, if any. -/
@[expose] def GridInstance.findOp (inst : GridInstance) (u v : ℕ) :
    Option ((ℕ × ℕ) × (Bool × ℕ)) :=
  inst.ops.find? fun o => (o.1.1 == u && o.1.2 == v) || (o.1.1 == v && o.1.2 == u)

/-- Formula for `GridInstance.findOp`. -/
theorem GridInstance.findOp_eq (inst : GridInstance) (u v : ℕ) :
    inst.findOp u v =
      inst.ops.find? fun o => (o.1.1 == u && o.1.2 == v) || (o.1.1 == v && o.1.2 == u) := rfl

/-- Induced simple graph on `Fin inst.positions.length` from `inst.edges`. -/
@[expose] def GridInstance.adjGraph (inst : GridInstance) :
    SimpleGraph (Fin inst.positions.length) where
  Adj u v := inst.adjBool u.val v.val = true
  symm := ⟨fun u v h => by
    unfold GridInstance.adjBool at h ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h ⊢
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, he, Or.inr ⟨h1, h2⟩⟩
    · exact ⟨e, he, Or.inl ⟨h1, h2⟩⟩⟩
  loopless := ⟨fun u h => by unfold GridInstance.adjBool at h; simp at h⟩

/-- Unpack the six structural conditions guaranteed by `GridInstance.Valid`. -/
theorem GridInstance.valid_parts (inst : GridInstance) (hv : inst.Valid) :
    0 < inst.positions.length ∧
    (∀ p ∈ inst.positions, inst.positions.count p = 1) ∧
    (∀ e ∈ inst.edges, e.1 < inst.positions.length ∧ e.2 < inst.positions.length ∧
      e.1 ≠ e.2 ∧
      gridAdjBool (inst.positions.getD e.1 (0, 0)) (inst.positions.getD e.2 (0, 0)) = true) ∧
    (∀ b ∈ inst.reachVec, b = true) ∧
    (∀ o ∈ inst.ops, o.1.1 < inst.positions.length ∧ o.1.2 < inst.positions.length ∧
      inst.adjBool o.1.1 o.1.2 = true ∧ o.2.2 < inst.numCouplings) ∧
    (∀ p ∈ inst.positions.zipIdx,
      (inst.ops.filter fun o => o.1.1 == p.2 || o.1.2 == p.2).length ≤ 1) := by
  unfold GridInstance.Valid GridInstance.checkValid at hv
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, id_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, h2, fun e he => let ⟨⟨⟨a, b⟩, c⟩, d⟩ := h3 e he; ⟨a, b, c, d⟩, h4,
    fun o ho => let ⟨⟨⟨a, b⟩, c⟩, d⟩ := h5 o ho; ⟨a, b, c, d⟩, h6⟩

/-- Module positions in a valid `GridInstance` are pairwise distinct. -/
theorem GridInstance.pos_injective_of_valid (inst : GridInstance) (hv : inst.Valid) :
    Function.Injective (fun v : Fin inst.positions.length => inst.positions[v.val]) := by
  have hnodup := (inst.valid_parts hv).2.1
  intro u v heq
  have hnd : inst.positions.Nodup := List.nodup_iff_count_le_one.mpr fun a => by
    by_cases ha : a ∈ inst.positions
    · exact le_of_eq (hnodup a ha)
    · rw [List.count_eq_zero.mpr ha]; omega
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)

/-- Adjacent vertices in a valid `GridInstance` occupy orthogonally adjacent grid cells. -/
theorem GridInstance.adj_grid_of_valid (inst : GridInstance) (hv : inst.Valid)
    {u v : Fin inst.positions.length} (h : inst.adjGraph.Adj u v) :
    GridAdj inst.positions[u.val] inst.positions[v.val] := by
  have hedges := (inst.valid_parts hv).2.2.1
  change inst.adjBool u.val v.val = true at h
  unfold GridInstance.adjBool at h
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hge := (hedges e he).2.2.2
    unfold gridAdjBool at hge
    simp only [decide_eq_true_eq, List.getD_eq_getElem?_getD] at hge
    rw [h1, h2, List.getElem?_eq_getElem u.isLt, List.getElem?_eq_getElem v.isLt,
      Option.getD_some, Option.getD_some] at hge
    exact hge
  · have hge := (hedges e he).2.2.2
    unfold gridAdjBool at hge
    simp only [decide_eq_true_eq, List.getD_eq_getElem?_getD] at hge
    rw [h1, h2, List.getElem?_eq_getElem v.isLt, List.getElem?_eq_getElem u.isLt,
      Option.getD_some, Option.getD_some] at hge
    rw [gridAdj_iff]; omega

/-- The induced graph of a valid `GridInstance` is connected. -/
theorem GridInstance.connected_of_valid (inst : GridInstance) (hv : inst.Valid) :
    inst.adjGraph.Connected := by
  rcases inst.valid_parts hv with ⟨hn, _, hedges, hconn_b, _, _⟩
  let n := inst.positions.length
  have hreach_inv : ∀ k,
      let rv := (inst.reachStep)^[k] inst.reachInit
      rv.length = n ∧
      ∀ (v : Fin n), rv[v.val]? = some true → inst.adjGraph.Reachable ⟨0, hn⟩ v := by
    intro k
    induction k with
    | zero =>
      dsimp only [Function.iterate_zero, id_eq, GridInstance.reachInit]
      refine ⟨by simp [n]; omega, fun v hv => ?_⟩
      cases hval : v.val with
      | zero =>
        have : v = ⟨0, hn⟩ := Fin.ext hval
        subst this; exact SimpleGraph.Reachable.refl _
      | succ j =>
        rw [hval] at hv
        simp only [List.getElem?_cons_succ, List.getElem?_replicate] at hv
        split_ifs at hv; cases hv
    | succ k ih =>
      rcases ih with ⟨hlen, hreach⟩
      rw [Function.iterate_succ_apply']
      set rv := (inst.reachStep)^[k] inst.reachInit
      have hlen' : (inst.reachStep rv).length = n := by
        unfold GridInstance.reachStep; simp [hlen]
      refine ⟨hlen', fun v hv => ?_⟩
      unfold GridInstance.reachStep at hv
      have hv_lt : v.val < rv.zipIdx.length := by simp [hlen, v.isLt]
      rw [List.getElem?_map, List.getElem?_eq_getElem hv_lt] at hv
      simp only [Option.map_some, Option.some.injEq, List.getElem_zipIdx, zero_add,
        Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with hprev | ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact hreach v (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hprev)
      · rcases hedges e he with ⟨_, he2_lt, he_ne, _⟩
        have h2' : rv[e.2]? = some true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some] at h2
          rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some h2
        have hstep : inst.adjGraph.Adj ⟨e.2, he2_lt⟩ v := by
          change inst.adjBool e.2 v.val = true
          unfold GridInstance.adjBool
          simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
          exact ⟨by omega, e, he, Or.inr ⟨h1, rfl⟩⟩
        exact (hreach ⟨e.2, he2_lt⟩ h2').trans hstep.reachable
      · rcases hedges e he with ⟨he1_lt, _, he_ne, _⟩
        have h2' : rv[e.1]? = some true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some] at h2
          rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some h2
        have hstep : inst.adjGraph.Adj ⟨e.1, he1_lt⟩ v := by
          change inst.adjBool e.1 v.val = true
          unfold GridInstance.adjBool
          simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
          exact ⟨by omega, e, he, Or.inl ⟨rfl, h1⟩⟩
        exact (hreach ⟨e.1, he1_lt⟩ h2').trans hstep.reachable
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases hreach_inv n with ⟨hlen, hreach⟩
  refine ⟨fun u v => ?_⟩
  have hu_lt : u.val < inst.reachVec.length := by
    simpa [GridInstance.reachVec] using hlen.symm ▸ u.isLt
  have hv_lt : v.val < inst.reachVec.length := by
    simpa [GridInstance.reachVec] using hlen.symm ▸ v.isLt
  have hu_t : inst.reachVec[u.val]? = some true := by
    rw [List.getElem?_eq_getElem hu_lt]; exact congrArg some (hconn_b _ (List.getElem_mem hu_lt))
  have hv_t : inst.reachVec[v.val]? = some true := by
    rw [List.getElem?_eq_getElem hv_lt]; exact congrArg some (hconn_b _ (List.getElem_mem hv_lt))
  exact (hreach u hu_t).symm.trans (hreach v hv_t)

/-- Convert a valid `GridInstance` to its semantic `Shape`. -/
@[expose] def GridInstance.toShape (inst : GridInstance) (hv : inst.Valid) : Shape where
  n := inst.positions.length
  pos := fun v => inst.positions[v.val]
  pos_injective := inst.pos_injective_of_valid hv
  adj := inst.adjGraph
  adj_grid := fun _ _ h => inst.adj_grid_of_valid hv h
  connected := inst.connected_of_valid hv

/-- `findOp` is symmetric in its endpoint indices. -/
theorem GridInstance.findOp_symm (inst : GridInstance) (u v : ℕ) :
    inst.findOp u v = inst.findOp v u := by
  unfold GridInstance.findOp
  congr 1; funext o
  cases (o.1.1 == u) <;> cases (o.1.2 == v) <;> cases (o.1.1 == v) <;> cases (o.1.2 == u) <;> rfl

/-- Specification of a successful `findOp` lookup. -/
theorem GridInstance.findOp_spec (inst : GridInstance) (u v : ℕ)
    (o : (ℕ × ℕ) × (Bool × ℕ)) (hf : inst.findOp u v = some o) :
    o ∈ inst.ops ∧ ((o.1.1 = u ∧ o.1.2 = v) ∨ (o.1.1 = v ∧ o.1.2 = u)) := by
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp⟩

/-- Convert a valid `GridInstance` to its semantic `OpSystem (inst.toShape hv)`. -/
@[expose] def GridInstance.toOpSystem (inst : GridInstance) (hv : inst.Valid) :
    OpSystem (inst.toShape hv) where
  numCouplings := inst.numCouplings
  op := fun u v => (inst.findOp u.val v.val).map fun o => if o.2.1 then .expand else .contract
  coupling := fun u v =>
    (inst.findOp u.val v.val).pmap
      (fun o (ho : o ∈ inst.ops) => ⟨o.2.2, ((inst.valid_parts hv).2.2.2.2.1 o ho).2.2.2⟩)
      (fun o ho => List.mem_of_find?_eq_some ho)
  op_symm := fun u v => by rw [inst.findOp_symm]
  coupling_symm := fun u v => by
    have haux : ∀ {x y : Option ((ℕ × ℕ) × (Bool × ℕ))} (hxy : x = y)
        (hx : ∀ o ∈ x, o ∈ inst.ops) (hy : ∀ o ∈ y, o ∈ inst.ops),
        x.pmap (fun o ho => (⟨o.2.2, ((inst.valid_parts hv).2.2.2.2.1 o ho).2.2.2⟩ :
          Fin inst.numCouplings)) hx =
        y.pmap (fun o ho => (⟨o.2.2, ((inst.valid_parts hv).2.2.2.2.1 o ho).2.2.2⟩ :
          Fin inst.numCouplings)) hy := by
      intro x y hxy hx hy; subst hxy; rfl
    exact haux (inst.findOp_symm u.val v.val) _ _
  op_adj := fun u v h => by
    cases hf : inst.findOp u.val v.val with
    | none => simp [hf] at h
    | some o =>
      rcases inst.findOp_spec u.val v.val o hf with ⟨ho, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hadj := ((inst.valid_parts hv).2.2.2.2.1 o ho).2.2.1
        rw [h1, h2] at hadj; exact hadj
      · have hadj := ((inst.valid_parts hv).2.2.2.2.1 o ho).2.2.1
        rw [h1, h2] at hadj
        exact inst.adjGraph.symm.symm v u hadj
  coupling_isSome_iff := fun u v => by
    rw [Option.isSome_pmap, Option.isSome_map]
  node_disjoint := fun u v w h1 h2 => by
    have hops_range := (inst.valid_parts hv).2.2.2.2.1
    have hops_disj := (inst.valid_parts hv).2.2.2.2.2
    cases hf1 : inst.findOp u.val v.val with
    | none => simp [hf1] at h1
    | some o₁ =>
      cases hf2 : inst.findOp u.val w.val with
      | none => simp [hf2] at h2
      | some o₂ =>
        rcases inst.findOp_spec u.val v.val o₁ hf1 with ⟨ho₁, hp₁⟩
        rcases inst.findOp_spec u.val w.val o₂ hf2 with ⟨ho₂, hp₂⟩
        have hu_lt : u.val < inst.positions.length := u.isLt
        have hmem_zip : (inst.positions[u.val], u.val) ∈ inst.positions.zipIdx := by
          rw [List.mem_iff_getElem]; exact ⟨u.val, by simp [hu_lt], by simp⟩
        have hlen := hops_disj _ hmem_zip
        set flt := inst.ops.filter fun o => o.1.1 == u.val || o.1.2 == u.val
        have hm1 : o₁ ∈ flt := List.mem_filter.mpr ⟨ho₁, by
          rcases hp₁ with ⟨a, _⟩ | ⟨_, a⟩ <;> simp [a]⟩
        have hm2 : o₂ ∈ flt := List.mem_filter.mpr ⟨ho₂, by
          rcases hp₂ with ⟨a, _⟩ | ⟨_, a⟩ <;> simp [a]⟩
        have ho_eq : o₁ = o₂ := by
          cases hflt : flt with
          | nil => rw [hflt] at hm1; cases hm1
          | cons a rest =>
            rw [hflt] at hlen hm1 hm2
            cases rest with
            | nil =>
              simp only [List.mem_singleton] at hm1 hm2
              exact hm1.trans hm2.symm
            | cons b rest' => simp at hlen
        subst ho_eq
        have hne_o : o₁.1.1 ≠ o₁.1.2 := by
          have hadj := (hops_range o₁ ho₁).2.2.1
          unfold GridInstance.adjBool at hadj
          simp only [Bool.and_eq_true, bne_iff_ne] at hadj
          exact hadj.1
        apply Fin.ext
        rcases hp₁ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hp₂ with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> omega

/-- Semantic bridge for `toShape.n`. -/
theorem GridInstance.toShape_n (inst : GridInstance) (hv : inst.Valid) :
    (inst.toShape hv).n = inst.positions.length := rfl

/-- Semantic bridge for `toShape.pos`. -/
theorem GridInstance.toShape_pos (inst : GridInstance) (hv : inst.Valid)
    (v : Fin (inst.toShape hv).n) :
    (inst.toShape hv).pos v = inst.positions[v.val] := rfl

/-- Semantic bridge for `toShape.adj`. -/
theorem GridInstance.toShape_adj_iff (inst : GridInstance) (hv : inst.Valid)
    (u v : Fin (inst.toShape hv).n) :
    (inst.toShape hv).adj.Adj u v ↔ inst.adjBool u.val v.val = true := Iff.rfl

/-- Semantic bridge for `toOpSystem.numCouplings`. -/
theorem GridInstance.toOpSystem_numCouplings (inst : GridInstance) (hv : inst.Valid) :
    (inst.toOpSystem hv).numCouplings = inst.numCouplings := rfl

/-- Semantic bridge for `toOpSystem.op`. -/
theorem GridInstance.toOpSystem_op (inst : GridInstance) (hv : inst.Valid)
    (u v : Fin (inst.toShape hv).n) :
    (inst.toOpSystem hv).op u v =
      (inst.findOp u.val v.val).map (fun o => if o.2.1 then .expand else .contract) := rfl

/-- Semantic bridge for `toOpSystem.coupling`. -/
theorem GridInstance.toOpSystem_coupling_map (inst : GridInstance) (hv : inst.Valid)
    (u v : Fin (inst.toShape hv).n) :
    ((inst.toOpSystem hv).coupling u v).map Fin.val =
      (inst.findOp u.val v.val).map (fun o => o.2.2) := by
  dsimp only [GridInstance.toOpSystem]
  rw [Option.map_pmap]
  exact Option.pmap_eq_map _ _ _ _

/-- Characterization of `toOpSystem.coupling = none`. -/
theorem GridInstance.toOpSystem_coupling_eq_none (inst : GridInstance) (hv : inst.Valid)
    (u v : Fin (inst.toShape hv).n) :
    (inst.toOpSystem hv).coupling u v = none ↔ inst.findOp u.val v.val = none := by
  have h := inst.toOpSystem_coupling_map hv u v
  cases hc : (inst.toOpSystem hv).coupling u v <;> cases hf : inst.findOp u.val v.val <;>
    simp [hc, hf] at h ⊢

/-- Characterization of `toOpSystem.coupling = some c`. -/
theorem GridInstance.toOpSystem_coupling_eq_some (inst : GridInstance) (hv : inst.Valid)
    (u v : Fin (inst.toShape hv).n) (c : Fin (inst.toOpSystem hv).numCouplings) :
    (inst.toOpSystem hv).coupling u v = some c ↔
      ∃ o, inst.findOp u.val v.val = some o ∧ o.2.2 = c.val := by
  have h := inst.toOpSystem_coupling_map hv u v
  cases hc : (inst.toOpSystem hv).coupling u v <;> cases hf : inst.findOp u.val v.val
  · simp
  · simp [hc, hf] at h
  · simp [hc, hf] at h
  · simp only [hc, hf, Option.map_some, Option.some.injEq] at h
    simp only [Option.some.injEq, exists_eq_left']
    exact ⟨fun h1 => by subst h1; exact h.symm, fun h1 => Fin.ext (h.trans h1)⟩

/-! ### Formal decision problem sets on `GridInstance` -/

/-- **Discrete Collision-free Schedule** as a formal language over `GridInstance`. -/
@[expose] def DiscreteCollisionFreeSet : Set GridInstance :=
  { inst | ∃ hv : inst.Valid, HasDiscreteCollisionFreeSchedule (inst.toOpSystem hv) }

/-- **Discrete Collision-free Schedule** restricted to horizontal expansions with coupling size
at most `B` (Theorem 7 of `arXiv:2305.01015`). -/
@[expose] def DiscreteCollisionFreeHorizExpConstSet (B : ℕ) : Set GridInstance :=
  { inst | ∃ hv : inst.Valid,
      (inst.toOpSystem hv).AllHorizontal ∧
      (inst.toOpSystem hv).AllExpansions ∧
      (inst.toOpSystem hv).CouplingSizeLe B ∧
      HasDiscreteCollisionFreeSchedule (inst.toOpSystem hv) }

/-- **Continuous Collision-free Schedule** as a formal language over `GridInstance`
(Theorem 9 of `arXiv:2305.01015`). -/
@[expose] def ContinuousCollisionFreeSet : Set GridInstance :=
  { inst | ∃ hv : inst.Valid, HasCollisionFreeSchedule (inst.toOpSystem hv) }

/-- **Continuous Collision-free Schedule** restricted to horizontal operations
(Theorem 8 of `arXiv:2305.01015`). -/
@[expose] def ContinuousCollisionFreeHorizSet : Set GridInstance :=
  { inst | ∃ hv : inst.Valid,
      (inst.toOpSystem hv).AllHorizontal ∧
      HasCollisionFreeSchedule (inst.toOpSystem hv) }

/-! ### Polynomial-time computability of `checkValid` and `findOp` -/

/-- `gridAdjBool` is computable in polynomial time under `encIntBin`. -/
@[fun_prop]
theorem computableInPolyTime_gridAdjBool :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => gridAdjBool p.1 p.2)
      (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)) encBool := by
  have h1 : ComputableInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (p.1.1 - p.2.1).natAbs)
      (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)) encNat := by fun_prop
  have h2 : ComputableInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (p.1.2 - p.2.2).natAbs)
      (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)) encNat := by fun_prop
  have hsum : ComputableInPolyTime
      (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (p.1.1 - p.2.1).natAbs + (p.1.2 - p.2.2).natAbs)
      (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)) encNat :=
    ComputableInPolyTime.binary_add' h1 h2
  have hbeq := ComputableInPolyTime.beq hsum (ComputableInPolyTime.const (1 : ℕ))
  convert hbeq using 1
  funext p
  unfold gridAdjBool
  rw [Bool.eq_iff_iff]; simp

/-- `GridInstance.adjBool` is computable in polynomial time under `encNat` indices. -/
@[fun_prop]
theorem computableInPolyTime_adjBool :
    ComputableInPolyTime (fun p : GridInstance × (ℕ × ℕ) => p.1.adjBool p.2.1 p.2.2)
      (encPair encGridInstance (encPair encNat encNat)) encBool := by
  unfold GridInstance.adjBool
  let encIn := encPair encGridInstance (encPair encNat encNat)
  have hne : ComputableInPolyTime (fun p : GridInstance × (ℕ × ℕ) => p.2.1 != p.2.2)
      encIn encBool := by
    have hb : ComputableInPolyTime (fun p : GridInstance × (ℕ × ℕ) => !(p.2.1 == p.2.2))
        encIn encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.beq (encA := encIn) (encB := encNat)
          (left := fun p : GridInstance × (ℕ × ℕ) => p.2.1)
          (right := fun p : GridInstance × (ℕ × ℕ) => p.2.2)
          (by fun_prop) (by fun_prop))
    convert hb using 1
    funext p; simp [bne]
  have hp : ComputableInPolyTime
      (fun q : (GridInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
        (q.2.1 == q.1.2.1 && q.2.2 == q.1.2.2) || (q.2.1 == q.1.2.2 && q.2.2 == q.1.2.1))
      (encPair encIn (encPair encNat encNat)) encBool := by
    let encQ := encPair encIn (encPair encNat encNat)
    have h1 := ComputableInPolyTime.beq (encA := encQ) (encB := encNat)
      (left := fun q : (GridInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
      (right := fun q => q.1.2.1) (by fun_prop) (by fun_prop)
    have h2 := ComputableInPolyTime.beq (encA := encQ) (encB := encNat)
      (left := fun q : (GridInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
      (right := fun q => q.1.2.2) (by fun_prop) (by fun_prop)
    have h3 := ComputableInPolyTime.beq (encA := encQ) (encB := encNat)
      (left := fun q : (GridInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
      (right := fun q => q.1.2.2) (by fun_prop) (by fun_prop)
    have h4 := ComputableInPolyTime.beq (encA := encQ) (encB := encNat)
      (left := fun q : (GridInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
      (right := fun q => q.1.2.1) (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_and' h1 h2)
      (ComputableInPolyTime.bool_and' h3 h4)
  have hany : ComputableInPolyTime
      (fun p : GridInstance × (ℕ × ℕ) => p.1.edges.any fun e =>
        (e.1 == p.2.1 && e.2 == p.2.2) || (e.1 == p.2.2 && e.2 == p.2.1))
      encIn encBool :=
    ComputableInPolyTime.anyWithInput (list := fun p : GridInstance × (ℕ × ℕ) => p.1.edges)
      (by fun_prop) hp
  exact ComputableInPolyTime.bool_and' hne hany

/-- `GridInstance.findOp` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_findOp :
    ComputableInPolyTime (fun p : GridInstance × (ℕ × ℕ) => p.1.findOp p.2.1 p.2.2)
      (encPair encGridInstance (encPair encNat encNat))
      (encOption (encPair (encPair encNat encNat) (encPair encBool encNat))) := by
  unfold GridInstance.findOp
  let encIn := encPair encGridInstance (encPair encNat encNat)
  let encOp := encPair (encPair encNat encNat) (encPair encBool encNat)
  have hp : ComputableInPolyTime
      (fun q : (GridInstance × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
        (q.2.1.1 == q.1.2.1 && q.2.1.2 == q.1.2.2) ||
        (q.2.1.1 == q.1.2.2 && q.2.1.2 == q.1.2.1))
      (encPair encIn encOp) encBool := by
    let encQ := encPair encIn encOp
    have h1 := ComputableInPolyTime.beq (encA := encQ) (encB := encNat)
      (left := fun q : (GridInstance × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) => q.2.1.1)
      (right := fun q => q.1.2.1) (by fun_prop) (by fun_prop)
    have h2 := ComputableInPolyTime.beq (encA := encQ) (encB := encNat)
      (left := fun q : (GridInstance × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) => q.2.1.2)
      (right := fun q => q.1.2.2) (by fun_prop) (by fun_prop)
    have h3 := ComputableInPolyTime.beq (encA := encQ) (encB := encNat)
      (left := fun q : (GridInstance × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) => q.2.1.1)
      (right := fun q => q.1.2.2) (by fun_prop) (by fun_prop)
    have h4 := ComputableInPolyTime.beq (encA := encQ) (encB := encNat)
      (left := fun q : (GridInstance × (ℕ × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) => q.2.1.2)
      (right := fun q => q.1.2.1) (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_and' h1 h2)
      (ComputableInPolyTime.bool_and' h3 h4)
  exact ComputableInPolyTime.findWithInput (list := fun p : GridInstance × (ℕ × ℕ) => p.1.ops)
    (by fun_prop) hp

/-- `GridInstance.reachStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_reachStep :
    ComputableInPolyTime (fun p : GridInstance × List Bool => p.1.reachStep p.2)
      (encPair encGridInstance (encList encBool)) (encList encBool) := by
  unfold GridInstance.reachStep
  have hmap : ComputableInPolyTime
      (fun p : (GridInstance × List Bool) × (Bool × ℕ) =>
        p.2.1 || p.1.1.edges.any (fun e =>
          (e.1 == p.2.2 && p.1.2.getD e.2 false) || (e.2 == p.2.2 && p.1.2.getD e.1 false)))
      (encPair (encPair encGridInstance (encList encBool)) (encPair encBool encUnary)) encBool := by
    let encQ := encPair (encPair (encPair encGridInstance (encList encBool))
      (encPair encBool encUnary)) (encPair encNat encNat)
    have hget1 : ComputableInPolyTime
        (fun q : ((GridInstance × List Bool) × (Bool × ℕ)) × (ℕ × ℕ) =>
          q.1.1.2.getD q.2.2 false) encQ encBool :=
      ComputableInPolyTime.listGetD_binary false (by fun_prop) (by fun_prop)
    have hget2 : ComputableInPolyTime
        (fun q : ((GridInstance × List Bool) × (Bool × ℕ)) × (ℕ × ℕ) =>
          q.1.1.2.getD q.2.1 false) encQ encBool :=
      ComputableInPolyTime.listGetD_binary false (by fun_prop) (by fun_prop)
    have hu : ComputableInPolyTime
        (fun q : ((GridInstance × List Bool) × (Bool × ℕ)) × (ℕ × ℕ) => q.1.2.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have heq1 := ComputableInPolyTime.beq (encA := encQ) (encB := encNat)
      (left := fun q : ((GridInstance × List Bool) × (Bool × ℕ)) × (ℕ × ℕ) => q.2.1)
      (by fun_prop) hu
    have heq2 := ComputableInPolyTime.beq (encA := encQ) (encB := encNat)
      (left := fun q : ((GridInstance × List Bool) × (Bool × ℕ)) × (ℕ × ℕ) => q.2.2)
      (by fun_prop) hu
    have htest : ComputableInPolyTime
        (fun q : ((GridInstance × List Bool) × (Bool × ℕ)) × (ℕ × ℕ) =>
          (q.2.1 == q.1.2.2 && q.1.1.2.getD q.2.2 false) ||
          (q.2.2 == q.1.2.2 && q.1.1.2.getD q.2.1 false)) encQ encBool :=
      ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_and' heq1 hget1)
        (ComputableInPolyTime.bool_and' heq2 hget2)
    have hany := ComputableInPolyTime.anyWithInput
      (encIn := encPair (encPair encGridInstance (encList encBool)) (encPair encBool encUnary))
      (list := fun p : (GridInstance × List Bool) × (Bool × ℕ) => p.1.1.edges)
      (test := fun p e =>
        (e.1 == p.2.2 && p.1.2.getD e.2 false) || (e.2 == p.2.2 && p.1.2.getD e.1 false))
      (by fun_prop) htest
    exact ComputableInPolyTime.bool_or' (by fun_prop) hany
  exact ComputableInPolyTime.mapWith hmap (by fun_prop)
    ((ComputableInPolyTime.zipIdx encBool).comp (by fun_prop))

private theorem list_length_le_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a rest ih => simp; omega

/-- `GridInstance.reachVec` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_reachVec :
    ComputableInPolyTime GridInstance.reachVec encGridInstance (encList encBool) := by
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := encGridInstance) (encState := encList encBool) (encPar := encGridInstance)
    (par := id) (count := fun inst => inst.positions.length)
    (init := GridInstance.reachInit) (step := GridInstance.reachStep)
    (by fun_prop) (by fun_prop) (by unfold GridInstance.reachInit; fun_prop)
    computableInPolyTime_reachStep
    (invariant := fun inst _ st => st.length ≤ inst.positions.length + 1)
    (hbase := fun inst => by unfold GridInstance.reachInit; simp)
    (hpreserve := fun inst _ st _ hst => by unfold GridInstance.reachStep; simpa using hst)
    (size := fun inst => 3 * (inst.positions.length + 1))
    (hsize := PolyBounded.of_forall_le 3 3 fun inst => by
      have h1 : inst.positions.length ≤ (encGridPosList inst.positions).length :=
        list_length_le_encList _ inst.positions
      have h2 := encGridInstance_positions_length_le inst
      have h3 : inst.positions.length + 1 ≤ (encGridInstance inst).length + 1 := by omega
      have h4 : (encGridInstance inst).length + 1 ≤ ((encGridInstance inst).length + 1) ^ 3 :=
        Nat.le_self_pow (by decide) _
      omega)
    (hbound := fun inst _ st _ hst => by
      have hb : ∀ b ∈ st, (encBool b).length ≤ 1 := fun b _ => by cases b <;> rfl
      have hl := length_encList_le encBool st hb
      nlinarith)
  exact hiter.1

/-- `GridInstance.checkValid` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkValid :
    ComputableInPolyTime GridInstance.checkValid encGridInstance encBool := by
  unfold GridInstance.checkValid
  have h1 : ComputableInPolyTime (fun inst : GridInstance => decide (0 < inst.positions.length))
      encGridInstance encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun inst : GridInstance => inst.positions.all fun p => decide (inst.positions.count p = 1))
      encGridInstance encBool := by
    have hct : ComputableInPolyTime
        (fun q : GridInstance × (ℤ × ℤ) => decide (q.1.positions.count q.2 = 1))
        (encPair encGridInstance (encPair encIntBin encIntBin)) encBool := by
      have hc := ComputableInPolyTime.countWithInput
        (encIn := encPair encGridInstance (encPair encIntBin encIntBin))
        (encA := encPair encIntBin encIntBin)
        (list := fun q : GridInstance × (ℤ × ℤ) => q.1.positions)
        (value := fun q : GridInstance × (ℤ × ℤ) => q.2)
        (by fun_prop) (by fun_prop)
      have hb := ComputableInPolyTime.unary_beq hc (ComputableInPolyTime.const 1)
      convert hb using 1
    exact ComputableInPolyTime.allWith hct (by fun_prop) (by fun_prop)
  have h3 : ComputableInPolyTime
      (fun inst : GridInstance => inst.edges.all fun e =>
        decide (e.1 < inst.positions.length) && decide (e.2 < inst.positions.length) &&
          (e.1 != e.2) &&
          gridAdjBool (inst.positions.getD e.1 (0, 0)) (inst.positions.getD e.2 (0, 0)))
      encGridInstance encBool := by
    have htest : ComputableInPolyTime
        (fun q : GridInstance × (ℕ × ℕ) =>
          decide (q.2.1 < q.1.positions.length) && decide (q.2.2 < q.1.positions.length) &&
            (q.2.1 != q.2.2) &&
            gridAdjBool (q.1.positions.getD q.2.1 (0, 0)) (q.1.positions.getD q.2.2 (0, 0)))
        (encPair encGridInstance (encPair encNat encNat)) encBool := by
      let encQ := encPair encGridInstance (encPair encNat encNat)
      have hn : ComputableInPolyTime
          (fun q : GridInstance × (ℕ × ℕ) => q.1.positions.length) encQ encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hlt1 := ComputableInPolyTime.binary_lt'
        (left := fun q : GridInstance × (ℕ × ℕ) => q.2.1) (by fun_prop) hn
      have hlt2 := ComputableInPolyTime.binary_lt'
        (left := fun q : GridInstance × (ℕ × ℕ) => q.2.2) (by fun_prop) hn
      have hne : ComputableInPolyTime
          (fun q : GridInstance × (ℕ × ℕ) => q.2.1 != q.2.2) encQ encBool := by
        have hb := ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.beq (encA := encQ) (encB := encNat)
            (left := fun q : GridInstance × (ℕ × ℕ) => q.2.1)
            (right := fun q => q.2.2) (by fun_prop) (by fun_prop))
        convert hb using 1
        funext q; simp [bne]
      have hg1 : ComputableInPolyTime
          (fun q : GridInstance × (ℕ × ℕ) => q.1.positions.getD q.2.1 (0, 0))
          encQ (encPair encIntBin encIntBin) :=
        ComputableInPolyTime.listGetD_binary ((0 : ℤ), (0 : ℤ))
          (l := fun q : GridInstance × (ℕ × ℕ) => q.1.positions)
          (i := fun q => q.2.1) (by fun_prop) (by fun_prop)
      have hg2 : ComputableInPolyTime
          (fun q : GridInstance × (ℕ × ℕ) => q.1.positions.getD q.2.2 (0, 0))
          encQ (encPair encIntBin encIntBin) :=
        ComputableInPolyTime.listGetD_binary ((0 : ℤ), (0 : ℤ))
          (l := fun q : GridInstance × (ℕ × ℕ) => q.1.positions)
          (i := fun q => q.2.2) (by fun_prop) (by fun_prop)
      have hadj : ComputableInPolyTime
          (fun q : GridInstance × (ℕ × ℕ) =>
            gridAdjBool (q.1.positions.getD q.2.1 (0, 0)) (q.1.positions.getD q.2.2 (0, 0)))
          encQ encBool :=
        computableInPolyTime_gridAdjBool.comp (ComputableInPolyTime.pair hg1 hg2)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlt1 hlt2) hne) hadj
    exact ComputableInPolyTime.allWith htest (by fun_prop) (by fun_prop)
  have h4 : ComputableInPolyTime (fun inst : GridInstance => inst.reachVec.all id)
      encGridInstance encBool :=
    ComputableInPolyTime.allWith (encP := encBool) (test := fun q : Bool × Bool => q.2)
      (by fun_prop) (ComputableInPolyTime.const false) computableInPolyTime_reachVec
  have h5 : ComputableInPolyTime
      (fun inst : GridInstance => inst.ops.all fun o =>
        decide (o.1.1 < inst.positions.length) && decide (o.1.2 < inst.positions.length) &&
          inst.adjBool o.1.1 o.1.2 && decide (o.2.2 < inst.numCouplings))
      encGridInstance encBool := by
    let encQ := encPair encGridInstance (encPair (encPair encNat encNat) (encPair encBool encNat))
    have htest : ComputableInPolyTime
        (fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) =>
          decide (q.2.1.1 < q.1.positions.length) && decide (q.2.1.2 < q.1.positions.length) &&
            q.1.adjBool q.2.1.1 q.2.1.2 && decide (q.2.2.2 < q.1.numCouplings))
        encQ encBool := by
      have hn : ComputableInPolyTime
          (fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => q.1.positions.length) encQ encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hlt1 := ComputableInPolyTime.binary_lt'
        (left := fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => q.2.1.1) (by fun_prop) hn
      have hlt2 := ComputableInPolyTime.binary_lt'
        (left := fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => q.2.1.2) (by fun_prop) hn
      have hadj : ComputableInPolyTime
          (fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => q.1.adjBool q.2.1.1 q.2.1.2)
          encQ encBool :=
        computableInPolyTime_adjBool.comp (ComputableInPolyTime.pair (by fun_prop) (by fun_prop))
      have hlt3 : ComputableInPolyTime
          (fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => decide (q.2.2.2 < q.1.numCouplings))
          encQ encBool :=
        ComputableInPolyTime.binary_lt'
          (left := fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => q.2.2.2)
          (right := fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => q.1.numCouplings)
          (by fun_prop) (by fun_prop)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlt1 hlt2) hadj) hlt3
    exact ComputableInPolyTime.allWith htest (by fun_prop) (by fun_prop)
  have h6 : ComputableInPolyTime
      (fun inst : GridInstance => inst.positions.zipIdx.all fun p =>
        decide ((inst.ops.filter fun o => o.1.1 == p.2 || o.1.2 == p.2).length ≤ 1))
      encGridInstance encBool := by
    let encQ := encPair encGridInstance (encPair (encPair encIntBin encIntBin) encUnary)
    let encOp := encPair (encPair encNat encNat) (encPair encBool encNat)
    have htest : ComputableInPolyTime
        (fun q : GridInstance × ((ℤ × ℤ) × ℕ) =>
          decide ((q.1.ops.filter fun o => o.1.1 == q.2.2 || o.1.2 == q.2.2).length ≤ 1))
        encQ encBool := by
      have hflt : ComputableInPolyTime
          (fun q : GridInstance × ((ℤ × ℤ) × ℕ) =>
            q.1.ops.filter fun o => o.1.1 == q.2.2 || o.1.2 == q.2.2)
          encQ encOpList := by
        have hp : ComputableInPolyTime
            (fun r : (GridInstance × ((ℤ × ℤ) × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) =>
              r.2.1.1 == r.1.2.2 || r.2.1.2 == r.1.2.2)
            (encPair encQ encOp) encBool := by
          have hb : ComputableInPolyTime
              (fun r : (GridInstance × ((ℤ × ℤ) × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) => r.1.2.2)
              (encPair encQ encOp) encNat :=
            ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
          have hb1 := ComputableInPolyTime.beq (encA := encPair encQ encOp) (encB := encNat)
            (left := fun r : (GridInstance × ((ℤ × ℤ) × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) => r.2.1.1)
            (by fun_prop) hb
          have hb2 := ComputableInPolyTime.beq (encA := encPair encQ encOp) (encB := encNat)
            (left := fun r : (GridInstance × ((ℤ × ℤ) × ℕ)) × ((ℕ × ℕ) × (Bool × ℕ)) => r.2.1.2)
            (by fun_prop) hb
          exact ComputableInPolyTime.bool_or' hb1 hb2
        exact ComputableInPolyTime.filterWithInput
          (list := fun q : GridInstance × ((ℤ × ℤ) × ℕ) => q.1.ops) (by fun_prop) hp
      have hlen := (ComputableInPolyTime.length_list encOp).comp hflt
      exact ComputableInPolyTime.unary_le' hlen (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.allWith htest (by fun_prop)
      ((ComputableInPolyTime.zipIdx _).comp (by fun_prop))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4) h5) h6

end

end Papers.arxiv_2305_01015
