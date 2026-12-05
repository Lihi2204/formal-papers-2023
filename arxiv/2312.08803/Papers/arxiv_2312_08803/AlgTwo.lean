module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Abrahamsen, Sarita de Berg, Lucas
   Meijer, André Nusser, Leonidas Theocharous, "Clustering with Few Disks to Minimize the Sum of
   Radii", arXiv:2312.08803, https://arxiv.org/abs/2312.08803. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
public import CslibFrontier.DataStructure.StateTransition
public import CslibFrontier.DataStructure.StateTransition.Impl
public import Papers.arxiv_2312_08803.Counterexample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 as an Adaptive Client of Dynamic MEB and Comparison Oracles

This module formalizes **Algorithm 1** (, `main.tex:227–247`, generalized to
arbitrary dimension `d ≥ 1` per `§3.3`, `main.tex:342–352`) as an adaptive client
(`Cslib.DataStructure.StateTransitionSpec.Client`) of a stateful dynamic minimum enclosing ball
interface `minSumRadiusSpec d` paired with comparison sorting via `Cslib.Query.mergeSort`.

## Main definitions

* `MinSumRadiusOp`, `minSumRadiusStep`, `minSumRadiusSpec`: deterministic `StateTransitionSpec`
  modelling two dynamically maintained MEBs (`A`, `B`), static MEB / defining-set queries, and
  projection comparisons.
* `nativeMinSumRadiusImpl`: concrete semantic `StateTransitionImpl` witnessing realizability.
* `OpKind`, `opKind`, `countKind`, `HistoryBounded`: operation classification and size-bounded
  history invariant.
* `liftProjSort`: lifts `Cslib.Query.mergeSort` into `(minSumRadiusSpec d).Client`.
* `twoMinSumRadiusWithCost`, `twoMinSumRadiusClient`: **Algorithm 1** in `ℝ^d` (`d ≥ 1`).

## Main results

* `exists_prefix_eq_of_strict_sep`: sorted-sweep prefix realization without general-position
  assumptions.
* `runClient_twoMinSumRadiusWithCost`, `twoMinSumRadiusClient_correct`,
  `twoMinSumRadiusClient_counts`: unconditional optimality and exact operation counts (`≤ 2`
  static MEB calls, `≤ 3 (d + 1) n` dynamic MEB updates, `≤ (d + 1) (n ⌈log₂ n⌉ + 2 n + 2)`
  queries) for Algorithm 1 in any dimension `d ≥ 1`.
-/

public section

namespace Papers.arxiv_2312_08803

open Cslib Cslib.DataStructure Cslib.Query
open scoped RealInnerProductSpace

section Spec

variable {d : ℕ}

/-- State of the two dynamically maintained minimum enclosing ball structures `(A, B)`. -/
abbrev MEBState (d : ℕ) : Type := Finset (Point d) × Finset (Point d)

/-- Choose a canonical defining subset `Q ⊆ P` of `MEB(P)` of cardinality at most `d + 1` as a
duplicate-free list (empty when `P = ∅`). -/
noncomputable def chooseDefiningList (P : Finset (Point d)) : List (Point d) :=
  if hP : P.Nonempty then (Classical.choose (exists_definingSet_card_le hP)).toList else []

/-- Every element of `chooseDefiningList P` belongs to `P`. -/
theorem chooseDefiningList_subset {P : Finset (Point d)} {q : Point d}
    (hq : q ∈ chooseDefiningList P) : q ∈ P := by
  unfold chooseDefiningList at hq
  split_ifs at hq with hP
  · exact (Classical.choose_spec (exists_definingSet_card_le hP)).1
      (Finset.mem_toList.mp hq)
  · simp at hq

/-- `chooseDefiningList P` has length at most `d + 1`. -/
theorem chooseDefiningList_length_le (P : Finset (Point d)) :
    (chooseDefiningList P).length ≤ d + 1 := by
  unfold chooseDefiningList
  split_ifs with hP
  · rw [Finset.length_toList]
    exact (Classical.choose_spec (exists_definingSet_card_le hP)).2.2.1
  · simp

/-- `chooseDefiningList P` has no duplicate points. -/
theorem chooseDefiningList_nodup (P : Finset (Point d)) :
    (chooseDefiningList P).Nodup := by
  unfold chooseDefiningList
  split_ifs with hP
  · exact Finset.nodup_toList _
  · exact List.nodup_nil

/-- Every element of `chooseDefiningList P` lies on the boundary sphere `∂MEB(P)`. -/
theorem chooseDefiningList_dist {P : Finset (Point d)} (hP : P.Nonempty)
    {q : Point d} (hq : q ∈ chooseDefiningList P) :
    dist q (mebCenter P hP) = mebRadius P := by
  unfold chooseDefiningList at hq
  simp only [hP, ↓reduceDIte] at hq
  exact (Classical.choose_spec (exists_definingSet_card_le hP)).2.2.2.1 q
    (Finset.mem_toList.mp hq)

/-- For nonempty `P`, `(chooseDefiningList P).toFinset` defines `MEB(P)`. -/
theorem chooseDefiningList_meb {P : Finset (Point d)} (hP : P.Nonempty) :
    meb (chooseDefiningList P).toFinset = meb P := by
  unfold chooseDefiningList
  simp only [hP, ↓reduceDIte, Finset.toList_toFinset]
  exact (Classical.choose_spec (exists_definingSet_card_le hP)).2.2.2.2

/-- For nonempty `P`, `chooseDefiningList P` is nonempty. -/
theorem chooseDefiningList_ne_nil {P : Finset (Point d)} (hP : P.Nonempty) :
    chooseDefiningList P ≠ [] := by
  intro hnil
  have hmeb := chooseDefiningList_meb hP
  rw [hnil, List.toFinset_nil, meb_empty, meb_of_nonempty hP] at hmeb
  have hmem : mebCenter P hP ∈ Metric.closedBall (mebCenter P hP) (mebRadius P) :=
    Metric.mem_closedBall_self (mebRadius_nonneg P)
  rw [← hmeb] at hmem
  exact Set.notMem_empty _ hmem

/-- Operations of the dynamic MEB and comparison oracle interface in `ℝ^d`. -/
inductive MinSumRadiusOp (d : ℕ) : Type where
  /-- Compute a defining subset of `MEB(P)` of size at most `d + 1` (Megiddo '83 / Welzl '91). -/
  | definingSet (P : Finset (Point d))
  /-- Compute the static MEB radius `mebRadius S` directly (Megiddo '83 / Welzl '91). -/
  | staticRadius (S : Finset (Point d))
  /-- Reset the left dynamic MEB structure to `∅`. -/
  | clearLeft
  /-- Reset the right dynamic MEB structure to `∅`. -/
  | clearRight
  /-- Insert `p` into the left dynamic MEB structure. -/
  | insertLeft (p : Point d)
  /-- Insert `p` into the right dynamic MEB structure. -/
  | insertRight (p : Point d)
  /-- Delete `p` from the right dynamic MEB structure. -/
  | deleteRight (p : Point d)
  /-- Query the current radius of the left dynamic MEB structure. -/
  | radiusLeft
  /-- Query the current radius of the right dynamic MEB structure. -/
  | radiusRight
  /-- Compare projections `⟪a, v⟫ ≤ ⟪b, v⟫` along direction `v`. -/
  | compareProj (v a b : Point d)

/-- Return type of each operation of `MinSumRadiusOp d`. -/
@[expose] def MinSumRadiusOp.Result : MinSumRadiusOp d → Type
  | .definingSet _ => List (Point d)
  | .staticRadius _ => ℝ
  | .clearLeft => Unit
  | .clearRight => Unit
  | .insertLeft _ => Unit
  | .insertRight _ => Unit
  | .deleteRight _ => Unit
  | .radiusLeft => ℝ
  | .radiusRight => ℝ
  | .compareProj _ _ _ => Bool

/-- Deterministic transition function for `minSumRadiusSpec d`. -/
noncomputable def minSumRadiusStep (s : MEBState d) :
    (o : MinSumRadiusOp d) → MEBState d × o.Result
  | .definingSet P => (s, chooseDefiningList P)
  | .staticRadius S => (s, mebRadius S)
  | .clearLeft => ((∅, s.2), ())
  | .clearRight => ((s.1, ∅), ())
  | .insertLeft p => ((insert p s.1, s.2), ())
  | .insertRight p => ((s.1, insert p s.2), ())
  | .deleteRight p => ((s.1, s.2.erase p), ())
  | .radiusLeft => (s, mebRadius s.1)
  | .radiusRight => (s, mebRadius s.2)
  | .compareProj v a b => (s, @decide (⟪a, v⟫ ≤ ⟪b, v⟫) (Classical.propDecidable _))

/-- Deterministic `Cslib.DataStructure.StateTransitionSpec` for dynamic MEB algorithms in `ℝ^d`. -/
noncomputable abbrev minSumRadiusSpec (d : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (minSumRadiusStep (d := d))

/-- Step equation for `.definingSet P`. -/
theorem minSumRadiusStep_definingSet (s : MEBState d) (P : Finset (Point d)) :
    minSumRadiusStep s (.definingSet P) = (s, chooseDefiningList P) := by rfl

/-- Step equation for `.staticRadius S`. -/
theorem minSumRadiusStep_staticRadius (s : MEBState d) (S : Finset (Point d)) :
    minSumRadiusStep s (.staticRadius S) = (s, mebRadius S) := by rfl

/-- Step equation for `.clearLeft`. -/
theorem minSumRadiusStep_clearLeft (s : MEBState d) :
    minSumRadiusStep s .clearLeft = ((∅, s.2), ()) := by rfl

/-- Step equation for `.clearRight`. -/
theorem minSumRadiusStep_clearRight (s : MEBState d) :
    minSumRadiusStep s .clearRight = ((s.1, ∅), ()) := by rfl

/-- Step equation for `.insertLeft p`. -/
theorem minSumRadiusStep_insertLeft (s : MEBState d) (p : Point d) :
    minSumRadiusStep s (.insertLeft p) = ((insert p s.1, s.2), ()) := by rfl

/-- Step equation for `.insertRight p`. -/
theorem minSumRadiusStep_insertRight (s : MEBState d) (p : Point d) :
    minSumRadiusStep s (.insertRight p) = ((s.1, insert p s.2), ()) := by rfl

/-- Step equation for `.deleteRight p`. -/
theorem minSumRadiusStep_deleteRight (s : MEBState d) (p : Point d) :
    minSumRadiusStep s (.deleteRight p) = ((s.1, s.2.erase p), ()) := by rfl

/-- Step equation for `.radiusLeft`. -/
theorem minSumRadiusStep_radiusLeft (s : MEBState d) :
    minSumRadiusStep s .radiusLeft = (s, mebRadius s.1) := by rfl

/-- Step equation for `.radiusRight`. -/
theorem minSumRadiusStep_radiusRight (s : MEBState d) :
    minSumRadiusStep s .radiusRight = (s, mebRadius s.2) := by rfl

/-- Step equation for `.compareProj v a b`. -/
theorem minSumRadiusStep_compareProj (s : MEBState d) (v a b : Point d) :
    minSumRadiusStep s (.compareProj v a b) =
      (s, @decide (⟪a, v⟫ ≤ ⟪b, v⟫) (Classical.propDecidable _)) := by rfl

/-- Concrete native execution relation realizing `minSumRadiusSpec d`. -/
def nativeMinSumRadiusExec (d : ℕ) :
    Execution (minSumRadiusSpec d) (MEBState d) Unit :=
  fun s o a s' _ ↦ (s', a) = minSumRadiusStep s o

/-- Concrete semantic implementation witnessing that `minSumRadiusSpec d` is inhabited and
realizable. -/
noncomputable def nativeMinSumRadiusImpl (d : ℕ) :
    StateTransitionImpl (minSumRadiusSpec d) (nativeMinSumRadiusExec d) :=
  StateTransitionImpl.ofFn (D := minSumRadiusSpec d) (exec := nativeMinSumRadiusExec d)
    (fun s c ↦ s = c)
    (fun {s c} o hsc _ ↦ by
      subst hsc
      exact ⟨(minSumRadiusStep s o).2, (minSumRadiusStep s o).1, (), rfl⟩)
    (fun {s c o a c' _} hsc _ he ↦ by
      subst hsc
      have heq : (c', a) = minSumRadiusStep s o := he
      exact ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1.symm⟩)

/-- Every abstract state represents itself in `nativeMinSumRadiusImpl d`. -/
theorem nativeMinSumRadiusImpl_rep_refl (d : ℕ) (s : MEBState d) :
    (nativeMinSumRadiusImpl d).rep s s := by rfl

/-- Classification of operations for exact resource accounting. -/
inductive OpKind : Type where
  /-- Static linear-time MEB or defining-set computation (`definingSet`, `staticRadius`). -/
  | staticMEB
  /-- Dynamic MEB insertion or deletion (`insertLeft`, `insertRight`, `deleteRight`). -/
  | dynamicUpdate
  /-- Constant-time clear, radius query, or projection comparison. -/
  | query
  deriving DecidableEq, Repr

/-- Map each `MinSumRadiusOp d` to its `OpKind`. -/
@[expose] def opKind : MinSumRadiusOp d → OpKind
  | .definingSet _ => .staticMEB
  | .staticRadius _ => .staticMEB
  | .insertLeft _ => .dynamicUpdate
  | .insertRight _ => .dynamicUpdate
  | .deleteRight _ => .dynamicUpdate
  | .clearLeft => .query
  | .clearRight => .query
  | .radiusLeft => .query
  | .radiusRight => .query
  | .compareProj _ _ _ => .query

/-- `opKind` of `.definingSet P` is `.staticMEB`. -/
@[simp] theorem opKind_definingSet (P : Finset (Point d)) :
    opKind (.definingSet P) = .staticMEB := rfl

/-- `opKind` of `.staticRadius S` is `.staticMEB`. -/
@[simp] theorem opKind_staticRadius (S : Finset (Point d)) :
    opKind (.staticRadius S) = .staticMEB := rfl

/-- `opKind` of `.clearLeft` is `.query`. -/
@[simp] theorem opKind_clearLeft : opKind (.clearLeft : MinSumRadiusOp d) = .query := rfl

/-- `opKind` of `.clearRight` is `.query`. -/
@[simp] theorem opKind_clearRight : opKind (.clearRight : MinSumRadiusOp d) = .query := rfl

/-- Set-size bound `OpSubset P o` stating that any set argument of a static MEB call is a subset of
`P`. -/
def OpSubset (P : Finset (Point d)) : MinSumRadiusOp d → Prop
  | .definingSet Q => Q ⊆ P
  | .staticRadius S => S ⊆ P
  | _ => True

/-- State invariant `StateSubset P s`: both dynamic MEB structures hold subsets of `P`. -/
def StateSubset (P : Finset (Point d)) (s : MEBState d) : Prop :=
  s.1 ⊆ P ∧ s.2 ⊆ P

/-- Every step in a history preserves `StateSubset P` and respects `OpSubset P`. -/
def HistoryBounded (P : Finset (Point d)) :
    MEBState d → List (MinSumRadiusOp d) → Prop
  | _, [] => True
  | s, o :: os =>
    StateSubset P s ∧ OpSubset P o ∧ HistoryBounded P (minSumRadiusStep s o).1 os

/-- Number of operations of kind `k` in a history `os`. -/
def countKind (k : OpKind) (os : List (MinSumRadiusOp d)) : ℕ :=
  os.countP fun o ↦ decide (opKind o = k)

/-- `countKind` distributes over list append. -/
theorem countKind_append (k : OpKind) (xs ys : List (MinSumRadiusOp d)) :
    countKind k (xs ++ ys) = countKind k xs + countKind k ys :=
  List.countP_append

/-- `countKind` on an empty history is `0`. -/
theorem countKind_nil (k : OpKind) : countKind k ([] : List (MinSumRadiusOp d)) = 0 := by rfl

/-- `countKind` on a cons increments iff `opKind o = k`. -/
theorem countKind_cons (k : OpKind) (o : MinSumRadiusOp d) (os : List (MinSumRadiusOp d)) :
    countKind k (o :: os) = (if opKind o = k then 1 else 0) + countKind k os := by
  simp only [countKind, List.countP_cons]
  by_cases h : opKind o = k
  · simp [h]; omega
  · simp [h]

/-- Monotonicity of `StateSubset` in the ambient set `P`. -/
theorem stateSubset_mono {S P : Finset (Point d)} (hSP : S ⊆ P) {s : MEBState d}
    (hs : StateSubset S s) : StateSubset P s :=
  ⟨hs.1.trans hSP, hs.2.trans hSP⟩

/-- Characterization of `StateSubset P s`. -/
theorem stateSubset_iff {P : Finset (Point d)} {s : MEBState d} :
    StateSubset P s ↔ s.1 ⊆ P ∧ s.2 ⊆ P := Iff.rfl

/-- The empty state `(∅, ∅)` satisfies `StateSubset P`. -/
theorem stateSubset_empty (P : Finset (Point d)) : StateSubset P (∅, ∅) :=
  ⟨Finset.empty_subset P, Finset.empty_subset P⟩

/-- Clearing the left dynamic MEB preserves `StateSubset P`. -/
theorem stateSubset_clearLeft {P : Finset (Point d)} {s : MEBState d} (hs : StateSubset P s) :
    StateSubset P (∅, s.2) :=
  ⟨Finset.empty_subset P, hs.2⟩

/-- `OpSubset P (.definingSet Q)` holds iff `Q ⊆ P`. -/
theorem opSubset_definingSet_iff {P Q : Finset (Point d)} :
    OpSubset P (.definingSet Q) ↔ Q ⊆ P := Iff.rfl

/-- `OpSubset P (.staticRadius S)` holds iff `S ⊆ P`. -/
theorem opSubset_staticRadius_iff {P S : Finset (Point d)} :
    OpSubset P (.staticRadius S) ↔ S ⊆ P := Iff.rfl

/-- `OpSubset P .clearLeft` always holds. -/
theorem opSubset_clearLeft (P : Finset (Point d)) : OpSubset P .clearLeft := trivial

/-- `OpSubset P .clearRight` always holds. -/
theorem opSubset_clearRight (P : Finset (Point d)) : OpSubset P .clearRight := trivial

/-- The empty history is bounded at any state. -/
theorem historyBounded_nil (P : Finset (Point d)) (s : MEBState d) :
    HistoryBounded P s [] := trivial

/-- Step characterization of `HistoryBounded P s (o :: os)`. -/
theorem historyBounded_cons_iff {P : Finset (Point d)} {s : MEBState d}
    {o : MinSumRadiusOp d} {os : List (MinSumRadiusOp d)} :
    HistoryBounded P s (o :: os) ↔
      StateSubset P s ∧ OpSubset P o ∧ HistoryBounded P (minSumRadiusStep s o).1 os := Iff.rfl

/-- Monotonicity of `OpSubset` in the ambient set `P`. -/
theorem opSubset_mono {S P : Finset (Point d)} (hSP : S ⊆ P) {o : MinSumRadiusOp d}
    (ho : OpSubset S o) : OpSubset P o := by
  cases o with
  | definingSet Q => exact ho.trans hSP
  | staticRadius Q => exact ho.trans hSP
  | _ => trivial

/-- Monotonicity of `HistoryBounded` in the ambient set `P`. -/
theorem historyBounded_mono {S P : Finset (Point d)} (hSP : S ⊆ P) {s : MEBState d}
    {os : List (MinSumRadiusOp d)} (hb : HistoryBounded S s os) : HistoryBounded P s os := by
  induction os generalizing s with
  | nil => trivial
  | cons o os ih =>
    rcases hb with ⟨hs, ho, hrest⟩
    exact ⟨stateSubset_mono hSP hs, opSubset_mono hSP ho, ih hrest⟩

/-- `HistoryBounded` distributes over list append along deterministic transitions. -/
theorem historyBounded_append {P : Finset (Point d)} {s : MEBState d}
    {xs ys : List (MinSumRadiusOp d)}
    (hx : HistoryBounded P s xs)
    (hy : HistoryBounded P ((minSumRadiusSpec d).run s xs).1 ys) :
    HistoryBounded P s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => simpa using hy
  | cons o os ih =>
    rcases hx with ⟨hs, ho, hrest⟩
    exact ⟨hs, ho, ih hrest (by simpa [StateTransitionSpec.run_cons] using hy)⟩

/-- Helper: `totalCost` along a bounded history is at most the weighted sum of `countKind`s. -/
theorem totalCost_le_of_historyBounded {P : Finset (Point d)}
    (charge : MEBState d → MinSumRadiusOp d → ℕ)
    {cStat cDyn cQ : ℕ}
    (hStat : ∀ s Q, StateSubset P s → Q ⊆ P →
      charge s (.definingSet Q) ≤ cStat ∧ charge s (.staticRadius Q) ≤ cStat)
    (hDyn : ∀ s p, StateSubset P s →
      charge s (.insertLeft p) ≤ cDyn ∧ charge s (.insertRight p) ≤ cDyn ∧
      charge s (.deleteRight p) ≤ cDyn)
    (hQ : ∀ s o, StateSubset P s → opKind o = .query → charge s o ≤ cQ)
    {s : MEBState d} {os : List (MinSumRadiusOp d)}
    (hb : HistoryBounded P s os) :
    (minSumRadiusSpec d).totalCost charge s os ≤
      countKind .staticMEB os * cStat +
      countKind .dynamicUpdate os * cDyn +
      countKind .query os * cQ := by
  induction os generalizing s with
  | nil => simp [countKind]
  | cons o os ih =>
    rcases hb with ⟨hs, ho, hrest⟩
    have hrec := ih hrest
    rw [StateTransitionSpec.totalCost_cons, countKind_cons, countKind_cons, countKind_cons]
    have hstep : charge s o ≤
        (if opKind o = .staticMEB then 1 else 0) * cStat +
        (if opKind o = .dynamicUpdate then 1 else 0) * cDyn +
        (if opKind o = .query then 1 else 0) * cQ := by
      cases o with
      | definingSet Q => simpa [opKind] using (hStat s Q hs ho).1
      | staticRadius S => simpa [opKind] using (hStat s S hs ho).2
      | insertLeft p => simpa [opKind] using (hDyn s p hs).1
      | insertRight p => simpa [opKind] using (hDyn s p hs).2.1
      | deleteRight p => simpa [opKind] using (hDyn s p hs).2.2
      | clearLeft => simpa [opKind] using hQ s .clearLeft hs rfl
      | clearRight => simpa [opKind] using hQ s .clearRight hs rfl
      | radiusLeft => simpa [opKind] using hQ s .radiusLeft hs rfl
      | radiusRight => simpa [opKind] using hQ s .radiusRight hs rfl
      | compareProj v a b => simpa [opKind] using hQ s (.compareProj v a b) hs rfl
    have hmul1 : ((if opKind o = .staticMEB then 1 else 0) + countKind .staticMEB os) * cStat =
        (if opKind o = .staticMEB then 1 else 0) * cStat + countKind .staticMEB os * cStat :=
      Nat.add_mul _ _ _
    have hmul2 : ((if opKind o = .dynamicUpdate then 1 else 0) + countKind .dynamicUpdate os) *
        cDyn = (if opKind o = .dynamicUpdate then 1 else 0) * cDyn +
        countKind .dynamicUpdate os * cDyn :=
      Nat.add_mul _ _ _
    have hmul3 : ((if opKind o = .query then 1 else 0) + countKind .query os) * cQ =
        (if opKind o = .query then 1 else 0) * cQ + countKind .query os * cQ :=
      Nat.add_mul _ _ _
    have hstep_eq : ((minSumRadiusSpec d).stepFn s o).1 = (minSumRadiusStep s o).1 := rfl
    rw [hstep_eq]
    omega

/-- Invoke a single operation of `minSumRadiusSpec d` in an adaptive client. -/
noncomputable abbrev msrCall (o : MinSumRadiusOp d) : (minSumRadiusSpec d).Client o.Result :=
  (minSumRadiusSpec d).call o

/-- Typed client call to `.definingSet P`. -/
noncomputable def msrDefiningSet (P : Finset (Point d)) :
    (minSumRadiusSpec d).Client (List (Point d)) :=
  msrCall (.definingSet P)

/-- Typed client call to `.staticRadius S`. -/
noncomputable def msrStaticRadius (S : Finset (Point d)) :
    (minSumRadiusSpec d).Client ℝ :=
  msrCall (.staticRadius S)

/-- Typed client call to `.clearLeft`. -/
noncomputable def msrClearLeft : (minSumRadiusSpec d).Client Unit :=
  msrCall .clearLeft

/-- Typed client call to `.clearRight`. -/
noncomputable def msrClearRight : (minSumRadiusSpec d).Client Unit :=
  msrCall .clearRight

/-- Monadic bind execution equation for `msrDefiningSet P`. -/
theorem runClient_msrDefiningSet_bind {α : Type} (s : MEBState d) (P : Finset (Point d))
    (k : List (Point d) → (minSumRadiusSpec d).Client α) :
    (minSumRadiusSpec d).runClient s (msrDefiningSet P >>= k) =
      let r := (minSumRadiusSpec d).runClient s (k (chooseDefiningList P))
      (r.1, r.2.1, .definingSet P :: r.2.2) := by rfl

/-- Monadic bind execution equation for `msrStaticRadius S`. -/
theorem runClient_msrStaticRadius_bind {α : Type} (s : MEBState d) (S : Finset (Point d))
    (k : ℝ → (minSumRadiusSpec d).Client α) :
    (minSumRadiusSpec d).runClient s (msrStaticRadius S >>= k) =
      let r := (minSumRadiusSpec d).runClient s (k (mebRadius S))
      (r.1, r.2.1, .staticRadius S :: r.2.2) := by rfl

/-- Monadic bind execution equation for `msrClearLeft`. -/
theorem runClient_msrClearLeft_bind {α : Type} (s : MEBState d)
    (k : Unit → (minSumRadiusSpec d).Client α) :
    (minSumRadiusSpec d).runClient s (msrClearLeft >>= k) =
      let r := (minSumRadiusSpec d).runClient (∅, s.2) (k ())
      (r.1, r.2.1, .clearLeft :: r.2.2) := by rfl

/-- Monadic bind execution equation for `msrClearRight`. -/
theorem runClient_msrClearRight_bind {α : Type} (s : MEBState d)
    (k : Unit → (minSumRadiusSpec d).Client α) :
    (minSumRadiusSpec d).runClient s (msrClearRight >>= k) =
      let r := (minSumRadiusSpec d).runClient (s.1, ∅) (k ())
      (r.1, r.2.1, .clearRight :: r.2.2) := by rfl

end Spec

section SortingAndSweep

variable {d : ℕ}

/-- Projection comparison oracle along direction `v : Point d` for `Cslib.Query.LEQuery`. -/
noncomputable def projOracle (v : Point d) : {ι : Type} → LEQuery (Point d) ι → ι :=
  LEQuery.oracleOf fun a b ↦ @decide (⟪a, v⟫ ≤ ⟪b, v⟫) (Classical.propDecidable _)

/-- Evaluation of `projOracle v` on a comparison query `.le a b`. -/
theorem projOracle_le (v a b : Point d) :
    projOracle v (.le a b) = @decide (⟪a, v⟫ ≤ ⟪b, v⟫) (Classical.propDecidable _) := by rfl

/-- Lift a `Cslib.FreeM (LEQuery (Point d))` comparison program (such as `Cslib.Query.mergeSort`)
into `(minSumRadiusSpec d).Client`, replacing each `.le a b` query with `.compareProj v a b`. -/
def liftProjSort (v : Point d) {α : Type} :
    Cslib.FreeM (LEQuery (Point d)) α → (minSumRadiusSpec d).Client α
  | .pure a => .pure a
  | .liftBind (.le a b) k =>
    .liftBind (.compareProj v a b) fun r ↦ liftProjSort v (k r)

/-- Executing `liftProjSort v p` evaluates `p` under `projOracle v`, leaves the MEB state
unchanged, issues only `.query` operations, and emits exactly `p.countQueries (projOracle v)`
operations. -/
theorem runClient_liftProjSort (v : Point d) {α : Type}
    (p : Cslib.FreeM (LEQuery (Point d)) α) (s : MEBState d) :
    (minSumRadiusSpec d).clientResult s (liftProjSort v p) = p.eval (projOracle v) ∧
    (minSumRadiusSpec d).clientState s (liftProjSort v p) = s ∧
    countKind .staticMEB ((minSumRadiusSpec d).clientHistory s (liftProjSort v p)) = 0 ∧
    countKind .dynamicUpdate ((minSumRadiusSpec d).clientHistory s (liftProjSort v p)) = 0 ∧
    countKind .query ((minSumRadiusSpec d).clientHistory s (liftProjSort v p)) =
      p.countQueries (projOracle v) ∧
    (∀ P : Finset (Point d), StateSubset P s →
      HistoryBounded P s ((minSumRadiusSpec d).clientHistory s (liftProjSort v p))) := by
  induction p with
  | pure a =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ trivial⟩
  | lift_bind q k ih =>
    cases q with
    | le a b =>
      have hlb : (FreeM.lift (LEQuery.le a b)).bind k = FreeM.liftBind (LEQuery.le a b) k := rfl
      rw [hlb]
      let r : Bool := @decide (⟪a, v⟫ ≤ ⟪b, v⟫) (Classical.propDecidable _)
      have hr : projOracle v (.le a b) = r := rfl
      have hih := ih r
      have hrun : (minSumRadiusSpec d).runClient s (liftProjSort v (.liftBind (.le a b) k)) =
          ((minSumRadiusSpec d).clientResult s (liftProjSort v (k r)),
           (minSumRadiusSpec d).clientState s (liftProjSort v (k r)),
           .compareProj v a b :: (minSumRadiusSpec d).clientHistory s (liftProjSort v (k r))) :=
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [StateTransitionSpec.clientResult, hrun]
        exact hih.1
      · rw [StateTransitionSpec.clientState, hrun]
        exact hih.2.1
      · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons]
        simpa [opKind] using hih.2.2.1
      · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons]
        simpa [opKind] using hih.2.2.2.1
      · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons]
        change (if opKind (.compareProj v a b) = .query then 1 else 0) + _ =
          1 + (k r).countQueries (projOracle v)
        simp only [opKind, ↓reduceIte]
        have := hih.2.2.2.2.1
        omega
      · intro P hs
        rw [StateTransitionSpec.clientHistory, hrun]
        exact ⟨hs, trivial, hih.2.2.2.2.2 P hs⟩

/-- **Sorted-sweep prefix realization (no general-position assumption)**:
if `xs` is a duplicate-free list with `xs.toFinset = P`, sorted in nondecreasing order of
`⟪·, v⟫`, and `A, B` partition `P` with `⟪a, v⟫ < ⟪b, v⟫` for all `a ∈ A, b ∈ B`, then
`A = (xs.take A.card).toFinset` and `B = (xs.drop A.card).toFinset`. -/
theorem exists_prefix_eq_of_strict_sep {P A B : Finset (Point d)} {v : Point d}
    {xs : List (Point d)} (hnodup : xs.Nodup) (hset : xs.toFinset = P)
    (hsorted : xs.Pairwise fun a b ↦ ⟪a, v⟫ ≤ ⟪b, v⟫)
    (hcov : A ∪ B = P) (hdisj : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ⟪a, v⟫ < ⟪b, v⟫) :
    ∃ k ≤ xs.length, (xs.take k).toFinset = A ∧ (xs.drop k).toFinset = B := by
  have hA_sub : A ⊆ P := by rw [← hcov]; exact Finset.subset_union_left
  have hk_le : A.card ≤ xs.length := by
    calc A.card ≤ P.card := Finset.card_le_card hA_sub
      _ = xs.toFinset.card := by rw [hset]
      _ = xs.length := List.toFinset_card_of_nodup hnodup
  -- Any index preceding an element of `A` also belongs to `A`.
  have hdown : ∀ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length),
      i < j → xs[j] ∈ A → xs[i] ∈ A := by
    intro i j hi hj hij hxjA
    have hxiP : xs[i] ∈ P := by rw [← hset, List.mem_toFinset]; exact List.getElem_mem hi
    rw [← hcov, Finset.mem_union] at hxiP
    rcases hxiP with hxiA | hxiB
    · exact hxiA
    · have hle : ⟪xs[i], v⟫ ≤ ⟪xs[j], v⟫ :=
        List.pairwise_iff_getElem.mp hsorted i j hi hj hij
      exact absurd (hsep xs[j] hxjA xs[i] hxiB) (not_lt_of_ge hle)
  have htake_sub : (xs.take A.card).toFinset ⊆ A := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have hi_lt : i < A.card := by
      have : (xs.take A.card).length = A.card := List.length_take_of_le hk_le
      omega
    have hi_xs : i < xs.length := lt_of_lt_of_le hi_lt hk_le
    rw [List.getElem_take]
    by_contra hnotA
    have hsub_take_i : A ⊆ (xs.take i).toFinset := by
      intro y hyA
      have hy_xs : y ∈ xs := by rw [← List.mem_toFinset, hset]; exact hA_sub hyA
      rcases List.getElem_of_mem hy_xs with ⟨j, hj, rfl⟩
      have hji : j < i := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hij
        · exact hnotA hyA
        · exact hnotA (hdown i j hi_xs hj hij hyA)
      rw [List.mem_toFinset]
      have htake_eq : (xs.take i)[j]'(by rw [List.length_take_of_le (le_of_lt hi_xs)]; exact hji) =
          xs[j] := List.getElem_take
      rw [← htake_eq]
      exact List.getElem_mem _
    have hcard_le : A.card ≤ i := by
      calc A.card ≤ (xs.take i).toFinset.card := Finset.card_le_card hsub_take_i
        _ ≤ (xs.take i).length := List.toFinset_card_le _
        _ = i := List.length_take_of_le (le_of_lt hi_xs)
    omega
  have htake_card : (xs.take A.card).toFinset.card = A.card := by
    rw [List.toFinset_card_of_nodup (hnodup.sublist (List.take_sublist _ _)),
      List.length_take_of_le hk_le]
  have htake_eq : (xs.take A.card).toFinset = A :=
    Finset.eq_of_subset_of_card_le htake_sub (le_of_eq htake_card.symm)
  have hdrop_eq : (xs.drop A.card).toFinset = B := by
    have hunion : (xs.take A.card).toFinset ∪ (xs.drop A.card).toFinset = P := by
      rw [← List.toFinset_append, List.take_append_drop, hset]
    have hdisj_td : Disjoint (xs.take A.card).toFinset (xs.drop A.card).toFinset := by
      have hnd_app : (xs.take A.card ++ xs.drop A.card).Nodup := by
        rwa [List.take_append_drop]
      rw [Finset.disjoint_left]
      intro x hxt hxd
      rw [List.mem_toFinset] at hxt hxd
      exact (List.nodup_append.mp hnd_app).2.2 x hxt x hxd rfl
    ext x
    constructor
    · intro hx
      have hxP : x ∈ P := hunion ▸ Finset.mem_union_right _ hx
      rw [← hcov, Finset.mem_union] at hxP
      refine hxP.resolve_left fun hxA ↦ ?_
      rw [← htake_eq] at hxA
      exact Finset.disjoint_left.mp hdisj_td hxA hx
    · intro hxB
      have hxP : x ∈ P := hcov ▸ Finset.mem_union_right _ hxB
      rw [← hunion, Finset.mem_union, htake_eq] at hxP
      exact hxP.resolve_left fun hxA ↦ Finset.disjoint_left.mp hdisj hxA hxB
  exact ⟨A.card, hk_le, htake_eq, hdrop_eq⟩

end SortingAndSweep

section Algorithm1

variable {d : ℕ}

/-- Insert every point of `xs` into the right dynamic MEB structure. -/
noncomputable def insertAllRight : List (Point d) → (minSumRadiusSpec d).Client Unit
  | [] => pure ()
  | p :: ps => do
    msrCall (.insertRight p)
    insertAllRight ps

private theorem runClient_insertAllRight (xs : List (Point d)) (s : MEBState d) :
    (minSumRadiusSpec d).clientState s (insertAllRight xs) = (s.1, s.2 ∪ xs.toFinset) ∧
    countKind .staticMEB ((minSumRadiusSpec d).clientHistory s (insertAllRight xs)) = 0 ∧
    countKind .dynamicUpdate ((minSumRadiusSpec d).clientHistory s (insertAllRight xs)) =
      xs.length ∧
    countKind .query ((minSumRadiusSpec d).clientHistory s (insertAllRight xs)) = 0 ∧
    (∀ P : Finset (Point d), StateSubset P s → (∀ x ∈ xs, x ∈ P) →
      HistoryBounded P s ((minSumRadiusSpec d).clientHistory s (insertAllRight xs))) := by
  induction xs generalizing s with
  | nil =>
    refine ⟨?_, rfl, rfl, rfl, fun _ _ _ ↦ trivial⟩
    change s = (s.1, s.2 ∪ ∅)
    ext <;> simp
  | cons p ps ih =>
    have hrun : (minSumRadiusSpec d).runClient s (insertAllRight (p :: ps)) =
        ((minSumRadiusSpec d).clientResult (s.1, insert p s.2) (insertAllRight ps),
         (minSumRadiusSpec d).clientState (s.1, insert p s.2) (insertAllRight ps),
         .insertRight p ::
           (minSumRadiusSpec d).clientHistory (s.1, insert p s.2) (insertAllRight ps)) := rfl
    have hih := ih (s.1, insert p s.2)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [StateTransitionSpec.clientState, hrun, hih.1]
      ext x <;> simp [Finset.mem_insert, Finset.mem_union]
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons]
      simpa [opKind] using hih.2.1
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons]
      simp only [opKind, ↓reduceIte, List.length_cons]
      have := hih.2.2.1
      omega
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons]
      simpa [opKind] using hih.2.2.2.1
    · intro P hs hsub
      rw [StateTransitionSpec.clientHistory, hrun]
      refine ⟨hs, trivial, hih.2.2.2.2 P ?_ (fun x hx ↦ hsub x (List.mem_cons_of_mem p hx))⟩
      exact ⟨hs.1, Finset.insert_subset (hsub p List.mem_cons_self) hs.2⟩

/-- Sweep through the remaining points `rem`, moving one point at a time from `B` to `A` via
`insertLeft` / `deleteRight`, querying both dynamic MEB radii, and keeping the minimum-cost
2-clustering seen so far. -/
noncomputable def sweepTwoLoop :
    List (Point d) → Finset (Point d) → Finset (Point d) →
    (Fin 2 → Finset (Point d)) × ℝ →
    (minSumRadiusSpec d).Client ((Fin 2 → Finset (Point d)) × ℝ)
  | [], _, _, best => .pure best
  | p :: ps, curA, curB, best => do
    msrCall (.insertLeft p)
    msrCall (.deleteRight p)
    let rA : ℝ ← msrCall .radiusLeft
    let rB : ℝ ← msrCall .radiusRight
    let nextA := insert p curA
    let nextB := curB.erase p
    let best' :=
      if @decide (rA + rB < best.2) (Classical.propDecidable _) then
        (pairClustering nextA nextB, rA + rB)
      else best
    sweepTwoLoop ps nextA nextB best'

private theorem runClient_sweepTwoLoop (P : Finset (Point d))
    (rem : List (Point d)) (curA curB : Finset (Point d))
    (best : (Fin 2 → Finset (Point d)) × ℝ)
    (hnd : rem.Nodup) (hdisj : Disjoint curA curB) (hcurB : curB = rem.toFinset)
    (hcov : curA ∪ curB = P)
    (hbest_valid : IsClustering P best.1) (hbest_cost : best.2 = clusteringCost best.1) :
    let res := (minSumRadiusSpec d).clientResult (curA, curB) (sweepTwoLoop rem curA curB best)
    let hist := (minSumRadiusSpec d).clientHistory (curA, curB) (sweepTwoLoop rem curA curB best)
    IsClustering P res.1 ∧
    res.2 = clusteringCost res.1 ∧
    res.2 ≤ best.2 ∧
    (∀ k, 1 ≤ k → k ≤ rem.length →
      res.2 ≤ mebRadius (curA ∪ (rem.take k).toFinset) + mebRadius (rem.drop k).toFinset) ∧
    countKind .staticMEB hist = 0 ∧
    countKind .dynamicUpdate hist = 2 * rem.length ∧
    countKind .query hist = 2 * rem.length ∧
    HistoryBounded P (curA, curB) hist := by
  induction rem generalizing curA curB best with
  | nil =>
    refine ⟨hbest_valid, hbest_cost, le_rfl, fun k h1 h0 ↦ by simp at h0; omega,
      rfl, rfl, rfl, trivial⟩
  | cons p ps ih =>
    rcases List.nodup_cons.mp hnd with ⟨hp_not_ps, hps_nd⟩
    have hpB : p ∈ curB := by rw [hcurB]; simp
    have hp_notA : p ∉ curA := Finset.disjoint_right.mp hdisj hpB
    let nextA := insert p curA
    let nextB := curB.erase p
    have hnextB_eq : nextB = ps.toFinset := by
      ext x
      simp only [nextB, Finset.mem_erase, hcurB, List.toFinset_cons, Finset.mem_insert]
      constructor
      · rintro ⟨hne, rfl | hx⟩
        · exact absurd rfl hne
        · exact hx
      · intro hx
        exact ⟨fun h ↦ hp_not_ps (h ▸ List.mem_toFinset.mp hx), Or.inr hx⟩
    have hnext_disj : Disjoint nextA nextB := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [nextA, Finset.mem_insert] at hxA
      simp only [nextB, Finset.mem_erase] at hxB
      rcases hxA with rfl | hxA'
      · exact hxB.1 rfl
      · exact Finset.disjoint_left.mp hdisj hxA' hxB.2
    have hnext_cov : nextA ∪ nextB = P := by
      rw [← hcov]
      ext x
      simp only [nextA, nextB, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hxp : x = p
      · subst hxp; simp [hpB]
      · simp [hxp]
    let rA := mebRadius nextA
    let rB := mebRadius nextB
    let best' : (Fin 2 → Finset (Point d)) × ℝ :=
      if @decide (rA + rB < best.2) (Classical.propDecidable _) then
        (pairClustering nextA nextB, rA + rB)
      else best
    have hbest'_valid : IsClustering P best'.1 := by
      dsimp only [best']
      split_ifs
      · exact isClustering_pairClustering_iff.mpr ⟨hnext_cov, hnext_disj⟩
      · exact hbest_valid
    have hbest'_cost : best'.2 = clusteringCost best'.1 := by
      dsimp only [best']
      split_ifs
      · rw [clusteringCost_pairClustering]
      · exact hbest_cost
    have hbest'_le_best : best'.2 ≤ best.2 := by
      dsimp only [best']
      split_ifs with hlt
      · exact le_of_lt (of_decide_eq_true hlt)
      · exact le_rfl
    have hbest'_le_cur : best'.2 ≤ rA + rB := by
      dsimp only [best']
      split_ifs with hlt
      · exact le_rfl
      · have hnot : ¬ (rA + rB < best.2) := of_decide_eq_false (Bool.eq_false_iff.mpr hlt)
        exact le_of_not_gt hnot
    have hrun : (minSumRadiusSpec d).runClient (curA, curB)
        (sweepTwoLoop (p :: ps) curA curB best) =
        ((minSumRadiusSpec d).clientResult (nextA, nextB) (sweepTwoLoop ps nextA nextB best'),
         (minSumRadiusSpec d).clientState (nextA, nextB) (sweepTwoLoop ps nextA nextB best'),
         .insertLeft p :: .deleteRight p :: .radiusLeft :: .radiusRight ::
           (minSumRadiusSpec d).clientHistory (nextA, nextB) (sweepTwoLoop ps nextA nextB best')) :=
      rfl
    have hih := ih nextA nextB best' hps_nd hnext_disj hnextB_eq hnext_cov hbest'_valid hbest'_cost
    dsimp only at hih
    have hcur_sub : StateSubset P (curA, curB) := by
      rw [← hcov]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
    have hmid_sub : StateSubset P (nextA, curB) :=
      ⟨Finset.insert_subset (hcov ▸ Finset.mem_union_right _ hpB) hcur_sub.1, hcur_sub.2⟩
    have hnext_sub : StateSubset P (nextA, nextB) :=
      ⟨hmid_sub.1, (Finset.erase_subset p curB).trans hcur_sub.2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [StateTransitionSpec.clientResult, hrun]; exact hih.1
    · rw [StateTransitionSpec.clientResult, hrun]; exact hih.2.1
    · rw [StateTransitionSpec.clientResult, hrun]; exact hih.2.2.1.trans hbest'_le_best
    · intro k hk1 hkle
      rw [StateTransitionSpec.clientResult, hrun]
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          have hA_eq : curA ∪ ((p :: ps).take 1).toFinset = nextA := by
            simp [nextA]
          have hB_eq : ((p :: ps).drop 1).toFinset = nextB := by
            simpa using hnextB_eq.symm
          rw [hA_eq, hB_eq]
          exact hih.2.2.1.trans hbest'_le_cur
        | succ m =>
          have hrec := hih.2.2.2.1 (m + 1) (by omega) (by simp at hkle; omega)
          have hA_eq : curA ∪ ((p :: ps).take (m + 2)).toFinset =
              nextA ∪ (ps.take (m + 1)).toFinset := by
            ext x
            simp [nextA, Finset.mem_union, Finset.mem_insert]
          have hB_eq : ((p :: ps).drop (m + 2)).toFinset = (ps.drop (m + 1)).toFinset := by
            simp
          rw [hA_eq, hB_eq]
          exact hrec
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_cons, countKind_cons,
        countKind_cons]
      simpa [opKind] using hih.2.2.2.2.1
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_cons, countKind_cons,
        countKind_cons]
      simp only [opKind, ↓reduceIte, reduceCtorEq, List.length_cons]
      have := hih.2.2.2.2.2.1
      omega
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_cons, countKind_cons,
        countKind_cons]
      simp only [opKind, ↓reduceIte, reduceCtorEq, List.length_cons]
      have := hih.2.2.2.2.2.2.1
      omega
    · rw [StateTransitionSpec.clientHistory, hrun]
      exact ⟨hcur_sub, trivial, hmid_sub, trivial, hnext_sub, trivial, hnext_sub, trivial,
        hih.2.2.2.2.2.2.2⟩

/-- One outer iteration of Algorithm 1 for a single defining point `q`, sorting `pts` along
`v = c - q`, loading `B ← P`, and sweeping all cuts orthogonal to `d(q)`. -/
noncomputable def sweepTwoDirection (pts : List (Point d)) (c q : Point d)
    (best : (Fin 2 → Finset (Point d)) × ℝ) :
    (minSumRadiusSpec d).Client ((Fin 2 → Finset (Point d)) × ℝ) := do
  let sorted ← liftProjSort (c - q) (Cslib.Query.mergeSort pts)
  msrCall .clearLeft
  msrCall .clearRight
  insertAllRight sorted
  sweepTwoLoop sorted ∅ sorted.toFinset best

private theorem runClient_sweepTwoDirection (P : Finset (Point d)) (pts : List (Point d))
    (hnd : pts.Nodup) (hset : pts.toFinset = P) (c q : Point d)
    (best : (Fin 2 → Finset (Point d)) × ℝ)
    (hbest_valid : IsClustering P best.1) (hbest_cost : best.2 = clusteringCost best.1)
    (s : MEBState d) (hs : StateSubset P s) :
    let res := (minSumRadiusSpec d).clientResult s (sweepTwoDirection pts c q best)
    let hist := (minSumRadiusSpec d).clientHistory s (sweepTwoDirection pts c q best)
    let s' := (minSumRadiusSpec d).clientState s (sweepTwoDirection pts c q best)
    IsClustering P res.1 ∧
    res.2 = clusteringCost res.1 ∧
    res.2 ≤ best.2 ∧
    (∀ A B : Finset (Point d), A ∪ B = P → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, ⟪a, c - q⟫ < ⟪b, c - q⟫) →
      A.Nonempty → res.2 ≤ mebRadius A + mebRadius B) ∧
    StateSubset P s' ∧
    countKind .staticMEB hist = 0 ∧
    countKind .dynamicUpdate hist = 3 * P.card ∧
    countKind .query hist ≤ P.card * Nat.clog 2 P.card + 2 * P.card + 2 ∧
    HistoryBounded P s hist := by
  let pSort := liftProjSort (c - q) (Cslib.Query.mergeSort pts)
  have hSort := runClient_liftProjSort (c - q) (Cslib.Query.mergeSort pts) s
  set sorted := (Cslib.Query.mergeSort pts).eval (projOracle (c - q))
  have hperm : sorted.Perm pts := Cslib.Query.mergeSort_perm (projOracle (c - q)) pts
  have hsorted_nd : sorted.Nodup := hperm.nodup_iff.mpr hnd
  have hsorted_set : sorted.toFinset = P := by
    rw [← hset]; ext x; simp [List.mem_toFinset, hperm.mem_iff]
  have hsorted_len : sorted.length = P.card := by
    rw [← List.toFinset_card_of_nodup hsorted_nd, hsorted_set]
  have hsorted_pw : sorted.Pairwise fun a b ↦ ⟪a, c - q⟫ ≤ ⟪b, c - q⟫ := by
    let : DecidableRel (fun a b : Point d ↦ ⟪a, c - q⟫ ≤ ⟪b, c - q⟫) :=
      fun _ _ ↦ Classical.propDecidable _
    let : Std.Total (fun a b : Point d ↦ ⟪a, c - q⟫ ≤ ⟪b, c - q⟫) :=
      ⟨fun a b ↦ le_total _ _⟩
    let : IsTrans (Point d) (fun a b ↦ ⟪a, c - q⟫ ≤ ⟪b, c - q⟫) :=
      ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
    exact Cslib.Query.mergeSort_sorted (fun a b ↦ ⟪a, c - q⟫ ≤ ⟪b, c - q⟫)
      (projOracle (c - q)) (fun _ _ ↦ rfl) pts
  have hcmp_le : (Cslib.Query.mergeSort pts).countQueries (projOracle (c - q)) ≤
      P.card * Nat.clog 2 P.card := by
    have h1 := Cslib.Query.mergeSort_countQueries_le (projOracle (c - q)) pts
    have hlen : pts.length = P.card := by rw [← List.toFinset_card_of_nodup hnd, hset]
    rwa [hlen] at h1
  -- Analyze the remainder after sorting
  let afterSort : (minSumRadiusSpec d).Client ((Fin 2 → Finset (Point d)) × ℝ) := do
    msrCall .clearLeft
    msrCall .clearRight
    insertAllRight sorted
    sweepTwoLoop sorted ∅ sorted.toFinset best
  have hIns := runClient_insertAllRight sorted (∅, ∅)
  have hIns_state : (minSumRadiusSpec d).clientState (∅, ∅) (insertAllRight sorted) =
      (∅, sorted.toFinset) := by
    simpa using hIns.1
  have hSw := runClient_sweepTwoLoop P sorted ∅ sorted.toFinset best hsorted_nd
    (Finset.disjoint_empty_left _) rfl (by simpa using hsorted_set) hbest_valid hbest_cost
  dsimp only at hSw
  -- Combine `clearLeft; clearRight; insertAllRight sorted; sweepTwoLoop ...`
  have hafter :
      (minSumRadiusSpec d).runClient s afterSort =
        ((minSumRadiusSpec d).clientResult (∅, sorted.toFinset)
            (sweepTwoLoop sorted ∅ sorted.toFinset best),
         (minSumRadiusSpec d).clientState (∅, sorted.toFinset)
            (sweepTwoLoop sorted ∅ sorted.toFinset best),
         .clearLeft :: .clearRight ::
           ((minSumRadiusSpec d).clientHistory (∅, ∅) (insertAllRight sorted) ++
            (minSumRadiusSpec d).clientHistory (∅, sorted.toFinset)
              (sweepTwoLoop sorted ∅ sorted.toFinset best))) := by
    change (minSumRadiusSpec d).runClient s
        (.liftBind .clearLeft fun _ ↦ .liftBind .clearRight fun _ ↦
          (insertAllRight sorted).bind fun _ ↦ sweepTwoLoop sorted ∅ sorted.toFinset best) = _
    simp only [StateTransitionSpec.runClient_liftBind, minSumRadiusStep,
      StateTransitionSpec.runClient_bind, hIns_state]
  have hfull : (minSumRadiusSpec d).runClient s (sweepTwoDirection pts c q best) =
      ((minSumRadiusSpec d).clientResult (∅, sorted.toFinset)
          (sweepTwoLoop sorted ∅ sorted.toFinset best),
       (minSumRadiusSpec d).clientState (∅, sorted.toFinset)
          (sweepTwoLoop sorted ∅ sorted.toFinset best),
       (minSumRadiusSpec d).clientHistory s pSort ++
         (.clearLeft :: .clearRight ::
           ((minSumRadiusSpec d).clientHistory (∅, ∅) (insertAllRight sorted) ++
            (minSumRadiusSpec d).clientHistory (∅, sorted.toFinset)
              (sweepTwoLoop sorted ∅ sorted.toFinset best)))) := by
    have hsplit : (minSumRadiusSpec d).runClient s (sweepTwoDirection pts c q best) =
        ((minSumRadiusSpec d).clientResult ((minSumRadiusSpec d).clientState s pSort)
            (do
              msrCall .clearLeft
              msrCall .clearRight
              insertAllRight ((minSumRadiusSpec d).clientResult s pSort)
              sweepTwoLoop ((minSumRadiusSpec d).clientResult s pSort) ∅
                ((minSumRadiusSpec d).clientResult s pSort).toFinset best),
         (minSumRadiusSpec d).clientState ((minSumRadiusSpec d).clientState s pSort)
            (do
              msrCall .clearLeft
              msrCall .clearRight
              insertAllRight ((minSumRadiusSpec d).clientResult s pSort)
              sweepTwoLoop ((minSumRadiusSpec d).clientResult s pSort) ∅
                ((minSumRadiusSpec d).clientResult s pSort).toFinset best),
         (minSumRadiusSpec d).clientHistory s pSort ++
           (minSumRadiusSpec d).clientHistory ((minSumRadiusSpec d).clientState s pSort)
            (do
              msrCall .clearLeft
              msrCall .clearRight
              insertAllRight ((minSumRadiusSpec d).clientResult s pSort)
              sweepTwoLoop ((minSumRadiusSpec d).clientResult s pSort) ∅
                ((minSumRadiusSpec d).clientResult s pSort).toFinset best)) := by
      unfold sweepTwoDirection
      rw [← PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.runClient_bind]
    rw [hsplit]
    have hr1 : (minSumRadiusSpec d).clientResult s pSort = sorted := hSort.1
    have hs1 : (minSumRadiusSpec d).clientState s pSort = s := hSort.2.1
    rw [hr1, hs1]
    exact congrArg (fun x ↦ (x.1, x.2.1, (minSumRadiusSpec d).clientHistory s pSort ++ x.2.2))
      hafter
  -- Final state of `sweepTwoLoop` satisfies `StateSubset P`
  have hfinal_sub : StateSubset P
      ((minSumRadiusSpec d).clientState (∅, sorted.toFinset)
        (sweepTwoLoop sorted ∅ sorted.toFinset best)) := by
    have hgen : ∀ (rem : List (Point d)) (cA cB : Finset (Point d))
        (b : (Fin 2 → Finset (Point d)) × ℝ),
        cA ⊆ P → cB ⊆ P → (∀ x ∈ rem, x ∈ P) →
        StateSubset P ((minSumRadiusSpec d).clientState (cA, cB) (sweepTwoLoop rem cA cB b)) := by
      intro rem
      induction rem with
      | nil => intro cA cB _ hA hB _; exact ⟨hA, hB⟩
      | cons p ps ih =>
        intro cA cB b hA hB hrem
        exact ih (insert p cA) (cB.erase p) _
          (Finset.insert_subset (hrem p List.mem_cons_self) hA)
          ((Finset.erase_subset p cB).trans hB)
          (fun x hx ↦ hrem x (List.mem_cons_of_mem p hx))
    exact hgen sorted ∅ sorted.toFinset best (Finset.empty_subset P)
      (hsorted_set ▸ Finset.Subset.refl _)
      (fun x hx ↦ hsorted_set ▸ List.mem_toFinset.mpr hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [StateTransitionSpec.clientResult, hfull]; exact hSw.1
  · rw [StateTransitionSpec.clientResult, hfull]; exact hSw.2.1
  · rw [StateTransitionSpec.clientResult, hfull]; exact hSw.2.2.1
  · intro A B hcov hdisj hsep hAne
    rw [StateTransitionSpec.clientResult, hfull]
    rcases exists_prefix_eq_of_strict_sep hsorted_nd hsorted_set hsorted_pw hcov hdisj hsep with
      ⟨k, hkle, htake, hdrop⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.take_zero, List.toFinset_nil] at htake
      exact hAne.ne_empty htake.symm
    have hbound := hSw.2.2.2.1 k hk1 hkle
    simpa [htake, hdrop] using hbound
  · rw [StateTransitionSpec.clientState, hfull]; exact hfinal_sub
  · rw [StateTransitionSpec.clientHistory, hfull, countKind_append, countKind_cons, countKind_cons,
      countKind_append]
    have hs0 : countKind .staticMEB ((minSumRadiusSpec d).clientHistory s pSort) = 0 := hSort.2.2.1
    simp only [opKind, reduceCtorEq, ↓reduceIte, hs0, hIns.2.1, hSw.2.2.2.2.1]
  · rw [StateTransitionSpec.clientHistory, hfull, countKind_append, countKind_cons, countKind_cons,
      countKind_append]
    have hs0 : countKind .dynamicUpdate ((minSumRadiusSpec d).clientHistory s pSort) = 0 :=
      hSort.2.2.2.1
    simp only [opKind, reduceCtorEq, ↓reduceIte, hs0, hIns.2.2.1, hSw.2.2.2.2.2.1, hsorted_len]
    omega
  · rw [StateTransitionSpec.clientHistory, hfull, countKind_append, countKind_cons, countKind_cons,
      countKind_append]
    have hsq : countKind .query ((minSumRadiusSpec d).clientHistory s pSort) =
        (Cslib.Query.mergeSort pts).countQueries (projOracle (c - q)) := hSort.2.2.2.2.1
    simp only [opKind, ↓reduceIte, hsq, hIns.2.2.2.1, hSw.2.2.2.2.2.2.1, hsorted_len]
    omega
  · rw [StateTransitionSpec.clientHistory, hfull]
    refine historyBounded_append (hSort.2.2.2.2.2 P hs) ?_
    have hrun_sort : ((minSumRadiusSpec d).run s ((minSumRadiusSpec d).clientHistory s pSort)).1 =
        s :=
      (StateTransitionSpec.run_runClient (D := minSumRadiusSpec d) pSort s).trans hSort.2.1
    rw [hrun_sort]
    refine ⟨hs, trivial, ⟨Finset.empty_subset P, hs.2⟩, trivial, ?_⟩
    refine historyBounded_append
      (hIns.2.2.2.2 P ⟨Finset.empty_subset P, Finset.empty_subset P⟩
        (fun x hx ↦ hsorted_set ▸ List.mem_toFinset.mpr hx)) ?_
    have hrun_ins : ((minSumRadiusSpec d).run (∅, ∅)
        ((minSumRadiusSpec d).clientHistory (∅, ∅) (insertAllRight sorted))).1 =
        (∅, sorted.toFinset) :=
      (StateTransitionSpec.run_runClient (D := minSumRadiusSpec d)
        (insertAllRight sorted) (∅, ∅)).trans hIns_state
    change HistoryBounded P ((minSumRadiusSpec d).run (∅, ∅) _).1 _
    rw [hrun_ins]
    exact hSw.2.2.2.2.2.2.2

/-- Loop over the defining points `qs` for Algorithm 1. -/
noncomputable def sweepTwoAllDirs (pts : List (Point d)) (c : Point d) :
    List (Point d) → (Fin 2 → Finset (Point d)) × ℝ →
    (minSumRadiusSpec d).Client ((Fin 2 → Finset (Point d)) × ℝ)
  | [], best => .pure best
  | q :: qs, best => do
    let best' ← sweepTwoDirection pts c q best
    sweepTwoAllDirs pts c qs best'

private theorem runClient_sweepTwoAllDirs (P : Finset (Point d)) (pts : List (Point d))
    (hnd : pts.Nodup) (hset : pts.toFinset = P) (c : Point d) (qs : List (Point d))
    (best : (Fin 2 → Finset (Point d)) × ℝ)
    (hbest_valid : IsClustering P best.1) (hbest_cost : best.2 = clusteringCost best.1)
    (s : MEBState d) (hs : StateSubset P s) :
    let res := (minSumRadiusSpec d).clientResult s (sweepTwoAllDirs pts c qs best)
    let hist := (minSumRadiusSpec d).clientHistory s (sweepTwoAllDirs pts c qs best)
    let s' := (minSumRadiusSpec d).clientState s (sweepTwoAllDirs pts c qs best)
    IsClustering P res.1 ∧
    res.2 = clusteringCost res.1 ∧
    res.2 ≤ best.2 ∧
    (∀ q ∈ qs, ∀ A B : Finset (Point d), A ∪ B = P → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, ⟪a, c - q⟫ < ⟪b, c - q⟫) →
      A.Nonempty → res.2 ≤ mebRadius A + mebRadius B) ∧
    StateSubset P s' ∧
    countKind .staticMEB hist = 0 ∧
    countKind .dynamicUpdate hist = qs.length * (3 * P.card) ∧
    countKind .query hist ≤ qs.length * (P.card * Nat.clog 2 P.card + 2 * P.card + 2) ∧
    HistoryBounded P s hist := by
  induction qs generalizing best s with
  | nil =>
    exact ⟨hbest_valid, hbest_cost, le_rfl, fun _ hq ↦ absurd hq List.not_mem_nil,
      hs, countKind_nil _,
      by change countKind _ [] = 0 * _; rw [countKind_nil]; simp,
      by change countKind _ [] ≤ 0 * _; rw [countKind_nil]; simp, trivial⟩
  | cons q qs ih =>
    have hDir := runClient_sweepTwoDirection P pts hnd hset c q best hbest_valid hbest_cost s hs
    dsimp only at hDir
    set best' := (minSumRadiusSpec d).clientResult s (sweepTwoDirection pts c q best)
    set s1 := (minSumRadiusSpec d).clientState s (sweepTwoDirection pts c q best)
    have hih := ih best' hDir.1 hDir.2.1 s1 hDir.2.2.2.2.1
    dsimp only at hih
    have hbind : (minSumRadiusSpec d).runClient s (sweepTwoAllDirs pts c (q :: qs) best) =
        ((minSumRadiusSpec d).clientResult s1 (sweepTwoAllDirs pts c qs best'),
         (minSumRadiusSpec d).clientState s1 (sweepTwoAllDirs pts c qs best'),
         (minSumRadiusSpec d).clientHistory s (sweepTwoDirection pts c q best) ++
           (minSumRadiusSpec d).clientHistory s1 (sweepTwoAllDirs pts c qs best')) := by
      change (minSumRadiusSpec d).runClient s
        ((sweepTwoDirection pts c q best).bind (sweepTwoAllDirs pts c qs)) = _
      rw [StateTransitionSpec.runClient_bind]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [StateTransitionSpec.clientResult, hbind]; exact hih.1
    · rw [StateTransitionSpec.clientResult, hbind]; exact hih.2.1
    · rw [StateTransitionSpec.clientResult, hbind]; exact hih.2.2.1.trans hDir.2.2.1
    · intro q' hq' A B hcov hdisj hsep hAne
      rw [StateTransitionSpec.clientResult, hbind]
      rcases List.mem_cons.mp hq' with rfl | hq'_tail
      · exact hih.2.2.1.trans (hDir.2.2.2.1 A B hcov hdisj hsep hAne)
      · exact hih.2.2.2.1 q' hq'_tail A B hcov hdisj hsep hAne
    · rw [StateTransitionSpec.clientState, hbind]; exact hih.2.2.2.2.1
    · rw [StateTransitionSpec.clientHistory, hbind, countKind_append, hDir.2.2.2.2.2.1,
        hih.2.2.2.2.2.1]
    · rw [StateTransitionSpec.clientHistory, hbind, countKind_append, hDir.2.2.2.2.2.2.1,
        hih.2.2.2.2.2.2.1, List.length_cons]
      ring
    · rw [StateTransitionSpec.clientHistory, hbind, countKind_append, List.length_cons]
      have h1 := hDir.2.2.2.2.2.2.2.1
      have h2 := hih.2.2.2.2.2.2.2.1
      nlinarith
    · rw [StateTransitionSpec.clientHistory, hbind]
      refine historyBounded_append hDir.2.2.2.2.2.2.2.2 ?_
      have hrun1 : ((minSumRadiusSpec d).run s
          ((minSumRadiusSpec d).clientHistory s (sweepTwoDirection pts c q best))).1 = s1 :=
        StateTransitionSpec.run_runClient (D := minSumRadiusSpec d)
          (sweepTwoDirection pts c q best) s
      rw [hrun1]
      exact hih.2.2.2.2.2.2.2.2

/-- **Algorithm 1 (, `main.tex:227–247` & `§3.3`, `main.tex:342–352`)** returning
both the optimal 2-clustering and its cost. -/
noncomputable def twoMinSumRadiusWithCost (P : Finset (Point d)) :
    (minSumRadiusSpec d).Client ((Fin 2 → Finset (Point d)) × ℝ) :=
  if hP : P.Nonempty then do
    let qs : List (Point d) ← msrCall (.definingSet P)
    let r0 : ℝ ← msrCall (.staticRadius P)
    sweepTwoAllDirs P.toList (mebCenter P hP) qs (pairClustering P ∅, r0)
  else
    .pure (pairClustering ∅ ∅, 0)

/-- **Algorithm 1 (, `main.tex:227–247` & `§3.3`, `main.tex:342–352`)**:
computes an optimal 2-MinSumRadius clustering of `P ⊂ ℝ^d` (`d ≥ 1`). -/
noncomputable def twoMinSumRadiusClient (P : Finset (Point d)) :
    (minSumRadiusSpec d).Client (Fin 2 → Finset (Point d)) :=
  (twoMinSumRadiusWithCost P).bind fun res ↦ .pure res.1

/-- Complete specification of `twoMinSumRadiusWithCost`: unconditional optimality (via Lemma 4),
exact cost equality, state invariant preservation, and exact operation counts. -/
theorem runClient_twoMinSumRadiusWithCost [NeZero d] (P : Finset (Point d))
    (s : MEBState d) (hs : StateSubset P s) :
    let res := (minSumRadiusSpec d).clientResult s (twoMinSumRadiusWithCost P)
    let hist := (minSumRadiusSpec d).clientHistory s (twoMinSumRadiusWithCost P)
    let s' := (minSumRadiusSpec d).clientState s (twoMinSumRadiusWithCost P)
    IsOptimalClustering P res.1 ∧
    res.2 = clusteringCost res.1 ∧
    StateSubset P s' ∧
    countKind .staticMEB hist ≤ 2 ∧
    countKind .dynamicUpdate hist ≤ (d + 1) * (3 * P.card) ∧
    countKind .query hist ≤ (d + 1) * (P.card * Nat.clog 2 P.card + 2 * P.card + 2) ∧
    HistoryBounded P s hist := by
  unfold twoMinSumRadiusWithCost
  split_ifs with hP
  · let qs := chooseDefiningList P
    let initBest : (Fin 2 → Finset (Point d)) × ℝ := (pairClustering P ∅, mebRadius P)
    have hinit_valid : IsClustering P initBest.1 :=
      isClustering_pairClustering_iff.mpr ⟨Finset.union_empty P, Finset.disjoint_empty_right P⟩
    have hinit_cost : initBest.2 = clusteringCost initBest.1 := by
      simp [initBest, clusteringCost_pairClustering, mebRadius_empty]
    have hAll := runClient_sweepTwoAllDirs P P.toList (Finset.nodup_toList P)
      (Finset.toList_toFinset P) (mebCenter P hP) qs initBest hinit_valid hinit_cost s hs
    dsimp only at hAll
    have hrun : (minSumRadiusSpec d).runClient s
        (do
          let qs' : List (Point d) ← msrCall (.definingSet P)
          let r0 : ℝ ← msrCall (.staticRadius P)
          sweepTwoAllDirs P.toList (mebCenter P hP) qs' (pairClustering P ∅, r0)) =
        ((minSumRadiusSpec d).clientResult s
            (sweepTwoAllDirs P.toList (mebCenter P hP) qs initBest),
         (minSumRadiusSpec d).clientState s
            (sweepTwoAllDirs P.toList (mebCenter P hP) qs initBest),
         .definingSet P :: .staticRadius P ::
           (minSumRadiusSpec d).clientHistory s
             (sweepTwoAllDirs P.toList (mebCenter P hP) qs initBest)) := rfl
    set res := (minSumRadiusSpec d).clientResult s
      (sweepTwoAllDirs P.toList (mebCenter P hP) qs initBest)
    have hopt : IsOptimalClustering P res.1 := by
      -- Invoke Lemma 4 on `Q = qs.toFinset`
      have hQ_sub : qs.toFinset ⊆ P := fun q hq ↦
        chooseDefiningList_subset (List.mem_toFinset.mp hq)
      have hQ_def : DefinesMEB qs.toFinset P :=
        definesMEB_iff.mpr ⟨hQ_sub, chooseDefiningList_meb hP⟩
      rcases exists_optimal_twoClustering_separated_Rd hP hQ_def with
        ⟨C', hC'_opt, q, hqQ, H, horth, hsep⟩
      have hq_mem : q ∈ qs := List.mem_toFinset.mp hqQ
      have hres_le : res.2 ≤ clusteringCost C' := by
        have hcov' : C' 0 ∪ C' 1 = P := by
          rw [← hC'_opt.isClustering.biUnion_eq]
          ext x; simp [Fin.exists_fin_two]
        have hdisj' : Disjoint (C' 0) (C' 1) := hC'_opt.isClustering.pairwise_disjoint (by decide)
        have hcost' : clusteringCost C' = mebRadius (C' 0) + mebRadius (C' 1) := by
          rw [clusteringCost_eq_sum, Fin.sum_univ_two]
        by_cases h0e : C' 0 = ∅
        · have h1eq : C' 1 = P := by simpa [h0e] using hcov'
          rw [hcost', h0e, h1eq, mebRadius_empty, zero_add]
          exact hAll.2.2.1
        · by_cases h1e : C' 1 = ∅
          · have h0eq : C' 0 = P := by simpa [h1e] using hcov'
            rw [hcost', h0eq, h1e, mebRadius_empty, add_zero]
            exact hAll.2.2.1
          · have h0ne : (C' 0).Nonempty := Finset.nonempty_iff_ne_empty.mpr h0e
            have h1ne : (C' 1).Nonempty := Finset.nonempty_iff_ne_empty.mpr h1e
            by_cases hqc : q = mebCenter P hP
            · -- Since `q ∈ ∂MEB(P)`, `q = c` forces `mebRadius P = 0 ≤ clusteringCost C'`
              have hR0 : mebRadius P = 0 := by
                have hd := chooseDefiningList_dist hP hq_mem
                rw [hqc, dist_self] at hd
                exact hd.symm
              have h0le : 0 ≤ clusteringCost C' := clusteringCost_nonneg C'
              have := hAll.2.2.1
              dsimp only [initBest] at this
              linarith
            · rw [Hyperplane.orthogonalToDiameter_iff] at horth
              rcases horth with ⟨α, hα⟩
              have hα_ne : α ≠ 0 := by
                intro h0
                rw [h0, zero_smul, sub_eq_zero] at hα
                exact hqc hα.symm
              rcases H.forall_lt_or_gt_of_separates hsep with hlt | hgt
              · rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
                · have hsep' : ∀ a ∈ C' 1, ∀ b ∈ C' 0,
                      ⟪a, mebCenter P hP - q⟫ < ⟪b, mebCenter P hP - q⟫ := by
                    intro a ha b hb
                    rw [hα, real_inner_smul_right, real_inner_smul_right]
                    exact mul_lt_mul_of_neg_left (hlt b hb a ha) hα_neg
                  have hb := hAll.2.2.2.1 q hq_mem (C' 1) (C' 0)
                    (by rw [Finset.union_comm]; exact hcov') hdisj'.symm hsep' h1ne
                  rw [hcost']; linarith
                · have hsep' : ∀ a ∈ C' 0, ∀ b ∈ C' 1,
                      ⟪a, mebCenter P hP - q⟫ < ⟪b, mebCenter P hP - q⟫ := by
                    intro a ha b hb
                    rw [hα, real_inner_smul_right, real_inner_smul_right]
                    exact mul_lt_mul_of_pos_left (hlt a ha b hb) hα_pos
                  have hb := hAll.2.2.2.1 q hq_mem (C' 0) (C' 1) hcov' hdisj' hsep' h0ne
                  rw [hcost']; exact hb
              · rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
                · have hsep' : ∀ a ∈ C' 0, ∀ b ∈ C' 1,
                      ⟪a, mebCenter P hP - q⟫ < ⟪b, mebCenter P hP - q⟫ := by
                    intro a ha b hb
                    rw [hα, real_inner_smul_right, real_inner_smul_right]
                    exact mul_lt_mul_of_neg_left (hgt a ha b hb) hα_neg
                  have hb := hAll.2.2.2.1 q hq_mem (C' 0) (C' 1) hcov' hdisj' hsep' h0ne
                  rw [hcost']; exact hb
                · have hsep' : ∀ a ∈ C' 1, ∀ b ∈ C' 0,
                      ⟪a, mebCenter P hP - q⟫ < ⟪b, mebCenter P hP - q⟫ := by
                    intro a ha b hb
                    rw [hα, real_inner_smul_right, real_inner_smul_right]
                    exact mul_lt_mul_of_pos_left (hgt b hb a ha) hα_pos
                  have hb := hAll.2.2.2.1 q hq_mem (C' 1) (C' 0)
                    (by rw [Finset.union_comm]; exact hcov') hdisj'.symm hsep' h1ne
                  rw [hcost']; linarith
      refine isOptimalClustering_iff.mpr ⟨hAll.1, fun D hD ↦ ?_⟩
      rw [← hAll.2.1]
      exact hres_le.trans (hC'_opt.le_of_isClustering hD)
    have hqs_le : qs.length ≤ d + 1 := chooseDefiningList_length_le P
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [StateTransitionSpec.clientResult, hrun]; exact hopt
    · rw [StateTransitionSpec.clientResult, hrun]; exact hAll.2.1
    · rw [StateTransitionSpec.clientState, hrun]; exact hAll.2.2.2.2.1
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_cons,
        hAll.2.2.2.2.2.1]
      simp [opKind]
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_cons,
        hAll.2.2.2.2.2.2.1]
      simp only [opKind, reduceCtorEq, ↓reduceIte, zero_add]
      exact Nat.mul_le_mul_right _ hqs_le
    · rw [StateTransitionSpec.clientHistory, hrun, countKind_cons, countKind_cons]
      simp only [opKind, reduceCtorEq, ↓reduceIte, zero_add]
      exact hAll.2.2.2.2.2.2.2.1.trans (Nat.mul_le_mul_right _ hqs_le)
    · rw [StateTransitionSpec.clientHistory, hrun]
      exact ⟨hs, Finset.Subset.refl _, hs, Finset.Subset.refl _, hAll.2.2.2.2.2.2.2.2⟩
  · have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    subst hPe
    refine ⟨?_, ?_, hs,
      by change countKind _ [] ≤ 2; rw [countKind_nil]; omega,
      by change countKind _ [] ≤ _; rw [countKind_nil]; omega,
      by change countKind _ [] ≤ _; rw [countKind_nil]; omega,
      trivial⟩
    · refine isOptimalClustering_iff.mpr
        ⟨isClustering_pairClustering_iff.mpr ⟨by simp, by simp⟩, fun D _ ↦ ?_⟩
      change clusteringCost (pairClustering ∅ ∅) ≤ clusteringCost D
      simp only [clusteringCost_pairClustering, mebRadius_empty, add_zero]
      exact clusteringCost_nonneg D
    · change (0 : ℝ) = clusteringCost (pairClustering ∅ ∅)
      simp [clusteringCost_pairClustering, mebRadius_empty]

/-- **Unconditional exact correctness of Algorithm 1** (, `§3.1` & `§3.3`):
for every finite `P ⊂ ℝ^d` (`d ≥ 1`), `twoMinSumRadiusClient P` returns an optimal 2-MinSumRadius
clustering of `P`. -/
theorem twoMinSumRadiusClient_correct [NeZero d] (P : Finset (Point d)) :
    IsOptimalClustering P
      ((minSumRadiusSpec d).clientResult (∅, ∅) (twoMinSumRadiusClient P)) := by
  have h := runClient_twoMinSumRadiusWithCost P (∅, ∅)
    ⟨Finset.empty_subset P, Finset.empty_subset P⟩
  dsimp only at h
  rw [twoMinSumRadiusClient, PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.clientResult_bind]
  exact h.1

/-- **Exact operation counts of Algorithm 1**: from `(∅, ∅)`, `twoMinSumRadiusClient P` performs
at most `2` static MEB calls, `(d + 1) * (3 * n)` dynamic MEB updates, and
`(d + 1) * (n * ⌈log₂ n⌉ + 2 * n + 2)` queries/comparisons, with all intermediate sets `⊆ P`. -/
theorem twoMinSumRadiusClient_counts [NeZero d] (P : Finset (Point d)) :
    let hist := (minSumRadiusSpec d).clientHistory (∅, ∅) (twoMinSumRadiusClient P)
    countKind .staticMEB hist ≤ 2 ∧
    countKind .dynamicUpdate hist ≤ (d + 1) * (3 * P.card) ∧
    countKind .query hist ≤ (d + 1) * (P.card * Nat.clog 2 P.card + 2 * P.card + 2) ∧
    HistoryBounded P (∅, ∅) hist := by
  have h := runClient_twoMinSumRadiusWithCost P (∅, ∅)
    ⟨Finset.empty_subset P, Finset.empty_subset P⟩
  dsimp only at h
  have hhist : (minSumRadiusSpec d).clientHistory (∅, ∅) (twoMinSumRadiusClient P) =
      (minSumRadiusSpec d).clientHistory (∅, ∅) (twoMinSumRadiusWithCost P) := by
    rw [twoMinSumRadiusClient, PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.clientHistory_bind]
    exact List.append_nil _
  rw [hhist]
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end Algorithm1

end Papers.arxiv_2312_08803
